#!/usr/bin/env python3
"""Compare the 0.7.0 language ports with Java, including explicit-form imports.

Run from test/: check-language-070.py JOBS CLAFER [CLAFER_ARGS...].
Static witnesses fix their values and links so their first Choco instances can be
compared modulo instance numbering. Alloy independently checks satisfiability.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
SOLVER = str(ROOT / "clafersg.jar")
ALLOY = str(ROOT / "alloy6.2.0.jar")


def cases():
    numbers = "A 2\n  n -> integer = 3\n"
    for constraint, expected in [
        ("sum a : A where 1 = 1 | a.n = 6", True),
        ("sum a : A where 1 = 1 | a.n = 3", False),
        ("sum a : (A ++ A) where 1 = 1 | a.n = 6", True),
        ("sum a : (A -- A) where 1 = 1 | a.n = 0", True),
        ("sum a : A where 1 = 1 | -a.n = -6", True),
        ("sum a : A where 1 = 1 | a.n + 1 = 8", True),
        ("let a = 7 in (sum a : A where a.n = 3 | a.n) + a = 13", True),
        ("sum a : A where 1 = 1 | (sum a : A where 1 = 1 | 1) = 4", True),
        ("let chosen = A in sum a : chosen where 1 = 1 | 1 = 2", True),
        ("sum (sum a : A where 1 = 1 | a.n) = 6", True),
        ("(count a : A where a.n > 2) = 2", True),
        ("(count\n    a : A where a.n > 2) = 2", True),
        ("sum a' : A where some a' | a'.n = 6", True),
        ("sum a : A where (all a : A | a.n = 3) | a.n = 6", True),
    ]:
        yield numbers + f"[ {constraint} ]\n", expected
    for source, expected in [
        ("A 2\n[ sum a : A where 1 = 0 | 1 / 0 = 0 ]", True),
        ("A 0\n[ sum a : A where 1 / 0 = 0 | 1 / 0 = 0 ]", True),
        ("A ?\n[ no A ]\n[ sum a : A where 1 / 0 = 0 | 1 / 0 = 0 ]", True),
        ("A 2\n[ sum a : A where 1 = 1 | 1 / 0 = 0 ]", False),
        ("A 2\n[ sum a : A where 1 / 0 = 0 | 2 = 0 ]", False),
        ("A 2\n[ !(sum a : A where 1 / 0 = 0 | 2 = 3) ]", False),
        ("A 2\n[ 1 = 1 || (sum a : A where 1 / 0 = 0 | 2 = 3) ]", False),
        ("P 2\n  A 2\n  [ sum a : A where a.parent = this | 1 = 2 ]", True),
        (numbers + "B\n[ sum a : A where (all a : B | some a) | a.n = 6 ]", True),
        ("abstract A\n  n -> integer\na : A\nb : A\n[ a.n = 1 ]\n[ b.n = 3 ]\n"
         "[ sum x : A where (all x : A | x.n > 0) | x.n = 4 ]", True),
    ]:
        yield source + "\n", expected
    yield ("A 2\n  n -> integer = 1\nB\n  m -> integer = 1\n"
           "[ sum s : A where (all x : A | (all x : B | 1 / x.m = 1) && 1 / x.n = 1) | 1 = 2 ]\n"), True
    yield ("abstract P\n  abstract C\n    d\np : P\n  c : C\nq : P\n  c : C\n"
           "[ no (p.c.d).inverse(q.c.d) ]\n"), True
    chain = ("abstract Node\n  succ -> Node ?\na : Node\nb : Node\nc : Node\n"
             "[ a.succ = b ]\n[ b.succ = c ]\n[ no c.succ ]\n")
    for constraint, expected in [
        ("a.closure(succ) = b ++ c", True),
        ("c.inverse(succ) = b", True),
        ("a.rclosure(succ) = a ++ b ++ c", True),
        ("#rclosure(Node.succ) = 6", True),
        ("a.closure(succ) = b", False),
        ("a.closure((a <: succ) ++ (b <: succ)) = b ++ c", True),
        ("a.closure(succ :> b) = b", True),
        ("a.closure((if some a then a else b) <: succ) = b", True),
        ("let chosen = a in a.closure(chosen <: succ) = b", True),
        ("all n : Node | n in n.rclosure(succ)", True),
        ("all succ : Node | a.closure(succ) = b ++ c", True),
        ("a.closure(a.succ) = b", True),
    ]:
        yield chain + f"[ {constraint} ]\n", expected
    yield ("abstract Child\nabstract Parent\n  child : Child\np : Parent\n"
           "[ p.inverse(Child.parent) = p.child ]\n"), True
    yield ("inverse ?\nclosure ?\nrclosure ?\ncount ?\nwhere ?\nx -> integer = 1\n"
           "[ inverse (x = 1) ]\n[ closure && rclosure && count && where ]\n"), True
    # A following declaration must not consume an ordinary `count` name as an
    # aggregate introducer. Keep abstract declarations instantiated for Java's
    # explicit-form scope import.
    for source in [
        "abstract A\ncount\nb : A\n",
        "abstract A\nP\n  count\n  b : A\n",
        "abstract A\nabstract count\nb : A\nx : count\n",
        "abstract A\nabstract count\nx : count\nb : A\n",
    ]:
        yield source, True
    yield "x -> integer = 0x0F\n[ x = 0b0000_1111 ]\n[ -0B1_01 = -5 ]\n", True


def run(command):
    result = subprocess.run(command, text=True, capture_output=True, timeout=90)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return result.stdout


def instance(output):
    match = re.search(r"=== Instance 1 Begin ===(.*?)--- Instance 1 End ---", output, re.S)
    if not match:
        assert "Generated 0 instance(s)" in output, output
        return None
    return sorted(re.sub(r"\$[0-9]+", "", line.strip())
                  for line in match[1].splitlines() if line.strip())


def solve_choco(model, source=False):
    args = ["--backend", "choco"] if source else []
    return instance(run(["java", "-jar", SOLVER, *args, "--file", str(model), "-n", "1"]))


def solve_alloy(model, expected):
    # Include all integer witnesses in the finite Alloy bounds.
    text = model.read_text(encoding="utf-8")
    text = re.sub(r"run show[^\n]*", lambda m: m[0] +
                  (", 6 Int" if " but " in m[0] else " but 6 Int"), text)
    model.write_text(text, encoding="utf-8")
    output = run(["java", "-jar", ALLOY, "exec", "-f", "-c", "0", "-t", "json",
                  "-o", "-", str(model)])
    assert bool(output.strip()) == expected, "Unexpected Alloy satisfiability: " + output[:400]


def import_java(model, compiler):
    run(["java", "-cp", SOLVER, "org.clafer.frontend.ClaferCommand",
         "--meta-data", "-m", "clafer", str(model)])
    explicit = model.with_suffix(".des.cfr")
    imported = model.with_name(model.stem + "-java.cfr")
    shutil.copyfile(explicit, imported)
    # --explicit uses the exported bounds, including scopes greater than one.
    shutil.copyfile(str(explicit) + "-scope", str(imported) + "-scope")
    run([*compiler, "-m", "alloy", "-m", "choco", str(imported)])
    return imported


def check(args):
    index, source, expected, directory, compiler = args
    model = directory / f"case{index}.cfr"
    model.write_text(source, encoding="utf-8")
    try:
        run([*compiler, "-m", "alloy", "-m", "choco", "-m", "clafer", str(model)])
        explicit = model.with_suffix(".des.cfr")
        run([*compiler, "-m", "clafer", str(explicit)])
        assert explicit.read_text() == explicit.with_suffix(".des.cfr").read_text(), "Unstable explicit output"
        generated = solve_choco(model.with_suffix(".js"))
        java = solve_choco(model, source=True)
        assert (generated is not None) == expected, "Unexpected Haskell Choco satisfiability"
        assert (java is not None) == expected, "Unexpected Java Choco satisfiability"
        assert generated == java, "Different Haskell/Java instances: " + repr((generated, java))
        imported = import_java(model, compiler)
        imported_instance = solve_choco(imported.with_suffix(".js"))
        assert imported_instance == java, "Java explicit import changed its instances: " + repr((imported_instance, java))
        solve_alloy(model.with_suffix(".als"), expected)
    except Exception as error:
        raise AssertionError(f"Expected {'SAT' if expected else 'UNSAT'}:\n{source}\n{error}") from error


def check_expansion(directory, compiler):
    model = directory / "expansion.cfr"
    model.write_text("""abstract Pool<N>
  slot[N] -> integer
  for i in 0..N-1
    if i < N
      [ slot[i] = i ]
p : Pool<3>
[ (sum i in 0..2 | p.slot[i]) = 3 ]
[ some i in 0..2 | p.slot[i] = 2 ]
[ sum p.slot[0..2] = 3 ]
""", encoding="utf-8")
    java = solve_choco(model, source=True)
    assert java is not None, "Expansion witness has no Java instance"
    imported = import_java(model, compiler)
    assert solve_choco(imported.with_suffix(".js")) == java, "Expansion changed its instances"


def check_temporal(directory, compiler):
    models = [
        ("abstract N\n  n -> N ?\na : N ?\n[ initially (no a && X some a) ]\n"
         "[ initially (#rclosure(N.n) = 0) ]\n", True),
        ("abstract N\n  n -> N ?\na : N ?\n[ initially (no a && X some a) ]\n"
         "[ initially (#rclosure(N.n) = 1) ]\n", False),
    ]
    changes = "A 2\n  n -> integer\n[ initially (A.n = 1 && X (A.n = 2)) ]\n"
    for old, expected in [(2, True), (4, False)]:
        models.append((changes + "[ initially (let old = (sum a : A where 1 = 1 | a.n) in "
                       f"X (old = {old} && (sum a : A where 1 = 1 | a.n) = 4)) ]\n", expected))
    for index, (source, expected) in enumerate(models):
        model = directory / f"temporal{index}.cfr"
        model.write_text(source, encoding="utf-8")
        run([*compiler, "-m", "alloy", str(model)])
        solve_alloy(model.with_suffix(".als"), expected)


def main():
    jobs, compiler = int(sys.argv[1]), sys.argv[2:]
    assert compiler, "Usage: check-language-070.py JOBS CLAFER [OPTIONS...]"
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(max_workers=jobs) as pool:
        directory = Path(folder)
        list(pool.map(check, ((i, source, expected, directory, compiler)
                              for i, (source, expected) in enumerate(cases()))))
        check_expansion(directory, compiler)
        check_temporal(directory, compiler)
    print("Language ports agree with Java and preserve explicit forms and solver results.")


if __name__ == "__main__":
    main()
