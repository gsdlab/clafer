#!/usr/bin/env python3
"""Check Haskell-generated Alloy/Choco meanings for #65 and #148.

Run from test/: check-missing-values.py JOBS CLAFER [CLAFER_ARGS...].
The integer witnesses fit Alloy's default bit width and Choco's default range.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def cases():
    absent = "x\n  k ?\n[ no x.k ]\n"
    for constraint, expected in [("x.k.parent = x", False), ("some x.k.parent", False),
                                 ("no x.k.parent", True), ("#x.k.parent = 0", True)]:
        yield absent + f"[ {constraint} ]\n", expected, True
    inherited = "abstract A\n  k ?\nx : A\ny : A\n[ x.k ]\n[ no y.k ]\n"
    yield inherited + "[ (x ++ y).k.parent = x ]\n", True, True
    yield inherited + "[ (x ++ y).k.parent = (x ++ y) ]\n", False, True
    yield inherited + "[ (if some x.k then y else x).k.parent = y ]\n", False, True
    yield inherited + "[ let p = (x ++ y) in p.k.parent = x ]\n", True, True
    yield "xor x\n  k\n  other\n[ x.other ]\n[ no x.k.parent ]\n", True, True
    yield "x\n  k ?\n    leaf\n[ no x.k ]\n[ no x.k.leaf.parent.parent ]\n", True, True
    yield "x ?\n  k\n[ no x ]\n[ no x.k.parent ]\n", True, True
    yield "x\n  k 2\n[ #x.k.parent = 1 ]\n", True, True
    for a in (False, True):
        for b in (False, True):
            source = ("a -> integer ? = 2\nb -> integer ? = 3\n"
                      f"[ {'some' if a else 'no'} a ]\n[ {'some' if b else 'no'} b ]\n")
            total = (2 if a else 0) + (3 if b else 0)
            scalar = 6 if a and b else 0
            fold = (2 if a else 1) * (3 if b else 1)
            yield source + f"[ a + b = {total} ]\n[ a * b = {scalar} ]\n", True, True
            yield source + f"[ a * b = {scalar + 1} ]\n", False, True
            # Alloy does not support the product aggregate.
            yield source + f"[ product (a ++ b) = {fold} ]\n", True, False
            yield source + f"[ product (a ++ b) = {fold + 1} ]\n", False, False
    yield "a -> integer ?\n[ no a ]\n[ a = 0 ]\n", False, True
    yield "a ->> integer 0..2\n[ no a ]\n[ sum a = 0 ]\n[ product a = 1 ]\n", True, False
    yield "a -> integer ? = 0\n[ some a ]\n[ product a = 0 ]\n", True, False
    yield "a ->> integer 2\n[ a = 2 ]\n[ sum a = 4 ]\n[ product a = 4 ]\n[ a + 0 = 2 ]\n", True, False


def run(command):
    result = subprocess.run(command, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=60)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return result.stdout


def check(args):
    index, case, directory, compiler = args
    source, expected, alloy = case
    model = directory / f"case{index}.cfr"
    model.write_text(source, encoding="utf-8")
    try:
        run([*compiler, "-m", "choco", str(model)])
        output = run(["java", "-jar", "../clafersg.jar", "--file", str(model.with_suffix(".js")), "-n", "1"])
        count = re.search(r"Generated ([01]) instance\(s\)", output)
        assert count, "Missing Choco result: " + output
        assert bool(int(count[1])) == expected, "Unexpected Choco satisfiability: " + output
        if alloy:
            run([*compiler, "-m", "alloy", str(model)])
            output = run(["java", "-jar", "../alloy6.2.0.jar", "exec", "-f", "-c", "0",
                          "-t", "json", "-o", "-", str(model.with_suffix(".als"))])
            assert bool(output.strip()) == expected, "Unexpected Alloy satisfiability: " + output
    except Exception as error:
        raise AssertionError(f"Expected {'SAT' if expected else 'UNSAT'}:\n{source}\n{error}") from error


def main():
    jobs, compiler = int(sys.argv[1]), sys.argv[2:]
    assert compiler, "Specify the compiler to test"
    models = list(cases())
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(check, ((i, case, Path(directory), compiler) for i, case in enumerate(models))))
    print("Parent navigation and missing integer values have the expected solver results.")


if __name__ == "__main__":
    main()
