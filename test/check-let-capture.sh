#!/bin/bash
# Solves temporal models with let with Alloy, and checks whether they have a trace: sum of a name
# bound by let keeps repeated values (#132), so in the same state it is the sum of the expression
# itself, and under X it is the sum in the state of the let. Each case is a prelude and a
# constraint, with the expected result, SAT or UNSAT.
#
# Usage: check-let-capture.sh JOBS CLAFER [CLAFER_ARGS...]   (in the folder below alloy6.2.0.jar)

JOBS=$1
shift
ALLOY=../alloy6.2.0.jar

WORK=$(mktemp -d)
trap 'rm -r "$WORK"' EXIT
export WORK ALLOY

n=0
# check EXPECTED PRELUDE CONSTRAINT
check() {
  n=$((n + 1))
  local name
  name=$(printf '%02d' $n)
  printf '%s\n[ %s ]\n' "$2" "$3" > "$WORK/$name.cfr"
  echo "$1" > "$WORK/$name.expected"
}

ones=$'v ->> integer 2\n[ v = 1 ]'
steps=$'v ->> integer 2\n[ initially (v = 1 && X (v = 3)) ]'
two=$'v ->> integer 2\n[ v.dref = 1 ]\nw ->> integer 2\n[ w.dref = 2 ]'
mixed=$'v ->> integer 3\n[ sum v.dref = 5 ]\n[ #(v.dref) = 2 ]\n[ all x : v | x.dref > 0 ]'

# the same state: as the expression itself
check SAT   "$ones"  'initially (sum v.dref = 2)'
check SAT   "$ones"  'initially (let old = v.dref in sum old = 2)'
check UNSAT "$ones"  'initially (sum v.dref = 1)'
check UNSAT "$ones"  'initially (let old = v.dref in sum old = 1)'
check SAT   "$ones"  'initially ((let old = v.dref in sum old) = 2)'
check SAT   "$ones"  'initially (sum (let old = v.dref in old) = 2)'
check SAT   "$ones"  'initially (let old = v.dref in old = 1 && #old = 1 && sum old = 2)'
check UNSAT "$ones"  'initially !(let old = v.dref in sum old = 2)'
check SAT   "$two"   'initially (let old = v.dref in sum (old ++ w.dref) = 6)'
check SAT   "$ones"  'initially (let old = v.dref in sum (if some v then old else 0) = 2)'
check SAT   "$ones"  'initially (let old = v.dref in let old = 1 in sum old = 1)'
# a later state: the values of the state of the let
check SAT   "$steps" 'initially (let old = v.dref in X (sum old = 2 && sum v.dref = 6 && old = 1))'
check UNSAT "$steps" 'initially (let old = v.dref in X (sum old = 1))'
check UNSAT "$steps" 'initially (let old = v.dref in X (sum old = 6))'
check SAT   "$mixed" 'initially (let old = v.dref in X (sum old = 5))'
check UNSAT "$mixed" 'initially (let old = v.dref in X (sum old = 3))'
check SAT   "$two"   'initially (let old = v.dref ++ w.dref in X (sum old = 6))'
check SAT   "$ones"  'initially (let a = v.dref in let b = (a ++ v.dref) in X (sum b = 4))'
# a captured clafer: its reference is read in the later state
check SAT   "$steps" 'initially (let old = v in X (sum old.dref = 6))'

# solve NAME CLAFER [CLAFER_ARGS...]: Alloy prints JSON only if there is a trace
solve() {
  local model=$WORK/$1 out result
  shift
  if ! "$@" -m alloy "$model.cfr" > "$model.log" 2>&1; then
    result="a compile error"
  elif ! out=$(java -jar "$ALLOY" exec -f -c 0 -t json -o - "$model.als" 2> "$model.log"); then
    result="an Alloy error"
  elif [ -n "$out" ]; then
    result=SAT
  else
    result=UNSAT
  fi
  if [ "$result" != "$(cat "$model.expected")" ]; then
    { echo "[FAIL] expected $(cat "$model.expected"), got $result:"; cat "$model.cfr" "$model.log"; } > "$model.failed"
  fi
}
export -f solve

for m in "$WORK"/*.cfr; do basename "$m" .cfr; done |
  xargs -P "$JOBS" -I NAME bash -c 'solve "$@"' solve NAME "$@"

if ls "$WORK"/*.failed > /dev/null 2>&1; then
  cat "$WORK"/*.failed
  exit 1
fi
echo "The $n models with let have the expected results."
