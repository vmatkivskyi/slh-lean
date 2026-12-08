#!/bin/sh
# The ONE test command of the project. Every check below must pass; the script stops at the first
# failure and exits non-zero. Run from the repository root:  sh tools/test_all.sh
set -eu
export PATH="$HOME/.elan/bin:$PATH"
fail() { echo "FAIL: $1"; exit 1; }
step() { echo "== $1"; }

step "build library and executables"
lake build >/dev/null 2>&1 || fail "lake build"
lake build slhverify modelsigntest >/dev/null 2>&1 || fail "lake build exes"

step "vector files match their pinned checksums"
(cd test/vectors && shasum -a 256 -c --quiet SHA256SUMS) || fail "vector checksums"

step "ACVP SLH-DSA-SHA2-128s sigVer (internal + external pure)"
./.lake/build/bin/slhverify test/vectors/acvp_sigver_128s.txt || fail "ACVP vectors"

step "ACVP SLH-DSA-SHA2-128-24 sigVer (SP 800-230 ipd draft; d = 1, empty tree field)"
./.lake/build/bin/slhverify test/vectors/acvp_sigver_128_24.txt 128-24 || fail "ACVP 128-24 vectors"

step "100 signatures of the independent C implementation"
./.lake/build/bin/slhverify test/vectors/c_signatures_128s.txt || fail "C signatures"

step "model signer -> bytes -> verifyInternal (toy set)"
./.lake/build/bin/modelsigntest || fail "modelsigntest"

step "#eval tests: every output line is a pass (true, a tuple of trues, or \"...: PASS\"), no PANIC"
OK_LINE='^true$|^\((true, )*true\)$|^".*: PASS"$|^$'
for t in VerifyTest ForsTest WotsTest HMsgTest Sha256Test HcallTest FtCallTest D1Test ExtractTest; do
  out=$(lake env lean "test/$t.lean" 2>&1 | grep -v "failed to query latest release" || true)
  bad=$(printf '%s\n' "$out" | grep -cvE "$OK_LINE" || true)
  n=$(printf '%s\n' "$out" | grep -cvE '^$' || true)
  [ "$bad" -eq 0 ] && [ "$n" -gt 0 ] || { printf '%s\n' "$out" | head -5; fail "$t ($bad non-pass lines)"; }
  echo "$t: $n output lines, all passes"
done
out=$(lake env lean test/AcvpTest.lean 2>&1 | grep -v "failed to query latest release" || true)
[ "$out" = "$(printf '(4, 4)\n(24, 24)\n[]')" ] || { echo "$out"; fail "AcvpTest"; }
echo "AcvpTest: valid (4, 4), invalid (24, 24), no mismatches"

step "axioms: only propext / Quot.sound for every theorem in the README table"
out=$(lake env lean test/Axioms.lean 2>&1 | grep -v "failed to query latest release" || true)
printf '%s\n' "$out" | grep -qE 'sorryAx|Classical|ofReduceBool|Lean.trustCompiler' && { printf '%s\n' "$out"; fail "forbidden axiom"; }
n=$(printf '%s\n' "$out" | grep -c 'depends on axioms\|does not depend on any axioms' || true)
[ "$n" -ge 18 ] || { printf '%s\n' "$out"; fail "axioms report incomplete ($n lines)"; }
echo "axioms: $n theorems, none beyond propext / Quot.sound"

step "independent references"
python3 -I tools/mgf1_ref.py --check test/HMsgTest.lean >/dev/null || fail "MGF1 reference"
echo "MGF1 (hashlib) = constants in test/HMsgTest.lean"
python3 -I tools/params.py >/dev/null || fail "parameter calculator"
echo "parameters = FIPS 205 / SP 800-230 tables; Lean p128s = FIPS 205 row"

step "statements for human review are up to date"
python3 -I tools/extract_fragments.py --check || fail "docs/review-fragments.md out of date"

echo "ALL CHECKS PASSED"
