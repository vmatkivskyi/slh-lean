/-
  WOTS+ chain-length formula (FIPS 205 §5 / SP 800-230), formalised in Lean 4 core.
  No Mathlib: everything is over the natural numbers, so the proof is self-contained.

  Goal of this first step: show that the Lean model of the formula yields exactly the same
  lengths as our parameter calculator (tools/params.py) and the NIST tables:
    len1 = ceil(8n / lg_w),  w = 2^lg_w,  len2 = floor(log_w(len1·(w-1))) + 1,
    len  = len1 + len2.
-/

namespace SlhLean

/-- floor(log_b x) for b ≥ 2. Fuel guarantees termination; x units of fuel always suffice,
    since each step divides by b ≥ 2. NB: the general spec `b^k ≤ x < b^(k+1)` is NOT proved here;
    `ilog` is checked by kernel `decide` only at the sets in use: the FIPS 205 points via
    `Checksum.len2_128/192/256` (len2 = 3) and the SP 800-230 ipd points via `wotsLen_sp128_24/192_24/
    256_24` (len = 68/67/133). For other parameters, prove the general spec or add the point. -/
def ilogFuel (b : Nat) : Nat → Nat → Nat
  | 0,          _ => 0
  | Nat.succ f, x => if b < 2 then 0 else if x < b then 0 else 1 + ilogFuel b f (x / b)

/-- floor(log_b x). -/
def ilog (b x : Nat) : Nat := ilogFuel b x x

/-- w = 2^lg_w. -/
def wval (lgw : Nat) : Nat := 2 ^ lgw

/-- len1 = ceil(8·n / lg_w), ceiling via the integer trick (8n + lgw − 1) / lgw. -/
def len1 (n lgw : Nat) : Nat := (8 * n + lgw - 1) / lgw

/-- len2 = floor(log_w(len1·(w−1))) + 1. -/
def len2 (n lgw : Nat) : Nat := ilog (wval lgw) (len1 n lgw * (wval lgw - 1)) + 1

/-- Total number of WOTS+ chains. -/
def wotsLen (n lgw : Nat) : Nat := len1 n lgw + len2 n lgw

/-- By definition the total length is the sum of the two parts. -/
theorem wotsLen_eq (n lgw : Nat) : wotsLen n lgw = len1 n lgw + len2 n lgw := rfl

/-- For ANY parameters len2 ≥ 1 (universally quantified, not a single evaluation). -/
theorem len2_pos (n lgw : Nat) : 1 ≤ len2 n lgw := Nat.le_add_left 1 _

/-- Hence the total length is always at least len1 + 1. -/
theorem wotsLen_ge (n lgw : Nat) : len1 n lgw + 1 ≤ wotsLen n lgw :=
  Nat.add_le_add_left (len2_pos n lgw) (len1 n lgw)

/-! ### Cross-check against the NIST tables: the same numbers as the Python calculator. -/

/-- FIPS 205, SLH-DSA-128s and -128f: n = 16 bytes, lg_w = 4 (w = 16) ⇒ len = 35. -/
theorem wotsLen_fips128 : wotsLen 16 4 = 35 := by decide

/-- SP 800-230 ipd, SLH-DSA-128-24: n = 16, lg_w = 2 (w = 4) ⇒ len = 68. -/
theorem wotsLen_sp128_24 : wotsLen 16 2 = 68 := by decide

/-- SP 800-230 ipd, SLH-DSA-192-24: n = 24, lg_w = 3 (w = 8) ⇒ len = 67. -/
theorem wotsLen_sp192_24 : wotsLen 24 3 = 67 := by decide

/-- SP 800-230 ipd, SLH-DSA-256-24: n = 32, lg_w = 2 (w = 4) ⇒ len = 133. -/
theorem wotsLen_sp256_24 : wotsLen 32 2 = 133 := by decide

/-- len1 for the standard FIPS sets (n=16, lg_w=4) equals 32. -/
theorem len1_fips128 : len1 16 4 = 32 := by decide

end SlhLean
