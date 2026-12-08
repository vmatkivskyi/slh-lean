/-
  FIPS 205 §4 / Alg. 4 `base_2b`, and the big-endian integer read `toInt`, as executable Lean.
  Written from the standard text, NOT transcribed from the C — C is the oracle it is checked against.

  `base_2b(X, b, out_len)` produces `out_len` integers, each in `[0, 2^b)`, by taking `b` bits at a
  time from the bit string of `X` **starting at the most significant bit** (FIPS 205 Alg. 4,
  confirmed verbatim against NIST.FIPS.205.pdf: `baseb[out] ← (total ≫ bits) mod 2^b`). This is
  the SINGLE definition that must serve both FORS indices (`b = a`, e.g. 12) and WOTS+ digits
  (`b = lg_w`, e.g. 4); the eventual WOTS checksum/antichain theorem must be stated about THIS
  function, so that the proved object is the one that runs. (Binding `Checksum.lean`'s abstract
  digit model `m : Nat → Nat` to `base2bFn` is the open follow-up.)

  Formulated here as a pure indexed value `base2bFn` (so that `base2bFn … < 2^b` is a genuine lemma,
  not prose), with the array `base2b` built from it.
-/
namespace SlhLean.Encoding

/-- The `i`-th bit of `X`, counting from the most significant bit of byte 0 (MSB-first). -/
@[inline] def bitAt (X : ByteArray) (i : Nat) : Nat := (X[i / 8]!.toNat >>> (7 - i % 8)) % 2

/-- Value of `b` bits of `X` read MSB-first starting at bit position `p`:
    `bit p · 2^(b-1) + bit (p+1) · 2^(b-2) + … + bit (p+b-1)`. -/
def bitsVal (X : ByteArray) (p : Nat) : Nat → Nat
  | 0     => 0
  | k + 1 => bitsVal X p k * 2 + bitAt X (p + k)

/-- The `o`-th base-2^b digit: `b` bits starting at bit `o·b`. -/
@[inline] def base2bFn (X : ByteArray) (b o : Nat) : Nat := bitsVal X (o * b) b

/-- FIPS 205 Alg. 4 `base_2b`: `out_len` integers in `[0, 2^b)`, `b` bits each, MSB-first. -/
def base2b (X : ByteArray) (b outLen : Nat) : Array Nat :=
  Array.ofFn (n := outLen) (fun o => base2bFn X b o.val)

/-- A single bit is `0` or `1`. -/
theorem bitAt_le_one (X : ByteArray) (i : Nat) : bitAt X i ≤ 1 := by
  unfold bitAt; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

/-- **The digit bound.** Every `b`-bit value is `< 2^b`. (So `base2bFn X b o < 2^b` for every `o`,
    which is exactly the `idx < 2^a` / `digit < w` needed by the FORS and WOTS frameworks.) -/
theorem bitsVal_lt (X : ByteArray) (p : Nat) : ∀ b, bitsVal X p b < 2 ^ b := by
  intro b
  induction b with
  | zero => exact Nat.one_pos
  | succ k ih =>
      have hb := bitAt_le_one X (p + k)
      simp only [bitsVal, Nat.pow_succ]
      omega

theorem base2bFn_lt (X : ByteArray) (b o : Nat) : base2bFn X b o < 2 ^ b := bitsVal_lt X (o * b) b

/-- WOTS+ digit bound: a base-2^4 digit is ≤ 15 (= w − 1). -/
theorem base2bFn_le15 (X : ByteArray) (o : Nat) : base2bFn X 4 o ≤ 15 := by
  have h := base2bFn_lt X 4 o
  have e : (2 : Nat) ^ 4 = 16 := rfl
  omega

/-- Big-endian integer from `n` bytes of `X` starting at `off` (FIPS 205 `toInt`). -/
def toInt (X : ByteArray) (off n : Nat) : Nat := Id.run do
  let mut t := 0
  for i in [0:n] do
    t := t * 256 + (X[off + i]!).toNat
  return t

end SlhLean.Encoding
