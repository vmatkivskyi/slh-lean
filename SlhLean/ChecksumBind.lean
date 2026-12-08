/-
  The WOTS+ antichain theorem, stated about the EXECUTABLE digit function `wotsMsgP` (data digits
  ‖ checksum digits, both read by `base2bFn`, the checksum encoded by `beA` with the FIPS 205 shift).

  Claim: if two messages differ in at least one data digit, the full digit vector of the second
  cannot dominate the first coordinatewise — some digit of the second is strictly smaller. A WOTS+
  chain can only be advanced, so forging the second from a signature of the first needs at least
  one chain to be rewound, i.e. a preimage of the hash. (The reduction to preimage resistance is NOT
  here; this is the deterministic combinatorial core.)

  Proof: data dominance with one strict digit ⇒ the checksum VALUE strictly drops
  (`checksum_strict_decrease`). On the other side, the checksum digits are the base-w digits of that
  value: the Horner sum of the `len2` digits read by `base2bFn` from `beA csumBytes (csum ≪ shift)` is
  exactly `csum` — PROVIDED `csum < w^len2`, which is where the parameter condition
  `len1·(w−1) < w^len2` (the last conjunct of `Valid`) is consumed. Horner is monotone in the digits,
  so checksum-digit dominance would force the value not to drop. Contradiction.
-/
import SlhLean.Verify

namespace SlhLean.ChecksumBind

open SlhLean SlhLean.Inst SlhLean.Encoding SlhLean.Verify

/-! ### Bytes and bits of the big-endian encoding `beA`. -/

theorem beA_size (n v : Nat) : (beA n v).size = n := by
  simp [beA, ByteArray.size]

theorem beA_get (n v i : Nat) (hi : i < n) : (beA n v)[i]!.toNat = (v >>> ((n - 1 - i) * 8)) % 256 := by
  have hs : i < (beA n v).size := by rw [beA_size]; exact hi
  rw [getElem!_pos (beA n v) i hs]
  simp [beA, ByteArray.getElem_eq_getElem_data]

/-- Taking a byte (`% 256`) does not change bit `t < 8`. -/
theorem mod256_bit (y t : Nat) (ht : t < 8) : (y % 256) / 2 ^ t % 2 = y / 2 ^ t % 2 := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> simp only [Nat.pow_succ, Nat.pow_zero] <;> omega

/-- Bit `i` (MSB-first) of the `n`-byte big-endian encoding of `v` is bit `8n−1−i` of `v`. -/
theorem bitAt_beA (n v i : Nat) (hi : i < 8 * n) : bitAt (beA n v) i = v / 2 ^ (8 * n - 1 - i) % 2 := by
  unfold bitAt
  rw [beA_get n v (i / 8) (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      mod256_bit _ _ (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have : (n - 1 - i / 8) * 8 + (7 - i % 8) = 8 * n - 1 - i := by omega
  rw [this]

/-- **The first `k` bits of `beA n v` are `v / 2^(8n−k)`** (for `v < 2^(8n)`). -/
theorem bitsVal_beA (n v : Nat) (hv : v < 2 ^ (8 * n)) :
    ∀ k, k ≤ 8 * n → bitsVal (beA n v) 0 k = v / 2 ^ (8 * n - k) := by
  intro k
  induction k with
  | zero => intro _; simp only [bitsVal, Nat.sub_zero]; exact (Nat.div_eq_of_lt hv).symm
  | succ k ih =>
      intro hk
      simp only [bitsVal]
      rw [ih (by omega), Nat.zero_add, bitAt_beA n v k (by omega)]
      have e : 8 * n - k = (8 * n - 1 - k) + 1 := by omega
      have e2 : 8 * n - (k + 1) = 8 * n - 1 - k := by omega
      rw [e, e2, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have := Nat.div_add_mod (v / 2 ^ (8 * n - 1 - k)) 2
      omega

/-! ### Horner sum of base-2^b digits. -/

/-- `bitsVal` splits: `k + b` bits = the first `k` bits shifted by `b`, plus the next `b` bits. -/
theorem bitsVal_append (X : ByteArray) (p k : Nat) :
    ∀ b, bitsVal X p (k + b) = bitsVal X p k * 2 ^ b + bitsVal X (p + k) b := by
  intro b
  induction b with
  | zero => simp [bitsVal]
  | succ b ih =>
      show bitsVal X p (k + b) * 2 + bitAt X (p + (k + b))
          = bitsVal X p k * 2 ^ (b + 1) + (bitsVal X (p + k) b * 2 + bitAt X (p + k + b))
      rw [ih, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc p k b, Nat.add_assoc]

/-- Horner value of the digits `d 0, …, d (L−1)` in base `w` (most significant first). -/
def horner (w : Nat) (d : Nat → Nat) : Nat → Nat
  | 0     => 0
  | L + 1 => horner w d L * w + d L

/-- Horner is monotone in the digits. -/
theorem horner_mono (w : Nat) (d d' : Nat → Nat) :
    ∀ L, (∀ j, j < L → d j ≤ d' j) → horner w d L ≤ horner w d' L := by
  intro L
  induction L with
  | zero => intro _; exact Nat.le_refl 0
  | succ L ih =>
      intro h
      simp only [horner]
      exact Nat.add_le_add (Nat.mul_le_mul_right w (ih (fun j hj => h j (by omega)))) (h L (by omega))

/-- **The `L` digits `base2bFn X b 0 … (L−1)`, read back by Horner in base `2^b`, are the first `L·b`
    bits of `X`.** -/
theorem horner_base2b (X : ByteArray) (b : Nat) :
    ∀ L, horner (2 ^ b) (fun j => base2bFn X b j) L = bitsVal X 0 (L * b) := by
  intro L
  induction L with
  | zero => simp [horner, bitsVal]
  | succ L ih =>
      simp only [horner]
      rw [ih, Nat.succ_mul, bitsVal_append X 0 (L * b) b, Nat.zero_add]
      rfl

/-! ### The checksum digits of the executable encode exactly the checksum value. -/

theorem w_eq (P : Params) : P.w = 2 ^ P.lgw := rfl

/-- `8·csumBytes = len2·lg_w + shift` (the FIPS 205 left shift pads to whole bytes). -/
theorem csum_bits (P : Params) : 8 * P.csumBytes = P.len2 * P.lgw + P.csumShift := by
  unfold Params.csumBytes Params.csumShift
  omega

/-- Under the parameter condition the checksum value fits in `len2` digits. -/
theorem csum_lt (P : Params) (hbound : P.len1 * (P.w - 1) < P.w ^ P.len2) (a : ByteArray) :
    wotsChecksumVal P a < 2 ^ (P.len2 * P.lgw) := by
  have h1 := checksum_le P.w (fun i => base2bFn a P.lgw i) P.len1
  have h2 : P.w ^ P.len2 = 2 ^ (P.len2 * P.lgw) := by
    rw [w_eq, ← Nat.pow_mul, Nat.mul_comm]
  unfold wotsChecksumVal
  omega

/-- **The `len2` checksum digits that `wotsMsgP` reads, combined by Horner in base `w`, equal the
    checksum value.** This is the binding of the abstract value-level argument to `base2bFn`/`beA`. -/
theorem horner_checksum_digits (P : Params) (hbound : P.len1 * (P.w - 1) < P.w ^ P.len2) (a : ByteArray) :
    horner P.w (fun t => base2bFn (wotsChecksumField P a) P.lgw t) P.len2 = wotsChecksumVal P a := by
  have hc := csum_lt P hbound a
  have hbits := csum_bits P
  have hpos : 0 < 2 ^ P.csumShift := Nat.pow_pos (by decide)
  have hv : wotsChecksumVal P a <<< P.csumShift < 2 ^ (8 * P.csumBytes) := by
    rw [Nat.shiftLeft_eq, hbits, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hc hpos
  rw [w_eq, horner_base2b]
  unfold wotsChecksumField
  rw [bitsVal_beA _ _ hv _ (by omega)]
  have : 8 * P.csumBytes - P.len2 * P.lgw = P.csumShift := by omega
  rw [this, Nat.shiftLeft_eq, Nat.mul_div_cancel _ hpos]

/-! ### The antichain theorem. -/

theorem len_eq (P : Params) : P.len = P.len1 + P.len2 := rfl

/-- A data position of the digit vector is the message digit. -/
theorem wotsMsgP_data (P : Params) (a c : ByteArray) (j : Nat) (h : j < P.len1) :
    wotsMsgP P a c j = base2bFn a P.lgw j := by
  unfold wotsMsgP; rw [if_pos h]

/-- Position `len1 + t` of the digit vector is checksum digit `t`. -/
theorem wotsMsgP_csum (P : Params) (a c : ByteArray) (t : Nat) :
    wotsMsgP P a c (P.len1 + t) = base2bFn c P.lgw t := by
  unfold wotsMsgP; rw [if_neg (Nat.not_lt_of_le (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]

/-- **WOTS+ antichain (about the executable digit function).** If two messages differ in at least
    one data digit, the full WOTS+ digit vector of `a'` does NOT dominate that of `a` coordinatewise.
    Consumes only the parameter condition `len1·(w−1) < w^len2`. -/
theorem wots_digits_not_dominated (P : Params) (hbound : P.len1 * (P.w - 1) < P.w ^ P.len2)
    (a a' : ByteArray) (hdiff : ∃ i, i < P.len1 ∧ base2bFn a P.lgw i ≠ base2bFn a' P.lgw i) :
    ¬ (∀ j, j < P.len →
        wotsMsgP P a (wotsChecksumField P a) j ≤ wotsMsgP P a' (wotsChecksumField P a') j) := by
  intro H
  -- data part: a ≤ a' digitwise, with one strict digit ⇒ the checksum value strictly drops
  have hdata : ∀ i, i < P.len1 → base2bFn a P.lgw i ≤ base2bFn a' P.lgw i := fun i hi => by
    have h := H i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
    rwa [wotsMsgP_data P a _ i hi, wotsMsgP_data P a' _ i hi] at h
  have hb' : ∀ i, i < P.len1 → base2bFn a' P.lgw i ≤ P.w - 1 := fun i _ =>
    Nat.le_sub_one_of_lt (base2bFn_lt a' P.lgw i)
  obtain ⟨i, hi, hne⟩ := hdiff
  have hlt : base2bFn a P.lgw i < base2bFn a' P.lgw i := Nat.lt_of_le_of_ne (hdata i hi) hne
  have hdrop : wotsChecksumVal P a' < wotsChecksumVal P a :=
    checksum_strict_decrease P.w P.len1 _ _ hdata hb' ⟨i, hi, hlt⟩
  -- checksum part: a ≤ a' on the len2 checksum digits ⇒ the checksum value does not drop
  have hcs : ∀ t, t < P.len2 →
      base2bFn (wotsChecksumField P a) P.lgw t ≤ base2bFn (wotsChecksumField P a') P.lgw t := fun t ht => by
    have h := H (P.len1 + t) (Nat.add_lt_add_left ht _)
    rwa [wotsMsgP_csum, wotsMsgP_csum] at h
  have hmono := horner_mono P.w _ _ P.len2 hcs
  rw [horner_checksum_digits P hbound a, horner_checksum_digits P hbound a'] at hmono
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hdrop hmono)

/-- The same, in the form a forgery argument uses: some digit of `a'` is STRICTLY smaller than the
    corresponding digit of `a` (that chain would have to be rewound). -/
theorem wots_digits_rewind (P : Params) (hbound : P.len1 * (P.w - 1) < P.w ^ P.len2)
    (a a' : ByteArray) (hdiff : ∃ i, i < P.len1 ∧ base2bFn a P.lgw i ≠ base2bFn a' P.lgw i) :
    ∃ j, j < P.len ∧
      wotsMsgP P a' (wotsChecksumField P a') j < wotsMsgP P a (wotsChecksumField P a) j := by
  have h := wots_digits_not_dominated P hbound a a' hdiff
  -- bounded existential over `Nat` is decidable, so no classical choice is needed
  exact Decidable.byContradiction fun hn => h fun j hj => Nat.le_of_not_lt fun hlt => hn ⟨j, hj, hlt⟩

/-- For SLH-DSA-SHA2-128s: the parameter condition is part of `Valid`. -/
theorem wots_digits_rewind_128s (a a' : ByteArray)
    (hdiff : ∃ i, i < p128s.len1 ∧ base2bFn a p128s.lgw i ≠ base2bFn a' p128s.lgw i) :
    ∃ j, j < p128s.len ∧
      wotsMsgP p128s a' (wotsChecksumField p128s a') j < wotsMsgP p128s a (wotsChecksumField p128s a) j :=
  wots_digits_rewind p128s p128s_valid.2.2.2.2.2 a a' hdiff

end SlhLean.ChecksumBind
