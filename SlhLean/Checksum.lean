/-
  The WOTS+ checksum (FIPS 205 §5, `wots_sign`/`wots_pkFromSig` checksum step), in Lean 4 core,
  no Mathlib. This is the first "hard half" module — the part the correctness skeleton abstracted
  away — and it carries a REAL theorem, not a recomputation.

  Why the checksum exists (the heart of WOTS+ unforgeability, deterministic, no probability):
  a WOTS+ chain can only be advanced forward (hashing), never rewound. So an attacker holding a
  signature on message digits `m` can forge a signature on `m'` only if every data digit does NOT
  decrease (`m i ≤ m' i`). The checksum C(m) = Σ (w−1−m i) is appended and itself signed with chains.
  The theorem below shows: if any data digit strictly increases, the checksum VALUE strictly
  decreases — so at least one checksum chain would have to be rewound, i.e. a preimage found.

  No ADRS, no concrete hash: this is pure arithmetic of the encoding. `#print axioms` must stay on
  the standard axioms only (we use `omega`, never `bv_decide`/`native_decide`, which would pull
  `Lean.ofReduceBool`).
-/

import SlhLean.Wots

namespace SlhLean

/-- Sum of `f 0 + f 1 + … + f (n−1)`. -/
def sum (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => sum f n + f n

/-- Monotonicity of `sum`: termwise ≤ gives ≤. (Hypotheses kept under `∀ n` so the induction can
    introduce the successor.) -/
theorem sum_le (f g : Nat → Nat) :
    ∀ n, (∀ i, i < n → f i ≤ g i) → sum f n ≤ sum g n := by
  intro n
  induction n with
  | zero => intro _; exact Nat.le_refl 0
  | succ k ih =>
      intro hle
      have h2 : f k ≤ g k := hle k (Nat.lt_succ_self k)
      have h1 : sum f k ≤ sum g k := ih (fun j hj => hle j (Nat.lt_succ_of_lt hj))
      simp only [sum]; omega

/-- Strict monotonicity of `sum`: termwise ≤ with one strict `<` gives a strict `<`. -/
theorem sum_lt (f g : Nat → Nat) :
    ∀ n, (∀ i, i < n → f i ≤ g i) → (∃ i, i < n ∧ f i < g i) → sum f n < sum g n := by
  intro n
  induction n with
  | zero => intro _ hstrict; rcases hstrict with ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
      intro hle hstrict
      rcases hstrict with ⟨i, hi, hfg⟩
      by_cases hik : i < k
      · have h1 : sum f k < sum g k := ih (fun j hj => hle j (Nat.lt_succ_of_lt hj)) ⟨i, hik, hfg⟩
        have h2 : f k ≤ g k := hle k (Nat.lt_succ_self k)
        simp only [sum]; omega
      · have hik' : i = k := by omega
        have hfgk : f k < g k := by rw [← hik']; exact hfg
        have h1 : sum f k ≤ sum g k := sum_le f g k (fun j hj => hle j (Nat.lt_succ_of_lt hj))
        simp only [sum]; omega

/-- Sum of a constant: `c + c + … + c` (n times) = n·c. -/
theorem sum_const (c n : Nat) : sum (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sum, Nat.zero_mul]
  | succ k ih => simp only [sum, ih, Nat.succ_mul]

/-- WOTS+ checksum value: C(m) = Σ_{i<len1} (w − 1 − m i). -/
def checksum (w : Nat) (m : Nat → Nat) (len1 : Nat) : Nat :=
  sum (fun i => w - 1 - m i) len1

/-- **Checksum fit bound.** C(m) ≤ len1·(w−1). Together with the parameter condition
    `len1·(w−1) < w^len2` (the reason len2 is chosen as it is) this gives C(m) < w^len2, so the
    base-w decomposition of the checksum into len2 digits is faithful and order-preserving. -/
theorem checksum_le (w : Nat) (m : Nat → Nat) (len1 : Nat) :
    checksum w m len1 ≤ len1 * (w - 1) := by
  unfold checksum
  have h1 : sum (fun i => w - 1 - m i) len1 ≤ sum (fun _ => w - 1) len1 :=
    sum_le _ _ len1 (fun i _ => Nat.sub_le (w - 1) (m i))
  rw [sum_const] at h1
  omega

/-- **Heart of WOTS+ (deterministic, no probability).** If no data digit decreases
    (`m i ≤ m' i`), the forged digits are valid (`m' i ≤ w−1`), and at least one data digit
    strictly increases, then the checksum VALUE strictly decreases. Advancing any data chain forces
    a checksum chain to be rewound — which needs a preimage. This is why the checksum stops forgery. -/
theorem checksum_strict_decrease
    (w len1 : Nat) (m m' : Nat → Nat)
    (hge : ∀ i, i < len1 → m i ≤ m' i)
    (hbound' : ∀ i, i < len1 → m' i ≤ w - 1)
    (hstrict : ∃ i, i < len1 ∧ m i < m' i) :
    checksum w m' len1 < checksum w m len1 :=
  -- Term proof with explicit subtraction lemmas: the former tactic proof pulled `Classical.choice`
  -- into everything built on it; this one depends only on `propext` and `Quot.sound`.
  sum_lt _ _ len1 (fun i hi => Nat.sub_le_sub_left (hge i hi) _)
    (match hstrict with
     | ⟨i, hi, hlt⟩ => ⟨i, hi, Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt (hbound' i hi)) hlt⟩)

/-- Contrapositive, the form a forgery argument uses: if the checksum value did NOT decrease while
    the forged data digits dominate the originals, then no data digit strictly increased — i.e.
    `m' = m` on the data part. -/
theorem no_data_increase_of_checksum_ge
    (w len1 : Nat) (m m' : Nat → Nat)
    (hge : ∀ i, i < len1 → m i ≤ m' i)
    (hbound' : ∀ i, i < len1 → m' i ≤ w - 1)
    (hcs : checksum w m len1 ≤ checksum w m' len1) :
    ∀ i, i < len1 → m i = m' i := by
  intro i hi
  have hle := hge i hi
  by_cases hlt : m i < m' i
  · exfalso
    have hcontra : checksum w m' len1 < checksum w m len1 :=
      checksum_strict_decrease w len1 m m' hge hbound' ⟨i, hi, hlt⟩
    omega
  · omega

/-! ### The parameter condition `len1·(w−1) < w^len2` holds for the FIPS 205 standard sets,
    stated through the MODEL's own `len1`/`len2`/`wval` (`Wots.lean`) — not hand-typed numbers —
    so a bug in those formulas breaks the build. Kernel `decide`, not `native_decide`. Here `len2`
    is the computed `ilog`-formula, so these also confirm that THREE base-w digits suffice.
    (w = 2^4 = 16; the three sets are n = 16/24/32 bytes at lg_w = 4.) -/

theorem bound_128 : len1 16 4 * (wval 4 - 1) < wval 4 ^ len2 16 4 := by decide
theorem bound_192 : len1 24 4 * (wval 4 - 1) < wval 4 ^ len2 24 4 := by decide
theorem bound_256 : len1 32 4 * (wval 4 - 1) < wval 4 ^ len2 32 4 := by decide

/-- The model's computed `len2` equals the FIPS 205 value 3 for each set. The inequalities above
    show three digits SUFFICE; these equalities show the `ilog`-formula gives the SAME number 3 that
    FIPS 205 fixes. (Together: a bug in the `len1`/`len2`/`ilog` formulas breaks the build.) -/
theorem len1_128 : len1 16 4 = 32 := by decide
theorem len1_192 : len1 24 4 = 48 := by decide
theorem len1_256 : len1 32 4 = 64 := by decide

theorem len2_128 : len2 16 4 = 3 := by decide
theorem len2_192 : len2 24 4 = 3 := by decide
theorem len2_256 : len2 32 4 = 3 := by decide

end SlhLean
