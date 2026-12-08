/-
  The WOTS+ chain (FIPS 205 §5, Algorithm 5 `chain`), formalised in Lean 4 core.
  No Mathlib. The hash is an abstract family `f : Nat → H → H`, where `f j` is the hash
  applied at absolute position `j` of the chain (in FIPS 205 the position is encoded in
  ADRS.hashAddress).

  We prove the structural property on which the CORRECTNESS of WOTS+ verification rests:
  continuing the chain from an intermediate point gives the same result as the whole chain.
  This does not depend on which hash is used inside.
-/

namespace SlhLean

variable {H : Type}

/-- `chain f x i s` — apply the hash s times in a row to x, starting at position i.
    Recursion on the last argument (the number of steps). -/
def chain (f : Nat → H → H) (x : H) (i : Nat) : Nat → H
  | 0     => x
  | s + 1 => f (i + s) (chain f x i s)

/-- Zero steps change nothing. -/
@[simp] theorem chain_zero (f : Nat → H → H) (x : H) (i : Nat) : chain f x i 0 = x := rfl

/-- One step. -/
theorem chain_one (f : Nat → H → H) (x : H) (i : Nat) : chain f x i 1 = f i x := by
  show f (i + 0) x = f i x
  rw [Nat.add_zero]

/-- **Chain composition (telescoping).** a+b steps from position i = b steps from the point
    the first a steps reach (which sits at position i+a). Proved by induction on b, WITHOUT any
    assumption on f — a purely structural property. -/
theorem chain_comp (f : Nat → H → H) (x : H) (i a : Nat) :
    ∀ b, chain f x i (a + b) = chain f (chain f x i a) (i + a) b := by
  intro b
  induction b with
  | zero => rfl
  | succ b ih =>
      -- a + (b+1) = (a+b)+1; both chains unfold by one step
      show f (i + (a + b)) (chain f x i (a + b))
         = f (i + a + b) (chain f (chain f x i a) (i + a) b)
      rw [ih, Nat.add_assoc]

/-- **Correctness of verifying a single WOTS+ chain.**
    sk — the secret element; for a message digit m (0 ≤ m ≤ w−1):
      signature       = chain f sk 0 m          (chain of m steps),
      public element  = chain f sk 0 (w−1)       (full chain).
    Verification extends the chain from the signature by the remaining (w−1−m) steps from
    position m and MUST obtain exactly the public element. Follows from composition. -/
theorem wots_chain_verify (f : Nat → H → H) (sk : H) (w m : Nat) (hm : m ≤ w - 1) :
    chain f (chain f sk 0 m) m (w - 1 - m) = chain f sk 0 (w - 1) := by
  have h := chain_comp f sk 0 m (w - 1 - m)
  rw [Nat.zero_add] at h                 -- (0 + m) → m at the extension position
  rw [Nat.add_sub_cancel' hm] at h       -- m + (w−1−m) → w−1 in the step count
  exact h.symm

/-- The flip side of the same coin: when the digit is at its maximum (m = w−1) the signature
    already equals the public element — verification extends it by zero steps. -/
theorem wots_chain_verify_top (f : Nat → H → H) (sk : H) (w : Nat) :
    chain f (chain f sk 0 (w - 1)) (w - 1) 0 = chain f sk 0 (w - 1) := rfl

end SlhLean
