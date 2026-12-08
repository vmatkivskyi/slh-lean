/-
  The full WOTS+ one-time public key (FIPS 205 §5, Algorithms 6–8: wots_pkGen / wots_sign /
  wots_pkFromSig), formalised in Lean 4 core, no Mathlib. Builds on `WotsChain.lean`.

  WOTS+ is `len` parallel chains. For chunk j:
    sk j        — the secret element;
    pk j        = the full chain of (w−1) steps;
    sig j       = the chain of (msg j) steps (msg j is the j-th base-w message digit);
    verification extends sig j by the remaining (w−1 − msg j) steps and must yield pk j.
  The hash for chunk j is `f j : Nat → H → H` (in FIPS 205 the chunk index lives in ADRS.chainAddress).

  Here — CORRECTNESS: an honest signer ⇒ verification reconstructs the whole public key.
  Unforgeability relies on the WOTS+ checksum and on the hash's preimage resistance — a SEPARATE,
  much harder direction, not present here.
-/

import SlhLean.WotsChain

namespace SlhLean

variable {H : Type}

/-- Public element of chunk j: the full chain of (w−1) steps. -/
def wotsPk (f : Nat → Nat → H → H) (sk : Nat → H) (w j : Nat) : H :=
  chain (f j) (sk j) 0 (w - 1)

/-- Signature of chunk j: the chain of (msg j) steps. -/
def wotsSig (f : Nat → Nat → H → H) (sk : Nat → H) (msg : Nat → Nat) (j : Nat) : H :=
  chain (f j) (sk j) 0 (msg j)

/-- Public element of chunk j recomputed by verification: extend the signature by the rest. -/
def wotsPkFromSig (f : Nat → Nat → H → H) (sig : Nat → H) (msg : Nat → Nat) (w j : Nat) : H :=
  chain (f j) (sig j) (msg j) (w - 1 - msg j)

/-- **Per-chunk WOTS+ correctness.** If the digit is in range (msg j ≤ w−1), verification
    recomputes exactly the public element. A direct application of `wots_chain_verify`. -/
theorem wots_chunk_correct
    (f : Nat → Nat → H → H) (sk : Nat → H) (w : Nat) (msg : Nat → Nat)
    (j : Nat) (hj : msg j ≤ w - 1) :
    wotsPkFromSig f (wotsSig f sk msg) msg w j = wotsPk f sk w j :=
  wots_chain_verify (f j) (sk j) w (msg j) hj

/-- **Whole-vector WOTS+ correctness.** If EVERY digit is in range, verification reconstructs
    the whole public key componentwise. -/
theorem wots_vector_correct
    (f : Nat → Nat → H → H) (sk : Nat → H) (w : Nat) (msg : Nat → Nat)
    (hmsg : ∀ j, msg j ≤ w - 1) :
    ∀ j, wotsPkFromSig f (wotsSig f sk msg) msg w j = wotsPk f sk w j :=
  fun j => wots_chunk_correct f sk w msg j (hmsg j)

/-- The same fact as an equality of functions (the whole public key as one object). -/
theorem wots_vector_correct_fun
    (f : Nat → Nat → H → H) (sk : Nat → H) (w : Nat) (msg : Nat → Nat)
    (hmsg : ∀ j, msg j ≤ w - 1) :
    wotsPkFromSig f (wotsSig f sk msg) msg w = wotsPk f sk w :=
  funext (fun j => wots_chunk_correct f sk w msg j (hmsg j))

/-- **The verifier function on a GIVEN signature.** `wotsPkFromSig f sig msg w` is exactly what the
    executable verifier runs on the signature `sig` it is handed. If that signature is honest
    (`hsig`: each element is the model signer's chain) and every digit is in range, it recomputes
    the genuine public key. Honesty of a particular C signature is NOT proved here — the test checks
    it. -/
theorem wots_vector_correct_sig
    (f : Nat → Nat → H → H) (sk : Nat → H) (w : Nat) (msg : Nat → Nat) (sig : Nat → H)
    (hmsg : ∀ j, msg j ≤ w - 1) (hsig : ∀ j, sig j = wotsSig f sk msg j) :
    wotsPkFromSig f sig msg w = wotsPk f sk w := by
  have : sig = wotsSig f sk msg := funext hsig
  rw [this]; exact wots_vector_correct_fun f sk w msg hmsg

/-- Boundary case: at the maximal digit (msg j = w−1) the chunk's signature already equals the
    public element — verification extends it by zero steps. -/
theorem wots_chunk_top
    (f : Nat → Nat → H → H) (sk : Nat → H) (msg : Nat → Nat) (w j : Nat) (hj : msg j = w - 1) :
    wotsSig f sk msg j = wotsPk f sk w j := by
  unfold wotsSig wotsPk
  rw [hj]

end SlhLean
