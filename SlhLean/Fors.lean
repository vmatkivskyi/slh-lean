/-
  FORS — Forest Of Random Subsets (FIPS 205 §8, Algorithm 16 `fors_pkFromSig`), in Lean 4 core,
  no Mathlib. FORS is the few-time signature at the bottom of SLH-DSA that signs the message digest.

  FORS is `k` independent Merkle trees, each of height `a`. The message selects one leaf index in
  each tree. The signature reveals, per tree t, the leaf's secret (so its value) and the auth path.
  Verification climbs each tree t to a root R_t (that is exactly `merkle_verify_correct`), then
  compresses all k roots into the FORS public key.

  Here — CORRECTNESS: honest signer ⇒ verification reconstructs the genuine FORS public key.
  It is k uses of `merkle_verify_correct` plus one compression. Unforgeability is separate.
-/

import SlhLean.MerkleTree

namespace SlhLean

variable {H : Type}

/-- FORS public key: compress the genuine roots of all k trees. `hsh t` is tree t's node hash,
    `leaf t` its leaf values, `a` the common tree height. Tree t's genuine root is
    `node (hsh t) (leaf t) a 0`. -/
def forsPk (compress : (Nat → H) → H) (hsh : Nat → H → H → H) (leaf : Nat → Nat → H) (a : Nat) : H :=
  compress (fun t => node (hsh t) (leaf t) a 0)

/-- **FORS verification correctness.** For every tree t a valid leaf index (`idx t < 2^a`), genuine
    leaf and genuine auth path ⇒ the verifier (climb each tree to its root, then compress the k
    roots) reconstructs exactly the genuine FORS public key. k applications of
    `merkle_verify_correct`, then compression. -/
theorem fors_verify_correct
    (compress : (Nat → H) → H) (hsh : Nat → H → H → H) (leaf : Nat → Nat → H)
    (a : Nat) (idx : Nat → Nat) (hidx : ∀ t, idx t < 2 ^ a) :
    compress (fun t => computeRoot (hsh t) a (idx t)
                (fun j => node (hsh t) (leaf t) j (sibPos (idx t / 2 ^ j)))
                (node (hsh t) (leaf t) 0 (idx t)))
      = forsPk compress hsh leaf a := by
  unfold forsPk
  have hroots :
      (fun t => computeRoot (hsh t) a (idx t)
          (fun j => node (hsh t) (leaf t) j (sibPos (idx t / 2 ^ j)))
          (node (hsh t) (leaf t) 0 (idx t)))
        = (fun t => node (hsh t) (leaf t) a 0) := by
    funext t
    exact merkle_verify_correct (hsh t) (leaf t) a (idx t) (hidx t)
  rw [hroots]

end SlhLean
