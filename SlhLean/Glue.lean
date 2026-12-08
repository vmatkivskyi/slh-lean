/-
  Gluing WOTS+ and the Merkle tree: one XMSS layer of the SLH-DSA verifier (FIPS 205 §6,
  Algorithm 10 `xmss_pkFromSig`), in Lean 4 core, no Mathlib.

  In XMSS each Merkle leaf is the compression of a WOTS+ public key. The verifier, over one layer:
    (1) recomputes the WOTS+ public key from the signature  (WotsVector.lean),
    (2) compresses it into a leaf value,
    (3) climbs the Merkle tree with the auth path to a root  (MerkleTree.lean).
  We glue the two correctness results into one: honest signer ⇒ the recomputed root is the genuine
  root. Correctness only; unforgeability is a separate, much harder direction.
-/

import SlhLean.WotsVector
import SlhLean.MerkleTree

namespace SlhLean

variable {H : Type}

/-- The Merkle leaf at index ℓ is the compression of that leaf's WOTS+ public key.
    `wotsHash ℓ` is the WOTS+ chain-hash family for leaf ℓ; `sk ℓ` its secret elements. -/
def leafOf (compress : (Nat → H) → H) (wotsHash : Nat → Nat → Nat → H → H)
    (sk : Nat → Nat → H) (w ℓ : Nat) : H :=
  compress (wotsPk (wotsHash ℓ) (sk ℓ) w)

/-- **One XMSS layer of the SLH-DSA verifier is correct.**
    Honest signer (genuine WOTS+ signature and genuine Merkle auth path), in-range message digits,
    and a valid leaf index (ℓ < 2^h) ⇒ the verifier — recompute the WOTS+ public key from the
    signature, compress it to a leaf, climb the tree — reconstructs exactly the genuine tree root. -/
theorem xmss_layer_correct
    (hsh : H → H → H) (compress : (Nat → H) → H)
    (wotsHash : Nat → Nat → Nat → H → H) (sk : Nat → Nat → H)
    (w h ℓ : Nat) (msg : Nat → Nat)
    (hmsg : ∀ j, msg j ≤ w - 1) (hℓ : ℓ < 2 ^ h) :
    computeRoot hsh h ℓ
        (fun k => node hsh (leafOf compress wotsHash sk w) k (sibPos (ℓ / 2 ^ k)))
        (compress (wotsPkFromSig (wotsHash ℓ) (wotsSig (wotsHash ℓ) (sk ℓ) msg) msg w))
      = node hsh (leafOf compress wotsHash sk w) h 0 := by
  -- step 1: the WOTS+ public key recomputed from the signature equals the genuine one
  have hpk : wotsPkFromSig (wotsHash ℓ) (wotsSig (wotsHash ℓ) (sk ℓ) msg) msg w
             = wotsPk (wotsHash ℓ) (sk ℓ) w :=
    wots_vector_correct_fun (wotsHash ℓ) (sk ℓ) w msg hmsg
  rw [hpk]
  -- step 2: the compressed genuine WOTS+ key is exactly `leafOf … ℓ = node … 0 ℓ`; climb to the root
  exact merkle_verify_correct hsh (leafOf compress wotsHash sk w) h ℓ hℓ

end SlhLean
