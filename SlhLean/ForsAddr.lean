/-
  FORS verification correctness over the ADDRESSED Merkle framework (`SlhLean.Addr`), FIPS 205
  §8 Alg. 17 `fors_pkFromSig`. This is the version that the REAL SLH-DSA verifier instantiates:
  the node hash takes an address (`hsh : Adrs → H → H → H`) and each tree `t` gets its own address
  builder `mk t : Nat → Nat → Adrs` (carrying the FORS global leaf index, with the Merkle tree
  position kept local). Mirrors the non-addressed `Fors.fors_verify_correct` exactly: k uses of
  `merkle_verify_correct`, then one compression.
-/
import SlhLean.MerkleAddr

namespace SlhLean.Addr

variable {H : Type} {Adrs : Type}

/-- FORS public key: compress the genuine roots of all k trees. Tree t's genuine root is
    `node hsh (mk t) (leaf t) a 0`. -/
def forsPkAddr (compress : (Nat → H) → H) (hsh : Adrs → H → H → H)
    (mk : Nat → Nat → Nat → Adrs) (leaf : Nat → Nat → H) (a : Nat) : H :=
  compress (fun t => node hsh (mk t) (leaf t) a 0)

/-- **The FORS verifier as a function of the SIGNATURE.** This is EXACTLY what the executable runs
    (`test/ForsTest.lean` defines its `forsPk` as this): climb each tree t with the signature's
    leaf value `leafVal t` and auth path `auth t`, then compress. Nothing here assumes the signature
    is honest — `leafVal`/`auth` are whatever the verifier is handed. -/
def forsPkFromSig (compress : (Nat → H) → H) (hsh : Adrs → H → H → H)
    (mk : Nat → Nat → Nat → Adrs) (a : Nat) (idx : Nat → Nat)
    (leafVal : Nat → H) (auth : Nat → Nat → H) : H :=
  compress (fun t => computeRoot hsh (mk t) a 0 (idx t) (auth t) (leafVal t))

/-- **FORS verification correctness (addressed), stated about `forsPkFromSig` itself.** IF the
    signature is honest — its per-tree leaf value is the genuine leaf (`hleaf`) and its auth path is
    the genuine siblings (`hauth`) — and every index is valid (`hidx`), THEN the verifier function
    reconstructs exactly the genuine FORS public key. The honesty of a particular C signature is
    NOT proved here (that needs a signer model); it is what the differential test exercises. -/
theorem forsPkFromSig_correct
    (compress : (Nat → H) → H) (hsh : Adrs → H → H → H)
    (mk : Nat → Nat → Nat → Adrs) (leaf : Nat → Nat → H)
    (a : Nat) (idx : Nat → Nat) (leafVal : Nat → H) (auth : Nat → Nat → H)
    (hidx : ∀ t, idx t < 2 ^ a)
    (hleaf : ∀ t, leafVal t = node hsh (mk t) (leaf t) 0 (idx t))
    (hauth : ∀ t, auth t = fun j => node hsh (mk t) (leaf t) j (sibPos (idx t / 2 ^ j))) :
    forsPkFromSig compress hsh mk a idx leafVal auth = forsPkAddr compress hsh mk leaf a := by
  unfold forsPkFromSig forsPkAddr
  congr 1
  funext t
  rw [hleaf t, hauth t]
  exact merkle_verify_correct hsh (mk t) (leaf t) a (idx t) (hidx t)

end SlhLean.Addr
