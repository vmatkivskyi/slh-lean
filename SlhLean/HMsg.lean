/-
  FIPS 205 §11.2.1 (SHA-2, Category 1) message hashing `H_msg` and the digest parse of
  Alg. 20 `slh_verify_internal` (the VERIFIER's algorithm; Alg. 19 is the signer), written
  FROM THE STANDARD TEXT as executable Lean.

  CONFIRMED VERBATIM against FIPS 205 (final, NIST.FIPS.205.pdf, Aug 2024):
  • §11.2.1: H_msg(R,PK.seed,PK.root,M) = MGF1-SHA-256(R ‖ PK.seed ‖ SHA-256(R ‖ PK.seed ‖ PK.root ‖ M), m).
  • Alg. 20 lines 8–13: digest ← H_msg(...); md = digest[0 : ⌈k·a/8⌉];
    idx_tree = toInt(next ⌈(h−h/d)/8⌉ B) mod 2^(h−h/d); idx_leaf = toInt(next ⌈(h/d)/8⌉ B) mod 2^(h/d).
    (Alg. 20 line 1 also rejects any SIG whose length ≠ (1 + k(1+a) + h + d·len)·n = 7856 B for 128s.)
  • Table 2, SLH-DSA-SHA2-128s: n=16, h=63, d=7, h'=9, a=12, k=14, lg_w=4, m=30
    ⇒ md 21 B, tree 7 B / 54 bits, leaf 2 B / 9 bits.
  C (`slh-bench`) agrees on every vector; MGF1 also matches an independent Python/hashlib impl.

  Pitfalls handled:
  • NO thash prefix reuse. Unlike F/H/T, `H_msg` is PLAIN SHA-256: after `PK.seed` there are NO
    zero bytes padding to 64. The seeded/precomputed state is not used here.
  • Masks. `idx_tree` reads `tree_bytes` bytes then keeps `h − h/d` bits; `idx_leaf` reads
    `leaf_bytes` bytes then keeps `h/d` bits. (Exercised on a crafted all-ones vector in the test.)
  • `base_2b` is the shared MSB-first function in `Encoding.lean` (`b = a` for FORS here).
-/
import SlhLean.Sha256
import SlhLean.Encoding

namespace SlhLean.HMsg

open SlhLean.Sha256 SlhLean.Encoding

/-- Big-endian `nbytes`-byte encoding of `v` (FIPS 205 `toByte`). -/
def toByte (nbytes v : Nat) : ByteArray :=
  ⟨((List.range nbytes).map (fun i => (v >>> ((nbytes - 1 - i) * 8)).toUInt8)).toArray⟩

/-- MGF1 with SHA-256 (RFC 2437): `len` bytes of `SHA256(seed ‖ toByte(ctr,4))` for ctr = 0,1,…,
    truncated. Counter is a 4-byte big-endian integer. -/
def mgf1 (seed : ByteArray) (len : Nat) : ByteArray := Id.run do
  let nBlocks := (len + 31) / 32          -- SHA-256 output is 32 bytes
  let mut out := ByteArray.empty
  for ctr in [0:nBlocks] do
    out := out ++ SlhLean.Sha256.hash (seed ++ toByte 4 ctr)
  return out.extract 0 len

/-- FIPS 205 §11.2.1 `H_msg(R, PK.seed, PK.root, M)` =
    `MGF1-SHA256( R ‖ PK.seed ‖ SHA256(R ‖ PK.seed ‖ PK.root ‖ M), m )`. -/
def hMsg (R pkSeed pkRoot M : ByteArray) (m : Nat) : ByteArray :=
  let inner := SlhLean.Sha256.hash (R ++ pkSeed ++ pkRoot ++ M)
  mgf1 (R ++ pkSeed ++ inner) m

/-- Digest-layout parameters (bytes/bits), per parameter set. For SLH-DSA-SHA2-128s:
    `md` = ⌈k·a/8⌉ = 21 B; `tree` = ⌈(h−h/d)/8⌉ = 7 B keeping 54 bits; `leaf` = ⌈(h/d)/8⌉ = 2 B
    keeping 9 bits; FORS: `a` = 12 bits × `k` = 14 indices. -/
structure Params where
  mdBytes : Nat
  treeBytes : Nat
  leafBytes : Nat
  treeBits : Nat
  leafBits : Nat
  a : Nat
  k : Nat

def p128s : Params := { mdBytes := 21, treeBytes := 7, leafBytes := 2, treeBits := 54, leafBits := 9, a := 12, k := 14 }

/-- FORS indices: `base_2b(md, a, k)` over the first `md_bytes` of the digest. -/
def forsIndices (P : Params) (dg : ByteArray) : Array Nat :=
  base2b (dg.extract 0 P.mdBytes) P.a P.k

/-- `idx_tree = toInt(dg[md .. md+tree]) mod 2^(h−h/d)`. -/
def idxTree (P : Params) (dg : ByteArray) : Nat :=
  toInt dg P.mdBytes P.treeBytes % 2 ^ P.treeBits

/-- `idx_leaf = toInt(dg[md+tree .. md+tree+leaf]) mod 2^(h/d)`. -/
def idxLeaf (P : Params) (dg : ByteArray) : Nat :=
  toInt dg (P.mdBytes + P.treeBytes) P.leafBytes % 2 ^ P.leafBits

end SlhLean.HMsg
