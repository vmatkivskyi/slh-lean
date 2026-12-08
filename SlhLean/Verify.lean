/-
  The SLH-DSA internal verifier (FIPS 205 Alg. 20), PARAMETRIC in the parameter set and the hash
  family, built entirely from the proved layers. `slhVerifyInternal` / `slhVerify` are the
  SHA2-128s entry points. ALL verifier code is here; tests only feed bytes and compare the Bool.

  Structure:
  • Derived quantities (len1, len2, len, m-check, sig length, shifts) are FUNCTIONS of the base
    fields. The base still has the redundancy the standard's table has — `h`, `d`, `h′` are related
    and `m` is determined by the rest — so an instance with a wrong `m` IS constructible; it simply
    fails `Valid`. `Valid` is where consistency is asserted (and `decide`-discharged per set).
  • Hashes `F`/`H`/`T`/`H_msg` live in their own `Hashes` (so 192/256 swap SHA-512 in).
  • `slhVerifyInternal = verifyFields ∘ parseSig`. `parseSig` is the ONLY place signature offsets
    are computed; the parsed fields are INDEX FUNCTIONS (no stored indices — `verifyFields` derives
    `idx_tree`/`idx_leaf`/FORS indices from the digest itself, so an honesty hypothesis cannot slip
    in convenient indices).
-/
import SlhLean.Instantiate
import SlhLean.ForsAddr
import SlhLean.WotsVector
import SlhLean.HMsg
import SlhLean.Wots
import SlhLean.Checksum

namespace SlhLean.Verify

open SlhLean SlhLean.Inst SlhLean.Addr SlhLean.HMsg SlhLean.Encoding

/-- Base parameter fields (as in the standard's table; redundant by design — see header). -/
structure Params where
  n : Nat
  h : Nat
  d : Nat
  hp : Nat
  a : Nat
  k : Nat
  lgw : Nat
  m : Nat

namespace Params
variable (P : Params)
def w : Nat := SlhLean.wval P.lgw
def len1 : Nat := SlhLean.len1 P.n P.lgw
def len2 : Nat := SlhLean.len2 P.n P.lgw
def len : Nat := SlhLean.wotsLen P.n P.lgw
def mdBytes : Nat := (P.k * P.a + 7) / 8
def treeBits : Nat := P.h - P.hp
def treeBytes : Nat := (P.treeBits + 7) / 8
def leafBytes : Nat := (P.hp + 7) / 8
def forsBytes : Nat := P.k * (P.a + 1) * P.n
def xmssBytes : Nat := (P.len + P.hp) * P.n
def sigBytes : Nat := P.n + P.forsBytes + P.d * P.xmssBytes
def csumShift : Nat := (8 - (P.len2 * P.lgw) % 8) % 8
def csumBytes : Nat := (P.len2 * P.lgw + 7) / 8

/-- Parameter-set consistency. Conjuncts and their use:
    • `h = d·h′` — the hypertree has exactly `d` layers of height `h′` (index decomposition);
    • `m = mdBytes+treeBytes+leafBytes` — the digest parse consumes exactly the `m` bytes;
    • `0 < d`, `0 < h′`, `0 < lgw` — nonempty loops / `w ≥ 2`;
    • `len1·(w−1) < w^len2` — NOT needed for verification correctness (signer and verifier read the
      SAME digits for any `len2`); reserved for the WOTS+ antichain (unforgeability). Kept here so
      each set is checked once; theorem A will state which conjuncts it actually consumes. -/
def Valid : Prop :=
  P.h = P.d * P.hp ∧
  P.m = P.mdBytes + P.treeBytes + P.leafBytes ∧
  0 < P.d ∧ 0 < P.hp ∧ 0 < P.lgw ∧
  P.len1 * (P.w - 1) < P.w ^ P.len2
end Params

/-- Tweakable hashes, separated from the numbers (SHA-256 for cat.1, SHA-512 for cat.3/5). -/
structure Hashes where
  F : ByteArray → ByteArray → ByteArray → ByteArray
  H : ByteArray → ByteArray → ByteArray → ByteArray → ByteArray
  T : ByteArray → ByteArray → ByteArray → ByteArray
  HM : ByteArray → ByteArray → ByteArray → ByteArray → Nat → ByteArray

/-- The parsed signature as INDEX FUNCTIONS (no stored indices). -/
structure Fields where
  R : ByteArray
  forsSk : Nat → ByteArray          -- FORS tree t → secret
  forsAuth : Nat → Nat → ByteArray  -- FORS tree t, level j → sibling
  wotsSig : Nat → Nat → ByteArray   -- HT layer j, WOTS chain i → element
  xmssAuth : Nat → Nat → ByteArray  -- HT layer j, XMSS level z → sibling
  deriving Inhabited

def p128s : Params := { n := 16, h := 63, d := 7, hp := 9, a := 12, k := 14, lgw := 4, m := 30 }
theorem p128s_valid : p128s.Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- SP 800-230 ipd Table 1 (a DRAFT): d = 1, so the tree-number field of the digest is 0 bytes long. -/
def p128_24 : Params := { n := 16, h := 22, d := 1, hp := 22, a := 24, k := 6, lgw := 2, m := 21 }
theorem p128_24_valid : p128_24.Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

def sha256H : Hashes :=
  { F := slhF, H := slhH, T := slhT, HM := fun R ps pr msg ln => hMsg R ps pr msg ln }

/-- `f 0 ‖ f 1 ‖ … ‖ f (k−1)`, as a structural recursion (so proofs can induct on `k`). Byte-for-byte
    the same as the former `for t in [0:k] do b := b ++ f t` loop starting from `empty`. -/
def concatUpTo (f : Nat → ByteArray) : Nat → ByteArray
  | 0     => ByteArray.empty
  | k + 1 => concatUpTo f k ++ f k

/-- Only the first `k` values matter. -/
theorem concatUpTo_congr (f g : Nat → ByteArray) :
    ∀ k, (∀ t, t < k → f t = g t) → concatUpTo f k = concatUpTo g k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro h
      simp only [concatUpTo]
      rw [ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h k (Nat.lt_succ_self k)]

section
variable (P : Params) (Hsh : Hashes)

/-- **The only place signature offsets live.** `none` iff the length is wrong. -/
def parseSig (sig : ByteArray) : Option Fields :=
  if sig.size ≠ P.sigBytes then none
  else
    let fblk := fun t => P.n + t * (P.a + 1) * P.n
    let lbase := fun j => P.n + P.forsBytes + j * P.xmssBytes
    some {
      R := sig.extract 0 P.n,
      forsSk := fun t => sig.extract (fblk t) (fblk t + P.n),
      forsAuth := fun t j => sig.extract (fblk t + (j + 1) * P.n) (fblk t + (j + 2) * P.n),
      wotsSig := fun j i => sig.extract (lbase j + i * P.n) (lbase j + i * P.n + P.n),
      xmssAuth := fun j z =>
        sig.extract (lbase j + P.len * P.n + z * P.n) (lbase j + P.len * P.n + z * P.n + P.n) }

/-! ### Reconstruction over fields (indices derived from the digest, not from the fields). -/

def forsMk (idxTree idxLeaf t level pos : Nat) : ByteArray :=
  beA 1 0 ++ beA 8 idxTree ++ beA 1 3 ++ beA 4 idxLeaf ++ beA 4 level ++ beA 4 ((t <<< (P.a - level)) + pos)
def forsRootsAdrs (idxTree idxLeaf : Nat) : ByteArray :=
  beA 1 0 ++ beA 8 idxTree ++ beA 1 4 ++ beA 4 idxLeaf ++ beA 8 0

def forsPkVerify (pkSeed dg : ByteArray) (idxTree idxLeaf : Nat)
    (forsSk : Nat → ByteArray) (forsAuth : Nat → Nat → ByteArray) : ByteArray :=
  let idxFn := fun t => base2bFn dg P.a t
  let leafVal := fun t => Hsh.F pkSeed (forsMk P idxTree idxLeaf t 0 (idxFn t)) (forsSk t)
  let compress := fun roots => Hsh.T pkSeed (forsRootsAdrs idxTree idxLeaf) (concatUpTo roots P.k)
  forsPkFromSig compress (Hsh.H pkSeed) (forsMk P idxTree idxLeaf) P.a idxFn leafVal forsAuth

/-- WOTS+ checksum value of a message (FIPS 205 Alg. 7/8): `Σ_{i<len1} (w − 1 − digit i)`, via the SAME
    `checksum` the antichain theorem is about (`Checksum.lean`); same order of additions as the former
    loop, so byte-identical. -/
def wotsChecksumVal (msgVal : ByteArray) : Nat :=
  checksum P.w (fun i => base2bFn msgVal P.lgw i) P.len1

def wotsChecksumField (msgVal : ByteArray) : ByteArray :=
  beA P.csumBytes (wotsChecksumVal P msgVal <<< P.csumShift)

def wotsMsgP (dataSrc csumSrc : ByteArray) (j : Nat) : Nat :=
  if j < P.len1 then base2bFn dataSrc P.lgw j else base2bFn csumSrc P.lgw (j - P.len1)

def wotsLeaf (pkSeed : ByteArray) (layer tree keypair : Nat)
    (wotsSigElem : Nat → ByteArray) (msgVal : ByteArray) : ByteArray :=
  let f := fun c pos x => Hsh.F pkSeed (wotsAdrs layer tree keypair c pos) x
  let msg := wotsMsgP P msgVal (wotsChecksumField P msgVal)
  Hsh.T pkSeed (wotsPkAdrs layer tree keypair) (concatUpTo (wotsPkFromSig f wotsSigElem msg P.w) P.len)

def xmssMk (layer tree level pos : Nat) : ByteArray :=
  beA 1 layer ++ beA 8 tree ++ beA 1 2 ++ beA 4 0 ++ beA 4 level ++ beA 4 pos

def xmssRoot (pkSeed : ByteArray) (layer tree leaf : Nat)
    (wotsSigElem xmssAuthElem : Nat → ByteArray) (msgVal : ByteArray) : ByteArray :=
  let leafVal := wotsLeaf P Hsh pkSeed layer tree leaf wotsSigElem msgVal
  computeRoot (Hsh.H pkSeed) (xmssMk layer tree) P.hp 0 leaf xmssAuthElem leafVal

def layerLeaf (idxTree idxLeaf j : Nat) : Nat :=
  if j = 0 then idxLeaf else (idxTree >>> ((j - 1) * P.hp)) % (2 ^ P.hp)
def layerTree (idxTree j : Nat) : Nat := idxTree >>> (j * P.hp)

/-- The node after the first `j` hypertree layers (layer 0 signs the FORS pk). Structural recursion
    so the layer induction of theorem A attaches to it directly. -/
def htRootRec (pkSeed : ByteArray) (idxTree idxLeaf : Nat) (pkFors : ByteArray)
    (wotsSigOf xmssAuthOf : Nat → Nat → ByteArray) : Nat → ByteArray
  | 0     => pkFors
  | j + 1 => xmssRoot P Hsh pkSeed j (layerTree P idxTree j) (layerLeaf P idxTree idxLeaf j)
               (wotsSigOf j) (xmssAuthOf j) (htRootRec pkSeed idxTree idxLeaf pkFors wotsSigOf xmssAuthOf j)

def htRoot (pkSeed : ByteArray) (idxTree idxLeaf : Nat) (pkFors : ByteArray)
    (wotsSigOf xmssAuthOf : Nat → Nat → ByteArray) : ByteArray :=
  htRootRec P Hsh pkSeed idxTree idxLeaf pkFors wotsSigOf xmssAuthOf P.d

def idxTreeOf (dg : ByteArray) : Nat := toInt dg P.mdBytes P.treeBytes % 2 ^ P.treeBits
def idxLeafOf (dg : ByteArray) : Nat := toInt dg (P.mdBytes + P.treeBytes) P.leafBytes % 2 ^ P.hp

/-- **Verifier core over SPLIT key** (PK.seed, PK.root given separately — the subject of theorem A,
    so no `extract`-of-concat lemmas are needed). Indices are derived from the digest of
    `(R, pk, msg)`. -/
def verifyCore (pkSeed pkRoot msg : ByteArray) (F : Fields) : Bool :=
  let dg := Hsh.HM F.R pkSeed pkRoot msg P.m
  let it := idxTreeOf P dg
  let il := idxLeafOf P dg
  let pkFors := forsPkVerify P Hsh pkSeed dg it il F.forsSk F.forsAuth
  htRoot P Hsh pkSeed it il pkFors F.wotsSig F.xmssAuth == pkRoot

/-- Thin shell: split the key (pk-length check here) and call the core. -/
def verifyFields (pk msg : ByteArray) (F : Fields) : Bool :=
  if pk.size ≠ 2 * P.n then false
  else verifyCore P Hsh (pk.extract 0 P.n) (pk.extract P.n (2 * P.n)) msg F

/-- **The internal verifier (Alg. 20) = verifyFields ∘ parseSig.** -/
def verifyInternal (pk msg sig : ByteArray) : Bool :=
  match parseSig P sig with
  | some F => verifyFields P Hsh pk msg F
  | none => false

/-- External, pure verification (Alg. 24 wrapper); ctx > 255 rejected. -/
def verifyExt (pk ctx msg sig : ByteArray) : Bool :=
  if ctx.size > 255 then false
  else verifyInternal P Hsh pk (⟨#[0, ctx.size.toUInt8]⟩ ++ ctx ++ msg) sig

end

/-! ### SHA2-128s entry points. -/
def slhVerifyInternal (pk msg sig : ByteArray) : Bool := verifyInternal p128s sha256H pk msg sig
def slhVerify (pk ctx msg sig : ByteArray) : Bool := verifyExt p128s sha256H pk ctx msg sig

end SlhLean.Verify
