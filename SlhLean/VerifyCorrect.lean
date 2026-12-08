/-
  Toward theorem A: `Honest ⇒ verifyCore = true` (FIPS 205 Alg. 20 completeness under a model signer).

  This file fixes the model-signer vocabulary and the `Honest` predicate, and proves the pieces that
  do not need the layer induction (index bounds, Bool/Prop bridge). The single-XMSS-layer lemma,
  the layer induction and theorems A, B and C build on `Honest` and follow below.

  `Honest` uses ONLY: `node`, `chain`, the hashes `F`/`H`/`T`, the secret functions `fsk`/`wsk`, and
  indices derived from the digest. It never mentions `computeRoot`/`wotsPkFromSig`/`forsPkVerify`/
  `xmssRoot`/`htRoot`, nor "the computed root equals PK.root".

  Design choices: all quantifiers are BOUNDED and the field constraints are POINTWISE (so that
  `Honest (parseSig sig)` is satisfiable for real signatures, else theorem C would be vacuous);
  `PK.root` is the model root of the top tree at the LITERAL number 0 (so it is message-independent
  and `h = d·h′` from `Valid` is actually used); the secrets carry their full address so one key
  describes signatures of every message.
-/
import SlhLean.Verify
import SlhLean.ExtractAddr

namespace SlhLean.VerifyCorrect

open SlhLean SlhLean.Inst SlhLean.Addr SlhLean.Encoding SlhLean.Verify

/-! ### Index bounds (lemmas, not hypotheses). -/

theorem forsIdx_lt (P : Params) (dg : ByteArray) (t : Nat) : base2bFn dg P.a t < 2 ^ P.a :=
  base2bFn_lt dg P.a t

theorem idxLeafOf_lt (P : Params) (dg : ByteArray) : idxLeafOf P dg < 2 ^ P.hp := by
  unfold idxLeafOf; exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem layerLeaf_lt (P : Params) (it il j : Nat) (h0 : j ≠ 0) : layerLeaf P it il j < 2 ^ P.hp := by
  unfold layerLeaf; rw [if_neg h0]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))

/-! ### Bool/Prop bridge: a semantic equality of `ByteArray`s gives `== = true`. -/

theorem beq_true_of_eq {a b : ByteArray} (h : a = b) : (a == b) = true := by
  -- `ByteArray.beq` is `Array` equality of the bytes; `Array.isEqv_self` avoids the core
  -- `LawfulBEq ByteArray` instance, which pulls in `Classical.choice`.
  rw [h]; exact Array.isEqv_self b.data

/-! ### Model signer. Secrets carry their full address:
      `wsk layer tree leaf chain`,  `fsk it il tree pos`. -/

section
variable (P : Params) (Hsh : Hashes) (pkSeed dg : ByteArray)

/-- WOTS chain hash family for XMSS (layer, tree, leaf): position `pos` is the hash address. -/
def wf (layer tree leaf : Nat) : Nat → Nat → ByteArray → ByteArray :=
  fun c pos x => Hsh.F pkSeed (wotsAdrs layer tree leaf c pos) x

/-- Model WOTS+ public key (full `w−1`-step chain from the secret) = XMSS leaf at (layer,tree,leaf). -/
def wotsLeafM (wsk : Nat → Nat → Nat → Nat → ByteArray) (layer tree leaf : Nat) : ByteArray :=
  Hsh.T pkSeed (wotsPkAdrs layer tree leaf)
    (concatUpTo (fun i => chain (wf Hsh pkSeed layer tree leaf i) (wsk layer tree leaf i) 0 (P.w - 1)) P.len)

/-- Model XMSS tree root of (layer, tree). -/
def xmssRootM (wsk : Nat → Nat → Nat → Nat → ByteArray) (layer tree : Nat) : ByteArray :=
  node (Hsh.H pkSeed) (xmssMk layer tree) (fun leaf => wotsLeafM P Hsh pkSeed wsk layer tree leaf) P.hp 0

/-- Model FORS leaf (tree t): `F` of the per-position secret. -/
def forsLeafM (fsk : Nat → Nat → Nat → Nat → ByteArray) (t : Nat) : Nat → ByteArray :=
  fun p => Hsh.F pkSeed (forsMk P (idxTreeOf P dg) (idxLeafOf P dg) t 0 p)
             (fsk (idxTreeOf P dg) (idxLeafOf P dg) t p)

/-- Model FORS public key: `T` over the genuine roots of the k trees. -/
def forsPkM (fsk : Nat → Nat → Nat → Nat → ByteArray) : ByteArray :=
  Hsh.T pkSeed (forsRootsAdrs (idxTreeOf P dg) (idxLeafOf P dg))
    (concatUpTo (fun t => node (Hsh.H pkSeed) (forsMk P (idxTreeOf P dg) (idxLeafOf P dg) t)
                            (forsLeafM P Hsh pkSeed dg fsk t) P.a 0) P.k)

/-- The TRUE message each hypertree layer signs: layer 0 signs the FORS pk; layer j+1 signs the
    model root of layer j (at that layer's tree number). -/
def trueMsg (fsk : Nat → Nat → Nat → Nat → ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray) :
    Nat → ByteArray
  | 0     => forsPkM P Hsh pkSeed dg fsk
  | j + 1 => xmssRootM P Hsh pkSeed wsk j (layerTree P (idxTreeOf P dg) j)

end

/-! ### The honesty predicate (all quantifiers bounded; constraints pointwise). -/

/-- `Honest P Hsh pkSeed pkRoot msg F fsk wsk`: on the in-range indices, the parsed fields `F` are
    what the model signer with secrets `fsk`/`wsk` produces, and `PK.root` is the model top-tree
    (number 0) root. Only `node`/`chain`/`F`/`H`/`T` and digest-derived indices — no verifier. -/
def Honest (P : Params) (Hsh : Hashes) (pkSeed pkRoot msg : ByteArray) (F : Fields)
    (fsk : Nat → Nat → Nat → Nat → ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray) : Prop :=
  let dg := Hsh.HM F.R pkSeed pkRoot msg P.m
  let it := idxTreeOf P dg
  let il := idxLeafOf P dg
  let fidx := fun t => base2bFn dg P.a t
  -- FORS: for each of the k trees, the revealed secret is the leaf secret at the FORS index,
  -- and each of the a auth-path levels is the genuine sibling.
  (∀ t, t < P.k → F.forsSk t = fsk it il t (fidx t)) ∧
  (∀ t j, t < P.k → j < P.a →
      F.forsAuth t j =
        node (Hsh.H pkSeed) (forsMk P it il t) (forsLeafM P Hsh pkSeed dg fsk t) j (sibPos (fidx t / 2 ^ j))) ∧
  -- WOTS: for each of the d layers and len chains, the element is the chain from the secret by the
  -- digit of the TRUE message of that layer.
  (∀ j i, j < P.d → i < P.len →
      F.wotsSig j i =
        chain (wf Hsh pkSeed j (layerTree P it j) (layerLeaf P it il j) i)
          (wsk j (layerTree P it j) (layerLeaf P it il j) i) 0
          (wotsMsgP P (trueMsg P Hsh pkSeed dg fsk wsk j)
            (wotsChecksumField P (trueMsg P Hsh pkSeed dg fsk wsk j)) i)) ∧
  -- XMSS: for each of the d layers and hp auth levels, the genuine sibling of that layer's tree.
  (∀ j z, j < P.d → z < P.hp →
      F.xmssAuth j z =
        node (Hsh.H pkSeed) (xmssMk j (layerTree P it j))
          (fun leaf => wotsLeafM P Hsh pkSeed wsk j (layerTree P it j) leaf) z
          (sibPos (layerLeaf P it il j / 2 ^ z))) ∧
  -- PK.root is the model root of the TOP tree, layer d−1, tree number 0 (message-independent).
  (pkRoot = xmssRootM P Hsh pkSeed wsk (P.d - 1) 0)

/-! ## Theorem A: an honest signature is accepted.

  Proof plan (each step is a lemma below): the verifier reads only in-range indices (congruence);
  one WOTS+ leaf (`wots_chain_verify` per chain); one XMSS layer (WOTS leaf + `merkle_verify_correct`);
  FORS (`merkle_verify_correct` per tree); induction over the hypertree layers on the structural
  `htRootRec`; and the top tree is number 0 because `idx_tree < 2^((d−1)·h′)` (uses `h = d·h′`). -/

section TheoremA
variable {Hh : Type} {Adrs : Type}

/-- `computeRoot` reads only the first `h` auth elements. -/
theorem computeRoot_auth_congr (hsh : Adrs → Hh → Hh → Hh) (mk : Nat → Nat → Adrs) :
    ∀ (h lvl idx : Nat) (A A' : Nat → Hh) (v : Hh),
      (∀ j, j < h → A j = A' j) → computeRoot hsh mk h lvl idx A v = computeRoot hsh mk h lvl idx A' v := by
  intro h
  induction h with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
      intro lvl idx A A' v hA
      simp only [computeRoot]
      rw [hA 0 (Nat.succ_pos k)]
      exact ih _ _ _ _ _ (fun j hj => hA (j + 1) (Nat.succ_lt_succ hj))

end TheoremA

/-- Every WOTS+ digit (message part and checksum part) is `≤ w − 1` (both from `base2bFn_lt`). -/
theorem wotsMsgP_le (P : Params) (a b : ByteArray) (i : Nat) : wotsMsgP P a b i ≤ P.w - 1 := by
  show _ ≤ 2 ^ P.lgw - 1
  unfold wotsMsgP
  split
  · have := base2bFn_lt a P.lgw i; omega
  · have := base2bFn_lt b P.lgw (i - P.len1); omega

/-- **One WOTS+ leaf.** If each in-range chain element is the model chain from the secret by the digit
    of `msgVal`, the verifier's leaf (`wotsLeaf`, run on those elements) is the model leaf. -/
theorem wotsLeaf_honest (P : Params) (Hsh : Hashes) (pkSeed : ByteArray) (layer tree leaf : Nat)
    (sigE : Nat → ByteArray) (msgVal : ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray)
    (hsig : ∀ i, i < P.len → sigE i =
      chain (wf Hsh pkSeed layer tree leaf i) (wsk layer tree leaf i) 0
        (wotsMsgP P msgVal (wotsChecksumField P msgVal) i)) :
    wotsLeaf P Hsh pkSeed layer tree leaf sigE msgVal = wotsLeafM P Hsh pkSeed wsk layer tree leaf := by
  unfold wotsLeaf wotsLeafM
  dsimp only
  congr 1
  apply concatUpTo_congr
  intro i hi
  unfold wotsPkFromSig
  rw [hsig i hi]
  exact wots_chain_verify (wf Hsh pkSeed layer tree leaf i) (wsk layer tree leaf i) P.w _
    (wotsMsgP_le P msgVal (wotsChecksumField P msgVal) i)

/-- **One XMSS layer.** Honest WOTS elements and honest auth path at an in-range leaf ⇒ the verifier's
    layer root (`xmssRoot`) is the model root of that tree. -/
theorem xmssRoot_honest (P : Params) (Hsh : Hashes) (pkSeed : ByteArray) (layer tree leaf : Nat)
    (sigE authE : Nat → ByteArray) (msgVal : ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray)
    (hleaf : leaf < 2 ^ P.hp)
    (hsig : ∀ i, i < P.len → sigE i =
      chain (wf Hsh pkSeed layer tree leaf i) (wsk layer tree leaf i) 0
        (wotsMsgP P msgVal (wotsChecksumField P msgVal) i))
    (hauth : ∀ z, z < P.hp → authE z =
      node (Hsh.H pkSeed) (xmssMk layer tree) (fun l => wotsLeafM P Hsh pkSeed wsk layer tree l) z
        (sibPos (leaf / 2 ^ z))) :
    xmssRoot P Hsh pkSeed layer tree leaf sigE authE msgVal = xmssRootM P Hsh pkSeed wsk layer tree := by
  unfold xmssRoot xmssRootM
  rw [wotsLeaf_honest P Hsh pkSeed layer tree leaf sigE msgVal wsk hsig,
      computeRoot_auth_congr _ _ P.hp 0 leaf authE _ _ hauth]
  exact merkle_verify_correct (Hsh.H pkSeed) (xmssMk layer tree)
    (fun l => wotsLeafM P Hsh pkSeed wsk layer tree l) P.hp leaf hleaf

/-- **FORS.** Honest secrets at the FORS indices and honest auth paths ⇒ the verifier's FORS public
    key (`forsPkVerify`) is the model FORS public key. Index bounds come from `base2bFn_lt`. -/
theorem forsPkVerify_honest (P : Params) (Hsh : Hashes) (pkSeed dg : ByteArray)
    (fsk : Nat → Nat → Nat → Nat → ByteArray) (forsSk : Nat → ByteArray) (forsAuth : Nat → Nat → ByteArray)
    (hsk : ∀ t, t < P.k → forsSk t = fsk (idxTreeOf P dg) (idxLeafOf P dg) t (base2bFn dg P.a t))
    (hauth : ∀ t j, t < P.k → j < P.a → forsAuth t j =
      node (Hsh.H pkSeed) (forsMk P (idxTreeOf P dg) (idxLeafOf P dg) t) (forsLeafM P Hsh pkSeed dg fsk t) j
        (sibPos (base2bFn dg P.a t / 2 ^ j))) :
    forsPkVerify P Hsh pkSeed dg (idxTreeOf P dg) (idxLeafOf P dg) forsSk forsAuth
      = forsPkM P Hsh pkSeed dg fsk := by
  unfold forsPkVerify forsPkM forsPkFromSig
  dsimp only
  congr 1
  apply concatUpTo_congr
  intro t ht
  rw [computeRoot_auth_congr _ _ P.a 0 _ (forsAuth t) _ _ (fun j hj => hauth t j ht hj), hsk t ht]
  exact merkle_verify_correct (Hsh.H pkSeed) (forsMk P (idxTreeOf P dg) (idxLeafOf P dg) t)
    (forsLeafM P Hsh pkSeed dg fsk t) P.a (base2bFn dg P.a t) (base2bFn_lt dg P.a t)

/-- The leaf index used at hypertree layer `j` is in range (layer 0: `idx_leaf`; above: a mask). -/
theorem layerLeaf_lt_all (P : Params) (dg : ByteArray) (j : Nat) :
    layerLeaf P (idxTreeOf P dg) (idxLeafOf P dg) j < 2 ^ P.hp := by
  by_cases h0 : j = 0
  · unfold layerLeaf; rw [if_pos h0]; exact idxLeafOf_lt P dg
  · exact layerLeaf_lt P _ _ j h0

/-- **Layer induction** on the structural `htRootRec`: after `j ≤ d` layers the verifier holds the TRUE
    message of layer `j` (layer 0's is the FORS pk). The step is the XMSS-layer lemma. -/
theorem htRootRec_honest (P : Params) (Hsh : Hashes) (pkSeed dg : ByteArray)
    (fsk : Nat → Nat → Nat → Nat → ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray)
    (wotsSigOf xmssAuthOf : Nat → Nat → ByteArray)
    (hW : ∀ j i, j < P.d → i < P.len →
      wotsSigOf j i =
        chain (wf Hsh pkSeed j (layerTree P (idxTreeOf P dg) j) (layerLeaf P (idxTreeOf P dg) (idxLeafOf P dg) j) i)
          (wsk j (layerTree P (idxTreeOf P dg) j) (layerLeaf P (idxTreeOf P dg) (idxLeafOf P dg) j) i) 0
          (wotsMsgP P (trueMsg P Hsh pkSeed dg fsk wsk j)
            (wotsChecksumField P (trueMsg P Hsh pkSeed dg fsk wsk j)) i))
    (hX : ∀ j z, j < P.d → z < P.hp →
      xmssAuthOf j z =
        node (Hsh.H pkSeed) (xmssMk j (layerTree P (idxTreeOf P dg) j))
          (fun leaf => wotsLeafM P Hsh pkSeed wsk j (layerTree P (idxTreeOf P dg) j) leaf) z
          (sibPos (layerLeaf P (idxTreeOf P dg) (idxLeafOf P dg) j / 2 ^ z))) :
    ∀ j, j ≤ P.d →
      htRootRec P Hsh pkSeed (idxTreeOf P dg) (idxLeafOf P dg) (forsPkM P Hsh pkSeed dg fsk)
          wotsSigOf xmssAuthOf j
        = trueMsg P Hsh pkSeed dg fsk wsk j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
      intro hj
      have hjd : j < P.d := Nat.lt_of_succ_le hj
      simp only [htRootRec]
      rw [ih (Nat.le_of_lt hjd)]
      exact xmssRoot_honest P Hsh pkSeed j _ _ _ _ _ wsk (layerLeaf_lt_all P dg j)
        (fun i hi => hW j i hjd hi) (fun z hz => hX j z hjd hz)

/-- **The top tree is number 0**: `idx_tree < 2^(h−h′) = 2^((d−1)·h′)`, so after `d−1` shifts by `h′`
    nothing is left. Uses `h = d·h′` (that is where `Valid` enters). -/
theorem layerTree_top (P : Params) (hh : P.h = P.d * P.hp) (dg : ByteArray) :
    layerTree P (idxTreeOf P dg) (P.d - 1) = 0 := by
  unfold layerTree idxTreeOf
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_eq_of_lt
  have hb : P.treeBits = (P.d - 1) * P.hp := by
    show P.h - P.hp = (P.d - 1) * P.hp
    rw [hh, Nat.sub_one_mul]
  rw [← hb]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- **Theorem A (completeness of the verifier core).** For a valid parameter set and ANY hash family,
    if the parsed fields are honest for secrets `fsk`/`wsk` (`Honest`: model signer, bounded and pointwise,
    no verifier function inside) then the verifier core accepts. Consumes from `Valid` exactly
    `h = d·h′` and `0 < d`. -/
theorem verifyCore_accepts_honest_min (P : Params) (Hsh : Hashes) (hh : P.h = P.d * P.hp) (hd : 0 < P.d)
    (pkSeed pkRoot msg : ByteArray) (F : Fields)
    (fsk : Nat → Nat → Nat → Nat → ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray)
    (hH : Honest P Hsh pkSeed pkRoot msg F fsk wsk) :
    verifyCore P Hsh pkSeed pkRoot msg F = true := by
  obtain ⟨hFsk, hFauth, hW, hX, hRoot⟩ := hH
  unfold verifyCore htRoot
  simp only []
  rw [forsPkVerify_honest P Hsh pkSeed _ fsk F.forsSk F.forsAuth hFsk hFauth,
      htRootRec_honest P Hsh pkSeed _ fsk wsk F.wotsSig F.xmssAuth hW hX P.d (Nat.le_refl _)]
  apply beq_true_of_eq
  obtain ⟨d', hd'⟩ : ∃ d', P.d = d' + 1 := ⟨P.d - 1, by omega⟩
  have htop := layerTree_top P hh (Hsh.HM F.R pkSeed pkRoot msg P.m)
  rw [hd'] at htop hRoot ⊢
  simp only [Nat.add_sub_cancel] at htop hRoot
  show xmssRootM P Hsh pkSeed wsk d' (layerTree P _ d') = pkRoot
  rw [htop, hRoot]

/-- **Theorem A**, stated with `Valid`; it is the minimal version above applied to two of `Valid`'s
    conjuncts (`h = d·h′`, `0 < d`) — the other four are not consumed. -/
theorem verifyCore_accepts_honest (P : Params) (Hsh : Hashes) (hV : P.Valid)
    (pkSeed pkRoot msg : ByteArray) (F : Fields)
    (fsk : Nat → Nat → Nat → Nat → ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray)
    (hH : Honest P Hsh pkSeed pkRoot msg F fsk wsk) :
    verifyCore P Hsh pkSeed pkRoot msg F = true :=
  verifyCore_accepts_honest_min P Hsh hV.1 hV.2.2.1 pkSeed pkRoot msg F fsk wsk hH

/-! ## Lemma B: the model signer satisfies `Honest` (so theorem A is not vacuous). -/

/-- Model public key root: the top tree (layer `d−1`, number 0). Message-independent. -/
def modelRoot (P : Params) (Hsh : Hashes) (pkSeed : ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray) :
    ByteArray :=
  xmssRootM P Hsh pkSeed wsk (P.d - 1) 0

/-- **Model signer**, field by field, with EXACTLY the right-hand sides of `Honest` (indices from the
    digest of `(R, PK.seed, PK.root, msg)`; `R` is free — the PRF is not modelled). -/
def modelSign (P : Params) (Hsh : Hashes) (pkSeed pkRoot msg R : ByteArray)
    (fsk : Nat → Nat → Nat → Nat → ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray) : Fields :=
  let dg := Hsh.HM R pkSeed pkRoot msg P.m
  let it := idxTreeOf P dg
  let il := idxLeafOf P dg
  let fidx := fun t => base2bFn dg P.a t
  { R := R,
    forsSk := fun t => fsk it il t (fidx t),
    forsAuth := fun t j =>
      node (Hsh.H pkSeed) (forsMk P it il t) (forsLeafM P Hsh pkSeed dg fsk t) j (sibPos (fidx t / 2 ^ j)),
    wotsSig := fun j i =>
      chain (wf Hsh pkSeed j (layerTree P it j) (layerLeaf P it il j) i)
        (wsk j (layerTree P it j) (layerLeaf P it il j) i) 0
        (wotsMsgP P (trueMsg P Hsh pkSeed dg fsk wsk j)
          (wotsChecksumField P (trueMsg P Hsh pkSeed dg fsk wsk j)) i),
    xmssAuth := fun j z =>
      node (Hsh.H pkSeed) (xmssMk j (layerTree P it j))
        (fun leaf => wotsLeafM P Hsh pkSeed wsk j (layerTree P it j) leaf) z
        (sibPos (layerLeaf P it il j / 2 ^ z)) }

/-- **Lemma B.** Under the model key (`PK.root = modelRoot`), every output of `modelSign` — for any
    message and any `R` — is `Honest`. Holds by unfolding: `modelSign` IS the right-hand sides. -/
theorem modelSign_honest (P : Params) (Hsh : Hashes) (pkSeed msg R : ByteArray)
    (fsk : Nat → Nat → Nat → Nat → ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray) :
    Honest P Hsh pkSeed (modelRoot P Hsh pkSeed wsk) msg
      (modelSign P Hsh pkSeed (modelRoot P Hsh pkSeed wsk) msg R fsk wsk) fsk wsk :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩

/-- **A ∧ B (field level):** for a valid parameter set and any hash family, the verifier core accepts
    every output of the model signer under the model key — any message, any `R`. -/
theorem verifyCore_accepts_modelSign (P : Params) (Hsh : Hashes) (hV : P.Valid) (pkSeed msg R : ByteArray)
    (fsk : Nat → Nat → Nat → Nat → ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray) :
    verifyCore P Hsh pkSeed (modelRoot P Hsh pkSeed wsk) msg
      (modelSign P Hsh pkSeed (modelRoot P Hsh pkSeed wsk) msg R fsk wsk) = true :=
  verifyCore_accepts_honest P Hsh hV _ _ _ _ fsk wsk (modelSign_honest P Hsh pkSeed msg R fsk wsk)

/-! ## Theorem C (simple form): on bytes, through `parseSig`.

  Nearly an unfolding of A. It does NOT say that some byte string parses into honest fields — the
  parsed fields are `n`-byte slices, while the model values are outputs of an arbitrary `Hsh` with no
  size constraint. Closing that needs a serializer, an `n`-byte condition on hashes and secrets, and
  `extract`-of-concat lemmas; instead `test/ModelSignTest.lean` serializes a model signature and
  feeds the BYTES to `verifyInternal`. -/

theorem verifyInternal_accepts_honest (P : Params) (Hsh : Hashes) (hV : P.Valid)
    (pk msg sig : ByteArray) (F : Fields)
    (fsk : Nat → Nat → Nat → Nat → ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray)
    (hpk : pk.size = 2 * P.n)
    (hparse : parseSig P sig = some F)
    (hH : Honest P Hsh (pk.extract 0 P.n) (pk.extract P.n (2 * P.n)) msg F fsk wsk) :
    verifyInternal P Hsh pk msg sig = true := by
  unfold verifyInternal
  rw [hparse]
  show verifyFields P Hsh pk msg F = true
  unfold verifyFields
  rw [if_neg (fun h => h hpk)]
  exact verifyCore_accepts_honest P Hsh hV _ _ msg F fsk wsk hH

/-- **Theorem C for the external pure interface** (FIPS 205 Alg. 24): with a context of at most 255
    bytes, honest fields for the prefixed message `0x00 ‖ |ctx| ‖ ctx ‖ msg` are accepted by
    `verifyExt`. A corollary of theorem C through the wrapper. -/
theorem verifyExt_accepts_honest (P : Params) (Hsh : Hashes) (hV : P.Valid)
    (pk ctx msg sig : ByteArray) (F : Fields)
    (fsk : Nat → Nat → Nat → Nat → ByteArray) (wsk : Nat → Nat → Nat → Nat → ByteArray)
    (hctx : ctx.size ≤ 255)
    (hpk : pk.size = 2 * P.n)
    (hparse : parseSig P sig = some F)
    (hH : Honest P Hsh (pk.extract 0 P.n) (pk.extract P.n (2 * P.n))
            (⟨#[0, ctx.size.toUInt8]⟩ ++ ctx ++ msg) F fsk wsk) :
    verifyExt P Hsh pk ctx msg sig = true := by
  unfold verifyExt
  rw [if_neg (Nat.not_lt.mpr hctx)]
  exact verifyInternal_accepts_honest P Hsh hV pk _ sig F fsk wsk hpk hparse hH

/-! ## The collision extractor on the verifier's own XMSS layer.

  `xmssRoot` is `computeRoot (Hsh.H pkSeed) (xmssMk layer tree) h′ 0 leaf auth (wotsLeaf …)`, so the
  addressed extractor applies verbatim: two (WOTS elements, auth path) pairs for the SAME leaf index that
  give the same layer root while the WOTS leaf values or the auth paths differ yield a collision of
  `Hsh.H pkSeed` at an XMSS node address. -/

theorem xmssRoot_collision (P : Params) (Hsh : Hashes) (pkSeed : ByteArray) (layer tree leaf : Nat)
    (sigE sigE' authE authE' : Nat → ByteArray) (msgVal msgVal' : ByteArray)
    (heq : xmssRoot P Hsh pkSeed layer tree leaf sigE authE msgVal
         = xmssRoot P Hsh pkSeed layer tree leaf sigE' authE' msgVal')
    (hdiff : wotsLeaf P Hsh pkSeed layer tree leaf sigE msgVal ≠ wotsLeaf P Hsh pkSeed layer tree leaf sigE' msgVal'
             ∨ ∃ z, z < P.hp ∧ authE z ≠ authE' z) :
    (extractCollision? (Hsh.H pkSeed) (xmssMk layer tree) P.hp 0 leaf authE authE'
        (wotsLeaf P Hsh pkSeed layer tree leaf sigE msgVal)
        (wotsLeaf P Hsh pkSeed layer tree leaf sigE' msgVal')).isSome :=
  extractCollision?_complete (Hsh.H pkSeed) (xmssMk layer tree) P.hp 0 leaf authE authE' _ _ heq hdiff

end SlhLean.VerifyCorrect
