/-
  THIN SLICE (Step 0): the Merkle layer with an ABSTRACT address type.

  The node hash is `hsh : Adrs → H → H → H` for an opaque `Adrs`, and the layer is handed
  `mk : height → index → Adrs` that builds the WITHIN-TREE part of the address. The rest of the real
  SLH-DSA address (hypertree layer, tree number, type; the cross-tree FORS index) is supplied by
  whoever calls this — the hypertree or FORS — by choosing `mk`. So the layer never needs a second
  refactor when the full address arrives.

  NB (height off-by-one, FIPS 205): leaves are height 0; the address for computing a PARENT uses the
  PARENT's height, i.e. `mk (k+1) p` at the parent (k+1, p). The correctness theorem does NOT catch a
  wrong convention here (both signer and verifier would err alike) — only the comparison with C does.
-/

namespace SlhLean.Addr

variable {H : Type} {Adrs : Type}

/-- Addressed tree node. `mk (k+1) p` is the address of the parent at (level k+1, position p). -/
def node (hsh : Adrs → H → H → H) (mk : Nat → Nat → Adrs) (leaf : Nat → H) : Nat → Nat → H
  | 0,     p => leaf p
  | k + 1, p => hsh (mk (k + 1) p) (node hsh mk leaf k (2 * p)) (node hsh mk leaf k (2 * p + 1))

def sibPos (p : Nat) : Nat := if p % 2 = 0 then p + 1 else p - 1

/-- Root computation, carrying the current level so each hash gets its address via `mk`. -/
def computeRoot (hsh : Adrs → H → H → H) (mk : Nat → Nat → Adrs) :
    (h lvl idx : Nat) → (Nat → H) → H → H
  | 0,     _,   _,   _,    cur => cur
  | k + 1, lvl, idx, auth, cur =>
      computeRoot hsh mk k (lvl + 1) (idx / 2) (fun j => auth (j + 1))
        (if idx % 2 = 0 then hsh (mk (lvl + 1) (idx / 2)) cur (auth 0)
                        else hsh (mk (lvl + 1) (idx / 2)) (auth 0) cur)

theorem node_succ_climb (hsh : Adrs → H → H → H) (mk : Nat → Nat → Adrs) (leaf : Nat → H) (s p : Nat) :
    (if p % 2 = 0
       then hsh (mk (s + 1) (p / 2)) (node hsh mk leaf s p) (node hsh mk leaf s (sibPos p))
       else hsh (mk (s + 1) (p / 2)) (node hsh mk leaf s (sibPos p)) (node hsh mk leaf s p))
      = node hsh mk leaf (s + 1) (p / 2) := by
  simp only [node]
  split
  · rename_i hp
    have e0 : 2 * (p / 2) = p := by omega
    have es : sibPos p = p + 1 := by simp [sibPos, hp]
    rw [es, e0]
  · rename_i hp
    have e0 : 2 * (p / 2) = p - 1 := by omega
    have e1 : 2 * (p / 2) + 1 = p := by omega
    have es : sibPos p = p - 1 := by simp [sibPos, hp]
    rw [es, e1, e0]

theorem climb_correct (hsh : Adrs → H → H → H) (mk : Nat → Nat → Adrs) (leaf : Nat → H) :
    ∀ (h s idx : Nat),
      computeRoot hsh mk h s idx (fun j => node hsh mk leaf (s + j) (sibPos (idx / 2 ^ j)))
          (node hsh mk leaf s idx)
        = node hsh mk leaf (s + h) (idx / 2 ^ h) := by
  intro h
  induction h with
  | zero => intro s idx; simp only [computeRoot, Nat.add_zero, Nat.pow_zero, Nat.div_one]
  | succ k ih =>
      intro s idx
      simp only [computeRoot, Nat.add_zero, Nat.pow_zero, Nat.div_one]
      rw [node_succ_climb hsh mk leaf s idx]
      have hshift :
          (fun j => node hsh mk leaf (s + (j + 1)) (sibPos (idx / 2 ^ (j + 1))))
            = (fun j => node hsh mk leaf ((s + 1) + j) (sibPos ((idx / 2) / 2 ^ j))) := by
        funext j
        have hlvl : s + (j + 1) = (s + 1) + j := by omega
        have hpow : idx / 2 ^ (j + 1) = (idx / 2) / 2 ^ j := by
          rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2]
        rw [hlvl, hpow]
      rw [hshift, ih (s + 1) (idx / 2)]
      have hlvl : (s + 1) + k = s + (k + 1) := by omega
      have hpow : (idx / 2) / 2 ^ k = idx / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
      rw [hlvl, hpow]

theorem computeRoot_correct (hsh : Adrs → H → H → H) (mk : Nat → Nat → Adrs) (leaf : Nat → H)
    (h idx : Nat) :
    computeRoot hsh mk h 0 idx (fun j => node hsh mk leaf j (sibPos (idx / 2 ^ j)))
        (node hsh mk leaf 0 idx)
      = node hsh mk leaf h (idx / 2 ^ h) := by
  have hmain := climb_correct hsh mk leaf h 0 idx
  simpa only [Nat.zero_add] using hmain

/-- **Correctness survives the abstract address.** idx < 2^h ⇒ verification rebuilds the root. -/
theorem merkle_verify_correct (hsh : Adrs → H → H → H) (mk : Nat → Nat → Adrs) (leaf : Nat → H)
    (h idx : Nat) (hidx : idx < 2 ^ h) :
    computeRoot hsh mk h 0 idx (fun j => node hsh mk leaf j (sibPos (idx / 2 ^ j)))
        (node hsh mk leaf 0 idx)
      = node hsh mk leaf h 0 := by
  rw [computeRoot_correct, Nat.div_eq_of_lt hidx]

/-- A collision pins the (abstract) address: same `Adrs`, different inputs, equal output. -/
structure Collision (hsh : Adrs → H → H → H) : Type where
  adr : Adrs
  a₁ : H
  b₁ : H
  a₂ : H
  b₂ : H
  ne : (a₁, b₁) ≠ (a₂, b₂)
  eq : hsh adr a₁ b₁ = hsh adr a₂ b₂

/-- **Extractor survives the abstract address.** Different leaves, same root ⇒ a collision at a
    concrete `Adrs` (the extractor records which address). -/
def path_collision [DecidableEq H] (hsh : Adrs → H → H → H) (mk : Nat → Nat → Adrs) :
    ∀ (h lvl idx : Nat) (A A' : Nat → H) (v v' : H),
      computeRoot hsh mk h lvl idx A v = computeRoot hsh mk h lvl idx A' v' → v ≠ v' →
      Collision hsh := by
  intro h
  induction h with
  | zero =>
      intro lvl idx A A' v v' heq hne
      simp only [computeRoot] at heq
      exact absurd heq hne
  | succ k ih =>
      intro lvl idx A A' v v' heq hne
      simp only [computeRoot] at heq
      by_cases hs :
          (if idx % 2 = 0 then hsh (mk (lvl+1) (idx/2)) v (A 0) else hsh (mk (lvl+1) (idx/2)) (A 0) v)
            = (if idx % 2 = 0 then hsh (mk (lvl+1) (idx/2)) v' (A' 0)
                              else hsh (mk (lvl+1) (idx/2)) (A' 0) v')
      · by_cases hp : idx % 2 = 0
        · simp [hp] at hs
          exact ⟨mk (lvl + 1) (idx / 2), v, A 0, v', A' 0, fun e => hne (congrArg Prod.fst e), hs⟩
        · simp [hp] at hs
          exact ⟨mk (lvl + 1) (idx / 2), A 0, v, A' 0, v', fun e => hne (congrArg Prod.snd e), hs⟩
      · exact ih (lvl + 1) (idx / 2) (fun j => A (j + 1)) (fun j => A' (j + 1)) _ _ heq hs

end SlhLean.Addr
