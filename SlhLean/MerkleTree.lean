/-
  Merkle tree and authentication-path verification (FIPS 205 §4–5), Lean 4 core, no Mathlib.
  The internal-node hash is an abstract `hsh : H → H → H`.

  This is the NON-ADDRESSED special case of the addressed framework in `MerkleAddr.lean`
  (`Adrs := Unit`, constant `mk`). To avoid two parallel proof lines, the
  correctness theorems here are DERIVED from the addressed ones via the bridge lemmas `node_eq` /
  `computeRoot_eq`, not reproved. The definitions (`node`, `sibPos`, `computeRoot`) are kept because
  `Security.lean`'s collision extraction is stated over them.
-/
import SlhLean.MerkleAddr

namespace SlhLean

variable {H : Type}

/-- Tree node: level 0 are the leaves `leaf p`; a level-(k+1) node is the hash of its two children. -/
def node (hsh : H → H → H) (leaf : Nat → H) : Nat → Nat → H
  | 0,     p => leaf p
  | k + 1, p => hsh (node hsh leaf k (2 * p)) (node hsh leaf k (2 * p + 1))

/-- Sibling position on the same level: even ↔ next, odd ↔ previous. -/
def sibPos (p : Nat) : Nat := if p % 2 = 0 then p + 1 else p - 1

/-- Root computation from a leaf value `cur`, index `idx`, and auth path `auth`. -/
def computeRoot (hsh : H → H → H) : (h : Nat) → (idx : Nat) → (auth : Nat → H) → (cur : H) → H
  | 0,     _,   _,    cur => cur
  | k + 1, idx, auth, cur =>
      let cur' := if idx % 2 = 0 then hsh cur (auth 0) else hsh (auth 0) cur
      computeRoot hsh k (idx / 2) (fun j => auth (j + 1)) cur'

/-- `sibPos` is literally the addressed framework's `sibPos`. -/
theorem sibPos_eq : (sibPos : Nat → Nat) = Addr.sibPos := rfl

/-- **Bridge:** the non-addressed `node` is the addressed `node` at `Adrs := Unit`, constant `mk`. -/
theorem node_eq (hsh : H → H → H) (leaf : Nat → H) :
    ∀ h p, node hsh leaf h p = Addr.node (fun _ : Unit => hsh) (fun _ _ => ()) leaf h p := by
  intro h
  induction h with
  | zero => intro p; rfl
  | succ k ih => intro p; simp only [node, Addr.node]; rw [ih (2 * p), ih (2 * p + 1)]

/-- **Bridge:** likewise for `computeRoot` (the addressed level argument is irrelevant). -/
theorem computeRoot_eq (hsh : H → H → H) :
    ∀ (h idx : Nat) (auth : Nat → H) (cur : H),
      computeRoot hsh h idx auth cur
        = Addr.computeRoot (fun _ : Unit => hsh) (fun _ _ => ()) h 0 idx auth cur := by
  have gen : ∀ (h lvl idx : Nat) (auth : Nat → H) (cur : H),
      computeRoot hsh h idx auth cur
        = Addr.computeRoot (fun _ : Unit => hsh) (fun _ _ => ()) h lvl idx auth cur := by
    intro h
    induction h with
    | zero => intro lvl idx auth cur; rfl
    | succ k ih =>
        intro lvl idx auth cur
        simp only [computeRoot, Addr.computeRoot]
        exact ih (lvl + 1) (idx / 2) _ _
  intro h idx auth cur; exact gen h 0 idx auth cur

/-- **Root from a leaf (from level 0).** Derived from `Addr.computeRoot_correct`. -/
theorem computeRoot_correct (hsh : H → H → H) (leaf : Nat → H) (h idx : Nat) :
    computeRoot hsh h idx (fun j => node hsh leaf j (sibPos (idx / 2 ^ j)))
        (node hsh leaf 0 idx)
      = node hsh leaf h (idx / 2 ^ h) := by
  have hb := Addr.computeRoot_correct (fun _ : Unit => hsh) (fun _ _ => ()) leaf h idx
  simp only [← node_eq, ← sibPos_eq, ← computeRoot_eq] at hb
  exact hb

/-- **Merkle verification correctness.** For a valid leaf index (idx < 2^h), verification with the
    genuine auth path reconstructs exactly the ROOT. Derived from `Addr.merkle_verify_correct`. -/
theorem merkle_verify_correct (hsh : H → H → H) (leaf : Nat → H) (h idx : Nat)
    (hidx : idx < 2 ^ h) :
    computeRoot hsh h idx (fun j => node hsh leaf j (sibPos (idx / 2 ^ j)))
        (node hsh leaf 0 idx)
      = node hsh leaf h 0 := by
  have hb := Addr.merkle_verify_correct (fun _ : Unit => hsh) (fun _ _ => ()) leaf h idx hidx
  simp only [← node_eq, ← sibPos_eq, ← computeRoot_eq] at hb
  exact hb

end SlhLean
