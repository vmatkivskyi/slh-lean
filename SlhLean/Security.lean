/-
  First step into SECURITY (collision extraction), as opposed to correctness, in Lean 4 core,
  no Mathlib.

  THE ROGAWAY CAVEAT (why the witness must be DATA, not a Prop-level ∃).
  For a concrete hash such as SHA-256 (512→256 bits), collisions exist by pigeonhole, so the
  proposition `HasCollision hsh` is simply TRUE — and an implication with a true conclusion says
  nothing. For the same reason one cannot state "SHA-256 is secure" as `¬ HasCollision hsh`: that
  hypothesis is false, and ex falso proves anything. This is Rogaway's "Formalizing Human Ignorance".
  The meaningful content is a CONSTRUCTIVE REDUCTION: a function that, given two different leaves
  reaching the same root, COMPUTES an actual colliding pair. Whoever supplies the forgery has thereby
  exhibited a real SHA-256 collision. So the collision below is carried as DATA (`Collision`), and the
  verifier-relevant lemma `path_collision` returns it as a value — not as an erased `∃` in `Prop`.

  This is NOT EUF-CMA: no adversary, no probability, no WOTS+ checksum step, no tweakable-hash model.
-/

import SlhLean.MerkleTree

namespace SlhLean

variable {H : Type}

/-- A collision of the 2-to-1 node hash, carried as DATA: two distinct input pairs, equal output.
    A function returning this *is* the extracted witness (it survives for concrete hashes). -/
structure Collision (hsh : H → H → H) : Type where
  a₁ : H
  b₁ : H
  a₂ : H
  b₂ : H
  ne : (a₁, b₁) ≠ (a₂, b₂)
  eq : hsh a₁ b₁ = hsh a₂ b₂

/-- Prop-level existence. Kept only for the structural tree lemma; see the Rogaway caveat above —
    for a concrete hash this is trivially true and carries no content on its own. -/
def HasCollision (hsh : H → H → H) : Prop :=
  ∃ a₁ b₁ a₂ b₂ : H, (a₁ ≠ a₂ ∨ b₁ ≠ b₂) ∧ hsh a₁ b₁ = hsh a₂ b₂

/-- The leaves of the two trees agree on the whole subtree rooted at (level h, position p). -/
def leavesAgree (leaf leaf' : Nat → H) : Nat → Nat → Prop
  | 0,     p => leaf p = leaf' p
  | k + 1, p => leavesAgree leaf leaf' k (2 * p) ∧ leavesAgree leaf leaf' k (2 * p + 1)

/-- **Tree collision extraction (structural, Prop level).** Equal node at (h, p) ⇒ the leaves agree
    on the subtree, or a collision exists. This is COLLISION RESISTANCE of the tree hash, not
    second-preimage: both leaf assignments are free, neither is fixed in advance. (Prop ∃ — see the
    Rogaway caveat; the data version for the path is `path_collision`.) -/
theorem merkle_root_collision_extract (hsh : H → H → H) :
    ∀ (h p : Nat) (leaf leaf' : Nat → H),
      node hsh leaf h p = node hsh leaf' h p →
      leavesAgree leaf leaf' h p ∨ HasCollision hsh := by
  intro h
  induction h with
  | zero =>
      intro p leaf leaf' heq
      exact Or.inl heq
  | succ k ih =>
      intro p leaf leaf' heq
      simp only [node] at heq
      by_cases h0 : node hsh leaf k (2 * p) = node hsh leaf' k (2 * p)
      · by_cases h1 : node hsh leaf k (2 * p + 1) = node hsh leaf' k (2 * p + 1)
        · rcases ih (2 * p) leaf leaf' h0 with a0 | c
          · rcases ih (2 * p + 1) leaf leaf' h1 with a1 | c
            · exact Or.inl ⟨a0, a1⟩
            · exact Or.inr c
          · exact Or.inr c
        · exact Or.inr ⟨_, _, _, _, Or.inr h1, heq⟩
      · exact Or.inr ⟨_, _, _, _, Or.inl h0, heq⟩

/-- **Path collision extraction (DATA, verifier-relevant).** The verifier sees a leaf VALUE and an
    auth path, not a tree. If two climbs over the same leaf index reach the SAME root but start from
    DIFFERENT leaf values, this returns an actual collision of the node hash. Induction along the
    path — no search for the divergence point. This is the form that composes with XMSS/FORS, and it
    stays meaningful for SHA-256: a forger who makes two different leaves share a root has handed us
    a concrete SHA-256 collision. Needs `DecidableEq H` to locate the merge level. -/
def path_collision [DecidableEq H] (hsh : H → H → H) :
    ∀ (h idx : Nat) (A A' : Nat → H) (v v' : H),
      computeRoot hsh h idx A v = computeRoot hsh h idx A' v' →
      v ≠ v' → Collision hsh := by
  intro h
  induction h with
  | zero =>
      intro idx A A' v v' heq hne
      simp only [computeRoot] at heq      -- heq : v = v'
      exact absurd heq hne
  | succ k ih =>
      intro idx A A' v v' heq hne
      simp only [computeRoot] at heq
      by_cases hs : (if idx % 2 = 0 then hsh v (A 0) else hsh (A 0) v)
                  = (if idx % 2 = 0 then hsh v' (A' 0) else hsh (A' 0) v')
      · -- the two climbs merge at this level: the collision is here
        by_cases hp : idx % 2 = 0
        · simp [hp] at hs
          exact ⟨v, A 0, v', A' 0, fun h => hne (congrArg Prod.fst h), hs⟩
        · simp [hp] at hs
          exact ⟨A 0, v, A' 0, v', fun h => hne (congrArg Prod.snd h), hs⟩
      · -- the climbs still differ one level up: recurse
        exact ih (idx / 2) (fun j => A (j + 1)) (fun j => A' (j + 1)) _ _ heq hs

/-- **Executable extractor (no proofs in arguments).** Total, computable `Option`-valued function:
    walks the two climbs over the same index; at the first level where the two inputs to the node
    hash differ yet hash to the same value, it returns that collision; otherwise `none`. `#eval`-able
    and usable in differential tests. Needs `DecidableEq H`. -/
def extractCollision? [DecidableEq H] (hsh : H → H → H) :
    Nat → Nat → (Nat → H) → (Nat → H) → H → H → Option (Collision hsh)
  | 0,     _,   _, _,  _, _  => none
  | k + 1, idx, A, A', v, v' =>
      if idx % 2 = 0 then
        if hpp : (v, A 0) = (v', A' 0) then
          extractCollision? hsh k (idx / 2) (fun j => A (j+1)) (fun j => A' (j+1))
            (hsh v (A 0)) (hsh v' (A' 0))
        else if hss : hsh v (A 0) = hsh v' (A' 0) then
          some ⟨v, A 0, v', A' 0, hpp, hss⟩
        else
          extractCollision? hsh k (idx / 2) (fun j => A (j+1)) (fun j => A' (j+1))
            (hsh v (A 0)) (hsh v' (A' 0))
      else
        if hpp : (A 0, v) = (A' 0, v') then
          extractCollision? hsh k (idx / 2) (fun j => A (j+1)) (fun j => A' (j+1))
            (hsh (A 0) v) (hsh (A' 0) v')
        else if hss : hsh (A 0) v = hsh (A' 0) v' then
          some ⟨A 0, v, A' 0, v', hpp, hss⟩
        else
          extractCollision? hsh k (idx / 2) (fun j => A (j+1)) (fun j => A' (j+1))
            (hsh (A 0) v) (hsh (A' 0) v')

-- NOTE: there is deliberately no `extractCollision?_sound` theorem. Soundness is CORRECT BY
-- CONSTRUCTION: `extractCollision?` can only return `some ⟨…, ne, eq⟩`, and `Collision` carries the
-- `ne`/`eq` proofs in its fields, so any returned witness is a genuine collision by its TYPE. A
-- theorem `… = some c → c is a collision` would be vacuous (its hypothesis unused).

/-- **Completeness.** If the two climbs over the same index reach the same root while the inputs
    differ — EITHER the leaf values (`v ≠ v'`) OR the auth paths somewhere below the root
    (`∃ j < h, A j ≠ A' j`) — the extractor returns a collision (`isSome`). The path case is the
    signature-relevant one: a different auth path to the same root is a different signature for the
    same message. Induction on the height; the `hpp`-true branch (equal pair) recurses carrying the
    path difference down one level. -/
theorem extractCollision?_complete [DecidableEq H] (hsh : H → H → H) :
    ∀ (h idx : Nat) (A A' : Nat → H) (v v' : H),
      computeRoot hsh h idx A v = computeRoot hsh h idx A' v' →
      (v ≠ v' ∨ ∃ j, j < h ∧ A j ≠ A' j) →
      (extractCollision? hsh h idx A A' v v').isSome := by
  intro h
  induction h with
  | zero =>
      intro idx A A' v v' heq hyp
      simp only [computeRoot] at heq
      rcases hyp with hne | ⟨j, hj, _⟩
      · exact absurd heq hne
      · exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
      intro idx A A' v v' heq hyp
      simp only [computeRoot] at heq
      unfold extractCollision?
      split
      · rename_i hp
        split
        · rename_i hpp
          have ha0 : A 0 = A' 0 := congrArg Prod.snd hpp
          apply ih
          · simp [hp] at heq; exact heq
          · right
            rcases hyp with hne | ⟨j, hj, hAj⟩
            · exact absurd (congrArg Prod.fst hpp) hne
            · have hj0 : j ≠ 0 := by intro h0; subst h0; exact hAj ha0
              refine ⟨j - 1, by omega, ?_⟩
              show A (j - 1 + 1) ≠ A' (j - 1 + 1)
              rw [show j - 1 + 1 = j by omega]; exact hAj
        · split
          · rfl
          · rename_i hss
            apply ih
            · simp [hp] at heq; exact heq
            · left; exact hss
      · rename_i hp
        split
        · rename_i hpp
          have ha0 : A 0 = A' 0 := congrArg Prod.fst hpp
          apply ih
          · simp [hp] at heq; exact heq
          · right
            rcases hyp with hne | ⟨j, hj, hAj⟩
            · exact absurd (congrArg Prod.snd hpp) hne
            · have hj0 : j ≠ 0 := by intro h0; subst h0; exact hAj ha0
              refine ⟨j - 1, by omega, ?_⟩
              show A (j - 1 + 1) ≠ A' (j - 1 + 1)
              rw [show j - 1 + 1 = j by omega]; exact hAj
        · split
          · rfl
          · rename_i hss
            apply ih
            · simp [hp] at heq; exact heq
            · left; exact hss

end SlhLean
