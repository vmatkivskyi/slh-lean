/-
  The executable collision extractor and its completeness, over the ADDRESSED Merkle framework
  (`SlhLean.Addr`: `hsh : Adrs → H → H → H`, `computeRoot hsh mk h lvl idx auth cur`) — the one the
  verifier actually runs (`xmssRoot` and `forsPkVerify` are `computeRoot` with `mk := xmssMk …` /
  `forsMk …`). A mechanical port of `Security.extractCollision?`/`_complete`, which are stated for the
  unaddressed `H → H → H` hash; the witness now records the address of the colliding call,
  `adr := mk (lvl + 1) (idx / 2)`.

  Soundness is by construction (the returned `Addr.Collision` carries `ne`/`eq` in its fields), so
  there is no separate `_sound` theorem — see the note in `Security.lean`.
-/
import SlhLean.MerkleAddr

namespace SlhLean.Addr

variable {H : Type} {Adrs : Type}

/-- **Executable extractor (addressed).** Walks two climbs over the same index from level `lvl`; at the
    first level where the inputs to the node hash differ yet hash to the same value, returns that
    collision together with the address it was hashed under; otherwise `none`. -/
def extractCollision? [DecidableEq H] (hsh : Adrs → H → H → H) (mk : Nat → Nat → Adrs) :
    Nat → Nat → Nat → (Nat → H) → (Nat → H) → H → H → Option (Collision hsh)
  | 0,     _,   _,   _, _,  _, _  => none
  | k + 1, lvl, idx, A, A', v, v' =>
      if idx % 2 = 0 then
        if hpp : (v, A 0) = (v', A' 0) then
          extractCollision? hsh mk k (lvl + 1) (idx / 2) (fun j => A (j+1)) (fun j => A' (j+1))
            (hsh (mk (lvl + 1) (idx / 2)) v (A 0)) (hsh (mk (lvl + 1) (idx / 2)) v' (A' 0))
        else if hss : hsh (mk (lvl + 1) (idx / 2)) v (A 0) = hsh (mk (lvl + 1) (idx / 2)) v' (A' 0) then
          some ⟨mk (lvl + 1) (idx / 2), v, A 0, v', A' 0, hpp, hss⟩
        else
          extractCollision? hsh mk k (lvl + 1) (idx / 2) (fun j => A (j+1)) (fun j => A' (j+1))
            (hsh (mk (lvl + 1) (idx / 2)) v (A 0)) (hsh (mk (lvl + 1) (idx / 2)) v' (A' 0))
      else
        if hpp : (A 0, v) = (A' 0, v') then
          extractCollision? hsh mk k (lvl + 1) (idx / 2) (fun j => A (j+1)) (fun j => A' (j+1))
            (hsh (mk (lvl + 1) (idx / 2)) (A 0) v) (hsh (mk (lvl + 1) (idx / 2)) (A' 0) v')
        else if hss : hsh (mk (lvl + 1) (idx / 2)) (A 0) v = hsh (mk (lvl + 1) (idx / 2)) (A' 0) v' then
          some ⟨mk (lvl + 1) (idx / 2), A 0, v, A' 0, v', hpp, hss⟩
        else
          extractCollision? hsh mk k (lvl + 1) (idx / 2) (fun j => A (j+1)) (fun j => A' (j+1))
            (hsh (mk (lvl + 1) (idx / 2)) (A 0) v) (hsh (mk (lvl + 1) (idx / 2)) (A' 0) v')

/-- **Completeness (addressed).** Two climbs over the SAME index from the same level reach the same
    root, while EITHER the leaf values differ OR the auth paths differ somewhere below the root ⇒ the
    extractor returns a collision of the addressed node hash. The path case is the signature-relevant
    one (a different auth path to the same root is a different signature for the same message). -/
theorem extractCollision?_complete [DecidableEq H] (hsh : Adrs → H → H → H) (mk : Nat → Nat → Adrs) :
    ∀ (h lvl idx : Nat) (A A' : Nat → H) (v v' : H),
      computeRoot hsh mk h lvl idx A v = computeRoot hsh mk h lvl idx A' v' →
      (v ≠ v' ∨ ∃ j, j < h ∧ A j ≠ A' j) →
      (extractCollision? hsh mk h lvl idx A A' v v').isSome := by
  intro h
  induction h with
  | zero =>
      intro lvl idx A A' v v' heq hyp
      simp only [computeRoot] at heq
      rcases hyp with hne | ⟨j, hj, _⟩
      · exact absurd heq hne
      · exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
      intro lvl idx A A' v v' heq hyp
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

end SlhLean.Addr
