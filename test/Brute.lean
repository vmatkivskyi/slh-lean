import SlhLean.Security
import SlhLean.MerkleTree
open SlhLean

/-- ASYMMETRIC 4-bit toy hash: a² + 5b + 3b² (mod 16). hsh a b ≠ hsh b a, so argument ORDER is
    actually tested. Domain 0..15 matches the 16-element range: 256 genuinely distinct pairs/config. -/
def toyH (a b : Nat) : Nat := (a * a + 5 * b + 3 * b * b) % 16
def isColl (c : Collision toyH) : Bool :=
  decide (toyH c.a₁ c.b₁ = toyH c.a₂ c.b₂ ∧ (c.a₁, c.b₁) ≠ (c.a₂, c.b₂))

/-- (nSome, soundFail, completeFail, identicalFail, someRootsEq, someRootsDiff, someWithVeqV'). -/
def scan (h idx : Nat) (A A' : Nat → Nat) : Nat×Nat×Nat×Nat×Nat×Nat×Nat := Id.run do
  let pd := (List.range h).any (fun j => A j != A' j)
  let mut nS := 0; let mut sf := 0; let mut cf := 0; let mut idf := 0
  let mut sEq := 0; let mut sNe := 0; let mut sVeq := 0
  for v in List.range 16 do
    for v' in List.range 16 do
      let r := computeRoot toyH h idx A v
      let r' := computeRoot toyH h idx A' v'
      let diff := (v != v') || pd
      match extractCollision? toyH h idx A A' v v' with
      | some c =>
          nS := nS+1
          if !isColl c then sf := sf+1
          if !diff then idf := idf+1
          if r == r' then sEq := sEq+1 else sNe := sNe+1
          if v == v' then sVeq := sVeq+1
      | none => if r == r' && diff then cf := cf+1
  return (nS, sf, cf, idf, sEq, sNe, sVeq)

def c5 : Nat → Nat := fun _ => 5
-- A: same sibling              (baseline; roots-equal collisions)
#eval scan 2 0 c5 c5
-- B: different sibling at lvl1 (A1=5 vs 9, no 2nd-arg collision ⇒ merges differ-root)
#eval scan 2 0 (fun j => if j = 0 then 3 else 5) (fun j => if j = 0 then 3 else 9)
-- C: A0=A'0, A1=4 vs 5 which COLLIDE ⇒ v=v' different path hits the FIRST extractor branch
#eval scan 2 0 (fun j => if j = 0 then 3 else 4) (fun j => if j = 0 then 3 else 5)
