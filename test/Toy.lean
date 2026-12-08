import SlhLean.Security
import SlhLean.MerkleTree
open SlhLean

/-- Nonlinear toy hash with collisions in BOTH argument positions (squares mod 8 ∈ {0,1,4}). -/
def toyH (a b : Nat) : Nat := (a * a + b * b) % 8
def c0 : Nat → Nat := fun _ => 0
def c1 : Nat → Nat := fun _ => 1

/-- Independently re-verify the returned pair really collides (compute the booleans, do not trust
    the type). Prints (collides?, a₁, b₁, a₂, b₂) or none. -/
def check : Option (Collision toyH) → Option (Bool × Nat × Nat × Nat × Nat)
  | none   => none
  | some c => some (decide (toyH c.a₁ c.b₁ = toyH c.a₂ c.b₂ ∧ (c.a₁, c.b₁) ≠ (c.a₂, c.b₂)),
                    c.a₁, c.b₁, c.a₂, c.b₂)

-- roots first (positives must be EQUAL, negative #5 must DIFFER)
#eval (computeRoot toyH 1 0 c1 0, computeRoot toyH 1 0 c1 4)   -- leaf even:  expect (1, 1)
#eval (computeRoot toyH 1 1 c1 0, computeRoot toyH 1 1 c1 4)   -- leaf odd:   expect (1, 1)
#eval (computeRoot toyH 2 0 c0 0, computeRoot toyH 2 0 c0 2)   -- 2 levels:   expect (0, 0)
#eval (computeRoot toyH 1 0 c0 0, computeRoot toyH 1 0 c0 1)   -- diff roots: expect (0, 1)

-- 1. leaf-level collision, even bit, same sibling
#eval check (extractCollision? toyH 1 0 c1 c1 0 4)
-- 2. leaf-level collision, odd bit, same sibling
#eval check (extractCollision? toyH 1 1 c1 c1 0 4)
-- 3. higher-level collision (height 2), climbs differ at level 1, merge at level 2
#eval check (extractCollision? toyH 2 0 c0 c0 0 2)
-- 4. NEGATIVE: equal leaves ⇒ none
#eval check (extractCollision? toyH 2 0 c1 c1 0 0)
-- 5. NEGATIVE: different roots, no incidental collision ⇒ none
#eval check (extractCollision? toyH 1 0 c0 c0 0 1)
