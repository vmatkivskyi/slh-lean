/-
  Differential sanity for the ADDRESSED extractor (`SlhLean.Addr.extractCollision?`). A deliberately
  weak 2-to-1 hash over `Nat` (values mod 7, the address mixed in) makes collisions common. Over all
  leaf pairs and auth-path pairs below, whenever two climbs over the same index reach the same root while
  the leaf values or the paths differ, the extractor must return a witness, and the witness's address
  must be one that the climb actually used (`mk (level) (pos)` for a level 1..h).
-/
import SlhLean.ExtractAddr
open SlhLean.Addr

def weak (adr : Nat × Nat) (a b : Nat) : Nat := (a + 3 * b + adr.1 + 2 * adr.2) % 7
def mkW : Nat → Nat → Nat × Nat := fun l p => (l, p)
def paths : List (Nat → Nat) := (List.range 9).map (fun s => fun j => (s * 5 + j * 3) % 7)

/-- (cases where roots agree and inputs differ, cases where a witness was returned,
    witnesses whose address is on the climb) for height 3, every index < 8, leaves 0..6. -/
def run : Nat × Nat × Nat := Id.run do
  let mut cases := 0
  let mut got := 0
  let mut onPath := 0
  for idx in List.range 8 do
    for v in List.range 7 do
      for v' in List.range 7 do
        for A in paths do
          for A' in paths do
            let differ := v ≠ v' || (List.range 3).any (fun j => A j ≠ A' j)
            if differ && computeRoot weak mkW 3 0 idx A v == computeRoot weak mkW 3 0 idx A' v' then
              cases := cases + 1
              match extractCollision? weak mkW 3 0 idx A A' v v' with
              | some c =>
                got := got + 1
                if (List.range 3).any (fun l => c.adr == mkW (l + 1) (idx / 2 ^ (l + 1))) then
                  onPath := onPath + 1
              | none => pure ()
  pure (cases, got, onPath)

#eval let (c, g, o) := run
  s!"equal-root cases {c}, witnesses {g}, witness address on the climb {o}: " ++
    (if c > 0 && c == g && g == o then "PASS" else "FAIL")
