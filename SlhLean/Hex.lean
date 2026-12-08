/-
  The ONE hex decoder of the project (tests and the `slhverify` executable). Strict: both cases of
  A–F, and `none` on an odd length or any other character. The former per-file copies mapped
  unknown characters — including upper-case A–F, which ACVP uses — to 0 silently.
-/
namespace SlhLean.Hex

def digit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none

def ofHex? (s : String) : Option ByteArray := Id.run do
  let cs := s.toList.toArray
  if cs.size % 2 ≠ 0 then return none
  let mut b := ByteArray.empty
  for i in [0:cs.size / 2] do
    match digit? cs[2*i]!, digit? cs[2*i+1]! with
    | some hi, some lo => b := b.push ((hi * 16 + lo).toUInt8)
    | _, _ => return none
  pure (some b)

/-- For literals in tests: a malformed literal PANICS (visible in the output; the test runner treats
    any `PANIC` line as a failure), never silent zeros. -/
def ofHex! (s : String) : ByteArray :=
  match ofHex? s with
  | some b => b
  | none => panic! s!"malformed hex literal of length {s.length}"

end SlhLean.Hex
