module

public import RayRows
meta import RayRows

/-!
# Run the verified determinant enumeration

Usage from lean/: lake env lean --run ../computations/Enumerate.lean 1 105
Append "shapes" to print the full collection of signatures at each index.
The text encoder is outside the proof. The values come from RayRows.
-/

open LatticeTriangles.Enumeration

private def enumerate (first last : Nat) (showShapes : Bool) : IO Unit := do
  if !showShapes then
    IO.println "n,marked,h,isosceles,oriented,classes"
  for n in [first:last+1] do
    if showShapes then
      IO.println s!"{n}:"
      for l in signatures bezout n do
        match l with
        | [a,b,c] => IO.println s!"{a},{b},{c}"
        | _ => throw <| IO.userError "Malformed signature"
    else
      let (i,m,h,s,o,t) := row bezout n
      IO.println s!"{i},{m},{h},{s},{o},{t}"

public def main (args : List String) : IO UInt32 := do
  if let a::b::rest := args then
    if let (some first, some last) := (a.toNat?, b.toNat?) then
      if first ≤ last && (rest.isEmpty || rest == ["shapes"]) then
        enumerate first last (!rest.isEmpty)
        return 0
  IO.eprintln "Expected FIRST LAST [shapes] with 0 ≤ FIRST ≤ LAST"
  return 2
