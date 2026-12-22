import Proposal.Tables
import HodgeComputer.Constructions.CubicSurfaces.DirectionalResultant
import Mathlib.Tactic.Eval

/-!
# The directional resultant at Z = 1

Use the Taylor terms of G in S,T,Z with source 7T. We divide the cubic
term by seven, a constant that cancels in the logarithmic derivative.
The entries in the three rows of the last matrix multiply the squares
of the three direction coordinates.
-/

namespace Contact
open CubicResultant

private def cubic : Cubic 5 :=
  let s := Poly.var 5 0
  let t := Poly.var 5 1
  let r := Poly.var 5 2
  let c := Poly.var 5 3
  let d := Poly.var 5 4
  let m := c*c*d*d
  let e := 16*(c*c*c*c*c*c + d*d*d*d*d*d)
  let h := 20*r*(c*c+2*d*d)
  let b := 280*(r*c*d+2*m)
  { gradient := ![42*s*s + 7*t*t + 280*(r*r+r*c*d+m), 14*s*t+h, s*b+h*t+21*e]
    hessian := ![![84*s,14*t,b], ![14*t,14*s,h], ![b,h,560*s*m+42*e]]
    coeff := ![![2,0,0], ![1,0,0], ![40*m,0,e]] }

private def source : Source 5 := ⟨7 * Poly.var 5 1, ![0,7,0], ![0,0,0]⟩

/-- Remove the common content and group terms by the outer powers
in the chart used by the integer checks. -/
private def table (f : Poly 5) : Table := Id.run do
  let mut groups : Std.HashMap ℕ (Std.HashMap ℕ (List Row)) := ∅
  for (p,a) in f.terms do
    if a != 0 then
      let row : Row := ⟨p[0]!,p[1]!,p[2]!,p[3]!,p[4]!,a / 2048⟩
      let n := (row.j + row.k + row.l) / 2
      let g := groups.getD n ∅
      groups := groups.insert n (g.insert row.k (row :: g.getD row.k []))
  -- The sums are right-associated. Put high powers first so their
  -- long strings of zero bits enter the packed sum only at the end.
  let blocks := groups.toList.mergeSort fun a b => a.1 >= b.1
  return blocks.map fun (n,g) =>
    let layers := g.toList.mergeSort fun a b => a.1 >= b.1
    (n, layers.map fun (k,rs) => (k, rs.mergeSort fun a b => a.j >= b.j))

-- These computations only supply the candidate. The kernel checks the
-- weights, normalization and both differential identities in Proof.
noncomputable def Den : Table := eval% table cubic.resultant
noncomputable def First : Table := eval% table (cubic.variation source 0)
noncomputable def Second : Table := eval% table (cubic.variation source 1)
noncomputable def Third : Table := eval% table (cubic.variation source 2)

end Contact
