import Proposal.PlaneEncoding
import Mathlib.Tactic.Eval

/-!
# The bitangent resultant and its coefficient derivatives

We generate the five Horner forms by the construction in §2.4A. The
generation only proposes a witness. The kernel checks the contraction and
divergence identities in PlaneIdentities and the weights in TableWeights.

Prepared with OpenAI ChatGPT assistance.
-/

namespace Plane408

/-- A scalar and its derivatives along the three quartic variations. -/
private structure Jet where
  val : ℤ
  a : ℤ
  b : ℤ
  c : ℤ

private def constJet (n : ℤ) : Jet := ⟨n,0,0,0⟩

private instance : Inhabited Jet := ⟨constJet 0⟩
private instance : Add Jet := ⟨fun x y =>
  ⟨x.val + y.val, x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
private instance : Sub Jet := ⟨fun x y =>
  ⟨x.val - y.val, x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
private instance : Mul Jet := ⟨fun x y =>
  ⟨x.val * y.val, x.a * y.val + x.val * y.a,
    x.b * y.val + x.val * y.b, x.c * y.val + x.val * y.c⟩⟩

private def quotient (x y : Jet) : Jet :=
  let d := x.val / y.val
  ⟨d, (x.a - d*y.a)/y.val, (x.b - d*y.b)/y.val, (x.c - d*y.c)/y.val⟩

-- Order binary forms by increasing exponent of β.
private def convolution (f g : List Jet) : List Jet :=
  (List.range (f.length + g.length - 1)).map fun i =>
    (List.range (i+1)).foldl (fun a j => a + (f[j]?.getD default) * (g[i-j]?.getD default)) (constJet 0)

private def determinant (rows : List (List Jet)) : Jet :=
  let minor (i j l : ℕ) :=
    (rows[i]!)[j]! * (rows[i+1]!)[l]! - (rows[i]!)[l]! * (rows[i+1]!)[j]!
  minor 0 0 1 * minor 2 2 3 - minor 0 0 2 * minor 2 1 3 +
    minor 0 0 3 * minor 2 1 2 + minor 0 1 2 * minor 2 0 3 -
    minor 0 1 3 * minor 2 0 2 + minor 0 2 3 * minor 2 0 1

/-- For a cubic A and quartic B the 4 × 4 Bézout determinant is
the resultant times the leading coefficient of B. -/
private def bezout (A B : List Jet) : Jet :=
  let entry (i j : ℕ) :=
    (List.range (min (j+1) (4-i))).foldl (fun acc r =>
      acc + (A[i+r+1]! * B[j-r]! - B[i+r+1]! * A[j-r]!)) (constJet 0)
  let indices := List.range 4
  let rows := indices.map fun i => indices.map fun j => entry (max i j) (min i j)
  quotient (determinant rows) B[4]!

/-- Expand kQ on the line (z+α,1,r(1+β)), with p = r³ and u = -ℓ²/r.
The three variations, after removing r, r, r², are k(1+β)(z+α),
k(1+β) and k(1+β)². The frame determinant contributes r¹² = p⁴. -/
private def bitangent (z p u k : ℤ) : Jet :=
  let d := z^2 - k
  let v := k*p
  let q : Jet := ⟨k*d^2 - 4 + v*(8*z-4+4*u), k*z, k, k⟩
  let j : List Jet := [⟨4*k*z*d + 8*v, k, 0, 0⟩, ⟨v*(24*z-12+8*u), k*z, k, 2*k⟩]
  let m : List Jet := [constJet (k*(6*z^2-2*k)), ⟨24*v, k, 0, 0⟩, ⟨v*(24*z-12+4*u), 0, 0, k⟩]
  let n := [constJet (4*k*z), constJet 0, constJet (24*v), constJet (v*(8*z-4))]
  let t := [constJet k, constJet 0, constJet 0, constJet (8*v), constJet 0]
  let jj := convolution j j
  let jjj := convolution jj j
  let jm := convolution j m
  let jjm := convolution jj m
  let mm := convolution m m
  let jn := convolution j n
  let A := (List.range 4).map fun i =>
    jjj[i]! - constJet 4*q*jm[i]! + constJet 8*q*q*n[i]!
  let B := (List.range 5).map fun i =>
    jjm[i]! - constJet 4*q*mm[i]! + constJet 2*q*jn[i]! + constJet 16*q*q*t[i]!
  -- The normalized resultant has coefficient degree 16. We need k⁹ H(Q).
  quotient (bezout (A ++ [constJet 0]) B) (q*q*q*q*q * constJet (k^7*p^4*2^38))

-- Use the contraction equation to compute the Euler correction.
private def field (z p u k : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let h := bitangent z p u k
  let q := k*(z^2-k)^2 - 4 + k*p*(8*z-4+4*u)
  let qz := 4*k*z*(z^2-k) + 8*k*p
  let qy := k*p*(24*z-12+8*u)
  let qξ := 4*q-z*qz-qy
  let e := (h.a*qz + h.b*qξ + h.c*qy - 12*k*h.val) / q
  let a := 4*h.a - z*e
  let b := 4*h.b - e
  (h.val, a, b, 4*h.c - e, z*a-k*b)

-- Recover the coefficients for one variable by centered remainders.
private def layers (base : ℤ) (n : ℤ) : ℕ → ℕ → List (ℕ × ℤ)
  | 0, _ => []
  | count+1, i =>
    if n = 0 then [] else
      let hi := (n + base/2) / base
      let lo := n - hi*base
      let rest := layers base hi count (i+1)
      if lo = 0 then rest else (i,lo) :: rest

-- Balance the Horner tree and factor out each common power.
private def horner (i : ℕ) (next : ℤ → Form) : ℕ → ℕ → List (ℕ × ℤ) → Form
  | 0, _, _ | _, _, [] => .coeff 0
  | depth+1, offset, (a,x)::xs =>
    let layer := (a,x)::xs
    let mid := layer.length/2
    let sub := horner i next depth a
    let v := if mid = 0 then next x else
      Form.plus (sub (layer.take mid)) (sub (layer.drop mid))
    if a = offset then v else .shift i (a-offset) v

private def unpack (i stride count : ℕ) (next : ℤ → Form) (n : ℤ) : Form :=
  horner i next count 0 (layers (2^stride) n count 0)

-- In z,p,u,k the degrees are at most 28,10,9,24. Use 36 bits per digit.
private def forms : Form × Form × Form × Form × Form :=
  let dz := 36
  let dp := 29*dz
  let du := 11*dp
  let dk := 10*du
  let readZ := unpack 0 dz 29 Form.coeff
  let readP := unpack 1 dp 11 readZ
  let readU := unpack 2 du 10 readP
  let readK := unpack 3 dk 25 readU
  let (h,a,b,c,d) := field (2^dz) (2^dp) (2^du) (2^dk)
  (readK h, readK a, readK b, readK c, readK d)

deriving instance Lean.ToExpr for Form

private noncomputable def result : Form × Form × Form × Form × Form := eval% forms

noncomputable def H := result.1
noncomputable def NA := result.2.1
noncomputable def NB := result.2.2.1
noncomputable def NC := result.2.2.2.1
noncomputable def ND := result.2.2.2.2

end Plane408
