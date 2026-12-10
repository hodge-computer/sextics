import Proposal.QcrMonomials
import Proposal.QcrSymbols
import Proposal.QcrPfaffianSeed
import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex
import HodgeComputer.Constructions.CechDeRham.CechHodge
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Basis.Exact
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
# Pfaffian parameter family

The seed coordinates use the quadratic-generator basis, whereas `universalF`
uses the orbit basis. The integral inverse coordinate changes below keep these
presentations separate. `jacDet40` uses the seed's coordinate order, so its seed
value is exactly the certified integer determinant.
-/

set_option autoImplicit false

noncomputable section

namespace QcrPfaffianFamily

open MvPolynomial QcrMonomials QcrPfaffianSeed
open scoped BigOperators

/-- Eliminate the fixed coordinate index without constructing an enumeration witness. -/
private theorem fin40_cases {P : Fin 40 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19)
    (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23)
    (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27)
    (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31)
    (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35)
    (h36 : P 36) (h37 : P 37) (h38 : P 38) (h39 : P 39)
    (i : Fin 40) : P i :=
  (Fin.cases (motive := P) h0 <| Fin.cases h1 <| Fin.cases h2 <| Fin.cases h3 <| Fin.cases h4 <|
    Fin.cases h5 <| Fin.cases h6 <| Fin.cases h7 <| Fin.cases h8 <| Fin.cases h9 <|
    Fin.cases h10 <| Fin.cases h11 <| Fin.cases h12 <| Fin.cases h13 <| Fin.cases h14 <|
    Fin.cases h15 <| Fin.cases h16 <| Fin.cases h17 <| Fin.cases h18 <| Fin.cases h19 <|
    Fin.cases h20 <| Fin.cases h21 <| Fin.cases h22 <| Fin.cases h23 <| Fin.cases h24 <|
    Fin.cases h25 <| Fin.cases h26 <| Fin.cases h27 <| Fin.cases h28 <| Fin.cases h29 <|
    Fin.cases h30 <| Fin.cases h31 <| Fin.cases h32 <| Fin.cases h33 <| Fin.cases h34 <|
    Fin.cases h35 <| Fin.cases h36 <| Fin.cases h37 <| Fin.cases h38 <| Fin.cases h39 <|
    fun j => Fin.elim0 j) i

section Coordinates

variable {R : Type*} [CommRing R]

/-- Orbit coefficients of a sextic given in the seed's quadratic-generator basis. -/
def orbitCoordinates (v : Fin 40 → R) : Fin 40 → R :=
  fun i ↦ match i.val with
  | 0 => v 19
  | 1 => v 18
  | 2 => v 17
  | 3 => v 16
  | 4 => v 39
  | 5 => v 38
  | 6 => v 15
  | 7 => 2 * v 12 + v 27
  | 8 => v 14
  | 9 => 2 * v 11 + v 26
  | 10 => v 13
  | 11 => v 37
  | 12 => v 12
  | 13 => 3 * v 10 + v 25
  | 14 => v 11
  | 15 => v 10
  | 16 => v 35
  | 17 => v 34
  | 18 => v 31
  | 19 => v 30
  | 20 => v 33
  | 21 => v 29
  | 22 => v 9
  | 23 => 2 * v 3 + v 23
  | 24 => v 8
  | 25 => 2 * v 2 + v 22
  | 26 => v 7
  | 27 => v 36
  | 28 => v 6
  | 29 => 2 * v 4 + v 24
  | 30 => 2 * v 1 + v 21
  | 31 => v 5
  | 32 => v 4
  | 33 => v 32
  | 34 => v 28
  | 35 => v 3
  | 36 => 3 * v 0 + v 20
  | 37 => v 2
  | 38 => v 1
  | _ => v 0

/-- Integral inverse of `orbitCoordinates`. -/
def seedCoordinates (v : Fin 40 → R) : Fin 40 → R :=
  fun i ↦ match i.val with
  | 0 => v 39
  | 1 => v 38
  | 2 => v 37
  | 3 => v 35
  | 4 => v 32
  | 5 => v 31
  | 6 => v 28
  | 7 => v 26
  | 8 => v 24
  | 9 => v 22
  | 10 => v 15
  | 11 => v 14
  | 12 => v 12
  | 13 => v 10
  | 14 => v 8
  | 15 => v 6
  | 16 => v 3
  | 17 => v 2
  | 18 => v 1
  | 19 => v 0
  | 20 => v 36 - 3 * v 39
  | 21 => v 30 - 2 * v 38
  | 22 => v 25 - 2 * v 37
  | 23 => v 23 - 2 * v 35
  | 24 => v 29 - 2 * v 32
  | 25 => v 13 - 3 * v 15
  | 26 => v 9 - 2 * v 14
  | 27 => v 7 - 2 * v 12
  | 28 => v 34
  | 29 => v 21
  | 30 => v 19
  | 31 => v 18
  | 32 => v 33
  | 33 => v 20
  | 34 => v 17
  | 35 => v 16
  | 36 => v 27
  | 37 => v 11
  | 38 => v 5
  | _ => v 4

-- Keep the public equation lemmas realized by the original coordinate proofs.
section
attribute [local simp] orbitCoordinates.eq_1 seedCoordinates.eq_1
end

theorem seedCoordinates_orbitCoordinates (v : Fin 40 → R) :
    seedCoordinates (orbitCoordinates v) = v := by
  funext i
  apply fin40_cases (i := i)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change (3 * v 0 + v 20) - 3 * (v 0) = v 20
    exact add_sub_cancel_left _ _
  · change (2 * v 1 + v 21) - 2 * (v 1) = v 21
    exact add_sub_cancel_left _ _
  · change (2 * v 2 + v 22) - 2 * (v 2) = v 22
    exact add_sub_cancel_left _ _
  · change (2 * v 3 + v 23) - 2 * (v 3) = v 23
    exact add_sub_cancel_left _ _
  · change (2 * v 4 + v 24) - 2 * (v 4) = v 24
    exact add_sub_cancel_left _ _
  · change (3 * v 10 + v 25) - 3 * (v 10) = v 25
    exact add_sub_cancel_left _ _
  · change (2 * v 11 + v 26) - 2 * (v 11) = v 26
    exact add_sub_cancel_left _ _
  · change (2 * v 12 + v 27) - 2 * (v 12) = v 27
    exact add_sub_cancel_left _ _
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem orbitCoordinates_seedCoordinates (v : Fin 40 → R) :
    orbitCoordinates (seedCoordinates v) = v := by
  funext i
  apply fin40_cases (i := i)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change 2 * (v 12) + (v 7 - 2 * v 12) = v 7
    rw [← add_sub_assoc, add_comm, add_sub_cancel_right]
  · rfl
  · change 2 * (v 14) + (v 9 - 2 * v 14) = v 9
    rw [← add_sub_assoc, add_comm, add_sub_cancel_right]
  · rfl
  · rfl
  · rfl
  · change 3 * (v 15) + (v 13 - 3 * v 15) = v 13
    rw [← add_sub_assoc, add_comm, add_sub_cancel_right]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change 2 * (v 35) + (v 23 - 2 * v 35) = v 23
    rw [← add_sub_assoc, add_comm, add_sub_cancel_right]
  · rfl
  · change 2 * (v 37) + (v 25 - 2 * v 37) = v 25
    rw [← add_sub_assoc, add_comm, add_sub_cancel_right]
  · rfl
  · rfl
  · rfl
  · change 2 * (v 32) + (v 29 - 2 * v 32) = v 29
    rw [← add_sub_assoc, add_comm, add_sub_cancel_right]
  · change 2 * (v 38) + (v 30 - 2 * v 38) = v 30
    rw [← add_sub_assoc, add_comm, add_sub_cancel_right]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change 3 * (v 39) + (v 36 - 3 * v 39) = v 36
    rw [← add_sub_assoc, add_comm, add_sub_cancel_right]
  · rfl
  · rfl
  · rfl

private theorem map_orbitCoordinates_addHom {S : Type*} [CommRing S] (f : R →+ S)
    (v : Fin 40 → R) (i : Fin 40) :
    f (orbitCoordinates v i) = orbitCoordinates (fun j ↦ f (v j)) i := by
  have h (n : ℕ) (a b : R) : f ((n : R) * a + b) = (n : S) * f a + f b := by
    simp only [← nsmul_eq_mul, map_add, map_nsmul]
  apply fin40_cases (i := i)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change f (2 * v 12 + v 27) = 2 * f (v 12) + f (v 27)
    exact h 2 (v 12) (v 27)
  · rfl
  · change f (2 * v 11 + v 26) = 2 * f (v 11) + f (v 26)
    exact h 2 (v 11) (v 26)
  · rfl
  · rfl
  · rfl
  · change f (3 * v 10 + v 25) = 3 * f (v 10) + f (v 25)
    exact h 3 (v 10) (v 25)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change f (2 * v 3 + v 23) = 2 * f (v 3) + f (v 23)
    exact h 2 (v 3) (v 23)
  · rfl
  · change f (2 * v 2 + v 22) = 2 * f (v 2) + f (v 22)
    exact h 2 (v 2) (v 22)
  · rfl
  · rfl
  · rfl
  · change f (2 * v 4 + v 24) = 2 * f (v 4) + f (v 24)
    exact h 2 (v 4) (v 24)
  · change f (2 * v 1 + v 21) = 2 * f (v 1) + f (v 21)
    exact h 2 (v 1) (v 21)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change f (3 * v 0 + v 20) = 3 * f (v 0) + f (v 20)
    exact h 3 (v 0) (v 20)
  · rfl
  · rfl
  · rfl

/-- The integral coordinate change commutes with arbitrary ring homomorphisms. -/
theorem map_orbitCoordinates {S : Type*} [CommRing S] (f : R →+* S)
    (v : Fin 40 → R) (i : Fin 40) :
    f (orbitCoordinates v i) = orbitCoordinates (fun j ↦ f (v j)) i :=
  map_orbitCoordinates_addHom f.toAddMonoidHom v i

/-- The transpose coordinate change on the spatial sextic basis. -/
def dualCoordinates (v : Fin 40 → R) : Fin 40 → R :=
  fun i ↦ match i.val with
  | 0 => 3 * v 36 + v 39
  | 1 => 2 * v 30 + v 38
  | 2 => 2 * v 25 + v 37
  | 3 => 2 * v 23 + v 35
  | 4 => 2 * v 29 + v 32
  | 5 => v 31
  | 6 => v 28
  | 7 => v 26
  | 8 => v 24
  | 9 => v 22
  | 10 => 3 * v 13 + v 15
  | 11 => 2 * v 9 + v 14
  | 12 => 2 * v 7 + v 12
  | 13 => v 10
  | 14 => v 8
  | 15 => v 6
  | 16 => v 3
  | 17 => v 2
  | 18 => v 1
  | 19 => v 0
  | 20 => v 36
  | 21 => v 30
  | 22 => v 25
  | 23 => v 23
  | 24 => v 29
  | 25 => v 13
  | 26 => v 9
  | 27 => v 7
  | 28 => v 34
  | 29 => v 21
  | 30 => v 19
  | 31 => v 18
  | 32 => v 33
  | 33 => v 20
  | 34 => v 17
  | 35 => v 16
  | 36 => v 27
  | 37 => v 11
  | 38 => v 5
  | _ => v 4

private theorem coordinate_pairing (v w : Fin 40 → R) :
    (∑ i, orbitCoordinates v i * w i) = ∑ j, v j * dualCoordinates w j := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (v 19) * w 0 + ((v 18) * w 1 + ((v 17) * w 2 + ((v 16) * w 3 + ((v 39) * w 4 + ((v 38) * w
    5 + ((v 15) * w 6 + ((2 * v 12 + v 27) * w 7 + ((v 14) * w 8 + ((2 * v 11 + v 26) * w 9 + ((v
    13) * w 10 + ((v 37) * w 11 + ((v 12) * w 12 + ((3 * v 10 + v 25) * w 13 + ((v 11) * w 14 + ((v
    10) * w 15 + ((v 35) * w 16 + ((v 34) * w 17 + ((v 31) * w 18 + ((v 30) * w 19 + ((v 33) * w 20
    + ((v 29) * w 21 + ((v 9) * w 22 + ((2 * v 3 + v 23) * w 23 + ((v 8) * w 24 + ((2 * v 2 + v 22)
    * w 25 + ((v 7) * w 26 + ((v 36) * w 27 + ((v 6) * w 28 + ((2 * v 4 + v 24) * w 29 + ((2 * v 1 +
    v 21) * w 30 + ((v 5) * w 31 + ((v 4) * w 32 + ((v 32) * w 33 + ((v 28) * w 34 + ((v 3) * w 35 +
    ((3 * v 0 + v 20) * w 36 + ((v 2) * w 37 + ((v 1) * w 38 + ((v 0) * w
    39))))))))))))))))))))))))))))))))))))))) =
    v 0 * (3 * w 36 + w 39) + (v 1 * (2 * w 30 + w 38) + (v 2 * (2 * w 25 + w 37) + (v 3 * (2 * w 23
      + w 35) + (v 4 * (2 * w 29 + w 32) + (v 5 * (w 31) + (v 6 * (w 28) + (v 7 * (w 26) + (v 8 * (w
      24) + (v 9 * (w 22) + (v 10 * (3 * w 13 + w 15) + (v 11 * (2 * w 9 + w 14) + (v 12 * (2 * w 7
      + w 12) + (v 13 * (w 10) + (v 14 * (w 8) + (v 15 * (w 6) + (v 16 * (w 3) + (v 17 * (w 2) + (v
      18 * (w 1) + (v 19 * (w 0) + (v 20 * (w 36) + (v 21 * (w 30) + (v 22 * (w 25) + (v 23 * (w 23)
      + (v 24 * (w 29) + (v 25 * (w 13) + (v 26 * (w 9) + (v 27 * (w 7) + (v 28 * (w 34) + (v 29 *
      (w 21) + (v 30 * (w 19) + (v 31 * (w 18) + (v 32 * (w 33) + (v 33 * (w 20) + (v 34 * (w 17) +
      (v 35 * (w 16) + (v 36 * (w 27) + (v 37 * (w 11) + (v 38 * (w 5) + (v 39 * (w
      4))))))))))))))))))))))))))))))))))))))))
  ring

private def orbitExpansion (R : Type*) [CommRing R] : Fin 40 → MvPolynomial (Fin 6) R :=
  let x : Fin 6 → MvPolynomial (Fin 6) R := X
  fun i ↦ match i.val with
  | 0 => x 5 ^ 6
  | 1 => x 2 ^ 2 * x 5 ^ 4
  | 2 => x 2 ^ 4 * x 5 ^ 2
  | 3 => x 2 ^ 6
  | 4 => x 1 * x 2 * x 4 * x 5 ^ 3
  | 5 => x 1 * x 2 ^ 3 * x 4 * x 5
  | 6 => x 1 ^ 2 * x 5 ^ 4 + x 4 ^ 2 * x 5 ^ 4
  | 7 => x 1 ^ 2 * x 4 ^ 2 * x 5 ^ 2
  | 8 => x 1 ^ 2 * x 2 ^ 2 * x 5 ^ 2 + x 2 ^ 2 * x 4 ^ 2 * x 5 ^ 2
  | 9 => x 1 ^ 2 * x 2 ^ 2 * x 4 ^ 2
  | 10 => x 1 ^ 2 * x 2 ^ 4 + x 2 ^ 4 * x 4 ^ 2
  | 11 => x 1 ^ 3 * x 2 * x 4 * x 5 + x 1 * x 2 * x 4 ^ 3 * x 5
  | 12 => x 1 ^ 4 * x 5 ^ 2 + x 4 ^ 4 * x 5 ^ 2
  | 13 => x 1 ^ 4 * x 4 ^ 2 + x 1 ^ 2 * x 4 ^ 4
  | 14 => x 1 ^ 4 * x 2 ^ 2 + x 2 ^ 2 * x 4 ^ 4
  | 15 => x 1 ^ 6 + x 4 ^ 6
  | 16 => x 0 * x 2 * x 3 * x 5 ^ 3
  | 17 => x 0 * x 2 ^ 3 * x 3 * x 5
  | 18 => x 0 * x 1 * x 3 * x 4 * x 5 ^ 2
  | 19 => x 0 * x 1 * x 2 ^ 2 * x 3 * x 4
  | 20 => x 0 * x 1 ^ 2 * x 2 * x 3 * x 5 + x 0 * x 2 * x 3 * x 4 ^ 2 * x 5
  | 21 => x 0 * x 1 ^ 3 * x 3 * x 4 + x 0 * x 1 * x 3 * x 4 ^ 3
  | 22 => x 0 ^ 2 * x 5 ^ 4 + x 3 ^ 2 * x 5 ^ 4
  | 23 => x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2
  | 24 => x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2 + x 2 ^ 2 * x 3 ^ 2 * x 5 ^ 2
  | 25 => x 0 ^ 2 * x 2 ^ 2 * x 3 ^ 2
  | 26 => x 0 ^ 2 * x 2 ^ 4 + x 2 ^ 4 * x 3 ^ 2
  | 27 => x 0 ^ 2 * x 1 * x 2 * x 4 * x 5 + x 1 * x 2 * x 3 ^ 2 * x 4 * x 5
  | 28 => x 0 ^ 2 * x 1 ^ 2 * x 5 ^ 2 + x 1 ^ 2 * x 3 ^ 2 * x 5 ^ 2 + x 0 ^ 2 * x 4 ^ 2 * x 5 ^ 2 +
    x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
  | 29 => x 0 ^ 2 * x 1 ^ 2 * x 4 ^ 2 + x 1 ^ 2 * x 3 ^ 2 * x 4 ^ 2
  | 30 => x 0 ^ 2 * x 1 ^ 2 * x 3 ^ 2 + x 0 ^ 2 * x 3 ^ 2 * x 4 ^ 2
  | 31 => x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 + x 0 ^ 2 * x 2 ^ 2 * x 4 ^ 2 +
    x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2
  | 32 => x 0 ^ 2 * x 1 ^ 4 + x 1 ^ 4 * x 3 ^ 2 + x 0 ^ 2 * x 4 ^ 4 + x 3 ^ 2 * x 4 ^ 4
  | 33 => x 0 ^ 3 * x 2 * x 3 * x 5 + x 0 * x 2 * x 3 ^ 3 * x 5
  | 34 => x 0 ^ 3 * x 1 * x 3 * x 4 + x 0 * x 1 * x 3 ^ 3 * x 4
  | 35 => x 0 ^ 4 * x 5 ^ 2 + x 3 ^ 4 * x 5 ^ 2
  | 36 => x 0 ^ 4 * x 3 ^ 2 + x 0 ^ 2 * x 3 ^ 4
  | 37 => x 0 ^ 4 * x 2 ^ 2 + x 2 ^ 2 * x 3 ^ 4
  | 38 => x 0 ^ 4 * x 1 ^ 2 + x 1 ^ 2 * x 3 ^ 4 + x 0 ^ 4 * x 4 ^ 2 + x 3 ^ 4 * x 4 ^ 2
  | _ => x 0 ^ 6 + x 3 ^ 6

private theorem orbitPoly_expansion_0 :
    orbitPoly R (E40 0) = orbitExpansion R 0 := by
  change orbitPoly R (E40 0) = X 5 ^ 6
  have ho : orbitFinset (E40 0) = {![0, 0, 0, 0, 0, 6]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_1 :
    orbitPoly R (E40 1) = orbitExpansion R 1 := by
  change orbitPoly R (E40 1) = X 2 ^ 2 * X 5 ^ 4
  have ho : orbitFinset (E40 1) = {![0, 0, 2, 0, 0, 4]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_2 :
    orbitPoly R (E40 2) = orbitExpansion R 2 := by
  change orbitPoly R (E40 2) = X 2 ^ 4 * X 5 ^ 2
  have ho : orbitFinset (E40 2) = {![0, 0, 4, 0, 0, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_3 :
    orbitPoly R (E40 3) = orbitExpansion R 3 := by
  change orbitPoly R (E40 3) = X 2 ^ 6
  have ho : orbitFinset (E40 3) = {![0, 0, 6, 0, 0, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_4 :
    orbitPoly R (E40 4) = orbitExpansion R 4 := by
  change orbitPoly R (E40 4) = X 1 * X 2 * X 4 * X 5 ^ 3
  have ho : orbitFinset (E40 4) = {![0, 1, 1, 0, 1, 3]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_5 :
    orbitPoly R (E40 5) = orbitExpansion R 5 := by
  change orbitPoly R (E40 5) = X 1 * X 2 ^ 3 * X 4 * X 5
  have ho : orbitFinset (E40 5) = {![0, 1, 3, 0, 1, 1]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_6 :
    orbitPoly R (E40 6) = orbitExpansion R 6 := by
  change orbitPoly R (E40 6) = X 1 ^ 2 * X 5 ^ 4 + X 4 ^ 2 * X 5 ^ 4
  have ho : orbitFinset (E40 6) = {![0, 2, 0, 0, 0, 4], ![0, 0, 0, 0, 2, 4]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_7 :
    orbitPoly R (E40 7) = orbitExpansion R 7 := by
  change orbitPoly R (E40 7) = X 1 ^ 2 * X 4 ^ 2 * X 5 ^ 2
  have ho : orbitFinset (E40 7) = {![0, 2, 0, 0, 2, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_8 :
    orbitPoly R (E40 8) = orbitExpansion R 8 := by
  change orbitPoly R (E40 8) = X 1 ^ 2 * X 2 ^ 2 * X 5 ^ 2 + X 2 ^ 2 * X 4 ^ 2 * X 5 ^ 2
  have ho : orbitFinset (E40 8) = {![0, 2, 2, 0, 0, 2], ![0, 0, 2, 0, 2, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_9 :
    orbitPoly R (E40 9) = orbitExpansion R 9 := by
  change orbitPoly R (E40 9) = X 1 ^ 2 * X 2 ^ 2 * X 4 ^ 2
  have ho : orbitFinset (E40 9) = {![0, 2, 2, 0, 2, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_10 :
    orbitPoly R (E40 10) = orbitExpansion R 10 := by
  change orbitPoly R (E40 10) = X 1 ^ 2 * X 2 ^ 4 + X 2 ^ 4 * X 4 ^ 2
  have ho : orbitFinset (E40 10) = {![0, 2, 4, 0, 0, 0], ![0, 0, 4, 0, 2, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_11 :
    orbitPoly R (E40 11) = orbitExpansion R 11 := by
  change orbitPoly R (E40 11) = X 1 ^ 3 * X 2 * X 4 * X 5 + X 1 * X 2 * X 4 ^ 3 * X 5
  have ho : orbitFinset (E40 11) = {![0, 3, 1, 0, 1, 1], ![0, 1, 1, 0, 3, 1]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_12 :
    orbitPoly R (E40 12) = orbitExpansion R 12 := by
  change orbitPoly R (E40 12) = X 1 ^ 4 * X 5 ^ 2 + X 4 ^ 4 * X 5 ^ 2
  have ho : orbitFinset (E40 12) = {![0, 4, 0, 0, 0, 2], ![0, 0, 0, 0, 4, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_13 :
    orbitPoly R (E40 13) = orbitExpansion R 13 := by
  change orbitPoly R (E40 13) = X 1 ^ 4 * X 4 ^ 2 + X 1 ^ 2 * X 4 ^ 4
  have ho : orbitFinset (E40 13) = {![0, 4, 0, 0, 2, 0], ![0, 2, 0, 0, 4, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_14 :
    orbitPoly R (E40 14) = orbitExpansion R 14 := by
  change orbitPoly R (E40 14) = X 1 ^ 4 * X 2 ^ 2 + X 2 ^ 2 * X 4 ^ 4
  have ho : orbitFinset (E40 14) = {![0, 4, 2, 0, 0, 0], ![0, 0, 2, 0, 4, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_15 :
    orbitPoly R (E40 15) = orbitExpansion R 15 := by
  change orbitPoly R (E40 15) = X 1 ^ 6 + X 4 ^ 6
  have ho : orbitFinset (E40 15) = {![0, 6, 0, 0, 0, 0], ![0, 0, 0, 0, 6, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_16 :
    orbitPoly R (E40 16) = orbitExpansion R 16 := by
  change orbitPoly R (E40 16) = X 0 * X 2 * X 3 * X 5 ^ 3
  have ho : orbitFinset (E40 16) = {![1, 0, 1, 1, 0, 3]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_17 :
    orbitPoly R (E40 17) = orbitExpansion R 17 := by
  change orbitPoly R (E40 17) = X 0 * X 2 ^ 3 * X 3 * X 5
  have ho : orbitFinset (E40 17) = {![1, 0, 3, 1, 0, 1]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_18 :
    orbitPoly R (E40 18) = orbitExpansion R 18 := by
  change orbitPoly R (E40 18) = X 0 * X 1 * X 3 * X 4 * X 5 ^ 2
  have ho : orbitFinset (E40 18) = {![1, 1, 0, 1, 1, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_19 :
    orbitPoly R (E40 19) = orbitExpansion R 19 := by
  change orbitPoly R (E40 19) = X 0 * X 1 * X 2 ^ 2 * X 3 * X 4
  have ho : orbitFinset (E40 19) = {![1, 1, 2, 1, 1, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_20 :
    orbitPoly R (E40 20) = orbitExpansion R 20 := by
  change orbitPoly R (E40 20) = X 0 * X 1 ^ 2 * X 2 * X 3 * X 5 + X 0 * X 2 * X 3 * X 4 ^ 2 * X 5
  have ho : orbitFinset (E40 20) = {![1, 2, 1, 1, 0, 1], ![1, 0, 1, 1, 2, 1]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_21 :
    orbitPoly R (E40 21) = orbitExpansion R 21 := by
  change orbitPoly R (E40 21) = X 0 * X 1 ^ 3 * X 3 * X 4 + X 0 * X 1 * X 3 * X 4 ^ 3
  have ho : orbitFinset (E40 21) = {![1, 3, 0, 1, 1, 0], ![1, 1, 0, 1, 3, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_22 :
    orbitPoly R (E40 22) = orbitExpansion R 22 := by
  change orbitPoly R (E40 22) = X 0 ^ 2 * X 5 ^ 4 + X 3 ^ 2 * X 5 ^ 4
  have ho : orbitFinset (E40 22) = {![2, 0, 0, 0, 0, 4], ![0, 0, 0, 2, 0, 4]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_23 :
    orbitPoly R (E40 23) = orbitExpansion R 23 := by
  change orbitPoly R (E40 23) = X 0 ^ 2 * X 3 ^ 2 * X 5 ^ 2
  have ho : orbitFinset (E40 23) = {![2, 0, 0, 2, 0, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_24 :
    orbitPoly R (E40 24) = orbitExpansion R 24 := by
  change orbitPoly R (E40 24) = X 0 ^ 2 * X 2 ^ 2 * X 5 ^ 2 + X 2 ^ 2 * X 3 ^ 2 * X 5 ^ 2
  have ho : orbitFinset (E40 24) = {![2, 0, 2, 0, 0, 2], ![0, 0, 2, 2, 0, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_25 :
    orbitPoly R (E40 25) = orbitExpansion R 25 := by
  change orbitPoly R (E40 25) = X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 2
  have ho : orbitFinset (E40 25) = {![2, 0, 2, 2, 0, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_26 :
    orbitPoly R (E40 26) = orbitExpansion R 26 := by
  change orbitPoly R (E40 26) = X 0 ^ 2 * X 2 ^ 4 + X 2 ^ 4 * X 3 ^ 2
  have ho : orbitFinset (E40 26) = {![2, 0, 4, 0, 0, 0], ![0, 0, 4, 2, 0, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_27 :
    orbitPoly R (E40 27) = orbitExpansion R 27 := by
  change orbitPoly R (E40 27) = X 0 ^ 2 * X 1 * X 2 * X 4 * X 5 + X 1 * X 2 * X 3 ^ 2 * X 4 * X 5
  have ho : orbitFinset (E40 27) = {![2, 1, 1, 0, 1, 1], ![0, 1, 1, 2, 1, 1]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_28 :
    orbitPoly R (E40 28) = orbitExpansion R 28 := by
  change orbitPoly R (E40 28) = X 0 ^ 2 * X 1 ^ 2 * X 5 ^ 2 + X 1 ^ 2 * X 3 ^ 2 * X 5 ^ 2 + X 0 ^
  2 * X 4 ^ 2 * X 5 ^ 2 + X 3 ^ 2 * X 4 ^ 2 * X 5 ^ 2
  have ho : orbitFinset (E40 28) = {![2, 2, 0, 0, 0, 2], ![0, 2, 0, 2, 0, 2], ![2, 0, 0, 0, 2, 2],
    ![0, 0, 0, 2, 2, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_29 :
    orbitPoly R (E40 29) = orbitExpansion R 29 := by
  change orbitPoly R (E40 29) = X 0 ^ 2 * X 1 ^ 2 * X 4 ^ 2 + X 1 ^ 2 * X 3 ^ 2 * X 4 ^ 2
  have ho : orbitFinset (E40 29) = {![2, 2, 0, 0, 2, 0], ![0, 2, 0, 2, 2, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_30 :
    orbitPoly R (E40 30) = orbitExpansion R 30 := by
  change orbitPoly R (E40 30) = X 0 ^ 2 * X 1 ^ 2 * X 3 ^ 2 + X 0 ^ 2 * X 3 ^ 2 * X 4 ^ 2
  have ho : orbitFinset (E40 30) = {![2, 2, 0, 2, 0, 0], ![2, 0, 0, 2, 2, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_31 :
    orbitPoly R (E40 31) = orbitExpansion R 31 := by
  change orbitPoly R (E40 31) = X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 + X 0 ^
  2 * X 2 ^ 2 * X 4 ^ 2 + X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2
  have ho : orbitFinset (E40 31) = {![2, 2, 2, 0, 0, 0], ![0, 2, 2, 2, 0, 0], ![2, 0, 2, 0, 2, 0],
    ![0, 0, 2, 2, 2, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_32 :
    orbitPoly R (E40 32) = orbitExpansion R 32 := by
  change orbitPoly R (E40 32) = X 0 ^ 2 * X 1 ^ 4 + X 1 ^ 4 * X 3 ^ 2 + X 0 ^ 2 * X 4 ^ 4 + X 3 ^
  2 * X 4 ^ 4
  have ho : orbitFinset (E40 32) = {![2, 4, 0, 0, 0, 0], ![0, 4, 0, 2, 0, 0], ![2, 0, 0, 0, 4, 0],
    ![0, 0, 0, 2, 4, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_33 :
    orbitPoly R (E40 33) = orbitExpansion R 33 := by
  change orbitPoly R (E40 33) = X 0 ^ 3 * X 2 * X 3 * X 5 + X 0 * X 2 * X 3 ^ 3 * X 5
  have ho : orbitFinset (E40 33) = {![3, 0, 1, 1, 0, 1], ![1, 0, 1, 3, 0, 1]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_34 :
    orbitPoly R (E40 34) = orbitExpansion R 34 := by
  change orbitPoly R (E40 34) = X 0 ^ 3 * X 1 * X 3 * X 4 + X 0 * X 1 * X 3 ^ 3 * X 4
  have ho : orbitFinset (E40 34) = {![3, 1, 0, 1, 1, 0], ![1, 1, 0, 3, 1, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_35 :
    orbitPoly R (E40 35) = orbitExpansion R 35 := by
  change orbitPoly R (E40 35) = X 0 ^ 4 * X 5 ^ 2 + X 3 ^ 4 * X 5 ^ 2
  have ho : orbitFinset (E40 35) = {![4, 0, 0, 0, 0, 2], ![0, 0, 0, 4, 0, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_36 :
    orbitPoly R (E40 36) = orbitExpansion R 36 := by
  change orbitPoly R (E40 36) = X 0 ^ 4 * X 3 ^ 2 + X 0 ^ 2 * X 3 ^ 4
  have ho : orbitFinset (E40 36) = {![4, 0, 0, 2, 0, 0], ![2, 0, 0, 4, 0, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_37 :
    orbitPoly R (E40 37) = orbitExpansion R 37 := by
  change orbitPoly R (E40 37) = X 0 ^ 4 * X 2 ^ 2 + X 2 ^ 2 * X 3 ^ 4
  have ho : orbitFinset (E40 37) = {![4, 0, 2, 0, 0, 0], ![0, 0, 2, 4, 0, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_38 :
    orbitPoly R (E40 38) = orbitExpansion R 38 := by
  change orbitPoly R (E40 38) = X 0 ^ 4 * X 1 ^ 2 + X 1 ^ 2 * X 3 ^ 4 + X 0 ^ 4 * X 4 ^ 2 + X 3 ^
  4 * X 4 ^ 2
  have ho : orbitFinset (E40 38) = {![4, 2, 0, 0, 0, 0], ![0, 2, 0, 4, 0, 0], ![4, 0, 0, 0, 2, 0],
    ![0, 0, 0, 4, 2, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_39 :
    orbitPoly R (E40 39) = orbitExpansion R 39 := by
  change orbitPoly R (E40 39) = X 0 ^ 6 + X 3 ^ 6
  have ho : orbitFinset (E40 39) = {![6, 0, 0, 0, 0, 0], ![0, 0, 0, 6, 0, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion (i : Fin 40) :
    orbitPoly R (E40 i) = orbitExpansion R i := by
  apply fin40_cases (i := i)
  · exact orbitPoly_expansion_0
  · exact orbitPoly_expansion_1
  · exact orbitPoly_expansion_2
  · exact orbitPoly_expansion_3
  · exact orbitPoly_expansion_4
  · exact orbitPoly_expansion_5
  · exact orbitPoly_expansion_6
  · exact orbitPoly_expansion_7
  · exact orbitPoly_expansion_8
  · exact orbitPoly_expansion_9
  · exact orbitPoly_expansion_10
  · exact orbitPoly_expansion_11
  · exact orbitPoly_expansion_12
  · exact orbitPoly_expansion_13
  · exact orbitPoly_expansion_14
  · exact orbitPoly_expansion_15
  · exact orbitPoly_expansion_16
  · exact orbitPoly_expansion_17
  · exact orbitPoly_expansion_18
  · exact orbitPoly_expansion_19
  · exact orbitPoly_expansion_20
  · exact orbitPoly_expansion_21
  · exact orbitPoly_expansion_22
  · exact orbitPoly_expansion_23
  · exact orbitPoly_expansion_24
  · exact orbitPoly_expansion_25
  · exact orbitPoly_expansion_26
  · exact orbitPoly_expansion_27
  · exact orbitPoly_expansion_28
  · exact orbitPoly_expansion_29
  · exact orbitPoly_expansion_30
  · exact orbitPoly_expansion_31
  · exact orbitPoly_expansion_32
  · exact orbitPoly_expansion_33
  · exact orbitPoly_expansion_34
  · exact orbitPoly_expansion_35
  · exact orbitPoly_expansion_36
  · exact orbitPoly_expansion_37
  · exact orbitPoly_expansion_38
  · exact orbitPoly_expansion_39

private theorem dualCoordinates_basis_0 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 0 = basis40 0 := by
  change 3 * orbitPoly R (E40 36) + orbitPoly R (E40 39) = ((X 0 ^ 2 + X 3 ^ 2) ^ 3)
  rw [orbitPoly_expansion (R := R) 36, orbitPoly_expansion (R := R) 39]
  change 3 * (X 0 ^ 4 * X 3 ^ 2 + X 0 ^ 2 * X 3 ^ 4) + (X 0 ^ 6 + X 3 ^ 6) = ((X 0 ^ 2 + X 3 ^ 2) ^
    3)
  ring

private theorem dualCoordinates_basis_1 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 1 = basis40 1 := by
  change 2 * orbitPoly R (E40 30) + orbitPoly R (E40 38) = ((X 1 ^ 2 + X 4 ^ 2) * ((X 0 ^ 2 + X 3 ^
    2) ^ 2))
  rw [orbitPoly_expansion (R := R) 30, orbitPoly_expansion (R := R) 38]
  change 2 * (X 0 ^ 2 * X 1 ^ 2 * X 3 ^ 2 + X 0 ^ 2 * X 3 ^ 2 * X 4 ^ 2) + (X 0 ^ 4 * X 1 ^ 2 + X 1
    ^ 2 * X 3 ^ 4 + X 0 ^ 4 * X 4 ^ 2 + X 3 ^ 4 * X 4 ^ 2) = ((X 1 ^ 2 + X 4 ^ 2) * ((X 0 ^ 2 + X 3
    ^ 2) ^ 2))
  ring

private theorem dualCoordinates_basis_2 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 2 = basis40 2 := by
  change 2 * orbitPoly R (E40 25) + orbitPoly R (E40 37) = ((X 2 ^ 2) * ((X 0 ^ 2 + X 3 ^ 2) ^ 2))
  rw [orbitPoly_expansion (R := R) 25, orbitPoly_expansion (R := R) 37]
  change 2 * (X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 2) + (X 0 ^ 4 * X 2 ^ 2 + X 2 ^ 2 * X 3 ^ 4) = ((X 2 ^ 2) *
    ((X 0 ^ 2 + X 3 ^ 2) ^ 2))
  ring

private theorem dualCoordinates_basis_3 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 3 = basis40 3 := by
  change 2 * orbitPoly R (E40 23) + orbitPoly R (E40 35) = ((X 5 ^ 2) * ((X 0 ^ 2 + X 3 ^ 2) ^ 2))
  rw [orbitPoly_expansion (R := R) 23, orbitPoly_expansion (R := R) 35]
  change 2 * (X 0 ^ 2 * X 3 ^ 2 * X 5 ^ 2) + (X 0 ^ 4 * X 5 ^ 2 + X 3 ^ 4 * X 5 ^ 2) = ((X 5 ^ 2) *
    ((X 0 ^ 2 + X 3 ^ 2) ^ 2))
  ring

private theorem dualCoordinates_basis_4 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 4 = basis40 4 := by
  change 2 * orbitPoly R (E40 29) + orbitPoly R (E40 32) = ((X 0 ^ 2 + X 3 ^ 2) * ((X 1 ^ 2 + X 4 ^
    2) ^ 2))
  rw [orbitPoly_expansion (R := R) 29, orbitPoly_expansion (R := R) 32]
  change 2 * (X 0 ^ 2 * X 1 ^ 2 * X 4 ^ 2 + X 1 ^ 2 * X 3 ^ 2 * X 4 ^ 2) + (X 0 ^ 2 * X 1 ^ 4 + X 1
    ^ 4 * X 3 ^ 2 + X 0 ^ 2 * X 4 ^ 4 + X 3 ^ 2 * X 4 ^ 4) = ((X 0 ^ 2 + X 3 ^ 2) * ((X 1 ^ 2 + X 4
    ^ 2) ^ 2))
  ring

private theorem dualCoordinates_basis_5 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 5 = basis40 5 := by
  change orbitPoly R (E40 31) = ((X 0 ^ 2 + X 3 ^ 2) * (X 1 ^ 2 + X 4 ^ 2) * (X 2 ^ 2))
  rw [orbitPoly_expansion (R := R) 31]
  change (X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 + X 0 ^ 2 * X 2 ^ 2 * X 4 ^ 2 +
    X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2) = ((X 0 ^ 2 + X 3 ^ 2) * (X 1 ^ 2 + X 4 ^ 2) * (X 2 ^ 2))
  ring

private theorem dualCoordinates_basis_6 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 6 = basis40 6 := by
  change orbitPoly R (E40 28) = ((X 0 ^ 2 + X 3 ^ 2) * (X 1 ^ 2 + X 4 ^ 2) * (X 5 ^ 2))
  rw [orbitPoly_expansion (R := R) 28]
  change (X 0 ^ 2 * X 1 ^ 2 * X 5 ^ 2 + X 1 ^ 2 * X 3 ^ 2 * X 5 ^ 2 + X 0 ^ 2 * X 4 ^ 2 * X 5 ^ 2 +
    X 3 ^ 2 * X 4 ^ 2 * X 5 ^ 2) = ((X 0 ^ 2 + X 3 ^ 2) * (X 1 ^ 2 + X 4 ^ 2) * (X 5 ^ 2))
  ring

private theorem dualCoordinates_basis_7 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 7 = basis40 7 := by
  change orbitPoly R (E40 26) = ((X 0 ^ 2 + X 3 ^ 2) * ((X 2 ^ 2) ^ 2))
  rw [orbitPoly_expansion (R := R) 26]
  change (X 0 ^ 2 * X 2 ^ 4 + X 2 ^ 4 * X 3 ^ 2) = ((X 0 ^ 2 + X 3 ^ 2) * ((X 2 ^ 2) ^ 2))
  ring

private theorem dualCoordinates_basis_8 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 8 = basis40 8 := by
  change orbitPoly R (E40 24) = ((X 0 ^ 2 + X 3 ^ 2) * (X 2 ^ 2) * (X 5 ^ 2))
  rw [orbitPoly_expansion (R := R) 24]
  change (X 0 ^ 2 * X 2 ^ 2 * X 5 ^ 2 + X 2 ^ 2 * X 3 ^ 2 * X 5 ^ 2) = ((X 0 ^ 2 + X 3 ^ 2) * (X 2 ^
    2) * (X 5 ^ 2))
  ring

private theorem dualCoordinates_basis_9 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 9 = basis40 9 := by
  change orbitPoly R (E40 22) = ((X 0 ^ 2 + X 3 ^ 2) * ((X 5 ^ 2) ^ 2))
  rw [orbitPoly_expansion (R := R) 22]
  change (X 0 ^ 2 * X 5 ^ 4 + X 3 ^ 2 * X 5 ^ 4) = ((X 0 ^ 2 + X 3 ^ 2) * ((X 5 ^ 2) ^ 2))
  ring

private theorem dualCoordinates_basis_10 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 10 = basis40 10 := by
  change 3 * orbitPoly R (E40 13) + orbitPoly R (E40 15) = ((X 1 ^ 2 + X 4 ^ 2) ^ 3)
  rw [orbitPoly_expansion (R := R) 13, orbitPoly_expansion (R := R) 15]
  change 3 * (X 1 ^ 4 * X 4 ^ 2 + X 1 ^ 2 * X 4 ^ 4) + (X 1 ^ 6 + X 4 ^ 6) = ((X 1 ^ 2 + X 4 ^ 2) ^
    3)
  ring

private theorem dualCoordinates_basis_11 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 11 = basis40 11 := by
  change 2 * orbitPoly R (E40 9) + orbitPoly R (E40 14) = ((X 2 ^ 2) * ((X 1 ^ 2 + X 4 ^ 2) ^ 2))
  rw [orbitPoly_expansion (R := R) 9, orbitPoly_expansion (R := R) 14]
  change 2 * (X 1 ^ 2 * X 2 ^ 2 * X 4 ^ 2) + (X 1 ^ 4 * X 2 ^ 2 + X 2 ^ 2 * X 4 ^ 4) = ((X 2 ^ 2) *
    ((X 1 ^ 2 + X 4 ^ 2) ^ 2))
  ring

private theorem dualCoordinates_basis_12 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 12 = basis40 12 := by
  change 2 * orbitPoly R (E40 7) + orbitPoly R (E40 12) = ((X 5 ^ 2) * ((X 1 ^ 2 + X 4 ^ 2) ^ 2))
  rw [orbitPoly_expansion (R := R) 7, orbitPoly_expansion (R := R) 12]
  change 2 * (X 1 ^ 2 * X 4 ^ 2 * X 5 ^ 2) + (X 1 ^ 4 * X 5 ^ 2 + X 4 ^ 4 * X 5 ^ 2) = ((X 5 ^ 2) *
    ((X 1 ^ 2 + X 4 ^ 2) ^ 2))
  ring

private theorem dualCoordinates_basis_13 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 13 = basis40 13 := by
  change orbitPoly R (E40 10) = ((X 1 ^ 2 + X 4 ^ 2) * ((X 2 ^ 2) ^ 2))
  rw [orbitPoly_expansion (R := R) 10]
  change (X 1 ^ 2 * X 2 ^ 4 + X 2 ^ 4 * X 4 ^ 2) = ((X 1 ^ 2 + X 4 ^ 2) * ((X 2 ^ 2) ^ 2))
  ring

private theorem dualCoordinates_basis_14 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 14 = basis40 14 := by
  change orbitPoly R (E40 8) = ((X 1 ^ 2 + X 4 ^ 2) * (X 2 ^ 2) * (X 5 ^ 2))
  rw [orbitPoly_expansion (R := R) 8]
  change (X 1 ^ 2 * X 2 ^ 2 * X 5 ^ 2 + X 2 ^ 2 * X 4 ^ 2 * X 5 ^ 2) = ((X 1 ^ 2 + X 4 ^ 2) * (X 2 ^
    2) * (X 5 ^ 2))
  ring

private theorem dualCoordinates_basis_15 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 15 = basis40 15 := by
  change orbitPoly R (E40 6) = ((X 1 ^ 2 + X 4 ^ 2) * ((X 5 ^ 2) ^ 2))
  rw [orbitPoly_expansion (R := R) 6]
  change (X 1 ^ 2 * X 5 ^ 4 + X 4 ^ 2 * X 5 ^ 4) = ((X 1 ^ 2 + X 4 ^ 2) * ((X 5 ^ 2) ^ 2))
  ring

private theorem dualCoordinates_basis_16 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 16 = basis40 16 := by
  change orbitPoly R (E40 3) = ((X 2 ^ 2) ^ 3)
  rw [orbitPoly_expansion (R := R) 3]
  change (X 2 ^ 6) = ((X 2 ^ 2) ^ 3)
  ring

private theorem dualCoordinates_basis_17 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 17 = basis40 17 := by
  change orbitPoly R (E40 2) = ((X 5 ^ 2) * ((X 2 ^ 2) ^ 2))
  rw [orbitPoly_expansion (R := R) 2]
  change (X 2 ^ 4 * X 5 ^ 2) = ((X 5 ^ 2) * ((X 2 ^ 2) ^ 2))
  ring

private theorem dualCoordinates_basis_18 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 18 = basis40 18 := by
  change orbitPoly R (E40 1) = ((X 2 ^ 2) * ((X 5 ^ 2) ^ 2))
  rw [orbitPoly_expansion (R := R) 1]
  change (X 2 ^ 2 * X 5 ^ 4) = ((X 2 ^ 2) * ((X 5 ^ 2) ^ 2))
  ring

private theorem dualCoordinates_basis_19 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 19 = basis40 19 := by
  change orbitPoly R (E40 0) = ((X 5 ^ 2) ^ 3)
  rw [orbitPoly_expansion (R := R) 0]
  change (X 5 ^ 6) = ((X 5 ^ 2) ^ 3)
  ring

private theorem dualCoordinates_basis_20 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 20 = basis40 20 := by
  change orbitPoly R (E40 36) = ((X 0 ^ 2 + X 3 ^ 2) * ((X 0 * X 3) ^ 2))
  rw [orbitPoly_expansion (R := R) 36]
  change (X 0 ^ 4 * X 3 ^ 2 + X 0 ^ 2 * X 3 ^ 4) = ((X 0 ^ 2 + X 3 ^ 2) * ((X 0 * X 3) ^ 2))
  ring

private theorem dualCoordinates_basis_21 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 21 = basis40 21 := by
  change orbitPoly R (E40 30) = ((X 1 ^ 2 + X 4 ^ 2) * ((X 0 * X 3) ^ 2))
  rw [orbitPoly_expansion (R := R) 30]
  change (X 0 ^ 2 * X 1 ^ 2 * X 3 ^ 2 + X 0 ^ 2 * X 3 ^ 2 * X 4 ^ 2) = ((X 1 ^ 2 + X 4 ^ 2) * ((X 0
    * X 3) ^ 2))
  ring

private theorem dualCoordinates_basis_22 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 22 = basis40 22 := by
  change orbitPoly R (E40 25) = ((X 2 ^ 2) * ((X 0 * X 3) ^ 2))
  rw [orbitPoly_expansion (R := R) 25]
  change (X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 2) = ((X 2 ^ 2) * ((X 0 * X 3) ^ 2))
  ring

private theorem dualCoordinates_basis_23 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 23 = basis40 23 := by
  change orbitPoly R (E40 23) = ((X 5 ^ 2) * ((X 0 * X 3) ^ 2))
  rw [orbitPoly_expansion (R := R) 23]
  change (X 0 ^ 2 * X 3 ^ 2 * X 5 ^ 2) = ((X 5 ^ 2) * ((X 0 * X 3) ^ 2))
  ring

private theorem dualCoordinates_basis_24 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 24 = basis40 24 := by
  change orbitPoly R (E40 29) = ((X 0 ^ 2 + X 3 ^ 2) * ((X 1 * X 4) ^ 2))
  rw [orbitPoly_expansion (R := R) 29]
  change (X 0 ^ 2 * X 1 ^ 2 * X 4 ^ 2 + X 1 ^ 2 * X 3 ^ 2 * X 4 ^ 2) = ((X 0 ^ 2 + X 3 ^ 2) * ((X 1
    * X 4) ^ 2))
  ring

private theorem dualCoordinates_basis_25 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 25 = basis40 25 := by
  change orbitPoly R (E40 13) = ((X 1 ^ 2 + X 4 ^ 2) * ((X 1 * X 4) ^ 2))
  rw [orbitPoly_expansion (R := R) 13]
  change (X 1 ^ 4 * X 4 ^ 2 + X 1 ^ 2 * X 4 ^ 4) = ((X 1 ^ 2 + X 4 ^ 2) * ((X 1 * X 4) ^ 2))
  ring

private theorem dualCoordinates_basis_26 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 26 = basis40 26 := by
  change orbitPoly R (E40 9) = ((X 2 ^ 2) * ((X 1 * X 4) ^ 2))
  rw [orbitPoly_expansion (R := R) 9]
  change (X 1 ^ 2 * X 2 ^ 2 * X 4 ^ 2) = ((X 2 ^ 2) * ((X 1 * X 4) ^ 2))
  ring

private theorem dualCoordinates_basis_27 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 27 = basis40 27 := by
  change orbitPoly R (E40 7) = ((X 5 ^ 2) * ((X 1 * X 4) ^ 2))
  rw [orbitPoly_expansion (R := R) 7]
  change (X 1 ^ 2 * X 4 ^ 2 * X 5 ^ 2) = ((X 5 ^ 2) * ((X 1 * X 4) ^ 2))
  ring

private theorem dualCoordinates_basis_28 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 28 = basis40 28 := by
  change orbitPoly R (E40 34) = ((X 0 * X 3) * (X 1 * X 4) * (X 0 ^ 2 + X 3 ^ 2))
  rw [orbitPoly_expansion (R := R) 34]
  change (X 0 ^ 3 * X 1 * X 3 * X 4 + X 0 * X 1 * X 3 ^ 3 * X 4) = ((X 0 * X 3) * (X 1 * X 4) * (X 0
    ^ 2 + X 3 ^ 2))
  ring

private theorem dualCoordinates_basis_29 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 29 = basis40 29 := by
  change orbitPoly R (E40 21) = ((X 0 * X 3) * (X 1 * X 4) * (X 1 ^ 2 + X 4 ^ 2))
  rw [orbitPoly_expansion (R := R) 21]
  change (X 0 * X 1 ^ 3 * X 3 * X 4 + X 0 * X 1 * X 3 * X 4 ^ 3) = ((X 0 * X 3) * (X 1 * X 4) * (X 1
    ^ 2 + X 4 ^ 2))
  ring

private theorem dualCoordinates_basis_30 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 30 = basis40 30 := by
  change orbitPoly R (E40 19) = ((X 0 * X 3) * (X 1 * X 4) * (X 2 ^ 2))
  rw [orbitPoly_expansion (R := R) 19]
  change (X 0 * X 1 * X 2 ^ 2 * X 3 * X 4) = ((X 0 * X 3) * (X 1 * X 4) * (X 2 ^ 2))
  ring

private theorem dualCoordinates_basis_31 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 31 = basis40 31 := by
  change orbitPoly R (E40 18) = ((X 0 * X 3) * (X 1 * X 4) * (X 5 ^ 2))
  rw [orbitPoly_expansion (R := R) 18]
  change (X 0 * X 1 * X 3 * X 4 * X 5 ^ 2) = ((X 0 * X 3) * (X 1 * X 4) * (X 5 ^ 2))
  ring

private theorem dualCoordinates_basis_32 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 32 = basis40 32 := by
  change orbitPoly R (E40 33) = ((X 0 * X 3) * (X 2 * X 5) * (X 0 ^ 2 + X 3 ^ 2))
  rw [orbitPoly_expansion (R := R) 33]
  change (X 0 ^ 3 * X 2 * X 3 * X 5 + X 0 * X 2 * X 3 ^ 3 * X 5) = ((X 0 * X 3) * (X 2 * X 5) * (X 0
    ^ 2 + X 3 ^ 2))
  ring

private theorem dualCoordinates_basis_33 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 33 = basis40 33 := by
  change orbitPoly R (E40 20) = ((X 0 * X 3) * (X 2 * X 5) * (X 1 ^ 2 + X 4 ^ 2))
  rw [orbitPoly_expansion (R := R) 20]
  change (X 0 * X 1 ^ 2 * X 2 * X 3 * X 5 + X 0 * X 2 * X 3 * X 4 ^ 2 * X 5) = ((X 0 * X 3) * (X 2 *
    X 5) * (X 1 ^ 2 + X 4 ^ 2))
  ring

private theorem dualCoordinates_basis_34 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 34 = basis40 34 := by
  change orbitPoly R (E40 17) = ((X 0 * X 3) * (X 2 * X 5) * (X 2 ^ 2))
  rw [orbitPoly_expansion (R := R) 17]
  change (X 0 * X 2 ^ 3 * X 3 * X 5) = ((X 0 * X 3) * (X 2 * X 5) * (X 2 ^ 2))
  ring

private theorem dualCoordinates_basis_35 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 35 = basis40 35 := by
  change orbitPoly R (E40 16) = ((X 0 * X 3) * (X 2 * X 5) * (X 5 ^ 2))
  rw [orbitPoly_expansion (R := R) 16]
  change (X 0 * X 2 * X 3 * X 5 ^ 3) = ((X 0 * X 3) * (X 2 * X 5) * (X 5 ^ 2))
  ring

private theorem dualCoordinates_basis_36 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 36 = basis40 36 := by
  change orbitPoly R (E40 27) = ((X 1 * X 4) * (X 2 * X 5) * (X 0 ^ 2 + X 3 ^ 2))
  rw [orbitPoly_expansion (R := R) 27]
  change (X 0 ^ 2 * X 1 * X 2 * X 4 * X 5 + X 1 * X 2 * X 3 ^ 2 * X 4 * X 5) = ((X 1 * X 4) * (X 2 *
    X 5) * (X 0 ^ 2 + X 3 ^ 2))
  ring

private theorem dualCoordinates_basis_37 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 37 = basis40 37 := by
  change orbitPoly R (E40 11) = ((X 1 * X 4) * (X 2 * X 5) * (X 1 ^ 2 + X 4 ^ 2))
  rw [orbitPoly_expansion (R := R) 11]
  change (X 1 ^ 3 * X 2 * X 4 * X 5 + X 1 * X 2 * X 4 ^ 3 * X 5) = ((X 1 * X 4) * (X 2 * X 5) * (X 1
    ^ 2 + X 4 ^ 2))
  ring

private theorem dualCoordinates_basis_38 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 38 = basis40 38 := by
  change orbitPoly R (E40 5) = ((X 1 * X 4) * (X 2 * X 5) * (X 2 ^ 2))
  rw [orbitPoly_expansion (R := R) 5]
  change (X 1 * X 2 ^ 3 * X 4 * X 5) = ((X 1 * X 4) * (X 2 * X 5) * (X 2 ^ 2))
  ring

private theorem dualCoordinates_basis_39 :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) 39 = basis40 39 := by
  change orbitPoly R (E40 4) = ((X 1 * X 4) * (X 2 * X 5) * (X 5 ^ 2))
  rw [orbitPoly_expansion (R := R) 4]
  change (X 1 * X 2 * X 4 * X 5 ^ 3) = ((X 1 * X 4) * (X 2 * X 5) * (X 5 ^ 2))
  ring

private theorem dualCoordinates_basis (j : Fin 40) :
    dualCoordinates (fun i ↦ orbitPoly R (E40 i)) j = basis40 j := by
  apply fin40_cases (i := j)
  · exact dualCoordinates_basis_0
  · exact dualCoordinates_basis_1
  · exact dualCoordinates_basis_2
  · exact dualCoordinates_basis_3
  · exact dualCoordinates_basis_4
  · exact dualCoordinates_basis_5
  · exact dualCoordinates_basis_6
  · exact dualCoordinates_basis_7
  · exact dualCoordinates_basis_8
  · exact dualCoordinates_basis_9
  · exact dualCoordinates_basis_10
  · exact dualCoordinates_basis_11
  · exact dualCoordinates_basis_12
  · exact dualCoordinates_basis_13
  · exact dualCoordinates_basis_14
  · exact dualCoordinates_basis_15
  · exact dualCoordinates_basis_16
  · exact dualCoordinates_basis_17
  · exact dualCoordinates_basis_18
  · exact dualCoordinates_basis_19
  · exact dualCoordinates_basis_20
  · exact dualCoordinates_basis_21
  · exact dualCoordinates_basis_22
  · exact dualCoordinates_basis_23
  · exact dualCoordinates_basis_24
  · exact dualCoordinates_basis_25
  · exact dualCoordinates_basis_26
  · exact dualCoordinates_basis_27
  · exact dualCoordinates_basis_28
  · exact dualCoordinates_basis_29
  · exact dualCoordinates_basis_30
  · exact dualCoordinates_basis_31
  · exact dualCoordinates_basis_32
  · exact dualCoordinates_basis_33
  · exact dualCoordinates_basis_34
  · exact dualCoordinates_basis_35
  · exact dualCoordinates_basis_36
  · exact dualCoordinates_basis_37
  · exact dualCoordinates_basis_38
  · exact dualCoordinates_basis_39

/-- The coordinate change identifies the two actual spatial sextic bases. -/
theorem orbitCoordinates_reconstruct (v : Fin 40 → R) :
    (∑ i, C (orbitCoordinates v i) * orbitPoly R (E40 i)) =
      ∑ j, C (v j) * basis40 j := by
  calc
    _ = ∑ i, orbitCoordinates (fun j ↦ (C (v j) : MvPolynomial (Fin 6) R)) i *
        orbitPoly R (E40 i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_orbitCoordinates]
    _ = ∑ j, C (v j) * dualCoordinates (fun i ↦ orbitPoly R (E40 i)) j :=
      coordinate_pairing _ _
    _ = _ := by simp only [dualCoordinates_basis]

/-- Polynomial coordinates in the seed's basis. -/
def seedCoordinate (R : Type*) [CommRing R] : Fin 40 → MvPolynomial (Fin 42) R :=
  phiCoords X

/-- Polynomial coordinates in the orbit basis of `universalF`. -/
def Phi (R : Type*) [CommRing R] : Fin 40 → MvPolynomial (Fin 42) R :=
  orbitCoordinates (seedCoordinate R)

/-- The universal 42-to-40 Pfaffian coefficient morphism. -/
def PhiAlgHom (R : Type*) [CommRing R] :
    MvPolynomial (Fin 40) R →ₐ[R] MvPolynomial (Fin 42) R :=
  aeval (Phi R)

@[simp] theorem PhiAlgHom_X (R : Type*) [CommRing R] (i : Fin 40) :
    (PhiAlgHom R : MvPolynomial (Fin 40) R →+* MvPolynomial (Fin 42) R) (X i) =
      Phi R i := by
  change eval₂ (algebraMap R (MvPolynomial (Fin 42) R)) (Phi R) (X i) = _
  rw [eval₂_X]

/-- The spatial sextic with universal Pfaffian parameters. -/
def pfaffianF (R : Type*) [CommRing R] :
    MvPolynomial (Fin 6) (MvPolynomial (Fin 42) R) :=
  phiMap (X 0) (paramN X) (paramR X) (X 41)

theorem map_universalF (R : Type*) [CommRing R] :
    MvPolynomial.map (PhiAlgHom R) (universalF R) = pfaffianF R := by
  calc
    _ = ∑ i, C (Phi R i) * orbitPoly (MvPolynomial (Fin 42) R) (E40 i) := by
      rw [universalF, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, map_C, PhiAlgHom_X R i, orbitPoly_map]
    _ = pfaffianF R :=
      (orbitCoordinates_reconstruct (R := MvPolynomial (Fin 42) R) (seedCoordinate R)).trans
        (phiMap_eq_coords (R := MvPolynomial (Fin 42) R)
          (X : Fin 42 → MvPolynomial (Fin 42) R)).symm

/-- The Jacobian minor in the seed's basis and its certified column order. -/
def jacobian40 (R : Type*) [CommRing R] :
    Matrix (Fin 40) (Fin 40) (MvPolynomial (Fin 42) R) :=
  fun i j ↦ pderiv (cols40 j) (seedCoordinate R i)

def jacDet40 (R : Type*) [CommRing R] : MvPolynomial (Fin 42) R :=
  (jacobian40 R).det

theorem eval_jacobian40 (t : Fin 42 → R) :
    (eval t).mapMatrix (jacobian40 R) = (dPhi t).submatrix id cols40 := by
  ext i j
  exact (dPhi_eq_eval_pderiv t i (cols40 j)).symm

theorem eval_jacDet40 (t : Fin 42 → R) :
    eval t (jacDet40 R) = ((dPhi t).submatrix id cols40).det := by
  rw [jacDet40, RingHom.map_det, eval_jacobian40]

theorem eval_jacDet40_seed :
    eval tinySeedZ (jacDet40 ℤ) = dPhi_sub_Z.det :=
  eval_jacDet40 tinySeedZ

theorem eval_jacDet40_seed_cast :
    eval (fun j ↦ (tinySeedZ j : R)) (jacDet40 R) = (dPhi_sub_Z.det : R) := by
  rw [eval_jacDet40]
  have hm := map_dPhi (Int.castRingHom R) tinySeedZ
  simp only [Int.coe_castRingHom] at hm
  rw [← hm, Matrix.submatrix_map]
  exact (RingHom.map_det (Int.castRingHom R) dPhi_sub_Z).symm

theorem jacDet40_ne_zero_of_seed (h : (dPhi_sub_Z.det : R) ≠ 0) :
    jacDet40 R ≠ 0 := by
  intro hz
  have he := eval_jacDet40_seed_cast (R := R)
  rw [hz, map_zero] at he
  exact h he.symm

theorem jacDet40_int_ne_zero : jacDet40 ℤ ≠ 0 := by
  intro hz
  have he := congrArg (eval tinySeedZ) hz
  rw [eval_jacDet40_seed, map_zero] at he
  exact seed_dPhi_minor_ne_zero he

theorem jacDet40_charZero_ne_zero (F : Type*) [Field F] [CharZero F] :
    jacDet40 F ≠ 0 :=
  jacDet40_ne_zero_of_seed (R := F) (Int.cast_ne_zero.mpr seed_dPhi_minor_ne_zero)

theorem jacDet40_mod_ne_zero (n : ℕ) (h : ¬(n : ℤ) ∣ dPhi_sub_Z.det) :
    jacDet40 (ZMod n) ≠ 0 := by
  apply jacDet40_ne_zero_of_seed (R := ZMod n)
  intro hz
  exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd dPhi_sub_Z.det n).mp hz)

/-- The unimodular change of sextic coordinates, as a linear equivalence. -/
def orbitLinearEquiv (R : Type*) [CommRing R] : (Fin 40 → R) ≃ₗ[R] (Fin 40 → R) where
  toFun := orbitCoordinates
  invFun := seedCoordinates
  left_inv := seedCoordinates_orbitCoordinates
  right_inv := orbitCoordinates_seedCoordinates
  map_add' v w := by
    funext i
    apply fin40_cases (i := i)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change 2 * (v 12 + w 12) + (v 27 + w 27) = (2 * v 12 + v 27) + (2 * w 12 + w 27)
      rw [mul_add, add_add_add_comm]
    · rfl
    · change 2 * (v 11 + w 11) + (v 26 + w 26) = (2 * v 11 + v 26) + (2 * w 11 + w 26)
      rw [mul_add, add_add_add_comm]
    · rfl
    · rfl
    · rfl
    · change 3 * (v 10 + w 10) + (v 25 + w 25) = (3 * v 10 + v 25) + (3 * w 10 + w 25)
      rw [mul_add, add_add_add_comm]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change 2 * (v 3 + w 3) + (v 23 + w 23) = (2 * v 3 + v 23) + (2 * w 3 + w 23)
      rw [mul_add, add_add_add_comm]
    · rfl
    · change 2 * (v 2 + w 2) + (v 22 + w 22) = (2 * v 2 + v 22) + (2 * w 2 + w 22)
      rw [mul_add, add_add_add_comm]
    · rfl
    · rfl
    · rfl
    · change 2 * (v 4 + w 4) + (v 24 + w 24) = (2 * v 4 + v 24) + (2 * w 4 + w 24)
      rw [mul_add, add_add_add_comm]
    · change 2 * (v 1 + w 1) + (v 21 + w 21) = (2 * v 1 + v 21) + (2 * w 1 + w 21)
      rw [mul_add, add_add_add_comm]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change 3 * (v 0 + w 0) + (v 20 + w 20) = (3 * v 0 + v 20) + (3 * w 0 + w 20)
      rw [mul_add, add_add_add_comm]
    · rfl
    · rfl
    · rfl
  map_smul' a v := by
    funext i
    apply fin40_cases (i := i)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change 2 * (a * v 12) + (a * v 27) = a * (2 * v 12 + v 27)
      rw [mul_left_comm, ← mul_add]
    · rfl
    · change 2 * (a * v 11) + (a * v 26) = a * (2 * v 11 + v 26)
      rw [mul_left_comm, ← mul_add]
    · rfl
    · rfl
    · rfl
    · change 3 * (a * v 10) + (a * v 25) = a * (3 * v 10 + v 25)
      rw [mul_left_comm, ← mul_add]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change 2 * (a * v 3) + (a * v 23) = a * (2 * v 3 + v 23)
      rw [mul_left_comm, ← mul_add]
    · rfl
    · change 2 * (a * v 2) + (a * v 22) = a * (2 * v 2 + v 22)
      rw [mul_left_comm, ← mul_add]
    · rfl
    · rfl
    · rfl
    · change 2 * (a * v 4) + (a * v 24) = a * (2 * v 4 + v 24)
      rw [mul_left_comm, ← mul_add]
    · change 2 * (a * v 1) + (a * v 21) = a * (2 * v 1 + v 21)
      rw [mul_left_comm, ← mul_add]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change 3 * (a * v 0) + (a * v 20) = a * (3 * v 0 + v 20)
      rw [mul_left_comm, ← mul_add]
    · rfl
    · rfl
    · rfl

/-- The Jacobian of the actual orbit-coordinate parameter morphism. -/
def PhiJacobian40 (R : Type*) [CommRing R] :
    Matrix (Fin 40) (Fin 40) (MvPolynomial (Fin 42) R) :=
  fun i j ↦ pderiv (cols40 j) (Phi R i)

private theorem pderiv_Phi (i : Fin 40) (j : Fin 42) :
    pderiv j (Phi R i) = orbitCoordinates (fun k ↦ pderiv j (seedCoordinate R k)) i :=
  map_orbitCoordinates_addHom (pderiv j).toLinearMap.toAddMonoidHom (seedCoordinate R) i

/-- The two Jacobians differ by a unimodular left factor. -/
theorem PhiJacobian40_eq :
    PhiJacobian40 R =
      (orbitLinearEquiv (MvPolynomial (Fin 42) R)).toLinearMap.toMatrix' * jacobian40 R := by
  apply Matrix.ext
  intro i j
  rw [PhiJacobian40, pderiv_Phi]
  exact (congrFun (LinearMap.toMatrix'_mulVec
    (orbitLinearEquiv (MvPolynomial (Fin 42) R)).toLinearMap
    (fun k ↦ jacobian40 R k j)) i).symm

/-- The actual orbit-coordinate minor is nonzero whenever the seed-normalized minor is. -/
theorem PhiJacobian40_det_ne_zero [Nontrivial R] [NoZeroDivisors R]
    (h : jacDet40 R ≠ 0) : (PhiJacobian40 R).det ≠ 0 := by
  rw [PhiJacobian40_eq, Matrix.det_mul]
  apply mul_ne_zero _ h
  have ht := (orbitLinearEquiv (MvPolynomial (Fin 42) R)).isUnit_det
    (Pi.basisFun _ _) (Pi.basisFun _ _)
  apply IsUnit.ne_zero
  simpa only [LinearMap.toMatrix_eq_toMatrix'] using ht

end Coordinates

section Dominance

/- The minimal-degree Jacobian argument follows the general algebra section of
`FptNormContactMap.lean`; no results from that instance are imported. -/

/-- Multivariate chain rule for `MvPolynomial.aeval` and `MvPolynomial.pderiv`. -/
theorem polynomial_chain_rule {R : Type*} [CommRing R] {m n : ℕ}
    (g : Fin m → MvPolynomial (Fin n) R) (P : MvPolynomial (Fin m) R) (j : Fin n) :
    MvPolynomial.pderiv j (MvPolynomial.aeval g P) =
      ∑ i : Fin m, MvPolynomial.aeval g (MvPolynomial.pderiv i P) * MvPolynomial.pderiv j (g i) :=
        by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k ih =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, ih,
      MvPolynomial.pderiv_X, Pi.single_apply, map_add]
    rw [Finset.mul_sum]
    have hsingle : ∑ i : Fin m, (MvPolynomial.aeval g p *
        MvPolynomial.aeval g (if i = k then (1 : MvPolynomial (Fin m) R) else 0)) *
        MvPolynomial.pderiv j (g i) =
      MvPolynomial.aeval g p * MvPolynomial.pderiv j (g k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte, map_one, mul_one]; ring
    · have hki : k ≠ i := Ne.symm hik
      simp only [hik, hki, ↓reduceIte, map_zero, mul_zero]; ring

private theorem pderiv_totalDegree_lt {F : Type*} [Field F] {m : ℕ}
    {P : MvPolynomial (Fin m) F} {i : Fin m} (hne : MvPolynomial.pderiv i P ≠ 0) :
    (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  have hsup : (MvPolynomial.pderiv i P).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hne
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by
    obtain ⟨s, hs⟩ := hsup
    have hc : (MvPolynomial.pderiv i P).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_pderiv] at hc
    have hp : P.coeff (s + Finsupp.single i 1) ≠ 0 := fun h => by simp [h] at hc
    have hmem : s + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hp
    have hle : (s + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
      Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum fun _ e => e) hmem
    have hpos : 0 < (s + Finsupp.single i 1).sum (fun _ e => e) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      omega
    exact Nat.lt_of_lt_of_le hpos hle)]
  intro s hs
  have hc : (MvPolynomial.pderiv i P).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hc
  have hp : P.coeff (s + Finsupp.single i 1) ≠ 0 := fun h => by simp [h] at hc
  have hmem : s + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hp
  have hle : (s + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum fun _ e => e) hmem
  have hsum : (s + Finsupp.single i 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

private theorem exists_pderiv_ne_zero_of_totalDegree_pos {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {P : MvPolynomial (Fin m) F} (hpos : 0 < P.totalDegree) :
    ∃ i : Fin m, MvPolynomial.pderiv i P ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : ∀ s ∈ P.support, s.sum (fun _ e => e) = 0 := by
    intro s hs
    have hcs : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hzero : ∀ i : Fin m, s i = 0 := by
      intro i
      by_contra hsi
      have h1 : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr hsi
      let t : Fin m →₀ ℕ := s - Finsupp.single i 1
      have hts : t + Finsupp.single i 1 = s := by
        ext j
        change s j - Finsupp.single i 1 j + Finsupp.single i 1 j = s j
        by_cases hji : i = j
        · subst hji; simp [Nat.sub_add_cancel h1]
        · simp [hji]
      have hcoeff := congrArg (fun q : MvPolynomial (Fin m) F => q.coeff t) (hall i)
      rw [MvPolynomial.coeff_pderiv, hts, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
      have hti : (t i : F) + 1 = (s i : F) := by
        have hti' : t i + 1 = s i := by
          have := congrFun (congrArg DFunLike.coe hts) i
          simpa [Finsupp.single_apply] using this
        exact_mod_cast hti'
      rw [hti] at hcoeff
      have hsiF : (s i : F) ≠ 0 := Nat.cast_ne_zero.mpr hsi
      exact hcs (mul_left_cancel₀ hsiF (by rw [mul_comm, hcoeff, mul_zero]))
    have hs0 : s = 0 := by ext i; exact hzero i
    subst hs0; simp
  have htd0 : P.totalDegree = 0 := by
    rw [MvPolynomial.totalDegree]
    exact le_antisymm (Finset.sup_le fun s hs => le_of_eq (h0 s hs)) (Nat.zero_le _)
  omega

/-- Elementary char-0 Jacobian injectivity criterion: if the `m × m` Jacobian submatrix
`(∂_{piv j} g_i)` has nonzero determinant at some point `x₀ : Fin n → F`, then
`aeval g : F[X_0..X_{m-1}] →ₐ[F] F[X_0..X_{n-1}]` is injective. -/
theorem aeval_injective_of_jacobian {F : Type*} [Field F] [CharZero F]
    {m n : ℕ} (g : Fin m → MvPolynomial (Fin n) F)
    (piv : Fin m → Fin n) (x₀ : Fin n → F)
    (hdet : (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval x₀ (MvPolynomial.pderiv (piv j) (g i))).det ≠ 0) :
    Function.Injective (MvPolynomial.aeval (R := F) g) := by
  let J : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) F) :=
    Matrix.of fun i j => MvPolynomial.pderiv (piv j) (g i)
  have hdet_poly : J.det ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval x₀) h0
    rw [map_zero] at hev
    have hmap : MvPolynomial.eval x₀ J.det =
        ((MvPolynomial.eval x₀).mapMatrix J).det :=
      RingHom.map_det (MvPolynomial.eval x₀) J
    rw [hmap] at hev
    exact hdet hev
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hPne
  classical
  have hex : ∃ d : ℕ, ∃ Q : MvPolynomial (Fin m) F,
      Q ≠ 0 ∧ MvPolynomial.aeval g Q = 0 ∧ Q.totalDegree = d :=
    ⟨P.totalDegree, P, hPne, hP, rfl⟩
  let dmin := Nat.find hex
  obtain ⟨Q, hQne, hQ0, hQdeg⟩ := Nat.find_spec hex
  by_cases hd0 : dmin = 0
  · have hQt0 : Q.totalDegree = 0 := hQdeg.trans hd0
    have hQc : Q = MvPolynomial.C (Q.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQt0
    rw [hQc, MvPolynomial.aeval_C] at hQ0
    have hc0 : Q.coeff 0 = 0 := MvPolynomial.C_injective _ _ (hQ0.trans (map_zero _).symm)
    exact hQne (by rw [hQc, hc0, map_zero])
  · have hpos : 0 < Q.totalDegree := by omega
    obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero_of_totalDegree_pos hpos
    let v : Fin m → MvPolynomial (Fin n) F := fun i => MvPolynomial.aeval g (MvPolynomial.pderiv i
      Q)
    have hJTv : J.transpose.mulVec v = 0 := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, J,
        Matrix.of_apply, v]
      have hcr := polynomial_chain_rule g Q (piv j)
      rw [hQ0, map_zero] at hcr
      calc
        ∑ i : Fin m, MvPolynomial.pderiv (piv j) (g i) * MvPolynomial.aeval g (MvPolynomial.pderiv i
          Q)
          = ∑ i : Fin m, MvPolynomial.aeval g (MvPolynomial.pderiv i Q) * MvPolynomial.pderiv (piv
            j) (g i) :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = 0 := hcr.symm
    have hadj := congrArg (fun u => J.transpose.adjugate.mulVec u) hJTv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
    have hvi₀ : J.det * v i₀ = 0 := by
      have := congrFun hadj i₀
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    have hv0 : v i₀ = 0 := (mul_eq_zero.mp hvi₀).resolve_left hdet_poly
    have hlt : (MvPolynomial.pderiv i₀ Q).totalDegree < dmin := by
      dsimp only [dmin]; rw [← hQdeg]; exact pderiv_totalDegree_lt hi₀
    exact Nat.find_min hex hlt ⟨MvPolynomial.pderiv i₀ Q, hi₀, hv0, rfl⟩

/-- The seed-coordinate coefficient morphism is dominant in characteristic zero. -/
theorem seedCoordinate_injective (F : Type*) [Field F] [CharZero F] :
    Function.Injective (aeval (R := F) (seedCoordinate F)) := by
  apply aeval_injective_of_jacobian (seedCoordinate F) cols40
    (fun j ↦ (tinySeedZ j : F))
  change ((eval (fun j ↦ (tinySeedZ j : F))).mapMatrix (jacobian40 F)).det ≠ 0
  rw [eval_jacobian40]
  exact seed_dPhi_minor_ne_zero_at_seed F

private theorem aeval_orbitCoordinates {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (g : Fin 40 → S) (i : Fin 40) :
    aeval g (orbitCoordinates (X : Fin 40 → MvPolynomial (Fin 40) R) i) =
      orbitCoordinates g i := by
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X] using
    (map_orbitCoordinates (aeval g).toRingHom (X : Fin 40 → MvPolynomial (Fin 40) R) i)

private theorem aeval_seedCoordinates {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (g : Fin 40 → S) (i : Fin 40) :
    aeval g (seedCoordinates (X : Fin 40 → MvPolynomial (Fin 40) R) i) =
      seedCoordinates g i := by
  have h : (fun j ↦ aeval g (seedCoordinates (X : Fin 40 → MvPolynomial (Fin 40) R) j)) =
      seedCoordinates g := by
    apply (orbitLinearEquiv S).injective
    funext j
    change orbitCoordinates (fun k ↦ aeval g (seedCoordinates X k)) j =
      orbitCoordinates (seedCoordinates g) j
    rw [orbitCoordinates_seedCoordinates]
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      orbitCoordinates_seedCoordinates, aeval_X] using
      (map_orbitCoordinates (aeval (R := R) g).toRingHom (seedCoordinates X) j).symm
  exact congrFun h i

/-- The integral linear change to orbit coordinates is an automorphism. -/
def orbitChange (R : Type*) [CommRing R] :
    MvPolynomial (Fin 40) R ≃ₐ[R] MvPolynomial (Fin 40) R :=
  AlgEquiv.ofAlgHom
    (aeval (orbitCoordinates X)) (aeval (seedCoordinates X))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, aeval_seedCoordinates]
      exact congrFun (seedCoordinates_orbitCoordinates X) i)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, aeval_orbitCoordinates]
      exact congrFun (orbitCoordinates_seedCoordinates X) i)

private theorem orbitChange_X (R : Type*) [CommRing R] (i : Fin 40) :
    orbitChange R (X i) = orbitCoordinates (X : Fin 40 → MvPolynomial (Fin 40) R) i := by
  change aeval (R := R) (orbitCoordinates X) (X i) = _
  rw [aeval_X]

theorem PhiAlgHom_eq_comp (R : Type*) [CommRing R] :
    PhiAlgHom R = (aeval (seedCoordinate R)).comp (orbitChange R).toAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  change aeval (R := R) (Phi R) (X i) =
    aeval (R := R) (seedCoordinate R) (orbitChange R (X i))
  rw [aeval_X, orbitChange_X]
  exact (aeval_orbitCoordinates (R := R) (seedCoordinate R) i).symm

/-- Dominance of the actual orbit-coordinate Pfaffian family. -/
theorem PhiAlgHom_injective (F : Type*) [Field F] [CharZero F] :
    Function.Injective (PhiAlgHom F) := by
  rw [PhiAlgHom_eq_comp]
  exact (seedCoordinate_injective F).comp (orbitChange F).injective

end Dominance

/-- Coordinate ring of the Pfaffian parameter space. -/
abbrev PfaffianPoly := MvPolynomial (Fin 42) ℂ

/-- Function field of the Pfaffian parameter space. -/
abbrev PfaffianField := FractionRing PfaffianPoly

/-- The dominant family embeds the universal coefficient function field. -/
def genericToPfaffian : QcrSymbols.GenericField →+* PfaffianField :=
  IsFractionRing.lift (g := (algebraMap PfaffianPoly PfaffianField).comp
    (PhiAlgHom ℂ).toRingHom)
    ((IsFractionRing.injective PfaffianPoly PfaffianField).comp
      (PhiAlgHom_injective ℂ))

instance : Algebra QcrSymbols.GenericField PfaffianField :=
  genericToPfaffian.toAlgebra

theorem genericToPfaffian_injective : Function.Injective genericToPfaffian :=
  genericToPfaffian.injective

@[simp] theorem genericToPfaffian_algebraMap (P : QcrSymbols.ParamPoly) :
    genericToPfaffian (algebraMap QcrSymbols.ParamPoly QcrSymbols.GenericField P) =
      algebraMap PfaffianPoly PfaffianField (PhiAlgHom ℂ P) :=
  IsFractionRing.lift_algebraMap _ P

/-- The generic hypersurface transported along the dominant parameter morphism. -/
def pfaffianGenericF : MvPolynomial (Fin 6) PfaffianField :=
  MvPolynomial.map genericToPfaffian QcrSymbols.genericF

theorem pfaffianGenericF_eq :
    pfaffianGenericF =
      MvPolynomial.map (algebraMap PfaffianPoly PfaffianField) (pfaffianF ℂ) := by
  have hm : genericToPfaffian.comp
      (algebraMap QcrSymbols.ParamPoly QcrSymbols.GenericField) =
      (algebraMap PfaffianPoly PfaffianField).comp
        (PhiAlgHom ℂ : QcrSymbols.ParamPoly →+* PfaffianPoly) := by
    apply RingHom.ext
    intro P
    exact genericToPfaffian_algebraMap P
  unfold pfaffianGenericF QcrSymbols.genericF
  rw [MvPolynomial.map_map, hm, ← MvPolynomial.map_map, map_universalF ℂ]

/-- The integral open locus where the seed-coordinate Jacobian minor is invertible. -/
abbrev SpreadU (R : Type*) [CommRing R] := Localization.Away (jacDet40 R)

/-- Canonical coefficient morphism on the Jacobian open. -/
def spreadPhi (R : Type*) [CommRing R] :
    MvPolynomial (Fin 40) R →ₐ[R] SpreadU R :=
  (IsScalarTower.toAlgHom R (MvPolynomial (Fin 42) R) (SpreadU R)).comp (PhiAlgHom R)

theorem spreadJacDet_isUnit (R : Type*) [CommRing R] :
    IsUnit (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (jacDet40 R)) :=
  IsLocalization.Away.algebraMap_isUnit (jacDet40 R)

instance spreadAlgebra (R : Type*) [CommRing R] :
    Algebra (MvPolynomial (Fin 40) R) (SpreadU R) :=
  (spreadPhi R).toRingHom.toAlgebra

instance spreadScalarTower (R : Type*) [CommRing R] :
    IsScalarTower R (MvPolynomial (Fin 40) R) (SpreadU R) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ (spreadPhi R).commutes r |>.symm

/-- Additional certified integer avoidance constants; geometric discriminants must
be added when their polynomial certificates are available. -/
def extraFactor (R : Type*) [CommRing R] : MvPolynomial (Fin 42) R :=
  jacDet40 R * C (B7Mat.det : R) * C (M_SL : R) * C (M_FL : R) * X 0

abbrev SpreadU_extra (R : Type*) [CommRing R] := Localization.Away (extraFactor R)

section JacobianKernel

variable {R : Type*} [CommRing R]

/-- The pivot and free blocks of a forty-by-forty-two Jacobian. -/
def headMatrix (M : Matrix (Fin 40) (Fin 42) R) : Matrix (Fin 40) (Fin 40) R :=
  M.submatrix id cols40

def tailMatrix (M : Matrix (Fin 40) (Fin 42) R) : Matrix (Fin 40) (Fin 2) R :=
  M.submatrix id (Fin.natAdd 40)

theorem splitJacobian (M : Matrix (Fin 40) (Fin 42) R) (v : Fin 42 → R) :
    M.mulVec v =
      (headMatrix M).mulVec (fun j ↦ v (cols40 j)) +
        (tailMatrix M).mulVec (fun j ↦ v (Fin.natAdd 40 j)) := by
  funext i
  change (∑ j : Fin (40 + 2), M i j * v j) = _
  rw [Fin.sum_univ_add]
  rfl

/-- Solve the pivot coordinates from the two free coordinates. -/
def kernelLift (M : Matrix (Fin 40) (Fin 42) R) (b : Fin 2 → R) : Fin 42 → R :=
  Fin.append (-((headMatrix M)⁻¹.mulVec ((tailMatrix M).mulVec b))) b

@[simp] theorem kernelLift_pivot (M : Matrix (Fin 40) (Fin 42) R)
    (b : Fin 2 → R) (i : Fin 40) :
    kernelLift M b (cols40 i) = -((headMatrix M)⁻¹.mulVec ((tailMatrix M).mulVec b)) i :=
  Fin.append_left _ _ i

@[simp] theorem kernelLift_free (M : Matrix (Fin 40) (Fin 42) R)
    (b : Fin 2 → R) (i : Fin 2) :
    kernelLift M b (Fin.natAdd 40 i) = b i :=
  Fin.append_right _ _ i

theorem kernelLift_mem (M : Matrix (Fin 40) (Fin 42) R)
    (hu : IsUnit (headMatrix M).det) (b : Fin 2 → R) :
    M.mulVec (kernelLift M b) = 0 := by
  rw [splitJacobian]
  simp only [kernelLift_pivot, kernelLift_free]
  change (headMatrix M).mulVec (-((headMatrix M)⁻¹.mulVec
    ((tailMatrix M).mulVec b))) + (tailMatrix M).mulVec b = 0
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mulVec, neg_add_cancel]

/-- Over any ring, an invertible pivot block identifies the Jacobian kernel with
exactly two free coordinates. This is a statement about the actual kernel module. -/
def jacobianKernelEquiv (M : Matrix (Fin 40) (Fin 42) R)
    (hu : IsUnit (headMatrix M).det) :
    LinearMap.ker M.mulVecLin ≃ₗ[R] (Fin 2 → R) where
  toFun v := fun j ↦ v.1 (Fin.natAdd 40 j)
  invFun b := ⟨kernelLift M b, kernelLift_mem M hu b⟩
  left_inv v := by
    have hz : M.mulVec v.1 = 0 := v.2
    have hw := kernelLift_mem M hu (fun j ↦ v.1 (Fin.natAdd 40 j))
    rw [splitJacobian] at hz hw
    simp only [kernelLift_free] at hw
    have hp : (fun j ↦ kernelLift M (fun j ↦ v.1 (Fin.natAdd 40 j)) (cols40 j)) =
        (fun j ↦ v.1 (cols40 j)) := by
      apply Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
      exact add_right_cancel (hw.trans hz.symm)
    apply Subtype.ext
    funext i
    refine Fin.addCases (m := 40) (n := 2) (fun j ↦ ?_) (fun j ↦ ?_) i
    · exact congrFun hp j
    · exact kernelLift_free M (fun j ↦ v.1 (Fin.natAdd 40 j)) j
  right_inv b := funext (kernelLift_free M b)
  map_add' v w := rfl
  map_smul' a v := rfl

end JacobianKernel

/-- The full integral Jacobian on the open parameter space. -/
def spreadJacobian (R : Type*) [CommRing R] : Matrix (Fin 40) (Fin 42) (SpreadU R) :=
  fun (i : Fin 40) (j : Fin 42) ↦
    algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (pderiv j (seedCoordinate R i))

theorem spreadJacobian_head_isUnit (R : Type*) [CommRing R] :
    IsUnit (headMatrix (spreadJacobian R)).det := by
  change IsUnit (((algebraMap (MvPolynomial (Fin 42) R) (SpreadU R)).mapMatrix
    (jacobian40 R)).det)
  rw [← RingHom.map_det]
  exact spreadJacDet_isUnit R

/-- The full Jacobian kernel is free on its two solved coordinate vectors,
including over rings of positive characteristic. -/
def spreadTangentBasis (R : Type*) [CommRing R] :
    Module.Basis (Fin 2) (SpreadU R) (LinearMap.ker (spreadJacobian R).mulVecLin) :=
  (Pi.basisFun (SpreadU R) (Fin 2)).map
    (jacobianKernelEquiv (spreadJacobian R) (spreadJacobian_head_isUnit R)).symm

@[simp] theorem spreadTangentBasis_apply (R : Type*) [CommRing R] (k : Fin 2) :
    (spreadTangentBasis R k).1 = kernelLift (spreadJacobian R) (Pi.single k 1) := by
  simp only [spreadTangentBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

/-! The two seed tangent vectors solve the certified forty-variable system over ℚ. -/

/-- Seed Jacobian over the rationals. -/
def seedJacQ : Matrix (Fin 40) (Fin 42) ℚ :=
  dPhi (fun j ↦ (tinySeedZ j : ℚ))

def seedMinorQ : Matrix (Fin 40) (Fin 40) ℚ :=
  seedJacQ.submatrix id cols40

theorem seedMinorQ_det_ne_zero : seedMinorQ.det ≠ 0 :=
  seed_dPhi_minor_ne_zero_at_seed ℚ

/-- Column forty or forty-one of the full seed Jacobian. -/
def seedTailQ (k : Fin 2) : Fin 40 → ℚ :=
  fun i ↦ seedJacQ i (Fin.natAdd 40 k)

/-- Kernel vector whose two free coordinates are the `k`-th standard basis vector. -/
def seedTan (k : Fin 2) : Fin 42 → ℚ :=
  Fin.append (-(seedMinorQ⁻¹.mulVec (seedTailQ k))) (Pi.single k 1)

def seedTan1 : Fin 42 → ℚ := seedTan 0
def seedTan2 : Fin 42 → ℚ := seedTan 1

@[simp] theorem seedTan_free (k j : Fin 2) :
    seedTan k (Fin.natAdd 40 j) = (Pi.single k (1 : ℚ) : Fin 2 → ℚ) j :=
  Fin.append_right _ _ j

@[simp] theorem seedTan_pivot (k : Fin 2) (i : Fin 40) :
    seedTan k (cols40 i) = -(seedMinorQ⁻¹.mulVec (seedTailQ k)) i :=
  Fin.append_left _ _ i

theorem seedTan_ker (k : Fin 2) : seedJacQ.mulVec (seedTan k) = 0 := by
  have hs : seedMinorQ.mulVec (seedMinorQ⁻¹.mulVec (seedTailQ k)) = seedTailQ k := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr seedMinorQ_det_ne_zero),
      Matrix.one_mulVec]
  funext i
  change (∑ j : Fin (40 + 2), seedJacQ i j * seedTan k j) = 0
  rw [Fin.sum_univ_add]
  have hp : (∑ j : Fin 40, seedJacQ i (Fin.castAdd 2 j) *
      seedTan k (Fin.castAdd 2 j)) = -(seedTailQ k i) := by
    change (seedMinorQ.mulVec (-(seedMinorQ⁻¹.mulVec (seedTailQ k)))) i = _
    rw [Matrix.mulVec_neg, hs]
    rfl
  rw [hp]
  simp only [seedTan_free]
  simp [seedTailQ, Pi.single_apply, mul_ite]

theorem seedTan1_ker : seedJacQ.mulVec seedTan1 = 0 := seedTan_ker 0

theorem seedTan2_ker : seedJacQ.mulVec seedTan2 = 0 := seedTan_ker 1

theorem seedTan1_free_coordinates : seedTan1 40 = 1 ∧ seedTan1 41 = 0 :=
  ⟨seedTan_free 0 0, seedTan_free 0 1⟩

theorem seedTan2_free_coordinates : seedTan2 40 = 0 ∧ seedTan2 41 = 1 :=
  ⟨seedTan_free 1 0, seedTan_free 1 1⟩

theorem seedTan_linearIndependent : LinearIndependent ℚ seedTan := by
  apply LinearIndependent.of_comp
    (LinearMap.funLeft ℚ ℚ (fun j : Fin 2 ↦ Fin.natAdd 40 j))
  change LinearIndependent ℚ
    (fun k : Fin 2 ↦ fun j : Fin 2 ↦ seedTan k (Fin.natAdd 40 j))
  simp_rw [seedTan_free]
  exact Pi.linearIndependent_single_one (Fin 2) ℚ

section JacobianCokernel

open Module

variable {S M N P : Type*} [CommRing S]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  [AddCommGroup P] [Module S P]

/-- Retraction of the Jacobian relations, obtained by solving their pivot block. -/
def jacobianRetraction (v : Basis (Fin 42) S M) (w : Basis (Fin 40) S N)
    (f : N →ₗ[S] M) : M →ₗ[S] N :=
  w.equivFun.symm.toLinearMap ∘ₗ
    ((LinearMap.toMatrix w v f).submatrix cols40 id)⁻¹.mulVecLin ∘ₗ
      LinearMap.funLeft S S cols40 ∘ₗ v.equivFun.toLinearMap

theorem jacobianRetraction_comp (v : Basis (Fin 42) S M) (w : Basis (Fin 40) S N)
    (f : N →ₗ[S] M)
    (hu : IsUnit ((LinearMap.toMatrix w v f).submatrix cols40 id).det) :
    jacobianRetraction v w f ∘ₗ f = LinearMap.id := by
  apply w.ext
  intro j
  apply w.equivFun.injective
  simp only [jacobianRetraction, LinearMap.comp_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  change ((LinearMap.toMatrix w v f).submatrix cols40 id)⁻¹.mulVec
    (fun i ↦ v.equivFun (f (w j)) (cols40 i)) = w.equivFun (w j)
  have hc : (fun i ↦ v.equivFun (f (w j)) (cols40 i)) =
      ((LinearMap.toMatrix w v f).submatrix cols40 id).mulVec (Pi.single j 1) := by
    funext i
    simp [LinearMap.toMatrix_apply]
  rw [hc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  funext i
  simp [Pi.single_apply, eq_comm]

theorem jacobianRetraction_free (v : Basis (Fin 42) S M) (w : Basis (Fin 40) S N)
    (f : N →ₗ[S] M) (j : Fin 2) :
    jacobianRetraction v w f (v (Fin.natAdd 40 j)) = 0 := by
  have hz : (fun i : Fin 40 ↦ v.equivFun (v (Fin.natAdd 40 j)) (cols40 i)) = 0 := by
    funext i
    simp only [Basis.equivFun_self, Pi.zero_apply]
    split_ifs with h
    · have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, cols40] at hv
      omega
    · rfl
  change w.equivFun.symm
    (((LinearMap.toMatrix w v f).submatrix cols40 id)⁻¹.mulVec
      (fun i ↦ v.equivFun (v (Fin.natAdd 40 j)) (cols40 i))) = 0
  rw [hz, Matrix.mulVec_zero, map_zero]

theorem jacobianRetraction_pivots (v : Basis (Fin 42) S M) (w : Basis (Fin 40) S N)
    (f : N →ₗ[S] M)
    (hu : IsUnit ((LinearMap.toMatrix w v f).submatrix cols40 id).det) :
    LinearIndependent S (jacobianRetraction v w f ∘ v ∘ cols40) := by
  let H := (LinearMap.toMatrix w v f).submatrix cols40 id
  let e : (Fin 40 → S) →ₗ[S] N := w.equivFun.symm.toLinearMap ∘ₗ H⁻¹.mulVecLin
  have he : Function.Injective e :=
    w.equivFun.symm.injective.comp (Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det H hu)))
  have hli := (Pi.linearIndependent_single_one (Fin 40) S).map' e
    (LinearMap.ker_eq_bot.mpr he)
  convert hli using 1
  funext j
  change w.equivFun.symm (H⁻¹.mulVec
    (fun i ↦ v.equivFun (v (cols40 j)) (cols40 i))) =
    w.equivFun.symm (H⁻¹.mulVec (Pi.single j 1))
  congr 2
  funext i
  by_cases h : j = i
  · subst i; simp
  · have hc : cols40 j ≠ cols40 i := fun he ↦ h (Fin.ext (congrArg (fun k : Fin 42 ↦ k.val) he))
    simp only [Basis.equivFun_self, Pi.single_apply, ite_eq_right hc, ite_eq_right (Ne.symm h)]

/-- The free coordinates form a basis of the cokernel of the Jacobian relations. -/
def jacobianCokernelBasis (v : Basis (Fin 42) S M) (w : Basis (Fin 40) S N)
    (f : N →ₗ[S] M) (g : M →ₗ[S] P)
    (hu : IsUnit ((LinearMap.toMatrix w v f).submatrix cols40 id).det)
    (hex : Function.Exact f g) (hgs : Function.Surjective g) : Basis (Fin 2) S P := by
  refine Basis.ofSplitExact (s := jacobianRetraction v w f) (f := f) (g := g)
    (jacobianRetraction_comp v w f hu) hex hgs v
    (a := Fin.natAdd 40) (b := cols40) (Fin.natAdd_injective 2 40)
    (jacobianRetraction_free v w f) (jacobianRetraction_pivots v w f hu) ?_
  rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
  intro i
  refine Fin.addCases (m := 40) (n := 2) (fun j ↦ ?_) (fun j ↦ ?_) i
  · exact Or.inr ⟨j, rfl⟩
  · exact Or.inl ⟨j, rfl⟩

@[simp] theorem jacobianCokernelBasis_apply
    (v : Basis (Fin 42) S M) (w : Basis (Fin 40) S N)
    (f : N →ₗ[S] M) (g : M →ₗ[S] P)
    (hu : IsUnit ((LinearMap.toMatrix w v f).submatrix cols40 id).det)
    (hex : Function.Exact f g) (hgs : Function.Surjective g) (j : Fin 2) :
    jacobianCokernelBasis v w f g hu hex hgs j = g (v (Fin.natAdd 40 j)) := by
  simp [jacobianCokernelBasis]

end JacobianCokernel

section SpreadDifferentials

open scoped TensorProduct
open Module

variable (R : Type*) [CommRing R]

/-- Absolute differentials on the Jacobian open retain all forty-two coordinates. -/
def spreadAbsoluteBasis :
    Basis (Fin 42) (SpreadU R) (KaehlerDifferential R (SpreadU R)) :=
  ((KaehlerDifferential.mvPolynomialBasis R (Fin 42)).baseChange (SpreadU R)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R
      (MvPolynomial (Fin 42) R) (SpreadU R))

@[simp] theorem spreadAbsoluteBasis_apply (i : Fin 42) :
    spreadAbsoluteBasis R i = KaehlerDifferential.D R (SpreadU R)
      (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X i)) := by
  simp [spreadAbsoluteBasis,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply]

theorem spreadAbsoluteBasis_repr_D (p : MvPolynomial (Fin 42) R) (i : Fin 42) :
    (spreadAbsoluteBasis R).repr (KaehlerDifferential.D R (SpreadU R)
      (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) p)) i =
    algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (pderiv i p) := by
  simp [spreadAbsoluteBasis, Basis.map_repr,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Algebra.smul_def]

/-- The actual orbit-coordinate minor is a unit on the seed-normalized open. -/
theorem spreadPhiJacobian_isUnit :
    IsUnit (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (PhiJacobian40 R).det) := by
  rw [PhiJacobian40_eq, Matrix.det_mul, map_mul]
  apply IsUnit.mul _ (spreadJacDet_isUnit R)
  have ht := (orbitLinearEquiv (MvPolynomial (Fin 42) R)).isUnit_det
    (Pi.basisFun _ _) (Pi.basisFun _ _)
  exact (show IsUnit _ from by
    simpa only [LinearMap.toMatrix_eq_toMatrix'] using ht).map _

/-- The coefficient differentials before imposing the relative relations. -/
def spreadCoefficientBasis : Basis (Fin 40) (SpreadU R)
    ((SpreadU R) ⊗[MvPolynomial (Fin 40) R]
      KaehlerDifferential R (MvPolynomial (Fin 40) R)) :=
  (KaehlerDifferential.mvPolynomialBasis R (Fin 40)).baseChange (SpreadU R)

/-- Matrix of the coefficient relations in absolute differential coordinates. -/
theorem spreadRelationMatrix :
    (LinearMap.toMatrix (spreadCoefficientBasis R) (spreadAbsoluteBasis R)
      (KaehlerDifferential.mapBaseChange R (MvPolynomial (Fin 40) R) (SpreadU R))).submatrix
        cols40 id =
      ((PhiJacobian40 R).transpose).map
        (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R)) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, LinearMap.toMatrix_apply,
    spreadCoefficientBasis, Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  change (spreadAbsoluteBasis R).repr (KaehlerDifferential.D R (SpreadU R)
    (algebraMap (MvPolynomial (Fin 40) R) (SpreadU R) (X j))) (cols40 i) =
      algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (pderiv (cols40 i) (Phi R j))
  have hx : algebraMap (MvPolynomial (Fin 40) R) (SpreadU R) (X j) =
      algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (Phi R j) := by
    change algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (PhiAlgHom R (X j)) = _
    exact congrArg (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R)) (PhiAlgHom_X R j)
  rw [hx, spreadAbsoluteBasis_repr_D]

theorem spreadRelationMatrix_isUnit :
    IsUnit ((LinearMap.toMatrix (spreadCoefficientBasis R) (spreadAbsoluteBasis R)
      (KaehlerDifferential.mapBaseChange R (MvPolynomial (Fin 40) R) (SpreadU R))).submatrix
        cols40 id).det := by
  rw [spreadRelationMatrix]
  change IsUnit (((algebraMap (MvPolynomial (Fin 42) R) (SpreadU R)).mapMatrix
    (PhiJacobian40 R).transpose).det)
  rw [← RingHom.map_det, Matrix.det_transpose]
  exact spreadPhiJacobian_isUnit R

/-- The relative Kähler module is free on precisely the two unpivoted coordinates. -/
def spreadKaehlerBasis : Basis (Fin 2) (SpreadU R)
    (KaehlerDifferential (MvPolynomial (Fin 40) R) (SpreadU R)) :=
  jacobianCokernelBasis (spreadAbsoluteBasis R) (spreadCoefficientBasis R)
    (KaehlerDifferential.mapBaseChange R (MvPolynomial (Fin 40) R) (SpreadU R))
    (KaehlerDifferential.map R (MvPolynomial (Fin 40) R) (SpreadU R) (SpreadU R))
    (spreadRelationMatrix_isUnit R)
    (KaehlerDifferential.exact_mapBaseChange_map R (MvPolynomial (Fin 40) R) (SpreadU R))
    (KaehlerDifferential.map_surjective R (MvPolynomial (Fin 40) R) (SpreadU R))

@[simp] theorem spreadKaehlerBasis_apply (j : Fin 2) :
    spreadKaehlerBasis R j =
      KaehlerDifferential.D (MvPolynomial (Fin 40) R) (SpreadU R)
        (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X (Fin.natAdd 40 j))) := by
  simp only [spreadKaehlerBasis, jacobianCokernelBasis_apply, spreadAbsoluteBasis_apply,
    KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]

instance : Module.Free (SpreadU R)
    (KaehlerDifferential (MvPolynomial (Fin 40) R) (SpreadU R)) :=
  Module.Free.of_basis (spreadKaehlerBasis R)

instance : Module.Finite (SpreadU R)
    (KaehlerDifferential (MvPolynomial (Fin 40) R) (SpreadU R)) :=
  Module.Finite.of_basis (spreadKaehlerBasis R)

end SpreadDifferentials

section GenericDifferentials

open Module QcrSymbols
open scoped TensorProduct

/-- Coefficient-polynomial scalars on the Pfaffian function field use the family map. -/
instance pfaffianCoefficientAlgebra : Algebra ParamPoly PfaffianField :=
  ((algebraMap PfaffianPoly PfaffianField).comp (PhiAlgHom ℂ).toRingHom).toAlgebra

instance pfaffianCoefficientScalarTower : IsScalarTower ℂ ParamPoly PfaffianField := by
  apply IsScalarTower.of_algebraMap_eq
  intro z
  change algebraMap ℂ PfaffianField z =
    algebraMap PfaffianPoly PfaffianField (PhiAlgHom ℂ (algebraMap ℂ ParamPoly z))
  rw [(PhiAlgHom ℂ).commutes]
  exact IsScalarTower.algebraMap_apply ℂ PfaffianPoly PfaffianField z

instance genericPfaffianScalarTower : IsScalarTower ParamPoly GenericField PfaffianField :=
  IsScalarTower.of_algebraMap_eq fun p ↦ (genericToPfaffian_algebraMap p).symm

instance genericComplexScalarTower : IsScalarTower ℂ GenericField PfaffianField := by
  apply IsScalarTower.of_algebraMap_eq
  intro z
  calc
    algebraMap ℂ PfaffianField z =
        algebraMap ParamPoly PfaffianField (algebraMap ℂ ParamPoly z) :=
      IsScalarTower.algebraMap_apply ℂ ParamPoly PfaffianField z
    _ = algebraMap GenericField PfaffianField
        (algebraMap ParamPoly GenericField (algebraMap ℂ ParamPoly z)) :=
      IsScalarTower.algebraMap_apply ParamPoly GenericField PfaffianField _
    _ = algebraMap GenericField PfaffianField (algebraMap ℂ GenericField z) := by
      rw [← IsScalarTower.algebraMap_apply ℂ ParamPoly GenericField]

/-- Absolute function-field differentials in the parameter coordinates. -/
def pfaffianAbsoluteBasis :
    Basis (Fin 42) PfaffianField (KaehlerDifferential ℂ PfaffianField) :=
  ((KaehlerDifferential.mvPolynomialBasis ℂ (Fin 42)).baseChange PfaffianField).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ PfaffianPoly PfaffianField)

@[simp] theorem pfaffianAbsoluteBasis_apply (i : Fin 42) :
    pfaffianAbsoluteBasis i = KaehlerDifferential.D ℂ PfaffianField
      (algebraMap PfaffianPoly PfaffianField (X i)) := by
  simp [pfaffianAbsoluteBasis,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply]

theorem pfaffianAbsoluteBasis_repr_D (p : PfaffianPoly) (i : Fin 42) :
    pfaffianAbsoluteBasis.repr (KaehlerDifferential.D ℂ PfaffianField
      (algebraMap PfaffianPoly PfaffianField p)) i =
      algebraMap PfaffianPoly PfaffianField (pderiv i p) := by
  simp [pfaffianAbsoluteBasis, Basis.map_repr,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Algebra.smul_def]

def pfaffianCoefficientBasis : Basis (Fin 40) PfaffianField
    (PfaffianField ⊗[ParamPoly] KaehlerDifferential ℂ ParamPoly) :=
  (KaehlerDifferential.mvPolynomialBasis ℂ (Fin 40)).baseChange PfaffianField

theorem pfaffianRelationMatrix :
    (LinearMap.toMatrix pfaffianCoefficientBasis pfaffianAbsoluteBasis
      (KaehlerDifferential.mapBaseChange ℂ ParamPoly PfaffianField)).submatrix cols40 id =
      (PhiJacobian40 ℂ).transpose.map (algebraMap PfaffianPoly PfaffianField) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, LinearMap.toMatrix_apply,
    pfaffianCoefficientBasis, Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  change pfaffianAbsoluteBasis.repr (KaehlerDifferential.D ℂ PfaffianField
    (algebraMap ParamPoly PfaffianField (X j))) (cols40 i) =
      algebraMap PfaffianPoly PfaffianField (pderiv (cols40 i) (Phi ℂ j))
  have hx : algebraMap ParamPoly PfaffianField (X j) =
      algebraMap PfaffianPoly PfaffianField (Phi ℂ j) := by
    exact congrArg (algebraMap PfaffianPoly PfaffianField) (PhiAlgHom_X ℂ j)
  rw [hx, pfaffianAbsoluteBasis_repr_D]

theorem pfaffianRelationMatrix_isUnit :
    IsUnit ((LinearMap.toMatrix pfaffianCoefficientBasis pfaffianAbsoluteBasis
      (KaehlerDifferential.mapBaseChange ℂ ParamPoly PfaffianField)).submatrix cols40 id).det := by
  rw [pfaffianRelationMatrix]
  change IsUnit (((algebraMap PfaffianPoly PfaffianField).mapMatrix
    (PhiJacobian40 ℂ).transpose).det)
  rw [← RingHom.map_det, Matrix.det_transpose]
  apply isUnit_iff_ne_zero.mpr
  simpa only [map_zero] using (IsFractionRing.injective PfaffianPoly PfaffianField).ne
    (PhiJacobian40_det_ne_zero (jacDet40_charZero_ne_zero ℂ))

/-- Relative basis before replacing the coefficient polynomial ring by its fraction field. -/
def pfaffianIntermediateBasis :
    Basis (Fin 2) PfaffianField (KaehlerDifferential ParamPoly PfaffianField) :=
  jacobianCokernelBasis pfaffianAbsoluteBasis pfaffianCoefficientBasis
    (KaehlerDifferential.mapBaseChange ℂ ParamPoly PfaffianField)
    (KaehlerDifferential.map ℂ ParamPoly PfaffianField PfaffianField)
    pfaffianRelationMatrix_isUnit
    (KaehlerDifferential.exact_mapBaseChange_map ℂ ParamPoly PfaffianField)
    (KaehlerDifferential.map_surjective ℂ ParamPoly PfaffianField)

@[simp] theorem pfaffianIntermediateBasis_apply (j : Fin 2) :
    pfaffianIntermediateBasis j = KaehlerDifferential.D ParamPoly PfaffianField
      (algebraMap PfaffianPoly PfaffianField (X (Fin.natAdd 40 j))) := by
  simp only [pfaffianIntermediateBasis, jacobianCokernelBasis_apply,
    pfaffianAbsoluteBasis_apply, KaehlerDifferential.map_D,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- Localizing the coefficient ring introduces no additional differential relations. -/
def genericKaehlerEquiv : KaehlerDifferential ParamPoly PfaffianField ≃ₗ[PfaffianField]
    KaehlerDifferential GenericField PfaffianField := by
  refine LinearEquiv.ofBijective
    (KaehlerDifferential.map ParamPoly GenericField PfaffianField PfaffianField) ⟨?_,
      KaehlerDifferential.map_surjective ParamPoly GenericField PfaffianField⟩
  rw [← LinearMap.ker_eq_bot,
    ← KaehlerDifferential.range_mapBaseChange ParamPoly GenericField PfaffianField]
  apply LinearMap.range_eq_bot.mpr
  exact Subsingleton.elim _ _

/-- The two actual coordinate differentials form an L-basis of Ω¹(L/K). -/
def pfaffianKaehlerBasis :
    Basis (Fin 2) PfaffianField (KaehlerDifferential GenericField PfaffianField) :=
  pfaffianIntermediateBasis.map genericKaehlerEquiv

@[simp] theorem pfaffianKaehlerBasis_apply (j : Fin 2) :
    pfaffianKaehlerBasis j = KaehlerDifferential.D GenericField PfaffianField
      (algebraMap PfaffianPoly PfaffianField (X (Fin.natAdd 40 j))) := by
  simp only [pfaffianKaehlerBasis, Basis.map_apply, pfaffianIntermediateBasis_apply]
  exact KaehlerDifferential.map_D ParamPoly GenericField PfaffianField PfaffianField _

instance : FiniteDimensional PfaffianField
    (KaehlerDifferential GenericField PfaffianField) :=
  Module.Finite.of_basis pfaffianKaehlerBasis

theorem pfaffianKaehler_finrank :
    Module.finrank PfaffianField (KaehlerDifferential GenericField PfaffianField) = 2 := by
  simpa using Module.finrank_eq_card_basis pfaffianKaehlerBasis

end GenericDifferentials

section ExteriorDifferentials

open Module QcrSymbols HodgeComputer.CechDeRham

/-- Exterior products of the two relative coordinate differentials. -/
def pfaffianDeRhamBasis (r : ℕ) : Basis (Set.powersetCard (Fin 2) r) PfaffianField
    (deRhamModule GenericField PfaffianField r) :=
  pfaffianKaehlerBasis.exteriorPower r

theorem pfaffianDeRham_finrank (r : ℕ) :
    Module.finrank PfaffianField (deRhamModule GenericField PfaffianField r) =
      Nat.choose 2 r := by
  change Module.finrank PfaffianField (⋀[PfaffianField]^r
    (KaehlerDifferential GenericField PfaffianField)) = _
  rw [exteriorPower.finrank_eq, pfaffianKaehler_finrank]

theorem pfaffianDeRham_two_finrank :
    Module.finrank PfaffianField (deRhamModule GenericField PfaffianField 2) = 1 := by
  rw [pfaffianDeRham_finrank]
  decide

/-- Every relative form of degree at least three vanishes. -/
theorem pfaffianDeRham_subsingleton (r : ℕ) (hr : 3 ≤ r) :
    Subsingleton (deRhamModule GenericField PfaffianField r) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt pfaffianKaehlerBasis
    pfaffianKaehlerBasis.span_eq r (by simpa only [Nat.card_fin] using (show 2 < r by omega))

theorem pfaffianDeRham_eq_zero (r : ℕ) (hr : 3 ≤ r)
    (ω : deRhamModule GenericField PfaffianField r) : ω = 0 :=
  (pfaffianDeRham_subsingleton r hr).elim ω 0

end ExteriorDifferentials

section EtaleCoordinates

open Module
open scoped TensorProduct

/-- Injectivity in the Jacobi–Zariski sequence kills the relative obstruction module. -/
theorem relativeH1_subsingleton
    (R A S : Type*) [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
    [Algebra.FormallySmooth R S]
    (hi : Function.Injective (KaehlerDifferential.mapBaseChange R A S)) :
    Subsingleton (Algebra.H1Cotangent A S) := by
  have hz (x : Algebra.H1Cotangent A S) : x = 0 := by
    have hd : Algebra.H1Cotangent.δ R A S x = 0 := hi (by
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange R A S).apply_apply_eq_zero x)
    obtain ⟨y, hy⟩ := (Algebra.H1Cotangent.exact_map_δ R A S x).mp hd
    rw [← hy, Subsingleton.elim y 0, map_zero]
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

/-- A bijective absolute differential map gives a formally étale relative map. -/
theorem formallyEtale_of_differential_bijective
    (R A S : Type*) [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
    [Algebra.FormallySmooth R S]
    (hf : Function.Bijective (KaehlerDifferential.mapBaseChange R A S)) :
    Algebra.FormallyEtale A S where
  subsingleton_kaehlerDifferential := by
    have hz (x : KaehlerDifferential A S) : x = 0 := by
      obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective R A S x
      obtain ⟨z, rfl⟩ := hf.surjective y
      exact (KaehlerDifferential.exact_mapBaseChange_map R A S).apply_apply_eq_zero z
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  subsingleton_h1Cotangent := relativeH1_subsingleton R A S hf.injective

variable (R : Type*) [CommRing R]

/-- The coefficient base with the two remaining parameter coordinates adjoined. -/
abbrev FreeParameterBase := MvPolynomial (Fin 2) (MvPolynomial (Fin 40) R)

/-- The requested relative coordinate map sends its two variables to `u₄₀,u₄₁`. -/
def spreadFreeParameterMap : FreeParameterBase R →ₐ[MvPolynomial (Fin 40) R] SpreadU R :=
  aeval fun j ↦ algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X (Fin.natAdd 40 j))

instance spreadFreeParameterAlgebra : Algebra (FreeParameterBase R) (SpreadU R) :=
  (spreadFreeParameterMap R).toRingHom.toAlgebra

instance spreadFreeParameterTower :
    IsScalarTower (MvPolynomial (Fin 40) R) (FreeParameterBase R) (SpreadU R) :=
  IsScalarTower.of_algebraMap_eq fun p ↦ (spreadFreeParameterMap R).commutes p |>.symm

/-- Smoothness over the forty coefficient coordinates follows from the split Jacobian. -/
instance spreadFormallySmooth :
    Algebra.FormallySmooth (MvPolynomial (Fin 40) R) (SpreadU R) where
  projective_kaehlerDifferential := inferInstance
  subsingleton_h1Cotangent := by
    apply relativeH1_subsingleton R (MvPolynomial (Fin 40) R) (SpreadU R)
    have hs := jacobianRetraction_comp (spreadAbsoluteBasis R) (spreadCoefficientBasis R)
      (KaehlerDifferential.mapBaseChange R (MvPolynomial (Fin 40) R) (SpreadU R))
      (spreadRelationMatrix_isUnit R)
    have hi : Function.LeftInverse
        (jacobianRetraction (spreadAbsoluteBasis R) (spreadCoefficientBasis R)
          (KaehlerDifferential.mapBaseChange R (MvPolynomial (Fin 40) R) (SpreadU R)))
        (KaehlerDifferential.mapBaseChange R (MvPolynomial (Fin 40) R) (SpreadU R)) := by
      intro x
      exact congrArg (fun f ↦ f x) hs
    exact hi.injective

/-- The two-coordinate differential map is an isomorphism, with the displayed bases. -/
theorem spreadFreeDifferential_bijective : Function.Bijective
    (KaehlerDifferential.mapBaseChange (MvPolynomial (Fin 40) R)
      (FreeParameterBase R) (SpreadU R)) := by
  let b := (KaehlerDifferential.mvPolynomialBasis (MvPolynomial (Fin 40) R) (Fin 2)).baseChange
    (SpreadU R)
  let e := b.equivFun.trans (spreadKaehlerBasis R).equivFun.symm
  have he : KaehlerDifferential.mapBaseChange (MvPolynomial (Fin 40) R)
      (FreeParameterBase R) (SpreadU R) = e.toLinearMap := by
    apply b.ext
    intro j
    have hx : algebraMap (FreeParameterBase R) (SpreadU R) (X j) =
        algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X (Fin.natAdd 40 j)) :=
      MvPolynomial.aeval_X _ _
    rw [show e.toLinearMap (b j) = spreadKaehlerBasis R j by
      change (spreadKaehlerBasis R).equivFun.symm (b.equivFun (b j)) = _
      apply (spreadKaehlerBasis R).equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      ext i
      simp only [Basis.equivFun_self]]
    simp only [b, Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, hx,
      spreadKaehlerBasis_apply]
  rw [he]
  exact e.bijective

/-- The Jacobian open is étale over the coefficient ring with `u₄₀,u₄₁` adjoined. -/
instance spreadEtale : Algebra.Etale (FreeParameterBase R) (SpreadU R) where
  formallyEtale := formallyEtale_of_differential_bijective (MvPolynomial (Fin 40) R)
    (FreeParameterBase R) (SpreadU R) (spreadFreeDifferential_bijective R)
  finitePresentation := by
    have : Algebra.FinitePresentation (MvPolynomial (Fin 40) R) (SpreadU R) :=
      Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R _ _
    exact Algebra.FinitePresentation.of_restrict_scalars_finitePresentation
      (MvPolynomial (Fin 40) R) (FreeParameterBase R) (SpreadU R)

end EtaleCoordinates

section CoordinateDerivations

open Module QcrSymbols HodgeComputer.CechDeRham

variable (R : Type*) [CommRing R]

/-- The two relative partial derivations, dual to the inverse-Jacobian basis. -/
def spreadCoordinateDerivation (j : Fin 2) :
    Derivation (MvPolynomial (Fin 40) R) (SpreadU R) (SpreadU R) :=
  ((spreadKaehlerBasis R).coord j).compDer
    (KaehlerDifferential.D (MvPolynomial (Fin 40) R) (SpreadU R))

@[simp] theorem spreadCoordinateDerivation_free (i j : Fin 2) :
    spreadCoordinateDerivation R i
      (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X (Fin.natAdd 40 j))) =
      if j = i then 1 else 0 := by
  change (spreadKaehlerBasis R).repr
    (KaehlerDifferential.D (MvPolynomial (Fin 40) R) (SpreadU R)
      (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X (Fin.natAdd 40 j)))) i = _
  rw [← spreadKaehlerBasis_apply, Basis.repr_self_apply]

/-- Every relative differential is explicitly recovered from the two dual derivations. -/
theorem spreadDifferential_expansion (a : SpreadU R) :
    KaehlerDifferential.D (MvPolynomial (Fin 40) R) (SpreadU R) a =
      ∑ j : Fin 2, spreadCoordinateDerivation R j a •
        KaehlerDifferential.D (MvPolynomial (Fin 40) R) (SpreadU R)
          (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X (Fin.natAdd 40 j))) := by
  change KaehlerDifferential.D (MvPolynomial (Fin 40) R) (SpreadU R) a =
    ∑ j : Fin 2, (spreadKaehlerBasis R).repr
      (KaehlerDifferential.D (MvPolynomial (Fin 40) R) (SpreadU R) a) j •
        KaehlerDifferential.D (MvPolynomial (Fin 40) R) (SpreadU R)
          (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X (Fin.natAdd 40 j)))
  simpa only [spreadKaehlerBasis_apply] using
    ((spreadKaehlerBasis R).sum_repr
      (KaehlerDifferential.D (MvPolynomial (Fin 40) R) (SpreadU R) a)).symm

/-- The unique top-degree basis vector is `du₄₀ ∧ du₄₁`, in the fixed order. -/
theorem pfaffianDeRhamBasis_top :
    pfaffianDeRhamBasis 2 ⟨Finset.univ, by simp⟩ =
      exteriorPower.ιMulti PfaffianField 2
        (fun j ↦ KaehlerDifferential.D GenericField PfaffianField
          (algebraMap PfaffianPoly PfaffianField (X (Fin.natAdd 40 j)))) := by
  rw [pfaffianDeRhamBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  have he : Set.powersetCard.ofFinEmbEquiv.symm
      (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin 2) 2) = OrderEmbedding.id (Fin 2) := by
    exact (Finset.orderEmbOfFin_unique' (by simp) (fun _ ↦ Finset.mem_univ _)).symm
  rw [he]
  congr 1
  funext j
  exact pfaffianKaehlerBasis_apply j

end CoordinateDerivations

section ExplicitInverseJacobian

open Module
open scoped BigOperators

/-- Polynomial derivations are determined by their coordinate values, with explicit coefficients. -/
theorem polynomialDerivation_formula {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra (MvPolynomial (Fin 42) R) S] [IsScalarTower R (MvPolynomial (Fin 42) R) S]
    (d : Derivation R (MvPolynomial (Fin 42) R) S) (p : MvPolynomial (Fin 42) R) :
    d p = ∑ i : Fin 42, algebraMap (MvPolynomial (Fin 42) R) S (pderiv i p) * d (X i) := by
  simpa only [map_sum, map_smul, KaehlerDifferential.mvPolynomialBasis_repr_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, Derivation.liftKaehlerDifferential_comp_D,
    Algebra.smul_def] using congrArg d.liftKaehlerDifferential
      ((KaehlerDifferential.mvPolynomialBasis R (Fin 42)).sum_repr
        (KaehlerDifferential.D R (MvPolynomial (Fin 42) R) p)).symm

variable (R : Type*) [CommRing R]

/-- The full Jacobian of the actual coefficient morphism on its integral open. -/
def spreadPhiJacobian : Matrix (Fin 40) (Fin 42) (SpreadU R) :=
  fun i j ↦ algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (pderiv j (Phi R i))

theorem spreadPhiJacobian_head_isUnit : IsUnit (headMatrix (spreadPhiJacobian R)).det := by
  change IsUnit (((algebraMap (MvPolynomial (Fin 42) R) (SpreadU R)).mapMatrix
    (PhiJacobian40 R)).det)
  rw [← RingHom.map_det]
  exact spreadPhiJacobian_isUnit R

/-- Each dual derivation solves all forty coefficient relations. -/
theorem spreadCoordinateDerivation_kernel (k : Fin 2) :
    (spreadPhiJacobian R).mulVec (fun j ↦ spreadCoordinateDerivation R k
      (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X j))) = 0 := by
  let d : Derivation R (MvPolynomial (Fin 42) R) (SpreadU R) :=
    ((spreadCoordinateDerivation R k).restrictScalars R).compAlgebraMap
      (MvPolynomial (Fin 42) R)
  funext i
  change (∑ j, algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (pderiv j (Phi R i)) *
    d (X j)) = 0
  rw [← polynomialDerivation_formula d (Phi R i)]
  change spreadCoordinateDerivation R k
    (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (Phi R i)) = 0
  have hx : algebraMap (MvPolynomial (Fin 40) R) (SpreadU R) (X i) =
      algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (Phi R i) :=
    congrArg (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R)) (PhiAlgHom_X R i)
  rw [← hx]
  exact (spreadCoordinateDerivation R k).map_algebraMap (X i)

/-- The lifted derivations are exactly the vectors obtained by the inverse Jacobian. -/
theorem spreadCoordinateDerivation_vector (k : Fin 2) :
    (fun j ↦ spreadCoordinateDerivation R k
      (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X j))) =
      kernelLift (spreadPhiJacobian R) (Pi.single k 1) := by
  let v : LinearMap.ker (spreadPhiJacobian R).mulVecLin :=
    ⟨(fun j ↦ spreadCoordinateDerivation R k
      (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X j))),
      spreadCoordinateDerivation_kernel R k⟩
  have he := congrArg Subtype.val
    ((jacobianKernelEquiv (spreadPhiJacobian R)
      (spreadPhiJacobian_head_isUnit R)).symm_apply_apply v)
  change kernelLift (spreadPhiJacobian R)
    (fun j ↦ spreadCoordinateDerivation R k
      (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X (Fin.natAdd 40 j)))) = _ at he
  have ht : (fun j ↦ spreadCoordinateDerivation R k
      (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X (Fin.natAdd 40 j)))) =
      Pi.single k 1 := by
    funext j
    simp only [spreadCoordinateDerivation_free, Pi.single_apply]
  rw [ht] at he
  exact he.symm

/-- Explicit inverse-matrix expression for each of the first forty differentials. -/
theorem spreadDifferential_pivot (i : Fin 40) :
    KaehlerDifferential.D (MvPolynomial (Fin 40) R) (SpreadU R)
      (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X (cols40 i))) =
    ∑ k : Fin 2, (-((headMatrix (spreadPhiJacobian R))⁻¹.mulVec
      ((tailMatrix (spreadPhiJacobian R)).mulVec (Pi.single k 1))) i) •
        KaehlerDifferential.D (MvPolynomial (Fin 40) R) (SpreadU R)
          (algebraMap (MvPolynomial (Fin 42) R) (SpreadU R) (X (Fin.natAdd 40 k))) := by
  rw [spreadDifferential_expansion]
  apply Finset.sum_congr rfl
  intro k _
  rw [congrFun (spreadCoordinateDerivation_vector R k) (cols40 i), kernelLift_pivot]

end ExplicitInverseJacobian

section IntegralExteriorDifferentials

open Module HodgeComputer.CechDeRham

variable (R : Type*) [CommRing R]

/-- The coefficient morphism is smooth of relative differential rank two on this open. -/
instance spreadSmoothCoefficientMap :
    Algebra.Smooth (MvPolynomial (Fin 40) R) (SpreadU R) := by
  let : Algebra.Smooth (MvPolynomial (Fin 40) R) (FreeParameterBase R) := {}
  exact Algebra.Smooth.comp (MvPolynomial (Fin 40) R) (FreeParameterBase R) (SpreadU R)

/-- Integral exterior bases, valid without a characteristic restriction. -/
def spreadDeRhamBasis (r : ℕ) : Basis (Set.powersetCard (Fin 2) r) (SpreadU R)
    (deRhamModule (MvPolynomial (Fin 40) R) (SpreadU R) r) :=
  (spreadKaehlerBasis R).exteriorPower r

theorem spreadDeRham_subsingleton (r : ℕ) (hr : 3 ≤ r) :
    Subsingleton (deRhamModule (MvPolynomial (Fin 40) R) (SpreadU R) r) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt (spreadKaehlerBasis R)
    (spreadKaehlerBasis R).span_eq r
    (by simpa only [Nat.card_fin] using (show 2 < r by omega))

theorem spreadDeRham_eq_zero (r : ℕ) (hr : 3 ≤ r)
    (ω : deRhamModule (MvPolynomial (Fin 40) R) (SpreadU R) r) : ω = 0 :=
  (spreadDeRham_subsingleton R r hr).elim ω 0

end IntegralExteriorDifferentials

end QcrPfaffianFamily
