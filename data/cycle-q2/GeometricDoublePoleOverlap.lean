import HodgeComputer.Constructions.CechDeRham.Core
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Tactic.LinearCombination

/-! # Overlap formulas for a polynomial double-pole residue -/
noncomputable section
namespace CycleQ2DoublePoleOverlap
universe u
variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- On the joint normal open, the tangential derivative of the edge
coefficient is the difference between the two vertex coefficients.
The normals are the actual two coordinate derivatives of the equation. -/
theorem vertex_difference (d₀ d₁ : Derivation k A A) (f p a b : A)
    (h₀ : a * d₀ f = 1) (h₁ : b * d₁ f = 1)
    (hessian : d₁ (d₀ f) = d₀ (d₁ f)) :
    d₁ (p * a * b) - d₁ f * a * d₀ (p * a * b) =
      a * (d₁ (p * b) - d₀ (p * a)) := by
  simp only [Derivation.leibniz, d₀.leibniz_of_mul_eq_one h₀,
    d₁.leibniz_of_mul_eq_one h₀, d₀.leibniz_of_mul_eq_one h₁,
    d₁.leibniz_of_mul_eq_one h₁, smul_eq_mul, hessian]
  linear_combination (-a ^ 2 * d₀ p + p * a ^ 3 * d₀ (d₀ f) +
    p * a ^ 2 * b * d₀ (d₁ f)) * h₁

/-- The oriented triple-overlap identity follows from the first-order
conormal relation. Applying this to right wedge with the fourth differential
gives the Čech face equation for the explicit two-form edges. -/
theorem edge_face {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (wedge : M →ₗ[A] N) (x y z t : M) (ht : wedge t = 0)
    (m n l k' a b c p : A) (hm : a * m = 1) (hn : b * n = 1) (hl : c * l = 1)
    (hdf : m • x + n • y + l • z + k' • t = 0) :
    (p * b * c) • wedge x + (p * a * c) • wedge y + (p * a * b) • wedge z = 0 := by
  have hx := congrArg wedge hdf
  simp only [map_add, map_smul, ht, smul_zero, add_zero, map_zero] at hx
  have scaled := congrArg ((p * a * b * c) • ·) hx
  simp only [smul_add, smul_smul, smul_zero] at scaled
  have hx' : p * a * b * c * m = p * b * c := by
    linear_combination p * b * c * hm
  have hy' : p * a * b * c * n = p * a * c := by
    linear_combination p * a * c * hn
  have hz' : p * a * b * c * l = p * a * b := by
    linear_combination p * a * b * hl
  simpa only [hx', hy', hz'] using scaled

open MvPolynomial HodgeComputer.CechDeRham

/-- Right exterior multiplication by one covector. -/
def wedgeRight {M : Type*} [AddCommGroup M] [Module A M] (t : M) :
    M →ₗ[A] ⋀[A]^2 M where
  toFun x := exteriorPower.ιMulti A 2 ![x,t]
  map_add' x y := (exteriorPower.ιMulti A 2).map_vecCons_add ![t] x y
  map_smul' a x := (exteriorPower.ιMulti A 2).map_vecCons_smul ![t] a x

theorem wedgeRight_self {M : Type*} [AddCommGroup M] [Module A M] (t : M) :
    wedgeRight (A := A) t t = 0 :=
  (exteriorPower.ιMulti A 2).map_eq_zero_of_eq ![t,t] (i := 0) (j := 1) rfl (by decide)

variable (φ : MvPolynomial (Fin 4) k →ₐ[k] A)
abbrev dx (i : Fin 4) := KaehlerDifferential.D k A (φ (X i))

private theorem poly_diff (p : MvPolynomial (Fin 4) k) :
    (∑ i, φ (pderiv i p) • dx φ i) = KaehlerDifferential.D k A (φ p) := by
  have basis := (KaehlerDifferential.mvPolynomialBasis k (Fin 4)).sum_repr
    (KaehlerDifferential.D k _ p)
  simpa only [KaehlerDifferential.mvPolynomialBasis_repr_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, map_sum, kaehlerMap_smul,
    kaehlerMap_D, dx] using congrArg (kaehlerMap φ) basis

/-- On any ring of the four-coordinate hypersurface the actual conormal
relation makes the three signed overlap two-forms sum to zero. -/
theorem polynomial_edge_face (f p : MvPolynomial (Fin 4) k) (hf : φ f = 0)
    (a b c : A) (ha : a * φ (pderiv 0 f) = 1)
    (hb : b * φ (pderiv 1 f) = 1) (hc : c * φ (pderiv 2 f) = 1) :
    (φ p * b * c) • wedgeRight (A := A) (dx φ 3) (dx φ 0) +
    (φ p * a * c) • wedgeRight (A := A) (dx φ 3) (dx φ 1) +
    (φ p * a * b) • wedgeRight (A := A) (dx φ 3) (dx φ 2) = 0 := by
  have hdf := poly_diff φ f
  rw [hf, map_zero] at hdf
  apply edge_face _ _ _ _ _ (wedgeRight_self _) _ _ _ (φ (pderiv 3 f)) _ _ _ _
    ha hb hc
  simpa [dx, Fin.sum_univ_succ, add_assoc] using hdf

private def pairWedge {M : Type u} [AddCommGroup M] [Module A M] (z t : M) :
    M →ₗ[A] ⋀[A]^3 M where
  toFun x := exteriorPower.ιMulti A 3 ![x,z,t]
  map_add' x y := (exteriorPower.ιMulti A 3).map_vecCons_add ![z,t] x y
  map_smul' a x := (exteriorPower.ιMulti A 3).map_vecCons_smul ![z,t] a x

private def volume := pairWedge (A := A) (dx φ 2) (dx φ 3)

private theorem volume_poly_diff (p : MvPolynomial (Fin 4) k) :
    volume φ (KaehlerDifferential.D k A (φ p)) =
      φ (pderiv 0 p) • volume φ (dx φ 0) + φ (pderiv 1 p) • volume φ (dx φ 1) := by
  have hz : volume φ (dx φ 2) = 0 :=
    (exteriorPower.ιMulti A 3).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have ht : volume φ (dx φ 3) = 0 :=
    (exteriorPower.ιMulti A 3).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  rw [← poly_diff, map_sum]
  simp [Fin.sum_univ_succ, hz, ht]

private theorem volume_zero_axis (f : MvPolynomial (Fin 4) k) (hf : φ f = 0)
    (a : A) (ha : a * φ (pderiv 0 f) = 1) :
    volume φ (dx φ 0) = (-a * φ (pderiv 1 f)) • volume φ (dx φ 1) := by
  have hdf := volume_poly_diff φ f
  rw [hf, map_zero, map_zero] at hdf
  have scaled := congrArg (a • ·) hdf
  simp only [smul_zero, smul_add, smul_smul, ha, one_smul] at scaled
  calc
    _ = -((a * φ (pderiv 1 f)) • volume φ (dx φ 1)) := eq_neg_of_add_eq_zero_left scaled.symm
    _ = _ := by rw [neg_mul]; exact (neg_smul (a * φ (pderiv 1 f)) _).symm

private theorem volume_tangent (f g : MvPolynomial (Fin 4) k) (hf : φ f = 0)
    (a : A) (ha : a * φ (pderiv 0 f) = 1) :
    volume φ (KaehlerDifferential.D k A (φ g)) =
      (φ (pderiv 1 g) - a * φ (pderiv 1 f) * φ (pderiv 0 g)) • volume φ (dx φ 1) := by
  rw [volume_poly_diff, volume_zero_axis φ f hf a ha, smul_smul, ← add_smul]
  congr 1
  ring

/-- Vertex residue density at the i-th invertible derivative. -/
def density (f p : MvPolynomial (Fin 4) k) (i : Fin 4) (v : A) : A :=
  v^2 * φ (pderiv i p) - φ p * v^3 * φ (pderiv i (pderiv i f))

/-- The differential of the positive 01-edge is the difference of the
oriented vertices, as three-forms on the actual hypersurface overlap. -/
theorem polynomial_vertex_difference (f p : MvPolynomial (Fin 4) k) (hf : φ f = 0)
    (a b : A) (ha : a * φ (pderiv 0 f) = 1) (hb : b * φ (pderiv 1 f) = 1) :
    deRhamDiff k A 2 ((φ p * a * b) • exteriorPower.ιMulti A 2 ![dx φ 2,dx φ 3]) =
      -(density φ f p 1 b) • exteriorPower.ιMulti A 3 ![dx φ 0,dx φ 2,dx φ 3] -
      (density φ f p 0 a) • exteriorPower.ιMulti A 3 ![dx φ 1,dx φ 2,dx φ 3] := by
  have dh (v x y : A) :
      deRhamDiff k A 2 (v • exteriorPower.ιMulti A 2
        (KaehlerDifferential.D k A ∘ ![x,y])) =
      exteriorPower.ιMulti A 3 (KaehlerDifferential.D k A ∘ ![v,x,y]) := by
    apply Subtype.ext
    change deRhamTotalDiff k A (v • ExteriorAlgebra.ιMulti A 2 _) =
      ExteriorAlgebra.ιMulti A 3 _
    simp [ExteriorAlgebra.ιMulti_apply, Algebra.smul_def, deRhamTotalDiff_mul,
      Function.comp_def, Matrix.vecTail]
  refine (dh _ (φ (X 2)) (φ (X 3))).trans ?_
  change volume φ (KaehlerDifferential.D k A (φ p * a * b)) =
    -(density φ f p 1 b) • volume φ (dx φ 0) - density φ f p 0 a • volume φ (dx φ 1)
  rw [Derivation.leibniz, Derivation.leibniz, (KaehlerDifferential.D k A).leibniz_of_mul_eq_one ha,
    (KaehlerDifferential.D k A).leibniz_of_mul_eq_one hb]
  simp only [map_add, map_smul, volume_tangent φ f p hf a ha,
    volume_tangent φ f (pderiv 0 f) hf a ha, volume_tangent φ f (pderiv 1 f) hf a ha,
    volume_zero_axis φ f hf a ha,
    smul_add, smul_smul, density]
  rw [← sub_smul, ← add_smul, ← add_smul]
  congr 1
  rw [pderiv_comm 1 0 f]
  linear_combination (-a * b * φ (pderiv 1 p) - a ^ 2 * φ (pderiv 0 p) +
    a * b ^ 2 * φ p * φ (pderiv 1 (pderiv 1 f)) + a ^ 3 * φ p * φ (pderiv 0 (pderiv 0 f)) +
    a ^ 2 * b * φ p * φ (pderiv 0 (pderiv 1 f))) * hb

end CycleQ2DoublePoleOverlap

#print axioms CycleQ2DoublePoleOverlap.vertex_difference
#print axioms CycleQ2DoublePoleOverlap.edge_face

#print axioms CycleQ2DoublePoleOverlap.polynomial_edge_face

#print axioms CycleQ2DoublePoleOverlap.polynomial_vertex_difference
