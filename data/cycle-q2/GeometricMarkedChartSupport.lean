import Proposal.SupportedFrame
import Proposal.GeometricMarkedDoublePole

/-! # Field restriction of the marked double-pole chart representative -/

noncomputable section
namespace CycleQ2MarkedChartSupport

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham MvPolynomial
open CycleQ2AffinePatchComparison (compareOpen exact_of_supported_chart_class deRhamMap_exact_triple)

variable {K R A W : Type} [Field K] [CommRing R] [CommRing A] [Field W] [Algebra K A] [Algebra K W]

private abbrev Pol (R : Type) [CommRing R] := MvPolynomial (Fin 4) R

/-- The first upper numerator after dehomogenizing at the first coordinate. -/
def chartTest : Pol R :=
  aeval (Fin.cases 1 X) (weightedHomogeneousComponent ![1, 1, 1, 1, 2] 6
    (monomial (CycleQ2FermatJacobian.exponent (CycleQ2FermatHiggs.basisMonomial 0)) (1 : R)))

theorem chartTest_eq : chartTest (R := R) = X 1 * X 2 ^ 3 * X 3 :=
  CycleQ2MarkedDoublePole.first_chart

/-- The first-column representative on an affine chart where \(f_{x_1}\) has inverse \(b\). -/
def regularForm (ψ : Pol R →+* A) (f : Pol R) (b : A) : deRhamModule K A 3 :=
  (-(ψ chartTest * ψ (pderiv 0 (pderiv 0 f))) * b ^ 3) •
    exteriorPower.ιMulti A 3 (KaehlerDifferential.D K A ∘ fun j : Fin 3 => ψ (X j.succ))

/-- A supported global class matching the marked double-pole chart form forces the
specified Hessian density to be exact at its function-field point. -/
theorem exact_of_supported_marked_class
    (φ : A →ₐ[K] W) (ψ : Pol R →+* A) (f : Pol R) (b : A)
    (hb : b * ψ (pderiv 0 f) = 1)
    {T U : Scheme} [T.IsSeparated] [U.IsSeparated]
    (s : T ⟶ Spec (CommRingCat.of K)) (u : U ⟶ T) (p : Spec (CommRingCat.of W) ⟶ U)
    (i : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion i]
    (hi : i ≫ s = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (hp : p ≫ u = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i)
    (hT : Nonempty (FinAffineCover T)) (hU : Nonempty (FinAffineCover U))
    (hI : Nonempty (FinAffineCover i.opensRange.toScheme))
    (BA : Module.Basis (Fin 3) A Ω[A⁄K]) (z : H_dR s hT 3)
    (hω : compareOpen s i hi hI BA (H_dR_pullback (f := i.opensRange.ι) rfl hI hT 3 z) =
      (LinearMap.range (deRhamDiff K A 2)).mkQ (regularForm (K := K) ψ f b))
    (hz : H_dR_pullback (f := u) rfl hU hT 3 z = 0) :
    ∃ a : deRhamModule K W 2, deRhamDiff K W 2 a =
      (-(φ (ψ chartTest) * φ (ψ (pderiv 0 (pderiv 0 f)))) / (φ (ψ (pderiv 0 f))) ^ 3) •
      exteriorPower.ιMulti W 3 (KaehlerDifferential.D K W ∘ fun j : Fin 3 => φ (ψ (X j.succ))) := by
  obtain ⟨a, ha⟩ := exact_of_supported_chart_class φ s u p i hi hp hT hU hI BA z _ hω hz
  refine ⟨a, ha.trans ?_⟩
  have hbn : φ b * φ (ψ (pderiv 0 f)) = 1 := by rw [← map_mul, hb, map_one]
  have hi' : φ b = (φ (ψ (pderiv 0 f)))⁻¹ := eq_inv_of_mul_eq_one_left hbn
  rw [regularForm, deRhamMap_smul, deRhamMap_exact_triple]
  simp only [map_mul, map_neg, map_pow, hi', div_eq_mul_inv, inv_pow]
  rfl

end CycleQ2MarkedChartSupport

#print axioms CycleQ2MarkedChartSupport.exact_of_supported_marked_class
