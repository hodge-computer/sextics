import Proposal.PencilMarkedCurveJacobianFrame
import Proposal.GeometricLiteralAbelJacobiBertiniMinor
import Proposal.GeometricAffineOverlap
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module

/-! The complementary coordinate differential is a frame on actual basic opens
of the marked moving curve. The opens are indexed by a matrix pivot and a
Jacobian minor, and cover every affine chart for independent coefficients. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedCurveMinorOpens
open MvPolynomial Module CycleQ2IncidenceDehomogenizedChart CycleQ2LiteralAbelJacobiSeedLift
  CycleQ2PencilMarkedCurveJacobianFrame CycleQ2LiteralAbelJacobiSeedLiftChart
  CycleQ2IncidenceEtaleParameter CycleQ2IncidencePolynomialJacobianBinding
  CycleQ2RelativeCurveChart CycleQ2LiteralAbelJacobiBertiniMinor
  CycleQ2LiteralAbelJacobiSeedLiftPoints CycleQ2GeometricAffineOverlap
  CycleQ2FirstOrderCurveChartFlat CycleQ2RelativeCurveChartFiber
attribute [local instance] CycleQ2RelativeCurveChartFiber.seedCurveChartCommRing
private abbrev seed := seedPoint (57 : ℂ) Complex.I

section Product
variable {I A : Type} [CommRing I] [CommRing A] [Algebra ℂ I] [Algebra ℂ A]
  (π : I →ₐ[ℂ] A) (u d : I)
abbrev DoubleLoc := Localization.Away (algebraMap I (Localization.Away d) u)
abbrev OpenRing := Localization.Away (π (u*d))
private def productEquiv (h : Function.Bijective (Localization.awayMap π.toRingHom u)) :
    DoubleLoc u d ≃ₐ[ℂ] OpenRing π u d := by
  let : IsLocalization.Away (u*d) (DoubleLoc u d) := IsLocalization.Away.mul (Localization.Away d) _ d u
  exact ((IsLocalization.algEquiv (Submonoid.powers (u*d)) (DoubleLoc u d) (Localization.Away (u*d))).restrictScalars ℂ).trans
    (AlgEquiv.ofBijective (Localization.awayMapₐ π (u*d)) (Localization.awayMap_bijective_of_dvd π.toRingHom (dvd_mul_right u d) h))

private theorem productEquiv_map (h : Function.Bijective (Localization.awayMap π.toRingHom u)) (x : I) :
    productEquiv π u d h (algebraMap I (DoubleLoc u d) x) = algebraMap A (OpenRing π u d) (π x) := by
  let : IsLocalization.Away (u*d) (DoubleLoc u d) := IsLocalization.Away.mul (Localization.Away d) _ d u
  let e := IsLocalization.algEquiv (Submonoid.powers (u*d)) (DoubleLoc u d) (Localization.Away (u*d))
  change Localization.awayMap π.toRingHom (u*d) (e (algebraMap I (DoubleLoc u d) x)) = _
  rw [e.commutes]
  exact IsLocalization.map_eq _ _

end Product

variable (t : Fin 3 → ℂ) (i : Fin 4) (p : CycleQ2SegreCech.Chart) (q : Fin 3 ↪ Option (Fin 3))
abbrev minor := (threeRowPresentation (chartEquations seed t i p) q).jacobian
abbrev denominator := toCurve seed t i p (rowPivot seed t i p * minor t i p q)
abbrev Ring := Localization.Away (denominator t i p q)
abbrev coord (k : FreeIndex q) : Ring t i p q :=
  algebraMap _ _ (toCurve seed t i p (Ideal.Quotient.mk _ (X k.val)))

theorem cover (ht : AlgebraicIndependent ℚ t) (z : PrimeSpectrum (AffineCurveChart seed t i)) :
    ∃ p q, denominator t i p q ∉ z.asIdeal := by
  obtain ⟨p,q,hp,hq⟩ := prime_minor_of_independent t ht i z
  refine ⟨p,q,?_⟩
  unfold denominator minor
  rw [map_mul,toCurve_rowPivot,threeRowPresentation_jacobian]
  exact z.isPrime.mul_notMem hp hq

/-- On the localized ring of the original projective chart, every one-form
has a unique coefficient in the complementary coordinate differential. -/
theorem unique_coefficient (k : FreeIndex q) (ω : Ω[Ring t i p q⁄ℂ]) :
    ∃! r : Ring t i p q, r • KaehlerDifferential.D ℂ _ (coord t i p q k) = ω := by
  classical
  let v := chartEquations seed t i p
  let I := EquationRing v
  let u := rowPivot seed t i p
  let d := minor t i p q
  let J := JacobianRing v q
  let T := DoubleLoc u d
  let π := toCurve seed t i p
  have hπ : Function.Bijective (Localization.awayMap π.toRingHom u) := (seedPivotEquiv t i p).bijective
  let e := productEquiv π u d hπ
  let x : I := Ideal.Quotient.mk _ (X k.val)
  let b := (basis v q).ofIsLocalizedModule T (Submonoid.powers (algebraMap I J u)) (KaehlerDifferential.map ℂ ℂ J T)
  have hk : differentialEquiv e (b k) = KaehlerDifferential.D ℂ _ (coord t i p q k) := by
    rw [show b k = _ from Module.Basis.ofIsLocalizedModule_apply _ _ _ _ _,basis_apply,KaehlerDifferential.map_D,differentialEquiv_D]
    exact congrArg (KaehlerDifferential.D ℂ _) (productEquiv_map π u d hπ x)
  let : Unique (FreeIndex q) := ⟨⟨k⟩, fun j => by obtain ⟨a,ha⟩ := free_unique q; exact (ha j).trans (ha k).symm⟩
  let w := (differentialEquiv e).symm ω
  have hw : b.repr w k • b k = w :=
    (Fintype.sum_unique (fun j => b.repr w j • b j)).symm.trans (b.sum_repr w)
  refine ⟨e (b.repr w k),?_,?_⟩
  · change e (b.repr w k) • KaehlerDifferential.D ℂ _ (coord t i p q k) = ω
    rw [←hk]
    exact (differentialEquiv_smul e (b.repr w k) (b k)).symm.trans
      ((congrArg (differentialEquiv e) hw).trans ((differentialEquiv e).apply_symm_apply ω))
  · intro r hr
    obtain ⟨s,rfl⟩ := e.surjective r
    have hs : s • b k = w := (differentialEquiv e).injective (by
      rw [differentialEquiv_smul,hk,hr]
      exact ((differentialEquiv e).apply_symm_apply ω).symm)
    apply congrArg e
    simpa using congrArg (fun y => b.repr y k) hs

end CycleQ2PencilMarkedCurveMinorOpens
#print axioms CycleQ2PencilMarkedCurveMinorOpens.cover
#print axioms CycleQ2PencilMarkedCurveMinorOpens.unique_coefficient
