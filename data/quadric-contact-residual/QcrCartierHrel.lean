import Proposal.QcrCartierLocal
import Proposal.QcrCartierHrelBase
import Proposal.QcrCartierTraceEqClose

/-! Cartier compatibility for overlap residues and the concrete reduction bridge. -/

set_option autoImplicit false

noncomputable section

namespace QcrCartierHrel

open HodgeComputer.CechDeRham
open QcrTraceForm QcrCartierCurveModP QcrCartierNonexactFinal
open QcrCartierSealed QcrCartierFinal QcrCartierTheorem
open QcrCartierRelationSeal QcrCartierRelationFinish QcrCartierLocal QcrCartierHrelBase
open scoped BigOperators

section Overlap

variable (p : ℕ) [Fact p.Prime]
variable [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]
variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

local notation "Kp" => GenericFieldModP p
local notation "sC" => curveToKModP p
local notation "U₀" => Family.chartOpen (parametersModP p) 0
local notation "U∞" => Family.chartOpen (parametersModP p) 1

theorem overlapResidue_cartier
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger)
    (ω : closedDeRhamSec sC (U₀ ⊓ U∞) 3) :
    twistedOverlapResidueModP p (overlapRealizedCartierModP p hgood ω) =
      etaleCartier Kp p 2 (pfaffianFrobeniusCoordinatesModP p) 2
        ⟨overlapResidueModP p ω.val,
          etaleForm_top_closed Kp p 2 (pfaffianFrobeniusCoordinatesModP p) _⟩ := by
  let F := RatFunc (PfaffianFieldModP p)
  let A := CurveFiberModP p
  let : Module.Free F A := Module.Free.of_divisionRing F A
  let : Module.Finite F A := Algebra.FormallyUnramified.finite_of_free F A
  have : IsScalarTower Kp F A :=
    IsScalarTower.of_algebraMap_eq (R := Kp) (S := F) (A := A) (fun _ ↦ rfl)
  let φF := QcrCartierHrelBase.ratFuncCoordinates Kp (PfaffianFieldModP p) 2
    (pfaffianFrobeniusCoordinatesModP p)
  let := QcrCartierHrelBase.ratFuncCoordinates_square Kp p (PfaffianFieldModP p) 2
    (pfaffianFrobeniusCoordinatesModP p)
  let hBij := curveAffineOpen_invCartier_bijective p hgood 0 (U₀ ⊓ U∞)
    ((Family.chartOpen_isAffine _ 0).inf (Family.chartOpen_isAffine _ 1)) inf_le_left 3
  let cω := closedCartierOfBijective p sC (U₀ ⊓ U∞) 3 hBij ω
  let ωA := closedFrobMap Kp p (Sec sC (U₀ ⊓ U∞)) (genericFiberMapModP p) 3
    ⟨ω.val, ω.property⟩
  let ηA := deRhamMap (FrobTwist.map (genericFiberMapModP p)) 3 cω
  have hη : invCartier Kp p A 3 ηA =
      (deRhamFrobComplex Kp p A).mkH 3 ωA.val ωA.property := by
    rw [show ηA = deRhamMap (FrobTwist.map (genericFiberMapModP p)) 3 cω from rfl,
      ← invCartier_natural]
    exact congrArg (H_dR_local.map Kp p (Sec sC (U₀ ⊓ U∞)) (genericFiberMapModP p) 3)
      (invCartier_cartierOfBijective p 3 hBij ⟨ω.val, ω.property⟩)
  simp only [twistedOverlapResidueModP, overlapRealizedCartierModP,
    twistedOverlapDifferentialTraceModP, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, ← deRhamMap_comp_apply,
    curveFrobeniusSectionHomModP_overlapGeneric]
  rw [← finiteAlgebraDiffTrace_cartier_of_invCartier Kp p F A 3 φF 3 ωA ηA hη]
  have hωA : ωA.val = deRhamMap (genericFiberMapModP p) 3 ω.val := rfl
  simpa only [pfaffianEtaleKaehlerBasisModP_eq, φF, hωA, overlapResidueModP,
    overlapDifferentialTraceModP, LinearMap.comp_apply, LinearMap.restrictScalars_apply] using
    projectionResidue_etaleCartier Kp (PfaffianFieldModP p) p
      (pfaffianFrobeniusCoordinatesModP p) (finiteAlgebraDiffTrace Kp F A 3 ωA.val)
      (QcrCartierHrelBase.finiteAlgebraDiffTrace_closed Kp F A 3 ωA.val ωA.property)

theorem cartierTwoOpenLiftModP_residue
    (h6 : (6 : ZMod p) ≠ 0)
    (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger)
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger) (a : Fin 33) :
    twistedOverlapResidueModP p (cartierTwoOpenLiftModP p h6 hgood a).θ₀inf =
      etaleCartier Kp p 2 (pfaffianFrobeniusCoordinatesModP p) 2
        ⟨overlapResidueModP p (closedTwoOpenRepresentativeModP p hgood h6 a).θ₀inf,
          by
            rw [← geometricTraceModP_eq_closedOverlapResidue p h6 hres hgood a]
            exact geometricTraceModP_closed p h6 hres a⟩ := by
  simpa only [cartierTwoOpenLiftModP_overlap] using overlapResidue_cartier p hgood
    ⟨(closedTwoOpenRepresentativeModP p hgood h6 a).θ₀inf,
      (closedTwoOpenRepresentativeModP p hgood h6 a).closedOverlap⟩

end Overlap

theorem exists_cartierMatrix_geometricRelation :
    ∃ N₂ : ℤ, N₂ ≠ 0 ∧
      ∀ (p q : ℕ) [Fact p.Prime]
        [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]
        [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
        (_hq : p = 6 * q + 1) (h6 : (6 : ZMod p) ≠ 0)
        (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger),
        ¬ (p : ℤ) ∣ N₂ →
        ∃ C : Matrix (Fin 33) (Fin 33) (GenericFieldModP p), IsUnit C.det ∧
          ∀ a : Fin 33,
            etaleCartier (GenericFieldModP p) p 2 (pfaffianFrobeniusCoordinatesModP p) 2
                ⟨geometricTraceModP p h6 hres a, geometricTraceModP_closed p h6 hres a⟩ =
              ∑ b : Fin 33, C b a • twistedOverlapResidueModP p
                (frobeniusOverlapFormMap p 3 (twoOpenRepresentativeModP p h6 b).θ₀inf) :=
  ⟨curveSmoothBadInteger, curveSmoothBadInteger_ne_zero,
    fun p q _ _ _ hq h6 hres hgood ↦
      QcrCartierRelationFinal.cartierMatrix_geometricRelation_of_trace_comparison
        p h6 q hq hres fun a hc ↦
          trace_comparison_of_overlap_cartier p h6 hres hgood a hc
            (cartierTwoOpenLiftModP p h6 hgood a)
            (cartierTwoOpenLiftModP_residue p h6 hres hgood a)⟩

theorem hasCartierReductions :
    QcrCartierNonexact.HasCartierReductions QcrSeedTraceTheorem.concreteSpreadModel := by
  obtain ⟨N₁, hN₁, htrace⟩ :=
    QcrCartierTraceEqClose.exists_geometricTraceModP_eq_traceFormModP
  obtain ⟨N₂, hN₂, hmatrix⟩ := exists_cartierMatrix_geometricRelation
  refine ⟨QcrCartierNonexactSealed.cartierGeometryBadInteger * N₁ * N₂,
    mul_ne_zero (mul_ne_zero QcrCartierNonexactSealed.cartierGeometryBadInteger_ne_zero hN₁) hN₂,
    ?_⟩
  intro p q hp hdet hq hN hΔp
  obtain ⟨_, h6, _, hres, _, het⟩ := QcrCartierNonexactSealed.cartierGeometry_good p
    (fun h ↦ hN (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h N₁) N₂))
  obtain ⟨C, hC, hrelation⟩ := hmatrix p q hq h6 hres
    (fun h ↦ hN (dvd_mul_of_dvd_right h
      (QcrCartierNonexactSealed.cartierGeometryBadInteger * N₁)))
  exact ⟨QcrCartierNonexactSealed.cartierReduction_of_geometric_relation
    QcrSeedTraceTheorem.concreteSpreadModel p h6 hres hΔp
    (htrace p h6 hres hΔp (fun h ↦ hN (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h QcrCartierNonexactSealed.cartierGeometryBadInteger) N₂)))
    C hC hrelation⟩

theorem exists_traceFormClass_ne_zero_of_nonvanishing
    (hnonzero : QcrCartierNonexact.ReducedTargetNonvanishing
      QcrSeedTraceTheorem.concreteSpreadModel) :
    ∃ a : Fin 33, QcrCartierNonexact.concreteTraceFormClass a ≠ 0 :=
  QcrCartierNonexact.exists_traceFormClass_ne_zero _ hnonzero hasCartierReductions

end QcrCartierHrel

namespace QcrCartierRelationFinish

export QcrCartierHrel (exists_cartierMatrix_geometricRelation)

end QcrCartierRelationFinish
