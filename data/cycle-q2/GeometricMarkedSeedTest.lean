import Proposal.GeometricLiteralAbelJacobiEvaluationWedge
import Proposal.GeometricLiteralAbelJacobiQAffineForms
import Mathlib.RingTheory.Localization.Away.Basic
import Proposal.GeometricLiteralAbelJacobiQPairForms
import Proposal.GeometricLiteralAbelJacobiEvaluationRestriction
import Proposal.GeometricMarkedPairVelocity
import Proposal.GeometricLiteralAbelJacobiQPairSeedSections
import Proposal.GeometricLiteralThreefoldCurveTestSections
import Proposal.GeometricLiteralAbelJacobiEvaluationChart
import Proposal.GeometricLiteralAbelJacobiQEvaluationTransport
import Proposal.GeometricLiteralAbelJacobiQEvaluatedCocycle
import Proposal.GeometricOpenDifferentialSections

/-!
# Evaluation of the test edge on the first-order seed curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Realization of a localized curve velocity in the original affine evaluation

On any affine-chart subopen, functions from a presentation of the moving and
reduced coordinate rings determine sections and their universal differentials.
When the coefficient square and the given velocities agree on functions,
the original sheaf evaluation of any realized two-form is the ordinary
one-form obtained from the localized ring contraction.
-/

noncomputable section
namespace CycleQ2CurvePairEvaluationSections

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricExteriorSheaf
  CycleQ2GeometricSheafKaehlerMap CycleQ2GeometricAffineDifferentialSheaf
  CycleQ2GeometricAffineKahlerSheaf CycleQ2ExteriorSectionNaturality
  CycleQ2LiteralAbelJacobiQPullback CycleQ2LiteralAbelJacobiEvaluationAffine
  CycleQ2LiteralAbelJacobiEvaluationWedge CycleQ2LiteralAbelJacobiContraction

attribute [local instance] CycleQ2GeometricExteriorSheaf.exteriorObjectModule

variable {B A P Q : Type} [CommRing B] [CommRing A] [CommRing P] [CommRing Q]
  [Algebra ℂ B] [Algebra ℂ A] [Algebra ℂ P] [Algebra ℂ Q] [Algebra B A] [Algebra P Q]
  [IsScalarTower ℂ B A] [IsScalarTower ℂ P Q]
  (U : (Spec (CommRingCat.of B)).Opens)

private abbrev reducedOpen := reduction B A ⁻¹ᵁ U
private abbrev functionsAt {S : Type} [CommRing S] (V : (Spec (CommRingCat.of S)).Opens) := AffineSections S V
abbrev compatible {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (V : (Spec (CommRingCat.of S)).Opens) (φ : R →+* functionsAt V) :=
  ∀ z : ℂ, φ (algebraMap ℂ R z) = coefficientOn (Spec.structureSheaf S) (affineCoefficient S) V z

abbrev oneSection {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (V : (Spec (CommRingCat.of S)).Opens) (φ : R →+* functionsAt V) (hφ : compatible V φ) :=
  sectionLiftSemilinear (Spec.structureSheaf S) (affineCoefficient S) (affineDifferentialSheaf S)
    (affineUniversalDifferential S) V φ hφ

abbrev twoSection {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (V : (Spec (CommRingCat.of S)).Opens) (φ : R →+* functionsAt V) (hφ : compatible V φ) :=
  exteriorSectionLift (Spec.structureSheaf S) (affineCoefficient S) (affineDifferentialSheaf S)
    (affineUniversalDifferential S) V φ hφ 2

private theorem realized_wedge (φ : P →+* functionsAt U) (hφ : compatible U φ)
    (ψ : Q →+* functionsAt (reducedOpen (A := A) U)) (hψ : compatible _ ψ)
    (v : Derivation ℂ B A) (w : Derivation ℂ P Q)
    (hred : ∀ x : P, (reduction B A).app U (φ x) = ψ (algebraMap P Q x))
    (hvel : ∀ x : P, velocityOn v U (φ x) = ψ (w x))
    (r : Fin 2 → P) :
    let ω := exteriorPower.ιMulti P 2 ![KaehlerDifferential.D ℂ P (r 0), KaehlerDifferential.D ℂ P (r 1)]
    onSections (reduction B A) (evaluation v) U (twoSection U φ hφ ω) =
      oneSection (reducedOpen (A := A) U) ψ hψ (contractRestrict w ω) := by
  dsimp only
  let d := KaehlerDifferential.D ℂ P
  rw [contractRestrict_wedge, map_sub, map_smulₛₗ, map_smulₛₗ]
  simp only [Derivation.liftKaehlerDifferential_comp_D, KaehlerDifferential.map_D]
  let a := ![φ (r 0), φ (r 1)]
  have hform : twoSection U φ hφ (exteriorPower.ιMulti P 2 ![d (r 0),d (r 1)]) =
      exactWedge _ _ U a := by
    rw [twoSection, exteriorSectionLift_wedge]
    apply congrArg (wedgeSection _ _ 2 U)
    funext i
    fin_cases i
    · exact sectionLift_D _ _ _ _ _ _ _ _
    · exact sectionLift_D _ _ _ _ _ _ _ _
  rw [hform]
  refine (evaluation_exactWedge v U a).trans ?_
  simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, hred, hvel]
  change _ = _ • sectionLift _ _ _ _ _ _ _ (KaehlerDifferential.D ℂ Q _) -
    _ • sectionLift _ _ _ _ _ _ _ (KaehlerDifferential.D ℂ Q _)
  rw [sectionLift_D, sectionLift_D]

theorem realized_evaluation (φ : P →+* functionsAt U) (hφ : compatible U φ)
    (ψ : Q →+* functionsAt (reducedOpen (A := A) U)) (hψ : compatible _ ψ)
    (v : Derivation ℂ B A) (w : Derivation ℂ P Q)
    (hred : ∀ x : P, (reduction B A).app U (φ x) = ψ (algebraMap P Q x))
    (hvel : ∀ x : P, velocityOn v U (φ x) = ψ (w x))
    (ω : ⋀[P]^2 (KaehlerDifferential ℂ P)) :
    (evaluation v).val.app (op U) (twoSection U φ hφ ω) =
      oneSection (reducedOpen (A := A) U) ψ hψ (contractRestrict w ω) := by
  change onSections (reduction B A) (evaluation v) U (twoSection U φ hφ ω) = _
  let d := KaehlerDifferential.D ℂ P
  have hω : ω ∈ Submodule.span P (exteriorPower.ιMulti P 2 ''
      {m : Fin 2 → KaehlerDifferential ℂ P | Set.range m ⊆ Set.range d}) := by
    rw [exteriorPower.ιMulti_span_of_span P 2 _ (KaehlerDifferential.span_range_derivation ℂ P)]
    trivial
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m,hm,rfl⟩ := hz
    choose r hr using (fun i : Fin 2 => hm (Set.mem_range_self i))
    have he : m = ![d (r 0),d (r 1)] := by
      funext i
      fin_cases i
      · exact (hr 0).symm
      · exact (hr 1).symm
    rw [he]
    exact realized_wedge U φ hφ ψ hψ v w hred hvel r
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx =>
    rw [map_smulₛₗ, map_smulₛₗ, hx, map_smul,
      ← IsScalarTower.algebraMap_smul Q r _, map_smulₛₗ, hred]

end CycleQ2CurvePairEvaluationSections
end

/-!
## Restriction of the original affine evaluation to a distinguished curve pair

On the principal open the two localized rings are the actual rings of
functions on the moving and reduced affine schemes. Their constant and
velocity components agree by the universal property of localization,
including on inverse coordinates.
-/

noncomputable section
namespace CycleQ2CurvePairEvaluationLocalization

open AlgebraicGeometry CategoryTheory Opposite
  CycleQ2GeometricAffineDifferentialSheaf CycleQ2GeometricAffineKahlerSheaf
  CycleQ2GeometricAffineCotangentReduction CycleQ2LiteralAbelJacobiEvaluationAffine
  CycleQ2LiteralAbelJacobiContraction CycleQ2CurvePairEvaluationSections
  CycleQ2GeometricSurfaceFirstOrder

private abbrev Jet (S : Type) := TrivSqZeroExt S S

section LocalFunctions

variable {R : Type} [CommRing R] (s : R) (P : Type) [CommRing P] [Algebra R P]
  [IsLocalization.Away s P]

abbrev openAt := (PrimeSpectrum.basicOpen s : (Spec (CommRingCat.of R)).Opens)

/-- The distinguished-open sections of the original scheme, written in
any of the canonical models of the localization. -/
def localizedSections : P ≃ₐ[R] AffineSections R (openAt s) :=
  IsLocalization.algEquiv (Submonoid.powers s) P (AffineSections R (openAt s))

@[simp] theorem localizedSections_original (r : R) :
    localizedSections s P (algebraMap R P r) = algebraMap R (AffineSections R (openAt s)) r :=
  (localizedSections s P).commutes r

theorem localizedSections_constants [Algebra ℂ R] [Algebra ℂ P] [IsScalarTower ℂ R P] :
    compatible (openAt s) (localizedSections s P).toRingEquiv.toRingHom := by
  intro z
  change localizedSections s P (algebraMap ℂ P z) = _
  rw [IsScalarTower.algebraMap_apply ℂ R P, localizedSections_original]
  rfl

/-- The same localized coordinate functions restricted to a smaller open. -/
abbrev localizedSectionsOn (O : (Spec (CommRingCat.of R)).Opens) (hO : O ≤ openAt s) :
    P →+* AffineSections R O :=
  ((Spec (CommRingCat.of R)).presheaf.map (homOfLE hO).op).hom.comp
    (localizedSections s P).toRingEquiv.toRingHom

theorem localizedSectionsOn_constants [Algebra ℂ R] [Algebra ℂ P] [IsScalarTower ℂ R P]
    (O : (Spec (CommRingCat.of R)).Opens) (hO : O ≤ openAt s) :
    compatible O (localizedSectionsOn s P O hO) := by
  intro z
  refine (congrArg
    (fun x : AffineSections R (openAt s) =>
      ((Spec (CommRingCat.of R)).presheaf.map (homOfLE hO).op) x)
    (localizedSections_constants s P z)).trans ?_
  exact (CategoryTheory.congr_fun
    ((CycleQ2GeometricDifferentialSheaf.coefficientMap (Spec.structureSheaf R)
      (affineCoefficient R)).naturality (homOfLE hO).op) z).symm

end LocalFunctions

private def jetHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (d : R →+ S)
    (h₁ : d 1 = 0) (h₂ : ∀ a b, d (a*b) = f a * d b + f b * d a) : R →+* Jet S where
  toFun a := (f a,d a)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero d)
  map_one' := TrivSqZeroExt.ext (map_one f) h₁
  map_add' a b := TrivSqZeroExt.ext (map_add f a b) (map_add d a b)
  map_mul' a b := TrivSqZeroExt.ext (map_mul f a b) ((h₂ a b).trans (by
    change f a * d b + f b * d a = f a * d b + d a * f b
    rw [mul_comm (f b) (d a)]))

variable {B A : Type} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A] [Algebra B A]
  [IsScalarTower ℂ B A]

private def affineJet (v : Derivation ℂ B A) : B →+* Jet A :=
  jetHom (algebraMap B A) v.toLinearMap.toAddMonoidHom v.map_one_eq_zero
    (fun x y => by
      change v (x*y) = algebraMap B A x * v y + algebraMap B A y * v x
      simpa only [Algebra.smul_def] using v.leibniz x y)

private def sectionJet (v : Derivation ℂ B A) (U : (Spec (CommRingCat.of B)).Opens) :
    AffineSections B U →+* Jet (AffineSections A (reduction B A ⁻¹ᵁ U)) :=
  jetHom ((reduction B A).app U).hom ((velocity v).d (X := op U)) ((velocity v).d_one (op U))
    (fun x y => (velocity v).d_mul x y)

theorem reduction_original (U : (Spec (CommRingCat.of B)).Opens) (r : B) :
    (reduction B A).app U (algebraMap B (AffineSections B U) r) =
      algebraMap A (AffineSections A (reduction B A ⁻¹ᵁ U)) (algebraMap B A r) := by
  let j := reduction B A
  have h := ConcreteCategory.congr_hom (j.naturality (homOfLE (show U ≤ ⊤ from le_top)).op)
    (algebraMap B (AffineSections B ⊤) r)
  have htop := affineMap_original (IsScalarTower.toAlgHom ℂ B A) r
  change (j.app (⊤ : (Spec (CommRingCat.of B)).Opens)) _ = _ at htop
  change _ = (Spec (CommRingCat.of A)).presheaf.map _ (j.app ⊤ _) at h
  rw [htop] at h
  exact h

private theorem velocity_original (v : Derivation ℂ B A) (U : (Spec (CommRingCat.of B)).Opens) (r : B) :
    velocityOn v U (algebraMap B (AffineSections B U) r) =
      algebraMap A (AffineSections A (reduction B A ⁻¹ᵁ U)) (v r) := by
  have h := velocityOn_restrict v (homOfLE (show U ≤ ⊤ from le_top)) (algebraMap B (AffineSections B ⊤) r)
  rw [velocityOn_top] at h
  exact h

variable (s : B) (P Q : Type) [CommRing P] [CommRing Q] [Algebra ℂ P] [Algebra ℂ Q]
  [Algebra B P] [Algebra A Q] [Algebra P Q] [Algebra B Q] [IsScalarTower ℂ B P]
  [IsScalarTower ℂ A Q] [IsScalarTower ℂ P Q] [IsScalarTower B P Q] [IsScalarTower B A Q]
  [IsLocalization.Away s P] [IsLocalization.Away (algebraMap B A s) Q]

private abbrev U := openAt s
private abbrev V := reduction B A ⁻¹ᵁ openAt s
private abbrev φ := (localizedSections s P).toRingEquiv.toRingHom
private abbrev ψ := (localizedSections (algebraMap B A s) Q).toRingEquiv.toRingHom

variable (v : Derivation ℂ B A) (w : Derivation ℂ P Q)
  (hw : ∀ b : B, w (algebraMap B P b) = algebraMap A Q (v b))

include hw in
private theorem local_jets :
    (sectionJet v (U s)).comp (φ s P) = (dualMap (ψ (A := A) s Q)).comp (affineJet w) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  apply RingHom.ext
  intro b
  apply TrivSqZeroExt.ext
  · change (reduction B A).app (U s) (localizedSections s P (algebraMap B P b)) =
      localizedSections (algebraMap B A s) Q (algebraMap P Q (algebraMap B P b))
    rw [localizedSections_original, ← IsScalarTower.algebraMap_apply B P Q,
      IsScalarTower.algebraMap_apply B A Q, localizedSections_original]
    exact reduction_original _ _
  · change velocityOn v (U s) (localizedSections s P (algebraMap B P b)) =
      localizedSections (algebraMap B A s) Q (w (algebraMap B P b))
    rw [localizedSections_original, hw, localizedSections_original]
    exact velocity_original _ _ _

include hw in
/-- The sheaf evaluation from the original affine chart on its actual
distinguished open agrees with the localized velocity on all ordinary two-forms. -/
theorem localized_evaluation (ω : ⋀[P]^2 (KaehlerDifferential ℂ P)) :
    (evaluation v).val.app (op (U s)) (twoSection (U s) (φ s P) (localizedSections_constants s P) ω) =
      oneSection (V (A := A) s) (ψ (A := A) s Q) (localizedSections_constants (algebraMap B A s) Q)
        (contractRestrict w ω) := by
  let h := local_jets s P Q v w hw
  exact realized_evaluation (U s) _ _ _ _ v w
    (fun x => congrArg TrivSqZeroExt.fst (RingHom.congr_fun h x))
    (fun x => congrArg TrivSqZeroExt.snd (RingHom.congr_fun h x)) ω

include hw in
/-- Evaluation on any subopen of the projective pair, with both systems of
localized coordinate functions restricted by the usual sheaf maps. -/
theorem localized_evaluation_on (O : (Spec (CommRingCat.of B)).Opens) (hO : O ≤ U s)
    (ω : ⋀[P]^2 (KaehlerDifferential ℂ P)) :
    (evaluation v).val.app (op O) (twoSection O (localizedSectionsOn s P O hO)
      (localizedSectionsOn_constants s P O hO) ω) =
      oneSection (reduction B A ⁻¹ᵁ O)
        (localizedSectionsOn (algebraMap B A s) Q _ ((reduction B A).preimage_mono hO))
        (localizedSectionsOn_constants (algebraMap B A s) Q _ ((reduction B A).preimage_mono hO))
        (contractRestrict w ω) := by
  let h := local_jets s P Q v w hw
  apply realized_evaluation
  · intro x
    have e := congrArg TrivSqZeroExt.fst (RingHom.congr_fun h x)
    have h' := ConcreteCategory.congr_hom ((reduction B A).naturality (homOfLE hO).op) (φ s P x)
    exact h'.trans (congrArg ((Spec (CommRingCat.of A)).presheaf.map
      (homOfLE ((reduction B A).preimage_mono hO)).op) e)
  · intro x
    have e := congrArg TrivSqZeroExt.snd (RingHom.congr_fun h x)
    exact (velocityOn_restrict v (homOfLE hO) (φ s P x)).trans
      (congrArg ((Spec (CommRingCat.of A)).presheaf.map (homOfLE ((reduction B A).preimage_mono hO)).op) e)

end CycleQ2CurvePairEvaluationLocalization
end

/-!
## The actual test section on the original distinguished open of the thick chart

Inside a first-order curve chart, the pulled test form is realized by the
canonical homomorphism from its pair localization to functions on the
distinguished open, followed by restriction. This computes the input of
the mixed evaluation on the original affine chart itself.
-/

noncomputable section
namespace CycleQ2LiteralAbelJacobiQThickSection

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2LiteralAbelJacobiQPairCharts CycleQ2LiteralAbelJacobiQPairForms
  CycleQ2LiteralAbelJacobiQAffineForms CycleQ2LiteralAbelJacobiQPullback CycleQ2LiteralAbelJacobiQPullbackSections
  CycleQ2LiteralAbelJacobiTimeCharts CycleQ2LiteralAbelJacobiQChart CycleQ2LiteralAbelJacobiEvaluationRestriction
  CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralAmbientCharts
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralCylinderEvaluation CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2GeometricAffineDifferentialSheaf CycleQ2GeometricDifferentialSheaf CycleQ2GeometricSchemeDifferentialMap
  CycleQ2GeometricExteriorSheaf CycleQ2ExteriorSectionNaturality CycleQ2ChartExteriorBinding
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower fixedAlgebra fixedTower reductionAlgebra fixedCurveTower
  sourceFixedAlgebra sourceFixedTower sourceFixedLocalization complexOn

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) (hV : seedBasePoint ∈ V) (i : Fin 4) (k : Fin 3)
  (U : Threefold.Opens) (hU : U ≤ pairOpen i k)

abbrev thickDomain := (thickChart V t hV i ≫ toThreefold V t) ⁻¹ᵁ U
abbrev denominator := movingMap t i (ratio i k)
abbrev distinguished := PrimeSpectrum.basicOpen (denominator t i k)

include hU in
theorem withinDistinguished : thickDomain V t hV i U ≤ distinguished t i k :=
  ((thickChart V t hV i ≫ toThreefold V t).preimage_mono (hU.trans inf_le_right)).trans
    (thick_preimage_other V t hV i k).le

theorem fullDomain : thickDomain V t hV i (pairOpen i k) = distinguished t i k := by
  have h : (thickChart V t hV i ≫ toThreefold V t) ⁻¹ᵁ fixedOpen i = ⊤ := by
    rw [show thickChart V t hV i ≫ toThreefold V t = _ from thickChart_toSmoothThreefold V t hV i,
      chartInclusion]
    simp only [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
  rw [thickDomain, pairOpen, Scheme.Hom.preimage_inf, h, top_inf_eq, thick_preimage_other]

abbrev distinguishedEquiv := IsLocalization.algEquiv (Submonoid.powers (denominator t i k))
  (BPair t i k) (AffineSections (B t i) (distinguished t i k))

def thickSections : BPair t i k →+* AffineSections (B t i) (thickDomain V t hV i U) :=
  (((affineScheme (B t i)).presheaf.map (homOfLE (withinDistinguished V t hV i k U hU)).op).hom).comp
    (distinguishedEquiv t i k).toRingHom

theorem thickSections_base (b : B t i) : thickSections V t hV i k U hU (algebraMap (B t i) (BPair t i k) b) =
    algebraMap (B t i) (AffineSections (B t i) (thickDomain V t hV i U)) b := by
  change (affineScheme (B t i)).presheaf.map _ ((distinguishedEquiv t i k) (algebraMap (B t i) (BPair t i k) b)) = _
  rw [(distinguishedEquiv t i k).commutes]
  rfl

theorem thickSections_complex (z : ℂ) :
    thickSections V t hV i k U hU (algebraMap ℂ (BPair t i k) z) =
      coefficientOn (Spec.structureSheaf (B t i)) (affineCoefficient (B t i)) (thickDomain V t hV i U) z := by
  rw [IsScalarTower.algebraMap_apply ℂ (B t i) (BPair t i k), thickSections_base, affineCoefficientOn]

private abbrev actualMap := ((thickChart V t hV i).app ((toThreefold V t) ⁻¹ᵁ U)).hom.comp
  (overlapRingMap V t i k U hU)

/-- The actual section map on the full native overlap ring is the geometric
source chart localization, even before changing the thick chart to an affine pair. -/
theorem actualMap_pair : actualMap V t hV i k U hU =
    (thickSections V t hV i k U hU).comp (pairMap i k (movingMap t i)).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (ratio i k))
  apply RingHom.ext
  intro a
  change (thickChart V t hV i ≫ toThreefold V t).app U
      (((overlapAlgebraMap i k U hU).comp (sourceMap i k)) a) =
    thickSections V t hV i k U hU (pairMap i k (movingMap t i) (sourceMap i k a))
  rw [overlapAlgebraMap_source, pairMap_source, thickSections_base]
  exact chart_app (fixedChart i).symm (movingMap t i).toRingHom _ (thickChart_toSmoothThreefold V t hV i)
    U (hU.trans inf_le_left) a

abbrev realize (w : ⋀[BPair t i k]^2 (KaehlerDifferential ℂ (BPair t i k))) :=
  exteriorSectionLift (Spec.structureSheaf (B t i)) (affineCoefficient (B t i)) (affineDifferentialSheaf (B t i))
    (affineUniversalDifferential (B t i)) (thickDomain V t hV i U)
    (thickSections V t hV i k U hU) (thickSections_complex V t hV i k U hU) 2 w

theorem native_thick (ω : NativeForms i k) :
    (toThickTwoForms V t hV i).val.app (op ((toThreefold V t) ⁻¹ᵁ U))
        ((qForms V t).val.app (op U) (overlapSection i k U hU ω)) =
      realize V t hV i k U hU (exteriorDifferentialMap (pairMap i k (movingMap t i)) 2 ω) := by
  rw [qForms_overlapSection]
  refine (exteriorPull_sectionLift (thickChart V t hV i) (affineCoefficient (B t i)) (familyCoefficient V t)
    (thickChart_coefficient V t hV i) _ _ (overlapRingMap_complex V t i k U hU) 2 ω).trans ?_
  symm
  apply exteriorSectionLift_differentialMap
  intro a
  exact (RingHom.congr_fun (actualMap_pair V t hV i k U hU) a).symm

theorem test_thick (j : Fin 4) (hij : i < j) (hi : U ≤ fixedOpen i) (hj : U ≤ fixedOpen j) :
    (toThickTwoForms V t hV i).val.app (op ((toThreefold V t) ⁻¹ᵁ U)) (testEdgeValue V t i j U hi hj) =
      realize V t hV i (slot i j hij) U (by simpa only [pairOpen, succAbove_slot] using le_inf hi hj)
        (edgeAt i (slot i j hij) (pairMap i (slot i j hij) (movingMap t i))) := by
  refine (congrArg ((toThickTwoForms V t hV i).val.app _) (testEdgeValue_lt V t i j hij U hi hj)).trans ?_
  let h := show U ≤ pairOpen i (slot i j hij) by simpa only [pairOpen, succAbove_slot] using le_inf hi hj
  refine (native_thick V t hV i (slot i j hij) U h (nativeEdge i _)).trans ?_
  exact congrArg (realize V t hV i (slot i j hij) U h) (nativeEdge_restrict i _ _)

end CycleQ2LiteralAbelJacobiQThickSection
end

/-!
## Evaluation of the actual test edge in its original affine chart

The affine evaluation of the time family's test edge gives the ordinary
localized contraction on every smaller seed open. This computes the
actual input to the normalized first-order evaluation before gluing.
-/

noncomputable section
namespace CycleQ2LiteralAbelJacobiQNativeSeedEvaluation

open CategoryTheory Opposite AlgebraicGeometry CycleQ2GeometricSchemeDifferentialMap
  CycleQ2LiteralAbelJacobiQPairSeed CycleQ2LiteralAbelJacobiQPairSeedSections
  CycleQ2LiteralAbelJacobiQThickSection CycleQ2LiteralAbelJacobiQPairForms
  CycleQ2LiteralAbelJacobiQEvaluationTransport CycleQ2LiteralAbelJacobiQPairCharts
  CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiEvaluationChart
  CycleQ2LiteralAbelJacobiEvaluationSeedForms CycleQ2LiteralAbelJacobiEvaluationAffine
  CycleQ2LiteralAbelJacobiTimeCharts CycleQ2LiteralAbelJacobiEvaluationRestriction
  CycleQ2LiteralAbelJacobiQPullback CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldPairMotion CycleQ2CurvePairEvaluationLocalization CycleQ2CurvePairEvaluationSections
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralCylinderEvaluation CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricAffineDifferentialSheaf CycleQ2GeometricSheafKaehlerMap
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralMovingResidueCurve
  CycleQ2GeometricSectionDifferentials CycleQ2GeometricAffineOverlap
  CycleQ2LiteralThreefoldCurveTestSections
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyComplexSMul familyComplexModule familyAlgebra familyComplexTower fixedAlgebra fixedTower
  reductionAlgebra fixedCurveTower familyReductionTower
  reductionPairAlgebra reductionPairTower baseAlgebra baseTower baseATower baseBTower
  ambientThickAlgebra ambientThickTower ambientClosedAlgebra ambientClosedTower ambientPairTower
attribute [local instance 2000] Algebra.toSMul Algebra.toModule
attribute [local instance] curveComplexOn

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (i : Fin 4) (k : Fin 3)

private abbrev closedDenominator := algebraMap (B t i) (A t i) (denominator t i k)

local instance closedLoc : IsLocalization.Away (closedDenominator t i k) (APair t i k) := by
  have e : closedDenominator t i k = toCurve t i (ratio i k) :=
    (IsScalarTower.algebraMap_apply (T i) (B t i) (A t i) (ratio i k)).symm
  rw [e]
  infer_instance

private theorem restrict_one (Z : (Spec (CommRingCat.of (A t i))).Opens)
    (hZ : Z ≤ openAt (closedDenominator t i k))
    (W : (Curve t).Opens) (hpair : W ≤ (pairToSeed t i k).opensRange)
    (l : (seedChart t i) ⁻¹ᵁ W ≤ Z) (ω : KaehlerDifferential ℂ (APair t i k)) :
    onSubopen (X := Spec (CommRingCat.of (A t i))) (affineDifferentialSheaf (A t i)) l
      (oneSection Z (localizedSectionsOn (closedDenominator t i k) (APair t i k) Z hZ)
        (localizedSectionsOn_constants _ _ _ _) ω) =
      (schemeDifferentialMap (seedChart t i) _ _ (seedChart_coefficient t i)).val.app (op W) (seedOne t i k W hpair ω) := by
  rw [seedOne_chart]
  apply sectionLift_restriction
  intro a
  let f := ((Spec (CommRingCat.of (A t i))).presheaf.map (homOfLE l).op).hom.comp
    (localizedSectionsOn (closedDenominator t i k) (APair t i k) Z hZ)
  have e : f = onAffine t i k W hpair := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (toCurve t i (ratio i k)))
    apply RingHom.ext
    intro r
    change (Spec (CommRingCat.of (A t i))).presheaf.map _
      ((Spec (CommRingCat.of (A t i))).presheaf.map _ ((localizedSections (closedDenominator t i k) (APair t i k))
        (algebraMap (A t i) (APair t i k) r))) = onAffine t i k W hpair (algebraMap (A t i) (APair t i k) r)
    rw [localizedSections_original, onAffine_base]
    rfl
  exact RingHom.congr_fun e a

variable (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  (j : Fin 4) (hij : i < j) (U : Threefold.Opens) (hi : U ≤ fixedOpen i) (hj : U ≤ fixedOpen j)
  (W : (Curve t).Opens) (hpair : W ≤ (pairToSeed t i (slot i j hij)).opensRange)
  (l : (seedChart t i) ⁻¹ᵁ W ≤ mapToChart t i ⁻¹ᵁ thickDomain V t hV i U)

/-- Restricting the time-family test edge on the original first-order chart and
evaluating its normalized velocity gives the localized native contraction. -/
theorem affine_native :
    onSubopen (X := Spec (CommRingCat.of (A t i))) (affineDifferentialSheaf (A t i)) l
      ((evaluation (normalizedVelocity t i ht)).val.app (op (thickDomain V t hV i U))
        ((toThickTwoForms V t hV i).val.app (op ((toThreefold V t) ⁻¹ᵁ U)) (testEdgeValue V t i j U hi hj))) =
      (schemeDifferentialMap (seedChart t i) _ _ (seedChart_coefficient t i)).val.app (op W)
        (seedOne t i (slot i j hij) W hpair
          (contractRestrict ((pairVelocity t ht i (slot i j hij)).compAlgebraMap (FixedOverlap i (slot i j hij)))
            (nativeEdge i (slot i j hij)))) := by
  let k := slot i j hij
  let O := thickDomain V t hV i U
  let hU : U ≤ pairOpen i k := by simpa only [k, pairOpen, succAbove_slot] using le_inf hi hj
  let hO := withinDistinguished V t hV i k U hU
  let v := normalizedVelocity t i ht
  let w := pairVelocity t ht i k
  let ω := edgeAt i k (pairMap i k (movingMap t i))
  rw [test_thick V t hV i U j hij hi hj]
  have he := localized_evaluation_on (denominator t i k) (BPair t i k) (APair t i k)
    v w (pairVelocity_original t ht i k) O hO ω
  refine (congrArg (onSubopen (X := Spec (CommRingCat.of (A t i))) (affineDifferentialSheaf (A t i)) l) he).trans ?_
  rw [← pair_contract t i k w]
  exact restrict_one t i k _ _ W hpair l _

end CycleQ2LiteralAbelJacobiQNativeSeedEvaluation
end

/-!
## The evaluated test edge is the native mixed differential on the projective seed

On each common seed open in its original affine chart, the genuine
one-cocycle representing tangent evaluation of the ambient test class
is obtained by contracting the native overlap two-form with the
normalized curve motion. The resulting one-form is realized on that
open of the projective curve.
-/

noncomputable section
namespace CycleQ2LiteralAbelJacobiQNativeSeedEvaluation

open CategoryTheory Opposite AlgebraicGeometry CycleQ2LiteralAbelJacobiQTimeChart
  CycleQ2LiteralAbelJacobiQPairSeed CycleQ2LiteralAbelJacobiQPairSeedSections
  CycleQ2LiteralAbelJacobiQThickSection CycleQ2LiteralAbelJacobiQEvaluatedCocycle
  CycleQ2LiteralAbelJacobiQEvaluationTransport CycleQ2LiteralAbelJacobiQPairCharts
  CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiEvaluationChart
  CycleQ2LiteralAbelJacobiEvaluationSeedForms CycleQ2LiteralAbelJacobiEvaluationAffine
  CycleQ2LiteralAbelJacobiQPullback CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldPairMotion CycleQ2CurvePairEvaluationLocalization CycleQ2CurvePairEvaluationSections
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralCylinderEvaluation CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricAffineDifferentialSheaf CycleQ2GeometricSheafKaehlerMap
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralMovingResidueCurve
  CycleQ2GeometricSectionDifferentials CycleQ2GeometricAffineOverlap
  CycleQ2LiteralThreefoldCurveTestSections
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyComplexSMul familyComplexModule familyAlgebra familyComplexTower fixedAlgebra fixedTower
  reductionAlgebra fixedCurveTower familyReductionTower
  reductionPairAlgebra reductionPairTower baseAlgebra baseTower baseATower baseBTower
  ambientThickAlgebra ambientThickTower ambientClosedAlgebra ambientClosedTower ambientPairTower
attribute [local instance 2000] Algebra.toSMul Algebra.toModule
attribute [local instance] curveComplexOn

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (i : Fin 4) (k : Fin 3)

variable (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  (j : Fin 4) (hij : i < j) (U : Threefold.Opens) (hi : U ≤ fixedOpen i) (hj : U ≤ fixedOpen j)
  (W : (Curve t).Opens) (hWU : W ≤ (seedToTime t V hV ≫ toThreefold V t) ⁻¹ᵁ U)
  (hchart : W ≤ (seedChart t i).opensRange)

include hWU hchart hj in
theorem withinNativePair : W ≤ (pairToSeed t i (slot i j hij)).opensRange := by
  rw [pairToSeed_range V t hV i (slot i j hij), succAbove_slot i j hij]
  exact le_inf hchart (hWU.trans ((seedToTime t V hV ≫ toThreefold V t).preimage_mono hj))

theorem evaluatedTest_native :
    localValue t ht V hV i j U hi hj W hWU =
      seedOne t i (slot i j hij) W (withinNativePair t i V hV j hij U hj W hWU hchart)
        (contractRestrict ((pairVelocity t ht i (slot i j hij)).compAlgebraMap (FixedOverlap i (slot i j hij)))
          (nativeEdge i (slot i j hij))) := by
  apply (CycleQ2OpenDifferentialSections.pull_bijective (seedChart t i) _ _ (seedChart_coefficient t i) W hchart).1
  refine (evaluatedTest_coordinates t ht V hV i j U hi hj W hWU hchart).trans ?_
  exact affine_native t ht i V hV j hij U hi hj W (withinNativePair t i V hV j hij U hj W hWU hchart)
    (chartDomain t V hV i U W hWU hchart)

end CycleQ2LiteralAbelJacobiQNativeSeedEvaluation
end
