import Proposal.GeometricSeedSectionSheafIso
import Proposal.GeometricSurfaceProjectiveCoefficients

/-!
# Local frames and logarithmic transitions for the seed divisor

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Explicit frames of the original twisted source

The generator on a unit matrix-pivot open is a section of the original
global kernel, obtained by the already proved inverse chart projection.
It is a basis of its actual module of sections. Evaluation sends this
generator to the original row equation for the same constant vector.

These frames are independent of that vector. They therefore also frame
the native ideal of every regular section curve, through the existing
canonical isomorphism. The transition and Chern comparisons are developed
from these actual frames, rather than from a replacement line bundle.
-/

noncomputable section

namespace CycleQ2SeedSectionDivisorFrames

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Matrix
open CycleQ2SegreFactorSequence CycleQ2SegreLinkageDuality
open CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2SeedSectionSheaf CycleQ2SeedSectionSheafSections
  CycleQ2SeedSectionSheafMono CycleQ2SeedSectionSheafIdealOverlap
  CycleQ2SeedSectionSheafLocal CycleQ2SeedSectionSheafImage
  CycleQ2SeedSectionSheafGlobal CycleQ2SeedSectionSheafKernel
  CycleQ2SeedSectionSheafIso CycleQ2SeedSectionAffineInjective
  CycleQ2SeedSectionSheafCurveBinding

section Linkage

variable {R : Type} [CommRing R]

/-- The original left sections have the same row ratios as the matrix. -/
theorem left_matrix_balance (F : FactorData R) (a c b : Fin 3) :
    F.left a * F.matrix c b = F.left c * F.matrix a b := by
  apply F.regular
  calc
    F.linkage * (F.left a * F.matrix c b) =
        F.left a * (F.linkage * F.matrix c b) := by ring
    _ = F.left a * (F.left c * F.right b) := by rw [F.product]
    _ = F.left c * (F.left a * F.right b) := by ring
    _ = F.left c * (F.linkage * F.matrix a b) := by rw [F.product]
    _ = F.linkage * (F.left c * F.matrix a b) := by ring

end Linkage

/-- A literal original left generator, lifted into the native global kernel. -/
def sourceGenerator (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i)
    (a : Fin 3) : Γ(twistedIdeal, V) :=
  sourceOfChartSection i V hi (generatorSection i V hi a)

theorem sourceGenerator_projection (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (a : Fin 3) :
    (chartProjection i).app V (sourceGenerator i V hi a) =
      generatorSection i V hi a :=
  chartProjection_sourceOfChartSection i V hi _

theorem sourceGenerator_coordinate (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (a : Fin 3) :
    sourceCoordinate i V hi (sourceGenerator i V hi a) = sectionLeft i V hi a := by
  change idealCoordinate i V hi
    ((chartProjection i).app V (sourceGenerator i V hi a)) = _
  rw [sourceGenerator_projection, generatorSection_coordinate]

theorem sourceCoordinate_injective (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) : Function.Injective (sourceCoordinate i V hi) :=
  (idealCoordinate_injective i V hi).comp (chartProjection_app_injective i V hi)

/-- Evaluation is the original row, with the same t and no rescaling. -/
theorem sourceGenerator_evaluation (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (a : Fin 3) :
    (globalEvaluation t).app V (sourceGenerator i V hi a) = sectionRows t i V hi a := by
  rw [globalEvaluation_on_patch]
  change evaluationCoordinate t i V hi
    ((chartProjection i).app V (sourceGenerator i V hi a)) = _
  rw [sourceGenerator_projection, generatorSection_evaluation]

theorem sectionRows_basis (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i)
    (a b : Fin 3) :
    sectionRows (Pi.single b 1) i V hi a = sectionMatrix i V hi a b := by
  rw [sectionRows_eq_mulVec]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply,
    CycleQ2SeedSectionBalance.sectionConstant, apply_ite]

theorem sectionLeft_matrix_balance (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (a c b : Fin 3) :
    sectionLeft i V hi a * sectionMatrix i V hi c b =
      sectionLeft i V hi c * sectionMatrix i V hi a b := by
  simpa only [map_mul, sectionLeft, sectionMatrix, RingHom.mapMatrix_apply,
    Matrix.map_apply] using
    congrArg (chartSectionMap i V hi)
      (left_matrix_balance (chartFactorData i) a c b)

/-- A unit pivot supplies the actual ratios of the original ideal generators. -/
theorem sectionLeft_pivot (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i)
    (p : Fin 3 × Fin 3) (up : Γ(Surface, V)ˣ)
    (hp : (up : Γ(Surface, V)) = sectionMatrix i V hi p.1 p.2) (a : Fin 3) :
    sectionLeft i V hi a =
      (sectionMatrix i V hi a p.2 * (↑(up⁻¹) : Γ(Surface, V))) *
        sectionLeft i V hi p.1 := by
  have hb := sectionLeft_matrix_balance i V hi a p.1 p.2
  rw [← hp] at hb
  calc
    sectionLeft i V hi a =
        (sectionLeft i V hi a * (up : Γ(Surface, V))) *
          (↑(up⁻¹) : Γ(Surface, V)) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    _ = (sectionLeft i V hi p.1 * sectionMatrix i V hi a p.2) *
        (↑(up⁻¹) : Γ(Surface, V)) := by rw [hb]
    _ = _ := by ring

def sourceFrameMap (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i)
    (a : Fin 3) : Γ(Surface, V) →ₗ[Γ(Surface, V)] Γ(twistedIdeal, V) where
  toFun r := r • sourceGenerator i V hi a
  map_add' r s := add_smul r s _
  map_smul' r s := mul_smul r s _

theorem sourceFrameMap_injective (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (p : Fin 3 × Fin 3) (up : Γ(Surface, V)ˣ)
    (hp : (up : Γ(Surface, V)) = sectionMatrix i V hi p.1 p.2) :
    Function.Injective (sourceFrameMap i V hi p.1) := by
  intro r s hrs
  have h := congrArg (globalEvaluationLinear (Pi.single p.2 1) V) hrs
  change globalEvaluationLinear (Pi.single p.2 1) V
      (r • sourceGenerator i V hi p.1) =
    globalEvaluationLinear (Pi.single p.2 1) V
      (s • sourceGenerator i V hi p.1) at h
  rw [map_smul, map_smul] at h
  have he := sourceGenerator_evaluation (Pi.single p.2 1) i V hi p.1
  change globalEvaluationLinear (Pi.single p.2 1) V
      (sourceGenerator i V hi p.1) = sectionRows (Pi.single p.2 1) i V hi p.1 at he
  rw [he, sectionRows_basis, ← hp] at h
  change r * (up : Γ(Surface, V)) = s * (up : Γ(Surface, V)) at h
  have hc := congrArg (fun x : Γ(Surface, V) => x * (↑(up⁻¹) : Γ(Surface, V))) h
  simpa only [mul_assoc, Units.mul_inv, mul_one] using hc

theorem sourceFrameMap_surjective (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (p : Fin 3 × Fin 3) (up : Γ(Surface, V)ˣ)
    (hp : (up : Γ(Surface, V)) = sectionMatrix i V hi p.1 p.2) :
    Function.Surjective (sourceFrameMap i V hi p.1) := by
  intro s
  have hx : sourceCoordinate i V hi s ∈ Ideal.span (Set.range (sectionLeft i V hi)) := by
    rw [← idealCoordinate_range_span]
    exact ⟨(chartProjection i).app V s, rfl⟩
  have hspan : Ideal.span (Set.range (sectionLeft i V hi)) ≤
      Ideal.span {sectionLeft i V hi p.1} := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    apply Ideal.mem_span_singleton.mpr
    refine ⟨sectionMatrix i V hi a p.2 * (↑(up⁻¹) : Γ(Surface, V)), ?_⟩
    rw [sectionLeft_pivot i V hi p up hp a]
    ring
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hspan hx)
  refine ⟨r, ?_⟩
  apply sourceCoordinate_injective i V hi
  change sourceCoordinate i V hi (r • sourceGenerator i V hi p.1) = _
  rw [map_smul, sourceGenerator_coordinate]
  change r * sectionLeft i V hi p.1 = sourceCoordinate i V hi s
  exact (mul_comm _ _).trans hr.symm

/-- A basis of the sections of the actual original kernel on each unit-pivot open. -/
def sourceFrame (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i)
    (p : Fin 3 × Fin 3) (up : Γ(Surface, V)ˣ)
    (hp : (up : Γ(Surface, V)) = sectionMatrix i V hi p.1 p.2) :
    Γ(Surface, V) ≃ₗ[Γ(Surface, V)] Γ(twistedIdeal, V) :=
  LinearEquiv.ofBijective (sourceFrameMap i V hi p.1)
    ⟨sourceFrameMap_injective i V hi p up hp,
      sourceFrameMap_surjective i V hi p up hp⟩

theorem sourceFrame_apply (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i)
    (p : Fin 3 × Fin 3) (up : Γ(Surface, V)ˣ)
    (hp : (up : Γ(Surface, V)) = sectionMatrix i V hi p.1 p.2)
    (r : Γ(Surface, V)) :
    sourceFrame i V hi p up hp r = r • sourceGenerator i V hi p.1 := rfl

theorem sourceFrame_evaluation (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (p : Fin 3 × Fin 3)
    (up : Γ(Surface, V)ˣ)
    (hp : (up : Γ(Surface, V)) = sectionMatrix i V hi p.1 p.2)
    (r : Γ(Surface, V)) :
    (globalEvaluation t).app V (sourceFrame i V hi p up hp r) =
      r * sectionRows t i V hi p.1 := by
  rw [sourceFrame_apply, Scheme.Modules.Hom.app_smul, sourceGenerator_evaluation]
  rfl

/-- The frame generators restrict as sections of the actual sheaf. -/
theorem sourceGenerator_restrict (i : Fin 3) (V W : Surface.Opens)
    (hWV : W ≤ V) (hi : V ≤ Patch i) (a : Fin 3) :
    moduleRes twistedIdeal hWV (sourceGenerator i V hi a) =
      sourceGenerator i W (hWV.trans hi) a := by
  apply sourceCoordinate_injective i W (hWV.trans hi)
  change sourceCoordinate i W (hWV.trans hi)
      (twistedIdeal.presheaf.map (homOfLE hWV).op (sourceGenerator i V hi a)) = _
  rw [← sourceCoordinate_restrict, sourceGenerator_coordinate, sourceGenerator_coordinate]
  exact CycleQ2SeedSectionSheafEvaluation.chartSectionMap_restrict i V W hWV hi _

/-- The same original section curve has this actual native ideal frame. -/
def curveIdealFrame (t : Fin 3 → ℂ) (hreg : ∀ i : Fin 3, ChartRegular t i)
    (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) (p : Fin 3 × Fin 3)
    (up : Γ(Surface, V)ˣ)
    (hp : (up : Γ(Surface, V)) = sectionMatrix i V hi p.1 p.2) :
    Γ(Surface, V) ≃ₗ[Γ(Surface, V)] Γ(curveIdeal t, V) :=
  (sourceFrame i V hi p up hp).trans
    (LinearEquiv.ofBijective (((evaluationToCurveIdeal t).val.app (op V)).hom)
      ⟨evaluationToCurveIdeal_app_injective t hreg V,
        evaluationToCurveIdeal_app_surjective t hreg V⟩)

/-- Under the genuine ideal inclusion this frame is the literal row equation. -/
theorem curveIdealFrame_coordinate (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (p : Fin 3 × Fin 3)
    (up : Γ(Surface, V)ˣ)
    (hp : (up : Γ(Surface, V)) = sectionMatrix i V hi p.1 p.2)
    (r : Γ(Surface, V)) :
    (CycleQ2GeometricIntrinsicNormal.kernelIdealSectionEquiv (curveToSurface t) V
      (curveIdealFrame t hreg i V hi p up hp r) : Γ(Surface, V)) =
      r * sectionRows t i V hi p.1 := by
  change (CycleQ2GeometricIntrinsicNormal.kernelIdealSectionEquiv (curveToSurface t) V
      ((evaluationToCurveIdeal t).app V (sourceFrame i V hi p up hp r)) :
        Γ(Surface, V)) = _
  rw [evaluationToCurveIdeal_coordinate]
  exact sourceFrame_evaluation t i V hi p up hp r

/-- For the original regular vector the frame equation is a non-zero-divisor
in the actual structure-sheaf section ring on every unit-pivot open. -/
theorem curveEquation_regular_on_pivot (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (p : Fin 3 × Fin 3)
    (up : Γ(Surface, V)ˣ)
    (hp : (up : Γ(Surface, V)) = sectionMatrix i V hi p.1 p.2) :
    IsSMulRegular Γ(Surface, V) (sectionRows t i V hi p.1) := by
  intro r s hrs
  apply sourceFrameMap_injective i V hi p up hp
  apply CycleQ2SeedSectionSheafGlobalMono.globalEvaluation_app_injective t hreg V
  change (globalEvaluation t).app V (r • sourceGenerator i V hi p.1) =
    (globalEvaluation t).app V (s • sourceGenerator i V hi p.1)
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
    sourceGenerator_evaluation]
  change r * sectionRows t i V hi p.1 = s * sectionRows t i V hi p.1
  simpa only [smul_eq_mul, mul_comm] using hrs

end CycleQ2SeedSectionDivisorFrames

end

/-!
## Transitions of the original curve ideal and the retained hyperplane twist

These are transition functions of the actual native kernel sheaf and of
the actual curve ideal, on common unit-pivot subopens of the original
projective charts. The unit is computed from the original matrix entries.
Its cocycle law is proved from the actual frame equations and their
injectivity. In particular no curve parameter enters the unit.

The degree-fourteen curve-ideal transition is the product of the
degree-ten orbit-ideal transition and the fourth power of the original
coordinate-ratio unit. Their universal dlog identity retains both the
hyperplane term and the dual-frame sign. This supplies concrete local
data for the Chern comparison; it does not identify a Kodaira--Spencer
contraction, geometric Serre trace, or Abel--Jacobi derivative.
-/

noncomputable section

namespace CycleQ2SeedSectionDivisorTransitions

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Matrix
open CycleQ2SeedProjectiveImageCocycle CycleQ2SeedSectionSheaf
  CycleQ2SeedSectionSheafSections CycleQ2SeedSectionSheafTwist
  CycleQ2SeedSectionDivisorFrames CycleQ2SeedSectionSheafKernel
  CycleQ2SeedSectionSheafLocal CycleQ2SeedSectionSheafGlobal

/-- An original chart and a matrix entry that is a unit on this actual open. -/
structure FrameData (V : Surface.Opens) where
  chart : Fin 3
  within : V ≤ Patch chart
  pivot : Fin 3 × Fin 3
  pivotUnit : Γ(Surface, V)ˣ
  pivot_eq : (pivotUnit : Γ(Surface, V)) =
    sectionMatrix chart V within pivot.1 pivot.2

variable {V : Surface.Opens}

def generator (f : FrameData V) : Γ(twistedIdeal, V) :=
  sourceGenerator f.chart V f.within f.pivot.1

theorem generator_scalar_injective (f : FrameData V) :
    Function.Injective (fun r : Γ(Surface, V) => r • generator f) :=
  sourceFrameMap_injective f.chart V f.within f.pivot f.pivotUnit f.pivot_eq

theorem sectionMatrix_cofactors (f : FrameData V) :
    CycleQ2SegreLocal.cofactors (sectionMatrix f.chart V f.within) = 0 :=
  CycleQ2SegreCech.cofactors_map_zero
    (chartSectionMap f.chart V f.within)
    (CycleQ2SeedProjectiveImageChart.chartFactorData f.chart).matrix
    (CycleQ2SeedProjectiveImageChart.chartFactorData f.chart).cofactors_zero

/-- The second pivot, expressed in the first original coordinate chart. -/
def secondPivot (f g : FrameData V) : Γ(Surface, V)ˣ :=
  (transitionUnit f.chart g.chart V f.within g.within)⁻¹ ^ 14 * g.pivotUnit

theorem secondPivot_val (f g : FrameData V) :
    (secondPivot f g : Γ(Surface, V)) =
      sectionMatrix f.chart V f.within g.pivot.1 g.pivot.2 := by
  have hM := congrArg (fun M => M g.pivot.1 g.pivot.2)
    (sectionMatrix_change f.chart g.chart V f.within g.within)
  change sectionMatrix g.chart V g.within g.pivot.1 g.pivot.2 =
    (transitionUnit f.chart g.chart V f.within g.within : Γ(Surface, V)) ^ 14 *
      sectionMatrix f.chart V f.within g.pivot.1 g.pivot.2 at hM
  simp only [secondPivot, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [g.pivot_eq, hM, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

/-- The actual row ratio, in a common ring of original surface sections. -/
def pivotTransition (f g : FrameData V) : Γ(Surface, V)ˣ :=
  CycleQ2SegreCech.transition (sectionMatrix f.chart V f.within)
    (sectionMatrix_cofactors f) f.pivot g.pivot f.pivotUnit
    (secondPivot f g) f.pivot_eq (secondPivot_val f g)

theorem pivotTransition_val (f g : FrameData V) :
    (pivotTransition f g : Γ(Surface, V)) =
      sectionMatrix f.chart V f.within g.pivot.1 f.pivot.2 *
        (↑(f.pivotUnit⁻¹) : Γ(Surface, V)) := rfl

/-- Transition of the literal orbit-ideal generators, of degree ten. -/
def orbitTransition (f g : FrameData V) : Γ(Surface, V)ˣ :=
  transitionUnit f.chart g.chart V f.within g.within ^ 10 * pivotTransition f g

/-- Transition of the actual source/curve-ideal frames, of degree fourteen. -/
def divisorTransition (f g : FrameData V) : Γ(Surface, V)ˣ :=
  transitionUnit f.chart g.chart V f.within g.within ^ 14 * pivotTransition f g

theorem orbitTransition_generator (f g : FrameData V) :
    sectionLeft g.chart V g.within g.pivot.1 =
      (orbitTransition f g : Γ(Surface, V)) *
        sectionLeft f.chart V f.within f.pivot.1 := by
  have hL := congrFun (sectionLeft_change f.chart g.chart V f.within g.within)
    g.pivot.1
  change sectionLeft g.chart V g.within g.pivot.1 =
    (transitionUnit f.chart g.chart V f.within g.within : Γ(Surface, V)) ^ 10 *
      sectionLeft f.chart V f.within g.pivot.1 at hL
  rw [hL, sectionLeft_pivot f.chart V f.within f.pivot f.pivotUnit f.pivot_eq]
  simp only [orbitTransition, Units.val_mul, Units.val_pow_eq_pow_val, pivotTransition_val]
  ring

/-- This is an equality of sections of the independently defined global kernel. -/
theorem generator_transition (f g : FrameData V) :
    generator g = (divisorTransition f g : Γ(Surface, V)) • generator f := by
  apply sourceCoordinate_injective f.chart V f.within
  rw [sourceCoordinate_transition f.chart g.chart V f.within g.within]
  change (transitionUnit f.chart g.chart V f.within g.within : Γ(Surface, V)) ^ 4 *
      sourceCoordinate g.chart V g.within
        (sourceGenerator g.chart V g.within g.pivot.1) = _
  rw [sourceGenerator_coordinate, orbitTransition_generator, map_smul]
  change _ = (divisorTransition f g : Γ(Surface, V)) *
    sourceCoordinate f.chart V f.within
      (sourceGenerator f.chart V f.within f.pivot.1)
  rw [sourceGenerator_coordinate]
  simp only [orbitTransition, divisorTransition, Units.val_mul, Units.val_pow_eq_pow_val]
  ring

/-- The matrix formula is the unique unit giving the actual frame change. -/
theorem divisorTransition_unique (f g : FrameData V) (u : Γ(Surface, V)ˣ)
    (hu : generator g = (u : Γ(Surface, V)) • generator f) :
    u = divisorTransition f g := by
  apply Units.ext
  apply generator_scalar_injective f
  exact hu.symm.trans (generator_transition f g)

theorem divisorTransition_self (f : FrameData V) : divisorTransition f f = 1 := by
  exact (divisorTransition_unique f f 1 (by simp)).symm

/-- The cocycle law follows inside the actual source, using an actual basis. -/
theorem divisorTransition_cocycle (f g h : FrameData V) :
    divisorTransition f g * divisorTransition g h = divisorTransition f h := by
  apply divisorTransition_unique f h
  rw [generator_transition g h, generator_transition f g]
  simp only [smul_smul, Units.val_mul, mul_comm]

theorem divisorTransition_reverse (f g : FrameData V) :
    divisorTransition g f = (divisorTransition f g)⁻¹ := by
  have h := divisorTransition_cocycle f g f
  rw [divisorTransition_self] at h
  exact (eq_inv_iff_mul_eq_one.mpr (by simpa only [mul_comm] using h))

/-- The curve parameter changes the inclusion, while the frame transition is fixed. -/
def curveGenerator (t : Fin 3 → ℂ) (f : FrameData V) : Γ(curveIdeal t, V) :=
  (evaluationToCurveIdeal t).app V (generator f)

theorem curveGenerator_transition (t : Fin 3 → ℂ) (f g : FrameData V) :
    curveGenerator t g =
      (divisorTransition f g : Γ(Surface, V)) • curveGenerator t f := by
  unfold curveGenerator
  rw [generator_transition, Scheme.Modules.Hom.app_smul]

/-- The fourth-power factor has the original negative-fourth source orientation. -/
theorem divisorTransition_eq_twist_mul_orbit (f g : FrameData V) :
    divisorTransition f g =
      transitionUnit f.chart g.chart V f.within g.within ^ 4 * orbitTransition f g := by
  unfold divisorTransition orbitTransition
  rw [← mul_assoc, ← pow_add]

/-! ## Restriction of the actual frame and transition data -/

theorem sectionMatrix_restrict (i : Fin 3) {V W : Surface.Opens}
    (hWV : W ≤ V) (hi : V ≤ Patch i) (a b : Fin 3) :
    targetRes hWV (sectionMatrix i V hi a b) =
      sectionMatrix i W (hWV.trans hi) a b :=
  CycleQ2SeedSectionSheafEvaluation.chartSectionMap_restrict i V W hWV hi _

def FrameData.restrict (f : FrameData V) {W : Surface.Opens} (hWV : W ≤ V) :
    FrameData W where
  chart := f.chart
  within := hWV.trans f.within
  pivot := f.pivot
  pivotUnit := Units.map (targetRes hWV).toMonoidHom f.pivotUnit
  pivot_eq := by
    change targetRes hWV (f.pivotUnit : Γ(Surface, V)) = _
    rw [f.pivot_eq]
    exact sectionMatrix_restrict f.chart hWV f.within f.pivot.1 f.pivot.2

theorem generator_restrict (f : FrameData V) {W : Surface.Opens} (hWV : W ≤ V) :
    moduleRes twistedIdeal hWV (generator f) = generator (f.restrict hWV) :=
  sourceGenerator_restrict f.chart V W hWV f.within f.pivot.1

/-- The actual transition units commute with the original structure restrictions. -/
theorem divisorTransition_restrict (f g : FrameData V) {W : Surface.Opens}
    (hWV : W ≤ V) :
    Units.map (targetRes hWV).toMonoidHom (divisorTransition f g) =
      divisorTransition (f.restrict hWV) (g.restrict hWV) := by
  apply divisorTransition_unique
  have h := congrArg (moduleRes twistedIdeal hWV) (generator_transition f g)
  rw [← generator_restrict g hWV, ← generator_restrict f hWV]
  change moduleRes twistedIdeal hWV (generator g) =
    targetRes hWV (divisorTransition f g : Γ(Surface, V)) •
      moduleRes twistedIdeal hWV (generator f)
  change sourceRes hWV (generator g) =
    targetRes hWV (divisorTransition f g : Γ(Surface, V)) • sourceRes hWV (generator f)
  change sourceRes hWV (generator g) =
    sourceRes hWV ((divisorTransition f g : Γ(Surface, V)) • generator f) at h
  rw [sourceRes_smul] at h
  exact h

/-! ## Universal differentials with the actual projective complex coefficients -/

local instance sectionsAlgebra (V : Surface.Opens) : Algebra ℂ Γ(Surface, V) :=
  (CycleQ2GeometricDifferentialSheaf.coefficientOn Surface.sheaf
    (CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1) V).toAlgebra

theorem divisorTransition_dlog (f g : FrameData V) :
    CycleQ2SegreCech.unitDlog ℂ (divisorTransition f g) =
      CycleQ2SegreCech.unitDlog ℂ (orbitTransition f g) +
        4 • CycleQ2SegreCech.unitDlog ℂ
          (transitionUnit f.chart g.chart V f.within g.within) := by
  rw [divisorTransition_eq_twist_mul_orbit,
    CycleQ2SegreCech.unitDlog_mul, CycleQ2SegreCech.unitDlog_pow, add_comm]

/-- Dual frames give the positive E + 4H orientation, with no lost twist. -/
theorem dualTransition_dlog (f g : FrameData V) :
    CycleQ2SegreCech.unitDlog ℂ ((divisorTransition f g)⁻¹) =
      CycleQ2SegreCech.unitDlog ℂ ((orbitTransition f g)⁻¹) +
        4 • CycleQ2SegreCech.unitDlog ℂ
          ((transitionUnit f.chart g.chart V f.within g.within)⁻¹) := by
  rw [CycleQ2SegreCech.unitDlog_inv, divisorTransition_dlog,
    CycleQ2SegreCech.unitDlog_inv, CycleQ2SegreCech.unitDlog_inv]
  simp only [smul_neg, neg_add_rev, add_comm]

theorem divisorTransition_dlog_cocycle (f g h : FrameData V) :
    CycleQ2SegreCech.unitDlog ℂ (divisorTransition f g) +
      CycleQ2SegreCech.unitDlog ℂ (divisorTransition g h) =
        CycleQ2SegreCech.unitDlog ℂ (divisorTransition f h) := by
  rw [← CycleQ2SegreCech.unitDlog_mul, divisorTransition_cocycle]

end CycleQ2SeedSectionDivisorTransitions

end
