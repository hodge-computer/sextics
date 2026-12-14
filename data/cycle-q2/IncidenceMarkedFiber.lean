import Proposal.GeometricCartierGermProjective
import Proposal.MarkedCoefficient
import Proposal.GeometricGenericTimeColumn
import Proposal.GeometricFiberColumnPullback
import Proposal.MarkedCoefficientTime
import Proposal.GeometricMarkedTimeCohomology
import Proposal.GeometricRelativeRowSpecialization
import Proposal.GeometricExteriorPullComposition
import Proposal.GeometricCechBoundaryRealization
import Proposal.GeometricFiniteCechOrbitPullback
import Proposal.GeometricNativeTwoRealization

/-!
# The native first-order column on the incidence curve

Pull the normalized projective edges to the actual thick curve. Their
realization on the marked gradient cover recovers the two-form class
before contraction with the tangent. A native boundary would therefore
give zero for the computed signed curve trace.

The triangle comparison is adapted from commit 91856969.
Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceTimeTrace
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2GeometricModuleLocalIso CycleQ2GeometricSheafLocalIso CycleQ2InjectiveCech
open CycleQ2FiniteCechHOne CycleQ2FiniteCechOrbitPullback CycleQ2FiniteInjectiveCech
open CycleQ2LiteralAbelJacobiQPullbackDerived (pullH pullH_cech)
open CycleQ2LiteralAbelJacobiQEvaluationTransport (alongSquare)
local instance (Z : Scheme.{0}) : HasExt.{1} (AbSheaf Z) := HasExt.standard _

/-- The underlying additive sheaf map of a module map into a pushforward. -/
abbrev additiveModuleMap {X Y : Scheme.{0}} (j : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (u : M ⟶ (Scheme.Modules.pushforward j).obj N) :
    addSheaf M ⟶ push j.base (addSheaf N) := (SheafOfModules.toSheaf Y.ringCatSheaf).map u

/-- Pulling a finite Čech class through a commutative triangle composes its coefficient maps. -/
private theorem pullH_alongSquare_cech {X G Y : Scheme.{0}} (r : X ⟶ G) (b : G ⟶ Y) (c : X ⟶ Y) (e : r ≫ b = c)
    {M : Y.Modules} {N : G.Modules} {P : X.Modules} (u : M ⟶ (Scheme.Modules.pushforward b).obj N)
    (v : N ⟶ (Scheme.Modules.pushforward r).obj P) {ι : Type} [Fintype ι] (U : ι → Y.Opens)
    (hU : (⨆ i, U i) = ⊤) (z : One (addSheaf M) U) (hz : IsOneCocycle _ U z) :
    pullH c.base (additiveModuleMap c (alongSquare r b c e u v)) 1 (cechOneClass U hU z hz) =
      pullH r.base (additiveModuleMap r v) 1 (pullH b.base (additiveModuleMap b u) 1 (cechOneClass U hU z hz)) := by
  subst c
  rw [pullH_cech, pullH_cech, pullH_cech]
  congr 1
  funext i j
  change ((Scheme.Modules.pushforwardCongr (rfl : r ≫ b = r ≫ b)).hom.app P).val.app (op (U i ⊓ U j))
    (v.val.app _ (u.val.app _ (z i j))) = _
  erw [CycleQ2LiteralAbelJacobiEvaluationChartTransport.pushforwardCongr_apply]
  change P.val.map (𝟙 _) _ = _
  simp
  rfl

open CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralAbelJacobiEvaluationGlobal
  CycleQ2LiteralAbelJacobiEvaluationGerm CycleQ2LiteralAbelJacobiQPullbackDerived
  CycleQ2LiteralMovingResidueCurve CycleQ2LiteralMovingCurveDifferentialNonzero
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralAbelJacobiQPullback CycleQ2LiteralAbelJacobiEvaluationFiber
  CycleQ2FirstOrderCurveSeedFiber

/-- The marked seed class obtained by contracting with the actual tangent. -/
theorem marked_seed_class_ne_zero (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    pullH (seedCurveToFirstOrderCurve t).base (additiveModuleMap _ (germEvaluation t ht)) 1
      (pullH (germToTime t V hV).base (additiveModuleMap _ (toGerm t V hV)) 1
        (qHodge V t CycleQ2MarkedGradientCover.projectiveTestClass)) ≠ 0 := by
  intro h
  have hn := (CycleQ2MarkedCoefficient.marked_trace t ht V hV hreg).2
  have re := pullH_cech (toThreefold V t).base (qAdd V t) CycleQ2MarkedGradientCover.patch
    CycleQ2MarkedGradientCover.cover CycleQ2MarkedGradientCover.projectiveOne CycleQ2MarkedGradientCover.projectiveOne_closed
  change qHodge V t CycleQ2MarkedGradientCover.projectiveTestClass = _ at re
  let q := toThreefold V t
  have eq := pullH_alongSquare_cech (seedCurveToFirstOrderCurve t) (germToTime t V hV) (seedToTime t V hV)
    (seed_germ_to_time t V hV) (toGerm t V hV) (germEvaluation t ht)
    (cover q.base CycleQ2MarkedGradientCover.patch) (cover_top _ _ CycleQ2MarkedGradientCover.cover)
    (pullOne q.base (qAdd V t) _ CycleQ2MarkedGradientCover.projectiveOne)
    (pullOne_closed _ _ _ _ CycleQ2MarkedGradientCover.projectiveOne_closed)
  erw [← re] at eq
  change differentialTrace t hreg (pullH _ (additiveModuleMap _ (alongSquare _ _ _ _ _ _)) 1 _) ≠ 0 at hn
  have hseed := eq.trans h
  exact hn ((congrArg (differentialTrace t hreg) hseed).trans (map_zero _))

/-- The marked upper class already survives on the original first-order germ
as a class of two-forms, before contraction with the time tangent. -/
theorem marked_germ_class_ne_zero (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    pullH (germToTime t V hV).base (additiveModuleMap _ (toGerm t V hV)) 1
      (qHodge V t CycleQ2MarkedGradientCover.projectiveTestClass) ≠ 0 := by
  intro h
  apply marked_seed_class_ne_zero t ht V hV hreg
  rw [h, map_zero]

open CycleQ2FiniteCechDescent

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

open CycleQ2CartierGermProjective (gradCover edges nativeCover row edge_on_germ grad_eq)
open CycleQ2RelativeColumn (nativeTwoRealization nativeTwoRealization_restrict
  markedIndex nonboundary_of_realized_comparison)
open HodgeComputer.CechDeRham

private theorem no_primitive_of_pullH {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {F : AbSheaf X} {G : AbSheaf Y} {H : AbSheaf Z}
    (a : G ⟶ push f F) (b : H ⟶ push g G) {ι : Type} [Fintype ι] (U : ι → Opens Z)
    (hU : iSup U = ⊤) (z : One H U) (hz : IsOneCocycle H U z)
    (hn : pullH f a 1 (pullH g b 1 (cechOneClass U hU z hz)) ≠ 0) :
    let W := cover f (cover g U)
    let c := pullOne f a (cover g U) (pullOne g b U z)
    ¬ ∃ p : CycleQ2FiniteCechDescent.Zero F W, ∀ i j A hi hj,
      res F hj (p j) - res F hi (p i) = edgeValue F W c i j A hi hj := by
  intro W c
  rintro ⟨p, hp⟩
  rw [pullH_cech, pullH_cech] at hn
  exact hn (cechOneClass_eq_zero_of_primitive _ _ _ _ p hp)

theorem seed_no_primitive (ht : AlgebraicIndependent ℚ t)
    (reg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    let r := seedCurveToFirstOrderCurve t
    let W := cover r.base (gradCover t V hV)
    let c := pullOne r.base (additiveModuleMap r (germEvaluation t ht)) (gradCover t V hV) (edges t V hV)
    ¬ ∃ p : CycleQ2FiniteCechDescent.Zero (addSheaf (curveDifferentials t)) W, ∀ i j A hi hj,
      res _ hj (p j) - res _ hi (p i) = edgeValue (addSheaf (curveDifferentials t)) W c i j A hi hj := by
  have hn := marked_seed_class_ne_zero t ht V hV reg
  have re := pullH_cech (toThreefold V t).base (qAdd V t) CycleQ2MarkedGradientCover.patch
    CycleQ2MarkedGradientCover.cover CycleQ2MarkedGradientCover.projectiveOne
    CycleQ2MarkedGradientCover.projectiveOne_closed
  change qHodge V t CycleQ2MarkedGradientCover.projectiveTestClass = _ at re
  rw [re] at hn
  exact no_primitive_of_pullH _ _ _ _ _ _ _ _ hn

theorem germ_no_primitive (ht : AlgebraicIndependent ℚ t)
    (reg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    ¬ ∃ p : CycleQ2FiniteCechDescent.Zero (addSheaf (germTwoForms t)) (gradCover t V hV),
      ∀ i j W hi hj, res _ hj (p j) - res _ hi (p i) =
        edgeValue (addSheaf (germTwoForms t)) (gradCover t V hV) (edges t V hV) i j W hi hj :=
  no_primitive_of_pullH (germToTime t V hV).base (toThreefold V t).base
    (additiveModuleMap _ (toGerm t V hV)) (qAdd V t) CycleQ2MarkedGradientCover.patch
    CycleQ2MarkedGradientCover.cover CycleQ2MarkedGradientCover.projectiveOne
    CycleQ2MarkedGradientCover.projectiveOne_closed (marked_germ_class_ne_zero t ht V hV reg)

/-- No primitive for the original, uncontracted two-form column on the
sixteen normalized gradient opens of the first-order incidence curve. -/
theorem nativeGerm_no_boundary (ht : AlgebraicIndependent ℚ t)
    (reg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    ¬ ∃ x, cechDiff (germStructure t) (nativeCover t V hV) 2 0 x = row t V hV := by
  apply nonboundary_of_realized_comparison (germStructure t) (nativeCover t V hV) 2
    (addSheaf (germTwoForms t)) (nativeTwoRealization (germStructure t))
    (fun h y => nativeTwoRealization_restrict (germStructure t) h y)
    (gradCover t V hV) markedIndex (fun i => (grad_eq t V hV i).ge)
    (row t V hV) (edges t V hV) (germ_no_primitive t V hV ht reg) 0
  intro i j W hi hj
  simpa only [Pi.zero_apply, map_zero, sub_zero, add_zero] using
    edge_on_germ t V hV i j W hi hj

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.nativeGerm_no_boundary

/-!
## Nonvanishing of the relative column through the marked tangent

Use the same incidence family over any time chart through which the tangent
factors. Its first projective column specializes to the native germ row,
so it survives already in the coherent row over the chart.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceRelativeSpread (Time Surface curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw seedPoint seedPoint_toRaw)
open CycleQ2LiteralIncidenceRelativeCylinder (relativeQ fixedToSurface fixedToSurface_fst
  fixed_q fixedToAmbient_snd_assoc)
open CycleQ2LiteralIncidenceCylinderMap (universalAmbientToBase universalPoint)
open CycleQ2GeometricHodgeThreefoldIncidence (nativeIso)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2FirstOrderCurve (firstOrderCurve firstOrderCurveToBase)
open CycleQ2LiteralAbelJacobiEvaluationFiber (germToTime)
open CycleQ2LiteralAbelJacobiEvaluationGerm (germStructure)
open CycleQ2LiteralAbelJacobiTimeFamily (firstOrderIso_toBase_assoc)
open CycleQ2LiteralAbelJacobiQPullback (toThreefold toThreefold_overComplex)
open CycleQ2CartierGermProjective (proj)
open CycleQ2RelativeColumn (coefficients incidenceSeed markedToProjective markedToProjective_over
  projectivePullClass patch pullClass_nonzero_of_fiber)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2MarkedTimeCohomology (timeComplex forgetTime)

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

/-- The full projective map of the relative incidence family. -/
def project : Surface toRaw V t ⟶ threefold coefficients :=
  relativeQ toRaw V t ≫ pullback.snd toRaw universalAmbientToBase ≫ (nativeIso universalPoint).inv

def germ : firstOrderCurve t ⟶ Surface toRaw V t :=
  germToTime t V hV ≫ fixedToSurface toRaw V t seedPoint seedPoint_toRaw

theorem germ_time : germ t V hV ≫ curveMap toRaw V t = firstOrderCurveToBase t ≫ tangent V hV := by
  rw [germ, Category.assoc, fixedToSurface_fst, germToTime, Category.assoc,
    ← pullback.condition_assoc, firstOrderIso_toBase_assoc]
  rfl

theorem germ_project : germ t V hV ≫ project t V = proj t V hV := by
  unfold germ project
  rw [Category.assoc, ← Category.assoc (fixedToSurface _ _ _ _ _), fixed_q]
  change _ = germToTime t V hV ≫ toThreefold V t ≫ markedToProjective
  simp only [toThreefold,
    markedToProjective, Category.assoc,
    fixedToAmbient_snd_assoc, Iso.hom_inv_id_assoc]
  rfl

theorem proj_over : proj t V hV ≫ toBase coefficients =
    germStructure t ≫ Spec.map (CommRingCat.ofHom incidenceSeed) := by
  change (germToTime t V hV ≫ toThreefold V t ≫ markedToProjective) ≫ _ = _
  rw [Category.assoc, Category.assoc, markedToProjective_over, ← Category.assoc (toThreefold V t),
    toThreefold_overComplex, ← Category.assoc, CycleQ2LiteralAbelJacobiEvaluationGerm.germToTime_overComplex]

variable {B : Type} [CommRing B] (a : Spec (CommRingCat.of B) ⟶ Time toRaw V)
  (u : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ Spec (CommRingCat.of B)) (hu : u ≫ a = tangent V hV)

/-- Over a time chart the incidence variety is the pullback of the same
family used in the normalized parameter correspondence. -/
abbrev family := pullback a (curveMap toRaw V t)
abbrev overTime : family t V a ⟶ Spec (CommRingCat.of B) := pullback.fst _ _
def projection : family t V a ⟶ threefold coefficients := pullback.snd _ _ ≫ project t V
abbrev overCoefficients := projection t V a ≫ toBase coefficients
abbrev grad (i : Fin 16) := projection t V a ⁻¹ᵁ patch coefficients i
abbrev coherentRow := timeComplex (overCoefficients t V a) (overTime t V a) (grad t V a) 2

def firstColumn : (coherentRow t V a).H 1 :=
  (forgetTime (overCoefficients t V a) (overTime t V a) (grad t V a) 2).symm
    (projectivePullClass coefficients (overCoefficients t V a) (projection t V a) rfl 0)

def germLift : firstOrderCurve t ⟶ family t V a :=
  pullback.lift (firstOrderCurveToBase t ≫ u) (germ t V hV)
    (by rw [Category.assoc, hu, germ_time])

theorem germLift_project :
    germLift t V hV a u hu ≫ projection t V a = proj t V hV := by
  rw [projection, germLift, pullback.lift_snd_assoc, germ_project]

theorem germLift_over :
    germLift t V hV a u hu ≫ overCoefficients t V a =
      germStructure t ≫ Spec.map (CommRingCat.ofHom incidenceSeed) := by
  rw [overCoefficients, ← Category.assoc, germLift_project, proj_over]

include hu in
/-- This nonvanishing takes place before the passage to the generic field,
in the coefficient-relative coherent cohomology of the actual time family. -/
theorem firstColumn_ne_zero (ht : AlgebraicIndependent ℚ t) (reg : ∀ i, ChartRegular t i) :
    firstColumn t V a ≠ 0 := by
  have hn := pullClass_nonzero_of_fiber coefficients (overCoefficients t V a)
    (projection t V a) rfl incidenceSeed (germStructure t) (germLift t V hV a u hu)
    (germLift_over t V hV a u hu) 0 (proj t V hV)
    (germLift_project t V hV a u hu) (proj_over t V hV) (nativeGerm_no_boundary t V hV ht reg)
  exact (map_ne_zero_iff _ (forgetTime (overCoefficients t V a) (overTime t V a)
    (grad t V a) 2).symm.injective).mpr hn

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.firstColumn_ne_zero

/-!
## Specializing coherent cohomology through the time scalars

The base for relative differentials and the base acting on the Čech row
change independently. This proves semilinearity over the time chart even
for a nonflat first-order point.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedTimeCohomology (timeScalar timeComplex forgetTime)
open CycleQ2RelativeCoefficientQuotient (section_scalars)
open CycleQ2RelativeRowSpecialization (onClass onRow changeForms)
open CycleQ2RelativeHodgePullback (inter_le)
open CycleQ2MarkedRelativeResidue.OverRing (relative)

variable {R k B D : Type} [CommRing R] [CommRing k] [CommRing B] [CommRing D]
  {X Y : Scheme} {f : X ⟶ Y}
  (a : R →+* k) (s : X ⟶ Spec (CommRingCat.of k)) (t : Y ⟶ Spec (CommRingCat.of R))
  (hs : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom a))
  (u : B →+* D) (q : X ⟶ Spec (CommRingCat.of D)) (p : Y ⟶ Spec (CommRingCat.of B))
  (hq : f ≫ p = q ≫ Spec.map (CommRingCat.ofHom u))
  {m : ℕ} (U : Fin m → Y.Opens)

private theorem change_smul (W : X.Opens) (n : ℕ) (b : D)
    (z : deRhamSec (s ≫ Spec.map (CommRingCat.ofHom a)) W n) :
    changeForms a s W n (timeScalar (s ≫ Spec.map (CommRingCat.ofHom a)) q W b • z) =
      timeScalar s q W b • changeForms a s W n z := by
  let : Algebra R k := a.toAlgebra
  let : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let : IsScalarTower R k (Sec s W) := IsScalarTower.of_algebraMap_eq' (section_scalars a s W)
  exact map_smul (relative (A := Sec s W) R k n) (timeScalar s q W b) (show deRhamModule R (Sec s W) n from z)

include hq in
theorem timeScalar_pull {V : Y.Opens} {W : X.Opens} (h : W ≤ f ⁻¹ᵁ V) (b : B) :
    secPullback hs h (timeScalar t p V b) =
      timeScalar (s ≫ Spec.map (CommRingCat.ofHom a)) q W (u b) := by
  have e := (secPullback (sX := q ≫ Spec.map (CommRingCat.ofHom u)) hq h).commutes b
  exact e.trans (RingHom.congr_fun (section_scalars u q W) b)

private abbrev preCover (f : X ⟶ Y) := fun i => f ⁻¹ᵁ U i
local notation "V" => preCover U f
local notation "M" => timeComplex t p U 2
local notation "N" => timeComplex s q (V) 2

include hq in
private theorem onRow_smul (b : B) (z : cechObj t U 2 1) (α : Fin 2 → Fin m) :
    onRow a s t hs (V) U id (fun _ => le_rfl) 2 1
        (fun β => timeScalar t p (opensInter U β) b • z β) α =
      timeScalar s q (opensInter (V) α) (u b) •
        onRow a s t hs (V) U id (fun _ => le_rfl) 2 1 z α := by
  let W := opensInter (V) α
  let h := inter_le (f := f) (V) U id (fun _ => le_rfl) α
  change changeForms a s W 2
      (deRhamMap (secPullback hs h) 2 (timeScalar t p _ b • z (id ∘ α))) =
    timeScalar s q W (u b) • changeForms a s W 2
      (deRhamMap (secPullback hs h) 2 (z (id ∘ α)))
  rw [deRhamMap_smul, timeScalar_pull a s t hs u q p hq, change_smul]

include hq in
/-- Pullback of the coefficient-relative two-form row is semilinear for
the time parameter, including specialization along a dual-number point. -/
def timeSpecialize : (M).H 1 →ₛₗ[u] (N).H 1 := by
  let F := (forgetTime s q (V) 2).symm.toAddMonoidHom.comp
    ((onClass a s t hs (V) U id (fun _ => le_rfl) 2).comp (forgetTime t p U 2).toAddMonoidHom)
  refine { toFun := F, map_add' := F.map_add, map_smul' := ?_ }
  intro b x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    apply congrArg (fun w : (N).cycles 1 => ((N).boundariesInCycles 1).mkQ w)
    apply Subtype.ext
    funext α
    exact onRow_smul a s t hs u q p hq U b z.val α

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.timeSpecialize

/-!
## Reduction of a first-order class modulo the time parameter

Evaluation on the closed fiber kills the parameter times any two-form.
Consequently a Čech class detected on that fiber is not divisible by the
parameter in coherent cohomology.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory AlgebraicGeometry Opposite HodgeComputer.CechDeRham
open CycleQ2RelativeColumn (realizedRow realized_boundary_primitive nativeTwoRealization
  nativeTwoRealization_restrict)
open CycleQ2FiniteCechOrbitPullback (cover push pre pullTo pullTo_res pullOne edgeValue_pullOne)
open CycleQ2FiniteInjectiveCech (One edgeValue)
open CycleQ2GeometricSheafLocalIso (res)
open CycleQ2InjectiveCech (AbSheaf Sections)
open CycleQ2CechTwoToDerived (app)
open CycleQ2GeometricModuleLocalIso (addSheaf)
open CycleQ2MarkedTimeCohomology (timeScalar timeComplex)

variable {X Y : Scheme} (s : X ⟶ Spec (CommRingCat.of ℂ))
  {m : ℕ} (U : Fin m → X.Opens) {ι : Type} (V : ι → X.Opens)
  (σ : ι → Fin m) (hσ : ∀ i, V i ≤ U (σ i))

section Comparison

variable (F : AbSheaf X) (realize : ∀ W : X.Opens, deRhamSec s W 2 →+ Sections F W)
  (natural : ∀ {P Q : X.Opens} (h : Q ≤ P) (x : deRhamSec s P 2),
    res F h (realize P x) = realize Q (deRhamSecRes s h 2 x))
  (r : Y ⟶ X) (G : AbSheaf Y) (φ : F ⟶ push r.base G)
  (z : cechObj s U 2 1) (c : One F V)
  (hc : ∀ i j W hi hj, edgeValue F V c i j W hi hj =
    edgeValue F U (realizedRow s U 2 F realize z) (σ i) (σ j) W
      (hi.trans (hσ i)) (hj.trans (hσ j)))

include natural hc in
theorem primitive_after_reduction (w : cechObj s U 2 1)
    (hw : ∀ α, app φ _ (realize _ (w α)) = 0)
    (hb : ∃ x, cechDiff s U 2 0 x = z - w) :
    ∃ d : CycleQ2FiniteCechDescent.Zero G (cover r.base V), ∀ i j W hi hj,
      res G hj (d j) - res G hi (d i) =
        edgeValue G (cover r.base V) (pullOne r.base φ V c) i j W hi hj := by
  obtain ⟨x,hx⟩ := hb
  obtain ⟨b,he⟩ := realized_boundary_primitive s U 2 F realize natural x
  rw [hx] at he
  refine ⟨fun i => app φ _ (res F (hσ i) (b (σ i))), ?_⟩
  intro i j W hi hj
  have h : W ≤ pre r.base (V i ⊓ V j) := le_inf hi hj
  have h₁ : V i ⊓ V j ≤ U (σ i) := inf_le_left.trans (hσ i)
  have h₂ : V i ⊓ V j ≤ U (σ j) := inf_le_right.trans (hσ j)
  have hh := congrArg (pullTo r.base φ h) (he (σ i) (σ j) _ h₁ h₂)
  change pullTo r.base φ hj (res F (hσ j) (b (σ j))) -
    pullTo r.base φ hi (res F (hσ i) (b (σ i))) = _
  rw [edgeValue_pullOne r.base φ V c i j h inf_le_left inf_le_right, hc]
  simp only [edgeValue, realizedRow, map_sub, pullTo_res] at hh
  simp only [edgeValue, realizedRow, pullTo_res]
  refine hh.trans ?_
  have hs (α : Fin 2 → Fin m) (hα : W ≤ pre r.base (opensInter U α)) :
      pullTo r.base φ hα (realize _ ((z - w) α)) =
        pullTo r.base φ hα (realize _ (z α)) := by
    change res G hα (app φ _ (realize _ (z α - w α))) =
      res G hα (app φ _ (realize _ (z α)))
    erw [map_sub, map_sub, hw, sub_zero]
  erw [pullTo_res, pullTo_res]
  exact hs _ _

end Comparison

open CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialSheaf
open CycleQ2GeometricExteriorSheaf CycleQ2ExteriorPullComposition
open CycleQ2ExteriorSectionNaturality

section Vanishing
variable (r : Y ⟶ X) {N : Y.Modules}
abbrev twoForms : X.Modules := forms X (schemeCoefficient s) 2
local notation "F" => twoForms s

/-- Realization is linear over functions on the same open. -/
private theorem realize_smul (W : X.Opens) (b : Sec s W) (z : deRhamSec s W 2) :
    (show Γ((F), W) from nativeTwoRealization s W (b • z)) =
      (secToΓ s W b) • (show Γ((F), W) from nativeTwoRealization s W z) := by
  let c := schemeCoefficient s
  let ρ := (secToΓ s W).toRingHom
  let L : deRhamSec s W 2 →ₛₗ[ρ] Γ((F), W) :=
    exteriorSectionLift X.sheaf c (differentialSheaf X.sheaf c)
      (universalDifferential X.sheaf c) W ρ (fun _ => rfl) 2
  exact L.map_smulₛₗ b z

abbrev realizedMap (φ : (F) ⟶ (Scheme.Modules.pushforward r).obj N) :
    addSheaf (F) ⟶ push r.base (addSheaf N) := (SheafOfModules.toSheaf _).map φ

theorem evaluate_smul_zero (φ : (F) ⟶ (Scheme.Modules.pushforward r).obj N)
    (W : X.Opens) (b : Sec s W) (hb : r.app W (secToΓ s W b) = 0)
    (z : deRhamSec s W 2) :
    app (realizedMap s r φ) W (nativeTwoRealization s W (b • z)) = 0 := by
  change φ.app W (nativeTwoRealization s W (b • z)) = 0
  refine (congrArg (fun y : Γ((F), W) => φ.app W y) (realize_smul s W b z)).trans ?_
  rw [Scheme.Modules.Hom.app_smul]
  change (r.app W (secToΓ s W b)) • (show Γ(N, r ⁻¹ᵁ W) from φ.app W (nativeTwoRealization s W z)) = 0
  rw [hb, zero_smul]

variable {D : Type} [CommRing D] (q : X ⟶ Spec (CommRingCat.of D))

theorem time_multiple_not_detected (φ : (F) ⟶ (Scheme.Modules.pushforward r).obj N) (d : D)
    (hd : ∀ W : X.Opens, r.app W (secToΓ s W (timeScalar s q W d)) = 0)
    (z : cechObj s U 2 1) (hz : cechDiff s U 2 1 z = 0)
    (c : One (addSheaf (F)) V)
    (hc : ∀ i j W hi hj, edgeValue (addSheaf (F)) V c i j W hi hj =
      edgeValue (addSheaf (F)) U (realizedRow s U 2 (addSheaf (F)) (nativeTwoRealization s) z)
        (σ i) (σ j) W (hi.trans (hσ i)) (hj.trans (hσ j)))
    (hn : ¬ ∃ b : CycleQ2FiniteCechDescent.Zero (addSheaf N) (cover r.base V), ∀ i j W hi hj,
      res (addSheaf N) hj (b j) - res (addSheaf N) hi (b i) =
        edgeValue (addSheaf N) (cover r.base V) (pullOne r.base (realizedMap s r φ) V c) i j W hi hj)
    (x : (timeComplex s q U 2).H 1) :
    (timeComplex s q U 2).mkH 1 z hz ≠ d • x := by
  let C := timeComplex s q U 2
  refine Submodule.Quotient.induction_on _ x ?_
  · intro y he
    let w : C.cycles 1 := d • y
    have h := (C.mkH_eq_mkH_iff 1 z w.val hz w.property).mp he
    apply hn
    refine primitive_after_reduction s U V σ hσ (addSheaf (F)) (nativeTwoRealization s)
      (fun h y => nativeTwoRealization_restrict s h y) r (addSheaf N) (realizedMap s r φ) z c hc
      w.val ?_ ((C.mem_boundaries_succ_iff 0 _).mp h)
    intro α
    exact evaluate_smul_zero s r φ _ _ (hd _) (y.val α)

end Vanishing

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.time_multiple_not_detected

/-!
## Detecting the projective column in the residue fiber of coherent cohomology

The dual-number parameter acts trivially after restriction to the closed
seed curve. Thus the contracted seed class detects the column modulo the
maximal ideal of the time point, even without flatness of the family.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2FirstOrderCurve (firstOrderCurve firstOrderCurveToBase)
open CycleQ2FirstOrderCurveSeedFiber (seedCurveToFirstOrderCurve seedCurveToFirstOrderCurve_overBase)
open CycleQ2LiteralAbelJacobiEvaluationGerm (germStructure)
open CycleQ2LiteralAbelJacobiEvaluationGlobal (germEvaluation)
open CycleQ2MarkedTimeCohomology (timeScalar timeComplex forgetTime)
open CycleQ2RelativeCoefficientQuotient (section_scalars)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2CartierGermProjective (gradCover nativeCover grad_eq edges edge_on_germ row proj)
open CycleQ2RelativeColumn (markedIndex coefficients incidenceSeed specialize_hodgeClass)
open CycleQ2SeedSectionAffineInjective (ChartRegular)

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

private theorem eps_vanishes (W : (firstOrderCurve t).Opens) :
    (seedCurveToFirstOrderCurve t).app W
      (secToΓ (germStructure t) W (timeScalar (germStructure t) (firstOrderCurveToBase t) W DualNumber.eps)) = 0 := by
  let r := seedCurveToFirstOrderCurve t
  let q := firstOrderCurveToBase t
  have h := (secPullback (sX := r ≫ q) (sY := q) (f := r) (U := W) rfl le_rfl).commutes DualNumber.eps
  change (r.appLE W (r ⁻¹ᵁ W) le_rfl).hom (secStrHom q W DualNumber.eps) =
    secStrHom (r ≫ q) (r ⁻¹ᵁ W) DualNumber.eps at h
  rw [Scheme.Hom.appLE_eq_app] at h
  refine h.trans ?_
  unfold r q
  rw [seedCurveToFirstOrderCurve_overBase, CycleQ2IncidenceFirstOrder.firstOrderClosedPoint,
    section_scalars]
  exact map_zero (secStrHom
    (CycleQ2SpecializedProjectiveCurve.specializedCurveToBase
      (CycleQ2IncidencePolynomialJacobianBinding.seedPoint 57 Complex.I) t) (r ⁻¹ᵁ W))

abbrev germRow := timeComplex (germStructure t) (firstOrderCurveToBase t) (nativeCover t V hV) 2

theorem germRow_not_eps (ht : AlgebraicIndependent ℚ t) (reg : ∀ i, ChartRegular t i)
    (hz : cechDiff (germStructure t) (nativeCover t V hV) 2 1 (row t V hV) = 0)
    (x : (germRow t V hV).H 1) :
    (germRow t V hV).mkH 1 (row t V hV) hz ≠ (DualNumber.eps : DualNumber ℂ) • x :=
  time_multiple_not_detected (germStructure t) (nativeCover t V hV) (gradCover t V hV)
    markedIndex (fun i => (grad_eq t V hV i).ge) (seedCurveToFirstOrderCurve t)
    (firstOrderCurveToBase t) (germEvaluation t ht) (DualNumber.eps : DualNumber ℂ) (eps_vanishes t)
    (row t V hV) hz (edges t V hV) (edge_on_germ t V hV) (seed_no_primitive t V hV ht reg) x

section Residue
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2RelativeColumn (projectivePullClass columnPullAgrees patch fiberRow)

variable {B : Type} [CommRing B] (v : B →+* DualNumber ℂ)
open scoped DualNumber

def residue : B →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp v

private theorem eps_multiple_of_mem {M N : Type} [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module (DualNumber ℂ) N] (F : M →ₛₗ[v] N)
    {z : M} (hz : z ∈ RingHom.ker (residue v) • (⊤ : Submodule B M)) :
    ∃ w, F z = (ε : ℂ[ε]) • w := by
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro b hb x _
    obtain ⟨c, hc⟩ := DualNumber.fst_eq_zero_iff_eps_dvd.mp (show (v b).fst = 0 from hb)
    exact ⟨c • F x, by rw [map_smulₛₗ, hc, mul_smul]⟩
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, smul_add]⟩

private theorem nonzero_mod_ker_of_specialization {X Y : Scheme}
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (q : X ⟶ Spec (CommRingCat.of (DualNumber ℂ)))
    (g : Y ⟶ threefold coefficients) (p : Y ⟶ Spec (CommRingCat.of B)) (j : X ⟶ Y)
    (hj : j ≫ g ≫ toBase coefficients = s ≫ Spec.map (CommRingCat.ofHom incidenceSeed))
    (hp : j ≫ p = q ≫ Spec.map (CommRingCat.ofHom v))
    (f : X ⟶ threefold coefficients) (h : j ≫ g = f)
    (hf : f ≫ toBase coefficients = s ≫ Spec.map (CommRingCat.ofHom incidenceSeed))
    (hn : let U := fun i => f ⁻¹ᵁ patch coefficients i
          let z := fiberRow coefficients incidenceSeed s f hf 0
          ∀ (hz : cechDiff s U 2 1 z = 0) (x : (timeComplex s q U 2).H 1),
            (timeComplex s q U 2).mkH 1 z hz ≠ (ε : ℂ[ε]) • x) :
    let t := g ≫ toBase coefficients
    let W := fun i => g ⁻¹ᵁ patch coefficients i
    (forgetTime t p W 2).symm (projectivePullClass coefficients t g rfl 0) ∉
      RingHom.ker (residue v) • (⊤ : Submodule B ((timeComplex t p W 2).H 1)) := by
  subst f
  intro t W hc
  let U := fun i => j ⁻¹ᵁ W i
  let F := timeSpecialize incidenceSeed s t hj v q p hp W
  obtain ⟨x, hx⟩ := eps_multiple_of_mem v F hc
  obtain ⟨hz, he⟩ := specialize_hodgeClass coefficients incidenceSeed s (j ≫ g) hf 0
  have eq := columnPullAgrees coefficients t g rfl incidenceSeed s j hj 0
  exact hn hz x ((congrArg (forgetTime s q U 2).symm (eq.trans he)).symm.trans hx)

open CycleQ2LiteralIncidenceRelativeSpread (Time)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2MarkedParameterSpread (tangent)

/-- The first column is nonzero modulo the ideal of the actual marked
time point. No base-change or freeness hypothesis is needed. -/
theorem firstColumn_not_mem (a : Spec (CommRingCat.of B) ⟶ Time toRaw V)
    (hu : Spec.map (CommRingCat.ofHom v) ≫ a = tangent V hV)
    (ht : AlgebraicIndependent ℚ t) (reg : ∀ i, ChartRegular t i) :
    firstColumn t V a ∉ RingHom.ker (residue v) • (⊤ : Submodule B ((coherentRow t V a).H 1)) := by
  let u := Spec.map (CommRingCat.ofHom v)
  exact nonzero_mod_ker_of_specialization v (germStructure t) (firstOrderCurveToBase t)
    (projection t V a) (overTime t V a) (germLift t V hV a u hu) (germLift_over t V hV a u hu)
    (by rw [germLift, overTime, CategoryTheory.Limits.pullback.lift_fst])
    (proj t V hV) (germLift_project t V hV a u hu) (proj_over t V hV) (germRow_not_eps t V hV ht reg)

end Residue

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.firstColumn_not_mem
