import Proposal.GeometricAffineDerivations
import Proposal.GeometricDifferentialChartTransport
import Proposal.GeometricIntrinsicNormal
import Proposal.GeometricLiteralNativeChernCocycle

/-!
# Tangent evaluation of differentials on affine charts

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Genuine local tangent maps from arbitrary affine derivations

An arbitrary complex derivation transports through the actual affine
chart to all subopens. The proved restricted universal property lifts it
to a local morphism from the original differential sheaf to the original
structure sheaf. Its value on each original affine differential is the
given derivation's Kähler contraction.
-/

noncomputable section

namespace CycleQ2GeometricChartTangentMaps

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricDifferentialRestriction
  CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialChartTransport
  CycleQ2GeometricSheafKaehlerMap CycleQ2GeometricIntrinsicNormal

variable {X : Scheme.{0}} {U : X.Opens} {A : Type} [CommRing A] [Algebra ℂ A]
  (e : U.toScheme ≅ Spec (CommRingCat.of A))
  (f : X ⟶ Spec (CommRingCat.of ℂ))
  (h : e.inv ≫ U.ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))

def chartDerivation (δ : Derivation ℂ A A) :
    ChartDerivation f (ChartStructureModule (X := X) (U := U)) :=
  CycleQ2GeometricDerivationTransport.structureDerivation
    (chartSourceRingSheaf X U) (Spec.structureSheaf A) (chartOpensEquiv e)
    (chartSectionsIso e) (overCoefficient X.sheaf (schemeCoefficient f) U)
    (coefficientMap (Spec.structureSheaf A)
      (CycleQ2GeometricAffineDifferentialSheaf.affineCoefficient A))
    (fun V c => chartSectionsIso_coefficient e f h V.unop c)
    (CycleQ2GeometricAffineDerivations.structureSheafDerivation δ)

theorem chartDerivation_section (δ : Derivation ℂ A A) (V : Over U) (a : A) :
    (chartDerivation e f h δ).d (X := op V) (chartSection e V a) =
      chartSection e V (δ a) := by
  change (chartSectionIso e V).inv
    (CycleQ2GeometricAffineDerivations.sectionDerivative δ ((chartOpensEquiv e).functor.obj V)
      ((chartSectionIso e V).hom ((chartSectionIso e V).inv
        (algebraMap A (CycleQ2GeometricAffineDerivations.AffineSections
          ((chartOpensEquiv e).functor.obj V)) a)))) = _
  rw [Iso.inv_hom_id_apply, CycleQ2GeometricAffineDerivations.sectionDerivative_algebraMap]
  rfl

def chartLinearMap (δ : Derivation ℂ A A) :
    ChartDifferentialModule f ⟶ ChartStructureModule (X := X) (U := U) :=
  restrictedLift X.sheaf (schemeCoefficient f) U (ChartStructureModule (X := X) (U := U))
    (chartDerivation e f h δ)

theorem chartLinearMap_D (δ : Derivation ℂ A A) (V : Over U) (a : Γ(X,V.left)) :
    (chartLinearMap e f h δ).val.app (op V)
      ((universalDifferential X.sheaf (schemeCoefficient f)).d (X := op V.left) a) =
        (chartDerivation e f h δ).d (X := op V) a :=
  PresheafOfModulesOfCommRing.Derivation.congr_d
    (restrictedLift_fac X.sheaf (schemeCoefficient f) U
      (ChartStructureModule (X := X) (U := U)) (chartDerivation e f h δ)) a

def tangentSection (δ : Derivation ℂ A A) :
    LocalLinearHom X.sheaf (differentialSheaf X.sheaf (schemeCoefficient f))
      (SheafOfModules.unit (ringSheaf X.sheaf)) U :=
  ⟨(PresheafOfModules.toPresheaf ((ringSheaf X.sheaf).over U).obj).map
      (chartLinearMap e f h δ).val,
    fun V a m => ((chartLinearMap e f h δ).val.app (op V)).hom.map_smul a m⟩

theorem tangentSection_on_form (δ : Derivation ℂ A A) (ω : KaehlerDifferential ℂ A) :
    localLinearHomEvaluate X.sheaf (differentialSheaf X.sheaf (schemeCoefficient f))
      (SheafOfModules.unit (ringSheaf X.sheaf)) U (tangentSection e f h δ)
      (sectionLift X.sheaf (schemeCoefficient f)
        (differentialSheaf X.sheaf (schemeCoefficient f))
        (universalDifferential X.sheaf (schemeCoefficient f)) U
        (chartSection e (chartTop U)) (chartSection_complex e f h (chartTop U)) ω) =
      chartSection e (chartTop U) (δ.liftKaehlerDifferential ω) := by
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D ℂ A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [sectionLift_D]
      change (chartLinearMap e f h δ).val.app (op (chartTop U))
        ((universalDifferential X.sheaf (schemeCoefficient f)).d _) = _
      exact (chartLinearMap_D e f h δ (chartTop U) _).trans
        ((chartDerivation_section e f h δ (chartTop U) a).trans
          (congrArg (chartSection e (chartTop U)) (δ.liftKaehlerDifferential_comp_D a).symm))
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
      rw [sectionLift_smul, map_smul, hx, map_smul]
      change chartSection e (chartTop U) a * chartSection e (chartTop U) _ =
        chartSection e (chartTop U) (a * _)
      exact (map_mul _ _ _).symm

end CycleQ2GeometricChartTangentMaps

end

/-!
## The native contraction is actual tangent/differential-sheaf evaluation

Each native degree-zero intersection has its genuine original affine
chart. The arbitrary-derivation construction gives an actual local
Hom(Ω,O) section for every native derivation. On every native Kähler
form its sheaf evaluation is the original algebraic contraction. In
particular the actual native Kodaira--Spencer derivation evaluated on
the actual Cartier dlog is precisely the already checked scalar cup.
-/

noncomputable section

namespace CycleQ2LiteralNativeTangentEvaluation

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2CartierProjectiveCover CycleQ2CartierSurfaceGrading CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionRestrictions CycleQ2LiteralProjectiveIntersectionComplex
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricIntrinsicNormal
  CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialChartTransport
  CycleQ2GeometricSheafKaehlerMap CycleQ2GeometricChartTangentMaps
  CycleQ2LiteralNativeDifferentialSections CycleQ2LiteralNativeChernCocycle
  CycleQ2LiteralNativeKodairaSpencer CycleQ2LiteralNativeCupFrameGauge

attribute [local instance] CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule

abbrev structureModule := SheafOfModules.unit (ringSheaf Surface.sheaf)
abbrev tangentSheaf := moduleHomSheaf Surface.sheaf DifferentialSheaf structureModule

def nativeChart (s : Finset Vertex) (hs : s.Nonempty) :
    (closedOpen s).toScheme ≅ Spec (CommRingCat.of (ClosedRing s)) :=
  Proj.basicOpenIsoSpec (surfaceGrade 57 1) (closedProduct s)
    (closedProduct_homogeneous s) (productDegree_pos hs)

theorem nativeChart_coefficient (s : Finset Vertex) (hs : s.Nonempty) :
    (nativeChart s hs).inv ≫ (closedOpen s).ι ≫
        CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1 =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (ClosedRing s))) :=
  closedCoefficient_scheme s hs

theorem nativeChart_section (s : Finset Vertex) (hs : s.Nonempty) (a : ClosedRing s) :
    chartSection (nativeChart s hs) (chartTop (closedOpen s)) a = nativeSectionsAlgEquiv s hs a := by
  have he : CommRingCat.ofHom (chartSection (nativeChart s hs) (chartTop (closedOpen s))) =
      Proj.awayToSection (surfaceGrade 57 1) (closedProduct s) := by
    calc
      _ = (Scheme.ΓSpecIso (CommRingCat.of (ClosedRing s))).inv ≫
          (nativeChart s hs).hom.appTop ≫ (closedOpen s).topIso.hom :=
        chartSection_top (nativeChart s hs)
      _ = _ := by
        change (Scheme.ΓSpecIso (CommRingCat.of (ClosedRing s))).inv ≫
          (Proj.basicOpenToSpec (surfaceGrade 57 1) (closedProduct s)).app ⊤ ≫
            (Proj.basicOpen (surfaceGrade 57 1) (closedProduct s)).topIso.hom = _
        rw [Proj.basicOpenToSpec_app_top]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom he a

theorem nativeFormToSheaf_eq_sectionLift (s : Finset Vertex) (hs : s.Nonempty) :
    nativeFormToSheaf s hs = sectionLift Surface.sheaf globalCoefficient DifferentialSheaf
      (universalDifferential Surface.sheaf globalCoefficient) (closedOpen s)
      (chartSection (nativeChart s hs) (chartTop (closedOpen s)))
      (chartSection_complex (nativeChart s hs)
        (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1)
        (nativeChart_coefficient s hs) (chartTop (closedOpen s))) := by
  symm
  apply sectionLift_unique
  · intro a ω
    exact (nativeFormToSheaf_smul s hs a ω).trans
      (congrArg (fun b : Γ(Surface,closedOpen s) => b • nativeFormToSheaf s hs ω)
        (nativeChart_section s hs a).symm)
  · intro a
    exact (nativeFormToSheaf_D s hs a).trans
      (congrArg ((universalDifferential Surface.sheaf globalCoefficient).d (X := op (closedOpen s)))
        (nativeChart_section s hs a).symm)

def nativeTangent (s : Finset Vertex) (hs : s.Nonempty) (δ : Derivation ℂ (ClosedRing s) (ClosedRing s)) :
    tangentSheaf.val.obj (op (closedOpen s)) :=
  tangentSection (nativeChart s hs)
    (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1) (nativeChart_coefficient s hs) δ

def evaluateTangent (U : Surface.Opens) (δ : tangentSheaf.val.obj (op U)) :
    DifferentialSheaf.val.obj (op U) →ₗ[Γ(Surface,U)] Γ(Surface,U) :=
  localLinearHomEvaluate Surface.sheaf DifferentialSheaf structureModule U δ

private theorem evaluateChartForm {X : Scheme.{0}} {U : X.Opens} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : U.toScheme ≅ Spec (CommRingCat.of A)) (f : X ⟶ Spec (CommRingCat.of ℂ))
    (h : e.inv ≫ U.ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (M : SheafOfModules.{0} (ringSheaf X.sheaf))
    (hM : M = differentialSheaf X.sheaf (schemeCoefficient f))
    (m : KaehlerDifferential ℂ A →+ M.val.obj (op U))
    (c : A → Γ(X,U))
    (hm : HEq m (sectionLift X.sheaf (schemeCoefficient f)
      (differentialSheaf X.sheaf (schemeCoefficient f))
      (universalDifferential X.sheaf (schemeCoefficient f)) U (chartSection e (chartTop U))
      (chartSection_complex e f h (chartTop U)))) (hc : ∀ a, chartSection e (chartTop U) a = c a)
    (δ : Derivation ℂ A A)
    (τ : LocalLinearHom X.sheaf M (SheafOfModules.unit (ringSheaf X.sheaf)) U)
    (hτ : HEq τ (tangentSection e f h δ)) (ω : KaehlerDifferential ℂ A) :
    localLinearHomEvaluate X.sheaf M (SheafOfModules.unit (ringSheaf X.sheaf)) U τ (m ω) =
      c (δ.liftKaehlerDifferential ω) := by
  subst hM
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hτ
  exact (tangentSection_on_form e f h δ ω).trans (hc _)

theorem nativeTangent_on_form (s : Finset Vertex) (hs : s.Nonempty)
    (δ : Derivation ℂ (ClosedRing s) (ClosedRing s)) (ω : KaehlerDifferential ℂ (ClosedRing s)) :
    evaluateTangent (closedOpen s) (nativeTangent s hs δ) (nativeFormToSheaf s hs ω) =
      nativeSectionsAlgEquiv s hs (δ.liftKaehlerDifferential ω) := by
  have key := evaluateChartForm (X := Surface) (U := closedOpen s) (A := ClosedRing s)
    (nativeChart s hs) (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1)
    (nativeChart_coefficient s hs) DifferentialSheaf rfl (nativeFormToSheaf s hs)
    (nativeSectionsAlgEquiv s hs) (heq_of_eq (nativeFormToSheaf_eq_sectionLift s hs))
    (nativeChart_section s hs) δ (nativeTangent s hs δ) HEq.rfl ω
  exact key

def nativeKodairaSpencerSection (s : Finset Vertex) (hs : s.Nonempty) (u v : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) : tangentSheaf.val.obj (op (closedOpen s)) :=
  nativeTangent s hs (vertexKodairaSpencer s u v hu hv)

theorem nativeKodairaSpencer_evaluate_chern (s : Finset Vertex) (hs : s.Nonempty) (u v w : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    evaluateTangent (closedOpen s) (nativeKodairaSpencerSection s hs u v hu hv)
      (nativeChernSection s hs v w hv hw) =
        closedSectionsEquiv s hs (nativeCup s u v w hu hv hw) :=
  nativeTangent_on_form s hs (vertexKodairaSpencer s u v hu hv) _

end CycleQ2LiteralNativeTangentEvaluation

end
