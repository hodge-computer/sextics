import Proposal.GeometricDifferentialSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Topology.Sheaves.Over
import Proposal.GeometricAffineChartSections
import Proposal.GeometricSheafKaehlerMap

/-!
# Transport of derivations and differentials to affine charts

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Derivations transported through an equivalence of ringed sites

This supplies the change of section rings needed for actual affine charts.
The inverse transport detects equality of derivations with values in any
sheaf of modules; derivations into the structure module transport directly.
-/

noncomputable section
namespace CycleQ2GeometricDerivationTransport

open CategoryTheory Opposite

variable {C D : Type} [Category.{0} C] [Category.{0} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (S : Sheaf J CommRingCat.{0}) (R : Sheaf K CommRingCat.{0})
  (E : C ≌ D) [E.inverse.IsContinuous K J]
  (α : S.obj ≅ E.functor.op ⋙ R.obj)

abbrev ringSheaf {B : Type} [Category.{0} B] {L : GrothendieckTopology B}
    (T : Sheaf L CommRingCat.{0}) : Sheaf L RingCat.{0} :=
  (sheafCompose L (forget₂ CommRingCat RingCat)).obj T

/-- The inverse chart section isomorphism, with the counit restriction
needed to align the actual open objects. -/
def inverseRingIso : R.obj ≅ E.inverse.op ⋙ S.obj :=
  (Functor.leftUnitor R.obj).symm ≪≫
    Functor.isoWhiskerRight (NatIso.op E.counitIso) R.obj ≪≫
      Functor.associator E.inverse.op E.functor.op R.obj ≪≫
        Functor.isoWhiskerLeft E.inverse.op α.symm

omit [E.inverse.IsContinuous K J] in
theorem inverseRingIso_apply (V : Dᵒᵖ) (a : R.obj.obj V) :
    (inverseRingIso S R E α).hom.app V a =
      (α.app (E.inverse.op.obj V)).inv (R.obj.map (E.counit.app V.unop).op a) := rfl

omit [E.inverse.IsContinuous K J] in
theorem inverseRingIso_unit (V : Cᵒᵖ) (a : S.obj.obj V) :
    S.obj.map (E.unit.app V.unop).op
        ((inverseRingIso S R E α).hom.app (E.functor.op.obj V) ((α.app V).hom a)) = a := by
  apply (α.app V).commRingCatIsoToRingEquiv.injective
  have hn (b : S.obj.obj (E.inverse.op.obj (E.functor.op.obj V))) :
      (α.app V).hom (S.obj.map (E.unit.app V.unop).op b) =
        R.obj.map (E.functor.map (E.unit.app V.unop)).op
          ((α.app (E.inverse.op.obj (E.functor.op.obj V))).hom b) :=
    congrArg (fun f => f b) (α.hom.naturality (E.unit.app V.unop).op)
  change (α.app V).hom (S.obj.map (E.unit.app V.unop).op _) = (α.app V).hom a
  rw [hn, inverseRingIso_apply, Iso.inv_hom_id_apply]
  change (R.obj.map (E.counit.app (E.functor.obj V.unop)).op ≫
    R.obj.map (E.functor.map (E.unit.app V.unop)).op) ((α.app V).hom a) = _
  rw [← R.obj.map_comp, ← op_comp]
  have hid : R.obj.map (𝟙 (E.functor.op.obj V)) ((α.app V).hom a) = (α.app V).hom a :=
    congrArg (fun f : R.obj.obj (E.functor.op.obj V) ⟶ R.obj.obj (E.functor.op.obj V) =>
      f ((α.app V).hom a)) (R.obj.map_id (E.functor.op.obj V))
  exact (congrArg (fun f => R.obj.map f.op ((α.app V).hom a))
    (E.functor_unitIso_comp V.unop)).trans hid

def inverseRingSheafMap :
    ringSheaf R ⟶
      (E.inverse.sheafPushforwardContinuous RingCat.{0} K J).obj (ringSheaf S) where
  hom := Functor.whiskerRight (inverseRingIso S R E α).hom (forget₂ CommRingCat RingCat)

def inverseModule (M : SheafOfModules.{0} (ringSheaf S)) :
    SheafOfModules.{0} (ringSheaf R) :=
  (SheafOfModules.pushforward (inverseRingSheafMap S R E α)).obj M

variable
  (cS : (Functor.const Cᵒᵖ).obj (CommRingCat.of ℂ) ⟶ S.obj)
  (cR : (Functor.const Dᵒᵖ).obj (CommRingCat.of ℂ) ⟶ R.obj)
  (hc : ∀ (V : Cᵒᵖ) (c : ℂ), (α.app V).hom (cS.app V c) =
    cR.app (E.functor.op.obj V) c)

omit [E.inverse.IsContinuous K J] in
include hc in
theorem inverseRingIso_coefficient (V : Dᵒᵖ) (c : ℂ) :
    (inverseRingIso S R E α).hom.app V (cR.app V c) =
      cS.app (E.inverse.op.obj V) c := by
  rw [inverseRingIso_apply]
  have hn : R.obj.map (E.counit.app V.unop).op (cR.app V c) =
      cR.app (E.functor.op.obj (E.inverse.op.obj V)) c :=
    (congrArg (fun f => f c) (cR.naturality (E.counit.app V.unop).op)).symm
  rw [hn, ← hc, Iso.hom_inv_id_apply]

abbrev DerivationOn {B : Type} [Category.{0} B] {L : GrothendieckTopology B}
    (T : Sheaf L CommRingCat.{0})
    (cT : (Functor.const Bᵒᵖ).obj (CommRingCat.of ℂ) ⟶ T.obj)
    (M : SheafOfModules.{0} (ringSheaf T)) :=
  PresheafOfModulesOfCommRing.Derivation' (R := T.obj) M.val cT

/-- Transport an arbitrary module-valued derivation to the affine site. -/
def inverseDerivation (M : SheafOfModules.{0} (ringSheaf S))
    (d : DerivationOn S cS M) : DerivationOn R cR (inverseModule S R E α M) where
  d {V} := (d.d (X := E.inverse.op.obj V)).comp
    ((inverseRingIso S R E α).hom.app V).hom.toAddMonoidHom
  d_mul {V} a b := by
    change d.d ((inverseRingIso S R E α).hom.app V (a * b)) =
      (inverseRingIso S R E α).hom.app V a •
          d.d ((inverseRingIso S R E α).hom.app V b) +
        (inverseRingIso S R E α).hom.app V b •
          d.d ((inverseRingIso S R E α).hom.app V a)
    rw [map_mul, d.d_mul]
  d_map {V W} f a := by
    change d.d ((inverseRingIso S R E α).hom.app W (R.obj.map f a)) =
      M.val.map (E.inverse.op.map f)
        (d.d ((inverseRingIso S R E α).hom.app V a))
    exact (congrArg (d.d (X := E.inverse.op.obj W))
      (congrArg (fun k => k a) ((inverseRingIso S R E α).hom.naturality f))).trans
        (d.d_map (E.inverse.op.map f) ((inverseRingIso S R E α).hom.app V a))
  d_app {V} c := by
    change d.d ((inverseRingIso S R E α).hom.app V (cR.app V c)) = 0
    exact (congrArg (d.d (X := E.inverse.op.obj V))
      (inverseRingIso_coefficient S R E α cS cR hc V c)).trans (d.d_app c)

/-- Equality of derivations can be checked after moving to the affine
site; no faithfulness or uniqueness hypothesis is supplied. -/
theorem inverseDerivation_injective (M : SheafOfModules.{0} (ringSheaf S)) :
    Function.Injective (inverseDerivation S R E α cS cR hc M) := by
  intro d e h
  ext V a
  have h' := congrArg (M.val.map (E.unit.app V.unop).op)
    (PresheafOfModulesOfCommRing.Derivation.congr_d h ((α.app V).hom a))
  change M.val.map (E.unit.app V.unop).op
      (d.d ((inverseRingIso S R E α).hom.app (E.functor.op.obj V) ((α.app V).hom a))) =
    M.val.map (E.unit.app V.unop).op
      (e.d ((inverseRingIso S R E α).hom.app (E.functor.op.obj V) ((α.app V).hom a))) at h'
  calc
    _ = M.val.map (E.unit.app V.unop).op
        (d.d ((inverseRingIso S R E α).hom.app (E.functor.op.obj V) ((α.app V).hom a))) :=
      (congrArg (d.d (X := V)) (inverseRingIso_unit S R E α V a)).symm.trans
        (d.d_map (E.unit.app V.unop).op _)
    _ = _ := h'
    _ = _ := (e.d_map (E.unit.app V.unop).op _).symm.trans
      (congrArg (e.d (X := V)) (inverseRingIso_unit S R E α V a))

/-- The coefficient derivation on regular affine sections transports
to a genuine derivation of the structure module on the chart. -/
def structureDerivation
    (d : DerivationOn R cR (SheafOfModules.unit (ringSheaf R))) :
    DerivationOn S cS (SheafOfModules.unit (ringSheaf S)) where
  d {V} := ((α.app V).inv.hom.toAddMonoidHom.comp
    (d.d (X := E.functor.op.obj V))).comp (α.app V).hom.hom.toAddMonoidHom
  d_mul {V} a b := by
    let dV : R.obj.obj (E.functor.op.obj V) →+ R.obj.obj (E.functor.op.obj V) :=
      d.d (X := E.functor.op.obj V)
    let a' : R.obj.obj (E.functor.op.obj V) := (α.app V).hom a
    let b' : R.obj.obj (E.functor.op.obj V) := (α.app V).hom b
    have hd : dV (a' * b') = a' * dV b' + b' * dV a' := d.d_mul _ _
    have hab : (α.app V).hom (a * b) = a' * b' := map_mul _ _ _
    change (α.app V).inv (dV ((α.app V).hom (a * b))) =
      a * (α.app V).inv (dV ((α.app V).hom b)) +
        b * (α.app V).inv (dV ((α.app V).hom a))
    rw [hab, hd]
    rw [map_add, map_mul, map_mul, Iso.hom_inv_id_apply, Iso.hom_inv_id_apply]
  d_map {V W} f a := by
    apply (α.app W).commRingCatIsoToRingEquiv.injective
    have hn (b : S.obj.obj V) :
        (α.app W).hom (S.obj.map f b) =
          R.obj.map (E.functor.op.map f) ((α.app V).hom b) :=
      congrArg (fun k => k b) (α.hom.naturality f)
    change (α.app W).hom ((α.app W).inv (d.d ((α.app W).hom (S.obj.map f a)))) =
      (α.app W).hom (S.obj.map f ((α.app V).inv (d.d ((α.app V).hom a))))
    rw [Iso.inv_hom_id_apply, hn, d.d_map, hn, Iso.inv_hom_id_apply]
    rfl
  d_app {V} c := by
    change (α.app V).inv (d.d ((α.app V).hom (cS.app V c))) = 0
    rw [hc, d.d_app, map_zero]

end CycleQ2GeometricDerivationTransport
end

/-!
## Universal differentials on an actual open restriction

Restriction to the over-site of an open retains the universal property of
the constructed differential sheaf. The lift is obtained from the actual
restriction/direct-image adjunction and the global universal differential.
This is the local universal property needed to compare affine differential
frames with the differential sheaf on the whole projective curve.
-/

noncomputable section
namespace CycleQ2GeometricDifferentialRestriction

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  CycleQ2GeometricDifferentialSheaf

variable {X : TopCat.{0}} (R : X.Sheaf CommRingCat.{0})
  (c : ℂ →+* R.obj.obj (op ⊤)) (U : Opens X)

def overCoefficient :
    (Over.forget U).op ⋙ constantComplex X ⟶ (Over.forget U).op ⋙ R.obj :=
  Functor.whiskerLeft (Over.forget U).op (coefficientMap R c)

abbrev OverModule := SheafOfModules.{0} ((ringSheaf R).over U)

abbrev OverDerivation (M : OverModule R U) :=
  PresheafOfModulesOfCommRing.Derivation' (R := (Over.forget U).op ⋙ R.obj)
    M.val (overCoefficient R c U)

def restrictDerivation (M : SheafOfModules.{0} (ringSheaf R))
    (d : PresheafOfModulesOfCommRing.Derivation' M.val (coefficientMap R c)) :
    OverDerivation R c U (M.over U) where
  d {V} := d.d (X := (Over.forget U).op.obj V)
  d_mul a b := d.d_mul a b
  d_map f x := d.d_map ((Over.forget U).op.map f) x
  d_app a := d.d_app a

def restrictedUniversal :
    OverDerivation R c U ((differentialSheaf R c).over U) :=
  restrictDerivation R c U (differentialSheaf R c) (universalDifferential R c)

abbrev directImage (M : OverModule R U) : SheafOfModules.{0} (ringSheaf R) :=
  (SheafOfModules.pushforward (SheafOfModules.pushforwardOver
    (R := ringSheaf R) U)).obj M

/-- Restrict a section to its intersection with the open and apply the
given derivation there. The target is the actual direct image module. -/
def directImageDerivation (M : OverModule R U) (d : OverDerivation R c U M) :
    PresheafOfModulesOfCommRing.Derivation' (directImage R U M).val (coefficientMap R c) where
  d {V} := (d.d (X := op ((Over.star U).obj V.unop))).comp
    (R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op).hom.toAddMonoidHom
  d_mul {V} a b := by
    change d.d (X := op ((Over.star U).obj V.unop))
      (R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op (a * b)) = _
    rw [map_mul, d.d_mul]
    rfl
  d_map {V W} f x := by
    change d.d (X := op ((Over.star U).obj W.unop))
      (R.obj.map (prod.snd : U ⨯ W.unop ⟶ W.unop).op (R.obj.map f x)) =
      M.val.map ((Over.star U).map f.unop).op
        (d.d (X := op ((Over.star U).obj V.unop))
          (R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op x))
    have hnat := d.d_map ((Over.star U).map f.unop).op
      (R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op x)
    change d.d (X := op ((Over.star U).obj W.unop))
      (R.obj.map ((Over.star U).map f.unop).left.op
        (R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op x)) = _ at hnat
    apply Eq.trans ?_ hnat
    apply congrArg (d.d (X := op ((Over.star U).obj W.unop)))
    change (R.obj.map f ≫ R.obj.map prod.snd.op) x =
      (R.obj.map prod.snd.op ≫ R.obj.map
        ((Over.star U).map f.unop).left.op) x
    rw [← R.obj.map_comp, ← R.obj.map_comp]
    congr 2
  d_app {V} a := by
    change d.d (X := op ((Over.star U).obj V.unop))
      (R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op
        (coefficientOn R c V.unop a)) = 0
    have h := d.d_app (X := op ((Over.star U).obj V.unop)) a
    change d.d (X := op ((Over.star U).obj V.unop))
      (coefficientOn R c (U ⨯ V.unop) a) = 0 at h
    have hc : R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op
        (coefficientOn R c V.unop a) =
        coefficientOn R c (U ⨯ V.unop) a := by
      unfold coefficientOn
      change (R.obj.map (homOfLE le_top).op ≫ R.obj.map prod.snd.op) (c a) =
        R.obj.map (homOfLE le_top).op (c a)
      rw [← R.obj.map_comp]
      congr 2
    rw [hc]
    exact h

/-- The lift to the genuine restricted differential sheaf, using the
existing restriction/direct-image adjunction. -/
def restrictedLift (M : OverModule R U) (d : OverDerivation R c U M) :
    (differentialSheaf R c).over U ⟶ M :=
  ((SheafOfModules.overPushforwardOverAdj (R := ringSheaf R) U).homEquiv
    (differentialSheaf R c) M).symm
      (differentialLift R c (directImage R U M) (directImageDerivation R c U M d))

theorem restrictedLift_fac (M : OverModule R U) (d : OverDerivation R c U M) :
    (restrictedUniversal R c U).postcomp (restrictedLift R c U M d).val = d := by
  ext V x
  change ((restrictedLift R c U M d).val.app V)
    ((universalDifferential R c).d (X := op V.unop.left) x) = d.d x
  rw [restrictedLift, Adjunction.homEquiv_counit]
  change M.val.map ((Over.forgetAdjStar U).unit.app V.unop).op
    ((differentialLift R c (directImage R U M) (directImageDerivation R c U M d)).val.app
      (op V.unop.left) ((universalDifferential R c).d x)) = d.d x
  have hfac := PresheafOfModulesOfCommRing.Derivation.congr_d
    (differentialLift_fac R c (directImage R U M) (directImageDerivation R c U M d)) x
  change (differentialLift R c (directImage R U M)
      (directImageDerivation R c U M d)).val.app (op V.unop.left)
        ((universalDifferential R c).d x) =
      d.d (X := op ((Over.star U).obj V.unop.left))
        (R.obj.map (prod.snd : U ⨯ V.unop.left ⟶ V.unop.left).op x) at hfac
  have hnat := d.d_map ((Over.forgetAdjStar U).unit.app V.unop).op
    (R.obj.map (prod.snd : U ⨯ V.unop.left ⟶ V.unop.left).op x)
  change d.d (X := V)
    (R.obj.map ((Over.forgetAdjStar U).unit.app V.unop).left.op
      (R.obj.map (prod.snd : U ⨯ V.unop.left ⟶ V.unop.left).op x)) = _ at hnat
  apply (congrArg (M.val.map ((Over.forgetAdjStar U).unit.app V.unop).op) hfac).trans
  apply hnat.symm.trans
  have hx : R.obj.map ((Over.forgetAdjStar U).unit.app V.unop).left.op
      (R.obj.map prod.snd.op x) = x := by
    change (R.obj.map prod.snd.op ≫
      R.obj.map ((Over.forgetAdjStar U).unit.app V.unop).left.op) x = x
    rw [← R.obj.map_comp, ← op_comp, Over.forgetAdjStar_unit_app_left,
      prod.lift_snd]
    exact congrArg
      (fun f : R.obj.obj (op V.unop.left) ⟶ R.obj.obj (op V.unop.left) => f x)
      (R.obj.map_id (op V.unop.left))
  exact congrArg (d.d (X := V)) hx

theorem restrictedLift_unique (M : OverModule R U)
    (f g : (differentialSheaf R c).over U ⟶ M)
    (h : (restrictedUniversal R c U).postcomp f.val =
      (restrictedUniversal R c U).postcomp g.val) : f = g := by
  apply ((SheafOfModules.overPushforwardOverAdj (R := ringSheaf R) U).homEquiv
    (differentialSheaf R c) M).injective
  apply differentialLift_unique R c (directImage R U M)
  ext V x
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change f.val.app (op ((Over.star U).obj V.unop))
      ((differentialSheaf R c).val.map prod.snd.op ((universalDifferential R c).d x)) =
    g.val.app (op ((Over.star U).obj V.unop))
      ((differentialSheaf R c).val.map prod.snd.op ((universalDifferential R c).d x))
  have hnat := (universalDifferential R c).d_map
    (prod.snd : U ⨯ V.unop ⟶ V.unop).op x
  have hlocal := PresheafOfModulesOfCommRing.Derivation.congr_d
    (X := op ((Over.star U).obj V.unop)) h
    (R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op x)
  change f.val.app (op ((Over.star U).obj V.unop))
      ((universalDifferential R c).d
        (R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op x)) =
    g.val.app (op ((Over.star U).obj V.unop))
      ((universalDifferential R c).d
        (R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op x)) at hlocal
  exact (congrArg (f.val.app (op ((Over.star U).obj V.unop))) hnat).symm.trans
    (hlocal.trans (congrArg (g.val.app (op ((Over.star U).obj V.unop))) hnat))

/-- The actual restricted differential is universal for natural complex
derivations on all subopens of U. -/
def restrictedHomEquiv (M : OverModule R U) :
    ((differentialSheaf R c).over U ⟶ M) ≃ OverDerivation R c U M where
  toFun f := (restrictedUniversal R c U).postcomp f.val
  invFun := restrictedLift R c U M
  left_inv f := restrictedLift_unique R c U M _ f (restrictedLift_fac R c U M _)
  right_inv := restrictedLift_fac R c U M

end CycleQ2GeometricDifferentialRestriction
end

/-!
## An actual differential frame transported through an affine scheme chart

The coefficient derivation is transported through the actual section-ring
isomorphisms on all subopens. Its universal lift is inverse to the section
obtained from the ordinary affine Kähler frame. The inverse generator is
identified explicitly, including its restrictions to every subopen.
-/

noncomputable section
namespace CycleQ2GeometricDifferentialChartTransport

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricDifferentialRestriction
  CycleQ2GeometricAffineDifferentialSheaf CycleQ2GeometricAffineChartSections
  CycleQ2GeometricSheafKaehlerMap

abbrev chartSourceRingSheaf (X : Scheme.{0}) (U : X.Opens) :
    Sheaf ((Opens.grothendieckTopology X).over U) CommRingCat.{0} := X.sheaf.over U

def chartTop {X : Scheme.{0}} (U : X.Opens) : Over U := Over.mk (𝟙 U)

def toChartTop {X : Scheme.{0}} {U : X.Opens} (V : Over U) : V ⟶ chartTop U :=
  Over.homMk V.hom (by simp [chartTop])

variable {X : Scheme.{0}} {U : X.Opens} {A : Type} [CommRing A] [Algebra ℂ A]
  (e : U.toScheme ≅ Spec (CommRingCat.of A))
  (f : X ⟶ Spec (CommRingCat.of ℂ))
  (h : e.inv ≫ U.ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))

abbrev ChartModule := OverModule X.sheaf U
abbrev ChartDerivation (M : ChartModule (X := X) (U := U)) :=
  OverDerivation X.sheaf (schemeCoefficient f) U M
abbrev ChartStructureModule : ChartModule (X := X) (U := U) :=
  SheafOfModules.unit ((ringSheaf X.sheaf).over U)
abbrev ChartDifferentialModule : ChartModule (X := X) (U := U) :=
  (differentialSheaf X.sheaf (schemeCoefficient f)).over U

omit [Algebra ℂ A] in
private theorem inverseRingIso_chartSection (W : (Opens (Spec (CommRingCat.of A)))ᵒᵖ) (a : A) :
    (CycleQ2GeometricDerivationTransport.inverseRingIso
      (chartSourceRingSheaf X U) (Spec.structureSheaf A) (chartOpensEquiv e)
      (chartSectionsIso e)).hom.app W (algebraMap A (AffineSections A W.unop) a) =
      chartSection e ((chartOpensEquiv e).inverse.obj W.unop) a := by
  rw [CycleQ2GeometricDerivationTransport.inverseRingIso_apply]
  rfl

include h in
/-- Natural complex derivations on the actual chart are determined by
the actual affine ring, mapped to sections on the terminal chart open. -/
theorem chartDerivation_ext (M : ChartModule (X := X) (U := U))
    (d₁ d₂ : ChartDerivation f M)
    (hd : ∀ a : A, d₁.d (X := op (chartTop U)) (chartSection e (chartTop U) a) =
      d₂.d (X := op (chartTop U)) (chartSection e (chartTop U) a)) : d₁ = d₂ := by
  let : (chartOpensEquiv e).inverse.IsContinuous
      (Opens.grothendieckTopology (PrimeSpectrum.Top A))
      ((Opens.grothendieckTopology X).over U) := chartOpensInverse_continuous e
  apply CycleQ2GeometricDerivationTransport.inverseDerivation_injective
    (chartSourceRingSheaf X U) (Spec.structureSheaf A) (chartOpensEquiv e)
    (chartSectionsIso e) (overCoefficient X.sheaf (schemeCoefficient f) U)
    (coefficientMap (Spec.structureSheaf A) (affineCoefficient A))
    (fun V c => chartSectionsIso_coefficient e f h V.unop c) M
  apply affineDerivation_ext
  intro a
  change d₁.d ((CycleQ2GeometricDerivationTransport.inverseRingIso
      (chartSourceRingSheaf X U) (Spec.structureSheaf A) (chartOpensEquiv e)
      (chartSectionsIso e)).hom.app (op ⊤) (algebraMap A (AffineSections A ⊤) a)) =
    d₂.d ((CycleQ2GeometricDerivationTransport.inverseRingIso
      (chartSourceRingSheaf X U) (Spec.structureSheaf A) (chartOpensEquiv e)
      (chartSectionsIso e)).hom.app (op ⊤) (algebraMap A (AffineSections A ⊤) a))
  rw [inverseRingIso_chartSection]
  let V := (chartOpensEquiv e).inverse.obj ⊤
  have hn := chartSection_naturality e (toChartTop V) a
  have h₁ := (congrArg (d₁.d (X := op V)) hn).symm.trans
    (d₁.d_map (toChartTop V).op (chartSection e (chartTop U) a))
  have h₂ := (congrArg (d₂.d (X := op V)) hn).symm.trans
    (d₂.d_map (toChartTop V).op (chartSection e (chartTop U) a))
  exact h₁.trans ((congrArg (M.val.map (toChartTop V).op) (hd a)).trans h₂.symm)

variable (frame : KaehlerDifferential ℂ A ≃ₗ[A] A)

/-- The genuine derivation of actual chart sections associated with the
affine Kähler frame. -/
def chartCoefficientDerivation :
    ChartDerivation f (ChartStructureModule (X := X) (U := U)) :=
  CycleQ2GeometricDerivationTransport.structureDerivation
    (chartSourceRingSheaf X U) (Spec.structureSheaf A) (chartOpensEquiv e)
    (chartSectionsIso e) (overCoefficient X.sheaf (schemeCoefficient f) U)
    (coefficientMap (Spec.structureSheaf A) (affineCoefficient A))
    (fun V c => chartSectionsIso_coefficient e f h V.unop c)
    (regularSectionDerivation frame)

theorem chartCoefficientDerivation_section (V : Over U) (a : A) :
    (chartCoefficientDerivation e f h frame).d (X := op V) (chartSection e V a) =
      chartSection e V (frame (KaehlerDifferential.D ℂ A a)) := by
  change (chartSectionIso e V).inv
    (sectionDerivative frame ((chartOpensEquiv e).functor.obj V)
      ((chartSectionIso e V).hom ((chartSectionIso e V).inv
        (algebraMap A (AffineSections A ((chartOpensEquiv e).functor.obj V)) a)))) = _
  rw [Iso.inv_hom_id_apply, sectionDerivative_algebraMap]
  rfl

def chartCoefficientMap : ChartDifferentialModule f ⟶ ChartStructureModule (X := X) (U := U) :=
  restrictedLift X.sheaf (schemeCoefficient f) U (ChartStructureModule (X := X) (U := U))
    (chartCoefficientDerivation e f h frame)

theorem chartCoefficientMap_D (V : Over U) (s : Γ(X, V.left)) :
    (chartCoefficientMap e f h frame).val.app (op V)
        ((universalDifferential X.sheaf (schemeCoefficient f)).d (X := op V.left) s) =
      (chartCoefficientDerivation e f h frame).d (X := op V) s :=
  PresheafOfModulesOfCommRing.Derivation.congr_d
    (restrictedLift_fac X.sheaf (schemeCoefficient f) U
      (ChartStructureModule (X := X) (U := U)) (chartCoefficientDerivation e f h frame)) s

/-- The inverse generator is the ordinary universal image of the original
affine Kähler frame; it is not a newly chosen local basis. -/
def chartFrameSection : (differentialSheaf X.sheaf (schemeCoefficient f)).val.obj (op U) :=
  sectionLift X.sheaf (schemeCoefficient f)
    (differentialSheaf X.sheaf (schemeCoefficient f))
    (universalDifferential X.sheaf (schemeCoefficient f)) U
    (chartSection e (chartTop U)) (chartSection_complex e f h (chartTop U)) (frame.symm 1)

def sectionsFromChart (M : ChartModule (X := X) (U := U)) (m : M.val.obj (op (chartTop U))) :
    M.sections :=
  M.val.sectionsMk (fun V => M.val.map (toChartTop V.unop).op m)
    (fun V W g => by rw [← M.val.map_comp_apply]; congr 2)

def unitMapFromChart (M : ChartModule (X := X) (U := U)) (m : M.val.obj (op (chartTop U))) :
    ChartStructureModule (X := X) (U := U) ⟶ M :=
  M.unitHomEquiv.symm (sectionsFromChart M m)

theorem unitMapFromChart_apply (M : ChartModule (X := X) (U := U))
    (m : M.val.obj (op (chartTop U))) (V : (Over U)ᵒᵖ) (a : Γ(X, V.unop.left)) :
    (unitMapFromChart M m).val.app V a = a • M.val.restrictₛₗ (toChartTop V.unop).op m := rfl

theorem unitMapFromChart_top (M : ChartModule (X := X) (U := U))
    (m : M.val.obj (op (chartTop U))) (a : Γ(X, U)) :
    (unitMapFromChart M m).val.app (op (chartTop U)) a = a • m := by
  rw [unitMapFromChart_apply]
  have hm : M.val.map (toChartTop (chartTop U)).op m = m := by
    change M.val.presheaf.map (𝟙 (op (chartTop U))) m = m
    exact congrArg (fun k : M.val.presheaf.obj (op (chartTop U)) ⟶
      M.val.presheaf.obj (op (chartTop U)) => k m) (M.val.presheaf.map_id _)
  exact congrArg (fun z : M.val.obj (op (chartTop U)) => a • z) hm

def chartFrameMap : ChartStructureModule (X := X) (U := U) ⟶ ChartDifferentialModule f :=
  unitMapFromChart (ChartDifferentialModule f) (chartFrameSection e f h frame)

theorem chartCoefficientMap_sectionLift (ω : KaehlerDifferential ℂ A) :
    (chartCoefficientMap e f h frame).val.app (op (chartTop U))
        (sectionLift X.sheaf (schemeCoefficient f)
          (differentialSheaf X.sheaf (schemeCoefficient f))
          (universalDifferential X.sheaf (schemeCoefficient f)) U
          (chartSection e (chartTop U)) (chartSection_complex e f h (chartTop U)) ω) =
      chartSection e (chartTop U) (frame ω) := by
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D ℂ A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [sectionLift_D]
      exact (chartCoefficientMap_D e f h frame (chartTop U)
        (chartSection e (chartTop U) a)).trans
          (chartCoefficientDerivation_section e f h frame (chartTop U) a)
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
      rw [sectionLift_smul, ((chartCoefficientMap e f h frame).val.app (op (chartTop U))).hom.map_smul,
        hx]
      change chartSection e (chartTop U) a * chartSection e (chartTop U) (frame x) =
        chartSection e (chartTop U) (frame (a • x))
      rw [frame.map_smul]
      exact (map_mul (chartSection e (chartTop U)) a (frame x)).symm

theorem chartCoefficientMap_frameSection :
    (chartCoefficientMap e f h frame).val.app (op (chartTop U))
      (chartFrameSection e f h frame) = (1 : Γ(X, U)) := by
  have hc := chartCoefficientMap_sectionLift e f h frame (frame.symm 1)
  simpa only [chartFrameSection, LinearEquiv.apply_symm_apply, map_one] using hc

theorem chartFrameMap_coefficientMap :
    chartFrameMap e f h frame ≫ chartCoefficientMap e f h frame =
      𝟙 (ChartStructureModule (X := X) (U := U)) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (chartCoefficientMap e f h frame).val.app V
    ((unitMapFromChart (ChartDifferentialModule f) (chartFrameSection e f h frame)).val.app V a) = a
  rw [unitMapFromChart_apply, map_smul, PresheafOfModules.restrictₛₗ_apply, PresheafOfModules.naturality_apply,
    chartCoefficientMap_frameSection]
  change (show Γ(X, V.unop.left) from a) * X.presheaf.map V.unop.hom.op (1 : Γ(X, U)) = a
  rw [map_one, mul_one]

theorem chartCoefficientMap_frameMap :
    chartCoefficientMap e f h frame ≫ chartFrameMap e f h frame =
      𝟙 (ChartDifferentialModule f) := by
  apply restrictedLift_unique X.sheaf (schemeCoefficient f) U
  apply chartDerivation_ext e f h
  intro a
  change (unitMapFromChart (ChartDifferentialModule f) (chartFrameSection e f h frame)).val.app
      (op (chartTop U)) ((chartCoefficientMap e f h frame).val.app (op (chartTop U))
        ((universalDifferential X.sheaf (schemeCoefficient f)).d
          (chartSection e (chartTop U) a))) =
    (universalDifferential X.sheaf (schemeCoefficient f)).d (chartSection e (chartTop U) a)
  have hc := (chartCoefficientMap_D e f h frame (chartTop U)
    (chartSection e (chartTop U) a)).trans
      (chartCoefficientDerivation_section e f h frame (chartTop U) a)
  refine (congrArg (fun z : Γ(X, U) =>
    (unitMapFromChart (ChartDifferentialModule f) (chartFrameSection e f h frame)).val.app
      (op (chartTop U)) z) hc).trans ?_
  rw [unitMapFromChart_top]
  change chartSection e (chartTop U) (frame (KaehlerDifferential.D ℂ A a)) •
      sectionLift X.sheaf (schemeCoefficient f)
        (differentialSheaf X.sheaf (schemeCoefficient f))
        (universalDifferential X.sheaf (schemeCoefficient f)) U
        (chartSection e (chartTop U)) (chartSection_complex e f h (chartTop U)) (frame.symm 1) = _
  have he : frame (KaehlerDifferential.D ℂ A a) • frame.symm 1 = KaehlerDifferential.D ℂ A a := by
    apply frame.injective
    rw [frame.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  exact (sectionLift_smul X.sheaf (schemeCoefficient f)
    (differentialSheaf X.sheaf (schemeCoefficient f))
    (universalDifferential X.sheaf (schemeCoefficient f)) U
    (chartSection e (chartTop U)) (chartSection_complex e f h (chartTop U))
    (frame (KaehlerDifferential.D ℂ A a)) (frame.symm 1)).symm.trans
      ((congrArg (sectionLift X.sheaf (schemeCoefficient f)
        (differentialSheaf X.sheaf (schemeCoefficient f))
        (universalDifferential X.sheaf (schemeCoefficient f)) U
        (chartSection e (chartTop U)) (chartSection_complex e f h (chartTop U))) he).trans
          (sectionLift_D X.sheaf (schemeCoefficient f)
            (differentialSheaf X.sheaf (schemeCoefficient f))
            (universalDifferential X.sheaf (schemeCoefficient f)) U
            (chartSection e (chartTop U)) (chartSection_complex e f h (chartTop U)) a))

/-- An actual affine scheme chart and a frame of its actual Kähler module
give a frame of the actual differential sheaf on the restricted over-site. -/
def chartFrameIso : ChartDifferentialModule f ≅ ChartStructureModule (X := X) (U := U) where
  hom := chartCoefficientMap e f h frame
  inv := chartFrameMap e f h frame
  hom_inv_id := chartCoefficientMap_frameMap e f h frame
  inv_hom_id := chartFrameMap_coefficientMap e f h frame

theorem chartFrameIso_inv_one :
    (chartFrameIso e f h frame).inv.val.app (op (chartTop U)) (1 : Γ(X, U)) =
      chartFrameSection e f h frame := by
  change (unitMapFromChart (ChartDifferentialModule f)
    (chartFrameSection e f h frame)).val.app (op (chartTop U)) (1 : Γ(X, U)) = _
  rw [unitMapFromChart_top, one_smul]

theorem chartFrameIso_inv_one_subopen (V : Over U) :
    (chartFrameIso e f h frame).inv.val.app (op V) (1 : Γ(X, V.left)) =
      sectionLift X.sheaf (schemeCoefficient f)
        (differentialSheaf X.sheaf (schemeCoefficient f))
        (universalDifferential X.sheaf (schemeCoefficient f)) V.left
        (chartSection e V) (chartSection_complex e f h V) (frame.symm 1) := by
  change (unitMapFromChart (ChartDifferentialModule f)
    (chartFrameSection e f h frame)).val.app (op V) (1 : Γ(X, V.left)) = _
  rw [unitMapFromChart_apply, one_smul]
  exact sectionLift_restriction X.sheaf (schemeCoefficient f)
    (differentialSheaf X.sheaf (schemeCoefficient f))
    (universalDifferential X.sheaf (schemeCoefficient f)) U
    (chartSection e (chartTop U)) (chartSection_complex e f h (chartTop U))
    V.left V.hom.le (chartSection e V) (chartSection_complex e f h V)
    (chartSection_naturality e (toChartTop V)) (frame.symm 1)

end CycleQ2GeometricDifferentialChartTransport
end
