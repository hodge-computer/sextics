import Proposal.GeometricMonicGenericSupport
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Topology.NoetherianSpace
import Mathlib.Order.Minimal
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-! Mayer–Vietoris descent for the support quotient. Local vanishing below degree four gives global gluing of degree-four classes.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2DeRhamNegative

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRhamInt)
open CycleQ2InjectiveCech (AbSheaf)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) (r : ℕ) [SmoothOfRelativeDimension r p]
    [HasDerivedCategory.{1} (AbSheaf (show TopCat from X))]
private abbrev E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0

/-- The native relative de Rham complex has no negative hypercohomology
with coefficients in any source sheaf placed in degree zero. -/
theorem eq_zero (A : AbSheaf (show TopCat from X)) (q : ℤ) (hq : q < 0)
    (f : E.obj A ⟶ (DerivedCategory.Q.obj (relativeDeRhamInt p r))⟦q⟧) :
    f = 0 := by
  let K : CochainComplex (AbSheaf (show TopCat from X)) ℤ := relativeDeRhamInt p r
  let e := ComplexShape.embeddingUpIntGE 0
  let : K.IsStrictlyGE 0 := by
    change ((CycleQ2IntrinsicDeRhamSheaves.relativeDeRham p r).extend e).IsStrictlySupported e
    infer_instance
  let D : DerivedCategory.{1} (AbSheaf (show TopCat from X)) :=
    DerivedCategory.Q.obj K
  let : D.IsGE 0 :=
    (DerivedCategory.isGE_Q_obj_iff.{1} K 0).mpr inferInstance
  apply DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f 0 (-q) (by omega)
  · infer_instance
  · exact DerivedCategory.TStructure.t.isGE_shift D 0 q (-q) (by omega)

end CycleQ2DeRhamNegative

namespace CycleQ2LocalDescent

open TopologicalSpace
universe u v w
variable {X : Type u} [TopologicalSpace X] [NoetherianSpace X]
  {F : Opens X → Type v}
  (r : ∀ {V W : Opens X}, V ≤ W → F W → F V)
  (comp : ∀ {D V W : Opens X} (h : D ≤ V) (j : V ≤ W) (a : F W),
    r h (r j a) = r (h.trans j) a)
  (ident : ∀ {W : Opens X} (a : F W), r le_rfl a = a)

def BinarySeparated : Prop :=
  ∀ (U V : Opens X) (a b : F (U ⊔ V)),
    r (le_sup_left : U ≤ U ⊔ V) a = r le_sup_left b →
    r (le_sup_right : V ≤ U ⊔ V) a = r le_sup_right b → a = b

def BinaryGluing : Prop :=
  ∀ (U V : Opens X) (a : F U) (b : F V),
    r (inf_le_left : U ⊓ V ≤ U) a = r inf_le_right b →
    ∃ c : F (U ⊔ V), r le_sup_left c = a ∧ r le_sup_right c = b

omit [NoetherianSpace X] in
private theorem separated_cover (sep : BinarySeparated r)
    {W U V : Opens X} (u : U ≤ W) (v : V ≤ W) (h : W ≤ U ⊔ V)
    (a b : F W) (hu : r u a = r u b) (hv : r v a = r v b) : a = b := by
  obtain rfl := le_antisymm h (sup_le u v)
  exact sep U V a b hu hv

include comp ident

/-- On a Noetherian space binary separatedness detects equality on arbitrary neighborhoods. -/
theorem eq_of_local (sep : BinarySeparated r) [Subsingleton (F ⊥)]
    {W : Opens X} {a b : F W}
    (h : ∀ x ∈ W, ∃ (V : Opens X) (v : V ≤ W), x ∈ V ∧ r v a = r v b) : a = b := by
  let P (V : Opens X) := ∃ v : V ≤ W, r v a = r v b
  obtain ⟨V,hV⟩ := exists_maximal_of_wellFoundedGT P
    ⟨⊥,bot_le,Subsingleton.elim _ _⟩
  obtain ⟨v,hv⟩ := hV.prop
  have hw : W ≤ V := by
    intro x hx
    obtain ⟨D,d,hdx,hd⟩ := h x hx
    have hD : P (V ⊔ D) := by
      refine ⟨sup_le v d,sep V D _ _ ?_ ?_⟩
      · simpa only [comp] using hv
      · simpa only [comp] using hd
    exact (le_sup_right.trans (hV.le_of_ge hD le_sup_left)) hdx
  obtain rfl := le_antisymm v hw
  simpa only [ident] using hv

/-- Pointwise agreement on the overlaps suffices for a global section once
the two-open Mayer–Vietoris maps are jointly injective. -/
theorem exists_global (sep : BinarySeparated r) (glue : BinaryGluing r)
    [Subsingleton (F ⊥)] [Nonempty (F ⊥)]
    {ι : Type w} (U : ι → Opens X) (a : ∀ n, F (U n))
    (cover : ∀ x : X, ∃ n, x ∈ U n)
    (agree : ∀ n m (x : X), x ∈ U n → x ∈ U m →
      ∃ (D : Opens X) (d : D ≤ U n) (e : D ≤ U m), x ∈ D ∧ r d (a n) = r e (a m)) :
    ∃ s : F ⊤, ∀ n, r (le_top : U n ≤ ⊤) s = a n := by
  classical
  have compatible (n m) (Z : Opens X) (z : Z ≤ U n) (w : Z ≤ U m) :
      r z (a n) = r w (a m) := by
    apply eq_of_local r comp ident sep
    intro x hx
    obtain ⟨D,d,e,xd,he⟩ := agree n m x (z hx) (w hx)
    refine ⟨Z ⊓ D,inf_le_left,⟨hx,xd⟩,?_⟩
    simpa only [comp] using congrArg (r (inf_le_right : Z ⊓ D ≤ D)) he
  let P (V : Opens X) := ∃ b : F V, ∀ n (Z : Opens X) (z : Z ≤ V) (w : Z ≤ U n),
    r z b = r w (a n)
  have start : P ⊥ := by
    refine ⟨Classical.choice inferInstance, fun n Z z w => ?_⟩
    obtain rfl := bot_unique z
    exact Subsingleton.elim _ _
  obtain ⟨V,hV⟩ := exists_maximal_of_wellFoundedGT P ⟨⊥,start⟩
  obtain ⟨b,hb⟩ := hV.prop
  have extend (n) : P (V ⊔ U n) := by
    obtain ⟨c,cv,cu⟩ := glue V (U n) b (a n) (hb n _ inf_le_left inf_le_right)
    refine ⟨c,fun m Z z w => ?_⟩
    apply separated_cover r sep (U := Z ⊓ V) (V := Z ⊓ U n) inf_le_left inf_le_left
    · rw [← inf_sup_left]
      exact le_inf le_rfl z
    · calc
        _ = r (inf_le_right : Z ⊓ V ≤ V) (r le_sup_left c) := by rw [comp,comp]
        _ = r (inf_le_right : Z ⊓ V ≤ V) b := congrArg _ cv
        _ = _ := (hb m _ inf_le_right (inf_le_left.trans w)).trans (comp _ _ _).symm
    · calc
        _ = r (inf_le_right : Z ⊓ U n ≤ U n) (r le_sup_right c) := by rw [comp,comp]
        _ = r (inf_le_right : Z ⊓ U n ≤ U n) (a n) := congrArg _ cu
        _ = _ := (compatible n m _ inf_le_right (inf_le_left.trans w)).trans (comp _ _ _).symm
  have eq : V = ⊤ := top_unique (by
    intro x _
    obtain ⟨n,hn⟩ := cover x
    exact (le_sup_right.trans (hV.le_of_ge (extend n) le_sup_left)) hn)
  subst V
  exact ⟨b,fun n => (hb n _ le_top le_rfl).trans (ident _)⟩

end CycleQ2LocalDescent

namespace CycleQ2BinaryDerivedUnique

open CategoryTheory CategoryTheory.Limits

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private abbrev E := DerivedCategory.singleFunctor C 0

/-- Two classes on the union agreeing on both opens coincide if the
overlap group in the preceding degree vanishes. -/
theorem ext {I U V W : C} (iu : I ⟶ U) (iv : I ⟶ V) (uw : U ⟶ W) (vw : V ⟶ W)
    (hz : biprod.lift iu (-iv) ≫ biprod.desc uw vw = 0)
    (hS : (ShortComplex.mk (biprod.lift iu (-iv)) (biprod.desc uw vw) hz).ShortExact)
    {T : DerivedCategory C} (hvan : ∀ f : ((E (C := C)).obj I)⟦(1 : ℤ)⟧ ⟶ T, f = 0)
    {c c' : (E (C := C)).obj W ⟶ T}
    (hu : (E (C := C)).map uw ≫ c = (E (C := C)).map uw ≫ c')
    (hv : (E (C := C)).map vw ≫ c = (E (C := C)).map vw ≫ c') :
    c = c' := by
  let F := E (C := C)
  change F.map uw ≫ c = F.map uw ≫ c' at hu
  change F.map vw ≫ c = F.map vw ≫ c' at hv
  have hk : F.map (biprod.desc uw vw) ≫ (c - c') = 0 := by
    simp only [Preadditive.comp_sub, biprod.desc_eq, F.map_add, F.map_comp,
      Preadditive.add_comp, Category.assoc, hu, hv, sub_self]
  obtain ⟨f, hf⟩ := hS.singleTriangle.yoneda_exact₃ hS.singleTriangle_distinguished (c - c') hk
  have hf₀ : f = 0 := hvan f
  exact sub_eq_zero.mp (hf.trans (by rw [hf₀]; exact comp_zero))

end CycleQ2BinaryDerivedUnique

namespace CycleQ2BinaryDerivedLift

open CategoryTheory CategoryTheory.Limits

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private abbrev E := DerivedCategory.singleFunctor C 0

/-- A pair of derived classes agreeing on the intersection extends to the union
when its Mayer–Vietoris sequence of source objects is short exact. -/
theorem glue {I U V W : C} (iu : I ⟶ U) (iv : I ⟶ V) (uw : U ⟶ W) (vw : V ⟶ W)
    (hz : biprod.lift iu (-iv) ≫ biprod.desc uw vw = 0)
    (hS : (ShortComplex.mk (biprod.lift iu (-iv)) (biprod.desc uw vw) hz).ShortExact)
    {T : DerivedCategory C} (a : (E (C := C)).obj U ⟶ T) (b : (E (C := C)).obj V ⟶ T)
    (agree : (E (C := C)).map iu ≫ a = (E (C := C)).map iv ≫ b) :
    ∃ c : (E (C := C)).obj W ⟶ T,
      (E (C := C)).map uw ≫ c = a ∧ (E (C := C)).map vw ≫ c = b := by
  let F := E (C := C)
  let p : F.obj (U ⊞ V) ⟶ T :=
    F.map biprod.fst ≫ a + F.map biprod.snd ≫ b
  change F.map iu ≫ a = F.map iv ≫ b at agree
  have hp : F.map (biprod.lift iu (-iv)) ≫ p = 0 := by
    simp only [p, Preadditive.comp_add, ← Category.assoc, ← F.map_comp,
      biprod.lift_fst, biprod.lift_snd, F.map_neg, Preadditive.neg_comp, agree, add_neg_cancel]
  obtain ⟨c, hc⟩ := hS.singleTriangle.yoneda_exact₂ hS.singleTriangle_distinguished p hp
  change F.obj W ⟶ T at c
  change p = F.map (biprod.desc uw vw) ≫ c at hc
  refine ⟨c, ?_, ?_⟩
  · change F.map uw ≫ c = a
    calc
      _ = F.map (biprod.inl : U ⟶ U ⊞ V) ≫ (F.map (biprod.desc uw vw) ≫ c) := by
        rw [← Category.assoc, ← F.map_comp, biprod.inl_desc]
      _ = F.map biprod.inl ≫ p := by rw [← hc]
      _ = a := by simp [p, Preadditive.comp_add, ← Category.assoc, ← F.map_comp]
  · change F.map vw ≫ c = b
    calc
      _ = F.map (biprod.inr : V ⟶ U ⊞ V) ≫ (F.map (biprod.desc uw vw) ≫ c) := by
        rw [← Category.assoc, ← F.map_comp, biprod.inr_desc]
      _ = F.map biprod.inr ≫ p := by rw [← hc]
      _ = b := by simp [p, Preadditive.comp_add, ← Category.assoc, ← F.map_comp]

end CycleQ2BinaryDerivedLift

namespace CycleQ2SupportMV

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf freeOpen freeOpenMap)
open CycleQ2RelativeOpenSupport (quotient sequence shortExact stalk_zero)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2FreeOpenStalk (St)

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

variable {X : TopCat.{0}} (C : Opens X)

private abbrev sx (x : X) : AbSheaf X ⥤ AddCommGrpCat.{0} := St x

local instance stalk_additive (x : X) : (sx x).Additive := by
  change (St x).Additive
  dsimp [St]
  infer_instance

local instance stalk_zero_maps (x : X) : (sx x).PreservesZeroMorphisms := by
  exact @Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _ (stalk_additive x)

local instance stalk_limits (x : X) : PreservesFiniteLimits (sx x) := by
  change PreservesFiniteLimits (St x)
  dsimp [St]
  infer_instance

local instance stalk_colimits (x : X) : PreservesFiniteColimits (sx x) := by
  change PreservesFiniteColimits (St x)
  dsimp [St]
  infer_instance

abbrev M (W : Opens X) := quotient (show W ⊓ C ≤ W from inf_le_left)

abbrev π (W : Opens X) : freeOpen W ⟶ M C W :=
  (sequence (show W ⊓ C ≤ W from inf_le_left)).g

instance projection_epi (W : Opens X) : Epi (π C W) :=
  (shortExact (show W ⊓ C ≤ W from inf_le_left)).epi_g

abbrev inc {W V : Opens X} (h : W ≤ V) : M C W ⟶ M C V :=
  (supportMap (show W ⊓ C ≤ W from inf_le_left) (show V ⊓ C ≤ V from inf_le_left)
    (inf_le_inf_right _ h) h).τ₃

@[reassoc] theorem natural {W V : Opens X} (h : W ≤ V) :
    π C W ≫ inc C h = freeOpenMap h ≫ π C V :=
  (supportMap (show W ⊓ C ≤ W from inf_le_left) (show V ⊓ C ≤ V from inf_le_left)
    (inf_le_inf_right _ h) h).comm₂₃.symm

theorem inc_comp {W V T : Opens X} (h : W ≤ V) (j : V ≤ T) :
    inc C h ≫ inc C j = inc C (h.trans j) := by
  apply (cancel_epi (π C W)).mp
  rw [natural_assoc,natural,natural,← Category.assoc]
  exact congrArg (fun t => t ≫ π C T)
    (CycleQ2MayerVietorisRestriction.freeOpenSheaf.map_comp (homOfLE h) (homOfLE j)).symm

def mv (U V : Opens X) : ShortComplex (AbSheaf X) :=
  ShortComplex.mk
    (biprod.lift (inc C (inf_le_left : U ⊓ V ≤ U)) (-(inc C (inf_le_right : U ⊓ V ≤ V))))
    (biprod.desc (inc C (le_sup_left : U ≤ U ⊔ V)) (inc C (le_sup_right : V ≤ U ⊔ V)))
    (by rw [biprod.lift_desc,Preadditive.neg_comp,inc_comp,inc_comp,add_neg_cancel])

def project (U V : Opens X) : (Opens.mayerVietorisSquare U V).shortComplex ⟶ mv C U V where
  τ₁ := π C (U ⊓ V)
  τ₂ := biprod.map (π C U) (π C V)
  τ₃ := π C (U ⊔ V)
  comm₁₂ := by
    change π C (U ⊓ V) ≫ biprod.lift (inc C inf_le_left) (-(inc C inf_le_right)) =
      biprod.lift (freeOpenMap (inf_le_left : U ⊓ V ≤ U)) (-(freeOpenMap (inf_le_right : U ⊓ V ≤ V))) ≫
        biprod.map (π C U) (π C V)
    apply biprod.hom_ext <;> simp only [Category.assoc,biprod.lift_fst,biprod.lift_snd,
      biprod.map_fst,biprod.map_snd,biprod.lift_fst_assoc,biprod.lift_snd_assoc,
      Preadditive.neg_comp,Preadditive.comp_neg,natural]
  comm₂₃ := by
    change biprod.map (π C U) (π C V) ≫ biprod.desc (inc C le_sup_left) (inc C le_sup_right) =
      biprod.desc (freeOpenMap (le_sup_left : U ≤ U ⊔ V)) (freeOpenMap (le_sup_right : V ≤ U ⊔ V)) ≫ π C (U ⊔ V)
    apply biprod.hom_ext' <;> simp only [biprod.inl_map_assoc,biprod.inr_map_assoc,
      biprod.inl_desc,biprod.inr_desc,biprod.inl_desc_assoc,biprod.inr_desc_assoc,
      natural]

theorem outside_iso (W : Opens X) (x : X) (hx : x ∉ C) : IsIso ((sx x).map (π C W)) := by
  let : Mono (sequence (show W ⊓ C ≤ W from inf_le_left)).f := (shortExact _).mono_f
  apply ((shortExact (show W ⊓ C ≤ W from inf_le_left)).map (sx x)).isIso_g_iff.mpr
  exact CycleQ2FreeOpenAtPoint.zero_outside x (U := W ⊓ C) (fun h ↦ hx h.2)

theorem inside_zero (W : Opens X) (x : X) (hx : x ∈ C) : IsZero ((sx x).obj (M C W)) := by
  apply stalk_zero
  by_cases h : x ∈ W
  · exact Or.inl ⟨h,hx⟩
  · exact Or.inr h

theorem stalk_biprod_iso (U V : Opens X) (x : X) (hx : x ∉ C) :
    IsIso ((sx x).map (biprod.map (π C U) (π C V))) := by
  let F := sx x
  let : F.Additive := stalk_additive x
  let m := biprod.map (F.map (π C U)) (F.map (π C V))
  let e := F.mapBiprod (freeOpen U) (freeOpen V)
  let e' := F.mapBiprod (M C U) (M C V)
  have he : F.map (biprod.map (π C U) (π C V)) ≫ e'.hom = e.hom ≫ m := by
    apply biprod.hom_ext
    · simp only [Category.assoc, e', e, m, Functor.mapBiprod_hom,
        biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc, ← F.map_comp]
    · simp only [Category.assoc, e', e, m, Functor.mapBiprod_hom,
        biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc, ← F.map_comp]
  have hU : IsIso (F.map (π C U)) := outside_iso C U x hx
  have hV : IsIso (F.map (π C V)) := outside_iso C V x hx
  have : IsIso m := (biprod.mapIso (asIso (F.map (π C U))) (asIso (F.map (π C V)))).isIso_hom
  have : IsIso (F.map (biprod.map (π C U) (π C V)) ≫ e'.hom) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_right _ e'.hom

theorem stalk_shortExact (U V : Opens X) (x : X) : ((mv C U V).map (sx x)).ShortExact := by
  let F := sx x
  let : F.Additive := stalk_additive x
  by_cases h : x ∈ C
  · have hm : IsZero (F.obj (M C U ⊞ M C V)) := (F.mapBiprod _ _).isZero_iff.mpr <|
      (biprod_isZero_iff _ _).mpr ⟨inside_zero C U x h, inside_zero C V x h⟩
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ ((mv C U V).map (sx x)) hm)
      ⟨fun _ _ _ ↦ (inside_zero C (U ⊓ V) x h).eq_of_tgt _ _⟩
      ⟨fun _ _ _ ↦ (inside_zero C (U ⊔ V) x h).eq_of_src _ _⟩
  · let f := F.mapShortComplex.map (project C U V)
    have : IsIso f.τ₁ := outside_iso C _ x h
    have : IsIso f.τ₂ := stalk_biprod_iso C U V x h
    have : IsIso f.τ₃ := outside_iso C _ x h
    let e := @asIso _ _ _ _ f (ShortComplex.isIso_of_isIso f)
    exact ShortComplex.shortExact_of_iso e ((Opens.mayerVietorisSquare U V).shortComplex_shortExact.map F)

theorem mv_shortExact (U V : Opens X) : (mv C U V).ShortExact where
  exact := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr fun x ↦ (stalk_shortExact C U V x).exact
  mono_f := (TopCat.Presheaf.mono_iff_stalk_mono _).mpr fun x ↦ (stalk_shortExact C U V x).mono_f
  epi_g := by
    let f := project C U V
    have : Epi ((Opens.mayerVietorisSquare U V).shortComplex.g ≫ π C (U ⊔ V)) :=
      epi_comp' (Opens.mayerVietorisSquare U V).shortComplex_shortExact.epi_g (projection_epi C _)
    have : Epi (f.τ₂ ≫ (mv C U V).g) := by rw [f.comm₂₃]; assumption
    exact epi_of_epi f.τ₂ _

theorem glue [HasDerivedCategory.{1} (AbSheaf X)] (U V : Opens X) {T : DerivedCategory (AbSheaf X)}
    (a : (DerivedCategory.singleFunctor _ 0).obj (M C U) ⟶ T)
    (b : (DerivedCategory.singleFunctor _ 0).obj (M C V) ⟶ T)
    (agree : (DerivedCategory.singleFunctor _ 0).map (inc C (inf_le_left : U ⊓ V ≤ U)) ≫ a =
      (DerivedCategory.singleFunctor _ 0).map (inc C (inf_le_right : U ⊓ V ≤ V)) ≫ b) :
    ∃ c : (DerivedCategory.singleFunctor _ 0).obj (M C (U ⊔ V)) ⟶ T,
      (DerivedCategory.singleFunctor _ 0).map (inc C le_sup_left) ≫ c = a ∧
      (DerivedCategory.singleFunctor _ 0).map (inc C le_sup_right) ≫ c = b :=
  CycleQ2BinaryDerivedLift.glue _ _ _ _ (mv C U V).zero (mv_shortExact C U V) a b agree

end CycleQ2SupportMV

namespace CycleQ2SupportSeparated

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2SupportMV (M inc mv mv_shortExact)

variable {X : TopCat.{0}} [HasDerivedCategory.{1} (AbSheaf X)] (C U V : Opens X)
private abbrev E := DerivedCategory.singleFunctor (AbSheaf X) 0

theorem eq_of_restrict {T : DerivedCategory (AbSheaf X)}
    (hvan : ∀ g : (E.obj (M C (U ⊓ V)))⟦(1:ℤ)⟧ ⟶ T, g = 0)
    (a b : E.obj (M C (U ⊔ V)) ⟶ T)
    (hu : E.map (inc C (le_sup_left : U ≤ U ⊔ V)) ≫ a = E.map (inc C le_sup_left) ≫ b)
    (hv : E.map (inc C (le_sup_right : V ≤ U ⊔ V)) ≫ a = E.map (inc C le_sup_right) ≫ b) :
    a = b :=
  CycleQ2BinaryDerivedUnique.ext _ _ _ _ (mv C U V).zero (mv_shortExact C U V) hvan hu hv

theorem eq_of_previous_degree (K : DerivedCategory (AbSheaf X)) (q : ℤ)
    (hvan : ∀ g : E.obj (M C (U ⊓ V)) ⟶ K⟦q-1⟧, g = 0)
    (a b : E.obj (M C (U ⊔ V)) ⟶ K⟦q⟧)
    (hu : E.map (inc C (le_sup_left : U ≤ U ⊔ V)) ≫ a = E.map (inc C le_sup_left) ≫ b)
    (hv : E.map (inc C (le_sup_right : V ≤ U ⊔ V)) ≫ a = E.map (inc C le_sup_right) ≫ b) :
    a = b :=
  by
    apply eq_of_restrict C U V _ a b hu hv
    intro g
    let F := shiftFunctor (DerivedCategory (AbSheaf X)) (1:ℤ)
    let e := (shiftFunctorAdd' (DerivedCategory (AbSheaf X)) (q-1) 1 q (by omega)).app K
    let p : E.obj (M C (U ⊓ V)) ⟶ K⟦q-1⟧ := F.preimage (g ≫ e.hom)
    have hp : F.map p = g ≫ e.hom := F.map_preimage _
    apply (cancel_mono e.hom).1
    rw [← hp, hvan p, F.map_zero, zero_comp]

end CycleQ2SupportSeparated

namespace CycleQ2NoetherianSupport

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf freeOpenMap)
open CycleQ2MayerVietorisRestriction (freeOpenSheaf)
open CycleQ2SupportMV (M inc inc_comp π natural)

variable {X : TopCat.{0}} [HasDerivedCategory.{1} (AbSheaf X)] (C : Opens X)
private abbrev E := DerivedCategory.singleFunctor (AbSheaf X) 0

omit [HasDerivedCategory.{1} (AbSheaf X)] in
private theorem inc_self (W : Opens X) : inc C (le_rfl : W ≤ W) = 𝟙 _ := by
  apply (cancel_epi (π C W)).mp
  rw [natural,Category.comp_id]
  have e : freeOpenMap (le_rfl : W ≤ W) = 𝟙 _ := freeOpenSheaf.map_id W
  rw [e,Category.id_comp]

omit [HasDerivedCategory.{1} (AbSheaf X)] in
private theorem bot_zero : IsZero (M C ⊥) := by
  let h : (⊥ : Opens X) ⊓ C ≤ ⊥ := inf_le_left
  have : IsIso (homOfLE h) := homOfLE_isIso_of_eq h (by simp)
  have : IsIso (freeOpenMap h) := inferInstanceAs (IsIso (freeOpenSheaf.map (homOfLE h)))
  exact isZero_cokernel_of_epi (freeOpenMap h)

abbrev res {V W : Opens X} (h : V ≤ W) {T : DerivedCategory (AbSheaf X)}
    (a : E.obj (M C W) ⟶ T) : E.obj (M C V) ⟶ T :=
  E.map (inc C h) ≫ a

private theorem res_comp {V W D : Opens X} (h : D ≤ V) (j : V ≤ W)
    {T : DerivedCategory (AbSheaf X)} (a : E.obj (M C W) ⟶ T) :
    res C h (res C j a) = res C (h.trans j) a := by
  simp only [res,← Category.assoc,← CategoryTheory.Functor.map_comp,inc_comp]

private theorem res_self (W : Opens X) {T : DerivedCategory (AbSheaf X)}
    (a : E.obj (M C W) ⟶ T) : res C le_rfl a = a := by
  simp only [res,inc_self,CategoryTheory.Functor.map_id,Category.id_comp]

private instance bot_subsingleton (T : DerivedCategory (AbSheaf X)) :
    Subsingleton (E.obj (M C ⊥) ⟶ T) :=
  ⟨(E.map_isZero (bot_zero C)).eq_of_src⟩

theorem eq_of_local [NoetherianSpace X] (K : DerivedCategory (AbSheaf X)) (q : ℤ)
    (hvan : ∀ V (g : E.obj (M C V) ⟶ K⟦q-1⟧), g = 0)
    {W : Opens X} {a b : E.obj (M C W) ⟶ K⟦q⟧}
    (h : ∀ x ∈ W, ∃ (V : Opens X) (v : V ≤ W), x ∈ V ∧ res C v a = res C v b) : a = b :=
  CycleQ2LocalDescent.eq_of_local (fun j z => res C j z)
    (fun i j z => res_comp C i j z) (fun z => res_self C _ z)
    (fun U V => CycleQ2SupportSeparated.eq_of_previous_degree C U V K q (hvan _)) h

/-- Local compatible supported degree-q classes on a Noetherian space glue when
the supported maps in the preceding degree vanish on opens. -/
theorem global [NoetherianSpace X] (K : DerivedCategory (AbSheaf X)) (q : ℤ)
    (hvan : ∀ W (g : E.obj (M C W) ⟶ K⟦q-1⟧), g = 0)
    {ι : Type*} (U : ι → Opens X) (a : ∀ n, E.obj (M C (U n)) ⟶ K⟦q⟧)
    (cover : ∀ x : X, ∃ n, x ∈ U n)
    (agree : ∀ n m (x : X), x ∈ U n → x ∈ U m →
      ∃ (D : Opens X) (d : D ≤ U n) (e : D ≤ U m), x ∈ D ∧ res C d (a n) = res C e (a m)) :
    ∃ s : E.obj (M C ⊤) ⟶ K⟦q⟧, ∀ n, res C le_top s = a n := by
  letI : Nonempty (E.obj (M C ⊥) ⟶ K⟦q⟧) := ⟨0⟩
  exact CycleQ2LocalDescent.exists_global (fun j z => res C j z)
    (fun i j z => res_comp C i j z) (fun z => res_self C _ z)
    (fun V W => CycleQ2SupportSeparated.eq_of_previous_degree C V W K q (hvan _))
    (fun V W => CycleQ2SupportMV.glue C V W) U a cover agree

end CycleQ2NoetherianSupport

namespace CycleQ2SupportPurityDescent

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRhamInt)
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2SupportMV (M)
open CycleQ2NoetherianSupport (res)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) (r : ℕ) [SmoothOfRelativeDimension r p]
    [HasDerivedCategory.{1} (AbSheaf (show TopCat from X))]
    [NoetherianSpace X] (C : X.Opens)
private abbrev E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0
private abbrev K : DerivedCategory.{1} (AbSheaf (show TopCat from X)) :=
  DerivedCategory.Q.obj (relativeDeRhamInt p r)

/-- Local annihilation of every class through degree n implies its
vanishing on every open. The negative base case follows from the actual
relative complex being concentrated in nonnegative degrees. -/
theorem vanish (n : ℕ)
    (loc : ∀ (j : ℕ), j ≤ n → ∀ (W : X.Opens) (a : E.obj (M C W) ⟶ (K p r)⟦(j:ℤ)⟧),
      ∀ x ∈ W, ∃ (V : X.Opens) (h : V ≤ W), x ∈ V ∧ res C h a = 0)
    (W : X.Opens) (a : E.obj (M C W) ⟶ (K p r)⟦(n:ℤ)⟧) : a = 0 := by
  induction n generalizing W with
  | zero =>
    refine CycleQ2NoetherianSupport.eq_of_local C (K p r) 0 ?_ (W := W) ?_
    · intro D f
      exact CycleQ2DeRhamNegative.eq_zero p r (M C D) (0-1) (by decide) f
    · intro x hx
      obtain ⟨V,h,hxV,he⟩ := loc 0 le_rfl W a x hx
      exact ⟨V,h,hxV,by simpa only [res,CategoryTheory.Limits.comp_zero] using he⟩
  | succ n ih =>
    refine CycleQ2NoetherianSupport.eq_of_local C (K p r) ((n+1:ℕ):ℤ) ?_ (W := W) ?_
    · intro D
      have he : ((n+1:ℕ):ℤ) - 1 = (n:ℤ) := by omega
      rw [he]
      exact ih (fun j hj => loc j (Nat.le_succ_of_le hj)) D
    · intro x hx
      obtain ⟨V,h,hxV,he⟩ := loc (n+1) le_rfl W a x hx
      exact ⟨V,h,hxV,by simpa only [res,CategoryTheory.Limits.comp_zero] using he⟩

/-- A locally compatible family of graph classes in degree four has a global
representative when the supported de Rham groups vanish locally below four. -/
theorem glue_four
    (loc : ∀ (j : ℕ), j ≤ 3 → ∀ (W : X.Opens) (a : E.obj (M C W) ⟶ (K p r)⟦(j:ℤ)⟧),
      ∀ x ∈ W, ∃ (V : X.Opens) (h : V ≤ W), x ∈ V ∧ res C h a = 0)
    {ι : Type*} (U : ι → X.Opens) (a : ∀ n, E.obj (M C (U n)) ⟶ (K p r)⟦(4:ℤ)⟧)
    (cover : ∀ x : X, ∃ n, x ∈ U n)
    (agree : ∀ n m (x : X), x ∈ U n → x ∈ U m →
      ∃ (D : X.Opens) (d : D ≤ U n) (e : D ≤ U m), x ∈ D ∧ res C d (a n) = res C e (a m)) :
    ∃ s : E.obj (M C ⊤) ⟶ (K p r)⟦(4:ℤ)⟧, ∀ n, res C le_top s = a n :=
  CycleQ2NoetherianSupport.global C (K p r) 4 (vanish p r C 3 loc) U a cover agree

end CycleQ2SupportPurityDescent

/-! A supported class on an open extends across the omitted part of its
support when the two adjacent supported groups there vanish. The source
sequence below consists of the actual free-open quotients; in particular
its restriction map is the one already used for the normalized graph
class. -/

namespace CycleQ2SupportFiltration

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf freeOpen freeOpenMap)
open CycleQ2MayerVietorisRestriction (freeOpenSheaf)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2SupportMV (M π inc natural)
open CycleQ2FreeOpenStalk (St)

variable {X : TopCat.{0}} (C : Opens X) {V W : Opens X} (h : V ≤ W)

/-- The quotient supported on the part of the closed locus omitted by V. -/
def toBoundary : M C W ⟶ M (C ⊔ V) W :=
  (supportMap (show W ⊓ C ≤ W from inf_le_left)
    (show W ⊓ (C ⊔ V) ≤ W from inf_le_left)
    (inf_le_inf_left W le_sup_left) le_rfl).τ₃

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[reassoc] theorem projection_toBoundary :
    π C W ≫ toBoundary C (V := V) (W := W) = π (C ⊔ V) W := by
  change π C W ≫ (supportMap _ _ _ _).τ₃ = _
  rw [← (supportMap _ _ _ _).comm₂₃]
  have hi : freeOpenMap (le_rfl : W ≤ W) = 𝟙 _ := freeOpenSheaf.map_id W
  change freeOpenMap (le_rfl : W ≤ W) ≫ _ = _
  rw [hi, Category.id_comp]

theorem inclusion_toBoundary : inc C h ≫ toBoundary C (V := V) (W := W) = 0 := by
  apply (cancel_epi (π C V)).mp
  rw [CycleQ2SupportMV.natural_assoc, projection_toBoundary, comp_zero]
  let a : V ≤ W ⊓ (C ⊔ V) := le_inf h le_sup_right
  have ha : freeOpenMap a ≫ freeOpenMap (show W ⊓ (C ⊔ V) ≤ W from inf_le_left) =
      freeOpenMap h := (freeOpenSheaf.map_comp (homOfLE a) (homOfLE inf_le_left)).symm
  rw [← ha, Category.assoc]
  exact (congrArg (fun f => freeOpenMap a ≫ f) (cokernel.condition _)).trans comp_zero

/-- Restriction of a support and its residual boundary form the actual
short complex of free-open quotients. -/
def sequence : ShortComplex (AbSheaf X) :=
  ShortComplex.mk (inc C h) (toBoundary C (V := V) (W := W)) (inclusion_toBoundary C h)

local instance stalk_additive (x : X) : (St x).Additive := by
  dsimp [St]
  infer_instance

local instance stalk_limits (x : X) : PreservesFiniteLimits (St x) := by
  dsimp [St]
  infer_instance

local instance stalk_colimits (x : X) : PreservesFiniteColimits (St x) := by
  dsimp [St]
  infer_instance

private theorem freeOpen_inside (x : X) (hx : x ∈ V) :
    IsIso ((St x).map (freeOpenMap h)) := by
  let F := St x
  letI : IsIso (F.map (freeOpenMap (show W ≤ ⊤ from le_top))) :=
    CycleQ2FreeOpenAtPoint.inside_iso x (h hx)
  have e : F.map (freeOpenMap h) ≫ F.map (freeOpenMap (show W ≤ ⊤ from le_top)) =
      F.map (freeOpenMap (show V ≤ ⊤ from le_top)) := by
    rw [← F.map_comp]
    exact congrArg F.map (freeOpenSheaf.map_comp (homOfLE h) (homOfLE le_top)).symm
  haveI : IsIso (F.map (freeOpenMap h) ≫ F.map (freeOpenMap (show W ≤ ⊤ from le_top))) := by
    rw [e]
    exact CycleQ2FreeOpenAtPoint.inside_iso x hx
  exact IsIso.of_isIso_comp_right _ (F.map (freeOpenMap (show W ≤ ⊤ from le_top)))

private theorem inclusion_stalk_iso (x : X) (hx : x ∉ C) (hv : x ∈ V) :
    IsIso ((St x).map (inc C h)) := by
  let F := St x
  letI := CycleQ2SupportMV.outside_iso C V x hx
  letI := CycleQ2SupportMV.outside_iso C W x hx
  letI := freeOpen_inside h x hv
  have he : F.map (inc C h) = inv (F.map (π C V)) ≫
      F.map (freeOpenMap h) ≫ F.map (π C W) := by
    apply (cancel_epi (F.map (π C V))).mp
    rw [IsIso.hom_inv_id_assoc, ← F.map_comp, natural, F.map_comp]
  rw [he]
  infer_instance

private theorem boundary_stalk_iso (x : X) (hx : x ∉ C) (hv : x ∉ V) :
    IsIso ((St x).map (toBoundary C (V := V) (W := W))) := by
  let F := St x
  letI := CycleQ2SupportMV.outside_iso C W x hx
  letI := CycleQ2SupportMV.outside_iso (C ⊔ V) W x (by
    intro hxv
    exact hxv.elim hx hv)
  have he : F.map (toBoundary C (V := V) (W := W)) =
      inv (F.map (π C W)) ≫ F.map (π (C ⊔ V) W) := by
    apply (cancel_epi (F.map (π C W))).mp
    rw [IsIso.hom_inv_id_assoc, ← F.map_comp, projection_toBoundary]
  rw [he]
  infer_instance

/-- The support filtration is exact on every stalk, including points
outside both the support and the designated ambient open. -/
theorem stalk_shortExact (x : X) : ((sequence C h).map (St x)).ShortExact := by
  let S := (sequence C h).map (St x)
  by_cases hc : x ∈ C
  · have hV := CycleQ2SupportMV.inside_zero C V x hc
    have hW := CycleQ2SupportMV.inside_zero C W x hc
    have hB := CycleQ2SupportMV.inside_zero (C ⊔ V) W x (Or.inl hc)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ S hW)
      ⟨fun _ _ _ => hV.eq_of_tgt _ _⟩ ⟨fun _ _ _ => hB.eq_of_src _ _⟩
  · by_cases hv : x ∈ V
    · letI : IsIso S.f := inclusion_stalk_iso C h x hc hv
      have hB := CycleQ2SupportMV.inside_zero (C ⊔ V) W x (Or.inr hv)
      exact ShortComplex.ShortExact.mk'
        ((S.exact_iff_epi (hB.eq_of_tgt _ 0)).mpr inferInstance)
        inferInstance ⟨fun _ _ _ => hB.eq_of_src _ _⟩
    · letI : IsIso S.g := boundary_stalk_iso C x hc hv
      have hV : IsZero ((St x).obj (M C V)) :=
        CycleQ2RelativeOpenSupport.stalk_zero _ x (Or.inr hv)
      exact ShortComplex.ShortExact.mk'
        ((S.exact_iff_mono (hV.eq_of_src _ 0)).mpr inferInstance)
        ⟨fun _ _ _ => hV.eq_of_tgt _ _⟩ inferInstance

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem shortExact : (sequence C h).ShortExact where
  exact := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
    fun x => (stalk_shortExact C h x).exact
  mono_f := (TopCat.Presheaf.mono_iff_stalk_mono _).mpr
    fun x => (stalk_shortExact C h x).mono_f
  epi_g := by
    have hE : Epi (π C W ≫ toBoundary C (V := V) (W := W)) := by
      rw [projection_toBoundary]
      infer_instance
    exact @epi_of_epi _ _ _ _ _ (π C W) (toBoundary C (V := V) (W := W)) hE

section Derived

open CategoryTheory.Pretriangulated
variable [HasDerivedCategory.{1} (AbSheaf X)]
private abbrev E := DerivedCategory.singleFunctor (AbSheaf X) 0

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Vanishing in the next boundary degree supplies an actual extension
of the specified supported class, with the original restriction map. -/
theorem extend (K : DerivedCategory (AbSheaf X)) (q : ℤ)
    (hnext : ∀ b : E.obj (M (C ⊔ V) W) ⟶ K⟦q+1⟧, b = 0)
    (a : E.obj (M C V) ⟶ K⟦q⟧) :
    ∃ b : E.obj (M C W) ⟶ K⟦q⟧, E.map (inc C h) ≫ b = a := by
  let F := shiftFunctor (DerivedCategory (AbSheaf X)) (1 : ℤ)
  let Δ := (shortExact C h).singleTriangle
  let e := (shiftFunctorAdd (DerivedCategory (AbSheaf X)) q 1).inv.app K
  have hz : Δ.mor₃ ≫ F.map a = 0 := by
    apply (cancel_mono e).mp
    simpa only [Category.assoc, zero_comp] using hnext (Δ.mor₃ ≫ F.map a ≫ e)
  have hΔ := rot_of_distTriang _
    (rot_of_distTriang _ (shortExact C h).singleTriangle_distinguished)
  obtain ⟨c, hc⟩ := Δ.rotate.rotate.yoneda_exact₂ hΔ (F.map a) hz
  simp only [Δ, Triangle.rotate_mor₂, Triangle.rotate_mor₃,
    ShortComplex.ShortExact.singleTriangle_mor₁] at hc
  refine ⟨F.preimage (-c), (F.map_injective ?_).symm⟩
  calc
    F.map a = (-F.map (E.map (inc C h))) ≫ c := hc
    _ = -(F.map (E.map (inc C h)) ≫ c) := Preadditive.neg_comp _ _
    _ = F.map (E.map (inc C h)) ≫ (-c) := (Preadditive.comp_neg _ _).symm
    _ = F.map (E.map (inc C h)) ≫ F.map (F.preimage (-c)) :=
      congrArg (fun d => F.map (E.map (inc C h)) ≫ d) (F.map_preimage (-c)).symm
    _ = F.map (E.map (inc C h) ≫ F.preimage (-c)) := (F.map_comp _ _).symm

/-- The preceding boundary group measures uniqueness of extension. -/
theorem restriction_injective (K : DerivedCategory (AbSheaf X)) (q : ℤ)
    (hzero : ∀ b : E.obj (M (C ⊔ V) W) ⟶ K⟦q⟧, b = 0) :
    Function.Injective (fun b : E.obj (M C W) ⟶ K⟦q⟧ => E.map (inc C h) ≫ b) := by
  intro a b hab
  have hz : E.map (inc C h) ≫ (a-b) = 0 := by
    rw [Preadditive.comp_sub]
    exact sub_eq_zero.mpr hab
  obtain ⟨c, hc⟩ := (shortExact C h).singleTriangle.yoneda_exact₂
    (shortExact C h).singleTriangle_distinguished (a-b) hz
  exact sub_eq_zero.mp (hc.trans (by rw [hzero c]; exact comp_zero))

/-- Two adjacent boundary vanishings give a unique extension of each
actual supported class. For the marked surface these degrees are four
and five; no boundary-vanishing hypothesis is silently supplied here. -/
theorem existsUnique_extension (K : DerivedCategory (AbSheaf X)) (q : ℤ)
    (hzero : ∀ b : E.obj (M (C ⊔ V) W) ⟶ K⟦q⟧, b = 0)
    (hnext : ∀ b : E.obj (M (C ⊔ V) W) ⟶ K⟦q+1⟧, b = 0)
    (a : E.obj (M C V) ⟶ K⟦q⟧) :
    ∃! b : E.obj (M C W) ⟶ K⟦q⟧, E.map (inc C h) ≫ b = a := by
  obtain ⟨b, hb⟩ := extend C h K q hnext a
  exact ⟨b, hb, fun c hc => restriction_injective C h K q hzero (hc.trans hb.symm)⟩

end Derived
end CycleQ2SupportFiltration

#print axioms CycleQ2SupportFiltration.shortExact
#print axioms CycleQ2SupportFiltration.existsUnique_extension

/-! The same descent on a specified open keeps the ambient source sheaves
and the ambient de Rham complex. In particular it does not replace a
closure boundary by the inverse image of its projected boundary. -/

namespace CycleQ2LocalDescent

open TopologicalSpace

universe u v w
variable {X : Type u} [TopologicalSpace X] [NoetherianSpace X]
  {F : Opens X → Type v}
  (r : ∀ {V W : Opens X}, V ≤ W → F W → F V)
  (comp : ∀ {D V W : Opens X} (h : D ≤ V) (j : V ≤ W) (a : F W),
    r h (r j a) = r (h.trans j) a)
  (ident : ∀ {W : Opens X} (a : F W), r le_rfl a = a)
  (O : Opens X)
  (sep : ∀ U V : Opens X, U ≤ O → V ≤ O → ∀ a b : F (U ⊔ V),
    r (le_sup_left : U ≤ U ⊔ V) a = r le_sup_left b →
    r (le_sup_right : V ≤ U ⊔ V) a = r le_sup_right b → a = b)

include comp ident sep in
theorem eq_of_local_on [Subsingleton (F ⊥)]
    {W : Opens X} (hW : W ≤ O) {a b : F W}
    (h : ∀ x ∈ W, ∃ (V : Opens X) (v : V ≤ W), x ∈ V ∧ r v a = r v b) :
    a = b := by
  let P (V : Opens X) := ∃ v : V ≤ W, r v a = r v b
  obtain ⟨V,hV⟩ := exists_maximal_of_wellFoundedGT P
    ⟨⊥,bot_le,Subsingleton.elim _ _⟩
  obtain ⟨v,hv⟩ := hV.prop
  have hw : W ≤ V := by
    intro x hx
    obtain ⟨D,d,hdx,hd⟩ := h x hx
    have hD : P (V ⊔ D) := by
      refine ⟨sup_le v d,sep V D (v.trans hW) (d.trans hW) _ _ ?_ ?_⟩
      · simpa only [comp] using hv
      · simpa only [comp] using hd
    exact (le_sup_right.trans (hV.le_of_ge hD le_sup_left)) hdx
  obtain rfl := le_antisymm v hw
  simpa only [ident] using hv

include comp ident sep in
theorem exists_on [Subsingleton (F ⊥)] [Nonempty (F ⊥)]
    (glue : ∀ U V : Opens X, U ≤ O → V ≤ O → ∀ (a : F U) (b : F V),
      r (inf_le_left : U ⊓ V ≤ U) a = r inf_le_right b →
      ∃ c : F (U ⊔ V), r le_sup_left c = a ∧ r le_sup_right c = b)
    {ι : Type w} (U : ι → Opens X) (hU : ∀ n, U n ≤ O) (a : ∀ n, F (U n))
    (cover : ∀ x ∈ O, ∃ n, x ∈ U n)
    (agree : ∀ n m (x : X), x ∈ U n → x ∈ U m →
      ∃ (D : Opens X) (d : D ≤ U n) (e : D ≤ U m),
        x ∈ D ∧ r d (a n) = r e (a m)) :
    ∃ s : F O, ∀ n, r (hU n) s = a n := by
  classical
  have compatible (n m) (Z : Opens X) (z : Z ≤ U n) (w : Z ≤ U m) :
      r z (a n) = r w (a m) := by
    apply eq_of_local_on r comp ident O sep (z.trans (hU n))
    intro x hx
    obtain ⟨D,d,e,xd,he⟩ := agree n m x (z hx) (w hx)
    refine ⟨Z ⊓ D,inf_le_left,⟨hx,xd⟩,?_⟩
    simpa only [comp] using congrArg (r (inf_le_right : Z ⊓ D ≤ D)) he
  let P (V : Opens X) := V ≤ O ∧ ∃ b : F V,
    ∀ n (Z : Opens X) (z : Z ≤ V) (w : Z ≤ U n), r z b = r w (a n)
  have start : P ⊥ := by
    refine ⟨bot_le,Classical.choice inferInstance,fun n Z z w => ?_⟩
    obtain rfl := bot_unique z
    exact Subsingleton.elim _ _
  obtain ⟨V,hV⟩ := exists_maximal_of_wellFoundedGT P ⟨⊥,start⟩
  obtain ⟨v,b,hb⟩ := hV.prop
  have extend (n) : P (V ⊔ U n) := by
    obtain ⟨c,cv,cu⟩ := glue V (U n) v (hU n) b (a n) (hb n _ inf_le_left inf_le_right)
    refine ⟨sup_le v (hU n),c,fun m Z z w => ?_⟩
    have hZ : Z = (Z ⊓ V) ⊔ (Z ⊓ U n) := by
      rw [← inf_sup_left,inf_eq_left.mpr z]
    have first : r (inf_le_left : Z ⊓ V ≤ Z) (r z c) =
        r inf_le_left (r w (a m)) := by
      calc
        _ = r (inf_le_right : Z ⊓ V ≤ V) (r le_sup_left c) := by rw [comp,comp]
        _ = r (inf_le_right : Z ⊓ V ≤ V) b := congrArg _ cv
        _ = _ := (hb m _ inf_le_right (inf_le_left.trans w)).trans (comp _ _ _).symm
    have second : r (inf_le_left : Z ⊓ U n ≤ Z) (r z c) =
        r inf_le_left (r w (a m)) := by
      calc
        _ = r (inf_le_right : Z ⊓ U n ≤ U n) (r le_sup_right c) := by rw [comp,comp]
        _ = r (inf_le_right : Z ⊓ U n ≤ U n) (a n) := congrArg _ cu
        _ = _ := (compatible n m _ inf_le_right (inf_le_left.trans w)).trans (comp _ _ _).symm
    have localSep {A B Z' : Opens X} (aO : A ≤ O) (bO : B ≤ O)
        (aZ : A ≤ Z') (bZ : B ≤ Z') (hZ' : Z' = A ⊔ B)
        (s t : F Z') (hs : r aZ s = r aZ t) (ht : r bZ s = r bZ t) : s = t := by
      subst Z'
      exact sep A B aO bO s t hs ht
    exact localSep (inf_le_right.trans v) (inf_le_right.trans (hU n))
      inf_le_left inf_le_left hZ _ _ first second
  have eq : V = O := le_antisymm v (by
    intro x hx
    obtain ⟨n,hn⟩ := cover x hx
    exact (le_sup_right.trans (hV.le_of_ge (extend n) le_sup_left)) hn)
  subst V
  exact ⟨b,fun n => (hb n _ (hU n) le_rfl).trans (ident _)⟩

end CycleQ2LocalDescent

namespace CycleQ2NoetherianSupport

open CategoryTheory TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2SupportMV (M)

variable {X : TopCat.{0}} [HasDerivedCategory.{1} (AbSheaf X)]
  [NoetherianSpace X] (C : Opens X) (K : DerivedCategory (AbSheaf X)) (q : ℤ)
  (O : Opens X)

theorem eq_of_local_on
    (hvan : ∀ V : Opens X, V ≤ O → ∀ g : E.obj (M C V) ⟶ K⟦q-1⟧, g = 0)
    {W : Opens X} (hW : W ≤ O) {a b : E.obj (M C W) ⟶ K⟦q⟧}
    (h : ∀ x ∈ W, ∃ (V : Opens X) (v : V ≤ W),
      x ∈ V ∧ res C v a = res C v b) : a = b :=
  CycleQ2LocalDescent.eq_of_local_on (fun j z => res C j z)
    (fun i j z => res_comp C i j z) (fun z => res_self C _ z) O
    (fun U V hU _ => CycleQ2SupportSeparated.eq_of_previous_degree C U V K q
      (hvan _ (inf_le_left.trans hU))) hW h

theorem global_on
    (hvan : ∀ V : Opens X, V ≤ O → ∀ g : E.obj (M C V) ⟶ K⟦q-1⟧, g = 0)
    {ι : Type*} (U : ι → Opens X) (hU : ∀ n, U n ≤ O)
    (a : ∀ n, E.obj (M C (U n)) ⟶ K⟦q⟧)
    (cover : ∀ x ∈ O, ∃ n, x ∈ U n)
    (agree : ∀ n m (x : X), x ∈ U n → x ∈ U m →
      ∃ (D : Opens X) (d : D ≤ U n) (e : D ≤ U m),
        x ∈ D ∧ res C d (a n) = res C e (a m)) :
    ∃ s : E.obj (M C O) ⟶ K⟦q⟧, ∀ n, res C (hU n) s = a n := by
  letI : Nonempty (E.obj (M C ⊥) ⟶ K⟦q⟧) := ⟨0⟩
  exact CycleQ2LocalDescent.exists_on (fun j z => res C j z)
    (fun i j z => res_comp C i j z) (fun z => res_self C _ z) O
    (fun V W hV _ => CycleQ2SupportSeparated.eq_of_previous_degree C V W K q
      (hvan _ (inf_le_left.trans hV)))
    (fun V W _ _ => CycleQ2SupportMV.glue C V W) U hU a cover agree

end CycleQ2NoetherianSupport

namespace CycleQ2SupportPurityDescent

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2SupportMV (M)
open CycleQ2NoetherianSupport (res)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) (r : ℕ) [SmoothOfRelativeDimension r p]
  [HasDerivedCategory.{1} (AbSheaf (show TopCat from X))] [NoetherianSpace X]
  (C O : X.Opens)

theorem vanish_on (n : ℕ)
    (loc : ∀ (j : ℕ), j ≤ n → ∀ (W : X.Opens), W ≤ O →
      ∀ a : E.obj (M C W) ⟶ (K p r)⟦(j:ℤ)⟧,
      ∀ x ∈ W, ∃ (V : X.Opens) (h : V ≤ W), x ∈ V ∧ res C h a = 0)
    (W : X.Opens) (hW : W ≤ O) (a : E.obj (M C W) ⟶ (K p r)⟦(n:ℤ)⟧) : a = 0 := by
  induction n generalizing W with
  | zero =>
    refine CycleQ2NoetherianSupport.eq_of_local_on C (K p r) 0 O ?_ hW (b := 0) ?_
    · intro D _ f
      exact CycleQ2DeRhamNegative.eq_zero p r (M C D) (0-1) (by decide) f
    · intro x hx
      obtain ⟨V,h,hxV,he⟩ := loc 0 le_rfl W hW a x hx
      exact ⟨V,h,hxV,by simpa only [res,CategoryTheory.Limits.comp_zero] using he⟩
  | succ n ih =>
    refine CycleQ2NoetherianSupport.eq_of_local_on C (K p r) ((n+1:ℕ):ℤ) O ?_ hW (b := 0) ?_
    · intro D hD
      have he : ((n+1:ℕ):ℤ) - 1 = (n:ℤ) := by omega
      rw [he]
      exact ih (fun j hj => loc j (Nat.le_succ_of_le hj)) D hD
    · intro x hx
      obtain ⟨V,h,hxV,he⟩ := loc (n+1) le_rfl W hW a x hx
      exact ⟨V,h,hxV,by simpa only [res,CategoryTheory.Limits.comp_zero] using he⟩

theorem glue_four_on
    (loc : ∀ (j : ℕ), j ≤ 3 → ∀ (W : X.Opens), W ≤ O →
      ∀ a : E.obj (M C W) ⟶ (K p r)⟦(j:ℤ)⟧,
      ∀ x ∈ W, ∃ (V : X.Opens) (h : V ≤ W), x ∈ V ∧ res C h a = 0)
    {ι : Type*} (U : ι → X.Opens) (hU : ∀ n, U n ≤ O)
    (a : ∀ n, E.obj (M C (U n)) ⟶ (K p r)⟦(4:ℤ)⟧)
    (cover : ∀ x ∈ O, ∃ n, x ∈ U n)
    (agree : ∀ n m (x : X), x ∈ U n → x ∈ U m →
      ∃ (D : X.Opens) (d : D ≤ U n) (e : D ≤ U m),
        x ∈ D ∧ res C d (a n) = res C e (a m)) :
    ∃ s : E.obj (M C O) ⟶ (K p r)⟦(4:ℤ)⟧,
      ∀ n, res C (hU n) s = a n :=
  CycleQ2NoetherianSupport.global_on C (K p r) 4 O (vanish_on p r C O 3 loc)
    U hU a cover agree

end CycleQ2SupportPurityDescent

#print axioms CycleQ2SupportPurityDescent.glue_four_on

namespace CycleQ2SupportFiltration

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2SupportMV (M)

variable {X : TopCat.{0}} [HasDerivedCategory.{1} (AbSheaf X)]
  (C : Opens X) {V W : Opens X} (h : V ≤ W)

include h in
/-- The residual support has no degree-q class if the original support
has no degree-q class and its open part has no degree-(q−1) class.
This also handles isolated points contained in a three-normal-coordinate
locus without introducing a fourth coefficient Ext row. -/
theorem residual_vanishing (K : DerivedCategory (AbSheaf X)) (q : ℤ)
    (hwhole : ∀ a : E.obj (M C W) ⟶ K⟦q⟧, a = 0)
    (hopen : ∀ a : E.obj (M C V) ⟶ K⟦q-1⟧, a = 0) :
    Subsingleton (E.obj (M (C ⊔ V) W) ⟶ K⟦q⟧) := by
  apply subsingleton_of_forall_eq 0
  intro a
  obtain ⟨b,hb⟩ := (shortExact C h).singleTriangle.yoneda_exact₃
    (shortExact C h).singleTriangle_distinguished a
    (hwhole (E.map (toBoundary C (V := V) (W := W)) ≫ a))
  let F := shiftFunctor (DerivedCategory (AbSheaf X)) (1 : ℤ)
  let e := (shiftFunctorAdd' (DerivedCategory (AbSheaf X)) (q-1) 1 q (by omega)).app K
  let b' : E.obj (M C V) ⟶ K⟦q-1⟧ := F.preimage (b ≫ e.hom)
  have he : F.map b' = b ≫ e.hom := F.map_preimage _
  have hb₀ : b = 0 := by
    apply (cancel_mono e.hom).mp
    rw [← he, hopen b', F.map_zero, zero_comp]
    rfl
  exact hb.trans (by rw [hb₀]; exact comp_zero)

include h in
/-- When the residual closed set is contained in the original one,
the source is exactly its original free-open support quotient. -/
theorem residual_vanishing_of_le (hCV : C ≤ V)
    (K : DerivedCategory (AbSheaf X)) (q : ℤ)
    (hwhole : ∀ a : E.obj (M C W) ⟶ K⟦q⟧, a = 0)
    (hopen : ∀ a : E.obj (M C V) ⟶ K⟦q-1⟧, a = 0) :
    Subsingleton (E.obj (M V W) ⟶ K⟦q⟧) := by
  simpa only [sup_eq_right.mpr hCV] using residual_vanishing C h K q hwhole hopen

end CycleQ2SupportFiltration

#print axioms CycleQ2SupportFiltration.residual_vanishing
