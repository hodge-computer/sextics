import Proposal.PencilMarkedOrbitDivisorSequence
import Proposal.PencilMarkedOrbitDivisorLine
import Proposal.PencilMarkedOrbitCurveKernel
import Proposal.GeometricIntrinsicNormal
import Proposal.PencilMarkedOrbitLine
import Proposal.GeometricNormalSheafComparison

/-!
# The positive normal summand of the marked orbit divisor

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The three projections of the marked pole residue commute with restriction.
They split the global quotient into individual twisted normal sheaves. -/
noncomputable section
namespace CycleQ2PencilMarkedOrbitDivisorSummands
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  CycleQ2SeedProjectiveImageCocycle CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitDivisorSequence CycleQ2PencilMarkedOrbitPoleRestriction
  CycleQ2PencilMarkedOrbitOverlapNormal CycleQ2PencilMarkedOrbitNormal

variable {A B C : Chart}
abbrev N (A : Chart) (j : Fin 3) := part A j →ₗ[scalar A] scalar A ⧸ part A j
abbrev Jmap (h : B.V ≤ A.V) (j : Fin 3) := component_res A.i B.i A.V A.within h B.within j
abbrev movePart (h : B.V ≤ A.V) (j : Fin 3) := sendIdeal (resMap A.V h) _ _ (Jmap h j)
abbrev quotientRes (h : B.V ≤ A.V) (j : Fin 3) := Ideal.quotientMap (part B j) (resMap A.V h)
  (Ideal.map_le_iff_le_comap.mp (Jmap h j).le)

theorem normalRes_image (d : ℕ) (h : B.V ≤ A.V) (n : normals A) (j : Fin 3) (x : part A j) :
    normalRes d h n j (movePart h j x) = coefficient d h • quotientRes h j (n j x) := by
  obtain ⟨v,rfl⟩ := red_surjective A n
  rw [red_natural]
  let ρ := residue B.i (chartSectionMap B.i B.V B.within) j
  let w := restrictPole A.i B.i A.V A.within h B.within v
  have ev := restrict_residue A.i B.i A.V A.within h B.within v w
    (restrictPole_image A.i B.i A.V A.within h B.within v) j x
  exact (LinearMap.congr_fun (ρ.map_smul (coefficient d h) w) (movePart h j x)).trans
    (congrArg (fun y : scalar B ⧸ part B j => coefficient d h • y) ev)

theorem component_only (d : ℕ) (h : B.V ≤ A.V) (j : Fin 3) {n m : normals A} (e : n j = m j) :
    normalRes d h n j = normalRes d h m j := by
  apply ext_on_image (resMap A.V h) (part A j) _ (Jmap h j)
  intro x
  exact (normalRes_image d h n j x).trans ((congrArg (fun (f : N A j) =>
    coefficient d h • quotientRes h j (f x)) e).trans (normalRes_image d h m j x).symm)

def single (A : Chart) (j : Fin 3) : N A j →+ normals A := AddMonoidHom.single (fun k => N A k) j

theorem single_same (A : Chart) (j : Fin 3) (x : N A j) : single A j x j = x :=
  Pi.single_eq_same (M := fun k => N A k) j x
theorem single_other (A : Chart) {i j : Fin 3} (h : i ≠ j) (x : N A i) : single A i x j = 0 :=
  Pi.single_eq_of_ne' (M := fun k => N A k) h x

def partRes (d : ℕ) (h : B.V ≤ A.V) (j : Fin 3) : N A j →+ N B j :=
  (Pi.evalAddMonoidHom _ j).comp ((normalRes d h).comp (single A j))

theorem project_natural (d : ℕ) (h : B.V ≤ A.V) (j : Fin 3) (n : normals A) :
    partRes d h j (n j) = normalRes d h n j := by
  exact component_only d h j (single_same A j (n j))

theorem single_natural (d : ℕ) (h : B.V ≤ A.V) (j : Fin 3) (s : N A j) :
    normalRes d h (single A j s) = single B j (partRes d h j s) := by
  funext k
  by_cases e : j = k
  · subst k
    exact (single_same B j _).symm
  · have hz : (single A j s) k = (0 : normals A) k := single_other A e s
    exact (component_only d h k hz).trans ((congrFun (map_zero (normalRes d h)) k).trans (single_other B e _).symm)

def component (d : ℕ) (j : Fin 3) : ChartGroups where
  group A := AddCommGrpCat.of (N A j)
  restrict h := partRes d h j
  self A x := by
    change normalRes d (A := A) (B := A) le_rfl (single A j x) j = x
    rw [normalRes_self]
    exact single_same A j x
  comp {A B C} h k x := by
    change normalRes d k (single B j (partRes d h j x)) j = normalRes d (k.trans h) (single A j x) j
    exact (congrArg (fun n : normals B => normalRes d k n j) (single_natural d h j x).symm).trans
      (congrFun (normalRes_comp d h k (single A j x)) j)

def project (d : ℕ) (j : Fin 3) : presheaf (normalGroups d) ⟶ presheaf (component d j) :=
  chartMap (fun A => Pi.evalAddMonoidHom (fun k => N A k) j) (fun h s => project_natural d h j s)

def inject (d : ℕ) (j : Fin 3) : presheaf (component d j) ⟶ presheaf (normalGroups d) :=
  chartMap (fun A => single A j) (fun h s => single_natural d h j s)

abbrev term (d : ℕ) (j : Fin 3) := sheafify.obj (presheaf (component d j))
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

theorem inj_project (d : ℕ) (i j : Fin 3) :
    inject d i ≫ project d j = if h : i = j then eqToHom (congrArg (fun k => presheaf (component d k)) h) else 0 := by
  split
  · subst j
    ext V s
    funext b
    change (single _ i (s b)) i = s b
    exact single_same _ _ _
  · rename_i h
    ext V s
    funext b
    change (single _ i (s b)) j = 0
    exact single_other _ h _

def quotientIso (d : ℕ) : (sequence d).X₃ ≅ biproduct (term d) where
  hom := biproduct.lift (fun i => sheafify.map (project d i))
  inv := biproduct.desc (fun i => sheafify.map (inject d i))
  hom_inv_id := by
    rw [biproduct.lift_desc]
    have eq : ∑ i, project d i ≫ inject d i = 𝟙 (presheaf (normalGroups d)) := by
      rw [Fin.sum_univ_three]
      ext V x
      funext b j
      let A := chooseChart V.unop b.down
      change single A 0 (x b 0) j + single A 1 (x b 1) j + single A 2 (x b 2) j = x b j
      have hp := Finset.univ_sum_single (x b : normals A)
      rw [Fin.sum_univ_three] at hp
      exact congrFun hp j
    have he := congrArg sheafify.map eq
    rw [Functor.map_sum] at he
    exact (Finset.sum_congr rfl (fun i _ => (sheafify.map_comp (project d i) (inject d i)).symm)).trans
      (he.trans (sheafify.map_id _))
  inv_hom_id := by
    apply biproduct.hom_ext
    intro j
    apply biproduct.hom_ext'
    intro i
    simp only [Category.assoc,biproduct.lift_π, biproduct.ι_desc_assoc, Category.id_comp, ←Functor.map_comp,inj_project]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]

end CycleQ2PencilMarkedOrbitDivisorSummands

end

/-! Morphisms from the orbit sequence's coordinate models can be constructed
and checked on the affine opens contained in a projective coordinate chart. -/
noncomputable section
namespace CycleQ2PencilMarkedOrbitAffineModels
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2SeedProjectiveImageCocycle CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitDivisorSequence CycleQ2PencilMarkedOrbitDivisorLine
  CycleQ2GeometricSheafLocalIso

abbrev BasisIndex := {U : Surface.affineOpens // SmallOpen U.val}
abbrev basisOpen (b : BasisIndex) := b.val.val

theorem basis : Opens.IsBasis (Set.range basisOpen) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro V x hx
  obtain ⟨i,hi⟩ := covers x
  obtain ⟨W,hW,hxW,hWV⟩ := Opens.isBasis_iff_nbhd.mp Surface.isBasis_affineOpens
    (U := V ⊓ Patch i) (x := x) ⟨hx,hi⟩
  exact ⟨W,⟨⟨⟨W,hW⟩,i,hWV.trans inf_le_right⟩,rfl⟩,hxW,hWV.trans inf_le_left⟩

variable (G : ChartGroups) (F : AddSheaf Surface)
structure AffineModel where
  coord : ∀ (A : Chart), IsAffineOpen A.V → F.obj.obj (op A.V) ≃+ G.group A
  natural : ∀ {A B : Chart} (a : IsAffineOpen A.V) (b : IsAffineOpen B.V)
    (h : B.V ≤ A.V) (s : F.obj.obj (op A.V)),
    coord B b (res F h s) = G.restrict h (coord A a s)

variable {G F} (M : AffineModel G F)

def localIso (b : BasisIndex) : localFamily G (basisOpen b) ≃+ F.obj.obj (op (basisOpen b)) where
  toFun s := (M.coord (chooseChart _ b.2) b.1.2).symm (s ⟨b.2⟩)
  invFun t p := M.coord (chooseChart _ p.down) b.1.2 t
  left_inv s := funext fun _ => (M.coord _ _).apply_symm_apply _
  right_inv _ := (M.coord _ _).symm_apply_apply _
  map_add' _ _ := map_add _ _ _

def basisComparison : (inducedFunctor basisOpen).op ⋙ presheaf G ⟶ (inducedFunctor basisOpen).op ⋙ F.obj where
  app V := AddCommGrpCat.ofHom (localIso M V.unop).toAddMonoidHom
  naturality {V W} f := by
    classical
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    let A := chooseChart (basisOpen V.unop) V.unop.2
    let B := chooseChart (basisOpen W.unop) W.unop.2
    have h : B.V ≤ A.V := ((inducedFunctor basisOpen).map f.unop).le
    change (M.coord B W.unop.1.2).symm (familyRes G h s ⟨W.unop.2⟩) = res F h ((localIso M V.unop) s)
    apply (M.coord B W.unop.1.2).injective
    exact ((M.coord B _).apply_symm_apply _).trans ((show familyRes G h s ⟨W.unop.2⟩ =
      G.restrict (A := A) (B := B) h (s ⟨V.unop.2⟩) from dite_eq_left V.unop.2).trans
        ((congrArg (G.restrict (A := A) (B := B) h) ((M.coord A _).apply_symm_apply _).symm).trans
          (M.natural (A := A) (B := B) V.unop.1.2 W.unop.1.2 h _).symm))

def comparison : presheaf G ⟶ F.obj :=
  TopCat.Sheaf.restrictHomEquivHom (presheaf G) F basis (basisComparison M)

theorem comparison_basis (b : BasisIndex) (s : localFamily G (basisOpen b)) :
    (comparison M).app (op (basisOpen b)) s = localIso M b s :=
  ConcreteCategory.congr_hom (TopCat.Sheaf.extend_hom_app (presheaf G) F basis (basisComparison M) b) s

theorem comparison_local : (Opens.grothendieckTopology Surface).W (comparison M) := by
  apply ((Opens.grothendieckTopology Surface).W_iff_isLocallyBijective _).mpr
  constructor
  · constructor
    intro V s t e x hx
    obtain ⟨W,⟨b,rfl⟩,hw,h⟩ := Opens.isBasis_iff_nbhd.mp basis hx
    let f := (homOfLE h).op
    refine ⟨_,homOfLE h,?_,hw⟩
    apply (localIso M b).injective
    exact (comparison_basis M b _).symm.trans
      ((ConcreteCategory.congr_hom ((comparison M).naturality f) s).trans
        ((congrArg (F.obj.map f) e).trans
          ((ConcreteCategory.congr_hom ((comparison M).naturality f) t).symm.trans (comparison_basis M b _))))
  · apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro V s x hx
    obtain ⟨W,⟨b,rfl⟩,hw,h⟩ := Opens.isBasis_iff_nbhd.mp basis hx
    exact ⟨_,h,⟨(localIso M b).symm (res F h s),(comparison_basis M b _).trans ((localIso M b).apply_symm_apply _)⟩,hw⟩

def modelIso : sheafify.obj (presheaf G) ≅ F :=
  letI : IsIso (sheafify.map (comparison M)) := ((Opens.grothendieckTopology Surface).W_iff _).mp (comparison_local M)
  asIso (sheafify.map (comparison M)) ≪≫ asIso ((sheafificationAdjunction _ _).counit.app F)

end CycleQ2PencilMarkedOrbitAffineModels

end

/-! Signed hyperplane twists on the original orbit curve, in the same
three frames as the marked surface. All transition units are restrictions
of the original projective-coordinate units under the curve immersion. -/
noncomputable section
namespace CycleQ2PencilMarkedOrbitCurveTwists
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace CycleQ2SeedProjectiveImageCocycle
  CycleQ2PencilMarkedOrbitCurveKernel CycleQ2HodgeAtlasLine CycleQ2GeometricProjectiveCurve
abbrev C₀ := projectiveCurve 57 1
abbrev U (i : Fin 3) := original ⁻¹ᵁ Patch i
def pull {V : Surface.Opens} {W : C₀.Opens} (h : W ≤ original ⁻¹ᵁ V) := (original.appLE V W h).hom
abbrev pullU {V : Surface.Opens} {W : C₀.Opens} (h : W ≤ original ⁻¹ᵁ V) :=
  Units.map (pull h).toMonoidHom

theorem pull_res {D V : Surface.Opens} {W : C₀.Opens} (a : V ≤ D) (b : W ≤ original ⁻¹ᵁ V) (s : Γ(Surface,D)ˣ) :
    pullU b (Units.map (Surface.presheaf.map (homOfLE a).op).hom.toMonoidHom s) =
      pullU (b.trans (original.preimage_mono a)) s :=
  Units.ext (ConcreteCategory.congr_hom (original.map_appLE b (homOfLE a).op) s.val)

theorem res_pull {D : Surface.Opens} {W V : C₀.Opens} (a : W ≤ V) (b : V ≤ original ⁻¹ᵁ D) (s : Γ(Surface,D)ˣ) :
    Units.map (C₀.presheaf.map (homOfLE a).op).hom.toMonoidHom (pullU b s) = pullU (a.trans b) s :=
  Units.ext (ConcreteCategory.congr_hom (original.appLE_map b (homOfLE a).op) s.val)

def unit (i j : Fin 3) (W : C₀.Opens) (hi : W ≤ U i) (hj : W ≤ U j) : Γ(C₀,W)ˣ :=
  pullU (V := Patch i ⊓ Patch j) (le_inf hi hj) (transitionUnit i j _ inf_le_left inf_le_right)

theorem unit_on (i j : Fin 3) (V : Surface.Opens) (a : V ≤ Patch i) (b : V ≤ Patch j)
    (W : C₀.Opens) (h : W ≤ original ⁻¹ᵁ V) :
    unit i j W (h.trans (original.preimage_mono a)) (h.trans (original.preimage_mono b)) =
      pullU h (transitionUnit i j V a b) := by
  have eq := transitionUnit_restrict i j (Patch i ⊓ Patch j) V (le_inf a b) inf_le_left inf_le_right
  exact (pull_res (le_inf a b) h _).symm.trans (congrArg (pullU h) eq)

theorem unit_self (i : Fin 3) (W : C₀.Opens) (a : W ≤ U i) : unit i i W a a = 1 := by
  exact (unit_on i i (Patch i) le_rfl le_rfl W a).trans
    ((congrArg (pullU a) (transitionUnit_self _ _ _)).trans (map_one _))

theorem unit_comp (i j k : Fin 3) (W : C₀.Opens) (a : W ≤ U i) (b : W ≤ U j) (c : W ≤ U k) :
    unit j k W b c * unit i j W a b = unit i k W a c := by
  let V := Patch i ⊓ (Patch j ⊓ Patch k)
  have hi : V ≤ Patch i := inf_le_left
  have hj : V ≤ Patch j := inf_le_right.trans inf_le_left
  have hk : V ≤ Patch k := inf_le_right.trans inf_le_right
  have h : W ≤ original ⁻¹ᵁ V := le_inf a (le_inf b c)
  exact (congrArg₂ (· * ·) (unit_on j k V hj hk W h) (unit_on i j V hi hj W h)).trans
    (((map_mul (pullU h) _ _).symm.trans (congrArg (pullU h) (transitionUnit_cocycle i j k V hi hj hk))).trans
      (unit_on i k V hi hk W h).symm)

theorem unit_res (i j : Fin 3) {W V : C₀.Opens} (a : W ≤ V) (hi : V ≤ U i) (hj : V ≤ U j) :
    Units.map (C₀.presheaf.map (homOfLE a).op).hom.toMonoidHom (unit i j V hi hj) =
      unit i j W (a.trans hi) (a.trans hj) :=
  res_pull a (V := V) (D := Patch i ⊓ Patch j) (le_inf hi hj) _

def twist (d : ℤ) : Transition U where
  unit i j W hi hj := unit j i W hj hi ^ d
  self i W hi := by rw [unit_self,one_zpow]
  compose i j k W hi hj hk := (mul_zpow _ _ _).symm.trans (congrArg (· ^ d) (unit_comp k j i W hk hj hi))
  restrict i j V W hi hj a := (map_zpow _ _ d).trans (congrArg (· ^ d) (unit_res j i a hj hi))

abbrev lineSheaf (d : ℤ) := CycleQ2GeometricModuleLocalIso.addSheaf (line (twist d))
abbrev frameAt (d : ℤ) (i : Fin 3) (V : C₀.Opens) (h : V ≤ U i) := frame (twist d) i V h

end CycleQ2PencilMarkedOrbitCurveTwists

end

/-! On any affine subopen the marked curve's normal functional is exactly
evaluation in its intrinsic normal sheaf. The comparison is canonical on
sections and respects changes of affine chart. -/
noncomputable section
namespace CycleQ2PencilMarkedOrbitIntrinsicSections
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2GeometricIntrinsicNormal CycleQ2PencilMarkedOrbitCurveKernel CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitDivisorSummands CycleQ2SeedProjectiveImageCocycle
  CycleQ2GeometricProjectiveCurve

section BaseChange
variable {X Y X' Y' : Scheme.{0}} (j : X ⟶ Y) (i : Y' ⟶ Y) (k : X' ⟶ X)
    (j' : X' ⟶ Y') [IsOpenImmersion i] [IsOpenImmersion k] (H : IsPullback j' k i j)

private abbrev D := i ''ᵁ (⊤ : Y'.Opens)
private abbrev pullIdeal := normalOpenIdealPullback j i k j' H ⊤
private abbrev coeff := baseChangeStructureSectionIso j i k j' H ⊤
private abbrev functional (j : X ⟶ Y) (V : Y.Opens) :=
  RingHom.ker (j.app V).hom →ₗ[Γ(Y,V)] (imageStructureModule j).val.obj (op V)

private theorem coeff_app (a : Γ(Y,D i)) :
    (coeff j i k j' H).hom (j.app _ a) = j'.app ⊤ ((i.appIso ⊤).hom a) := by
  let e := i.appIso ⊤
  have h := ConcreteCategory.congr_hom (baseChangeStructureSectionIso_app j i k j' H ⊤) (e.hom a)
  change (coeff j i k j' H).hom (j.app _ (e.inv (e.hom a))) = _ at h
  simpa only [Iso.hom_inv_id_apply] using h

private theorem pullIdeal_surj : Function.Surjective (pullIdeal j i k j' H) := by
  intro a
  have mem : j'.app ⊤ ((i.appIso ⊤).hom a) = 0 :=
    (coeff_app j i k j' H a).symm.trans ((congrArg (coeff j i k j' H).hom a.property).trans (map_zero _))
  refine ⟨⟨_,mem⟩,Subtype.ext ?_⟩
  exact (normalOpenIdealPullback_coe j i k j' H ⊤ _).trans ((i.appIso ⊤).hom_inv_id_apply _)

private def pullFunctional (v : functional j (D i)) : functional j' ⊤ where
  toFun a := (coeff j i k j' H).hom (v (pullIdeal j i k j' H a))
  map_add' x y := by
    have h : pullIdeal j i k j' H (x+y) = pullIdeal j i k j' H x + pullIdeal j i k j' H y := by
      apply Subtype.ext
      simp only [pullIdeal,normalOpenIdealPullback_coe, Submodule.coe_add,map_add]
    rw [h,map_add,map_add]
  map_smul' r x := by
    let c := (i.appIso ⊤).inv r
    have h : pullIdeal j i k j' H (r • x) = c • pullIdeal j i k j' H x := by
      apply Subtype.ext
      simp only [pullIdeal,normalOpenIdealPullback_coe,Submodule.coe_smul_of_tower, smul_eq_mul,map_mul,c]
    rw [h,map_smul]
    change (coeff j i k j' H).hom (j.app _ c * _) = j'.app ⊤ r * _
    rw [map_mul,coeff_app]
    exact congrArg (fun a : Γ(Y',⊤) => j'.app ⊤ a * _) ((i.appIso ⊤).inv_hom_id_apply r)

private theorem pullFunctional_inj : Function.Injective (pullFunctional j i k j' H) := by
  intro v w hv
  ext a
  obtain ⟨b,rfl⟩ := pullIdeal_surj j i k j' H a
  exact (coeff j i k j' H).commRingCatIsoToRingEquiv.injective (LinearMap.congr_fun hv b)

include H in
private theorem evaluation_open (hj : Function.Bijective (normalSectionEvaluate j' ⊤)) :
    Function.Bijective (normalSectionEvaluate j (D i)) := by
  let R := ((normalDirectImageSheaf j).val.map (homOfLE (i.image_le_opensRange ⊤)).op)
  let E := normalSectionOpenBaseChangeEquiv j i k j' H
  have hR : Function.Surjective R := by
    let e : D i = i.opensRange := i.image_top_eq_opensRange
    let iso := (normalDirectImageSheaf j).val.presheaf.mapIso (eqToIso e).op
    exact (ConcreteCategory.bijective_of_isIso iso.hom).surjective
  have compat (s) : normalSectionEvaluate j' ⊤ (E s) = pullFunctional j i k j' H (normalSectionEvaluate j (D i) (R s)) :=
    LinearMap.ext (normalSectionOpenBaseChangeEquiv_evaluate j i k j' H s)
  constructor
  · intro a b e
    obtain ⟨s,rfl⟩ := hR a
    obtain ⟨t,rfl⟩ := hR b
    exact congrArg R (E.injective (hj.injective ((compat s).trans ((congrArg (pullFunctional j i k j' H) e).trans (compat t).symm))))
  · intro v
    obtain ⟨t,ht⟩ := hj.surjective (pullFunctional j i k j' H v)
    obtain ⟨s,rfl⟩ := E.surjective t
    exact ⟨R s,pullFunctional_inj j i k j' H ((compat s).symm.trans ht)⟩

end BaseChange

theorem evaluation_bijective {X Y : Scheme.{0}} (j : X ⟶ Y) [IsAffineHom j]
    (V : Y.Opens) (h : IsAffineOpen V) : Function.Bijective (normalSectionEvaluate j V) := by
  let h' := h.preimage j
  have H : IsPullback (Spec.map (j.app V)) h'.fromSpec h.fromSpec j := by
    apply IsOpenImmersion.isPullback
    · simpa only [Scheme.Hom.appLE_eq_app] using (IsAffineOpen.SpecMap_appLE_fromSpec j h h' le_rfl).symm
    · rw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec]
  have eq : D h.fromSpec = V := h.fromSpec.image_top_eq_opensRange.trans h.opensRange_fromSpec
  exact eq ▸ evaluation_open j h.fromSpec h'.fromSpec (Spec.map (j.app V)) H
    (affineNormalSectionEquiv (j.app V)).bijective

end CycleQ2PencilMarkedOrbitIntrinsicSections

end

/-! The two native normal frames and the two pencil frames use the same
hyperplane transition as the projective curve obtained from the surface. -/
noncomputable section
namespace CycleQ2PencilMarkedOrbitCurveFrames
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace MvPolynomial HomogeneousLocalization
  CycleQ2PencilMarkedOrbitCurveTwists CycleQ2PencilMarkedOrbitCurveKernel CycleQ2SeedProjectiveImageCocycle
  CycleQ2GeometricSurfaceCurveCharts CycleQ2GeometricProjectiveCurve CycleQ2SeedTrace
  CycleQ2NormalConnecting CycleQ2GeometricSeedNormalIdeals CycleQ2CartierSurfaceGrading
  CycleQ2SurfaceCoordinateSections CycleQ2HodgeAtlasLine CycleQ2GeometricCanonicalGluing
  CycleQ2NormalTransitionBinding
open CycleQ2GeometricProjectiveAffine (firstProjectivePatch_le_firstCoordinate secondProjectivePatch_le_secondCoordinate)

theorem U_eq (j : Fin 3) : U j = coordinateProjectivePatch 57 1 j.succ := coordinateCurvePreimage 57 1 j.succ

abbrev curveRatio (j i : Fin 3) := CycleQ2GeometricDehomogenizedCharts.homogeneousFraction 57 1 j.succ
  1 (X i.succ) (isHomogeneous_X ℂ i.succ)
abbrev ratioSection (j i : Fin 3) := Proj.awayToSection (curveGrade 57 1) (curveMap 57 1 (X j.succ)) (curveRatio j i)

private theorem full_ratio (j i : Fin 3) :
    coordinateSectionMap 57 1 j.succ (polynomialSection j (Patch j) le_rfl (X i.succ.castSucc)) = ratioSection j i := by
  have hp : (X i.succ.castSucc : WeightedPoly).IsWeightedHomogeneous weight 1 := by
    simpa only [CycleQ2GeometricSurfaceDehomogenizedCharts.weight_castSucc] using
      isWeightedHomogeneous_X ℂ weight i.succ.castSucc
  let f := CycleQ2GeometricSurfaceDehomogenizedCharts.homogeneousFraction 57 1 j.succ 1 (X i.succ.castSucc) hp
  have he := coordinatePolynomialSection_fraction 57 1 j.succ (Patch j) le_rfl 1 _ hp
  have h : polynomialSection j (Patch j) le_rfl (X i.succ.castSucc) =
      Proj.awayToSection (surfaceGrade 57 1) (CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1 (X j.succ.castSucc)) f :=
    he.trans (ConcreteCategory.congr_hom (Surface.presheaf.map_id _) _)
  have e : coordinateCurveMap 57 1 j.succ f = curveRatio j i := by
    have hs : substitute (X i.succ.castSucc) = X i.succ := by
      fin_cases i <;> simp [substitute]
    exact (coordinateCurveMap_homogeneousFraction 57 1 j.succ 1 _ hp).trans (by simp only [hs])
  exact (congrArg (coordinateSectionMap 57 1 j.succ) h).trans
    ((coordinateSectionMap_awayToSection 57 1 j.succ f).trans (congrArg (Proj.awayToSection _ _) e))

theorem unit_section (i j : Fin 3) (W : C₀.Opens) (a : W ≤ U i) (b : W ≤ U j) :
    (unit i j W a b : Γ(C₀,W)) = C₀.presheaf.map (homOfLE (b.trans (U_eq j).le)).op (ratioSection j i) := by
  let V := Patch i ⊓ Patch j
  let P := polynomialSection j (Patch j) le_rfl (X i.succ.castSucc)
  have c : W ≤ original ⁻¹ᵁ V := le_inf a b
  have hV := polynomialSection_restrict j (Patch j) V inf_le_right le_rfl (X i.succ.castSucc)
  change pull c (polynomialSection j V inf_le_right (X i.succ.castSucc)) = _
  exact (congrArg (pull c) hV.symm).trans
    ((ConcreteCategory.congr_hom (original.map_appLE c (homOfLE (show V ≤ Patch j from inf_le_right)).op) P).trans
      ((ConcreteCategory.congr_hom (original.appLE_map (U_eq j).ge (homOfLE (b.trans (U_eq j).le)).op) P).symm.trans
        (congrArg (C₀.presheaf.map (homOfLE (b.trans (U_eq j).le)).op) (full_ratio j i))))

open CycleQ2PencilMarkedOrbitOverlap in
theorem pencil_transition :
    unit 2 0 both (CycleQ2PencilMarkedOrbitLine.rr.trans (U_eq 2).ge) (CycleQ2PencilMarkedOrbitLine.ell.trans (U_eq 0).ge) =
      Units.map CycleQ2PencilMarkedOrbitLine.overlapIso.hom.hom.toMonoidHom transition := by
  apply Units.ext
  rw [unit_section]
  let a : Away G x := curveRatio 0 2
  have h := congrArg (fun f => f a) (Proj.awayMap_awayToSection G hy (show z = x*y from rfl)).symm
  refine h.trans (congrArg CycleQ2PencilMarkedOrbitLine.overlapIso.hom ?_)
  apply HomogeneousLocalization.val_injective
  have hu := frameCoordinate_isUnit 57 1 z x y rfl
  apply hu.mul_right_cancel
  change (r₁ a).val * A x = (ratio 3).val * A x
  rw [ratioY]
  have ha : a.val * algebraMap R (Localization.Away x) x = algebraMap R (Localization.Away x) y := by
    change (Away.mk G hx 1 y _).val * _ = _
    rw [Away.val_mk,Localization.mk_eq_mk']
    simpa only [map_pow,pow_one] using (IsLocalization.mk'_spec (Localization.Away x) y (⟨x ^ 1,1,rfl⟩ : Submonoid.powers x))
  simpa only [map_mul,awayRestriction_base,awayRestriction_val] using
    congrArg (awayRestriction 57 1 x y z rfl) ha

theorem quartic_transition :
    let W := overlapProjectivePatch 57 1
    let a : W ≤ U 1 := ((overlapProjectivePatch_eq 57 1).le.trans inf_le_right).trans
      ((secondProjectivePatch_le_secondCoordinate 57 1).trans (U_eq 1).ge)
    let b : W ≤ U 0 := ((overlapProjectivePatch_eq 57 1).le.trans inf_le_left).trans
      ((firstProjectivePatch_le_firstCoordinate 57 1).trans (U_eq 0).ge)
    unit 1 0 W a b = projectiveTransitionUnit 57 1 := by
  dsimp only
  apply Units.ext
  rw [unit_section]
  have e : ratioSection 0 1 = firstCurveRatioSection 57 1 := by
    unfold firstCurveRatioSection
    rw [CycleQ2GeometricProjectiveOverlap.coordinateRatio_eq_awayMk]
    rfl
  rw [e]
  exact firstCurveRatio_restrict_quartic 57 1

def localFrame (d : ℤ) (i : Fin 3) {V : C₀.Opens} (hV : V ≤ U i) :
    LocalFrame C₀.sheaf (line (twist d)) V where
  app W h := frameAt d i W (h.trans hV)
  naturality h b s := (coordinate_restrict (twist d) i (b.trans hV) h s).symm

def twoFrameIso (d : ℤ) (i j : Fin 3) {L R W : C₀.Opens} (h : W = L ⊓ R)
    (cover : L ⊔ R = ⊤) (a : L ≤ U i) (b : R ≤ U j) (t : Γ(C₀,W)ˣ)
    (ht : unit j i W ((h.le.trans inf_le_right).trans b) ((h.le.trans inf_le_left).trans a) ^ d = t) :
    line (twist d) ≅ TwistedModule.moduleSheaf C₀.sheaf L R W h t := by
  apply canonicalIsoOfOverlap C₀.sheaf L R W h t (line (twist d)) (localFrame d i a) (localFrame d j b) cover
  let ei := frameAt d i W ((h.le.trans inf_le_left).trans a)
  let ej := frameAt d j W ((h.le.trans inf_le_right).trans b)
  change ej.symm 1 = t.val • ei.symm 1
  apply ei.injective
  have eq := coordinate_transition (twist d) i j W ((h.le.trans inf_le_left).trans a) ((h.le.trans inf_le_right).trans b) (ej.symm 1)
  change ei (ej.symm 1) = (unit j i W _ _ ^ d).val * ej (ej.symm 1) at eq
  rw [ht,ej.apply_symm_apply,mul_one] at eq
  exact eq.trans ((ei.map_smul t.val (ei.symm 1)).trans
    ((congrArg (t.val • ·) (ei.apply_symm_apply 1)).trans (mul_one _))).symm

open CycleQ2PencilMarkedOrbitOverlap in
def pencilIso (d : ℕ) : lineSheaf (d : ℤ) ≅ CycleQ2PencilMarkedOrbitLine.F d := by
  let t := CycleQ2PencilMarkedOrbitLine.unit d
  have ht : unit 2 0 both (CycleQ2PencilMarkedOrbitLine.rr.trans (U_eq 2).ge)
      (CycleQ2PencilMarkedOrbitLine.ell.trans (U_eq 0).ge) ^ (d : ℤ) = t := by
    rw [zpow_natCast,pencil_transition]
    exact (map_pow _ _ d).symm
  let e := twoFrameIso (d : ℤ) 0 2 both_eq cover (U_eq 0).ge (U_eq 2).ge t ht
  exact (SheafOfModules.toSheaf _).mapIso e ≪≫ eqToIso (TwistedModule.moduleSheaf_toSheaf _ _ _ _ _ _)

open CycleQ2GeometricProjectiveNormalClass in
def negativeIso : line (twist (-2)) ≅ normalModuleSheaf 57 1 := by
  let a := (firstProjectivePatch_le_firstCoordinate 57 1).trans (U_eq 0).ge
  let b := (secondProjectivePatch_le_secondCoordinate 57 1).trans (U_eq 1).ge
  apply twoFrameIso (-2) 0 1 (overlapProjectivePatch_eq 57 1) (projective_twoOpen_cover 57 1 (by norm_num)) a b
  rw [quartic_transition]
  exact zpow_negSucc _ 1 |>.trans (inv_pow _ _).symm

end CycleQ2PencilMarkedOrbitCurveFrames

end

/-! The unshifted residue summand is the intrinsic normal of the original
closed immersion. Its affine comparison uses evaluation on the curve ideal. -/
noncomputable section
namespace CycleQ2PencilMarkedOrbitOriginalNormal
open CategoryTheory Opposite AlgebraicGeometry CycleQ2GeometricIntrinsicNormal
  CycleQ2PencilMarkedOrbitCurveKernel CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitDivisorSummands CycleQ2SeedProjectiveImageCocycle
  CycleQ2PencilMarkedOrbitIntrinsicSections CycleQ2PencilMarkedOrbitAffineModels
  CycleQ2PencilMarkedOrbitOverlapNormal CycleQ2GeometricProjectiveCurve

private instance : IsClosedImmersion original := CycleQ2ProjectiveClosedImmersion.curveToSurface_isClosedImmersion 57 1

abbrev actual := CycleQ2GeometricModuleLocalIso.addSheaf (show Surface.Modules from normalDirectImageSheaf original)
abbrev image (A : Chart) := (imageStructureModule original).val.obj (op A.V)

def valueEquiv (A : Chart) (a : IsAffineOpen A.V) : (scalar A ⧸ part A 0) ≃ₗ[scalar A] image A where
  __ := (curveSections A a).toAddEquiv
  map_smul' r q := by
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (original.app A.V).hom.map_mul r s

def idealEquiv (A : Chart) (a : IsAffineOpen A.V) : part A 0 ≃ₗ[scalar A] RingHom.ker (original.app A.V).hom :=
  LinearEquiv.ofEq _ _ (affine_kernel A a)

def coord (A : Chart) (a : IsAffineOpen A.V) : actual.obj.obj (op A.V) ≃+ N A 0 :=
  ((LinearEquiv.ofBijective (normalSectionEvaluationLinearMap original A.V) (evaluation_bijective original A.V a)).trans
    ((idealEquiv A a).symm.arrowCongr (valueEquiv A a).symm)).toAddEquiv

theorem coord_eval (A : Chart) (a : IsAffineOpen A.V) (s : actual.obj.obj (op A.V)) (x : part A 0) :
    valueEquiv A a (coord A a s x) = normalSectionEvaluate original A.V s (idealEquiv A a x) :=
  (valueEquiv A a).apply_symm_apply _

variable {A B : Chart} (a : IsAffineOpen A.V) (b : IsAffineOpen B.V) (h : B.V ≤ A.V)

theorem value_natural (q : scalar A ⧸ part A 0) :
    valueEquiv B b (quotientRes h 0 q) = (imageStructureModule original).val.map (homOfLE h).op (valueEquiv A a q) := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ConcreteCategory.congr_hom (original.naturality (homOfLE h).op) r

theorem ideal_natural (x : part A 0) : idealEquiv B b (movePart h 0 x) =
    kernelSectionRestrict original (homOfLE h) (idealEquiv A a x) :=
  Subtype.ext (kernelSectionRestrict_coe original (homOfLE h) (idealEquiv A a x)).symm

/-- Weighted restriction on an individual normal is multiplication by the
projective transition followed by the ordinary restriction of its value. -/
theorem partRes_image (d : ℕ) (j : Fin 3) (v : N A j) (x : part A j) :
    partRes d h j v (movePart h j x) = coefficient d h • quotientRes h j (v x) :=
  (normalRes_image d h (single A j v) j x).trans (congrArg
    (fun f : N A j => coefficient d h • quotientRes h j (f x)) (single_same A j v))

theorem coord_natural (s : actual.obj.obj (op A.V)) :
    coord B b (CycleQ2GeometricSheafLocalIso.res actual h s) = partRes 0 h 0 (coord A a s) := by
  apply CycleQ2PencilMarkedOrbitPoleRestriction.ext_on_image (resMap A.V h) _ _ (Jmap h 0)
  intro x
  apply (valueEquiv B b).injective
  have H := normalSectionEvaluate_restrict original (homOfLE h) s (idealEquiv A a x)
  calc
    _ = normalSectionEvaluate original B.V ((normalDirectImageSheaf original).val.map (homOfLE h).op s)
        (idealEquiv B b (movePart h 0 x)) := coord_eval B b _ _
    _ = _ := (congrArg (normalSectionEvaluate original B.V _) (ideal_natural a b h x)).trans H
    _ = _ := congrArg ((imageStructureModule original).val.map (homOfLE h).op) (coord_eval A a s x).symm
    _ = _ := (value_natural a b h _).symm
    _ = _ := congrArg (valueEquiv B b) (by
      rw [partRes_image]
      change _ = (↑(transitionUnit A.i B.i B.V _ _ ^ 0) : scalar B) • _
      rw [pow_zero,Units.val_one,one_smul])

def model : AffineModel (component 0 0) actual where
  coord := coord
  natural := coord_natural

def originalIso : term 0 0 ≅ actual := CycleQ2PencilMarkedOrbitAffineModels.modelIso model

end CycleQ2PencilMarkedOrbitOriginalNormal

end

/-! The degree-seven residue onto the original curve is its degree-five
hyperplane twist. The comparison uses the true inverse-square normal line
and intertwines all ambient projective-coordinate changes. -/
noncomputable section
namespace CycleQ2PencilMarkedOrbitPositiveNormal
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2PencilMarkedOrbitCurveKernel CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitDivisorSummands CycleQ2SeedProjectiveImageCocycle
  CycleQ2PencilMarkedOrbitAffineModels CycleQ2PencilMarkedOrbitCurveTwists
  CycleQ2PencilMarkedOrbitCurveFrames CycleQ2HodgeAtlasLine CycleQ2GeometricIntrinsicNormal
  CycleQ2GeometricProjectiveCurve

abbrev pre (A : Chart) := original ⁻¹ᵁ A.V
abbrev within (A : Chart) : pre A ≤ U A.i := original.preimage_mono A.within
abbrev frameOf (d : ℤ) (A : Chart) := frameAt d A.i (pre A) (within A)
abbrev curvePush (d : ℤ) := (CycleQ2ClosedEmbeddingSheafExact.push original.base).obj (lineSheaf d)
abbrev twistRes (d : ℤ) {A B : Chart} (h : B.V ≤ A.V) :=
  CycleQ2SeedSectionSheafLocal.moduleRes (line (twist d)) (original.preimage_mono h)

variable {A B : Chart}
abbrev factor (h : B.V ≤ A.V) := unit A.i B.i (pre B) ((original.preimage_mono h).trans (within A)) (within B)
abbrev cres (h : B.V ≤ A.V) := C₀.presheaf.map (homOfLE (original.preimage_mono h)).op

theorem coeff_pull (d : ℕ) (h : B.V ≤ A.V) : original.app B.V (coefficient d h) = ((factor h ^ d).val) := by
  have H := unit_on A.i B.i B.V (h.trans A.within) B.within (pre B) le_rfl
  change original.app B.V ((transitionUnit A.i B.i B.V _ _).val ^ d) = (factor h).val ^ d
  rw [map_pow]
  apply congrArg (· ^ d)
  exact congrArg Units.val H.symm

theorem frame_restrict (d : ℤ) (h : B.V ≤ A.V) (s : (lineSheaf d).obj.obj (op (pre A))) :
    frameOf d B (twistRes d h s) = (factor h ^ d).val * cres h (frameOf d A s) := by
  have e := coordinate_transition (twist d) B.i A.i (pre B) (within B)
    ((original.preimage_mono h).trans (within A)) (twistRes d h s)
  exact e.trans (congrArg (fun z : Γ(C₀,pre B) => (factor h ^ d).val * z)
    (coordinate_restrict (twist d) A.i (within A) (original.preimage_mono h) s))

def convert (A : Chart) : (lineSheaf 5).obj.obj (op (pre A)) ≃+ (lineSheaf (-2)).obj.obj (op (pre A)) :=
  (frameOf 5 A).toAddEquiv.trans (frameOf (-2) A).symm.toAddEquiv

theorem convert_res (h : B.V ≤ A.V) (s : (lineSheaf 5).obj.obj (op (pre A))) :
    convert B (twistRes 5 h s) = original.app B.V (coefficient 7 h) • twistRes (-2) h (convert A s) := by
  apply (frameOf (-2) B).injective
  let u := factor h
  let C := original.app B.V (coefficient 7 h)
  have ex : u ^ (7 : ℕ) * u ^ (-2 : ℤ) = u ^ (5 : ℤ) := by
    rw [←zpow_natCast,←zpow_add]
    rfl
  have ev : frameOf (-2) A (convert A s) = frameOf 5 A s := (frameOf (-2) A).apply_symm_apply _
  calc
    _ = frameOf 5 B (twistRes 5 h s) := (frameOf (-2) B).apply_symm_apply _
    _ = _ := frame_restrict 5 h s
    _ = u.val ^ 7 * ((u ^ (-2 : ℤ)).val * cres h (frameOf 5 A s)) := by
      rw [←mul_assoc,←Units.val_pow_eq_pow_val,←Units.val_mul,ex]
    _ = C * frameOf (-2) B (twistRes (-2) h (convert A s)) := by
      rw [frame_restrict (-2) h (convert A s),ev]
      exact congrArg (· * _) (coeff_pull 7 h).symm
    _ = _ := ((frameOf (-2) B).map_smul C _).symm

def negativeNormal : (Scheme.Modules.pushforward original).obj (line (twist (-2))) ≅
    (show Surface.Modules from normalDirectImageSheaf original) :=
  (Scheme.Modules.pushforward original).mapIso (negativeIso ≪≫ CycleQ2IntrinsicNormalModel.intrinsicNormalIso.symm) ≪≫
    CycleQ2NormalPushforwardIso.actualNormalPushforwardIso 57 1

abbrev negativeAt (A : Chart) :=
  ((SheafOfModules.evaluation Surface.ringCatSheaf (op A.V)).mapIso negativeNormal).toLinearEquiv

def oldFrame (A : Chart) (a : IsAffineOpen A.V) : (lineSheaf (-2)).obj.obj (op (pre A)) ≃+ N A 0 :=
  (negativeAt A).toAddEquiv.trans (CycleQ2PencilMarkedOrbitOriginalNormal.coord A a)

local instance lineModule (d : ℤ) (A : Chart) : Module Γ(C₀,pre A) ((lineSheaf d).obj.obj (op (pre A))) :=
  ((line (twist d)).val.obj (op (pre A))).isModule

theorem oldFrame_smul (A : Chart) (a : IsAffineOpen A.V) (r : scalar A)
    (s : (lineSheaf (-2)).obj.obj (op (pre A))) : oldFrame A a (original.app A.V r • s) = r • oldFrame A a s := by
  let K := (LinearEquiv.ofBijective (normalSectionEvaluationLinearMap original A.V)
    (CycleQ2PencilMarkedOrbitIntrinsicSections.evaluation_bijective original A.V a)).trans
    ((CycleQ2PencilMarkedOrbitOriginalNormal.idealEquiv A a).symm.arrowCongr
      (CycleQ2PencilMarkedOrbitOriginalNormal.valueEquiv A a).symm)
  exact (congrArg K ((negativeAt A).map_smul r s)).trans (K.map_smul r (negativeAt A s))

theorem oldFrame_res (a : IsAffineOpen A.V) (b : IsAffineOpen B.V) (h : B.V ≤ A.V)
    (s : (lineSheaf (-2)).obj.obj (op (pre A))) :
    oldFrame B b (twistRes (-2) h s) = partRes 0 h 0 (oldFrame A a s) := by
  have e := ConcreteCategory.congr_hom (negativeNormal.hom.val.naturality (homOfLE h).op) s
  exact (congrArg (CycleQ2PencilMarkedOrbitOriginalNormal.coord B b) e).trans
    (CycleQ2PencilMarkedOrbitOriginalNormal.coord_natural a b h (negativeAt A s))

theorem partRes_scale (d : ℕ) (h : B.V ≤ A.V) (j : Fin 3) (v : N A j) :
    coefficient d h • partRes 0 h j v = partRes d h j v := by
  apply CycleQ2PencilMarkedOrbitPoleRestriction.ext_on_image _ _ _ (Jmap h j)
  intro x
  change coefficient d h • partRes 0 h j v (movePart h j x) = partRes d h j v (movePart h j x)
  rw [CycleQ2PencilMarkedOrbitOriginalNormal.partRes_image,CycleQ2PencilMarkedOrbitOriginalNormal.partRes_image]
  change _ • ((↑(transitionUnit A.i B.i B.V _ _ ^ 0) : scalar B) • _) = _
  rw [pow_zero,Units.val_one,one_smul]

def model : AffineModel (component 7 0) (curvePush 5) where
  coord A a := (convert A).trans (oldFrame A a)
  natural {A B} a b h s := by
    change oldFrame B b (convert B (twistRes 5 h s)) = partRes 7 h 0 (oldFrame A a (convert A s))
    rw [convert_res,oldFrame_smul,oldFrame_res,partRes_scale]

def positiveIso : term 7 0 ≅ (CycleQ2ClosedEmbeddingSheafExact.push original.base).obj (CycleQ2PencilMarkedOrbitLine.F 5) :=
  CycleQ2PencilMarkedOrbitAffineModels.modelIso model ≪≫
    (CycleQ2ClosedEmbeddingSheafExact.push original.base).mapIso (pencilIso 5)

local instance : HasExt.{1} (CycleQ2GeometricSheafLocalIso.AddSheaf Surface) := HasExt.standard _
theorem hOne : Subsingleton ((term 7 0).H' 1 ⊤) := by
  let e := (CategoryTheory.Abelian.extFunctorObj (CycleQ2InjectiveCech.freeOpen (⊤ : Surface.Opens)) 1).mapIso positiveIso
  have h := CycleQ2PencilMarkedDivisorCohomology.orbit_hOne (Iso.refl Surface)
  have he : CycleQ2PencilMarkedDivisorCohomology.inclusion (Iso.refl Surface) = original :=
    Category.comp_id _
  rw [CycleQ2PencilMarkedDivisorCohomology.orbitTerm, he] at h
  exact ⟨fun _ _ => e.addCommGroupIsoToAddEquiv.injective (h.elim _ _)⟩

end CycleQ2PencilMarkedOrbitPositiveNormal

end
