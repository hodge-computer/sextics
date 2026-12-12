import Proposal.CurveCupRow

/-!
# Extending a rational one-form from the local rings of the parameter curve

The test for regularity uses the ordinary differential module of the actual stalk.
On an affine chart, the ideal of denominators of a rational differential avoids
every maximal ideal if the differential is regular at every point. The resulting
sections have the same generic value, hence agree on every ordered overlap.
Restriction to a smaller affine open recovers the specified form before passing
to the quotient by exact forms. The comparison also descends through that
quotient because a rational primitive of a regular affine form lifts to the
same affine open.

Prepared for fqlx with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceTraceExtension

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CurveGenericSections CycleQ2CurveOpenGermComparison
open CycleQ2CurveCechPrimitiveGluing CycleQ2CurveNormalGeometry
open CycleQ2CurveCupRow

variable {k : Type} [Field k]

section Denominators

variable {A B F : Type} [CommRing A] [CommRing B] [Field F]
  [Algebra k A] [Algebra k B] [Algebra k F]

/-- The denominators that clear a given rational differential. -/
private def denominators (f : A →ₐ[k] F) (ξ : deRhamModule k F 1) : Ideal A where
  carrier := {s | ∃ a : deRhamModule k A 1, deRhamMap f 1 a = f s • ξ}
  zero_mem' := ⟨0, by rw [map_zero, map_zero, zero_smul]⟩
  add_mem' := by
    rintro s t ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, map_add, add_smul]⟩
  smul_mem' := by
    rintro r s ⟨a, ha⟩
    exact ⟨r • a, by rw [deRhamMap_smul, ha, smul_eq_mul, map_mul, mul_smul]⟩

private theorem avoids_prime [Algebra A B] [IsScalarTower k A B]
    (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime B P]
    (f : A →ₐ[k] F) (g : B →ₐ[k] F)
    (hfg : g.comp (IsScalarTower.toAlgHom k A B) = f)
    (ξ : deRhamModule k F 1) (b : deRhamModule k B 1) (hb : deRhamMap g 1 b = ξ) :
    ¬denominators f ξ ≤ P := by
  let u := IsScalarTower.toAlgHom k A B
  have := isLocalizedModule_deRhamModule k A B P.primeCompl 1
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalizedModule.surj P.primeCompl (deRhamMapA k A B 1) b
  have he : deRhamMap u 1 a = u s • b := by
    change _ = algebraMap A B s • b
    rw [algebraMap_smul]
    exact ha.symm
  intro h
  apply s.property
  apply h
  refine ⟨a, ?_⟩
  rw [← hfg, deRhamMap_comp, LinearMap.comp_apply, he, deRhamMap_smul, hb]
  rfl

end Denominators

variable {C : Scheme.{0}} [IsIntegral C] (c : C ⟶ Spec (CommRingCat.of k))

/-- The local ring with the base morphism recorded to fix its coefficient map. -/
def Stalk (_c : C ⟶ Spec (CommRingCat.of k)) (x : C) : Type := C.presheaf.stalk x

instance stalkRing (x : C) : CommRing (Stalk c x) :=
  inferInstanceAs (CommRing (C.presheaf.stalk x))

instance stalkAlgebra (x : C) : Algebra k (Stalk c x) :=
  ((C.presheaf.germ ⊤ x trivial).hom.comp (secStrHom c ⊤)).toAlgebra

local instance topNonempty {Y : Scheme.{0}} [Nonempty Y] : Nonempty (⊤ : Y.Opens) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  exact ⟨⟨x, trivial⟩⟩

/-- The specialization map to the generic stalk, over the original base field. -/
def stalkToField (x : C) : Stalk c x →ₐ[k] GenericField c where
  toRingHom := algebraMap (C.presheaf.stalk x) C.functionField
  commutes' a := Scheme.algebraMap_germ_eq_germToFunctionField C
    (show x ∈ (⊤ : C.Opens) from trivial) (secStrHom c ⊤ a)

/-- Membership in the image of the local one-forms. -/
def RegularAt (x : C) (ξ : deRhamModule k (GenericField c) 1) : Prop :=
  ∃ b : deRhamModule k (Stalk c x) 1, deRhamMap (stalkToField c x) 1 b = ξ

/-- Taking a germ on a chart commutes with the structural coefficients. -/
def toStalk {W : C.Opens} {x : C} (hx : x ∈ W) : Sec c W →ₐ[k] Stalk c x where
  toRingHom := (C.presheaf.germ W x hx).hom
  commutes' a := by
    have he : secRes c (show W ≤ ⊤ from le_top) (secStrHom c ⊤ a) = secStrHom c W a :=
      (secRes c le_top).commutes a
    change C.presheaf.germ W x hx (secStrHom c W a) =
      C.presheaf.germ ⊤ x trivial (secStrHom c ⊤ a)
    rw [← he]
    exact TopCat.Presheaf.germ_res_apply C.presheaf (homOfLE (show W ≤ ⊤ from le_top))
      x hx (secStrHom c ⊤ a)

theorem stalkToField_comp {W : C.Opens} [Nonempty W] {x : C} (hx : x ∈ W) :
    (stalkToField c x).comp (toStalk c hx) = toField c W := by
  ext a
  exact Scheme.algebraMap_germ_eq_germToFunctionField C hx a

theorem regularAt_section {W : C.Opens} [Nonempty W] {x : C} (hx : x ∈ W)
    (a : deRhamSec c W 1) : RegularAt c x (formsToField c W 1 a) := by
  refine ⟨deRhamMap (toStalk c hx) 1 a, ?_⟩
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, stalkToField_comp]
  rfl

private theorem affine_denominators (W : C.Opens) [Nonempty W] (hW : IsAffineOpen W)
    (ξ : deRhamModule k (GenericField c) 1) (hreg : ∀ x, RegularAt c x ξ) :
    denominators (toField c W) ξ = ⊤ := by
  by_contra h
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
  let y : PrimeSpectrum Γ(C,W) := ⟨P, hP.isPrime⟩
  let x := hW.fromSpec y
  have hx : x ∈ W := by
    have hx' : x ∈ hW.fromSpec.opensRange := Set.mem_range_self y
    rwa [hW.opensRange_fromSpec] at hx'
  let : Algebra (Sec c W) (Stalk c x) :=
    TopCat.Presheaf.algebra_section_stalk C.presheaf ⟨x, hx⟩
  let : IsScalarTower k (Sec c W) (Stalk c x) :=
    IsScalarTower.of_algebraMap_eq fun a => ((toStalk c hx).commutes a).symm
  let : P.IsPrime := hP.isPrime
  let : IsLocalization.AtPrime (Stalk c x) P := hW.isLocalization_stalk' y hx
  obtain ⟨b, hb⟩ := hreg x
  exact avoids_prime P (toField c W) (stalkToField c x) (stalkToField_comp c hx) ξ b hb hle

/-- A single section on each affine chart, obtained by clearing denominators. -/
theorem affine_extension (W : C.Opens) [Nonempty W] (hW : IsAffineOpen W)
    (ξ : deRhamModule k (GenericField c) 1) (hreg : ∀ x, RegularAt c x ξ) :
    ∃ a : deRhamSec c W 1, formsToField c W 1 a = ξ := by
  have h : (1 : Sec c W) ∈ denominators (toField c W) ξ := by
    rw [affine_denominators c W hW ξ hreg]
    trivial
  obtain ⟨a, ha⟩ := h
  rw [map_one, one_smul] at ha
  exact ⟨a, ha⟩

variable {X : Scheme.{0}} [Nonempty X] (j : X ⟶ C) [IsOpenImmersion j]

/-- Generic value of a form on the affine source of the open immersion. -/
def genericForm : deRhamSec (j ≫ c) ⊤ 1 →ₗ[k] deRhamModule k (GenericField c) 1 :=
  deRhamMap (toTargetField c j ⊤) 1

/-- Generic value of an affine class modulo exact forms. -/
def genericClass : FormsModExact k (Sec (j ≫ c) ⊤) 1 →ₗ[k] FormsModExact k (GenericField c) 1 :=
  Submodule.mapQ _ _ (genericForm c j)
    (fun _ ha => deRhamMap_mem_exactForms (toTargetField c j ⊤) 1 ha)

theorem genericClass_mkQ (η : deRhamSec (j ≫ c) ⊤ 1) :
    genericClass c j ((exactForms k (Sec (j ≫ c) ⊤) 1).mkQ η) =
      (exactForms k (GenericField c) 1).mkQ (genericForm c j η) := rfl

/-- Only the points missing from the affine source can be poles. -/
theorem regularAt_of_mem (η : deRhamSec (j ≫ c) ⊤ 1) {x : C} (hx : x ∈ j.opensRange) :
    RegularAt c x (genericForm c j η) := by
  have hx' : x ∈ j ''ᵁ (⊤ : X.Opens) := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, trivial, rfl⟩
  unfold genericForm toTargetField
  rw [deRhamMap_comp, LinearMap.comp_apply]
  exact regularAt_section c hx' _

theorem regularAt_of_boundary (η : deRhamSec (j ≫ c) ⊤ 1)
    (h : ∀ x, x ∉ j.opensRange → RegularAt c x (genericForm c j η)) :
    ∀ x, RegularAt c x (genericForm c j η) := by
  intro x
  by_cases hx : x ∈ j.opensRange
  · exact regularAt_of_mem c j η hx
  · exact h x hx

variable [CharZero k] [LocallyOfFiniteType c] [IsAffine X]
  (U : FinAffineCover C) [∀ i, Nonempty (U.open_ i)] (i : Fin U.m)
  (hi : ⊤ ≤ j ⁻¹ᵁ U.open_ i)
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))

include hstalk hdim in
private theorem injective_on_affine (W : C.Opens) [Nonempty W] (hW : IsAffineOpen W) :
    Function.Injective (formsToField c W 1) := by
  let : IsDedekindDomain (Sec c W) := sections_dedekind c hstalk hdim W hW
  let : Algebra.FiniteType k (Sec c W) := sections_finiteType c W hW
  exact oneFormsToField_injective c W hW

include hstalk hdim in
theorem genericForm_injective : Function.Injective (genericForm c j) := by
  let e := imageSections c j ⊤
  have hinj := injective_on_affine c hstalk hdim (j ''ᵁ ⊤)
    ((isAffineOpen_top X).image_of_isOpenImmersion j)
  intro a b h
  change deRhamMap ((toField c (j ''ᵁ ⊤)).comp e.symm.toAlgHom) 1 a =
    deRhamMap ((toField c (j ''ᵁ ⊤)).comp e.symm.toAlgHom) 1 b at h
  rw [deRhamMap_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h
  have he := congrArg (deRhamMap e.toAlgHom 1) (hinj h)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← deRhamMap_comp,
    AlgEquiv.comp_symm, deRhamMap_id] at he
  exact he

include hstalk hdim in
/-- An exact error in the function field between two regular affine forms is
already exact on the original affine chart. -/
theorem genericClass_injective [SmoothOfRelativeDimension 1 c] :
    Function.Injective (genericClass c j) := by
  let W := j ''ᵁ (⊤ : X.Opens)
  have hW : IsAffineOpen W := (isAffineOpen_top X).image_of_isOpenImmersion j
  let : IsDedekindDomain (Sec c W) := sections_dedekind c hstalk hdim W hW
  let : Algebra.FiniteType k (Sec c W) := sections_finiteType c W hW
  let e := imageSections c j ⊤
  have hrank := generic_rank_of_smooth c 1
  have hW' := CycleQ2CurveChartGeometry.affine_not_isField c W hW hrank
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro z hz
  obtain ⟨η, rfl⟩ := (exactForms k (Sec (j ≫ c) ⊤) 1).mkQ_surjective z
  rw [genericClass_mkQ] at hz
  obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  unfold genericForm toTargetField at hb
  rw [deRhamMap_comp, LinearMap.comp_apply] at hb
  obtain ⟨a, _, ha⟩ := primitive_lifts c W hW hW' hrank (deRhamMap e.symm.toAlgHom 1 η) b hb
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨deRhamMap e.toAlgHom 0 a, ?_⟩
  rw [← deRhamMap_diff, ha, ← LinearMap.comp_apply, ← deRhamMap_comp,
    AlgEquiv.comp_symm, deRhamMap_id]
  rfl

variable [C.IsSeparated]

include hstalk hdim in
/-- Local regularity produces compatible sections on the specified cover. -/
theorem exists_row_with_generic (ξ : deRhamModule k (GenericField c) 1)
    (hreg : ∀ x, RegularAt c x ξ) :
    ∃ ω : cechObj c U.open_ 1 0, cechDiff c U.open_ 1 0 ω = 0 ∧
      ∀ α, atGeneric c U 1 0 ω α = ξ := by
  choose a ha using fun α : Fin 1 → Fin U.m =>
    affine_extension c (U.inter α) (U.inter_isAffine α) ξ hreg
  let ω : cechObj c U.open_ 1 0 := a
  have hω (α : Fin 1 → Fin U.m) : atGeneric c U 1 0 ω α = ξ := ha α
  refine ⟨ω, ?_, hω⟩
  funext α
  apply injective_on_affine c hstalk hdim (U.inter α) (U.inter_isAffine α)
  change atGeneric c U 1 1 (cechDiff c U.open_ 1 0 ω) α =
    formsToField c (U.inter α) 1 0
  rw [atGeneric_cechDiff, map_zero]
  simp only [hω, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, Nat.zero_add, pow_one, neg_smul, Fin.sum_univ_zero, add_zero,
    add_neg_cancel]

omit [C.IsSeparated] [CharZero k] [LocallyOfFiniteType c] [IsAffine X] in
theorem genericForm_readForm (ω : cechObj c U.open_ 1 0) :
    genericForm c j (readForm c j U i hi ω) = atGeneric c U 1 0 ω (fun _ => i) := by
  unfold genericForm readForm
  rw [deRhamMap_pullback]
  rfl

include hstalk hdim in
/-- Recover an affine form from its regular generic value without changing it by
an exact differential. -/
theorem exists_row (η : deRhamSec (j ≫ c) ⊤ 1)
    (hreg : ∀ x, RegularAt c x (genericForm c j η)) :
    ∃ ω : cechObj c U.open_ 1 0, cechDiff c U.open_ 1 0 ω = 0 ∧
      readForm c j U i hi ω = η := by
  obtain ⟨ω, hω, hξ⟩ := exists_row_with_generic c U hstalk hdim _ hreg
  refine ⟨ω, hω, genericForm_injective c j hstalk hdim ?_⟩
  exact (genericForm_readForm c j U i hi ω).trans (hξ (fun _ => i))

include hstalk hdim in
/-- A nonzero affine differential with no poles on the complete curve produces
a nonzero regular Čech zero-cocycle. -/
theorem exists_regular_row (η : deRhamSec (j ≫ c) ⊤ 1) (hη : η ≠ 0)
    (hreg : ∀ x, RegularAt c x (genericForm c j η)) :
    ∃ ω : cechObj c U.open_ 1 0, cechDiff c U.open_ 1 0 ω = 0 ∧
      ω ≠ 0 ∧ readForm c j U i hi ω = η := by
  obtain ⟨ω, hδ, he⟩ := exists_row c j U i hi hstalk hdim η hreg
  refine ⟨ω, hδ, ?_, he⟩
  rintro rfl
  apply hη
  rw [← he]
  exact map_zero _

include hstalk hdim in
/-- A regular representative of the generic class suffices. An arbitrary
cochain representative of the affine class need not itself be pole-free. -/
theorem exists_regular_row_mod_exact [SmoothOfRelativeDimension 1 c]
    (z : FormsModExact k (Sec (j ≫ c) ⊤) 1) (ξ : deRhamModule k (GenericField c) 1)
    (hξ : ξ ≠ 0) (hreg : ∀ x, RegularAt c x ξ)
    (hz : genericClass c j z = (exactForms k (GenericField c) 1).mkQ ξ) :
    ∃ ω : cechObj c U.open_ 1 0, cechDiff c U.open_ 1 0 ω = 0 ∧ ω ≠ 0 ∧
      z = (exactForms k (Sec (j ≫ c) ⊤) 1).mkQ (readForm c j U i hi ω) := by
  obtain ⟨ω, hδ, he⟩ := exists_row_with_generic c U hstalk hdim ξ hreg
  have hω := (genericForm_readForm c j U i hi ω).trans (he (fun _ => i))
  refine ⟨ω, hδ, ?_, genericClass_injective c j hstalk hdim ?_⟩
  · rintro rfl
    apply hξ
    have h0 : readForm c j U i hi 0 = 0 := map_zero _
    rw [← hω, h0, map_zero]
  · rw [hz, genericClass_mkQ, hω]

end CycleQ2IncidenceTraceExtension

#print axioms CycleQ2IncidenceTraceExtension.exists_regular_row
#print axioms CycleQ2IncidenceTraceExtension.exists_regular_row_mod_exact
