import HodgeComputer.Constructions.CechDeRham.Complex
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Unramified.Field
import Proposal.CurveNormalGeometry

/-!
# Nonvanishing of regular one-forms on nonempty opens of a proper curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Regular one-forms in the shared Čech de Rham complex

A closed compatible family of regular one-forms on an integral proper
scheme over a characteristic-zero field cannot be a nonzero boundary.
The proof uses the actual degree-zero Čech cochains: their compatibility
glues the local primitives to a global function. The constant field is
finite and separable, so the differential of that function is zero.

On a smooth curve every regular one-form is closed. This is the final
nonvanishing step for a regular time form constructed by the cylinder
trace; construction of that time form remains a separate obligation.
-/

noncomputable section

namespace CycleQ2CechRegularOneForms

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open HodgeComputer.CechDeRham
open scoped KaehlerDifferential

universe u

section DegreeZero

variable {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]

private theorem zeroForm_map (f : A →ₐ[K] B) (a : A) :
    deRhamMap f 0 ((exteriorPower.zeroEquiv A Ω[A⁄K]).symm a) =
      (exteriorPower.zeroEquiv B Ω[B⁄K]).symm (f a) := by
  simp only [exteriorPower.zeroEquiv_symm_apply]
  apply Subtype.ext
  change deRhamAlgMap f (a • ExteriorAlgebra.ιMulti A 0 _) =
    f a • ExteriorAlgebra.ιMulti B 0 _
  simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil,
    Algebra.smul_def, mul_one, deRhamAlgMap_algebraMap]

private theorem zeroScalar_map (f : A →ₐ[K] B) (a : deRhamModule K A 0) :
    exteriorPower.zeroEquiv B Ω[B⁄K] (deRhamMap f 0 a) =
      f (exteriorPower.zeroEquiv A Ω[A⁄K] a) := by
  obtain ⟨a, rfl⟩ := (exteriorPower.zeroEquiv A Ω[A⁄K]).symm.surjective a
  rw [zeroForm_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end DegreeZero

section Gluing

variable {K : Type u} [CommRing K] {X : Scheme.{u}}
  (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)

private abbrev vertex (i : Fin U.m) : X.Opens := U.inter (fun _ : Fin 1 => i)

private theorem vertex_eq (i : Fin U.m) : vertex U i = U.open_ i := by
  simp [vertex, FinAffineCover.inter, opensInter]

/-- Čech degree-zero functions glue on every scheme, without an affineness
assumption on the whole scheme. The forms of degree zero use the shared
exterior-power presentation. -/
theorem exists_global_function (a : cechObj sX U.open_ 0 0)
    (ha : cechDiff sX U.open_ 0 0 a = 0) :
    ∃ f : deRhamSec sX ⊤ 0, cechAug sX U.open_ ⊤ (fun _ => le_top) 0 f = a := by
  let v : (i : Fin U.m) → Γ(X, vertex U i) := fun i =>
    exteriorPower.zeroEquiv (Sec sX (vertex U i)) Ω[Sec sX (vertex U i)⁄K]
      (a (fun _ => i))
  have compatible (i j : Fin U.m) :
      (X.presheaf.map (homOfLE (inf_le_left : vertex U i ⊓ vertex U j ≤ vertex U i)).op).hom (v i) =
      (X.presheaf.map (homOfLE (inf_le_right : vertex U i ⊓ vertex U j ≤ vertex U j)).op).hom (v j) := by
    let α : Fin 2 → Fin U.m := ![i,j]
    have hα : U.inter α = vertex U i ⊓ vertex U j := by
      rw [vertex_eq, vertex_eq]
      refine le_antisymm (le_inf (opensInter_le U.open_ α 0)
        (opensInter_le U.open_ α 1)) ?_
      intro x hx
      apply (mem_opensInter U.open_ α x).mpr
      intro k
      fin_cases k
      · exact hx.1
      · exact hx.2
    have h0 : α ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 => j := by
      funext k
      fin_cases k
      rfl
    have h1 : α ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 => i := by
      funext k
      fin_cases k
      rfl
    have h := congrFun ha α
    change (∑ k : Fin 2, (-1 : ℤ) ^ k.val •
      deRhamSecRes sX (opensInter_le_face U.open_ α k) 0 (a (α ∘ k.succAbove))) = 0 at h
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
      Nat.zero_add, pow_one, neg_smul, one_smul, Fin.sum_univ_zero, add_zero,
      Fin.succ_zero_eq_one] at h
    have hforms := sub_eq_zero.mp (show
      deRhamSecRes sX (opensInter_le_face U.open_ α 0) 0 (a (α ∘ (0 : Fin 2).succAbove)) -
      deRhamSecRes sX (opensInter_le_face U.open_ α 1) 0 (a (α ∘ (1 : Fin 2).succAbove)) = 0 by
      simpa only [sub_eq_add_neg] using h)
    have hp : vertex U i ⊓ vertex U j ≤ U.inter α := hα.ge
    have hpforms := congrArg (deRhamSecRes sX hp 0) hforms
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at hpforms
    have hr0 := deRhamSecRes_cech_congr sX U.open_ a h0
      (hp.trans (opensInter_le_face U.open_ α 0))
      (inf_le_right : vertex U i ⊓ vertex U j ≤ vertex U j)
    have hr1 := deRhamSecRes_cech_congr sX U.open_ a h1
      (hp.trans (opensInter_le_face U.open_ α 1))
      (inf_le_left : vertex U i ⊓ vertex U j ≤ vertex U i)
    rw [hr0,hr1] at hpforms
    have hs := congrArg
      (exteriorPower.zeroEquiv (Sec sX (vertex U i ⊓ vertex U j))
        Ω[Sec sX (vertex U i ⊓ vertex U j)⁄K]) hpforms
    simp only [deRhamSecRes, zeroScalar_map] at hs
    exact hs.symm
  have hcover : (⨆ i, vertex U i) = ⊤ := by
    simp only [vertex_eq]
    exact U.covers
  obtain ⟨f,hf,_⟩ := X.sheaf.existsUnique_gluing' (vertex U) ⊤
    (fun _ => homOfLE le_top) (by rw [hcover]) v compatible
  change Sec sX ⊤ at f
  refine ⟨(exteriorPower.zeroEquiv (Sec sX ⊤) Ω[Sec sX ⊤⁄K]).symm f, ?_⟩
  funext α
  have hα : α = fun _ : Fin 1 => α 0 := by
    funext k
    fin_cases k
    rfl
  rw [hα]
  apply (exteriorPower.zeroEquiv (Sec sX (vertex U (α 0))) Ω[Sec sX (vertex U (α 0))⁄K]).injective
  change exteriorPower.zeroEquiv (Sec sX (vertex U (α 0))) Ω[Sec sX (vertex U (α 0))⁄K]
    (deRhamMap (secRes sX le_top) 0 ((exteriorPower.zeroEquiv (Sec sX ⊤) Ω[Sec sX ⊤⁄K]).symm f)) = _
  rw [zeroScalar_map, LinearEquiv.apply_symm_apply]
  exact hf (α 0)

end Gluing

section ProperConstants

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [IsIntegral X]
  (sX : X ⟶ Spec (CommRingCat.of K)) [IsProper sX]

omit [CharZero K] in
/-- The actual field of global functions is finite over the base field.
Geometric connectedness and a rational point are unnecessary. -/
theorem global_coefficients_finite : (secStrHom sX ⊤).Finite := by
  have h : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appTop).hom.Finite := by
    apply RingHom.finite_respectsIso.2
      (e := (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv)
    exact finite_appTop_of_universallyClosed K sX
  change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appTop ≫
    X.presheaf.map (𝟙 (op ⊤))).hom.Finite
  rw [X.presheaf.map_id, Category.comp_id]
  exact h

theorem global_kahler_subsingleton : Subsingleton Ω[Sec sX ⊤⁄K] := by
  let : Field (Sec sX ⊤) := (isField_of_universallyClosed K sX).toField
  let : Algebra K (Sec sX ⊤) := (secStrHom sX ⊤).toAlgebra
  let : Module.Finite K (Sec sX ⊤) := by
    rw [← RingHom.finite_algebraMap]
    exact global_coefficients_finite sX
  let : Algebra.FormallyUnramified K (Sec sX ⊤) :=
    Algebra.FormallyUnramified.of_isSeparable K (Sec sX ⊤)
  infer_instance

theorem global_diff_zero (f : deRhamSec sX ⊤ 0) : deRhamDiff K (Sec sX ⊤) 0 f = 0 := by
  let := global_kahler_subsingleton sX
  apply (exteriorPower.oneEquiv (Sec sX ⊤) Ω[Sec sX ⊤⁄K]).injective
  exact Subsingleton.elim _ _

/-- Compatible local function primitives have zero differential on a
proper integral scheme in characteristic zero. -/
theorem function_differential_zero (U : FinAffineCover X) (a : cechObj sX U.open_ 0 0)
    (ha : cechDiff sX U.open_ 0 0 a = 0) : cechDeRhamDH sX U 0 0 a = 0 := by
  obtain ⟨f,rfl⟩ := exists_global_function sX U a ha
  funext α
  change deRhamDiff K (Sec sX (U.inter α)) 0 (deRhamMap (secRes sX _) 0 f) = 0
  rw [← deRhamMap_diff, global_diff_zero sX, map_zero]

end ProperConstants

section Classes

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [IsIntegral X]
  (sX : X ⟶ Spec (CommRingCat.of K)) [IsProper sX] (U : FinAffineCover X)

private abbrev B := cechDeRhamBicomplex sX U

/-- The total cochain of a regular one-form has only its (1,0) component. -/
def regularCochain (ω : cechObj sX U.open_ 1 0) : (cechDeRhamComplex sX U).obj 1 :=
  (B sX U).totSingle (by rfl : 1 + 0 = 1) ω

omit [CharZero K] [IsIntegral X] [IsProper sX] in
theorem regularCochain_closed (ω : cechObj sX U.open_ 1 0)
    (hδ : cechDiff sX U.open_ 1 0 ω = 0) (hd : cechDeRhamDH sX U 1 0 ω = 0) :
    (cechDeRhamComplex sX U).d 1 (regularCochain sX U ω) = 0 := by
  change (B sX U).totD 1 ((B sX U).totSingle (rfl : 1 + 0 = 1) ω) = 0
  funext p q h
  have hh : p + q = 2 := h.down
  have hcases : (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [KBicomplex.totD_zero_succ]
    simp [KBicomplex.totSingle]
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH sX U 0 1 0 + (-1 : ℤ) • cechDiff sX U.open_ 1 0 ω = 0
    rw [map_zero, hδ, smul_zero]
    exact add_zero _
  · rw [KBicomplex.totD_succ_zero]
    change cechDeRhamDH sX U 1 0 ω = 0
    exact hd

/-- A regular closed one-form is zero in the actual total Čech de Rham
cohomology exactly when its affine sections are zero. -/
theorem regularClass_zero_iff (ω : cechObj sX U.open_ 1 0)
    (hδ : cechDiff sX U.open_ 1 0 ω = 0) (hd : cechDeRhamDH sX U 1 0 ω = 0) :
    (cechDeRhamComplex sX U).mkH 1 (regularCochain sX U ω)
      (regularCochain_closed sX U ω hδ hd) = 0 ↔ ω = 0 := by
  rw [KComplex.mkH_eq_zero_iff, KComplex.mem_boundaries_iff]
  constructor
  · rintro ⟨a,ha⟩
    change (B sX U).totObj 0 at a
    change (B sX U).totD 0 a = (B sX U).totSingle (rfl : 1 + 0 = 1) ω at ha
    have hδa := congrArg (fun z : (B sX U).totObj 1 => z 0 1 ⟨rfl⟩) ha
    have hda := congrArg (fun z : (B sX U).totObj 1 => z 1 0 ⟨rfl⟩) ha
    rw [KBicomplex.totD_zero_succ] at hδa
    have hcompat : cechDiff sX U.open_ 0 0 (a 0 0 ⟨rfl⟩) = 0 := by
      change cechDiff sX U.open_ 0 0 (a 0 0 ⟨rfl⟩) = 0 at hδa
      exact hδa
    rw [KBicomplex.totD_succ_zero] at hda
    have hderiv : cechDeRhamDH sX U 0 0 (a 0 0 ⟨rfl⟩) = ω := by
      change cechDeRhamDH sX U 0 0 (a 0 0 ⟨rfl⟩) = ω at hda
      exact hda
    exact hderiv.symm.trans (function_differential_zero sX U _ hcompat)
  · rintro rfl
    refine ⟨0, ?_⟩
    change (B sX U).totD 0 0 = (B sX U).totSingle (rfl : 1 + 0 = 1) 0
    rw [map_zero]
    funext p q h
    simp only [KBicomplex.totSingle]
    split_ifs with hp hq
    · subst p
      subst q
      rfl
    · rfl
    · rfl

/-- The same nonvanishing holds in the shared, cover-independent `H_dR`
used by the supported-frame extraction theorem. -/
theorem regularClass_ne_zero [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (ω : cechObj sX U.open_ 1 0)
    (hδ : cechDiff sX U.open_ 1 0 ω = 0) (hd : cechDeRhamDH sX U 1 0 ω = 0) (hω : ω ≠ 0) :
    H_dR_equiv sX hX U 1 ((cechDeRhamComplex sX U).mkH 1 (regularCochain sX U ω)
      (regularCochain_closed sX U ω hδ hd)) ≠ 0 := by
  intro h
  apply hω
  apply (regularClass_zero_iff sX U ω hδ hd).mp
  exact (H_dR_equiv sX hX U 1).injective (h.trans (map_zero _).symm)

end Classes

end CycleQ2CechRegularOneForms

end

/-!
## A regular one-form on a proper curve is not exact on any nonempty open

On an integral proper curve over a field of characteristic zero that is smooth of relative
dimension one, a nonzero compatible family of regular one-forms has a nonzero class in the
first de Rham cohomology of every nonempty open subscheme. The class is nonzero on the curve
because a global function on an integral proper scheme has zero differential, and restriction
to a nonempty open is injective in degree one on a normal curve. Both facts are proved in the
two imported modules; this file only composes them, in the shared Čech–de Rham model.

This is the last step of the argument for the remaining statement of the entry point: once
the curve-valued cup trace on the test open is identified with the restriction of such a
family of regular one-forms on the parameter curve, it is nonzero.

Prepared for fqlx with Claude assistance.
-/

noncomputable section

namespace CycleQ2CurveRegularFormRestriction

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {k : Type} [Field k] [CharZero k] {C D : Scheme.{0}} [IsIntegral C]
  [C.IsSeparated] [D.IsSeparated] [Nonempty D]
  (c : C ⟶ Spec (CommRingCat.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : D ⟶ C) [IsOpenImmersion j]

/-- The class of a nonzero compatible closed family of regular one-forms on the curve stays
nonzero after restriction to a nonempty open subscheme. -/
theorem pullback_regularClass_ne_zero
    (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
    (hdim : ∀ U : C.affineOpens, Ring.KrullDimLE 1 Γ(C, U.1))
    (hD : Nonempty (FinAffineCover D)) (hC : Nonempty (FinAffineCover C))
    (U : FinAffineCover C) (ω : cechObj c U.open_ 1 0)
    (hδ : cechDiff c U.open_ 1 0 ω = 0) (hd : cechDeRhamDH c U 1 0 ω = 0) (hω : ω ≠ 0) :
    H_dR_pullback (f := j) (sX := j ≫ c) (sY := c) rfl hD hC 1
      (H_dR_equiv c hC U 1 ((cechDeRhamComplex c U).mkH 1
        (CycleQ2CechRegularOneForms.regularCochain c U ω)
        (CycleQ2CechRegularOneForms.regularCochain_closed c U ω hδ hd))) ≠ 0 := by
  intro h
  refine CycleQ2CechRegularOneForms.regularClass_ne_zero c U hC ω hδ hd hω ?_
  exact CycleQ2CurveNormalGeometry.H_dR_pullback_one_injective c j hstalk hdim hD hC
    (h.trans (map_zero _).symm)

end CycleQ2CurveRegularFormRestriction

end
