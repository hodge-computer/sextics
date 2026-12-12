import Proposal.CurveGenericSections
import HodgeComputer.Constructions.CechDeRham.Complex
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Injectivity of degree-one de Rham restriction on a smooth curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Gluing the actual degree-zero primitives in the ordered curve Čech complex

The cochains, restrictions, exterior derivatives, and signs are those of
the original shared Čech de Rham complex. Generic values are the actual
sheaf germs. No global cohomological restriction injection is assumed.

Prepared with OpenAI ChatGPT assistance. Development elaboration and independent
kernel replay are recorded separately from full certificate verification.
-/

noncomputable section
namespace CycleQ2CurveCechPrimitiveGluing

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections
open scoped KaehlerDifferential

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  (s : X ⟶ Spec (CommRingCat.of k)) (U : FinAffineCover X)
  [∀ i, Nonempty (U.open_ i)]

instance faceNonempty {q : ℕ} (α : Fin (q + 1) → Fin U.m) : Nonempty (U.inter α) := by
  refine ⟨⟨genericPoint X, ?_⟩⟩
  apply (mem_opensInter U.open_ α (genericPoint X)).mpr
  intro i
  exact generic_mem (U.open_ (α i))

/-- The original germ of each ordered face value. -/
def atGeneric (p q : ℕ) (c : cechObj s U.open_ p q)
    (α : Fin (q + 1) → Fin U.m) : deRhamModule k (GenericField s) p :=
  formsToField s (U.inter α) p (c α)

theorem atGeneric_cechDiff (p q : ℕ) (c : cechObj s U.open_ p q)
    (α : Fin (q + 2) → Fin U.m) :
    atGeneric s U p (q + 1) (cechDiff s U.open_ p q c) α =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val •
        atGeneric s U p q c (α ∘ j.succAbove) := by
  change formsToField s (U.inter α) p
    (∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val •
      deRhamSecRes s (opensInter_le_face U.open_ α j) p (c (α ∘ j.succAbove))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, formsToField_restrict]
  rfl

theorem atGeneric_derivative (p q : ℕ) (c : cechObj s U.open_ p q)
    (α : Fin (q + 1) → Fin U.m) :
    atGeneric s U (p + 1) q (cechDeRhamDH s U p q c) α =
      deRhamDiff k (GenericField s) p (atGeneric s U p q c α) :=
  formsToField_diff s (U.inter α) p (c α)

private theorem pair_drop_zero (i j : Fin U.m) :
    (![i,j] : Fin 2 → Fin U.m) ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 => j := by
  funext a
  fin_cases a
  rfl

private theorem pair_drop_one (i j : Fin U.m) :
    (![i,j] : Fin 2 → Fin U.m) ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 => i := by
  funext a
  fin_cases a
  rfl

theorem atGeneric_cechDiff_zero (p : ℕ) (c : cechObj s U.open_ p 0) (i j : Fin U.m) :
    atGeneric s U p 1 (cechDiff s U.open_ p 0 c) ![i,j] =
      atGeneric s U p 0 c (fun _ => j) - atGeneric s U p 0 c (fun _ => i) := by
  rw [atGeneric_cechDiff]
  simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, Nat.zero_add, pow_one, neg_smul, one_smul,
    Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
    pair_drop_zero U i j, pair_drop_one U i j, sub_eq_add_neg]

theorem atGeneric_cocycle_relation (g : cechObj s U.open_ 0 1)
    (hg : cechDiff s U.open_ 0 1 g = 0) (i₀ i j : Fin U.m) :
    atGeneric s U 0 1 g ![i,j] =
      atGeneric s U 0 1 g ![i₀,j] - atGeneric s U 0 1 g ![i₀,i] := by
  have h := atGeneric_cechDiff s U 0 1 g (![i₀,i,j] : Fin 3 → Fin U.m)
  rw [hg] at h
  have h0 : (![i₀,i,j] : Fin 3 → Fin U.m) ∘ (0 : Fin 3).succAbove = ![i,j] := by
    funext a
    fin_cases a <;> rfl
  have h1 : (![i₀,i,j] : Fin 3 → Fin U.m) ∘ (1 : Fin 3).succAbove = ![i₀,j] := by
    funext a
    fin_cases a <;> rfl
  have h2 : (![i₀,i,j] : Fin 3 → Fin U.m) ∘ (2 : Fin 3).succAbove = ![i₀,i] := by
    funext a
    fin_cases a <;> rfl
  have hz : atGeneric s U 0 2 0 (![i₀,i,j] : Fin 3 → Fin U.m) = 0 := map_zero _
  rw [hz] at h
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.zero_add,
    pow_zero, one_smul, pow_one, neg_smul, Fin.sum_univ_zero, add_zero,
    Fin.succ_zero_eq_one, h0, h1, h2] at h
  norm_num only [neg_one_sq, one_smul] at h
  have h2' : (![i₀,i,j] : Fin 3 → Fin U.m) ∘ ((1 : Fin 2).succ).succAbove = ![i₀,i] := h2
  rw [h2'] at h
  apply eq_sub_iff_add_eq.mpr
  apply sub_eq_zero.mp
  calc
    (atGeneric s U 0 1 g ![i,j] + atGeneric s U 0 1 g ![i₀,i]) -
        atGeneric s U 0 1 g ![i₀,j] =
      atGeneric s U 0 1 g ![i,j] + -atGeneric s U 0 1 g ![i₀,j] +
        atGeneric s U 0 1 g ![i₀,i] := by abel
    _ = 0 := by simpa only [add_assoc] using h.symm

section Primitives
variable [CharZero k] [X.IsSeparated]
  [∀ α : Fin 1 → Fin U.m, IsDedekindDomain (Sec s (U.inter α))]
  [∀ α : Fin 1 → Fin U.m, Algebra.FiniteType k (Sec s (U.inter α))]

/-- The closedness equations give a primitive on every chart with the
same specified rational values; the Čech cocycle equation glues them. -/
theorem primitives_glue
    (hA : ∀ α : Fin 1 → Fin U.m, ¬ IsField (Sec s (U.inter α)))
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1)
    (g : cechObj s U.open_ 0 1) (ω : cechObj s U.open_ 1 0)
    (hg : cechDiff s U.open_ 0 1 g = 0)
    (hcompat : cechDeRhamDH s U 0 1 g = cechDiff s U.open_ 1 0 ω)
    (i₀ : Fin U.m) (b : deRhamModule k (GenericField s) 0)
    (hb : deRhamDiff k (GenericField s) 0 b = atGeneric s U 1 0 ω (fun _ => i₀)) :
    ∃ a : cechObj s U.open_ 0 0,
      cechDiff s U.open_ 0 0 a = g ∧ cechDeRhamDH s U 0 0 a = ω := by
  let z (α : Fin 1 → Fin U.m) := b + atGeneric s U 0 1 g ![i₀,α 0]
  have hz (α : Fin 1 → Fin U.m) :
      deRhamDiff k (GenericField s) 0 (z α) = atGeneric s U 1 0 ω α := by
    have h := congrArg (fun c : cechObj s U.open_ 1 1 =>
      atGeneric s U 1 1 c ![i₀,α 0]) hcompat
    rw [atGeneric_derivative, atGeneric_cechDiff_zero] at h
    have hα : (fun _ : Fin 1 => α 0) = α := by
      funext a
      fin_cases a
      rfl
    rw [hα] at h
    dsimp only [z]
    rw [map_add, hb, h]
    abel
  have lifts (α : Fin 1 → Fin U.m) :
      ∃ a : deRhamSec s (U.inter α) 0,
        formsToField s (U.inter α) 0 a = z α ∧
          deRhamDiff k (Sec s (U.inter α)) 0 a = ω α :=
    CycleQ2CurveGenericSections.primitive_lifts s (U.inter α) (U.inter_isAffine α)
      (hA α) hrank (ω α) (z α) (hz α)
  choose a ha hda using lifts
  change cechObj s U.open_ 0 0 at a
  refine ⟨a, ?_, funext hda⟩
  funext α
  apply zeroFormsToField_injective s (U.inter α)
  change atGeneric s U 0 1 (cechDiff s U.open_ 0 0 a) α = atGeneric s U 0 1 g α
  have hα : α = ![α 0,α 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hα, atGeneric_cechDiff_zero]
  have hi : atGeneric s U 0 0 a (fun _ => α 0) = z (fun _ => α 0) := ha _
  have hj : atGeneric s U 0 0 a (fun _ => α 1) = z (fun _ => α 1) := ha _
  rw [hi, hj, atGeneric_cocycle_relation s U g hg i₀ (α 0) (α 1)]
  dsimp only [z]
  abel

/-- A degree-one class in the original total Čech de Rham complex is zero
if its one-form on one chart has a primitive at the actual generic point. -/
theorem class_zero_of_vertex_primitive
    (hA : ∀ α : Fin 1 → Fin U.m, ¬ IsField (Sec s (U.inter α)))
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1)
    (c : (cechDeRhamComplex s U).obj 1)
    (hc : (cechDeRhamComplex s U).d 1 c = 0)
    (i₀ : Fin U.m) (b : deRhamModule k (GenericField s) 0)
    (hb : deRhamDiff k (GenericField s) 0 b =
      atGeneric s U 1 0 (c 1 0 ⟨rfl⟩) (fun _ => i₀)) :
    (cechDeRhamComplex s U).mkH 1 c hc = 0 := by
  let B := cechDeRhamBicomplex s U
  let c' : B.totObj 1 := c
  have hc' : B.totD 1 c' = 0 := hc
  let g : cechObj s U.open_ 0 1 := c' 0 1 ⟨rfl⟩
  let ω : cechObj s U.open_ 1 0 := c' 1 0 ⟨rfl⟩
  have hg : cechDiff s U.open_ 0 1 g = 0 := by
    have h := congrArg (fun z : B.totObj 2 => z 0 2 ⟨rfl⟩) hc'
    change B.totD 1 c' 0 (1 + 1) ⟨rfl⟩ = 0 at h
    rw [KBicomplex.totD_zero_succ] at h
    exact h
  have hcompat : cechDeRhamDH s U 0 1 g = cechDiff s U.open_ 1 0 ω := by
    have h := congrArg (fun z : B.totObj 2 => z 1 1 ⟨rfl⟩) hc'
    change B.totD 1 c' (0 + 1) (0 + 1) ⟨rfl⟩ = 0 at h
    rw [KBicomplex.totD_succ_succ] at h
    change cechDeRhamDH s U 0 1 g + (-1 : ℤ) • cechDiff s U.open_ 1 0 ω = 0 at h
    have hs : cechDeRhamDH s U 0 1 g - cechDiff s U.open_ 1 0 ω = 0 := by
      simpa only [neg_smul, one_smul, sub_eq_add_neg] using h
    exact sub_eq_zero.mp hs
  obtain ⟨a, hδa, hda⟩ := primitives_glue s U hA hrank g ω hg hcompat i₀ b hb
  apply ((cechDeRhamComplex s U).mkH_eq_zero_iff 1 c hc).mpr
  apply ((cechDeRhamComplex s U).mem_boundaries_succ_iff 0 c).mpr
  refine ⟨B.totSingle (by rfl : 0 + 0 = 0) a, ?_⟩
  change B.totD 0 (B.totSingle (by rfl : 0 + 0 = 0) a) = c'
  funext p q h
  have hpq : p + q = 1 := h.down
  have hcases : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [KBicomplex.totD_zero_succ]
    exact hδa
  · rw [KBicomplex.totD_succ_zero]
    exact hda

end Primitives
end CycleQ2CurveCechPrimitiveGluing
end

/-!
## Function-field comparison for an actual open immersion of curves

The original open-immersion section isomorphism identifies source sections
with sections on their image. Composing its inverse with the original germ
gives a map to the target curve's same function field. The comparison with
the native section pullback is proved before passing to exterior forms.

Prepared with OpenAI ChatGPT assistance. Development elaboration and independent
kernel replay are recorded separately from full certificate verification.
-/

noncomputable section
namespace CycleQ2CurveOpenGermComparison

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X]
  (s : X ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ X) [IsOpenImmersion j]

instance imageNonempty (W : Y.Opens) [Nonempty W] : Nonempty (j ''ᵁ W) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  exact ⟨⟨j w.val, ⟨w.val, w.property, rfl⟩⟩⟩

/-- The actual open-immersion section isomorphism with its structural scalars. -/
def imageSections (W : Y.Opens) :
    Sec s (j ''ᵁ W) ≃ₐ[k] Sec (j ≫ s) W :=
  AlgEquiv.ofBijective
    (secPullback (f := j) (sX := j ≫ s) (sY := s) rfl
      (Scheme.Hom.preimage_image_eq j W).ge) (by
        change Function.Bijective (j.appLE (j ''ᵁ W) W (Scheme.Hom.preimage_image_eq j W).ge)
        rw [← Scheme.Hom.appIso_hom']
        exact ConcreteCategory.bijective_of_isIso _)

theorem imageSections_apply (W : Y.Opens) (a : Sec s (j ''ᵁ W)) :
    imageSections s j W a = (j.appIso W).hom a := by
  change j.appLE (j ''ᵁ W) W (Scheme.Hom.preimage_image_eq j W).ge a = _
  rw [← Scheme.Hom.appIso_hom']

theorem imageSections_symm_apply (W : Y.Opens) (a : Sec (j ≫ s) W) :
    (imageSections s j W).symm a = (j.appIso W).inv a := by
  apply (imageSections s j W).injective
  rw [AlgEquiv.apply_symm_apply]
  let a' : Γ(Y,W) := a
  exact ((imageSections_apply s j W ((j.appIso W).inv a')).trans
    (ConcreteCategory.congr_hom (j.appIso W).inv_hom_id a')).symm

/-- Source sections viewed in the same actual function field as target sections. -/
def toTargetField (W : Y.Opens) [Nonempty W] :
    Sec (j ≫ s) W →ₐ[k] GenericField s :=
  (toField s (j ''ᵁ W)).comp (imageSections s j W).symm.toAlgHom

theorem toTargetField_pullback {U : X.Opens} [Nonempty U]
    {W : Y.Opens} [Nonempty W] (h : W ≤ j ⁻¹ᵁ U) :
    (toTargetField s j W).comp
      (secPullback (f := j) (sX := j ≫ s) (sY := s) rfl h) = toField s U := by
  ext a
  change toField s (j ''ᵁ W)
    ((imageSections s j W).symm (secPullback (f := j) rfl h a)) = toField s U a
  rw [imageSections_symm_apply]
  let hWU : j ''ᵁ W ≤ U := (j.image_mono h).trans
    (j.image_preimage_eq_opensRange_inf U ▸ inf_le_right)
  have he : (j.appIso W).inv (j.appLE U W h a) =
      X.presheaf.map (homOfLE hWU).op a :=
    ConcreteCategory.congr_hom (Scheme.Hom.appLE_appIso_inv j h) a
  change X.germToFunctionField (j ''ᵁ W) ((j.appIso W).inv (j.appLE U W h a)) =
    X.germToFunctionField U a
  rw [he]
  exact germ_restrict s hWU a

theorem deRhamMap_pullback {U : X.Opens} [Nonempty U]
    {W : Y.Opens} [Nonempty W] (h : W ≤ j ⁻¹ᵁ U) (p : ℕ)
    (ω : deRhamSec s U p) :
    deRhamMap (toTargetField s j W) p
      (deRhamMap (secPullback (f := j) (sX := j ≫ s) (sY := s) rfl h) p ω) =
        formsToField s U p ω := by
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, toTargetField_pullback]
  rfl

end CycleQ2CurveOpenGermComparison
end

/-!
## Degree-one restriction on the original cover-independent de Rham carrier

This proof restricts an actual total cocycle, reads a boundary on one
nonempty source chart, and glues its generic primitive on the target's
original affine cover. The only chart assumptions are finite-type Dedekind
section rings of dimension one; no cohomological injection is assumed.

Prepared with OpenAI ChatGPT assistance. Development elaboration and independent
kernel replay are recorded separately. The hypotheses must still be instantiated for the
chosen complete parameter curve of the certificate.
-/

noncomputable section
namespace CycleQ2CurveDeRhamOpenInjection

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections
open CycleQ2CurveCechPrimitiveGluing CycleQ2CurveOpenGermComparison
open scoped KaehlerDifferential

variable {k : Type} [Field k] [CharZero k] {X Y : Scheme.{0}}
  [IsIntegral X] [X.IsSeparated] [Y.IsSeparated] [Nonempty Y]
  (s : X ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ X) [IsOpenImmersion j]
  (V : FinAffineCover X)
  [∀ i, Nonempty (V.open_ i)]
  [∀ α : Fin 1 → Fin V.m, IsDedekindDomain (Sec s (V.inter α))]
  [∀ α : Fin 1 → Fin V.m, Algebra.FiniteType k (Sec s (V.inter α))]

theorem pullbackChainMap_one_injective
    (hA : ∀ α : Fin 1 → Fin V.m, ¬ IsField (Sec s (V.inter α)))
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1)
    (U : FinAffineCover Y) (ρ : Fin U.m → Fin V.m)
    (hρ : ∀ i, U.open_ i ≤ j ⁻¹ᵁ V.open_ (ρ i)) :
    Function.Injective ((pullbackChainMap (f := j) (sX := j ≫ s) (sY := s)
      rfl U V ρ hρ).mapH 1) := by
  let f := pullbackChainMap (f := j) (sX := j ≫ s) (sY := s) rfl U V ρ hρ
  let C := cechDeRhamComplex s V
  let D := cechDeRhamComplex (j ≫ s) U
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have hy : y ∈ ⨆ i, U.open_ i := by rw [U.covers]; trivial
  rw [Opens.mem_iSup] at hy
  obtain ⟨i₀, hi₀⟩ := hy
  let α₀ : Fin 1 → Fin U.m := fun _ => i₀
  let W := U.inter α₀
  letI : Nonempty W := ⟨⟨y, (mem_opensInter U.open_ α₀ y).mpr (fun _ => hi₀)⟩⟩
  let hW : W ≤ j ⁻¹ᵁ V.inter (ρ ∘ α₀) := by
    intro z hz
    apply (mem_opensInter V.open_ (ρ ∘ α₀) (j z)).mpr
    intro a
    exact hρ (α₀ a) ((mem_opensInter U.open_ α₀ z).mp hz a)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨⟨c, hc⟩, rfl⟩ := (C.boundariesInCycles 1).mkQ_surjective x
  change C.d 1 c = 0 at hc
  change f.mapH 1 (C.mkH 1 c hc) = 0 at hx
  have hc' : D.d 1 (f.f 1 c) = 0 := by rw [f.comm_apply, hc, map_zero]
  have hx' : D.mkH 1 (f.f 1 c) hc' = 0 := hx
  obtain ⟨a, ha⟩ := (D.mem_boundaries_succ_iff 0 (f.f 1 c)).mp
    ((D.mkH_eq_zero_iff 1 (f.f 1 c) hc').mp hx')
  have hvertex0 := congrArg (fun z : D.obj 1 => z 1 0 ⟨rfl⟩ α₀) ha
  let B := cechDeRhamBicomplex (j ≫ s) U
  let a' : B.totObj 0 := a
  have hd := congrFun (KBicomplex.totD_succ_zero B 0 0 ⟨rfl⟩ a') α₀
  have hvertex := hd.symm.trans hvertex0
  change deRhamDiff k (Sec (j ≫ s) W) 0 (a 0 0 ⟨rfl⟩ α₀) =
    deRhamMap (secPullback (f := j) (sX := j ≫ s) (sY := s) rfl hW) 1
      (c 1 0 ⟨rfl⟩ (ρ ∘ α₀)) at hvertex
  let b := deRhamMap (toTargetField s j W) 0 (a 0 0 ⟨rfl⟩ α₀)
  have hb : deRhamDiff k (GenericField s) 0 b =
      atGeneric s V 1 0 (c 1 0 ⟨rfl⟩) (fun _ => ρ i₀) := by
    dsimp only [b]
    rw [← deRhamMap_diff, hvertex, deRhamMap_pullback]
    rfl
  exact class_zero_of_vertex_primitive s V hA hrank c hc (ρ i₀) b hb

/-- Restriction to a nonempty open is injective in degree one on the
original `H_dR` carrier, under concrete affine curve-ring hypotheses. -/
theorem H_dR_pullback_one_injective
    (hA : ∀ α : Fin 1 → Fin V.m, ¬ IsField (Sec s (V.inter α)))
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1)
    (hY : Nonempty (FinAffineCover Y)) (hX : Nonempty (FinAffineCover X)) :
    Function.Injective
      (H_dR_pullback (f := j) (sX := j ≫ s) (sY := s) rfl hY hX 1) := by
  obtain ⟨U, ρ, hρ⟩ := FinAffineCover.exists_refining_preimage hY j V
  rw [H_dR_pullback_eq_pullbackChainMap rfl hY hX U V ρ hρ 1]
  exact (H_dR_equiv (j ≫ s) hY U 1).injective.comp
    ((pullbackChainMap_one_injective s j V hA hrank U ρ hρ).comp
      (H_dR_equiv s hX V 1).symm.injective)

end CycleQ2CurveDeRhamOpenInjection
end

/-!
## Algebraic chart hypotheses for the actual curve restriction map

A finite-type affine chart with a rank-one generic cotangent space cannot
be a field. The generic rank itself follows from one ordinary affine
cotangent frame, using the original localization map.
-/

noncomputable section
open Module
open scoped KaehlerDifferential

namespace CycleQ2CurveChartAlgebra

variable {k A F : Type} [Field k] [CharZero k] [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.FiniteType k A] [Field F] [Algebra k F]
  [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]

theorem not_isField_of_generic_rank_one
    (hrank : Module.finrank F Ω[F⁄k] = 1) : ¬ IsField A := by
  intro hA
  have hsur : Function.Surjective (IsScalarTower.toAlgHom k A F) :=
    (IsFractionRing.surjective_iff_isField (R := A) (K := F)).mpr hA
  let : Algebra.FiniteType k F := Algebra.FiniteType.of_surjective
    (IsScalarTower.toAlgHom k A F) hsur
  let : Module.Finite k F := finite_of_finite_type_of_isJacobsonRing k F
  let : Algebra.FormallyUnramified k F := Algebra.FormallyUnramified.of_isSeparable k F
  have hz : Module.finrank F Ω[F⁄k] = 0 := Module.finrank_zero_of_subsingleton
  exact Nat.zero_ne_one (hz.symm.trans hrank)

theorem generic_rank_of_basis (n : ℕ) (b : Basis (Fin n) A Ω[A⁄k]) :
    Module.finrank F Ω[F⁄k] = n := by
  let : Module.Free A Ω[A⁄k] := Module.Free.of_basis b
  let : IsLocalizedModule (nonZeroDivisors A) (KaehlerDifferential.map k k A F) :=
    KaehlerDifferential.isLocalizedModule_map _ _ _ (nonZeroDivisors A)
  rw [Module.finrank_of_isLocalizedModule_of_free F
    (nonZeroDivisors A) (KaehlerDifferential.map k k A F), Module.finrank_eq_card_basis b]
  exact Fintype.card_fin n

end CycleQ2CurveChartAlgebra

namespace CycleQ2CurveChartGeometry

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
  (s : X ⟶ Spec (CommRingCat.of k))

local instance sectionDomain (U : X.Opens) [Nonempty U] : IsDomain (Sec s U) :=
  inferInstanceAs (IsDomain Γ(X,U))

local instance sectionFieldAlgebra (U : X.Opens) [Nonempty U] :
    Algebra (Sec s U) (GenericField s) := (toField s U).toRingHom.toAlgebra

local instance sectionFieldTower (U : X.Opens) [Nonempty U] :
    IsScalarTower k (Sec s U) (GenericField s) :=
  IsScalarTower.of_algebraMap_eq fun c => ((toField s U).commutes c).symm

theorem affine_not_isField (U : X.Opens) [Nonempty U]
    [Algebra.FiniteType k (Sec s U)] (hU : IsAffineOpen U)
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1) :
    ¬ IsField (Sec s U) := by
  let : IsFractionRing (Sec s U) (GenericField s) :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  exact CycleQ2CurveChartAlgebra.not_isField_of_generic_rank_one hrank

theorem generic_rank_of_affine_basis (U : X.Opens) [Nonempty U]
    [Algebra.FiniteType k (Sec s U)] (hU : IsAffineOpen U)
    (n : ℕ) (b : Basis (Fin n) (Sec s U) Ω[Sec s U⁄k]) :
    Module.finrank (GenericField s) Ω[GenericField s⁄k] = n := by
  let : IsFractionRing (Sec s U) (GenericField s) :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  exact CycleQ2CurveChartAlgebra.generic_rank_of_basis n b

variable {Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [Nonempty Y]
  (j : Y ⟶ X) [IsOpenImmersion j] (V : FinAffineCover X)
  [∀ i, Nonempty (V.open_ i)]
  [∀ α : Fin 1 → Fin V.m, IsDedekindDomain (Sec s (V.inter α))]
  [∀ α : Fin 1 → Fin V.m, Algebra.FiniteType k (Sec s (V.inter α))]

include V in

/-- The public restriction theorem needs no separate non-field assumption. -/
theorem H_dR_pullback_one_injective
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1)
    (hY : Nonempty (FinAffineCover Y)) (hX : Nonempty (FinAffineCover X)) :
    Function.Injective
      (H_dR_pullback (f := j) (sX := j ≫ s) (sY := s) rfl hY hX 1) := by
  apply CycleQ2CurveDeRhamOpenInjection.H_dR_pullback_one_injective s j V
    (fun α => affine_not_isField s (V.inter α) (V.inter_isAffine α) hrank) hrank hY hX

end CycleQ2CurveChartGeometry
end

/-!
## Concrete normal-curve geometry for degree-one restriction

The actual section rings are normal because their localizations are the
original valuation stalks. Finite type and the original affine dimension
bound then give Dedekind chart rings. Smooth relative dimension one fixes
the generic cotangent rank, using a native standard smooth presentation.

Prepared with OpenAI ChatGPT assistance. Elaboration and independent kernel
replay are recorded separately from full certificate verification.
-/

noncomputable section
namespace CycleQ2CurveNormalGeometry

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Module
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections
open scoped KaehlerDifferential

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
  (s : X ⟶ Spec (CommRingCat.of k))

local instance sectionDomain (U : X.Opens) [Nonempty U] : IsDomain (Sec s U) :=
  inferInstanceAs (IsDomain Γ(X,U))

omit [CharZero k] in
theorem sections_integrallyClosed
    (hstalk : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    IsIntegrallyClosed (Sec s U) := by
  change IsIntegrallyClosed Γ(X,U)
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ hP
  let y : PrimeSpectrum Γ(X,U) := ⟨P, hP.isPrime⟩
  have hy : hU.fromSpec y ∈ U := by
    have h := Set.mem_range_self (f := hU.fromSpec) y
    change hU.fromSpec y ∈ hU.fromSpec.opensRange at h
    rw [hU.opensRange_fromSpec] at h
    exact h
  let R := X.presheaf.stalk (hU.fromSpec y)
  let : ValuationRing R := hstalk (hU.fromSpec y)
  let : IsIntegrallyClosed R :=
    (ValuationRing.integers R (FractionRing R)).isIntegrallyClosed
  let : Algebra Γ(X,U) R :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec y, hy⟩
  let : IsLocalization.AtPrime R P := hU.isLocalization_stalk' y hy
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.ringEquivOfRingEquiv R (Localization.AtPrime P)
      (RingEquiv.refl Γ(X,U)) P.primeCompl.map_id)

omit [CharZero k] [IsIntegral X] in
theorem sections_finiteType [LocallyOfFiniteType s]
    (U : X.Opens) (hU : IsAffineOpen U) : Algebra.FiniteType k (Sec s U) := by
  change (secStrHom s U).FiniteType
  exact (s.finiteType_appLE (isAffineOpen_top _) hU (le_preimage_top s U)).comp
    (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)

theorem sections_dedekind [LocallyOfFiniteType s]
    (hstalk : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (hdim : ∀ U : X.affineOpens, Ring.KrullDimLE 1 Γ(X,U.1))
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    IsDedekindDomain (Sec s U) := by
  let : Algebra.FiniteType k (Sec s U) := sections_finiteType s U hU
  let : IsNoetherianRing (Sec s U) := Algebra.FiniteType.isNoetherianRing k _
  let : IsIntegrallyClosed (Sec s U) := sections_integrallyClosed s hstalk U hU
  let : Ring.KrullDimLE 1 (Sec s U) := hdim ⟨U, hU⟩
  let : Ring.DimensionLEOne (Sec s U) :=
    ⟨fun hP hp => Ideal.IsPrime.isMaximal_of_ne_bot hp hP⟩
  let : IsDedekindRing (Sec s U) :=
    { (inferInstance : IsNoetherianRing (Sec s U)),
      (inferInstance : Ring.DimensionLEOne (Sec s U)),
      (inferInstance : IsIntegrallyClosed (Sec s U)) with }
  infer_instance

omit [CharZero k] in
private theorem exact_basis {A : Type} [CommRing A] [Algebra k A]
    (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n k A] :
    Nonempty (Basis (Fin n) A Ω[A⁄k]) := by
  classical
  obtain ⟨ι, σ, hσ, hι, P, hn⟩ :=
    (inferInstance : Algebra.IsStandardSmoothOfRelativeDimension n k A).out
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  let J := (↥((Set.range P.map)ᶜ : Set ι))
  let : Fintype J := Fintype.ofFinite _
  have hj : Fintype.card J = n := by
    change Fintype.card ((Set.range P.map)ᶜ : Set ι) = n
    rw [Fintype.card_compl_set, Set.card_range_of_injective P.map_inj]
    simpa only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card] using hn
  exact ⟨P.basisKaehler.reindex (Fintype.equivFinOfCardEq hj)⟩

theorem generic_rank_of_smooth (n : ℕ) [SmoothOfRelativeDimension n s] :
    Module.finrank (GenericField s) Ω[GenericField s⁄k] = n := by
  have : Smooth s := SmoothOfRelativeDimension.smooth n s
  obtain ⟨U, _, V, hV, hx, hle, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := n) (f := s) (genericPoint X)
  have hU : U = ⊤ := by
    apply top_unique
    intro y _
    rw [show y = s (genericPoint X) from Subsingleton.elim _ _]
    exact hle hx
  subst U
  let : Nonempty V := ⟨⟨genericPoint X, hx⟩⟩
  let : Algebra.FiniteType k (Sec s V) := sections_finiteType s V hV
  have hIso : RingHom.IsStandardSmoothOfRelativeDimension 0
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom :=
    RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (asIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).commRingCatIsoToRingEquiv
  have hstd : RingHom.IsStandardSmoothOfRelativeDimension n (secStrHom s V) := by
    change RingHom.IsStandardSmoothOfRelativeDimension n
      ((s.appLE ⊤ V hle).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
    simpa only [Nat.add_zero] using hs.comp hIso
  let : Algebra.IsStandardSmoothOfRelativeDimension n k (Sec s V) := hstd.toAlgebra
  obtain ⟨b⟩ := exact_basis (k := k) (A := Sec s V) n
  exact CycleQ2CurveChartGeometry.generic_rank_of_affine_basis s V hV n b

omit [IsIntegral X] in
/-- Empty opens can be removed from the existing finite cover. -/
theorem exists_nonempty_cover (hX : Nonempty (FinAffineCover X)) :
    ∃ V : FinAffineCover X, ∀ i, Nonempty (V.open_ i) := by
  classical
  let U := Classical.choice hX
  let t : Finset (Fin U.m) := Finset.univ.filter fun i => Nonempty (U.open_ i)
  let e : Fin t.card ≃ t :=
    (finCongr (Fintype.card_coe t).symm).trans (Fintype.equivFin t).symm
  let V : FinAffineCover X := {
    m := t.card
    open_ := fun i => U.open_ (e i).1
    isAffine := fun i => U.isAffine (e i).1
    covers := by
      apply le_antisymm le_top
      intro x _
      have hx : x ∈ ⨆ i, U.open_ i := by rw [U.covers]; trivial
      rw [Opens.mem_iSup] at hx ⊢
      obtain ⟨i, hi⟩ := hx
      have hit : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨x, hi⟩⟩⟩
      exact ⟨e.symm ⟨i, hit⟩, by simpa using hi⟩ }
  refine ⟨V, ?_⟩
  intro i
  exact (Finset.mem_filter.mp (e i).2).2

variable {Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [Nonempty Y]
  (j : Y ⟶ X) [IsOpenImmersion j] [SmoothOfRelativeDimension 1 s]

/-- Native valuation stalks and affine dimension suffice for restriction
injectivity on the original public de Rham group. -/
theorem H_dR_pullback_one_injective
    (hstalk : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (hdim : ∀ U : X.affineOpens, Ring.KrullDimLE 1 Γ(X,U.1))
    (hY : Nonempty (FinAffineCover Y)) (hX : Nonempty (FinAffineCover X)) :
    Function.Injective
      (H_dR_pullback (f := j) (sX := j ≫ s) (sY := s) rfl hY hX 1) := by
  have : Smooth s := SmoothOfRelativeDimension.smooth 1 s
  obtain ⟨V, hV⟩ := exists_nonempty_cover (X := X) hX
  let : ∀ i, Nonempty (V.open_ i) := hV
  let : ∀ α : Fin 1 → Fin V.m, IsDedekindDomain (Sec s (V.inter α)) :=
    fun α => sections_dedekind s hstalk hdim (V.inter α) (V.inter_isAffine α)
  let : ∀ α : Fin 1 → Fin V.m, Algebra.FiniteType k (Sec s (V.inter α)) :=
    fun α => sections_finiteType s (V.inter α) (V.inter_isAffine α)
  exact CycleQ2CurveChartGeometry.H_dR_pullback_one_injective s j V
    (generic_rank_of_smooth s 1) hY hX

end CycleQ2CurveNormalGeometry
end
