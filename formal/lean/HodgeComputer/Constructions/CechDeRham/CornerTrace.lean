import HodgeComputer.Constructions.CechDeRham.CornerSlant
import HodgeComputer.Constructions.CechDeRham.CurveTrace

/-!
# Detecting a pushforward on an affine chart

A trace can be defined on a different model of the second factor. Pull the class back
to that model and at the same time restrict the first factor to an affine chart. On the
one-open cover the chart map is injective in every positive degree. Thus the vanishing
test on the chart is precisely exactness of a single differential form.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [Field K] {X Y P X' Y' P' : Scheme.{u}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)} {sX' : X' ⟶ Spec (CommRingCat.of K)}
  {sY' : Y' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}

/-- A pair of morphisms over the ground field induces a morphism of the two products. -/
def KProdHom.ofPullbacks {f : X' ⟶ X} {g : Y' ⟶ Y}
    (hf : f ≫ sX = sX') (hg : g ≫ sY = sY') :
    KProdHom (KProdData.ofPullback sX' sY') (KProdData.ofPullback sX sY) where
  fX := f
  fY := g
  fP := pullback.lift (pullback.fst sX' sY' ≫ f) (pullback.snd sX' sY' ≫ g)
    (by rw [Category.assoc, Category.assoc, hf, hg, pullback.condition])
  hX := hf
  hY := hg
  hP := by rw [pullback.lift_fst_assoc, Category.assoc, hf]
  h₁ := pullback.lift_fst _ _ _
  h₂ := pullback.lift_snd _ _ _

section Naturality

variable [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
  [X'.IsSeparated] [Y'.IsSeparated] [P'.IsSeparated]
  {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP}
  (F : KProdHom D' D) (hX' : Nonempty (FinAffineCover X'))
  (hY' : Nonempty (FinAffineCover Y')) (hP' : Nonempty (FinAffineCover P'))
  (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
  (hP : Nonempty (FinAffineCover P))

/-- Simultaneous change of both factors. The functional on the source of the pullback
is the composite of pullback in the second factor with the given functional. -/
theorem kunnethPushforward_natural (a d : ℕ)
    (tr : H_dR sY' hY' (Int.ofNat d) →ₗ[K] K) (z : H_dR sP hP (Int.ofNat (a + d))) :
    H_dR_pullback F.hX hX' hX (Int.ofNat a)
        (kunnethPushforward D hX hY hP a d
          (tr.comp (H_dR_pullback F.hY hY' hY (Int.ofNat d))) z) =
      kunnethPushforward D' hX' hY' hP' a d tr
        (H_dR_pullback F.hP hP' hP (Int.ofNat (a + d)) z) := by
  let t := (H_dR_kunnethEquiv D hX hY hP (a + d)).symm z
  have hz : z = H_dR_kunnethMap D hX hY hP (a + d) t :=
    ((H_dR_kunnethEquiv D hX hY hP (a + d)).apply_symm_apply z).symm
  rw [hz, H_dR_kunnethMap_natural_apply F hX' hY' hP' hX hY hP (a + d) t,
    kunnethPushforward_kunnethMap, kunnethPushforward_kunnethMap]
  generalize t a d ⟨rfl⟩ = v
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      LinearMap.comp_apply, map_smul]
  | add _ _ hx hy => simp only [map_add, hx, hy]

omit [X.IsSeparated] [X'.IsSeparated] in
/-- The second projection of a product morphism commutes with pullback. -/
theorem KProdHom.pullback_snd (d : ℤ) :
    (H_dR_pullback F.hP hP' hP d).comp (H_dR_pullback D.h₂ hP hY d) =
      (H_dR_pullback D'.h₂ hP' hY' d).comp (H_dR_pullback F.hY hY' hY d) := by
  rw [← H_dR_pullback_comp, ← H_dR_pullback_comp]
  have hcongr {f g : P' ⟶ Y} (e : f = g) (hf : f ≫ sY = sP') (hg : g ≫ sY = sP') :
      H_dR_pullback hf hP' hY d = H_dR_pullback hg hP' hY d := by
    subst g
    rfl
  exact hcongr F.h₂ _ _

/-- Compute a cup trace after changing the parameter and the spatial model together. -/
theorem kunnethPushforward_natural_cup_snd (a b c d : ℕ) (h : b + c = a + d)
    (tr : H_dR sY' hY' (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sP hP (Int.ofNat b)) (η : H_dR sY hY (Int.ofNat c)) :
    H_dR_pullback F.hX hX' hX (Int.ofNat a)
      (kunnethPushforward D hX hY hP a d
        (tr.comp (H_dR_pullback F.hY hY' hY (Int.ofNat d)))
        (H_dR_cast sP hP (congrArg Int.ofNat h)
          (H_dR_cup sP hP b c z (H_dR_pullback D.h₂ hP hY (Int.ofNat c) η)))) =
    kunnethPushforward D' hX' hY' hP' a d tr
      (H_dR_cast sP' hP' (congrArg Int.ofNat h)
        (H_dR_cup sP' hP' b c (H_dR_pullback F.hP hP' hP (Int.ofNat b) z)
          (H_dR_pullback D'.h₂ hP' hY' (Int.ofNat c)
            (H_dR_pullback F.hY hY' hY (Int.ofNat c) η)))) := by
  have hcast {i j : ℤ} (e : i = j) (u : H_dR sP hP i) :
      H_dR_pullback F.hP hP' hP j (H_dR_cast sP hP e u) =
        H_dR_cast sP' hP' e (H_dR_pullback F.hP hP' hP i u) := by
    subst j
    rw [H_dR_cast_refl, H_dR_cast_refl, LinearEquiv.refl_apply, LinearEquiv.refl_apply]
  have hs := LinearMap.congr_fun (F.pullback_snd hY' hP' hY hP (Int.ofNat c)) η
  simp only [LinearMap.comp_apply] at hs
  rw [kunnethPushforward_natural F hX' hY' hP', hcast, H_dR_pullback_cup, hs]

end Naturality

section Affine

variable [IsAffine X]

/-- On the trivial cover the value of an augmented cocycle modulo exact forms is the
class of the original form. -/
theorem chartClass_ofAffine_aug (a : ℕ) (ω : deRhamSec sX ⊤ a)
    (hω : deRhamDiff K (Sec sX ⊤) a ω = 0) :
    chartClass (sX := sX) (FinAffineCover.ofAffine X) (0 : Fin 1) a
      ((cechDeRhamAug sX (FinAffineCover.ofAffine X)).mapH (Int.ofNat a)
        ((deRhamComplex K (Sec sX ⊤)).mkH (Int.ofNat a) ω hω)) =
      (exactForms K (Sec sX ⊤) a).mkQ ω := by
  let U := FinAffineCover.ofAffine X
  change (exactForms K (Sec sX ⊤) a).mkQ
    (deRhamSecRes sX (le_inter_const U (0 : Fin 1) 0) a
      (deRhamSecRes sX (show U.inter (fun _ : Fin 1 => (0 : Fin 1)) ≤ ⊤ from le_top) a ω)) = _
  rw [deRhamSecRes_comp_apply]
  exact congrArg ((exactForms K (Sec sX ⊤) a).mkQ)
    (LinearMap.congr_fun (deRhamSecRes_id sX ⊤ a) ω)

/-- On an affine scheme the class on its single chart detects cohomology in positive
degree, without any assumption on the vanishing of higher differential forms. -/
theorem chartClass_ofAffine_injective (s : X ⟶ Spec (CommRingCat.of K)) (a : ℕ) :
    Function.Injective (chartClass (sX := s) (FinAffineCover.ofAffine X) (0 : Fin 1) (a + 1)) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro z hz
  obtain ⟨y, rfl⟩ := (cechDeRhamAug_isQuasiIso s (FinAffineCover.ofAffine X)
    (Int.ofNat (a + 1))).surjective z
  induction y using Submodule.Quotient.induction_on with | H w => ?_
  obtain ⟨ω, hω⟩ := w
  have h : (exactForms K (Sec s ⊤) (a + 1)).mkQ ω = 0 :=
    (chartClass_ofAffine_aug (sX := s) (a + 1) ω hω).symm.trans hz
  obtain ⟨η, he⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  have hy : (deRhamComplex K (Sec s ⊤)).mkH (Int.ofNat (a + 1)) ω hω = 0 :=
    (KComplex.mkH_eq_zero_iff _ _ _ _).mpr
      ((KComplex.mem_boundaries_succ_iff _ (Int.ofNat a) _).mpr ⟨η, he⟩)
  exact (congrArg ((cechDeRhamAug s (FinAffineCover.ofAffine X)).mapH (Int.ofNat (a + 1)))
    hy).trans (map_zero _)

end Affine

section Trace

variable [Y.IsSeparated] (D : KProdData sX sY sP) (U : FinAffineCover X)
  (V : FinAffineCover Y) (i : Fin U.m) {p q : ℕ} (τ : CornerFunctional sY V p q K)

/-- Extract an actual form before passage to the quotient by exact forms. This operation
is on the entire coherent row. Changing a de Rham representative may change the result
by an exact form, while changing the row by a Čech coboundary leaves it unchanged. -/
def KProdData.traceRow (a : ℕ) :
    cechObj sP (D.cover U V).open_ (a + (p + 1)) (q + 1) →ₗ[K] deRhamSec sX (U.open_ i) a :=
  (TensorProduct.rid K _).toLinearMap ∘ₗ τ.toLinearMap.lTensor _ ∘ₗ
    tensorComponent a (p + 1) ∘ₗ
      (formsTensorEquiv (D.leftAlg U V i τ.index) (D.rightAlg U V i τ.index)
        (D.leftRight_bijective U V i τ.index) (a + (p + 1))).symm.toLinearMap ∘ₗ
    LinearMap.proj (D.leftTuple U V i τ.index)

/-- The section formula for a decomposed representative. -/
theorem KProdData.traceRow_tensor (a : ℕ)
    (w : cechObj sP (D.cover U V).open_ (a + (p + 1)) (q + 1))
    (t : (tensorBicomplex (deRhamComplex K (Sec sX (U.open_ i)))
      (deRhamComplex K (Sec sY (V.inter τ.index)))).totObj (a + (p + 1)))
    (ht : w (D.leftTuple U V i τ.index) =
      deRhamTensorMapFun K (D.leftAlg U V i τ.index) (D.rightAlg U V i τ.index) _ t) :
    D.traceRow U V i τ a w =
      TensorProduct.rid K _ (τ.toLinearMap.lTensor _ (t a (p + 1) ⟨rfl⟩)) := by
  change TensorProduct.rid K (deRhamSec sX (U.open_ i) a) (τ.toLinearMap.lTensor _
    (tensorComponent a (p + 1) ((formsTensorEquiv (D.leftAlg U V i τ.index)
      (D.rightAlg U V i τ.index) (D.leftRight_bijective U V i τ.index) _).symm
        (w (D.leftTuple U V i τ.index))))) = _
  rw [ht]
  rw [← formsTensorEquiv_apply _ _ (D.leftRight_bijective U V i τ.index),
    LinearEquiv.symm_apply_apply]
  rfl

/-- The restriction to a face contributes zero as a differential form. -/
theorem KProdData.traceRow_boundary (a : ℕ)
    (w : cechObj sP (D.cover U V).open_ (a + (p + 1)) q) :
    D.traceRow U V i τ a (cechDiff sP (D.cover U V).open_ (a + (p + 1)) q w) = 0 := by
  let β := D.leftTuple U V i τ.index
  let T := (TensorProduct.rid K (deRhamSec sX (U.open_ i) a)).toLinearMap ∘ₗ
    τ.toLinearMap.lTensor _ ∘ₗ tensorComponent a (p + 1) ∘ₗ
      (formsTensorEquiv (D.leftAlg U V i τ.index) (D.rightAlg U V i τ.index)
        (D.leftRight_bijective U V i τ.index) (a + (p + 1))).symm.toLinearMap
  change T (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val • deRhamSecRes sP
    (opensInter_le_face (D.cover U V).open_ β k) (a + (p + 1)) (w (β ∘ k.succAbove))) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_zsmul]
  suffices ∀ θ : deRhamSec sP ((D.cover U V).inter (β ∘ k.succAbove)) (a + (p + 1)),
      T (deRhamSecRes sP (opensInter_le_face (D.cover U V).open_ β k) _ θ) = 0 by
    rw [this, smul_zero]
  intro θ
  let γ := τ.index ∘ k.succAbove
  let ρ := secRes sP (opensInter_le_face (D.cover U V).open_ β k)
  let σ := secRes sY (opensInter_le_face V.open_ τ.index k)
  have hf : ρ.comp (D.leftAlg U V i γ) = D.leftAlg U V i τ.index := by
    refine (secRes_comp_secPullback D.h₁ (le_refl (U.open_ i))
      (opensInter_le_face (D.cover U V).open_ β k)
      (D.inter_leftTuple_le_fst U V i τ.index)
      (D.inter_leftTuple_le_fst U V i γ)).trans ?_
    rw [secRes_id, AlgHom.comp_id]
    rfl
  have hg : ρ.comp (D.rightAlg U V i γ) = (D.rightAlg U V i τ.index).comp σ :=
    secRes_comp_secPullback D.h₂ _ _ _ _
  obtain ⟨t, ht⟩ := (formsTensorEquiv (D.leftAlg U V i γ) (D.rightAlg U V i γ)
    (D.leftRight_bijective U V i γ) (a + (p + 1))).surjective θ
  change T (deRhamMap ρ _ θ) = 0
  erw [← ht, formsTensorEquiv_apply, deRhamMap_deRhamTensorMapFun, hf, hg,
    deRhamTensorMapFun_comp_right]
  simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← formsTensorEquiv_apply _ _ (D.leftRight_bijective U V i τ.index),
    LinearEquiv.symm_apply_apply]
  have hτ : τ.toLinearMap ∘ₗ deRhamMap σ (p + 1) = 0 := LinearMap.ext (τ.face k)
  suffices ∀ z : deRhamSec sX (U.open_ i) a ⊗[K] deRhamSec sY (V.inter γ) (p + 1),
      TensorProduct.rid K (deRhamSec sX (U.open_ i) a) (τ.toLinearMap.lTensor _
        ((deRhamMap σ (p + 1)).lTensor _ z)) = 0 from this (t a (p + 1) ⟨rfl⟩)
  intro z
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hτ, LinearMap.lTensor_zero,
    LinearMap.zero_apply, LinearEquiv.map_zero]

variable [X.IsSeparated] [P.IsSeparated] (hX : Nonempty (FinAffineCover X))
  (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))

/-- On a Čech representative only one row contributes. -/
theorem chartClass_pushforward_mkH (a n : ℕ) (h : p + 1 + (q + 1) = n + 1)
    (w : (cechDeRhamBicomplex sP (D.cover U V)).totObj (a + (n + 1)))
    (hw : (cechDeRhamBicomplex sP (D.cover U V)).totD _ w = 0) :
    chartClass U i a ((H_dR_equiv sX hX U (Int.ofNat a)).symm
      (kunnethPushforward D hX hY hP a (n + 1) (τ.onH_dR hY n h)
        (H_dR_equiv sP hP (D.cover U V) _ ((cechDeRhamComplex sP (D.cover U V)).mkH
          (Int.ofNat (a + (n + 1))) w hw)))) =
      (exactForms K _ a).mkQ (D.traceRow U V i τ a (w (a + (p + 1)) (q + 1) ⟨by omega⟩)) := by
  rw [chartClass_kunnethPushforward]
  exact (D.cornerSlant U V i τ a).onH_dR_equiv hP (a + n) (by omega) _

end Trace

end HodgeComputer.CechDeRham
