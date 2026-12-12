import Proposal.CechFixedH3Dimension
import Proposal.GeometricFilteredCup
import Proposal.GeometricSupportedMixedComponent

/-!
# Filtered representatives for the invariant mixed term on an affine base

The fixed structure-sheaf column controls the form-degree-zero obstruction in
degree three. On the other factor, affineness represents degree one by a
global one-form. We use these two facts on the product cover itself.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2AtlasFiltered

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2BicomplexFiniteDiagonal (column Filtered leading_closed remove_exact_leading)
open CycleQ2FixedBicomplexDimension (Morphism FixedColumnH)
open CycleQ2CechFixedH3Dimension (action FixedColumn totalMap_eq)
open CycleQ2FilteredCup (FiltrationTwo)

universe u v
variable {K : Type u} [Field K]

/-- If the fixed part of the zeroth column vanishes in degree three,
subtract a coboundary to eliminate the zero-form part of any fixed class.
The initial cocycle need not be invariant. -/
theorem lift_fixed_three {B : KBicomplex.{u,v} K} (a : Morphism B B)
    [Module.Finite K (FixedColumnH a 0 3)]
    (h₀ : Module.finrank K (FixedColumnH a 0 3) = 0)
    (x : B.tot.H 3) (hx : a.totalMap.mapH 3 x = x) :
    ∃ (v : B.totObj 3) (hv : B.totD 3 v = 0),
      Filtered B 1 v ∧ B.tot.mkH 3 v hv = x := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    let c : B.totObj 3 := z.val
    have hc : B.totD 3 c = 0 := z.property
    have fc : Filtered B 0 c := fun _ _ _ h => (Nat.not_lt_zero _ h).elim
    let e := (column B 0).mkH 3 (c 0 3 ⟨rfl⟩) (leading_closed B 0 3 c hc fc)
    change a.totalMap.mapH 3 (B.tot.mkH 3 c hc) = B.tot.mkH 3 c hc at hx
    erw [KChainMap.mapH_mkH] at hx
    obtain ⟨w, hw⟩ := (B.tot.mem_boundaries_succ_iff 2 _).mp
      ((B.tot.mkH_eq_mkH_iff _ _ _ _ _).mp hx)
    have he : e ∈ FixedColumnH a 0 3 := by
      change (a.columnMap 0).mapH 3 e - e = 0
      apply sub_eq_zero.mpr
      unfold e
      erw [KChainMap.mapH_mkH]
      apply ((column B 0).mkH_eq_mkH_iff _ _ _ _ _).mpr
      apply ((column B 0).mem_boundaries_succ_iff 2 _).mpr
      change B.totD 2 w = a.totalComponent 3 c - c at hw
      have hw' := congrFun (congrFun (congrFun hw 0) (2 + 1)) ⟨rfl⟩
      erw [KBicomplex.totD_zero_succ] at hw'
      exact ⟨w 0 2 ⟨rfl⟩, hw'⟩
    rw [Submodule.finrank_eq_zero.mp h₀] at he
    obtain ⟨b, hb⟩ := ((column B 0).mem_boundaries_succ_iff 2 _).mp
      (((column B 0).mkH_eq_zero_iff _ _ _).mp (show e = 0 from he))
    exact remove_exact_leading B 0 2 c hc fc b hb

section Spatial
variable {Y : Scheme.{u}} [Y.IsSeparated]
    {s : Y ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ Y}
    (hg : g ≫ s = s) (V : FinAffineCover Y)
    (hV : ∀ i, V.open_ i ≤ g ⁻¹ᵁ V.open_ i)
    (hY : Nonempty (FinAffineCover Y))

/-- A representative on the original invariant spatial cover. -/
theorem lift_fixed_spatial [Module.Finite K (FixedColumn hg V hV 0 3)]
    (h₀ : Module.finrank K (FixedColumn hg V hV 0 3) = 0)
    (x : H_dR s hY 3) (hx : H_dR_pullback hg hY hY 3 x = x) :
    ∃ (v : (cechDeRhamBicomplex s V).totObj 3)
      (hv : (cechDeRhamBicomplex s V).totD 3 v = 0),
      Filtered (cechDeRhamBicomplex s V) 1 v ∧
      H_dR_equiv s hY V 3 ((cechDeRhamComplex s V).mkH 3 v hv) = x := by
  let e := H_dR_equiv s hY V 3
  have h : (action hg V hV).totalMap.mapH 3 (e.symm x) = e.symm x := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, totalMap_eq]
    rw [H_dR_pullback_eq_pullbackChainMap hg hY hY V V id hV 3] at hx
    exact hx
  obtain ⟨v, hv, fv, ev⟩ := lift_fixed_three (action hg V hV) h₀ _ h
  exact ⟨v, hv, fv, e.eq_symm_apply.mp ev⟩
end Spatial

section Representatives
variable {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
  {c : X ⟶ Spec (CommRingCat.of K)} {s : Y ⟶ Spec (CommRingCat.of K)}
  (U : FinAffineCover X) (V : FinAffineCover Y)
  (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))

/-- The image on this particular cover of cocycles of filtration at least `p`. -/
def filtration (c : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)
    (hX : Nonempty (FinAffineCover X)) (n p : ℕ) :
    Submodule K (H_dR c hX (Int.ofNat n)) :=
  (CycleQ2BicomplexFiniteDiagonal.cohomGe (cechDeRhamBicomplex c U) n p).map
    (H_dR_equiv c hX U (Int.ofNat n)).toLinearMap

theorem mem_filtration_iff (n p : ℕ) (x : H_dR c hX (Int.ofNat n)) :
    x ∈ filtration c U hX n p ↔
      ∃ (v : (cechDeRhamBicomplex c U).totObj n)
        (hv : (cechDeRhamBicomplex c U).totD n v = 0),
        Filtered (cechDeRhamBicomplex c U) p v ∧
        H_dR_equiv c hX U (Int.ofNat n)
          ((cechDeRhamComplex c U).mkH (Int.ofNat n) v hv) = x := by
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v.val, v.property.1, v.property.2, rfl⟩
  · rintro ⟨v, hv, fv, rfl⟩
    exact ⟨_, ⟨⟨v, hv, fv⟩, rfl⟩, rfl⟩

theorem affine_one [IsAffine X] (x : H_dR c hX 1) :
    x ∈ filtration c U hX 1 1 := by
  obtain ⟨a, rfl⟩ := (H_dR_equiv c hX U 1).surjective x
  obtain ⟨b, rfl⟩ := (cechDeRhamAug_isQuasiIso c U 1).surjective a
  induction b using Submodule.Quotient.induction_on with
  | H z =>
    let m := cechDeRhamAug c U
    have hv : (cechDeRhamComplex c U).d 1 (m.f 1 z.val) = 0 :=
      (m.comm_apply 1 z.val).trans ((congrArg (m.f (1+1)) z.property).trans (map_zero _))
    refine (mem_filtration_iff U hX 1 1 _).mpr ⟨m.f 1 z.val, hv, ?_, rfl⟩
    intro p q h hp
    have hq : q = 1 := by have := h.down; omega
    subst q
    rfl

theorem pullback_mem {f : X ⟶ Y} (hf : f ≫ s = c) (ρ : Fin U.m → Fin V.m)
    (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) (n p : ℕ)
    {y : H_dR s hY (Int.ofNat n)} (hy : y ∈ filtration s V hY n p) :
    H_dR_pullback hf hX hY (Int.ofNat n) y ∈ filtration c U hX n p := by
  obtain ⟨v, hv, fv, rfl⟩ := (mem_filtration_iff V hY n p _).mp hy
  let m := pullbackChainMap hf U V ρ hρ
  have hm : (cechDeRhamComplex c U).d (Int.ofNat n) (m.f (Int.ofNat n) v) = 0 :=
    (m.comm_apply (Int.ofNat n) v).trans
      ((congrArg (m.f (Int.ofNat n + 1)) hv).trans (map_zero _))
  refine (mem_filtration_iff U hX n p _).mpr ⟨m.f (Int.ofNat n) v, hm, ?_, ?_⟩
  · intro a b h ha
    change CycleQ2RelativeHodgePullback.pull hf U.open_ V.open_ ρ hρ a b (v a b h) = 0
    erw [fv _ _ _ ha, map_zero]
  · rw [H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ hρ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl

omit [X.IsSeparated] in
theorem cup_filtered (m n : ℕ) (x : (cechDeRhamBicomplex c U).totObj m)
    (y : (cechDeRhamBicomplex c U).totObj n)
    (fx : Filtered (cechDeRhamBicomplex c U) 1 x)
    (fy : Filtered (cechDeRhamBicomplex c U) 1 y) :
    FiltrationTwo c U (cechCup c U m n x y) := by
  intro p q h hp
  funext α
  unfold cechCup
  erw [LinearMap.mk₂_apply]
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hi
  · by_cases h₀ : i.val < 1
    · rw [fx _ _ _ h₀]
      change (_ : ℤ) • (_ : _ →ₗ[K] _) ((_ : _ →ₗ[K] _)
        (deRhamWedge K _ _ _ ((_ : _ →ₗ[K] _) 0) _)) = 0
      simp only [map_zero, LinearMap.zero_apply, smul_zero]
    · rw [fy _ _ _ (by omega)]
      change (_ : ℤ) • (_ : _ →ₗ[K] _) ((_ : _ →ₗ[K] _)
        (deRhamWedge K _ _ _ _ ((_ : _ →ₗ[K] _) 0))) = 0
      simp only [map_zero, smul_zero]
  · rfl

theorem cup_mem (m n : ℕ) {x : H_dR c hX (Int.ofNat m)} {y : H_dR c hX (Int.ofNat n)}
    (hx : x ∈ filtration c U hX m 1) (hy : y ∈ filtration c U hX n 1) :
    H_dR_cup c hX m n x y ∈ filtration c U hX (m+n) 2 := by
  obtain ⟨v, hv, fv, rfl⟩ := (mem_filtration_iff U hX m 1 _).mp hx
  obtain ⟨w, hw, fw, rfl⟩ := (mem_filtration_iff U hX n 1 _).mp hy
  have ht : (cechDeRhamBicomplex c U).totD (m+n) (cechCup c U m n v w) = 0 := by
    simpa only [hv, hw, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
      using cechCup_totD c U m n v w
  refine (mem_filtration_iff U hX (m+n) 2 _).mpr
    ⟨_, ht, cup_filtered U m n v w fv fw, ?_⟩
  rw [H_dR_cup_eq_cechCupH c hX U m n]
  simp only [LinearEquiv.symm_apply_apply]
  rfl

end Representatives

section Projection
open CycleQ2SupportedFrame
open scoped TensorProduct

variable {k : Type} [Field k] {X Y P : Scheme}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {sP : P ⟶ Spec (CommRingCat.of k)}
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    {g : Y ⟶ Y} (hg : g ≫ sY = sY)

local notation "avg" => orderThreeAverage (H_dR_pullback hg hY hY 3)

/-- Keep precisely the mixed summand paired by the curve-valued trace and
take the Reynolds operator on its spatial factor. -/
def invariantMixed (z : H_dR sP hP 4) : H_dR sP hP 4 :=
  H_dR_kunnethMap D hX hY hP 4
    (HdRTensor.single sX hX sY hY 1 3 ((avg).lTensor (H_dR sX hX 1)
      (HdRTensor.proj sX hX sY hY 1 3 rfl ((H_dR_kunnethEquiv D hX hY hP 4).symm z))))

/-- The projection preserves the entire curve-valued cup trace for any fixed test
and invariant functional. This uses no dimension or smoothness hypotheses. -/
theorem invariantMixed_trace [CharZero k] (z : H_dR sP hP 4)
    (η : H_dR sY hY 3) (hη : H_dR_pullback hg hY hY 3 η = η)
    (tr : H_dR sY hY 6 →ₗ[k] k) (htr : tr.comp (H_dR_pullback hg hY hY 6) = tr) :
    kunnethPushforward D hX hY hP 1 6 tr
      (H_dR_cup sP hP 4 3 (invariantMixed D hX hY hP hg z)
        (H_dR_pullback D.h₂ hP hY 3 η)) =
    kunnethPushforward D hX hY hP 1 6 tr
      (H_dR_cup sP hP 4 3 z (H_dR_pullback D.h₂ hP hY 3 η)) := by
  let pair := tr.comp ((H_dR_cup sY hY 3 3).flip η)
  have he : pair.comp (avg) = pair :=
    LinearMap.ext (averagedPullback_pair sY hY g hg η tr hη htr)
  have hp (a : H_dR sP hP 4) :
      kunnethPushforward D hX hY hP 1 6 tr
        (H_dR_cup sP hP 4 3 a (H_dR_pullback D.h₂ hP hY 3 η)) =
      (TensorProduct.rid k _) (pair.lTensor (H_dR sX hX 1)
        (HdRTensor.proj sX hX sY hY 1 3 rfl ((H_dR_kunnethEquiv D hX hY hP 4).symm a))) := by
    exact kunnethPushforward_cup_pullback_eq D hX hY hP 1 3 3 6 rfl tr a η
  rw [hp, hp, invariantMixed, ← H_dR_kunnethEquiv_apply,
    LinearEquiv.symm_apply_apply, HdRTensor.proj_single_self,
    ← LinearMap.comp_apply (pair.lTensor _) ((avg).lTensor _), ← LinearMap.lTensor_comp, he]

variable [IsAffine X] (U : FinAffineCover X) (V : FinAffineCover Y)
    (hV : ∀ i, V.open_ i ≤ g ⁻¹ᵁ V.open_ i)
    [Module.Finite k (FixedColumn hg V hV 0 3)]
    (h₀ : Module.finrank k (FixedColumn hg V hV 0 3) = 0)
    (hcube : (g ≫ g) ≫ g = 𝟙 Y)

include h₀ hcube in
theorem averaged_tensor_mem (t : H_dR sX hX 1 ⊗[k] H_dR sY hY 3) :
    H_dR_kunnethMap D hX hY hP (1+3)
      (HdRTensor.single sX hX sY hY 1 3 ((avg).lTensor (H_dR sX hX 1) t)) ∈
      filtration sP (D.cover U V) hP 4 2 := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add]; exact Submodule.add_mem _ ha hb
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, H_dR_kunnethMap_single_tmul]
    have hy : (avg) y ∈ filtration sY V hY 3 1 :=
      (mem_filtration_iff V hY 3 1 _).mpr
        (lift_fixed_spatial hg V hV hY h₀ _ (CycleQ2OrderThreeFixedCohomology.average_fixed _
          (cohomologyPullback_cube sY hY g hg hcube 3) y))
    exact cup_mem (D.cover U V) hP 1 3
      (pullback_mem (D.cover U V) U hP hX D.h₁ KProdData.coverFst (D.cover_le_fst U V)
        1 1 (affine_one U hX x))
      (pullback_mem (D.cover U V) V hP hY D.h₂ KProdData.coverSnd (D.cover_le_snd U V)
        3 1 hy)

include h₀ hcube in
theorem invariantMixed_mem (z : H_dR sP hP 4) :
    invariantMixed D hX hY hP hg z ∈ filtration sP (D.cover U V) hP 4 2 :=
  averaged_tensor_mem D hX hY hP hg U V hV h₀ hcube _

end Projection
end CycleQ2AtlasFiltered
end

#print axioms CycleQ2AtlasFiltered.invariantMixed_mem
#print axioms CycleQ2AtlasFiltered.invariantMixed_trace
