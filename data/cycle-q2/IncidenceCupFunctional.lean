import Proposal.IncidenceAtlasRefinement
import Proposal.IncidenceLinearSplittings
import HodgeComputer.Constructions.CechDeRham.CornerTrace
import Proposal.GeometricMarkedTimeCohomology

section

/-!
# The coherent coefficient of the incidence cup

The atlas two-form row gives an operator from H¹ of two-forms to H³ of
four-forms. It kills the kernel of restriction to the closed surface.
After descent to the coordinate cover and the section trace, the resulting
linear map takes values in actual one-forms on the affine time scheme.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2LinearRangeDescent (descendRange descendRange_apply_image)

variable {K : Type} [Field K] {X Y P Z : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
  {U : FinAffineCover P}

section Restriction

variable {g : Z ⟶ P} [IsClosedImmersion g] (hg : g ≫ sP = sZ) (U : FinAffineCover P)

local notation "G" => FinAffineCover.pullbackOfAffine U g
  (fun i => IsAffineOpen.preimage (FinAffineCover.isAffine U i) g)
local notation "pull" => cechPullback hg (W := FinAffineCover.open_ U) (V := inverseOpens g U)
  (fun _ => le_rfl) 2

/-- Pullback of the coherent two-form complex to the closed surface. -/
def restrictionChain : KChainMap (cechFormComplex sP U 2) (cechFormComplex sZ (G) 2) where
  f n := match n with
    | Int.ofNat q => (pull) q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext (cechDiff_cechPullback hg (W := U.open_)
        (V := inverseOpens g U) (fun _ ↦ le_rfl) 2 q)
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
      change 0 = (pull) 0 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- Restriction on coherent cohomology. -/
def restriction : H_cech sP U 2 1 →ₗ[K] H_cech sZ (G) 2 1 :=
  (restrictionChain hg U).mapH 1

theorem restriction_apply (y : cechObj sP U.open_ 2 1) (hy : cechDiff sP U.open_ 2 1 y = 0) :
    restriction hg U ((cechFormComplex sP U 2).mkH 1 y hy) = restrictedClass hg U y hy :=
  rfl

/-- The class of a restricted edge, in the actual image of restriction. -/
def restrictedEdge (y : cechObj sP U.open_ 2 1) (hy : cechDiff sP U.open_ 2 1 y = 0) :
    LinearMap.range (restriction hg U) :=
  (restriction hg U).rangeRestrict ((cechFormComplex sP U 2).mkH 1 y hy)

theorem restrictedEdge_val (y : cechObj sP U.open_ 2 1) (hy : cechDiff sP U.open_ 2 1 y = 0) :
    (restrictedEdge hg U y hy).val = restrictedClass hg U y hy := rfl

theorem exists_restrictedEdge (z : LinearMap.range (restriction hg U)) :
    ∃ (y : cechObj sP U.open_ 2 1) (hy : cechDiff sP U.open_ 2 1 y = 0),
      restrictedEdge hg U y hy = z := by
  obtain ⟨x, hx⟩ := z.property
  induction x using Submodule.Quotient.induction_on with
  | H x => exact ⟨x.val, x.property, Subtype.ext hx⟩

end Restriction

section CoherentCup

variable (x : cechObj sP U.open_ 2 2) (hx : cechDiff sP U.open_ 2 2 x = 0)

/-- Cup with a fixed two-form row on the left. -/
def rowProduct (q : ℕ) : cechObj sP U.open_ 2 q →ₗ[K] cechObj sP U.open_ 4 (2 + q) where
  toFun y := cechCupTerm sP U 2 2 2 q x y
  map_add' y z := by
    funext α
    unfold cechCupTerm
    have h (β) : (y + z) β = y β + z β := rfl
    rw [h, map_add, map_add, smul_add]
    rfl
  map_smul' a y := by
    funext α
    unfold cechCupTerm
    have h (β) : (a • y) β = a • y β := rfl
    rw [h, map_smul, ← algebraMap_smul (Sec sP (U.inter α)) a, map_smul, algebraMap_smul,
      smul_comm]
    rfl

include hx in
theorem rowProduct_diff (q : ℕ) (y : cechObj sP U.open_ 2 q) :
    cechDiff sP U.open_ 4 (2 + q) (rowProduct x q y) =
      rowProduct x (q + 1) (cechDiff sP U.open_ 2 q y) := by
  have h := cechDiff_cechCupTerm_of_closed_left sP U x hx y
  rw [show (-1 : ℤ) ^ 2 = 1 by decide, one_zsmul] at h
  exact h

include hx in
theorem rowProduct_closed (y : cechObj sP U.open_ 2 1) (hy : cechDiff sP U.open_ 2 1 y = 0) :
    cechDiff sP U.open_ 4 3 (rowProduct x 1 y) = 0 := by
  erw [rowProduct_diff x hx 1 y, hy, map_zero]

local notation "A" => cechFormComplex sP U 2
local notation "B" => cechFormComplex sP U 4

/-- Passing to coherent classes uses only the Čech differential. -/
def rowProductH : H_cech sP U 2 1 →ₗ[K] H_cech sP U 4 3 :=
  Submodule.mapQ ((A).boundariesInCycles 1) ((B).boundariesInCycles 3)
    ((rowProduct x 1).restrict (p := (A).cycles 1) (q := (B).cycles 3)
      (fun y hy ↦ rowProduct_closed x hx y hy)) (by
      rintro ⟨y, _⟩ h
      obtain ⟨b, hb⟩ := ((A).mem_boundaries_succ_iff 0 y).mp h
      change rowProduct x 1 y ∈ (B).boundaries 3
      apply ((B).mem_boundaries_succ_iff 2 _).mpr
      exact ⟨rowProduct x 0 b, (rowProduct_diff x hx 0 b).trans (congrArg (rowProduct x 1) hb)⟩)

theorem rowProductH_apply (y : cechObj sP U.open_ 2 1) (hy : cechDiff sP U.open_ 2 1 y = 0) :
    rowProductH x hx ((A).mkH 1 y hy) =
      (B).mkH 3 (rowProduct x 1 y) (rowProduct_closed x hx y hy) := rfl

end CoherentCup

section Trace

variable [IsAffine X] [Y.IsSeparated] (D : KProdData sX sY sP)
  (V : FinAffineCover Y) (τ : CornerFunctional sY V 2 2 K)

local notation "C" => FinAffineCover.ofAffine X
local notation "W" => KProdData.cover D (C) V
local notation "B" => cechFormComplex sP (W) 4

/-- The coordinate trace on coherent cohomology takes values in forms,
without dividing by exact forms. -/
def coordinateTrace : H_cech sP (W) 4 3 →ₗ[K] deRhamSec sX ⊤ 1 :=
  ((B).boundariesInCycles 3).liftQ
    ((D.traceRow (C) V (0 : Fin 1) τ 1).comp ((B).cycles 3).subtype) (by
      intro w hw
      obtain ⟨b, hb⟩ := ((B).mem_boundaries_succ_iff 2 w.val).mp hw
      change D.traceRow (C) V (0 : Fin 1) τ 1 w.val = 0
      rw [← hb]
      exact D.traceRow_boundary (C) V (0 : Fin 1) τ 1 b)

theorem coordinateTrace_apply (w : cechObj sP (W).open_ 4 3)
    (hw : cechDiff sP (W).open_ 4 3 w = 0) :
    coordinateTrace D V τ ((B).mkH 3 w hw) = D.traceRow (C) V (0 : Fin 1) τ 1 w :=
  rfl

variable [P.IsSeparated] (ν : Refinement (D.cover (FinAffineCover.ofAffine X) V) U)

/-- Evaluate on an arbitrary refinement of the coordinate cover. -/
def refinedTrace : H_cech sP U 4 3 →ₗ[K] deRhamSec sX ⊤ 1 :=
  (coordinateTrace D V τ).comp (ν.formEquiv sP 4 3).symm.toLinearMap

theorem refinedTrace_apply (z : cechObj sP U.open_ 4 3) (hz : cechDiff sP U.open_ 4 3 z = 0)
    (w : cechObj sP (W).open_ 4 3) (hw : cechDiff sP (W).open_ 4 3 w = 0)
    (b : cechObj sP U.open_ 4 2) (hb : ν.cochainMap 4 3 w - z = cechDiff sP U.open_ 4 2 b) :
    refinedTrace D V τ ν ((cechFormComplex sP U 4).mkH 3 z hz) =
      D.traceRow (C) V (0 : Fin 1) τ 1 w := by
  have eq : ν.formEquiv sP 4 3 ((B).mkH 3 w hw) = (cechFormComplex sP U 4).mkH 3 z hz := by
    apply ((cechFormComplex sP U 4).mkH_eq_mkH_iff _ _ _ _ _).mpr
    exact ((cechFormComplex sP U 4).mem_boundaries_succ_iff 2 _).mpr ⟨b, hb.symm⟩
  rw [← eq, refinedTrace, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact coordinateTrace_apply D V τ w hw

end Trace

section Factor

variable [CharZero K] [P.IsSeparated] [IsLocallyNoetherian P] [Z.IsSeparated]
  (F : Atlas sP) (ρ : Refinement F.V U)
  {g : Z ⟶ P} [IsClosedImmersion g] (hg : g ≫ sP = sZ) (hI : g.ker = F.I)

/-- The atlas two-form row on the chosen refinement. -/
def Atlas.refinedTwo : cechObj sP U.open_ 2 2 := ρ.cochainMap 2 2 F.twoForms

theorem Atlas.refinedTwo_closed : cechDiff sP U.open_ 2 2 (F.refinedTwo ρ) = 0 := by
  rw [refinedTwo, ρ.cochainMap_diff, F.twoForms_closed, map_zero]

include hI in
theorem Atlas.ker_restriction_le :
    LinearMap.ker (restriction hg U) ≤
      LinearMap.ker (rowProductH (F.refinedTwo ρ) (F.refinedTwo_closed ρ)) := by
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    intro he
    obtain ⟨b, hb⟩ := F.cup_boundary_refined hg hI ρ z.val z.property he
    exact ((cechFormComplex sP U 4).mkH_eq_zero_iff _ _ _).mpr
      (((cechFormComplex sP U 4).mem_boundaries_succ_iff 2 _).mpr ⟨b, hb⟩)

/-- The coherent top class depends only on the restricted edge class. -/
def Atlas.restrictedCup :
    LinearMap.range (restriction hg U) →ₗ[K] H_cech sP U 4 3 :=
  descendRange (restriction hg U) (rowProductH (F.refinedTwo ρ) (F.refinedTwo_closed ρ))
    (F.ker_restriction_le ρ hg hI)

theorem Atlas.restrictedCup_apply (y : cechObj sP U.open_ 2 1)
    (hy : cechDiff sP U.open_ 2 1 y = 0) :
    F.restrictedCup ρ hg hI (restrictedEdge hg U y hy) =
      (cechFormComplex sP U 4).mkH 3 (rowProduct (F.refinedTwo ρ) 1 y)
        (rowProduct_closed (F.refinedTwo ρ) (F.refinedTwo_closed ρ) y hy) :=
  descendRange_apply_image _ _ (F.ker_restriction_le ρ hg hI) ((cechFormComplex sP U 2).mkH 1 y hy)

end Factor

section Coefficient

variable [CharZero K] [IsAffine X] [Y.IsSeparated] [P.IsSeparated]
  [IsLocallyNoetherian P] [Z.IsSeparated]
  (F : Atlas sP) (D : KProdData sX sY sP)
  (V : FinAffineCover Y) (τ : CornerFunctional sY V 2 2 K)
  (ν : Refinement (D.cover (FinAffineCover.ofAffine X) V) U) (ρ : Refinement F.V U)
  {g : Z ⟶ P} [IsClosedImmersion g] (hg : g ≫ sP = sZ) (hI : g.ker = F.I)

local notation "C" => FinAffineCover.ofAffine X
local notation "W" => KProdData.cover D (C) V

/-- The normalized incidence coefficient as a functional on the image of
restriction. The codomain consists of one-forms on the affine time scheme. -/
def Atlas.functional :
    LinearMap.range (restriction hg U) →ₗ[K] deRhamSec sX ⊤ 1 :=
  (refinedTrace D V τ ν).comp (F.restrictedCup ρ hg hI)

/-- Any coherent descent of the explicit cup computes the value of the
functional on the restricted edge. -/
theorem Atlas.functional_apply (y : cechObj sP U.open_ 2 1)
    (hy : cechDiff sP U.open_ 2 1 y = 0)
    (w : cechObj sP (W).open_ 4 3) (hw : cechDiff sP (W).open_ 4 3 w = 0)
    (b : cechObj sP U.open_ 4 2)
    (hb : ν.cochainMap 4 3 w - cechCupTerm sP U 2 2 2 1 (ρ.cochainMap 2 2 F.twoForms) y =
      cechDiff sP U.open_ 4 2 b) :
    F.functional D V τ ν ρ hg hI (restrictedEdge hg U y hy) =
      D.traceRow (C) V (0 : Fin 1) τ 1 w := by
  rw [functional, LinearMap.comp_apply, F.restrictedCup_apply]
  exact refinedTrace_apply D V τ ν _ _ w hw b hb

/-- A refinement always admits a coherent descent on the coordinate cover. -/
theorem Atlas.exists_functional_descent (y : cechObj sP U.open_ 2 1)
    (hy : cechDiff sP U.open_ 2 1 y = 0) :
    ∃ w : cechObj sP (W).open_ 4 3, cechDiff sP (W).open_ 4 3 w = 0 ∧
      (∃ b : cechObj sP U.open_ 4 2,
        ν.cochainMap 4 3 w - cechCupTerm sP U 2 2 2 1 (ρ.cochainMap 2 2 F.twoForms) y =
          cechDiff sP U.open_ 4 2 b) ∧
      F.functional D V τ ν ρ hg hI (restrictedEdge hg U y hy) =
        D.traceRow (C) V (0 : Fin 1) τ 1 w := by
  obtain ⟨w, hw, b, hb⟩ := ν.exists_descent sP 4 2 _
    (rowProduct_closed (F.refinedTwo ρ) (F.refinedTwo_closed ρ) y hy)
  exact ⟨w, hw, ⟨b, hb⟩, F.functional_apply D V τ ν ρ hg hI y hy w hw b hb⟩

end Coefficient

end CycleQ2IncidenceSupported
end

end

section

/-!
## Linearity of the coefficient trace over the time chart

The wedge decomposition of forms on a product carries multiplication
by a function pulled back from the first factor to multiplication in
the first tensor component. Applying the spatial functional preserves
this scalar before taking the quotient by exact differentials.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry TensorProduct HodgeComputer.CechDeRham

universe u

section Tensor

variable {K A B C : Type u} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]

private def mulLeft (a : A) (p : ℕ) : Module.End K (deRhamModule K A p) :=
  a • LinearMap.id

private def scaleFirst (a : A) {n : ℕ}
    (t : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n) :
    (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n :=
  fun p q h => (mulLeft a p).rTensor (deRhamModule K B q) (t p q h)

private theorem tensor_left {p q n : ℕ} (a : A) (f : A →ₐ[K] C)
    (T : deRhamModule K A p ⊗[K] deRhamModule K B q →ₗ[K] deRhamModule K C n)
    (z : deRhamModule K A p ⊗[K] deRhamModule K B q)
    (h : ∀ α β, T ((a • α) ⊗ₜ[K] β) = f a • T (α ⊗ₜ[K] β)) :
    T ((mulLeft a p).rTensor (deRhamModule K B q) z) = f a • T z := by
  induction z using TensorProduct.inductionOn with
  | tmul α β =>
    rw [LinearMap.rTensor_tmul]
    exact h α β
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, smul_add]

private theorem scale_wedge (f : A →ₐ[K] C) (g : B →ₐ[K] C) (a : A) (n : ℕ)
    (t : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n) :
    deRhamTensorMapFun K f g n (scaleFirst a t) = f a • deRhamTensorMapFun K f g n t := by
  simp only [deRhamTensorMapFun, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine tensor_left (B := B) (p := p.1) (q := n - p.1) a f _ _ ?_
  intro α β
  simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, deRhamMap_smul]
  apply Subtype.ext
  change (f a • (deRhamMap f p.1 α).1) * (deRhamMap g (n - p.1) β).1 =
    f a • ((deRhamMap f p.1 α).1 * (deRhamMap g (n - p.1) β).1)
  rw [smul_mul_assoc]

private theorem scale_contract (a : A) (p q : ℕ) (τ : deRhamModule K B q →ₗ[K] K)
    (v : deRhamModule K A p ⊗[K] deRhamModule K B q) :
    TensorProduct.rid K _ (τ.lTensor _ ((mulLeft a p).rTensor _ v)) =
      a • TensorProduct.rid K _ (τ.lTensor _ v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      mulLeft, LinearMap.smul_apply, LinearMap.id_apply]
    exact smul_comm _ _ _
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

end Tensor

variable {K : Type u} [Field K] {X Y P : Scheme.{u}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)} [Y.IsSeparated]
  (D : KProdData sX sY sP)

theorem traceRow_smul_chart (U : FinAffineCover X) (V : FinAffineCover Y)
    (i : Fin U.m) {p q : ℕ} (τ : CornerFunctional sY V p q K) (n : ℕ) (a : Sec sX (U.open_ i))
    (w w' : cechObj sP (D.cover U V).open_ (n + (p + 1)) (q + 1))
    (h : w' (D.leftTuple U V i τ.index) =
      D.leftAlg U V i τ.index a • w (D.leftTuple U V i τ.index)) :
    D.traceRow U V i τ n w' = a • D.traceRow U V i τ n w := by
  obtain ⟨t, ht⟩ := (formsTensorEquiv (D.leftAlg U V i τ.index) (D.rightAlg U V i τ.index)
    (D.leftRight_bijective U V i τ.index) (n + (p + 1))).surjective (w (D.leftTuple U V i τ.index))
  rw [formsTensorEquiv_apply] at ht
  rw [D.traceRow_tensor U V i τ n w t ht.symm, D.traceRow_tensor U V i τ n w' (scaleFirst a t)]
  · exact scale_contract a n _ τ.toLinearMap (t n _ ⟨rfl⟩)
  · rw [h, ← ht, scale_wedge]

theorem traceRow_smul [IsAffine X] (V : FinAffineCover Y) (τ : CornerFunctional sY V 2 2 K)
    (a : Sec sX ⊤) (w w' : cechObj sP (D.cover (FinAffineCover.ofAffine X) V).open_ 4 3)
    (h : w' (D.leftTuple (FinAffineCover.ofAffine X) V (0 : Fin 1) τ.index) =
      D.leftAlg (FinAffineCover.ofAffine X) V (0 : Fin 1) τ.index a •
        w (D.leftTuple (FinAffineCover.ofAffine X) V (0 : Fin 1) τ.index)) :
    D.traceRow (FinAffineCover.ofAffine X) V (0 : Fin 1) τ 1 w' =
      a • (show deRhamSec sX ⊤ 1 from D.traceRow (FinAffineCover.ofAffine X) V (0 : Fin 1) τ 1 w) :=
  traceRow_smul_chart D (FinAffineCover.ofAffine X) V (0 : Fin 1) τ 1 a w w' h

end CycleQ2IncidenceSupported
end

#print axioms CycleQ2IncidenceSupported.traceRow_smul

end

section

/-!
## Linearity of the incidence coefficient over the time scheme

Multiplication by a function on the time scheme commutes with restriction,
the Čech differential and change of cover. It therefore acts on the
restriction image. Since the trace reads a coherent row, it commutes
with this action on the nose.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X Y P Z : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}

section Action

variable {f : P ⟶ X} (hf : f ≫ sX = sP) (U : FinAffineCover P)
  (a : Sec sX ⊤) (p q : ℕ)

/-- Multiplication by a pulled-back time function on each overlap. -/
def timeRow : Module.End K (cechObj sP U.open_ p q) where
  toFun y α := secPullback hf (le_preimage_top f (U.inter α)) a • y α
  map_add' y z := by
    funext α
    exact smul_add (secPullback hf (le_preimage_top f (U.inter α)) a) (y α) (z α)
  map_smul' c y := by
    funext α
    exact smul_comm (secPullback hf (le_preimage_top f (U.inter α)) a) c (y α)

theorem timeRow_apply (y : cechObj sP U.open_ p q) (α : Fin (q + 1) → Fin U.m) :
    timeRow hf U a p q y α = secPullback hf (le_preimage_top f (U.inter α)) a • y α := rfl

theorem time_res {O T : P.Opens} (h : T ≤ O) (y : deRhamSec sP O p) :
    deRhamSecRes sP h p (secPullback hf (le_preimage_top f O) a • y) =
      secPullback hf (le_preimage_top f T) a • deRhamSecRes sP h p y := by
  have e := secRes_comp_secPullback hf (le_refl ⊤) h
    (le_preimage_top f T) (le_preimage_top f O)
  rw [secRes_id, AlgHom.comp_id] at e
  rw [deRhamSecRes_smul]
  exact congrArg (fun c ↦ c • deRhamSecRes sP h p y) (AlgHom.congr_fun e a)

theorem timeRow_diff (y : cechObj sP U.open_ p q) :
    cechDiff sP U.open_ p q (timeRow hf U a p q y) =
      timeRow hf U a p (q + 1) (cechDiff sP U.open_ p q y) := by
  funext α
  change (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • deRhamSecRes sP (opensInter_le_face U.open_ α i)
    p (timeRow hf U a p q y (α ∘ i.succAbove))) =
    secPullback hf (le_preimage_top f (U.inter α)) a •
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • deRhamSecRes sP (opensInter_le_face U.open_ α i)
        p (y (α ∘ i.succAbove))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [timeRow_apply, time_res, smul_comm]

theorem timeRow_closed (y : cechObj sP U.open_ p q) (hy : cechDiff sP U.open_ p q y = 0) :
    cechDiff sP U.open_ p q (timeRow hf U a p q y) = 0 := by
  rw [timeRow_diff, hy, map_zero]

theorem timeRow_refine {W : FinAffineCover P} (ρ : Refinement U W)
    (y : cechObj sP U.open_ p q) :
    ρ.cochainMap p q (timeRow hf U a p q y) =
      timeRow hf W a p q (ρ.cochainMap p q y) := by
  funext α
  exact time_res hf a p (ρ.inter_le α) (y (ρ.index ∘ α))

theorem timeRow_cup (x : cechObj sP U.open_ 2 2) (y : cechObj sP U.open_ 2 1) :
    cechCupTerm sP U 2 2 2 1 x (timeRow hf U a 2 1 y) =
      timeRow hf U a 4 3 (cechCupTerm sP U 2 2 2 1 x y) := by
  funext α
  rw [timeRow_apply]
  unfold cechCupTerm
  rw [timeRow_apply, time_res, map_smul, smul_comm]

/-- The coherent action is induced by multiplication of cochains. -/
def timeChain : KChainMap (cechFormComplex sP U p) (cechFormComplex sP U p) where
  f n := match n with
    | Int.ofNat q => timeRow hf U a p q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext (timeRow_diff hf U a p q)
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
      change 0 = timeRow hf U a p 0 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

def timeH : Module.End K (H_cech sP U p q) := (timeChain hf U a p).mapH (Int.ofNat q)

theorem timeH_apply (y : cechObj sP U.open_ p q) (hy : cechDiff sP U.open_ p q y = 0) :
    timeH hf U a p q ((cechFormComplex sP U p).mkH (Int.ofNat q) y hy) =
      (cechFormComplex sP U p).mkH (Int.ofNat q) _ (timeRow_closed hf U a p q y hy) := rfl

end Action

section Ring

private def actionOnCohomology {R : Type} [CommRing R] (C : KComplex.{0, 0} K)
    (n : ℤ) (φ : R → KChainMap C C)
    (h₀ : (φ 0).f n = 0) (h₁ : (φ 1).f n = LinearMap.id)
    (hadd : ∀ a b, (φ (a + b)).f n = (φ a).f n + (φ b).f n)
    (hmul : ∀ a b, (φ (a * b)).f n = ((φ a).f n).comp ((φ b).f n)) :
    R →+* Module.End K (C.H n) where
  toFun a := (φ a).mapH n
  map_zero' := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      have e : (φ 0).f n z.val = 0 := by rw [h₀]; rfl
      have hc : (φ 0).f n z.val ∈ C.cycles n := by rw [e]; exact Submodule.zero_mem _
      exact congrArg (C.boundariesInCycles n).mkQ
        (show (⟨_, hc⟩ : C.cycles n) = 0 from Subtype.ext e)
  map_one' := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      have e : (φ 1).f n z.val = z.val := by rw [h₁]; rfl
      have hc : (φ 1).f n z.val ∈ C.cycles n := e.symm ▸ z.property
      exact congrArg (C.boundariesInCycles n).mkQ
        (show (⟨_, hc⟩ : C.cycles n) = z from Subtype.ext e)
  map_add' a b := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      have closed (c) : (φ c).f n z.val ∈ C.cycles n := by
        apply LinearMap.mem_ker.mpr
        rw [KChainMap.comm_apply,
          show C.d n z.val = 0 from z.property, map_zero]
      exact congrArg (C.boundariesInCycles n).mkQ
        (show (⟨_, closed (a + b)⟩ : C.cycles n) = ⟨_, closed a⟩ + ⟨_, closed b⟩ from
          Subtype.ext (LinearMap.congr_fun (hadd a b) z.val))
  map_mul' a b := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      have hc (ψ : KChainMap C C) : ψ.f n z.val ∈ C.cycles n := by
        apply LinearMap.mem_ker.mpr
        rw [KChainMap.comm_apply,
          show C.d n z.val = 0 from z.property, map_zero]
      exact congrArg (C.boundariesInCycles n).mkQ
        (show (⟨_, hc (φ (a * b))⟩ : C.cycles n) = ⟨_, hc ((φ a).comp (φ b))⟩ from
          Subtype.ext (LinearMap.congr_fun (hmul a b) z.val))

variable {f : P ⟶ X} (hf : f ≫ sX = sP) (U : FinAffineCover P) (p q : ℕ)

/-- The action of time functions on coherent cohomology in every bidegree. -/
def timeRing : Sec sX ⊤ →+* Module.End K (H_cech sP U p q) :=
  actionOnCohomology (cechFormComplex sP U p) (Int.ofNat q) (fun a ↦ timeChain hf U a p)
    (by
      refine LinearMap.ext fun z ↦ ?_
      funext α
      change secPullback hf (le_preimage_top f (U.inter α)) 0 • z α = 0
      rw [map_zero, zero_smul])
    (by
      refine LinearMap.ext fun z ↦ ?_
      funext α
      change secPullback hf (le_preimage_top f (U.inter α)) 1 • z α = z α
      rw [map_one, one_smul])
    (by
      intro a b
      refine LinearMap.ext fun z ↦ ?_
      funext α
      let c := secPullback hf (le_preimage_top f (U.inter α))
      change c (a + b) • z α = c a • z α + c b • z α
      rw [map_add, add_smul])
    (by
      intro a b
      refine LinearMap.ext fun z ↦ ?_
      funext α
      let c := secPullback hf (le_preimage_top f (U.inter α))
      change c (a * b) • z α = c a • c b • z α
      rw [map_mul, mul_smul])

end Ring

section Restriction

variable {f : P ⟶ X} (hf : f ≫ sX = sP) {g : Z ⟶ P} (hg : g ≫ sP = sZ)
  (U : FinAffineCover P) (a : Sec sX ⊤)

include hf hg in
theorem restrictedTime : (g ≫ f) ≫ sX = sZ := by rw [Category.assoc, hf, hg]

private theorem time_comp {O : P.Opens} {T : Z.Opens} (h : T ≤ g ⁻¹ᵁ O) :
    secPullback hg h (secPullback hf (le_preimage_top f O) a) =
      secPullback (restrictedTime hf hg) (le_preimage_top (g ≫ f) T) a := by
  change (f.appLE _ _ _ ≫ g.appLE _ _ _).hom a = ((g ≫ f).appLE _ _ _).hom a
  rw [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE,
    ← Category.assoc, ← Scheme.Hom.comp_app]
  rfl

variable [IsClosedImmersion g]

local notation "G" => FinAffineCover.pullbackOfAffine U g
  (fun i => IsAffineOpen.preimage (FinAffineCover.isAffine U i) g)
local notation "pull" => cechPullback hg (W := FinAffineCover.open_ U) (V := inverseOpens g U)
  (fun _ => le_rfl) 2 1

/-- Multiplying an ambient edge and then restricting agrees with
multiplication by the same function on the closed surface. -/
theorem timeRow_restrict (y : cechObj sP U.open_ 2 1) :
    (pull) (timeRow hf U a 2 1 y) = timeRow (restrictedTime hf hg) (G) a 2 1 ((pull) y) := by
  funext α
  have h := opensInter_preimage_le g (V := inverseOpens g U) (W := U.open_)
    (fun _ ↦ le_rfl) α
  exact (deRhamMap_smul (secPullback hg h) 2 (secPullback hf (le_preimage_top f (U.inter α)) a)
    (y α)).trans (congrArg (fun r ↦ r • deRhamMap (secPullback hg h) 2 (y α))
      (time_comp hf hg a h))

theorem time_restrictedClass (y : cechObj sP U.open_ 2 1) (hy : cechDiff sP U.open_ 2 1 y = 0) :
    timeRing (restrictedTime hf hg) (G) 2 1 a (restrictedClass hg U y hy) =
      restrictedClass hg U (timeRow hf U a 2 1 y) (timeRow_closed hf U a 2 1 y hy) := by
  let C := cechFormComplex sZ (G) 2
  have e {u v : C.obj 1} (hu : C.d 1 u = 0) (hv : C.d 1 v = 0) (h : u = v) :
      C.mkH 1 u hu = C.mkH 1 v hv := by subst v; rfl
  exact e (timeRow_closed (restrictedTime hf hg) (G) a 2 1 _ (pull_one_closed hg U 2 y hy))
    (pull_one_closed hg U 2 _ (timeRow_closed hf U a 2 1 y hy))
    (timeRow_restrict hf hg U a y).symm

private def restrictAction {R M : Type} [CommRing R] [AddCommGroup M] [Module K M]
    (T : R →+* Module.End K M) (S : Submodule K M)
    (h : ∀ a x, x ∈ S → T a x ∈ S) : R →+* Module.End K S where
  toFun a := (T a).restrict (h a)
  map_zero' := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (map_zero T) x.val)
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (map_one T) x.val)
  map_add' a b := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (map_add T a b) x.val)
  map_mul' a b := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (map_mul T a b) x.val)

/-- The restriction image is stable under multiplication by time functions. -/
def imageRing : Sec sX ⊤ →+* Module.End K (LinearMap.range (restriction hg U)) :=
  restrictAction (timeRing (restrictedTime hf hg) (G) 2 1) (LinearMap.range (restriction hg U)) (by
    intro c x hx
    obtain ⟨y, hy, he⟩ := exists_restrictedEdge hg U ⟨x, hx⟩
    have e : restrictedClass hg U y hy = x := congrArg Subtype.val he
    rw [← e, time_restrictedClass]
    exact (restrictedEdge hg U (timeRow hf U c 2 1 y) (timeRow_closed hf U c 2 1 y hy)).property)

/-- The module structure used for comparison with a relative trace. -/
abbrev timeModule : Module (Sec sX ⊤) (LinearMap.range (restriction hg U)) :=
  Module.compHom _ (imageRing hf hg U)

theorem timeModule_smul (y : cechObj sP U.open_ 2 1) (hy : cechDiff sP U.open_ 2 1 y = 0) :
    letI := timeModule hf hg U
    a • restrictedEdge hg U y hy =
      restrictedEdge hg U (timeRow hf U a 2 1 y) (timeRow_closed hf U a 2 1 y hy) :=
  Subtype.ext (time_restrictedClass hf hg U a y hy)

end Restriction

section Coefficient

variable [CharZero K] [IsAffine X] [Y.IsSeparated] [P.IsSeparated]
  [IsLocallyNoetherian P] [Z.IsSeparated]
  (F : Atlas sP) (D : KProdData sX sY sP)
  (V : FinAffineCover Y) (τ : CornerFunctional sY V 2 2 K)
  {U : FinAffineCover P} (ν : Refinement (D.cover (FinAffineCover.ofAffine X) V) U)
  (ρ : Refinement F.V U)
  {g : Z ⟶ P} [IsClosedImmersion g] (hg : g ≫ sP = sZ) (hI : g.ker = F.I)

local notation "W" => KProdData.cover D (FinAffineCover.ofAffine X) V

/-- The actual coefficient, computed before dividing by exact forms, is
linear over the ring of time functions. -/
theorem Atlas.functional_smul (a : Sec sX ⊤) (z : LinearMap.range (restriction hg U)) :
    letI := timeModule D.h₁ hg U
    F.functional D V τ ν ρ hg hI (a • z) = a • F.functional D V τ ν ρ hg hI z := by
  let := timeModule D.h₁ hg U
  obtain ⟨y, hy, rfl⟩ := exists_restrictedEdge hg U z
  obtain ⟨w, hw, ⟨b, hb⟩, eq⟩ := F.exists_functional_descent D V τ ν ρ hg hI y hy
  have h : ν.cochainMap 4 3 (timeRow D.h₁ (W) a 4 3 w) -
      cechCupTerm sP U 2 2 2 1 (ρ.cochainMap 2 2 F.twoForms) (timeRow D.h₁ U a 2 1 y) =
      cechDiff sP U.open_ 4 2 (timeRow D.h₁ U a 4 2 b) := by
    rw [timeRow_refine, timeRow_cup, ← map_sub, hb, timeRow_diff]
  rw [timeModule_smul D.h₁ hg U a y hy,
    F.functional_apply D V τ ν ρ hg hI _ _ _ (timeRow_closed D.h₁ (W) a 4 3 w hw) _ h, eq]
  exact traceRow_smul D V τ a w _ rfl

/-- The linear map on the restriction image over the affine parameter ring. -/
def Atlas.functionalTime :
    letI := timeModule D.h₁ hg U
    LinearMap.range (restriction hg U) →ₗ[Sec sX ⊤] deRhamSec sX ⊤ 1 :=
  letI := timeModule D.h₁ hg U
  { toFun := F.functional D V τ ν ρ hg hI
    map_add' := map_add _
    map_smul' := F.functional_smul D V τ ν ρ hg hI }

/-- For a cyclic restriction image it suffices to compare one chosen class
to identify a relative pencil trace on the entire image. -/
theorem Atlas.functional_eq_of_generator :
    letI := timeModule D.h₁ hg U
    ∀ (T : LinearMap.range (restriction hg U) →ₗ[Sec sX ⊤] deRhamSec sX ⊤ 1)
      (e : LinearMap.range (restriction hg U)),
      (∀ x : LinearMap.range (restriction hg U), ∃ a : Sec sX ⊤, a • e = x) →
      F.functional D V τ ν ρ hg hI e = T e →
      F.functionalTime D V τ ν ρ hg hI = T := by
  let := timeModule D.h₁ hg U
  intro T e he h
  have h' : F.functionalTime D V τ ν ρ hg hI e = T e := h
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := he x
  rw [map_smul, map_smul, h']

end Coefficient

end CycleQ2IncidenceSupported
end

end

section

/-!
## Coherent coefficients on individual time charts

For any finite affine cover of the time scheme one obtains a regular
form on every chart directly from the image of surface restriction.
The action of a global function on these forms uses its restrictions
to the respective time charts.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X Y P Z : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
  {U : FinAffineCover P}

section Trace

variable [Y.IsSeparated] (D : KProdData sX sY sP)
  (C : FinAffineCover X) (V : FinAffineCover Y) (i : Fin C.m) (τ : CornerFunctional sY V 2 2 K)

local notation "W" => KProdData.cover D C V
local notation "B" => cechFormComplex sP (W) 4

/-- The coordinate trace on coherent cohomology takes values in forms,
without dividing by exact forms. -/
def coordinateTraceAt : H_cech sP (W) 4 3 →ₗ[K] deRhamSec sX (C.open_ i) 1 :=
  ((B).boundariesInCycles 3).liftQ
    ((D.traceRow C V i τ 1).comp ((B).cycles 3).subtype) (by
      intro w hw
      obtain ⟨b, hb⟩ := ((B).mem_boundaries_succ_iff 2 w.val).mp hw
      change D.traceRow C V i τ 1 w.val = 0
      rw [← hb]
      exact D.traceRow_boundary C V i τ 1 b)

theorem coordinateTraceAt_apply (w : cechObj sP (W).open_ 4 3)
    (hw : cechDiff sP (W).open_ 4 3 w = 0) :
    coordinateTraceAt D C V i τ ((B).mkH 3 w hw) = D.traceRow C V i τ 1 w :=
  rfl

variable [P.IsSeparated] (ν : Refinement (D.cover C V) U)

/-- Evaluate on an arbitrary refinement of the coordinate cover. -/
def refinedTraceAt : H_cech sP U 4 3 →ₗ[K] deRhamSec sX (C.open_ i) 1 :=
  (coordinateTraceAt D C V i τ).comp (ν.formEquiv sP 4 3).symm.toLinearMap

theorem refinedTraceAt_apply (z : cechObj sP U.open_ 4 3) (hz : cechDiff sP U.open_ 4 3 z = 0)
    (w : cechObj sP (W).open_ 4 3) (hw : cechDiff sP (W).open_ 4 3 w = 0)
    (b : cechObj sP U.open_ 4 2) (hb : ν.cochainMap 4 3 w - z = cechDiff sP U.open_ 4 2 b) :
    refinedTraceAt D C V i τ ν ((cechFormComplex sP U 4).mkH 3 z hz) =
      D.traceRow C V i τ 1 w := by
  have eq : ν.formEquiv sP 4 3 ((B).mkH 3 w hw) = (cechFormComplex sP U 4).mkH 3 z hz := by
    apply ((cechFormComplex sP U 4).mkH_eq_mkH_iff _ _ _ _ _).mpr
    exact ((cechFormComplex sP U 4).mem_boundaries_succ_iff 2 _).mpr ⟨b, hb.symm⟩
  rw [← eq, refinedTraceAt, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact coordinateTraceAt_apply D C V i τ w hw

end Trace

section Coefficient

variable [CharZero K] [Y.IsSeparated] [P.IsSeparated]
  [IsLocallyNoetherian P] [Z.IsSeparated]
  (F : Atlas sP) (D : KProdData sX sY sP)
  (C : FinAffineCover X) (V : FinAffineCover Y) (i : Fin C.m) (τ : CornerFunctional sY V 2 2 K)
  (ν : Refinement (D.cover C V) U) (ρ : Refinement F.V U)
  {g : Z ⟶ P} [IsClosedImmersion g] (hg : g ≫ sP = sZ) (hI : g.ker = F.I)

local notation "W" => KProdData.cover D C V

/-- The normalized incidence coefficient as a functional on the image of
restriction. The codomain consists of one-forms on the selected time chart. -/
def Atlas.functionalAt :
    LinearMap.range (restriction hg U) →ₗ[K] deRhamSec sX (C.open_ i) 1 :=
  (refinedTraceAt D C V i τ ν).comp (F.restrictedCup ρ hg hI)

/-- Any coherent descent of the explicit cup computes the value of the
functional on the restricted edge. -/
theorem Atlas.functionalAt_apply (y : cechObj sP U.open_ 2 1)
    (hy : cechDiff sP U.open_ 2 1 y = 0)
    (w : cechObj sP (W).open_ 4 3) (hw : cechDiff sP (W).open_ 4 3 w = 0)
    (b : cechObj sP U.open_ 4 2)
    (hb : ν.cochainMap 4 3 w - cechCupTerm sP U 2 2 2 1 (ρ.cochainMap 2 2 F.twoForms) y =
      cechDiff sP U.open_ 4 2 b) :
    F.functionalAt D C V i τ ν ρ hg hI (restrictedEdge hg U y hy) =
      D.traceRow C V i τ 1 w := by
  rw [functionalAt, LinearMap.comp_apply, F.restrictedCup_apply]
  exact refinedTraceAt_apply D C V i τ ν _ _ w hw b hb

/-- The coefficient on the chart is linear for global time functions,
acting through their restrictions to that chart. -/
theorem Atlas.functionalAt_smul (a : Sec sX ⊤) (z : LinearMap.range (restriction hg U)) :
    letI := timeModule D.h₁ hg U
    F.functionalAt D C V i τ ν ρ hg hI (a • z) =
      secRes sX (le_top : C.open_ i ≤ ⊤) a • F.functionalAt D C V i τ ν ρ hg hI z := by
  let := timeModule D.h₁ hg U
  obtain ⟨y, hy, rfl⟩ := exists_restrictedEdge hg U z
  obtain ⟨w, hw, b, hb⟩ := ν.exists_descent sP 4 2 _
    (rowProduct_closed (F.refinedTwo ρ) (F.refinedTwo_closed ρ) y hy)
  have eq := F.functionalAt_apply D C V i τ ν ρ hg hI y hy w hw b hb
  change ν.cochainMap 4 3 w - cechCupTerm sP U 2 2 2 1 (ρ.cochainMap 2 2 F.twoForms) y =
    cechDiff sP U.open_ 4 2 b at hb
  have h : ν.cochainMap 4 3 (timeRow D.h₁ (W) a 4 3 w) -
      cechCupTerm sP U 2 2 2 1 (ρ.cochainMap 2 2 F.twoForms) (timeRow D.h₁ U a 2 1 y) =
      cechDiff sP U.open_ 4 2 (timeRow D.h₁ U a 4 2 b) := by
    rw [timeRow_refine, timeRow_cup, ← map_sub, hb, timeRow_diff]
  rw [timeModule_smul D.h₁ hg U a y hy,
    F.functionalAt_apply D C V i τ ν ρ hg hI _ _ _ (timeRow_closed D.h₁ (W) a 4 3 w hw) _ h, eq]
  apply traceRow_smul_chart
  have hsec := secRes_comp_secPullback D.h₁ (le_top : C.open_ i ≤ ⊤)
    (le_refl ((W).inter (D.leftTuple C V i τ.index)))
    (D.inter_leftTuple_le_fst C V i τ.index) (le_preimage_top D.π₁ _)
  rw [secRes_id, AlgHom.id_comp] at hsec
  exact congrArg (fun c ↦ c • w (D.leftTuple C V i τ.index)) (AlgHom.congr_fun hsec a)

end Coefficient

end CycleQ2IncidenceSupported
end

end

section

/-!
## The chartwise incidence functional on the generic fibre

A relation on the generic fibre can first be cleared of denominators
and then lifted to the original restriction image up to torsion. The
trace lands in rational one-forms, so both factors cancel. In particular,
a generic generator suffices to compare two regular time-linear traces.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceSupported

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedTimeCohomology TopologicalSpace
open scoped nonZeroDivisors

variable {K : Type} [Field K] {X Y P Z T : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
  {B : Type} [CommRing B] {g : Z ⟶ P} [IsClosedImmersion g]

section Localization

variable {π : P ⟶ X} (hπ : π ≫ sX = sP) (hg : g ≫ sP = sZ) (U : FinAffineCover P)
  (m : X ⟶ Spec (CommRingCat.of B)) (t : Z ⟶ Spec (CommRingCat.of B))
  (ht : (g ≫ π) ≫ m = t)

/-- The restricted class viewed over the time ring. -/
def timeEdgeClass (z : LinearMap.range (restriction hg U)) :
    (timeComplex sZ t (inverseOpens g U) 2).H 1 :=
  (forgetTime sZ t (inverseOpens g U) 2).symm z.val

theorem timeEdgeClass_injective : Function.Injective (timeEdgeClass hg U t) :=
  fun _ _ h ↦ Subtype.ext ((forgetTime sZ t (inverseOpens g U) 2).symm.injective h)

theorem timeEdgeClass_apply (y : cechObj sP U.open_ 2 1)
    (hy : cechDiff sP U.open_ 2 1 y = 0) :
    timeEdgeClass hg U t (restrictedEdge hg U y hy) =
      (timeComplex sZ t (inverseOpens g U) 2).mkH 1 _ (pull_one_closed hg U 2 y hy) :=
  congrArg (forgetTime sZ t (inverseOpens g U) 2).symm (restrictedEdge_val hg U y hy)

private theorem class_smul (C : KComplex.{0,0} B) (b : B) {x y : C.obj 1} {hx : C.d 1 x = 0}
    {hy : C.d 1 y = 0} (h : x = b • y) : C.mkH 1 x hx = b • C.mkH 1 y hy := by subst x; rfl

include ht in
theorem timeEdgeClass_smul (b : B) (z : LinearMap.range (restriction hg U)) :
    letI := timeModule hπ hg U
    timeEdgeClass hg U t (timeScalar sX m ⊤ b • z) = b • timeEdgeClass hg U t z := by
  let := timeModule hπ hg U
  obtain ⟨y, hy, rfl⟩ := exists_restrictedEdge hg U z
  rw [timeModule_smul hπ hg U, timeEdgeClass_apply, timeEdgeClass_apply]
  refine class_smul (timeComplex sZ t (inverseOpens g U) 2) b ?_
  let u := cechPullback hg (W := U.open_) (V := inverseOpens g U) (fun _ ↦ le_rfl) 2 1 y
  refine (timeRow_restrict hπ hg U (timeScalar sX m ⊤ b) y).trans ?_
  funext α
  let W := opensInter (inverseOpens g U) α
  change secPullback (restrictedTime hπ hg) (le_preimage_top (g ≫ π) W)
      (timeScalar sX m ⊤ b) • u α = timeScalar sZ t W b • u α
  exact congrArg (fun a : Sec sZ W ↦ a • u α)
    ((secPullback ht (le_preimage_top (g ≫ π) W)).commutes b)

variable (f : T ⟶ Z) (L : Type) [Field L] [Algebra B L]
  (l : T ⟶ Spec (CommRingCat.of L))
  (cart : IsPullback f l t (Spec.map (CommRingCat.ofHom (algebraMap B L))))

/-- Pull the restriction image to the generic fibre, retaining the time scalars. -/
def genericEdgeClass (z : LinearMap.range (restriction hg U)) :
    (timeComplex (f ≫ sZ) l (fun i ↦ f ⁻¹ᵁ inverseOpens g U i) 2).H 1 :=
  fieldTimePull sZ t (inverseOpens g U) f L l cart 2 (timeEdgeClass hg U t z)

include ht in
theorem genericEdgeClass_smul (b : B) (z : LinearMap.range (restriction hg U)) :
    letI := timeModule hπ hg U
    genericEdgeClass hg U t f L l cart (timeScalar sX m ⊤ b • z) =
      algebraMap B L b • genericEdgeClass hg U t f L l cart z := by
  let := timeModule hπ hg U
  unfold genericEdgeClass
  rw [timeEdgeClass_smul hπ hg U m t ht, map_smulₛₗ]

variable [NoetherianSpace Z] [IsDomain B] [IsFractionRing B L]

include ht in
/-- Equality after generic restriction implies equality up to multiplication
by a nonzero time function in the original restriction image. -/
theorem genericEdgeClass_clear (z z' : LinearMap.range (restriction hg U))
    (h : genericEdgeClass hg U t f L l cart z = genericEdgeClass hg U t f L l cart z') :
    letI := timeModule hπ hg U
    ∃ b : B⁰, timeScalar sX m ⊤ (b : B) • z = timeScalar sX m ⊤ (b : B) • z' := by
  let := timeModule hπ hg U
  let j := (pullTimeComplex sZ t (inverseOpens g U) f 2).mapH 1
  have eq : j (timeEdgeClass hg U t z) = j (timeEdgeClass hg U t z') := h
  have loc := generic_cohomology_localized sZ t (inverseOpens g U) f L l cart 2
  obtain ⟨b, hb⟩ := loc.exists_of_eq eq
  refine ⟨b, timeEdgeClass_injective hg U t ?_⟩
  rw [timeEdgeClass_smul hπ hg U m t ht, timeEdgeClass_smul hπ hg U m t ht]
  exact hb

end Localization

section Comparison

private theorem cancel_field_smul {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    {b : L} (hb : b ≠ 0) {x y : M} (h : b • x = b • y) : x = y :=
  (inv_smul_smul₀ hb x).symm.trans
    ((congrArg (fun z => b⁻¹ • z) h).trans (inv_smul_smul₀ hb y))

variable [CharZero K] [Y.IsSeparated] [P.IsSeparated]
  [IsLocallyNoetherian P] [Z.IsSeparated] [NoetherianSpace Z]
  (F : Atlas sP) (D : KProdData sX sY sP)
  (C : FinAffineCover X) (V : FinAffineCover Y) (i : Fin C.m) (τ : CornerFunctional sY V 2 2 K)
  {U : FinAffineCover P} (ν : Refinement (D.cover C V) U) (ρ : Refinement F.V U)
  (hg : g ≫ sP = sZ) (hI : g.ker = F.I)
  (m : X ⟶ Spec (CommRingCat.of B)) (t : Z ⟶ Spec (CommRingCat.of B))
  (ht : (g ≫ D.π₁) ≫ m = t)
  (f : T ⟶ Z) (L : Type) [Field L] [Algebra B L] [IsDomain B] [IsFractionRing B L]
  (l : T ⟶ Spec (CommRingCat.of L))
  (cart : IsPullback f l t (Spec.map (CommRingCat.ofHom (algebraMap B L))))
  [Algebra K L] (ι : Sec sX (C.open_ i) →ₐ[K] L)
  (hι : ∀ b : B, ι (timeScalar sX m (C.open_ i) b) = algebraMap B L b)

local notation "ev" => LinearMap.comp (deRhamMap ι 1) (Atlas.functionalAt F D C V i τ ν ρ hg hI)

include hι in
omit [NoetherianSpace Z] [IsDomain B] [IsFractionRing B L] in
theorem Atlas.functionalAt_generic_smul (b : B) (z : LinearMap.range (restriction hg U)) :
    letI := timeModule D.h₁ hg U
    ev (timeScalar sX m ⊤ b • z) = algebraMap B L b • ev z := by
  let := timeModule D.h₁ hg U
  have e : secRes sX (le_top : C.open_ i ≤ ⊤) (timeScalar sX m ⊤ b) =
      timeScalar sX m (C.open_ i) b := (secRes m le_top).commutes b
  rw [LinearMap.comp_apply, F.functionalAt_smul D C V i τ ν ρ hg hI, deRhamMap_smul, e, hι]
  rfl

include ht hι in
/-- The generic value depends only on the class restricted to the generic fibre. -/
theorem Atlas.functionalAt_generic_eq (z z' : LinearMap.range (restriction hg U))
    (h : genericEdgeClass hg U t f L l cart z = genericEdgeClass hg U t f L l cart z') :
    deRhamMap ι 1 (F.functionalAt D C V i τ ν ρ hg hI z) =
      deRhamMap ι 1 (F.functionalAt D C V i τ ν ρ hg hI z') := by
  let := timeModule D.h₁ hg U
  obtain ⟨b, hb⟩ := genericEdgeClass_clear D.h₁ hg U m t ht f L l cart z z' h
  have e := congrArg (ev) hb
  rw [F.functionalAt_generic_smul D C V i τ ν ρ hg hI m L ι hι,
    F.functionalAt_generic_smul D C V i τ ν ρ hg hI m L ι hι] at e
  have ne : algebraMap B L (b : B) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  exact cancel_field_smul ne e

include ht hι in
/-- The trace preserves any proportionality on the generic fibre, even for
a proportionality constant that is only a rational time function. -/
theorem Atlas.functionalAt_generic_proportional (z z' : LinearMap.range (restriction hg U))
    (a : L) (h : genericEdgeClass hg U t f L l cart z = a • genericEdgeClass hg U t f L l cart z') :
    deRhamMap ι 1 (F.functionalAt D C V i τ ν ρ hg hI z) =
      a • deRhamMap ι 1 (F.functionalAt D C V i τ ν ρ hg hI z') := by
  let := timeModule D.h₁ hg U
  obtain ⟨⟨b,d⟩, hd⟩ := IsLocalization.surj B⁰ a
  have hd' : algebraMap B L (d : B) * a = algebraMap B L b := (mul_comm _ _).trans hd
  have eq : genericEdgeClass hg U t f L l cart (timeScalar sX m ⊤ (d : B) • z) =
      genericEdgeClass hg U t f L l cart (timeScalar sX m ⊤ b • z') := by
    rw [genericEdgeClass_smul D.h₁ hg U m t ht, genericEdgeClass_smul D.h₁ hg U m t ht,
      h, smul_smul, hd']
  have e := F.functionalAt_generic_eq D C V i τ ν ρ hg hI m t ht f L l cart ι hι _ _ eq
  have ne : algebraMap B L (d : B) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  change ev z = a • ev z'
  apply cancel_field_smul ne
  rw [smul_smul, hd', ← F.functionalAt_generic_smul D C V i τ ν ρ hg hI m L ι hι,
    ← F.functionalAt_generic_smul D C V i τ ν ρ hg hI m L ι hι]
  exact e

end Comparison

end CycleQ2IncidenceSupported
end

end
