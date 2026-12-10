import Proposal.QcrGysinBTGlobalOuterRestrictMV

/-!
# Fiber boundaries for a prism satisfying the cup Leibniz identity

The conventions are `f₁ - f₂ = dH + Hd` and the fiber correction `-H`.
The primitive must include the prism of the right factor.

This module proves the abstract boundary and cohomological comparison laws.
The concrete Leibniz identity for `doubleCechPrismHomotopy` and the normal-row
cup compatibility are not established here. In particular,
`globalGysinFromData_cup_right` is not exported by this module.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTGlobalOuterSupport QcrGysinBTGlobalOuterRestrictMV

namespace QcrGysinBTGlobalOuterCupSeal

attribute [local irreducible] KChainMap.mapH KComplex.GradedPairing.mapH

variable {K : Type} [CommRing K]
variable {A B C : KComplex K}

private theorem negOnePow_pred (n : ℤ) :
    ((n - 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
  simp only [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg]

/-- The signed Leibniz defect is a boundary without requiring either input
to be closed. This is the complement-coordinate calculation for the prism. -/
theorem cupLeibnizDefect_boundary (P : KComplex.GradedPairing C C C)
    (a b : ℤ) (v : C.obj a) (h : C.obj b) :
    C.objEq (by omega : (a + 1) + b = a + (b + 1))
        ((a.negOnePow : ℤ) • P.cup (a + 1) b (C.d a v) h) +
      P.cup a (b + 1) v (C.d b h) ∈ C.boundaries (a + (b + 1)) := by
  apply (KComplex.objEq_mem_boundaries (C := C)
    (by omega : a + (b + 1) = (a + b) + 1) _).mp
  apply (C.mem_boundaries_succ_iff (a + b) _).mpr
  refine ⟨(a.negOnePow : ℤ) • P.cup a b v h, ?_⟩
  rw [map_zsmul, P.leibniz]
  simp only [smul_add, smul_smul, map_add, map_zsmul, KComplex.objEq_objEq_apply]
  rw [← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]
  simp only [Units.val_one, one_smul]

/-- Reindex the Leibniz boundary to the degrees occurring in a fiber.
Here `e = dv` and `r₁ - r₂ = dh`. -/
theorem prismDefect_boundary (P : KComplex.GradedPairing C C C)
    (n q : ℤ) (v : C.obj (n - 1)) (h : C.obj (q - 1))
    (e : C.obj n) (r₁ r₂ : C.obj q)
    (hv : C.dEq (sub_add_cancel n 1) v = e)
    (hh : C.dEq (sub_add_cancel q 1) h = r₁ - r₂) :
    C.objEq (by omega : (n - 1) + q = n + q - 1)
        (P.cup (n - 1) q v r₁ - P.cup (n - 1) q v r₂) -
      (n.negOnePow : ℤ) • C.objEq (by omega : n + (q - 1) = n + q - 1)
        (P.cup n (q - 1) e h) ∈ C.boundaries (n + q - 1) := by
  have hb := (KComplex.objEq_mem_boundaries (C := C)
    (by omega : (n - 1) + ((q - 1) + 1) = n + q - 1) _).mpr
      (cupLeibnizDefect_boundary P (n - 1) (q - 1) v h)
  rw [← hv, ← map_sub, ← hh]
  simp only [← C.objEq_d, P.cup_objEq_left, P.cup_objEq_right,
    KComplex.objEq_objEq_apply]
  rw [negOnePow_pred] at hb
  simpa only [map_add, map_neg, map_zsmul, KComplex.objEq_objEq_apply,
    neg_smul, sub_eq_add_neg, add_comm] using hb

section PrismPairing

variable (f₁ f₂ : KChainMap A C) (H : KHomotopy f₁ f₂)
variable (PA : KComplex.GradedPairing A A A) (PC : KComplex.GradedPairing C C C)
variable
  (hf₁ : ∀ n q u a, f₁.f (n + q) (PA.cup n q u a) =
    PC.cup n q (f₁.f n u) (f₁.f q a))
  (hf₂ : ∀ n q u a, f₂.f (n + q) (PA.cup n q u a) =
    PC.cup n q (f₂.f n u) (f₂.f q a))

/-- A prism which is a graded `(f₂,f₁)` derivation gives a right-module
map on fiber cohomology. The boundary includes `H(a)`; it need not be a
boundary or even a cocycle by itself. -/
theorem fib_rightCup_of_prismLeibniz
    (hH : ∀ n q u a, A.d n u = 0 → A.d q a = 0 →
      H.h (n + q) (PA.cup n q u a) =
        C.objEq (by omega : (n - 1) + q = n + q - 1)
          (PC.cup (n - 1) q (H.h n u) (f₁.f q a)) +
        (n.negOnePow : ℤ) • C.objEq (by omega : n + (q - 1) = n + q - 1)
          (PC.cup n (q - 1) (f₂.f n u) (H.h q a)))
    (n q : ℤ) (x : (KComplex.fib f₁).H n) (a : A.H q) :
    (fiberHomotopyMap H).mapH (n + q)
        ((KComplex.fibRightPairing f₁ PA (PC.precompRight f₁) hf₁).mapH n q x a) =
      (KComplex.fibRightPairing f₂ PA (PC.precompRight f₂) hf₂).mapH n q
        ((fiberHomotopyMap H).mapH n x) a := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction a using Submodule.Quotient.induction_on with
    | H a =>
      change (fiberHomotopyMap H).mapH (n + q)
          ((KComplex.fibRightPairing f₁ PA (PC.precompRight f₁) hf₁).mapH n q
            ((KComplex.fib f₁).mkH n x.val x.property) (A.mkH q a.val a.property)) =
        (KComplex.fibRightPairing f₂ PA (PC.precompRight f₂) hf₂).mapH n q
          ((fiberHomotopyMap H).mapH n ((KComplex.fib f₁).mkH n x.val x.property))
          (A.mkH q a.val a.property)
      erw [KComplex.GradedPairing.mapH_mkH, KChainMap.mapH_mkH,
        KChainMap.mapH_mkH, KComplex.GradedPairing.mapH_mkH]
      apply fiber_mkH_eq_of_second_boundary f₂
      change C.objEq (by omega : (n - 1) + q = n + q - 1)
          (PC.cup (n - 1) q x.val.2 (f₁.f q a.val)) -
        H.h (n + q) (PA.cup n q x.val.1 a.val) -
        C.objEq (by omega : (n - 1) + q = n + q - 1)
          (PC.cup (n - 1) q (x.val.2 - H.h n x.val.1) (f₂.f q a.val)) ∈
        C.boundaries (n + q - 1)
      have hx : A.d n x.val.1 = 0 := congrArg Prod.fst x.property
      have ha : A.d q a.val = 0 := a.property
      rw [hH n q x.val.1 a.val hx a.property]
      have hh : C.dEq (sub_add_cancel q 1) (H.h q a.val) =
          f₁.f q a.val - f₂.f q a.val := by
        simpa only [ha, map_zero, add_zero] using (H.eq q a.val).symm
      have hc : (KComplex.fib f₂).d n ((fiberHomotopyMap H).f n x.val) = 0 := by
        rw [(fiberHomotopyMap H).comm_apply, show (KComplex.fib f₁).d n x.val = 0
          from x.property, map_zero]
      have hd : C.objEq (add_sub_cancel_right n 1).symm
          (f₂.f n x.val.1 - C.dEq (sub_add_cancel n 1) (x.val.2 - H.h n x.val.1)) =
          0 := congrArg Prod.snd hc
      have hv : C.dEq (sub_add_cancel n 1) (x.val.2 - H.h n x.val.1) =
          f₂.f n x.val.1 :=
        (sub_eq_zero.mp ((C.objEq _).map_eq_zero_iff.mp hd)).symm
      convert prismDefect_boundary PC n q (x.val.2 - H.h n x.val.1)
        (H.h q a.val) (f₂.f n x.val.1) (f₁.f q a.val) (f₂.f q a.val) hv hh using 1
      simp only [map_sub, LinearMap.sub_apply]
      abel

end PrismPairing

section ComparisonPairing

variable (f : KChainMap A B) (j : KChainMap B C) (g : KChainMap A C)
variable (H : KHomotopy (j.comp f) g)
variable (PA : KComplex.GradedPairing A A A)
variable (PB : KComplex.GradedPairing B A B) (PC : KComplex.GradedPairing C C C)
variable
  (hf : ∀ n q u a, f.f (n + q) (PA.cup n q u a) = PB.cup n q (f.f n u) a)
  (hj : ∀ n q w a, j.f (n + q) (PB.cup n q w a) =
    PC.cup n q (j.f n w) ((j.comp f).f q a))
  (hg : ∀ n q u a, g.f (n + q) (PA.cup n q u a) =
    PC.cup n q (g.f n u) (g.f q a))

include hf hj in
private theorem comp_cup (n q : ℤ) (u : A.obj n) (a : A.obj q) :
    (j.comp f).f (n + q) (PA.cup n q u a) =
      PC.cup n q ((j.comp f).f n u) ((j.comp f).f q a) := by
  change j.f (n + q) (f.f (n + q) (PA.cup n q u a)) = _
  rw [hf, hj]
  rfl

include hj in
/-- Right-cup compatibility for the actual comparison `(u,w) ↦ (u,jw-Hu)`,
conditional only on the displayed algebra and prism Leibniz laws. -/
theorem fiberComparison_rightCup_of_prismLeibniz
    (hH : ∀ n q u a, A.d n u = 0 → A.d q a = 0 →
      H.h (n + q) (PA.cup n q u a) =
        C.objEq (by omega : (n - 1) + q = n + q - 1)
          (PC.cup (n - 1) q (H.h n u) ((j.comp f).f q a)) +
        (n.negOnePow : ℤ) • C.objEq (by omega : n + (q - 1) = n + q - 1)
          (PC.cup n (q - 1) (g.f n u) (H.h q a)))
    (n q : ℤ) (x : (KComplex.fib f).H n) (a : A.H q) :
    (fiberComparisonOfHomotopy f j g H).mapH (n + q)
        ((KComplex.fibRightPairing f PA PB hf).mapH n q x a) =
      (KComplex.fibRightPairing g PA (PC.precompRight g) hg).mapH n q
        ((fiberComparisonOfHomotopy f j g H).mapH n x) a := by
  have hn := KComplex.fibRightPairing_natural f (j.comp f)
    PA PB PA (PC.precompRight (j.comp f)) hf (comp_cup f j PA PB PC hf hj)
    (KChainMap.id A) j (KChainMap.id A) (by rw [KChainMap.comp_id])
    (fun _ _ _ _ ↦ rfl) hj n q x a
  simp only [KChainMap.mapH_id, LinearMap.id_apply] at hn
  unfold fiberComparisonOfHomotopy
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply]
  rw [hn]
  exact fib_rightCup_of_prismLeibniz (j.comp f) g H PA PC
    (comp_cup f j PA PB PC hf hj) hg hH n q _ a

include hj in
/-- Inverting the quasi-isomorphism retains the positive right-cup law.
This is the direction needed by the global supported roof. -/
theorem fiberComparison_inverse_rightCup_of_prismLeibniz
    (hH : ∀ n q u a, A.d n u = 0 → A.d q a = 0 →
      H.h (n + q) (PA.cup n q u a) =
        C.objEq (by omega : (n - 1) + q = n + q - 1)
          (PC.cup (n - 1) q (H.h n u) ((j.comp f).f q a)) +
        (n.negOnePow : ℤ) • C.objEq (by omega : n + (q - 1) = n + q - 1)
          (PC.cup n (q - 1) (g.f n u) (H.h q a)))
    (hjIso : j.IsQuasiIso)
    (n q : ℤ) (x : (KComplex.fib g).H n) (a : A.H q) :
    ((fiberComparisonOfHomotopy_isQuasiIso f j g H hjIso).equiv (n + q)).symm
        ((KComplex.fibRightPairing g PA (PC.precompRight g) hg).mapH n q x a) =
      (KComplex.fibRightPairing f PA PB hf).mapH n q
        (((fiberComparisonOfHomotopy_isQuasiIso f j g H hjIso).equiv n).symm x) a := by
  apply ((fiberComparisonOfHomotopy_isQuasiIso f j g H hjIso).equiv (n + q)).injective
  rw [LinearEquiv.apply_symm_apply]
  have hc := fiberComparison_rightCup_of_prismLeibniz f j g H PA PB PC hf hj hg hH
    n q (((fiberComparisonOfHomotopy_isQuasiIso f j g H hjIso).equiv n).symm x) a
  have he : (fiberComparisonOfHomotopy f j g H).mapH n
      (((fiberComparisonOfHomotopy_isQuasiIso f j g H hjIso).equiv n).symm x) = x :=
    ((fiberComparisonOfHomotopy_isQuasiIso f j g H hjIso).equiv n).apply_symm_apply x
  exact (hc.trans (congrArg
    (fun y ↦ (KComplex.fibRightPairing g PA (PC.precompRight g) hg).mapH n q y a)
      he)).symm

end ComparisonPairing

end QcrGysinBTGlobalOuterCupSeal
