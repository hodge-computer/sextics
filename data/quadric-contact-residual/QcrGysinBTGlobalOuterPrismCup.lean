import Proposal.QcrGysinBTGlobalOuterRestrictMV

/-!
# QcrGysinBTGlobalOuterPrismCup

Consolidated module combining: `QcrGysinBTGlobalOuterCupSeal`, `QcrGysinBTGlobalOuterPrismCup`.
-/

set_option autoImplicit false

section

/-!
# Fiber boundaries for a prism satisfying the cup Leibniz identity

The conventions are `f₁ - f₂ = dH + Hd` and the fiber correction `-H`.
The primitive must include the prism of the right factor.

This module proves the abstract boundary and cohomological comparison laws.
The concrete Leibniz identity for `doubleCechPrismHomotopy` and the normal-row
cup compatibility are not established here. In particular,
`globalGysinFromData_cup_right` is not exported by this module.
-/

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

end

end

section

/-!
# Cup compatibility for the actual-complement comparison

This module establishes the right-cup compatibility of the canonical
augmentation-fiber to supported-cohomology equivalence
`augmentationFiberToSupportEquiv_cup_right`:

1. **Ambient pairing & prism signs** (`PA`, `doubleCupSign`, `prismSign`,
   `mixedTuple`, `doubleCechPrismHomotopy_coefficient`).
2. **Complement right-cup pairing** (`complementCochainEquiv`,
   `complementPairing`, `PB`, `PB_cup`) and strict ambient restriction (`hf`).
3. **Iterated Alexander–Whitney double-total pairing** (`PC`) via generic
   bicomplex totalization products, together with strict outer augmentation
   compatibility (`hg`).
4. **Vertical augmentation compatibility** (`hj`) and the **double-Čech prism
   Leibniz identity** (`doubleCechPrismHomotopy_leibniz`).
5. **Canonical supported right-cup comparison**
   (`augmentationFiberToSupportEquiv_cup_right`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterGysin
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterCupSeal
open scoped BigOperators

namespace QcrGysinBTGlobalOuterPrismCup

/-! ### 1. Ambient pairing and prism sign laws -/

section AmbientAndSigns

variable {K : Type} [CommRing K] {X : Scheme}

attribute [local irreducible] Sec Sec.commRing Sec.algebra

/-- Standard ambient Alexander–Whitney cup, with sign `(-1)^(q₁*p₂)`. -/
def PA (s : X ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover X) :
    KComplex.GradedPairing ((ambientSections s).outer W.open_).tot
      ((ambientSections s).outer W.open_).tot
      ((ambientSections s).outer W.open_).tot where
  cup := cechCupInt s W
  leibniz := cechCupInt_d s W

/-- The two Čech Koszul signs for a double totalization. -/
def doubleCupSign (p₂ a₁ a₂ b₁ : ℕ) : ℤ :=
  (-1) ^ (a₁ * p₂ + b₁ * (p₂ + a₂))

/-- The sign occurring in the frozen diagonal-insertion prism. -/
def prismSign (p a b : ℕ) : ℤ := (-1) ^ (p + b * a + b)

/-- The prism sign on the summands whose cup cut is in the inner tuple. -/
theorem prismSign_inner (p₁ p₂ a₁ a₂ b : ℕ) :
    (-1 : ℤ) ^ ((b + a₁ + 1) * p₂) * prismSign (p₁ + p₂) (a₁ + a₂) b =
      prismSign p₁ a₁ b * doubleCupSign p₂ a₁ a₂ b := by
  simp only [prismSign, doubleCupSign, ← pow_add]
  rw [show (b + a₁ + 1) * p₂ + (p₁ + p₂ + b * (a₁ + a₂) + b) =
    (p₁ + b * a₁ + b + (a₁ * p₂ + b * (p₂ + a₂))) + 2 * p₂ by ring,
    pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The prism sign on the summands whose cup cut is in the outer tuple. -/
theorem prismSign_outer (p₁ p₂ a b₁ b₂ : ℕ) :
    (-1 : ℤ) ^ (b₁ * p₂) * prismSign (p₁ + p₂) a (b₁ + b₂) =
      (-1 : ℤ) ^ (p₁ + b₁) * prismSign p₂ a b₂ * doubleCupSign p₂ 0 a b₁ := by
  simp only [prismSign, doubleCupSign, ← pow_add]
  congr 1; ring

/-- Concatenate the ambient tuple with the refined complement tuple. -/
def mixedTuple {k m a b : ℕ} (ρ : Fin m → Fin k)
    (α : Fin (b + 1) → Fin k) (β : Fin (a + 1) → Fin m) :
    Fin ((b + a + 1) + 1) → Fin k :=
  fun i ↦ if h : i.val < b + 1 then α ⟨i.val, h⟩
    else ρ (β ⟨i.val - (b + 1), by omega⟩)

/-- The actual coefficient formula of the frozen prism. -/
theorem doubleCechPrismHomotopy_coefficient
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (W : FinAffineCover X) (ρ : Fin m → Fin W.m)
    (hρ : ∀ i, V i ≤ W.open_ (ρ i)) (p a b : ℕ)
    (x : ((ambientSections s).outer W.open_).totObj (p + a + b + 1))
    (α : Fin (b + 1) → Fin W.m) (β : Fin (a + 1) → Fin m)
    (hle : opensInter (fixedFamily V (opensInter W.open_ α)) β ≤
      opensInter W.open_ (mixedTuple ρ α β)) :
    ((outerTail s V W.open_).objEq
      (by omega : ((p + a + b : ℕ) : ℤ) + 1 - 1 = (p + a + b : ℕ))
      ((doubleCechPrismHomotopy s V W ρ hρ).h ((p + a + b : ℕ) + 1) x))
        (p + a) b ⟨rfl⟩ α p a ⟨rfl⟩ β =
      prismSign p a b • deRhamSecRes s hle p
        (x p (b + a + 1) ⟨by omega⟩ (mixedTuple ρ α β)) := by
  dsimp only [doubleCechPrismHomotopy]
  simp only [refinementHomotopy]
  erw [chainMap_objEq]
  simp only [KComplex.objEq_objEq_apply, KComplex.objEq_refl, LinearEquiv.refl_apply]
  change deRhamSecRes s _ p ((-1 : ℤ) ^ (p + b * a + b) •
    deRhamSecRes s _ p (x p (b + a + 1) _ _)) = _
  simp only [map_zsmul, prismSign]
  erw [deRhamSecRes_comp_apply]
  rfl

end AmbientAndSigns

/-! ### 2. Complement multiplication `PB` and strict ambient restriction `hf` -/

section OpenImmersionBijective

variable {K : Type} [CommRing K]

private theorem openPullback_bijective {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) (U W : X.Opens) (hWU : W ≤ U)
    {T : U.toScheme.Opens} (e : T = U.ι ⁻¹ᵁ W) (h : T ≤ U.ι ⁻¹ᵁ W) (p : ℕ) :
    Function.Bijective (deRhamMap (secPullback (f := U.ι) (sY := s) rfl h) p) := by
  subst T
  exact deRhamMap_openImmersion_bijective s U W hWU p

end OpenImmersionBijective

section ComplementPairing

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
variable {m : ℕ} (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U)
variable (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)

attribute [local irreducible] Sec Sec.commRing Sec.algebra

private theorem complementCochain_bijective (z : ℤ) :
    Function.Bijective ((familyComplementPullback s U V hVle hV hcov).totMap.f z) := by
  cases z with
  | negSucc _ =>
    exact ⟨fun x y _ ↦ Subsingleton.elim (α := PUnit) x y,
      fun y ↦ ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩
  | ofNat n =>
    have hb (p q : ℕ) (β : Fin (q + 1) → Fin m) :
        Function.Bijective (deRhamMap (secPullback (f := U.ι) (sY := s) rfl
          (preimageInter U.ι V β).le) p) :=
      openPullback_bijective s U (opensInter V β)
        ((opensInter_le V β 0).trans (hVle (β 0))) (preimageInter U.ι V β) _ p
    constructor
    · intro x y he
      change (familyBicomplex s V).totObj n at x y
      funext p q e β
      apply (hb p q β).1
      exact congrFun (congrFun (congrFun (congrFun he p) q) e) β
    · intro y
      change (cechDeRhamBicomplex (U.ι ≫ s) (complementCover U V hVle hV hcov)).totObj n at y
      have hp : ∀ p q (e : PLift (p + q = n)) β,
          ∃ x : deRhamSec s (opensInter V β) p,
            deRhamMap (secPullback (f := U.ι) (sY := s) rfl
              (preimageInter U.ι V β).le) p x = y p q e β :=
        fun p q e β ↦ (hb p q β).2 (y p q e β)
      choose x hx using hp
      exact ⟨x, funext fun p ↦ funext fun q ↦ funext fun e ↦ funext fun β ↦ hx p q e β⟩

/-- Coefficientwise identification with the Čech complex on the actual open. -/
def complementCochainEquiv (z : ℤ) :
    (familyBicomplex s V).tot.obj z ≃ₗ[K]
      (cechDeRhamComplex (U.ι ≫ s) (complementCover U V hVle hV hcov)).obj z :=
  LinearEquiv.ofBijective ((familyComplementPullback s U V hVle hV hcov).totMap.f z)
    (complementCochain_bijective s U V hVle hV hcov z)

private def conjugateCup {B C : KComplex K} (f : KChainMap B C)
    (hf : ∀ n, Function.Bijective (f.f n)) (P : KComplex.GradedPairing C C C)
    (a b : ℤ) : B.obj a →ₗ[K] B.obj b →ₗ[K] B.obj (a + b) :=
  ((P.cup a b).compl₁₂ (f.f a) (f.f b)).compr₂
    (LinearEquiv.ofBijective (f.f (a + b)) (hf (a + b))).symm.toLinearMap

private theorem conjugateCup_map {B C : KComplex K} (f : KChainMap B C)
    (hf : ∀ n, Function.Bijective (f.f n)) (P : KComplex.GradedPairing C C C)
    (a b : ℤ) (x : B.obj a) (y : B.obj b) :
    f.f (a + b) (conjugateCup f hf P a b x y) =
      P.cup a b (f.f a x) (f.f b y) :=
  (LinearEquiv.ofBijective (f.f (a + b)) (hf (a + b))).apply_symm_apply _

private def conjugatePairing {B C : KComplex K} (f : KChainMap B C)
    (hf : ∀ n, Function.Bijective (f.f n)) (P : KComplex.GradedPairing C C C) :
    KComplex.GradedPairing B B B where
  cup := conjugateCup f hf P
  leibniz a b x y := by
    apply (hf ((a + b) + 1)).1
    simp only [map_add, map_zsmul, KComplex.chainMap_objEq, conjugateCup_map, ← f.comm_apply]
    exact P.leibniz a b (f.f a x) (f.f b y)

/-- The ordinary cup on the complement family, using its coefficient isomorphism. -/
def complementPairing : KComplex.GradedPairing (familyBicomplex s V).tot
    (familyBicomplex s V).tot (familyBicomplex s V).tot :=
  conjugatePairing (familyComplementPullback s U V hVle hV hcov).totMap
    (complementCochain_bijective s U V hVle hV hcov)
    (cechGradedPairing (U.ι ≫ s) (complementCover U V hVle hV hcov))

variable (W : FinAffineCover X) (ρ : Fin m → Fin W.m)
variable (hρ : ∀ i, V i ≤ W.open_ (ρ i))

/-- Right multiplication on complement cochains by an ambient cochain. -/
def PB : KComplex.GradedPairing (familyBicomplex s V).tot
    ((ambientSections s).outer W.open_).tot (familyBicomplex s V).tot :=
  (complementPairing s U V hVle hV hcov).precompRight (ambientToComplement s V W ρ hρ)

/-- The coefficient isomorphism preserves the complement right action strictly. -/
theorem PB_cup (n q : ℤ) (w : (familyBicomplex s V).tot.obj n)
    (a : ((ambientSections s).outer W.open_).tot.obj q) :
    (familyComplementPullback s U V hVle hV hcov).totMap.f (n + q)
        ((PB s U V hVle hV hcov W ρ hρ).cup n q w a) =
      (cechGradedPairing (U.ι ≫ s) (complementCover U V hVle hV hcov)).cup n q
        ((familyComplementPullback s U V hVle hV hcov).totMap.f n w)
        ((familyComplementPullback s U V hVle hV hcov).totMap.f q
          ((ambientToComplement s V W ρ hρ).f q a)) :=
  conjugateCup_map _ (complementCochain_bijective s U V hVle hV hcov) _ _ _ _ _

section
attribute [local semireducible] Sec Sec.commRing Sec.algebra

private theorem complementSquare :
    (pullbackChainMap (f := U.ι) (sY := s) rfl
      (complementCover U V hVle hV hcov) W ρ (fun i ↦ U.ι.preimage_mono (hρ i))).comp
        (ambientCoverComparison s W).totMap =
      (familyComplementPullback s U V hVle hV hcov).totMap.comp
        (ambientToComplement s V W ρ hρ) := by
  unfold ambientToComplement
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change ((ambientSections s).outer W.open_).totObj n at x
    funext p q e β
    change Fin (q + 1) → Fin m at β
    change deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) p
        (x p q e (ρ ∘ β)) =
      deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) p
        (deRhamSecRes s _ p (x p q e (ρ ∘ β)))
    erw [← deRhamMap_comp_apply]
    apply congrArg (fun φ ↦ deRhamMap φ p (x p q e (ρ ∘ β)))
    apply AlgHom.ext
    intro a
    change (U.ι.appLE _ _ _).hom a =
      (X.presheaf.map (homOfLE (refinementInter W.open_ V ρ hρ β)).op ≫
        U.ι.appLE _ _ _).hom a
    erw [Scheme.Hom.map_appLE]

end

private theorem complementSquare_apply (z : ℤ)
    (x : ((ambientSections s).outer W.open_).tot.obj z) :
    (familyComplementPullback s U V hVle hV hcov).totMap.f z
        ((ambientToComplement s V W ρ hρ).f z x) =
      (pullbackChainMap (f := U.ι) (sY := s) rfl
        (complementCover U V hVle hV hcov) W ρ
        (fun i ↦ U.ι.preimage_mono (hρ i))).f z
          ((ambientCoverComparison s W).totMap.f z x) :=
  congrArg (fun f ↦ f.f z x) (complementSquare s U V hVle hV hcov W ρ hρ).symm

private theorem ambientComparison_cup (n q : ℤ)
    (x : ((ambientSections s).outer W.open_).tot.obj n)
    (a : ((ambientSections s).outer W.open_).tot.obj q) :
    (ambientCoverComparison s W).totMap.f (n + q) ((PA s W).cup n q x a) =
      (cechGradedPairing s W).cup n q
        ((ambientCoverComparison s W).totMap.f n x)
        ((ambientCoverComparison s W).totMap.f q a) := by
  cases n <;> cases q <;> first | rfl | exact map_zero _

/-- Ambient restriction is a strict map for the concrete right cup action. -/
theorem hf (n q : ℤ)
    (x : ((ambientSections s).outer W.open_).tot.obj n)
    (a : ((ambientSections s).outer W.open_).tot.obj q) :
    (ambientToComplement s V W ρ hρ).f (n + q) ((PA s W).cup n q x a) =
      (PB s U V hVle hV hcov W ρ hρ).cup n q
        ((ambientToComplement s V W ρ hρ).f n x) a := by
  apply (complementCochain_bijective s U V hVle hV hcov (n + q)).1
  simp only [PB_cup, complementSquare_apply, ambientComparison_cup]
  exact cechCupInt_pullback rfl W (complementCover U V hVle hV hcov) ρ
    (fun i ↦ U.ι.preimage_mono (hρ i)) n q _ _

/-- A coefficient of the double Čech–de Rham totalization. -/
abbrev DoubleSlot (p a b : ℕ) :=
  ∀ α : Fin (b + 1) → Fin W.m, cechObj s (fixedFamily V (opensInter W.open_ α)) p a

private theorem mixedSubtuple {a b c d : ℕ}
    (α : Fin (b + 1) → Fin W.m) (β : Fin (a + 1) → Fin m)
    (f : Fin (c + 1) → Fin (a + 1)) (g : Fin (d + 1) → Fin (b + 1)) :
    opensInter (fixedFamily V (opensInter W.open_ α)) β ≤
      opensInter (fixedFamily V (opensInter W.open_ (α ∘ g))) (β ∘ f) :=
  le_iInf fun i ↦ le_inf
    (le_iInf fun j ↦ ((opensInter_le (fixedFamily V (opensInter W.open_ α)) β 0).trans
      inf_le_left).trans (opensInter_le W.open_ α (g j)))
    ((opensInter_le (fixedFamily V (opensInter W.open_ α)) β (f i)).trans inf_le_right)

private def doubleSlotEval {a b c d : ℕ}
    (α : Fin (b + 1) → Fin W.m) (β : Fin (a + 1) → Fin m)
    (f : Fin (c + 1) → Fin (a + 1)) (g : Fin (d + 1) → Fin (b + 1)) (p : ℕ) :
    DoubleSlot s V W p c d →ₗ[K]
      deRhamSec s (opensInter (fixedFamily V (opensInter W.open_ α)) β) p where
  toFun x := deRhamSecRes s (mixedSubtuple V W α β f g) p (x (α ∘ g) (β ∘ f))
  map_add' _ _ := (deRhamSecRes s _ p).map_add _ _
  map_smul' k _ := (deRhamSecRes s _ p).map_smul k _

/-- A double Alexander–Whitney coefficient: front/back in each Čech direction,
followed by wedge with sign `(-1)^(a₁*p₂+b₁*(p₂+a₂))`. -/
def doubleCechCupCoefficient (p₁ a₁ b₁ p₂ a₂ b₂ : ℕ)
    (α : Fin (b₁ + b₂ + 1) → Fin W.m) (β : Fin (a₁ + a₂ + 1) → Fin m) :
    DoubleSlot s V W p₁ a₁ b₁ →ₗ[K] DoubleSlot s V W p₂ a₂ b₂ →ₗ[K]
      deRhamSec s (opensInter (fixedFamily V (opensInter W.open_ α)) β) (p₁ + p₂) :=
  doubleCupSign p₂ a₁ a₂ b₁ •
    ((deRhamWedge K (Sec s (opensInter (fixedFamily V (opensInter W.open_ α)) β))
      p₁ p₂).restrictScalars₁₂ K K).compl₁₂
        (doubleSlotEval s V W α β (awFront a₁ a₂) (awFront b₁ b₂) p₁)
        (doubleSlotEval s V W α β (awBack a₁ a₂) (awBack b₁ b₂) p₂)

end ComplementPairing

/-! ### 3. Generic bicomplex totalization products and the double pairing `PC` -/

section GenericTotalProduct

variable {K : Type} [CommRing K]

theorem totSingle_add (B : KBicomplex K) {n p q : ℕ} (h : p + q = n)
    (x y : B.obj p q) : B.totSingle h (x + y) = B.totSingle h x + B.totSingle h y := by
  funext r b e
  simp only [KBicomplex.totSingle, Pi.add_apply]
  split_ifs with hp hq
  · subst r b; rfl
  · exact (add_zero (0 : B.obj r b)).symm
  · exact (add_zero (0 : B.obj r b)).symm

theorem totSingle_sum (B : KBicomplex K) (n : ℕ) (x : B.totObj n) :
    ∑ p : Fin (n + 1), B.totSingle (by omega : p.val + (n - p.val) = n)
      (x p.val (n - p.val) ⟨by omega⟩) = x := by
  funext p q e
  have hpq := e.down
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
  · have hq : n - p = q := by omega
    subst q
    exact B.totSingle_self _ _
  · intro b _ hb
    exact B.totSingle_ne_p _ _ _ (by simpa only [ne_eq, Fin.ext_iff] using hb.symm)
  · simp

theorem totSingle_zero (B : KBicomplex K) {n p q : ℕ} (h : p + q = n) :
    B.totSingle h 0 = 0 := by
  funext r b e
  simp only [KBicomplex.totSingle, Pi.zero_apply]
  split_ifs with hp hq
  · subst r b; rfl
  · rfl
  · rfl

theorem totSingle_smul (B : KBicomplex K) {n p q : ℕ} (h : p + q = n)
    (k : ℤ) (x : B.obj p q) : B.totSingle h (k • x) = k • B.totSingle h x := by
  funext r b e
  simp only [KBicomplex.totSingle, Pi.smul_apply]
  split_ifs with hp hq
  · subst r b; rfl
  · exact (smul_zero k).symm
  · exact (smul_zero k).symm

theorem tot_linear_ext (B : KBicomplex K) {M : Type} [AddCommGroup M] [Module K M]
    (n : ℕ) (f g : B.totObj n →ₗ[K] M)
    (h : ∀ p q (e : p + q = n) v, f (B.totSingle e v) = g (B.totSingle e v)) : f = g := by
  ext x
  rw [← totSingle_sum B n x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ h _ _ _ _

theorem totD_single (B : KBicomplex K) {n p q : ℕ} (e : p + q = n)
    (x : B.obj p q) :
    B.totD n (B.totSingle e x) =
      B.totSingle (by omega : (p + 1) + q = n + 1) (B.dH p q x) +
        (-1 : ℤ) ^ p • B.totSingle (by omega : p + (q + 1) = n + 1) (B.dV p q x) := by
  funext r b h
  have he := h.down
  by_cases hr : r = p + 1
  · have hb : b = q := by omega
    subst r b
    cases q <;> simp [KBicomplex.totSingle, KBicomplex.totD_succ_zero,
      KBicomplex.totD_succ_succ]
  · by_cases hr' : r = p
    · have hb : b = q + 1 := by omega
      subst r b
      cases p <;> simp [KBicomplex.totSingle, KBicomplex.totD_zero_succ,
        KBicomplex.totD_succ_succ]
    · cases r with
      | zero =>
        cases b with
        | zero => omega
        | succ b => simp [KBicomplex.totSingle, hr', KBicomplex.totD_zero_succ]
      | succ r =>
        have hne : r ≠ p := by omega
        cases b <;> simp [KBicomplex.totSingle, hr', hne,
          KBicomplex.totD_succ_zero, KBicomplex.totD_succ_succ]

def singleLin (B : KBicomplex K) {n p q : ℕ} (h : p + q = n) :
    B.obj p q →ₗ[K] B.totObj n where
  toFun := B.totSingle h
  map_add' := totSingle_add B h
  map_smul' k x := by
    funext r b e
    simp only [KBicomplex.totSingle, Pi.smul_apply]
    split_ifs with hp hq
    · subst r b; rfl
    · exact (smul_zero k).symm
    · exact (smul_zero k).symm

def evalLin (B : KBicomplex K) {n p q : ℕ} (h : p + q = n) :
    B.totObj n →ₗ[K] B.obj p q where
  toFun x := x p q ⟨h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def totalProduct (B : KBicomplex K)
    (P : ∀ p q r t, B.obj p q →ₗ[K] B.obj r t →ₗ[K] B.obj (p + r) (q + t))
    (m n : ℕ) : B.totObj m →ₗ[K] B.totObj n →ₗ[K] B.totObj (m + n) :=
  ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
    ((P i.val (m - i.val) j.val (n - j.val)).compl₁₂
      (evalLin B (by omega)) (evalLin B (by omega))).compr₂
        (singleLin B (by omega))

private theorem totalProduct_apply (B : KBicomplex K)
    (P : ∀ p q r t, B.obj p q →ₗ[K] B.obj r t →ₗ[K] B.obj (p + r) (q + t))
    (m n : ℕ) (x : B.totObj m) (y : B.totObj n) :
    totalProduct B P m n x y =
      ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
        B.totSingle (by omega : (i.val + j.val) + ((m - i.val) + (n - j.val)) = m + n)
          (P i.val (m - i.val) j.val (n - j.val)
            (x i.val (m - i.val) ⟨by omega⟩) (y j.val (n - j.val) ⟨by omega⟩)) := by
  simp only [totalProduct, LinearMap.sum_apply, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, singleLin, evalLin, LinearMap.coe_mk, AddHom.coe_mk]

private theorem totalProduct_single (B : KBicomplex K)
    (P : ∀ p q r t, B.obj p q →ₗ[K] B.obj r t →ₗ[K] B.obj (p + r) (q + t))
    {m n p q r t : ℕ} (hm : p + q = m) (hn : r + t = n)
    (x : B.obj p q) (y : B.obj r t) :
    totalProduct B P m n (B.totSingle hm x) (B.totSingle hn y) =
      B.totSingle (by omega : (p + r) + (q + t) = m + n) (P p q r t x y) := by
  rw [totalProduct_apply]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (m + 1))]
  · rw [Finset.sum_eq_single (⟨r, by omega⟩ : Fin (n + 1))]
    · have hq : m - p = q := by omega
      have ht : n - r = t := by omega
      subst q t
      simp only [KBicomplex.totSingle_self]
    · intro j _ hj
      rw [B.totSingle_ne_p hn y _ (by simpa only [ne_eq, Fin.ext_iff] using hj),
        map_zero, totSingle_zero]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [B.totSingle_ne_p hm x _ (by simpa only [ne_eq, Fin.ext_iff] using hi),
      map_zero, LinearMap.zero_apply, totSingle_zero]
  · simp

theorem cast_single (B : KBicomplex K) {m n p q : ℕ}
    (h : m = n) (e : p + q = m) (x : B.obj p q) :
    cechTotCast B h (B.totSingle e x) = B.totSingle (e.trans h) x := by
  subst n; rfl

private theorem map_single {B C : KBicomplex K} (f : KBicomplexHom B C)
    {n p q : ℕ} (e : p + q = n) (x : B.obj p q) :
    f.totMap.f n (B.totSingle e x) = C.totSingle e (f.map p q x) := by
  funext r b h
  change f.map r b (B.totSingle e x r b h) = C.totSingle e (f.map p q x) r b h
  simp only [KBicomplex.totSingle]
  split_ifs with hp hq
  · subst r b; rfl
  · exact map_zero _
  · exact map_zero _

private theorem totalProduct_map {B C : KBicomplex K} (f : KBicomplexHom B C)
    (P : ∀ p q r t, B.obj p q →ₗ[K] B.obj r t →ₗ[K] B.obj (p + r) (q + t))
    (Q : ∀ p q r t, C.obj p q →ₗ[K] C.obj r t →ₗ[K] C.obj (p + r) (q + t))
    (hP : ∀ p q r t x y, f.map (p + r) (q + t) (P p q r t x y) =
      Q p q r t (f.map p q x) (f.map r t y))
    (m n : ℕ) (x : B.totObj m) (y : B.totObj n) :
    f.totMap.f (m + n) (totalProduct B P m n x y) =
      totalProduct C Q m n (f.totMap.f m x) (f.totMap.f n y) := by
  erw [totalProduct_apply, totalProduct_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  erw [map_single, hP]
  rfl

private structure BProduct (B : KBicomplex K) where
  mul : ∀ p q r t, B.obj p q →ₗ[K] B.obj r t →ₗ[K] B.obj (p + r) (q + t)
  horizontal : ∀ p q r t x y,
    B.totSingle (by omega : (p + r + 1) + (q + t) = (p + q) + (r + t) + 1)
        (B.dH (p + r) (q + t) (mul p q r t x y)) =
      B.totSingle (by omega : ((p + 1) + r) + (q + t) = (p + q) + (r + t) + 1)
        (mul (p + 1) q r t (B.dH p q x) y) +
      (-1 : ℤ) ^ (p + q) •
        B.totSingle (by omega : (p + (r + 1)) + (q + t) = (p + q) + (r + t) + 1)
          (mul p q (r + 1) t x (B.dH r t y))
  vertical : ∀ p q r t x y,
    (-1 : ℤ) ^ (p + r) •
      B.totSingle (by omega : (p + r) + (q + t + 1) = (p + q) + (r + t) + 1)
        (B.dV (p + r) (q + t) (mul p q r t x y)) =
      (-1 : ℤ) ^ p •
        B.totSingle (by omega : (p + r) + ((q + 1) + t) = (p + q) + (r + t) + 1)
          (mul p (q + 1) r t (B.dV p q x) y) +
      (-1 : ℤ) ^ (p + q) • (-1 : ℤ) ^ r •
        B.totSingle (by omega : (p + r) + (q + (t + 1)) = (p + q) + (r + t) + 1)
          (mul p q r (t + 1) x (B.dV r t y))

private theorem totalProduct_d_single (B : KBicomplex K) (P : BProduct B)
    {m n p q r t : ℕ} (hm : p + q = m) (hn : r + t = n)
    (x : B.obj p q) (y : B.obj r t) :
    B.totD (m + n) (totalProduct B P.mul m n (B.totSingle hm x) (B.totSingle hn y)) =
      cechTotCast B (by omega : (m + 1) + n = m + n + 1)
        (totalProduct B P.mul (m + 1) n (B.totD m (B.totSingle hm x)) (B.totSingle hn y)) +
      (-1 : ℤ) ^ m • totalProduct B P.mul m (n + 1) (B.totSingle hm x)
        (B.totD n (B.totSingle hn y)) := by
  subst m n
  rw [totalProduct_single, totD_single, totD_single, totD_single]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
    totalProduct_single, cast_single, smul_add]
  rw [P.horizontal, P.vertical]
  abel

private theorem totalProduct_d (B : KBicomplex K) (P : BProduct B)
    (m n : ℕ) (x : B.totObj m) (y : B.totObj n) :
    B.totD (m + n) (totalProduct B P.mul m n x y) =
      cechTotCast B (by omega : (m + 1) + n = m + n + 1)
        (totalProduct B P.mul (m + 1) n (B.totD m x) y) +
      (-1 : ℤ) ^ m • totalProduct B P.mul m (n + 1) x (B.totD n y) := by
  rw [← totSingle_sum B m x, ← totSingle_sum B n y]
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact totalProduct_d_single B P _ _ _ _

private def totalProductInt (B : KBicomplex K) (P : BProduct B) : ∀ m n : ℤ,
    B.tot.obj m →ₗ[K] B.tot.obj n →ₗ[K] B.tot.obj (m + n)
  | .ofNat m, .ofNat n => totalProduct B P.mul m n
  | .negSucc _, _ => 0
  | .ofNat _, .negSucc _ => 0

private theorem objEq_totCast (B : KBicomplex K) {m n : ℕ} (h : m = n)
    (x : B.totObj m) : B.tot.objEq (congrArg Int.ofNat h) x = cechTotCast B h x := by
  subst n; rfl

private def totalPairing (B : KBicomplex K) (P : BProduct B) :
    KComplex.GradedPairing B.tot B.tot B.tot where
  cup := totalProductInt B P
  leibniz a b x y := by
    cases a with
    | ofNat a =>
      cases b with
      | ofNat b =>
        change B.totObj a at x
        change B.totObj b at y
        change B.totD (a + b) (totalProduct B P.mul a b x y) = _
        rw [totalProduct_d]
        congr 1
        exact (objEq_totCast B (Nat.succ_add a b) _).symm
      | negSucc b =>
        have hy : B.tot.d (Int.negSucc b) y = 0 := rfl
        have hz : totalProductInt B P (Int.ofNat a + 1) (Int.negSucc b) = 0 := rfl
        rw [hz]
        simp only [hy, map_zero, totalProductInt, LinearMap.zero_apply, smul_zero, add_zero]
    | negSucc a =>
      have hx : B.tot.d (Int.negSucc a) x = 0 := rfl
      simp only [hx, map_zero, LinearMap.zero_apply, totalProductInt, smul_zero, add_zero]

private def pi₂ {I M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {T : I → Type}
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    (f : ∀ i, M →ₗ[K] N →ₗ[K] T i) : M →ₗ[K] N →ₗ[K] ∀ i, T i :=
  LinearMap.mk₂ K (fun x y i ↦ f i x y)
    (fun x y z ↦ funext fun i ↦ (f i).map_add₂ x y z)
    (fun k x y ↦ funext fun i ↦ (f i).map_smul₂ k x y)
    (fun x y z ↦ funext fun i ↦ (f i x).map_add y z)
    (fun k x y ↦ funext fun i ↦ (f i x).map_smul k y)

variable {X : Scheme}

private abbrev GForm (A : ℕ → LinearSections K X) (U : X.Opens) (p : ℕ) := (A p).obj U
private abbrev GObj (A : ℕ → LinearSections K X) {k : ℕ}
    (W : Fin k → X.Opens) (p q : ℕ) := (A p).cochains W q
private abbrev GRes (A : ℕ → LinearSections K X) {U T : X.Opens}
    (h : T ≤ U) (p : ℕ) := (A p).res h
private abbrev GDelta (A : ℕ → LinearSections K X) {k : ℕ}
    (W : Fin k → X.Opens) (p q : ℕ) := (A p).delta W q

private structure GProduct (A : ℕ → LinearSections K X) where
  mul : ∀ U p q, GForm A U p →ₗ[K] GForm A U q →ₗ[K] GForm A U (p + q)
  natural : ∀ {U T} (h : T ≤ U) p q x y,
    GRes A h (p + q) (mul U p q x y) = mul T p q (GRes A h p x) (GRes A h q y)

private theorem gRes_comp (A : ℕ → LinearSections K X) {U T S : X.Opens}
    (h : T ≤ U) (h' : S ≤ T) (p : ℕ) (x : GForm A U p) :
    GRes A h' p (GRes A h p x) = GRes A (h'.trans h) p x :=
  (A p).res_comp h h' x

private theorem gRes_cochain_congr (A : ℕ → LinearSections K X) {k : ℕ}
    (W : Fin k → X.Opens) {p q : ℕ} (x : GObj A W p q)
    {α β : Fin (q + 1) → Fin k} (e : α = β) {T : X.Opens}
    (h : T ≤ opensInter W α) (h' : T ≤ opensInter W β) :
    GRes A h p (x α) = GRes A h' p (x β) := by
  subst β; rfl

theorem inter_finCongr {k q₁ q₂ : ℕ} (W : Fin k → X.Opens)
    (α : Fin (q₂ + 1) → Fin k) (h : q₁ + 1 = q₂ + 1) :
    opensInter W α = opensInter W (α ∘ finCongr h) := by
  cases h; rfl

private theorem gMul_zsmul_left {A : ℕ → LinearSections K X} (P : GProduct A)
    (U : X.Opens) (p q : ℕ) (n : ℤ) (x : GForm A U p) (y : GForm A U q) :
    P.mul U p q (n • x) y = n • P.mul U p q x y :=
  LinearMap.congr_fun (map_zsmul (P.mul U p q) n x) y

private theorem gMul_zsmul_right {A : ℕ → LinearSections K X} (P : GProduct A)
    (U : X.Opens) (p q : ℕ) (n : ℤ) (x : GForm A U p) (y : GForm A U q) :
    P.mul U p q x (n • y) = n • P.mul U p q x y :=
  map_zsmul (P.mul U p q x) n y

private lemma awPair_delta {A : ℕ → LinearSections K X} (P : GProduct A)
    {k : ℕ} (W : Fin k → X.Opens) (p₁ q₁ p₂ q₂ : ℕ)
    (x : GObj A W p₁ q₁) (y : GObj A W p₂ q₂)
    (α : Fin ((q₁ + q₂ + 1) + 1) → Fin k) :
    GDelta A W (p₁ + p₂) (q₁ + q₂)
        (fun γ => P.mul (opensInter W γ) p₁ p₂
          (GRes A (opensInter_le_awFront W γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (GRes A (opensInter_le_awBack W γ) p₂ (y (γ ∘ awBack q₁ q₂)))) α =
      P.mul (opensInter W α) p₁ p₂
        (GRes A
            ((le_of_eq (inter_finCongr W α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awFront W (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
          (GDelta A W p₁ q₁ x ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂)))
        (GRes A
            ((le_of_eq (inter_finCongr W α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awBack W (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₂
          (y ((α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂))) +
      (-1 : ℤ) ^ q₁ •
        P.mul (opensInter W α) p₁ p₂
          (GRes A (opensInter_le_awFront W (q₁ := q₁) (q₂ := q₂ + 1) α) p₁
            (x (α ∘ awFront q₁ (q₂ + 1))))
          (GRes A (opensInter_le_awBack W (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
            (GDelta A W p₂ q₂ y (α ∘ awBack q₁ (q₂ + 1)))) := by
  let T : Fin ((q₁ + q₂ + 1) + 1) → GForm A (opensInter W α) (p₁ + p₂) := fun k =>
    (-1 : ℤ) ^ k.1 •
      P.mul (opensInter W α) p₁ p₂
        (GRes A
          ((opensInter_le_face W α k).trans (opensInter_le_awFront W (α ∘ k.succAbove)))
          p₁ (x ((α ∘ k.succAbove) ∘ awFront q₁ q₂)))
        (GRes A
          ((opensInter_le_face W α k).trans (opensInter_le_awBack W (α ∘ k.succAbove)))
          p₂ (y ((α ∘ k.succAbove) ∘ awBack q₁ q₂)))
  have hLHS : GDelta A W (p₁ + p₂) (q₁ + q₂)
      (fun γ => P.mul (opensInter W γ) p₁ p₂
        (GRes A (opensInter_le_awFront W γ) p₁ (x (γ ∘ awFront q₁ q₂)))
        (GRes A (opensInter_le_awBack W γ) p₂ (y (γ ∘ awBack q₁ q₂)))) α =
      ∑ k : Fin ((q₁ + q₂ + 1) + 1), T k := by
    change ∑ k : Fin ((q₁ + q₂ + 1) + 1), (-1 : ℤ) ^ k.1 •
        GRes A (opensInter_le_face W α k) (p₁ + p₂)
          (P.mul _ p₁ p₂ _ _) = _
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [P.natural, gRes_comp, gRes_comp]
  have hLHS_split : ∑ k : Fin ((q₁ + q₂ + 1) + 1), T k =
      (∑ i : Fin (q₁ + 1), T ⟨i.1, by omega⟩) +
      (∑ j : Fin (q₂ + 1), T ⟨q₁ + 1 + j.1, by omega⟩) := by
    let e : Fin (q₁ + 1) ⊕ Fin (q₂ + 1) ≃ Fin ((q₁ + q₂ + 1) + 1) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Fintype.sum_equiv e (fun z => T (e z)) T (fun _ => rfl), Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => congrArg T (Fin.ext (by simp [e]))
    · refine Finset.sum_congr rfl fun j _ => congrArg T (Fin.ext (by simp [e]))
  let M : GForm A (opensInter W α) (p₁ + p₂) :=
    (-1 : ℤ) ^ (q₁ + 1) •
      P.mul (opensInter W α) p₁ p₂
        (GRes A (le_iInf fun r : Fin (q₁ + 1) => opensInter_le W α ⟨r.1, by omega⟩)
          p₁ (x (fun r => α ⟨r.1, by omega⟩)))
        (GRes A
          (le_iInf fun r : Fin (q₂ + 1) => opensInter_le W α ⟨q₁ + 1 + r.1, by omega⟩)
          p₂ (y (fun r => α ⟨q₁ + 1 + r.1, by omega⟩)))
  have hR1 :
      P.mul (opensInter W α) p₁ p₂
        (GRes A
            ((le_of_eq (inter_finCongr W α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awFront W (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
          (GDelta A W p₁ q₁ x ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂)))
        (GRes A
            ((le_of_eq (inter_finCongr W α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awBack W (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₂
          (y ((α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂))) =
      (∑ i : Fin (q₁ + 1), T ⟨i.1, by omega⟩) + M := by
    change P.mul _ p₁ p₂
        (GRes A
          ((le_of_eq (inter_finCongr W α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
            (opensInter_le_awFront W (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
          (∑ i : Fin (q₁ + 2), _)) _ = _
    rw [map_sum, LinearMap.map_sum₂, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, gMul_zsmul_left, gRes_comp]
      dsimp only [T]
      have hf1 : ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂) ∘ i.castSucc.succAbove =
          (α ∘ (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awFront q₁ q₂ := by
        funext r
        dsimp only [Function.comp_apply, awFront, finCongr]
        by_cases hlt : r.castSucc < i.castSucc
        · have hlt' : (⟨r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc <
              (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) := by
            change r.1 < i.1; exact hlt
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
          congr 1
        · have hge : i.castSucc ≤ r.castSucc := le_of_not_gt hlt
          have hge' : (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) ≤
              (⟨r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc := by
            change i.1 ≤ r.1; exact hge
          rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge']
          congr 1
      have hf2 : (α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂ =
          (α ∘ (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awBack q₁ q₂ := by
        funext r
        dsimp only [Function.comp_apply, awBack, finCongr]
        have hge : (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) ≤
            (⟨q₁ + r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc := by
          change i.1 ≤ q₁ + r.1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        congr 1; apply Fin.ext; change q₁ + 1 + r.1 = (q₁ + r.1) + 1; omega
      exact congrArg ((-1 : ℤ) ^ i.1 • ·)
        (congrArg₂ (fun a b => P.mul (opensInter W α) p₁ p₂ a b)
          (gRes_cochain_congr A W x hf1 _ _)
          (gRes_cochain_congr A W y hf2 _ _))
    · rw [map_zsmul, gMul_zsmul_left, gRes_comp]
      dsimp only [M]
      have hval : (Fin.last (q₁ + 1)).1 = q₁ + 1 := rfl
      rw [hval]
      have hf1 : ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂) ∘ (Fin.last (q₁ + 1)).succAbove =
          (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) := by
        funext r
        simp [awFront, finCongr, Fin.succAbove_last]
      have hf2 : (α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂ =
          (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) := by
        funext r
        simp [awBack, finCongr]
      have hle1 : opensInter W α ≤ opensInter W (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) :=
        fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le W α ⟨r.1, by omega⟩ hx
      have hle2 : opensInter W α ≤ opensInter W (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) :=
        fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le W α ⟨q₁ + 1 + r.1, by omega⟩ hx
      exact congrArg ((-1 : ℤ) ^ (q₁ + 1) • ·)
        (congrArg₂ (fun a b => P.mul (opensInter W α) p₁ p₂ a b)
          (gRes_cochain_congr A W x hf1 _ hle1)
          (gRes_cochain_congr A W y hf2 _ hle2))
  have hR2 :
      (-1 : ℤ) ^ q₁ •
        P.mul (opensInter W α) p₁ p₂
          (GRes A (opensInter_le_awFront W (q₁ := q₁) (q₂ := q₂ + 1) α) p₁
            (x (α ∘ awFront q₁ (q₂ + 1))))
          (GRes A (opensInter_le_awBack W (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
            (GDelta A W p₂ q₂ y (α ∘ awBack q₁ (q₂ + 1)))) =
      (-M) + (∑ j : Fin (q₂ + 1), T ⟨q₁ + 1 + j.1, by omega⟩) := by
    change (-1 : ℤ) ^ q₁ • P.mul _ p₁ p₂ _
        (GRes A (opensInter_le_awBack W (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
          (∑ j : Fin (q₂ + 2), _)) = _
    rw [map_sum, map_sum, Fin.sum_univ_succ, smul_add, Finset.smul_sum]
    congr 1
    · rw [map_zsmul, gMul_zsmul_right, Fin.val_zero, pow_zero, one_zsmul, gRes_comp]
      dsimp only [M]
      have hsign : -((-1 : ℤ) ^ (q₁ + 1)) = (-1 : ℤ) ^ q₁ := by
        rw [pow_succ, mul_neg_one, neg_neg]
      rw [← neg_smul, hsign]
      have hf1 : α ∘ awFront q₁ (q₂ + 1) = (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) := by
        funext r; rfl
      have hf2 : (α ∘ awBack q₁ (q₂ + 1)) ∘ (0 : Fin (q₂ + 2)).succAbove =
          (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) := by
        funext r
        simp only [Function.comp_apply, awBack, Fin.succAbove_zero, Fin.val_succ]
        congr 1; apply Fin.ext; change q₁ + (r.1 + 1) = q₁ + 1 + r.1; omega
      have hle1 : opensInter W α ≤ opensInter W (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) :=
        fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le W α ⟨r.1, by omega⟩ hx
      have hle2 : opensInter W α ≤ opensInter W (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) :=
        fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le W α ⟨q₁ + 1 + r.1, by omega⟩ hx
      exact congrArg ((-1 : ℤ) ^ q₁ • ·)
        (congrArg₂ (fun a b => P.mul (opensInter W α) p₁ p₂ a b)
          (gRes_cochain_congr A W x hf1 _ hle1)
          (gRes_cochain_congr A W y hf2 _ hle2))
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, gMul_zsmul_right, ← mul_zsmul, ← pow_add, gRes_comp]
      dsimp only [T]
      have hsign : (-1 : ℤ) ^ (q₁ + j.succ.1) = (-1 : ℤ) ^ (q₁ + 1 + j.1) := by
        congr 1; simp [Fin.val_succ]; omega
      have hf1 : α ∘ awFront q₁ (q₂ + 1) =
          (α ∘ (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awFront q₁ q₂ := by
        funext r
        dsimp only [Function.comp_apply, awFront]
        have hlt : (⟨r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc <
            (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) := by
          change r.1 < q₁ + 1 + j.1; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
        rfl
      have hf2 : (α ∘ awBack q₁ (q₂ + 1)) ∘ j.succ.succAbove =
          (α ∘ (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awBack q₁ q₂ := by
        funext r
        dsimp only [Function.comp_apply, awBack]
        by_cases hlt : r.castSucc < j.succ
        · have hlt' : (⟨q₁ + r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc <
              (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) := by
            have hltv : r.1 < j.1 + 1 := hlt
            change q₁ + r.1 < q₁ + 1 + j.1; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
          rfl
        · have hge : j.succ ≤ r.castSucc := le_of_not_gt hlt
          have hge' : (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) ≤
              (⟨q₁ + r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc := by
            have hgev : j.1 + 1 ≤ r.1 := hge
            change q₁ + 1 + j.1 ≤ q₁ + r.1; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge']
          congr 1
      exact congrArg₂ (· • ·) hsign
        (congrArg₂ (fun a b => P.mul (opensInter W α) p₁ p₂ a b)
          (gRes_cochain_congr A W x hf1 _ _)
          (gRes_cochain_congr A W y hf2 _ _))
  rw [hLHS, hLHS_split, hR1, hR2]
  abel

private def evalRes (S : ℕ → LinearSections K X) {k q r : ℕ}
    (W : Fin k → X.Opens) (α : Fin (q + 1) → Fin k)
    (f : Fin (r + 1) → Fin (q + 1)) (p : ℕ) :
    (S p).cochains W r →ₗ[K] (S p).obj (opensInter W α) where
  toFun x := (S p).res (le_iInf fun i ↦ opensInter_le W α (f i)) (x (α ∘ f))
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

private def pairOuter (S : ℕ → LinearSections K X)
    (P : ∀ U p r, (S p).obj U →ₗ[K] (S r).obj U →ₗ[K] (S (p + r)).obj U)
    {k : ℕ} (W : Fin k → X.Opens) (p q r t : ℕ) :
    (S p).cochains W q →ₗ[K] (S r).cochains W t →ₗ[K] (S (p + r)).cochains W (q + t) :=
  pi₂ fun α ↦ (-1 : ℤ) ^ (q * r) •
    ((P (opensInter W α) p r).compl₁₂
      (evalRes S W α (awFront q t) p) (evalRes S W α (awBack q t) r))

private def gCast (A : ℕ → LinearSections K X) (U : X.Opens) {p q : ℕ}
    (h : p = q) : GForm A U p →ₗ[K] GForm A U q := h ▸ LinearMap.id

private structure ComplexProduct (S : SectionsComplex K X) extends GProduct S.sections where
  leibniz : ∀ U p q x y, S.d (p + q) U (mul U p q x y) =
    gCast S.sections U (by omega : (p + 1) + q = (p + q) + 1)
      (mul U (p + 1) q (S.d p U x) y) +
    (-1 : ℤ) ^ p • mul U p (q + 1) x (S.d q U y)

private theorem single_cast (B : KBicomplex K) {N p p' q : ℕ}
    (e : p = p') (h : p + q = N) (x : B.obj p q) :
    B.totSingle (by omega : p' + q = N)
      (Eq.ndrec (motive := fun z ↦ B.obj z q) x e) = B.totSingle h x := by
  subst p'; rfl

private theorem awFormSign (p q r : ℕ) :
    (-1 : ℤ) ^ (q * r) * (-1 : ℤ) ^ p =
      (-1 : ℤ) ^ (p + q) * (-1 : ℤ) ^ (q * (r + 1)) := by
  rw [← pow_add, ← pow_add]
  conv_rhs =>
    rw [show p + q + q * (r + 1) = q * r + p + 2 * q by ring,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem pairOuter_horizontal (S : SectionsComplex K X) (Q : ComplexProduct S)
    {k : ℕ} (W : Fin k → X.Opens) (p q r t : ℕ)
    (x : GObj S.sections W p q) (y : GObj S.sections W r t)
    (α : Fin (q + t + 1) → Fin k) :
    S.d (p + r) (opensInter W α) (pairOuter S.sections Q.mul W p q r t x y α) =
      gCast S.sections (opensInter W α) (by omega : (p + 1) + r = p + r + 1)
        (pairOuter S.sections Q.mul W (p + 1) q r t ((S.outer W).dH p q x) y α) +
      (-1 : ℤ) ^ (p + q) • pairOuter S.sections Q.mul W p q (r + 1) t x
        ((S.outer W).dH r t y) α := by
  change S.d (p + r) _ ((-1 : ℤ) ^ (q * r) • Q.mul _ p r
      (GRes S.sections _ p (x (α ∘ awFront q t)))
      (GRes S.sections _ r (y (α ∘ awBack q t)))) =
    gCast S.sections _ _ ((-1 : ℤ) ^ (q * r) • Q.mul _ (p + 1) r
      (GRes S.sections _ (p + 1) (S.d p _ (x (α ∘ awFront q t))))
      (GRes S.sections _ r (y (α ∘ awBack q t)))) +
    (-1 : ℤ) ^ (p + q) • ((-1 : ℤ) ^ (q * (r + 1)) • Q.mul _ p (r + 1)
      (GRes S.sections _ p (x (α ∘ awFront q t)))
      (GRes S.sections _ (r + 1) (S.d r _ (y (α ∘ awBack q t)))))
  rw [map_zsmul, Q.leibniz, smul_add, map_zsmul]
  dsimp only [GRes]
  erw [S.natural, S.natural]
  rw [smul_smul, smul_smul, awFormSign]

private theorem pairOuter_vertical {A : ℕ → LinearSections K X} (P : GProduct A)
    {k : ℕ} (W : Fin k → X.Opens) (p q r t : ℕ)
    (x : GObj A W p q) (y : GObj A W r t)
    (α : Fin (q + t + 1 + 1) → Fin k) :
    (-1 : ℤ) ^ (p + r) • GDelta A W (p + r) (q + t)
        (pairOuter A P.mul W p q r t x y) α =
      GRes A (le_of_eq (inter_finCongr W α
          (by omega : (q + 1) + t + 1 = q + t + 1 + 1))) (p + r)
        (pairOuter A P.mul W p (q + 1) r t ((-1 : ℤ) ^ p • GDelta A W p q x) y
          (α ∘ finCongr (by omega))) +
      (-1 : ℤ) ^ (p + q) • pairOuter A P.mul W p q r (t + 1) x
        ((-1 : ℤ) ^ r • GDelta A W r t y) α := by
  have he : pairOuter A P.mul W p q r t x y =
      (-1 : ℤ) ^ (q * r) • (fun γ ↦ P.mul (opensInter W γ) p r
        (GRes A (opensInter_le_awFront W γ) p (x (γ ∘ awFront q t)))
        (GRes A (opensInter_le_awBack W γ) r (y (γ ∘ awBack q t)))) := rfl
  rw [he, map_zsmul]
  change (-1 : ℤ) ^ (p + r) • (-1 : ℤ) ^ (q * r) •
    (_ : GForm A (opensInter W α) (p + r)) = _
  rw [awPair_delta P, smul_add, smul_add]
  change _ = GRes A _ (p + r) ((-1 : ℤ) ^ ((q + 1) * r) • P.mul _ p r
      (GRes A _ p ((-1 : ℤ) ^ p • GDelta A W p q x _)) (GRes A _ r (y _))) +
    (-1 : ℤ) ^ (p + q) • (-1 : ℤ) ^ (q * r) • P.mul _ p r
      (GRes A _ p (x _)) (GRes A _ r ((-1 : ℤ) ^ r • GDelta A W r t y _))
  rw [map_zsmul, P.natural]
  erw [gRes_comp, gRes_comp]
  simp only [map_zsmul, LinearMap.smul_apply]
  congr 1
  · simp only [smul_smul, ← pow_add]; congr 2; ring
  · simp only [smul_smul, ← pow_add]; congr 2; ring

private theorem formCast_pi {A : ℕ → LinearSections K X} {k p p' q : ℕ}
    (W : Fin k → X.Opens) (e : p = p') (x : GObj A W p q) :
    Eq.ndrec (motive := fun z ↦ GObj A W z q) x e =
      fun α ↦ gCast A (opensInter W α) e (x α) := by
  subst p'; rfl

private def tupleCast {A : ℕ → LinearSections K X} {k q q' : ℕ}
    (W : Fin k → X.Opens) (p : ℕ) (e : q = q') (x : GObj A W p q) : GObj A W p q' :=
  fun α ↦ GRes A (le_of_eq (inter_finCongr W α (congrArg (· + 1) e))) p
    (x (α ∘ finCongr (congrArg (· + 1) e)))

private theorem tupleCast_eq {A : ℕ → LinearSections K X} {k p q q' : ℕ}
    (W : Fin k → X.Opens) (e : q = q') (x : GObj A W p q) :
    tupleCast W p e x = (e ▸ x : GObj A W p q') := by
  subst q'
  funext α
  exact (A p).res_id _ _

private theorem single_qcast (B : KBicomplex K) {N p q q' : ℕ}
    (e : q = q') (h : p + q = N) (x : B.obj p q) :
    B.totSingle (by omega : p + q' = N) (e ▸ x) = B.totSingle h x := by
  subst q'; rfl

section
attribute [local irreducible] pairOuter

private def outerBProduct (S : SectionsComplex K X) (Q : ComplexProduct S)
    {k : ℕ} (W : Fin k → X.Opens) : BProduct (S.outer W) where
  mul := pairOuter S.sections Q.mul W
  horizontal p q r t x y := by
    change GObj S.sections W p q at x
    change GObj S.sections W r t at y
    have he : (S.outer W).dH (p + r) (q + t)
        (pairOuter S.sections Q.mul W p q r t x y) =
      Eq.ndrec (motive := fun z ↦ GObj S.sections W z (q + t))
        (pairOuter S.sections Q.mul W (p + 1) q r t ((S.outer W).dH p q x) y)
        (Nat.succ_add p r) +
      (-1 : ℤ) ^ (p + q) • pairOuter S.sections Q.mul W p q (r + 1) t x
        ((S.outer W).dH r t y) := by
      erw [formCast_pi]
      funext α
      exact pairOuter_horizontal S Q W p q r t x y α
    erw [he, totSingle_add, totSingle_smul, single_cast]
    rfl
  vertical p q r t x y := by
    change GObj S.sections W p q at x
    change GObj S.sections W r t at y
    have he : (-1 : ℤ) ^ (p + r) • (S.outer W).dV (p + r) (q + t)
        (pairOuter S.sections Q.mul W p q r t x y) =
      tupleCast W (p + r) (Nat.succ_add q t)
        (pairOuter S.sections Q.mul W p (q + 1) r t
          ((-1 : ℤ) ^ p • (S.outer W).dV p q x) y) +
      (-1 : ℤ) ^ (p + q) • pairOuter S.sections Q.mul W p q r (t + 1) x
        ((-1 : ℤ) ^ r • (S.outer W).dV r t y) := by
      funext α
      exact pairOuter_vertical Q.toGProduct W p q r t x y α
    have ht := congrArg ((S.outer W).totSingle
      (by omega : (p + r) + (q + t + 1) = (p + q) + (r + t) + 1)) he
    rw [tupleCast_eq, totSingle_smul] at ht
    erw [totSingle_add, totSingle_smul, single_qcast] at ht
    erw [map_zsmul, LinearMap.smul_apply, map_zsmul, totSingle_smul, totSingle_smul] at ht
    exact ht

end

end GenericTotalProduct

section DoublePairingAndAugmentation

variable {K : Type} [CommRing K] {X : Scheme}

attribute [local irreducible] Sec Sec.commRing Sec.algebra

private def ambientComplexProduct (s : X ⟶ Spec (CommRingCat.of K)) :
    ComplexProduct (ambientSections s) where
  mul U p q := (deRhamWedge K (Sec s U) p q).restrictScalars₁₂ K K
  natural h p q x y := deRhamMap_wedge (secRes s h) p q x y
  leibniz U p q x y := by
    apply Subtype.ext
    have hc : ∀ a b (e : a = b) (z : deRhamSec s U a),
        (gCast (ambientSections s).sections U e z).val = z.val := by
      intro a b e z; subst b; rfl
    change (deRhamDiff K (Sec s U) (p + q) (deRhamWedge K (Sec s U) p q x y)).val =
      (gCast (ambientSections s).sections U _
        (deRhamWedge K (Sec s U) (p + 1) q (deRhamDiff K (Sec s U) p x) y)).val +
      (-1 : ℤ) ^ p • (deRhamWedge K (Sec s U) p (q + 1) x
        (deRhamDiff K (Sec s U) q y)).val
    rw [hc]
    exact deRhamDiff_wedge K (Sec s U) p q x y

private theorem innerPure_res (s : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (V : Fin m → X.Opens) {U T : X.Opens} (h : T ≤ U)
    (p q r t : ℕ) (x : (familyBicomplex s (fixedFamily V U)).obj p q)
    (y : (familyBicomplex s (fixedFamily V U)).obj r t) :
    (fixedBicomplexRes s V h).map (p + r) (q + t)
        (pairOuter (ambientSections s).sections (ambientComplexProduct s).mul
          (fixedFamily V U) p q r t x y) =
      pairOuter (ambientSections s).sections (ambientComplexProduct s).mul
        (fixedFamily V T) p q r t
        ((fixedBicomplexRes s V h).map p q x) ((fixedBicomplexRes s V h).map r t y) := by
  funext α
  dsimp only [pairOuter, pi₂, evalRes, ambientComplexProduct, fixedBicomplexRes,
    QcrGysinBTGlobalSupportEnlarge.familyCechRestriction, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, LinearMap.compl₁₂_apply]
  change deRhamSecRes s _ (p + r) ((-1 : ℤ) ^ (q * r) •
      deRhamWedge K (Sec s (opensInter (fixedFamily V U) α)) p r
        (deRhamSecRes s _ p (x (α ∘ awFront q t)))
        (deRhamSecRes s _ r (y (α ∘ awBack q t)))) =
    (-1 : ℤ) ^ (q * r) • deRhamWedge K (Sec s (opensInter (fixedFamily V T) α)) p r
      (deRhamSecRes s _ p (deRhamSecRes s _ p (x (α ∘ awFront q t))))
      (deRhamSecRes s _ r (deRhamSecRes s _ r (y (α ∘ awBack q t))))
  rw [map_zsmul, deRhamMap_wedge]
  apply congrArg (fun z : deRhamSec s (opensInter (fixedFamily V T) α) (p + r) ↦
    (-1 : ℤ) ^ (q * r) • z)
  apply congrArg₂ (fun u v ↦
    deRhamWedge K (Sec s (opensInter (fixedFamily V T) α)) p r u v)
  · exact (deRhamSecRes_comp_apply s _ _ p _).trans
      (deRhamSecRes_comp_apply s _ _ p _).symm
  · exact (deRhamSecRes_comp_apply s _ _ r _).trans
      (deRhamSecRes_comp_apply s _ _ r _).symm

private theorem gCast_total (B : BicomplexSections K X) (U : X.Opens)
    {m n : ℕ} (e : m = n) (x : (B.obj U).totObj m) :
    gCast B.total.sections U e x = cechTotCast (B.obj U) e x := by
  subst n; rfl

private def tailComplexProduct (s : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (V : Fin m → X.Opens) : ComplexProduct (tailSections s V).total where
  mul U n q := totalProduct ((ambientSections s).outer (fixedFamily V U))
    (outerBProduct (ambientSections s) (ambientComplexProduct s) (fixedFamily V U)).mul n q
  natural h n q x y :=
    totalProduct_map (fixedBicomplexRes s V h) _ _ (innerPure_res s V h) n q x y
  leibniz U n q x y := by
    erw [gCast_total]
    exact totalProduct_d ((ambientSections s).outer (fixedFamily V U))
      (outerBProduct (ambientSections s) (ambientComplexProduct s) (fixedFamily V U)) n q x y

/-- The iterated Alexander–Whitney pairing on the double totalization. -/
def PC (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (W : FinAffineCover X) :
    KComplex.GradedPairing (outerTail s V W.open_) (outerTail s V W.open_)
      (outerTail s V W.open_) :=
  totalPairing ((tailSections s V).total.outer W.open_)
    (outerBProduct (tailSections s V).total (tailComplexProduct s V) W.open_)

private def innerPair (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (U : X.Opens) (n q : ℕ) :=
  totalProduct (familyBicomplex s (fixedFamily V U))
    (pairOuter (ambientSections s).sections
      (fun T p r ↦ (deRhamWedge K (Sec s T) p r).restrictScalars₁₂ K K)
      (fixedFamily V U)) n q

private theorem PC_def (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X) (n q : ℕ) :
    (PC s V W).cup (Int.ofNat n) (Int.ofNat q) =
      totalProduct ((tailSections s V).total.outer W.open_)
        (pairOuter (tailSections s V).total.sections (innerPair s V) W.open_) n q := rfl

private def formCast (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
    {p q : ℕ} (h : p = q) : deRhamSec s U p →ₗ[K] deRhamSec s U q :=
  h ▸ LinearMap.id

private def cupPiece (s : X ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover X)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj s W.open_ p₁ q₁) (y : cechObj s W.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin W.m) : deRhamSec s (W.inter α) p :=
  let γ := α ∘ finCongr (by omega : q₁ + q₂ + 1 = q + 1)
  (-1 : ℤ) ^ (q₁ * p₂) • formCast s _ hp
    (deRhamSecRes s (le_of_eq (inter_finCongr W.open_ α (by omega))) (p₁ + p₂)
      (deRhamWedge K (Sec s (W.inter γ)) p₁ p₂
        (deRhamSecRes s (opensInter_le_awFront W.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
        (deRhamSecRes s (opensInter_le_awBack W.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))))

private theorem cupPiece_zero_left (s : X ⟶ Spec (CommRingCat.of K))
    (W : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (y : cechObj s W.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin W.m) : cupPiece s W hp hq 0 y α = 0 := by
  let γ := α ∘ finCongr (by omega : q₁ + q₂ + 1 = q + 1)
  change (-1 : ℤ) ^ (q₁ * p₂) • formCast s _ hp
    (deRhamSecRes s _ (p₁ + p₂) (deRhamWedge K (Sec s (W.inter γ)) p₁ p₂
      (deRhamSecRes s _ p₁ 0) (deRhamSecRes s _ p₂ (y (γ ∘ awBack q₁ q₂))))) = 0
  simp only [map_zero, LinearMap.zero_apply, smul_zero]

private theorem cupPiece_zero_right (s : X ⟶ Spec (CommRingCat.of K))
    (W : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (x : cechObj s W.open_ p₁ q₁)
    (α : Fin (q + 1) → Fin W.m) : cupPiece s W hp hq x 0 α = 0 := by
  let γ := α ∘ finCongr (by omega : q₁ + q₂ + 1 = q + 1)
  change (-1 : ℤ) ^ (q₁ * p₂) • formCast s _ hp
    (deRhamSecRes s _ (p₁ + p₂) (deRhamWedge K (Sec s (W.inter γ)) p₁ p₂
      (deRhamSecRes s _ p₁ (x (γ ∘ awFront q₁ q₂))) (deRhamSecRes s _ p₂ 0))) = 0
  simp only [map_zero, smul_zero]

private theorem cupPiece_single (s : X ⟶ Spec (CommRingCat.of K))
    (W : FinAffineCover X) {p q r t a b : ℕ}
    (x : cechObj s W.open_ p q) (y : cechObj s W.open_ r t)
    (h : PLift (p + r + (q + t) = p + q + (r + t)))
    (ha : a = q) (hb : b = r) {c : ℕ} (hc : c = t)
    (h₁ : p + a = p + q) (h₂ : b + c = r + t)
    (hp : p + b = p + r) (hq : a + c = q + t)
    (α : Fin (q + t + 1) → Fin W.m) :
    cupPiece s W hp hq
        ((cechDeRhamBicomplex s W).totSingle rfl x p a ⟨h₁⟩)
        ((cechDeRhamBicomplex s W).totSingle rfl y b c ⟨h₂⟩) α =
      (cechDeRhamBicomplex s W).totSingle (by omega)
        (cechCupTerm s W p q r t x y) (p + r) (q + t) h α := by
  subst a b c
  erw [KBicomplex.totSingle_self, KBicomplex.totSingle_self, KBicomplex.totSingle_self]
  change (-1 : ℤ) ^ (q * r) • deRhamSecRes s (le_refl _) (p + r) _ = _
  rw [deRhamSecRes_id]
  rfl

private theorem cechCup_single (s : X ⟶ Spec (CommRingCat.of K))
    (W : FinAffineCover X) {m n p q r t : ℕ} (hm : p + q = m) (hn : r + t = n)
    (x : cechObj s W.open_ p q) (y : cechObj s W.open_ r t) :
    cechCup s W m n ((cechDeRhamBicomplex s W).totSingle hm x)
        ((cechDeRhamBicomplex s W).totSingle hn y) =
      (cechDeRhamBicomplex s W).totSingle
        (by omega : (p + r) + (q + t) = m + n) (cechCupTerm s W p q r t x y) := by
  subst m n
  funext a b h α
  by_cases ha : a = p + r
  · subst a
    have hb : b = q + t := by have := h.down; omega
    subst b
    change (∑ i : Fin (p + r + 1), _) = _
    rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (p + r + 1))]
    · rw [dite_eq_left (by change p ≤ p + q ∧ p + q - p ≤ q + t; omega)]
      change cupPiece s W (p₁ := p) (q₁ := p + q - p)
        (p₂ := p + r - p) (q₂ := q + t - (p + q - p))
        (by omega) (by omega) _ _ α = _
      exact cupPiece_single s W x y h (by omega) (by omega) (by omega) _ _ _ _ α
    · intro i _ hi
      split_ifs with hc
      · change cupPiece s W (by omega) (by omega) _ _ α = 0
        have hz := (cechDeRhamBicomplex s W).totSingle_ne_p rfl x
          (⟨by omega⟩ : PLift (i.val + (p + q - i.val) = p + q))
          (by simpa only [ne_eq, Fin.ext_iff] using hi)
        erw [hz]
        exact cupPiece_zero_left s W _ _ _ α
      · rfl
    · simp
  · erw [(cechDeRhamBicomplex s W).totSingle_ne_p _ _ h ha]
    change (∑ i : Fin (a + 1), _) = 0
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hc
    · change cupPiece s W (by omega) (by omega) _ _ α = 0
      by_cases hi : i.val = p
      · have hz := (cechDeRhamBicomplex s W).totSingle_ne_p rfl y
          (⟨by have := h.down; omega⟩ :
            PLift ((a - i.val) + (b - (p + q - i.val)) = r + t))
          (by omega : a - i.val ≠ r)
        erw [hz]
        exact cupPiece_zero_right s W _ _ _ α
      · have hz := (cechDeRhamBicomplex s W).totSingle_ne_p rfl x
          (⟨by omega⟩ : PLift (i.val + (p + q - i.val) = p + q)) hi
        erw [hz]
        exact cupPiece_zero_left s W _ _ _ α
    · rfl

private theorem cechCup_eq_totalProduct (s : X ⟶ Spec (CommRingCat.of K))
    (W : FinAffineCover X) (m n : ℕ) :
    cechCup s W m n = totalProduct (cechDeRhamBicomplex s W)
      (pairOuter (ambientSections s).sections
        (fun U p r ↦ (deRhamWedge K (Sec s U) p r).restrictScalars₁₂ K K) W.open_) m n := by
  apply tot_linear_ext (cechDeRhamBicomplex s W) m
  intro p q hm x
  apply tot_linear_ext (cechDeRhamBicomplex s W) n
  intro r t hn y
  erw [cechCup_single, totalProduct_single]
  rfl

private theorem localAugmentation_single (s : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (V : Fin m → X.Opens) (U : X.Opens) (n : ℕ) (x : deRhamSec s U n) :
    (localAugmentation s V U).f n x =
      (familyBicomplex s (fixedFamily V U)).totSingle (Nat.add_zero n)
        (cechAug s (fixedFamily V U) U (fun _ ↦ inf_le_left) n x) := by
  funext p a h
  cases a with
  | zero =>
    have hp : p = n := by have := h.down; omega
    subst p
    change _ = (familyBicomplex s (fixedFamily V U)).totSingle _ _ n 0 ⟨by omega⟩
    erw [KBicomplex.totSingle_self]
    rfl
  | succ a =>
    have hp : p ≠ n := by have := h.down; omega
    change 0 = (familyBicomplex s (fixedFamily V U)).totSingle _ _ p (a + 1) h
    erw [KBicomplex.totSingle_ne_p _ _ _ _ hp]

private theorem localAugmentation_pair (s : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (V : Fin m → X.Opens) (U : X.Opens) (n q : ℕ)
    (x : deRhamSec s U n) (y : deRhamSec s U q) :
    innerPair s V U n q ((localAugmentation s V U).f n x)
        ((localAugmentation s V U).f q y) =
      (localAugmentation s V U).f (n + q)
        (deRhamWedge K (Sec s U) n q x y) := by
  erw [localAugmentation_single, localAugmentation_single, localAugmentation_single]
  change totalProduct _ _ _ _ _ _ = _
  erw [totalProduct_single]
  apply congrArg ((familyBicomplex s (fixedFamily V U)).totSingle _)
  funext β
  change (-1 : ℤ) ^ (0 * q) • deRhamWedge K _ n q
      (deRhamSecRes s _ n (deRhamSecRes s _ n x))
      (deRhamSecRes s _ q (deRhamSecRes s _ q y)) =
    deRhamSecRes s _ (n + q) (deRhamWedge K _ n q x y)
  rw [zero_mul, pow_zero, one_smul, deRhamMap_wedge]
  apply congrArg₂ (fun u v ↦ deRhamWedge K
    (Sec s (opensInter (fixedFamily V U) β)) n q u v)
  · exact deRhamSecRes_comp_apply s _ _ n x
  · exact deRhamSecRes_comp_apply s _ _ q y

private theorem pairOuter_augmentation (s : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (V : Fin m → X.Opens) (W : FinAffineCover X) (p q r t : ℕ)
    (x : ((ambientSections s).outer W.open_).obj p q)
    (y : ((ambientSections s).outer W.open_).obj r t) :
    ((augmentation s V).outer W.open_).map (p + r) (q + t)
        (pairOuter (ambientSections s).sections
          (fun U p r ↦ (deRhamWedge K (Sec s U) p r).restrictScalars₁₂ K K)
          W.open_ p q r t x y) =
      pairOuter (tailSections s V).total.sections (innerPair s V) W.open_ p q r t
        (((augmentation s V).outer W.open_).map p q x)
        (((augmentation s V).outer W.open_).map r t y) := by
  funext α
  change (localAugmentation s V (opensInter W.open_ α)).f (p + r)
    ((-1 : ℤ) ^ (q * r) • deRhamWedge K _ p r
      (deRhamSecRes s _ p (x (α ∘ awFront q t)))
      (deRhamSecRes s _ r (y (α ∘ awBack q t)))) =
    (-1 : ℤ) ^ (q * r) • innerPair s V (opensInter W.open_ α) p r
      ((fixedBicomplexRes s V (opensInter_le_awFront W.open_ α)).totMap.f p
        ((localAugmentation s V _).f p (x (α ∘ awFront q t))))
      ((fixedBicomplexRes s V (opensInter_le_awBack W.open_ α)).totMap.f r
        ((localAugmentation s V _).f r (y (α ∘ awBack q t))))
  erw [map_zsmul]
  apply congrArg (fun z ↦ (-1 : ℤ) ^ (q * r) • z)
  have hl := (augmentation s V).natural p (opensInter_le_awFront W.open_ α)
    (x (α ∘ awFront q t))
  have hr := (augmentation s V).natural r (opensInter_le_awBack W.open_ α)
    (y (α ∘ awBack q t))
  change (localAugmentation s V _).f p (deRhamSecRes s _ p _) = _ at hl
  change (localAugmentation s V _).f r (deRhamSecRes s _ r _) = _ at hr
  erw [← hl, ← hr]
  exact (localAugmentation_pair s V _ p r _ _).symm

/-- The outer augmentation preserves the frozen iterated cup strictly. -/
theorem hg (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X) (n q : ℤ)
    (u : ((ambientSections s).outer W.open_).tot.obj n)
    (a : ((ambientSections s).outer W.open_).tot.obj q) :
    (outerAugmentation s V W.open_).f (n + q) ((PA s W).cup n q u a) =
      (PC s V W).cup n q ((outerAugmentation s V W.open_).f n u)
        ((outerAugmentation s V W.open_).f q a) := by
  cases n with
  | ofNat n =>
    cases q with
    | ofNat q =>
      change (outerAugmentation s V W.open_).f (Int.ofNat (n + q)) (cechCup s W n q u a) = _
      erw [cechCup_eq_totalProduct, PC_def]
      exact totalProduct_map ((augmentation s V).outer W.open_) _ _
        (pairOuter_augmentation s V W) n q u a
    | negSucc q =>
      change (outerAugmentation s V W.open_).f _ 0 = 0
      exact map_zero _
  | negSucc n =>
    change (outerAugmentation s V W.open_).f _ 0 = 0
    exact map_zero _

end DoublePairingAndAugmentation

/-! ### 4. Vertical augmentation compatibility `hj` -/

section VerticalAugmentation

variable {K : Type} [CommRing K] {X : Scheme}

attribute [local irreducible] Sec Sec.commRing Sec.algebra

private def innerSingle (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X) {r p a b : ℕ} (e : p + a = r)
    (x : DoubleSlot s V W p a b) :
    ((tailSections s V).total.outer W.open_).obj r b :=
  fun α ↦ (familyBicomplex s (fixedFamily V (W.inter α))).totSingle e (x α)

private def doubleSingle (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X) {n p a b : ℕ}
    (e : p + a + b = n) (x : DoubleSlot s V W p a b) :
    ((tailSections s V).total.outer W.open_).totObj n :=
  ((tailSections s V).total.outer W.open_).totSingle e (innerSingle s V W rfl x)

private theorem doubleSingle_self (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X) {n p a b : ℕ}
    (e : p + a + b = n) (x : DoubleSlot s V W p a b)
    (α : Fin (b + 1) → Fin W.m) :
    doubleSingle s V W e x (p + a) b ⟨e⟩ α p a ⟨rfl⟩ = x α := by
  dsimp only [doubleSingle]
  erw [KBicomplex.totSingle_self]
  exact (familyBicomplex s (fixedFamily V (W.inter α))).totSingle_self rfl (x α)

private theorem doubleSingle_ne_p (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X) {n p₀ a₀ b₀ r b p a : ℕ}
    (hn : p₀ + a₀ + b₀ = n) (x : DoubleSlot s V W p₀ a₀ b₀)
    (h : PLift (r + b = n)) (e : PLift (p + a = r))
    (hp : p ≠ p₀) (α : Fin (b + 1) → Fin W.m) :
    doubleSingle s V W hn x r b h α p a e = 0 := by
  dsimp only [doubleSingle, KBicomplex.totSingle]
  split_ifs with hr hb
  · subst r b
    exact (familyBicomplex s (fixedFamily V (W.inter α))).totSingle_ne_p rfl (x α) e hp
  · rfl
  · rfl

private theorem doubleSingle_ne_a (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X) {n p₀ a₀ b₀ r b p a : ℕ}
    (hn : p₀ + a₀ + b₀ = n) (x : DoubleSlot s V W p₀ a₀ b₀)
    (h : PLift (r + b = n)) (e : PLift (p + a = r))
    (ha : a ≠ a₀) (α : Fin (b + 1) → Fin W.m) :
    doubleSingle s V W hn x r b h α p a e = 0 := by
  dsimp only [doubleSingle, KBicomplex.totSingle]
  split_ifs with hr hb
  · subst r b
    exact (familyBicomplex s (fixedFamily V (W.inter α))).totSingle_ne_p
      rfl (x α) e (by have := e.down; omega)
  · rfl
  · rfl

private theorem PC_single (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X)
    {n q r b t c : ℕ} (hn : r + b = n) (hq : t + c = q)
    (x : ((tailSections s V).total.outer W.open_).obj r b)
    (y : ((tailSections s V).total.outer W.open_).obj t c) :
    (PC s V W).cup (Int.ofNat n) (Int.ofNat q)
      (((tailSections s V).total.outer W.open_).totSingle hn x)
      (((tailSections s V).total.outer W.open_).totSingle hq y) =
    ((tailSections s V).total.outer W.open_).totSingle (by omega)
      (pairOuter (tailSections s V).total.sections (innerPair s V) W.open_ r b t c x y) := by
  rw [PC_def]
  exact totalProduct_single _ _ hn hq x y

private theorem innerPair_single (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (U : X.Opens) {n q p a r b : ℕ}
    (hn : p + a = n) (hq : r + b = q)
    (x : cechObj s (fixedFamily V U) p a) (y : cechObj s (fixedFamily V U) r b) :
    innerPair s V U n q
      ((familyBicomplex s (fixedFamily V U)).totSingle hn x)
      ((familyBicomplex s (fixedFamily V U)).totSingle hq y) =
    (familyBicomplex s (fixedFamily V U)).totSingle (by omega)
      (pairOuter (ambientSections s).sections
        (fun T p r ↦ (deRhamWedge K (Sec s T) p r).restrictScalars₁₂ K K)
        (fixedFamily V U) p a r b x y) :=
  totalProduct_single (familyBicomplex s (fixedFamily V U)) _ hn hq x y

private theorem outerSingle_innerSingle (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X) {n r p a b : ℕ}
    (e : r + b = n) (h : p + a = r) (x : DoubleSlot s V W p a b) :
    ((tailSections s V).total.outer W.open_).totSingle e (innerSingle s V W h x) =
      doubleSingle s V W (by omega) x := by
  subst r; rfl

private theorem PC_doubleSingle (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X)
    {n q p₁ a₁ b₁ p₂ a₂ b₂ : ℕ}
    (hn : p₁ + a₁ + b₁ = n) (hq : p₂ + a₂ + b₂ = q)
    (x : DoubleSlot s V W p₁ a₁ b₁) (y : DoubleSlot s V W p₂ a₂ b₂) :
    (PC s V W).cup (Int.ofNat n) (Int.ofNat q)
      (doubleSingle s V W hn x) (doubleSingle s V W hq y) =
    ((tailSections s V).total.outer W.open_).totSingle
      (by omega : ((p₁ + a₁) + (p₂ + a₂)) + (b₁ + b₂) = n + q)
      (fun α ↦ (familyBicomplex s (fixedFamily V (W.inter α))).totSingle
        (by omega : (p₁ + p₂) + (a₁ + a₂) = (p₁ + a₁) + (p₂ + a₂))
        (fun β ↦ doubleCechCupCoefficient s V W p₁ a₁ b₁ p₂ a₂ b₂ α β x y)) := by
  dsimp only [doubleSingle]
  rw [PC_single]
  apply congrArg (((tailSections s V).total.outer W.open_).totSingle _)
  funext α
  change (-1 : ℤ) ^ (b₁ * (p₂ + a₂)) • innerPair s V (W.inter α) _ _
    ((fixedBicomplexRes s V (opensInter_le_awFront W.open_ α)).totMap.f (Int.ofNat (p₁ + a₁))
      ((familyBicomplex s (fixedFamily V _)).totSingle rfl (x (α ∘ awFront b₁ b₂))))
    ((fixedBicomplexRes s V (opensInter_le_awBack W.open_ α)).totMap.f (Int.ofNat (p₂ + a₂))
      ((familyBicomplex s (fixedFamily V _)).totSingle rfl (y (α ∘ awBack b₁ b₂)))) = _
  erw [map_single, map_single, innerPair_single, ← totSingle_smul]
  apply congrArg ((familyBicomplex s (fixedFamily V (W.inter α))).totSingle _)
  funext β
  change (-1 : ℤ) ^ (b₁ * (p₂ + a₂)) • ((-1 : ℤ) ^ (a₁ * p₂) •
      deRhamWedge K (Sec s (opensInter (fixedFamily V (W.inter α)) β)) p₁ p₂
        (deRhamSecRes s _ p₁ (deRhamSecRes s _ p₁
          (x (α ∘ awFront b₁ b₂) (β ∘ awFront a₁ a₂))))
        (deRhamSecRes s _ p₂ (deRhamSecRes s _ p₂
          (y (α ∘ awBack b₁ b₂) (β ∘ awBack a₁ a₂))))) =
    doubleCupSign p₂ a₁ a₂ b₁ • deRhamWedge K
      (Sec s (opensInter (fixedFamily V (W.inter α)) β)) p₁ p₂
        (deRhamSecRes s _ p₁ (x (α ∘ awFront b₁ b₂) (β ∘ awFront a₁ a₂)))
        (deRhamSecRes s _ p₂ (y (α ∘ awBack b₁ b₂) (β ∘ awBack a₁ a₂)))
  refine (smul_smul _ _ _).trans (congrArg₂
    (fun (k : ℤ) (z : deRhamSec s (opensInter (fixedFamily V (W.inter α)) β) (p₁ + p₂)) ↦
      k • z) ?_ ?_)
  · simp only [doubleCupSign, ← pow_add, add_comm]
  · apply congrArg₂ (fun u v ↦ deRhamWedge K
      (Sec s (opensInter (fixedFamily V (W.inter α)) β)) p₁ p₂ u v)
    · exact deRhamSecRes_comp_apply s _ _ p₁ _
    · exact deRhamSecRes_comp_apply s _ _ p₂ _

private def familyCup (s : X ⟶ Spec (CommRingCat.of K)) {k : ℕ}
    (F : Fin k → X.Opens) (n q : ℕ) :=
  totalProduct (familyBicomplex s F)
    (pairOuter (ambientSections s).sections
      (fun T p r ↦ (deRhamWedge K (Sec s T) p r).restrictScalars₁₂ K K) F) n q

private theorem pairOuter_restrict (s : X ⟶ Spec (CommRingCat.of K)) {k l : ℕ}
    (F : Fin k → X.Opens) (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ F (ρ i)) (p a r b : ℕ)
    (x : (familyBicomplex s F).obj p a) (y : (familyBicomplex s F).obj r b) :
    (familyRestriction s F T ρ hρ).map (p + r) (a + b)
      (pairOuter (ambientSections s).sections
        (fun U p r ↦ (deRhamWedge K (Sec s U) p r).restrictScalars₁₂ K K) F p a r b x y) =
    pairOuter (ambientSections s).sections
      (fun U p r ↦ (deRhamWedge K (Sec s U) p r).restrictScalars₁₂ K K) T p a r b
        ((familyRestriction s F T ρ hρ).map p a x)
        ((familyRestriction s F T ρ hρ).map r b y) := by
  funext α
  change deRhamSecRes s _ (p + r) ((-1 : ℤ) ^ (a * r) •
    deRhamWedge K (Sec s (opensInter F (ρ ∘ α))) p r
      (deRhamSecRes s _ p (x ((ρ ∘ α) ∘ awFront a b)))
      (deRhamSecRes s _ r (y ((ρ ∘ α) ∘ awBack a b)))) =
    (-1 : ℤ) ^ (a * r) • deRhamWedge K (Sec s (opensInter T α)) p r
      (deRhamSecRes s _ p (deRhamSecRes s _ p (x (ρ ∘ (α ∘ awFront a b)))))
      (deRhamSecRes s _ r (deRhamSecRes s _ r (y (ρ ∘ (α ∘ awBack a b)))))
  rw [map_zsmul, deRhamMap_wedge]
  apply congrArg (fun z : deRhamSec s (opensInter T α) (p + r) ↦ (-1 : ℤ) ^ (a * r) • z)
  apply congrArg₂ (fun u v ↦ deRhamWedge K (Sec s (opensInter T α)) p r u v)
  · exact (deRhamSecRes_comp_apply s _ _ p _).trans (deRhamSecRes_comp_apply s _ _ p _).symm
  · exact (deRhamSecRes_comp_apply s _ _ r _).trans (deRhamSecRes_comp_apply s _ _ r _).symm

private theorem familyCup_restrict (s : X ⟶ Spec (CommRingCat.of K)) {k l : ℕ}
    (F : Fin k → X.Opens) (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ F (ρ i)) (n q : ℕ)
    (x : (familyBicomplex s F).totObj n) (y : (familyBicomplex s F).totObj q) :
    (familyRestriction s F T ρ hρ).totMap.f (Int.ofNat (n + q)) (familyCup s F n q x y) =
    familyCup s T n q
      ((familyRestriction s F T ρ hρ).totMap.f (Int.ofNat n) x)
      ((familyRestriction s F T ρ hρ).totMap.f (Int.ofNat q) y) :=
  totalProduct_map (familyRestriction s F T ρ hρ) _ _
    (pairOuter_restrict s F T ρ hρ) n q x y

private theorem pairOuter_complement (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (U : X.Opens) (hVle : ∀ i, V i ≤ U)
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
    (p a r b : ℕ) (x : (familyBicomplex s V).obj p a) (y : (familyBicomplex s V).obj r b) :
    (familyComplementPullback s U V hVle hV hcov).map (p + r) (a + b)
      (pairOuter (ambientSections s).sections
        (fun T p r ↦ (deRhamWedge K (Sec s T) p r).restrictScalars₁₂ K K) V p a r b x y) =
    pairOuter (ambientSections (U.ι ≫ s)).sections
      (fun T p r ↦ (deRhamWedge K (Sec (U.ι ≫ s) T) p r).restrictScalars₁₂ K K)
      (complementCover U V hVle hV hcov).open_ p a r b
        ((familyComplementPullback s U V hVle hV hcov).map p a x)
        ((familyComplementPullback s U V hVle hV hcov).map r b y) := by
  funext β
  change deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) (p + r)
    ((-1 : ℤ) ^ (a * r) • deRhamWedge K (Sec s (opensInter V β)) p r
      (deRhamSecRes s _ p (x (β ∘ awFront a b)))
      (deRhamSecRes s _ r (y (β ∘ awBack a b)))) =
    (-1 : ℤ) ^ (a * r) • deRhamWedge K
      (Sec (U.ι ≫ s) ((complementCover U V hVle hV hcov).inter β)) p r
        (deRhamSecRes (U.ι ≫ s) _ p
          (deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) p (x (β ∘ awFront a b))))
        (deRhamSecRes (U.ι ≫ s) _ r
          (deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) r (y (β ∘ awBack a b))))
  rw [map_zsmul, deRhamMap_wedge]
  apply congrArg (fun z : deRhamSec (U.ι ≫ s)
    ((complementCover U V hVle hV hcov).inter β) (p + r) ↦ (-1 : ℤ) ^ (a * r) • z)
  apply congrArg₂ (fun u v ↦ deRhamWedge K
    (Sec (U.ι ≫ s) ((complementCover U V hVle hV hcov).inter β)) p r u v)
  · exact (deRhamSecRes_secPullback (f := U.ι) rfl _ _ _ _ p _).symm
  · exact (deRhamSecRes_secPullback (f := U.ι) rfl _ _ _ _ r _).symm

private theorem PB_familyCup (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X) (U : X.Opens) (hVle : ∀ i, V i ≤ U)
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
    (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i)) (n q : ℕ)
    (w : (familyBicomplex s V).totObj n)
    (a : ((ambientSections s).outer W.open_).totObj q) :
    (PB s U V hVle hV hcov W ρ hρ).cup (Int.ofNat n) (Int.ofNat q) w a =
      familyCup s V n q w ((ambientToComplement s V W ρ hρ).f (Int.ofNat q) a) := by
  apply (complementCochainEquiv s U V hVle hV hcov (Int.ofNat (n + q))).injective
  change (familyComplementPullback s U V hVle hV hcov).totMap.f _ _ =
    (familyComplementPullback s U V hVle hV hcov).totMap.f _ _
  refine (PB_cup s U V hVle hV hcov W ρ hρ
    (Int.ofNat n) (Int.ofNat q) w a).trans ?_
  change cechCup (U.ι ≫ s) (complementCover U V hVle hV hcov) n q _ _ = _
  rw [cechCup_eq_totalProduct]
  exact (totalProduct_map (familyComplementPullback s U V hVle hV hcov) _ _
    (pairOuter_complement s V U hVle hV hcov) n q w
      ((ambientToComplement s V W ρ hρ).f (Int.ofNat q) a)).symm

private theorem verticalAugmentation_single (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X) (n : ℕ)
    (w : (familyBicomplex s V).totObj n) :
    (verticalAugmentation s V W.open_).f (Int.ofNat n) w =
      ((tailSections s V).total.outer W.open_).totSingle (Nat.add_zero n)
        (verticalAugmentationLin s V W.open_ n w) := by
  funext r b h
  cases b with
  | zero =>
    have hr : r = n := by have := h.down; omega
    subst r
    change _ = ((tailSections s V).total.outer W.open_).totSingle _ _ n 0 ⟨by omega⟩
    erw [KBicomplex.totSingle_self]
    rfl
  | succ b =>
    have hr : r ≠ n := by have := h.down; omega
    change 0 = ((tailSections s V).total.outer W.open_).totSingle _ _ r (b + 1) h
    erw [KBicomplex.totSingle_ne_p _ _ _ _ hr]

private theorem familyRestriction_fixed_comp (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) {T U : X.Opens} (h : T ≤ U) (n : ℕ)
    (w : (familyBicomplex s V).totObj n) :
    (fixedBicomplexRes s V h).totMap.f (Int.ofNat n)
      ((familyRestriction s V (fixedFamily V U) id (fun _ ↦ inf_le_right)).totMap.f
        (Int.ofNat n) w) =
    (familyRestriction s V (fixedFamily V T) id (fun _ ↦ inf_le_right)).totMap.f
      (Int.ofNat n) w := by
  funext p a e β
  change deRhamSecRes s _ p (deRhamSecRes s _ p (w p a e β)) =
    deRhamSecRes s _ p (w p a e β)
  exact deRhamSecRes_comp_apply s _ _ p _

private theorem verticalAugmentation_pair (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
    (V : Fin m → X.Opens) (W : FinAffineCover X) (n q : ℕ)
    (w : (familyBicomplex s V).totObj n) (z : (familyBicomplex s V).totObj q) :
    (verticalAugmentation s V W.open_).f (Int.ofNat (n + q)) (familyCup s V n q w z) =
      (PC s V W).cup (Int.ofNat n) (Int.ofNat q)
        ((verticalAugmentation s V W.open_).f (Int.ofNat n) w)
        ((verticalAugmentation s V W.open_).f (Int.ofNat q) z) := by
  erw [verticalAugmentation_single, verticalAugmentation_single, verticalAugmentation_single,
    PC_single]
  apply congrArg (((tailSections s V).total.outer W.open_).totSingle _)
  funext α
  change (familyRestriction s V (fixedFamily V (W.inter α)) id
    (fun _ ↦ inf_le_right)).totMap.f (Int.ofNat (n + q)) (familyCup s V n q w z) =
    (-1 : ℤ) ^ (0 * q) • innerPair s V (W.inter α) n q
      ((fixedBicomplexRes s V (opensInter_le_awFront (q₁ := 0) (q₂ := 0) W.open_ α)).totMap.f (Int.ofNat n)
        ((familyRestriction s V (fixedFamily V (W.inter (α ∘ awFront 0 0))) id
          (fun _ ↦ inf_le_right)).totMap.f (Int.ofNat n) w))
      ((fixedBicomplexRes s V (opensInter_le_awBack (q₁ := 0) (q₂ := 0) W.open_ α)).totMap.f (Int.ofNat q)
        ((familyRestriction s V (fixedFamily V (W.inter (α ∘ awBack 0 0))) id
          (fun _ ↦ inf_le_right)).totMap.f (Int.ofNat q) z))
  rw [zero_mul, pow_zero, one_smul, familyRestriction_fixed_comp, familyRestriction_fixed_comp]
  exact familyCup_restrict s V (fixedFamily V (W.inter α)) id (fun _ ↦ inf_le_right) n q w z

/-- Vertical augmentation strictly preserves the complement right cup action. -/
theorem hj (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) {m : ℕ}
    (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U)
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
    (W : FinAffineCover X) (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (n q : ℤ) (w : (familyBicomplex s V).tot.obj n)
    (a : ((ambientSections s).outer W.open_).tot.obj q) :
    (verticalAugmentation s V W.open_).f (n + q)
      ((PB s U V hVle hV hcov W ρ hρ).cup n q w a) =
    (PC s V W).cup n q ((verticalAugmentation s V W.open_).f n w)
      (((verticalAugmentation s V W.open_).comp (ambientToComplement s V W ρ hρ)).f q a) := by
  cases n with
  | ofNat n =>
    cases q with
    | ofNat q =>
      exact (congrArg ((verticalAugmentation s V W.open_).f (Int.ofNat (n + q)))
        (PB_familyCup s V W U hVle hV hcov ρ hρ n q w a)).trans
          (verticalAugmentation_pair s V W n q w
            ((ambientToComplement s V W ρ hρ).f (Int.ofNat q) a))
    | negSucc q =>
      have ha : a = 0 := Subsingleton.elim (α := PUnit) _ _
      simp only [ha, map_zero]
  | negSucc n =>
    have hw : w = 0 := Subsingleton.elim (α := PUnit) _ _
    simp only [hw, map_zero, LinearMap.zero_apply]

end VerticalAugmentation

/-! ### 5. Double-Čech prism Leibniz identity -/

section PrismLeibniz

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
variable (V : Fin m → X.Opens) (W : FinAffineCover X)

attribute [local irreducible] Sec Sec.commRing Sec.algebra

private theorem mixedTuple_inter (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    {a b : ℕ} (α : Fin (b + 1) → Fin W.m) (β : Fin (a + 1) → Fin m) :
    opensInter (fixedFamily V (W.inter α)) β ≤ opensInter W.open_ (mixedTuple ρ α β) := by
  refine le_iInf fun i ↦ ?_
  dsimp only [mixedTuple]
  split_ifs with h
  · exact ((opensInter_le (fixedFamily V (W.inter α)) β 0).trans inf_le_left).trans
      (opensInter_le W.open_ α ⟨i.val, h⟩)
  · exact ((opensInter_le (fixedFamily V (W.inter α)) β
      ⟨i.val - (b + 1), by omega⟩).trans inf_le_right).trans (hρ _)

private def prismPiece (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (p c a b : ℕ) (e : b + a + 1 = c) (x : cechObj s W.open_ p c) :
    DoubleSlot s V W p a b := fun α β ↦
  prismSign p a b • deRhamSecRes s
    ((mixedTuple_inter V W ρ hρ α β).trans
      (le_of_eq (inter_finCongr W.open_ (mixedTuple ρ α β) (congrArg (· + 1) e.symm)))) p
    (x (mixedTuple ρ α β ∘ finCongr (congrArg (· + 1) e.symm)))

private def prismNat (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i)) (n : ℕ) :
    ((ambientSections s).outer W.open_).totObj (n + 1) →ₗ[K]
      ((tailSections s V).total.outer W.open_).totObj n :=
  ((outerTail s V W.open_).objEq
    (add_sub_cancel_right (Int.ofNat n) 1)).toLinearMap.comp
      ((doubleCechPrismHomotopy s V W ρ hρ).h (Int.ofNat (n + 1)))

private theorem prismNat_coefficient (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    {n p a b : ℕ} (h : p + a + b = n)
    (x : ((ambientSections s).outer W.open_).totObj (n + 1))
    (α : Fin (b + 1) → Fin W.m) (β : Fin (a + 1) → Fin m) :
    prismNat s V W ρ hρ n x (p + a) b ⟨h⟩ α p a ⟨rfl⟩ β =
      prismSign p a b • deRhamSecRes s (mixedTuple_inter V W ρ hρ α β) p
        (x p (b + a + 1) ⟨by omega⟩ (mixedTuple ρ α β)) := by
  subst n
  exact doubleCechPrismHomotopy_coefficient s V W ρ hρ p a b x α β
    (mixedTuple_inter V W ρ hρ α β)

private theorem prismNat_single_component (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    {n p c a b : ℕ} (hn : p + c = n + 1) (h : p + a + b = n) (x : cechObj s W.open_ p c)
    (α : Fin (b + 1) → Fin W.m) (β : Fin (a + 1) → Fin m) :
    prismNat s V W ρ hρ n
      (((ambientSections s).outer W.open_).totSingle hn x) (p + a) b ⟨h⟩ α p a ⟨rfl⟩ β =
      prismPiece s V W ρ hρ p c a b (by omega) x α β := by
  have hc : c = b + a + 1 := by omega
  subst c
  erw [prismNat_coefficient, KBicomplex.totSingle_self]
  rfl

private theorem prismNat_single_ne_p (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    {n p₀ c r b p a : ℕ} (hn : p₀ + c = n + 1) (x : cechObj s W.open_ p₀ c)
    (e : PLift (r + b = n)) (h : PLift (p + a = r)) (hp : p ≠ p₀)
    (α : Fin (b + 1) → Fin W.m) (β : Fin (a + 1) → Fin m) :
    prismNat s V W ρ hρ n (((ambientSections s).outer W.open_).totSingle hn x)
      r b e α p a h β = 0 := by
  have hr : r = p + a := h.down.symm
  subst r
  erw [prismNat_coefficient]
  erw [((ambientSections s).outer W.open_).totSingle_ne_p hn x ⟨by have := e.down; omega⟩ hp]
  change prismSign p a b • deRhamSecRes s _ p 0 = 0
  rw [map_zero, smul_zero]

private theorem prismNat_single_sum (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (p c : ℕ) (x : cechObj s W.open_ p (c + 1)) :
    prismNat s V W ρ hρ (p + c)
      (((ambientSections s).outer W.open_).totSingle (by omega) x) =
      ∑ j : Fin (c + 1), doubleSingle s V W
        (by omega : p + (c - j.val) + j.val = p + c)
        (prismPiece s V W ρ hρ p (c + 1) (c - j.val) j.val (by omega) x) := by
  funext r b e α t a h β
  repeat' erw [Finset.sum_apply]
  by_cases hp : t = p
  · subst t
    have hr : r = p + a := h.down.symm
    subst r
    have ha : a = c - b := by have := e.down; omega
    subst a
    rw [Finset.sum_eq_single (⟨b, by have := e.down; omega⟩ : Fin (c + 1))]
    · erw [doubleSingle_self]
      exact prismNat_single_component s V W ρ hρ _ _ x α β
    · intro j _ hj
      have hj' : j.val ≠ b := by simpa only [ne_eq, Fin.ext_iff] using hj
      have hne : c - b ≠ c - j.val := by have := j.isLt; have := e.down; omega
      exact congrFun (doubleSingle_ne_a s V W _ _ e ⟨rfl⟩ hne α) β
    · simp
  · erw [prismNat_single_ne_p s V W ρ hρ _ x e h hp α β]
    symm
    apply Finset.sum_eq_zero
    intro j _
    exact congrFun (doubleSingle_ne_p s V W _ _ e h hp α) β

private theorem prism_single_zero (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (p : ℕ) (x : cechObj s W.open_ p 0) :
    (doubleCechPrismHomotopy s V W ρ hρ).h (Int.ofNat p)
      (((ambientSections s).outer W.open_).totSingle (Nat.add_zero p) x) = 0 := by
  cases p with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ p =>
    apply ((outerTail s V W.open_).objEq (add_sub_cancel_right (Int.ofNat p) 1)).injective
    rw [map_zero]
    change prismNat s V W ρ hρ p
      (((ambientSections s).outer W.open_).totSingle (Nat.add_zero (p + 1)) x) = 0
    funext r b e α t a h β
    exact prismNat_single_ne_p s V W ρ hρ (n := p) (p₀ := p + 1) (c := 0) rfl x e h
      (by have := e.down; have := h.down; omega) α β

private def zDoubleSingle (n : ℤ) {p a b : ℕ} (h : ((p + a + b : ℕ) : ℤ) = n)
    (x : DoubleSlot s V W p a b) : (outerTail s V W.open_).obj n :=
  (outerTail s V W.open_).objEq h (doubleSingle s V W rfl x)

private theorem zDoubleSingle_nat {n p a b : ℕ} (h : ((p + a + b : ℕ) : ℤ) = (n : ℤ))
    (x : DoubleSlot s V W p a b) :
    zDoubleSingle s V W (n : ℤ) h x = doubleSingle s V W (by omega) x := by
  have he : p + a + b = n := by omega
  subst n; rfl

private theorem zDoubleSingle_objEq {n q : ℤ} {p a b : ℕ}
    (h : n = q) (e : ((p + a + b : ℕ) : ℤ) = n) (x : DoubleSlot s V W p a b) :
    (outerTail s V W.open_).objEq h (zDoubleSingle s V W n e x) =
      zDoubleSingle s V W q (e.trans h) x :=
  KComplex.objEq_objEq_apply (C := outerTail s V W.open_) e h (doubleSingle s V W rfl x)

private theorem prism_single_sum (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (p c : ℕ) (x : cechObj s W.open_ p c) :
    (doubleCechPrismHomotopy s V W ρ hρ).h ((p + c : ℕ) : ℤ)
      (((ambientSections s).outer W.open_).totSingle rfl x) =
    ∑ j : Fin c, zDoubleSingle s V W (((p + c : ℕ) : ℤ) - 1)
      (by omega : ((p + (c - 1 - j.val) + j.val : ℕ) : ℤ) = ((p + c : ℕ) : ℤ) - 1)
      (prismPiece s V W ρ hρ p c (c - 1 - j.val) j.val (by omega) x) := by
  cases c with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact prism_single_zero s V W ρ hρ p x
  | succ c =>
    apply ((outerTail s V W.open_).objEq
      (by omega : ((p + (c + 1) : ℕ) : ℤ) - 1 = ((p + c : ℕ) : ℤ))).injective
    rw [map_sum]
    change prismNat s V W ρ hρ (p + c) _ = _
    rw [prismNat_single_sum]
    apply Finset.sum_congr rfl
    intro j _
    erw [zDoubleSingle_objEq, zDoubleSingle_nat]
    rfl

private theorem doubleSingle_zsmul {n p a b : ℕ} (h : p + a + b = n)
    (k : ℤ) (x : DoubleSlot s V W p a b) :
    doubleSingle s V W h (k • x) = k • doubleSingle s V W h x := by
  dsimp only [doubleSingle]
  rw [← totSingle_smul]
  apply congrArg (((tailSections s V).total.outer W.open_).totSingle h)
  funext α
  exact totSingle_smul (familyBicomplex s (fixedFamily V (W.inter α))) rfl k (x α)

private theorem zDoubleSingle_zsmul {n : ℤ} {p a b : ℕ}
    (h : ((p + a + b : ℕ) : ℤ) = n) (k : ℤ) (x : DoubleSlot s V W p a b) :
    zDoubleSingle s V W n h (k • x) = k • zDoubleSingle s V W n h x :=
  (congrArg ((outerTail s V W.open_).objEq h)
    (doubleSingle_zsmul s V W rfl k x)).trans
      (map_zsmul ((outerTail s V W.open_).objEq h) _ _)

private def zAmbientSingle (n : ℤ) {p c : ℕ} (h : ((p + c : ℕ) : ℤ) = n)
    (x : cechObj s W.open_ p c) : ((ambientSections s).outer W.open_).tot.obj n :=
  ((ambientSections s).outer W.open_).tot.objEq h
    (((ambientSections s).outer W.open_).totSingle rfl x)

private theorem zAmbientSingle_nat {n p c : ℕ} (h : ((p + c : ℕ) : ℤ) = (n : ℤ))
    (x : cechObj s W.open_ p c) :
    zAmbientSingle s W (n : ℤ) h x =
      ((ambientSections s).outer W.open_).totSingle (by omega) x := by
  have he : p + c = n := by omega
  subst n; rfl

private theorem prism_zAmbient_sum (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    {n : ℤ} {p c : ℕ} (h : ((p + c : ℕ) : ℤ) = n)
    (x : cechObj s W.open_ p c) :
    (doubleCechPrismHomotopy s V W ρ hρ).h n (zAmbientSingle s W n h x) =
    ∑ j : Fin c, zDoubleSingle s V W (n - 1)
      (by omega : ((p + (c - 1 - j.val) + j.val : ℕ) : ℤ) = n - 1)
      (prismPiece s V W ρ hρ p c (c - 1 - j.val) j.val (by omega) x) := by
  subst n
  exact prism_single_sum s V W ρ hρ p c x

private theorem PC_zDoubleSingle {n q : ℤ} {p₁ a₁ b₁ p₂ a₂ b₂ : ℕ}
    (hn : ((p₁ + a₁ + b₁ : ℕ) : ℤ) = n) (hq : ((p₂ + a₂ + b₂ : ℕ) : ℤ) = q)
    (x : DoubleSlot s V W p₁ a₁ b₁) (y : DoubleSlot s V W p₂ a₂ b₂) :
    (PC s V W).cup n q (zDoubleSingle s V W n hn x) (zDoubleSingle s V W q hq y) =
    zDoubleSingle s V W (n + q)
      (by omega : (((p₁ + p₂) + (a₁ + a₂) + (b₁ + b₂) : ℕ) : ℤ) = n + q)
      (fun α β ↦ doubleCechCupCoefficient s V W p₁ a₁ b₁ p₂ a₂ b₂ α β x y) := by
  subst n q
  erw [zDoubleSingle_nat, zDoubleSingle_nat,
    zDoubleSingle_nat (n := (p₁ + a₁ + b₁) + (p₂ + a₂ + b₂))]
  exact (PC_doubleSingle s V W rfl rfl x y).trans (outerSingle_innerSingle s V W _ _ _)

private def gSlot (p c : ℕ) (x : cechObj s W.open_ p c) : DoubleSlot s V W p 0 c :=
  fun α ↦ cechAug s (fixedFamily V (W.inter α)) (W.inter α) (fun _ ↦ inf_le_left) p (x α)

private def fSlot (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (p c : ℕ) (x : cechObj s W.open_ p c) : cechObj s V p c :=
  fun β ↦ deRhamSecRes s (refinementInter W.open_ V ρ hρ β) p (x (ρ ∘ β))

private def vSlot (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (p c : ℕ) (x : cechObj s W.open_ p c) : DoubleSlot s V W p c 0 :=
  fun α β ↦ deRhamSecRes s
    (refinementInter W.open_ (fixedFamily V (W.inter α)) ρ
      (fun i ↦ inf_le_right.trans (hρ i)) β) p (x (ρ ∘ β))

private theorem g_single (p c : ℕ) (x : cechObj s W.open_ p c) :
    (outerAugmentation s V W.open_).f ((p + c : ℕ) : ℤ)
      (((ambientSections s).outer W.open_).totSingle rfl x) =
    doubleSingle s V W (by omega : p + 0 + c = p + c) (gSlot s V W p c x) := by
  change ((augmentation s V).outer W.open_).totMap.f ((p + c : ℕ) : ℤ)
    (((ambientSections s).outer W.open_).totSingle rfl x) = _
  erw [map_single]
  apply congrArg (((tailSections s V).total.outer W.open_).totSingle _)
  funext α
  exact localAugmentation_single s V (W.inter α) p (x α)

private theorem f_single (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (p c : ℕ) (x : cechObj s W.open_ p c) :
    (ambientToComplement s V W ρ hρ).f ((p + c : ℕ) : ℤ)
      (((ambientSections s).outer W.open_).totSingle rfl x) =
    (familyBicomplex s V).totSingle rfl (fSlot s V W ρ hρ p c x) :=
  map_single (familyRestriction s W.open_ V ρ hρ) rfl x

private theorem jf_single (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (p c : ℕ) (x : cechObj s W.open_ p c) :
    ((verticalAugmentation s V W.open_).comp (ambientToComplement s V W ρ hρ)).f
      ((p + c : ℕ) : ℤ) (((ambientSections s).outer W.open_).totSingle rfl x) =
    doubleSingle s V W (Nat.add_zero (p + c)) (vSlot s V W ρ hρ p c x) := by
  change (verticalAugmentation s V W.open_).f ((p + c : ℕ) : ℤ)
    ((ambientToComplement s V W ρ hρ).f ((p + c : ℕ) : ℤ)
      (((ambientSections s).outer W.open_).totSingle rfl x)) = _
  erw [f_single, verticalAugmentation_single]
  apply congrArg (((tailSections s V).total.outer W.open_).totSingle _)
  funext α
  change (familyRestriction s V (fixedFamily V (W.inter α)) id
    (fun _ ↦ inf_le_right)).totMap.f ((p + c : ℕ) : ℤ)
      ((familyBicomplex s V).totSingle rfl (fSlot s V W ρ hρ p c x)) =
    (familyBicomplex s (fixedFamily V (W.inter α))).totSingle rfl (vSlot s V W ρ hρ p c x α)
  erw [map_single]
  apply congrArg ((familyBicomplex s (fixedFamily V (W.inter α))).totSingle rfl)
  funext β
  exact deRhamSecRes_comp_apply s _ _ p _

private theorem g_zAmbientSingle {n : ℤ} {p c : ℕ} (hn : ((p + c : ℕ) : ℤ) = n)
    (x : cechObj s W.open_ p c) :
    (outerAugmentation s V W.open_).f n (zAmbientSingle s W n hn x) =
      zDoubleSingle s V W n (by omega : ((p + 0 + c : ℕ) : ℤ) = n) (gSlot s V W p c x) := by
  subst n
  erw [zAmbientSingle_nat, zDoubleSingle_nat]
  exact g_single s V W p c x

private theorem jf_zAmbientSingle (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    {n : ℤ} {p c : ℕ} (hn : ((p + c : ℕ) : ℤ) = n) (x : cechObj s W.open_ p c) :
    ((verticalAugmentation s V W.open_).comp (ambientToComplement s V W ρ hρ)).f n
      (zAmbientSingle s W n hn x) =
      zDoubleSingle s V W n (by omega : ((p + c + 0 : ℕ) : ℤ) = n)
        (vSlot s V W ρ hρ p c x) := by
  subst n
  erw [zAmbientSingle_nat, zDoubleSingle_nat]
  exact jf_single s V W ρ hρ p c x

private theorem PA_zAmbientSingle {n q : ℤ} {p c r t : ℕ}
    (hn : ((p + c : ℕ) : ℤ) = n) (hq : ((r + t : ℕ) : ℤ) = q)
    (x : cechObj s W.open_ p c) (y : cechObj s W.open_ r t) :
    (PA s W).cup n q (zAmbientSingle s W n hn x) (zAmbientSingle s W q hq y) =
    zAmbientSingle s W (n + q) (by omega : (((p + r) + (c + t) : ℕ) : ℤ) = n + q)
      (cechCupTerm s W p c r t x y) := by
  subst n q
  erw [zAmbientSingle_nat, zAmbientSingle_nat, zAmbientSingle_nat (n := (p + c) + (r + t))]
  exact cechCup_single s W rfl rfl x y

private theorem mixedTuple_front_inner (ρ : Fin m → Fin W.m) (a₁ a₂ b : ℕ)
    (α : Fin (b + 1) → Fin W.m) (β : Fin (a₁ + a₂ + 1) → Fin m) :
    (mixedTuple ρ α β ∘ finCongr
      (by omega : (b + a₁ + 1 + a₂) + 1 = (b + (a₁ + a₂) + 1) + 1)) ∘
        awFront (b + a₁ + 1) a₂ = mixedTuple ρ α (β ∘ awFront a₁ a₂) := by
  funext i
  dsimp only [Function.comp_apply, finCongr, Equiv.coe_fn_mk, Fin.cast, awFront, mixedTuple]

private theorem mixedTuple_back_inner (ρ : Fin m → Fin W.m) (a₁ a₂ b : ℕ)
    (α : Fin (b + 1) → Fin W.m) (β : Fin (a₁ + a₂ + 1) → Fin m) :
    (mixedTuple ρ α β ∘ finCongr
      (by omega : (b + a₁ + 1 + a₂) + 1 = (b + (a₁ + a₂) + 1) + 1)) ∘
        awBack (b + a₁ + 1) a₂ = ρ ∘ (β ∘ awBack a₁ a₂) := by
  funext i
  dsimp only [Function.comp_apply, finCongr, Equiv.coe_fn_mk, Fin.cast, awBack, mixedTuple]
  rw [dite_eq_right (by omega)]
  apply congrArg ρ
  apply congrArg β
  apply Fin.ext
  change b + a₁ + 1 + i.val - (b + 1) = a₁ + i.val
  omega

private theorem mixedTuple_front_outer (ρ : Fin m → Fin W.m) (a b₁ b₂ : ℕ)
    (α : Fin (b₁ + b₂ + 1) → Fin W.m) (β : Fin (0 + a + 1) → Fin m) :
    (mixedTuple ρ α β ∘ finCongr
      (by omega : (b₁ + (b₂ + a + 1)) + 1 = ((b₁ + b₂) + (0 + a) + 1) + 1)) ∘
        awFront b₁ (b₂ + a + 1) = α ∘ awFront b₁ b₂ := by
  funext i
  dsimp only [Function.comp_apply, finCongr, Equiv.coe_fn_mk, Fin.cast, awFront, mixedTuple]
  rw [dite_eq_left (by have := i.isLt; omega)]

private theorem mixedTuple_back_outer (ρ : Fin m → Fin W.m) (a b₁ b₂ : ℕ)
    (α : Fin (b₁ + b₂ + 1) → Fin W.m) (β : Fin (0 + a + 1) → Fin m) :
    (mixedTuple ρ α β ∘ finCongr
      (by omega : (b₁ + (b₂ + a + 1)) + 1 = ((b₁ + b₂) + (0 + a) + 1) + 1)) ∘
        awBack b₁ (b₂ + a + 1) = mixedTuple ρ (α ∘ awBack b₁ b₂) (β ∘ awBack 0 a) := by
  funext i
  dsimp only [Function.comp_apply, finCongr, Equiv.coe_fn_mk, Fin.cast, awBack, mixedTuple]
  by_cases h : i.val < b₂ + 1
  · rw [dite_eq_left (by omega), dite_eq_left h]
  · rw [dite_eq_right (by omega), dite_eq_right h]
    apply congrArg ρ
    apply congrArg β
    apply Fin.ext
    change b₁ + i.val - (b₁ + b₂ + 1) = 0 + (i.val - (b₂ + 1))
    omega

private theorem res_cochain_congr {k p c : ℕ} (F : Fin k → X.Opens)
    {γ δ : Fin (c + 1) → Fin k} (e : γ = δ) {T : X.Opens}
    (hγ : T ≤ opensInter F γ) (hδ : T ≤ opensInter F δ) (x : cechObj s F p c) :
    deRhamSecRes s hγ p (x γ) = deRhamSecRes s hδ p (x δ) := by
  subst δ; rfl

private theorem prismPiece_cup_inner (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (p₁ p₂ a₁ a₂ b : ℕ)
    (x : cechObj s W.open_ p₁ (b + a₁ + 1)) (y : cechObj s W.open_ p₂ a₂) :
    prismPiece s V W ρ hρ (p₁ + p₂) (b + a₁ + 1 + a₂) (a₁ + a₂) b (by omega)
      (cechCupTerm s W p₁ (b + a₁ + 1) p₂ a₂ x y) =
    (fun α β ↦ doubleCechCupCoefficient s V W p₁ a₁ b p₂ a₂ 0 α β
      (prismPiece s V W ρ hρ p₁ (b + a₁ + 1) a₁ b rfl x)
      (vSlot s V W ρ hρ p₂ a₂ y)) := by
  funext α β
  let γ : Fin (b + a₁ + 1 + a₂ + 1) → Fin W.m :=
    mixedTuple ρ α β ∘ finCongr (by omega)
  change prismSign (p₁ + p₂) (a₁ + a₂) b • deRhamSecRes s _ (p₁ + p₂)
    ((-1 : ℤ) ^ ((b + a₁ + 1) * p₂) • deRhamWedge K (Sec s (W.inter γ)) p₁ p₂
      (deRhamSecRes s _ p₁ (x (γ ∘ awFront (b + a₁ + 1) a₂)))
      (deRhamSecRes s _ p₂ (y (γ ∘ awBack (b + a₁ + 1) a₂)))) =
    doubleCupSign p₂ a₁ a₂ b • deRhamWedge K
      (Sec s (opensInter (fixedFamily V (W.inter α)) β)) p₁ p₂
        (deRhamSecRes s _ p₁ (prismSign p₁ a₁ b • deRhamSecRes s _ p₁
          (x (mixedTuple ρ α (β ∘ awFront a₁ a₂)))))
        (deRhamSecRes s _ p₂ (deRhamSecRes s _ p₂ (y (ρ ∘ (β ∘ awBack a₁ a₂)))))
  simp only [map_zsmul, LinearMap.smul_apply, smul_smul, deRhamMap_wedge]
  apply congrArg₂ (fun (k : ℤ)
    (z : deRhamSec s (opensInter (fixedFamily V (W.inter α)) β) (p₁ + p₂)) ↦ k • z)
  · simpa only [mul_comm] using prismSign_inner p₁ p₂ a₁ a₂ b
  · apply congrArg₂ (fun u v ↦ deRhamWedge K
      (Sec s (opensInter (fixedFamily V (W.inter α)) β)) p₁ p₂ u v)
    · exact (deRhamSecRes_comp_apply s _ _ p₁ _).trans
        ((res_cochain_congr s W.open_ (mixedTuple_front_inner W ρ a₁ a₂ b α β) _ _ x).trans
          (deRhamSecRes_comp_apply s _ _ p₁ _).symm)
    · exact (deRhamSecRes_comp_apply s _ _ p₂ _).trans
        ((res_cochain_congr s W.open_ (mixedTuple_back_inner W ρ a₁ a₂ b α β) _ _ y).trans
          (deRhamSecRes_comp_apply s _ _ p₂ _).symm)

private theorem prismPiece_cup_outer (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (p₁ p₂ a b₁ b₂ : ℕ)
    (x : cechObj s W.open_ p₁ b₁) (y : cechObj s W.open_ p₂ (b₂ + a + 1)) :
    prismPiece s V W ρ hρ (p₁ + p₂) (b₁ + (b₂ + a + 1)) (0 + a) (b₁ + b₂) (by omega)
      (cechCupTerm s W p₁ b₁ p₂ (b₂ + a + 1) x y) =
    (-1 : ℤ) ^ (p₁ + b₁) •
      (fun α β ↦ doubleCechCupCoefficient s V W p₁ 0 b₁ p₂ a b₂ α β
        (gSlot s V W p₁ b₁ x)
        (prismPiece s V W ρ hρ p₂ (b₂ + a + 1) a b₂ rfl y)) := by
  funext α β
  let γ : Fin (b₁ + (b₂ + a + 1) + 1) → Fin W.m :=
    mixedTuple ρ α β ∘ finCongr (by omega)
  change prismSign (p₁ + p₂) (0 + a) (b₁ + b₂) • deRhamSecRes s _ (p₁ + p₂)
    ((-1 : ℤ) ^ (b₁ * p₂) • deRhamWedge K (Sec s (W.inter γ)) p₁ p₂
      (deRhamSecRes s _ p₁ (x (γ ∘ awFront b₁ (b₂ + a + 1))))
      (deRhamSecRes s _ p₂ (y (γ ∘ awBack b₁ (b₂ + a + 1))))) =
    (-1 : ℤ) ^ (p₁ + b₁) • (doubleCupSign p₂ 0 a b₁ • deRhamWedge K
      (Sec s (opensInter (fixedFamily V (W.inter α)) β)) p₁ p₂
        (deRhamSecRes s _ p₁ (deRhamSecRes s _ p₁ (x (α ∘ awFront b₁ b₂))))
        (deRhamSecRes s _ p₂ (prismSign p₂ a b₂ • deRhamSecRes s _ p₂
          (y (mixedTuple ρ (α ∘ awBack b₁ b₂) (β ∘ awBack 0 a))))))
  simp only [map_zsmul, smul_smul, deRhamMap_wedge]
  apply congrArg₂ (fun (k : ℤ)
    (z : deRhamSec s (opensInter (fixedFamily V (W.inter α)) β) (p₁ + p₂)) ↦ k • z)
  · simpa only [zero_add, mul_assoc, mul_comm, mul_left_comm] using
      prismSign_outer p₁ p₂ a b₁ b₂
  · apply congrArg₂ (fun u v ↦ deRhamWedge K
      (Sec s (opensInter (fixedFamily V (W.inter α)) β)) p₁ p₂ u v)
    · exact (deRhamSecRes_comp_apply s _ _ p₁ _).trans
        ((res_cochain_congr s W.open_ (mixedTuple_front_outer W ρ a b₁ b₂ α β) _ _ x).trans
          (deRhamSecRes_comp_apply s _ _ p₁ _).symm)
    · exact (deRhamSecRes_comp_apply s _ _ p₂ _).trans
        ((res_cochain_congr s W.open_ (mixedTuple_back_outer W ρ a b₁ b₂ α β) _ _ y).trans
          (deRhamSecRes_comp_apply s _ _ p₂ _).symm)

private theorem prism_inner_z (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    {N : ℤ} {p₁ p₂ c₁ a₁ a₂ a b : ℕ}
    (hc : c₁ = b + a₁ + 1) (ha : a = a₁ + a₂)
    (hN : (((p₁ + p₂) + a + b : ℕ) : ℤ) = N)
    (x : cechObj s W.open_ p₁ c₁) (y : cechObj s W.open_ p₂ a₂) :
    zDoubleSingle s V W N hN
      (prismPiece s V W ρ hρ (p₁ + p₂) (c₁ + a₂) a b (by omega)
        (cechCupTerm s W p₁ c₁ p₂ a₂ x y)) =
    zDoubleSingle s V W N (by omega : (((p₁ + p₂) + (a₁ + a₂) + (b + 0) : ℕ) : ℤ) = N)
      (fun α β ↦ doubleCechCupCoefficient s V W p₁ a₁ b p₂ a₂ 0 α β
        (prismPiece s V W ρ hρ p₁ c₁ a₁ b (by omega) x)
        (vSlot s V W ρ hρ p₂ a₂ y)) := by
  subst c₁ a
  exact congrArg (zDoubleSingle s V W N hN) (prismPiece_cup_inner s V W ρ hρ p₁ p₂ a₁ a₂ b x y)

private theorem prism_outer_z (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    {N : ℤ} {p₁ p₂ c₂ a a' b₁ b₂ b : ℕ}
    (hc : c₂ = b₂ + a + 1) (ha : a' = 0 + a) (hb : b = b₁ + b₂)
    (hN : (((p₁ + p₂) + a' + b : ℕ) : ℤ) = N)
    (x : cechObj s W.open_ p₁ b₁) (y : cechObj s W.open_ p₂ c₂) :
    zDoubleSingle s V W N hN
      (prismPiece s V W ρ hρ (p₁ + p₂) (b₁ + c₂) a' b (by omega)
        (cechCupTerm s W p₁ b₁ p₂ c₂ x y)) =
    (-1 : ℤ) ^ (p₁ + b₁) •
      zDoubleSingle s V W N
        (by omega : (((p₁ + p₂) + (0 + a) + (b₁ + b₂) : ℕ) : ℤ) = N)
        (fun α β ↦ doubleCechCupCoefficient s V W p₁ 0 b₁ p₂ a b₂ α β
          (gSlot s V W p₁ b₁ x)
          (prismPiece s V W ρ hρ p₂ c₂ a b₂ (by omega) y)) := by
  subst c₂ a' b
  exact (congrArg (zDoubleSingle s V W N hN)
    (prismPiece_cup_outer s V W ρ hρ p₁ p₂ a b₁ b₂ x y)).trans
      (zDoubleSingle_zsmul s V W hN ((-1 : ℤ) ^ (p₁ + b₁)) _)

private theorem sum_fin_cut {M : Type} [AddCommMonoid M] (c₁ c₂ : ℕ)
    (T : ∀ i : ℕ, i < c₁ + c₂ → M) :
    ∑ i : Fin (c₁ + c₂), T i.val i.isLt =
      (∑ i : Fin c₁, T i.val (by omega)) +
      (∑ j : Fin c₂, T (c₁ + j.val) (by omega)) := by
  let F : Fin (c₁ + c₂) → M := fun i ↦ T i.val i.isLt
  let e : Fin c₁ ⊕ Fin c₂ ≃ Fin (c₁ + c₂) := finSumFinEquiv
  change (∑ i : Fin (c₁ + c₂), F i) = _
  rw [← Fintype.sum_equiv e (fun z ↦ F (e z)) F (fun _ ↦ rfl), Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    change F (e (Sum.inl i)) = F ⟨i.val, by omega⟩
    exact congrArg F (Fin.ext (by simp [e]))
  · apply Finset.sum_congr rfl
    intro j _
    change F (e (Sum.inr j)) = F ⟨c₁ + j.val, by omega⟩
    exact congrArg F (Fin.ext (by simp [e]))

private theorem prism_leibniz_single (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    {n q : ℤ} {p₁ c₁ p₂ c₂ : ℕ}
    (hn : ((p₁ + c₁ : ℕ) : ℤ) = n) (hq : ((p₂ + c₂ : ℕ) : ℤ) = q)
    (x : cechObj s W.open_ p₁ c₁) (y : cechObj s W.open_ p₂ c₂) :
    (doubleCechPrismHomotopy s V W ρ hρ).h (n + q)
      ((PA s W).cup n q (zAmbientSingle s W n hn x) (zAmbientSingle s W q hq y)) =
    (outerTail s V W.open_).objEq (by omega : (n - 1) + q = n + q - 1)
      ((PC s V W).cup (n - 1) q
        ((doubleCechPrismHomotopy s V W ρ hρ).h n (zAmbientSingle s W n hn x))
        (((verticalAugmentation s V W.open_).comp (ambientToComplement s V W ρ hρ)).f q
          (zAmbientSingle s W q hq y))) +
    (n.negOnePow : ℤ) • (outerTail s V W.open_).objEq (by omega : n + (q - 1) = n + q - 1)
      ((PC s V W).cup n (q - 1)
        ((outerAugmentation s V W.open_).f n (zAmbientSingle s W n hn x))
        ((doubleCechPrismHomotopy s V W ρ hρ).h q (zAmbientSingle s W q hq y))) := by
  erw [PA_zAmbientSingle, prism_zAmbient_sum, prism_zAmbient_sum, prism_zAmbient_sum,
    g_zAmbientSingle, jf_zAmbientSingle]
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum, PC_zDoubleSingle]
  have hs : (n.negOnePow : ℤ) = (-1 : ℤ) ^ (p₁ + c₁) := by
    rw [← hn, Int.coe_negOnePow_natCast]
  simp only [hs]
  let T : ∀ j : ℕ, j < c₁ + c₂ → (outerTail s V W.open_).obj (n + q - 1) := fun j hj ↦
    zDoubleSingle s V W (n + q - 1)
      (by omega : (((p₁ + p₂) + (c₁ + c₂ - 1 - j) + j : ℕ) : ℤ) = n + q - 1)
      (prismPiece s V W ρ hρ (p₁ + p₂) (c₁ + c₂) (c₁ + c₂ - 1 - j) j (by omega)
        (cechCupTerm s W p₁ c₁ p₂ c₂ x y))
  change (∑ j : Fin (c₁ + c₂), T j.val j.isLt) = _
  rw [sum_fin_cut c₁ c₂ T]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro j _
    have hj := j.isLt
    refine (prism_inner_z s V W ρ hρ (N := n + q - 1) (p₁ := p₁) (p₂ := p₂)
      (c₁ := c₁) (a₁ := c₁ - 1 - j.val) (a₂ := c₂) (a := c₁ + c₂ - 1 - j.val) (b := j.val)
      (by omega) (by omega) (by omega) x y).trans ?_
    exact (zDoubleSingle_objEq s V W (n := n - 1 + q) (q := n + q - 1)
      (p := p₁ + p₂) (a := (c₁ - 1 - j.val) + c₂) (b := j.val + 0)
      (by omega) (by omega) _).symm
  · apply Finset.sum_congr rfl
    intro j _
    have hj := j.isLt
    refine (prism_outer_z s V W ρ hρ (N := n + q - 1) (p₁ := p₁) (p₂ := p₂)
      (c₂ := c₂) (a := c₂ - 1 - j.val) (a' := c₁ + c₂ - 1 - (c₁ + j.val))
      (b₁ := c₁) (b₂ := j.val) (b := c₁ + j.val) (by omega) (by omega) rfl (by omega) x y).trans ?_
    apply congrArg (fun z : (outerTail s V W.open_).obj (n + q - 1) ↦ (-1 : ℤ) ^ (p₁ + c₁) • z)
    exact (zDoubleSingle_objEq s V W (n := n + (q - 1)) (q := n + q - 1)
      (p := p₁ + p₂) (a := 0 + (c₂ - 1 - j.val)) (b := c₁ + j.val)
      (by omega) (by omega) _).symm

/-- The frozen prism obeys Leibniz with the vertical endpoint on the right. -/
theorem doubleCechPrismHomotopy_leibniz
    (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (n q : ℤ) (u : ((ambientSections s).outer W.open_).tot.obj n)
    (a : ((ambientSections s).outer W.open_).tot.obj q) :
    (doubleCechPrismHomotopy s V W ρ hρ).h (n + q) ((PA s W).cup n q u a) =
    (outerTail s V W.open_).objEq (by omega : (n - 1) + q = n + q - 1)
      ((PC s V W).cup (n - 1) q ((doubleCechPrismHomotopy s V W ρ hρ).h n u)
        (((verticalAugmentation s V W.open_).comp (ambientToComplement s V W ρ hρ)).f q a)) +
    (n.negOnePow : ℤ) • (outerTail s V W.open_).objEq (by omega : n + (q - 1) = n + q - 1)
      ((PC s V W).cup n (q - 1) ((outerAugmentation s V W.open_).f n u)
        ((doubleCechPrismHomotopy s V W ρ hρ).h q a)) := by
  cases n with
  | ofNat n =>
    cases q with
    | ofNat q =>
      let L : ((ambientSections s).outer W.open_).totObj n →ₗ[K]
          ((ambientSections s).outer W.open_).totObj q →ₗ[K]
            (outerTail s V W.open_).obj (Int.ofNat n + Int.ofNat q - 1) :=
        ((PA s W).cup (Int.ofNat n) (Int.ofNat q)).compr₂
          ((doubleCechPrismHomotopy s V W ρ hρ).h (Int.ofNat n + Int.ofNat q))
      let R : ((ambientSections s).outer W.open_).totObj n →ₗ[K]
          ((ambientSections s).outer W.open_).totObj q →ₗ[K]
            (outerTail s V W.open_).obj (Int.ofNat n + Int.ofNat q - 1) :=
        (((PC s V W).cup (Int.ofNat n - 1) (Int.ofNat q)).compl₁₂
          ((doubleCechPrismHomotopy s V W ρ hρ).h (Int.ofNat n))
          (((verticalAugmentation s V W.open_).comp (ambientToComplement s V W ρ hρ)).f
            (Int.ofNat q))).compr₂
              ((outerTail s V W.open_).objEq (by omega)).toLinearMap +
        ((Int.ofNat n).negOnePow : ℤ) •
          (((PC s V W).cup (Int.ofNat n) (Int.ofNat q - 1)).compl₁₂
            ((outerAugmentation s V W.open_).f (Int.ofNat n))
            ((doubleCechPrismHomotopy s V W ρ hρ).h (Int.ofNat q))).compr₂
              ((outerTail s V W.open_).objEq (by omega)).toLinearMap
      have hLR : L = R := by
        apply tot_linear_ext ((ambientSections s).outer W.open_) n
        intro p₁ c₁ hn x
        apply tot_linear_ext ((ambientSections s).outer W.open_) q
        intro p₂ c₂ hq y
        subst n q
        exact prism_leibniz_single s V W ρ hρ (p₁ := p₁) (c₁ := c₁) (p₂ := p₂) (c₂ := c₂)
          rfl rfl x y
      change L u a = R u a
      exact congrArg (fun f ↦ f u a) hLR
    | negSucc q =>
      have ha : a = 0 := Subsingleton.elim (α := PUnit) _ _
      simp only [ha, map_zero, smul_zero, add_zero]
  | negSucc n =>
    have hu : u = 0 := Subsingleton.elim (α := PUnit) _ _
    simp only [hu, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

end PrismLeibniz

/-! ### 6. Canonical supported right-cup comparison -/

section SupportedComparison

variable {K : Type} [CommRing K]

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KChainMap.mapH KComplex.GradedPairing.mapH

private theorem fibMap_cup_of_maps {A B A' B' : KComplex K}
    (f : KChainMap A B) (f' : KChainMap A' B')
    (PA : KComplex.GradedPairing A A A) (PB : KComplex.GradedPairing B B B)
    (PA' : KComplex.GradedPairing A' A' A') (PB' : KComplex.GradedPairing B' B' B')
    (hf : ∀ n q x a, f.f (n + q) (PA.cup n q x a) = PB.cup n q (f.f n x) (f.f q a))
    (hf' : ∀ n q x a, f'.f (n + q) (PA'.cup n q x a) = PB'.cup n q (f'.f n x) (f'.f q a))
    (u : KChainMap A A') (v : KChainMap B B') (hsq : f'.comp u = v.comp f)
    (hu : ∀ n q x a, u.f (n + q) (PA.cup n q x a) = PA'.cup n q (u.f n x) (u.f q a))
    (hv : ∀ n q x a, v.f (n + q) (PB.cup n q x a) = PB'.cup n q (v.f n x) (v.f q a))
    (n q : ℤ) (x : (KComplex.fib f).H n) (a : A.H q) :
    (KComplex.fibMap u v hsq).mapH (n + q)
      ((KComplex.fibRightPairing f PA (PB.precompRight f) hf).mapH n q x a) =
    (KComplex.fibRightPairing f' PA' (PB'.precompRight f') hf').mapH n q
      ((KComplex.fibMap u v hsq).mapH n x) (u.mapH q a) := by
  apply KComplex.fibRightPairing_natural f f' PA (PB.precompRight f) PA' (PB'.precompRight f')
    hf hf' u v u hsq hu
  intro i k w z
  change v.f (i + k) (PB.cup i k w (f.f k z)) =
    PB'.cup i k (v.f i w) (f'.f k (u.f k z))
  rw [hv]
  exact congrArg (PB'.cup i k (v.f i w)) (congrArg (fun h ↦ h.f k z) hsq).symm

private theorem refinement_cup {Y : Scheme} (sY : Y ⟶ Spec (CommRingCat.of K))
    (C D : FinAffineCover Y) (ρ : Fin D.m → Fin C.m) (hρ : ∀ i, D.open_ i ≤ C.open_ (ρ i))
    (n q : ℤ) (x : (cechDeRhamComplex sY C).obj n) (a : (cechDeRhamComplex sY C).obj q) :
    (refinementMap sY C D ρ hρ).f (n + q) ((cechGradedPairing sY C).cup n q x a) =
    (cechGradedPairing sY D).cup n q ((refinementMap sY C D ρ hρ).f n x)
      ((refinementMap sY C D ρ hρ).f q a) :=
  cechCupInt_pullback (Category.id_comp sY) C D ρ hρ n q x a

private theorem H_dR_support_equiv_cup {Y Z : Scheme} [Y.IsSeparated] [Z.IsSeparated]
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {j : Z ⟶ Y} (hj : j ≫ sY = sZ)
    (hY : Nonempty (FinAffineCover Y)) (hZ : Nonempty (FinAffineCover Z))
    (CovX₁ : FinAffineCover Y) (CovU₁ : FinAffineCover Z)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (n q : ℕ) (x : (supportComplex hj CovX₁ CovU₁ ρ₁ hρ₁).H (Int.ofNat n))
    (a : (cechDeRhamComplex sY CovX₁).H (Int.ofNat q)) :
    H_dR_support_equiv hj hY hZ CovX₁ CovU₁ ρ₁ hρ₁ (Int.ofNat (n + q))
      ((supportComplex hj CovX₁ CovU₁ ρ₁ hρ₁).H_equiv
        (rfl : Int.ofNat n + Int.ofNat q = Int.ofNat (n + q))
        ((supportCupPairing hj CovX₁ CovU₁ ρ₁ hρ₁).mapH (Int.ofNat n) (Int.ofNat q) x a)) =
    let C₀ := Classical.choice hY
    let e := FinAffineCover.exists_refining_preimage hZ j C₀
    (supportCupPairing hj C₀ e.choose e.choose_spec.choose e.choose_spec.choose_spec).mapH
      (Int.ofNat n) (Int.ofNat q)
      (H_dR_support_equiv hj hY hZ CovX₁ CovU₁ ρ₁ hρ₁ (Int.ofNat n) x)
      (H_dR_equiv sY hY CovX₁ (Int.ofNat q) a) := by
  let CovX₂ := Classical.choice hY
  let hex := FinAffineCover.exists_refining_preimage hZ j CovX₂
  let CovU₂ := hex.choose
  let ρ₂ := hex.choose_spec.choose
  let hρ₂ := hex.choose_spec.choose_spec
  let CovX₁₂ := CovX₁.interCover CovX₂
  let CovU₁₂ := CovU₁.interCover CovU₂
  let ρ₁₂ : Fin CovU₁₂.m → Fin CovX₁₂.m := fun k =>
    let ab := finProdFinEquiv.symm k
    finProdFinEquiv (ρ₁ ab.1, ρ₂ ab.2)
  let hρ₁₂ : ∀ k, CovU₁₂.open_ k ≤ j ⁻¹ᵁ CovX₁₂.open_ (ρ₁₂ k) := fun k => by
    dsimp only [CovU₁₂, CovX₁₂, ρ₁₂, FinAffineCover.interCover]
    simp only [Equiv.symm_apply_apply]
    intro x hx
    exact ⟨hρ₁ _ hx.1, hρ₂ _ hx.2⟩
  let hsq₁ := pullback_refinement_sq hj CovX₁ CovX₁₂ CovU₁ CovU₁₂ ρ₁ hρ₁ ρ₁₂ hρ₁₂
    (CovX₁.interCoverLeft CovX₂) (CovX₁.interCoverLeft_le CovX₂)
    (CovU₁.interCoverLeft CovU₂) (CovU₁.interCoverLeft_le CovU₂)
    (funext fun r => congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
  let hsq₂ := pullback_refinement_sq hj CovX₂ CovX₁₂ CovU₂ CovU₁₂ ρ₂ hρ₂ ρ₁₂ hρ₁₂
    (CovX₁.interCoverRight CovX₂) (CovX₁.interCoverRight_le CovX₂)
    (CovU₁.interCoverRight CovU₂) (CovU₁.interCoverRight_le CovU₂)
    (funext fun r => congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
  let q₁ := KComplex.fibMap_isQuasiIso
    (refinementMap sY CovX₁ CovX₁₂ (CovX₁.interCoverLeft CovX₂) (CovX₁.interCoverLeft_le CovX₂))
    (refinementMap sZ CovU₁ CovU₁₂ (CovU₁.interCoverLeft CovU₂) (CovU₁.interCoverLeft_le CovU₂))
    hsq₁
    (refinementMap_isQuasiIso sY CovX₁ CovX₁₂ _ _)
    (refinementMap_isQuasiIso sZ CovU₁ CovU₁₂ _ _)
  let q₂ := KComplex.fibMap_isQuasiIso
    (refinementMap sY CovX₂ CovX₁₂ (CovX₁.interCoverRight CovX₂) (CovX₁.interCoverRight_le CovX₂))
    (refinementMap sZ CovU₂ CovU₁₂ (CovU₁.interCoverRight CovU₂) (CovU₁.interCoverRight_le CovU₂))
    hsq₂
    (refinementMap_isQuasiIso sY CovX₂ CovX₁₂ _ _)
    (refinementMap_isQuasiIso sZ CovU₂ CovU₁₂ _ _)
  let y := (q₂.equiv (Int.ofNat n)).symm (q₁.equiv (Int.ofNat n) x)
  let b := coverIso sY CovX₁ CovX₂ (Int.ofNat q) a
  have hc₁ := fibMap_cup_of_maps
    (pullbackChainMap hj CovU₁ CovX₁ ρ₁ hρ₁)
    (pullbackChainMap hj CovU₁₂ CovX₁₂ ρ₁₂ hρ₁₂)
    (cechGradedPairing sY CovX₁) (cechGradedPairing sZ CovU₁)
    (cechGradedPairing sY CovX₁₂) (cechGradedPairing sZ CovU₁₂)
    (cechCupInt_pullback hj CovX₁ CovU₁ ρ₁ hρ₁)
    (cechCupInt_pullback hj CovX₁₂ CovU₁₂ ρ₁₂ hρ₁₂)
    (refinementMap sY CovX₁ CovX₁₂ (CovX₁.interCoverLeft CovX₂) (CovX₁.interCoverLeft_le CovX₂))
    (refinementMap sZ CovU₁ CovU₁₂ (CovU₁.interCoverLeft CovU₂) (CovU₁.interCoverLeft_le CovU₂))
    hsq₁
    (refinement_cup sY CovX₁ CovX₁₂ _ _) (refinement_cup sZ CovU₁ CovU₁₂ _ _)
    (Int.ofNat n) (Int.ofNat q) x a
  change q₁.equiv (Int.ofNat n + Int.ofNat q)
      ((supportCupPairing hj CovX₁ CovU₁ ρ₁ hρ₁).mapH (Int.ofNat n) (Int.ofNat q) x a) =
    (supportCupPairing hj CovX₁₂ CovU₁₂ ρ₁₂ hρ₁₂).mapH (Int.ofNat n) (Int.ofNat q)
      (q₁.equiv (Int.ofNat n) x)
      ((refinementMap sY CovX₁ CovX₁₂ (CovX₁.interCoverLeft CovX₂)
        (CovX₁.interCoverLeft_le CovX₂)).mapH (Int.ofNat q) a) at hc₁
  have hc₂ := fibMap_cup_of_maps
    (pullbackChainMap hj CovU₂ CovX₂ ρ₂ hρ₂)
    (pullbackChainMap hj CovU₁₂ CovX₁₂ ρ₁₂ hρ₁₂)
    (cechGradedPairing sY CovX₂) (cechGradedPairing sZ CovU₂)
    (cechGradedPairing sY CovX₁₂) (cechGradedPairing sZ CovU₁₂)
    (cechCupInt_pullback hj CovX₂ CovU₂ ρ₂ hρ₂)
    (cechCupInt_pullback hj CovX₁₂ CovU₁₂ ρ₁₂ hρ₁₂)
    (refinementMap sY CovX₂ CovX₁₂ (CovX₁.interCoverRight CovX₂) (CovX₁.interCoverRight_le CovX₂))
    (refinementMap sZ CovU₂ CovU₁₂ (CovU₁.interCoverRight CovU₂) (CovU₁.interCoverRight_le CovU₂))
    hsq₂
    (refinement_cup sY CovX₂ CovX₁₂ _ _) (refinement_cup sZ CovU₂ CovU₁₂ _ _)
    (Int.ofNat n) (Int.ofNat q) y b
  change q₂.equiv (Int.ofNat n + Int.ofNat q)
      ((supportCupPairing hj CovX₂ CovU₂ ρ₂ hρ₂).mapH (Int.ofNat n) (Int.ofNat q) y b) =
    (supportCupPairing hj CovX₁₂ CovU₁₂ ρ₁₂ hρ₁₂).mapH (Int.ofNat n) (Int.ofNat q)
      (q₂.equiv (Int.ofNat n) y)
      ((refinementMap sY CovX₂ CovX₁₂ (CovX₁.interCoverRight CovX₂)
        (CovX₁.interCoverRight_le CovX₂)).mapH (Int.ofNat q) b) at hc₂
  unfold H_dR_support_equiv H_dR_equiv supportCoverIso
  change (q₂.equiv (Int.ofNat n + Int.ofNat q)).symm
    (q₁.equiv (Int.ofNat n + Int.ofNat q)
      ((supportCupPairing hj CovX₁ CovU₁ ρ₁ hρ₁).mapH (Int.ofNat n) (Int.ofNat q) x a)) =
    (supportCupPairing hj CovX₂ CovU₂ ρ₂ hρ₂).mapH (Int.ofNat n) (Int.ofNat q) y b
  apply (q₂.equiv (Int.ofNat n + Int.ofNat q)).injective
  rw [LinearEquiv.apply_symm_apply, hc₁, hc₂]
  rw [show q₂.equiv (Int.ofNat n) y = q₁.equiv (Int.ofNat n) x from
    (q₂.equiv (Int.ofNat n)).apply_symm_apply _]
  apply congrArg ((supportCupPairing hj CovX₁₂ CovU₁₂ ρ₁₂ hρ₁₂).mapH
    (Int.ofNat n) (Int.ofNat q) (q₁.equiv (Int.ofNat n) x))
  have hr : (refinementMap sY CovX₂ CovX₁₂ (CovX₁.interCoverRight CovX₂)
      (CovX₁.interCoverRight_le CovX₂)).mapH (Int.ofNat q) b =
    (refinementMap sY CovX₁ CovX₁₂ (CovX₁.interCoverLeft CovX₂)
      (CovX₁.interCoverLeft_le CovX₂)).mapH (Int.ofNat q) a := by
    rw [refinementMap_mapH_eq_coverIso, refinementMap_mapH_eq_coverIso]
    exact LinearEquiv.congr_fun (coverIso_trans sY CovX₁ CovX₂ CovX₁₂ (Int.ofNat q)) a
  exact hr.symm

private theorem complementComparison_cup {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) {m : ℕ}
    (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U)
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
    (W : FinAffineCover X) (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (n q : ℤ) (x : (KComplex.fib (ambientToComplement s V W ρ hρ)).H n)
    (a : ((ambientSections s).outer W.open_).tot.H q) :
    (complementFiberComparison s U V hVle hV hcov W ρ hρ).mapH (n + q)
      ((KComplex.fibRightPairing (ambientToComplement s V W ρ hρ) (PA s W)
        (PB s U V hVle hV hcov W ρ hρ) (hf s U V hVle hV hcov W ρ hρ)).mapH n q x a) =
    (supportCupPairing (j := U.ι) (sX := s) rfl W (complementCover U V hVle hV hcov)
      ρ (fun i ↦ U.ι.preimage_mono (hρ i))).mapH n q
      ((complementFiberComparison s U V hVle hV hcov W ρ hρ).mapH n x)
      ((ambientCoverComparison s W).totMap.mapH q a) := by
  apply KComplex.fibRightPairing_natural
    (ambientToComplement s V W ρ hρ)
    (pullbackChainMap (f := U.ι) (sY := s) rfl (complementCover U V hVle hV hcov) W
      ρ (fun i ↦ U.ι.preimage_mono (hρ i)))
    (PA s W) (PB s U V hVle hV hcov W ρ hρ)
    (cechGradedPairing s W)
    ((cechGradedPairing (U.ι ≫ s) (complementCover U V hVle hV hcov)).precompRight
      (pullbackChainMap (f := U.ι) (sY := s) rfl (complementCover U V hVle hV hcov) W
        ρ (fun i ↦ U.ι.preimage_mono (hρ i))))
    (hf s U V hVle hV hcov W ρ hρ)
    (cechCupInt_pullback rfl W (complementCover U V hVle hV hcov) ρ
      (fun i ↦ U.ι.preimage_mono (hρ i)))
    (ambientCoverComparison s W).totMap (familyComplementPullback s U V hVle hV hcov).totMap
    (ambientCoverComparison s W).totMap (complementSquare s U V hVle hV hcov W ρ hρ)
    (ambientComparison_cup s W)
  intro i k w z
  refine (PB_cup s U V hVle hV hcov W ρ hρ i k w z).trans ?_
  apply congrArg (fun a ↦ cechCupInt (U.ι ≫ s) (complementCover U V hVle hV hcov) i k
    ((familyComplementPullback s U V hVle hV hcov).totMap.f i w) a)
  exact (congrArg (fun f ↦ f.f k z) (complementSquare s U V hVle hV hcov W ρ hρ)).symm

private theorem prism_inverse_cup {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) {m : ℕ}
    (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U)
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
    (W : FinAffineCover X) (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    (n q : ℤ) (x : (KComplex.fib (outerAugmentation s V W.open_)).H n)
    (a : ((ambientSections s).outer W.open_).tot.H q) :
    ((augmentationPrismComparison_isQuasiIso s V hV W ρ hρ).equiv (n + q)).symm
      ((KComplex.fibRightPairing (outerAugmentation s V W.open_) (PA s W)
        ((PC s V W).precompRight (outerAugmentation s V W.open_)) (hg s V W)).mapH n q x a) =
    (KComplex.fibRightPairing (ambientToComplement s V W ρ hρ) (PA s W)
      (PB s U V hVle hV hcov W ρ hρ) (hf s U V hVle hV hcov W ρ hρ)).mapH n q
      (((augmentationPrismComparison_isQuasiIso s V hV W ρ hρ).equiv n).symm x) a :=
  fiberComparison_inverse_rightCup_of_prismLeibniz
    (ambientToComplement s V W ρ hρ) (verticalAugmentation s V W.open_)
    (outerAugmentation s V W.open_) (doubleCechPrismHomotopy s V W ρ hρ)
    (PA s W) (PB s U V hVle hV hcov W ρ hρ) (PC s V W)
    (hf s U V hVle hV hcov W ρ hρ) (hj s U V hVle hV hcov W ρ hρ) (hg s V W)
    (fun n q u a _ _ ↦ doubleCechPrismHomotopy_leibniz s V W ρ hρ n q u a)
    (verticalAugmentation_isQuasiIso s V hV W) n q x a

private theorem support_equiv_cup {Y Z : Scheme} [Y.IsSeparated] [Z.IsSeparated]
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {j : Z ⟶ Y} (hj : j ≫ sY = sZ)
    (hY : Nonempty (FinAffineCover Y)) (hZ : Nonempty (FinAffineCover Z))
    (C : FinAffineCover Y) (D : FinAffineCover Z) (ρ : Fin D.m → Fin C.m)
    (hρ : ∀ i, D.open_ i ≤ j ⁻¹ᵁ C.open_ (ρ i)) (n q : ℕ)
    (x : (supportComplex hj C D ρ hρ).H (Int.ofNat n))
    (a : (cechDeRhamComplex sY C).H (Int.ofNat q)) :
    H_dR_support_equiv hj hY hZ C D ρ hρ (Int.ofNat (n + q))
      ((supportCupPairing hj C D ρ hρ).mapH (Int.ofNat n) (Int.ofNat q) x a) =
    H_dR_support_cup_right hj hY hZ n q
      (H_dR_support_equiv hj hY hZ C D ρ hρ (Int.ofNat n) x)
      (H_dR_equiv sY hY C (Int.ofNat q) a) := by
  rw [H_dR_support_cup_right, H_dR_support_cup_right_of_covers]
  simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_toLinearMap]
  rw [H_dR_support_equiv_cup, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact H_dR_support_equiv_cup hj hY hZ C D ρ hρ n q x a

/-- The canonical supported right-cup comparison, with exact sign `+1`. -/
theorem augmentationFiberToSupportEquiv_cup_right {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) {m : ℕ}
    (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U)
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
    (W : FinAffineCover X) (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
    [X.IsSeparated] (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (n q : ℕ) (x : (KComplex.fib (outerAugmentation s V W.open_)).H (Int.ofNat n))
    (a : ((ambientSections s).outer W.open_).tot.H (Int.ofNat q)) :
    augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU (Int.ofNat (n + q))
      ((KComplex.fibRightPairing (outerAugmentation s V W.open_) (PA s W)
        ((PC s V W).precompRight (outerAugmentation s V W.open_))
        (hg s V W)).mapH (Int.ofNat n) (Int.ofNat q) x a) =
    H_dR_support_cup_right (j := U.ι) (sX := s) rfl hX hU n q
      (augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU (Int.ofNat n) x)
      (H_dR_equiv s hX W (Int.ofNat q) ((ambientCoverComparison s W).totMap.mapH (Int.ofNat q) a)) := by
  let z := ((augmentationPrismComparison_isQuasiIso s V hV W ρ hρ).equiv (Int.ofNat n)).symm x
  have hp := prism_inverse_cup s U V hVle hV hcov W ρ hρ (Int.ofNat n) (Int.ofNat q) x a
  refine (congrArg (fun y ↦ H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU W
    (complementCover U V hVle hV hcov) ρ (fun i ↦ U.ι.preimage_mono (hρ i)) (Int.ofNat (n + q))
      ((complementFiberComparison s U V hVle hV hcov W ρ hρ).mapH (Int.ofNat (n + q)) y)) hp).trans ?_
  refine (congrArg (H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU W
    (complementCover U V hVle hV hcov) ρ (fun i ↦ U.ι.preimage_mono (hρ i)) (Int.ofNat (n + q)))
      (complementComparison_cup s U V hVle hV hcov W ρ hρ (Int.ofNat n) (Int.ofNat q) z a)).trans ?_
  exact support_equiv_cup (j := U.ι) (sY := s) rfl hX hU W
    (complementCover U V hVle hV hcov) ρ (fun i ↦ U.ι.preimage_mono (hρ i)) n q
    ((complementFiberComparison s U V hVle hV hcov W ρ hρ).mapH (Int.ofNat n) z)
    ((ambientCoverComparison s W).totMap.mapH (Int.ofNat q) a)

end SupportedComparison

end QcrGysinBTGlobalOuterPrismCup

/-! ### Legacy staging-namespace aliases for seamless downstream compatibility -/

namespace QcrGysinBTGlobalOuterPrismCupClose
export QcrGysinBTGlobalOuterPrismCup
  (complementCochainEquiv complementPairing PB PB_cup hf DoubleSlot doubleCechCupCoefficient)
end QcrGysinBTGlobalOuterPrismCupClose

namespace QcrGysinBTGlobalOuterPrismCupDone
export QcrGysinBTGlobalOuterPrismCup (PC)
end QcrGysinBTGlobalOuterPrismCupDone

namespace QcrGysinBTGlobalOuterPrismCupFinal
export QcrGysinBTGlobalOuterPrismCup (hg)
end QcrGysinBTGlobalOuterPrismCupFinal

namespace QcrGysinBTGlobalOuterPrismCupEnd
export QcrGysinBTGlobalOuterPrismCup
  (hj doubleCechPrismHomotopy_leibniz augmentationFiberToSupportEquiv_cup_right)
end QcrGysinBTGlobalOuterPrismCupEnd

end

end
