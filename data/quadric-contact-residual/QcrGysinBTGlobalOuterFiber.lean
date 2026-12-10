import Proposal.QcrGysinBTGlobalOuterRoof

/-!
# A natural fiber decomposition of the outer augmented total

The tail has the mapping-fiber sign `(-1)^(a+q)`, where `a` is the
de Rham degree and `q` the unaugmented inner Čech degree.
All constructions use the fixed families of the outer roof.

This module identifies the augmented total with the fiber of
`outerAugmentation`, and transports the retained-row roof to that fiber.
The further comparison with `supportComplex` for the actual open complement,
and the resulting global Gysin map and projection formula, are not constructed
here.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalEnlargeDet

namespace QcrGysinBTGlobalOuterFiber

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)

/-- The unaugmented inner Čech complex, as a complex of sections. -/
def tailSections : BicomplexSections K X where
  obj U := familyBicomplex s (fixedFamily V U)
  res := fixedBicomplexRes s V
  res_id U a _ x := funext fun α ↦
    LinearMap.congr_fun (deRhamSecRes_id s (opensInter (fixedFamily V U) α) a) (x α)
  res_comp _ _ a _ x := funext fun α ↦ deRhamSecRes_comp_apply s _ _ a (x α)

/-- Ambient de Rham forms, before the outer Čech totalization. -/
def ambientSections : SectionsComplex K X where
  sections a :=
    { obj U := deRhamSec s U a
      res h := deRhamSecRes s h a
      res_id U x := LinearMap.congr_fun (deRhamSecRes_id s U a) x
      res_comp h h' x := deRhamSecRes_comp_apply s h' h a x }
  d a U := deRhamDiff K (Sec s U) a
  dd a U x := LinearMap.congr_fun (deRhamDiff_comp_eq_zero K (Sec s U) a) x
  natural a _ _ h x := deRhamMap_diff (secRes s h) a x

abbrev outerTail {k : ℕ} (W : Fin k → X.Opens) : KComplex K :=
  (tailSections s V).total.outer W |>.tot

/-- Projection to augmented degree zero, retaining the outer Čech index. -/
def headProjection : SectionsComplex.Map (augSections s V).total (ambientSections s) where
  app a U :=
    { toFun x := x a 0 ⟨by omega⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  comm a U x := by
    change (augFixedBicomplex s V U).totD a x (a + 1) 0 ⟨by omega⟩ =
      deRhamDiff K (Sec s U) a (x a 0 ⟨by omega⟩)
    exact (augFixedBicomplex s V U).totD_succ_zero a a _ x
  natural _ _ _ _ _ := rfl

def outerHeadProjection {k : ℕ} (W : Fin k → X.Opens) :
    KChainMap (outerAugComplex s V W) ((ambientSections s).outer W).tot :=
  (headProjection s V).outer W |>.totMap

theorem outerHeadProjection_natural {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (outerHeadProjection s V T).comp (outerAugRestriction s V W T ρ hρ) =
      (((ambientSections s).outerRefinement W T ρ hρ).totMap).comp
        (outerHeadProjection s V W) :=
  (headProjection s V).outer_natural W T ρ hρ

def outerHeadProjection_squareMap {k : ℕ} (W : Fin k → X.Opens)
    (O₀ O₁ : X.Opens) :
    ((outerAugSystem s V W).square O₀ O₁).Map
      (((ambientSections s).restrictionSystem W).square O₀ O₁) :=
  ((headProjection s V).restrictionMap W).squareMap O₀ O₁

/-- Fiber-tail extraction in nonnegative degree. -/
def tailExtract {k : ℕ} (W : Fin k → X.Opens) (n : ℕ) :
    (outerAugBicomplex s V W).totObj (n + 1) →ₗ[K]
      ((tailSections s V).total.outer W).totObj n where
  toFun x r b h α a q e := (-1 : ℤ) ^ r •
    x (r + 1) b ⟨by have := h.down; omega⟩ α a (q + 1)
      ⟨by have := e.down; omega⟩
  map_add' _ _ := by funext r b h α a q e; exact smul_add _ _ _
  map_smul' t x := by
    funext r b h α a q e
    exact smul_comm ((-1 : ℤ) ^ r) t (x (r + 1) b _ α a (q + 1) _)

theorem tailExtract_natural {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i))
    (n : ℕ) (x : (outerAugBicomplex s V W).totObj (n + 1)) :
    tailExtract s V T n ((outerAugRestriction s V W T ρ hρ).f (n + 1) x) =
      (((tailSections s V).total.outerRefinement W T ρ hρ).totMap).f n
        (tailExtract s V W n x) := by
  funext r b h α a q e β
  change (-1 : ℤ) ^ r • deRhamSecRes s _ a (x (r + 1) b _ (ρ ∘ α) a (q + 1) _ β) =
    deRhamSecRes s _ a ((-1 : ℤ) ^ r • x (r + 1) b _ (ρ ∘ α) a (q + 1) _ β)
  exact (map_zsmul _ _ _).symm

/-- Inner augmentation at one open, with no affine hypothesis. -/
def localAugmentation (U : X.Opens) :
    KChainMap (deRhamComplex K (Sec s U))
      (familyBicomplex s (fixedFamily V U)).tot :=
  (familyBicomplex s (fixedFamily V U)).augToTot
    (fun a ↦ deRhamSec s U a)
    (fun a ↦ deRhamDiff K (Sec s U) a)
    (fun a ↦ deRhamDiff_comp_eq_zero K (Sec s U) a)
    (fun a ↦ cechAug s (fixedFamily V U) U (fun _ ↦ inf_le_left) a)
    (fun a ↦ LinearMap.ext fun x ↦ funext fun _ ↦ (deRhamMap_diff _ a x).symm)
    (fun a ↦ cechDiff_comp_cechAug s (fixedFamily V U) U (fun _ ↦ inf_le_left) a)

def augmentation : SectionsComplex.Map (ambientSections s) (tailSections s V).total where
  app a U := (localAugmentation s V U).f a
  comm a U x := (localAugmentation s V U).comm_apply a x |>.symm
  natural a U T h x := by
    funext p q e α
    cases q with
    | zero =>
      have hp : p = a := by have := e.down; omega
      subst p
      change deRhamSecRes s _ a (deRhamSecRes s _ a x) =
        deRhamSecRes s _ a (deRhamSecRes s _ a x)
      exact (deRhamSecRes_comp_apply s _ _ a x).trans
        (deRhamSecRes_comp_apply s _ _ a x).symm
    | succ q =>
      change 0 = deRhamSecRes s _ p 0
      exact (map_zero _).symm

def outerAugmentation {k : ℕ} (W : Fin k → X.Opens) :
    KChainMap ((ambientSections s).outer W).tot (outerTail s V W) :=
  (augmentation s V).outer W |>.totMap

theorem outerAugmentation_natural {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (outerAugmentation s V T).comp (((ambientSections s).outerRefinement W T ρ hρ).totMap) =
      ((((tailSections s V).total).outerRefinement W T ρ hρ).totMap).comp
        (outerAugmentation s V W) :=
  (augmentation s V).outer_natural W T ρ hρ

/-- Signed removal of the augmented slot on a single open. -/
def localTailExtract (U : X.Opens) (n : ℕ) :
    (augFixedBicomplex s V U).totObj (n + 1) →ₗ[K]
      (familyBicomplex s (fixedFamily V U)).totObj n where
  toFun x a q e := (-1 : ℤ) ^ n • x a (q + 1) ⟨by have := e.down; omega⟩
  map_add' _ _ := by funext a q e; exact smul_add _ _ _
  map_smul' t x := by
    funext a q e
    exact smul_comm ((-1 : ℤ) ^ n) t (x a (q + 1) _)

theorem localTailExtract_diff_zero (U : X.Opens)
    (x : (augFixedBicomplex s V U).totObj 0) :
    localTailExtract s V U 0 ((augFixedBicomplex s V U).totD 0 x) =
      (localAugmentation s V U).f 0 (x 0 0 ⟨rfl⟩) := by
  funext a q e
  have ha : a = 0 := by have := e.down; omega
  have hq : q = 0 := by have := e.down; omega
  subst a
  subst q
  change (1 : ℤ) • (augFixedBicomplex s V U).totD 0 x 0 1 _ = _
  rw [one_smul, KBicomplex.totD_zero_succ]
  rfl

theorem localTailExtract_diff (U : X.Opens) (n : ℕ)
    (x : (augFixedBicomplex s V U).totObj (n + 1)) :
    localTailExtract s V U (n + 1) ((augFixedBicomplex s V U).totD (n + 1) x) =
      (fun a q e ↦
        (localAugmentation s V U).f (Int.ofNat (n + 1)) (x (n + 1) 0 ⟨rfl⟩) a q e -
          (familyBicomplex s (fixedFamily V U)).totD n (localTailExtract s V U n x) a q e) := by
  funext a q e
  dsimp only [augFixedBicomplex, augFixedObj] at x
  cases a with
  | zero =>
    cases q with
    | zero => have := e.down; omega
    | succ q =>
      change (-1 : ℤ) ^ (n + 1) •
        (augFixedBicomplex s V U).totD (n + 1) x 0 ((q + 1) + 1) _ = _
      erw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
      change (-1 : ℤ) ^ (n + 1) •
          cechDiff s (fixedFamily V U) 0 q (x 0 (q + 1) _) =
        0 - cechDiff s (fixedFamily V U) 0 q
          ((-1 : ℤ) ^ n • x 0 (q + 1) _)
      simp only [map_zsmul, pow_succ, mul_neg_one, neg_smul, zero_sub]
  | succ a =>
    cases q with
    | zero =>
      have hn : n = a := by have := e.down; omega
      subst n
      change (-1 : ℤ) ^ (a + 1) •
        (augFixedBicomplex s V U).totD (a + 1) x (a + 1) (0 + 1) _ = _
      erw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_zero]
      change (-1 : ℤ) ^ (a + 1) •
          (familyDH s (fixedFamily V U) a 0 (x a 1 _) +
            (-1 : ℤ) ^ (a + 1) •
              cechAug s (fixedFamily V U) U (fun _ ↦ inf_le_left) (a + 1)
                (x (a + 1) 0 _)) =
        cechAug s (fixedFamily V U) U (fun _ ↦ inf_le_left) (a + 1)
            (x (a + 1) 0 _) -
          familyDH s (fixedFamily V U) a 0
            ((-1 : ℤ) ^ a • x a 1 _)
      rw [smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
        one_pow, one_smul, map_zsmul, pow_succ, mul_neg_one, neg_smul]
      abel
    | succ q =>
      change (-1 : ℤ) ^ (n + 1) •
          (familyDH s (fixedFamily V U) a (q + 1) (x a (q + 2) _) +
            (-1 : ℤ) ^ (a + 1) •
              cechDiff s (fixedFamily V U) (a + 1) q (x (a + 1) (q + 1) _)) =
        0 - (familyDH s (fixedFamily V U) a (q + 1)
            ((-1 : ℤ) ^ n • x a (q + 2) _) +
          (-1 : ℤ) ^ (a + 1) • cechDiff s (fixedFamily V U) (a + 1) q
            ((-1 : ℤ) ^ n • x (a + 1) (q + 1) _))
      rw [map_zsmul, map_zsmul, smul_add, smul_comm ((-1 : ℤ) ^ (n + 1))]
      simp only [pow_succ, mul_neg_one, neg_smul, smul_neg, zero_sub, neg_add]

/-- Tail extraction before totalizing the outer index. -/
def extractOuterSlot {k : ℕ} (W : Fin k → X.Opens) (r b : ℕ) :
    (outerAugBicomplex s V W).obj (r + 1) b →ₗ[K]
      ((tailSections s V).total.outer W).obj r b where
  toFun x α := localTailExtract s V (opensInter W α) r (x α)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' t x := by
    funext α a q e
    exact smul_comm ((-1 : ℤ) ^ r) t (x α a (q + 1) _)

theorem extractOuterSlot_delta {k : ℕ} (W : Fin k → X.Opens) (r b : ℕ)
    (x : (outerAugBicomplex s V W).obj (r + 1) b) :
    extractOuterSlot s V W r (b + 1) ((outerAugBicomplex s V W).dV (r + 1) b x) =
      ((tailSections s V).total.outer W).dV r b (extractOuterSlot s V W r b x) := by
  funext α
  change localTailExtract s V (opensInter W α) r
      (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val •
        (augFixedBicomplexRes s V (opensInter_le_face W α i)).totMap.f
          (Int.ofNat (r + 1)) (x (α ∘ i.succAbove))) =
    ∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val •
      (fixedBicomplexRes s V (opensInter_le_face W α i)).totMap.f (Int.ofNat r)
        (localTailExtract s V (opensInter W (α ∘ i.succAbove)) r (x (α ∘ i.succAbove)))
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [map_zsmul]
  congr 1
  funext a q e β
  exact (map_zsmul (deRhamSecRes s _ a) ((-1 : ℤ) ^ r) _).symm

theorem extractOuterSlot_horizontal_zero {k : ℕ} (W : Fin k → X.Opens) (b : ℕ)
    (x : (outerAugBicomplex s V W).obj 0 b) :
    extractOuterSlot s V W 0 b ((outerAugBicomplex s V W).dH 0 b x) =
      ((augmentation s V).outer W).map 0 b (((headProjection s V).outer W).map 0 b x) := by
  funext α
  exact localTailExtract_diff_zero s V (opensInter W α) (x α)

theorem extractOuterSlot_horizontal {k : ℕ} (W : Fin k → X.Opens) (r b : ℕ)
    (x : (outerAugBicomplex s V W).obj (r + 1) b) :
    extractOuterSlot s V W (r + 1) b ((outerAugBicomplex s V W).dH (r + 1) b x) =
      ((augmentation s V).outer W).map (r + 1) b
          (((headProjection s V).outer W).map (r + 1) b x) -
        ((tailSections s V).total.outer W).dH r b (extractOuterSlot s V W r b x) := by
  funext α a q e
  exact congrFun (congrFun (congrFun
    (localTailExtract_diff s V (opensInter W α) r (x α)) a) q) e

theorem tailExtract_diff_zero {k : ℕ} (W : Fin k → X.Opens)
    (x : (outerAugBicomplex s V W).totObj 0) :
    tailExtract s V W 0 ((outerAugBicomplex s V W).totD 0 x) =
      (outerAugmentation s V W).f 0 ((outerHeadProjection s V W).f 0 x) := by
  funext r b h
  have hr : r = 0 := by have := h.down; omega
  have hb : b = 0 := by have := h.down; omega
  subst r
  subst b
  change extractOuterSlot s V W 0 0
      (fun α ↦ (outerAugBicomplex s V W).totD 0 x 1 0 _ α) = _
  rw [KBicomplex.totD_succ_zero, extractOuterSlot_horizontal_zero]
  rfl

theorem tailExtract_diff {k : ℕ} (W : Fin k → X.Opens) (n : ℕ)
    (x : (outerAugBicomplex s V W).totObj (n + 1)) :
    tailExtract s V W (n + 1) ((outerAugBicomplex s V W).totD (n + 1) x) =
      (fun r b h ↦ (outerAugmentation s V W).f (Int.ofNat (n + 1))
          ((outerHeadProjection s V W).f (Int.ofNat (n + 1)) x) r b h -
        ((tailSections s V).total.outer W).totD n (tailExtract s V W n x) r b h) := by
  funext r b h
  change extractOuterSlot s V W r b
      (fun α ↦ (outerAugBicomplex s V W).totD (n + 1) x (r + 1) b _ α) = _
  cases r with
  | zero =>
    cases b with
    | zero => have := h.down; omega
    | succ b =>
      rw [KBicomplex.totD_succ_succ, KBicomplex.totD_zero_succ]
      change extractOuterSlot s V W 0 (b + 1)
        ((outerAugBicomplex s V W).dH 0 (b + 1) (x 0 (b + 1) _) +
          (-1 : ℤ) ^ 1 • (outerAugBicomplex s V W).dV 1 b (x 1 b _)) = _
      rw [map_add, map_zsmul, extractOuterSlot_horizontal_zero, extractOuterSlot_delta,
        pow_one, neg_smul, one_smul]
      rw [sub_eq_add_neg]
      rfl
  | succ r =>
    cases b with
    | zero =>
      rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
      exact extractOuterSlot_horizontal s V W r 0 (x (r + 1) 0 _)
    | succ b =>
      rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ]
      change extractOuterSlot s V W (r + 1) (b + 1)
        ((outerAugBicomplex s V W).dH (r + 1) (b + 1) (x (r + 1) (b + 1) _) +
          (-1 : ℤ) ^ (r + 1 + 1) •
            (outerAugBicomplex s V W).dV (r + 1 + 1) b (x (r + 1 + 1) b _)) = _
      rw [map_add, map_zsmul, extractOuterSlot_horizontal, extractOuterSlot_delta,
        pow_succ, mul_neg_one, neg_smul]
      abel

theorem natFiberPred (n : ℕ) : Int.ofNat n = Int.ofNat (n + 1) - 1 := by
  change (n : ℤ) = (n : ℤ) + 1 - 1
  omega

/-- Splitting the augmented total with the canonical mapping-fiber signs. -/
def outerFiberComparison {k : ℕ} (W : Fin k → X.Opens) :
    KChainMap (outerAugComplex s V W) (KComplex.fib (outerAugmentation s V W)) where
  f z := match z with
    | Int.ofNat 0 =>
      { toFun x := ((outerHeadProjection s V W).f 0 x, 0)
        map_add' x y := Prod.ext (map_add _ _ _) rfl
        map_smul' t x := Prod.ext (map_smul _ _ _) rfl }
    | Int.ofNat (n + 1) =>
      { toFun x := ((outerHeadProjection s V W).f (Int.ofNat (n + 1)) x,
          (outerTail s V W).objEq (natFiberPred n)
            (tailExtract s V W n x))
        map_add' x y := by
          apply Prod.ext
          · exact map_add _ _ _
          · change (outerTail s V W).objEq (natFiberPred n) (tailExtract s V W n (x + y)) =
              (outerTail s V W).objEq (natFiberPred n) (tailExtract s V W n x) +
                (outerTail s V W).objEq (natFiberPred n) (tailExtract s V W n y)
            erw [map_add, map_add]
        map_smul' t x := by
          apply Prod.ext
          · exact map_smul _ _ _
          · change (outerTail s V W).objEq (natFiberPred n) (tailExtract s V W n (t • x)) =
              t • (outerTail s V W).objEq (natFiberPred n) (tailExtract s V W n x)
            erw [map_smul, map_smul] }
    | Int.negSucc _ => 0
  comm z := by
    apply LinearMap.ext
    intro x
    cases z with
    | negSucc n =>
      cases n with
      | zero =>
        change (KComplex.fib (outerAugmentation s V W)).d (-1) 0 = _
        rw [map_zero]
        exact (map_zero _).symm
      | succ n =>
        apply Prod.ext <;> exact Subsingleton.elim (α := PUnit) _ _
    | ofNat n =>
      cases n with
      | zero =>
        apply Prod.ext
        · exact (outerHeadProjection s V W).comm_apply 0 x
        · change (outerAugmentation s V W).f 0 ((outerHeadProjection s V W).f 0 x) - 0 =
            tailExtract s V W 0 ((outerAugBicomplex s V W).totD 0 x)
          rw [sub_zero]
          exact (tailExtract_diff_zero s V W x).symm
      | succ n =>
        apply Prod.ext
        · exact (outerHeadProjection s V W).comm_apply (Int.ofNat (n + 1)) x
        · apply ((outerTail s V W).objEq
            (add_sub_cancel_right (Int.ofNat (n + 1)) 1)).injective
          change (outerTail s V W).objEq (add_sub_cancel_right (Int.ofNat (n + 1)) 1)
            ((outerTail s V W).objEq (add_sub_cancel_right (Int.ofNat (n + 1)) 1).symm
              ((outerAugmentation s V W).f (Int.ofNat (n + 1))
                  ((outerHeadProjection s V W).f (Int.ofNat (n + 1)) x) -
                (outerTail s V W).dEq (sub_add_cancel (Int.ofNat (n + 1)) 1)
                  ((outerTail s V W).objEq
                    (natFiberPred n)
                  (tailExtract s V W n x)))) =
            (outerTail s V W).objEq (add_sub_cancel_right (Int.ofNat (n + 1)) 1)
              ((outerTail s V W).objEq
                (by omega : Int.ofNat (n + 1) = Int.ofNat (n + 1) + 1 - 1)
              (tailExtract s V W (n + 1) ((outerAugBicomplex s V W).totD (n + 1) x)))
          erw [KComplex.objEq_objEq_apply, KComplex.objEq_objEq_apply,
            KComplex.dEq_objEq_apply]
          exact (tailExtract_diff s V W n x).symm

theorem sign_involutive {A : Type} [AddCommGroup A] (n : ℕ) (x : A) :
    (-1 : ℤ) ^ n • ((-1 : ℤ) ^ n • x) = x := by
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- Reassemble a positive-degree augmented cochain from its head and signed tail. -/
def joinPositive {k : ℕ} (W : Fin k → X.Opens) (n : ℕ)
    (u : ((ambientSections s).outer W).totObj (n + 1))
    (v : ((tailSections s V).total.outer W).totObj n) :
    (outerAugBicomplex s V W).totObj (n + 1) := fun r b h α a c e ↦ by
  cases c with
  | zero =>
    have hr : r = a := by have := e.down; omega
    subst r
    exact u a b h α
  | succ q =>
    exact (-1 : ℤ) ^ (a + q) • v (a + q) b
      ⟨by have := h.down; have := e.down; omega⟩ α a q ⟨rfl⟩

theorem outerFiberComparison_positive_bijective {k : ℕ} (W : Fin k → X.Opens) (n : ℕ) :
    Function.Bijective ((outerFiberComparison s V W).f (Int.ofNat (n + 1))) := by
  constructor
  · intro x y hxy
    have hh := congrArg Prod.fst hxy
    have ht : tailExtract s V W n x = tailExtract s V W n y :=
      ((outerTail s V W).objEq (natFiberPred n)).injective (congrArg Prod.snd hxy)
    funext r b h α a c e
    cases c with
    | zero =>
      have hr : r = a := by have := e.down; omega
      subst r
      exact congrFun (congrFun (congrFun (congrFun hh a) b) h) α
    | succ q =>
      have hr : r = a + q + 1 := by have := e.down; omega
      subst r
      have he := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ht
        (a + q)) b) ⟨by have := h.down; omega⟩) α) a) q) ⟨rfl⟩
      have he' := congrArg (fun z ↦ (-1 : ℤ) ^ (a + q) • z) he
      exact (sign_involutive (a + q) _).symm.trans (he'.trans (sign_involutive (a + q) _))
  · intro y
    let v := (outerTail s V W).objEq (natFiberPred n).symm y.2
    refine ⟨joinPositive s V W n y.1 v, ?_⟩
    apply Prod.ext
    · funext r b h α
      rfl
    · apply ((outerTail s V W).objEq (natFiberPred n).symm).injective
      change (outerTail s V W).objEq (natFiberPred n).symm
          ((outerTail s V W).objEq (natFiberPred n)
            (tailExtract s V W n (joinPositive s V W n y.1 v))) = v
      erw [KComplex.objEq_objEq_apply]
      change tailExtract s V W n (joinPositive s V W n y.1 v) = v
      funext r b h α a q e
      have hr : r = a + q := e.down.symm
      subst r
      exact sign_involutive (a + q) _

/-- In degree zero the augmented cochain has only its head. -/
def joinZero {k : ℕ} (W : Fin k → X.Opens)
    (u : ((ambientSections s).outer W).totObj 0) :
    (outerAugBicomplex s V W).totObj 0 := fun r b h α a c e ↦ by
  have hr : r = 0 := by have := h.down; omega
  have ha : a = 0 := by have := e.down; omega
  have hc : c = 0 := by have := e.down; omega
  subst r
  subst a
  subst c
  exact u 0 b h α

theorem outerFiberComparison_bijective {k : ℕ} (W : Fin k → X.Opens) (z : ℤ) :
    Function.Bijective ((outerFiberComparison s V W).f z) := by
  cases z with
  | negSucc n =>
    constructor
    · intro x y _
      exact Subsingleton.elim (α := PUnit) x y
    · intro y
      refine ⟨0, ?_⟩
      apply Prod.ext <;> exact Subsingleton.elim (α := PUnit) _ _
  | ofNat n =>
    cases n with
    | succ n => exact outerFiberComparison_positive_bijective s V W n
    | zero =>
      constructor
      · intro x y hxy
        have hh := congrArg Prod.fst hxy
        funext r b h α a c e
        have hr : r = 0 := by have := h.down; omega
        have ha : a = 0 := by have := e.down; omega
        have hc : c = 0 := by have := e.down; omega
        subst r
        subst a
        subst c
        exact congrFun (congrFun (congrFun (congrFun hh 0) b) h) α
      · intro y
        refine ⟨joinZero s V W y.1, ?_⟩
        apply Prod.ext
        · funext r b h α
          have hr : r = 0 := by have := h.down; omega
          subst r
          rfl
        · exact Subsingleton.elim (α := PUnit) _ _

/-- A degreewise inverse, with its chain law derived from injectivity. -/
def inverseOfBijective {A B : KComplex K} (f : KChainMap A B)
    (hf : ∀ z, Function.Bijective (f.f z)) : KChainMap B A where
  f z := (LinearEquiv.ofBijective (f.f z) (hf z)).symm.toLinearMap
  comm z := by
    apply LinearMap.ext
    intro x
    apply (hf (z + 1)).1
    change f.f (z + 1) (A.d z ((LinearEquiv.ofBijective (f.f z) (hf z)).symm x)) =
      f.f (z + 1) ((LinearEquiv.ofBijective (f.f (z + 1)) (hf (z + 1))).symm (B.d z x))
    rw [← f.comm_apply]
    change B.d z ((LinearEquiv.ofBijective (f.f z) (hf z))
        ((LinearEquiv.ofBijective (f.f z) (hf z)).symm x)) =
      (LinearEquiv.ofBijective (f.f (z + 1)) (hf (z + 1)))
        ((LinearEquiv.ofBijective (f.f (z + 1)) (hf (z + 1))).symm (B.d z x))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem inverseOfBijective_comp {A B : KComplex K} (f : KChainMap A B)
    (hf : ∀ z, Function.Bijective (f.f z)) :
    (inverseOfBijective f hf).comp f = KChainMap.id A := by
  apply KChainMap.ext
  intro z
  exact LinearMap.ext fun x ↦ (LinearEquiv.ofBijective (f.f z) (hf z)).symm_apply_apply x

theorem comp_inverseOfBijective {A B : KComplex K} (f : KChainMap A B)
    (hf : ∀ z, Function.Bijective (f.f z)) :
    f.comp (inverseOfBijective f hf) = KChainMap.id B := by
  apply KChainMap.ext
  intro z
  exact LinearMap.ext fun x ↦ (LinearEquiv.ofBijective (f.f z) (hf z)).apply_symm_apply x

theorem isQuasiIso_of_degreewise_bijective {A B : KComplex K} (f : KChainMap A B)
    (hf : ∀ z, Function.Bijective (f.f z)) : f.IsQuasiIso := by
  intro z
  have hL := congrArg (fun g ↦ g.mapH z) (inverseOfBijective_comp f hf)
  have hR := congrArg (fun g ↦ g.mapH z) (comp_inverseOfBijective f hf)
  rw [KChainMap.mapH_comp, KChainMap.mapH_id] at hL hR
  exact ⟨Function.LeftInverse.injective
      (fun x ↦ LinearMap.congr_fun hL x),
    Function.RightInverse.surjective (fun y ↦ LinearMap.congr_fun hR y)⟩

def outerFiberInverse {k : ℕ} (W : Fin k → X.Opens) :
    KChainMap (KComplex.fib (outerAugmentation s V W)) (outerAugComplex s V W) :=
  inverseOfBijective (outerFiberComparison s V W) (outerFiberComparison_bijective s V W)

theorem outerFiberInverse_comparison {k : ℕ} (W : Fin k → X.Opens) :
    (outerFiberInverse s V W).comp (outerFiberComparison s V W) =
      KChainMap.id (outerAugComplex s V W) :=
  inverseOfBijective_comp _ _

theorem outerFiberComparison_inverse {k : ℕ} (W : Fin k → X.Opens) :
    (outerFiberComparison s V W).comp (outerFiberInverse s V W) =
      KChainMap.id (KComplex.fib (outerAugmentation s V W)) :=
  comp_inverseOfBijective _ _

theorem outerFiberComparison_isQuasiIso {k : ℕ} (W : Fin k → X.Opens) :
    (outerFiberComparison s V W).IsQuasiIso :=
  isQuasiIso_of_degreewise_bijective _ (outerFiberComparison_bijective s V W)

/-- The strict fiber map attached to an outer-cover refinement. -/
def outerFiberRestriction {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    KChainMap (KComplex.fib (outerAugmentation s V W))
      (KComplex.fib (outerAugmentation s V T)) :=
  KComplex.fibMap (((ambientSections s).outerRefinement W T ρ hρ).totMap)
    ((((tailSections s V).total).outerRefinement W T ρ hρ).totMap)
    (outerAugmentation_natural s V W T ρ hρ)

theorem outerFiberComparison_natural {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (outerFiberComparison s V T).comp (outerAugRestriction s V W T ρ hρ) =
      (outerFiberRestriction s V W T ρ hρ).comp (outerFiberComparison s V W) := by
  apply KChainMap.ext
  intro z
  apply LinearMap.ext
  intro x
  have hh := LinearMap.congr_fun
    (congrArg (fun f ↦ f.f z) (outerHeadProjection_natural s V W T ρ hρ)) x
  change (outerHeadProjection s V T).f z ((outerAugRestriction s V W T ρ hρ).f z x) =
    (((ambientSections s).outerRefinement W T ρ hρ).totMap).f z
      ((outerHeadProjection s V W).f z x) at hh
  cases z with
  | negSucc n =>
    apply Prod.ext <;> exact Subsingleton.elim (α := PUnit) _ _
  | ofNat n =>
    cases n with
    | zero =>
      apply Prod.ext
      · exact hh
      · exact Subsingleton.elim (α := PUnit) _ _
    | succ n =>
      apply Prod.ext
      · exact hh
      · change (outerTail s V T).objEq (natFiberPred n)
          (tailExtract s V T n ((outerAugRestriction s V W T ρ hρ).f (Int.ofNat (n + 1)) x)) =
          ((((tailSections s V).total).outerRefinement W T ρ hρ).totMap).f
            (Int.ofNat (n + 1) - 1)
            ((outerTail s V W).objEq (natFiberPred n) (tailExtract s V W n x))
        erw [KComplex.chainMap_objEq]
        exact congrArg ((outerTail s V T).objEq (natFiberPred n))
          (tailExtract_natural s V W T ρ hρ n x)

/-- The fiber of the augmentation, organized as an open-restriction system. -/
def outerFiberSystem {k : ℕ} (W : Fin k → X.Opens) :
    KComplexRestrictionSystem K X.Opens :=
  ((augmentation s V).restrictionMap W).fiber

def outerFiberSystemComparison {k : ℕ} (W : Fin k → X.Opens) :
    (outerAugSystem s V W).Map (outerFiberSystem s V W) where
  app O := outerFiberComparison s V (fun i ↦ O ⊓ W i)
  comm h := outerFiberComparison_natural s V _ _ id (fun _ ↦ inf_le_inf_right _ h)

/-- Actual maps of MV squares, before passing to cohomology. -/
def outerFiberComparison_squareMap {k : ℕ} (W : Fin k → X.Opens) (O₀ O₁ : X.Opens) :
    ((outerAugSystem s V W).square O₀ O₁).Map
      ((outerFiberSystem s V W).square O₀ O₁) :=
  (outerFiberSystemComparison s V W).squareMap O₀ O₁

theorem outerFiberComparison_mv {k : ℕ} (W : Fin k → X.Opens) (O₀ O₁ : X.Opens)
    (hA : ((outerAugSystem s V W).square O₀ O₁).comparison.IsQuasiIso)
    (hF : ((outerFiberSystem s V W).square O₀ O₁).comparison.IsQuasiIso)
    (n : ℤ) (x : ((outerAugSystem s V W).square O₀ O₁).D.H n) :
    (outerFiberComparison_squareMap s V W O₀ O₁).a.mapH (n + 1)
        (mayerVietorisConnecting ((outerAugSystem s V W).square O₀ O₁) hA n x) =
      mayerVietorisConnecting ((outerFiberSystem s V W).square O₀ O₁) hF n
        ((outerFiberComparison_squareMap s V W O₀ O₁).d.mapH n x) :=
  QcrGysinBTMVImageSeal.mayerVietorisConnecting_natural
    (outerFiberComparison_squareMap s V W O₀ O₁) hA hF n x

/-- The ambient outer complex is the ordinary Čech–de Rham complex. -/
def ambientCoverComparison (W : FinAffineCover X) :
    KBicomplexHom ((ambientSections s).outer W.open_) (cechDeRhamBicomplex s W) where
  map _ _ := LinearMap.id
  commH _ _ _ := rfl
  commV _ _ _ := rfl

theorem ambientCoverComparison_isQuasiIso (W : FinAffineCover X) :
    (ambientCoverComparison s W).totMap.IsQuasiIso := by
  apply isQuasiIso_of_degreewise_bijective
  intro z
  cases z with
  | ofNat n => exact ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩
  | negSucc n => exact ⟨fun x y _ ↦ Subsingleton.elim (α := PUnit) x y,
      fun y ↦ ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩

/-- The retained unaugmented inner degree is two. -/
theorem retainedFiberSign (a : ℕ) : (-1 : ℤ) ^ (a + 2) = (-1 : ℤ) ^ a := by
  rw [pow_add]
  norm_num

/-- The normal form-degree increase is three before removing the augmented slot. -/
theorem normalFiberSign (a : ℕ) :
    (-1 : ℤ) ^ ((a + 3) + 2) = -(-1 : ℤ) ^ a := by
  rw [retainedFiberSign, pow_add]
  norm_num

/-- The degree-six displacement preserves the outer Čech sign. -/
theorem degreeSixSign (a : ℕ) : (-1 : ℤ) ^ (a + 6) = (-1 : ℤ) ^ a :=
  outerSign_shift_six a

/-- The existing smart-truncation roof followed by the strict fiber isomorphism. -/
def supportedRowFiberEquiv {k : ℕ} (W : Fin k → X.Opens)
    (h : OuterConcentrated s V W) (n : ℤ) :
    (outerSupportedRow s V W).H n ≃ₗ[K] (KComplex.fib (outerAugmentation s V W)).H n :=
  (outerRoofEquiv s V W h n).symm.trans ((outerFiberComparison_isQuasiIso s V W).equiv n)

theorem supportedRowFiberEquiv_natural {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i))
    (hW : OuterConcentrated s V W) (hT : OuterConcentrated s V T) (n : ℤ)
    (x : (outerSupportedRow s V W).H n) :
    (outerFiberRestriction s V W T ρ hρ).mapH n (supportedRowFiberEquiv s V W hW n x) =
      supportedRowFiberEquiv s V T hT n
        (((((augSections s V).row 3).total.outerRefinement W T ρ hρ).totMap).mapH n x) := by
  obtain ⟨y, rfl⟩ := (outerRoofEquiv s V W hW n).surjective x
  change (outerFiberRestriction s V W T ρ hρ).mapH n
      ((outerFiberComparison s V W).mapH n ((outerRoofEquiv s V W hW n).symm
        (outerRoofEquiv s V W hW n y))) =
    (outerFiberComparison s V T).mapH n ((outerRoofEquiv s V T hT n).symm _)
  rw [LinearEquiv.symm_apply_apply, outerRoofEquiv_natural s V W T ρ hρ hW hT n y,
    LinearEquiv.symm_apply_apply]
  have hn := LinearMap.congr_fun
    (congrArg (fun f ↦ f.mapH n) (outerFiberComparison_natural s V W T ρ hρ)) y
  simpa only [KChainMap.mapH_comp, LinearMap.comp_apply] using hn.symm

end QcrGysinBTGlobalOuterFiber
