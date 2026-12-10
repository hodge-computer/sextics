import Proposal.QcrGysinBTGlobalOuterRowCup
import Proposal.QcrGysinBTGlobalOuterPrismCup
import Proposal.QcrGysinBTGlobalOuterNormal
import Proposal.QcrGysinBTGlobalOuterUnit

/-! Positive right-cup projection formulas for the global supported Gysin map. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport QcrGysinBTGlobalOuterPrism
open QcrGysinBTGlobalOuterRowCup QcrGysinBTGlobalOuterRowCupClose
open QcrGysinBTGlobalOuterRowCupDone QcrGysinBTGlobalOuterRowCupPairings
open QcrGysinBTGlobalOuterRowCupEnd QcrGysinBTGlobalOuterUnitClose
open QcrGysinBTCoherentRow QcrGysinBTCoherentRowCompat

namespace QcrGysinBTGlobalCupFinal

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

private def deRhamStructureEquiv {K : Type} [CommRing K] {Z : Scheme} [Z.IsSeparated]
    {s t : Z ⟶ Spec (CommRingCat.of K)} (e : s = t)
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) : H_dR s hZ n ≃ₗ[K] H_dR t hZ n := by
  subst t
  exact LinearEquiv.refl K _

private theorem pullback_structure {K : Type} [CommRing K] {X Z : Scheme}
    [X.IsSeparated] [Z.IsSeparated] {s : X ⟶ Spec (CommRingCat.of K)}
    {t : Z ⟶ Spec (CommRingCat.of K)} {i : Z ⟶ X} (e : i ≫ s = t)
    (hX : Nonempty (FinAffineCover X)) (hZ : Nonempty (FinAffineCover Z))
    (n : ℤ) (a : H_dR s hX n) :
    (deRhamStructureEquiv e hZ n).symm (H_dR_pullback e hZ hX n a) =
      H_dR_pullback (f := i) rfl hZ hX n a := by
  subst t
  rfl

attribute [local irreducible] deRhamStructureEquiv

private theorem H_equiv_self {K : Type} [CommRing K] (C : KComplex K) {n : ℤ} (e : n = n)
    (x : C.H n) : C.H_equiv e x = x := rfl

/-- A degree-`n` supported Gysin map, remembered only as a function. -/
private abbrev GysinFun {K : Type} [cK : CommRing K] {X Z : Scheme}
    [X.IsSeparated] [Z.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K)) (t : Z ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
    (hX : Nonempty (FinAffineCover X)) (hZ : Nonempty (FinAffineCover Z))
    (hU : Nonempty (FinAffineCover U.toScheme)) (n : ℕ) :=
  H_dR t hZ (n : ℤ) → H_dR_support (j := U.ι) (sX := s) rfl hX hU (Int.ofNat (n + 6))

/-- The source of the unit class. -/
private abbrev UnitSource {K : Type} [cK : CommRing K] {Z : Scheme}
    (t : Z ⟶ Spec (CommRingCat.of K)) (hZ : Nonempty (FinAffineCover Z)) :=
  H_dR t hZ 0

/-- The family of structure-change equivalences on a fixed scheme. -/
private abbrev StructureEquivFamily {K : Type} [cK : CommRing K] {Z : Scheme}
    (s t : Z ⟶ Spec (CommRingCat.of K)) (hZ : Nonempty (FinAffineCover Z)) :=
  ∀ n : ℤ, H_dR s hZ n ≃ₗ[K] H_dR t hZ n

/-- The degree-four right-cup projection formula for plain maps `g4`, `g0` and a
unit `u`, with exact sign `+1`. -/
private def CupFour {K : Type} [cK : CommRing K] {X Z : Scheme}
    [X.IsSeparated] [Z.IsSeparated]
    {s : X ⟶ Spec (CommRingCat.of K)} {i : Z ⟶ X} {t : Z ⟶ Spec (CommRingCat.of K)}
    (e : i ≫ s = t) (U : X.Opens)
    (hX : Nonempty (FinAffineCover X)) (hZ : Nonempty (FinAffineCover Z))
    (hU : Nonempty (FinAffineCover U.toScheme))
    (g4 : GysinFun s t U hX hZ hU 4) (g0 : GysinFun s t U hX hZ hU 0)
    (u : UnitSource t hZ) : Prop :=
  ∀ a : H_dR s hX 4, g4 (H_dR_pullback e hZ hX 4 a) =
    H_dR_support_cup_right (j := U.ι) (sX := s) rfl hX hU 6 4 (g0 u) a

/-- Rewrite the pullback degree from `Int.ofNat q` to the cast `(q : ℤ)`; every map is
a variable, so the comparison is purely formal. -/
private theorem cup_ofNat_to_cast {K : Type} [CommRing K] {X Z : Scheme}
    [X.IsSeparated] [Z.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K)) (i : Z ⟶ X) (U : X.Opens)
    (hX : Nonempty (FinAffineCover X)) (hZ : Nonempty (FinAffineCover Z))
    (hU : Nonempty (FinAffineCover U.toScheme))
    (P : ∀ n : ℤ, H_dR s hX n →ₗ[K] H_dR (i ≫ s) hZ n)
    (C : ∀ a b : ℕ, H_dR_support (j := U.ι) (sX := s) rfl hX hU (Int.ofNat a) →ₗ[K]
      H_dR s hX (Int.ofNat b) →ₗ[K]
        H_dR_support (j := U.ι) (sX := s) rfl hX hU (Int.ofNat (a + b)))
    (q : ℕ)
    (g : H_dR (i ≫ s) hZ (Int.ofNat q) →
      H_dR_support (j := U.ι) (sX := s) rfl hX hU (Int.ofNat q + 6))
    (y : H_dR_support (j := U.ι) (sX := s) rfl hX hU (Int.ofNat 6))
    (h : ∀ α : H_dR s hX (Int.ofNat q),
      cast (congrArg (H_dR_support (j := U.ι) (sX := s) rfl hX hU)
        (add_comm (Int.ofNat q) 6)) (g (P (Int.ofNat q) α)) = C 6 q y α)
    (α : H_dR s hX (q : ℤ)) :
    cast (congrArg (H_dR_support (j := U.ι) (sX := s) rfl hX hU)
      (add_comm (Int.ofNat q) 6)) (g (P (q : ℤ) α)) = C 6 q y α :=
  h α

/-- In degree four the arithmetic transport is the identity; every map is a
variable, so the comparison is purely formal. -/
private theorem cup_four_of_cast {K : Type} [CommRing K] {X Z : Scheme}
    [X.IsSeparated] [Z.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K)) (i : Z ⟶ X) (U : X.Opens)
    (hX : Nonempty (FinAffineCover X)) (hZ : Nonempty (FinAffineCover Z))
    (hU : Nonempty (FinAffineCover U.toScheme))
    (P : ∀ n : ℤ, H_dR s hX n →ₗ[K] H_dR (i ≫ s) hZ n)
    (C : ∀ a b : ℕ, H_dR_support (j := U.ι) (sX := s) rfl hX hU (Int.ofNat a) →ₗ[K]
      H_dR s hX (Int.ofNat b) →ₗ[K]
        H_dR_support (j := U.ι) (sX := s) rfl hX hU (Int.ofNat (a + b)))
    (g : GysinFun s (i ≫ s) U hX hZ hU 4)
    (y : H_dR_support (j := U.ι) (sX := s) rfl hX hU (Int.ofNat 6))
    (h : ∀ α : H_dR s hX (Int.ofNat 4),
      cast (congrArg (H_dR_support (j := U.ι) (sX := s) rfl hX hU)
        (add_comm (Int.ofNat 4) 6)) (g (P (Int.ofNat 4) α)) = C 6 4 y α)
    (a : H_dR s hX 4) : g (P 4 a) = C 6 4 y a :=
  h a

/-- Transport of the degree-four formula along an equality of coefficient ring
structures. All comparisons are between unapplied objects. -/
private theorem CupFour.transport {K : Type} {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated]
    (c₁ c₃ : CommRing K) (hc : c₁ = c₃)
    (s₁ : X ⟶ Spec (@CommRingCat.of K c₁)) (s₃ : X ⟶ Spec (@CommRingCat.of K c₃))
    (hs : HEq s₁ s₃) (i : Z ⟶ X) (U : X.Opens)
    (hX : Nonempty (FinAffineCover X)) (hZ : Nonempty (FinAffineCover Z))
    (hU : Nonempty (FinAffineCover U.toScheme))
    (g4₁ : GysinFun (cK := c₁) s₁ (i ≫ s₁) U hX hZ hU 4)
    (g4₃ : GysinFun (cK := c₃) s₃ (i ≫ s₃) U hX hZ hU 4) (h4 : HEq g4₁ g4₃)
    (g0₁ : GysinFun (cK := c₁) s₁ (i ≫ s₁) U hX hZ hU 0)
    (g0₃ : GysinFun (cK := c₃) s₃ (i ≫ s₃) U hX hZ hU 0) (h0 : HEq g0₁ g0₃)
    (u₁ : UnitSource (cK := c₁) (i ≫ s₁) hZ) (u₃ : UnitSource (cK := c₃) (i ≫ s₃) hZ)
    (hu : HEq u₁ u₃)
    (h : CupFour (cK := c₁) (rfl : i ≫ s₁ = i ≫ s₁) U hX hZ hU g4₁ g0₁ u₁) :
    CupFour (cK := c₃) (rfl : i ≫ s₃ = i ≫ s₃) U hX hZ hU g4₃ g0₃ u₃ := by
  subst hc
  cases hs
  cases h4
  cases h0
  cases hu
  exact h

section AbstractCup
open QcrGysinBTGlobalOuterNormal
open scoped BigOperators

private theorem smul_comp_comp_zero {K : Type} [CommRing K]
    {A B C D : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (f : C →ₗ[K] D) (g : B →ₗ[K] C) (e : A →ₗ[K] B) (t : ℤ) (x : A)
    (hx : e x = 0) : (t • f.comp (g.comp e)) x = 0 := by
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, hx, map_zero, smul_zero]

/-- Numeral form of a cochain-level cup in left degree six. Every object is a
variable, so the comparison is purely formal. -/
private theorem cup_six_form {K : Type} [CommRing K] {A B C : KComplex K}
    (P : KComplex.GradedPairing A B C) (q : ℤ) (x : A.obj 6) (y : B.obj q)
    (w : C.obj (6 + q)) (h : w = P.cup (Int.ofNat 6) q x y) : w = P.cup 6 q x y :=
  h

variable {K : Type} [CommRing K] {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
variable (B : BicomplexSections K X)
variable (L : ∀ U p q c, deRhamSec s U q → (B.obj U).obj p c →ₗ[K] (B.obj U).obj (p + q) c)
variable {k : ℕ} (W : Fin k → X.Opens)

/-- A right-cup term vanishes when the cochain vanishes in the internal degree it reads. -/
private theorem outerCupTerm_eq_zero (n t : ℕ) (a : ((ambientSections s).outer W).totObj t)
    (r b : ℕ) (h : PLift (r + b = n + t)) (α : Fin (b + 1) → Fin k) (j : Fin (t + 1))
    (x : (B.total.outer W).totObj n)
    (hx : ∀ (b' : ℕ) (h' : PLift (r - j.val + b' = n)) (β : Fin (b' + 1) → Fin k),
      x (r - j.val) b' h' β = 0) :
    outerCupTerm s B L W n t a r b h α j x = 0 := by
  unfold outerCupTerm
  split_ifs with hj
  · exact smul_comp_comp_zero _ _ _ _ x (hx _ _ _)
  · rfl

/-- The selected right-cup term, with trivial outer sign, evaluated on a cochain
whose restricted degree-zero component has a known internal cup `Y`. -/
private theorem outerCupTerm_selected (n a b : ℕ) (α : Fin (b + 1) → Fin k)
    (z : ((ambientSections s).outer W).totObj (a + b))
    (x : (B.total.outer W).totObj n) (Y : (B.obj (opensInter W α)).totObj (n + a))
    (hY : ∀ front : Fin (0 + 1) → Fin (b + 1),
      internalCup a (fun p c ↦ L (opensInter W α) p a c
          (deRhamSecRes s (inter_subtuple W α id) a (z a b ⟨rfl⟩ (α ∘ id))))
        n (n + a) rfl
        ((B.res (inter_subtuple W α front)).totMap.f (Int.ofNat n)
          (x n 0 ⟨rfl⟩ (α ∘ front))) = Y) :
    outerCupTerm s B L W n (a + b) z (n + a) b ⟨by omega⟩ α ⟨a, by omega⟩ x = Y := by
  have helper (r b₁ b₂ : ℕ) (hr : r = n) (h₁ : b₁ = 0) (h₂ : b₂ = b)
      (front : Fin (b₁ + 1) → Fin (b + 1)) (back : Fin (b₂ + 1) → Fin (b + 1))
      (hb : ∀ i, (back i).val = b₁ + i.val)
      (e : PLift (r + b₁ = n)) (er : r + a = n + a) (ez : PLift (a + b₂ = a + b)) :
      (-1 : ℤ) ^ (b₁ * a) •
        internalCup a (fun p c ↦ L (opensInter W α) p a c
          (deRhamSecRes s (inter_subtuple W α back) a (z a b₂ ez (α ∘ back))))
          r (n + a) er
          ((B.res (inter_subtuple W α front)).totMap.f (Int.ofNat r)
            (x r b₁ e (α ∘ front))) = Y := by
    subst r b₁ b₂
    have hb' : back = id := funext fun i ↦ Fin.ext ((hb i).trans (Nat.zero_add i.val))
    subst back
    simp only [Nat.zero_mul, pow_zero, one_smul]
    exact hY front
  simp only [outerCupTerm, dite_eq_left (show a ≤ n + a ∧ a + b - a ≤ b by omega)]
  exact helper (n + a - a) (b - (a + b - a)) (a + b - a) (by omega) (by omega) (by omega) _ _
    (fun _ ↦ rfl) ⟨by omega⟩ (by omega) ⟨by omega⟩

/-- A right-cup term outside the Alexander–Whitney range is zero. -/
private theorem outerCupTerm_of_not (n t : ℕ) (a : ((ambientSections s).outer W).totObj t)
    (r b : ℕ) (h : PLift (r + b = n + t)) (α : Fin (b + 1) → Fin k) (j : Fin (t + 1))
    (x : (B.total.outer W).totObj n) (hc : ¬(j.val ≤ r ∧ t - j.val ≤ b)) :
    outerCupTerm s B L W n t a r b h α j x = 0 := by
  simp only [outerCupTerm, dite_eq_right hc, LinearMap.zero_apply]

end AbstractCup

-- The intersection cochain argument below follows QcrGysinBTIntersectionLaws.
section IntersectionChain
open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrTraceFormInstance QcrTraceForm
open QcrGysinBT QcrGysinBinding QcrGysinBTGlobalOuterNormal
open QcrGysinBTGlobalOuterUnitDone
open scoped BigOperators
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing

attribute [local irreducible] deRhamMap coefficientCoverEquiv
attribute [local implicit_reducible] augFixedColumn KBicomplex.tot

variable {K : Type} [Field K] {X Z : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens) (jZ : Z ⟶ X)

section Cochain
variable {k : ℕ} {W : Fin k → X.Opens} (D : IntersectionNormalData s V jZ W)

private theorem normal_eval (n a b : ℕ) (h : PLift (6 + a + b = n + 6))
    (x : (familyBicomplex (jZ ≫ s) (fun j ↦ jZ ⁻¹ᵁ W j)).totObj n)
    (α : Fin (b + 1) → Fin k) :
    (intersectionOuterNormalChainMap s V jZ D).f (Int.ofNat n) x (6 + a) b h α =
      D.rowSlot a b α (deRhamSecRes (jZ ≫ s) (preimageInter jZ W α).ge a
        (x a b ⟨by have := h.down; omega⟩ α)) :=
  congrFun (shiftRowInclFun_add (((augSections s V).row 3).total.outer W) 6 n _ a b h) α

private theorem normal_lt (n a b : ℕ) (h : PLift (a + b = n + 6))
    (ha : a < 6) (x : (familyBicomplex (jZ ≫ s) (fun j ↦ jZ ⁻¹ᵁ W j)).totObj n) :
    (intersectionOuterNormalChainMap s V jZ D).f (Int.ofNat n) x a b h = 0 :=
  shiftRowInclFun_of_lt (((augSections s V).row 3).total.outer W) 6 n _ a b h (by omega)

private theorem normal_pullback_eval (n a b : ℕ) (h : PLift (6 + a + b = n + 6))
    (z : ((ambientSections s).outer W).totObj n) (α : Fin (b + 1) → Fin k) :
    (intersectionOuterNormalChainMap s V jZ D).f (Int.ofNat n)
        ((sourcePullbackChain s jZ W).f (Int.ofNat n) z) (6 + a) b h α =
    D.rowSlot a b α (deRhamMap (secPullback (f := jZ) rfl le_rfl) a
      (z a b ⟨by have := h.down; omega⟩ α)) := by
  erw [normal_eval]
  apply congrArg (D.rowSlot a b α)
  change deRhamSecRes (jZ ≫ s) _ a (deRhamMap (secPullback (f := jZ) rfl _) a _) = _
  exact (deRhamSecRes_secPullback (f := jZ) rfl le_rfl
    (preimageInter jZ W α).ge le_rfl _ a (z a b ⟨by have := h.down; omega⟩ α)).trans
    (congrArg (deRhamMap (secPullback (f := jZ) rfl le_rfl) a)
      (LinearMap.congr_fun (deRhamSecRes_id s _ a) (z a b ⟨by have := h.down; omega⟩ α)))

private theorem normal_unit_restrict (b : ℕ) (α : Fin 1 → Fin k)
    (β : Fin (b + 1) → Fin k) (h : opensInter W β ≤ opensInter W α) :
    (cohomologyRowMap (augFixedBicomplexRes s V h) 3).totMap.f 6
      (D.rowSlot 0 0 α (deRhamOne (K := K))) =
    D.rowSlot 0 b β (deRhamOne (K := K)) := by
  have hr := (D.res 0 0 b α β h (deRhamOne (K := K))).symm
  change (cohomologyRowMap (augFixedBicomplexRes s V h) 3).totMap.f 6
    (D.rowSlot 0 0 α (deRhamOne (K := K))) =
    D.rowSlot 0 b β (deRhamSecRes (jZ ≫ s) (jZ.preimage_mono h) 0
      (deRhamOne (K := K))) at hr
  simpa only [deRhamSecRes, deRhamMap_one] using hr

attribute [local irreducible] intersectionOuterNormalChainMap sourcePullbackChain

/-- The normal image of the constant unit, as a degree-six row cochain. -/
private def intersectionUnitCochain : (((augSections s V).row 3).total.outer W).totObj 6 :=
  (intersectionOuterNormalChainMap s V jZ D).f 0
    (QcrGysinBTGlobalOuterNormal.familyUnit (jZ ≫ s) (fun j ↦ jZ ⁻¹ᵁ W j))

/-- Right wedge of the normal unit slot with an ambient form is the normal slot of
its pullback, with sign `+1`. -/
private def IntersectionUnitCup : Prop :=
  ∀ b (α : Fin (b + 1) → Fin k) q (ω : deRhamSec s (opensInter W α) q),
    internalCup q (fun p c ↦ rowCupSlot s V (opensInter W α) p q c ω)
      6 (6 + q) rfl (D.rowSlot 0 b α (deRhamOne (K := K))) =
        D.rowSlot q b α (deRhamMap (secPullback (f := jZ) rfl le_rfl) q ω)

private theorem intersection_unit_eval (α : Fin 1 → Fin k) :
    (intersectionUnitCochain s V jZ D) 6 0 ⟨rfl⟩ α =
      D.rowSlot 0 0 α (deRhamOne (K := K)) :=
  intersectionOuterNormalChainMap_one s V jZ D α

private theorem intersectionCup_selected (hcup : IntersectionUnitCup s V jZ D) (a b : ℕ)
    (α : Fin (b + 1) → Fin k)
    (z : ((ambientSections s).outer W).totObj (a + b)) :
    outerCupTerm s ((augSections s V).row 3)
      (rowCupSlot s V) W 6 (a + b) z
      (6 + a) b ⟨by omega⟩ α ⟨a, by omega⟩ (intersectionUnitCochain s V jZ D) =
    D.rowSlot a b α
      (deRhamMap (secPullback (f := jZ) rfl le_rfl) a (z a b ⟨rfl⟩ α)) :=
  outerCupTerm_selected s ((augSections s V).row 3) (rowCupSlot s V) W 6 a b α z
    (intersectionUnitCochain s V jZ D) _ (fun front ↦
    (congrArg (fun y ↦ internalCup a (fun p c ↦ rowCupSlot s V (opensInter W α) p a c
        (deRhamSecRes s (inter_subtuple W α id) a (z a b ⟨rfl⟩ (α ∘ id)))) 6 (6 + a) rfl
        ((((augSections s V).row 3).res (inter_subtuple W α front)).totMap.f (Int.ofNat 6) y))
      (intersection_unit_eval s V jZ D (α ∘ front))).trans
    ((congrArg (internalCup a (fun p c ↦ rowCupSlot s V (opensInter W α) p a c
        (deRhamSecRes s (inter_subtuple W α id) a (z a b ⟨rfl⟩ (α ∘ id)))) 6 (6 + a) rfl)
      (normal_unit_restrict s V jZ D b (α ∘ front) α (inter_subtuple W α front))).trans
    ((hcup b α a _).trans
      (congrArg (fun ω ↦ D.rowSlot a b α (deRhamMap (secPullback (f := jZ) rfl le_rfl) a ω))
        (LinearMap.congr_fun (deRhamSecRes_id s (opensInter W α) a) (z a b ⟨rfl⟩ α))))))

private theorem intersectionCupTerm_zero (t r b : ℕ) (h : PLift (r + b = 6 + t))
    (z : ((ambientSections s).outer W).totObj t) (α : Fin (b + 1) → Fin k)
    (j : Fin (t + 1)) (hlt : r - j.val < 6) :
    outerCupTerm s ((augSections s V).row 3) (rowCupSlot s V) W 6 t z r b h α j
      (intersectionUnitCochain s V jZ D) = 0 :=
  outerCupTerm_eq_zero s ((augSections s V).row 3) (rowCupSlot s V) W 6 t z r b h α j _
    (fun b' h' β ↦ congrFun (normal_lt s V jZ D 0 (r - j.val) b' h' hlt _) β)

/-- The intersection normal cochain in unshifted row degree `6 + n`. -/
private def intersectionCochain (n : ℕ)
    (x : (familyBicomplex (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i)).totObj n) :
    (outerSupportedRow s V W).obj (6 + Int.ofNat n) :=
  cechTotCast (((augSections s V).row 3).total.outer W) (Nat.add_comm n 6)
    ((intersectionOuterNormalChainMap s V jZ D).f (Int.ofNat n) x)

private theorem intersectionUnitCochain_eq :
    intersectionCochain s V jZ D 0
        (QcrGysinBTGlobalOuterNormal.familyUnit (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i)) =
      intersectionUnitCochain s V jZ D :=
  rfl

/-- Strict cochain projection formula; the only transport reorders total degrees. -/
private theorem intersectionNormalMap_cup_right_unit (hcup : IntersectionUnitCup s V jZ D)
    (q : ℕ) (z : ((ambientSections s).outer W).totObj q) :
    intersectionCochain s V jZ D q ((sourcePullbackChain s jZ W).f (Int.ofNat q) z) =
      (PR_row s V W).cup (Int.ofNat 6) (Int.ofNat q) (intersectionUnitCochain s V jZ D) z := by
  refine Eq.trans ?_ (PR_row_cup_nat s V W 6 q (intersectionUnitCochain s V jZ D) z).symm
  funext r b h α
  change PLift (r + b = 6 + q) at h
  refine Eq.trans ?_ (outerCup_apply s ((augSections s V).row 3) (rowCupSlot s V) W 6 q z
    (intersectionUnitCochain s V jZ D) r b h α).symm
  change (intersectionOuterNormalChainMap s V jZ D).f (Int.ofNat q)
      ((sourcePullbackChain s jZ W).f (Int.ofNat q) z) r b ⟨by have := h.down; omega⟩ α = _
  by_cases hr : 6 ≤ r
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hq : q = a + b := by have := h.down; omega
    subst q
    rw [Finset.sum_eq_single (⟨a, by omega⟩ : Fin (a + b + 1))]
    · exact (normal_pullback_eval s V jZ D (a + b) a b _ z α).trans
        (intersectionCup_selected s V jZ D hcup a b α z).symm
    · intro j _ hj
      by_cases hc : j.val ≤ 6 + a ∧ (a + b) - j.val ≤ b
      · exact intersectionCupTerm_zero s V jZ D (a + b) (6 + a) b h z α j (by
          simp only [ne_eq, Fin.ext_iff] at hj
          omega)
      · exact outerCupTerm_of_not s ((augSections s V).row 3) (rowCupSlot s V) W 6 (a + b) z
          (6 + a) b h α j _ hc
    · simp
  · refine (congrFun (normal_lt s V jZ D q r b _ (by omega) _) α).trans ?_
    exact (Finset.sum_eq_zero fun j _ ↦
      intersectionCupTerm_zero s V jZ D q r b h z α j (by omega)).symm

/-- The same formula in the numeral form produced by cohomology representatives. -/
private theorem intersectionNormalMap_cup_right_cochain (hcup : IntersectionUnitCup s V jZ D)
    (q : ℕ) (z : ((ambientSections s).outer W).totObj q) :
    intersectionCochain s V jZ D q ((sourcePullbackChain s jZ W).f (Int.ofNat q) z) =
      (PR_row s V W).cup 6 (Int.ofNat q)
        (intersectionCochain s V jZ D 0
          (QcrGysinBTGlobalOuterNormal.familyUnit (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i))) z :=
  cup_six_form (PR_row s V W) (Int.ofNat q) _ z _
    ((intersectionNormalMap_cup_right_unit s V jZ D hcup q z).trans
      (congrArg (fun u ↦ (PR_row s V W).cup (Int.ofNat 6) (Int.ofNat q) u z)
        (intersectionUnitCochain_eq s V jZ D).symm))

private theorem objEq_nat (B : KBicomplex K) {n r : ℕ} (e : n = r) (x : B.totObj n) :
    B.tot.objEq (congrArg Int.ofNat e) x = cechTotCast B e x := by
  subst r
  rfl

private theorem objEq_closed (C : KComplex K) {n r : ℤ} (e : n = r)
    (x : C.obj n) (hx : C.d n x = 0) : C.d r (C.objEq e x) = 0 := by
  subst r
  exact hx

private theorem H_equiv_mkH (C : KComplex K) {n r : ℤ} (e : n = r)
    (x : C.obj n) (hx : C.d n x = 0) :
    C.H_equiv e (C.mkH n x hx) =
      C.mkH r (C.objEq e x) (objEq_closed C e x hx) := by
  subst r
  rfl

/-- The induced intersection normal map with its degree-six displacement explicit. -/
private def intersectionImage (q : ℕ)
    (x : (familyBicomplex (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i)).tot.H (Int.ofNat q)) :
    (outerSupportedRow s V W).H (6 + Int.ofNat q) :=
  (outerSupportedRow s V W).H_equiv (add_comm (Int.ofNat q) 6)
    (shiftCohomologyEquiv (outerSupportedRow s V W) 6 (Int.ofNat q)
      ((intersectionOuterNormalChainMap s V jZ D).mapH (Int.ofNat q) x))

private theorem intersectionCochain_closed (n : ℕ)
    (x : (familyBicomplex (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i)).tot.obj (Int.ofNat n))
    (hx : (familyBicomplex (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i)).tot.d (Int.ofNat n) x = 0) :
    (outerSupportedRow s V W).d (6 + Int.ofNat n) (intersectionCochain s V jZ D n x) = 0 := by
  have hd : (shiftComplex (outerSupportedRow s V W) 6).d (Int.ofNat n)
      ((intersectionOuterNormalChainMap s V jZ D).f (Int.ofNat n) x) = 0 := by
    rw [(intersectionOuterNormalChainMap s V jZ D).comm_apply, hx, map_zero]
  change (outerSupportedRow s V W).objEq
    (by omega : (Int.ofNat n + 6) + 1 = (Int.ofNat n + 1) + 6)
    ((outerSupportedRow s V W).d (Int.ofNat n + 6)
      ((intersectionOuterNormalChainMap s V jZ D).f (Int.ofNat n) x)) = 0 at hd
  have hz := ((outerSupportedRow s V W).objEq _).map_eq_zero_iff.mp hd
  change (outerSupportedRow s V W).d (6 + Int.ofNat n)
    (cechTotCast (((augSections s V).row 3).total.outer W) (Nat.add_comm n 6)
      ((intersectionOuterNormalChainMap s V jZ D).f (Int.ofNat n) x)) = 0
  erw [← objEq_nat]
  exact objEq_closed (outerSupportedRow s V W) _ _ hz

private theorem intersectionImage_mkH (n : ℕ)
    (x : (familyBicomplex (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i)).tot.obj (Int.ofNat n))
    (hx : (familyBicomplex (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i)).tot.d (Int.ofNat n) x = 0) :
    intersectionImage s V jZ D n
        ((familyBicomplex (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i)).tot.mkH (Int.ofNat n) x hx) =
      (outerSupportedRow s V W).mkH (6 + Int.ofNat n) (intersectionCochain s V jZ D n x)
        (intersectionCochain_closed s V jZ D n x hx) := by
  unfold intersectionImage
  rw [KChainMap.mapH_mkH]
  change (outerSupportedRow s V W).H_equiv (add_comm (Int.ofNat n) 6)
    ((outerSupportedRow s V W).mkH (Int.ofNat n + 6)
      ((intersectionOuterNormalChainMap s V jZ D).f (Int.ofNat n) x) _) = _
  erw [H_equiv_mkH]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  exact Subtype.ext (objEq_nat (((augSections s V).row 3).total.outer W) (Nat.add_comm n 6) _)

/-- Right cup with a pulled-back ambient class commutes with the intersection normal
map, with the degree-six displacement explicit and exact sign `+1`. -/
private theorem intersectionNormalMap_cup_right (hcup : IntersectionUnitCup s V jZ D) (q : ℕ)
    (α : ((ambientSections s).outer W).tot.H (Int.ofNat q)) :
    intersectionImage s V jZ D q (sourcePullback s jZ W (Int.ofNat q) α) =
      (PR_row s V W).mapH 6 (Int.ofNat q)
        (intersectionImage s V jZ D 0
          (QcrGysinBTGlobalOuterUnitDone.familyUnitClass (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i))) α := by
  induction α using Submodule.Quotient.induction_on with
  | H a =>
    change intersectionImage s V jZ D q ((sourcePullbackChain s jZ W).mapH (Int.ofNat q)
      (((ambientSections s).outer W).tot.mkH (Int.ofNat q) a.val a.property)) = _
    erw [KChainMap.mapH_mkH, intersectionImage_mkH]
    change _ = (PR_row s V W).mapH 6 (Int.ofNat q)
      (intersectionImage s V jZ D 0
        ((familyBicomplex (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i)).tot.mkH 0
          (QcrGysinBTGlobalOuterNormal.familyUnit (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i))
          (QcrGysinBTLocalToGlobalUnit.familyUnit_closed (jZ ≫ s) (fun i ↦ jZ ⁻¹ᵁ W i))))
      (((ambientSections s).outer W).tot.mkH (Int.ofNat q) a.val a.property)
    erw [intersectionImage_mkH, KComplex.GradedPairing.mapH_mkH]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    exact Subtype.ext (intersectionNormalMap_cup_right_cochain s V jZ D hcup q a.val)

/-- Inverting the support roof preserves the projection formula with sign `+1`. -/
private theorem intersectionAugGysin_cup_right (hcup : IntersectionUnitCup s V jZ D)
    (h : OuterConcentrated s V W) (q : ℕ)
    (α : ((ambientSections s).outer W).tot.H (Int.ofNat q)) :
    (outerRoofEquiv s V W h (6 + Int.ofNat q)).symm
        (intersectionImage s V jZ D q (sourcePullback s jZ W (Int.ofNat q) α)) =
      (PA_aug s V W).mapH 6 (Int.ofNat q)
        ((outerRoofEquiv s V W h 6).symm
          (intersectionImage s V jZ D 0
            (QcrGysinBTGlobalOuterUnitDone.familyUnitClass (jZ ≫ s)
              (fun i ↦ jZ ⁻¹ᵁ W i)))) α := by
  rw [intersectionNormalMap_cup_right s V jZ D hcup]
  exact outerRoofEquiv_symm_cup_right s V W h 6 (Int.ofNat q) _ α

end Cochain

section Fiber
variable (W : FinAffineCover X)

attribute [local irreducible] KChainMap.mapH KComplex.GradedPairing.mapH
attribute [local irreducible] outerRoofEquiv supportedRowFiberEquiv

private theorem fiberEquiv_apply {k : ℕ} (T : Fin k → X.Opens)
    (hW : OuterConcentrated s V T) (n : ℤ) (x : (outerSupportedRow s V T).H n) :
    supportedRowFiberEquiv s V T hW n x =
      (outerFiberComparison s V T).mapH n ((outerRoofEquiv s V T hW n).symm x) := by
  unfold supportedRowFiberEquiv
  rfl

/-- Numeral form of the fiber comparison of right cups in degrees `6` and `q`. -/
private theorem fiberComparison_cup_six (q : ℕ)
    (x : (outerAugComplex s V W.open_).H 6)
    (a : ((ambientSections s).outer W.open_).tot.H (Int.ofNat q)) :
    (outerFiberComparison s V W.open_).mapH (6 + Int.ofNat q)
        ((PA_aug s V W.open_).mapH 6 (Int.ofNat q) x a) =
      (PF_fiber s V W).mapH 6 (Int.ofNat q)
        ((outerFiberComparison s V W.open_).mapH 6 x) a :=
  outerFiberComparison_cup_right s V W 5 q x a

/-- The canonical supported-row-to-fiber equivalence sends the intersection normal
image of an ambient pullback to right cup with the normal unit, with sign `+1`. -/
private theorem intersectionFiberGysin_cup_right
    (D : IntersectionNormalData s V jZ W.open_) (hcup : IntersectionUnitCup s V jZ D)
    (h : OuterConcentrated s V W.open_) (q : ℕ)
    (α : ((ambientSections s).outer W.open_).tot.H (Int.ofNat q)) :
    supportedRowFiberEquiv s V W.open_ h (6 + Int.ofNat q)
        (intersectionImage s V jZ D q (sourcePullback s jZ W.open_ (Int.ofNat q) α)) =
      (PF_fiber s V W).mapH 6 (Int.ofNat q)
        (supportedRowFiberEquiv s V W.open_ h 6
          (intersectionImage s V jZ D 0
            (QcrGysinBTGlobalOuterUnitDone.familyUnitClass (jZ ≫ s)
              (fun i ↦ jZ ⁻¹ᵁ W.open_ i)))) α := by
  refine (fiberEquiv_apply s V W.open_ h (6 + Int.ofNat q) _).trans ?_
  refine Eq.trans ?_ (congrArg (fun y ↦ (PF_fiber s V W).mapH 6 (Int.ofNat q) y α)
    (fiberEquiv_apply s V W.open_ h 6 _).symm)
  refine (congrArg ((outerFiberComparison s V W.open_).mapH (6 + Int.ofNat q))
    (intersectionAugGysin_cup_right s V jZ D hcup h q α)).trans ?_
  exact fiberComparison_cup_six s V W q _ α

end Fiber

end IntersectionChain

section Global

variable {K : Type} [Field K] {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) (iZ : Z ⟶ X)
variable (W : FinAffineCover X)
variable (haff : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W.open_ i))
variable (hZcov : ⨆ i, iZ ⁻¹ᵁ W.open_ i = ⊤)
variable (hX : Nonempty (FinAffineCover X)) (hZ : Nonempty (FinAffineCover Z))

variable (U : X.Opens) {m : ℕ} (V : Fin m → X.Opens)
variable (hVle : ∀ i, V i ≤ U) (hV : ∀ i, IsAffineOpen (V i))
variable (hcov : ⨆ i, V i = U) (ρ : Fin m → Fin W.m)
variable (hρ : ∀ i, V i ≤ W.open_ (ρ i))
variable (hU : Nonempty (FinAffineCover U.toScheme))

attribute [local irreducible] KChainMap.mapH KComplex.GradedPairing.mapH outerNormalChainMap
attribute [local irreducible] augmentationFiberToSupportEquiv outerRoofEquiv supportedRowFiberEquiv
attribute [local irreducible] H_dR_pullback H_dR_support_cup_right

private theorem supportRoof_degree (hW : OuterConcentrated s V W.open_)
    {n r : ℤ} (e : n = r) (x : (outerSupportedRow s V W.open_).H n) :
    cast (congrArg (H_dR_support (j := U.ι) (sX := s) rfl hX hU) e)
      (augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU n
        (supportedRowFiberEquiv s V W.open_ hW n x)) =
    augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU r
      (supportedRowFiberEquiv s V W.open_ hW r
        ((outerSupportedRow s V W.open_).H_equiv e x)) := by
  subst r
  rfl

/-- The plain map `g` computes, on ambient pullbacks, the supported image of the
intersection normal map written through the indexed family complex. -/
private def GysinBridge
    (D : QcrGysinBTGlobalOuterNormal.IntersectionNormalData s V iZ W.open_)
    (hW : OuterConcentrated s V W.open_) (n : ℕ)
    (g : H_dR (iZ ≫ s) hZ (Int.ofNat n) →
      H_dR_support (j := U.ι) (sX := s) rfl hX hU (Int.ofNat n + 6)) : Prop :=
  ∀ a : ((ambientSections s).outer W.open_).tot.H (Int.ofNat n),
    g (H_dR_pullback (f := iZ) rfl hZ hX (Int.ofNat n)
        (H_dR_equiv s hX W (Int.ofNat n)
          ((ambientCoverComparison s W).totMap.mapH (Int.ofNat n) a))) =
      augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU (Int.ofNat n + 6)
        (supportedRowFiberEquiv s V W.open_ hW (Int.ofNat n + 6)
          (shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 (Int.ofNat n)
            ((QcrGysinBTGlobalOuterNormal.intersectionOuterNormalChainMap s V iZ D).mapH
              (Int.ofNat n) (sourcePullback s iZ W.open_ (Int.ofNat n) a))))

/-- The plain map `g0` sends the unit `u` to the supported image of the family unit. -/
private def GysinUnitBridge
    (D : QcrGysinBTGlobalOuterNormal.IntersectionNormalData s V iZ W.open_)
    (hW : OuterConcentrated s V W.open_)
    (g0 : H_dR (iZ ≫ s) hZ (Int.ofNat 0) →
      H_dR_support (j := U.ι) (sX := s) rfl hX hU (Int.ofNat 0 + 6))
    (u : H_dR (iZ ≫ s) hZ 0) : Prop :=
  g0 u =
    augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU (Int.ofNat 0 + 6)
      (supportedRowFiberEquiv s V W.open_ hW (Int.ofNat 0 + 6)
        (shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 (Int.ofNat 0)
          ((QcrGysinBTGlobalOuterNormal.intersectionOuterNormalChainMap s V iZ D).mapH
            (Int.ofNat 0)
            (QcrGysinBTGlobalOuterUnitDone.familyUnitClass (iZ ≫ s)
              (fun i ↦ iZ ⁻¹ᵁ W.open_ i)))))

/-- The only declaration comparing the source Čech complex of `normalSourceCover`
with the indexed family complex: the supported Gysin map on an ambient pullback and
on the global unit, both written through the family complex. -/
private theorem intersectionGysin_bridge
    (D : QcrGysinBTGlobalOuterNormal.IntersectionNormalData s V iZ W.open_)
    (hW : OuterConcentrated s V W.open_) :
    (∀ n : ℕ, GysinBridge s iZ W hX hZ U V hVle hV hcov ρ hρ hU D hW n
      (⇑(QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData s U V hVle hV hcov W ρ hρ
        D hW haff hZcov hX hU n))) ∧
    GysinUnitBridge s iZ W hX hZ U V hVle hV hcov ρ hρ hU D hW
      (⇑(QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData s U V hVle hV hcov W ρ hρ
        D hW haff hZcov hX hU 0))
      (globalUnit s iZ hZ W.open_ haff hZcov) := by
  have hsq : (pullbackChainMap (f := iZ) rfl (normalSourceCover haff hZcov) W id
      (fun _ ↦ le_rfl)).comp (ambientCoverComparison s W).totMap =
      sourcePullbackChain s iZ W.open_ := by
    apply KChainMap.ext
    intro n
    cases n <;> rfl
  have hsrc : ∀ (q : ℤ) (a : ((ambientSections s).outer W.open_).tot.H q),
      (H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haff hZcov) q).symm
        (H_dR_pullback (f := iZ) rfl hZ hX q
          (H_dR_equiv s hX W q ((ambientCoverComparison s W).totMap.mapH q a))) =
        sourcePullback s iZ W.open_ q a := by
    intro q a
    rw [H_dR_pullback_eq_pullbackChainMap (f := iZ) rfl hZ hX
      (normalSourceCover haff hZcov) W id (fun _ ↦ le_rfl)]
    change (H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haff hZcov) q).symm
      (H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haff hZcov) q
        ((pullbackChainMap (f := iZ) rfl (normalSourceCover haff hZcov) W id
          (fun _ ↦ le_rfl)).mapH q
          ((H_dR_equiv s hX W q).symm (H_dR_equiv s hX W q
            ((ambientCoverComparison s W).totMap.mapH q a))))) = _
    erw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (LinearMap.congr_fun (KChainMap.mapH_comp _ _ q) a).symm.trans
      (congrArg (fun f : KChainMap _ _ ↦ f.mapH q a) hsq)
  have happ : ∀ (n : ℕ) (x : H_dR (iZ ≫ s) hZ (Int.ofNat n)),
      QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData s U V hVle hV hcov W ρ hρ
          D hW haff hZcov hX hU n x =
        augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU (Int.ofNat n + 6)
          (supportedRowFiberEquiv s V W.open_ hW (Int.ofNat n + 6)
            (shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 (Int.ofNat n)
              ((QcrGysinBTGlobalOuterNormal.intersectionOuterNormalChainMap s V iZ D).mapH
                (Int.ofNat n)
                ((H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haff hZcov)
                  (Int.ofNat n)).symm x)))) :=
    fun _ _ ↦ rfl
  refine ⟨fun n a ↦ ?_, ?_⟩
  · exact (happ n _).trans (congrArg (fun c ↦
      augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU (Int.ofNat n + 6)
        (supportedRowFiberEquiv s V W.open_ hW (Int.ofNat n + 6)
          (shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 (Int.ofNat n)
            ((QcrGysinBTGlobalOuterNormal.intersectionOuterNormalChainMap s V iZ D).mapH
              (Int.ofNat n) c)))) (hsrc (Int.ofNat n) a))
  · exact (happ 0 _).trans (congrArg (fun c ↦
      augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU (Int.ofNat 0 + 6)
        (supportedRowFiberEquiv s V W.open_ hW (Int.ofNat 0 + 6)
          (shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 (Int.ofNat 0)
            ((QcrGysinBTGlobalOuterNormal.intersectionOuterNormalChainMap s V iZ D).mapH
              (Int.ofNat 0) c)))) (globalUnit_sourceCover s iZ hZ W.open_ haff hZcov))

/-- Projection formula for plain maps satisfying the bridge predicates, reduced to
the fiber-level formula. The only transport is the arithmetic one between `q + 6`
and `6 + q`; every comparison is an explicit congruence with sign `+1`. -/
private theorem cup_right_core
    (D : QcrGysinBTGlobalOuterNormal.IntersectionNormalData s V iZ W.open_)
    (hW : OuterConcentrated s V W.open_) (q : ℕ)
    (g : H_dR (iZ ≫ s) hZ (Int.ofNat q) →
      H_dR_support (j := U.ι) (sX := s) rfl hX hU (Int.ofNat q + 6))
    (g0 : H_dR (iZ ≫ s) hZ (Int.ofNat 0) →
      H_dR_support (j := U.ι) (sX := s) rfl hX hU (Int.ofNat 0 + 6))
    (u : H_dR (iZ ≫ s) hZ 0)
    (hg : GysinBridge s iZ W hX hZ U V hVle hV hcov ρ hρ hU D hW q g)
    (hu : GysinUnitBridge s iZ W hX hZ U V hVle hV hcov ρ hρ hU D hW g0 u)
    (N : (familyBicomplex (iZ ≫ s) (fun j ↦ iZ ⁻¹ᵁ W.open_ j)).tot.H (Int.ofNat q) →
      (outerSupportedRow s V W.open_).H (6 + Int.ofNat q))
    (hN : ∀ c, N c = (outerSupportedRow s V W.open_).H_equiv (add_comm (Int.ofNat q) 6)
      (shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 (Int.ofNat q)
        ((QcrGysinBTGlobalOuterNormal.intersectionOuterNormalChainMap s V iZ D).mapH
          (Int.ofNat q) c)))
    (u6 : (outerSupportedRow s V W.open_).H 6)
    (hu6 : u6 = shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 (Int.ofNat 0)
      ((QcrGysinBTGlobalOuterNormal.intersectionOuterNormalChainMap s V iZ D).mapH
        (Int.ofNat 0)
        (QcrGysinBTGlobalOuterUnitDone.familyUnitClass (iZ ≫ s)
          (fun i ↦ iZ ⁻¹ᵁ W.open_ i))))
    (hf : ∀ z : ((ambientSections s).outer W.open_).tot.H (Int.ofNat q),
      supportedRowFiberEquiv s V W.open_ hW (6 + Int.ofNat q)
          (N (sourcePullback s iZ W.open_ (Int.ofNat q) z)) =
        (PF_fiber s V W).mapH 6 (Int.ofNat q)
          (supportedRowFiberEquiv s V W.open_ hW 6 u6) z)
    (α : H_dR s hX (Int.ofNat q)) :
    cast (congrArg (H_dR_support (j := U.ι) (sX := s) rfl hX hU)
      (add_comm (Int.ofNat q) 6))
      (g (H_dR_pullback (f := iZ) rfl hZ hX (Int.ofNat q) α)) =
      H_dR_support_cup_right (j := U.ι) (sX := s) rfl hX hU 6 q (g0 u) α := by
  have key : ∀ z : ((ambientSections s).outer W.open_).tot.H (Int.ofNat q),
      cast (congrArg (H_dR_support (j := U.ι) (sX := s) rfl hX hU)
        (add_comm (Int.ofNat q) 6))
        (g (H_dR_pullback (f := iZ) rfl hZ hX (Int.ofNat q)
            (H_dR_equiv s hX W (Int.ofNat q)
              ((ambientCoverComparison s W).totMap.mapH (Int.ofNat q) z)))) =
        H_dR_support_cup_right (j := U.ι) (sX := s) rfl hX hU 6 q (g0 u)
          (H_dR_equiv s hX W (Int.ofNat q)
            ((ambientCoverComparison s W).totMap.mapH (Int.ofNat q) z)) := by
    intro z
    have hp := QcrGysinBTGlobalOuterPrismCupEnd.augmentationFiberToSupportEquiv_cup_right
      s U V hVle hV hcov W ρ hρ hX hU 6 q (supportedRowFiberEquiv s V W.open_ hW 6 u6) z
    have h1 := congrArg (cast (congrArg (H_dR_support (j := U.ι) (sX := s) rfl hX hU)
      (add_comm (Int.ofNat q) 6))) (hg z)
    have h2 := supportRoof_degree s W hX U V hVle hV hcov ρ hρ hU hW
      (add_comm (Int.ofNat q) 6)
      (shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 (Int.ofNat q)
        ((QcrGysinBTGlobalOuterNormal.intersectionOuterNormalChainMap s V iZ D).mapH
          (Int.ofNat q) (sourcePullback s iZ W.open_ (Int.ofNat q) z)))
    have h3 := congrArg
      (augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU (6 + Int.ofNat q))
      ((congrArg (supportedRowFiberEquiv s V W.open_ hW (6 + Int.ofNat q))
        (hN (sourcePullback s iZ W.open_ (Int.ofNat q) z)).symm).trans (hf z))
    have h4 := congrArg (fun y ↦ H_dR_support_cup_right (j := U.ι) (sX := s) rfl hX hU 6 q y
      (H_dR_equiv s hX W (Int.ofNat q)
        ((ambientCoverComparison s W).totMap.mapH (Int.ofNat q) z)))
      ((congrArg (fun y ↦ augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU 6
        (supportedRowFiberEquiv s V W.open_ hW 6 y)) hu6).trans hu.symm)
    exact h1.trans (h2.trans (h3.trans (hp.trans h4)))
  have ha : H_dR_equiv s hX W (Int.ofNat q)
      ((ambientCoverComparison s W).totMap.mapH (Int.ofNat q)
        (((ambientCoverComparison_isQuasiIso s W).equiv (Int.ofNat q)).symm
          ((H_dR_equiv s hX W (Int.ofNat q)).symm α))) = α :=
    (congrArg (H_dR_equiv s hX W (Int.ofNat q))
      (((ambientCoverComparison_isQuasiIso s W).equiv (Int.ofNat q)).apply_symm_apply _)).trans
        ((H_dR_equiv s hX W (Int.ofNat q)).apply_symm_apply α)
  exact (congrArg (fun b ↦
    cast (congrArg (H_dR_support (j := U.ι) (sX := s) rfl hX hU)
      (add_comm (Int.ofNat q) 6))
      (g (H_dR_pullback (f := iZ) rfl hZ hX (Int.ofNat q) b)) =
      H_dR_support_cup_right (j := U.ι) (sX := s) rfl hX hU 6 q (g0 u) b) ha).mp (key _)

omit [X.IsSeparated] [Z.IsSeparated] in
private theorem familyUnitClass_eq {k : ℕ} (T : Fin k → Z.Opens) :
    familyUnitClass (iZ ≫ s) T = QcrGysinBTGlobalOuterUnitDone.familyUnitClass (iZ ≫ s) T :=
  rfl

/-- The global projection formula, with only the arithmetic degree transport
between `q + 6` and `6 + q` on its left side. Both cup comparisons have sign `+1`. -/
theorem globalGysinFromData_cup_right
    (D : CoherentNormalData s V iZ hZ W.open_)
    (hcup : NormalRightWedge D) (hW : OuterConcentrated s V W.open_)
    (q : ℕ) (α : H_dR s hX q) :
    cast (congrArg (H_dR_support (j := U.ι) (sX := s) rfl hX hU)
      (add_comm (Int.ofNat q) 6))
      (globalGysinFromData s U V hVle hV hcov W ρ hρ D hW haff hZcov hX hU q
        (H_dR_pullback (f := iZ) rfl hZ hX q α)) =
      H_dR_support_cup_right (j := U.ι) (sX := s) rfl hX hU 6 q
        (globalGysinFromData s U V hVle hV hcov W ρ hρ D hW haff hZcov hX hU 0
          (globalUnit s iZ hZ W.open_ haff hZcov)) α := by
  have hb := intersectionGysin_bridge s iZ W haff hZcov hX hZ U V hVle hV hcov ρ hρ hU
    (QcrGysinBTGlobalNormalInst.intersectionOfCoherent D) hW
  have h := cup_ofNat_to_cast s iZ U hX hZ hU (H_dR_pullback (f := iZ) rfl hZ hX)
    (H_dR_support_cup_right (j := U.ι) (sX := s) rfl hX hU) q _ _
    (cup_right_core s iZ W hX hZ U V hVle hV hcov ρ hρ hU
      (QcrGysinBTGlobalNormalInst.intersectionOfCoherent D) hW q _ _ _ (hb.1 q) hb.2
      (normalImage D q)
      (fun c ↦ congrArg (fun F : KChainMap _ _ ↦
        (outerSupportedRow s V W.open_).H_equiv (add_comm (Int.ofNat q) 6)
          (shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 (Int.ofNat q)
            (F.mapH (Int.ofNat q) c)))
        (QcrGysinBTGlobalNormalInst.intersectionOuterNormalChainMap_of_coherent D).symm)
      (normalImage D 0 (familyUnitClass (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W.open_ i)))
      ((congrArg (normalImage D 0)
        (familyUnitClass_eq s iZ (fun i ↦ iZ ⁻¹ᵁ W.open_ i))).trans
        ((H_equiv_self (outerSupportedRow s V W.open_) (add_comm (Int.ofNat 0) 6) _).trans
        (congrArg (fun F : KChainMap _ _ ↦
          shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 (Int.ofNat 0)
            (F.mapH (Int.ofNat 0)
              (QcrGysinBTGlobalOuterUnitDone.familyUnitClass (iZ ≫ s)
                (fun i ↦ iZ ⁻¹ᵁ W.open_ i))))
          (QcrGysinBTGlobalNormalInst.intersectionOuterNormalChainMap_of_coherent D).symm)))
      (outerFiberGysin_cup_right W D hcup hW q)) α
  rw [QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData_of_coherent,
    QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData_of_coherent] at h
  exact h

/-- Degree four for plain maps: the arithmetic transport disappears. -/
private theorem cupFour_core
    (D : QcrGysinBTGlobalOuterNormal.IntersectionNormalData s V iZ W.open_)
    (hW : OuterConcentrated s V W.open_)
    (g4 : GysinFun s (iZ ≫ s) U hX hZ hU 4) (g0 : GysinFun s (iZ ≫ s) U hX hZ hU 0)
    (u : H_dR (iZ ≫ s) hZ 0)
    (hg : GysinBridge s iZ W hX hZ U V hVle hV hcov ρ hρ hU D hW 4 g4)
    (hu : GysinUnitBridge s iZ W hX hZ U V hVle hV hcov ρ hρ hU D hW g0 u)
    (N : (familyBicomplex (iZ ≫ s) (fun j ↦ iZ ⁻¹ᵁ W.open_ j)).tot.H (Int.ofNat 4) →
      (outerSupportedRow s V W.open_).H (6 + Int.ofNat 4))
    (hN : ∀ c, N c = (outerSupportedRow s V W.open_).H_equiv (add_comm (Int.ofNat 4) 6)
      (shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 (Int.ofNat 4)
        ((QcrGysinBTGlobalOuterNormal.intersectionOuterNormalChainMap s V iZ D).mapH
          (Int.ofNat 4) c)))
    (u6 : (outerSupportedRow s V W.open_).H 6)
    (hu6 : u6 = shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 (Int.ofNat 0)
      ((QcrGysinBTGlobalOuterNormal.intersectionOuterNormalChainMap s V iZ D).mapH
        (Int.ofNat 0)
        (QcrGysinBTGlobalOuterUnitDone.familyUnitClass (iZ ≫ s)
          (fun i ↦ iZ ⁻¹ᵁ W.open_ i))))
    (hf : ∀ z : ((ambientSections s).outer W.open_).tot.H (Int.ofNat 4),
      supportedRowFiberEquiv s V W.open_ hW (6 + Int.ofNat 4)
          (N (sourcePullback s iZ W.open_ (Int.ofNat 4) z)) =
        (PF_fiber s V W).mapH 6 (Int.ofNat 4)
          (supportedRowFiberEquiv s V W.open_ hW 6 u6) z) :
    CupFour (rfl : iZ ≫ s = iZ ≫ s) U hX hZ hU g4 g0 u :=
  cup_four_of_cast s iZ U hX hZ hU (H_dR_pullback (f := iZ) rfl hZ hX)
    (H_dR_support_cup_right (j := U.ι) (sX := s) rfl hX hU) g4 (g0 u)
    (cup_right_core s iZ W hX hZ U V hVle hV hcov ρ hρ hU D hW 4 g4 g0 u hg hu
      N hN u6 hu6 hf)

/-- The degree-four projection formula for unconditional intersection normal data,
with exact sign `+1` and no degree transport. -/
private theorem intersectionGysin_cupFour
    (D : QcrGysinBTGlobalOuterNormal.IntersectionNormalData s V iZ W.open_)
    (hcup : IntersectionUnitCup s V iZ D) (hW : OuterConcentrated s V W.open_) :
    CupFour (rfl : iZ ≫ s = iZ ≫ s) U hX hZ hU
      (⇑(QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData s U V hVle hV hcov W ρ hρ
        D hW haff hZcov hX hU 4))
      (⇑(QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData s U V hVle hV hcov W ρ hρ
        D hW haff hZcov hX hU 0))
      (globalUnit s iZ hZ W.open_ haff hZcov) :=
  cupFour_core s iZ W hX hZ U V hVle hV hcov ρ hρ hU D hW _ _ _
    ((intersectionGysin_bridge s iZ W haff hZcov hX hZ U V hVle hV hcov ρ hρ hU D hW).1 4)
    (intersectionGysin_bridge s iZ W haff hZcov hX hZ U V hVle hV hcov ρ hρ hU D hW).2
    (intersectionImage s V iZ D 4) (fun _ ↦ rfl)
    (intersectionImage s V iZ D 0
      (QcrGysinBTGlobalOuterUnitDone.familyUnitClass (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W.open_ i)))
    (H_equiv_self (outerSupportedRow s V W.open_) (add_comm (Int.ofNat 0) 6) _)
    (intersectionFiberGysin_cup_right s V iZ W D hcup hW 4)

end Global

-- The chart argument below follows QcrGysinBTIntersectionLaws.
section CurveCup
open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrTraceFormInstance QcrTraceForm
open QcrGysinBT QcrGysinBinding QcrGysinBTGlobalOuterNormal
open QcrGysinBTGlobalOuterUnitDone
open scoped BigOperators
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing

attribute [local irreducible] deRhamMap
attribute [local irreducible] KBicomplex.tot KChainMap.mapH KChainMap.comp KBicomplexHom.totMap
attribute [local irreducible] KComplex.boundariesInCycles
attribute [local implicit_reducible] augFixedColumn
attribute [local irreducible] coefficientCoverEquiv

open QcrGysinBTGlobalOuterConcentrated
private theorem quotientFormsLift {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (I : Ideal A)
    (hI : I = RingHom.ker φ.toRingHom) (hφ : Function.Surjective φ)
    (a : ℕ) (ω : deRhamModule K A a) :
    deRhamMap ((Ideal.quotientEquivAlgOfEq K hI).trans
      (Ideal.quotientKerAlgEquivOfSurjective hφ)).symm.toAlgHom a (deRhamMap φ a ω) =
      deRhamMap (Ideal.Quotient.mkₐ K I) a ω := by
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun f ↦ deRhamMap f a ω)
  ext x
  apply ((Ideal.quotientEquivAlgOfEq K hI).trans
      (Ideal.quotientKerAlgEquivOfSurjective hφ)).injective
  exact ((Ideal.quotientEquivAlgOfEq K hI).trans
      (Ideal.quotientKerAlgEquivOfSurjective hφ)).apply_symm_apply _

private theorem quotientFormsLift_map {K A B M : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (I : Ideal A)
    (hI : I = RingHom.ker φ.toRingHom) (hφ : Function.Surjective φ)
    (a : ℕ) (ω : deRhamModule K A a) (F : deRhamModule K (A ⧸ I) a → M) :
    F (deRhamMap ((Ideal.quotientEquivAlgOfEq K hI).trans
      (Ideal.quotientKerAlgEquivOfSurjective hφ)).symm.toAlgHom a (deRhamMap φ a ω)) =
      F (deRhamMap (Ideal.Quotient.mkₐ K I) a ω) :=
  congrArg F (quotientFormsLift φ I hI hφ a ω)

attribute [local irreducible] positiveCoherentChartMap
private theorem chartLift {W : ambientXL.Opens} (c : CurveDifferentialChart W) (a : ℕ)
    (ω : deRhamSec normalBase W a) :
    curveChartNormalMap c a (deRhamMap (secPullback (f := iC) rfl le_rfl) a ω) =
      positiveCoherentChartMap normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
        CW.toAmbient_iSup c.generators
        ((inf_comm W U_C).trans (curveComplement_eq_basicOpenSup_of_span W c.isAffine c.generators c.ideal_eq)) a
          (deRhamMap (Ideal.Quotient.mkₐ GenericField (Ideal.span (Set.range c.generators))) a ω) := by
  unfold curveChartNormalMap
  exact quotientFormsLift_map _ _ _ _ a ω _

attribute [local semireducible] KChainMap.mapH KComplex.boundariesInCycles
private theorem coherentWedge_eq {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (U : X.Opens) (p q : ℕ) (ω : deRhamSec s U q) :
    coherentRightWedge s V U p q ω =
      QcrGysinBTGlobalCurveGysinClose.coherentRightWedge s V U p q ω := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

private theorem chartUnitRowCup {K : Type} [Field K] [CharZero K] {X : Scheme}
    [X.IsSeparated] (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) {U W : X.Opens} (hW : IsAffineOpen W)
    (hcov : ⨆ i, V i = U) (t : Fin 3 → Sec s W)
    (ht : W ⊓ U = ⨆ i, basicOpenFam s t i) (q : ℕ) (ω : deRhamSec s W q) :
    internalCup q (fun p c ↦ rowCupSlot s V W p q c ω) 6 (6 + q) rfl
      (positiveCoherentUnitCochainOn s V hV hW hcov t ht) =
    coherentRowSlot s V W q (positiveCoherentChartMap s V hV hW hcov t ht q
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) q ω)) := by
  unfold positiveCoherentUnitCochainOn coherentRowSlot
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Nat.add_zero]
  rw [internalCup_rowInsert_degree s V W 3 q 6 (6 + q) (by omega) (by omega) rfl]
  apply congrArg (rowInsert (augFixedBicomplex s V W) (3 + q) (6 + q) (by omega))
  apply (augCoherentEquiv s V (3 + q) W).injective
  rw [map_zsmul, LinearEquiv.apply_symm_apply]
  change (-1 : ℤ) ^ (3 * q) •
    coherentRightWedge s V W 3 q ω
      (positiveCoherentChartMap s V hV hW hcov t ht 0 (deRhamOne (K := K))) = _
  rw [coherentWedge_eq]
  rw [← positiveCoherentChartMap_cup_right s V hV hW hcov t ht q ω]
  simp only [smul_smul, QcrGysinBTGlobalNormalInst.augmentedCupSign, one_smul]

attribute [local semireducible] KBicomplex.tot KChainMap.comp KBicomplexHom.totMap

private theorem curveRowSlot_cup_right (b : ℕ) (α : Fin (b + 1) → Fin curveCover.m)
    (q : ℕ) (ω : deRhamSec normalBase (opensInter curveCover.open_ α) q) :
    internalCup q (fun p c ↦ rowCupSlot normalBase CW.toAmbient
      (opensInter curveCover.open_ α) p q c ω) 6 (6 + q) rfl
      (QcrGysinBTGlobalNormalInst.curveNormalData.rowSlot 0 b α (deRhamOne (K := GenericField))) =
    QcrGysinBTGlobalNormalInst.curveNormalData.rowSlot q b α
      (deRhamMap (secPullback (f := iC) rfl le_rfl) q ω) := by
  classical
  by_cases hc : Nonempty (CurveDifferentialChart (opensInter curveCover.open_ α))
  · let c := hc.some
    rw [QcrGysinBTGlobalNormalInst.curveNormalData_unit b α c]
    change _ = coherentRowSlot normalBase CW.toAmbient (opensInter curveCover.open_ α) q
      (positiveCoherentNormalMap _ q (deRhamMap (secPullback (f := iC) rfl le_rfl) q ω))
    rw [positiveCoherentNormalMap_eq_chart QcrGysinBTGlobalNormalInst.ambientMatrixInvariant c q,
      chartLift]
    exact chartUnitRowCup normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
      CW.toAmbient_iSup c.generators _ q ω
  · change internalCup q _ 6 (6 + q) rfl
      (coherentRowSlot normalBase CW.toAmbient (opensInter curveCover.open_ α) 0
        (positiveCoherentNormalMap _ 0 (deRhamOne (K := GenericField)))) =
      coherentRowSlot normalBase CW.toAmbient (opensInter curveCover.open_ α) q
        (positiveCoherentNormalMap _ q (deRhamMap (secPullback (f := iC) rfl le_rfl) q ω))
    simp only [positiveCoherentNormalMap, dite_eq_right hc, LinearMap.zero_apply, map_zero]
attribute [local implicit_reducible] KBicomplex.tot

private theorem curveOuterConcentrated :
    OuterConcentrated (K := GenericField) normalBase CW.toAmbient curveCover.open_ :=
  curveCover_outerConcentrated

attribute [local irreducible] supportedRowFiberEquiv augmentationFiberToSupportEquiv
attribute [local irreducible] H_dR_pullback H_dR_support_cup_right

/-- The supported curve Gysin map from the frozen, unconditional intersection data. -/
private def curveIntersectionGysin (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i)) (n : ℕ) :
    H_dR (K := GenericField) (iC ≫ normalBase) hCurve n →ₗ[GenericField]
      H_dR_support (K := GenericField) (j := U_C.ι) (sX := normalBase) rfl hAmbient hUC
        (Int.ofNat (n + 6)) :=
  QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData (K := GenericField) (hZ := hCurve)
    normalBase U_C CW.toAmbient CW.toAmbient_le CW.toAmbient_isAffine CW.toAmbient_iSup
    curveCover ρ hρ QcrGysinBTGlobalNormalInst.curveNormalData curveOuterConcentrated
    (fun i ↦ (curveCover.isAffine i).preimage iC)
    (iC.iSup_preimage_eq_top curveCover.covers) hAmbient hUC n

/-- The frozen intersection map satisfies the positive projection formula. -/
private theorem curveIntersectionGysin_cupFour (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i)) :
    CupFour (rfl : iC ≫ normalBase = iC ≫ normalBase) U_C hAmbient hCurve hUC
      (⇑(curveIntersectionGysin ρ hρ 4)) (⇑(curveIntersectionGysin ρ hρ 0))
      (globalUnit normalBase iC hCurve curveCover.open_
        (fun i ↦ (curveCover.isAffine i).preimage iC)
        (iC.iSup_preimage_eq_top curveCover.covers)) :=
  intersectionGysin_cupFour normalBase iC curveCover
    (fun i ↦ (curveCover.isAffine i).preimage iC)
    (iC.iSup_preimage_eq_top curveCover.covers) hAmbient hCurve U_C CW.toAmbient
    CW.toAmbient_le CW.toAmbient_isAffine CW.toAmbient_iSup ρ hρ hUC
    QcrGysinBTGlobalNormalInst.curveNormalData curveRowSlot_cup_right curveOuterConcentrated

end CurveCup

section CurveFinal
open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrTraceFormInstance QcrTraceForm
open QcrGysinBT QcrGysinBinding QcrGysinBTGlobalOuterNormal

attribute [local irreducible] H_dR_pullback H_dR_support_cup_right

/-- The canonical curve unit, transported along the frozen structure equality. -/
def curveGlobalUnit : H_dR curveToK hCurve 0 :=
  deRhamStructureEquiv (K := GenericField) (s := iC ≫ sAmbientXL) (t := curveToK) iC_comp_sAmbientXL hCurve 0
    QcrGysinBTGlobalOuterUnitClose.curveGlobalUnit

/-- The same intersection-data Gysin map, with canonical source structure morphism. -/
def curveGlobalGysin (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i)) (n : ℕ) :
    H_dR curveToK hCurve n →ₗ[GenericField]
      H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC (Int.ofNat (n + 6)) :=
  (curveIntersectionGysin ρ hρ n).comp
    (deRhamStructureEquiv (K := GenericField) (s := iC ≫ sAmbientXL) (t := curveToK) iC_comp_sAmbientXL hCurve n).symm.toLinearMap

/-- Structure transport of the degree-four formula. The maps and the structure
equivalences are variables here, so nothing is unfolded. -/
private theorem curve_structure
    (Gi : ∀ n : ℕ, H_dR (iC ≫ sAmbientXL) hCurve n →ₗ[GenericField]
      H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC (Int.ofNat (n + 6)))
    (u : H_dR (iC ≫ sAmbientXL) hCurve 0)
    (h : CupFour (rfl : iC ≫ sAmbientXL = iC ≫ sAmbientXL) U_C hAmbient hCurve hUC
      (⇑(Gi 4)) (⇑(Gi 0)) u)
    (D : StructureEquivFamily (iC ≫ sAmbientXL) curveToK hCurve)
    (hD : ∀ a : H_dR sAmbientXL hAmbient 4,
      (D 4).symm (H_dR_pullback iC_comp_sAmbientXL hCurve hAmbient 4 a) =
        H_dR_pullback (f := iC) rfl hCurve hAmbient 4 a)
    (Gt : ∀ n : ℕ, H_dR curveToK hCurve n →ₗ[GenericField]
      H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC (Int.ofNat (n + 6)))
    (hG : Gt = fun n ↦ (Gi n).comp (D n).symm.toLinearMap)
    (ut : H_dR curveToK hCurve 0) (hu : ut = D 0 u)
    (a : H_dR sAmbientXL hAmbient 4) :
    Gt 4 (H_dR_pullback iC_comp_sAmbientXL hCurve hAmbient 4 a) =
      H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
        (Gt 0 ut) a := by
  subst hG hu
  change Gi 4 ((D ((4 : ℕ) : ℤ)).symm (H_dR_pullback iC_comp_sAmbientXL hCurve hAmbient 4 a)) =
    H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
      (Gi 0 ((D ((0 : ℕ) : ℤ)).symm (D 0 u))) a
  exact (congrArg (⇑(Gi 4)) (hD a)).trans ((h a).trans
    (congrArg (fun z ↦ H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl
      hAmbient hUC 6 4 (Gi 0 z) a) ((D 0).symm_apply_apply u).symm))

/-- The degree-four right-cup formula for the actual curve map, with exact sign `+1`. -/
theorem curveGlobalGysin_cup_right (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i))
    (a : H_dR sAmbientXL hAmbient 4) :
    curveGlobalGysin ρ hρ 4 (H_dR_pullback iC_comp_sAmbientXL hCurve hAmbient 4 a) =
      H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
        (curveGlobalGysin ρ hρ 0 curveGlobalUnit) a :=
  curve_structure (curveIntersectionGysin ρ hρ) QcrGysinBTGlobalOuterUnitClose.curveGlobalUnit
    (CupFour.transport _ _ rfl normalBase sAmbientXL HEq.rfl iC U_C hAmbient hCurve hUC
      _ _ HEq.rfl _ _ HEq.rfl _ _ HEq.rfl (curveIntersectionGysin_cupFour ρ hρ))
    (deRhamStructureEquiv (K := GenericField) (s := iC ≫ sAmbientXL) (t := curveToK)
      iC_comp_sAmbientXL hCurve)
    (pullback_structure iC_comp_sAmbientXL hAmbient hCurve 4)
    (curveGlobalGysin ρ hρ) rfl curveGlobalUnit rfl a

/-- The unit normalization and the positive projection formula give the full
source identity for every degree-four hypersurface class. -/
theorem hsource_X_of_unit (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i))
    (hunit : curveGlobalGysin ρ hρ 0 curveGlobalUnit = gammaSupported) :
    ∀ alpha : H_dR QcrHypersurfaceBridge.sX QcrHypersurfaceBridge.hX 4,
      QcrGysinBTNormalCup.incidenceSupportedCup alpha =
        curveGlobalGysin ρ hρ 4
          (H_dR_pullback QcrGysinBT.curveToX_comp_sX hCurve QcrHypersurfaceBridge.hX 4 alpha) :=
  QcrGysinBTLocalToGlobalUnit.hsource_X_of_unit_and_cup_right
    (curveGlobalGysin ρ hρ) curveGlobalUnit hunit (curveGlobalGysin_cup_right ρ hρ)

end CurveFinal

end QcrGysinBTGlobalCupFinal
