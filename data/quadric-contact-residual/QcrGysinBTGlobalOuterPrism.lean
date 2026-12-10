import Proposal.QcrGysinBTGlobalOuterGysin

/-!
# Actual-complement prism and the global degree-six map

The ambient diagonal-insertion prism is restricted to the complement family.
This avoids imposing affineness on intersections of ambient charts with the
whole complement. The convention is `f - g = dH + Hd`, with fiber correction
`-H`. The resulting roof identifies the augmentation fiber with canonical
supported cohomology and defines `globalGysinFromData`.

Open-restriction naturality, Mayer–Vietoris compatibility, and the global
right-cup projection formula are not established in this module.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport QcrGysinBTGlobalOuterGysin
open scoped BigOperators

attribute [local irreducible] Sec Sec.commRing Sec.algebra

namespace QcrGysinBTGlobalOuterPrism

variable {K : Type} [CommRing K] {X : Scheme}

/-- Refine the inner family of the ambient diagonal double complex.
The outer family is retained; the new inner family need not cover `X`. -/
def diagonalToTail (s : X ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover X)
    {m : ℕ} (V : Fin m → X.Opens) (ρ : Fin m → Fin W.m)
    (hρ : ∀ i, V i ≤ W.open_ (ρ i)) :
    KBicomplexHom (HodgeComputer.CechDeRham.doubleCechBicomplex s W W)
      ((tailSections s V).total.outer W.open_) where
  map r b :=
    { toFun x α p a h β := deRhamSecRes s
        ((le_of_eq (opensInter_inf_left (W.inter α) V β)).trans
          (le_inf (inf_le_right.trans (refinementInter W.open_ V ρ hρ β)) inf_le_left)) p
        (x p a h (ρ ∘ β) α)
      map_add' _ _ := by funext α p a h β; exact map_add _ _ _
      map_smul' t x := by funext α p a h β; exact map_smul _ t _ }
  commH r b x := by
    funext α p a h β
    change deRhamSecRes s _ p (doubleCechDH s W W r b x p a h (ρ ∘ β) α) =
      (familyBicomplex s (fixedFamily V (W.inter α))).totD r
        (fun p a h β ↦ deRhamSecRes s _ p (x p a h (ρ ∘ β) α)) p a h β
    cases p with
    | zero =>
      cases a with
      | zero => have := h.down; omega
      | succ a =>
        erw [KBicomplex.totD_zero_succ]
        change deRhamSecRes s _ 0
          (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val • deRhamSecRes s _ 0
            (x 0 a ⟨by have := h.down; omega⟩ (ρ ∘ β ∘ i.succAbove) α)) =
          ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val • deRhamSecRes s _ 0
            (deRhamSecRes s _ 0
              (x 0 a ⟨by have := h.down; omega⟩ (ρ ∘ β ∘ i.succAbove) α))
        simp only [map_sum, map_zsmul]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        exact (deRhamSecRes_comp_apply s _ _ _ _).trans
          (deRhamSecRes_comp_apply s _ _ _ _).symm
    | succ p =>
      cases a with
      | zero =>
        erw [KBicomplex.totD_succ_zero]
        exact deRhamMap_diff _ p _
      | succ a =>
        erw [KBicomplex.totD_succ_succ]
        change deRhamSecRes s _ (p + 1)
          (deRhamDiff K _ p (x p (a + 1) ⟨by have := h.down; omega⟩ (ρ ∘ β) α) +
            (-1 : ℤ) ^ (p + 1) • ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val •
              deRhamSecRes s _ (p + 1)
                (x (p + 1) a ⟨by have := h.down; omega⟩ (ρ ∘ β ∘ i.succAbove) α)) =
          deRhamDiff K _ p (deRhamSecRes s _ p
            (x p (a + 1) ⟨by have := h.down; omega⟩ (ρ ∘ β) α)) +
            (-1 : ℤ) ^ (p + 1) • ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val •
              deRhamSecRes s _ (p + 1) (deRhamSecRes s _ (p + 1)
                (x (p + 1) a ⟨by have := h.down; omega⟩ (ρ ∘ β ∘ i.succAbove) α))
        simp only [map_add, map_zsmul, map_sum, deRhamMap_diff]
        apply congrArg₂ (· + ·)
        · rfl
        · apply congrArg (fun z ↦ (-1 : ℤ) ^ (p + 1) • z)
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          exact (deRhamSecRes_comp_apply s _ _ _ _).trans
            (deRhamSecRes_comp_apply s _ _ _ _).symm
  commV r b x := by
    funext α p a h β
    change deRhamSecRes s _ p (doubleCechDV s W W r b x p a h (ρ ∘ β) α) =
      (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val •
        (fixedBicomplexRes s V (opensInter_le_face W.open_ α i)).totMap.f r
          (fun p a h β ↦ deRhamSecRes s _ p (x p a h (ρ ∘ β) (α ∘ i.succAbove))))
        p a h β
    erw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    change deRhamSecRes s _ p (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val •
      deRhamSecRes s _ p (x p a h (ρ ∘ β) (α ∘ i.succAbove))) = _
    simp only [map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact (deRhamSecRes_comp_apply s _ _ _ _).trans
      (deRhamSecRes_comp_apply s _ _ _ _).symm

/-- Postcompose an explicit homotopy, retaining its degree transports. -/
def postcomposeHomotopy {A B C : KComplex K} {f g : KChainMap A B}
    (H : KHomotopy f g) (j : KChainMap B C) : KHomotopy (j.comp f) (j.comp g) where
  h n := (j.f (n - 1)).comp (H.h n)
  eq n x := by
    change j.f n (f.f n x) - j.f n (g.f n x) = _
    rw [← map_sub, H.eq, map_add, ← j.comm_dEq, chainMap_objEq]
    rfl

/-- Precomposition also retains the explicit cochain homotopy. -/
def precomposeHomotopy {A B C : KComplex K} {f g : KChainMap B C}
    (H : KHomotopy f g) (j : KChainMap A B) : KHomotopy (f.comp j) (g.comp j) where
  h n := (H.h n).comp (j.f n)
  eq n x := by
    change f.f n (j.f n x) - g.f n (j.f n x) = _
    rw [H.eq, j.comm_apply]
    rfl

/-- Indexed restriction between arbitrary finite open families. -/
def familyRestriction (s : X ⟶ Spec (CommRingCat.of K)) {k l : ℕ}
    (W : Fin k → X.Opens) (T : Fin l → X.Opens) (ρ : Fin l → Fin k)
    (hρ : ∀ i, T i ≤ W (ρ i)) :
    KBicomplexHom (familyBicomplex s W) (familyBicomplex s T) where
  map := QcrGysinBTGlobalSupportEnlarge.familyCechRestriction s W T ρ hρ
  commH a _ x := funext fun α ↦ deRhamMap_diff _ a (x (ρ ∘ α))
  commV a b x := (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction_diff
    s W T ρ hρ a b x).symm

variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)

/-- Augment a complement-family cochain in outer degree zero. -/
def verticalAugmentationLin {k : ℕ} (W : Fin k → X.Opens) (r : ℕ) :
    (familyBicomplex s V).totObj r →ₗ[K]
      ((tailSections s V).total.outer W).obj r 0 where
  toFun x α := (familyRestriction s V (fixedFamily V (opensInter W α)) id
    (fun _ ↦ inf_le_right)).totMap.f r x
  map_add' x y := funext fun _ ↦ map_add _ x y
  map_smul' t x := funext fun _ ↦ map_smul _ t x

/-- Vertical inclusion into the double complex of the actual ambient families. -/
def verticalAugmentation {k : ℕ} (W : Fin k → X.Opens) :
    KChainMap (familyBicomplex s V).tot (outerTail s V W) :=
  ((tailSections s V).total.outer W).augToTot
    (fun r ↦ (familyBicomplex s V).totObj r)
    (fun r ↦ (familyBicomplex s V).totD r)
    (fun r ↦ (familyBicomplex s V).totD_comp_totD r)
    (verticalAugmentationLin s V W)
    (fun r ↦ by
      apply LinearMap.ext
      intro x
      funext α
      exact (familyRestriction s V (fixedFamily V (opensInter W α)) id
        (fun _ ↦ inf_le_right)).totMap.comm_apply r x)
    (fun r ↦ by
      apply LinearMap.ext
      intro x
      funext α p a h β
      change (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
        (fixedBicomplexRes s V (opensInter_le_face W α i)).totMap.f r
          ((familyRestriction s V (fixedFamily V (opensInter W (α ∘ i.succAbove)))
            id (fun _ ↦ inf_le_right)).totMap.f r x)) p a h β = 0
      simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one,
        pow_one, neg_smul, one_zsmul]
      repeat' erw [Pi.add_apply]
      repeat' erw [Pi.neg_apply]
      change deRhamSecRes s _ p (deRhamSecRes s _ p (x p a h β)) +
        -(deRhamSecRes s _ p (deRhamSecRes s _ p (x p a h β))) = 0
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, add_neg_cancel])

private theorem mixedInter {k a b : ℕ} (W : Fin k → X.Opens)
    (α : Fin (b + 1) → Fin k) (β : Fin (a + 1) → Fin m) :
    opensInter (fixedFamily W (opensInter V β)) α =
      opensInter (fixedFamily V (opensInter W α)) β := by
  change opensInter (fun i ↦ opensInter V β ⊓ W i) α =
    opensInter (fun i ↦ opensInter W α ⊓ V i) β
  rw [opensInter_inf_left, opensInter_inf_left, inf_comm]

private theorem resEq_injective {U T : X.Opens} (e : U = T) (p : ℕ) :
    Function.Injective (deRhamSecRes s (le_of_eq e) p) := by
  intro x y h
  have he := congrArg (deRhamSecRes s (le_of_eq e.symm) p) h
  simpa only [deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply] using he

/-- One inner coefficient, viewed as an outer Čech cochain on its affine open. -/
def outerComponent {k : ℕ} (W : Fin k → X.Opens) (r b p a : ℕ)
    (h : PLift (p + a = r)) (β : Fin (a + 1) → Fin m) :
    ((tailSections s V).total.outer W).obj r b →ₗ[K]
      cechObj s (fixedFamily W (opensInter V β)) p b where
  toFun y α := deRhamSecRes s (le_of_eq (mixedInter V W α β)) p (y α p a h β)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' t _x := funext fun _ ↦ map_smul _ t _

private theorem outerComponent_delta {k : ℕ} (W : Fin k → X.Opens)
    (r b p a : ℕ) (h : PLift (p + a = r)) (β : Fin (a + 1) → Fin m)
    (y : ((tailSections s V).total.outer W).obj r b) :
    outerComponent s V W r (b + 1) p a h β
        (((tailSections s V).total.outer W).dV r b y) =
      cechDiff s (fixedFamily W (opensInter V β)) p b
        (outerComponent s V W r b p a h β y) := by
  funext α
  change deRhamSecRes s _ p ((∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val •
    (fixedBicomplexRes s V (opensInter_le_face W α i)).totMap.f r
      (y (α ∘ i.succAbove))) p a h β) = _
  erw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  change deRhamSecRes s _ p (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val •
      deRhamSecRes s _ p (y (α ∘ i.succAbove) p a h β)) =
    ∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val • deRhamSecRes s _ p
      (deRhamSecRes s _ p (y (α ∘ i.succAbove) p a h β))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  congr 1
  exact (deRhamSecRes_comp_apply s _ _ _ _).trans
    (deRhamSecRes_comp_apply s _ _ _ _).symm

private theorem outerComponent_aug {k : ℕ} (W : Fin k → X.Opens)
    (r p a : ℕ) (h : PLift (p + a = r)) (β : Fin (a + 1) → Fin m)
    (x : (familyBicomplex s V).totObj r) :
    outerComponent s V W r 0 p a h β (verticalAugmentationLin s V W r x) =
      cechAug s (fixedFamily W (opensInter V β)) (opensInter V β)
        (fun _ ↦ inf_le_left) p (x p a h β) := by
  funext α
  change deRhamSecRes s _ p (deRhamSecRes s _ p (x p a h β)) =
    deRhamSecRes s _ p (x p a h β)
  exact deRhamSecRes_comp_apply s _ _ _ _

private theorem outerComponent_detects {k : ℕ} (W : Fin k → X.Opens) (r b : ℕ)
    (x y : ((tailSections s V).total.outer W).obj r b)
    (h : ∀ p a e β, outerComponent s V W r b p a e β x =
      outerComponent s V W r b p a e β y) : x = y := by
  funext α p a e β
  apply resEq_injective s (mixedInter V W α β) p
  exact congrFun (h p a e β) α

/-- The vertical augmentation is a quasi-isomorphism for affine complement
pieces and an affine ambient cover. The complement is allowed to be proper. -/
theorem verticalAugmentation_isQuasiIso [X.IsSeparated]
    (hV : ∀ i, IsAffineOpen (V i)) (W : FinAffineCover X) :
    (verticalAugmentation s V W.open_).IsQuasiIso := by
  have hex : ∀ p a (β : Fin (a + 1) → Fin m),
      CechAugExact s (fixedFamily W.open_ (opensInter V β))
        (opensInter V β) (fun _ ↦ inf_le_left) p := fun p _ β ↦
    fixedAugExact_of_affine s W.open_ p (IsAffineOpen.iInf fun i ↦ hV (β i))
      W.isAffine W.covers le_top
  refine ((tailSections s V).total.outer W.open_).augToTot_isQuasiIso
    (fun r ↦ (familyBicomplex s V).totObj r)
    (fun r ↦ (familyBicomplex s V).totD r)
    (fun r ↦ (familyBicomplex s V).totD_comp_totD r)
    (verticalAugmentationLin s V W.open_) _ _ ?_ ?_ ?_
  · intro r x y hxy
    funext p a e β
    apply (hex p a β).inj
    have he := congrArg (outerComponent s V W.open_ r 0 p a e β) hxy
    rw [outerComponent_aug, outerComponent_aug] at he
    exact he
  · intro r y hy
    have hpt : ∀ p a (e : PLift (p + a = r)) (β : Fin (a + 1) → Fin m),
        ∃ x : deRhamSec s (opensInter V β) p,
          cechAug s (fixedFamily W.open_ (opensInter V β)) (opensInter V β)
            (fun _ ↦ inf_le_left) p x =
              outerComponent s V W.open_ r 0 p a e β y := by
      intro p a e β
      apply (hex p a β).exact0
      rw [← outerComponent_delta, hy, map_zero]
    choose c hc using hpt
    refine ⟨c, ?_⟩
    apply outerComponent_detects s V W.open_ r 0
    intro p a e β
    exact (outerComponent_aug s V W.open_ r p a e β c).trans (hc p a e β)
  · intro r b y hy
    have hpt : ∀ p a (e : PLift (p + a = r)) (β : Fin (a + 1) → Fin m),
        ∃ z : cechObj s (fixedFamily W.open_ (opensInter V β)) p b,
          cechDiff s (fixedFamily W.open_ (opensInter V β)) p b z =
            outerComponent s V W.open_ r (b + 1) p a e β y := by
      intro p a e β
      apply (hex p a β).exactSucc b
      rw [← outerComponent_delta, hy, map_zero]
    choose z hz using hpt
    let lift : ((tailSections s V).total.outer W.open_).obj r b :=
      fun α p a e β ↦ deRhamSecRes s (le_of_eq (mixedInter V W.open_ α β).symm) p
        (z p a e β α)
    have hl : ∀ p a e β, outerComponent s V W.open_ r b p a e β lift = z p a e β := by
      intro p a e β
      funext α
      change deRhamSecRes s _ p (deRhamSecRes s _ p (z p a e β α)) = z p a e β α
      rw [deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply]
    refine ⟨lift, ?_⟩
    apply outerComponent_detects s V W.open_ r (b + 1)
    intro p a e β
    rw [outerComponent_delta, hl]
    exact hz p a e β

variable (W : FinAffineCover X) (ρ : Fin m → Fin W.m)
variable (hρ : ∀ i, V i ≤ W.open_ (ρ i))

/-- Restriction from the ambient cover to the chosen complement family. -/
def ambientToComplement :
    KChainMap ((ambientSections s).outer W.open_).tot (familyBicomplex s V).tot :=
  (familyRestriction s W.open_ V ρ hρ).totMap.comp (ambientCoverComparison s W).totMap

/-- The vertical endpoint is the complement restriction followed by augmentation. -/
theorem diagonalToTail_vertical :
    (diagonalToTail s W V ρ hρ).totMap.comp
        ((doubleCechIncl s W W).comp (ambientCoverComparison s W).totMap) =
      (verticalAugmentation s V W.open_).comp (ambientToComplement s V W ρ hρ) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change ((ambientSections s).outer W.open_).totObj n at x
    funext r b e α p a h β
    cases b with
    | zero =>
      have hr : r = n := by have := e.down; omega
      subst r
      change deRhamSecRes s _ p (deRhamSecRes s _ p (x p a h (ρ ∘ β))) =
        deRhamSecRes s _ p (deRhamSecRes s _ p (x p a h (ρ ∘ β)))
      exact (deRhamSecRes_comp_apply s _ _ _ _).trans
        (deRhamSecRes_comp_apply s _ _ _ _).symm
    | succ b =>
      change deRhamSecRes s _ p 0 = 0
      exact map_zero _

/-- The horizontal endpoint is precisely the frozen outer augmentation. -/
theorem diagonalToTail_horizontal :
    (diagonalToTail s W V ρ hρ).totMap.comp
        (((doubleCechSwap s W W).comp (doubleCechIncl s W W)).comp
          (ambientCoverComparison s W).totMap) = outerAugmentation s V W.open_ := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change ((ambientSections s).outer W.open_).totObj n at x
    funext r b e α p a h β
    cases a with
    | zero =>
      have hr : r = p := by have := h.down; omega
      subst r
      have hn : p + b = n := e.down
      subst n
      change deRhamSecRes s _ p ((-1 : ℤ) ^ (b * 0) •
        deRhamSecRes s _ p (deRhamSecRes s _ p (x p b e α))) =
          deRhamSecRes s _ p (x p b e α)
      rw [mul_zero, pow_zero, one_zsmul]
      exact (deRhamSecRes_comp_apply s _ _ _ _).trans
        (deRhamSecRes_comp_apply s _ _ _ _)
    | succ a =>
      change deRhamSecRes s _ p ((-1 : ℤ) ^ (b * (a + 1)) •
        deRhamSecRes s _ p 0) = 0
      rw [map_zero, smul_zero, map_zero]

attribute [local irreducible] diagonalToTail verticalAugmentation ambientToComplement

/-- An explicit mixed double-Čech prism from the actual complement family.
It is the ambient diagonal-insertion homotopy restricted in the inner index. -/
def doubleCechPrismHomotopy :
    KHomotopy ((verticalAugmentation s V W.open_).comp
      (ambientToComplement s V W ρ hρ)) (outerAugmentation s V W.open_) where
  h n := ((diagonalToTail s W V ρ hρ).totMap.f (n - 1)).comp
    (((refinementHomotopy s W W id (fun _ ↦ le_refl _)).h n).comp
      ((ambientCoverComparison s W).totMap.f n))
  eq n x := by
    let H := precomposeHomotopy
      (postcomposeHomotopy (refinementHomotopy s W W id (fun _ ↦ le_refl _))
        (diagonalToTail s W V ρ hρ).totMap) (ambientCoverComparison s W).totMap
    have hl : (diagonalToTail s W V ρ hρ).totMap.comp
        (((doubleCechIncl s W W).comp
          (refinementMap s W W id (fun _ ↦ le_refl _))).comp
            (ambientCoverComparison s W).totMap) =
        (verticalAugmentation s V W.open_).comp (ambientToComplement s V W ρ hρ) := by
      erw [refinementMap_id, KChainMap.comp_id, diagonalToTail_vertical]
    have he := congrArg₂
      (fun f g : KChainMap ((ambientSections s).outer W.open_).tot (outerTail s V W.open_) ↦
        f.f n x - g.f n x) hl (diagonalToTail_horizontal s V W ρ hρ)
    exact he.symm.trans (H.eq n x)

end QcrGysinBTGlobalOuterPrism

namespace QcrGysinBTGlobalOuterPrism

variable {K : Type} [CommRing K]

attribute [local semireducible] Sec Sec.commRing Sec.algebra

private def openImmersionSecEquiv {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    (U W : X.Opens) (hWU : W ≤ U) :
    Sec sX W ≃ₐ[K] Sec (U.ι ≫ sX) (U.ι ⁻¹ᵁ W) :=
  let hImg : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr hWU]
  have hcomp : ∀ a : Sec sX W,
      (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a = (X.presheaf.map (eqToHom hImg).op).hom a := by
    intro a
    rw [Scheme.Opens.ι_appLE]
    rfl
  have hinvL : X.presheaf.map (eqToHom hImg).op ≫ X.presheaf.map (eqToHom hImg.symm).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
  have hinvR : X.presheaf.map (eqToHom hImg.symm).op ≫ X.presheaf.map (eqToHom hImg).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
  AlgEquiv.ofAlgHom
    (secPullback (f := U.ι) rfl (le_refl (U.ι ⁻¹ᵁ W)))
    { toRingHom := (X.presheaf.map (eqToHom hImg.symm).op).hom
      commutes' := fun k => by
        have hc := (secPullback (f := U.ι) (sY := sX) rfl (le_refl (U.ι ⁻¹ᵁ W))).commutes k
        have h1 := congrArg (X.presheaf.map (eqToHom hImg.symm).op).hom hc
        have h2 : (X.presheaf.map (eqToHom hImg.symm).op).hom
            ((U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom (algebraMap K (Sec sX W) k)) =
            algebraMap K (Sec sX W) k := by
          rw [hcomp]
          change (X.presheaf.map (eqToHom hImg).op ≫
            X.presheaf.map (eqToHom hImg.symm).op).hom _ = _
          rw [hinvL]; rfl
        exact h1.symm.trans h2 }
    (by
      ext a
      let a' : Sec sX W := (X.presheaf.map (eqToHom hImg.symm).op).hom a
      change (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a' = a
      rw [hcomp a']
      change (X.presheaf.map (eqToHom hImg.symm).op ≫
        X.presheaf.map (eqToHom hImg).op).hom a = a
      rw [hinvR]; rfl)
    (by
      ext a
      change (X.presheaf.map (eqToHom hImg.symm).op).hom
          ((U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a) = a
      rw [hcomp]
      change (X.presheaf.map (eqToHom hImg).op ≫
        X.presheaf.map (eqToHom hImg.symm).op).hom a = a
      rw [hinvL]; rfl)

/-- Consequently, `deRhamMap` of `secPullback` along `U.ι` from `W ≤ U` to `U.ι ⁻¹ᵁ W` is
bijective! -/
private lemma deRhamMap_openImmersion_bijective {X : Scheme}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U W : X.Opens) (hWU : W ≤ U) (p : ℕ) :
    Function.Bijective
      (deRhamMap (secPullback (f := U.ι) (sY := sX) rfl (le_refl (U.ι ⁻¹ᵁ W))) p) := by
  let e := openImmersionSecEquiv sX U W hWU
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hEq
    have h := congrArg (deRhamMap e.symm.toAlgHom p) hEq
    change ((deRhamMap e.symm.toAlgHom p).comp (deRhamMap e.toAlgHom p)) x₁ =
      ((deRhamMap e.symm.toAlgHom p).comp (deRhamMap e.toAlgHom p)) x₂ at h
    rw [← deRhamMap_comp, AlgEquiv.symm_comp, deRhamMap_id] at h
    exact h
  · intro y
    refine ⟨deRhamMap e.symm.toAlgHom p y, ?_⟩
    change ((deRhamMap e.toAlgHom p).comp (deRhamMap e.symm.toAlgHom p)) y = y
    rw [← deRhamMap_comp, AlgEquiv.comp_symm, deRhamMap_id]; rfl

attribute [local irreducible] Sec Sec.commRing Sec.algebra

private theorem openPullback_bijective {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) (U W : X.Opens) (hWU : W ≤ U)
    {T : U.toScheme.Opens} (e : T = U.ι ⁻¹ᵁ W) (h : T ≤ U.ι ⁻¹ᵁ W) (p : ℕ) :
    Function.Bijective (deRhamMap (secPullback (f := U.ι) (sY := s) rfl h) p) := by
  subst T
  exact deRhamMap_openImmersion_bijective s U W hWU p

variable {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
variable {m : ℕ} (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U)
variable (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)

/-- The chosen ambient family, realized as a cover of the actual open complement. -/
abbrev complementCover : FinAffineCover U.toScheme :=
  FinAffineCover.ofOpensFamily V hVle hV hcov

/-- Move complement-family forms to forms on the actual open subscheme. -/
def familyComplementPullback :
    KBicomplexHom (familyBicomplex s V)
      (cechDeRhamBicomplex (U.ι ≫ s) (complementCover U V hVle hV hcov)) where
  map p q := LinearMap.pi fun (β : Fin (q + 1) → Fin m) ↦
    (deRhamMap (secPullback (f := U.ι) (sY := s) rfl
      (preimageInter U.ι V β).le) p).comp (LinearMap.proj β)
  commH p _ x := funext fun β ↦ deRhamMap_diff _ p (x β)
  commV p q x := (QcrGysinBTGlobalEnlargeDet.familyCechPullback_diff
    (g := U.ι) rfl V (complementCover U V hVle hV hcov).open_ id
      (fun _ ↦ le_refl _) p q x).symm

include hVle in
private theorem complementCoefficient_bijective (p q : ℕ)
    (β : Fin (q + 1) → Fin m) :
    Function.Bijective (deRhamMap (secPullback (f := U.ι) (sY := s) rfl
      (preimageInter U.ι V β).le) p) :=
  openPullback_bijective s U (opensInter V β)
    ((opensInter_le V β 0).trans (hVle (β 0))) (preimageInter U.ι V β) _ p

/-- Pullback along an open immersion is an isomorphism on these cochains. -/
theorem familyComplementPullback_isQuasiIso :
    (familyComplementPullback s U V hVle hV hcov).totMap.IsQuasiIso := by
  apply isQuasiIso_of_degreewise_bijective
  intro z
  cases z with
  | negSucc _ =>
    exact ⟨fun x y _ ↦ Subsingleton.elim (α := PUnit) x y,
      fun y ↦ ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩
  | ofNat n =>
    constructor
    · intro x y he
      change (familyBicomplex s V).totObj n at x y
      funext p q e β
      apply (complementCoefficient_bijective s U V hVle p q β).1
      exact congrFun (congrFun (congrFun (congrFun he p) q) e) β
    · intro y
      change (cechDeRhamBicomplex (U.ι ≫ s) (complementCover U V hVle hV hcov)).totObj n at y
      have hp : ∀ p q (e : PLift (p + q = n)) β,
          ∃ x : deRhamSec s (opensInter V β) p,
            deRhamMap (secPullback (f := U.ι) (sY := s) rfl
              (preimageInter U.ι V β).le) p x = y p q e β :=
        fun p q e β ↦ (complementCoefficient_bijective s U V hVle p q β).2 (y p q e β)
      choose x hx using hp
      exact ⟨x, funext fun p ↦ funext fun q ↦ funext fun e ↦ funext fun β ↦ hx p q e β⟩

variable (W : FinAffineCover X) (ρ : Fin m → Fin W.m)
variable (hρ : ∀ i, V i ≤ W.open_ (ρ i))

section ComplementSquare

attribute [local semireducible] Sec Sec.commRing Sec.algebra

private theorem complement_pullback_square :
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

end ComplementSquare

/-- The family mapping fiber maps to the support complex of the actual open. -/
def complementFiberComparison :
    KChainMap (KComplex.fib (ambientToComplement s V W ρ hρ))
      (supportComplex (j := U.ι) (sX := s) rfl W (complementCover U V hVle hV hcov)
        ρ (fun i ↦ U.ι.preimage_mono (hρ i))) :=
  KComplex.fibMap (ambientCoverComparison s W).totMap
    (familyComplementPullback s U V hVle hV hcov).totMap
    (complement_pullback_square s U V hVle hV hcov W ρ hρ)

theorem complementFiberComparison_isQuasiIso :
    (complementFiberComparison s U V hVle hV hcov W ρ hρ).IsQuasiIso :=
  KComplex.fibMap_isQuasiIso _ _ _ (ambientCoverComparison_isQuasiIso s W)
    (familyComplementPullback_isQuasiIso s U V hVle hV hcov)

variable [X.IsSeparated]

/-- The prism-corrected arrow into the outer augmentation fiber. -/
def augmentationPrismComparison :
    KChainMap (KComplex.fib (ambientToComplement s V W ρ hρ))
      (KComplex.fib (outerAugmentation s V W.open_)) :=
  fiberComparisonOfHomotopy _ _ _ (doubleCechPrismHomotopy s V W ρ hρ)

include hV in
theorem augmentationPrismComparison_isQuasiIso :
    (augmentationPrismComparison s V W ρ hρ).IsQuasiIso :=
  fiberComparisonOfHomotopy_isQuasiIso _ _ _
    (doubleCechPrismHomotopy s V W ρ hρ) (verticalAugmentation_isQuasiIso s V hV W)

omit [X.IsSeparated] in
/-- The off-diagonal correction has the negative prism sign. -/
theorem augmentationPrismComparison_apply (n : ℤ)
    (x : ((ambientSections s).outer W.open_).tot.obj n ×
      (familyBicomplex s V).tot.obj (n - 1)) :
    (augmentationPrismComparison s V W ρ hρ).f n x =
      (x.1, (verticalAugmentation s V W.open_).f (n - 1) x.2 -
        (doubleCechPrismHomotopy s V W ρ hρ).h n x.1) := rfl

/-- Identify the frozen augmentation fiber with canonical supported cohomology
for the actual open complement `U`. The inverse prism roof retains `-H`. -/
def augmentationFiberToSupportEquiv
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)) (n : ℤ) :
    (KComplex.fib (outerAugmentation s V W.open_)).H n ≃ₗ[K]
      H_dR_support (j := U.ι) (sX := s) rfl hX hU n :=
  ((augmentationPrismComparison_isQuasiIso s V hV W ρ hρ).equiv n).symm.trans
    (((complementFiberComparison_isQuasiIso s U V hVle hV hcov W ρ hρ).equiv n).trans
      (H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU W
        (complementCover U V hVle hV hcov) ρ (fun i ↦ U.ι.preimage_mono (hρ i)) n))

/-- The degree-six normal map, now landing in actual supported de Rham cohomology. -/
def globalGysinFromData {Z : Scheme} [Z.IsSeparated] {iZ : Z ⟶ X}
    {hZ : Nonempty (FinAffineCover Z)}
    (D : CoherentNormalData s V iZ hZ W.open_)
    (hW : OuterConcentrated s V W.open_)
    (haff : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W.open_ i))
    (hZcov : ⨆ i, iZ ⁻¹ᵁ W.open_ i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)) (n : ℕ) :
    H_dR (iZ ≫ s) hZ n →ₗ[K] H_dR_support (j := U.ι) (sX := s) rfl hX hU (n + 6) :=
  (augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU (n + 6)).toLinearMap.comp
    (gysinFromDeRhamToAugmentationFiber D hW haff hZcov n)

end QcrGysinBTGlobalOuterPrism
