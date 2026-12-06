import HodgeComputer.Constructions.CechDeRham.Operations
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.LocalProperties.Submodule
import Proposal.GeometricDoublePoleCech

/-! The (2,2) × (2,1) component of the Alexander–Whitney product on a fourfold. -/
noncomputable section
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
namespace CycleQ2FilteredCup
universe u
variable {K : Type u} [CommRing K] {X : Scheme.{u}}
  (s : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)

private theorem inter_reindex {a b : ℕ} (h : a = b) (α : Fin (b+1) → Fin U.m) :
    U.inter α = U.inter (α ∘ finCongr (congrArg (·+1) h)) := by
  subst b
  rfl

private def castForm {A : Type u} [CommRing A] [Algebra K A] {i j : ℕ} (h : i = j) :
    deRhamModule K A i →ₗ[K] deRhamModule K A j := h ▸ LinearMap.id

private def piece {a b c d p q : ℕ} (hp : a+c=p) (hq : b+d=q)
    (x : cechObj s U.open_ a b) (y : cechObj s U.open_ c d)
    (α : Fin (q+1) → Fin U.m) : deRhamSec s (U.inter α) p :=
  let γ : Fin (b+d+1) → Fin U.m := α ∘ finCongr (congrArg (·+1) hq)
  (-1 : ℤ)^(b*c) • (castForm (K := K) hp
    (deRhamSecRes s (le_of_eq (inter_reindex U hq α)) (a+c)
      (deRhamWedge K (Sec s (U.inter γ)) a c
        (deRhamSecRes s (opensInter_le_awFront U.open_ (q₁ := b) (q₂ := d) γ) a (x (γ ∘ awFront b d)))
        (deRhamSecRes s (opensInter_le_awBack U.open_ (q₁ := b) (q₂ := d) γ) c (y (γ ∘ awBack b d))))))

private theorem piece_self {a b c d : ℕ} (x : cechObj s U.open_ a b)
    (y : cechObj s U.open_ c d) (α : Fin (b+d+1) → Fin U.m) :
    piece s U rfl rfl x y α = cechCupTerm s U a b c d x y α := by
  exact congrArg (fun w => (-1 : ℤ)^(b*c) • w)
    (LinearMap.congr_fun (deRhamSecRes_id s (U.inter α) (a+c)) _)

private theorem piece_zero_left {a b c d p q : ℕ} (hp : a+c=p) (hq : b+d=q)
    (y : cechObj s U.open_ c d) (α : Fin (q+1) → Fin U.m) :
    piece s U hp hq (0 : cechObj s U.open_ a b) y α = 0 := by
  subst p q
  rw [piece_self]
  change (-1 : ℤ)^(b*c) • deRhamWedge K (Sec s (U.inter α)) a c
    (deRhamSecRes s _ a 0) _ = 0
  simp

private theorem piece_zero_right {a b c d p q : ℕ} (hp : a+c=p) (hq : b+d=q)
    (x : cechObj s U.open_ a b) (α : Fin (q+1) → Fin U.m) :
    piece s U hp hq x (0 : cechObj s U.open_ c d) α = 0 := by
  subst p q
  rw [piece_self]
  change (-1 : ℤ)^(b*c) • deRhamWedge K (Sec s (U.inter α)) a c
    _ (deRhamSecRes s _ c 0) = 0
  simp

private theorem components {m n p q : ℕ}
    (x : (cechDeRhamBicomplex s U).totObj m)
    (y : (cechDeRhamBicomplex s U).totObj n) (h : PLift (p+q=m+n))
    (α : Fin (q+1) → Fin U.m) :
    cechCup s U m n x y p q h α =
      ∑ i : Fin (p+1), if hi : i.val ≤ m ∧ m-i.val ≤ q then
        piece s U (a := i.val) (b := m-i.val) (c := p-i.val) (d := q-(m-i.val))
          (by omega) (by omega) (x i.val (m-i.val) ⟨by omega⟩)
          (y (p-i.val) (q-(m-i.val)) ⟨by have := h.down; omega⟩) α else 0 := rfl

/-- A total Čech cochain has Hodge filtration at least two precisely when
its components of form degree zero and one vanish. -/
def FiltrationTwo {n : ℕ} (z : (cechDeRhamBicomplex s U).totObj n) : Prop :=
  ∀ p q h, p < 2 → z p q h = 0

/-- The only surviving summand of the total cup in bidegree (4,3) is
the edge form paired with the codimension-two Čech component. -/
theorem cup_four_three
    (z : (cechDeRhamBicomplex s U).totObj 4)
    (y : (cechDeRhamBicomplex s U).totObj 3)
    (hz : FiltrationTwo s U z) (hy : FiltrationTwo s U y) :
    cechCup s U 4 3 z y 4 3 ⟨rfl⟩ =
      cechCupTerm s U 2 2 2 1 (z 2 2 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) := by
  funext α
  rw [components, Finset.sum_eq_single (2 : Fin (4+1))]
  · rw [dite_eq_left (by decide)]
    exact piece_self s U (a := 2) (b := 2) (c := 2) (d := 1) _ _ _
  · intro i _ hne
    split_ifs with hi
    · have he : i.val ≠ 2 := fun e => hne (Fin.ext e)
      by_cases h : i.val < 2
      · rw [hz _ _ _ h]
        exact piece_zero_left s U (a := i.val) (b := 4-i.val) _ _ _ _
      · rw [hy _ _ _ (by omega)]
        exact piece_zero_right s U (c := 4-i.val) (d := 3-(4-i.val)) _ _ _ _
    · rfl
  · simp

/-- At a quadruple intersection the sign is +1 for this ordering. -/
theorem cup_four_three_at
    (z : (cechDeRhamBicomplex s U).totObj 4)
    (y : (cechDeRhamBicomplex s U).totObj 3)
    (hz : FiltrationTwo s U z) (hy : FiltrationTwo s U y)
    (α : Fin 4 → Fin U.m) :
    cechCup s U 4 3 z y 4 3 ⟨rfl⟩ α =
      deRhamWedge K (Sec s (U.inter α)) 2 2
        (deRhamSecRes s (opensInter_le_awFront U.open_ (q₁ := 2) (q₂ := 1) α) 2
          (z 2 2 ⟨rfl⟩ (α ∘ awFront 2 1)))
        (deRhamSecRes s (opensInter_le_awBack U.open_ (q₁ := 2) (q₂ := 1) α) 2
          (y 2 1 ⟨rfl⟩ (α ∘ awBack 2 1))) := by
  rw [cup_four_three s U z y hz hy]
  simp [cechCupTerm]

theorem cup_eq_single
    (z : (cechDeRhamBicomplex s U).totObj 4)
    (y : (cechDeRhamBicomplex s U).totObj 3)
    (hz : FiltrationTwo s U z) (hy : FiltrationTwo s U y)
    (hdim : ∀ p q, 4 < p → Subsingleton (cechObj s U.open_ p q)) :
    cechCup s U 4 3 z y = (cechDeRhamBicomplex s U).totSingle (rfl : 4+3=7)
      (cechCupTerm s U 2 2 2 1 (z 2 2 ⟨rfl⟩) (y 2 1 ⟨rfl⟩)) := by
  funext p q hpq
  have degtot := hpq.down
  by_cases he : p = 4
  · subst p
    have heq : q = 3 := by omega
    subst q
    change cechCup s U 4 3 z y 4 3 ⟨rfl⟩ = _
    exact cup_four_three s U z y hz hy
  · refine Eq.trans ?_ ((cechDeRhamBicomplex s U).totSingle_ne_p
      (rfl : 4+3=7) _ hpq he).symm
    by_cases hbig : 4 < p
    · exact (hdim p q hbig).elim _ _
    · funext α
      rw [components]
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi
      · by_cases h : i.val < 2
        · rw [hz _ _ _ h]
          exact piece_zero_left s U (a := i.val) (b := 4-i.val) _ _ _ _
        · rw [hy _ _ _ (by omega)]
          exact piece_zero_right s U (c := p-i.val) (d := q-(4-i.val)) _ _ _ _
      · rfl

section SmoothDimension

variable {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]

private theorem standardVanishing {n p : ℕ} (hp : n < p)
    [Algebra.IsStandardSmoothOfRelativeDimension n K A] :
    Subsingleton (deRhamModule K A p) := by
  classical
  rcases subsingleton_or_nontrivial A with h | h
  · exact Module.subsingleton A _
  let := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := K) (S := A) n
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := K) (S := A) n
  have hf : Module.finrank A (KaehlerDifferential K A) = n := by simp [Module.finrank, hr]
  let b := Module.finBasisOfFinrankEq A (KaehlerDifferential K A) hf
  exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt b b.span_eq p (by simpa using hp)

private theorem locallyVanishing {n p : ℕ} (hp : n < p)
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap K A)) :
    Subsingleton (deRhamModule K A p) := by
  obtain ⟨S, hs, hloc⟩ := h
  let B (r : S) := Localization.Away r.val
  let f (r : S) := deRhamMapA K A (B r) p
  have (r : S) : IsLocalizedModule.Away r.val (f r) :=
    isLocalizedModule_deRhamModule K A (B r) (.powers r.val) p
  refine (subsingleton_iff_forall_eq 0).mpr fun w =>
    Module.eq_zero_of_isLocalized_span S hs (fun r => deRhamModule K (B r) p) f w ?_
  intro r
  have hh := hloc r.val r.property
  rw [← IsScalarTower.algebraMap_eq K A (B r)] at hh
  have := (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mp hh
  exact (standardVanishing (K := K) (A := B r) hp).elim _ _

variable {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of K))

/-- Forms above the smooth relative dimension vanish on each affine open. -/
theorem affine_forms_vanish {n p : ℕ} [SmoothOfRelativeDimension n s] (hp : n < p)
    {W : X.Opens} (hW : IsAffineOpen W) :
    Subsingleton (deRhamSec s W p) := by
  apply locallyVanishing hp
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)
    (φ := CommRingCat.ofHom (secStrHom s W))).mp
  have hcomp : SmoothOfRelativeDimension n (hW.fromSpec ≫ s) := by
    simpa using smoothOfRelativeDimension_comp 0 n hW.fromSpec s
  have he : Spec.map (CommRingCat.ofHom (secStrHom s W)) = hW.fromSpec ≫ s := by
    change Spec.map ((Scheme.ΓSpecIso _).inv ≫ s.appLE ⊤ W _) = _
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec s (isAffineOpen_top _) hW _
  exact he.symm ▸ hcomp

/-- On a separated smooth scheme the same bound holds on all intersections in
any finite affine Čech cover. -/
theorem cech_forms_vanish [X.IsSeparated] (U : FinAffineCover X)
    {n p : ℕ} [SmoothOfRelativeDimension n s] (hp : n < p) (q : ℕ) :
    Subsingleton (cechObj s U.open_ p q) :=
  ⟨fun x y => funext fun α => (affine_forms_vanish s hp (U.inter_isAffine α)).elim (x α) (y α)⟩

end SmoothDimension

section DoublePole

variable {L : Type u} [Field L] {T : Scheme.{u}}
  (t : T ⟶ Spec (CommRingCat.of L)) (V : FinAffineCover T)

private theorem doublePole_filtered
    (r : cechObj t V.open_ 3 0) (q : cechObj t V.open_ 2 1) :
    FiltrationTwo t V (CycleQ2DoublePoleCech.cochain t V r q) := by
  intro p k h hp
  change (cechDeRhamBicomplex t V).totSingle _ r p k h +
    (cechDeRhamBicomplex t V).totSingle _ q p k h = 0
  exact (congrArg₂ (· + ·)
    ((cechDeRhamBicomplex t V).totSingle_ne_p (rfl : 3+0=3) r h (by omega))
    ((cechDeRhamBicomplex t V).totSingle_ne_p (rfl : 2+1=3) q h (by omega))).trans
    (zero_add _)

/-- On a fourfold, cupping the actual vertex/edge double-pole cochain with
a filtered degree-four cochain keeps just the unsigned (2,2) × (2,1) cup. -/
theorem doublePole_cup [T.IsSeparated] [SmoothOfRelativeDimension 4 t]
    (z : (cechDeRhamBicomplex t V).totObj 4)
    (r : cechObj t V.open_ 3 0) (q : cechObj t V.open_ 2 1)
    (hz : FiltrationTwo t V z) :
    cechCup t V 4 3 z (CycleQ2DoublePoleCech.cochain t V r q) =
      (cechDeRhamBicomplex t V).totSingle (rfl : 4+3=7)
        (cechCupTerm t V 2 2 2 1 (z 2 2 ⟨rfl⟩) q) := by
  rw [cup_eq_single t V _ _ hz (doublePole_filtered t V r q)
    (fun _ j hp => cech_forms_vanish t V hp j)]
  have he : CycleQ2DoublePoleCech.cochain t V r q 2 1 ⟨rfl⟩ = q := by
    change 0 + q = q
    exact zero_add q
  rw [he]

end DoublePole
end CycleQ2FilteredCup

#print axioms CycleQ2FilteredCup.doublePole_cup
