import HodgeComputer.Constructions.CechDeRham.CornerFunctional
import HodgeComputer.Constructions.CechDeRham.RegularImmersionClass
import Proposal.GeometricFilteredCup

/-!
# Detecting the top de Rham class by one ordered intersection

For a threefold covered by four affine opens, it suffices that every top
form of trace zero be a signed sum of restrictions from the four faces.
Extend the face forms to an alternating cochain and take its total
differential. Alternation lets us compare on just the ordered intersection.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2TopTraceInjective

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2FilteredCup (cech_forms_vanish)

variable {k : Type} [Field k] [CharZero k] {Y : Scheme.{0}}
  {sY : Y ⟶ Spec (CommRingCat.of k)} (V : FinAffineCover Y)

private theorem face_eq {m q : ℕ} {β : Fin (q + 2) → Fin m}
    (hβ : Function.Injective β) {i j : Fin (q + 2)} (σ : Equiv.Perm (Fin (q + 1)))
    (he : (β ∘ i.succAbove) ∘ σ = β ∘ j.succAbove) : j = i ∧ σ = 1 := by
  have h : j = i := by
    by_contra hne
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
    obtain ⟨r, hr⟩ := σ.surjective l
    apply Fin.succAbove_ne j r
    rw [← hβ (congrFun he r)]
    exact (congrArg i.succAbove hr).trans hl
  subst j
  exact ⟨rfl, Equiv.ext fun l => i.succAbove_right_injective (hβ (congrFun he l))⟩

/-- Prescribed values on all ordered faces admit an alternating extension. -/
private theorem extend_faces {p q : ℕ} (β : Fin (q + 2) → Fin V.m) (hβ : Function.Injective β)
    (t : ∀ i : Fin (q + 2), deRhamSec sY (V.inter (β ∘ i.succAbove)) p) :
    ∃ b : cechObj sY V.open_ p q, IsAltCech sY V.open_ b ∧
      ∀ i : Fin (q + 2), b (β ∘ i.succAbove) = t i := by
  classical
  let c : ∀ α : Fin (q + 1) → Fin V.m, deRhamSec sY (V.inter α) p := ∑ i : Fin (q + 2),
    Pi.single (β ∘ i.succAbove) (((q + 1).factorial : k) • t i)
  refine ⟨cechAltProj sY V.open_ p q c, cechAltProj_isAlt sY V.open_ p q c, ?_⟩
  intro i
  let α := β ∘ i.succAbove
  have h : c α = ((q + 1).factorial : k) • t i := by
    unfold c
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · exact Pi.single_eq_same _ _
    · intro j _ hji
      exact Pi.single_eq_of_ne (fun e => hji (face_eq hβ 1 e).1) _
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  change (((q + 1).factorial : k)⁻¹) •
    (∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sY (le_of_eq (opensInter_comp_perm V.open_ α σ).symm) p (c (α ∘ σ))) = t i
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (q + 1)))]
  · change _ • ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (q + 1))) : ℤ) •
      deRhamSecRes sY le_rfl p (c α)) = t i
    rw [map_one, Units.val_one, one_zsmul, deRhamSecRes_id]
    change _ • c α = t i
    rw [h, inv_smul_smul₀]
    exact_mod_cast Nat.factorial_ne_zero (q + 1)
  · intro σ _ hσ
    have hz : c (α ∘ σ) = 0 := by
      unfold c
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ =>
        Pi.single_eq_of_ne (fun e => hσ (face_eq hβ σ e).2) _
    rw [hz, map_zero, smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

variable [Y.IsSeparated] [SmoothOfRelativeDimension 3 sY]
  (τ : CornerFunctional sY V 2 2 k) (hτ : Function.Bijective τ.index)
  (hface : ∀ ν : deRhamSec sY (V.inter τ.index) 3, τ.toLinearMap ν = 0 →
    ∃ t : ∀ j : Fin 4, deRhamSec sY (V.inter (τ.index ∘ j.succAbove)) 3,
      (∑ j : Fin 4, (-1 : ℤ) ^ j.val •
        deRhamSecRes sY (opensInter_le_face V.open_ τ.index j) 3 (t j)) = ν)

local notation "B" => cechDeRhamBicomplex sY V
local notation "A" => cechAltBicomplex sY V
local notation "T" => cechDeRhamComplex sY V

include hτ hface

/-- Over the alternating complex, every element of degree six in the kernel
is the total differential of a signed Čech two-cochain of three-forms. -/
private theorem boundary (z : (A).totObj 6)
    (hz : τ.toLinearMap ((z 3 3 ⟨rfl⟩).1 τ.index) = 0) :
    ∃ b : cechObj sY V.open_ 3 2,
      (B).totD 5 ((B).totSingle (rfl : 3 + 2 = 5) (-b)) = (cechAltIncl sY V).f 6 z := by
  obtain ⟨t, ht⟩ := hface _ hz
  obtain ⟨b, hb, he⟩ := extend_faces V (q := 2) τ.index hτ.1 t
  have hδ : cechDiff sY V.open_ 3 2 b = (z 3 3 ⟨rfl⟩).1 := by
    apply IsAltCech.ext_of_equiv sY V.open_ (Equiv.ofBijective τ.index hτ)
      (hb.cechDiff sY V) (z 3 3 ⟨rfl⟩).2
    change (∑ j : Fin 4, (-1 : ℤ) ^ j.val •
      deRhamSecRes sY (opensInter_le_face V.open_ τ.index j) 3 (b (τ.index ∘ j.succAbove))) = _
    simp only [he]
    exact ht
  refine ⟨b, ?_⟩
  have hd : (B).dH 3 2 (-b) = 0 :=
    (cech_forms_vanish sY V (n := 3) (p := 4) (by decide) 2).elim _ _
  rw [KBicomplex.totD_totSingle_of_dH_eq_zero _ _ _ hd]
  change (B).totSingle _ ((-1 : ℤ) ^ 3 • cechDiff sY V.open_ 3 2 (-b)) = _
  rw [show (-1 : ℤ) ^ 3 = -1 by norm_num, neg_one_zsmul, map_neg, neg_neg, hδ]
  funext p q h
  have hpq : p + q = 6 := h.down
  rcases lt_trichotomy p 3 with hp | rfl | hp
  · have hcard := Fintype.card_le_of_surjective τ.index hτ.2
    simp only [Fintype.card_fin] at hcard
    erw [KBicomplex.totSingle_ne_p _ _ _ _ hp.ne]
    exact congrArg Subtype.val ((cechAltSubmodule_subsingleton_of_ge sY V.open_ p q
      (by omega)).elim 0 (z p q h))
  · have hq : q = 3 := by omega
    subst q
    rfl
  · exact (cech_forms_vanish sY V hp q).elim _ _

/-- The trace on a threefold with four charts is injective once its section
kernel is accounted for by the four faces. -/
theorem injective (hY : Nonempty (FinAffineCover Y)) :
    Function.Injective (τ.onH_dR hY 5 rfl) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨w, rfl⟩ := (H_dR_equiv sY hY V 6).surjective x
  obtain ⟨y, rfl⟩ := (cechAltIncl_isQuasiIso sY V 6).surjective w
  induction y using Submodule.Quotient.induction_on with | H y => ?_
  obtain ⟨z, hz⟩ := y
  have h0 : τ.toLinearMap ((z 3 3 ⟨rfl⟩).1 τ.index) = 0 := by
    erw [τ.onH_dR_equiv] at hx
    exact hx
  obtain ⟨b, hb⟩ := boundary V τ hτ hface z h0
  rw [map_eq_zero_iff _ (H_dR_equiv sY hY V 6).injective]
  change (cechAltIncl sY V).mapH 6 ((cechAltComplex sY V).mkH 6 z hz) = 0
  erw [KChainMap.mapH_mkH]
  exact ((T).mkH_eq_zero_iff _ _ _).mpr
    (((T).mem_boundaries_succ_iff 5 _).mpr ⟨_, hb⟩)

end CycleQ2TopTraceInjective
