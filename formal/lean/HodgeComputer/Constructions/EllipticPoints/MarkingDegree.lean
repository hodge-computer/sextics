import HodgeComputer.Constructions.EllipticPoints.ParameterField
import HodgeComputer.Constructions.EllipticPoints.Nonsquare
import HodgeComputer.Constructions.EllipticPoints.Swap
import HodgeComputer.Constructions.EllipticPoints.MarkingTrace
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial

/-!
# The marking field

Completing Lemma 2 of Diamond and Burns, *A Moving-Point Criterion for
Rational Exactness on a Skew Sextic*. The tower consists of a quartic,
a quadratic and a cubic extension. A cubic root of A cannot already lie
in the degree-eight field, by the tower law.
-/

noncomputable section
namespace EllipticPoints.MarkingDegree
open Polynomial IntermediateField Module
variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- Adjoining the free parameter λ preserves the noncube property. -/
theorem noncube_C (a : K) (ha : ∀ v : K, v^3 ≠ a) (u : RatFunc K) :
    u^3 ≠ RatFunc.C a := by
  intro h
  have hi : IsIntegral K[X] (u^3) := by
    rw [h, ← RatFunc.algebraMap_C]
    exact isIntegral_algebraMap
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 3) hi
  have he : p^3 = C a := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [map_pow, hp, h, RatFunc.algebraMap_C]
  exact ha (p.eval 0) (by rw [← eval_pow, he, eval_C])

theorem noncube_A [CharZero K] (c : K) (hc : 1 + c^6 ≠ 0) (u : RatFunc (RatFunc K)) :
    u^3 ≠ RatFunc.C (1 + RatFunc.X^6 + RatFunc.C (c^6)) :=
  noncube_C _ (Noncube.noncube c hc) u

/-- A radical of prime degree contributes exactly its degree when the element
is not a power in the field already constructed. -/
theorem radical_degree {n : ℕ} (hn : Nat.Prime n) (a : K)
    (ha : ∀ v : K, v^n ≠ a) {u : E} (hu : u^n = algebraMap K E a) :
    finrank K K⟮u⟯ = n := by
  have hir := irreducible_X_pow_sub_C_of_prime hn ha
  have hm := monic_X_pow_sub_C a hn.ne_zero
  have he : aeval u (X^n - C a) = 0 := by rw [map_sub, aeval_X_pow, aeval_C, hu, sub_self]
  have hi : IsIntegral K u := ⟨_, hm, he⟩
  rw [adjoin.finrank hi, ← minpoly.eq_of_irreducible_of_monic hir he hm, natDegree_X_pow_sub_C]

theorem noncube_eight (a : K) (ha : ∀ v : K, v^3 ≠ a)
    (h8 : finrank K E = 8) (u : E) : u^3 ≠ algebraMap K E a := by
  intro hu
  have hr := radical_degree (by decide : Nat.Prime 3) a ha hu
  have he := finrank_mul_finrank K K⟮u⟯ E
  rw [h8, hr] at he
  omega

theorem pair_degree (r s : E) (hr : finrank K K⟮r⟯ = 4)
    (hs : s^2 ∈ K⟮r⟯) (hn : ∀ u : K⟮r⟯, (u:E)^2 ≠ s^2) :
    finrank K K⟮r,s⟯ = 8 := by
  let p : K⟮r⟯ := ⟨s^2, hs⟩
  have hn' : ∀ u : K⟮r⟯, u^2 ≠ p := by
    intro u he
    exact hn u (congrArg Subtype.val he)
  have h2 := radical_degree (by decide : Nat.Prime 2) p hn' (u := s) rfl
  rw [← adjoin_simple_adjoin_simple]
  change finrank K (K⟮r⟯⟮s⟯) = 8
  rw [← finrank_mul_finrank K K⟮r⟯, hr, h2]

theorem degree (r s α : E) (a : K) (ha : ∀ v : K, v^3 ≠ a)
    (hr : finrank K K⟮r⟯ = 4) (hs : s^2 ∈ K⟮r⟯)
    (hn : ∀ u : K⟮r⟯, (u:E)^2 ≠ s^2) (hα : α^3 = algebraMap K E a) :
    finrank K (adjoin K {r,s,α}) = 24 := by
  have h8 := pair_degree r s hr hs hn
  have hn' := noncube_eight a ha h8
  have hc : α^3 = algebraMap K⟮r,s⟯ E (algebraMap K K⟮r,s⟯ a) := hα
  have h3 := radical_degree (by decide : Nat.Prime 3) _ hn' hc
  have he : adjoin K {r,s,α} = (adjoin K⟮r,s⟯ {α}).restrictScalars K := by
    rw [adjoin_adjoin_left]
    simp only [Set.insert_union, Set.singleton_union]
  rw [he]
  change finrank K (adjoin K⟮r,s⟯ {α}) = 24
  rw [← finrank_mul_finrank K K⟮r,s⟯, h8, h3]

/-- A chosen root of the irreducible quartic has degree four. -/
theorem quartic [CharZero K] (P : Cubic K) (ha : P.a ≠ 0)
    (hi : Irreducible (Pencil.Q P)) (r : E) (hr : aeval r (Pencil.Q P) = 0) :
    (minpoly K r).natDegree = 4 ∧ finrank K K⟮r⟯ = 4 := by
  have hint : IsIntegral K r := IsAlgebraic.isIntegral ⟨_, hi.ne_zero, hr⟩
  rw [adjoin.finrank hint, and_self, ← minpoly.eq_of_irreducible hi hr, natDegree_mul_C]
  · exact Pencil.degree_Q ha
  · exact inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)

theorem marking [CharZero K] (P : Cubic K)
    (hi : Irreducible (Pencil.Q P)) (ha : ∀ v : K, v^3 ≠ P.a)
    (r s α : E) (hr : aeval r (Pencil.Q P) = 0)
    (hs : s^2 = aeval r P.toPoly) (hα : α^3 = algebraMap K E P.a)
    (hn : ∀ u : K⟮r⟯, (u:E)^2 ≠ aeval r P.toPoly) :
    (minpoly K r).natDegree = 4 ∧ finrank K (adjoin K {r,s,α}) = 24 := by
  have ha' : P.a ≠ 0 := by simpa [eq_comm] using ha 0
  obtain ⟨h4,hr'⟩ := quartic P ha' hi r hr
  refine ⟨h4, degree r s α P.a ha hr' ?_ (by rw [hs]; exact hn) hα⟩
  rw [hs]
  exact (K⟮r⟯.aeval_coe (AdjoinSimple.gen K r) P.toPoly).symm ▸
    (aeval (AdjoinSimple.gen K r) P.toPoly).property

section Bridge
variable [CharZero K]

theorem separable_of_quartic (P : Cubic K) (hi : Irreducible (Pencil.Q P)) :
    P.toPoly.Separable := by
  have h := hi.separable
  rw [Separable, Pencil.derivative_Q] at h
  obtain ⟨u,v,he⟩ := h.of_mul_right_right
  rw [Pencil.Q] at he
  refine ⟨2*u*derivative (derivative P.toPoly) + v, -u*derivative P.toPoly, ?_⟩
  linear_combination he

theorem to_marking [CharZero E] (P : Cubic K) (ha : P.a ≠ 0)
    (hi : Irreducible (Pencil.Q P))
    (r s α : E) (hr : aeval r (Pencil.Q P) = 0)
    (hs : s^2 = aeval r P.toPoly) (hα : α^3 = algebraMap K E P.a) :
    MarkingTrace.Marking (algebraMap K E P.a) (algebraMap K E P.b)
      (algebraMap K E P.c) (algebraMap K E P.d) r α s
      (aeval r (derivative P.toPoly) / (2*s)) := by
  refine ⟨(_root_.map_ne_zero _).mpr ha, ?_, hα, ?_, ?_, ?_⟩
  · rw [Pencil.quartic] at hr
    simpa only [MarkingTrace.Q, map_pow, map_add, map_sub, map_mul, map_ofNat,
      aeval_X, aeval_C] using hr
  · simpa only [MarkingTrace.P, Cubic.toPoly, map_mul, map_add, map_pow, aeval_C, aeval_X] using hs
  · intro he
    exact Pencil.off_branch (separable_of_quartic P hi) hr (by rw [← hs, he]; norm_num)
  · simp [MarkingTrace.P', Cubic.toPoly, derivative_mul, map_ofNat]
    ring

theorem noncube_via_equiv {F : Type} [Field F] [CharZero F]
    (e : RatFunc (RatFunc F) ≃+* K) (c₀ : F) (hc₀ : 1 + c₀^6 ≠ 0)
    (b c l : K) (hb : e (RatFunc.C RatFunc.X) = b)
    (hc : e (RatFunc.C (RatFunc.C c₀)) = c) (u : K) :
    u^3 ≠ (Pencil.pencil b c l).a := by
  intro h
  apply noncube_A c₀ hc₀ (e.symm u)
  apply e.injective
  rw [map_pow, RingEquiv.apply_symm_apply, h]
  simp only [Pencil.pencil, map_add, map_pow, map_one, hb, hc]

end Bridge

section Parameters
variable [CharZero K] {F : Type} [Field F] [CharZero F]

/-- Exchange b and λ⁻¹ to apply the Hensel argument in the b-adic completion. -/
theorem via_equiv (e : RatFunc (RatFunc F) ≃+* K) (c₀ : F) (hc₀ : 1 + c₀^6 ≠ 0)
    (b c l : K) (hb : e (RatFunc.C RatFunc.X) = b)
    (hc : e (RatFunc.C (RatFunc.C c₀)) = c) (hl : e RatFunc.X = l⁻¹)
    (hi : Irreducible (Pencil.Q (Pencil.pencil b c l)))
    (r s α : E) (hr : aeval r (Pencil.Q (Pencil.pencil b c l)) = 0)
    (hs : s^2 = aeval r (Pencil.pencil b c l).toPoly)
    (hα : α^3 = algebraMap K E (Pencil.pencil b c l).a) :
    (minpoly K r).natDegree = 4 ∧ finrank K (adjoin K {r,s,α}) = 24 := by
  apply marking _ hi (noncube_via_equiv e c₀ hc₀ b c l hb hc) r s α hr hs hα
  let ι := Swap.swap.comp e.symm.toRingHom
  have hb' : ι b = RatFunc.X := by
    rw [← hb]
    exact (congrArg Swap.swap (e.symm_apply_apply _)).trans Swap.swap_C_X
  have hc' : ι c = RatFunc.C (RatFunc.C c₀) := by
    rw [← hc]
    exact (congrArg Swap.swap (e.symm_apply_apply _)).trans (Swap.swap_C_C c₀)
  have hl' : ι l = RatFunc.C ((RatFunc.X : RatFunc F)⁻¹) := by
    have he : ι l⁻¹ = RatFunc.C (RatFunc.X : RatFunc F) := by
      rw [← hl]
      exact (congrArg Swap.swap (e.symm_apply_apply _)).trans Swap.swap_X
    rw [map_inv₀] at he
    rw [map_inv₀, ← he, inv_inv]
  have ha' : 1 + RatFunc.C c₀ ^ 6 ≠ 0 := by
    simpa only [map_add, map_pow, map_one] using (_root_.map_ne_zero RatFunc.C).mpr hc₀
  exact Nonsquare.nonsquare ι b c l (RatFunc.C c₀) (RatFunc.X : RatFunc F)⁻¹ hb' hc' hl' ha'
    Nonsquare.nonsquare_inv hi r hr

end Parameters
/-- Degree of the subfield generated by S. -/
abbrev adjoinDegree (K : Type) [Field K] {E : Type} [Field E] [Algebra K E] (S : Set E) : ℕ :=
  finrank K (adjoin K S)

end EllipticPoints.MarkingDegree

namespace EllipticPoints.Change.Skew
open Polynomial IntermediateField Module

variable {E : Type} [Field E] [Algebra Param E]
local notation "P₀" => Pencil.pencil b c lam

/-- Lemma 2 for every marking of the original skew pencil. -/
theorem marking_degree (r s α : E) (hr : aeval r (Pencil.Q P₀) = 0)
    (hs : s^2 = aeval r (P₀).toPoly) (hα : α^3 = algebraMap Param E (P₀).a) :
    (minpoly Param r).natDegree = 4 ∧ MarkingDegree.adjoinDegree Param {r,s,α} = 24 :=
  MarkingDegree.via_equiv paramEquiv c₀ c₀_ne b c lam
    paramEquiv_b paramEquiv_c paramEquiv_z quartic_irreducible r s α hr hs hα

/-- The coefficient (6) never vanishes at any of these markings. -/
theorem marking_f (r s α : E) (hr : aeval r (Pencil.Q P₀) = 0)
    (hs : s^2 = aeval r (P₀).toPoly) (hα : α^3 = algebraMap Param E (P₀).a)
    {h q : Param[X]} (red : Pencil.Reduces (P₀).toPoly h q) :
    aeval r (Pencil.R h q) / (α*s) ≠ 0 := by
  obtain ⟨ha, hd, hb⟩ := pencil_data
  exact Pencil.f_nonzero ha hb (Pencil.separable ha hd) red hr
    (marking_degree r s α hr hs hα).1 hα hs

/-- Turn the chosen roots into the data of equation (11). -/
theorem marking_map [CharZero E] (r s α : E) (hr : aeval r (Pencil.Q P₀) = 0)
    (hs : s^2 = aeval r (P₀).toPoly) (hα : α^3 = algebraMap Param E (P₀).a) :
    MarkingTrace.Marking (algebraMap Param E (P₀).a) (algebraMap Param E (P₀).b)
      (algebraMap Param E (P₀).c) (algebraMap Param E (P₀).d) r α s
      (aeval r (derivative (P₀).toPoly) / (2*s)) :=
  MarkingDegree.to_marking P₀ pencil_data.1 quartic_irreducible r s α hr hs hα

/-- Actual markings of the stated degree exist in every algebraically closed overfield. -/
theorem exists_marking (E : Type) [Field E] [Algebra Param E] [IsAlgClosed E] :
    ∃ r s α : E, aeval r (Pencil.Q P₀) = 0 ∧ s^2 = aeval r (P₀).toPoly ∧
      α^3 = algebraMap Param E (P₀).a ∧ MarkingDegree.adjoinDegree Param {r,s,α} = 24 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero E (Pencil.Q P₀)
    quartic_irreducible.degree_pos.ne'
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (aeval r (P₀).toPoly) (by decide : 0 < 2)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap Param E (P₀).a) (by decide : 0 < 3)
  exact ⟨r, s, α, hr, hs, hα, (marking_degree r s α hr hs hα).2⟩

end EllipticPoints.Change.Skew
