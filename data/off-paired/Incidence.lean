import Proposal.Pairs
import Mathlib.Tactic.ComputeDegree

/-!
# Isolating one sheet and descending

For three distinct roots R, S, T, add the pair equations for RS and
RT, then subtract the equation for ST. This gives twice the desired
density. All choices of extra roots disappear by trace.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Sheets

open Plane Polynomial

variable {K : Type} [Field K]

def quartic (a q Q p : K) : K[X] :=
  X^4 + C (Q/2)*X^3 + C (base a q Q p)*X^2 + C (p^6)

variable {y a q Q p R i : K}

theorem degree (a q Q p : K) : (quartic a q Q p).natDegree = 4 := by
  unfold quartic
  compute_degree <;> norm_num

theorem root_iff : (quartic a q Q p).eval R = 0 ↔ Root a q Q p R := by
  simp [quartic,Root]

theorem derivative (a q Q p R : K) :
    (quartic a q Q p).derivative.eval R = gradient a q Q p R := by
  rw [quartic,derivative_add,derivative_C]
  simp [gradient,derivative_mul]
  ring

variable [CharZero K]

theorem nodup (c : Chart K ![y,a,q,Q,p]) : (quartic a q Q p).roots.Nodup := by
  apply distinct_roots
  · intro e
    have h := degree a q Q p
    simp [e] at h
  intro z hz
  rw [derivative]
  exact gradient_ne c (root_iff.mp hz)

theorem isolate (c : Chart K ![y,a,q,Q,p]) (hi : i^2 = -1)
    (hr : Root a q Q p R) (hs : (quartic a q Q p).Splits) :
    Diverges c.D (a^3*p^3/(y*q)*density Q p R) := by
  classical
  obtain ⟨S,hS,hs'⟩ := avoid hs (nodup c) {R} (by rw [Finset.card_singleton,degree]; decide)
  obtain ⟨T,hT,ht'⟩ := avoid hs (nodup c) {R,S} (by
    rw [degree]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by rw [Finset.card_singleton]; decide))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs' ht'
  rw [root_iff] at hS hT
  have a₁ := pair c hi hr hS (Ne.symm hs')
  have a₂ := pair c hi hr hT (Ne.symm ht'.1)
  have a₃ := pair c hi hS hT (Ne.symm ht'.2)
  have h := ((a₁.add a₂).sub a₃).rat (1/2)
  push_cast at h
  convert h using 1
  ring

theorem solve (c : Chart K ![y,a,q,Q,p]) (hi : i^2 = -1) (hr : Root a q Q p R) :
    Diverges c.D (a^3*p^3/(y*q)*density Q p R) := by
  apply c.split (quartic a q Q p)
  intro L _ _ _ _ hs
  rw [map_five]
  intro v
  let ι := algebraMap K L
  have he : ι (base a q Q p) = base (ι a) (ι q) (ι Q) (ι p) := by
    simp only [base,map_add,map_pow,map_div₀,map_one,map_mul,map_ofNat]
  have hm : (quartic a q Q p).map ι = quartic (ι a) (ι q) (ι Q) (ι p) := by
    simp only [quartic,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_X,he,map_div₀,map_ofNat,map_pow]
  rw [hm] at hs
  have hr' : Root (ι a) (ι q) (ι Q) (ι p) (ι R) := by
    have hh := congrArg ι hr
    simpa only [Root,map_add,map_pow,map_div₀,map_ofNat,map_mul,he,map_zero] using hh
  have h := isolate v (show (ι i)^2 = -1 by rw [← map_pow,hi,map_neg,map_one]) hr' hs
  simpa only [density,slope,rate,map_add,map_sub,map_pow,map_div₀,map_mul,map_ofNat] using h

end OffPaired.Sheets
