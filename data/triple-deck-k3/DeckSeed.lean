import Proposal.DeckTwist
import Proposal.DeckPresent
import Proposal.DeckCurrent
import HodgeComputer.Constructions.KoszulTrace.GradedNonexact
import Proposal.DeckFiber
import Proposal.DeckTarget

/-!
# From a moving presentation to an exact pole symbol

We separate the curve determinant by a coefficient functional, apply the
six-factor current, and multiply its primitive by the spatial equation
to pass to the twisted connection at twist one.
-/

set_option autoImplicit false

namespace Deck.Seed

open MvPolynomial TwistedDeRham Deck.Twist Deck.Grading Deck.Family Deck.Shape Deck.Labels
  DoubleOctic.Directions DoubleOctic.Homotopy KoszulTrace.KoszulMatrix
  KoszulTrace.GradedChart KoszulTrace.GradedNonexact

noncomputable section

private theorem from_current {F : Type*} [Field F] {D : Fin 5 → Derivation ℤ F F}
    {H P : F} (hH : H ≠ 0) (w : Fin 5 → F) (hw : (∑ i, D i (w i)) = P / H ^ 3) :
    TwistedExact 1 D H (symb 1 H 2 P) := by
  rw [symb, mul_div_assoc]
  apply TwistedExact.scale _ _ (fun i => d_rise (D i) 1 2)
  refine ⟨fun i => H * w i, ?_⟩
  have hop (i : Fin 5) : op 1 H (D i) (H * w i) = H * D i (w i) := by
    rw [op_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Rat.cast_one]
    field_simp
    exact add_sub_cancel_right _ _
  simp only [hop, ← Finset.mul_sum, hw]
  field_simp

/-- A nonzero Jacobian class of a curve of presentations yields a seed. -/
theorem of_section (K F L : Type) [Field K] [CharZero K] [Algebra (MvPolynomial Base ℚ) K]
    [IsFractionRing (MvPolynomial Base ℚ) K] [Field F] [CharZero F]
    [Algebra (Poly K) F] [IsFractionRing (Poly K) F] [Field L] [CharZero L]
    [Algebra K L] [Algebra.EssFiniteType K L] (hL : Algebra.trdeg K L ≤ 1)
    (d : Derivation K L L) (V : Fin 6 → Poly L) (hv : Shaped V)
    (hy : qform V = MvPolynomial.map (algebraMap K L) (universalForm K))
    (h0 : V 0 ≠ 0) (h02 : IsRelPrime (V 2) (V 0))
    (hn : (jac (six (d.restrictScalars ℤ)) V).det ∉
      Ideal.map (MvPolynomial.map (algebraMap K L)) (gradient (universalForm K))) :
    Deck.Twist.Seed K F := by
  have hs := Deck.Family.at_zero (DoubleOctic.Differential.free (ι := Base) (F := K))
  have hr := Deck.Family.radical _ hs (pure_universalForm (K := K))
  obtain ⟨m, hm, h⟩ := separate6 hL d (universalForm K) _ hr
    (derivative_mem _) V hy hn
  refine ⟨_, (hv.determinant (d.restrictScalars ℤ)).project m, h, ?_⟩
  have hg : generic K F ≠ 0 := generic_ne
  have hf : universalForm K ≠ 0 := fun he => hg (by rw [generic, he, map_zero])
  obtain ⟨w, hw⟩ := DeckCurrent.current (F := F) hL d m hm _ hf V hy h0 h02
  exact from_current hg w hw

end
end Deck.Seed

/-!
# The universal relation and the triple-deck equation

Embed the universal coefficient field in the function field of the
slice. The vertical derivation is linear over this smaller field, so
the six-factor calculation produces a relation in the universal model.
Transport it to the weighted equation.
-/

namespace DeckProof
open MvPolynomial Deck.Section Deck.Shape Deck.Grading Deck.Labels Deck.Sample
  Deck.Family DoubleOctic.Seed
noncomputable section

theorem universal : Deck.Twist.SeedInput := by
  intro K F _ _ _ _ _ _ _ _
  let L := FractionRing (MvPolynomial Axis ℚ)
  have ht := algebraicIndependent_iff_injective_aeval.mp (independent_base (L := L))
  let i : K →ₐ[ℚ] L := IsFractionRing.liftAlgHom ht
  let : Algebra K L := i.toRingHom.toAlgebra
  have he (p : MvPolynomial Base ℚ) :
      algebraMap K L (algebraMap (MvPolynomial Base ℚ) K p) = aeval (baseOf (point L)) p :=
    IsFractionRing.lift_algebraMap ht p
  have : Algebra.EssFiniteType ℚ L := finite_type Axis
  have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp ℚ K L
  have hd := fixed (derivative L) derivative_fixed he
  obtain ⟨h0, h02, hn⟩ := Deck.Section.detected (L := L)
  refine Deck.Seed.of_section K F L curve (relative _ hd) _ (model_shape shapeY shapeZ _)
    (mapped he) h0 h02 ?_
  simpa only [gradient_map, ← mapped he] using! hn

theorem exactness : DeckData.Exact := of_seed universal

end
end DeckProof
