import HodgeComputer.Constructions.CechDeRham.KunnethPushforward
import Proposal.GeometricFilteredCup

/-!
# Detection of degree seven by the threefold trace

For a smooth affine curve and a smooth threefold with a four-chart affine cover,
only the Künneth summand of bidegree `(1, 6)` survives in degree seven.
Consequently equality of trace classes on the curve detects equality of the
original classes on the product whenever the spatial top trace is injective.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2AffineTraceInjective

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham TensorProduct
open CycleQ2FilteredCup (cech_forms_vanish)

variable {k : Type} [Field k] [CharZero k]
  {X Y P : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]

/-- The alternating complex has no cochains of total degree at least the
smooth dimension plus the number of affine charts. -/
theorem cohomology_bound (s : X ⟶ Spec (CommRingCat.of k)) (hX : Nonempty (FinAffineCover X))
    (U : FinAffineCover X) {n d : ℕ} [SmoothOfRelativeDimension n s] (hd : n + U.m ≤ d) :
    Subsingleton (H_dR s hX (Int.ofNat d)) := by
  let e := ((cechAltIncl_isQuasiIso s U).equiv (Int.ofNat d)).trans (H_dR_equiv s hX U _)
  refine @Equiv.subsingleton _ _ e.symm.toEquiv ?_
  apply ((cechAltComplex s U).H_subsingleton_iff _).mpr
  intro z _
  suffices hz : z = 0 by rw [hz]; exact Submodule.zero_mem _
  funext p q hpq
  have h : p + q = d := hpq.down
  by_cases hp : n < p
  · exact Subtype.ext ((cech_forms_vanish s U hp q).elim _ _)
  · exact (cechAltSubmodule_subsingleton_of_ge s U.open_ p q (by omega)).elim _ _

omit [CharZero k] in
private theorem tensor_vanish {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (h : Subsingleton M ∨ Subsingleton N) :
    Subsingleton (M ⊗[k] N) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rcases h with h | h
    · rw [h.elim x 0, zero_tmul]
    · rw [h.elim y 0, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

variable {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
  {sP : P ⟶ Spec (CommRingCat.of k)} [IsAffine X]
  [SmoothOfRelativeDimension 1 sX] [SmoothOfRelativeDimension 3 sY]
  (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
  (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
  (V : FinAffineCover Y) (hV : V.m ≤ 4)

include hV in
theorem projection_injective :
    Function.Injective (HdRTensor.proj sX hX sY hY 1 6 rfl) := by
  intro x y h
  funext p q hpq
  have he : p + q = 7 := hpq.down
  rcases lt_trichotomy p 1 with hp | rfl | hp
  · exact (tensor_vanish (k := k) (Or.inr (cohomology_bound sY hY V
      (n := 3) (d := q) (by omega)))).elim _ _
  · have hq : q = 6 := by omega
    subst q
    exact h
  · have hx := cohomology_bound sX hX (FinAffineCover.ofAffine X) (n := 1) (d := p)
      (show 1 + 1 ≤ p from hp)
    exact (tensor_vanish (k := k) (Or.inl hx)).elim _ _

include hV in
/-- On this affine product the curve trace determines the whole degree-seven class. -/
theorem pushforward_injective (tr : H_dR sY hY 6 →ₗ[k] k) (htr : Function.Injective tr) :
    Function.Injective (kunnethPushforward D hX hY hP 1 6 tr) := by
  intro x y h
  apply (H_dR_kunnethEquiv D hX hY hP 7).symm.injective
  apply projection_injective hX hY V hV
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := H_dR sX hX 1) tr htr
  exact (TensorProduct.rid k (H_dR sX hX 1)).injective h

end CycleQ2AffineTraceInjective

#print axioms CycleQ2AffineTraceInjective.pushforward_injective
