import HodgeComputer.Constructions.PolynomialCurves.CurveFamily
import HodgeComputer.Constructions.DoubleOctic.Homotopy
import HodgeComputer.Constructions.ResidueTransport.FirstJets

/-!
# Weighted integration on variable levels

A polynomial path from the generic point to a coordinate hyperplane
contracts the ambient volume. Integrate the Cramer current along this
path and descend by normalized trace. The determinant variation comes
from the double-octic construction of `fqlx`. Prepared with OpenAI Codex
assistance for `benediamond`.
-/

noncomputable section
namespace VariableLevels
open Polynomial AmbientCurve ResidueCalculus DoubleOctic.Homotopy

section Current
variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ} {ι : Type*}

/-- The current differentiates every polynomial along the path, with
the common Jacobian factor. This also works at a singular endpoint. -/
private theorem pairing (D : Fin n → Derivation ℤ E E)
    (hc : ∀ i a, D i (algebraMap k E a) = 0)
    (c : Fin n → E[X]) (p : MvPolynomial (Fin n) k) :
    ∑ i, extend (D i) (MvPolynomial.aeval c p) *
      current (fun j => extend (D j)) timePolynomialDerivation c i =
    (jac (fun j => extend (D j)) c).det * derivative (MvPolynomial.aeval c p) := by
  let d := fun i => extend (D i)
  let g := fun i => MvPolynomial.aeval c (MvPolynomial.pderiv i p)
  have hg : (fun i => d i (MvPolynomial.aeval c p)) = Matrix.vecMul g (jac d c) := by
    funext i
    exact ResidueFirstJets.ring_chain (d i) (algebraMap k E[X]) c
      (fun a => by simp [d, algebraMap_apply, hc]) p
  change (fun i => d i (MvPolynomial.aeval c p)) ⬝ᵥ current d timePolynomialDerivation c = _
  rw [hg, current_pairing]
  exact congrArg ((jac d c).det * ·)
    (ResidueFirstJets.ring_chain timePolynomialDerivation (algebraMap k E[X]) c
      (fun a => by simp [algebraMap_apply]) p).symm

/-- Integrate from the collapsed endpoint at one back to the generic point at zero. -/
theorem integrate_path [CharZero E] (D : Fin n → Derivation ℤ E E)
    (hd : ∀ i j, Function.Commute (D i) (D j))
    (hc : ∀ i a, D i (algebraMap k E a) = 0)
    (c : Fin n → E[X]) (h0 : ∀ i j, D j ((c i).eval 0) = if i = j then 1 else 0)
    (h1 : ∃ i, (c i).eval 1 = 0)
    (W : ι → MvPolynomial (Fin n) k) (w : ι → E)
    (hw : ∀ l, MvPolynomial.aeval c (W l) = C (w l))
    (A : MvPolynomial (Fin n) k) :
    ∃ V : Fin n → E, (∀ l, ∑ i, V i * D i (w l) = 0) ∧
      fieldDivergence D V = evalRingHom 0 (MvPolynomial.aeval c A) := by
  let d := fun i => extend (D i)
  let J := jac d c
  let U := current d timePolynomialDerivation c
  let a := MvPolynomial.aeval c A
  let V := fun i => a * U i
  refine ⟨fun i => -integrate (V i), fun l => ?_, ?_⟩
  · have t : ∑ i, extend (D i) (C (w l)) * U i = 0 := by
      have e := pairing D hc c (W l)
      rw [hw, derivative_C, mul_zero] at e
      exact e
    have e : ∑ i, C (D i (w l)) * V i = 0 := by
      rw [← mul_zero a, ← t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [extend_C, mul_left_comm a]
    have z := congrArg integrate e
    simp only [map_zero, map_sum, integrate_C_mul] at z
    simp only [neg_mul, Finset.sum_neg_distrib]
    apply neg_eq_zero.mpr
    rw [← z]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · have v : derivative J.det = ∑ i, d i (U i) :=
      det_variation d timePolynomialDerivation c
        (fun i j k => extend_commute _ _ (hd i j) (c k))
        (fun i j => extend_derivative (D i) (c j))
    have eq : derivative (a * J.det) = ∑ i, d i (V i) := by
      simp only [V, derivative_mul, v, Derivation.leibniz, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have h : ∑ i, U i * d i a = J.det * derivative a :=
        (Finset.sum_congr rfl fun i _ => mul_comm (U i) (d i a)).trans (pairing D hc c A)
      rw [h]
      ring
    have start : evalRingHom 0 J.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      refine Eq.trans (congrArg Matrix.det (show J.map (evalRingHom 0) = 1 from ?_)) Matrix.det_one
      ext i j
      simp only [J, d, jac, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
      exact (eval_extend (D j) (c i) 0 (map_zero _)).trans (h0 i j)
    obtain ⟨i,hi⟩ := h1
    have stop : evalRingHom 1 J.det = 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      simp only [J, d, jac, Matrix.map_apply, Matrix.of_apply]
      rw [eval_extend (D j) (c i) 1 (by simp)]
      change D j ((c i).eval 1) = 0
      rw [hi, map_zero]
    have e := congrArg integrate eq
    rw [integrate_derivative, map_mul, map_mul, start, stop, mul_zero, mul_one, zero_sub,
      map_sum] at e
    simp only [d, integrate_extend] at e
    rw [fieldDivergence]
    simp only [map_neg, Finset.sum_neg_distrib]
    exact (congrArg Neg.neg e.symm).trans (neg_neg _)

end Current

variable {k : Type*} [Field k] {n : ℕ} {ι : Type*}

/-- Weighted integration on variable levels. Every polynomial is the
divergence of a rational vector field tangent to all the given levels. -/
theorem weighted_integration [CharZero k] [Fintype ι] (w : Fin n → ℕ)
    (W : ι → MvPolynomial (Fin n) k)
    (h : ∑ l, (W l).weightedTotalDegree w < ∑ i, w i) (A : MvPolynomial (Fin n) k) :
    ∃ V : Fin n → FieldOf k n, (∀ l, ∑ i, V i * spatial k (FieldOf k n) i
      (algebraMap _ (FieldOf k n) (W l)) = 0) ∧
      fieldDivergence (spatial k (FieldOf k n)) V = algebraMap _ (FieldOf k n) A := by
  apply curveFamily w W h
  intro E _ _ _ _ _ _ c h0 h1 hw
  let F := FieldOf k n
  let D : Fin n → Derivation ℤ E E := fun i => extendFiniteDerivation (spatial k F i)
  have hd (i j : Fin n) : Function.Commute (D i) (D j) :=
    extendFiniteDerivation_commute _ _ (extendRingDerivation_commute _ _
      (integerPartials_commute i j))
  have hp (i : Fin n) (p : MvPolynomial (Fin n) k) :
      D i (ev F E p) = ev F E (MvPolynomial.pderiv i p) := by
    simp only [D, ev, RingHom.comp_apply, extendFiniteDerivation_apply]
    exact congrArg (algebraMap F E)
      (extendRingDerivation_apply (L := F) (integerPartial (R := k) i) p)
  have hc (i : Fin n) (a : k) : D i (algebraMap k E a) = 0 := by
    rw [IsScalarTower.algebraMap_apply k F E,
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) F]
    change D i (ev F E (MvPolynomial.C a : MvPolynomial (Fin n) k)) = 0
    rw [hp, MvPolynomial.pderiv_C, map_zero]
  have hx (i j : Fin n) : D j ((c i).eval 0) = if i = j then 1 else 0 := by
    have hz := h0 (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, coe_evalRingHom] at hz
    rw [hz, hp, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite, map_one, map_zero]
  obtain ⟨V, ht, hv⟩ := integrate_path D hd hc c hx h1 W (fun l => ev F E (W l)) hw A
  exact descend (spatial k F) D (fun i => extendFiniteDerivation_apply (spatial k F i))
    (fun l => algebraMap _ F (W l)) (algebraMap _ F A) V ht (hv.trans (h0 A))

/-- Single-level form, suitable for `AmbientCurve.pole`. -/
theorem weighted_tangent [CharZero k] (w : Fin n → ℕ) (f : MvPolynomial (Fin n) k)
    (h : f.weightedTotalDegree w < ∑ i, w i) (A : MvPolynomial (Fin n) k) :
    ∃ T : Fin n → FieldOf k n, (∑ i, T i * spatial k (FieldOf k n) i
      (algebraMap _ (FieldOf k n) f)) = 0 ∧
      fieldDivergence (spatial k (FieldOf k n)) T = algebraMap _ (FieldOf k n) A := by
  obtain ⟨T,ht,hd⟩ := weighted_integration w (fun _ : Unit => f) (by simpa using h) A
  exact ⟨T,ht (),hd⟩

end VariableLevels
