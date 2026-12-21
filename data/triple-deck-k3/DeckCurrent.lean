import Proposal.DeckData
import HodgeComputer.Constructions.DoubleOctic.Bezout
import HodgeComputer.Constructions.KoszulTrace.GradedNonexact

/-!
# The six-factor tangent current

We adapt the constant-quadratic-form deformation in `four-plus-two-residual`
to a presentation with relatively prime first and third entries. Localizing
only at base-field polynomials lets the coefficient projection annihilate
the curve derivative before division by the cube of the spatial polynomial.
-/

set_option autoImplicit false

namespace DeckCurrent

open MvPolynomial Matrix DoubleOctic.Homotopy DoubleOctic.Movement DoubleOctic.Transfer
  DoubleOctic.Directions DoubleOctic.Projection KoszulTrace.KoszulMatrix KoszulTrace.GradedChart
open scoped Polynomial
noncomputable section

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {F : Type*} [Field F] [Algebra (Poly5 K) F] [IsFractionRing (Poly5 K) F]

private theorem bezout5 (hL : Algebra.trdeg K L ≤ 1) {b h : Poly5 L}
    (hh : h ≠ 0) (hbh : IsRelPrime b h) :
    ∃ (p : Poly5 K) (_ : p ≠ 0) (a c : Poly5 L),
      a * h + c * b = MvPolynomial.map (algebraMap K L) p := by
  let M := (nonZeroDivisors (Poly5 K)).map (MvPolynomial.map (algebraMap K L))
  let I := Ideal.span ({h, b} : Set (Poly5 L))
  by_contra hn
  have hd : Disjoint (I : Set (Poly5 L)) (M : Set (Poly5 L)) := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx ⟨p, hp, rfl⟩
    exact hn ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, Ideal.mem_span_pair.mp hx⟩
  obtain ⟨J, hJ, hij, hdis⟩ := Ideal.exists_le_prime_disjoint I M hd
  obtain ⟨Q, hq, h₀, hlt⟩ := DoubleOctic.Bezout.intermediate_prime J hh hbh
    (hij (Ideal.subset_span (by simp))) (hij (Ideal.subset_span (by simp)))
  have hdrop := DoubleOctic.Dimension.drop_two L Q J h₀ hlt
  let i : Poly5 K →ₐ[K] (Poly5 L ⧸ J) := (Ideal.Quotient.mkₐ K J).comp
    (MvPolynomial.mapAlgHom (Algebra.ofId K L))
  have hi : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).mpr
    intro p hp
    by_contra hn'
    exact Set.disjoint_left.mp hdis (Ideal.Quotient.eq_zero_iff_mem.mp hp)
      ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hn', rfl⟩
  have hbase := trdeg_le_of_injective i hi
  rw [← trdeg_add_eq (A := Poly5 L ⧸ J) K L, add_comm] at hbase
  have hf := (add_le_add_left (hbase.trans (add_le_add le_rfl hL)) 1).trans hdrop
  norm_num [Poly5, MvPolynomial.trdeg_of_isDomain] at hf

private def path {R : Type*} [CommRing R] (Y : Fin 6 → R) (U V : R) : Fin 6 → R[X] :=
  let r := Polynomial.C (Y 4 * Y 5) * (1 - Polynomial.X)
  ![Polynomial.C (Y 0), Polynomial.C (Y 1) + r * Polynomial.C U,
    Polynomial.C (Y 2), Polynomial.C (Y 3) + r * Polynomial.C V,
    Polynomial.X * Polynomial.C (Y 4), Polynomial.C (Y 5)]

private theorem path_invariant {R : Type*} [CommRing R] (Y : Fin 6 → R)
    {U V : R} (h : U * Y 0 + V * Y 2 = 1) :
    qform (path Y U V) = Polynomial.C (qform Y) := by
  have h' := congrArg (Polynomial.C : R →+* R[X]) h
  simp [qform, path] at h' ⊢
  linear_combination (Polynomial.C (Y 4) * Polynomial.C (Y 5) * (1 - Polynomial.X)) * h'

private theorem eval_jacobian {R : Type*} [CommRing R]
    (D : Fin 6 → Derivation ℤ R R) (Z : Fin 6 → R[X]) (s : R)
    (hs : ∀ i, D i s = 0) :
    Polynomial.evalRingHom s (jac (fun j => extend (D j)) Z).det =
      (jac D ((Polynomial.evalRingHom s) ∘ Z)).det := by
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => eval_extend (D j) (Z i) s (hs j))

private def grad6 {R : Type*} (Y : Fin 6 → R) : Fin 6 → R :=
  ![Y 1, Y 0, Y 3, Y 2, Y 5, Y 4]

private theorem chain6 {R : Type*} [CommRing R] (D : Derivation ℤ R R) (Y : Fin 6 → R) :
    grad6 Y ⬝ᵥ (fun i => D (Y i)) = D (qform Y) := by
  simp [grad6, qform, dotProduct, Fin.sum_univ_six, Derivation.leibniz]
  ring

private theorem pairing6 {R : Type*} [CommRing R] (D : Fin 6 → Derivation ℤ R R)
    (T : Derivation ℤ R R) (Y : Fin 6 → R) (hT : T (qform Y) = 0) :
    ∑ i, D i (qform Y) * current D T Y i = 0 := by
  have h : (fun i => D i (qform Y)) = grad6 Y ᵥ* jac D Y :=
    funext fun i => (chain6 (D i) Y).symm
  change (fun i => D i (qform Y)) ⬝ᵥ current D T Y = _
  rw [h, current_pairing, chain6, hT, mul_zero]

private theorem tangent6 {R : Type*} [CommRing R] [Algebra ℚ R]
    (D : Fin 6 → Derivation ℤ R R) (hD : ∀ i j, Function.Commute (D i) (D j))
    (Y : Fin 6 → R) {U V : R} (h : U * Y 0 + V * Y 2 = 1) :
    ∃ W : Fin 6 → R, (∑ j, D j (W j)) = (jac D Y).det ∧
      ∑ j, D j (qform Y) * W j = 0 := by
  let E := fun j => extend (D j)
  let Z := path Y U V
  let ds := Derivation.restrictScalars ℤ (Polynomial.derivative' (R := R))
  let W := current E ds Z
  refine ⟨fun j => integrate (W j), ?_, ?_⟩
  · have v : Polynomial.derivative (jac E Z).det = ∑ j, extend (D j) (W j) :=
      det_variation E ds Z
        (fun i j k => extend_commute _ _ (hD i j) (Z k))
        (fun j k => extend_derivative (D j) (Z k))
    have end1 : (Polynomial.evalRingHom 1) ∘ Z = Y := by
      funext i
      fin_cases i <;> simp [Z, path]
    have atOne : Polynomial.evalRingHom 1 (jac E Z).det = (jac D Y).det :=
      (eval_jacobian D Z 1 (fun j => Derivation.map_one_eq_zero (D j))).trans
        (congrArg (fun y => (jac D y).det) end1)
    have atZero : Polynomial.evalRingHom 0 (jac E Z).det = 0 := by
      refine (eval_jacobian D Z 0 (fun j => map_zero _)).trans ?_
      exact Matrix.det_eq_zero_of_row_eq_zero 4 fun j => by simp [jac, Z, path]
    have e := congrArg integrate v
    rw [integrate_derivative, atOne, atZero, sub_zero, map_sum] at e
    exact (Finset.sum_congr rfl fun j _ => (integrate_extend (D j) (W j)).symm).trans e.symm
  · have hq : qform Z = Polynomial.C (qform Y) := path_invariant Y h
    have hz : ds (qform Z) = 0 := by
      change Polynomial.derivative (qform Z) = 0
      rw [hq, Polynomial.derivative_C]
    have t : ∑ j, extend (D j) (qform Z) * W j = 0 := pairing6 E ds Z hz
    simpa only [hq, extend_C, map_sum, integrate_C_mul, map_zero] using congrArg integrate t

private theorem descend5 {P A F : Type*} [CommRing P] [CommRing A] [CommRing F]
    (M : Submonoid P) [Algebra P A] [Algebra P F] [IsLocalization M F]
    (T : Type*) [CommRing T] [Algebra P T] [Algebra A T] [IsScalarTower P A T]
    [IsLocalization (Algebra.algebraMapSubmonoid A M) T] [Algebra ℚ T]
    (D : Fin 6 → Derivation ℤ A A) (d : Fin 5 → Derivation ℤ P P)
    (hD : ∀ i j, Function.Commute (D i) (D j))
    (hsp : ∀ (i : Fin 5) p, D i.castSucc (algebraMap P A p) = algebraMap P A (d i p))
    (hvert : ∀ p, D (Fin.last 5) (algebraMap P A p) = 0)
    (m : A →ₗ[P] P) (hm : ∀ (i : Fin 5) a, m (D i.castSucc a) = d i (m a))
    (hk : ∀ a, m (D (Fin.last 5) a) = 0)
    (Y : Fin 6 → A) (hden : Denominator M (Y 2) (Y 0))
    (f : P) (hY : qform Y = algebraMap P A f) :
    let δ := fun i => DoubleOctic.LocalCalculus.extend M F (d i)
    ∃ w : Fin 5 → F, (∑ j, δ j (w j)) = algebraMap P F (m (jac D Y).det) ∧
      ∑ j, δ j (algebraMap P F f) * w j = 0 := by
  intro δ
  let N := Algebra.algebraMapSubmonoid A M
  let E := fun j => DoubleOctic.LocalCalculus.extend N T (D j)
  let i := algebraMap A T
  let φ := transfer M T F m
  have hi (j : Fin 6) (x : A) : E j (i x) = i (D j x) :=
    DoubleOctic.LocalCalculus.extend_map N T _ _
  have e : qform (i ∘ Y) = i (algebraMap P A f) := by
    simp [← hY, qform]
  obtain ⟨U, V, h⟩ := inverse_pair M T hden
  have ht : E (Fin.last 5) (qform (i ∘ Y)) = 0 := by rw [e, hi, hvert, map_zero]
  have hg (j : Fin 5) (a : T) :
      φ (E j.castSucc (qform (i ∘ Y)) * a) = δ j (algebraMap P F f) * φ a := by
    rw [e, hi, hsp]
    exact (transfer_mul M m (d j f) a).trans
      (congrArg (· * φ a) (DoubleOctic.LocalCalculus.extend_map M F (d j) f).symm)
  obtain ⟨W, hv, ht'⟩ := tangent6 E (fun j k => commute N (D j) (D k) (hD j k))
    (i ∘ Y) (U := U) (V := V) h
  refine ⟨fun j => φ (W j.castSucc), ?_, ?_⟩
  · have hJ : (jac E (i ∘ Y)).det = i (jac D Y).det := by
      rw [RingHom.map_det]
      exact congrArg Matrix.det (Matrix.ext fun _ k => hi k _)
    have hsp' (j : Fin 5) (a : T) : φ (E j.castSucc a) = δ j (φ a) :=
      transfer_derivative M m _ _ (hsp j) (hm j) a
    have hk' (a : T) : φ (E (Fin.last 5) a) = 0 := transfer_vertical M m _ hvert hk a
    rw [Fin.sum_univ_castSucc, hJ] at hv
    simpa only [map_add, map_sum, hk', add_zero, hsp', φ, i, transfer_apply] using congrArg φ hv
  · rw [Fin.sum_univ_castSucc, ht, zero_mul, add_zero] at ht'
    simpa only [map_sum, hg, map_zero] using congrArg φ ht'

private theorem spatial_eq (i : Fin 5) :
    DeckData.spatial K F i = DoubleOctic.LocalCalculus.extend (nonZeroDivisors (Poly5 K)) F
      (partialD K i) := by
  apply DFunLike.ext
  intro x
  exact DoubleOctic.LocalCalculus.intertwine (nonZeroDivisors (Poly5 K)) (RingHom.id F)
    (DoubleOctic.LocalCalculus.extend (nonZeroDivisors (Poly5 K)) F (partialD K i))
    (DeckData.spatial K F i)
    (fun p => (ResidueCalculus.extendRingDerivation_apply (ResidueCalculus.integerPartial i) p).trans
      (DoubleOctic.LocalCalculus.extend_map (nonZeroDivisors (Poly5 K)) F (partialD K i) p).symm) x

private theorem tangent [CharZero L] (hL : Algebra.trdeg K L ≤ 1)
    (d : Derivation K L L) (m : L →ₗ[K] K) (hm : ∀ x, m (d x) = 0)
    (f : Poly5 K) (Y : Fin 6 → Poly5 L)
    (hy : qform Y = MvPolynomial.map (algebraMap K L) f)
    (h0 : Y 0 ≠ 0) (h02 : IsRelPrime (Y 2) (Y 0)) :
    ∃ w : Fin 5 → F, (∑ i, DeckData.spatial K F i (w i)) =
      algebraMap (Poly5 K) F (project m (jac (six (d.restrictScalars ℤ)) Y).det) ∧
      ∑ i, DeckData.spatial K F i (algebraMap (Poly5 K) F f) * w i = 0 := by
  let : Algebra (Poly5 K) (Poly5 L) := (MvPolynomial.map (algebraMap K L)).toAlgebra
  let M := nonZeroDivisors (Poly5 K)
  let T := Localization (Algebra.algebraMapSubmonoid (Poly5 L) M)
  let pr : Poly5 L →ₗ[Poly5 K] Poly5 K := {
    toFun := project m
    map_add' := map_add _
    map_smul' := fun p q => project_mul m p q }
  let D := six (d.restrictScalars ℤ)
  have hsp (i : Fin 5) (p : Poly5 K) :
      D i.castSucc (algebraMap (Poly5 K) (Poly5 L) p) =
        algebraMap (Poly5 K) (Poly5 L) (partialD K i p) :=
    (congrArg (fun e : Derivation ℤ (Poly5 L) (Poly5 L) =>
      e (algebraMap (Poly5 K) (Poly5 L) p)) (six_spatial _ i)).trans pderiv_map
  have hv (p : Poly5 K) : D (Fin.last 5) (algebraMap (Poly5 K) (Poly5 L) p) = 0 := by
    simpa only [D, six_last] using!
      vertical_map_zero (d.restrictScalars ℤ) (fun x => d.map_algebraMap x) p
  have hp (i : Fin 5) (a : Poly5 L) : pr (D i.castSucc a) = partialD K i (pr a) := by
    simpa only [D, six_spatial] using! project_partial m i a
  have hk (a : Poly5 L) : pr (D (Fin.last 5) a) = 0 := by
    simpa only [D, six_last] using! project_vertical (d.restrictScalars ℤ) m hm a
  obtain ⟨p, hp₀, a, c, hac⟩ := bezout5 hL h0 h02
  have hden : Denominator M (Y 2) (Y 0) :=
    ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp₀, a, c, hac⟩
  simp only [spatial_eq]
  exact descend5 M T D (partialD K) (six_commute _) hsp hv pr hp hk Y hden f hy

/-- Project the six-factor Jacobian through a functional killing the curve derivative. -/
theorem current [CharZero K] [CharZero L] [CharZero F] (hL : Algebra.trdeg K L ≤ 1)
    (d : Derivation K L L) (m : L →ₗ[K] K) (hm : ∀ x, m (d x) = 0)
    (f : Poly5 K) (_hf : f ≠ 0) (Y : Fin 6 → Poly5 L)
    (hy : qform Y = MvPolynomial.map (algebraMap K L) f)
    (h0 : Y 0 ≠ 0) (h02 : IsRelPrime (Y 2) (Y 0)) :
    ∃ w : Fin 5 → F, (∑ i, DeckData.spatial K F i (w i)) =
      algebraMap (Poly5 K) F (project m (jac (six (d.restrictScalars ℤ)) Y).det) /
        (algebraMap (Poly5 K) F f)^3 := by
  obtain ⟨w, hw, htan⟩ := tangent (F := F) hL d m hm f Y hy h0 h02
  refine ⟨fun i => w i / (algebraMap (Poly5 K) F f)^3, ?_⟩
  simpa only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, htan, zero_mul, sub_zero, hw]
    using divide_tangent (DeckData.spatial K F) _ w htan 3

end
end DeckCurrent
