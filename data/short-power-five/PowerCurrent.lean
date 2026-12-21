import Proposal.PowerCuts
import Proposal.PowerGrading
import HodgeComputer.Constructions.DoubleOctic.Movement

/-!
# The eight-factor current

After inverting the denominator from the three cuts, a polynomial path
preserving the complementary products contracts the fifth entry to zero.
The localized current descends through a coefficient functional killing
both parameter derivatives.
-/

set_option autoImplicit false

namespace Power.Eight

open MvPolynomial Matrix DoubleOctic.Homotopy DoubleOctic.Transfer
  DoubleOctic.Directions DoubleOctic.Projection Power.Grading
open scoped Polynomial
noncomputable section

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {F : Type*} [Field F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

private def path {R : Type*} [CommRing R] (Y : Fin 8 → R) (U V W : R) : Fin 8 → R[X] :=
  let r := Polynomial.C (Y 4 * Y 5) * (1 - Polynomial.X)
  ![Polynomial.C (Y 0), Polynomial.C (Y 1) + r * Polynomial.C U,
    Polynomial.C (Y 2), Polynomial.C (Y 3) + r * Polynomial.C V,
    Polynomial.X * Polynomial.C (Y 4), Polynomial.C (Y 5),
    Polynomial.C (Y 6), Polynomial.C (Y 7) + r * Polynomial.C W]

private theorem path_invariant {R : Type*} [CommRing R] (Y : Fin 8 → R)
    {U V W : R} (h : U * Y 0 + (V * Y 2 + W * Y 6) = 1) :
    qform (path Y U V W) = Polynomial.C (qform Y) := by
  have h' := congrArg (Polynomial.C : R →+* R[X]) h
  simp [qform, path] at h' ⊢
  linear_combination (Polynomial.C (Y 4) * Polynomial.C (Y 5) * (1 - Polynomial.X)) * h'

private theorem eval_jacobian {R : Type*} [CommRing R]
    (D : Fin 8 → Derivation ℤ R R) (Z : Fin 8 → R[X]) (s : R)
    (hs : ∀ i, D i s = 0) :
    Polynomial.evalRingHom s (jac (fun j => extend (D j)) Z).det =
      (jac D ((Polynomial.evalRingHom s) ∘ Z)).det := by
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => eval_extend (D j) (Z i) s (hs j))

private def grad8 {R : Type*} (Y : Fin 8 → R) : Fin 8 → R :=
  ![Y 1, Y 0, Y 3, Y 2, Y 5, Y 4, Y 7, Y 6]

private theorem chain8 {R : Type*} [CommRing R] (D : Derivation ℤ R R) (Y : Fin 8 → R) :
    grad8 Y ⬝ᵥ (fun i => D (Y i)) = D (qform Y) := by
  simp [grad8, qform, dotProduct, Fin.sum_univ_succ, Derivation.leibniz]
  ring

private theorem pairing8 {R : Type*} [CommRing R] (D : Fin 8 → Derivation ℤ R R)
    (T : Derivation ℤ R R) (Y : Fin 8 → R) (hT : T (qform Y) = 0) :
    ∑ i, D i (qform Y) * current D T Y i = 0 := by
  have h : (fun i => D i (qform Y)) = grad8 Y ᵥ* jac D Y :=
    funext fun i => (chain8 (D i) Y).symm
  change (fun i => D i (qform Y)) ⬝ᵥ current D T Y = _
  rw [h, current_pairing, chain8, hT, mul_zero]

private theorem contract {R : Type*} [CommRing R] [Algebra ℚ R]
    (D : Fin 8 → Derivation ℤ R R) (hD : ∀ i j, Function.Commute (D i) (D j))
    (Y : Fin 8 → R) {U V W : R} (h : U * Y 0 + (V * Y 2 + W * Y 6) = 1) :
    ∃ w : Fin 8 → R, (∑ j, D j (w j)) = (jac D Y).det ∧
      ∑ j, D j (qform Y) * w j = 0 := by
  let E := fun j => extend (D j)
  let Z := path Y U V W
  let ds := Derivation.restrictScalars ℤ (Polynomial.derivative' (R := R))
  let B := current E ds Z
  refine ⟨fun j => integrate (B j), ?_, ?_⟩
  · have v : Polynomial.derivative (jac E Z).det = ∑ j, extend (D j) (B j) :=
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
    exact (Finset.sum_congr rfl fun j _ => (integrate_extend (D j) (B j)).symm).trans e.symm
  · have hq : qform Z = Polynomial.C (qform Y) := path_invariant Y h
    have hz : ds (qform Z) = 0 := by
      change Polynomial.derivative (qform Z) = 0
      rw [hq, Polynomial.derivative_C]
    have t : ∑ j, extend (D j) (qform Z) * B j = 0 := pairing8 E ds Z hz
    simpa only [hq, extend_C, map_sum, integrate_C_mul, map_zero] using congrArg integrate t

private theorem descend {P A F : Type*} [CommRing P] [CommRing A] [CommRing F]
    (M : Submonoid P) [Algebra P A] [Algebra P F] [IsLocalization M F]
    (T : Type*) [CommRing T] [Algebra P T] [Algebra A T] [IsScalarTower P A T]
    [IsLocalization (Algebra.algebraMapSubmonoid A M) T] [Algebra ℚ T]
    (D : Fin 8 → Derivation ℤ A A) (d : Fin 6 → Derivation ℤ P P)
    (hD : ∀ i j, Function.Commute (D i) (D j))
    (hsp : ∀ (i : Fin 6) p, D i.castSucc.castSucc (algebraMap P A p) = algebraMap P A (d i p))
    (hv : ∀ p, D (Fin.last 6).castSucc (algebraMap P A p) = 0)
    (hu : ∀ p, D (Fin.last 7) (algebraMap P A p) = 0)
    (m : A →ₗ[P] P) (hm : ∀ (i : Fin 6) a, m (D i.castSucc.castSucc a) = d i (m a))
    (hk : ∀ a, m (D (Fin.last 6).castSucc a) = 0)
    (hj : ∀ a, m (D (Fin.last 7) a) = 0)
    (Y : Fin 8 → A)
    (hden : ∃ (p : P) (_ : p ∈ M) (a b c : A),
      a * Y 0 + (b * Y 2 + c * Y 6) = algebraMap P A p)
    (f : P) (hY : qform Y = algebraMap P A f) :
    let δ := fun i => DoubleOctic.LocalCalculus.extend M F (d i)
    ∃ w : Fin 6 → F, (∑ j, δ j (w j)) = algebraMap P F (m (jac D Y).det) ∧
      ∑ j, δ j (algebraMap P F f) * w j = 0 := by
  intro δ
  let N := Algebra.algebraMapSubmonoid A M
  let E := fun j => DoubleOctic.LocalCalculus.extend N T (D j)
  let i := algebraMap A T
  let φ := transfer M T F m
  have hi (j : Fin 8) (x : A) : E j (i x) = i (D j x) :=
    DoubleOctic.LocalCalculus.extend_map N T _ _
  have e : qform (i ∘ Y) = i (algebraMap P A f) := by
    simp [← hY, qform]
  obtain ⟨p, hp, a, b, c, h⟩ := hden
  let q : N := ⟨algebraMap P A p, Algebra.mem_algebraMapSubmonoid_of_mem (⟨p, hp⟩ : M)⟩
  obtain ⟨t, ht⟩ := (IsLocalization.map_units T q).exists_right_inv
  have inv : t * i a * i (Y 0) + (t * i b * i (Y 2) + t * i c * i (Y 6)) = 1 := by
    rw [mul_assoc, mul_assoc, mul_assoc, ← mul_add, ← mul_add, ← map_mul, ← map_mul, ← map_mul,
      ← map_add, ← map_add, h, mul_comm]
    exact ht
  have ht₁ : E (Fin.last 6).castSucc (qform (i ∘ Y)) = 0 := by rw [e, hi, hv, map_zero]
  have ht₂ : E (Fin.last 7) (qform (i ∘ Y)) = 0 := by rw [e, hi, hu, map_zero]
  have hg (j : Fin 6) (a : T) :
      φ (E j.castSucc.castSucc (qform (i ∘ Y)) * a) = δ j (algebraMap P F f) * φ a := by
    rw [e, hi, hsp]
    exact (transfer_mul M m (d j f) a).trans
      (congrArg (· * φ a) (DoubleOctic.LocalCalculus.extend_map M F (d j) f).symm)
  obtain ⟨W, hd, ht'⟩ := contract E (fun j k => commute N (D j) (D k) (hD j k))
    (i ∘ Y) (U := t * i a) (V := t * i b) (W := t * i c) inv
  refine ⟨fun j => φ (W j.castSucc.castSucc), ?_, ?_⟩
  · have hJ : (jac E (i ∘ Y)).det = i (jac D Y).det := by
      rw [RingHom.map_det]
      exact congrArg Matrix.det (Matrix.ext fun _ k => hi k _)
    have hsp' (j : Fin 6) (a : T) : φ (E j.castSucc.castSucc a) = δ j (φ a) :=
      transfer_derivative M m _ _ (hsp j) (hm j) a
    have hk' (a : T) : φ (E (Fin.last 6).castSucc a) = 0 := transfer_vertical M m _ hv hk a
    have hj' (a : T) : φ (E (Fin.last 7) a) = 0 := transfer_vertical M m _ hu hj a
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hJ] at hd
    simpa only [map_add, map_sum, hk', hj', add_zero, hsp', φ, i, transfer_apply]
      using congrArg φ hd
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ht₁, ht₂, zero_mul, zero_mul,
      add_zero, add_zero] at ht'
    simpa only [map_sum, hg, map_zero] using congrArg φ ht'

private theorem spatial_eq (i : Fin 6) :
    PowerData.spatial K F i = DoubleOctic.LocalCalculus.extend (nonZeroDivisors (Poly K)) F
      (partialD K i) := by
  apply DFunLike.ext
  intro x
  exact DoubleOctic.LocalCalculus.intertwine (nonZeroDivisors (Poly K)) (RingHom.id F)
    (DoubleOctic.LocalCalculus.extend (nonZeroDivisors (Poly K)) F (partialD K i))
    (PowerData.spatial K F i)
    (fun p => (ResidueCalculus.extendRingDerivation_apply (ResidueCalculus.integerPartial i) p).trans
      (DoubleOctic.LocalCalculus.extend_map (nonZeroDivisors (Poly K)) F (partialD K i) p).symm) x

private theorem tangent [CharZero L] (hL : Algebra.trdeg K L ≤ 2)
    (d e : Derivation K L L) (hde : Function.Commute d e)
    (m : L →ₗ[K] K) (hd : ∀ x, m (d x) = 0) (he : ∀ x, m (e x) = 0)
    (f : Poly K) (Y : Fin 8 → Poly L)
    (hy : qform Y = MvPolynomial.map (algebraMap K L) f) (hc : Cuts Y) :
    ∃ w : Fin 6 → F, (∑ i, PowerData.spatial K F i (w i)) =
      algebraMap (Poly K) F
        (project m (jac (eight (d.restrictScalars ℤ) (e.restrictScalars ℤ)) Y).det) ∧
      ∑ i, PowerData.spatial K F i (algebraMap (Poly K) F f) * w i = 0 := by
  let : Algebra (Poly K) (Poly L) := (MvPolynomial.map (algebraMap K L)).toAlgebra
  let M := nonZeroDivisors (Poly K)
  let T := Localization (Algebra.algebraMapSubmonoid (Poly L) M)
  let pr : Poly L →ₗ[Poly K] Poly K := {
    toFun := project m
    map_add' := map_add _
    map_smul' := fun p q => project_mul m p q }
  let D := eight (d.restrictScalars ℤ) (e.restrictScalars ℤ)
  have hsp (i : Fin 6) (p : Poly K) :
      D i.castSucc.castSucc (algebraMap (Poly K) (Poly L) p) =
        algebraMap (Poly K) (Poly L) (partialD K i p) :=
    (congrArg (fun δ : Derivation ℤ (Poly L) (Poly L) =>
      δ (algebraMap (Poly K) (Poly L) p)) (eight_spatial _ _ i)).trans pderiv_map
  have hv (p : Poly K) : D (Fin.last 6).castSucc (algebraMap (Poly K) (Poly L) p) = 0 := by
    simpa only [D, eight_first] using!
      vertical_map_zero (d.restrictScalars ℤ) (fun x => d.map_algebraMap x) p
  have hu (p : Poly K) : D (Fin.last 7) (algebraMap (Poly K) (Poly L) p) = 0 := by
    simpa only [D, eight_second] using!
      vertical_map_zero (e.restrictScalars ℤ) (fun x => e.map_algebraMap x) p
  have hp (i : Fin 6) (a : Poly L) :
      pr (D i.castSucc.castSucc a) = partialD K i (pr a) := by
    simpa only [D, eight_spatial] using! project_partial m i a
  have hk (a : Poly L) : pr (D (Fin.last 6).castSucc a) = 0 := by
    simpa only [D, eight_first] using! project_vertical (d.restrictScalars ℤ) m hd a
  have hj (a : Poly L) : pr (D (Fin.last 7) a) = 0 := by
    simpa only [D, eight_second] using! project_vertical (e.restrictScalars ℤ) m he a
  obtain ⟨p, hp₀, a, b, c, habc⟩ := hc.bezout hL
  simp only [spatial_eq]
  exact descend M T D (partialD K) (eight_commute (d := d.restrictScalars ℤ)
    (e := e.restrictScalars ℤ) hde) hsp hv hu pr hp hk hj Y
    ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp₀, a, b, c, habc⟩ f hy

/-- Project the current from a surface of eight-entry presentations to the base field. -/
theorem current [CharZero K] [CharZero L] [CharZero F] (hL : Algebra.trdeg K L ≤ 2)
    (d e : Derivation K L L) (hde : Function.Commute d e)
    (m : L →ₗ[K] K) (hd : ∀ x, m (d x) = 0) (he : ∀ x, m (e x) = 0)
    (f : Poly K) (Y : Fin 8 → Poly L)
    (hy : qform Y = MvPolynomial.map (algebraMap K L) f) (hc : Cuts Y) :
    ∃ w : Fin 6 → F, (∑ i, PowerData.spatial K F i (w i)) =
      algebraMap (Poly K) F
        (project m (jac (eight (d.restrictScalars ℤ) (e.restrictScalars ℤ)) Y).det) /
        (algebraMap (Poly K) F f)^4 := by
  obtain ⟨w, hw, htan⟩ := tangent (F := F) hL d e hde m hd he f Y hy hc
  refine ⟨fun i => w i / (algebraMap (Poly K) F f)^4, ?_⟩
  simpa only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, htan, zero_mul, sub_zero, hw]
    using divide_tangent (PowerData.spatial K F) _ w htan 4

end
end Power.Eight
