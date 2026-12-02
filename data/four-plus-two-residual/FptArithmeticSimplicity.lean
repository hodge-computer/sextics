import Proposal.FptMonomials
import Proposal.FptStrictGrowth
import Proposal.FptSymbols
import Proposal.FptFermatPcurv
import Proposal.FptJacobianFrame
import HodgeComputer.Constructions.HoldoutCover.Piola
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.FinitePresentation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Two-prime arithmetic simplicity of `FptSymbols.genericFrameKernel`

Proves the two-prime irreducibility dichotomy for the generic frame kernel:
- `genericFrameKernel_eq_bot_or_top : genericFrameKernel = ⊥ ∨ genericFrameKernel = ⊤`
- `genericFrameKernel_eq_top_of_ne_bot : genericFrameKernel ≠ ⊥ → genericFrameKernel = ⊤`

Architecture (4-variable asymmetric `(32, 16)` two-prime `p`-curvature method):
1. Differential minor stability on `OpenCoefficients = Localization.Away denominator`:
   a Noetherian generating matrix `P` of `regularFrameKernel` satisfies
   `(P.map fermatEvaluation).rank = finrank GenericField genericFrameKernel`.
2. Characteristic-`p` scalar linearity of the `p`-fold connection iterate (`primeMatrix`)
   and survival of generator stability under arbitrary ring specializations.
3. Finite raw relation certificates (`RelationWitness`) descending the 44 regular
   connection formulas across arbitrary constant subrings and positive-characteristic maps.
4. Model-theoretic spreading (`Field.ACF_isComplete` + `Algebra.FinitePresentation.of_finiteType`
   + `Nat.forall_exists_prime_gt_and_modEq`) to a split prime `p ≡ 1 [MOD 6]` and an inert
   prime `q ≡ 5 [MOD 6]`, preserving the 3-matrix `rankProfileMatrices` ranks.
5. Identification of the specialized `primeMatrix` at Fermat with `FptFermatPcurv.pcurvMatrix`,
   applying `FptFermatPcurv.opposite_prime_dichotomy` to conclude `genericFrameKernel ∈ {⊥, ⊤}`.
-/

set_option autoImplicit false
noncomputable section

namespace FptArithmeticSimplicity

open MvPolynomial Matrix FptMonomials FptStrictGrowth FptSymbols FptFermatPcurv FptJacobianFrame
open scoped BigOperators

section DifferentialMinorStability

variable {R : Type*} [CommRing R]

section Square
variable {r : ℕ}

private def variation (A H : Matrix (Fin r) (Fin r) R) : R :=
  ∑ j, A.cramer (fun i => H i j) j

private theorem variation_sub (A H G : Matrix (Fin r) (Fin r) R) :
    variation A (H - G) = variation A H - variation A G := by
  unfold variation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (map_sub A.cramer (fun i => H i j) (fun i => G i j)) j

private theorem variation_rows (A H : Matrix (Fin r) (Fin r) R) :
    variation A H = ∑ i, (A.updateRow i (H i)).det := by
  have rows (i : Fin r) : (A.updateRow i (H i)).det =
      ∑ j, A.adjugate j i * H i j := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
    rfl
  simp only [variation, rows, cramer_eq_adjugate_mulVec, mulVec, dotProduct]
  exact Finset.sum_comm

private theorem derivation_det_variation [Algebra ℤ R] (D : Derivation ℤ R R)
    (A : Matrix (Fin r) (Fin r) R) :
    D A.det = variation A (A.map D) := by
  let D' : @Derivation ℤ R R _ _ _ (Ring.toIntAlgebra R) _ _ :=
    retagIntDeriv (i2 := Ring.toIntAlgebra R) D
  have h := HoldoutConstruction.derivation_det_columns D' A
  simpa only [D', retagIntDeriv_apply, variation, cramer_apply, map_apply] using h

end Square

section Rectangular
variable {n s : Type*} [Fintype n] [Fintype s]

def minorIdeal (P : Matrix n s R) (r : ℕ) : Ideal R :=
  Ideal.span (Set.range fun ij : (Fin r → n) × (Fin r → s) =>
    (P.submatrix ij.1 ij.2).det)

omit [Fintype n] [Fintype s] in
theorem minor_mem (P : Matrix n s R) (r : ℕ) (I : Fin r → n) (J : Fin r → s) :
    (P.submatrix I J).det ∈ minorIdeal P r :=
  Ideal.subset_span ⟨(I, J), rfl⟩

omit [Fintype n] in
private theorem variation_right (P : Matrix n s R) (C : Matrix s s R)
    (r : ℕ) (I : Fin r → n) (J : Fin r → s) :
    variation (P.submatrix I J) ((P * C).submatrix I J) =
      ∑ j : Fin r, ∑ k : s, C k (J j) *
        (P.submatrix I (Function.update J j k)).det := by
  classical
  unfold variation
  apply Finset.sum_congr rfl
  intro j _
  have hcol : (fun i : Fin r => (P * C) (I i) (J j)) =
      ∑ k : s, C k (J j) • (fun i : Fin r => P (I i) k) := by
    ext i
    rw [Matrix.mul_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  change (P.submatrix I J).cramer (fun i => (P * C) (I i) (J j)) j = _
  rw [hcol, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [cramer_apply]
  apply congrArg Matrix.det
  ext a b
  by_cases hb : b = j
  · subst b; simp
  · simp [updateCol_ne hb, submatrix_apply, Function.update_of_ne hb]

omit [Fintype s] in
private theorem variation_left (P : Matrix n s R) (B : Matrix n n R)
    (r : ℕ) (I : Fin r → n) (J : Fin r → s) :
    variation (P.submatrix I J) ((B * P).submatrix I J) =
      ∑ i : Fin r, ∑ k : n, B (I i) k *
        (P.submatrix (Function.update I i k) J).det := by
  classical
  rw [variation_rows]
  apply Finset.sum_congr rfl
  intro i _
  have hrow : (fun j : Fin r => (B * P) (I i) (J j)) =
      ∑ k : n, B (I i) k • (fun j : Fin r => P k (J j)) := by
    ext j
    rw [Matrix.mul_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← cramer_transpose_apply]
  change (P.submatrix I J).transpose.cramer (fun j => (B * P) (I i) (J j)) i = _
  rw [hrow, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [cramer_transpose_apply]
  apply congrArg Matrix.det
  ext a b
  by_cases ha : a = i
  · subst a; simp
  · simp [updateRow_ne ha, submatrix_apply, Function.update_of_ne ha]

theorem derivation_minor [Algebra ℤ R] (D : Derivation ℤ R R) (P : Matrix n s R)
    (B : Matrix n n R) (C : Matrix s s R)
    (h : P.map D = P * C - B * P)
    (r : ℕ) (I : Fin r → n) (J : Fin r → s) :
    D (P.submatrix I J).det =
      (∑ j : Fin r, ∑ k : s, C k (J j) *
        (P.submatrix I (Function.update J j k)).det) -
      (∑ i : Fin r, ∑ k : n, B (I i) k *
        (P.submatrix (Function.update I i k) J).det) := by
  classical
  rw [derivation_det_variation]
  have hm : (P.submatrix I J).map D =
      (P * C).submatrix I J - (B * P).submatrix I J := by
    ext i j
    exact congrArg (fun M : Matrix n s R => M (I i) (J j)) h
  rw [hm, variation_sub, variation_right, variation_left]

theorem derivation_minor_mem [Algebra ℤ R] (D : Derivation ℤ R R) (P : Matrix n s R)
    (B : Matrix n n R) (C : Matrix s s R)
    (h : P.map D = P * C - B * P) (r : ℕ)
    {x : R} (hx : x ∈ minorIdeal P r) : D x ∈ minorIdeal P r := by
  classical
  change x ∈ Ideal.span _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨I, J⟩, rfl⟩ := hx
    rw [derivation_minor D P B C h]
    apply (minorIdeal P r).sub_mem
    · exact (minorIdeal P r).sum_mem fun j _ =>
        (minorIdeal P r).sum_mem fun k _ =>
          (minorIdeal P r).mul_mem_left _ (minor_mem P r I (Function.update J j k))
    · exact (minorIdeal P r).sum_mem fun i _ =>
        (minorIdeal P r).sum_mem fun k _ =>
          (minorIdeal P r).mul_mem_left _ (minor_mem P r (Function.update I i k) J)
  | zero => simpa only [map_zero] using (minorIdeal P r).zero_mem
  | add x y _ _ ihx ihy =>
    simpa only [map_add] using (minorIdeal P r).add_mem ihx ihy
  | smul a x hx ih =>
    rw [smul_eq_mul, D.leibniz]
    apply (minorIdeal P r).add_mem ((minorIdeal P r).smul_mem a ih)
    simpa only [smul_eq_mul, mul_comm] using (minorIdeal P r).smul_mem (D a) hx

theorem minorIdeal_eq_top [Algebra ℤ R] {ι : Type*} (D : ι → Derivation ℤ R R)
    (simple : ∀ J : Ideal R, J ≠ ⊥ → (∀ i x, x ∈ J → D i x ∈ J) → J = ⊤)
    (P : Matrix n s R) (B : ι → Matrix n n R) (C : ι → Matrix s s R)
    (h : ∀ i, P.map (D i) = P * C i - B i * P) (r : ℕ)
    (hne : ∃ I : Fin r → n, ∃ J : Fin r → s, (P.submatrix I J).det ≠ 0) :
    minorIdeal P r = ⊤ := by
  apply simple (minorIdeal P r)
  · intro hz
    obtain ⟨I, J, hm⟩ := hne
    exact hm (by simpa only [hz, Submodule.mem_bot] using minor_mem P r I J)
  · exact fun i _ hx => derivation_minor_mem (D i) P (B i) (C i) (h i) r hx

theorem exists_specialized_minor (P : Matrix n s R) (r : ℕ)
    (htop : minorIdeal P r = ⊤)
    {L : Type*} [CommRing L] [Nontrivial L] (ρ : R →+* L) :
    ∃ I : Fin r → n, ∃ J : Fin r → s, ((P.map ρ).submatrix I J).det ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hker : minorIdeal P r ≤ RingHom.ker ρ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨I, J⟩, rfl⟩
    change ρ (P.submatrix I J).det = 0
    rw [ρ.map_det]
    exact h I J
  have h1 : (1 : R) ∈ minorIdeal P r := by rw [htop]; trivial
  have hbad : ρ 1 = 0 := hker h1
  exact one_ne_zero (by simpa only [map_one] using hbad)

theorem rank_specialize_ge (P : Matrix n s R) (r : ℕ)
    (htop : minorIdeal P r = ⊤)
    {L : Type*} [Field L] (ρ : R →+* L) :
    r ≤ (P.map ρ).rank := by
  classical
  obtain ⟨I, J, hminor⟩ := exists_specialized_minor P r htop ρ
  have hr : ((P.map ρ).submatrix I J).rank = r := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hminor
  rw [← hr]
  exact Matrix.rank_submatrix_le _ I J

theorem exists_generator_connection [Algebra ℤ R] (D : Derivation ℤ R R)
    (P : Matrix n s R) (B : Matrix n n R) (N : Submodule R (n → R))
    (hP : LinearMap.range P.mulVecLin = N)
    (stable : ∀ v ∈ N, (fun i => D (v i) + B.mulVec v i) ∈ N) :
    ∃ C : Matrix s s R, P.map D = P * C - B * P := by
  classical
  have hcol (j : s) : (fun i => P i j) ∈ N := by
    rw [← hP, Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  have lifts (j : s) :
      (fun i => D (P i j) + B.mulVec (fun k => P k j) i) ∈ LinearMap.range P.mulVecLin := by
    rw [hP]
    exact stable _ (hcol j)
  choose c hc using lifts
  let C : Matrix s s R := fun i j => c j i
  refine ⟨C, ?_⟩
  ext i j
  have he := congrFun (hc j) i
  change (∑ k, P i k * c j k) = D (P i j) + ∑ k, B i k * P k j at he
  change D (P i j) = (∑ k, P i k * c j k) - ∑ k, B i k * P k j
  exact eq_sub_iff_add_eq.mpr he.symm

theorem exists_noetherian_generator_connections [Algebra ℤ R] [IsNoetherianRing R]
    {ι : Type*} (D : ι → Derivation ℤ R R) (B : ι → Matrix n n R)
    (N : Submodule R (n → R))
    (stable : ∀ a v, v ∈ N → (fun i => D a (v i) + (B a).mulVec v i) ∈ N) :
    ∃ (s : ℕ) (P : Matrix n (Fin s) R) (C : ι → Matrix (Fin s) (Fin s) R),
      LinearMap.range P.mulVecLin = N ∧ ∀ a, P.map (D a) = P * C a - B a * P := by
  classical
  obtain ⟨s, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian N)
  let P : Matrix n (Fin s) R := fun i j => v j i
  have hP : LinearMap.range P.mulVecLin = N := (Matrix.range_mulVecLin P).trans hv
  choose C hC using fun a => exists_generator_connection (D a) P (B a) N hP (stable a)
  exact ⟨s, P, C, hP, hC⟩

end Rectangular
end DifferentialMinorStability

section PrimeConnection

open Finset Nat

section AdditiveConnection
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem iterate_smul (D : R →+ R) (T : M →+ M)
    (h : ∀ a x, T (a • x) = a • T x + D a • x)
    (n : ℕ) (a : R) (x : M) :
    T^[n] (a • x) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • (D^[ij.1] a • T^[ij.2] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := M) (fun i j => D^[i] a • T^[j] x) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, h,
      smul_add, sum_add_distrib, add_right_inj]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

theorem prime_antidiagonal_sum (p : ℕ) (hp : p.Prime) [CharP R p] (f : ℕ → ℕ → M) :
    (∑ ij ∈ antidiagonal p, p.choose ij.1 • f ij.1 ij.2) = f 0 p + f p 0 := by
  classical
  have hsub : ({(0, p), (p, 0)} : Finset (ℕ × ℕ)) ⊆ antidiagonal p := by
    intro ij hij
    simp only [mem_insert, mem_singleton] at hij
    rcases hij with rfl | rfl <;> simp
  have hsum := Finset.sum_subset hsub (f := fun ij : ℕ × ℕ => p.choose ij.1 • f ij.1 ij.2) (by
    rintro ⟨i, j⟩ hij hnot
    have heq : i + j = p := mem_antidiagonal.1 hij
    have hi0 : i ≠ 0 := by
      intro hi; have hj : j = p := by omega
      exact hnot (by simp [hi, hj])
    have hip : i < p := by
      by_contra hi
      have hieq : i = p := by omega
      have hjeq : j = 0 := by omega
      exact hnot (by simp [hieq, hjeq])
    have hc : (p.choose i : R) = 0 :=
      (CharP.cast_eq_zero_iff R p _).2 (hp.dvd_choose_self hi0 hip)
    rw [← Nat.cast_smul_eq_nsmul R, hc, zero_smul])
  rw [← hsum]
  simp [hp.ne_zero, Ne.symm hp.ne_zero]

theorem iterate_prime_smul (D : R →+ R) (T : M →+ M)
    (h : ∀ a x, T (a • x) = a • T x + D a • x)
    (p : ℕ) (hp : p.Prime) [CharP R p] (a : R) (x : M) :
    T^[p] (a • x) = a • T^[p] x + D^[p] a • x := by
  rw [iterate_smul D T h, prime_antidiagonal_sum (R := R) p hp (fun i j => D^[i] a • T^[j] x)]
  rfl

theorem iterate_add (T : M →+ M) (n : ℕ) (x y : M) :
    T^[n] (x + y) = T^[n] x + T^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

def primeLinearMap (D : R →+ R) (T : M →+ M)
    (h : ∀ a x, T (a • x) = a • T x + D a • x)
    (p : ℕ) (hp : p.Prime) [CharP R p] (hD : ∀ a, D^[p] a = 0) : M →ₗ[R] M where
  toFun := T^[p]
  map_add' := iterate_add T p
  map_smul' a x := by
    change T^[p] (a • x) = a • T^[p] x
    rw [iterate_prime_smul D T h p hp, hD, zero_smul, add_zero]

theorem iterate_mem (T : M →+ M) (N : Submodule R M)
    (hN : ∀ x, x ∈ N → T x ∈ N) (n : ℕ) (x : M) (hx : x ∈ N) :
    T^[n] x ∈ N := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hN _ ih

end AdditiveConnection

def primeIterate {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (p : ℕ) (hp : p.Prime) [CharP R p] :
    Derivation k R R :=
  Derivation.mk' (D.toLinearMap ^ p) (by
    intro a b
    simp only [pow_apply_eq_iterate]
    have hfun : (D.toLinearMap.toAddMonoidHom : R → R) = (D.toLinearMap : R → R) := rfl
    have h (x y : R) : D.toLinearMap.toAddMonoidHom (x • y) =
        x • D.toLinearMap.toAddMonoidHom y + D.toLinearMap.toAddMonoidHom x • y := by
      change D (x * y) = x * D y + D x * y
      simpa only [smul_eq_mul, mul_comm] using D.leibniz x y
    have him := iterate_prime_smul D.toLinearMap.toAddMonoidHom
      D.toLinearMap.toAddMonoidHom h p hp a b
    simpa only [hfun, smul_eq_mul, mul_comm] using him)

@[simp] theorem primeIterate_apply {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (p : ℕ) (hp : p.Prime) [CharP R p] (a : R) :
    primeIterate D p hp a = D^[p] a := pow_apply_eq_iterate D.toLinearMap p a

def primeIterateInt {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (p : ℕ) (hp : p.Prime) [CharP R p] :
    Derivation ℤ R R :=
  mkIntDeriv
    { toFun := D^[p]
      map_zero' := by
        induction p with
        | zero => rfl
        | succ n _ => simp [Function.iterate_succ_apply']
      map_add' := iterate_add D.toLinearMap.toAddMonoidHom p }
    (by
      cases p with
      | zero => exact absurd rfl hp.ne_zero
      | succ n => simp)
    (fun a b => by
      change D^[p] (a * b) = a * D^[p] b + b * D^[p] a
      have hfun : (D.toLinearMap.toAddMonoidHom : R → R) = (D : R → R) := rfl
      have h (x y : R) : D.toLinearMap.toAddMonoidHom (x • y) =
          x • D.toLinearMap.toAddMonoidHom y + D.toLinearMap.toAddMonoidHom x • y := by
        change D (x * y) = x * D y + D x * y
        simpa only [smul_eq_mul, mul_comm] using D.leibniz x y
      have him := iterate_prime_smul D.toLinearMap.toAddMonoidHom
        D.toLinearMap.toAddMonoidHom h p hp a b
      simpa only [hfun, smul_eq_mul, mul_comm] using him)

@[simp] theorem primeIterateInt_apply {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (p : ℕ) (hp : p.Prime) [CharP R p] (a : R) :
    primeIterateInt D p hp a = D^[p] a := rfl

theorem pderiv_prime_zero {k σ : Type*} [CommRing k] [DecidableEq σ] (i : σ)
    (p : ℕ) (hp : p.Prime) [CharP k p] (f : MvPolynomial σ k) :
    (MvPolynomial.pderiv i)^[p] f = 0 := by
  have hz : primeIterate (MvPolynomial.pderiv i :
      Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) p hp = 0 := by
    apply MvPolynomial.derivation_ext
    intro j
    change ((MvPolynomial.pderiv i).toLinearMap ^ p) (MvPolynomial.X j) = 0
    apply Module.End.pow_map_zero_of_le hp.two_le
    change MvPolynomial.pderiv i (MvPolynomial.pderiv i (MvPolynomial.X j)) = 0
    by_cases hj : j = i
    · subst j; simp
    · rw [MvPolynomial.pderiv_X_of_ne hj, map_zero]
  have h := congrArg (fun D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) => D f) hz
  simpa only [primeIterate_apply, zero_apply] using h

theorem localizedPartial_prime_zero {k σ S : Type*} [CommRing k] [DecidableEq σ]
    [CommRing S] [Algebra ℤ S] [Algebra (MvPolynomial σ k) S]
    (M : Submonoid (MvPolynomial σ k)) [IsLocalization M S] (i : σ)
    (D : Derivation ℤ S S)
    (hD : ∀ f : MvPolynomial σ k,
      D (algebraMap (MvPolynomial σ k) S f) =
        algebraMap (MvPolynomial σ k) S (MvPolynomial.pderiv i f))
    (p : ℕ) (hp : p.Prime) [CharP k p] [CharP S p] (z : S) : D^[p] z = 0 := by
  have hi (n : ℕ) (f : MvPolynomial σ k) :
      D^[n] (algebraMap (MvPolynomial σ k) S f) =
        algebraMap (MvPolynomial σ k) S ((MvPolynomial.pderiv i)^[n] f) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hD, Function.iterate_succ_apply']
  let E := primeIterateInt D p hp
  have hbase (f : MvPolynomial σ k) : E (algebraMap (MvPolynomial σ k) S f) = 0 := by
    dsimp only [E]
    rw [primeIterateInt_apply, hi, pderiv_prime_zero i p hp, map_zero]
  have he : E z = 0 := by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M z
    have hz := congrArg E hs
    simp only [Derivation.leibniz, hbase, smul_eq_mul, mul_zero, zero_add] at hz
    exact (IsLocalization.map_units S s).mul_left_cancel (by simpa only [mul_zero] using hz)
  simpa only [E, primeIterateInt_apply] using he

section MatrixConnections
variable {R L n : Type*} [CommRing R] [Algebra ℤ R] [CommRing L] [Fintype n]

def matrixConnection (D : Derivation ℤ R R) (B : Matrix n n R) : (n → R) →+ (n → R) where
  toFun v := fun i => D (v i) + B.mulVec v i
  map_zero' := by ext i; simp
  map_add' v w := by
    ext i
    change D (v i + w i) + B.mulVec (v + w) i =
      (D (v i) + B.mulVec v i) + (D (w i) + B.mulVec w i)
    rw [map_add, Matrix.mulVec_add]
    change (D (v i) + D (w i)) + (B.mulVec v i + B.mulVec w i) = _
    abel

theorem matrixConnection_smul (D : Derivation ℤ R R) (B : Matrix n n R)
    (a : R) (v : n → R) :
    matrixConnection D B (a • v) = a • matrixConnection D B v + D a • v := by
  ext i
  have hB := congrFun (map_smul B.mulVecLin a v) i
  change B.mulVec (a • v) i = a * B.mulVec v i at hB
  change D (a * v i) + B.mulVec (a • v) i = a * (D (v i) + B.mulVec v i) + D a * v i
  rw [hB, D.leibniz]
  simp only [smul_eq_mul]
  ring

omit [Fintype n] in
theorem derivation_mulVec {s : Type*} [Fintype s]
    (D : Derivation ℤ R R) (P : Matrix n s R) (w : s → R) :
    (fun i => D (P.mulVec w i)) =
      (P.map D).mulVec w + P.mulVec (fun j => D (w j)) := by
  classical
  ext i
  change D (∑ j, P i j * w j) = (∑ j, D (P i j) * w j) + ∑ j, P i j * D (w j)
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [D.leibniz]
  simp only [smul_eq_mul]
  ring

theorem matrixConnection_mulVec {s : Type*} [Fintype s]
    (D : Derivation ℤ R R) (B : Matrix n n R) (P : Matrix n s R)
    (C : Matrix s s R) (hP : P.map D = P * C - B * P) (w : s → R) :
    matrixConnection D B (P.mulVec w) = P.mulVec ((fun j => D (w j)) + C.mulVec w) := by
  change (fun i => D (P.mulVec w i)) + B.mulVec (P.mulVec w) = _
  rw [derivation_mulVec D P w, hP, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel

theorem matrixConnection_range_stable {s : Type*} [Fintype s]
    (D : Derivation ℤ R R) (B : Matrix n n R) (P : Matrix n s R)
    (C : Matrix s s R) (hP : P.map D = P * C - B * P)
    (v : n → R) (hv : v ∈ LinearMap.range P.mulVecLin) :
    matrixConnection D B v ∈ LinearMap.range P.mulVecLin := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨(fun j => D (w j)) + C.mulVec w, (matrixConnection_mulVec D B P C hP w).symm⟩

def primeMatrix [DecidableEq n] (D : Derivation ℤ R R) (B : Matrix n n R)
    (p : ℕ) (hp : p.Prime) [CharP R p] (hD : ∀ a, D^[p] a = 0) : Matrix n n R :=
  LinearMap.toMatrix' (primeLinearMap D.toLinearMap.toAddMonoidHom (matrixConnection D B)
    (matrixConnection_smul D B) p hp hD)

theorem primeMatrix_mulVec [DecidableEq n] (D : Derivation ℤ R R) (B : Matrix n n R)
    (p : ℕ) (hp : p.Prime) [CharP R p] (hD : ∀ a, D^[p] a = 0) (v : n → R) :
    (primeMatrix D B p hp hD).mulVec v = (matrixConnection D B)^[p] v :=
  LinearMap.toMatrix'_mulVec _ v

omit [Algebra ℤ R] in
theorem linearMap_generator_matrix [DecidableEq n] {s : Type*} [Fintype s]
    (T : (n → R) →ₗ[R] (n → R)) (P : Matrix n s R)
    (stable : ∀ v, v ∈ LinearMap.range P.mulVecLin → T v ∈ LinearMap.range P.mulVecLin) :
    ∃ Q : Matrix s s R, LinearMap.toMatrix' T * P = P * Q := by
  classical
  have hcol (j : s) : (fun i => P i j) ∈ LinearMap.range P.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose c hc using fun j => stable (fun i => P i j) (hcol j)
  let Q : Matrix s s R := fun i j => c j i
  refine ⟨Q, ?_⟩
  ext i j
  exact (congrFun (LinearMap.toMatrix'_mulVec T (fun k => P k j)) i).trans (congrFun (hc j) i).symm

omit [Algebra ℤ R] in
theorem specialized_range_stable {s : Type*} [Fintype s]
    (ρ : R →+* L) (A : Matrix n n R) (P : Matrix n s R) (Q : Matrix s s R)
    (h : A * P = P * Q) (v : n → L)
    (hv : v ∈ LinearMap.range (P.map ρ).mulVecLin) :
    (A.map ρ).mulVec v ∈ LinearMap.range (P.map ρ).mulVecLin := by
  classical
  have hm : A.map ρ * P.map ρ = P.map ρ * Q.map ρ := by
    ext i j
    have he := congrArg ρ (congrFun (congrFun h i) j)
    simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul] using he
  obtain ⟨w, rfl⟩ := hv
  refine ⟨(Q.map ρ).mulVec w, ?_⟩
  change (P.map ρ).mulVec ((Q.map ρ).mulVec w) = (A.map ρ).mulVec ((P.map ρ).mulVec w)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm]

theorem primeMatrix_specialized_range_stable [DecidableEq n] {s : Type*} [Fintype s]
    (D : Derivation ℤ R R) (B : Matrix n n R) (P : Matrix n s R)
    (stable : ∀ v, v ∈ LinearMap.range P.mulVecLin →
      matrixConnection D B v ∈ LinearMap.range P.mulVecLin)
    (p : ℕ) (hp : p.Prime) [CharP R p] (hD : ∀ a, D^[p] a = 0)
    (ρ : R →+* L) (v : n → L) (hv : v ∈ LinearMap.range (P.map ρ).mulVecLin) :
    ((primeMatrix D B p hp hD).map ρ).mulVec v ∈ LinearMap.range (P.map ρ).mulVecLin := by
  let T := primeLinearMap D.toLinearMap.toAddMonoidHom (matrixConnection D B)
    (matrixConnection_smul D B) p hp hD
  obtain ⟨Q, hQ⟩ := linearMap_generator_matrix T P (fun x hx =>
    iterate_mem (matrixConnection D B) (LinearMap.range P.mulVecLin) stable p x hx)
  exact specialized_range_stable ρ (primeMatrix D B p hp hD) P Q hQ v hv

end MatrixConnections
end PrimeConnection

section PoleRelationDescent

abbrev RelationWitness (R : Type*) [CommRing R] :=
  (ℕ × Fin 4) →₀ MvPolynomial (Fin 4) R

def relationColumn {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R) (q : ℕ × Fin 4) :
    MvPolynomial (Fin 4) R →ₗ[R] Poles R where
  toFun G := Finsupp.single (q.1 + 1) (G * pderiv q.2 H) - Finsupp.single q.1 (pderiv q.2 G)
  map_add' G K := by
    rw [add_mul, map_add, Finsupp.single_add, Finsupp.single_add]; abel
  map_smul' a G := by
    have hp : pderiv q.2 (a • G) = a • pderiv q.2 G := (pderiv q.2).map_smul a G
    simp only [smul_mul_assoc, hp, Finsupp.smul_single, smul_sub, RingHom.id_apply]

def relationMap {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R) :
    RelationWitness R →ₗ[R] Poles R :=
  Finsupp.lsum R (relationColumn H)

theorem relationMap_single {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R)
    (n : ℕ) (i : Fin 4) (G : MvPolynomial (Fin 4) R) :
    relationMap H (Finsupp.single (n, i) G) =
      Finsupp.single (n + 1) (G * pderiv i H) - Finsupp.single n (pderiv i G) := by
  rw [relationMap, Finsupp.lsum_single]; rfl

theorem relations_eq_range {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R) :
    relations R H = LinearMap.range (relationMap H) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n, i, G, rfl⟩
    exact ⟨Finsupp.single (n, i) G, relationMap_single H n i G⟩
  · rintro _ ⟨w, rfl⟩
    induction w using Finsupp.induction_linear with
    | zero => simpa only [map_zero] using (relations R H).zero_mem
    | add w v hw hv => simpa only [map_add] using (relations R H).add_mem hw hv
    | single q G =>
      rcases q with ⟨n, i⟩
      rw [relationMap_single]
      exact Submodule.subset_span ⟨n, i, G, rfl⟩

theorem exists_relationWitness_of_quotient_eq {R : Type*} [CommRing R]
    (H : MvPolynomial (Fin 4) R) (x y : Poles R)
    (h : (relations R H).mkQ x = (relations R H).mkQ y) :
    ∃ w : RelationWitness R, relationMap H w = x - y := by
  have hz : x - y ∈ relations R H := by
    apply (Submodule.Quotient.mk_eq_zero (relations R H)).mp
    change (relations R H).mkQ (x - y) = 0
    rw [map_sub, h, sub_self]
  rwa [relations_eq_range, LinearMap.mem_range] at hz

theorem quotient_eq_of_relationWitness {R : Type*} [CommRing R]
    (H : MvPolynomial (Fin 4) R) (x y : Poles R) (w : RelationWitness R)
    (h : relationMap H w = x - y) :
    (relations R H).mkQ x = (relations R H).mkQ y := by
  apply sub_eq_zero.mp
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← h, relations_eq_range]
  exact ⟨w, rfl⟩

def polynomialCoefficientMap {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B) :
    MvPolynomial (Fin 4) A →ₛₗ[θ] MvPolynomial (Fin 4) B where
  __ := (MvPolynomial.map θ).toAddMonoidHom
  map_smul' a p := by
    change MvPolynomial.map θ (a • p) = θ a • MvPolynomial.map θ p
    rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]

def polynomialFamilyMap {A B I : Type*} [CommRing A] [CommRing B] (θ : A →+* B) :
    (I →₀ MvPolynomial (Fin 4) A) →ₛₗ[θ] (I →₀ MvPolynomial (Fin 4) B) :=
  Finsupp.mapRange.linearMap (polynomialCoefficientMap θ)

theorem polynomialFamilyMap_single {A B I : Type*} [CommRing A] [CommRing B] (θ : A →+* B)
    (i : I) (p : MvPolynomial (Fin 4) A) :
    polynomialFamilyMap θ (Finsupp.single i p) = Finsupp.single i (MvPolynomial.map θ p) :=
  Finsupp.mapRange_single (hf := map_zero (polynomialCoefficientMap θ))

theorem polynomialFamilyMap_injective {A B I : Type*} [CommRing A] [CommRing B]
    (θ : A →+* B) (hθ : Function.Injective θ) :
    Function.Injective (polynomialFamilyMap (I := I) θ) := by
  intro u v h
  exact Finsupp.ext fun i =>
    MvPolynomial.map_injective θ hθ (congrArg (fun w : I →₀ MvPolynomial (Fin 4) B => w i) h)

theorem relationMap_map {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B)
    (H : MvPolynomial (Fin 4) A) (w : RelationWitness A) :
    polynomialFamilyMap θ (relationMap H w) =
      relationMap (MvPolynomial.map θ H) (polynomialFamilyMap θ w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w v hw hv => simp only [map_add, hw, hv]
  | single q G =>
    rcases q with ⟨n, i⟩
    rw [relationMap_single, polynomialFamilyMap_single, relationMap_single, map_sub,
      polynomialFamilyMap_single, polynomialFamilyMap_single]
    simp only [map_mul, pderiv_map]

theorem relationWitness_descends {A B : Type*} [CommRing A] [CommRing B]
    (θ : A →+* B) (hθ : Function.Injective θ)
    (F : MvPolynomial (Fin 4) A) (G : MvPolynomial (Fin 4) B) (hF : MvPolynomial.map θ F = G)
    (w : RelationWitness A) (v : RelationWitness B) (hw : polynomialFamilyMap θ w = v)
    (z : Poles A) (q : Poles B) (hz : polynomialFamilyMap θ z = q)
    (hv : relationMap G v = q) : relationMap F w = z := by
  apply polynomialFamilyMap_injective θ hθ
  rw [relationMap_map, hF, hw, hv, hz]

def polynomialFamilyCoefficients {B I : Type*} [CommRing B]
    (w : I →₀ MvPolynomial (Fin 4) B) : Finset B := by
  classical
  exact w.support.biUnion fun i => (w i).coeffs

theorem polynomialFamily_lift {A B I : Type*} [CommRing A] [CommRing B] (θ : A →+* B)
    (w : I →₀ MvPolynomial (Fin 4) B)
    (h : ∀ c ∈ polynomialFamilyCoefficients w, c ∈ Set.range θ) :
    ∃ v : I →₀ MvPolynomial (Fin 4) A, polynomialFamilyMap θ v = w := by
  classical
  have hp (i : I) : ∃ p : MvPolynomial (Fin 4) A, MvPolynomial.map θ p = w i := by
    by_cases hi : i ∈ w.support
    · apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
      intro c hc
      exact h c (Finset.mem_biUnion.mpr ⟨i, hi, hc⟩)
    · exact ⟨0, by rw [map_zero, Finsupp.notMem_support_iff.mp hi]⟩
  choose p hp using hp
  refine ⟨∑ i ∈ w.support, Finsupp.single i (p i), ?_⟩
  simp only [map_sum, polynomialFamilyMap_single, hp]
  exact Finsupp.sum_single w

def relationFamilyCoefficients {B κ : Type*} [CommRing B] [Fintype κ]
    (w : κ → RelationWitness B) : Finset B := by
  classical
  exact Finset.univ.biUnion fun i => polynomialFamilyCoefficients (w i)

theorem relationFamily_lift {A B κ : Type*} [CommRing A] [CommRing B] [Fintype κ]
    (θ : A →+* B) (w : κ → RelationWitness B)
    (h : ∀ c ∈ relationFamilyCoefficients w, c ∈ Set.range θ) :
    ∃ v : κ → RelationWitness A, ∀ i, polynomialFamilyMap θ (v i) = w i := by
  classical
  have hi (i : κ) : ∃ v : RelationWitness A, polynomialFamilyMap θ v = w i := by
    apply polynomialFamily_lift
    intro c hc
    exact h c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩)
  exact ⟨fun i => (hi i).choose, fun i => (hi i).choose_spec⟩

def rawBasis (R : Type*) [CommRing R] (s : Label) : Poles R :=
  Finsupp.single (labelPole s) (mon R (labelTuple s))

def rawFrame (R : Type*) [CommRing R] : (Label → R) →ₗ[R] Poles R where
  toFun v := ∑ i, v i • rawBasis R i
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem rawFrame_single {R : Type*} [CommRing R] (j : Label) :
    rawFrame R (Pi.single (M := fun _ => R) j 1) = rawBasis R j := by
  classical
  change ∑ i : Label, Pi.single (M := fun _ => R) j (1 : R) i • rawBasis R i = rawBasis R j
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hne; simp [Pi.single_eq_of_ne hne]
  · simp

theorem mkQ_rawFrame {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R) (v : Label → R) :
    (relations R H).mkQ (rawFrame R v) = vectorRealize H v := by
  change (relations R H).mkQ (∑ i, v i • rawBasis R i) = ∑ i, v i • basisSymbol H i
  simp only [map_sum, map_smul]
  rfl

def rawRaised {R : Type*} [CommRing R] (V : MvPolynomial (Fin 4) R) (s : Label) : Poles R :=
  -Finsupp.single (labelPole s + 1) (mon R (labelTuple s) * V)

theorem rawRaised_connection {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 4) R) (s : Label) :
    (relations R H).mkQ (rawRaised (coefficientDerivation D H) s) =
      connection D H (basisSymbol H s) := by
  change -symbol R H (labelPole s + 1) (mon R (labelTuple s) * coefficientDerivation D H) =
    connection D H (symbol R H (labelPole s) (mon R (labelTuple s)))
  simp [mon, connection_symbol, coefficientDerivation_monomial, symbol_zero]

def connectionDefect {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 4) R)
    (B : Matrix Label Label R) (j : Label) : Poles R :=
  rawFrame R (fun i => B i j) - rawRaised (coefficientDerivation D H) j

theorem exists_frame_connection_certificates {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 4) R) (B : Matrix Label Label R)
    (hB : ∀ v : Label → R,
      vectorRealize H (fun i => D (v i) + B.mulVec v i) =
        connection D H (vectorRealize H v)) :
    ∃ w : Label → RelationWitness R, ∀ j, relationMap H (w j) = connectionDefect D H B j := by
  classical
  have hj (j : Label) :
      ∃ w : RelationWitness R, relationMap H w = connectionDefect D H B j := by
    apply exists_relationWitness_of_quotient_eq
    have he := hB (Pi.single (M := fun _ => R) j 1)
    have hv : (fun i => D (Pi.single (M := fun _ => R) j (1 : R) i) +
        B.mulVec (Pi.single (M := fun _ => R) j 1) i) = fun i => B i j := by
      funext i
      rw [Matrix.mulVec_single_one]
      by_cases hij : i = j <;> simp [hij]
    rw [hv, ← mkQ_rawFrame, ← mkQ_rawFrame, rawFrame_single] at he
    exact he.trans (rawRaised_connection D H j).symm
  exact ⟨fun j => (hj j).choose, fun j => (hj j).choose_spec⟩

theorem frame_connection_of_certificates {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 4) R) (B : Matrix Label Label R)
    (w : Label → RelationWitness R)
    (hw : ∀ j, relationMap H (w j) = connectionDefect D H B j) :
    ∀ v : Label → R,
      vectorRealize H (fun i => D (v i) + B.mulVec v i) =
        connection D H (vectorRealize H v) := by
  classical
  have hcol (j : Label) : vectorRealize H (fun i => B i j) =
      connection D H (basisSymbol H j) := by
    rw [← mkQ_rawFrame]
    exact (quotient_eq_of_relationWitness H _ _ (w j) (hw j)).trans (rawRaised_connection D H j)
  have hmul (v : Label → R) : vectorRealize H (B.mulVec v) =
      ∑ j, v j • connection D H (basisSymbol H j) := by
    rw [vectorRealize_apply]
    change (∑ i, (∑ j, B i j * v j) • basisSymbol H i) = _
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hcol j, vectorRealize_apply]
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  intro v
  change vectorRealize H ((fun i => D (v i)) + B.mulVec v) = _
  rw [map_add, hmul, vectorRealize_apply, vectorRealize_apply]
  simp only [map_sum, connection_smul, Finset.sum_add_distrib, add_comm]

theorem rawBasis_map {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B) (j : Label) :
    polynomialFamilyMap θ (rawBasis A j) = rawBasis B j := by
  simp only [rawBasis, polynomialFamilyMap_single, mon_map]

theorem rawFrame_map {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B) (v : Label → A) :
    polynomialFamilyMap θ (rawFrame A v) = rawFrame B (fun i => θ (v i)) := by
  change polynomialFamilyMap θ (∑ i, v i • rawBasis A i) = ∑ i, θ (v i) • rawBasis B i
  simp only [map_sum, map_smulₛₗ, rawBasis_map]

theorem rawRaised_map {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B)
    (V : MvPolynomial (Fin 4) A) (j : Label) :
    polynomialFamilyMap θ (rawRaised V j) = rawRaised (MvPolynomial.map θ V) j := by
  simp only [rawRaised, map_neg, polynomialFamilyMap_single, map_mul, mon_map]

theorem connectionDefect_map {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℤ A] [Algebra ℤ B] (θ : A →+* B)
    (D : Derivation ℤ A A) (E : Derivation ℤ B B) (hD : ∀ a, E (θ a) = θ (D a))
    (H : MvPolynomial (Fin 4) A) (U : Matrix Label Label A) (j : Label) :
    polynomialFamilyMap θ (connectionDefect D H U j) =
      connectionDefect E (MvPolynomial.map θ H) (U.map θ) j := by
  simp only [connectionDefect, map_sub, rawFrame_map, rawRaised_map, Matrix.map_apply,
    coefficientDerivation_map θ D E hD]

theorem frame_connection_map {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℤ A] [Algebra ℤ B] (θ : A →+* B)
    (D : Derivation ℤ A A) (E : Derivation ℤ B B) (hD : ∀ a, E (θ a) = θ (D a))
    (H : MvPolynomial (Fin 4) A) (U : Matrix Label Label A)
    (w : Label → RelationWitness A)
    (hw : ∀ j, relationMap H (w j) = connectionDefect D H U j) :
    ∀ v : Label → B,
      vectorRealize (MvPolynomial.map θ H) (fun i => E (v i) + (U.map θ).mulVec v i) =
        connection E (MvPolynomial.map θ H) (vectorRealize (MvPolynomial.map θ H) v) := by
  apply frame_connection_of_certificates E (MvPolynomial.map θ H) (U.map θ)
    (fun j => polynomialFamilyMap θ (w j))
  intro j
  rw [← relationMap_map, hw, connectionDefect_map θ D E hD]

end PoleRelationDescent

section ArithmeticSpreading

open FirstOrder FirstOrder.Language FirstOrder.Ring

private def polynomialTerm {σ : Type*} [Finite σ] (p : MvPolynomial σ ℤ) :
    Language.ring.Term σ :=
  termOfFreeCommRing ((freeCommRingEquivMvPolynomialInt σ).symm p)

private theorem polynomialTerm_realize {σ K : Type*} [Finite σ]
    [CommRing K] [CompatibleRing K] (p : MvPolynomial σ ℤ) (v : σ → K) :
    (polynomialTerm p).realize v = eval₂Hom (Int.castRingHom K) v p := by
  rw [polynomialTerm, realize_termOfFreeCommRing]
  have h : (eval₂Hom (Int.castRingHom K) v).comp
      (freeCommRingEquivMvPolynomialInt σ).toRingHom = FreeCommRing.lift v := by
    apply FreeCommRing.hom_ext
    intro i
    simp [freeCommRingEquivMvPolynomialInt]
  rw [← h, RingHom.comp_apply]
  exact congrArg (eval₂Hom (Int.castRingHom K) v)
    ((freeCommRingEquivMvPolynomialInt σ).apply_symm_apply p)

private def systemFormula {σ ι κ : Type*} [Finite σ] [Finite ι] [Finite κ]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ) : Language.ring.Formula σ :=
  Formula.iInf (fun i => (polynomialTerm (E i)).equal 0) ⊓
    Formula.iInf (fun j => ((polynomialTerm (N j)).equal 0).not)

private theorem systemFormula_realize {σ ι κ K : Type*} [Finite σ] [Finite ι] [Finite κ]
    [CommRing K] [CompatibleRing K]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ) (v : σ → K) :
    (systemFormula E N).Realize v ↔
      (∀ i, eval₂Hom (Int.castRingHom K) v (E i) = 0) ∧
      (∀ j, eval₂Hom (Int.castRingHom K) v (N j) ≠ 0) := by
  simp only [systemFormula, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_equal, Formula.realize_not, polynomialTerm_realize, realize_zero]

private def systemSentence {σ ι κ : Type*} [Finite σ] [Finite ι] [Finite κ]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ) : Language.ring.Sentence :=
  Formula.iExs σ ((systemFormula E N).relabel Sum.inr)

private theorem systemSentence_realize {σ ι κ K : Type*} [Finite σ] [Finite ι] [Finite κ]
    [CommRing K] [CompatibleRing K]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ) :
    K ⊨ systemSentence E N ↔ ∃ v : σ → K,
      (∀ i, eval₂Hom (Int.castRingHom K) v (E i) = 0) ∧
      (∀ j, eval₂Hom (Int.castRingHom K) v (N j) ≠ 0) := by
  simp only [systemSentence, Sentence.Realize, Formula.realize_iExs,
    Formula.realize_relabel, Sum.elim_comp_inr, systemFormula_realize]

theorem polynomial_system_spreads {σ ι κ K : Type*} [Finite σ] [Finite ι] [Finite κ]
    [Field K] [CharZero K]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ)
    (v : σ → K) (hE : ∀ i, eval₂Hom (Int.castRingHom K) v (E i) = 0)
    (hN : ∀ j, eval₂Hom (Int.castRingHom K) v (N j) ≠ 0) :
    ∃ bad : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ bad →
      ∀ (L : Type*) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
        ∃ w : σ → L,
          (∀ i, eval₂Hom (Int.castRingHom L) w (E i) = 0) ∧
          (∀ j, eval₂Hom (Int.castRingHom L) w (N j) ≠ 0) := by
  classical
  let Kbar := AlgebraicClosure K
  let f : K →+* Kbar := algebraMap K Kbar
  let v' : σ → Kbar := fun i => f (v i)
  have heval : eval₂Hom (Int.castRingHom Kbar) v' = f.comp (eval₂Hom (Int.castRingHom K) v) := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp
    · intro i; simp [v']
  have hE' : ∀ i, eval₂Hom (Int.castRingHom Kbar) v' (E i) = 0 := fun i => by
    rw [heval, RingHom.comp_apply, hE i, map_zero]
  have hN' : ∀ j, eval₂Hom (Int.castRingHom Kbar) v' (N j) ≠ 0 := fun j hj => by
    rw [heval, RingHom.comp_apply] at hj
    exact hN j (f.injective (hj.trans (map_zero f).symm))
  let _ := compatibleRingOfRing Kbar
  have hzero : Theory.ACF 0 ⊨ᵇ systemSentence E N :=
    (Field.ACF_isComplete (p := 0) (Or.inr rfl)).realize_sentence_iff
      (systemSentence E N) Kbar |>.mp ((systemSentence_realize E N).mpr ⟨v', hE', hN'⟩)
  let hbad := Field.finite_ACF_prime_not_realize_of_ACF_zero_realize (systemSentence E N) hzero
  refine ⟨hbad.toFinset, fun p hp L _ _ _ => ?_⟩
  let _ := compatibleRingOfRing L
  have hprime : Theory.ACF (p : ℕ) ⊨ᵇ systemSentence E N := by
    by_contra hn
    exact hp (by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hn)
  exact (systemSentence_realize E N).mp (hprime.realize_sentence L)

theorem exists_rank_witness {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (M : Matrix m n K) :
    ∃ (rows : Fin M.rank → m) (columns : Fin M.rank → n) (Q : Matrix (Fin M.rank) n K),
      (M.submatrix rows columns).det ≠ 0 ∧ M = (M.submatrix id columns) * Q := by
  classical
  have hb := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  rw [← M.rank_eq_finrank_span_cols] at hb
  obtain ⟨b, hb, hspan, _⟩ := hb
  choose columns hcolumns using hb
  let P : Matrix m (Fin M.rank) K := M.submatrix id columns
  have hcol : P.col = b := funext hcolumns
  have hP : P.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, hcol, hspan, ← M.rank_eq_finrank_span_cols]
  have hrange : LinearMap.range P.mulVecLin = Submodule.span K (Set.range M.col) := by
    rw [Matrix.range_mulVecLin, hcol, hspan]
  have hc (j : n) : ∃ c : Fin M.rank → K, P.mulVec c = M.col j := by
    change ∃ c : Fin M.rank → K, P.mulVecLin c = M.col j
    apply LinearMap.mem_range.mp
    rw [hrange]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose c hc using hc
  let Q : Matrix (Fin M.rank) n K := fun i j => c j i
  have hQ : M = P * Q := by
    ext i j
    exact (congrFun (hc j) i).symm
  have hd : Module.finrank K (Submodule.span K (Set.range P.row)) = M.rank :=
    P.rank_eq_finrank_span_row.symm.trans hP
  have hr := Submodule.exists_fun_fin_finrank_span_eq K (Set.range P.row)
  rw [hd] at hr
  obtain ⟨b', hb', _, hli'⟩ := hr
  choose rows hrows using hb'
  have hdet : (P.submatrix rows id).det ≠ 0 := by
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.linearIndependent_row_iff_isUnit.mp
    have he : (P.submatrix rows id).row = b' := funext hrows
    rwa [he]
  exact ⟨rows, columns, Q, hdet, hQ⟩

theorem rank_map_of_witness {A L m n : Type*} [CommRing A] [Field L] [Fintype m] [Fintype n]
    (M : Matrix m n A) (r : ℕ) (rows : Fin r → m) (columns : Fin r → n)
    (Q : Matrix (Fin r) n A) (hQ : M = (M.submatrix id columns) * Q)
    (ρ : A →+* L) (hdet : ρ (M.submatrix rows columns).det ≠ 0) :
    (M.map ρ).rank = r := by
  classical
  have hminor : ((M.map ρ).submatrix rows columns).det ≠ 0 := by
    have hd : ((M.map ρ).submatrix rows columns).det = ρ (M.submatrix rows columns).det :=
      (ρ.map_det (M.submatrix rows columns)).symm
    rw [hd]
    exact hdet
  have hlower : r ≤ (M.map ρ).rank := by
    have he : ((M.map ρ).submatrix rows columns).rank = r := by
      simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hminor
    rw [← he]
    exact Matrix.rank_submatrix_le _ _ _
  have hf : M.map ρ = ((M.map ρ).submatrix id columns) * Q.map ρ := by
    have hsub : (M.submatrix id columns).map ρ = (M.map ρ).submatrix id columns := rfl
    rw [← hsub, ← Matrix.map_mul, ← hQ]
  have hupper : (M.map ρ).rank ≤ r := by
    calc
      _ = (((M.map ρ).submatrix id columns) * Q.map ρ).rank := congrArg Matrix.rank hf
      _ ≤ ((M.map ρ).submatrix id columns).rank := Matrix.rank_mul_le_left _ _
      _ ≤ r := by simpa only [Fintype.card_fin] using
        (((M.map ρ).submatrix id columns).rank_le_card_width)
  exact le_antisymm hupper hlower

theorem finite_type_spreads {A K : Type*} [CommRing A] [Algebra ℤ A]
    [Algebra.FiniteType ℤ A] [Field K] [CharZero K]
    (point : A →+* K) (s : Finset A) (hs : ∀ a ∈ s, point a ≠ 0) :
    ∃ bad : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ bad →
      ∀ (L : Type*) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
        ∃ ρ : A →+* L, ∀ a ∈ s, ρ a ≠ 0 := by
  classical
  have : Algebra.FinitePresentation ℤ A :=
    (Algebra.FinitePresentation.of_finiteType (R := ℤ) (A := A)).mp inferInstance
  obtain ⟨n, f, hf, hker⟩ := Algebra.FinitePresentation.out (R := ℤ) (A := A)
  obtain ⟨m, rel, hrel⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hker
  choose lifts hlifts using fun a : s => hf (a : A)
  let v : Fin n → K := fun i => point (f (X i))
  have heval : eval₂Hom (Int.castRingHom K) v = point.comp f.toRingHom := by
    ext i <;> simp [v]
  have hE (i : Fin m) : eval₂Hom (Int.castRingHom K) v (rel i) = 0 := by
    rw [heval, RingHom.comp_apply]
    have hi : rel i ∈ RingHom.ker f.toRingHom := by rw [← hrel]; exact Ideal.subset_span ⟨i, rfl⟩
    change f (rel i) = 0 at hi
    change point (f (rel i)) = 0
    rw [hi, map_zero]
  have hN (a : s) : eval₂Hom (Int.castRingHom K) v (lifts a) ≠ 0 := by
    rw [heval, RingHom.comp_apply]
    change point (f (lifts a)) ≠ 0
    rw [hlifts]
    exact hs a.val a.property
  obtain ⟨bad, hbad⟩ := polynomial_system_spreads rel lifts v hE hN
  refine ⟨bad, fun p hp L _ _ _ => ?_⟩
  obtain ⟨w, hwE, hwN⟩ := hbad p hp L
  let ev : MvPolynomial (Fin n) ℤ →+* L := eval₂Hom (Int.castRingHom L) w
  have hfactor : RingHom.ker f.toRingHom ≤ RingHom.ker ev := by
    rw [← hrel]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hwE i
  let e := f.toRingHom.quotientKerEquivOfSurjective hf
  let ρ : A →+* L := (Ideal.Quotient.lift _ ev (fun q hq => hfactor hq)).comp e.symm.toRingHom
  have hρ (q : MvPolynomial (Fin n) ℤ) : ρ (f q) = ev q := by
    change (Ideal.Quotient.lift _ ev (fun q hq => hfactor hq)) (e.symm (f q)) = ev q
    rw [show e.symm (f q) = Ideal.Quotient.mk _ q from
      RingHom.quotientKerEquivOfSurjective_symm_apply hf q]
    rfl
  refine ⟨ρ, fun a ha => ?_⟩
  change ρ (⟨a, ha⟩ : s).val ≠ 0
  rw [← hlifts ⟨a, ha⟩, hρ]
  exact hwN ⟨a, ha⟩

def coefficientModel {K : Type*} [Field K] (s : Finset K) : Subalgebra ℤ K :=
  Algebra.adjoin ℤ (s : Set K)

instance coefficientModel_finiteType {K : Type*} [Field K] (s : Finset K) :
    Algebra.FiniteType ℤ (coefficientModel s) :=
  Algebra.FiniteType.adjoin_of_finite s.finite_toSet

theorem finite_matrices_spread {K ι m n : Type*} [Field K] [CharZero K]
    [Fintype ι] [Fintype m] [Fintype n]
    (M : ι → Matrix m n K) (extra : Finset K) :
    ∃ S : Subalgebra ℤ K, Algebra.FiniteType ℤ S ∧
      (∀ x ∈ extra, x ∈ S) ∧
      ∃ P : ι → Matrix m n S,
        (∀ i, (P i).map S.val.toRingHom = M i) ∧
        ∃ bad : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ bad →
          ∀ (L : Type*) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
            ∃ ρ : S →+* L, ∀ i, ((P i).map ρ).rank = (M i).rank := by
  classical
  choose rows columns Q hdet hQ using fun i => exists_rank_witness (M i)
  let Index := (ι × m × n) ⊕ (Σ i : ι, Fin (M i).rank × n)
  let value : Index → K := fun x => match x with
    | Sum.inl (i, a, b) => M i a b
    | Sum.inr ⟨i, a, b⟩ => Q i a b
  let s : Finset K := extra ∪ Finset.univ.image value
  let S := coefficientModel s
  have hM (i : ι) (a : m) (b : n) : M i a b ∈ S :=
    Algebra.subset_adjoin (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨Sum.inl (i, a, b), Finset.mem_univ _, rfl⟩))
  have hcoeff (i : ι) (a : Fin (M i).rank) (b : n) : Q i a b ∈ S :=
    Algebra.subset_adjoin (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨Sum.inr ⟨i, a, b⟩, Finset.mem_univ _, rfl⟩))
  let P : ι → Matrix m n S := fun i a b => ⟨M i a b, hM i a b⟩
  let Q' : ∀ i, Matrix (Fin (M i).rank) n S := fun i a b => ⟨Q i a b, hcoeff i a b⟩
  have hfactor (i : ι) : P i = ((P i).submatrix id (columns i)) * Q' i := by
    ext a b
    change (P i).map S.val.toRingHom a b =
      (((P i).submatrix id (columns i)) * Q' i).map S.val.toRingHom a b
    rw [Matrix.map_mul]
    exact congrArg (fun B : Matrix m n K => B a b) (hQ i)
  let δ : ι → S := fun i => ((P i).submatrix (rows i) (columns i)).det
  have hδ (i : ι) : S.val.toRingHom (δ i) ≠ 0 := by
    change S.val.toRingHom ((P i).submatrix (rows i) (columns i)).det ≠ 0
    rw [RingHom.map_det]
    exact hdet i
  let selected : Finset S := Finset.univ.image δ
  have hselected : ∀ a ∈ selected, S.val.toRingHom a ≠ 0 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hδ i
  obtain ⟨bad, hbad⟩ := finite_type_spreads S.val.toRingHom selected hselected
  refine ⟨S, inferInstance, fun x hx => Algebra.subset_adjoin (Finset.mem_union_left _ hx),
    P, fun _ => rfl, bad, fun p hp L _ _ _ => ?_⟩
  obtain ⟨ρ, hρ⟩ := hbad p hp L
  refine ⟨ρ, fun i => ?_⟩
  exact rank_map_of_witness (P i) (M i).rank (rows i) (columns i) (Q' i) (hfactor i) ρ
    (hρ (δ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

section ParameterLocalization

variable {A B σ : Type*} [CommRing A] [CommRing B]

def parameterPartial [DecidableEq σ] (d : MvPolynomial σ A) (i : σ) :
    Derivation ℤ (Localization.Away d) (Localization.Away d) :=
  localizedDerivation (Submonoid.powers d) (pderivInt i)

@[simp] theorem parameterPartial_algebraMap [DecidableEq σ] (d : MvPolynomial σ A) (i : σ)
    (p : MvPolynomial σ A) :
    parameterPartial d i (algebraMap (MvPolynomial σ A) (Localization.Away d) p) =
      algebraMap (MvPolynomial σ A) (Localization.Away d) (pderiv i p) := by
  unfold parameterPartial
  rw [localizedDerivation_algebraMap, pderivInt_apply]

def coefficientOpenMap (θ : A →+* B) (d : MvPolynomial σ A) (e : MvPolynomial σ B)
    (h : MvPolynomial.map θ d = e) : Localization.Away d →+* Localization.Away e :=
  IsLocalization.Away.lift d
    (g := (algebraMap (MvPolynomial σ B) (Localization.Away e)).comp (MvPolynomial.map θ))
    (by
      change IsUnit (algebraMap (MvPolynomial σ B) (Localization.Away e) (MvPolynomial.map θ d))
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit e)

@[simp] theorem coefficientOpenMap_algebraMap (θ : A →+* B) (d : MvPolynomial σ A)
    (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e) (p : MvPolynomial σ A) :
    coefficientOpenMap θ d e h (algebraMap (MvPolynomial σ A) (Localization.Away d) p) =
      algebraMap (MvPolynomial σ B) (Localization.Away e) (MvPolynomial.map θ p) :=
  IsLocalization.Away.lift_eq d _ p

theorem coefficientOpenMap_injective (θ : A →+* B) (hθ : Function.Injective θ)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e) :
    Function.Injective (coefficientOpenMap θ d e h) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d)
    (coefficientOpenMap θ d e h)).mpr
  intro a b
  constructor
  · exact congrArg (coefficientOpenMap θ d e h)
  · intro hab
    rw [coefficientOpenMap_algebraMap, coefficientOpenMap_algebraMap] at hab
    obtain ⟨r, hr⟩ := IsLocalization.Away.exists_of_eq e hab
    apply (IsLocalization.eq_iff_exists (Submonoid.powers d) (Localization.Away d)).mpr
    refine ⟨⟨d ^ r, ⟨r, rfl⟩⟩, ?_⟩
    apply MvPolynomial.map_injective θ hθ
    simpa only [map_mul, map_pow, h] using hr

theorem coefficientOpenMap_partial [DecidableEq σ] (θ : A →+* B)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (i : σ) (z : Localization.Away d) :
    parameterPartial e i (coefficientOpenMap θ d e h z) =
      coefficientOpenMap θ d e h (parameterPartial d i z) := by
  apply derivation_commutes_of_algebraMap (Submonoid.powers d)
    (parameterPartial d i) (parameterPartial e i) (coefficientOpenMap θ d e h) _ z
  intro p
  rw [coefficientOpenMap_algebraMap, parameterPartial_algebraMap,
    parameterPartial_algebraMap, coefficientOpenMap_algebraMap, pderiv_map]

theorem coefficientOpenMap_fraction (θ : A →+* B) (d : MvPolynomial σ A)
    (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (p : MvPolynomial σ A) (r : ℕ) :
    coefficientOpenMap θ d e h
        (IsLocalization.mk' (Localization.Away d) p
          (⟨d ^ r, ⟨r, rfl⟩⟩ : Submonoid.powers d)) *
        (algebraMap (MvPolynomial σ B) (Localization.Away e) e) ^ r =
      algebraMap (MvPolynomial σ B) (Localization.Away e) (MvPolynomial.map θ p) := by
  have hs := congrArg (coefficientOpenMap θ d e h)
    (IsLocalization.mk'_spec (Localization.Away d) p (⟨d ^ r, ⟨r, rfl⟩⟩ : Submonoid.powers d))
  simpa only [map_mul, coefficientOpenMap_algebraMap, map_pow, h] using hs

theorem connection_identity_descends [DecidableEq σ] {n s : Type*} [Fintype n] [Fintype s]
    (θ : A →+* B) (hθ : Function.Injective θ)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (i : σ) (P : Matrix n s (Localization.Away d))
    (U : Matrix n n (Localization.Away d)) (V : Matrix s s (Localization.Away d))
    (hid : (P.map (coefficientOpenMap θ d e h)).map (parameterPartial e i) =
      P.map (coefficientOpenMap θ d e h) * V.map (coefficientOpenMap θ d e h) -
        U.map (coefficientOpenMap θ d e h) * P.map (coefficientOpenMap θ d e h)) :
    P.map (parameterPartial d i) = P * V - U * P := by
  classical
  ext a b
  apply coefficientOpenMap_injective θ hθ d e h
  have he := congrArg (fun M : Matrix n s (Localization.Away e) => M a b) hid
  change parameterPartial e i (coefficientOpenMap θ d e h (P a b)) =
    (∑ j, coefficientOpenMap θ d e h (P a j) * coefficientOpenMap θ d e h (V j b)) -
      (∑ j, coefficientOpenMap θ d e h (U a j) * coefficientOpenMap θ d e h (P j b)) at he
  simpa only [coefficientOpenMap_partial, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
    map_sub, map_sum, map_mul] using he

theorem connection_identity_map [DecidableEq σ] {n s : Type*} [Fintype n] [Fintype s]
    (θ : A →+* B) (d : MvPolynomial σ A) (e : MvPolynomial σ B)
    (h : MvPolynomial.map θ d = e) (i : σ) (P : Matrix n s (Localization.Away d))
    (U : Matrix n n (Localization.Away d)) (V : Matrix s s (Localization.Away d))
    (hid : P.map (parameterPartial d i) = P * V - U * P) :
    (P.map (coefficientOpenMap θ d e h)).map (parameterPartial e i) =
      P.map (coefficientOpenMap θ d e h) * V.map (coefficientOpenMap θ d e h) -
        U.map (coefficientOpenMap θ d e h) * P.map (coefficientOpenMap θ d e h) := by
  classical
  ext a b
  have he := congrArg (fun M : Matrix n s (Localization.Away d) =>
    coefficientOpenMap θ d e h (M a b)) hid
  simpa only [coefficientOpenMap_partial, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
    map_sub, map_sum, map_mul] using he

def integerEvaluation (A : Type*) [CommRing A] (t : σ → ℤ) : MvPolynomial σ A →+* A :=
  eval (fun i => (t i : A))

theorem integerEvaluation_map (θ : A →+* B) (t : σ → ℤ) (p : MvPolynomial σ A) :
    integerEvaluation B t (MvPolynomial.map θ p) = θ (integerEvaluation A t p) := by
  have hc : (⇑θ ∘ fun i => (t i : A)) = (fun i => (t i : B)) := funext fun i => by simp
  rw [integerEvaluation, integerEvaluation, ← hc, ← MvPolynomial.map_eval]

def localizedIntegerEvaluation (d : MvPolynomial σ A) (t : σ → ℤ)
    (hd : integerEvaluation A t d = 1) : Localization.Away d →+* A :=
  IsLocalization.Away.lift d (g := integerEvaluation A t) (by rw [hd]; exact isUnit_one)

@[simp] theorem localizedIntegerEvaluation_algebraMap (d : MvPolynomial σ A) (t : σ → ℤ)
    (hd : integerEvaluation A t d = 1) (p : MvPolynomial σ A) :
    localizedIntegerEvaluation d t hd
      (algebraMap (MvPolynomial σ A) (Localization.Away d) p) = integerEvaluation A t p :=
  IsLocalization.Away.lift_eq d _ p

theorem integerEvaluation_eq_one_of_map (θ : A →+* B) (hθ : Function.Injective θ)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (t : σ → ℤ) (he : integerEvaluation B t e = 1) : integerEvaluation A t d = 1 := by
  apply hθ
  rw [← integerEvaluation_map θ t d, h, he, map_one]

theorem coefficientOpenMap_integerEvaluation (θ : A →+* B)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (t : σ → ℤ) (hd : integerEvaluation A t d = 1) (he : integerEvaluation B t e = 1)
    (z : Localization.Away d) :
    localizedIntegerEvaluation e t he (coefficientOpenMap θ d e h z) =
      θ (localizedIntegerEvaluation d t hd z) := by
  have hhom : (localizedIntegerEvaluation e t he).comp (coefficientOpenMap θ d e h) =
      θ.comp (localizedIntegerEvaluation d t hd) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro p
    change localizedIntegerEvaluation e t he
      (coefficientOpenMap θ d e h (algebraMap (MvPolynomial σ A) (Localization.Away d) p)) =
        θ (localizedIntegerEvaluation d t hd
          (algebraMap (MvPolynomial σ A) (Localization.Away d) p))
    rw [coefficientOpenMap_algebraMap, localizedIntegerEvaluation_algebraMap,
      localizedIntegerEvaluation_algebraMap, integerEvaluation_map]
  exact RingHom.congr_fun hhom z

theorem integerEvaluation_matrix_identify {m n : Type*}
    (θ : A →+* B) (hθ : Function.Injective θ)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (t : σ → ℤ) (hd : integerEvaluation A t d = 1) (he : integerEvaluation B t e = 1)
    (P : Matrix m n (Localization.Away d)) (Q : Matrix m n A)
    (hq : Q.map θ = (P.map (coefficientOpenMap θ d e h)).map (localizedIntegerEvaluation e t he)) :
    P.map (localizedIntegerEvaluation d t hd) = Q := by
  ext a b
  apply hθ
  have hentry := congrArg (fun M : Matrix m n B => M a b) hq
  simp only [Matrix.map_apply] at hentry
  rw [coefficientOpenMap_integerEvaluation] at hentry
  change θ (localizedIntegerEvaluation d t hd (P a b)) = θ (Q a b)
  exact hentry.symm

def openEquation {A : Type*} [CommRing A] (d : MvPolynomial (Fin 44) A) :
    MvPolynomial (Fin 4) (Localization.Away d) :=
  MvPolynomial.map (algebraMap (MvPolynomial (Fin 44) A) (Localization.Away d)) (universalH A)

theorem openEquation_map (θ : A →+* B) (d : MvPolynomial (Fin 44) A)
    (e : MvPolynomial (Fin 44) B) (h : MvPolynomial.map θ d = e) :
    MvPolynomial.map (coefficientOpenMap θ d e h) (openEquation d) = openEquation e := by
  have he : (coefficientOpenMap θ d e h).comp
      (algebraMap (MvPolynomial (Fin 44) A) (Localization.Away d)) =
      (algebraMap (MvPolynomial (Fin 44) B) (Localization.Away e)).comp (MvPolynomial.map θ) := by
    apply RingHom.ext
    intro p
    exact coefficientOpenMap_algebraMap θ d e h p
  change MvPolynomial.map (coefficientOpenMap θ d e h)
    (MvPolynomial.map (algebraMap (MvPolynomial (Fin 44) A) (Localization.Away d)) (universalH A)) =
      MvPolynomial.map (algebraMap (MvPolynomial (Fin 44) B) (Localization.Away e)) (universalH B)
  rw [MvPolynomial.map_map, he, ← MvPolynomial.map_map, universalH_map_constants]

theorem openEquation_velocity (d : MvPolynomial (Fin 44) A) (e : Fin 44) :
    coefficientDerivation (parameterPartial d e) (openEquation d) =
      mon (Localization.Away d) (E44 e) := by
  classical
  simp only [openEquation, universalH, map_sum, map_monomial, coefficientDerivation_monomial,
    parameterPartial_algebraMap]
  rw [Finset.sum_eq_single e]
  · rw [pderiv_X_self, map_one]; rfl
  · intro j _ hje; rw [pderiv_X_of_ne hje, map_zero, map_zero]
  · simp

theorem open_frame_connection_map (θ : A →+* B) (d : MvPolynomial (Fin 44) A)
    (e : MvPolynomial (Fin 44) B) (h : MvPolynomial.map θ d = e) (a : Fin 44)
    (U : Matrix Label Label (Localization.Away d))
    (w : Label → RelationWitness (Localization.Away d))
    (hw : ∀ j, relationMap (openEquation d) (w j) =
      connectionDefect (parameterPartial d a) (openEquation d) U j) :
    ∀ v : Label → Localization.Away e,
      vectorRealize (openEquation e)
        (fun i => parameterPartial e a (v i) + (U.map (coefficientOpenMap θ d e h)).mulVec v i) =
      connection (parameterPartial e a) (openEquation e) (vectorRealize (openEquation e) v) := by
  rw [← openEquation_map θ d e h]
  exact frame_connection_map (coefficientOpenMap θ d e h)
    (parameterPartial d a) (parameterPartial e a) (coefficientOpenMap_partial θ d e h a)
    (openEquation d) U w hw

end ParameterLocalization

section OpenDataLift

variable {K σ ι : Type*} [Field K] [CharZero K] [Fintype ι]

def openDataConstants (d : MvPolynomial σ K) (x : ι → Localization.Away d) : Finset K := by
  classical
  exact d.coeffs ∪ Finset.univ.biUnion fun i => (IsLocalization.Away.sec d (x i)).1.coeffs

omit [CharZero K] in
theorem polynomial_lift (S : Subalgebra ℤ K) (p : MvPolynomial σ K)
    (h : ∀ c ∈ p.coeffs, c ∈ S) :
    ∃ q : MvPolynomial σ S, MvPolynomial.map S.val.toRingHom q = p := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  exact ⟨⟨c, h c hc⟩, rfl⟩

theorem openData_lift (S : Subalgebra ℤ K) (d : MvPolynomial σ K)
    (x : ι → Localization.Away d) (h : ∀ c ∈ openDataConstants d x, c ∈ S) :
    ∃ (dS : MvPolynomial σ S) (hdS : MvPolynomial.map S.val.toRingHom dS = d)
      (y : ι → Localization.Away dS),
      ∀ i, coefficientOpenMap S.val.toRingHom dS d hdS (y i) = x i := by
  classical
  obtain ⟨dS, hdS⟩ := polynomial_lift S d (fun c hc => h c (Finset.mem_union_left _ hc))
  have hn (i : ι) : ∃ p : MvPolynomial σ S,
      MvPolynomial.map S.val.toRingHom p = (IsLocalization.Away.sec d (x i)).1 := by
    apply polynomial_lift
    intro c hc
    exact h c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩))
  choose p hp using hn
  let y : ι → Localization.Away dS := fun i =>
    IsLocalization.mk' (Localization.Away dS) (p i)
      (⟨dS ^ (IsLocalization.Away.sec d (x i)).2, ⟨(IsLocalization.Away.sec d (x i)).2, rfl⟩⟩ :
        Submonoid.powers dS)
  refine ⟨dS, hdS, y, fun i => ?_⟩
  apply ((IsLocalization.Away.algebraMap_isUnit d).pow
    (IsLocalization.Away.sec d (x i)).2).mul_right_cancel
  calc
    _ = algebraMap (MvPolynomial σ K) (Localization.Away d)
        (MvPolynomial.map S.val.toRingHom (p i)) :=
      coefficientOpenMap_fraction S.val.toRingHom dS d hdS (p i) _
    _ = algebraMap (MvPolynomial σ K) (Localization.Away d)
        (IsLocalization.Away.sec d (x i)).1 := by rw [hp]
    _ = _ := by simpa only [map_pow] using (IsLocalization.Away.sec_spec d (x i)).symm

theorem finite_connection_model {s κ m n : Type*} [Fintype s] [Fintype κ] [Fintype m] [Fintype n]
    (d : MvPolynomial (Fin 44) K) (P : Matrix Label s (Localization.Away d))
    (B : Fin 44 → Matrix Label Label (Localization.Away d))
    (C : Fin 44 → Matrix s s (Localization.Away d))
    (hP : ∀ e, P.map (parameterPartial d e) = P * C e - B e * P)
    (hB : ∀ e v, vectorRealize (openEquation d)
      (fun i => parameterPartial d e (v i) + (B e).mulVec v i) =
        connection (parameterPartial d e) (openEquation d) (vectorRealize (openEquation d) v))
    (M : κ → Matrix m n K) :
    ∃ S : Subalgebra ℤ K, Algebra.FiniteType ℤ S ∧
      ∃ (dS : MvPolynomial (Fin 44) S) (hdS : MvPolynomial.map S.val.toRingHom dS = d)
        (PS : Matrix Label s (Localization.Away dS))
        (BS : Fin 44 → Matrix Label Label (Localization.Away dS))
        (CS : Fin 44 → Matrix s s (Localization.Away dS)),
        PS.map (coefficientOpenMap S.val.toRingHom dS d hdS) = P ∧
        (∀ e, (BS e).map (coefficientOpenMap S.val.toRingHom dS d hdS) = B e) ∧
        (∀ e, (CS e).map (coefficientOpenMap S.val.toRingHom dS d hdS) = C e) ∧
        (∀ e, PS.map (parameterPartial dS e) = PS * CS e - BS e * PS) ∧
        ∃ wS : Fin 44 × Label → RelationWitness (Localization.Away dS),
          (∀ e j, relationMap (openEquation dS) (wS (e, j)) =
            connectionDefect (parameterPartial dS e) (openEquation dS) (BS e) j) ∧
          ∃ Q : κ → Matrix m n S,
            (∀ i, (Q i).map S.val.toRingHom = M i) ∧
            ∃ bad : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ bad →
              ∀ (L : Type*) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
                ∃ ρ : S →+* L, ∀ i, ((Q i).map ρ).rank = (M i).rank := by
  classical
  choose certificate hcertificate using fun e => exists_frame_connection_certificates
    (parameterPartial d e) (openEquation d) (B e) (hB e)
  let witnesses : Fin 44 × Label → RelationWitness (Localization.Away d) :=
    fun q => certificate q.1 q.2
  let certificateValues := relationFamilyCoefficients witnesses
  let Index := (Label × s) ⊕ ((Fin 44 × Label × Label) ⊕
    ((Fin 44 × s × s) ⊕ certificateValues))
  let values : Index → Localization.Away d := fun q => match q with
    | .inl (i, j) => P i j
    | .inr (.inl (e, i, j)) => B e i j
    | .inr (.inr (.inl (e, i, j))) => C e i j
    | .inr (.inr (.inr c)) => c.val
  obtain ⟨S, hfinite, hconstants, Q, hQ, bad, hbad⟩ :=
    finite_matrices_spread M (openDataConstants d values)
  obtain ⟨dS, hdS, y, hy⟩ := openData_lift S d values hconstants
  let φ := coefficientOpenMap S.val.toRingHom dS d hdS
  let PS : Matrix Label s (Localization.Away dS) := fun i j => y (.inl (i, j))
  let BS : Fin 44 → Matrix Label Label (Localization.Away dS) :=
    fun e i j => y (.inr (.inl (e, i, j)))
  let CS : Fin 44 → Matrix s s (Localization.Away dS) :=
    fun e i j => y (.inr (.inr (.inl (e, i, j))))
  have hPS : PS.map φ = P := by ext i j; exact hy (.inl (i, j))
  have hBS (e : Fin 44) : (BS e).map φ = B e := by ext i j; exact hy (.inr (.inl (e, i, j)))
  have hCS (e : Fin 44) : (CS e).map φ = C e := by ext i j; exact hy (.inr (.inr (.inl (e, i, j))))
  have hmodeled (e : Fin 44) : PS.map (parameterPartial dS e) = PS * CS e - BS e * PS := by
    apply connection_identity_descends S.val.toRingHom Subtype.val_injective
      dS d hdS e PS (BS e) (CS e)
    change (PS.map φ).map (parameterPartial d e) =
      PS.map φ * (CS e).map φ - (BS e).map φ * PS.map φ
    rw [hPS, hBS, hCS]
    exact hP e
  have hc : ∀ c ∈ relationFamilyCoefficients witnesses, c ∈ Set.range φ := fun c hc =>
    ⟨y (.inr (.inr (.inr ⟨c, hc⟩))), hy (.inr (.inr (.inr ⟨c, hc⟩)))⟩
  obtain ⟨wS, hwS⟩ := relationFamily_lift φ witnesses hc
  have hcert (e : Fin 44) (j : Label) :
      relationMap (openEquation dS) (wS (e, j)) =
        connectionDefect (parameterPartial dS e) (openEquation dS) (BS e) j := by
    apply relationWitness_descends φ
      (coefficientOpenMap_injective S.val.toRingHom Subtype.val_injective dS d hdS)
      (openEquation dS) (openEquation d) (openEquation_map S.val.toRingHom dS d hdS)
      (wS (e, j)) (witnesses (e, j)) (hwS (e, j))
      (connectionDefect (parameterPartial dS e) (openEquation dS) (BS e) j)
      (connectionDefect (parameterPartial d e) (openEquation d) (B e) j) _ (hcertificate e j)
    rw [connectionDefect_map φ (parameterPartial dS e) (parameterPartial d e)
      (coefficientOpenMap_partial S.val.toRingHom dS d hdS e), openEquation_map, hBS]
  exact ⟨S, hfinite, dS, hdS, PS, BS, CS, hPS, hBS, hCS, hmodeled, wS, hcert, Q, hQ, bad, hbad⟩

end OpenDataLift
end ArithmeticSpreading

section PrimeSpecializationAndAssembly

private theorem exists_good_prime (bad : Finset Nat.Primes) (a : ℕ) (ha : a.Coprime 6) :
    ∃ p : Nat.Primes, p ∉ bad ∧ 6 < (p : ℕ) ∧ (p : ℕ) ≡ a [MOD 6] := by
  classical
  obtain ⟨p, hp, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max 6 (bad.sup fun q => (q : ℕ))) (by decide : 6 ≠ 0) ha
  have hnot : (⟨p, hprime⟩ : Nat.Primes) ∉ bad := by
    intro hin
    have hle : p ≤ bad.sup (fun q => (q : ℕ)) :=
      Finset.le_sup (f := fun q : Nat.Primes => (q : ℕ)) hin
    exact (not_le_of_gt hp) (hle.trans (le_max_right _ _))
  exact ⟨⟨p, hprime⟩, hnot, (le_max_left _ _).trans_lt hp, hmod⟩

private theorem six_neZero (R : Type*) [Semiring R] (p : ℕ) [CharP R p] (hp : 6 < p) :
    NeZero (6 : R) := by
  constructor
  intro h
  have hdiv : p ∣ 6 := (CharP.cast_eq_zero_iff R p 6).mp h
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide : 0 < 6) hdiv)

private def fermatMap {K : Type*} [Field K] (d : MvPolynomial (Fin 44) K)
    (hd : integerEvaluation K fermatPoint d = 1) : Localization.Away d →+* K :=
  localizedIntegerEvaluation d fermatPoint hd

private theorem fermatMap_equation {K : Type*} [Field K] (d : MvPolynomial (Fin 44) K)
    (hd : integerEvaluation K fermatPoint d = 1) :
    MvPolynomial.map (fermatMap d hd) (openEquation d) = fermatH K := by
  have he : (fermatMap d hd).comp
      (algebraMap (MvPolynomial (Fin 44) K) (Localization.Away d)) =
      integerEvaluation K fermatPoint := by
    apply RingHom.ext
    intro p
    exact localizedIntegerEvaluation_algebraMap d fermatPoint hd p
  rw [openEquation, MvPolynomial.map_map, he]
  exact map_universalH_fermat K

private theorem localization_charP {K : Type*} [Field K] (d : MvPolynomial (Fin 44) K)
    (hd : integerEvaluation K fermatPoint d = 1) (p : ℕ) [CharP K p] :
    CharP (Localization.Away d) p := by
  have : Nontrivial (Localization.Away d) := ⟨⟨0, 1, fun h => zero_ne_one (by
    simpa only [map_zero, map_one] using congrArg (fermatMap d hd) h)⟩⟩
  exact charP_of_injective_algebraMap (algebraMap K (Localization.Away d)).injective p

private def atFermat {R K : Type*} [CommRing R] [Field K]
    (H : MvPolynomial (Fin 4) R) (ρ : R →+* K) (hH : MvPolynomial.map ρ H = fermatH K) :
    Symbols R H →ₛₗ[ρ] Symbols K (fermatH K) :=
  (Submodule.quotEquivOfEq (relations K _) (relations K _)
    (congrArg (relations K) hH)).toLinearMap.comp (specialize ρ H)

private theorem atFermat_symbol {R K : Type*} [CommRing R] [Field K]
    (H : MvPolynomial (Fin 4) R) (ρ : R →+* K) (hH : MvPolynomial.map ρ H = fermatH K)
    (k : ℕ) (P : MvPolynomial (Fin 4) R) :
    atFermat H ρ hH (symbol R H k P) = symbol K (fermatH K) k (MvPolynomial.map ρ P) := by
  unfold atFermat
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, specialize_symbol]
  exact Submodule.quotEquivOfEq_mk (relations K _) (relations K _)
    (congrArg (relations K) hH) (Finsupp.single k (MvPolynomial.map ρ P))

private theorem atFermat_basisSymbol {R K : Type*} [CommRing R] [Field K]
    (H : MvPolynomial (Fin 4) R) (ρ : R →+* K) (hH : MvPolynomial.map ρ H = fermatH K)
    (s : Label) :
    atFermat H ρ hH (basisSymbol H s) = basisSymbol (fermatH K) s := by
  rw [basisSymbol, atFermat_symbol, mon_map, basisSymbol]

private theorem atFermat_coordinates {R K : Type*} [CommRing R] [Field K] [NeZero (6 : K)]
    (H : MvPolynomial (Fin 4) R) (ρ : R →+* K) (hH : MvPolynomial.map ρ H = fermatH K)
    (v : Label → R) (u : Label) :
    normalForm K u (atFermat H ρ hH (vectorRealize H v)) = ρ (v u) := by
  classical
  rw [vectorRealize_apply]
  simp only [map_sum, map_smulₛₗ, atFermat_basisSymbol, normalForm_basisSymbol,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private theorem vectorRealize_iterate {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 4) R) (B : Matrix Label Label R)
    (hB : ∀ v, vectorRealize H (matrixConnection D B v) = connection D H (vectorRealize H v))
    (n : ℕ) (v : Label → R) :
    vectorRealize H ((matrixConnection D B)^[n] v) = (connection D H)^[n] (vectorRealize H v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hB, ih, Function.iterate_succ_apply']

private theorem iterate_basis_coordinate {K : Type*} [Field K] [NeZero (6 : K)]
    (p : ℕ) [Fact p.Prime] [NeZero (6 : ZMod p)] (ι : ZMod p →+* K)
    (d : MvPolynomial (Fin 44) K) (ρ : Localization.Away d →+* K)
    (hH : MvPolynomial.map ρ (openEquation d) = fermatH K)
    (m : Fin 36) (s u : Label) :
    normalForm K u (atFermat (openEquation d) ρ hH
      ((connection (parameterPartial d (tangentIdx m)) (openEquation d))^[p]
        (basisSymbol (openEquation d) s))) = pcurvMatrix ι m u s := by
  have hvel : coefficientDerivation (parameterPartial d (tangentIdx m)) (openEquation d) =
      mon (Localization.Away d) (E36 m) := by
    rw [openEquation_velocity, E44_tangentIdx]
  rw [basisSymbol, connection_iterate_monomial _ _ (E36 m) hvel (labelPole s) (labelTuple s) p,
    map_smulₛₗ, atFermat_symbol, mon_map]
  simp only [map_pow, map_neg, map_one]
  exact normalForm_pcurv_monomial K ι m u s (labelPole s + p)

private theorem primeMatrix_atFermat {K : Type*} [Field K] [NeZero (6 : K)]
    (p : ℕ) [Fact p.Prime] [NeZero (6 : ZMod p)] (ι : ZMod p →+* K)
    (d : MvPolynomial (Fin 44) K) [CharP (Localization.Away d) p]
    (ρ : Localization.Away d →+* K)
    (hH : MvPolynomial.map ρ (openEquation d) = fermatH K)
    (m : Fin 36) (B : Matrix Label Label (Localization.Away d))
    (hB : ∀ v, vectorRealize (openEquation d)
      (matrixConnection (parameterPartial d (tangentIdx m)) B v) =
        connection (parameterPartial d (tangentIdx m)) (openEquation d)
          (vectorRealize (openEquation d) v))
    (hD : ∀ a, (parameterPartial d (tangentIdx m))^[p] a = 0) :
    (primeMatrix (parameterPartial d (tangentIdx m)) B p (Fact.out : p.Prime) hD).map ρ =
      pcurvMatrix ι m := by
  classical
  ext u s
  change ρ (primeMatrix (parameterPartial d (tangentIdx m)) B p (Fact.out : p.Prime) hD u s) = _
  have hsingle : vectorRealize (openEquation d)
      (Pi.single (M := fun _ => Localization.Away d) s 1) =
      basisSymbol (openEquation d) s := by
    rw [vectorRealize_apply, Finset.sum_eq_single s]
    · simp
    · intro b _ hne; simp [Pi.single_eq_of_ne hne]
    · simp
  calc
    _ = normalForm K u (atFermat (openEquation d) ρ hH
        (vectorRealize (openEquation d)
          ((primeMatrix (parameterPartial d (tangentIdx m)) B p (Fact.out : p.Prime) hD).mulVec
            (Pi.single (M := fun _ => Localization.Away d) s 1)))) := by
      rw [atFermat_coordinates, Matrix.mulVec_single_one]
      rfl
    _ = normalForm K u (atFermat (openEquation d) ρ hH
        ((connection (parameterPartial d (tangentIdx m)) (openEquation d))^[p]
          (basisSymbol (openEquation d) s))) := by
      rw [primeMatrix_mulVec, vectorRealize_iterate _ _ B hB, hsingle]
    _ = _ := iterate_basis_coordinate p ι d ρ hH m s u

private theorem model_prime_stable {A K s : Type*}
    [CommRing A] [Field K] [Fintype s] [NeZero (6 : K)]
    (p : ℕ) [Fact p.Prime] [CharP K p] [NeZero (6 : ZMod p)]
    (ι : ZMod p →+* K) (θ : A →+* K)
    (d : MvPolynomial (Fin 44) A) (hd : integerEvaluation A fermatPoint d = 1)
    (P : Matrix Label s (Localization.Away d))
    (B : Fin 44 → Matrix Label Label (Localization.Away d))
    (C : Fin 44 → Matrix s s (Localization.Away d))
    (hP : ∀ e, P.map (parameterPartial d e) = P * C e - B e * P)
    (w : Fin 44 × Label → RelationWitness (Localization.Away d))
    (hw : ∀ e j, relationMap (openEquation d) (w (e, j)) =
      connectionDefect (parameterPartial d e) (openEquation d) (B e) j)
    (m : Fin 36) (v : Label → K)
    (hv : v ∈ LinearMap.range
      ((P.map (localizedIntegerEvaluation d fermatPoint hd)).map θ).mulVecLin) :
    (pcurvMatrix ι m).mulVec v ∈ LinearMap.range
      ((P.map (localizedIntegerEvaluation d fermatPoint hd)).map θ).mulVecLin := by
  classical
  let dK := MvPolynomial.map θ d
  have hdK : integerEvaluation K fermatPoint dK = 1 := by
    rw [integerEvaluation_map, hd, map_one]
  let φ := coefficientOpenMap θ d dK rfl
  let ε := fermatMap dK hdK
  have : CharP (Localization.Away dK) p := localization_charP dK hdK p
  have hpoint : (P.map φ).map ε =
      (P.map (localizedIntegerEvaluation d fermatPoint hd)).map θ := by
    ext i j
    exact coefficientOpenMap_integerEvaluation θ d dK rfl fermatPoint hd hdK (P i j)
  have hB' := open_frame_connection_map θ d dK rfl (tangentIdx m)
    (B (tangentIdx m)) (fun j => w (tangentIdx m, j)) (hw (tangentIdx m))
  have hP' := connection_identity_map θ d dK rfl (tangentIdx m)
    P (B (tangentIdx m)) (C (tangentIdx m)) (hP (tangentIdx m))
  have hD : ∀ a, (parameterPartial dK (tangentIdx m))^[p] a = 0 :=
    localizedPartial_prime_zero (Submonoid.powers dK) (tangentIdx m)
      (parameterPartial dK (tangentIdx m)) (parameterPartial_algebraMap dK (tangentIdx m))
      p (Fact.out : p.Prime)
  have hv' : v ∈ LinearMap.range ((P.map φ).map ε).mulVecLin := by rw [hpoint]; exact hv
  have h := primeMatrix_specialized_range_stable (parameterPartial dK (tangentIdx m))
    ((B (tangentIdx m)).map φ) (P.map φ)
    (matrixConnection_range_stable _ _ _ ((C (tangentIdx m)).map φ) hP')
    p (Fact.out : p.Prime) hD ε v hv'
  rw [primeMatrix_atFermat p ι dK ε (fermatMap_equation dK hdK) m
    ((B (tangentIdx m)).map φ) hB' hD, hpoint] at h
  exact h

private theorem rank_specialization_le {n s : Type*} [Fintype n] [Fintype s]
    (P : Matrix n s OpenCoefficients)
    (B : Fin 44 → Matrix n n OpenCoefficients)
    (C : Fin 44 → Matrix s s OpenCoefficients)
    (h : ∀ e, P.map (openPartial e) = P * C e - B e * P)
    {L₁ L₂ : Type*} [Field L₁] [Field L₂]
    (ρ : OpenCoefficients →+* L₁) (τ : OpenCoefficients →+* L₂) :
    (P.map ρ).rank ≤ (P.map τ).rank := by
  classical
  obtain ⟨I, J, _, hdet, _⟩ := exists_rank_witness (P.map ρ)
  apply rank_specialize_ge P (P.map ρ).rank
    (minorIdeal_eq_top openPartial differential_ideal_eq_top P B C h (P.map ρ).rank ⟨I, J, ?_⟩) τ
  intro hz
  apply hdet
  have hd : ((P.map ρ).submatrix I J).det = ρ (P.submatrix I J).det :=
    (ρ.map_det (P.submatrix I J)).symm
  rw [hd, hz, map_zero]

private theorem rank_fermat_eq_generic {n s : Type*} [Fintype n] [Fintype s]
    (P : Matrix n s OpenCoefficients)
    (B : Fin 44 → Matrix n n OpenCoefficients)
    (C : Fin 44 → Matrix s s OpenCoefficients)
    (h : ∀ e, P.map (openPartial e) = P * C e - B e * P) :
    (P.map fermatEvaluation).rank = (P.map toGeneric).rank :=
  le_antisymm
    (rank_specialization_le P B C h fermatEvaluation toGeneric.toRingHom)
    (rank_specialization_le P B C h toGeneric.toRingHom fermatEvaluation)

private theorem exists_regularFrameKernel_generators_with_rank :
    ∃ (s : ℕ) (P : Matrix Label (Fin s) OpenCoefficients)
      (C : Fin 44 → Matrix (Fin s) (Fin s) OpenCoefficients),
      LinearMap.range P.mulVecLin = regularFrameKernel ∧
      LinearMap.range (P.map toGeneric).mulVecLin = genericFrameKernel ∧
      (∀ e, P.map (openPartial e) = P * C e - regularConnection e * P) ∧
      (P.map fermatEvaluation).rank = Module.finrank GenericField genericFrameKernel := by
  have : IsNoetherianRing OpenCoefficients :=
    IsLocalization.isNoetherianRing (Submonoid.powers denominator) OpenCoefficients inferInstance
  obtain ⟨s, P, C, hP, hC⟩ :=
    exists_noetherian_generator_connections openPartial regularConnection
      regularFrameKernel regularFrameKernel_stable
  have hgen : LinearMap.range (P.map toGeneric).mulVecLin = genericFrameKernel :=
    mapped_generator_range genericFrameKernel P hP
  refine ⟨s, P, C, hP, hgen, hC, ?_⟩
  calc
    (P.map fermatEvaluation).rank = (P.map toGeneric).rank :=
      rank_fermat_eq_generic P regularConnection C hC
    _ = Module.finrank GenericField genericFrameKernel := by
      change Module.finrank GenericField (LinearMap.range (P.map toGeneric).mulVecLin) = _
      rw [hgen]

private theorem rankProfileMatrices_of_injective_model {A B s : Type*} [CommRing A] [CommRing B]
    (θ : A →+* B) (hθ : Function.Injective θ)
    (Q : Fin 3 → Matrix Label s A) (P : Matrix Label s B)
    (hQ : ∀ i, (Q i).map θ = rankProfileMatrices P i) :
    Q = rankProfileMatrices (Q 0) := by
  have hzero : (Q 0).map θ = P := by simpa [rankProfileMatrices] using hQ 0
  funext i
  have he : (Q i).map θ = (rankProfileMatrices (Q 0) i).map θ := by
    rw [hQ i, rankProfileMatrices_map, hzero]
  ext u j
  exact hθ (congrArg (fun M : Matrix Label s B => M u j) he)

private theorem parameterPartial_denominator_eq (e : Fin 44) (x : OpenCoefficients) :
    parameterPartial denominator e x = openPartial e x :=
  derivation_commutes_of_algebraMap (Submonoid.powers denominator)
    (openPartial e) (parameterPartial denominator e) (RingHom.id _)
    (fun p => by
      change parameterPartial denominator e (toOpen p) = openPartial e (toOpen p)
      rw [parameterPartial_algebraMap, openPartial_toOpen]) x

private theorem connection_congr_deriv {R : Type*} [CommRing R] [Algebra ℤ R]
    (D₁ D₂ : Derivation ℤ R R) (hD : ∀ a, D₁ a = D₂ a)
    (H : MvPolynomial (Fin 4) R) (x : Symbols R H) :
    connection D₁ H x = connection D₂ H x := by
  have hcoeff : ∀ P : MvPolynomial (Fin 4) R,
      coefficientDerivation D₁ P = coefficientDerivation D₂ P := fun P => by
    ext m; simp only [coefficientDerivation_coeff, hD]
  refine Submodule.Quotient.induction_on _ x fun p => ?_
  induction p using Finsupp.induction_linear with
  | zero =>
    change connection D₁ H 0 = connection D₂ H 0
    rw [map_zero, map_zero]
  | add p q hp hq =>
    change connection D₁ H (Submodule.Quotient.mk p + Submodule.Quotient.mk q) =
      connection D₂ H (Submodule.Quotient.mk p + Submodule.Quotient.mk q)
    rw [map_add, map_add, hp, hq]
  | single k P =>
    change connection D₁ H (symbol R H k P) = connection D₂ H (symbol R H k P)
    rw [connection_symbol, connection_symbol, hcoeff P, hcoeff H]

/-- **Generic Frame Kernel Dichotomy:** `FptSymbols.genericFrameKernel` is either `⊥` or `⊤`
in the 48-dimensional generic twisted de Rham frame `Label → GenericField`. -/
theorem genericFrameKernel_eq_bot_or_top :
    genericFrameKernel = ⊥ ∨ genericFrameKernel = ⊤ := by
  classical
  obtain ⟨s, P, C, _, _, hC, hrank⟩ := exists_regularFrameKernel_generators_with_rank
  let d := denominator
  let B := regularConnection
  have hP : ∀ e, P.map (parameterPartial d e) = P * C e - B e * P := fun e => by
    have hmap : P.map (parameterPartial d e) = P.map (openPartial e) := by
      ext i j; exact parameterPartial_denominator_eq e (P i j)
    rw [hmap]
    exact hC e
  have hB : ∀ e v, vectorRealize (openEquation d)
      (fun i => parameterPartial d e (v i) + (B e).mulVec v i) =
        connection (parameterPartial d e) (openEquation d) (vectorRealize (openEquation d) v) := by
    intro e v
    have harg : (fun i => parameterPartial d e (v i) + (B e).mulVec v i) =
        (fun i => openPartial e (v i) + (B e).mulVec v i) := by
      funext i; rw [parameterPartial_denominator_eq]
    rw [harg, connection_congr_deriv (parameterPartial d e) (openPartial e)
      (parameterPartial_denominator_eq e)]
    exact regularConnection_spec e v
  let M := rankProfileMatrices (P.map fermatEvaluation)
  obtain ⟨S, _, dS, hdS, PS, BS, CS, hPS, _, _, hPC, wS, hwS, Q, hQ, bad, hbad⟩ :=
    finite_connection_model d P B C hP hB M
  have hdC : integerEvaluation ℂ fermatPoint d = 1 := fermat_denominator
  have hdS0 : integerEvaluation S fermatPoint dS = 1 :=
    integerEvaluation_eq_one_of_map S.val.toRingHom Subtype.val_injective dS d hdS fermatPoint hdC
  have hferm_eq : localizedIntegerEvaluation d fermatPoint hdC = fermatEvaluation := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro p
    change localizedIntegerEvaluation d fermatPoint hdC (toOpen p) = fermatEvaluation (toOpen p)
    rw [localizedIntegerEvaluation_algebraMap, fermatEvaluation_toOpen]
    rfl
  have hPS0 : PS.map (localizedIntegerEvaluation dS fermatPoint hdS0) = Q 0 := by
    apply integerEvaluation_matrix_identify S.val.toRingHom Subtype.val_injective
      dS d hdS fermatPoint hdS0 hdC PS (Q 0)
    rw [hPS, hferm_eq]
    exact hQ 0
  have hQproj : Q = rankProfileMatrices (Q 0) :=
    rankProfileMatrices_of_injective_model S.val.toRingHom Subtype.val_injective Q
      (P.map fermatEvaluation) hQ
  obtain ⟨p, hpbad, hp, hpsplit⟩ := exists_good_prime bad 1 (by decide)
  obtain ⟨q, hqbad, hq, hqinert⟩ := exists_good_prime bad 5 (by decide)
  have : Fact (p : ℕ).Prime := ⟨p.property⟩
  have : Fact (q : ℕ).Prime := ⟨q.property⟩
  let L := AlgebraicClosure (ZMod (p : ℕ))
  let L' := AlgebraicClosure (ZMod (q : ℕ))
  have : CharP L (p : ℕ) :=
    charP_of_injective_algebraMap (algebraMap (ZMod (p : ℕ)) L).injective (p : ℕ)
  have : CharP L' (q : ℕ) :=
    charP_of_injective_algebraMap (algebraMap (ZMod (q : ℕ)) L').injective (q : ℕ)
  have : NeZero (6 : ZMod (p : ℕ)) := six_neZero _ (p : ℕ) hp
  have : NeZero (6 : ZMod (q : ℕ)) := six_neZero _ (q : ℕ) hq
  have : NeZero (6 : L) := six_neZero L (p : ℕ) hp
  have : NeZero (6 : L') := six_neZero L' (q : ℕ) hq
  obtain ⟨θ, hθ⟩ := hbad p hpbad L
  obtain ⟨θ', hθ'⟩ := hbad q hqbad L'
  let ι : ZMod (p : ℕ) →+* L := algebraMap _ _
  let κ : ZMod (q : ℕ) →+* L' := algebraMap _ _
  have hstable : ∀ m v, v ∈ LinearMap.range ((Q 0).map θ).mulVecLin →
      (pcurvMatrix ι m).mulVec v ∈ LinearMap.range ((Q 0).map θ).mulVecLin := by
    intro m v hv
    rw [← hPS0] at hv ⊢
    exact model_prime_stable (p : ℕ) ι θ dS hdS0 PS BS CS hPC wS hwS m v hv
  have hstable' : ∀ m v, v ∈ LinearMap.range ((Q 0).map θ').mulVecLin →
      (pcurvMatrix κ m).mulVec v ∈ LinearMap.range ((Q 0).map θ').mulVecLin := by
    intro m v hv
    rw [← hPS0] at hv ⊢
    exact model_prime_stable (q : ℕ) κ θ' dS hdS0 PS BS CS hPC wS hwS m v hv
  have hprofile : rankProfile L (subspace ((Q 0).map θ)) =
      rankProfile L' (subspace ((Q 0).map θ')) := by
    apply rankProfile_specializations_eq (Q 0) θ θ'
    intro i
    rw [← congrFun hQproj i]
    exact (hθ i).trans (hθ' i).symm
  have hdim : Module.finrank L (subspace ((Q 0).map θ)) =
      Module.finrank GenericField genericFrameKernel := by
    rw [subspace_finrank, hθ 0]
    exact hrank
  obtain (hzero | hfull) := opposite_prime_dichotomy ι κ hp hpsplit hq hqinert
    (LinearMap.range ((Q 0).map θ).mulVecLin) (LinearMap.range ((Q 0).map θ').mulVecLin)
    hstable hstable' hprofile
  · left
    apply Submodule.finrank_eq_zero.mp
    rw [← hdim, subspace, hzero.1]
    simp
  · right
    apply Submodule.eq_top_of_finrank_eq
    rw [← hdim]
    change Module.finrank L (subspace ((Q 0).map θ)) =
      Module.finrank GenericField (Label → GenericField)
    rw [subspace, hfull.1]
    simp [Total, Upper, Lower, Label, Module.finrank_prod]

/-- Nonvanishing of `genericFrameKernel` forces `genericFrameKernel = ⊤`. -/
theorem genericFrameKernel_eq_top_of_ne_bot (h : genericFrameKernel ≠ ⊥) :
    genericFrameKernel = ⊤ :=
  genericFrameKernel_eq_bot_or_top.resolve_left h

end PrimeSpecializationAndAssembly

end FptArithmeticSimplicity
