import Proposal.QcrMonomials
import Proposal.QcrMultiplication
import Proposal.QcrStrictGrowth3
import Proposal.QcrSymbols
import Proposal.QcrFermatPcurv
import Proposal.QcrJacobianFrame
import HodgeComputer.Constructions.ResidueCalculus.Piola
import HodgeComputer.Constructions.ResidueTransport.CoordinateIndependence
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
# Two-prime arithmetic simplicity of the quadric-contact residual frame

Adapted from `FptArithmeticSimplicity`: differential minors preserve total rank,
finite coefficient models spread the generators and three ranks to opposite
primes, and the Fermat orbit detectors identify the integral connection iterates.

The connection is the scalar extension of `QcrJacobianFrame.regularConnectionZ`,
so its identities specialize directly in every characteristic. Differential minor
stability preserves rank, completeness of algebraically closed fields spreads the
finite coefficient models, and Fermat detectors identify the prime iterates.
Only the total dimension and the A- and C-projection dimensions are spread.
The coefficient model includes the inverse Fermat denominator, so evaluation
remains defined without normalizing that denominator to one.
-/

set_option autoImplicit false
noncomputable section

namespace QcrArithmeticSimplicity

open MvPolynomial Matrix QcrMonomials QcrStrictGrowth3 QcrSymbols QcrFermatPcurv QcrJacobianFrame
open scoped BigOperators

-- Keep the localization instances shared throughout the descent proofs.
private instance awayCommRing {R σ : Type} [CommRing R] (d : MvPolynomial σ R) :
    CommRing (Localization.Away d) := inferInstance

private instance awayIntAlgebra {R σ : Type} [CommRing R] (d : MvPolynomial σ R) :
    Algebra ℤ (Localization.Away d) := inferInstance

private instance awayPolynomialAlgebra {R σ : Type} [CommRing R] (d : MvPolynomial σ R) :
    Algebra (MvPolynomial σ R) (Localization.Away d) := inferInstance

section DifferentialMinorStability

section Square
variable {r : ℕ}

private def variation (A H : Matrix (Fin r) (Fin r) OpenCoefficients) : OpenCoefficients :=
  ∑ j, A.cramer (fun i => H i j) j

private theorem variation_sub (A H G : Matrix (Fin r) (Fin r) OpenCoefficients) :
    variation A (H - G) = variation A H - variation A G := by
  unfold variation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (map_sub A.cramer (fun i => H i j) (fun i => G i j)) j

private theorem variation_transpose (A H : Matrix (Fin r) (Fin r) OpenCoefficients) :
    variation A.transpose H.transpose = variation A H := by
  simp only [variation, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    mulVec, dotProduct, transpose_apply]
  exact Finset.sum_comm

private theorem derivation_det_variation (D : Derivation ℤ OpenCoefficients OpenCoefficients)
    (A : Matrix (Fin r) (Fin r) OpenCoefficients) :
    D A.det = variation A (A.map D) := by
  let D' : @Derivation ℤ OpenCoefficients OpenCoefficients _ _ _ (Ring.toIntAlgebra OpenCoefficients) _ _ :=
    retagIntDeriv (i2 := Ring.toIntAlgebra OpenCoefficients) D
  have h := ResidueCalculus.derivation_det_columns D' A
  simpa only [D', retagIntDeriv_apply, variation, cramer_apply, map_apply] using h

end Square

section Rectangular
variable {n s : Type} [Fintype n] [Fintype s]

private def minorIdeal (P : Matrix n s OpenCoefficients) (r : ℕ) : Ideal OpenCoefficients :=
  Ideal.span (Set.range fun ij : (Fin r → n) × (Fin r → s) =>
    (P.submatrix ij.1 ij.2).det)

omit [Fintype n] [Fintype s] in
private theorem minor_mem (P : Matrix n s OpenCoefficients) (r : ℕ) (I : Fin r → n) (J : Fin r → s) :
    (P.submatrix I J).det ∈ minorIdeal P r :=
  Ideal.subset_span ⟨(I, J), rfl⟩

omit [Fintype n] in
private theorem variation_right (P : Matrix n s OpenCoefficients) (C : Matrix s s OpenCoefficients)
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
  funext a b
  exact (Function.apply_update (fun _ x => P (I a) x) J j k b).symm

omit [Fintype s] in
private theorem variation_left (P : Matrix n s OpenCoefficients) (B : Matrix n n OpenCoefficients)
    (r : ℕ) (I : Fin r → n) (J : Fin r → s) :
    variation (P.submatrix I J) ((B * P).submatrix I J) =
      ∑ i : Fin r, ∑ k : n, B (I i) k *
        (P.submatrix (Function.update I i k) J).det := by
  simpa only [← transpose_mul, ← transpose_submatrix, variation_transpose,
    det_transpose, transpose_apply] using
    (variation_right P.transpose B.transpose r J I)

private theorem derivation_minor (D : Derivation ℤ OpenCoefficients OpenCoefficients) (P : Matrix n s OpenCoefficients)
    (B : Matrix n n OpenCoefficients) (C : Matrix s s OpenCoefficients)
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
    exact congrArg (fun M : Matrix n s OpenCoefficients => M (I i) (J j)) h
  rw [hm, variation_sub, variation_right, variation_left]

private theorem derivation_minor_mem (D : Derivation ℤ OpenCoefficients OpenCoefficients) (P : Matrix n s OpenCoefficients)
    (B : Matrix n n OpenCoefficients) (C : Matrix s s OpenCoefficients)
    (h : P.map D = P * C - B * P) (r : ℕ)
    {x : OpenCoefficients} (hx : x ∈ minorIdeal P r) : D x ∈ minorIdeal P r := by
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

private theorem minorIdeal_eq_top {ι : Type} (D : ι → Derivation ℤ OpenCoefficients OpenCoefficients)
    (simple : ∀ J : Ideal OpenCoefficients, J ≠ ⊥ → (∀ i x, x ∈ J → D i x ∈ J) → J = ⊤)
    (P : Matrix n s OpenCoefficients) (B : ι → Matrix n n OpenCoefficients) (C : ι → Matrix s s OpenCoefficients)
    (h : ∀ i, P.map (D i) = P * C i - B i * P) (r : ℕ)
    (hne : ∃ I : Fin r → n, ∃ J : Fin r → s, (P.submatrix I J).det ≠ 0) :
    minorIdeal P r = ⊤ := by
  apply simple (minorIdeal P r)
  · intro hz
    obtain ⟨I, J, hm⟩ := hne
    exact hm (by simpa only [hz, Submodule.mem_bot] using minor_mem P r I J)
  · exact fun i _ hx => derivation_minor_mem (D i) P (B i) (C i) (h i) r hx

private theorem exists_specialized_minor (P : Matrix n s OpenCoefficients) (r : ℕ)
    (htop : minorIdeal P r = ⊤)
    {L : Type} [CommRing L] [Nontrivial L] (ρ : OpenCoefficients →+* L) :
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
  have h1 : (1 : OpenCoefficients) ∈ minorIdeal P r := by rw [htop]; trivial
  have hbad : ρ 1 = 0 := hker h1
  exact one_ne_zero (by simpa only [map_one] using hbad)

private theorem rank_specialize_ge (P : Matrix n s OpenCoefficients) (r : ℕ)
    (htop : minorIdeal P r = ⊤)
    {L : Type} [Field L] (ρ : OpenCoefficients →+* L) :
    r ≤ (P.map ρ).rank := by
  classical
  obtain ⟨I, J, hminor⟩ := exists_specialized_minor P r htop ρ
  have hr : ((P.map ρ).submatrix I J).rank = r := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hminor
  rw [← hr]
  exact Matrix.rank_submatrix_le _ I J

end Rectangular
end DifferentialMinorStability

section PrimeConnection

open Finset Nat

section AdditiveConnection
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

private theorem iterate_smul (D : R →+ R) (T : M →+ M)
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

private theorem prime_antidiagonal_sum (p : ℕ) (hp : p.Prime) [CharP R p] (f : ℕ → ℕ → M) :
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

private theorem iterate_prime_smul (D : R →+ R) (T : M →+ M)
    (h : ∀ a x, T (a • x) = a • T x + D a • x)
    (p : ℕ) (hp : p.Prime) [CharP R p] (a : R) (x : M) :
    T^[p] (a • x) = a • T^[p] x + D^[p] a • x := by
  rw [iterate_smul D T h, prime_antidiagonal_sum (R := R) p hp (fun i j => D^[i] a • T^[j] x)]
  rfl

private def primeLinearMap (D : R →+ R) (T : M →+ M)
    (h : ∀ a x, T (a • x) = a • T x + D a • x)
    (p : ℕ) (hp : p.Prime) [CharP R p] (hD : ∀ a, D^[p] a = 0) : M →ₗ[R] M where
  toFun := T^[p]
  map_add' := (Pow.pow (α := AddMonoid.End M) T p).map_add
  map_smul' a x := by
    change T^[p] (a • x) = a • T^[p] x
    rw [iterate_prime_smul D T h p hp, hD, zero_smul, add_zero]

end AdditiveConnection

private def primeIterate {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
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

@[simp] private theorem primeIterate_apply {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (p : ℕ) (hp : p.Prime) [CharP R p] (a : R) :
    primeIterate D p hp a = D^[p] a := pow_apply_eq_iterate D.toLinearMap p a

private def primeIterateInt {R : Type} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (p : ℕ) (hp : p.Prime) [CharP R p] :
    Derivation ℤ R R :=
  retagIntDeriv (i2 := (inferInstance : Algebra ℤ R))
    (letI : Algebra ℤ R := Ring.toIntAlgebra R
     primeIterate (retagIntDeriv (i2 := Ring.toIntAlgebra R) D) p hp)

@[simp] private theorem primeIterateInt_apply {R : Type} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (p : ℕ) (hp : p.Prime) [CharP R p] (a : R) :
    primeIterateInt D p hp a = D^[p] a := by
  let : Algebra ℤ R := Ring.toIntAlgebra R
  exact primeIterate_apply (retagIntDeriv (i2 := Ring.toIntAlgebra R) D) p hp a

private theorem pderiv_prime_zero {k σ : Type} [CommRing k] [DecidableEq σ] (i : σ)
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

private theorem localizedPartial_prime_zero {k σ S : Type} [CommRing k] [DecidableEq σ]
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
variable {R L n : Type} [CommRing R] [Algebra ℤ R] [CommRing L] [Fintype n]

private def matrixConnection (D : Derivation ℤ R R) (B : Matrix n n R) : (n → R) →+ (n → R) where
  toFun v := fun i => D (v i) + B.mulVec v i
  map_zero' := by ext i; simp
  map_add' v w := by
    ext i
    change D (v i + w i) + B.mulVec (v + w) i =
      (D (v i) + B.mulVec v i) + (D (w i) + B.mulVec w i)
    rw [map_add, Matrix.mulVec_add]
    change (D (v i) + D (w i)) + (B.mulVec v i + B.mulVec w i) = _
    exact add_add_add_comm _ _ _ _

private theorem matrixConnection_smul (D : Derivation ℤ R R) (B : Matrix n n R)
    (a : R) (v : n → R) :
    matrixConnection D B (a • v) = a • matrixConnection D B v + D a • v := by
  ext i
  have hB := congrFun (map_smul B.mulVecLin a v) i
  change B.mulVec (a • v) i = a * B.mulVec v i at hB
  change D (a * v i) + B.mulVec (a • v) i = a * (D (v i) + B.mulVec v i) + D a * v i
  rw [hB, D.leibniz]
  simp only [smul_eq_mul]
  rw [mul_add, mul_comm (v i) (D a)]
  exact add_right_comm _ _ _

omit [Fintype n] in
private theorem derivation_mulVec {s : Type} [Fintype s]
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
  rw [mul_comm (w j), add_comm]

private theorem matrixConnection_mulVec {s : Type} [Fintype s]
    (D : Derivation ℤ R R) (B : Matrix n n R) (P : Matrix n s R)
    (C : Matrix s s R) (hP : P.map D = P * C - B * P) (w : s → R) :
    matrixConnection D B (P.mulVec w) = P.mulVec ((fun j => D (w j)) + C.mulVec w) := by
  change (fun i => D (P.mulVec w i)) + B.mulVec (P.mulVec w) = _
  rw [derivation_mulVec D P w, hP, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel

private theorem matrixConnection_range_stable {s : Type} [Fintype s]
    (D : Derivation ℤ R R) (B : Matrix n n R) (P : Matrix n s R)
    (C : Matrix s s R) (hP : P.map D = P * C - B * P)
    (v : n → R) (hv : v ∈ LinearMap.range P.mulVecLin) :
    matrixConnection D B v ∈ LinearMap.range P.mulVecLin := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨(fun j => D (w j)) + C.mulVec w, (matrixConnection_mulVec D B P C hP w).symm⟩

private def primeMatrix [DecidableEq n] (D : Derivation ℤ R R) (B : Matrix n n R)
    (p : ℕ) (hp : p.Prime) [CharP R p] (hD : ∀ a, D^[p] a = 0) : Matrix n n R :=
  LinearMap.toMatrix' (primeLinearMap D.toLinearMap.toAddMonoidHom (matrixConnection D B)
    (matrixConnection_smul D B) p hp hD)

private theorem primeMatrix_mulVec [DecidableEq n] (D : Derivation ℤ R R) (B : Matrix n n R)
    (p : ℕ) (hp : p.Prime) [CharP R p] (hD : ∀ a, D^[p] a = 0) (v : n → R) :
    (primeMatrix D B p hp hD).mulVec v = (matrixConnection D B)^[p] v :=
  LinearMap.toMatrix'_mulVec _ v

omit [Algebra ℤ R] in
private theorem linearMap_generator_matrix [DecidableEq n] {s : Type} [Fintype s]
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
private theorem specialized_range_stable {s : Type} [Fintype s]
    (ρ : R →+* L) (A : Matrix n n R) (P : Matrix n s R) (Q : Matrix s s R)
    (h : A * P = P * Q) (v : n → L)
    (hv : v ∈ LinearMap.range (P.map ρ).mulVecLin) :
    (A.map ρ).mulVec v ∈ LinearMap.range (P.map ρ).mulVecLin := by
  classical
  have hm := congrArg (fun M : Matrix n s R => M.map ρ) h
  rw [Matrix.map_mul, Matrix.map_mul] at hm
  obtain ⟨w, rfl⟩ := hv
  refine ⟨(Q.map ρ).mulVec w, ?_⟩
  change (P.map ρ).mulVec ((Q.map ρ).mulVec w) = (A.map ρ).mulVec ((P.map ρ).mulVec w)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm]

private theorem primeMatrix_specialized_range_stable [DecidableEq n] {s : Type} [Fintype s]
    (D : Derivation ℤ R R) (B : Matrix n n R) (P : Matrix n s R)
    (stable : ∀ v, v ∈ LinearMap.range P.mulVecLin →
      matrixConnection D B v ∈ LinearMap.range P.mulVecLin)
    (p : ℕ) (hp : p.Prime) [CharP R p] (hD : ∀ a, D^[p] a = 0)
    (ρ : R →+* L) (v : n → L) (hv : v ∈ LinearMap.range (P.map ρ).mulVecLin) :
    ((primeMatrix D B p hp hD).map ρ).mulVec v ∈ LinearMap.range (P.map ρ).mulVecLin := by
  let T := primeLinearMap D.toLinearMap.toAddMonoidHom (matrixConnection D B)
    (matrixConnection_smul D B) p hp hD
  obtain ⟨Q, hQ⟩ := linearMap_generator_matrix T P (fun x hx =>
    Set.MapsTo.iterate (fun v hv => stable v hv) p hx)
  exact specialized_range_stable ρ (primeMatrix D B p hp hD) P Q hQ v hv

end MatrixConnections
end PrimeConnection

section ArithmeticSpreading

open FirstOrder FirstOrder.Language FirstOrder.Ring

private def polynomialTerm {σ : Type} [Finite σ] (p : MvPolynomial σ ℤ) :
    Language.ring.Term σ :=
  termOfFreeCommRing ((freeCommRingEquivMvPolynomialInt σ).symm p)

private theorem polynomialTerm_realize {σ K : Type} [Finite σ]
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

private def systemFormula {σ ι κ : Type} [Finite σ] [Finite ι] [Finite κ]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ) : Language.ring.Formula σ :=
  Formula.iInf (fun i => (polynomialTerm (E i)).equal 0) ⊓
    Formula.iInf (fun j => ((polynomialTerm (N j)).equal 0).not)

private theorem systemFormula_realize {σ ι κ K : Type} [Finite σ] [Finite ι] [Finite κ]
    [CommRing K] [CompatibleRing K]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ) (v : σ → K) :
    (systemFormula E N).Realize v ↔
      (∀ i, eval₂Hom (Int.castRingHom K) v (E i) = 0) ∧
      (∀ j, eval₂Hom (Int.castRingHom K) v (N j) ≠ 0) := by
  simp only [systemFormula, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_equal, Formula.realize_not, polynomialTerm_realize, realize_zero]

private def systemSentence {σ ι κ : Type} [Finite σ] [Finite ι] [Finite κ]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ) : Language.ring.Sentence :=
  Formula.iExs σ ((systemFormula E N).relabel Sum.inr)

private theorem systemSentence_realize {σ ι κ K : Type} [Finite σ] [Finite ι] [Finite κ]
    [CommRing K] [CompatibleRing K]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ) :
    K ⊨ systemSentence E N ↔ ∃ v : σ → K,
      (∀ i, eval₂Hom (Int.castRingHom K) v (E i) = 0) ∧
      (∀ j, eval₂Hom (Int.castRingHom K) v (N j) ≠ 0) := by
  simp only [systemSentence, Sentence.Realize, Formula.realize_iExs,
    Formula.realize_relabel, Sum.elim_comp_inr, systemFormula_realize]

private theorem polynomial_system_spreads {σ ι κ : Type} [Finite σ] [Finite ι] [Finite κ]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ)
    (v : σ → ℂ) (hE : ∀ i, eval₂Hom (Int.castRingHom ℂ) v (E i) = 0)
    (hN : ∀ j, eval₂Hom (Int.castRingHom ℂ) v (N j) ≠ 0)
    {result : Prop}
    (use : ∀ bad : Finset Nat.Primes, (∀ p : Nat.Primes, p ∉ bad →
      ∀ (L : Type) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
        ∃ w : σ → L,
          (∀ i, eval₂Hom (Int.castRingHom L) w (E i) = 0) ∧
          (∀ j, eval₂Hom (Int.castRingHom L) w (N j) ≠ 0)) → result) : result := by
  classical
  let _ := compatibleRingOfRing ℂ
  have hzero : Theory.ACF 0 ⊨ᵇ systemSentence E N :=
    (Field.ACF_isComplete (p := 0) (Or.inr rfl)).realize_sentence_iff
      (systemSentence E N) ℂ |>.mp ((systemSentence_realize E N).mpr ⟨v, hE, hN⟩)
  let hbad := Field.finite_ACF_prime_not_realize_of_ACF_zero_realize (systemSentence E N) hzero
  refine use hbad.toFinset ?_
  intro p hp L _ _ _
  let _ := compatibleRingOfRing L
  have hprime : Theory.ACF (p : ℕ) ⊨ᵇ systemSentence E N := by
    by_contra hn
    exact hp (by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hn)
  exact (systemSentence_realize E N).mp (hprime.realize_sentence L)

private theorem exists_rank_witness {K : Type} [Field K] {s : ℕ}
    (M : Matrix Label (Fin s) K)
    {result : Prop}
    (use : ∀ (rows : Fin M.rank → Label) (columns : Fin M.rank → (Fin s)) (Q : Matrix (Fin M.rank) (Fin s) K),
      (M.submatrix rows columns).det ≠ 0 → M = (M.submatrix id columns) * Q → result) : result := by
  classical
  have hb := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  rw [← M.rank_eq_finrank_span_cols] at hb
  obtain ⟨b, hb, hspan, _⟩ := hb
  choose columns hcolumns using hb
  let P : Matrix Label (Fin M.rank) K := M.submatrix id columns
  have hcol : P.col = b := funext hcolumns
  have hP : P.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, hcol, hspan, ← M.rank_eq_finrank_span_cols]
  have hrange : LinearMap.range P.mulVecLin = Submodule.span K (Set.range M.col) := by
    rw [Matrix.range_mulVecLin, hcol, hspan]
  have hc (j : (Fin s)) : ∃ c : Fin M.rank → K, P.mulVec c = M.col j := by
    change ∃ c : Fin M.rank → K, P.mulVecLin c = M.col j
    apply LinearMap.mem_range.mp
    rw [hrange]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose c hc using hc
  let Q : Matrix (Fin M.rank) (Fin s) K := fun i j => c j i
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
  exact use rows columns Q hdet hQ

private theorem rank_map_of_witness {A L : Type} [CommRing A] [Field L] {s : ℕ}
    (M : Matrix Label (Fin s) A) (r : ℕ) (rows : Fin r → Label) (columns : Fin r → (Fin s))
    (Q : Matrix (Fin r) (Fin s) A) (hQ : M = (M.submatrix id columns) * Q)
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

private theorem finite_type_spreads (S : Subalgebra ℤ ℂ) [Algebra.FiniteType ℤ S]
    (s : Finset S) (hs : ∀ a ∈ s, S.val.toRingHom a ≠ 0)
    {result : Prop}
    (use : ∀ bad : Finset Nat.Primes, (∀ p : Nat.Primes, p ∉ bad →
      ∀ (L : Type) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
        ∃ ρ : S →+* L, ∀ a ∈ s, ρ a ≠ 0) → result) : result := by
  classical
  have : Algebra.FinitePresentation ℤ S :=
    (Algebra.FinitePresentation.of_finiteType (R := ℤ) (A := S)).mp inferInstance
  obtain ⟨n, f, hf, hker⟩ := Algebra.FinitePresentation.out (R := ℤ) (A := S)
  obtain ⟨m, rel, hrel⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hker
  choose lifts hlifts using fun a : s => hf (a : S)
  let v : Fin n → ℂ := fun i => S.val.toRingHom (f (X i))
  have heval : eval₂Hom (Int.castRingHom ℂ) v = S.val.toRingHom.comp f.toRingHom := by
    ext i <;> simp [v]
  have hE (i : Fin m) : eval₂Hom (Int.castRingHom ℂ) v (rel i) = 0 := by
    rw [heval, RingHom.comp_apply]
    have hi : rel i ∈ RingHom.ker f.toRingHom := by rw [← hrel]; exact Ideal.subset_span ⟨i, rfl⟩
    change f (rel i) = 0 at hi
    change S.val.toRingHom (f (rel i)) = 0
    rw [hi, map_zero]
  have hN (a : s) : eval₂Hom (Int.castRingHom ℂ) v (lifts a) ≠ 0 := by
    rw [heval, RingHom.comp_apply]
    change S.val.toRingHom (f (lifts a)) ≠ 0
    rw [hlifts]
    exact hs a.val a.property
  refine polynomial_system_spreads rel lifts v hE hN ?_
  intro bad hbad
  refine use bad ?_
  intro p hp L _ _ _
  obtain ⟨w, hwE, hwN⟩ := hbad p hp L
  let ev : MvPolynomial (Fin n) ℤ →+* L := eval₂Hom (Int.castRingHom L) w
  have hfactor : RingHom.ker f.toRingHom ≤ RingHom.ker ev := by
    rw [← hrel]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hwE i
  let ρ : S →+* L := f.toRingHom.liftOfSurjective hf ⟨ev, hfactor⟩
  have hρ (q : MvPolynomial (Fin n) ℤ) : ρ (f q) = ev q :=
    f.toRingHom.liftOfSurjective_comp_apply hf ⟨ev, hfactor⟩ q
  refine ⟨ρ, fun a ha => ?_⟩
  change ρ (⟨a, ha⟩ : s).val ≠ 0
  rw [← hlifts ⟨a, ha⟩, hρ]
  exact hwN ⟨a, ha⟩

private def coefficientModel (s : Finset ℂ) : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ (s : Set ℂ)

private instance coefficientModel_finiteType (s : Finset ℂ) :
    Algebra.FiniteType ℤ (coefficientModel s) :=
  Algebra.FiniteType.adjoin_of_finite s.finite_toSet

private theorem finite_matrices_spread {n : ℕ}
    (M : (Fin 3) → Matrix Label (Fin n) ℂ) (extra : Finset ℂ)
    {result : Prop}
    (use : ∀ S : Subalgebra ℤ ℂ, Algebra.FiniteType ℤ S →
      (∀ x ∈ extra, x ∈ S) →
      ∀ P : (Fin 3) → Matrix Label (Fin n) S,
        (∀ i, (P i).map S.val.toRingHom = M i) →
        ∀ bad : Finset Nat.Primes, (∀ p : Nat.Primes, p ∉ bad →
          ∀ (L : Type) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
            ∃ ρ : S →+* L, ∀ i, ((P i).map ρ).rank = (M i).rank) → result) : result := by
  classical
  have witnesses (i : Fin 3) :
      ∃ (rows : Fin (M i).rank → Label) (columns : Fin (M i).rank → Fin n)
        (Q : Matrix (Fin (M i).rank) (Fin n) ℂ),
        ((M i).submatrix rows columns).det ≠ 0 ∧ M i = ((M i).submatrix id columns) * Q :=
    exists_rank_witness (M i) (fun rows columns Q hdet hQ => ⟨rows, columns, Q, hdet, hQ⟩)
  choose rows columns Q hdet hQ using witnesses
  let Index := ((Fin 3) × Label × (Fin n)) ⊕ (Σ i : (Fin 3), Fin (M i).rank × (Fin n))
  let value : Index → ℂ :=
    Sum.elim (fun q => M q.1 q.2.1 q.2.2) (fun q => Q q.1 q.2.1 q.2.2)
  let s : Finset ℂ := extra ∪ Finset.univ.image value
  let S := coefficientModel s
  have hM (i : (Fin 3)) (a : Label) (b : (Fin n)) : M i a b ∈ S :=
    Algebra.subset_adjoin (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨Sum.inl (i, a, b), Finset.mem_univ _, rfl⟩))
  have hcoeff (i : (Fin 3)) (a : Fin (M i).rank) (b : (Fin n)) : Q i a b ∈ S :=
    Algebra.subset_adjoin (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨Sum.inr ⟨i, a, b⟩, Finset.mem_univ _, rfl⟩))
  let P : (Fin 3) → Matrix Label (Fin n) S := fun i a b => ⟨M i a b, hM i a b⟩
  let Q' : ∀ i, Matrix (Fin (M i).rank) (Fin n) S := fun i a b => ⟨Q i a b, hcoeff i a b⟩
  have hfactor (i : (Fin 3)) : P i = ((P i).submatrix id (columns i)) * Q' i := by
    ext a b
    change (P i).map S.val.toRingHom a b =
      (((P i).submatrix id (columns i)) * Q' i).map S.val.toRingHom a b
    rw [Matrix.map_mul]
    exact congrArg (fun B : Matrix Label (Fin n) ℂ => B a b) (hQ i)
  let δ : (Fin 3) → S := fun i => ((P i).submatrix (rows i) (columns i)).det
  have hδ (i : (Fin 3)) : S.val.toRingHom (δ i) ≠ 0 := by
    change S.val.toRingHom ((P i).submatrix (rows i) (columns i)).det ≠ 0
    rw [RingHom.map_det]
    exact hdet i
  let selected : Finset S := Finset.univ.image δ
  have hselected : ∀ a ∈ selected, S.val.toRingHom a ≠ 0 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hδ i
  refine finite_type_spreads S selected hselected ?_
  intro bad hbad
  refine use S inferInstance (fun x hx => Algebra.subset_adjoin (Finset.mem_union_left _ hx))
    P (fun _ => rfl) bad ?_
  intro p hp L _ _ _
  obtain ⟨ρ, hρ⟩ := hbad p hp L
  refine ⟨ρ, fun i => ?_⟩
  exact rank_map_of_witness (P i) (M i).rank (rows i) (columns i) (Q' i) (hfactor i) ρ
    (hρ (δ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

section ParameterLocalization

variable {A B σ : Type} [CommRing A] [CommRing B]

private def parameterPartial [DecidableEq σ] (d : MvPolynomial σ A) (i : σ) :
    Derivation ℤ (Localization.Away d) (Localization.Away d) :=
  localizedDerivation (Submonoid.powers d) (pderivInt i)

@[simp] private theorem parameterPartial_algebraMap [DecidableEq σ] (d : MvPolynomial σ A) (i : σ)
    (p : MvPolynomial σ A) :
    parameterPartial d i (algebraMap (MvPolynomial σ A) (Localization.Away d) p) =
      algebraMap (MvPolynomial σ A) (Localization.Away d) (pderiv i p) := by
  unfold parameterPartial
  rw [localizedDerivation_algebraMap, pderivInt_apply]

private def coefficientOpenMap (θ : A →+* B) (d : MvPolynomial σ A) (e : MvPolynomial σ B)
    (h : MvPolynomial.map θ d = e) : Localization.Away d →+* Localization.Away e :=
  IsLocalization.Away.lift d
    (g := (algebraMap (MvPolynomial σ B) (Localization.Away e)).comp (MvPolynomial.map θ))
    (by
      change IsUnit (algebraMap (MvPolynomial σ B) (Localization.Away e) (MvPolynomial.map θ d))
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit e)

@[simp] private theorem coefficientOpenMap_algebraMap (θ : A →+* B) (d : MvPolynomial σ A)
    (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e) (p : MvPolynomial σ A) :
    coefficientOpenMap θ d e h (algebraMap (MvPolynomial σ A) (Localization.Away d) p) =
      algebraMap (MvPolynomial σ B) (Localization.Away e) (MvPolynomial.map θ p) :=
  IsLocalization.Away.lift_eq d _ p

private theorem coefficientOpenMap_injective (θ : A →+* B) (hθ : Function.Injective θ)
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

private theorem coefficientOpenMap_partial [DecidableEq σ] (θ : A →+* B)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (i : σ) (z : Localization.Away d) :
    parameterPartial e i (coefficientOpenMap θ d e h z) =
      coefficientOpenMap θ d e h (parameterPartial d i z) := by
  apply derivation_commutes_of_algebraMap (Submonoid.powers d)
    (parameterPartial d i) (parameterPartial e i) (coefficientOpenMap θ d e h) _ z
  intro p
  rw [coefficientOpenMap_algebraMap, parameterPartial_algebraMap,
    parameterPartial_algebraMap, coefficientOpenMap_algebraMap, pderiv_map]

private theorem coefficientOpenMap_fraction (θ : A →+* B) (d : MvPolynomial σ A)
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

private theorem connection_identity_descends [DecidableEq σ] {n s : Type} [Fintype n] [Fintype s]
    (θ : A →+* B) (hθ : Function.Injective θ)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (i : σ) (P : Matrix n s (Localization.Away d))
    (U : Matrix n n (Localization.Away d)) (V : Matrix s s (Localization.Away d))
    (hid : (P.map (coefficientOpenMap θ d e h)).map (parameterPartial e i) =
      P.map (coefficientOpenMap θ d e h) * V.map (coefficientOpenMap θ d e h) -
        U.map (coefficientOpenMap θ d e h) * P.map (coefficientOpenMap θ d e h)) :
    P.map (parameterPartial d i) = P * V - U * P := by
  apply Matrix.map_injective (coefficientOpenMap_injective θ hθ d e h)
  change (P.map (parameterPartial d i)).map (coefficientOpenMap θ d e h) =
    (P * V - U * P).map (coefficientOpenMap θ d e h)
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
  calc
    _ = (P.map (coefficientOpenMap θ d e h)).map (parameterPartial e i) := by
      funext a b
      exact (coefficientOpenMap_partial θ d e h i (P a b)).symm
    _ = _ := hid

private theorem connection_identity_map [DecidableEq σ] {n s : Type} [Fintype n] [Fintype s]
    (θ : A →+* B) (d : MvPolynomial σ A) (e : MvPolynomial σ B)
    (h : MvPolynomial.map θ d = e) (i : σ) (P : Matrix n s (Localization.Away d))
    (U : Matrix n n (Localization.Away d)) (V : Matrix s s (Localization.Away d))
    (hid : P.map (parameterPartial d i) = P * V - U * P) :
    (P.map (coefficientOpenMap θ d e h)).map (parameterPartial e i) =
      P.map (coefficientOpenMap θ d e h) * V.map (coefficientOpenMap θ d e h) -
        U.map (coefficientOpenMap θ d e h) * P.map (coefficientOpenMap θ d e h) := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub _), ← hid]
  funext a b
  exact coefficientOpenMap_partial θ d e h i (P a b)

private def integerEvaluation (A : Type) [CommRing A] (t : σ → ℤ) : MvPolynomial σ A →+* A :=
  eval (fun i => (t i : A))

private theorem integerEvaluation_fermat (R : Type) [CommRing R] :
    integerEvaluation R (fermatPoint ℤ) = eval (fermatPoint R) := by
  unfold integerEvaluation
  apply congrArg MvPolynomial.eval
  funext e
  simp [fermatPoint]

private theorem integerEvaluation_map (θ : A →+* B) (t : σ → ℤ) (p : MvPolynomial σ A) :
    integerEvaluation B t (MvPolynomial.map θ p) = θ (integerEvaluation A t p) := by
  have hc : (⇑θ ∘ fun i => (t i : A)) = (fun i => (t i : B)) := funext fun i => by simp
  rw [integerEvaluation, integerEvaluation, ← hc, ← MvPolynomial.map_eval]

private def localizedIntegerEvaluation (d : MvPolynomial σ A) (t : σ → ℤ)
    (hd : IsUnit (integerEvaluation A t d)) : Localization.Away d →+* A :=
  IsLocalization.Away.lift d (g := integerEvaluation A t) hd

@[simp] private theorem localizedIntegerEvaluation_algebraMap (d : MvPolynomial σ A) (t : σ → ℤ)
    (hd : IsUnit (integerEvaluation A t d)) (p : MvPolynomial σ A) :
    localizedIntegerEvaluation d t hd
      (algebraMap (MvPolynomial σ A) (Localization.Away d) p) = integerEvaluation A t p :=
  IsLocalization.Away.lift_eq d _ p

private theorem coefficientOpenMap_integerEvaluation (θ : A →+* B)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (t : σ → ℤ) (hd : IsUnit (integerEvaluation A t d)) (he : IsUnit (integerEvaluation B t e))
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

private theorem integerEvaluation_matrix_identify {m n : Type}
    (θ : A →+* B) (hθ : Function.Injective θ)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (t : σ → ℤ) (hd : IsUnit (integerEvaluation A t d)) (he : IsUnit (integerEvaluation B t e))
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

private def openEquation {A : Type} [CommRing A] (d : MvPolynomial (Fin 40) A) :
    MvPolynomial (Fin 6) (Localization.Away d) :=
  MvPolynomial.map (algebraMap (MvPolynomial (Fin 40) A) (Localization.Away d)) (universalF A)

private theorem openEquation_map (θ : A →+* B) (d : MvPolynomial (Fin 40) A)
    (e : MvPolynomial (Fin 40) B) (h : MvPolynomial.map θ d = e) :
    MvPolynomial.map (coefficientOpenMap θ d e h) (openEquation d) = openEquation e := by
  have he : (coefficientOpenMap θ d e h).comp
      (algebraMap (MvPolynomial (Fin 40) A) (Localization.Away d)) =
      (algebraMap (MvPolynomial (Fin 40) B) (Localization.Away e)).comp (MvPolynomial.map θ) := by
    apply RingHom.ext
    intro p
    exact coefficientOpenMap_algebraMap θ d e h p
  change MvPolynomial.map (coefficientOpenMap θ d e h)
    (MvPolynomial.map (algebraMap (MvPolynomial (Fin 40) A) (Localization.Away d)) (universalF A)) =
      MvPolynomial.map (algebraMap (MvPolynomial (Fin 40) B) (Localization.Away e)) (universalF B)
  rw [MvPolynomial.map_map, he, ← MvPolynomial.map_map]
  exact congrArg (MvPolynomial.map
    (algebraMap (MvPolynomial (Fin 40) B) (Localization.Away e))) (Sector.universal_map θ)

private abbrev integralDenominator (R : Type) [CommRing R] : MvPolynomial (Fin 40) R :=
  MvPolynomial.map (Int.castRingHom R) denominatorZ

private theorem integralDenominator_map {R S : Type} [CommRing R] [CommRing S]
    (θ : R →+* S) : MvPolynomial.map θ (integralDenominator R) = integralDenominator S := by
  rw [integralDenominator, MvPolynomial.map_map]
  exact congrArg (fun f : ℤ →+* S => MvPolynomial.map f denominatorZ)
    (RingHom.ext fun z => map_intCast θ z)

private def integralOpenMap (R : Type) [CommRing R] :
    OpenCoefficientsZ →+* Localization.Away (integralDenominator R) :=
  coefficientOpenMap (Int.castRingHom R) denominatorZ (integralDenominator R) rfl

private def integralConnection (R : Type) [CommRing R] (e : Fin 40) :
    Matrix Label Label (Localization.Away (integralDenominator R)) :=
  (regularConnectionZ e).map (integralOpenMap R)

private theorem integralConnection_spec (R : Type) [CommRing R] (e : Fin 40)
    (v : Label → Localization.Away (integralDenominator R)) :
    vectorRealize (openEquation (integralDenominator R))
      (fun i => parameterPartial (integralDenominator R) e (v i) +
        (integralConnection R e).mulVec v i) =
      connection (parameterPartial (integralDenominator R) e)
        (openEquation (integralDenominator R))
        (vectorRealize (openEquation (integralDenominator R)) v) := by
  apply Sector.connection_spec_of_columns
  exact Sector.connection_columns_baseChange (integralOpenMap R) openFZ
    (openEquation (integralDenominator R))
    (openEquation_map (Int.castRingHom R) denominatorZ (integralDenominator R) rfl)
    (openPartialZ e) (parameterPartial (integralDenominator R) e)
    (coefficientOpenMap_partial (Int.castRingHom R) denominatorZ
      (integralDenominator R) rfl e)
    (regularConnectionZ e) (regularConnectionZ_column e)

private theorem integralOpenMap_comp {R S : Type} [CommRing R] [CommRing S]
    (θ : R →+* S) (x : OpenCoefficientsZ) :
    coefficientOpenMap θ (integralDenominator R) (integralDenominator S)
      (integralDenominator_map θ) (integralOpenMap R x) = integralOpenMap S x := by
  have hhom : (coefficientOpenMap θ (integralDenominator R) (integralDenominator S)
      (integralDenominator_map θ)).comp (integralOpenMap R) = integralOpenMap S := by
    apply IsLocalization.ringHom_ext (Submonoid.powers denominatorZ)
    apply RingHom.ext
    intro p
    change coefficientOpenMap θ _ _ (integralDenominator_map θ)
      (coefficientOpenMap (Int.castRingHom R) _ _ rfl (toOpenZ p)) =
        coefficientOpenMap (Int.castRingHom S) _ _ rfl (toOpenZ p)
    rw [coefficientOpenMap_algebraMap, coefficientOpenMap_algebraMap,
      coefficientOpenMap_algebraMap, MvPolynomial.map_map]
    exact congrArg (fun f : ℤ →+* S =>
      algebraMap (MvPolynomial (Fin 40) S) _ (MvPolynomial.map f p))
      (RingHom.ext fun z => map_intCast θ z)
  exact RingHom.congr_fun hhom x

private theorem integralConnection_map {R S : Type} [CommRing R] [CommRing S]
    (θ : R →+* S) (e : Fin 40) :
    (integralConnection R e).map (coefficientOpenMap θ (integralDenominator R)
      (integralDenominator S) (integralDenominator_map θ)) = integralConnection S e := by
  funext i j
  exact integralOpenMap_comp θ (regularConnectionZ e i j)

private theorem integralConnection_complex (e : Fin 40) :
    integralConnection ℂ e = regularConnection e := by
  have hhom : integralOpenMap ℂ = integralToOpen := by
    apply IsLocalization.ringHom_ext (Submonoid.powers denominatorZ)
    apply RingHom.ext
    intro p
    exact (coefficientOpenMap_algebraMap (Int.castRingHom ℂ) denominatorZ denominator rfl p).trans
      (integralToOpen_toOpenZ p).symm
  exact congrArg (fun f : OpenCoefficientsZ →+* OpenCoefficients =>
    (regularConnectionZ e).map f) hhom

private theorem openEquation_velocity (d : MvPolynomial (Fin 40) A) (e : Fin 40) :
    coefficientDerivation (parameterPartial d e) (openEquation d) =
      orbitPoly (Localization.Away d) (E40 e) := by
  rw [openEquation, coefficientDerivation_map
    (algebraMap (MvPolynomial (Fin 40) A) (Localization.Away d)) (pderivInt e)
    (parameterPartial d e) (fun p => by rw [parameterPartial_algebraMap, pderivInt_apply]),
    universalF_velocity A e, orbitPoly_map]

end ParameterLocalization

section OpenDataLift

variable {ι : Type} [Fintype ι]

private def openDataConstants (d : MvPolynomial (Fin 40) ℂ) (x : ι → Localization.Away d) : Finset ℂ := by
  classical
  exact d.coeffs ∪ Finset.univ.biUnion fun i => (IsLocalization.Away.sec d (x i)).1.coeffs

private theorem polynomial_lift (S : Subalgebra ℤ ℂ) (p : MvPolynomial (Fin 40) ℂ)
    (h : ∀ c ∈ p.coeffs, c ∈ S) :
    ∃ q : MvPolynomial (Fin 40) S, MvPolynomial.map S.val.toRingHom q = p := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  exact ⟨⟨c, h c hc⟩, rfl⟩

private theorem openData_lift_fixed (S : Subalgebra ℤ ℂ) (d : MvPolynomial (Fin 40) ℂ)
    (dS : MvPolynomial (Fin 40) S) (hdS : MvPolynomial.map S.val.toRingHom dS = d)
    (x : ι → Localization.Away d) (h : ∀ c ∈ openDataConstants d x, c ∈ S)
    {result : Prop}
    (use : ∀ y : ι → Localization.Away dS,
      (∀ i, coefficientOpenMap S.val.toRingHom dS d hdS (y i) = x i) → result) : result := by
  classical
  have hn (i : ι) : ∃ p : MvPolynomial (Fin 40) S,
      MvPolynomial.map S.val.toRingHom p = (IsLocalization.Away.sec d (x i)).1 := by
    apply polynomial_lift
    intro c hc
    exact h c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩))
  choose p hp using hn
  let y : ι → Localization.Away dS := fun i =>
    IsLocalization.mk' (Localization.Away dS) (p i)
      (⟨dS ^ (IsLocalization.Away.sec d (x i)).2, ⟨(IsLocalization.Away.sec d (x i)).2, rfl⟩⟩ :
        Submonoid.powers dS)
  refine use y ?_
  intro i
  apply ((IsLocalization.Away.algebraMap_isUnit d).pow
    (IsLocalization.Away.sec d (x i)).2).mul_right_cancel
  calc
    _ = algebraMap (MvPolynomial (Fin 40) ℂ) (Localization.Away d)
        (MvPolynomial.map S.val.toRingHom (p i)) :=
      coefficientOpenMap_fraction S.val.toRingHom dS d hdS (p i) _
    _ = algebraMap (MvPolynomial (Fin 40) ℂ) (Localization.Away d)
        (IsLocalization.Away.sec d (x i)).1 := by rw [hp]
    _ = _ := by simpa only [map_pow] using (IsLocalization.Away.sec_spec d (x i)).symm

private theorem finite_integral_model {n : ℕ}
    (P : Matrix Label (Fin n) (Localization.Away (integralDenominator ℂ)))
    (C : Fin 40 → Matrix (Fin n) (Fin n) (Localization.Away (integralDenominator ℂ)))
    (hP : ∀ e, P.map (parameterPartial (integralDenominator ℂ) e) =
      P * C e - integralConnection ℂ e * P)
    (M : (Fin 3) → Matrix Label (Fin n) ℂ)
    (hd : IsUnit (integerEvaluation ℂ (fermatPoint ℤ) (integralDenominator ℂ)))
    (hM0 : M 0 = P.map (localizedIntegerEvaluation _ (fermatPoint ℤ) hd))
    {result : Prop}
    (use : ∀ (S : Subalgebra ℤ ℂ)
      (PS : Matrix Label (Fin n) (Localization.Away (integralDenominator S)))
      (CS : Fin 40 → Matrix (Fin n) (Fin n) (Localization.Away (integralDenominator S))),
      ∀ hdS0 : IsUnit (integerEvaluation S (fermatPoint ℤ) (integralDenominator S)),
      (∀ e, PS.map (parameterPartial (integralDenominator S) e) =
        PS * CS e - integralConnection S e * PS) →
      ∀ Q : (Fin 3) → Matrix Label (Fin n) S,
        (∀ i, (Q i).map S.val.toRingHom = M i) →
        PS.map (localizedIntegerEvaluation _ (fermatPoint ℤ) hdS0) = Q 0 →
      ∀ bad : Finset Nat.Primes, (∀ p : Nat.Primes, p ∉ bad →
        ∀ (L : Type) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
          ∃ ρ : S →+* L, ∀ i, ((Q i).map ρ).rank = (M i).rank) → result) : result := by
  classical
  let d := integralDenominator ℂ
  let Index := (Label × (Fin n)) ⊕ (Fin 40 × (Fin n) × (Fin n))
  let values : Index → Localization.Away d :=
    Sum.elim (fun q => P q.1 q.2) (fun q => C q.1 q.2.1 q.2.2)
  refine finite_matrices_spread M (insert (integerEvaluation ℂ (fermatPoint ℤ) d)⁻¹
    (openDataConstants d values)) ?_
  intro S _ hconstants Q hQ bad hbad
  let dS := integralDenominator S
  have hdS : MvPolynomial.map S.val.toRingHom dS = d := integralDenominator_map _
  refine openData_lift_fixed S d dS hdS values
    (fun c hc => hconstants c (Finset.mem_insert_of_mem hc)) ?_
  intro y hy
  have hunit : IsUnit (integerEvaluation S (fermatPoint ℤ) dS) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨(integerEvaluation ℂ (fermatPoint ℤ) d)⁻¹,
      hconstants _ (Finset.mem_insert_self ..)⟩, ?_⟩
    apply Subtype.ext
    change S.val.toRingHom (integerEvaluation S (fermatPoint ℤ) dS) *
      (integerEvaluation ℂ (fermatPoint ℤ) d)⁻¹ = 1
    rw [← integerEvaluation_map, hdS, mul_inv_cancel₀ (isUnit_iff_ne_zero.mp hd)]
  let φ := coefficientOpenMap S.val.toRingHom dS d hdS
  let PS : Matrix Label (Fin n) (Localization.Away dS) := fun i j => y (.inl (i, j))
  let CS : Fin 40 → Matrix (Fin n) (Fin n) (Localization.Away dS) :=
    fun e i j => y (.inr (e, i, j))
  have hPS : PS.map φ = P := by ext i j; exact hy (.inl (i, j))
  have hCS (e : Fin 40) : (CS e).map φ = C e := by ext i j; exact hy (.inr (e, i, j))
  have hmodeled (e : Fin 40) : PS.map (parameterPartial dS e) =
      PS * CS e - integralConnection S e * PS := by
    apply connection_identity_descends S.val.toRingHom Subtype.val_injective
      dS d hdS e PS (integralConnection S e) (CS e)
    change (PS.map φ).map (parameterPartial d e) =
      PS.map φ * (CS e).map φ - (integralConnection S e).map φ * PS.map φ
    rw [hPS, hCS, integralConnection_map]
    exact hP e
  have hpoint : PS.map (localizedIntegerEvaluation dS (fermatPoint ℤ) hunit) = Q 0 := by
    apply integerEvaluation_matrix_identify S.val.toRingHom Subtype.val_injective
      dS d hdS (fermatPoint ℤ) hunit hd PS (Q 0)
    rw [hQ 0, hM0, hPS]
  exact use S PS CS hunit hmodeled Q hQ hpoint bad hbad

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

private theorem six_neZero (R : Type) [Semiring R] (p : ℕ) [CharP R p] (hp : 6 < p) :
    NeZero (6 : R) := by
  constructor
  intro h
  have hdiv : p ∣ 6 := (CharP.cast_eq_zero_iff R p 6).mp h
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide : 0 < 6) hdiv)

private def fermatMap {K : Type} [Field K] (d : MvPolynomial (Fin 40) K)
    (hd : IsUnit (integerEvaluation K (fermatPoint ℤ) d)) : Localization.Away d →+* K :=
  localizedIntegerEvaluation d (fermatPoint ℤ) hd

private theorem fermatMap_equation {K : Type} [Field K] (d : MvPolynomial (Fin 40) K)
    (hd : IsUnit (integerEvaluation K (fermatPoint ℤ) d)) :
    MvPolynomial.map (fermatMap d hd) (openEquation d) = fermatF K := by
  have he : (fermatMap d hd).comp
      (algebraMap (MvPolynomial (Fin 40) K) (Localization.Away d)) =
      integerEvaluation K (fermatPoint ℤ) := by
    apply RingHom.ext
    intro p
    exact localizedIntegerEvaluation_algebraMap d (fermatPoint ℤ) hd p
  rw [openEquation, MvPolynomial.map_map, he]
  rw [integerEvaluation_fermat]
  exact map_universalF_fermat K

private theorem localization_charP {K : Type} [Field K] (d : MvPolynomial (Fin 40) K)
    (hd : IsUnit (integerEvaluation K (fermatPoint ℤ) d)) (p : ℕ) [CharP K p] :
    CharP (Localization.Away d) p := by
  have : Nontrivial (Localization.Away d) := ⟨⟨0, 1, fun h => zero_ne_one (by
    simpa only [map_zero, map_one] using congrArg (fermatMap d hd) h)⟩⟩
  exact charP_of_injective_algebraMap (algebraMap K (Localization.Away d)).injective p

private def atFermat {R K : Type} [CommRing R] [Field K]
    (H : MvPolynomial (Fin 6) R) (ρ : R →+* K) {G : MvPolynomial (Fin 6) K}
    (hH : MvPolynomial.map ρ H = G) :
    Symbols R H →ₛₗ[ρ] Symbols K G :=
  hH ▸ specialize ρ H

private theorem atFermat_symbol {R K : Type} [CommRing R] [Field K]
    (H : MvPolynomial (Fin 6) R) (ρ : R →+* K) {G : MvPolynomial (Fin 6) K}
    (hH : MvPolynomial.map ρ H = G)
    (k : ℕ) (P : MvPolynomial (Fin 6) R) :
    atFermat H ρ hH (symbol R H k P) = symbol K G k (MvPolynomial.map ρ P) := by
  subst G
  exact specialize_symbol ρ H k P

private theorem atFermat_basisSymbol {R K : Type} [CommRing R] [Field K]
    (H : MvPolynomial (Fin 6) R) (ρ : R →+* K) {G : MvPolynomial (Fin 6) K}
    (hH : MvPolynomial.map ρ H = G)
    (s : Label) :
    atFermat H ρ hH (basisSymbol H s) = basisSymbol G s := by
  rw [basisSymbol, atFermat_symbol, orbitPoly_map, basisSymbol]

private theorem atFermat_coordinates {R K : Type} [CommRing R] [Field K] [NeZero (6 : K)]
    (H : MvPolynomial (Fin 6) R) (ρ : R →+* K) (hH : MvPolynomial.map ρ H = fermatF K)
    (v : Label → R) (u : Label) :
    normalForm K u (atFermat H ρ hH (vectorRealize H v)) = ρ (v u) := by
  classical
  rw [Sector.vectorRealize_apply]
  simp only [map_sum, map_smulₛₗ, atFermat_basisSymbol, normalForm_basisSymbol,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private theorem vectorRealize_iterate {R : Type} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 6) R) (B : Matrix Label Label R)
    (hB : ∀ v, vectorRealize H (matrixConnection D B v) = connection D H (vectorRealize H v))
    (n : ℕ) (v : Label → R) :
    vectorRealize H ((matrixConnection D B)^[n] v) = (connection D H)^[n] (vectorRealize H v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hB, ih, Function.iterate_succ_apply']

private theorem iterate_basis_coordinate {K : Type} [Field K] [NeZero (6 : K)]
    (p : ℕ) [Fact p.Prime] [NeZero (6 : ZMod p)] (ι : ZMod p →+* K)
    (d : MvPolynomial (Fin 40) K) (ρ : Localization.Away d →+* K)
    (hH : MvPolynomial.map ρ (openEquation d) = fermatF K)
    (m : Fin 36) (s u : Label) :
    normalForm K u (atFermat (openEquation d) ρ hH
      ((connection (parameterPartial d (tangentIdx m)) (openEquation d))^[p]
        (basisSymbol (openEquation d) s))) = pcurvMatrix ι m u s := by
  have hvel : coefficientDerivation (parameterPartial d (tangentIdx m)) (openEquation d) =
      orbitPoly (Localization.Away d) (E36 m) := by
    rw [openEquation_velocity, E40_tangentIdx]
  rw [connection_iterate_orbit _ _ m hvel s p, map_smulₛₗ, atFermat_symbol]
  simp only [map_pow, map_neg, map_one, map_mul, orbitPoly_map]
  exact normalForm_primeIterate K ι m u s

private theorem primeMatrix_atFermat {K : Type} [Field K] [NeZero (6 : K)]
    (p : ℕ) [Fact p.Prime] [NeZero (6 : ZMod p)] (ι : ZMod p →+* K)
    (d : MvPolynomial (Fin 40) K) [CharP (Localization.Away d) p]
    (ρ : Localization.Away d →+* K)
    (hH : MvPolynomial.map ρ (openEquation d) = fermatF K)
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
    rw [Sector.vectorRealize_apply, Finset.sum_eq_single s]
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

private theorem integral_model_prime_stable {A K s : Type}
    [CommRing A] [Field K] [Fintype s] [NeZero (6 : K)]
    (p : ℕ) [Fact p.Prime] [CharP K p] [NeZero (6 : ZMod p)]
    (ι : ZMod p →+* K) (θ : A →+* K)
    (hd : IsUnit (integerEvaluation A (fermatPoint ℤ) (integralDenominator A)))
    (P : Matrix Label s (Localization.Away (integralDenominator A)))
    (C : Fin 40 → Matrix s s (Localization.Away (integralDenominator A)))
    (hP : ∀ e, P.map (parameterPartial (integralDenominator A) e) =
      P * C e - integralConnection A e * P)
    (m : Fin 36) (v : Label → K)
    (hv : v ∈ LinearMap.range
      ((P.map (localizedIntegerEvaluation _ (fermatPoint ℤ) hd)).map θ).mulVecLin) :
    (pcurvMatrix ι m).mulVec v ∈ LinearMap.range
      ((P.map (localizedIntegerEvaluation _ (fermatPoint ℤ) hd)).map θ).mulVecLin := by
  classical
  let dK := integralDenominator K
  have hdK : IsUnit (integerEvaluation K (fermatPoint ℤ) dK) := by
    change IsUnit (integerEvaluation K (fermatPoint ℤ) (integralDenominator K))
    rw [← integralDenominator_map θ, integerEvaluation_map]
    exact hd.map θ
  let φ := coefficientOpenMap θ (integralDenominator A) dK (integralDenominator_map θ)
  let ε := fermatMap dK hdK
  have : CharP (Localization.Away dK) p := localization_charP dK hdK p
  have hpoint : (P.map φ).map ε =
      (P.map (localizedIntegerEvaluation _ (fermatPoint ℤ) hd)).map θ := by
    ext i j
    exact coefficientOpenMap_integerEvaluation θ (integralDenominator A) dK
      (integralDenominator_map θ) (fermatPoint ℤ) hd hdK (P i j)
  have hP' := connection_identity_map θ (integralDenominator A) dK
    (integralDenominator_map θ) (tangentIdx m) P (integralConnection A (tangentIdx m))
    (C (tangentIdx m)) (hP (tangentIdx m))
  rw [integralConnection_map] at hP'
  have hD : ∀ a, (parameterPartial dK (tangentIdx m))^[p] a = 0 :=
    localizedPartial_prime_zero (Submonoid.powers dK) (tangentIdx m)
      (parameterPartial dK (tangentIdx m)) (parameterPartial_algebraMap dK (tangentIdx m))
      p (Fact.out : p.Prime)
  have hv' : v ∈ LinearMap.range ((P.map φ).map ε).mulVecLin := by rw [hpoint]; exact hv
  have h := primeMatrix_specialized_range_stable (parameterPartial dK (tangentIdx m))
    (integralConnection K (tangentIdx m)) (P.map φ)
    (matrixConnection_range_stable _ _ _ ((C (tangentIdx m)).map φ) hP')
    p (Fact.out : p.Prime) hD ε v hv'
  rw [primeMatrix_atFermat p ι dK ε (fermatMap_equation dK hdK) m
    (integralConnection K (tangentIdx m)) (integralConnection_spec K (tangentIdx m)) hD,
    hpoint] at h
  exact h

private theorem polynomial_diff_ideal_eq_top {k σ : Type} [Field k] [CharZero k]
    [Fintype σ] [DecidableEq σ]
    (I : Ideal (MvPolynomial σ k)) (hI : I ≠ ⊥)
    (stable : ∀ i p, p ∈ I → pderiv i p ∈ I) : I = ⊤ := by
  classical
  by_contra htop
  have hz : ∀ p : MvPolynomial σ k, p ∈ I → p = 0 := by
    intro p
    induction hn : p.totalDegree using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      intro hp
      have hconst : p = C (p.coeff 0) := by
        by_cases hn0 : n = 0
        · exact totalDegree_eq_zero_iff_eq_C.mp (hn.trans hn0)
        · apply ResidueCoordinateIndependence.constant_of_partials_zero
          intro i
          apply ih (pderiv i p).totalDegree
          · rw [← hn]
            exact ResidueCoordinateIndependence.pderiv_degree_lt p i (by omega)
          · rfl
          · exact stable i p hp
      have hc : p.coeff 0 = 0 := by
        by_contra hc
        apply htop
        apply (Ideal.eq_top_iff_one I).mpr
        have hcp : C (p.coeff 0) ∈ I := hconst ▸ hp
        have hunit := I.mul_mem_left (C ((p.coeff 0)⁻¹)) hcp
        simpa only [← map_mul, inv_mul_cancel₀ hc, map_one] using hunit
      rw [hconst, hc, map_zero]
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  exact hp0 (hz p hp)

private theorem localization_diff_ideal_eq_top {k σ : Type} [Field k] [CharZero k]
    [Fintype σ] [DecidableEq σ]
    (M : Submonoid (MvPolynomial σ k)) (S : Type) [CommRing S] [Algebra ℤ S]
    [Algebra (MvPolynomial σ k) S] [IsLocalization M S]
    (D : σ → Derivation ℤ S S)
    (compatible : ∀ i p, D i (algebraMap (MvPolynomial σ k) S p) =
      algebraMap (MvPolynomial σ k) S (pderiv i p))
    (I : Ideal S) (hI : I ≠ ⊥)
    (stable : ∀ i x, x ∈ I → D i x ∈ I) : I = ⊤ := by
  let J := I.comap (algebraMap (MvPolynomial σ k) S)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
  have hp : p ∈ J := by
    change algebraMap (MvPolynomial σ k) S p ∈ I
    rw [← IsLocalization.mk'_spec S p s]
    exact I.mul_mem_right _ hz
  have hp0 : p ≠ 0 := by
    intro h
    subst p
    exact hz0 (IsLocalization.mk'_zero s)
  have hJ : J ≠ ⊥ := by
    intro h
    exact hp0 (by simpa only [h, Submodule.mem_bot] using hp)
  have htop : J = ⊤ := polynomial_diff_ideal_eq_top J hJ (fun i q hq => by
    change algebraMap (MvPolynomial σ k) S (pderiv i q) ∈ I
    rw [← compatible]
    exact stable i _ hq)
  exact Ideal.comap_eq_top_iff.mp htop

private theorem differential_ideal_eq_top (I : Ideal OpenCoefficients) (hI : I ≠ ⊥)
    (stable : ∀ e x, x ∈ I → openPartial e x ∈ I) : I = ⊤ :=
  localization_diff_ideal_eq_top (Submonoid.powers denominator) OpenCoefficients
    openPartial openPartial_toOpen I hI stable

private theorem rank_specialization_le {s : ℕ}
    (P : Matrix Label (Fin s) OpenCoefficients)
    (B : Fin 40 → Matrix Label Label OpenCoefficients)
    (C : Fin 40 → Matrix (Fin s) (Fin s) OpenCoefficients)
    (h : ∀ e, P.map (openPartial e) = P * C e - B e * P)
    {L₁ L₂ : Type} [Field L₁] [Field L₂]
    (ρ : OpenCoefficients →+* L₁) (τ : OpenCoefficients →+* L₂) :
    (P.map ρ).rank ≤ (P.map τ).rank := by
  classical
  refine exists_rank_witness (P.map ρ) ?_
  intro I J _ hdet _
  apply rank_specialize_ge P (P.map ρ).rank
    (minorIdeal_eq_top openPartial differential_ideal_eq_top P B C h (P.map ρ).rank ⟨I, J, ?_⟩) τ
  intro hz
  apply hdet
  have hd : ((P.map ρ).submatrix I J).det = ρ (P.submatrix I J).det :=
    (ρ.map_det (P.submatrix I J)).symm
  rw [hd, hz, map_zero]

private theorem rank_fermat_eq_generic {s : ℕ}
    (P : Matrix Label (Fin s) OpenCoefficients)
    (B : Fin 40 → Matrix Label Label OpenCoefficients)
    (C : Fin 40 → Matrix (Fin s) (Fin s) OpenCoefficients)
    (h : ∀ e, P.map (openPartial e) = P * C e - B e * P) :
    (P.map fermatEvaluation).rank = (P.map toGeneric).rank :=
  le_antisymm
    (rank_specialization_le P B C h fermatEvaluation toGeneric.toRingHom)
    (rank_specialization_le P B C h toGeneric.toRingHom fermatEvaluation)

private theorem exists_regularFrameKernel_generators_with_rank {result : Prop}
    (use : ∀ (s : ℕ) (P : Matrix Label (Fin s) OpenCoefficients)
      (C : Fin 40 → Matrix (Fin s) (Fin s) OpenCoefficients),
      (∀ e, P.map (openPartial e) = P * C e - regularConnection e * P) →
      (P.map fermatEvaluation).rank = Module.finrank GenericField genericFrameKernel →
      result) : result := by
  classical
  obtain ⟨s, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian regularFrameKernel)
  let P : Matrix Label (Fin s) OpenCoefficients := fun i j => v j i
  have hP : LinearMap.range P.mulVecLin = regularFrameKernel :=
    (Matrix.range_mulVecLin P).trans hv
  have lifts (e : Fin 40) (j : Fin s) :
      (fun i => openPartial e (P i j) + (regularConnection e).mulVec (fun k => P k j) i) ∈
        LinearMap.range P.mulVecLin := by
    rw [hP]
    apply regularFrameKernel_stable e
    rw [← hP, Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose c hc using lifts
  let C : Fin 40 → Matrix (Fin s) (Fin s) OpenCoefficients := fun e i j => c e j i
  have hC (e : Fin 40) : P.map (openPartial e) = P * C e - regularConnection e * P := by
    ext i j
    have he := congrFun (hc e j) i
    change (∑ k, P i k * c e j k) =
      openPartial e (P i j) + ∑ k, regularConnection e i k * P k j at he
    exact eq_sub_iff_add_eq.mpr he.symm
  have hgen : LinearMap.range (P.map toGeneric).mulVecLin = genericFrameKernel :=
    mapped_generator_range genericFrameKernel P hP
  apply use s P C hC
  calc
    (P.map fermatEvaluation).rank = (P.map toGeneric).rank :=
      rank_fermat_eq_generic P regularConnection C hC
    _ = Module.finrank GenericField genericFrameKernel := by
      change Module.finrank GenericField (LinearMap.range (P.map toGeneric).mulVecLin) = _
      rw [hgen]

section RankProfiles

private def paddedA {R s : Type} [Zero R] (P : Matrix Label s R) : Matrix Label s R :=
  fun r j => match r with
    | .inl a => P (.inl a) j
    | .inr _ => 0

private def paddedC {R s : Type} [Zero R] (P : Matrix Label s R) : Matrix Label s R :=
  fun r j => match r with
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr c) => P (.inr (.inr c)) j

/-- Exactly the total, A-projection, and C-projection matrices. -/
private def rankProfileMatrices {R s : Type} [Zero R] (P : Matrix Label s R) :
    Fin 3 → Matrix Label s R := ![P, paddedA P, paddedC P]

private theorem rankProfileMatrices_map {R S s : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (P : Matrix Label s R) (i : Fin 3) :
    (rankProfileMatrices P i).map φ = rankProfileMatrices (P.map φ) i := by
  refine Fin.cases rfl (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i
  · funext r j
    rcases r with a | x
    · rfl
    · exact map_zero φ
  · funext r j
    rcases r with a | (b | c)
    · exact map_zero φ
    · exact map_zero φ
    · rfl

private def subspace {K s : Type} [Field K] [Fintype s] (P : Matrix Label s K) :
    Submodule K (V K) :=
  (LinearMap.range P.mulVecLin).map (totalEquiv K).toLinearMap

private theorem projection_finrank {K n s U W : Type} [Field K] [Fintype n] [Fintype s]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (P Q : Matrix n s K) (e : (n → K) ≃ₗ[K] U)
    (π : U →ₗ[K] W) (ι : W →ₗ[K] U) (hι : Function.Injective ι)
    (hQ : e.toLinearMap.comp Q.mulVecLin =
      ι.comp (π.comp (e.toLinearMap.comp P.mulVecLin))) :
    Module.finrank K (((LinearMap.range P.mulVecLin).map e.toLinearMap).map π) = Q.rank := by
  have hrange : (((LinearMap.range P.mulVecLin).map e.toLinearMap).map π).map ι =
      (LinearMap.range Q.mulVecLin).map e.toLinearMap := by
    simp only [← LinearMap.range_comp, hQ]
  calc
    _ = Module.finrank K ((((LinearMap.range P.mulVecLin).map e.toLinearMap).map π).map ι) :=
      (Submodule.equivMapOfInjective _ hι _).finrank_eq
    _ = Module.finrank K ((LinearMap.range Q.mulVecLin).map e.toLinearMap) :=
      congrArg (fun N : Submodule K U => Module.finrank K N) hrange
    _ = _ := e.finrank_map_eq _

private theorem projectionA_finrank {K s : Type} [Field K] [Fintype s]
    (P : Matrix Label s K) :
    Module.finrank K ((subspace P).map (piA K)) = (paddedA P).rank := by
  apply projection_finrank P (paddedA P) (totalEquiv K) (piA K) (inA K)
    (fun _ _ h => congrArg (piA K) h)
  apply LinearMap.ext
  intro v
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext i
      exact Finset.sum_eq_zero fun j _ => zero_mul (v j)
    · funext i
      exact Finset.sum_eq_zero fun j _ => zero_mul (v j)

private theorem projectionC_finrank {K s : Type} [Field K] [Fintype s]
    (P : Matrix Label s K) :
    Module.finrank K ((subspace P).map (piC K)) = (paddedC P).rank := by
  apply projection_finrank P (paddedC P) (totalEquiv K) (piC K) (inC K)
    (fun _ _ h => congrArg (piC K) h)
  apply LinearMap.ext
  intro v
  apply Prod.ext
  · funext i
    exact Finset.sum_eq_zero fun j _ => zero_mul (v j)
  · apply Prod.ext
    · funext i
      exact Finset.sum_eq_zero fun j _ => zero_mul (v j)
    · rfl

end RankProfiles

private theorem rankProfileMatrices_of_injective_model {A B s : Type} [CommRing A] [CommRing B]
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

/-- **Generic Frame Kernel Dichotomy:** `QcrSymbols.genericFrameKernel` is either `⊥` or `⊤`
in the 168-dimensional generic ordinary de Rham frame `Label → GenericField`. -/
private theorem genericFrameKernel_eq_bot_or_top :
    genericFrameKernel = ⊥ ∨ genericFrameKernel = ⊤ := by
  classical
  refine exists_regularFrameKernel_generators_with_rank ?_
  intro s P C hC hrank
  let d := denominator
  let M := rankProfileMatrices (P.map fermatEvaluation)
  have hdC : IsUnit (integerEvaluation ℂ (fermatPoint ℤ) d) := by
    apply isUnit_iff_ne_zero.mpr
    rw [integerEvaluation_fermat]
    exact fermat_denominator
  have hferm_eq : localizedIntegerEvaluation d (fermatPoint ℤ) hdC = fermatEvaluation := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro p
    change localizedIntegerEvaluation d (fermatPoint ℤ) hdC (toOpen p) = fermatEvaluation (toOpen p)
    rw [localizedIntegerEvaluation_algebraMap, fermatEvaluation_toOpen, integerEvaluation_fermat]
    rfl
  refine finite_integral_model P C
    (fun e => by
      rw [integralConnection_complex]
      change P.map (openPartial e) = P * C e - regularConnection e * P
      exact hC e) M hdC ?_ ?_
  · change P.map fermatEvaluation = P.map (localizedIntegerEvaluation d (fermatPoint ℤ) hdC)
    rw [hferm_eq]
  intro S PS CS hdS0 hPC Q hQ hPS0 bad hbad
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
    exact integral_model_prime_stable (p : ℕ) ι θ hdS0 PS CS hPC m v hv
  have hstable' : ∀ m v, v ∈ LinearMap.range ((Q 0).map θ').mulVecLin →
      (pcurvMatrix κ m).mulVec v ∈ LinearMap.range ((Q 0).map θ').mulVecLin := by
    intro m v hv
    rw [← hPS0] at hv ⊢
    exact integral_model_prime_stable (q : ℕ) κ θ' hdS0 PS CS hPC m v hv
  have hranks (i : Fin 3) :
      (rankProfileMatrices ((Q 0).map θ) i).rank =
        (rankProfileMatrices ((Q 0).map θ') i).rank := by
    rw [← rankProfileMatrices_map, ← rankProfileMatrices_map, ← congrFun hQproj i]
    exact (hθ i).trans (hθ' i).symm
  have hA : Module.finrank L ((subspace ((Q 0).map θ)).map (piA L)) =
      Module.finrank L' ((subspace ((Q 0).map θ')).map (piA L')) := by
    exact (projectionA_finrank ((Q 0).map θ)).trans
      ((hranks 1).trans (projectionA_finrank ((Q 0).map θ')).symm)
  have hCproj : Module.finrank L ((subspace ((Q 0).map θ)).map (piC L)) =
      Module.finrank L' ((subspace ((Q 0).map θ')).map (piC L')) := by
    exact (projectionC_finrank ((Q 0).map θ)).trans
      ((hranks 2).trans (projectionC_finrank ((Q 0).map θ')).symm)
  have hdim : Module.finrank L (LinearMap.range ((Q 0).map θ).mulVecLin) =
      Module.finrank GenericField genericFrameKernel := by
    change ((Q 0).map θ).rank = _
    exact (hθ 0).trans hrank
  obtain (hzero | hfull) := opposite_prime_dichotomy ι κ hp hpsplit hq hqinert
    (LinearMap.range ((Q 0).map θ).mulVecLin) (LinearMap.range ((Q 0).map θ').mulVecLin)
    hstable hstable' hA hCproj
  · left
    apply Submodule.finrank_eq_zero.mp
    rw [← hdim, hzero.1]
    simp
  · right
    apply Submodule.eq_top_of_finrank_eq
    rw [← hdim]
    rw [hfull.1]
    simp [Label]

/-- Nonvanishing of `genericFrameKernel` forces `genericFrameKernel = ⊤`. -/
theorem genericFrameKernel_eq_top_of_ne_bot (h : genericFrameKernel ≠ ⊥) :
    genericFrameKernel = ⊤ :=
  genericFrameKernel_eq_bot_or_top.resolve_left h

end PrimeSpecializationAndAssembly

end QcrArithmeticSimplicity
