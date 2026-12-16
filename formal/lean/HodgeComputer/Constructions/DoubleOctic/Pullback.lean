import HodgeComputer.Constructions.DoubleOctic.Legal

/-!
# Pulling divergence through a squared Jacobian

Use the shared Piola theorem in the ambient function field. If the
squared determinant is H + F R, the correction from the normal
component A is controlled by A R modulo F. Keep the quotient explicit
to check regularity in the local ring.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Pullback

open DoubleOctic.Legal ResidueCalculus Matrix
noncomputable section

abbrev I := Fin 6

variable {K : Type*} [Field K]

def act (D : I → Derivation ℤ K K) (v : I → K) (x : K) : K :=
  ∑ j, v j * D j x

def coords (D : I → Derivation ℤ K K) (N : Matrix I I K) (j : I) :
    Derivation ℤ K K := ∑ i, N i j • D i

theorem chain (D : I → Derivation ℤ K K) (N : Matrix I I K) (j : I) (x : K) :
    coords D N j x = ∑ i, N i j * D i x := by
  suffices h : ∀ s : Finset I, (∑ i ∈ s, N i j • D i) x =
      ∑ i ∈ s, N i j * D i x from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, ih]

theorem square_density (D : I → Derivation ℤ K K) (v : I → K) (J : K) (hj : J ≠ 0) :
    2 * J ^ 2 * residueDivergence D J v =
      2 * J ^ 2 * fieldDivergence D v - act D v (J ^ 2) := by
  have hs : act D v (J ^ 2) = (2 * J) * act D v J := by
    unfold act
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [sq, Derivation.leibniz, smul_eq_mul]
    ring
  rw [hs, residueDivergence, act]
  field_simp

theorem expand (D : I → Derivation ℤ K K) (v : I → K) (H F R : K) :
    act D v (H + F * R) = act D v H + act D v F * R + F * act D v R := by
  unfold act
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem transform (D : I → Derivation ℤ K K) (M N : Matrix I I K)
    (hMN : M * N = 1) (hNM : N * M = 1) (hj : M.det ≠ 0)
    (mix : ∀ i j k, D k (M j i) = D i (M j k)) (v : I → K) :
    residueDivergence (coords D N) M.det v = fieldDivergence D (N *ᵥ v) := by
  have he : (fun j => ∑ i, ((N *ᵥ v) i / 1) * M j i) = v := by
    calc
      _ = M *ᵥ (N *ᵥ v) := by
        ext j
        simp only [div_one, mulVec, dotProduct, mul_comm]
      _ = v := by rw [mulVec_mulVec, hMN, one_mulVec]
  have ht := residue_piola D (coords D N) M N M.det 1 hj one_ne_zero
    (mul_one _).symm hMN hNM (chain D N) mix (N *ᵥ v)
  rwa [he, div_one] at ht

theorem factor (D : I → Derivation ℤ K K) (v : I → K) (J H G F A R S : K)
    (hj : J ≠ 0) (hdet : J ^ 2 = H + F * R) (hsource : A * R + 2 * G = F * S)
    (hn : act D v F = A)
    (he : 2 * H * fieldDivergence D v - act D v H = -(2 * G)) :
    2 * J ^ 2 * residueDivergence D J v =
      F * (2 * R * fieldDivergence D v - act D v R - S) := by
  rw [square_density D v J hj, hdet, expand, hn]
  linear_combination he - hsource

variable [Algebra R K] [IsFractionRing R K]

def jac (U : I → K) : Matrix I I K := Matrix.of fun i j => dz K j (U i)

theorem mix (U : I → K) (i j k : I) :
    dz K k (jac U j i) = dz K i (jac U j k) := mixed K k i _

theorem row {U : I → K} {N : Matrix I I K} (hMN : jac U * N = 1) (i j : I) :
    coords (dz K) N j (U i) = if i = j then 1 else 0 := by
  rw [chain, ← Matrix.one_apply (α := K), ← hMN, Matrix.mul_apply]
  simp only [jac, of_apply, mul_comm]

theorem normal {U : I → K} {N : Matrix I I K} (hMN : jac U * N = 1)
    (v : I → K) (i : I) : act (coords (dz K) N) v (U i) = v i := by
  simp [act, row hMN]

theorem normal_pull {U : I → K} {N : Matrix I I K} (hMN : jac U * N = 1)
    (v : I → K) (i : I) : act (dz K) (N *ᵥ v) (U i) = v i := by
  have h := congrFun (show jac U *ᵥ (N *ᵥ v) = v by rw [mulVec_mulVec, hMN, one_mulVec]) i
  simpa only [act, mulVec, dotProduct, jac, of_apply, mul_comm] using h

end
end DoubleOctic.Pullback
