import Proposal.FptSexticNormal
import HodgeComputer.Constructions.DoubleOctic.Rank
import HodgeComputer.Constructions.KoszulTrace.KoszulMatrix

/-!
# Norm-contact presentation, `Z₅` Koszul determinant, and 6-entry cubic cover

Packages the 51-parameter norm-contact presentation
`H = Q₁³ + Q₂ g₂ + A² - B²` of `σ`-even sextics, its lifted 5-tuple
`Z₅ = (Q₁², Q₂, g₂, A, B)` whose Koszul determinant equals `(-1/3) R|_{u=0}`,
and the 6-entry presentation `Y₆` of `u³ + H` whose `6 × 6` Jacobian
determinant has `u`-degree at most `1` and specializes at `u = 0` to
`-3 det(jac Z₅)`.
-/

set_option autoImplicit false

namespace FptNormContactData

open MvPolynomial Module Matrix RingTheory.Sequence
  DoubleOctic.Grading DoubleOctic.Labels DoubleOctic.Rank DoubleOctic.Directions
  DoubleOctic.Euler DoubleOctic.Separation DoubleOctic.Presentation DoubleOctic.Homotopy
  DoubleOctic.Koszul KoszulTrace.KoszulMatrix KoszulTrace.GradedChart FptSexticNormal

noncomputable section

/-- Bidegrees of `(Q₁, Q₂, g₂, A, B)`: `(2+, 2+, 4+, 3+, 3-)`. -/
def ncCol : Fin 5 → Grade := ![(2, 0), (2, 0), (4, 0), (3, 0), (3, 1)]

/-- Bidegrees of the lifted 5-tuple `Z₅ = (Q₁², Q₂, g₂, A, B)`: `(4+, 2+, 4+, 3+, 3-)`. -/
def z5Col : Fin 5 → Grade := ![(4, 0), (2, 0), (4, 0), (3, 0), (3, 1)]

/-- Skew-matrix bidegree `z5Col i + z5Col j - sextic`. -/
def z5Pair (i j : Fin 5) : Grade := z5Col i + z5Col j - sextic

theorem z5Pair_symm (i j : Fin 5) : z5Pair i j = z5Pair j i := by
  rw [z5Pair, z5Pair, add_comm]

/-- 51 monomial coordinates of `(Q₁, Q₂, g₂, A, B)`. -/
abbrev NCAxis := Slots ncCol

/-- 44 monomial coordinates of `σ`-even sextics. -/
abbrev Sextic := Label sextic

theorem count_ncAxis : Fintype.card NCAxis = 51 := by
  rw [Fintype.card_sigma]
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, DoubleOctic.Labels.card]
  decide +kernel

theorem count_sextic : Fintype.card Sextic = 44 := count_sextic_even

theorem z5Det_weight : (∑ i, z5Col i) - (∑ i, DoubleOctic.Presentation.row i) = ((12, 1) : Grade) := by
  have hr : DoubleOctic.Presentation.row = ![(1, 0), (1, 0), (1, 1), (1, 1), (0, 0)] := by
    funext i
    cases i using Fin.lastCases
    · rw [DoubleOctic.Presentation.row, Fin.lastCases_last]; rfl
    · rename_i i
      rw [DoubleOctic.Presentation.row, Fin.lastCases_castSucc]
      fin_cases i <;> simp [varWt, wt]
  rw [hr]
  simp only [z5Col, Fin.sum_univ_succ, Fintype.sum_empty]
  decide

section RingFormulas

variable {R : Type*} [CommRing R]

/-- Norm-contact sextic `Q₁³ + Q₂ g₂ + A² - B²`. -/
def ncH (P : Fin 5 → R) : R :=
  P 0 ^ 3 + P 1 * P 2 + P 3 ^ 2 - P 4 ^ 2

/-- Gradient of `ncH` with respect to `(Q₁, Q₂, g₂, A, B)`. -/
def ncGrad (P : Fin 5 → R) : Fin 5 → R :=
  ![3 * P 0 ^ 2, P 2, P 1, 2 * P 3, -(2 * P 4)]

theorem ncChain (D : Derivation ℤ R R) (P : Fin 5 → R) :
    ncGrad P ⬝ᵥ (fun i => D (P i)) = D (ncH P) := by
  simp [ncGrad, ncH, dotProduct, Fin.sum_univ_five, Derivation.leibniz, pow_succ]
  ring

/-- Lifted 5-tuple `Z₅ = (Q₁², Q₂, g₂, A, B)`. -/
def Z5 (P : Fin 5 → R) : Fin 5 → R :=
  ![P 0 ^ 2, P 1, P 2, P 3, P 4]

/-- Induced velocity on `Z₅`: `(2 Q₁ dQ₁, dQ₂, dg₂, dA, dB)`. -/
def z5Vel (P z : Fin 5 → R) : Fin 5 → R :=
  ![2 * P 0 * z 0, z 1, z 2, z 3, z 4]

theorem z5Vel_deriv (D : Derivation ℤ R R) (P : Fin 5 → R) :
    (fun i => D (Z5 P i)) = z5Vel P (fun i => D (P i)) := by
  funext i
  fin_cases i
  · change D (P 0 ^ 2) = 2 * P 0 * D (P 0)
    rw [pow_two, Derivation.leibniz, smul_eq_mul]; ring
  · rfl
  · rfl
  · rfl
  · rfl

end RingFormulas

section FieldFormulas

variable {K L : Type*} [Field K] [Field L]

/-- Bidegree shape for `(Q₁, Q₂, g₂, A, B)`. -/
def NCShape (P : Fin 5 → Poly K) : Prop := ∀ i, Pure (ncCol i) (P i)

/-- Bidegree shape for `Z₅ = (Q₁², Q₂, g₂, A, B)`. -/
def Z5Shape (Z : Fin 5 → Poly K) : Prop := ∀ i, Pure (z5Col i) (Z i)

theorem ncForms_shape (v : NCAxis → K) : NCShape (forms ncCol v) :=
  fun i => pure_assemble (fun a => v ⟨i, a⟩)

theorem NCShape.ncH_pure {P : Fin 5 → Poly K} (h : NCShape P) : Pure sextic (ncH P) := by
  have h0 : Pure sextic (P 0 ^ 3) := by
    have := (h 0).pow 3; rwa [show (3 : ℕ) • ncCol 0 = sextic by decide] at this
  have h1 : Pure sextic (P 1 * P 2) := by
    have := (h 1).mul (h 2); rwa [show ncCol 1 + ncCol 2 = sextic by decide] at this
  have h2 : Pure sextic (P 3 ^ 2) := by
    have := (h 3).pow 2; rwa [show (2 : ℕ) • ncCol 3 = sextic by decide] at this
  have h3 : Pure sextic (P 4 ^ 2) := by
    have := (h 4).pow 2; rwa [show (2 : ℕ) • ncCol 4 = sextic by decide] at this
  exact ((h0.add h1).add h2).sub h3

theorem NCShape.ncGrad_weight {P : Fin 5 → Poly K} (h : NCShape P) (i : Fin 5) :
    Pure (sextic - ncCol i) (ncGrad P i) := by
  fin_cases i
  · change Pure (sextic - ncCol 0) (3 * P 0 ^ 2)
    have h0 := (h 0).pow 2
    rw [show (2 : ℕ) • ncCol 0 = sextic - ncCol 0 by decide] at h0
    simpa [Algebra.smul_def, map_ofNat] using h0.smul (3 : K)
  · change Pure (sextic - ncCol 1) (P 2)
    rw [show sextic - ncCol 1 = ncCol 2 by decide]; exact h 2
  · change Pure (sextic - ncCol 2) (P 1)
    rw [show sextic - ncCol 2 = ncCol 1 by decide]; exact h 1
  · change Pure (sextic - ncCol 3) (2 * P 3)
    have h3 := h 3
    rw [show sextic - ncCol 3 = ncCol 3 by decide]
    simpa [Algebra.smul_def, map_ofNat] using h3.smul (2 : K)
  · change Pure (sextic - ncCol 4) (-(2 * P 4))
    have h4 := h 4
    rw [show sextic - ncCol 4 = ncCol 4 by decide]
    simpa [Algebra.smul_def, map_ofNat] using (h4.smul (2 : K)).neg

theorem NCShape.z5_shape {P : Fin 5 → Poly K} (h : NCShape P) : Z5Shape (Z5 P) := by
  intro i
  fin_cases i
  · change Pure (z5Col 0) (P 0 ^ 2)
    have h0 := (h 0).pow 2
    rwa [show (2 : ℕ) • ncCol 0 = z5Col 0 by decide] at h0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4

theorem NCShape.z5Vel_shape {P z : Fin 5 → Poly K} (hP : NCShape P) (hz : NCShape z) :
    Z5Shape (z5Vel P z) := by
  intro i
  fin_cases i
  · change Pure (z5Col 0) (2 * P 0 * z 0)
    have h0 := (hP 0).mul (hz 0)
    rw [show ncCol 0 + ncCol 0 = z5Col 0 by decide] at h0
    have hmul : 2 * P 0 * z 0 = (2 : K) • (P 0 * z 0) := by
      rw [Algebra.smul_def, map_ofNat, mul_assoc]
    rw [hmul]
    exact h0.smul (2 : K)
  · exact hz 1
  · exact hz 2
  · exact hz 3
  · exact hz 4

theorem Z5Shape.det_pure {Z : Fin 5 → Poly K} (h : Z5Shape Z) (d : Derivation ℤ K K) :
    Pure (12, 1) (jac (five d) Z).det := by
  rw [← z5Det_weight]
  apply pure_det
  intro i j
  change Pure (z5Col i - DoubleOctic.Presentation.row j) (five d j (Z i))
  cases j using Fin.lastCases
  · rw [five_last, DoubleOctic.Presentation.row, Fin.lastCases_last, sub_zero]
    exact (h i).vertical d
  · rw [five_spatial, DoubleOctic.Presentation.row, Fin.lastCases_castSucc]
    exact (h i).partialD _

/-- Linearization of `ncH` at `P`. -/
def ncLinearization (P : Fin 5 → Poly K) : Module.Dual (Poly K) (Fin 5 → Poly K) where
  toFun z := ncGrad P ⬝ᵥ z
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' c z := by rw [RingHom.id_apply, dotProduct_smul]

theorem ncLinearization_deriv (P : Fin 5 → Poly K) (D : Derivation ℤ (Poly K) (Poly K)) :
    ncLinearization P (fun i => D (P i)) = D (ncH P) :=
  ncChain D P

/-- Differential of `ncH` as a `K`-linear map on `Fin 5 → Poly K`. -/
def ncApplyGrad (P : Fin 5 → Poly K) : (Fin 5 → Poly K) →ₗ[K] Poly K where
  toFun z := ncLinearization P z
  map_add' := map_add _
  map_smul' c z := by rw [RingHom.id_apply]; exact (ncLinearization P).map_smul_of_tower c z

theorem pure_ncApplyGrad {P z : Fin 5 → Poly K} (hP : NCShape P) (hz : NCShape z) :
    Pure sextic (ncApplyGrad P z) := by
  change Pure sextic (∑ i, ncGrad P i * z i)
  apply pure_sum
  intro i _
  have h := (hP.ncGrad_weight i).mul (hz i)
  rwa [sub_add_cancel] at h

/-- The `51 → 44` tangent map of `ncH` at `P`. -/
def ncTangent (P : Fin 5 → Poly K) : (NCAxis → K) →ₗ[K] (Sextic → K) :=
  (coefficients sextic).comp ((ncApplyGrad P).comp (forms ncCol))

theorem ncTangent_zero {P : Fin 5 → Poly K} (hP : NCShape P) {z : NCAxis → K}
    (hz : z ∈ LinearMap.ker (ncTangent P)) : ncLinearization P (forms ncCol z) = 0 := by
  apply coefficients_injective (pure_ncApplyGrad hP (ncForms_shape z)) pure_zero
  exact (LinearMap.mem_ker.mp hz).trans (map_zero _).symm

/-- Dual vector `((3/2) Q₁, g₂, Q₂, 2A, -2B)` for the lifted 5-tuple `Z₅`. -/
def z5Grad (P : Fin 5 → Poly K) : Fin 5 → Poly K :=
  ![(3 / 2 : K) • P 0, P 2, P 1, 2 * P 3, -(2 * P 4)]

theorem NCShape.z5Grad_weight {P : Fin 5 → Poly K} (h : NCShape P) (i : Fin 5) :
    Pure (sextic - z5Col i) (z5Grad P i) := by
  fin_cases i
  · change Pure (sextic - z5Col 0) ((3 / 2 : K) • P 0)
    rw [show sextic - z5Col 0 = ncCol 0 by decide]
    exact (h 0).smul _
  · change Pure (sextic - z5Col 1) (P 2)
    rw [show sextic - z5Col 1 = ncCol 2 by decide]; exact h 2
  · change Pure (sextic - z5Col 2) (P 1)
    rw [show sextic - z5Col 2 = ncCol 1 by decide]; exact h 1
  · change Pure (sextic - z5Col 3) (2 * P 3)
    rw [show sextic - z5Col 3 = ncCol 3 by decide]
    simpa [Algebra.smul_def, map_ofNat] using (h 3).smul (2 : K)
  · change Pure (sextic - z5Col 4) (-(2 * P 4))
    rw [show sextic - z5Col 4 = ncCol 4 by decide]
    simpa [Algebra.smul_def, map_ofNat] using ((h 4).smul (2 : K)).neg

/-- Linearization dual functional for `Z₅ = (Q₁², Q₂, g₂, A, B)`. -/
def z5Lin (P : Fin 5 → Poly K) : Module.Dual (Poly K) (Fin 5 → Poly K) where
  toFun z := z5Grad P ⬝ᵥ z
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' c z := by rw [RingHom.id_apply, dotProduct_smul]

theorem z5Lin_basis (P : Fin 5 → Poly K) (j : Fin 5) :
    z5Lin P (Pi.basisFun (Poly K) (Fin 5) j) = z5Grad P j := by
  rw [Pi.basisFun_apply]
  exact dotProduct_single_one (z5Grad P) j

theorem z5Lin_vel [CharZero K] (P z : Fin 5 → Poly K) :
    z5Lin P (z5Vel P z) = ncLinearization P z := by
  simp only [z5Lin, ncLinearization, LinearMap.coe_mk, AddHom.coe_mk, dotProduct,
    Fin.sum_univ_five, z5Grad, z5Vel, ncGrad, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h32 : ((3 / 2 : K) • P 0) * (2 * P 0 * z 0) = 3 * P 0 ^ 2 * z 0 := by
    have hc : (algebraMap K (Poly K) (3 / 2)) * 2 = 3 := by
      rw [← map_ofNat (algebraMap K (Poly K)) 2, ← map_mul]
      have hq : (3 / 2 : K) * 2 = 3 := by norm_num
      rw [hq, map_ofNat]
    rw [Algebra.smul_def]
    calc (algebraMap K (Poly K) (3 / 2) * P 0) * (2 * P 0 * z 0)
        = (algebraMap K (Poly K) (3 / 2) * 2) * P 0 ^ 2 * z 0 := by ring
      _ = 3 * P 0 ^ 2 * z 0 := by rw [hc]
  rw [h32]

theorem z5Lin_deriv [CharZero K] (P : Fin 5 → Poly K) (D : Derivation ℤ (Poly K) (Poly K)) :
    z5Lin P (fun i => D (Z5 P i)) = D (ncH P) := by
  have hz : (fun i => D (Z5 P i)) = z5Vel P (fun i => D (P i)) := z5Vel_deriv D P
  rw [hz, z5Lin_vel, ncLinearization_deriv]

/-- Graded skew boundary condition for `z5Vel P z` against `z5Grad P`. -/
def Boundary5 (P z : Fin 5 → Poly K) : Prop :=
  ∃ C : Matrix (Fin 5) (Fin 5) (Poly K),
    (∀ i, C i i = 0) ∧ (∀ i j, C i j = -C j i) ∧ (∀ i j, Pure (z5Pair i j) (C i j)) ∧
      ∀ i, z5Vel P z i = ∑ j, z5Grad P j * C i j

theorem graded_boundary5 {P z : Fin 5 → Poly K} (hP : NCShape P) (hz : NCShape z)
    {B : ExteriorAlgebra (Poly K) (Fin 5 → Poly K)}
    (h : CliffordAlgebra.contractLeft (z5Lin P) B = ExteriorAlgebra.ι (Poly K) (z5Vel P z)) :
    Boundary5 P z := by
  obtain ⟨A, hd, hs, he⟩ := boundary_matrix (z5Lin P) h
  refine ⟨Matrix.of (fun i j => cut (z5Pair i j) (A i j)), ?_, ?_, ?_, ?_⟩
  · intro i; rw [Matrix.of_apply, hd, map_zero]
  · intro i j; rw [Matrix.of_apply, Matrix.of_apply, z5Pair_symm, hs, map_neg]
  · exact fun _ _ => pure_cut _ _
  · intro i
    have hi := congrArg (cut (z5Col i) (K := K)) (he i)
    rw [((hP.z5Vel_shape hz) i).cut_eq, map_sum] at hi
    refine hi.trans (Finset.sum_congr rfl ?_)
    intro j _
    rw [z5Lin_basis, (hP.z5Grad_weight j).cut_mul, Matrix.of_apply,
      show z5Col i - (sextic - z5Col j) = z5Pair i j by unfold z5Pair; abel]

/-- Koszul detection: any non-`Boundary5` vertical velocity yields `det(jac Z₅) ∉ gradient (ncH P)`. -/
theorem survives_Z5 [CharZero K] {P : Fin 5 → Poly K} (hP : NCShape P)
    (d : Derivation ℤ K K) (hk : vertical d (ncH P) = 0)
    (hreg : RegularGradient (ncH P)) (hb : ¬ Boundary5 P (fun i => vertical d (P i))) :
    (jac (five d) (Z5 P)).det ∉ gradient (ncH P) := by
  let A := fun (j : Fin 4) (i : Fin 5) => partialD K j (Z5 P i)
  let z := fun i => vertical d (Z5 P i)
  have hz : z = z5Vel P (fun i => vertical d (P i)) := z5Vel_deriv (vertical d) P
  have he (j : Fin 4) : z5Lin P (A j) = partialD K j (ncH P) := z5Lin_deriv P _
  have hr : IsWeaklyRegular (Poly K)
      [z5Lin P (A 3), z5Lin P (A 2), z5Lin P (A 1), z5Lin P (A 0)] := by
    rw [he, he, he, he]; exact hreg
  have hh : z5Lin P z = 0 := (z5Lin_deriv P _).trans hk
  have hn := determinant_ne (z5Lin P) (A 0) (A 1) (A 2) (A 3) z hr hh
    (fun _ h => hb (graded_boundary5 hP (fun i => (hP i).vertical d) (hz ▸ h)))
  have hmat : (jac (five d) (Z5 P)).transpose = Matrix.of ![A 0, A 1, A 2, A 3, z] := by
    ext i j; fin_cases i <;> rfl
  rw [he, he, he, he] at hn
  rw [← Matrix.det_transpose, hmat, gradient_list]
  exact hn

/-- The 6-entry cubic-cover presentation `Y₆` of `u³ + ncH P` in `Poly5 K`. -/
def ncY6 (P : Fin 5 → Poly K) : Fin 6 → Poly5 K :=
  let u : Poly5 K := X (Fin.last 4)
  let e := embed4 K
  ![u + e (P 0), u ^ 2 - u * e (P 0) + e (P 0) ^ 2,
    e (P 1), e (P 2), e (P 3) + e (P 4), e (P 3) - e (P 4)]

theorem qform_ncY6 (P : Fin 5 → Poly K) :
    qform (ncY6 P) = cubicCover (ncH P) := by
  simp only [qform, ncY6, cubicCover, ncH, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_add, map_sub, map_mul, map_pow]
  ring

private theorem evalU0_vertical (d : Derivation ℤ K K) (p : Poly5 K) :
    evalU0 K (vertical d p) = vertical d (evalU0 K p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [evalU0]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, vertical_X, mul_zero, zero_add,
      map_mul, map_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    cases i using Fin.lastCases with
    | last => rw [evalU0_X_last]; simp
    | cast j => rw [evalU0_X_castSucc, vertical_X]; simp

private theorem evalU0_pderiv_castSucc (i : Fin 4) (p : Poly5 K) :
    evalU0 K (partialD K i.castSucc p) = partialD K i (evalU0 K p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [evalU0]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    cases j using Fin.lastCases with
    | last =>
      rw [evalU0_X_last, partialD_X, ite_eq_right (Fin.castSucc_ne_last i).symm]
      simp
    | cast k =>
      rw [evalU0_X_castSucc, partialD_X, partialD_X]
      by_cases h : k = i
      · subst h; simp
      · have h' : k.castSucc ≠ i.castSucc := fun e => h (Fin.castSucc_injective _ e)
        simp [h, h']

private theorem evalU0_six_embed4 (d : Derivation ℤ K K) (j : Fin 6) (p : Poly K) :
    evalU0 K (six d j (embed4 K p)) =
      Fin.cases (five d 0 p)
        (Fin.cases (five d 1 p)
          (Fin.cases (five d 2 p)
            (Fin.cases (five d 3 p)
              (Fin.cases 0 (fun _ => five d 4 p))))) j := by
  fin_cases j
  · change evalU0 K (partialD K (0 : Fin 4).castSucc (embed4 K p)) = partialD K 0 p
    rw [pderiv_embed4_castSucc, evalU0_embed4]
  · change evalU0 K (partialD K (1 : Fin 4).castSucc (embed4 K p)) = partialD K 1 p
    rw [pderiv_embed4_castSucc, evalU0_embed4]
  · change evalU0 K (partialD K (2 : Fin 4).castSucc (embed4 K p)) = partialD K 2 p
    rw [pderiv_embed4_castSucc, evalU0_embed4]
  · change evalU0 K (partialD K (3 : Fin 4).castSucc (embed4 K p)) = partialD K 3 p
    rw [pderiv_embed4_castSucc, evalU0_embed4]
  · change evalU0 K (partialD K (Fin.last 4) (embed4 K p)) = 0
    rw [pderiv_embed4_last, map_zero]
  · change evalU0 K (vertical d (embed4 K p)) = vertical d p
    rw [evalU0_vertical, evalU0_embed4]

/-- Evaluating the `6 × 6` Jacobian determinant of `ncY6 P` at `u = 0` yields
`-3 * det(jac Z₅ P)`. -/
theorem evalU0_jac6_det (d : Derivation ℤ K K) (P : Fin 5 → Poly K) :
    evalU0 K (jac (six d) (ncY6 P)).det = (-3 : K) • (jac (five d) (Z5 P)).det := by
  let M : Matrix (Fin 6) (Fin 6) (Poly K) := (jac (six d) (ncY6 P)).map (evalU0 K).toRingHom
  have hmap : evalU0 K (jac (six d) (ncY6 P)).det = M.det := by
    simpa [M] using (RingHom.map_det (evalU0 K).toRingHom (jac (six d) (ncY6 P)))
  rw [hmap]
  -- Row 1 - (2 * P 0) • Row 0 has only entry (1, 4) = -3 * P 0!
  let M₁ : Matrix (Fin 6) (Fin 6) (Poly K) :=
    M.updateRow 1 (M 1 - (2 * P 0) • M 0)
  have hd1 : M₁.det = M.det := by
    have hne : (1 : Fin 6) ≠ 0 := by decide
    simpa [M₁, sub_eq_add_neg, neg_smul] using
      Matrix.det_updateRow_add_smul_self M hne (-(2 * P 0))
  rw [← hd1]
  -- Helper: compute entries of M 0 and M 1 explicitly
  have hM0_col (j : Fin 6) : M 0 j =
      if j = 4 then 1 else evalU0 K (six d j (embed4 K (P 0))) := by
    change evalU0 K (six d j (X (Fin.last 4) + embed4 K (P 0))) = _
    rw [map_add, map_add]
    fin_cases j
    · change evalU0 K (partialD K (0 : Fin 4).castSucc (X (Fin.last 4))) + _ = _
      rw [partialD_X, ite_eq_right (by decide), map_zero, zero_add]; rfl
    · change evalU0 K (partialD K (1 : Fin 4).castSucc (X (Fin.last 4))) + _ = _
      rw [partialD_X, ite_eq_right (by decide), map_zero, zero_add]; rfl
    · change evalU0 K (partialD K (2 : Fin 4).castSucc (X (Fin.last 4))) + _ = _
      rw [partialD_X, ite_eq_right (by decide), map_zero, zero_add]; rfl
    · change evalU0 K (partialD K (3 : Fin 4).castSucc (X (Fin.last 4))) + _ = _
      rw [partialD_X, ite_eq_right (by decide), map_zero, zero_add]; rfl
    · change evalU0 K (partialD K (Fin.last 4) (X (Fin.last 4))) +
        evalU0 K (partialD K (Fin.last 4) (embed4 K (P 0))) = 1
      rw [partialD_X, ite_eq_left rfl, pderiv_embed4_last, map_one, map_zero, add_zero]
    · change evalU0 K (vertical d (X (Fin.last 4))) + _ = _
      rw [vertical_X, map_zero, zero_add]; rfl
  have hM1_row (j : Fin 6) : M₁ 1 j = if j = 4 then -(3 * P 0) else 0 := by
    simp only [M₁, Matrix.updateRow_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM0_col]
    change evalU0 K (six d j (X (Fin.last 4) ^ 2 - X (Fin.last 4) * embed4 K (P 0) +
      embed4 K (P 0) ^ 2)) - _ = _
    have hexp : ∀ δ : Derivation ℤ (Poly5 K) (Poly5 K),
        evalU0 K (δ (X (Fin.last 4) ^ 2 - X (Fin.last 4) * embed4 K (P 0) + embed4 K (P 0) ^ 2)) =
        -(evalU0 K (δ (X (Fin.last 4))) * P 0) + 2 * P 0 * evalU0 K (δ (embed4 K (P 0))) := by
      intro δ
      simp only [map_add, map_sub, pow_two, Derivation.leibniz, smul_eq_mul, map_mul,
        evalU0_embed4]
      rw [evalU0_X_last]
      ring
    rw [hexp]
    fin_cases j
    · change -(evalU0 K (partialD K (0 : Fin 4).castSucc (X (Fin.last 4))) * P 0) + _ - _ = 0
      rw [partialD_X, ite_eq_right (by decide), map_zero, zero_mul, neg_zero, zero_add,
        ite_eq_right (by decide), sub_self]
    · change -(evalU0 K (partialD K (1 : Fin 4).castSucc (X (Fin.last 4))) * P 0) + _ - _ = 0
      rw [partialD_X, ite_eq_right (by decide), map_zero, zero_mul, neg_zero, zero_add,
        ite_eq_right (by decide), sub_self]
    · change -(evalU0 K (partialD K (2 : Fin 4).castSucc (X (Fin.last 4))) * P 0) + _ - _ = 0
      rw [partialD_X, ite_eq_right (by decide), map_zero, zero_mul, neg_zero, zero_add,
        ite_eq_right (by decide), sub_self]
    · change -(evalU0 K (partialD K (3 : Fin 4).castSucc (X (Fin.last 4))) * P 0) + _ - _ = 0
      rw [partialD_X, ite_eq_right (by decide), map_zero, zero_mul, neg_zero, zero_add,
        ite_eq_right (by decide), sub_self]
    · change -(evalU0 K (partialD K (Fin.last 4) (X (Fin.last 4))) * P 0) +
        2 * P 0 * evalU0 K (partialD K (Fin.last 4) (embed4 K (P 0))) -
        2 * P 0 * (if (4 : Fin 6) = 4 then 1 else _) = -(3 * P 0)
      rw [partialD_X, ite_eq_left rfl, pderiv_embed4_last, map_one, map_zero, ite_eq_left rfl]
      ring
    · change -(evalU0 K (vertical d (X (Fin.last 4))) * P 0) + _ - _ = 0
      rw [vertical_X, map_zero, zero_mul, neg_zero, zero_add, ite_eq_right (by decide), sub_self]
  -- Expand M₁.det along row 1!
  rw [Matrix.det_succ_row M₁ 1, Finset.sum_eq_single (4 : Fin 6)]
  · rw [hM1_row, ite_eq_left rfl]
    -- The 5×5 minor N = M₁.submatrix (1 : Fin 6).succAbove (4 : Fin 6).succAbove is jac (five d) Y5!
    let N : Matrix (Fin 5) (Fin 5) (Poly K) :=
      M₁.submatrix (1 : Fin 6).succAbove (4 : Fin 6).succAbove
    have hsign : (-1 : Poly K) ^ ((1 : Fin 6).val + (4 : Fin 6).val) * -(3 * P 0) = 3 * P 0 := by
      norm_num
    change (-1 : Poly K) ^ ((1 : Fin 6).val + (4 : Fin 6).val) * -(3 * P 0) * N.det = _
    rw [hsign]
    -- Compare N with jac (five d) ![P 0, P 1, P 2, P 3 + P 4, P 3 - P 4]
    have hN : N = jac (five d) ![P 0, P 1, P 2, P 3 + P 4, P 3 - P 4] := by
      apply Matrix.ext; intro r c
      have hr : (1 : Fin 6).succAbove r ≠ 1 := Fin.succAbove_ne 1 r
      have hc : (4 : Fin 6).succAbove c ≠ 4 := Fin.succAbove_ne 4 c
      simp only [N, M₁, Matrix.submatrix_apply, Matrix.updateRow_ne hr]
      fin_cases r
      · change M 0 ((4 : Fin 6).succAbove c) = five d c (P 0)
        rw [hM0_col, ite_eq_right hc, evalU0_six_embed4]
        fin_cases c <;> rfl
      · change evalU0 K (six d ((4 : Fin 6).succAbove c) (embed4 K (P 1))) = five d c (P 1)
        rw [evalU0_six_embed4]; fin_cases c <;> rfl
      · change evalU0 K (six d ((4 : Fin 6).succAbove c) (embed4 K (P 2))) = five d c (P 2)
        rw [evalU0_six_embed4]; fin_cases c <;> rfl
      · change evalU0 K (six d ((4 : Fin 6).succAbove c) (embed4 K (P 3) + embed4 K (P 4))) =
          five d c (P 3 + P 4)
        rw [← map_add, evalU0_six_embed4]; fin_cases c <;> rfl
      · change evalU0 K (six d ((4 : Fin 6).succAbove c) (embed4 K (P 3) - embed4 K (P 4))) =
          five d c (P 3 - P 4)
        rw [← map_sub, evalU0_six_embed4]; fin_cases c <;> rfl
    -- Now relate 3 * P 0 * det(jac (five d) ![P 0, P 1, P 2, P 3 + P 4, P 3 - P 4]) to (-3) • det(jac Z5)!
    -- First: det(jac ![P 0, P 1, P 2, P 3 + P 4, P 3 - P 4]) = (-2) * det(jac P) via row-ops on rows 3, 4!
    let A : Matrix (Fin 5) (Fin 5) (Poly K) := jac (five d) P
    let Lmat : Matrix (Fin 5) (Fin 5) (Poly K) :=
      !![1, 0, 0, 0, 0;
         0, 1, 0, 0, 0;
         0, 0, 1, 0, 0;
         0, 0, 0, 1, 1;
         0, 0, 0, 1, -1]
    have hLA : N = Lmat * A := by
      rw [hN]
      apply Matrix.ext; intro r c
      match r with
      | 0 | 1 | 2 =>
        simp [jac, Lmat, A, Matrix.mul_apply, Fin.sum_univ_five]
      | 3 =>
        simp [jac, Lmat, A, Matrix.mul_apply, Fin.sum_univ_five]
        exact map_add (five d c) (P 3) (P 4)
      | 4 =>
        simp [jac, Lmat, A, Matrix.mul_apply, Fin.sum_univ_five]
        exact (map_sub (five d c) (P 3) (P 4)).trans (sub_eq_add_neg _ _)
    have hLdet : Lmat.det = -2 := by
      simp [Lmat, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
        Fin.succAbove]
      ring
    -- Next: jac (five d) (Z5 P) = diag(2 * P 0, 1, 1, 1, 1) * A!
    let Dmat : Matrix (Fin 5) (Fin 5) (Poly K) := Matrix.diagonal ![2 * P 0, 1, 1, 1, 1]
    have hDA : jac (five d) (Z5 P) = Dmat * A := by
      apply Matrix.ext; intro r c
      rw [Matrix.diagonal_mul]
      fin_cases r
      · change five d c (P 0 ^ 2) = 2 * P 0 * five d c (P 0)
        rw [pow_two, Derivation.leibniz]; simp; ring
      · simp [jac, Z5, A]
      · simp [jac, Z5, A]
      · simp [jac, Z5, A]
      · simp [jac, Z5, A]
    have hDdet : Dmat.det = 2 * P 0 := by
      simp [Dmat, Matrix.det_diagonal, Fin.prod_univ_five]
    rw [hLA, Matrix.det_mul, hLdet, hDA, Matrix.det_mul, hDdet]
    rw [Algebra.smul_def, map_neg, map_ofNat]
    ring
  · intro j _ hj
    rw [hM1_row, ite_eq_right hj, mul_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The `u`-degree of `(jac (six d) (ncY6 P)).det` (viewed in `Polynomial (Poly K)`) is at most `1`. -/
theorem natDegree_u_jac6_det (d : Derivation ℤ K K) (P : Fin 5 → Poly K) :
    ((finSuccEquivLast K 4) (jac (six d) (ncY6 P)).det).natDegree ≤ 1 := by
  let e := finSuccEquivLast K 4
  have hdeg_embed (p : Poly K) : (e (embed4 K p)).natDegree ≤ 0 := by
    have he : e (embed4 K p) = Polynomial.C p := by
      induction p using MvPolynomial.induction_on with
      | C c => simp [e, embed4]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp => simp [map_mul, hp, embed4_X, e, finSuccEquivLast_X_castSucc]
    rw [he, Polynomial.natDegree_C]
  have h6e (c : Fin 6) (p : Poly K) : (e (six d c (embed4 K p))).natDegree ≤ 0 := by
    cases c using Fin.lastCases with
    | last =>
      have hv : vertical d (embed4 K p) = embed4 K (vertical d p) := by
        induction p using MvPolynomial.induction_on with
        | C a => simp [embed4]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a i ha =>
          rw [map_mul, embed4_X, Derivation.leibniz, vertical_X, smul_zero, zero_add, ha,
            Derivation.leibniz, vertical_X, smul_zero, zero_add, smul_eq_mul, smul_eq_mul,
            map_mul, embed4_X]
      rw [six_last, hv]; exact hdeg_embed _
    | cast c' =>
      rw [six_spatial]
      cases c' using Fin.lastCases with
      | last => rw [pderiv_embed4_last, map_zero]; simp
      | cast j => rw [pderiv_embed4_castSucc]; exact hdeg_embed _
  have hdX (c : Fin 6) : (e (six d c (X (Fin.last 4)))).natDegree ≤ 0 := by
    cases c using Fin.lastCases with
    | last => rw [six_last, vertical_X, map_zero]; simp
    | cast c' =>
      rw [six_spatial, partialD_X]
      cases c' using Fin.lastCases with
      | last => rw [ite_eq_left rfl, map_one]; simp
      | cast j => rw [ite_eq_right (Fin.castSucc_ne_last j).symm, map_zero]; simp
  have hdeg_row_ne1 (r : Fin 6) (hr : r ≠ 1) (c : Fin 6) :
      (e (jac (six d) (ncY6 P) r c)).natDegree ≤ 0 := by
    match r with
    | 0 =>
      change (e (six d c (X (Fin.last 4) + embed4 K (P 0)))).natDegree ≤ 0
      rw [map_add, map_add]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (hdX c) (h6e c _))
    | 1 => exact (hr rfl).elim
    | 2 => exact h6e c (P 1)
    | 3 => exact h6e c (P 2)
    | 4 =>
      change (e (six d c (embed4 K (P 3) + embed4 K (P 4)))).natDegree ≤ 0
      rw [← map_add]; exact h6e c (P 3 + P 4)
    | 5 =>
      change (e (six d c (embed4 K (P 3) - embed4 K (P 4)))).natDegree ≤ 0
      rw [← map_sub]; exact h6e c (P 3 - P 4)
  have hdeg_row1 (c : Fin 6) : (e (jac (six d) (ncY6 P) 1 c)).natDegree ≤ 1 := by
    have hX : (e (X (Fin.last 4))).natDegree ≤ 1 := by
      rw [show e (X (Fin.last 4)) = Polynomial.X from finSuccEquivLast_X_last 4]
      simp
    change (e (six d c (X (Fin.last 4) ^ 2 - X (Fin.last 4) * embed4 K (P 0) +
      embed4 K (P 0) ^ 2))).natDegree ≤ 1
    have hform : six d c (X (Fin.last 4) ^ 2 - X (Fin.last 4) * embed4 K (P 0) +
        embed4 K (P 0) ^ 2) =
        (2 * X (Fin.last 4) - embed4 K (P 0)) * six d c (X (Fin.last 4)) +
        (-X (Fin.last 4) + 2 * embed4 K (P 0)) * six d c (embed4 K (P 0)) := by
      simp only [map_add, map_sub, pow_two, Derivation.leibniz, smul_eq_mul]; ring
    rw [hform, map_add, map_mul, map_mul]
    have h2X : (e (2 * X (Fin.last 4) - embed4 K (P 0))).natDegree ≤ 1 := by
      rw [map_sub, map_mul, map_ofNat]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ((hdeg_embed _).trans (by omega)))
      exact (Polynomial.natDegree_mul_le).trans (by
        have h2 : (2 : Polynomial (Poly K)).natDegree ≤ 0 := by simp
        omega)
    have hnegX : (e (-X (Fin.last 4) + 2 * embed4 K (P 0))).natDegree ≤ 1 := by
      rw [map_add, map_neg, map_mul, map_ofNat]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rwa [Polynomial.natDegree_neg]
      · exact (Polynomial.natDegree_mul_le).trans (by
          have h2 : (2 : Polynomial (Poly K)).natDegree ≤ 0 := by simp
          have := hdeg_embed (P 0); omega)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_mul_le).trans (by have := hdX c; omega))
      ((Polynomial.natDegree_mul_le).trans (by have := h6e c (P 0); omega)))
  rw [Matrix.det_apply, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hsign : ((Equiv.Perm.sign σ : ℤ) : Polynomial (Poly K)).natDegree ≤ 0 := by simp
  have hprod : (∏ i : Fin 6, e (jac (six d) (ncY6 P) (σ i) i)).natDegree ≤
      ∑ i : Fin 6, (e (jac (six d) (ncY6 P) (σ i) i)).natDegree :=
    Polynomial.natDegree_prod_le _ _
  have hsum : ∑ i : Fin 6, (e (jac (six d) (ncY6 P) (σ i) i)).natDegree ≤ 1 := by
    have hsplit : ∑ i : Fin 6, (e (jac (six d) (ncY6 P) (σ i) i)).natDegree ≤
        ∑ i : Fin 6, if σ i = 1 then 1 else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : σ i = 1
      · rw [ite_eq_left h, h]; exact hdeg_row1 i
      · rw [ite_eq_right h]; exact hdeg_row_ne1 (σ i) h i
    refine hsplit.trans ?_
    have hiff : ∀ i : Fin 6, (σ i = 1) ↔ (σ.symm 1 = i) := fun i => by
      constructor
      · intro h; rw [← h, Equiv.symm_apply_apply]
      · intro h; rw [← h, Equiv.apply_symm_apply]
    simp_rw [hiff]
    rw [Finset.sum_ite_eq Finset.univ (σ.symm 1) (fun _ => 1)]
    simp
  exact (add_le_add hsign (hprod.trans hsum)).trans (by norm_num)

end FieldFormulas

end

end FptNormContactData
