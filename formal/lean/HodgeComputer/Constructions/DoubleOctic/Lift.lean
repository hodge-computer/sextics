import HodgeComputer.Constructions.DoubleOctic.Pullback
import HodgeComputer.Constructions.DoubleOctic.Octic

/-!
# A sufficient coordinate criterion for a sextic certificate

Supply an invertible coordinate chart, the branch identity to first
order, and a regular embedding of the four-variable rational field.
The octic theorem supplies the missing field, and the inverse Jacobian
lifts it. All regularity assertions refer to the prime of the sextic.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Lift

open DoubleOctic.Legal DoubleOctic.Pullback ResidueCalculus Matrix DoubleOctic.Euler DoubleOctic.Grading DoubleOctic.SeedRelation
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  {F A : R} {U : I → K} {N : Matrix I I K}

omit [CharZero K] in
theorem coord_regular (hf : Prime F) (hN : ∀ i j, N i j ∈ localRing K hf)
    (j : I) {x : K} (hx : x ∈ localRing K hf) :
    coords (dz K) N j x ∈ localRing K hf := by
  rw [chain]
  exact (localRing K hf).sum_mem fun i _ =>
    (localRing K hf).mul_mem (hN i j) (regular K hf hx i)

/-- Once the transformed field solves the first-order identity, the
Piola formula and legal clearing give the existential certificate. -/
theorem finish (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 6) (hf : Prime F)
    (i : I) (hi : ¬ F ∣ MvPolynomial.pderiv i F)
    (hU : U 0 = algebraMap R K F) (hMN : jac U * N = 1) (hNM : N * jac U = 1)
    (hj : (jac U).det ≠ 0) (hu : (2 * (jac U).det ^ 2)⁻¹ ∈ localRing K hf)
    (hN : ∀ i j, N i j ∈ localRing K hf)
    (H G r s : K) (hr : r ∈ localRing K hf) (hs : s ∈ localRing K hf)
    (hdet : (jac U).det ^ 2 = H + U 0 * r)
    (hsource : algebraMap R K A * r + 2 * G = U 0 * s)
    (v : I → K) (hv : ∀ j, v j ∈ localRing K hf) (ha : v 0 = algebraMap R K A)
    (he : 2 * H * fieldDivergence (coords (dz K) N) v - act (coords (dz K) N) v H =
      -(2 * G)) : HodgeComputer.HasCertificate F 1 A := by
  let E := coords (dz K) N
  let S := localRing K hf
  let q := 2 * r * fieldDivergence E v - act E v r - s
  have hd : fieldDivergence E v ∈ S := S.sum_mem fun j _ => coord_regular hf hN _ (hv j)
  have ht : act E v r ∈ S :=
    S.sum_mem fun j _ => S.mul_mem (hv j) (coord_regular hf hN _ hr)
  have hq : q ∈ S := S.sub_mem (S.sub_mem (S.mul_mem (S.mul_mem
    (show (2 : K) ∈ S by simp) hr) hd) ht) hs
  refine certificate hF hA hf i hi (N *ᵥ v) (q * (2 * (jac U).det ^ 2)⁻¹)
    (fun j => S.sum_mem (t := Finset.univ) fun k _ => S.mul_mem (hN j k) (hv k)) (S.mul_mem hq hu) ?_ ?_
  · rw [← hU, ← ha]
    exact normal_pull hMN v 0
  · have ht := factor E v _ _ _ _ _ _ _ hj hdet hsource
      ((normal hMN v 0).trans ha) he
    rw [transform (dz K) _ N hMN hNM hj (mix U) v, hU] at ht
    rw [← mul_assoc, ← div_eq_mul_inv, eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj)),
      mul_comm]
    exact ht

variable {k : Type} [Field k] [CharZero k] {B : Type*} [Field B] [CharZero B]
  [Algebra (Poly k) B] [IsFractionRing (Poly k) B]

/-- The first two coordinates are the sextic and the parameter λ.
The vector has zero λ-component. -/
def velocity (a : K) (φ : B →+* K) (w : Fin 4 → B) : I → K :=
  vecCons a (vecCons 0 (φ ∘ w))

omit [Algebra R K] [IsFractionRing R K] in
theorem transport (D : I → Derivation ℤ K K) (φ : B →+* K)
    (h₀ : ∀ x, D 0 (φ x) = 0)
    (hx : ∀ (j : Fin 4) x, D j.succ.succ (φ x) = φ (dx k B j x))
    (a : K) (ha : D 0 a = 0) (H G : Poly k)
    (hH : Pure (8,0) H) (hn : H ≠ 0) (hg : Pure (8,1) G) :
    ∃ w : Fin 4 → B, let v := velocity a φ w
      2 * φ (algebraMap (Poly k) B H) * fieldDivergence D v -
        act D v (φ (algebraMap (Poly k) B H)) = -(2 * φ (algebraMap (Poly k) B G)) := by
  obtain ⟨w, hw⟩ := DoubleOctic.Octic.first B hH hn hg
  let h := algebraMap (Poly k) B H
  have hh : h ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hn
  have he : 2 * h * (∑ j, dx k B j (w j)) - (∑ j, dx k B j h * w j) =
      -(2 * algebraMap (Poly k) B G) := by
    change (∑ j, dx k B j (w j)) - (∑ j, dx k B j h * w j) / (2 * h) =
      -(algebraMap (Poly k) B G / h) at hw
    field_simp at hw
    linear_combination hw
  have hd : fieldDivergence D (velocity a φ w) = φ (∑ j, dx k B j (w j)) := by
    rw [fieldDivergence, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [velocity, cons_val_zero, cons_val_succ, ha, map_zero, zero_add,
      Function.comp_apply, hx, map_sum]
  have ht : act D (velocity a φ w) (φ h) = φ (∑ j, dx k B j h * w j) := by
    rw [act, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [velocity, cons_val_zero, cons_val_succ, h₀, zero_mul, mul_zero, zero_add,
      Function.comp_apply, hx, map_sum, map_mul, mul_comm]
  refine ⟨w, ?_⟩
  dsimp only
  rw [hd, ht]
  simpa only [map_sub, map_mul, map_ofNat, map_neg] using congrArg φ he

omit [CharZero K] [CharZero B] in
theorem velocity_regular (hf : Prime F) (φ : B →+* K) (hφ : ∀ x, φ x ∈ localRing K hf)
    (a : R) (w : Fin 4 → B) (j : I) :
    velocity (algebraMap R K a) φ w j ∈ localRing K hf := by
  cases j using Fin.cases with
  | zero => exact (localRing K hf).algebraMap_mem a
  | succ j =>
    cases j using Fin.cases with
    | zero => exact (localRing K hf).zero_mem
    | succ i => exact hφ (w i)

/-- The two scalar formulas in the matrix proof are enough. Here d, P
and T are in the four-variable function field. The even octic H is
d(P²+E), and the odd octic G is 256 d T³ P. -/
theorem certificate (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 6) (hf : Prime F)
    (i : I) (hi : ¬ F ∣ MvPolynomial.pderiv i F)
    (hU : U 0 = algebraMap R K F) (hMN : jac U * N = 1) (hNM : N * jac U = 1)
    (hj : (jac U).det ≠ 0) (hu : (2 * (jac U).det ^ 2)⁻¹ ∈ localRing K hf)
    (hN : ∀ i j, N i j ∈ localRing K hf)
    (φ : B →+* K) (hφ : ∀ x, φ x ∈ localRing K hf)
    (h₀ : ∀ x, coords (dz K) N 0 (φ x) = 0)
    (hx : ∀ (j : Fin 4) x, coords (dz K) N j.succ.succ (φ x) = φ (dx k B j x))
    (H G : Poly k) (hH : Pure (8,0) H) (hn : H ≠ 0) (hg : Pure (8,1) G)
    (d P T : B) (ha : algebraMap R K A = φ (T ^ 3))
    (hG : algebraMap (Poly k) B G = 256 * d * T ^ 3 * P)
    (hdet : (jac U).det ^ 2 = φ (algebraMap (Poly k) B H) +
      φ d * ((256 * U 0 - φ P) ^ 2 - (φ P) ^ 2)) :
    HodgeComputer.HasCertificate F 1 A := by
  obtain ⟨w, hw⟩ := transport _ φ h₀ hx (algebraMap R K A) (by rw [ha]; exact h₀ _)
    H G hH hn hg
  let r := φ d * (65536 * U 0 - 512 * φ P)
  let s := φ (65536 * d * T ^ 3)
  let S := localRing K hf
  have hr : r ∈ S := by
    have h₁ : (65536 : K) ∈ S := by simp
    have h₂ : (512 : K) ∈ S := by simp
    have h₃ : U 0 ∈ S := hU.symm ▸ S.algebraMap_mem F
    exact S.mul_mem (hφ _) (S.sub_mem (S.mul_mem h₁ h₃) (S.mul_mem h₂ (hφ _)))
  refine finish hF hA hf i hi hU hMN hNM hj hu hN _ _ r s hr (hφ _) ?_ ?_ _
    (velocity_regular hf φ hφ A w) rfl hw
  · rw [hdet]
    unfold r
    ring
  · rw [ha, hG]
    unfold r s
    simp only [map_mul, map_pow, map_ofNat]
    ring

omit [CharZero K] in
theorem inverse_regular (hf : Prime F) (hU : ∀ i, U i ∈ localRing K hf)
    (hj : (jac U).det⁻¹ ∈ localRing K hf) (i j : I) :
    (jac U)⁻¹ i j ∈ localRing K hf := by
  let S := localRing K hf
  let M : Matrix I I S := Matrix.of fun a b => ⟨jac U a b, regular K hf (hU a) b⟩
  let f : S →+* K := S.val.toRingHom
  have hm : f.mapMatrix M = jac U := rfl
  have ha : (jac U).adjugate i j ∈ S := by
    rw [← hm, ← RingHom.map_adjugate]
    exact (M.adjugate i j).property
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  exact S.mul_mem hj ha

omit [CharZero K] in
theorem density_regular (hf : Prime F) (J : K) (hj : J⁻¹ ∈ localRing K hf) :
    (2 * J ^ 2)⁻¹ ∈ localRing K hf := by
  let S := localRing K hf
  have he : (2 : K)⁻¹ ∈ S := by
    let f : ℂ →+* K := (algebraMap R K).comp MvPolynomial.C
    have h : f ((2 : ℂ)⁻¹) ∈ S := S.algebraMap_mem _
    rwa [map_inv₀, map_ofNat] at h
  rw [_root_.mul_inv_rev, ← _root_.inv_pow]
  exact S.mul_mem (S.pow_mem hj _) he

/-- It suffices to check the chart coordinates and the inverse
determinant for regularity. No inverse matrix calculation is required. -/
theorem of_chart (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 6) (hf : Prime F)
    (i : I) (hi : ¬ F ∣ MvPolynomial.pderiv i F)
    (hU : U 0 = algebraMap R K F) (hreg : ∀ j, U j ∈ localRing K hf)
    (hj : (jac U).det ≠ 0) (hu : (jac U).det⁻¹ ∈ localRing K hf)
    (φ : B →+* K) (hφ : ∀ x, φ x ∈ localRing K hf)
    (h₀ : ∀ x, coords (dz K) (jac U)⁻¹ 0 (φ x) = 0)
    (hx : ∀ (j : Fin 4) x, coords (dz K) (jac U)⁻¹ j.succ.succ (φ x) = φ (dx k B j x))
    (H G : Poly k) (hH : Pure (8,0) H) (hn : H ≠ 0) (hg : Pure (8,1) G)
    (d P T : B) (ha : algebraMap R K A = φ (T ^ 3))
    (hG : algebraMap (Poly k) B G = 256 * d * T ^ 3 * P)
    (hdet : (jac U).det ^ 2 = φ (algebraMap (Poly k) B H) +
      φ d * ((256 * U 0 - φ P) ^ 2 - (φ P) ^ 2)) :
    HodgeComputer.HasCertificate F 1 A :=
  certificate hF hA hf i hi hU (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hj))
    (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hj)) hj (density_regular hf _ hu)
    (inverse_regular hf hreg hu) φ hφ h₀ hx H G hH hn hg d P T ha hG hdet

end
end DoubleOctic.Lift
