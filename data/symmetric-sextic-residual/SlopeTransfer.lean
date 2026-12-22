import Proposal.Transfer

/-!
The three slope residues, with the cubic made monic. Write the original
equation as l f, so that l f(1) = 243 H. Keep the inverse of ρ in the
form ιρ ≡ N mod f, allowing N to be the norm. Only the comparison with
the separate residues needs distinct roots.
-/

noncomputable section
namespace SymmetricSexticResidual.SheetCalculus
open Polynomial

section
variable {R : Type*} [CommRing R] [Nontrivial R] {f : R[X]}

/-- Evaluation at the marked point *after* reduction. Multiplication by
X - α drops the top coefficient times the monic equation. -/
theorem eval_marked {n : ℕ} (hf : f.Monic) (hd : f.natDegree = n + 1)
    (α : R) (p g : R[X]) (hg : f ∣ g - (X - C α) * p) :
    (g %ₘ f).eval α = -f.eval α * (p %ₘ f).coeff n := by
  let q := p %ₘ f
  have hdeg : f.degree = ↑(n + 1) := (degree_eq_natDegree hf.ne_zero).trans (by rw [hd])
  have hq : ∀ i, n + 1 ≤ i → q.coeff i = 0 := by
    rw [← degree_lt_iff_coeff_zero, ← hdeg]
    exact degree_modByMonic_lt _ hf
  have hmod : g %ₘ f = ((X - C α) * q) %ₘ f := by
    apply modByMonic_eq_of_dvd_sub hf
    rw [show g - (X - C α) * q = (g - (X - C α) * p) - (X - C α) * (q - p) by ring]
    exact dvd_sub hg (dvd_mul_of_dvd_right (dvd_modByMonic_sub p f) _)
  have hr : ((X - C α) * q - f * C (q.coeff n)).degree < f.degree := by
    rw [hdeg, degree_lt_iff_coeff_zero]
    rintro (_ | i) hi
    · omega
    rw [coeff_sub,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_mul_C,hq _ hi]
    by_cases h : i = n
    · subst i
      rw [← hd, hf.coeff_natDegree]
      ring
    · rw [hq i (by omega), coeff_eq_zero_of_natDegree_lt (show f.natDegree < i + 1 by omega)]
      ring
  rw [hmod, (div_modByMonic_unique (C (q.coeff n)) _ hf ⟨sub_add_cancel _ _,hr⟩).2]
  simp only [eval_sub,eval_mul,eval_X,eval_C,q]
  ring

/-- With g = ν − 27 b ρ and g(1) = 243 H c, take the divided difference
of g − c l f. This produces an honest polynomial even on H = 0. -/
def slopeDifference (f ρ ν : R[X]) (b c l : R) : R[X] :=
  (ν - C (27*b) * ρ - C (c*l) * f) /ₘ (X - C 1)

omit [Nontrivial R] in
theorem slope_difference (ρ ν : R[X]) (b c l H : R)
    (h1 : l * f.eval 1 = 243*H) (hp : ν.eval 1 - 27*b * ρ.eval 1 = 243*H*c) :
    (X - C 1) * slopeDifference f ρ ν b c l = ν - C (27*b) * ρ - C (c*l) * f := by
  let y := ν - C (27*b) * ρ - C (c*l) * f
  have hy : y.eval 1 = 0 := by
    simp only [y,eval_sub,eval_mul,eval_C,hp]
    linear_combination -c*h1
  have h := modByMonic_add_div y (X - C 1)
  rw [modByMonic_X_sub_C_eq_C_eval,hy,map_zero,zero_add] at h
  exact h

/-- Cleared form of (B_G − b)/H. This identity survives nonreduced
fibers, including a multiple root at the marked point itself. -/
theorem slope_cancellation (hf : f.Monic) (hd : f.natDegree = 3)
    (ρ ν ι : R[X]) (N b c l s H : R) (hl : l*s = 1) (h1 : l*f.eval 1 = 243*H)
    (hi : (ι*ρ) %ₘ f = C N) (hp : ν.eval 1 - 27*b * ρ.eval 1 = 243*H*c) :
    ((ι*ν) %ₘ f).eval 1 - 27*b*N =
      -243*H*(s * ((ι*slopeDifference f ρ ν b c l) %ₘ f).coeff 2) := by
  have hdiv : f ∣ ι*ν - C (27*b*N) - (X - C 1) * (ι*slopeDifference f ρ ν b c l) := by
    have h : f ∣ C N - ι*ρ := hi ▸ dvd_modByMonic_sub (ι*ρ) f
    obtain ⟨z,hz⟩ := h
    refine ⟨ι*C (c*l) - C (27*b)*z, ?_⟩
    rw [mul_left_comm (X-C 1),slope_difference ρ ν b c l H h1 hp,map_mul C (27*b) N]
    linear_combination -C (27*b) * hz
  have he := eval_marked (n := 2) hf hd 1 _ _ hdiv
  have hc : (C (27*b*N)) %ₘ f = C (27*b*N) := by
    apply (modByMonic_eq_self_iff hf).mpr
    rw [degree_eq_natDegree hf.ne_zero,hd]
    exact degree_C_le.trans_lt (by decide)
  have hv : f.eval 1 = 243*H*s := by
    linear_combination s*h1 - f.eval 1*hl
  rw [sub_modByMonic,hc,eval_sub,eval_C,hv] at he
  rw [he]
  ring

end

section
variable {K : Type*} [Field K] [CharZero K] {f : K[X]}

/-- Value of the residue at one simple slope root. -/
def slopeResidue (f ρ ν : K[X]) (H l u : K) : K :=
  -9*H * (ν.eval u / ((u-1)*ρ.eval u)) / (l*(derivative f).eval u)

omit [CharZero K] in
private lemma slope_derivative (hf : f.Monic) (hd : f.natDegree = 3)
    {u v w : K} (hu : u ≠ v) (hv : v ≠ w) (hw : w ≠ u)
    (ru : f.eval u = 0) (rv : f.eval v = 0) (rw : f.eval w = 0) :
    (derivative f).eval u = (u-v)*(u-w) := by
  have cop {x y : K} (h : x ≠ y) := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  have hdiv : (X-C u)*(X-C v)*(X-C w) ∣ f :=
    ((cop hw.symm).mul_left (cop hv)).mul_dvd
      ((cop hu).mul_dvd (dvd_iff_isRoot.mpr ru) (dvd_iff_isRoot.mpr rv)) (dvd_iff_isRoot.mpr rw)
  have hm := (monic_X_sub_C u).mul (monic_X_sub_C v)
  have he := eq_of_monic_of_dvd_of_natDegree_le (hm.mul (monic_X_sub_C w)) hf hdiv (by
    rw [hd, hm.natDegree_mul (monic_X_sub_C w), (monic_X_sub_C u).natDegree_mul (monic_X_sub_C v)]
    simp)
  rw [he]
  simp [derivative_mul]

/-- On the split simple locus the three residues are a single evaluation
in the cubic algebra. Inversion is performed before evaluation. -/
theorem slope_sum (hf : f.Monic) (hd : f.natDegree = 3)
    (ρ ν ι : K[X]) (N l H u v w : K) (hl : l ≠ 0) (hH : H ≠ 0)
    (h1 : l*f.eval 1 = 243*H) (hi : (ι*ρ) %ₘ f = C N) (hN : N ≠ 0)
    (hu : u ≠ v) (hv : v ≠ w) (hw : w ≠ u)
    (ru : f.eval u = 0) (rv : f.eval v = 0) (rw : f.eval w = 0) :
    slopeResidue f ρ ν H l u + slopeResidue f ρ ν H l v +
      slopeResidue f ρ ν H l w = ((ι*ν) %ₘ f).eval 1 / (27*N) := by
  have hne : f.eval 1 ≠ 0 := by
    intro h
    rw [h,mul_zero] at h1
    exact (mul_ne_zero (by norm_num : (243:K) ≠ 0) hH) h1.symm
  let d := f /ₘ (X - C 1)
  have hdif : (X - C 1)*d = f - C (f.eval 1) := by
    have e := modByMonic_add_div f (X - C 1)
    rw [modByMonic_X_sub_C_eq_C_eval] at e
    exact eq_sub_of_add_eq' e
  let p := (ι * ν * d) %ₘ f
  have hp : p.natDegree < 3 := by
    have h : f ≠ 1 := fun e => by simp [e] at hd
    exact hd ▸ natDegree_modByMonic_lt _ hf h
  have htop : ((ι*ν) %ₘ f).eval 1 = p.coeff 2 := by
    have hg : f ∣ -C (f.eval 1) * (ι*ν) - (X - C 1)*(ι*ν*d) := by
      refine ⟨-(ι*ν), ?_⟩
      rw [mul_left_comm (X-C 1),hdif]
      ring
    have e := eval_marked (n := 2) hf hd 1 _ _ hg
    have he : (-C (f.eval 1) * (ι*ν)) %ₘ f = -C (f.eval 1) * ((ι*ν) %ₘ f) := by
      rw [neg_mul,neg_mul,neg_modByMonic,← smul_eq_C_mul,← smul_eq_C_mul,smul_modByMonic]
    rw [he,eval_mul,eval_neg,eval_C] at e
    exact mul_left_cancel₀ (neg_ne_zero.mpr hne) e
  have hres (x y z : K) (hx : f.eval x = 0) (df : (derivative f).eval x = (x-y)*(x-z)) :
      slopeResidue f ρ ν H l x = l / (27*N) *
        ((p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2) / (l*(x-y)*(x-z))) := by
    have erm (g : K[X]) : (g %ₘ f).eval x = g.eval x := by
      rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,hx,zero_mul,sub_zero]
    have ei := congrArg (eval x) hi
    rw [erm,eval_mul,eval_C] at ei
    have er : ρ.eval x ≠ 0 := right_ne_zero_of_mul (ei ▸ hN)
    have ex : x - 1 ≠ 0 := sub_ne_zero.mpr (fun e => hne (e ▸ hx))
    have ed := congrArg (eval x) hdif
    rw [eval_mul,eval_sub,eval_X,eval_C,eval_sub,hx,eval_C] at ed
    have ep : p.eval x = p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2 := by
      rw [eval_eq_sum_range' hp]
      simp [Finset.sum_range_succ]
    rw [← ep,show p.eval x = (ι * ν * d).eval x from erm _,eval_mul,eval_mul]
    unfold slopeResidue
    rw [df,← mul_assoc l (x-y),← mul_div_assoc (l/(27*N))]
    congr 1
    field_simp
    linear_combination ν.eval x*N*h1 - l*ν.eval x*N*ed - l*ν.eval x*d.eval x*(x-1)*ei
  rw [hres u v w ru (slope_derivative hf hd hu hv hw ru rv rw),
      hres v u w rv (slope_derivative hf hd hu.symm hw.symm hv.symm rv ru rw),
      hres w u v rw (slope_derivative hf hd hw hu hv rw ru rv),← mul_add,← mul_add,
      cubic_sum _ _ _ _ _ _ _ hl hu hv hw,htop]
  field_simp

end

section
open Matrix
variable {R : Type*} [CommRing R] {f : R[X]}

/-- Coordinates in the power basis of the monic cubic. -/
def slopeCoords (f p : R[X]) (i : Fin 3) : R := (p %ₘ f).coeff i.val

private def quadratic (v : Fin 3 → R) : R[X] :=
  C (v 0) + C (v 1)*X + C (v 2)*X^2

/-- Multiplication by the resultant in the slope algebra. -/
def slopeMatrix (f ρ : R[X]) : Matrix (Fin 3) (Fin 3) R :=
  .of fun i j => slopeCoords f (ρ * X^j.val) i

private theorem quadratic_coords (hf : f.Monic) (hd : f.natDegree = 3) (p : R[X]) :
    quadratic (slopeCoords f p) = p %ₘ f := by
  have h : f ≠ 1 := fun e => by simp [e] at hd
  have hp : (p %ₘ f).natDegree < 3 := hd ▸ natDegree_modByMonic_lt _ hf h
  simpa [Finset.sum_range_succ,slopeCoords,quadratic] using
    ((p %ₘ f).as_sum_range_C_mul_X_pow' hp).symm

private theorem slope_mul (f ρ : R[X]) (v : Fin 3 → R) :
    slopeMatrix f ρ *ᵥ v = slopeCoords f (ρ * quadratic v) := by
  have h : ρ * quadratic v = C (v 0)*ρ + C (v 1)*(ρ*X) + C (v 2)*(ρ*X^2) := by
    unfold quadratic
    ring
  funext i
  simp only [h,slopeMatrix,slopeCoords,mulVec,dotProduct,Fin.sum_univ_three,of_apply,
    add_modByMonic,coeff_add,← smul_eq_C_mul,smul_modByMonic]
  simp [smul_eq_C_mul]
  ring

/-- A norm-cleared inverse with no simple-root hypothesis. -/
theorem slope_adjugate (hf : f.Monic) (hd : f.natDegree = 3) (ρ : R[X]) :
    ∃ ι : R[X], (ι*ρ) %ₘ f = C (slopeMatrix f ρ).det := by
  let M := slopeMatrix f ρ
  let e : Fin 3 → R := ![1,0,0]
  refine ⟨quadratic (M.adjugate *ᵥ e), ?_⟩
  rw [mul_comm, ← quadratic_coords hf hd, ← slope_mul]
  change quadratic (M *ᵥ M.adjugate *ᵥ e) = C M.det
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  simp [quadratic,e]

private theorem perturbation (M : Matrix (Fin 3) (Fin 3) R) (q : Fin 3 → R) (t : R) :
    (M + Matrix.of fun i _ => t*(M *ᵥ q) i).det =
      M.det * (1+t*(q 0 + q 1 + q 2)) := by
  have h : M + Matrix.of (fun i _ => t*(M *ᵥ q) i) =
      M * (1 + Matrix.of fun i _ => t*q i) := by
    ext i j
    rw [mul_add,mul_one]
    simp only [Matrix.add_apply,Matrix.mul_apply,mulVec,dotProduct,of_apply,Fin.sum_univ_three]
    ring
  rw [h,det_mul]
  congr 1
  simp [det_fin_three]
  ring

/-- The logarithmic variation of the norm is taken in the rank-one
direction ν ⊗ E₁. In the power basis the row of E₁ is (1,1,1). -/
theorem slope_variation (hf : f.Monic) (hd : f.natDegree = 3)
    (ρ ν ι : R[X]) (hi : (ι*ρ) %ₘ f = 1) (t : R) :
    (slopeMatrix f ρ + Matrix.of fun i _ => t*slopeCoords f ν i).det =
      (slopeMatrix f ρ).det * (1+t*((ι*ν) %ₘ f).eval 1) := by
  let q := slopeCoords f (ι*ν)
  have hq : slopeMatrix f ρ *ᵥ q = slopeCoords f ν := by
    rw [slope_mul,quadratic_coords hf hd]
    have he : (ρ*((ι*ν) %ₘ f)) %ₘ f = ν %ₘ f := by
      apply modByMonic_eq_of_dvd_sub hf
      have h : f ∣ 1 - ι*ρ := hi ▸ dvd_modByMonic_sub (ι*ρ) f
      rw [show ρ*((ι*ν) %ₘ f) - ν = ρ*((ι*ν) %ₘ f - ι*ν) - ν*(1 - ι*ρ) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_modByMonic_sub _ _) _) (dvd_mul_of_dvd_right h _)
    funext i
    exact congrArg (fun g : R[X] => g.coeff i.val) he
  have he : ((ι*ν) %ₘ f).eval 1 = q 0 + q 1 + q 2 := by
    rw [← quadratic_coords hf hd]
    simp [quadratic,q]
  rw [← hq,perturbation,he]

end

section
variable {K : Type*} [Field K] [CharZero K]

/-- Leading coefficient of e restricted to V = 1 + k (U − 1). -/
def slopeLead (S Q T k : K) := -4*k*((S-3*Q)^3 + k*(T-3)^3)

/-- The monic equation on the chart W = 1, in the coordinate U. -/
def slopeCubic (S Q T k : K) : K[X] :=
  let a := -4*(S-3*Q)^3
  let b := -4*(T-3)^3
  let d := -25*S*(5*S-9*Q)^2
  let e := -25*T*(5*T-9)^2
  let c := 243*H0_of S Q T - a - b - d - e
  let l := slopeLead S Q T k
  X^3 + C (((a+2*k*b)*(1-k)+c*k)/l)*X^2 +
    C ((b*(1-k)^2 + c*(1-k) + d*k + e)/l)*X + C (d*(1-k)/l)

omit [CharZero K] in
theorem slope_monic (S Q T k : K) :
    (slopeCubic S Q T k).Monic ∧ (slopeCubic S Q T k).natDegree = 3 := by
  have h (a b c : K) : (X^3 + C a*X^2 + C b*X + C c).Monic ∧
      (X^3 + C a*X^2 + C b*X + C c).natDegree = 3 := by
    constructor
    · monicity!
    · compute_degree!
  exact h _ _ _

theorem slope_equation (S Q T k U : K) (hl : slopeLead S Q T k ≠ 0) :
    slopeLead S Q T k * (slopeCubic S Q T k).eval U =
      243 * H_cub S Q T 1 U (1+k*(U-1)) := by
  have h (l a b c : K) (hn : l ≠ 0) :
      l * (X^3+C (a/l)*X^2+C (b/l)*X+C (c/l)).eval U =
      l*U^3+a*U^2+b*U+c := by
    simp
    field_simp
  unfold slopeCubic
  rw [h _ _ _ _ hl,H_cub_eq_H0_A1_B1]
  unfold slopeLead A1_of B1_of u_of v_of
  ring

theorem slope_pivot (S Q T k : K) (hl : slopeLead S Q T k ≠ 0) :
    slopeLead S Q T k * (slopeCubic S Q T k).eval 1 = 243*H0_of S Q T := by
  rw [slope_equation _ _ _ _ _ hl,H_cub_eq_H0_A1_B1]
  simp [u_of,v_of]

/-- On the slope line the Jacobian G_U e_V − G_V e_U gives the
factor −9/(D_Y l f'(U)) in the residue of (dU/e_V)/G. -/
theorem slope_jacobian (S Q T x y k U : K) (hl : slopeLead S Q T k ≠ 0)
    (hk : DX2_of S Q x + k*DY2_of T y = 0) :
    let V := 1+k*(U-1)
    G_of S Q T x y U V = 0 ∧
    27*(DX2_of S Q x * dH_dV S Q T 1 U V - DY2_of T y * dH_dU S Q T 1 U V) =
      -DY2_of T y * slopeLead S Q T k * (derivative (slopeCubic S Q T k)).eval U / 9 := by
  have h (l a b c : K) (hn : l ≠ 0) :
      l * (derivative (X^3+C (a/l)*X^2+C (b/l)*X+C (c/l))).eval U =
      3*l*U^2+2*a*U+b := by
    simp [derivative_mul]
    field_simp
    ring
  dsimp only
  constructor
  · unfold G_of u_of v_of
    linear_combination ((U-1)/9)*hk
  · rw [eq_neg_of_add_eq_zero_left hk,mul_assoc (-DY2_of T y)]
    unfold slopeCubic
    rw [h _ _ _ _ hl]
    unfold slopeLead H0_of dH_dV dH_dU
    ring

end

end SymmetricSexticResidual.SheetCalculus
