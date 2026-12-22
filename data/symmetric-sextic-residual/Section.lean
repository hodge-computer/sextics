import Proposal.Slope

noncomputable section
namespace SymmetricSexticResidual.Slope
open MvPolynomial Lean.Grind.CommRing PolynomialEncoding.SignedExpressions

def base : Fin 6 → ℂ := ![-2,3,6,2*Complex.I,3*Complex.I,6*Complex.I]
def args : ℕ → Poly6
  | 0 => e1X^2
  | 1 => QX
  | 2 => e1Y^2
  | 3 => QY
  | 4 => -(ΔX^2)
  | 5 => ΔY^2
  | _ => 0

lemma base_sextic : eval base sextic = 0 := by
  simp [sextic,QX,QY,base,Matrix.cons_val]
  ring_nf
  norm_num [Complex.I_sq,show Complex.I ^ 6 = -1 by
    rw [show 6 = 2*3 from rfl, pow_mul, Complex.I_sq]; norm_num]

private lemma i_six : Complex.I ^ 6 = -1 := by
  rw [show 6 = 2*3 from rfl, pow_mul, Complex.I_sq]
  norm_num

lemma base_args (i : ℕ) : eval base (args i) = (sample i : ℂ) := by
  unfold args sample
  split <;> simp [e1X,e1Y,QX,QY,ΔX,ΔY,base,Matrix.cons_val]
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq,i_six]

lemma sample_eval (e : Expr) : eval base (ringEval args e) = ((ringEval sample e : ℤ) : ℂ) := by
  induction e <;> simp_all [ringEval, base_args]

def linear : Poly6 := C (-1/2 : ℂ)*X 0
def transverse (i : Fin 6) : Poly6 := X i - C (base i)*linear

lemma linear_hom : linear.IsHomogeneous 1 := isHomogeneous_C_mul_X _ _
lemma linear_base : eval base linear = 1 := by norm_num [linear,base]
lemma transverse_hom (i : Fin 6) : (transverse i).IsHomogeneous 1 :=
  (homogeneousSubmodule (Fin 6) ℂ 1).sub_mem (isHomogeneous_X _ _) (linear_hom.C_mul _)

def center (p : Poly6) := eval₂ C (fun i => X i + C (base i)) p

lemma center_zero (p : Poly6) : eval (0 : Fin 6 → ℂ) (center p) = eval base p := by
  rw [center, eval_eval₂]
  have h : (eval (0 : Fin 6 → ℂ)).comp (C (σ := Fin 6)) = RingHom.id ℂ := by
    ext; simp
  simp only [h, map_add,eval_X, Pi.zero_apply,eval_C,zero_add]
  rfl

/-- Homogenize the Taylor terms on the affine hyperplane linear = 1. -/
def extendAt (m : ℕ) (p : Poly6) : Poly6 :=
  ∑ j ∈ Finset.range (m+1), linear^(m-j) * eval₂ C transverse (homogeneousComponent j p)

theorem extend_hom (m : ℕ) (p : Poly6) : (extendAt m p).IsHomogeneous m := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h := (homogeneousComponent_isHomogeneous i p).eval₂ C transverse
    (isHomogeneous_C _) transverse_hom
  simpa [Nat.sub_add_cancel hi'] using (linear_hom.pow (m-i)).mul h

lemma extend_value (m : ℕ) (p : Poly6) : eval base (extendAt m p) = eval (0 : Fin 6 → ℂ) p := by
  have h : (eval base).comp (C (σ := Fin 6)) = RingHom.id ℂ := by ext; simp
  have hz : (fun i => eval base (transverse i)) = 0 := by
    ext; simp [transverse,linear_base]
  rw [extendAt,map_sum]
  simp only [map_mul,map_pow,linear_base,one_pow,one_mul,eval_eval₂,h,hz]
  change ∑ i ∈ Finset.range (m+1), eval (0 : Fin 6 → ℂ) (homogeneousComponent i p) = _
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos m))]
  · rw [homogeneousComponent_zero,eval_C]
    simp [eval,eval₂Hom_zero,constantCoeff_eq]
  · intro i _ hi
    simpa [zero_pow hi] using
      (homogeneousComponent_isHomogeneous i p).eval_smul 0 (0 : Fin 6 → ℂ)

def taylor (m : ℕ) (a b : Poly6) : Poly6 :=
  let c := C ((eval base b)⁻¹)
  center a*c * ∑ i ∈ Finset.range (m+1), (1 - center b*c)^i

lemma taylor_value (m : ℕ) (a b : Poly6) (hb : eval base b ≠ 0) :
    eval (0 : Fin 6 → ℂ) (taylor m a b) = eval base a / eval base b := by
  simp only [taylor,map_mul,center_zero,eval_C,map_sum,map_pow,map_sub,map_one,
    mul_inv_cancel₀ hb,sub_self]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos m))]
  · rw [pow_zero,mul_one,div_eq_mul_inv]
  · exact fun i _ hi => zero_pow hi

def P : Poly6 := extendAt 342 (taylor 342 (ringEval args circuit.1) (ringEval args circuit.2))

theorem section_hom : P.IsHomogeneous 342 := extend_hom _ _

theorem section_legal : residueMap P ≠ 0 := by
  have hn (e : Expr) (he : ringEval sample e ≠ 0) : eval base (ringEval args e) ≠ 0 := by
    rw [sample_eval]; exact_mod_cast he
  have hp : eval base P ≠ 0 := by
    rw [P,extend_value,taylor_value _ _ _ (hn _ norm_ne.2)]
    exact div_ne_zero (hn _ norm_ne.1) (hn _ norm_ne.2)
  intro h
  obtain ⟨q,hq⟩ := (residueMap_eq_zero_iff P).mp h
  apply hp
  rw [hq,map_mul,base_sextic,zero_mul]

theorem section_degree : P.totalDegree = 342 :=
  section_hom.totalDegree (fun h => section_legal (by rw [h,map_zero]))

open ResidueCalculus

private lemma center_bound {m : ℕ} {p : Poly6} (h : p.IsHomogeneous m) :
    (center p).totalDegree ≤ m := by
  rw [center,eval₂_eq]
  apply totalDegree_finsetSum_le
  intro d hd
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add,h.degree_eq_sum_deg_support hd]
  apply (totalDegree_finsetProd _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (totalDegree_pow _ _).trans
  have hh : (X i + C (base i) : Poly6).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    simp
  simpa using Nat.mul_le_mul_left (d i) hh

private lemma extend_center {m : ℕ} {p : Poly6} (h : p.IsHomogeneous m) :
    extendAt m (center p) = p := by
  have hu (z : Fin 6 → ℂ) (hz : eval z linear = 1) :
      eval z (extendAt m (center p)) = eval z p := by
    have hs : (∑ i ∈ Finset.range (m+1), homogeneousComponent i (center p)) = center p := by
      refine Eq.trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (center_bound h)))
        ?_).symm (sum_homogeneousComponent _)
      intro i _ hi
      exact homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range] at hi; omega)
    have hc (v : Fin 6 → ℂ) : (eval v).comp (C (σ := Fin 6)) = RingHom.id ℂ := by ext; simp
    rw [extendAt, map_sum]
    simp only [map_mul,map_pow,hz,one_pow,one_mul,eval_eval₂,hc]
    change ∑ i ∈ Finset.range (m+1), eval (fun j => eval z (transverse j))
      (homogeneousComponent i (center p)) = _
    rw [← map_sum,hs,center,eval_eval₂,hc]
    simp only [transverse,map_sub,map_add,map_mul,eval_X,eval_C,hz,mul_one,sub_add_cancel]
    rfl
  have hl : linear ≠ 0 := fun h0 => by simpa [h0] using linear_base
  apply mul_left_cancel₀ hl
  apply MvPolynomial.funext
  intro z
  rw [map_mul,map_mul]
  by_cases hz : eval z linear = 0
  · rw [hz,zero_mul,zero_mul]
  have he := hu ((eval z linear)⁻¹ • z) (by rw [linear_hom.eval_smul,pow_one,inv_mul_cancel₀ hz])
  rw [(extend_hom _ _).eval_smul,h.eval_smul] at he
  exact congrArg (eval z linear * ·) (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hz)) he)

/-- Truncation and homogenization recover an exact quotient of the given degree. -/
theorem recover {m : ℕ} {p a b : Poly6} (h : p.IsHomogeneous m)
    (hb : eval base b ≠ 0) (hab : a = b*p) : extendAt m (taylor m a b) = p := by
  let c : Poly6 := C ((eval base b)⁻¹)
  let z := 1 - center b*c
  have hz : HasOrder 1 z := by
    apply hasOrder_of_components_zero
    intro k hk
    have h0 : eval (0 : Fin 6 → ℂ) z = 0 := by
      simp only [z,c,map_sub,map_one,map_mul,center_zero,eval_C,mul_inv_cancel₀ hb,sub_self]
    simp [eval,eval₂Hom_zero,constantCoeff_eq] at h0
    rw [show k = 0 by omega, homogeneousComponent_zero,h0,map_zero]
  have he : center p - taylor m a b = center p*z^(m+1) := by
    have hc : center a = center b * center p := by rw [hab,center,eval₂_mul]; rfl
    rw [taylor,hc]
    change center p - center b * center p * c * ∑ i ∈ Finset.range (m+1), z^i = _
    rw [sub_eq_iff_eq_add.mp (geom_sum_mul z (m+1)).symm]
    dsimp [z]; ring
  have ho : HasOrder (m+1) (center p - taylor m a b) := by
    rw [he]
    simpa using (hasOrder_zero_degree (center p)).mul (hz.pow (m+1))
  refine Eq.trans ?_ (extend_center h)
  unfold extendAt
  apply Finset.sum_congr rfl
  intro i hi
  have hc := ho.component_eq_zero (Finset.mem_range.mp hi)
  rw [map_sub,sub_eq_zero] at hc
  rw [hc]

theorem section_eq (p : Poly6) (h : p.IsHomogeneous 342)
    (he : ringEval args circuit.1 = ringEval args circuit.2 * p) : P = p := by
  apply recover h _ he
  rw [sample_eval]
  exact_mod_cast norm_ne.2
end SymmetricSexticResidual.Slope
