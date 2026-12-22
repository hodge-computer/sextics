import Proposal.Pencil
import Proposal.ConicVariation

/-! Weighted divergence in the slope coordinate. -/

noncomputable section
namespace SymmetricSexticResidual.Pencil

section Chart
variable {K : Type*} [Field K] [CharZero K] [Algebra ℤ K]

def flat (δ : Fin 4 → Derivation ℤ K K) (k : K) (i : Fin 3) : Derivation ℤ K K :=
  δ i.castSucc - (δ i.castSucc k / δ 3 k) • δ 3

def vertical (δ : Fin 4 → Derivation ℤ K K) (k : K) : Derivation ℤ K K :=
  (δ 3 k)⁻¹ • δ 3

private theorem log_density (δ₁ : Derivation ℤ K K) (A d k b F W : K)
    (ha : A ≠ 0) (hd : d ≠ 0) (hk : k ≠ 0)
    (hb : b ≠ 0) (hf : F ≠ 0) (hw : W ≠ 0)
    (h : F^2 * b^2 * W = -104976 * A^3 * k * d^2) :
    δ₁ F/F + δ₁ W/(2*W) + δ₁ b/b = 3 * δ₁ A/(2*A) + δ₁ k/(2*k) + δ₁ d/d := by
  have aux : δ₁ F/F + δ₁ W/(2*W) + δ₁ b/b =
      δ₁ (F^2 * b^2 * W) / (2*(F^2 * b^2 * W)) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    field_simp
    ring
  rw [aux,h]
  simp only [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat,map_neg,show δ₁ 104976 = 0 from δ₁.map_natCast 104976]
  field_simp
  ring

theorem change (δ : Fin 4 → Derivation ℤ K K) (S T x k D d Fₓ W : K)
    (w : Fin 4 → K) (wk : K) (hs : S ≠ 0) (ht : T ≠ 0) (hx : x ≠ 0) (hk : k ≠ 0)
    (hD : D ≠ 0) (hd : d ≠ 0) (hw : W = -729*S*T*k*D^2) (hf : Fₓ = 6*S*x)
    (hδ : δ 3 k = -(2*T*d)/(D*x)) (hs' : δ 3 S = 0) (ht' : δ 3 T = 0)
    (hc : ∀ i, δ i (δ 3 k) = δ 3 (δ i k)) (hv : wk = ∑ i, w i * δ i k) :
    (∑ i : Fin 4, (δ i (w i) - w i * δ i Fₓ / Fₓ - w i * δ i W / (2*W))) =
    (∑ i : Fin 3, (flat δ k i (w i.castSucc) - 3 * w i.castSucc * flat δ k i (S*T)/(2*S*T)
      - w i.castSucc * flat δ k i d / d)) +
      (vertical δ k wk - wk * (1/(2*k)+vertical δ k d / d)) := by
  have hA := mul_ne_zero hs ht
  have hb : δ 3 k ≠ 0 := by rw [hδ]; norm_num [mul_eq_zero,div_eq_zero_iff,ht,hx,hD,hd]
  have hw' : W ≠ 0 := by rw [hw]; norm_num [mul_eq_zero,hs,ht,hk,hD]
  have hf' : Fₓ ≠ 0 := by rw [hf]; norm_num [mul_eq_zero,hs,hx]
  have h : Fₓ^2 * (δ 3 k)^2 * W = -104976 * (S*T)^3 * k * d^2 := by
    rw [hf,hδ,hw]; field_simp; ring
  let L (i : Fin 4) := δ i - (δ i k / δ 3 k) • δ 3
  let A (i : Fin 4) := L i (w i) - 3 * w i * L i (S*T)/(2*S*T) - w i * L i d / d
  have hst : δ 3 (S*T) = 0 := by rw [Derivation.leibniz,hs',ht',smul_zero,smul_zero,add_zero]
  have V (z : K) : vertical δ k z = δ 3 z / δ 3 k := by
    simp [vertical,div_eq_mul_inv,mul_comm]
  have term (i : Fin 4) :
      δ i (w i) - w i * δ i Fₓ / Fₓ - w i * δ i W / (2*W) =
        A i + (vertical δ k (w i * δ i k) - (w i * δ i k) * (1/(2*k)+vertical δ k d / d)) := by
    have he := log_density (δ i) (S*T) d k (δ 3 k) Fₓ W hA hd hk hb hf' hw' h
    rw [hc] at he
    rw [V,V,Derivation.leibniz]
    simp only [A,L,sub_apply,smul_apply,smul_eq_mul,hst]
    rw [show 2*S*T = 2*(S*T) by ring]
    linear_combination -w i * he
  simp only [term]
  rw [Finset.sum_add_distrib]
  congr 1
  have hl : L 3 = 0 := by simp [L, div_self hb]
  have ha : A (Fin.last 3) = 0 := by change A 3 = _; simp [A,hl]
  rw [Fin.sum_univ_castSucc A, ha, add_zero]
  · rfl
  · rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.sum_mul, ← hv]

end Chart
open K5Field
local instance : Algebra ℤ K5 := Ring.toIntAlgebra K5

def point : ThreeConics.Data K5 := ⟨S_K,T_K,x_K,y_K,R,N,k⟩

theorem point_B : point.B X0 Y0 = B := by
  change α * (Y0-y_K) + k * β * X0 - γ/P₀ * X0 * Y0 + d₀ * (k-1)⁻¹ = _
  rw [show k-1 = -(1-k) by ring, inv_neg, B]
  ring

private def flow := -D/(2*S_K*T_K*d₀)

private theorem V_x : vertical δ k x_K = flow * (-T_K*y_K) := by
  simp only [vertical,smul_apply,smul_eq_mul,δ_k,δ_x_eq,flow]
  field_simp [T_K_ne_zero,S_K_ne_zero,D_ne,d₀_ne,x_K_ne_zero]

private theorem V_y : vertical δ k y_K = flow * (S_K*x_K) := by
  simp [vertical,δ_k,δ_y,flow]
  field_simp [T_K_ne_zero,S_K_ne_zero,D_ne,d₀_ne,x_K_ne_zero]

private theorem V_X0 : vertical δ k X0 = 0 := by
  simp [vertical,X0,Derivation.leibniz,δ_S,δ_Q,δ_ofNat]

private theorem V_Y0 : vertical δ k Y0 = 0 := by simp [vertical,Y0,δ_T,δ_ofNat]

theorem V_k : vertical δ k k = 1 := by simp [vertical,δ_k_ne]

private theorem V_α : vertical δ k α = flow * (-T_K*y_K) := by
  rw [α,map_sub,V_x,show vertical δ k R = 0 by
    simp [vertical,R,Derivation.leibniz_div,Derivation.leibniz,δ_S,δ_Q,δ_ofNat],sub_zero]

private theorem V_β : vertical δ k β = flow * (S_K*x_K) := by
  rw [β,map_sub,V_y,show vertical δ k N = 0 by
    simp [vertical,N,Derivation.leibniz_div,Derivation.leibniz,δ_T,δ_ofNat],sub_zero]

private theorem V_P : vertical δ k P₀ = 0 := by simp [vertical,δ_P₀]

private theorem V_S : vertical δ k S_K = 0 := by simp [vertical,δ_S]

private theorem V_T : vertical δ k T_K = 0 := by simp [vertical,δ_T]

theorem V_D : vertical δ k D = 2*S_K*T_K*x_K*β*flow := by
  simp only [vertical,smul_apply,smul_eq_mul,δ_k,δ_D,flow]
  field_simp [T_K_ne_zero,S_K_ne_zero,D_ne,d₀_ne,x_K_ne_zero]

theorem V_d : vertical δ k d₀ = x_K*β + flow*point.dd := by
  rw [show point.dd = k*(-T_K*y_K*β+S_K*x_K^2) - S_K*x_K*α + T_K*y_K^2 from rfl]
  simp only [d₀,map_sub,Derivation.leibniz,smul_eq_mul,V_k,V_x,V_y,V_α,V_β]
  ring

private theorem V_γ : vertical δ k γ = T_K*y_K*β + flow*point.dγ := by
  rw [show point.dγ = S_K*T_K*(k*x_K*(β+y_K) - y_K*(α+x_K)) from rfl]
  simp only [γ,map_add,Derivation.leibniz,smul_eq_mul,V_k,V_x,V_y,V_α,V_β,V_S,V_T]
  ring

theorem V_B :
    vertical δ k B = Bk + flow * point.dB X0 Y0 := by
  rw [show point.dB X0 Y0 = -T_K*y_K*(Y0-y_K)-α*S_K*x_K+k*S_K*x_K*X0 -
    point.dγ/P₀*X0*Y0 + point.dd*(k-1)⁻¹ by rfl]
  simp only [B, map_add,map_sub,Derivation.leibniz,Derivation.leibniz_div,
    Derivation.map_one_eq_zero,smul_eq_mul,V_y,V_Y0,V_X0,V_α,V_β,V_γ,V_d,V_P,V_k]
  rw [show k-1 = -(1-k) by ring,inv_neg,Bk]
  field_simp [one_sub_k_ne, P₀_ne]
  ring

private theorem vertical_div :
    -2 * (point.dB X0 Y0 / d₀ - B * point.dd / d₀^2) +
      (vertical δ k (-(4*S_K*T_K)/D * B) -
        (-(4*S_K*T_K)/D * B) * (1/(2*k)+vertical δ k d₀ / d₀)) =
      -(4*S_K*T_K)/D * (Bk - B/(2*k)) := by
  have h : vertical δ k 4 = 0 := by simp [vertical,δ_ofNat]
  simp only [Derivation.leibniz,Derivation.leibniz_div,smul_eq_mul,map_neg,h,
    V_S,V_T,V_B,V_D,V_d,flow]
  field_simp [S_K_ne_zero,T_K_ne_zero,D_ne,d₀_ne,k_ne]
  ring

theorem slope_eqn (V : Fin 4 → K5)
    (hv : -(4*S_K*T_K)/D * point.B X0 Y0 = ∑ i, V i * δ i k)
    (hh : (∑ i : Fin 3, (flat δ k i (V i.castSucc) -
      3 * V i.castSucc * flat δ k i (S_K*T_K)/(2*S_K*T_K) -
      V i.castSucc * flat δ k i d₀ / d₀)) =
        -2 * (point.dB X0 Y0 / point.d - point.B X0 Y0 * point.dd / point.d^2)) :
    srcX + resDivW (solution V) = 0 := by
  apply solve
  rw [resDivW,change δ S_K T_K x_K k D d₀ Fx_K W2_K V _ S_K_ne_zero T_K_ne_zero
    x_K_ne_zero k_ne D_ne d₀_ne W_eq Fx_K_eq δ_k (by simp [δ_S]) (by simp [δ_T])
    (fun i => ConicChart.δ_commute i 3 k) hv,hh,point_B]
  exact vertical_div

end SymmetricSexticResidual.Pencil
