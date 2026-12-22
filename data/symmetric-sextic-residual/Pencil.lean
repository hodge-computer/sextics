import Proposal.ConicChart

/-! The elementary correction to the weighted divergence of the three singular conics. -/

noncomputable section
namespace SymmetricSexticResidual.Pencil
open K5Field MvPolynomial
local instance : Algebra ℤ K5 := Ring.toIntAlgebra K5

def X0 : K5 := S_K - 2 * Q_K
def Y0 : K5 := T_K - 2
def R : K5 := 5 * (5 * S_K - 9 * Q_K) / 27
def N : K5 := 5 * (5 * T_K - 9) / 27
def α : K5 := x_K - R
def β : K5 := y_K - N
def D : K5 := -DY2_K / 27
def k : K5 := -DX2_K / DY2_K
def P₀ : K5 := S_K * x_K ^ 2 + T_K * y_K ^ 2
def d₀ : K5 := k * x_K * β - y_K * α
def γ : K5 := S_K * x_K * α + k * T_K * y_K * β

theorem D_ne : D ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr DY2_K_ne_zero) (by norm_num)

theorem k_ne : k ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr DX2_K_ne_zero) DY2_K_ne_zero

theorem P₀_eq : P₀ = -H0_K / 3 := by
  unfold P₀ H0_K
  linear_combination x_K_sq_relation / 3

theorem P₀_ne : P₀ ≠ 0 := by
  rw [P₀_eq]
  exact div_ne_zero (neg_ne_zero.mpr H0_K_ne_zero) (by norm_num)

theorem DX_eq : DX2_K = 27 * k * D := by
  unfold k D
  field_simp [DY2_K_ne_zero]

theorem DY_eq : DY2_K = -27 * D := by unfold D; ring

theorem d₀_ne : d₀ ≠ 0 := by
  let z : Fin 5 → ℂ := ![1,0,1,-1,0]
  let p : Poly5 := -DX2_5 * X 3 * (27 * X 4 - 5 * (5 * X 2 - 9)) -
    DY2_5 * X 4 * (27 * X 3 - 5 * (5 * X 0 - 9 * X 1))
  have hn : toK5 p ≠ 0 := by
    apply Slope.chart_nonzero z (by simp [z])
    · simp [z,F5,H0_5,H0_4,H0_3,poly4ToPoly5,poly3ToPoly4,tanIdx,map_ofNat]
      norm_num
    · norm_num [p,z,DX2_5,DY2_5,u3_5,v3_5]
  have eq : toK5 p = 27 * DY2_K * d₀ := by
    unfold p
    simp only [map_sub,map_neg,map_mul,map_ofNat]
    rw [← DX2_K,← DY2_K]
    have hx (i : Fin 5) : toK5 (X i) = ![S_K,Q_K,T_K,x_K,y_K] i := by simp [toK5]
    simp only [hx,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    unfold d₀ α β R N k
    field_simp [DY2_K_ne_zero]
  rw [eq] at hn
  exact right_ne_zero_of_mul hn

theorem δ_x_eq : δ 3 x_K = -(T_K * y_K) / (S_K * x_K) := by
  rw [δ_x, show tanIdx 3 = 4 by rfl, pderiv_4_F5, Fx_K_eq]
  field_simp [S_K_ne_zero,x_K_ne_zero]

theorem δ_D : δ 3 D = 2 * T_K * β := by
  have h : DY2_K = T_K - 4 - 4 * T_K ^ 2 * (y_K - T_K + 2)
      - 27 * T_K * (y_K - T_K + 2) ^ 2 + 18 * T_K * (y_K - T_K + 2) := by
    simp [DY2_K,DY2_5,v3_5,toK5]
  rw [D,h]
  simp [Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,δ_ofNat,δ_T,δ_y,β,N]
  ring

theorem δ_DX : δ 3 DX2_K = -54 * S_K * α * δ 3 x_K := by
  have h : DX2_K = S_K * Q_K ^ 2 - 4 * Q_K ^ 3 - 4 * S_K ^ 2 * (x_K - S_K + 2 * Q_K) -
      27 * S_K * (x_K - S_K + 2 * Q_K) ^ 2 + 18 * S_K * Q_K * (x_K - S_K + 2 * Q_K) := by
    simp [DX2_K, DX2_5, u3_5, toK5]
  rw [h]
  simp [Derivation.leibniz,Derivation.leibniz_pow,δ_ofNat,δ_S,δ_Q,α,R]
  ring

theorem δ_k : δ 3 k = -(2 * T_K * d₀) / (D * x_K) := by
  have h := congrArg (δ 3) DX_eq
  rw [δ_DX, Derivation.leibniz, Derivation.leibniz,δ_ofNat,δ_D,δ_x_eq] at h
  simp only [smul_eq_mul, mul_zero,add_zero] at h
  unfold d₀
  field_simp [x_K_ne_zero,S_K_ne_zero,D_ne] at h ⊢
  linear_combination -h / 27

theorem δ_k_ne : δ 3 k ≠ 0 := by
  rw [δ_k]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) T_K_ne_zero) d₀_ne)) (mul_ne_zero D_ne x_K_ne_zero)

theorem one_sub_k_ne : 1 - k ≠ 0 := by
  intro h
  exact δ_k_ne (by rw [← sub_eq_zero.mp h, Derivation.map_one_eq_zero])

def B : K5 :=
  α * (Y0-y_K) + k * β * X0 - γ * X0 * Y0 / P₀ - d₀ / (1-k)

def Bk : K5 :=
  β * X0 - T_K * y_K * β * X0 * Y0 / P₀ - x_K * β / (1-k) - d₀ / (1-k)^2

def elementary : Fin 4 → K5 :=
  ![0,0,0,-S_K * X0 + S_K * T_K * X0 * Y0 / P₀ * y_K + S_K * x_K / (1-k)]

def solution (V : Fin 4 → K5) (i : Fin 4) : K5 := (elementary i + V i / 2) / 6

private theorem tangent_identity {K : Type*} [Field K] [CharZero K]
    (s t x y X Y a b D k : K) (hs : s ≠ 0) (hx : x ≠ 0)
    (hd : D ≠ 0) (hk : k ≠ 0) (hl : 1-k ≠ 0) (hp : s*x^2+t*y^2 ≠ 0) :
    let P := s*x^2+t*y^2
    let d := k*x*b-y*a
    let r := -(t*y)/(s*x)
    let A := s*t*(x-X)*(y-Y)
    let e := -s*X+s*t*X*Y/P*y+s*x/(1-k)
    let B := a*(Y-y)+k*b*X-(s*x*a+k*t*y*b)*X*Y/P-d/(1-k)
    let Bk := b*X-t*y*b*X*Y/P-x*b/(1-k)-d/(1-k)^2
    6 * (((s*t*(y-Y) - A * (-(s*a)/(k*D))) * (6*s*x) - A * (6*s))/(6*s*x)^2) +
        ((s*t*X*Y/P + s*r/(1-k) + s*x*(-(2*t*d)/(D*x))/(1-k)^2)
         - e*(6*s*r)/(6*s*x) - e*(t*b/D - r*s*a/(k*D))) =
      2*s*t/D * (Bk - B/(2*k)) := by
  dsimp only
  field_simp
  ring

theorem W_eq : W2_K = -729 * S_K * T_K * k * D^2 := by
  have h : W2_K = S_K * T_K * DX2_K * DY2_K := by
    simp [W2_K, W2_5, DX2_K, DY2_K, toK5]
  rw [h, DX_eq, DY_eq]
  ring

private theorem logW_x : toK5 (pderiv 3 W2_5) / (2 * W2_K) =
    -(S_K * α) / (k * D) := by
  have h : pderiv 3 W2_5 = X 0 * X 2 * pderiv 3 DX2_5 * DY2_5 := by
    have hy : pderiv 3 DY2_5 = 0 := by
      rw [← poly4ToPoly5_DY2]
      exact pderiv_3_poly4ToPoly5 _
    simp [W2_5, Derivation.leibniz, pderiv_X, hy,mul_comm]
  have h' : toK5 (pderiv 3 DX2_5) = -54 * S_K * α := by
    simp [DX2_5,u3_5,Derivation.leibniz,Derivation.leibniz_pow,pderiv_X,pderiv_ofNat,
      toK5,α,R]
    ring
  have hS : toK5 (X 0) = S_K := by simp [toK5]
  have hT : toK5 (X 2) = T_K := by simp [toK5]
  rw [h,map_mul,map_mul,map_mul,hS,hT,h',← DY2_K,DY_eq,W_eq]
  field_simp [S_K_ne_zero,T_K_ne_zero,D_ne,k_ne]
  ring

private theorem logW_y : δ 3 W2_K / (2 * W2_K) =
    T_K * β/D - δ 3 x_K * S_K * α/(k*D) := by
  have h : W2_K = S_K * T_K * DX2_K * DY2_K := by
    simp [W2_K, W2_5, DX2_K, DY2_K, toK5]
  rw [h]
  simp only [Derivation.leibniz,δ_S,δ_T,δ_DX,smul_eq_mul,DY_eq,δ_D,δ_ofNat,
    map_neg]
  rw [DX_eq]
  norm_num
  field_simp [S_K_ne_zero,T_K_ne_zero,D_ne,k_ne]
  ring

private theorem source_eq :
    srcX =
      ((S_K*T_K*(y_K-Y0) - (S_K*T_K*(x_K-X0)*(y_K-Y0)) * (-(S_K*α)/(k*D))) *
        (6*S_K*x_K) - (S_K*T_K*(x_K-X0)*(y_K-Y0))*(6*S_K)) / (6*S_K*x_K)^2 := by
  have hu : toK5 (pderiv 3 MA_5) = S_K * T_K * (y_K-Y0) := by
    simp [MA_5,u3_5,v3_5,Derivation.leibniz,pderiv_X,pderiv_ofNat,toK5,Y0]
    ring
  have ha : MA_K = S_K*T_K*(x_K-X0)*(y_K-Y0) := by
    simp [MA_K,MA_5,u3_5,v3_5,toK5,X0,Y0]
    ring
  rw [srcX,hu, mul_div_assoc, logW_x, pderiv_3_3_F5, Fx_K_eq, ha]

theorem δ_P₀ : δ 3 P₀ = 0 := by
  simp [P₀, Derivation.leibniz, Derivation.leibniz_pow, δ_S, δ_T, δ_y, δ_x_eq]
  field_simp [S_K_ne_zero,x_K_ne_zero]
  ring

private theorem δ_elementary :
    δ 3 (elementary 3) = S_K*T_K*X0*Y0/P₀ + S_K*δ 3 x_K/(1-k) +
      S_K*x_K*δ 3 k/(1-k)^2 := by
  have hx : δ 3 X0 = 0 := by simp [X0,Derivation.leibniz,δ_S,δ_Q,δ_ofNat]
  have hy : δ 3 Y0 = 0 := by simp [Y0,δ_T,δ_ofNat]
  simp [elementary, Derivation.leibniz_div,Derivation.leibniz,
    hx, hy, δ_S,δ_T,δ_y,δ_P₀,Derivation.map_one_eq_zero]
  field_simp [one_sub_k_ne,P₀_ne]
  ring

theorem elementary_div :
    6 * srcX + resDivW elementary = 2*S_K*T_K/D * (Bk - B/(2*k)) := by
  have hw : resDivW elementary = δ 3 (elementary 3) -
      elementary 3 * δ 3 Fx_K / Fx_K - elementary 3 * (δ 3 W2_K / (2*W2_K)) := by
    simp [resDivW,Fin.sum_univ_four,elementary,mul_div_assoc]
  have hfx : δ 3 Fx_K = 6 * S_K * δ 3 x_K := by
    simp [Fx_K_eq,Derivation.leibniz,δ_ofNat,δ_S]
  rw [source_eq, hw, logW_y,δ_elementary,hfx,Fx_K_eq,δ_x_eq,δ_k]
  exact tangent_identity S_K T_K x_K y_K X0 Y0 α β D k S_K_ne_zero x_K_ne_zero
    D_ne k_ne one_sub_k_ne P₀_ne

private lemma div_by_const (w : Fin 4 → K5) (n : ℕ) :
    resDivW (fun i => w i / n) = resDivW w / n := by
  have h : poly4ToK5 (C (1 / n)) = 1 / (n : K5) := by
    rw [← RingHom.comp_apply, map_div₀, map_one, map_natCast]
  rw [show (fun i => w i / n) = (fun i => poly4ToK5 (C (1 / n)) * w i) by
    funext i; rw [h]; ring, resDivW_const_smul, h]
  ring

theorem solve (V : Fin 4 → K5) (hv : resDivW V = -(4*S_K*T_K)/D * (Bk - B/(2*k))) :
    srcX + resDivW (solution V) = 0 := by
  have h := div_by_const (fun i => elementary i + V i / 2) 6
  have h' := div_by_const V 2
  norm_num at h h'
  unfold solution
  rw [h, resDivW_add, h', hv]
  linear_combination elementary_div / 6

end SymmetricSexticResidual.Pencil
