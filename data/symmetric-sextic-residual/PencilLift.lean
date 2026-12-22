import Proposal.PencilTrace
import Proposal.PencilRoots

/-! Descend the three base components and lift at constant slope. -/
noncomputable section

namespace SymmetricSexticResidual.ThreeConics.Data

open ResidueCalculus

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

theorem roots_of_map {p : ThreeConics.Data K} (φ : K →+* L) {r : Fin 3 → K}
    (h : (p.map φ).Roots (φ ∘ r)) : p.Roots r := by
  refine ⟨h.inj.of_comp,fun i => ?_⟩
  have he := h.ok i
  have hx : φ (p.h (r i)) = 0 ∧ φ (r i) ≠ 0 ∧ φ (1 + r i) ≠ 0 ∧
      φ (p.V (r i)) ≠ 0 ∧ φ (p.g' (r i)) ≠ 0 := by
    simpa only [Function.comp_apply,map,g',Data.h,h₁,h₂,h₃,γ,V,l,n,α,β,
      map_add,map_mul,map_pow,map_neg,map_ofNat,map_one,map_sub] using he
  simpa only [ne_eq,map_eq_zero] using hx

variable [Algebra K L] [FiniteDimensional K L]
  (p : ThreeConics.Data K) (D : Fin 3 → Derivation ℤ K K)

def extend (i : Fin 3) : Derivation ℤ L L :=
  extendFiniteDerivation (D i)

omit [CharZero L] in
theorem extend_eq (i : Fin 3) (x : K) :
    extend (L := L) D i (algebraMap K L x) = algebraMap K L (D i x) :=
  extendFiniteDerivation_apply _ _

theorem trace (X Y : K) (r : Fin 3 → L) (z : Fin 3 → Fin 3 → L)
    (hs : p.S ≠ 0) (hT : p.T ≠ 0) (hd : p.d ≠ 0) (hp : p.P ≠ 0) (hk : p.k ≠ 1)
    (hc : ∀ i, D i p.k = 0) (hr : (p.map (algebraMap K L)).Roots r)
    (hz : ∀ j, (p.map (algebraMap K L)).Lift (extend D)
      (algebraMap K L X) (algebraMap K L Y) (r j) (z j)) :
    let a := (p.map (algebraMap K L)).push r z
    let v := fun i => Algebra.normalizedTrace K L (a i)
    (∑ i, (D i (v i) + v i * p.coeff (D i))) = p.source X Y := by
  let φ := algebraMap K L
  let q := p.map φ
  have hd' : q.d = φ p.d := by simp only [q,map,d,α,β,map_mul,map_sub]
  have hp' : q.P = φ p.P := by simp only [q,map,P,map_mul,map_add,map_pow]
  have hk' : q.k ≠ 1 := fun h => hk (φ.injective (h.trans (map_one φ).symm))
  have hc' (i) : extend D i q.k = 0 := by
    change extend D i (algebraMap K L p.k) = _
    rw [extend_eq,hc,map_zero]
  have h := q.push_divergence (extend D) (φ X) (φ Y) r z
    (map_ne_zero_iff φ φ.injective |>.mpr hs) (map_ne_zero_iff φ φ.injective |>.mpr hT)
    (hd' ▸ ((map_ne_zero_iff φ φ.injective).mpr hd))
    (hp' ▸ ((map_ne_zero_iff φ φ.injective).mpr hp)) hk' hc' hr hz
  have he (i : Fin 3) : q.coeff (extend D i) = φ (p.coeff (D i)) := by
    have ha : q.S*q.T = φ (p.S*p.T) := (map_mul φ _ _).symm
    rw [coeff,mul_assoc 2 q.S q.T,ha,hd']
    simp only [φ,extend_eq]
    simp only [coeff,map_sub,map_neg,map_div₀,map_mul,map_ofNat,mul_assoc]
  have hu : q.source (φ X) (φ Y) = φ (p.source X Y) := by
    simp only [q,map,source,B,dB,target,dγ,P,d,dd,α,β,γ,map_mul,map_add,map_sub,map_div₀,
      map_inv₀,map_one,map_pow,map_neg,map_ofNat]
  simp only [he,hu] at h
  exact finiteNormalizedTrace_firstOrder D (extend D) (extend_eq D)
    (fun i => p.coeff (D i)) _ _ h

end SymmetricSexticResidual.ThreeConics.Data

namespace SymmetricSexticResidual.Pencil
open K5Field ThreeConics

local instance : Algebra ℤ K5 := Ring.toIntAlgebra K5

theorem split :
    ∃ (L : IntermediateField K5 (AlgebraicClosure K5)), FiniteDimensional K5 L ∧
      ∃ r, (point.map (algebraMap K5 L)).Roots r := by
  obtain ⟨_,r,hi,h⟩ := roots (algebraMap K5 (AlgebraicClosure K5))
  let L := IntermediateField.adjoin K5 (Set.range r)
  have : Finite (Set.range r) := Set.finite_range r
  let t : Fin 3 → L := fun i =>
    ⟨r i,IntermediateField.subset_adjoin K5 _ (Set.mem_range_self i)⟩
  refine ⟨L,IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x),
    t,Data.roots_of_map (algebraMap L (AlgebraicClosure K5)) ?_⟩
  exact ⟨hi,h⟩

def complete (v : Fin 3 → K5) : Fin 4 → K5 :=
  ![v 0, v 1, v 2, (-(4*S_K*T_K)/D * point.B X0 Y0 -
    ∑ i : Fin 3, v i * δ i.castSucc k) / δ 3 k]

theorem close (v : Fin 3 → K5)
    (hv : (∑ i, (flat δ k i (v i) + v i * point.coeff (flat δ k i))) =
      point.source X0 Y0) :
    srcX + resDivW (solution (complete v)) = 0 := by
  have e (i : Fin 3) : complete v i.castSucc = v i := by fin_cases i <;> rfl
  apply slope_eqn
  · rw [Fin.sum_univ_castSucc]
    simp only [e,Fin.last]
    change _ = _ + ((-(4*S_K*T_K)/D * point.B X0 Y0 -
      ∑ i : Fin 3, v i * δ i.castSucc k) / δ 3 k) * δ 3 k
    rw [div_mul_cancel₀ _ δ_k_ne]
    ring
  · refine Eq.trans (Finset.sum_congr rfl ?_) hv
    intro i _
    rw [e,Data.coeff]
    change _ = _ + _ * (-(3 * flat δ k i (S_K*T_K)/(2*S_K*T_K)) - flat δ k i d₀/d₀)
    ring

end SymmetricSexticResidual.Pencil

namespace SymmetricSexticResidual.Pencil

open K5Field ThreeConics MvPolynomial
local instance : Algebra ℤ K5 := Ring.toIntAlgebra K5

theorem H_eq : 3*point.P + ConicChart.H0_of S_K Q_K T_K = 0 := by
  have h : H0_K = -2*S_K^3 + 6*S_K^2*Q_K - 3*S_K*Q_K^2 - 2*Q_K^3 -
      2*T_K^3 + 6*T_K^2 - 3*T_K - 2 + poly4ToK5 (C (5/7 : ℂ))*Q_K^2 +
      poly4ToK5 (C (10/7 : ℂ))*Q_K := by
    simp only [H0_K,H0_4,H0_3,poly3ToPoly4,map_add,map_sub,map_mul,map_pow,map_neg,
      map_ofNat,eval₂Hom_X',eval₂Hom_C,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    rfl
  let φ : ℂ →+* K5 := poly4ToK5.comp C
  have h₁ : poly4ToK5 (C (5/7 : ℂ)) = 5/7 := by
    change φ (5/7) = _
    rw [map_div₀,map_ofNat,map_ofNat]
  have h₂ : poly4ToK5 (C (10/7 : ℂ)) = 10/7 := by
    change φ (10/7) = _
    rw [map_div₀,map_ofNat,map_ofNat]
  rw [h₁,h₂] at h
  change 3*P₀ + _ = _
  rw [P₀_eq, ← show H0_K = ConicChart.H0_of S_K Q_K T_K from h]
  ring

theorem ratio :
    S_K*α^2 + k*T_K*β^2 - 4/729*((S_K-3*Q_K)^3 + k*(T_K-3)^3) = 0 := by
  have a : DX2_K = -27*S_K*α^2+4/27*(S_K-3*Q_K)^3 := by
    simp [DX2_K,DX2_5,u3_5,α,R,toK5]
    ring
  have b : DY2_K = -27*T_K*β^2+4/27*(T_K-3)^3 := by
    simp [DY2_K,DY2_5,v3_5,β,N,toK5]
    ring
  rw [DX_eq] at a
  rw [DY_eq] at b
  linear_combination (a + k*b) / 27

section
variable {K : Type*} [Field K] [CharZero K] [Algebra K5 K] [FiniteDimensional K5 K]

def baseD : Fin 3 → Derivation ℤ K K :=
  Data.extend (flat δ k)

theorem coordinates :
    let p := point.map (algebraMap K5 K)
    let q := algebraMap K5 K Q_K
    (∀ i, baseD i p.S = if i = 0 then 1 else 0) ∧
    (∀ i, baseD i q = if i = 1 then 1 else 0) ∧
    (∀ i, baseD i p.T = if i = 2 then 1 else 0) ∧
    (∀ i, baseD i p.k = 0) ∧
    p.R₀ = 5*(5*p.S-9*q)/27 ∧ p.N = 5*(5*p.T-9)/27 ∧
    3*p.P+ConicChart.H0_of p.S q p.T = 0 ∧
    p.S*p.α^2+p.k*p.T*p.β^2-4/729*((p.S-3*q)^3+p.k*(p.T-3)^3) = 0 := by
  dsimp only [Data.map,point]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [baseD,Data.extend_eq]
    fin_cases i <;> simp [flat,δ_S]
  · intro i
    rw [baseD,Data.extend_eq]
    fin_cases i <;> simp [flat,δ_Q]
  · intro i
    rw [baseD,Data.extend_eq]
    fin_cases i <;> simp [flat,δ_T]
  · intro i
    rw [baseD,Data.extend_eq]
    simp [flat,div_mul_cancel₀ _ δ_k_ne]
  · simp [R,map_ofNat]
  · simp [N,map_ofNat]
  · simpa only [point,Data.P,ConicChart.H0_of,map_add,map_mul,map_ofNat,map_pow,
      map_neg,map_sub,map_div₀,map_zero] using congrArg (algebraMap K5 K) H_eq
  · simpa only [Data.α,Data.β,α,β,map_add,map_mul,map_ofNat,map_pow,map_sub,
      map_div₀,map_zero] using congrArg (algebraMap K5 K) ratio

def field (r : Fin 3 → K) (z : Fin 3 → Fin 3 → K) : Fin 4 → K5 :=
  let v := (point.map (algebraMap K5 K)).push r z
  solution (complete (fun i => Algebra.normalizedTrace K5 K (v i)))

theorem equation (r : Fin 3 → K) (z : Fin 3 → Fin 3 → K)
    (hr : (point.map (algebraMap K5 K)).Roots r)
    (hz : ∀ j, (point.map (algebraMap K5 K)).Lift baseD (algebraMap K5 K X0)
      (algebraMap K5 K Y0) (r j) (z j)) :
    srcX + resDivW (field r z) = 0 := by
  have hc (i : Fin 3) : flat δ k i point.k = 0 := by
    simp [point,flat,div_mul_cancel₀ _ δ_k_ne]
  exact close _ (point.trace (flat δ k) _ _ _ _ S_K_ne_zero T_K_ne_zero d₀_ne P₀_ne
    (fun h => one_sub_k_ne (sub_eq_zero.mpr h.symm)) hc hr hz)

end
end SymmetricSexticResidual.Pencil
