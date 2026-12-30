import HodgeComputer.Constructions.EllipticPoints.Change
import HodgeComputer.Constructions.EllipticPoints.Descent
import HodgeComputer.Constructions.EllipticPoints.Extension
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# The common algebraic closure in the skew pencil

The transformed partial derivatives preserve the parameter field. They
extend to the algebraic closure of the cyclic cover, and the divergence
equation descends by normalized trace.
-/

noncomputable section
namespace EllipticPoints.Ambient

open Change Change.Skew CyclicCover.Skew Polynomial ResidueCalculus

abbrev Ω := AlgebraicClosure Cover

/-- Parameter indices b,c,λ inside the frame b,c,t,λ. -/
def idx : Fin 3 → Fin 4 := ![0, 1, 3]

theorem tau_b (i : Fin 3) : τ (idx i) (x 0) = if i = 0 then 1 else 0 := by
  fin_cases i
  · exact dx 0 0
  · exact dx 1 0
  · change chart δ (x 2) (x 3) 3 (x 0) = 0
    rw [chart_l, dx, ite_eq_right (by decide), mul_zero]

theorem tau_c (i : Fin 3) : τ (idx i) (x 1) = if i = 1 then 1 else 0 := by
  fin_cases i
  · exact dx 0 1
  · exact dx 1 1
  · change chart δ (x 2) (x 3) 3 (x 1) = 0
    rw [chart_l, dx, ite_eq_right (by decide), mul_zero]

theorem tau_lambda (i : Fin 3) : τ (idx i) l = if i = 2 then 1 else 0 := by
  fin_cases i
  · change δ 0 (x 3 / x 2) = 0
    norm_num [Derivation.leibniz_div, dx]
  · change δ 1 (x 3 / x 2) = 0
    norm_num [Derivation.leibniz_div, dx]
  · exact tau_lam

theorem tau_const (i : Fin 3) (a : ℂ) : τ (idx i) (algebraMap ℂ Cover a) = 0 := by
  fin_cases i
  · exact dx_const 0 _
  · exact dx_const 1 _
  · change chart δ (x 2) (x 3) 3 _ = 0
    rw [chart_l, dx_const, mul_zero]

theorem tau_mem (i : Fin 3) (a : Param) : τ (idx i) (a : Cover) ∈ Param := by
  rcases a with ⟨a,ha⟩
  change τ (idx i) a ∈ Param
  induction ha using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · rw [tau_b]; split <;> simp
    · rw [tau_c]; split <;> simp
    · rw [tau_lambda]; split <;> simp
  | algebraMap a => rw [tau_const]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | inv y hy ih =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hy) _)) ih
  | mul y z hy hz iy iz =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy iz) (mul_mem hz iy)

/-- The three parameter derivations, restricted from the cubic chart. -/
def d (i : Fin 3) : Derivation ℚ Param Param :=
  Derivation.mk'
    (AddMonoidHom.mk' (fun a : Param => (⟨τ (idx i) (a : Cover), tau_mem i a⟩ : Param))
      (fun _ _ => Subtype.ext (map_add (τ (idx i)) _ _))).toRatLinearMap
    (fun _ _ => Subtype.ext ((τ (idx i)).leibniz _ _))

theorem d_b (i : Fin 3) : d i b = if i = 0 then 1 else 0 := by
  apply Subtype.ext
  change τ (idx i) (x 0) = _
  rw [tau_b]; split <;> rfl

theorem d_c (i : Fin 3) : d i c = if i = 1 then 1 else 0 := by
  apply Subtype.ext
  change τ (idx i) (x 1) = _
  rw [tau_c]; split <;> rfl

theorem d_lam (i : Fin 3) : d i lam = if i = 2 then 1 else 0 := by
  apply Subtype.ext
  change τ (idx i) l = _
  rw [tau_lambda]; split <;> rfl

theorem d_const (i : Fin 3) (a : ℂ) : d i (algebraMap ℂ Param a) = 0 :=
  Subtype.ext (tau_const i a)

def rational (j : Fin 4) : Derivation ℚ Cover Cover :=
  Derivation.mk' (AddMonoidHom.mk' (τ j) (map_add (τ j))).toRatLinearMap
    (fun a b => (τ j).leibniz a b)

def lift (j : Fin 4) : Derivation ℚ Ω Ω :=
  (extend_derivation (K := Ω) (rational j)).choose

theorem lift_apply (j : Fin 4) (a : Cover) :
    lift j (algebraMap Cover Ω a) = algebraMap Cover Ω (τ j a) :=
  (extend_derivation (K := Ω) (rational j)).choose_spec a

def B (i : Fin 3) : Derivation ℚ Ω Ω := lift (idx i)
def dt : Derivation ℚ Ω Ω := lift 2

theorem B_param (i : Fin 3) (a : Param) :
    B i (algebraMap Param Ω a) = algebraMap Param Ω (d i a) := by
  rw [IsScalarTower.algebraMap_apply Param Cover Ω,
    IsScalarTower.algebraMap_apply Param Cover Ω, B, lift_apply]
  rfl

theorem dt_param (a : Param) : dt (algebraMap Param Ω a) = 0 := by
  rw [IsScalarTower.algebraMap_apply Param Cover Ω, dt, lift_apply, tau_param, map_zero]

theorem dt_t : dt (algebraMap Cover Ω t) = 1 := by
  have ht : τ 2 t = 1 :=
    t_rule δ _ _ (x_ne 2) (by rw [dx]; rfl) (by rw [dx]; rfl)
  rw [dt, lift_apply, ht, map_one]

theorem B_t (i : Fin 3) : B i (algebraMap Cover Ω t) = 0 := by
  rw [B, lift_apply, map_eq_zero]
  have h : τ (idx i) (x 2) = 0 := by
    fin_cases i
    · exact dx 0 2
    · exact dx 1 2
    · change chart δ (x 2) (x 3) 3 (x 2) = 0
      rw [chart_l, dx, ite_eq_right (by decide), mul_zero]
  simp [t, Derivation.leibniz_inv, Derivation.leibniz_pow, h]

theorem delta_comm (i j : Fin 4) : Function.Commute (δ i) (δ j) :=
  extendFiniteDerivation_commute (deriv i) (deriv j) (commute i j)

private theorem commute_t (u : Cover) (i : Fin 4) (h₂ : δ i (x 2) = 0)
    (h₃ : δ i (x 3) = 0) : δ i (τ 2 u) = τ 2 (δ i u) := by
  have hz : δ i 2 = 0 := by simpa using (δ i).map_natCast 2
  simp only [τ, chart_t, map_add, Derivation.leibniz, Derivation.leibniz_div, map_neg,
    Derivation.leibniz_pow, hz, h₂, h₃, smul_eq_mul,
    delta_comm i 2 u, delta_comm i 3 u]
  ring

private theorem commute_lambda (u : Cover) : τ 3 (τ 2 u) = τ 2 (τ 3 u) := by
  have hz : δ 3 2 = 0 := by simpa using (δ 3).map_natCast 2
  simp only [τ, chart_t, chart_l, map_add, Derivation.leibniz, Derivation.leibniz_div, map_neg,
    Derivation.leibniz_pow, hz, dx, smul_eq_mul, nsmul_eq_mul, delta_comm 3 2 u]
  norm_num
  ring

theorem comm (i : Fin 3) : Function.Commute (B i) dt := by
  apply extend_derivation_commute (rational (idx i)) (rational 2) _ _
    (lift_apply _) (lift_apply _)
  intro u
  change τ (idx i) (τ 2 u) = τ 2 (τ (idx i) u)
  fin_cases i
  · exact commute_t u 0 (dx 0 2) (dx 0 3)
  · exact commute_t u 1 (dx 1 2) (dx 1 3)
  · exact commute_lambda u

/-- Ascend and descend a four-term divergence through the ambient closure. -/
theorem exact_lift_iff (a : Cover) : Exact τ a ↔
    ∃ v : Fin 4 → Ω, ∑ i, lift i (v i) = algebraMap Cover Ω a := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨fun i => algebraMap Cover Ω (v i), by simp only [lift_apply, map_sum]⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun i => Algebra.normalizedTrace Cover Ω (v i), ?_⟩
    have he := congrArg (Algebra.normalizedTrace Cover Ω) hv
    rw [map_sum, Algebra.normalizedTrace_algebraMap_apply_eq_self] at he
    refine Eq.trans ?_ he
    exact Finset.sum_congr rfl fun i _ =>
      (algebraicTrace_derivation (rational i) (lift i) (lift_apply i) (v i)).symm

theorem reduction_iff (h q : Param[X]) (hr : Pencil.Reduces (Pencil.pencil b c lam).toPoly h q) :
    CyclicCover.PairEquation D T G (z 2) ↔
      ∃ (H : Ω) (s : Fin 3 → Ω),
        algebraMap Cover Ω (aeval t (Pencil.R h q) / Z^5) = dt H + ∑ i, B i (s i) := by
  rw [reduction h q hr, exact_lift_iff]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v 2, fun i => v (idx i), ?_⟩
    rw [Fin.sum_univ_four] at hv
    rw [← hv, Fin.sum_univ_three]
    change _ = lift 2 (v 2) + (lift 0 (v 0) + lift 1 (v 1) + lift 3 (v 3))
    abel
  · rintro ⟨H,s,hs⟩
    refine ⟨![s 0, s 1, H, s 2], ?_⟩
    rw [hs, Fin.sum_univ_three, Fin.sum_univ_four]
    change lift 0 (s 0) + lift 1 (s 1) + lift 2 H + lift 3 (s 2) =
      lift 2 H + (lift 0 (s 0) + lift 1 (s 1) + lift 3 (s 2))
    abel

/-- The image of every rational coordinate belongs to the relative
algebraic closure of the field generated by the parameters and t. -/
theorem algebraic :
    Algebra.IsAlgebraic (IntermediateField.adjoin Param {algebraMap Cover Ω t}) Ω := by
  let k := IntermediateField.adjoin Param {algebraMap Cover Ω t}
  let L := algebraicClosure k Ω
  have hk (y : Ω) (hy : y ∈ k) : y ∈ L := L.algebraMap_mem (⟨y,hy⟩ : k)
  have hp (a : Param) : algebraMap Param Ω a ∈ L := hk _ (k.algebraMap_mem _)
  have hd : algebraMap Cover Ω (x 2) ∈ L := by
    have hsq : (algebraMap Cover Ω (x 2))^2 ∈ k := by
      rw [← map_pow, show x 2 ^ 2 = t⁻¹ by simp [t], map_inv₀]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self _ _)
    exact mem_algebraicClosure_iff.mpr
      (IsIntegral.of_pow (by decide : 0 < 2)
        (show IsIntegral k ((algebraMap Cover Ω (x 2))^2) from
          isIntegral_algebraMap (x := (⟨_,hsq⟩ : k)))).isAlgebraic
  have hpm (a : Param) : algebraMap Cover Ω (algebraMap Param Cover a) ∈ L := by
    rw [← IsScalarTower.algebraMap_apply Param Cover Ω]
    exact hp a
  have hx (i : Fin 4) : algebraMap Base Ω (z i) ∈ L := by
    rw [IsScalarTower.algebraMap_apply Base Cover Ω]
    change algebraMap Cover Ω (x i) ∈ L
    fin_cases i
    · exact hpm b
    · exact hpm c
    · exact hd
    · change algebraMap Cover Ω (x 3) ∈ L
      rw [show x 3 = l * x 2 from (div_mul_cancel₀ (x 3) (x_ne 2)).symm, map_mul]
      exact mul_mem (hpm lam) hd
  have hpoly (p : Poly) : algebraMap Base Ω (algebraMap Poly Base p) ∈ L := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ Poly Base,
        ← IsScalarTower.algebraMap_apply ℂ Base Ω, IsScalarTower.algebraMap_apply ℂ Param Ω]
      exact hp _
    | add p q a b => rw [map_add, map_add]; exact add_mem a b
    | mul_X p i a => rw [map_mul, map_mul]; exact mul_mem a (hx i)
  have hbase (a : Base) : algebraMap Base Ω a ∈ L := by
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective Poly a
    rw [map_div₀]
    exact div_mem (hpoly p) (hpoly q)
  let incl : Base →+* L := (algebraMap Base Ω).codRestrict L hbase
  let : Algebra Base L := incl.toAlgebra
  have : IsScalarTower Base L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic Base Ω := Algebra.IsAlgebraic.trans Base Cover Ω
  have : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := Base) L
  exact Algebra.IsAlgebraic.trans k L Ω

end EllipticPoints.Ambient
