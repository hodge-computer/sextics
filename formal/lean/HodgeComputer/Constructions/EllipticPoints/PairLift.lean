import HodgeComputer.Constructions.EllipticPoints.Ambient
import HodgeComputer.Constructions.EllipticPoints.Sign

/-!
# Explicit primitives from the original rational pair

Retain the parameter components of the primitive during the coordinate
change in (9). These components determine the relative residues in §7.
Only the coefficient differentiated in t needs the Hermite correction.
-/

noncomputable section
namespace EllipticPoints.Ambient

open Change Change.Skew CyclicCover CyclicCover.Skew Polynomial ResidueCalculus

def ι : Base →+* Ω := algebraMap Base Ω

/-- Parameter components in the order b,c,λ. The arguments d,e are the
values of the two coordinates on the chosen sheet. -/
def components (u v : Base) (d e : Ω) (i : Fin 3) : Ω :=
  ![ι u, ι v, (1 - ι (z 0) * e / d^2) * ι v] i / d / (algebraMap Cover Ω Z)^5

private def vector (u v : Base) : Fin 4 → Base :=
  ![u, v, z 0 * v, z 2 * v]

private theorem vector_eq (u v : Base)
    (huv : 6 / 5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3) :
    ∑ i, twist G (deriv i) (vector u v i) = 5 / 6 * z 2 ^ 3 / G := by
  rw [Fin.sum_univ_four]
  change twist G (deriv 0) u + twist G (deriv 1) v + twist G (deriv 2) (z 0 * v) +
    twist G (deriv 3) (z 2 * v) = _
  have hdb : deriv 2 (z 0) = 0 := deriv_z 2 0
  have hed : deriv 3 (z 2) = 0 := deriv_z 3 2
  simp only [twist_apply, Derivation.leibniz, smul_eq_mul, hdb, hed]
  simp only [D, T, contact_apply] at huv
  field_simp [G_ne]
  linear_combination 5 * huv

private def transported (a : Fin 4 → Base) : Fin 4 → Cover :=
  push (x 2) (x 3) (fun i => algebraMap Base Cover (a i) / w^5)

private theorem transport_div (a : Fin 4 → Base)
    (ha : ∑ i, twist G (deriv i) (a i) = 5 / 6 * z 2 ^ 3 / G) :
    ∑ i, τ i (transported a i) = (x 2)^4 * phi (x 2) w := by
  unfold transported τ
  rw [push_div δ (x 2) (x 3) (dx 0 2) (dx 1 2) (dx 2 2) (dx 3 2) (dx 3 3)]
  congr 1
  have h : ∑ i, twist (w^6) (δ i) (algebraMap Base Cover (a i)) =
      5 / 6 * (x 2)^3 / w^6 := by
    rw [w_pow]
    simpa only [x, δ, twist_apply, extendFiniteDerivation_apply, map_sum, map_div₀, map_mul,
      map_ofNat, map_pow, map_neg, map_add] using congrArg (algebraMap Base Cover) ha
  apply mul_left_cancel₀ (pow_ne_zero 5 w_ne)
  rw [Finset.mul_sum, show w^5 * phi (x 2) w = 5 / 6 * (x 2)^3 / w^6 by
    unfold phi; field_simp [w_ne], ← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [← untwist _ _ _ w_ne, mul_div_cancel₀ _ (pow_ne_zero 5 w_ne)]

private theorem transport_lift (a : Fin 4 → Base)
    (ha : ∑ i, twist G (deriv i) (a i) = 5 / 6 * z 2 ^ 3 / G)
    (h q : Param[X]) (hr : Pencil.Reduces (Pencil.pencil b c lam).toPoly h q) :
    ∃ H : Ω, algebraMap Cover Ω (aeval t (Pencil.R h q) / Z^5) =
      dt H + ∑ i, B i (algebraMap Cover Ω (transported a (idx i))) := by
  have ht : τ 2 t = 1 := t_rule δ _ _ (x_ne 2) (dx 2 2) (dx 3 2)
  have hi := Pencil.skew_reduction b c lam hr (relative _ tau_param)
    (x_ne 2) w_ne ht (show x 3 / x 2 = algebraMap Param Cover lam from rfl) cover
  have he : (x 2)^4 * phi (x 2) w =
      τ 2 (aeval t h / Z^5) + aeval t (Pencil.R h q) / Z^5 := by
    change (x 2)^4 * (5/6 * (x 2)^3 / w^11) =
      relative _ tau_param (aeval t h / Z^5) + _
    change (5/6 : Cover) * (x 2)^3 / w^11 * (-((x 2)^4)/2) =
      -(1/2 : Cover) * (relative _ tau_param (aeval t h / Z^5) +
        aeval t (Pencil.R h q) / Z^5) at hi
    linear_combination -2 * hi
  have hdiv := transport_div a ha
  rw [Fin.sum_univ_four, he] at hdiv
  refine ⟨algebraMap Cover Ω (transported a 2 - aeval t h / Z^5), ?_⟩
  simp only [B, dt, lift_apply, ← map_sum, ← map_add]
  apply congrArg (algebraMap Cover Ω)
  rw [Fin.sum_univ_three, map_sub]
  change _ = τ 2 (transported a 2) - τ 2 (aeval t h / Z^5) +
    (τ 0 (transported a 0) + τ 1 (transported a 1) + τ 3 (transported a 3))
  linear_combination -hdiv

private theorem map_trans (a : Base) :
    algebraMap Cover Ω (algebraMap Base Cover a) = ι a :=
  (IsScalarTower.algebraMap_apply Base Cover Ω a).symm

private theorem d_ne : ι (z 2) ≠ 0 := by
  rw [← map_trans, _root_.map_ne_zero]
  exact x_ne 2

private theorem z_eq :
    algebraMap Cover Ω Z = algebraMap Cover Ω w / ι (z 2) := by
  rw [Z, x, map_div₀, map_trans]

private theorem components_eq (u v : Base) (i : Fin 3) :
    algebraMap Cover Ω (transported (vector u v) (idx i)) =
    components u v (ι (z 2)) (ι (z 3)) i := by
  have hw := (_root_.map_ne_zero (algebraMap Cover Ω)).mpr w_ne
  have hd := d_ne
  fin_cases i <;>
    simp [transported, vector, idx, push, components, z_eq, x, map_trans] <;>
    field_simp

/-- Primitive for Ψ given a specified solution of equation (1). -/
theorem pair_lift (u v : Base)
    (huv : 6 / 5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3)
    (h q : Param[X]) (hr : Pencil.Reduces (Pencil.pencil b c lam).toPoly h q) :
    ∃ H : Ω, algebraMap Cover Ω (aeval t (Pencil.R h q) / Z^5) =
      dt H + ∑ i, B i (components u v (ι (z 2)) (ι (z 3)) i) := by
  simpa only [components_eq] using transport_lift _ (vector_eq u v huv) h q hr

private def signed (u v : Base) : Fin 4 → Base :=
  ![-u, -v, z 0 * v, -z 2 * v]

/-- Negating d,e flips the sign of the source. In addition the d,e
derivatives anticommute with the involution. -/
private theorem signed_eq (u v : Base)
    (huv : 6 / 5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3) :
    ∑ i, twist G (deriv i) (signed (σ u) (σ v) i) = 5 / 6 * z 2 ^ 3 / G := by
  have he := congrArg σ (vector_eq u v huv)
  simp [Fin.sum_univ_four, vector, twist_apply, σ_deriv, σ_z, σ_G, map_ofNat, ε] at he
  simp [Fin.sum_univ_four, signed, twist_apply]
  linear_combination -he

private theorem signed_components_eq (u v : Base) (i : Fin 3) :
    algebraMap Cover Ω (transported (signed u v) (idx i)) =
    components u v (-ι (z 2)) (-ι (z 3)) i := by
  have hw := (_root_.map_ne_zero (algebraMap Cover Ω)).mpr w_ne
  have hd := d_ne
  fin_cases i <;>
    simp [transported, signed, idx, push, components, z_eq, x, map_trans] <;>
    field_simp
  ring

/-- Primitive on the opposite sheet d,e,w ↦ −d,−e,−w. The coordinates
t and Z are unchanged. -/
theorem pair_lift_sign (u v : Base)
    (huv : 6 / 5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3)
    (h q : Param[X]) (hr : Pencil.Reduces (Pencil.pencil b c lam).toPoly h q) :
    ∃ H : Ω, algebraMap Cover Ω (aeval t (Pencil.R h q) / Z^5) =
      dt H + ∑ i, B i (components (σ u) (σ v) (-ι (z 2)) (-ι (z 3)) i) := by
  simpa only [signed_components_eq] using transport_lift _ (signed_eq u v huv) h q hr

/-- The b and c derivatives commute also after extension to Ω. -/
theorem comm01 : Function.Commute (B 0) (B 1) :=
  extend_derivation_commute (rational 0) (rational 1) _ _
    (lift_apply 0) (lift_apply 1) (delta_comm 0 1)

end EllipticPoints.Ambient
