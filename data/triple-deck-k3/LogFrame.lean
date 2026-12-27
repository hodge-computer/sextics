import Proposal.DelPezzo

/-!
# Logarithmic coordinates and the change of volume

In the order x, y, p, a, q, r use coordinates x, y, a², p³, qr/p² and
the logarithmic direction q∂q − r∂r. The common volume factor is a.
As in the earlier triple-deck chart we check its six columns directly.
Replacing the last direction by a label d introduces a second factor
Z(d)/d. The mixed derivatives cancel in the two-column formula below.
Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace TripleDeckDP
open ResidueCalculus

variable {K : Type} [Field K]

def B (D : I → Derivation ℤ K K) (x : I → K) : I → Derivation ℤ K K :=
  ![D 0, D 1, (1/(2*x 3)) • D 3,
    (1/(3*x 2^3)) • (x 2 • D 2 + x 4 • D 4 + x 5 • D 5),
    (x 2^2/x 4) • D 5, x 4 • D 4 - x 5 • D 5]

def liftedFrame (D : I → Derivation ℤ K K) (x : I → K) (d : K) (i : I) :
    Derivation ℤ K K :=
  if i = 5 then (B D x 5 d)⁻¹ • B D x 5
  else B D x i - (B D x i d / B D x 5 d) • B D x 5

private def column (x : I → K) : I → I → K :=
  let t := x 3 * (1/(3*x 2^3))
  ![![x 3,0,0,0,0,0],
    ![0,x 3,0,0,0,0],
    ![0,0,0,x 3 * (1/(2*x 3)),0,0],
    ![0,0,t*x 2,0,t*x 4,t*x 5],
    ![0,0,0,0,0,x 3 * (x 2^2/x 4)],
    ![0,0,0,0,x 3*x 4,-(x 3*x 5)]]

private theorem direction (D : I → Derivation ℤ K K) (x : I → K) (i : I) (f : K) :
    ∑ j, column x i j * D j f = x 3 * B D x i f := by
  fin_cases i <;> simp [Fin.sum_univ_succ, column, B, smul_eq_mul] <;> ring

private def axis : Fin 3 → I := ![0,2,3]

private theorem mixed (D : I → Derivation ℤ K K) (x : I → K)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (hc : ∀ i j, Function.Commute (D i) (D j)) (d : K) (i : Fin 3) :
    B D x (axis i) (B D x 5 d) = B D x 5 (B D x (axis i) d) := by
  have h₂ (j : I) : D j 2 = 0 := (D j).map_natCast 2
  have h₃ (j : I) : D j 3 = 0 := (D j).map_natCast 3
  fin_cases i <;> simp [axis, B, smul_eq_mul, Derivation.leibniz, Derivation.leibniz_inv,
    Derivation.leibniz_pow, hx, h₂, h₃, hc 4 0 d, hc 5 0 d, hc 4 3 d, hc 5 3 d,
    hc 4 2 d, hc 5 2 d, hc 5 4 d] <;> ring

private theorem flux (X Z : Derivation ℤ K K) (a d w : K)
    (hd : d ≠ 0) (hz : Z d ≠ 0) (h : X (Z d) = Z (X d)) :
    a * X (Z d / d * w) - a * Z (X d / d * w) =
      a * (Z d / d) * (X - (X d / Z d) • Z) w := by
  simp [Derivation.leibniz, Derivation.leibniz_div, smul_eq_mul, h]
  field_simp
  ring

variable [CharZero K]

private theorem divergence (D : I → Derivation ℤ K K) (x : I → K)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (hp : x 2 ≠ 0) (ha : x 3 ≠ 0) (i : I) :
    fieldDivergence D (column x i) = 0 := by
  have h₂ (j : I) : D j 2 = 0 := (D j).map_natCast 2
  have h₃ (j : I) : D j 3 = 0 := (D j).map_natCast 3
  fin_cases i <;>
    simp [fieldDivergence, column, Fin.sum_univ_succ, Derivation.leibniz_inv,
      Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, hx, h₂, h₃] <;>
    field_simp <;> ring

theorem transport (D : I → Derivation ℤ K K) (x : I → K)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (hc : ∀ i j, Function.Commute (D i) (D j))
    (hp : x 2 ≠ 0) (ha : x 3 ≠ 0) (d : K) (hd : d ≠ 0) (hz : B D x 5 d ≠ 0)
    (w : Fin 3 → K) :
    ∃ v : I → K, fieldDivergence D v =
      x 3 * (B D x 5 d / d) * fieldDivergence
        ![liftedFrame D x d 0, liftedFrame D x d 2, liftedFrame D x d 3] w := by
  have scale (k : I) (f : K) :
      fieldDivergence D (fun j => f * column x k j) = x 3 * B D x k f := by
    rw [fieldDivergence_smul, divergence D x hx hp ha, direction, mul_zero, add_zero]
  let v (i : Fin 3) (j : I) :=
    (B D x 5 d / d * w i) * column x (axis i) j -
    (B D x (axis i) d / d * w i) * column x 5 j
  refine ⟨fun j => ∑ i, v i j, ?_⟩
  have he : ![liftedFrame D x d 0, liftedFrame D x d 2, liftedFrame D x d 3] =
      fun i => liftedFrame D x d (axis i) := by
    funext i
    fin_cases i <;> rfl
  rw [fieldDivergence_sum D v, he]
  conv_rhs => rw [fieldDivergence, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : axis i ≠ 5 := by fin_cases i <;> decide
  have hv : fieldDivergence D (v i) =
      fieldDivergence D (fun j => (B D x 5 d / d * w i) * column x (axis i) j) -
      fieldDivergence D (fun j => (B D x (axis i) d / d * w i) * column x 5 j) := by
    simp only [fieldDivergence, v, map_sub, Finset.sum_sub_distrib]
  rw [hv, scale, scale, liftedFrame, if_neg hi]
  exact flux _ _ _ _ _ hd hz (mixed D x hx hc d i)

end TripleDeckDP
