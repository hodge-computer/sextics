import HodgeComputer.Constructions.EllipticPoints.PolynomialLift
import HodgeComputer.Constructions.EllipticPoints.PairLift
import HodgeComputer.Constructions.EllipticPoints.Skew
import HodgeComputer.Constructions.EllipticPoints.EvenAverage
import HodgeComputer.Constructions.EllipticPoints.Curl

/-!
# Denominator-controlled primitive on the cyclic curve

Sections 7–8 of Diamond and Burns. Average the two lifts of a given pair.
The components in b, c, λ are then rational in t up to the common factor
1/z⁵. The possible extra term at t = 0 can be removed by adding a curl.
-/

noncomputable section
namespace EllipticPoints.BoundedLift
open Polynomial

section Average
variable {F : Type} [Field F] [CharZero F]

private theorem derivative_average (D : Derivation ℚ F F) (x y : F) :
    D ((x + y) / 2) = (D x + D y) / 2 := by
  apply (eq_div_iff (by norm_num : (2:F) ≠ 0)).mpr
  rw [mul_two, ← map_add, show (x + y) / 2 + (x + y) / 2 = x + y by ring, map_add]

/-- Average the two identities, retaining the explicit three parameter components. -/
private theorem average_div (D : Derivation ℚ F F) (B : Fin 3 → Derivation ℚ F F)
    (f z : F) (p m : Fin 3 → F) (u v : F)
    (hp : f = D u + ∑ i, B i (p i / z^5))
    (hm : f = D v + ∑ i, B i (m i / z^5)) :
    f = D ((u + v)/2) + ∑ i, B i (((p i + m i)/2)/z^5) := by
  have h (i : Fin 3) : B i (((p i + m i)/2)/z^5) =
      (B i (p i/z^5) + B i (m i/z^5))/2 := by
    rw [div_right_comm, add_div, derivative_average]
  simp_rw [h]
  rw [derivative_average, ← Finset.sum_div, Finset.sum_add_distrib]
  linear_combination hp / 2 + hm / 2

/-- The three components without the factor z⁻⁵. Here k = bλ. -/
private def coeff (u v k d : F) (i : Fin 3) : F :=
  ![u,v,(1 - k/d)*v] i / d

omit [CharZero F] in
private theorem coeff_eq (u v b d e : F) (i : Fin 3) (k : F)
    (hk : k = b * (e/d)) :
    ![u, v, (1-b*e/d^2)*v] i / d = coeff u v k d i := by
  rw [coeff, hk, ← mul_div_assoc, div_div, pow_two]

/-- Control the three denominators simultaneously. The correction belongs
to the b component. The two v terms have no correction. -/
private theorem support {L : Type} [Field L] [IsAlgClosed L] [Algebra L F]
    (S U V : L[X]) (n : ℕ) (d : F) (k : L)
    (hS : S.natDegree ≤ n) (hU : U.natDegree ≤ 2*n+3) (hV : V.natDegree ≤ 2*n+2)
    (hd : d ≠ 0) (hp : aeval d S ≠ 0) (hm : aeval (-d) S ≠ 0) (i : Fin 3) :
    EvenAverage.Supported S n (1/d^2)
      ((coeff (aeval d U / aeval d S^2) (aeval d V / aeval d S^2) (algebraMap L F k) d i +
        coeff (aeval (-d) U / aeval (-d) S^2) (aeval (-d) V / aeval (-d) S^2)
          (algebraMap L F k) (-d) i)/2 -
        (if i = 0 then algebraMap L F (U.coeff (2*n+3) / S.coeff n ^2)/(1/d^2) else 0)) := by
  fin_cases i
  · exact EvenAverage.average_u S U n d hS hU hd hp hm
  · simpa [coeff] using EvenAverage.average_v S V n d 0 hS hV hd hp hm
  · simpa [coeff] using EvenAverage.average_v S V n d k hS hV hd hp hm

end Average

open CyclicCover.Skew Change.Skew Ambient Skew

private theorem lifted_t :
    algebraMap Cover Ω t = 1 / ι (z 2)^2 := by
  rw [t, x, map_div₀, map_pow, map_one, ← IsScalarTower.algebraMap_apply Base Cover Ω]
  rfl

private theorem lifted_kl :
    algebraMap Param Ω (b*lam) = ι (z 0) * (ι (z 3) / ι (z 2)) := by
  rw [IsScalarTower.algebraMap_apply Param Cover Ω, map_mul]
  change algebraMap Cover Ω (x 0 * (x 3 / x 2)) = _
  simp only [x, map_mul, map_div₀, ← IsScalarTower.algebraMap_apply Base Cover Ω]
  rfl

private theorem lifted_curve :
    (algebraMap Cover Ω Z)^6 =
      MarkingTrace.P (algebraMap Param Ω P.a) (algebraMap Param Ω P.b)
        (algebraMap Param Ω P.c) (algebraMap Param Ω P.d) (algebraMap Cover Ω t) := by
  rw [← map_pow, curve_law]
  simp only [Cubic.toPoly, map_mul, map_pow, map_add, aeval_C, aeval_X,
    ← IsScalarTower.algebraMap_apply Param Cover Ω, MarkingTrace.P]

private theorem mean (u v : Base)
    (eqn : 6/5*G*(D u + T v) - D G*u - T G*v = z 2^3)
    (h q : Param[X]) (red : Pencil.Reduces P.toPoly h q) :
    ∃ H : Ω, algebraMap Cover Ω (aeval t (Pencil.R h q) / Z^5) =
      dt H + ∑ i, B i (((coeff (ι u) (ι v) (algebraMap Param Ω (b*lam)) (ι (z 2)) i +
        coeff (ι (σ u)) (ι (σ v)) (algebraMap Param Ω (b*lam)) (-ι (z 2)) i)/2) /
          (algebraMap Cover Ω Z)^5) := by
  obtain ⟨hp,ep⟩ := pair_lift u v eqn h q red
  obtain ⟨hm,em⟩ := pair_lift_sign u v eqn h q red
  have hk : algebraMap Param Ω (b*lam) = ι (z 0) * (-ι (z 3) / -ι (z 2)) := by
    rw [neg_div_neg_eq, lifted_kl]
  simp only [components, coeff_eq _ _ _ _ _ _ _ lifted_kl] at ep
  simp only [components, coeff_eq _ _ _ _ _ _ _ hk] at em
  exact ⟨_, average_div dt B _ _ _ _ hp hm ep em⟩

private theorem d_nonzero : ι (z 2) ≠ 0 := by
  rw [ι, IsScalarTower.algebraMap_apply Base Cover Ω, _root_.map_ne_zero]
  exact x_ne 2

variable {K : Type} [Field K] [Algebra Param K]

private def leading (U S : Poly) (n : ℕ) : K :=
  (PolynomialLift.star K U).coeff (2*n+3) / (PolynomialLift.star K S).coeff n ^2

variable [Algebra K Ω] [IsScalarTower Param K Ω]

private theorem eval_pos (U : Poly) :
    ι (algebraMap Poly Base U) = aeval (ι (z 2)) (PolynomialLift.star K U) :=
  PolynomialLift.star_eval (E := K) U

private theorem eval_neg (U : Poly) :
    ι (σ (algebraMap Poly Base U)) = aeval (-ι (z 2)) (PolynomialLift.star K U) :=
  PolynomialLift.star_eval_sign (E := K) U

variable [IsAlgClosed K]

private theorem polynomial_support (U V S : Poly) (n : ℕ)
    (hs : S ≠ 0) (hn : S.totalDegree = n) (hu : U.totalDegree ≤ 2*n+3)
    (hv : V.totalDegree ≤ 2*n+2) (i : Fin 3) :
    let u := algebraMap Poly Base U / (algebraMap Poly Base S)^2
    let v := algebraMap Poly Base V / (algebraMap Poly Base S)^2
    EvenAverage.Supported (PolynomialLift.star K S) n (algebraMap Cover Ω t)
      ((coeff (ι u) (ι v) (algebraMap Param Ω (b*lam)) (ι (z 2)) i +
        coeff (ι (σ u)) (ι (σ v)) (algebraMap Param Ω (b*lam)) (-ι (z 2)) i)/2 -
        (if i = 0 then algebraMap K Ω (leading (K := K) U S n) / algebraMap Cover Ω t else 0)) := by
  have hS := (map_ne_zero_iff _ (IsFractionRing.injective Poly Base)).mpr hs
  have hp : aeval (ι (z 2)) (PolynomialLift.star K S) ≠ 0 := by
    rw [← eval_pos, _root_.map_ne_zero]
    exact hS
  have hm : aeval (-ι (z 2)) (PolynomialLift.star K S) ≠ 0 := by
    rw [← eval_neg, _root_.map_ne_zero, _root_.map_ne_zero]
    exact hS
  dsimp only
  simp only [map_div₀, map_pow, eval_pos (K := K), eval_neg (K := K), lifted_t]
  rw [IsScalarTower.algebraMap_apply Param K Ω (b*lam)]
  exact support _ _ _ n _ (algebraMap Param K (b*lam)) ((PolynomialLift.star_degree K S).trans_eq hn)
    ((PolynomialLift.star_degree K U).trans hu)
    ((PolynomialLift.star_degree K V).trans hv) d_nonzero hp hm i

variable [CharZero K] [Algebra.IsAlgebraic Param K]

omit [IsAlgClosed K] in
private theorem remove_leading (U S : Poly) (n : ℕ)
    (hu : U.totalDegree ≤ 2*n+3) (hs : S.totalDegree ≤ n) (W : Fin 3 → Ω) :
    ∃ N : Fin 3 → K[X],
      (∑ i, B i ((W i + (if i = 0 then algebraMap K Ω (leading (K := K) U S n) /
        algebraMap Cover Ω t else 0)) / (algebraMap Cover Ω Z)^5)) =
        ∑ i, B i ((W i + aeval (algebraMap Cover Ω t) (N i) / (algebraMap Cover Ω Z)^6) /
          (algebraMap Cover Ω Z)^5) := by
  choose dK hd using fun i => extend_derivation (K := K) (d i)
  have comp (i : Fin 3) (x : K) : B i (algebraMap K Ω x) = algebraMap K Ω (dK i x) :=
    tower_compatible (d i) (dK i) (B i) (hd i) (B_param i) x
  have hz6 := lifted_curve
  simp only [IsScalarTower.algebraMap_apply Param K Ω] at hz6
  have ht : algebraMap Cover Ω t ≠ 0 := by
    rw [lifted_t]
    exact div_ne_zero one_ne_zero (pow_ne_zero _ d_nonzero)
  have hz : algebraMap Cover Ω Z ≠ 0 :=
    (_root_.map_ne_zero _).mpr (div_ne_zero w_ne (x_ne 2))
  have hD (i : Fin 3) (hi : i ≠ 2) :
      B i (algebraMap K Ω (algebraMap Param K P.d)) = 0 := by
    rw [← IsScalarTower.algebraMap_apply Param K Ω, B_param]
    change algebraMap Param Ω (d i (1 + lam^6)) = 0
    rw [map_add, Derivation.map_one_eq_zero, Derivation.leibniz_pow, d_lam, ite_eq_right hi,
      smul_zero, smul_zero, zero_add, map_zero]
  have hk₀ : dK 0 (algebraMap Param K c) = 0 := by rw [hd, d_c, ite_eq_right (by decide), map_zero]
  have hk₁ : dK 1 (algebraMap Param K c) = 1 := by rw [hd, d_c, ite_eq_left rfl, map_one]
  have hlead (i : Fin 3) (hi : i ≠ 2) : dK i (leading (K := K) U S n) = 0 := by
    let := ((algebraMap Param K).comp (algebraMap ℂ Param)).toAlgebra
    have hc (a : ℂ) : dK i (algebraMap ℂ K a) = 0 := by
      change dK i (algebraMap Param K (algebraMap ℂ Param a)) = 0
      rw [hd, d_const, map_zero]
    have hl : dK i (algebraMap Param K lam) = 0 := by
      rw [hd, d_lam, ite_eq_right hi, map_zero]
    exact Expansion.uInf_constant (dK i) hc (algebraMap Param K b) (algebraMap Param K c) _ hl
      U S hu hs
  exact curl dK B comm01 comp hz6 ht hz (B_t 0) (B_t 1) (hD 0 (by decide)) (hD 1 (by decide))
    hk₀ hk₁ (hlead 0 (by decide)) (hlead 1 (by decide)) W

/-- A bounded pair gives a primitive with the prescribed denominator support,
up to a correction whose only extra denominator is a power of z. -/
theorem lift (U V S : Poly) (n : ℕ)
    (hs : S ≠ 0) (hn : S.totalDegree = n) (hu : U.totalDegree ≤ 2*n+3)
    (hv : V.totalDegree ≤ 2*n+2)
    (eqn : let u := algebraMap Poly Base U / (algebraMap Poly Base S)^2
           let v := algebraMap Poly Base V / (algebraMap Poly Base S)^2
           6/5*G*(D u + T v) - D G*u - T G*v = z 2^3)
    (h q : Param[X]) (red : Pencil.Reduces P.toPoly h q) :
    ∃ (H : Ω) (W : Fin 3 → Ω) (N : Fin 3 → K[X]),
      (∀ i, EvenAverage.Supported (PolynomialLift.star K S) n (algebraMap Cover Ω t) (W i)) ∧
      algebraMap Cover Ω (aeval t (Pencil.R h q) / Z^5) =
        dt H + ∑ i, B i ((W i + aeval (algebraMap Cover Ω t) (N i) / (algebraMap Cover Ω Z)^6) /
          (algebraMap Cover Ω Z)^5) := by
  let u := algebraMap Poly Base U / (algebraMap Poly Base S)^2
  let v := algebraMap Poly Base V / (algebraMap Poly Base S)^2
  let W (i : Fin 3) :=
    (coeff (ι u) (ι v) (algebraMap Param Ω (b*lam)) (ι (z 2)) i +
      coeff (ι (σ u)) (ι (σ v)) (algebraMap Param Ω (b*lam)) (-ι (z 2)) i)/2 -
        (if i = 0 then algebraMap K Ω (leading (K := K) U S n) / algebraMap Cover Ω t else 0)
  obtain ⟨H, hH⟩ := mean u v eqn h q red
  obtain ⟨N, hN⟩ := remove_leading (K := K) U S n hu hn.le W
  refine ⟨H, W, N, polynomial_support U V S n hs hn hu hv, ?_⟩
  rw [← hN]
  simpa only [W, sub_add_cancel] using hH

end EllipticPoints.BoundedLift
