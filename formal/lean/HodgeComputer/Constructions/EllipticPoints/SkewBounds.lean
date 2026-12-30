import HodgeComputer.Constructions.EllipticPoints.Bounds
import HodgeComputer.Constructions.EllipticPoints.BoundedLift

/-!
# Theorems B and C for the original rational pair

The conclusion expands via Bounds and BoundedOver. It includes the refinement
of the common degree bound that identifies opposite roots of S*.
-/

noncomputable section
namespace EllipticPoints.Skew
open CyclicCover.Skew Change.Skew Ambient Polynomial

private theorem constant_ne : P.d ≠ 0 := by
  change 1 + lam^6 ≠ 0
  have h : d 2 lam = 1 := by rw [d_lam, ite_eq_left rfl]
  have hl : lam ≠ 0 := by
    intro hz
    rw [hz, map_zero] at h
    exact zero_ne_one h
  intro hz
  have he := congrArg (d 2) hz
  rw [map_add, Derivation.map_one_eq_zero, Derivation.leibniz_pow, h, map_zero, zero_add,
    smul_eq_mul, mul_one, nsmul_eq_mul] at he
  norm_num [hl] at he

private theorem star_ne {S : Poly} (hs : S ≠ 0) : PolynomialLift.star Param S ≠ 0 := by
  intro h
  have he := PolynomialLift.star_eval (E := Param) S
  rw [h, eval₂_zero] at he
  apply hs
  apply IsFractionRing.injective Poly Base
  rw [map_zero]
  exact (_root_.map_eq_zero (algebraMap Base Ω)).mp he

/-- The same family satisfies the point bound and both field bounds.
There are no squarefreeness or irreducibility hypotheses on S. -/
theorem theoremsBC (U V S : Poly) (n : ℕ) (hpos : 0 < n)
    (hs : S ≠ 0) (hn : S.totalDegree = n) (hu : U.totalDegree ≤ 2*n+3)
    (hv : V.totalDegree ≤ 2*n+2)
    (eqn : let u := algebraMap Poly Base U / (algebraMap Poly Base S)^2
           let v := algebraMap Poly Base V / (algebraMap Poly Base S)^2
           6/5*G*(D u + T v) - D G*u - T G*v = z 2^3)
    (h q : Param[X]) (red : Pencil.Reduces P.toPoly h q)
    (r s α : K) (hr : aeval r (Pencil.Q P) = 0)
    (hsq : s^2 = aeval r P.toPoly) (hα : α^3 = algebraMap Param K P.a) :
    Bounds d P (PolynomialLift.star Param S) n r s α (aeval r (Pencil.R h q) / (α*s)) := by
  obtain ⟨algK,tower⟩ := closure_tower Param Ω
  obtain ⟨H,W,N,hw,eq⟩ := BoundedLift.lift (K := K) U V S n hs hn hu hv eqn h q red
  rw [map_div₀, lift_eval, map_pow] at eq
  have hc : (algebraMap Cover Ω Z)^6 = aeval (algebraMap Cover Ω t) P.toPoly := by
    rw [← map_pow, curve_law, lift_eval]
  have hz : algebraMap Cover Ω Z ≠ 0 :=
    (_root_.map_ne_zero _).mpr (div_ne_zero w_ne (x_ne 2))
  have hmap : (PolynomialLift.star Param S).map (algebraMap Param K) = PolynomialLift.star K S :=
    PolynomialLift.star_map_aux (algebraMap Param K) (fun a => rfl) S
  exact finite_bounds d dt B dt_param B_param comm P constant_ne
    (marking_map r s α hr hsq hα) _ _ algebraic dt_t hz hc _
    (Pencil.affine (Cubic.natDegree_of_a_ne_zero pencil_data.1) red)
    _ (star_ne hs) n hpos ((PolynomialLift.star_degree Param S).trans hn.le) H W N
    (by rw [hmap]; exact hw) eq

end EllipticPoints.Skew
