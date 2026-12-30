import HodgeComputer.Constructions.EllipticPoints.Orbits
import HodgeComputer.Constructions.EllipticPoints.Conjugates

/-!
# From the cubic pole equation to a point in the marked fibre

Equation (25) only prescribes the cube of the abscissa. We recover the
sixth root at the chosen parameter with the required abscissa, then choose
its sign to match the ordinate. This includes the special case x = 0.
-/

noncomputable section
namespace EllipticPoints
open Polynomial MarkingTrace
variable {K : Type} [Field K]

/-- The candidate parameters from §§7–8, constrained by the cubic (25). -/
def Allowed (A B C D r : K) (S : K[X]) (n : ℕ) (a : K) : Prop :=
  ∃ b : K, ((b = 0 ∧ S.natDegree < n) ∨
    ∃ ξ : K, ξ ≠ 0 ∧ S.eval ξ = 0 ∧ 1 / ξ^2 = b) ∧
    A * (b-r)^3 + a^3 * MarkingTrace.P A B C D b = 0

variable {A B C D r α s g a b : K}

/-- A candidate finite abscissa cannot come from a zero of P. -/
theorem cubic_off_branch (m : Marking A B C D r α s g)
    (hc : A * (b-r)^3 + a^3 * P A B C D b = 0) : P A B C D b ≠ 0 := by
  intro hz
  have h : b = r := by
    rw [hz, mul_zero, add_zero] at hc
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc).resolve_left m.top))
  rw [h, ← m.sq] at hz
  exact m.unit (eq_zero_of_pow_eq_zero hz)

variable [IsAlgClosed K]

private theorem lift_abscissa (m : Marking A B C D r α s g)
    (hc : A * (b-r)^3 + a^3 * P A B C D b = 0) :
    ∃ z : K, z^6 = P A B C D b ∧ a = xCoord r α b z := by
  by_cases ha : a = 0
  · have h : b = r := by
      rw [ha, zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero] at hc
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc).resolve_left m.top))
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (P A B C D b) (by decide : 0 < 6)
    exact ⟨z, hz, by simp [ha, h, xCoord]⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-α*(b-r)/a) (by decide : 0 < 2)
  have hz6 : z^6 = P A B C D b := by
    rw [show (6 : ℕ) = 2*3 from rfl, pow_mul, hz, div_pow, mul_pow,
      show (-α)^3 = -A by rw [← m.cube]; ring]
    rw [div_eq_iff (pow_ne_zero _ ha)]
    linear_combination -hc
  have hn : z ≠ 0 := fun h => cubic_off_branch m hc (by rw [← hz6, h]; norm_num)
  refine ⟨z, hz6, ?_⟩
  rw [xCoord, eq_div_iff (pow_ne_zero _ hn), hz, mul_div_cancel₀ _ ha]

variable [CharZero K]

/-- Lift an allowed abscissa to the given point, including either sign of y. -/
theorem Allowed.lift {S : K[X]} {n : ℕ} (h : Allowed A B C D r S n a)
    (m : Marking A B C D r α s g) (y : K) (hy : y^2 = a^3 + 1) :
    ∃ b z : K, ((b = 0 ∧ S.natDegree < n) ∨
      ∃ ξ : K, ξ ≠ 0 ∧ S.eval ξ = 0 ∧ 1 / ξ^2 = b) ∧
      z ≠ 0 ∧ z^6 = P A B C D b ∧ (a, y) = (xCoord r α b z, yCoord r s g b z) := by
  obtain ⟨b, hb, hc⟩ := h
  obtain ⟨z, hz, hx⟩ := lift_abscissa m hc
  have hn : z ≠ 0 := fun h => cubic_off_branch m hc (by rw [← hz, h]; norm_num)
  have hsquare : y^2 = yCoord r s g b z ^ 2 := by
    rw [hy, hx, m.map b z hn hz]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with he | he
  · exact ⟨b,z,hb,hn,hz,Prod.ext hx he⟩
  · refine ⟨b,-z,hb, neg_ne_zero.mpr hn, ?_,Prod.ext ?_ ?_⟩
    · simpa only [Even.neg_pow (by decide : Even 6)] using hz
    · change a = xCoord r α b (-z)
      simpa [xCoord] using hx
    · change y = yCoord r s g b (-z)
      rw [he, yCoord, yCoord, show (-z)^3 = -(z^3) by ring, div_neg_eq_neg_div]

variable {L J : Type} [Field L] [Algebra L K]

/-- The cubic pole condition on every abscissa is sufficient for the
support hypothesis in the orbit and field bounds. -/
theorem supported_of_allowed {A B C D r α s g : L}
    (m : Marking A B C D r α s g) {S : L[X]} (hS : S ≠ 0) {n : ℕ}
    (a y : J → K) (he : ∀ j, y j ^ 2 = a j ^ 3 + 1)
    (ha : ∀ j, Allowed (algebraMap L K A) (algebraMap L K B)
      (algebraMap L K C) (algebraMap L K D) (algebraMap L K r) (S.map (algebraMap L K)) n (a j)) :
    Orbits.Supported S (FieldBounds.pencil A B C D) n r α s g a y := by
  intro j
  have m' := m.mapHom (algebraMap L K)
  obtain ⟨b, z, hb, hn, hz, hp⟩ := (ha j).lift m' (y j) (he j)
  rw [← FieldBounds.pencil_eval] at hz
  refine ⟨b, (FieldBounds.mem_slots _ _ _ _).mpr ?_, z, hz, hp⟩
  rcases hb with ⟨h₀, hl⟩ | ⟨ξ, hξ, hs, ht⟩
  · exact Or.inl ⟨h₀, by rwa [natDegree_map] at hl⟩
  · refine Or.inr ((FieldBounds.mem_parameters _ _ _).mpr
      ⟨⟨ξ, (FieldBounds.mem_nonzeroRoots _ _).mpr ⟨hξ, (mem_rootSet_of_ne hS).mpr ?_⟩,
        by rwa [one_div] at ht⟩, hz ▸ pow_ne_zero _ hn⟩)
    rwa [eval_map_algebraMap] at hs

end EllipticPoints
