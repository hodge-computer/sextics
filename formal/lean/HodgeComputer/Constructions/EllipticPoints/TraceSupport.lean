import HodgeComputer.Constructions.EllipticPoints.Correspondence
import HodgeComputer.Constructions.EllipticPoints.Localize
import HodgeComputer.Constructions.EllipticPoints.WeightedTrace

/-!
# Support of the transmitted primitive

We first trace rational functions and then reduce the resulting rational
primitive. At every off-branch abscissa outside (25), regularity of its even
horizontal coefficients excludes all moving terms at that abscissa.
-/

noncomputable section
namespace EllipticPoints
open Elliptic MarkingTrace
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω]
  {I : Type} [Fintype I] [IsAlgClosed K]

private theorem remove_factor (d : I → Derivation ℚ K K) (f : K) (v : RatFunc K)
    (w : I → RatFunc K) (S : K → Prop)
    (eq : RatFunc.C (-2*f) = op (coord K) v + ∑ i, base d i (w i))
    (reg : ∀ a, a^3 + 1 ≠ 0 → ¬ S a → ∀ i, w i ∈ regularAt a) :
    ∃ (J : Type) (_ : Fintype J) (a y : J → K), MovingAt d f a y ∧ ∀ j, S (a j) := by
  let c : K := -1/2
  let k := RatFunc.C c
  refine (canonical d).necessary_supported (k*v) (fun i => k*w i) ?_ S ?_
  · have hk : coord K k = 0 := (canonical d).c _
    have h (i : I) : base d i k = 0 := by
      rw [show k = RatFunc.C c from rfl, (canonical d).bc]
      have hc : d i c = 0 := by
        simpa [c] using (d i).map_algebraMap (-1/2 : ℚ)
      rw [hc, map_zero]
    have he : RatFunc.C f = k * (op (coord K) v + ∑ i, base d i (w i)) := by
      rw [← eq, show k = RatFunc.C c from rfl, ← map_mul]
      unfold c
      congr 1
      ring
    rw [he]
    simp only [op, Derivation.leibniz, smul_eq_mul, hk, h, mul_zero,
      add_zero, mul_add, Finset.mul_sum]
    ring
  · intro a ha hn i
    exact (mem_regularAt _ _).mp (mul_mem (regular_C a c) (reg a ha hn i))

variable [Algebra K Ω]

/-- The horizontal coefficients after tracing have no poles off the
specified fibres, except possibly at the branch values of x. -/
theorem supported_trace
    (d : I → Derivation ℚ K K) (dt : Derivation ℚ Ω Ω) (B : I → Derivation ℚ Ω Ω)
    (dt₀ : ∀ a, dt (algebraMap K Ω a) = 0)
    (ext : ∀ i a, B i (algebraMap K Ω a) = algebraMap K Ω (d i a))
    (comm : ∀ i, Function.Commute (B i) dt)
    {A b c e r α s g : K} (m : Marking A b c e r α s g)
    (t z : Ω) [Algebra.IsAlgebraic (IntermediateField.adjoin K {t}) Ω]
    (ht : dt t = 1) (hz : z ≠ 0)
    (he : z^6 = P (algebraMap K Ω A) (algebraMap K Ω b)
      (algebraMap K Ω c) (algebraMap K Ω e) t)
    (S : Polynomial K) (n : ℕ) (u v : K)
    (H : Ω) (W : I → Ω) (N : I → Polynomial K)
    (hw : ∀ j, EvenAverage.Supported S n t (W j))
    (eq : (algebraMap K Ω u + algebraMap K Ω v * t) / z^5 =
      dt H + ∑ j, B j ((W j + Polynomial.aeval t (N j) / z^6) / z^5)) :
    ∃ (J : Type) (_ : Fintype J) (a y : J → K), MovingAt d ((u + v*r)/(α*s)) a y ∧
      ∀ j, Allowed A b c e r S n (a j) := by
  let i := algebraMap K Ω
  let f := (u+v*r)/(α*s)
  let J := jac (i r) (i α) (i s) (i g) t
  obtain ⟨_, hY, hJ, ψ, hx, hy, hc⟩ :=
    m.embedding t z (transcendental_of_deriv dt dt₀ t ht) hz he
  let : Algebra (Elliptic K) Ω := ψ.toAlgebra
  have : Algebra.IsAlgebraic (Elliptic K) Ω := m.algebraic t z hz hx hy hc
  have py : ψ y ≠ 0 := hy ▸ hY
  have diff : dt (ψ x) = 2 * ψ y * J / z^5 := by
    rw [hx, hy, (m.mapHom i).jacobian t z hz he dt (dt₀ _) (dt₀ _) (dt₀ _) (dt₀ _) (dt₀ _),
      ht, mul_one]
  have px : dt (ψ x) ≠ 0 := by
    rw [diff]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) py) hJ) (pow_ne_zero _ hz)
  have ratio : dt (ψ x) / (2 * ψ y) = J / z^5 := by rw [diff]; field_simp
  have nj : J ≠ 0 := hJ
  let w (j : I) := W j + Polynomial.aeval t (N j) / z^6
  have trace : Algebra.normalizedTrace (Elliptic K) Ω ((i u + i v*t) / J) =
      scalar (-2*f) := by
    rw [m.normalized t z hz hx hy hc]
    simp only [scalar, f, map_mul, map_add, map_div₀, map_neg, map_ofNat]
    ring
  have aux (p : Ω) : dt (ψ x) / (2 * ψ y) * (p / J) = p / z^5 := by
    rw [ratio]
    field_simp
  obtain ⟨V, hV⟩ := trace_components d dt B dt₀ ext comm hc py px _ _ trace H
    (fun j => w j / J) (by
      change dt (ψ x) / (2 * ψ y) * _ = dt H + ∑ j, B j (dt (ψ x) / (2 * ψ y) * (w j / J))
      simp only [aux]
      exact eq)
  refine remove_factor d f V _ _ hV ?_
  intro a ha bad j
  exact m.regular_trace t z hz hx hy hc he a ha (w j)
    (generated_supported m t z hz he _ hc hx a S n bad (W j) (hw j) (N j))

end EllipticPoints
