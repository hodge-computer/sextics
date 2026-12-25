import Proposal.SeedApplication
import Proposal.AmbientCurve

/-!
# Rational exactness for the moving Weierstrass equation

Only the two passive parameters contribute to the coefficient field. The
generic level is one of the four moving variables. Prepared with OpenAI Codex.
-/

noncomputable section
namespace CycleWeierstrass

open AmbientCurve ResidueCalculus MvPolynomial

variable {R : Type} [Field R] [CharZero R]

abbrev CoordinateRing (R : Type) [CommRing R] := MvPolynomial (Fin 5) R

variable (K : Type) [Field K] [CharZero K] [Algebra R K]
  [Algebra (CoordinateRing R) K] [IsFractionRing (CoordinateRing R) K]
  [IsScalarTower R (CoordinateRing R) K]

theorem integral_tangent
    (hdimK : Algebra.trdeg R K = 5)
    (e : Passive →+* R) (he : Function.Injective e)
    (A : CoordinateRing R) :
    ∃ T : Fin 5 → K, (∑ i, T i * spatial R K i
      (algebraMap (CoordinateRing R) K (ambientIntegral (1 + e (X 0)) (e (X 1))))) = 0 ∧
      fieldDivergence (spatial R K) T = algebraMap (CoordinateRing R) K A := by
  apply with_family e he
  intro E _ _ _ _ _ _ f b hf hlevel
  let : Algebra.EssFiniteType R (InputField R) :=
    fractionRing_essFiniteType R (Inputs R)
  exact of_injective (k := R) (n := 4) (E := E) (InputField R)
    (trdeg_spatial R 4) K (by simpa using hdimK) f hf _ b hlevel A

/-- The physical short Weierstrass equation in the ambient field. -/
def ambientPhysical (v h : R) : K :=
  let κ := algebraMap R K
  let x := fun i => algebraMap (CoordinateRing R) K (X i)
  physical (κ v) (κ h) (x 0) (x 1) (x 2) (x 3) (x 4)

omit [CharZero R] [IsFractionRing (CoordinateRing R) K] in
theorem ambient_scale (v h : R) :
    algebraMap (CoordinateRing R) K (ambientIntegral v h) =
      20736 * ambientPhysical K v h := by
  rw [ambientIntegral, Term.value_map, model_formula, integral_physical]
  simp only [ambientPhysical, IsScalarTower.algebraMap_apply R (CoordinateRing R) K]
  rfl

theorem physical_tangent
    (hdimK : Algebra.trdeg R K = 5)
    (e : Passive →+* R) (he : Function.Injective e)
    (A : CoordinateRing R) :
    ∃ T : Fin 5 → K, (∑ i, T i * spatial R K i
      (ambientPhysical K (1 + e (X 0)) (e (X 1)))) = 0 ∧
      fieldDivergence (spatial R K) T = algebraMap (CoordinateRing R) K A := by
  obtain ⟨T, ht, hdiv⟩ := integral_tangent K hdimK e he A
  refine ⟨T, ?_, hdiv⟩
  have hscale (D : Derivation ℤ K K) (x : K) : D (20736 * x) = 20736 * D x := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul D 20736 x
  apply mul_left_cancel₀ (by norm_num : (20736 : K) ≠ 0)
  rw [mul_zero, Finset.mul_sum]
  rw [ambient_scale] at ht
  simpa only [hscale, mul_left_comm (20736 : K)] using ht

/-- Arbitrary polynomial numerators and all pole orders, with the physical
normalization of the moving Weierstrass equation. -/
theorem physical_exact
    (hdimK : Algebra.trdeg R K = 5)
    (e : Passive →+* R) (he : Function.Injective e)
    (A : CoordinateRing R) (j : ℕ) :
    ∃ V : Fin 5 → K, fieldDivergence (spatial R K) V =
      algebraMap (CoordinateRing R) K A /
        ambientPhysical K (1 + e (X 0)) (e (X 1)) ^ j :=
  pole _ _ _ (physical_tangent K hdimK e he A) j

/-- The ambient field may be taken canonically, with no dimension hypothesis. -/
theorem moving_exact
    (e : Passive →+* R) (he : Function.Injective e)
    (A : CoordinateRing R) (j : ℕ) :
    ∃ V : Fin 5 → FieldOf R 5, fieldDivergence (spatial R (FieldOf R 5)) V =
      algebraMap (CoordinateRing R) (FieldOf R 5) A /
        ambientPhysical (FieldOf R 5) (1 + e (X 0)) (e (X 1)) ^ j :=
  physical_exact (FieldOf R 5) (by simpa using trdeg_spatial R 5) e he A j

/-- A simple integral-model pole, ready for a polynomial pullback. -/
theorem integral_exact
    (e : Passive →+* R) (he : Function.Injective e)
    (A : CoordinateRing R) :
    ∃ V : Fin 5 → FieldOf R 5, fieldDivergence (spatial R (FieldOf R 5)) V =
      algebraMap (CoordinateRing R) (FieldOf R 5) A /
        algebraMap (CoordinateRing R) (FieldOf R 5)
          (ambientIntegral (1 + e (X 0)) (e (X 1))) := by
  have ht := integral_tangent (FieldOf R 5) (by simpa using trdeg_spatial R 5) e he A
  simpa only [pow_one] using pole _ _ _ ht 1

def shift (a : ℤ) : Passive →+* Passive :=
  eval₂Hom C ![X 0 + C a, X 1]

theorem shift_injective : Function.Injective (shift (-1)) := by
  have h : (shift 1).comp (shift (-1)) = RingHom.id Passive := by
    apply ringHom_ext
    · simp [shift]
    · intro i
      fin_cases i <;> simp [shift]
  exact Function.LeftInverse.injective (g := shift 1) (fun p => RingHom.congr_fun h p)

/-- Take the two polynomial variables to be v and h themselves. -/
theorem unshifted_exact
    (e : Passive →+* R) (he : Function.Injective e)
    (A : CoordinateRing R) :
    ∃ V : Fin 5 → FieldOf R 5, fieldDivergence (spatial R (FieldOf R 5)) V =
      algebraMap (CoordinateRing R) (FieldOf R 5) A /
        algebraMap (CoordinateRing R) (FieldOf R 5) (ambientIntegral (e (X 0)) (e (X 1))) := by
  have hv : 1 + (e.comp (shift (-1))) (X 0) = e (X 0) := by
    simp [shift, add_comm]
  have hh : (e.comp (shift (-1))) (X 1) = e (X 1) := by simp [shift]
  simpa only [hv, hh] using integral_exact (e.comp (shift (-1))) (he.comp shift_injective) A

end CycleWeierstrass
end
