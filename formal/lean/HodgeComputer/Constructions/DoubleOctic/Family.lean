import HodgeComputer.Constructions.DoubleOctic.Regular
import HodgeComputer.Constructions.DoubleOctic.Slice
import HodgeComputer.Constructions.DoubleOctic.Differential

/-!
# The universal even octic

We take the 85 coefficients relative to the normalized Fermat point,
together with the 18 fixed parameters. The slice differential realizes
every tangent vector on this base. Hence its 103 coordinates are
algebraically independent. One vertical derivation still detects the
nonboundary variation.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Family

open MvPolynomial DoubleOctic.Slice DoubleOctic.Rank DoubleOctic.Grading DoubleOctic.Presentation
  DoubleOctic.Euler DoubleOctic.Directions DoubleOctic.Separation DoubleOctic.Projection DoubleOctic.Homotopy DoubleOctic.Normal
  DoubleOctic.CliffordMatrix DoubleOctic.Labels DoubleOctic.Differential DoubleOctic.Specializes DoubleOctic.Generic
noncomputable section

variable {K L : Type*} [Field K] [Field L]

theorem fermat_map (i : K →+* L) : MvPolynomial.map i (fermat K) = fermat L := by
  simp [fermat, map_ofNat]

def family (x : Base → K) : Poly K :=
  fermat K + assemble octic (fun i => x (.inl i))

theorem pure_family (x : Base → K) : Pure octic (family x) :=
  pure_fermat.add (pure_assemble _)

theorem at_zero [CharZero K] {x : Base → K} (hx : AlgebraicIndependent ℚ x) :
    (Test.atPoint hx 0).Poly (family x) (fermat ℚ) := by
  let t := Test.atPoint hx 0
  have hf := t.poly_fixed (fermat ℚ)
  rw [fermat_map] at hf
  have ha := assemble_rel t (g := octic) (v := fun a => x (.inl a))
    (w := 0) (fun a => Test.variable_at hx 0 (.inl a))
  rw [map_zero] at ha
  simpa only [family, add_zero] using t.poly_add hf ha

theorem quad_pure {Y : Fin 5 → Poly L} (hy : Shape Y) : Pure octic (quad Y) := by
  have ha := (hy 0).neg.mul (hy 0)
  have hb := (hy 1).mul (hy 2)
  have hc := (hy 3).mul (hy 4)
  rw [show column 0 + column 0 = octic by decide] at ha
  rw [show column 1 + column 2 = octic by decide] at hb
  rw [show column 3 + column 4 = octic by decide] at hc
  exact (ha.add hb).add hc

def baseOf (x : Axis → L) (j : Fin 18 → Axis) : Base → L :=
  Sum.elim (coefficients octic (quad (forms column x) - fermat L)) (x ∘ j)

theorem equation (x : Axis → L) (j : Fin 18 → Axis) :
    family (baseOf x j) = quad (forms column x) := by
  change fermat L + assemble octic (coefficients octic (quad (forms column x) - fermat L)) = _
  have h := assemble_coeff ((quad_pure (forms_shape x)).sub pure_fermat)
  exact (congrArg (fermat L + ·) h).trans (add_sub_cancel _ _)

theorem family_map (i : K →+* L) (x : Base → K) :
    MvPolynomial.map i (family x) = family (i ∘ x) := by
  simp [family, fermat_map, assemble, map_monomial]

theorem vertical_coeff (d : Derivation ℤ L L) (p : Poly L) (a : Exp) :
    d (p.coeff a) = (vertical d p).coeff a := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [vertical_monomial]
    by_cases h : m = a <;> simp [coeff_monomial, h]
  | add p q hp hq =>
    rw [map_add]
    change d (p.coeff a + q.coeff a) = (vertical d p).coeff a + (vertical d q).coeff a
    rw [map_add, hp, hq]

theorem vertical_forms (d : Derivation ℤ L L) (x : Axis → L) :
    (fun i => vertical d (forms column x i)) = forms column (d ∘ x) := by
  funext i
  simp [forms, assemble, map_sum, vertical_monomial]

theorem base_deriv [CharZero L] (x : Axis → L) (j : Fin 18 → Axis) (d : Derivation ℤ L L)
    (k : Base) : d (baseOf x j k) = DoubleOctic.Slice.total (forms column x) j (d ∘ x) k := by
  cases k with
  | inr i => rfl
  | inl a =>
    have hf : vertical d (fermat L) = 0 := by
      rw [← fermat_map (algebraMap ℚ L)]
      exact vertical_map_zero d (rat_zero d) _
    change d ((quad (forms column x) - fermat L).coeff a.val) =
      (linearization (forms column x) (forms column (d ∘ x))).coeff a.val
    rw [vertical_coeff, map_sub, hf, sub_zero, ← linearization_deriv, vertical_forms]

/-- A point of the one-dimensional fiber with its vertical velocity. -/
structure Fiber (L : Type*) [Field L] [CharZero L] where
  x : Axis → L
  hx : AlgebraicIndependent ℚ x
  j : Fin 18 → Axis
  base : AlgebraicIndependent ℚ (baseOf x j)
  d : Derivation ℤ L L
  fixed : ∀ i, d (baseOf x j i) = 0
  motion : ¬ Boundary (forms column x) (fun i => vertical d (forms column x i))

section
variable [CharZero L] [Algebra (MvPolynomial Axis ℚ) L] [IsFractionRing (MvPolynomial Axis ℚ) L]

theorem fiber : Nonempty (Fiber L) := by
  let x : Axis → L := variableAt L
  have hx : AlgebraicIndependent ℚ x := free
  obtain ⟨j, z, hs, hz, hb⟩ := slice _ (onto hx)
  have he (v : Axis → L) : along v ∘ x = v := funext (along_X v)
  refine ⟨x, hx, j, ?_, along z, ?_, ?_⟩
  · apply DoubleOctic.Differential.independent
    intro w
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨along v, fun k => by rw [base_deriv, he]⟩
  · intro i
    rw [base_deriv, he, hz]
    rfl
  · rw [vertical_forms, he]
    exact hb

end
end
end DoubleOctic.Family
