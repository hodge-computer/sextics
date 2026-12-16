import HodgeComputer.Constructions.DoubleOctic.Sample
import HodgeComputer.Constructions.DoubleOctic.Specializes

/-!
# The generic presentation has surjective differential

Choose algebraically independent entries in all 104 slots. Specialize
the coefficient directions to the explicit sparse presentation. A
right inverse there gives a nonzero minor in the generic family.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Generic

open DoubleOctic.Labels DoubleOctic.Grading DoubleOctic.Rank DoubleOctic.Directions DoubleOctic.Presentation
  DoubleOctic.Homotopy DoubleOctic.Specializes DoubleOctic.Sample DoubleOctic.Euler MvPolynomial Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem assemble_rel (t : Test K L) {g : Grade} {v : Label g → L} {w : Label g → K}
    (h : ∀ i, t.rel (v i) (w i)) : t.Poly (assemble g v) (assemble g w) := by
  intro a
  by_cases he : wt a = g
  · exact (coeff_assemble v ⟨a, he⟩).symm ▸
      (coeff_assemble w ⟨a, he⟩).symm ▸ h ⟨a, he⟩
  · rw [pure_assemble _ _ he, pure_assemble _ _ he]
    exact t.zeros

theorem forms_rel (t : Test K L) {ι : Type} {g : ι → Grade}
    {v : Slots g → L} {w : Slots g → K} (h : ∀ i, t.rel (v i) (w i)) (i : ι) :
    t.Poly (forms g v i) (forms g w i) :=
  assemble_rel t (g := g i) fun a => h ⟨i, a⟩

/-- Specialize a generic presentation to any tuple of the right degrees. -/
theorem at_forms {x : Axis → L} (hx : AlgebraicIndependent K x)
    {Y : Fin 5 → Poly K} (hy : Shape Y) (i : Fin 5) :
    (Test.atPoint hx (entries column Y)).Poly (forms column x i) (Y i) := by
  have h := forms_rel (g := column) (Test.atPoint hx (entries column Y))
    (Test.variable_at hx (entries column Y)) i
  rwa [forms_entries column Y hy] at h

theorem grad_rel (t : Test K L) {Y : Fin 5 → Poly L} {y : Fin 5 → Poly K}
    (h : ∀ i, t.Poly (Y i) (y i)) (j : Fin 5) : t.Poly (grad Y j) (grad y j) := by
  fin_cases j
  · change t.Poly (-2 * Y 0) (-2 * y 0)
    rw [neg_mul, neg_mul, two_mul, two_mul]
    exact t.poly_neg (t.poly_add (h 0) (h 0))
  · exact h 2
  · exact h 1
  · exact h 4
  · exact h 3

theorem tangent_rel (t : Test K L) {Y : Fin 5 → Poly L} {y : Fin 5 → Poly K}
    (h : ∀ i, t.Poly (Y i) (y i)) :
    t.Mat (LinearMap.toMatrix' (tangent Y)) (LinearMap.toMatrix' (tangent y)) := by
  intro i j
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  have he := t.poly_sum Finset.univ (fun k =>
    t.poly_mul (grad_rel t h k) (forms_rel (g := column) t (t.single j) k))
  exact he i.val

/-- Generic surjectivity is obtained by a polynomial specialization,
without guessing any particular minor. -/
theorem onto [CharZero K] {x : Axis → L} (hx : AlgebraicIndependent K x) :
    Function.Surjective (tangent (forms column x)) :=
  let t := Test.atPoint hx (entries column (sample K))
  t.surjective _ _ (tangent_rel t (at_forms hx sample_shape)) DoubleOctic.Sample.onto

end
end DoubleOctic.Generic
