import HodgeComputer.Constructions.DoubleOctic.Directions
import HodgeComputer.Constructions.DoubleOctic.Homotopy

/-!
# Eight entries and two parameter derivatives

We number the complementary pairs consecutively. The first six columns of
the Jacobian are spatial, and the last two differentiate the coefficients.

Adapted from the corresponding PowerEight module of short-power-five.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace Power.Eight

open MvPolynomial DoubleOctic.Directions
noncomputable section

/-- Sum of the four complementary products. -/
def qform {R : Type*} [CommRing R] (Y : Fin 8 → R) : R :=
  Y 0 * Y 1 + Y 2 * Y 3 + Y 4 * Y 5 + Y 6 * Y 7

variable {L : Type*} [CommRing L]

/-- Six spatial derivatives followed by two coefficient derivatives. -/
def eight (d e : Derivation ℤ L L) :
    Fin 8 → Derivation ℤ (MvPolynomial (Fin 6) L) (MvPolynomial (Fin 6) L) :=
  Fin.lastCases (vertical e) (Fin.lastCases (vertical d) (partialD L))

@[simp] theorem eight_spatial (d e : Derivation ℤ L L) (i : Fin 6) :
    eight d e i.castSucc.castSucc = partialD L i := by
  simp [eight]

@[simp] theorem eight_first (d e : Derivation ℤ L L) :
    eight d e (Fin.last 6).castSucc = vertical d := by
  rw [eight, Fin.lastCases_castSucc, Fin.lastCases_last]

@[simp] theorem eight_second (d e : Derivation ℤ L L) :
    eight d e (Fin.last 7) = vertical e :=
  Fin.lastCases_last

theorem eight_commute {d e : Derivation ℤ L L} (h : Function.Commute d e)
    (i j : Fin 8) : Function.Commute (eight d e i) (eight d e j) := by
  have hv : Function.Commute (vertical (σ := Fin 6) d) (vertical e) := by
    apply commute_of_generators
    · intro c
      simp only [vertical_C, h c]
    · simp
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact Function.Commute.refl _
  · rename_i j
    cases j using Fin.lastCases
    · simpa only [eight_second, eight_first] using hv.symm
    · simpa only [eight_second, eight_spatial] using vertical_commute e _
  · rename_i i
    cases i using Fin.lastCases
    · simpa only [eight_second, eight_first] using hv
    · simpa only [eight_second, eight_spatial] using (vertical_commute e _).symm
  rename_i i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact Function.Commute.refl _
  · simpa only [eight_first, eight_spatial] using vertical_commute d _
  · simpa only [eight_first, eight_spatial] using (vertical_commute d _).symm
  · simpa only [eight_spatial] using (partials_commute (L := L) _ _)

end
end Power.Eight
