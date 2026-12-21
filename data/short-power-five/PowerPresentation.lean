import Proposal.PowerContactCalculus
import Proposal.PowerCuts

/-!
# Four complementary pairs on the hyperplane section

Use the common coordinate w = z + p - ℓ so that w = z on the moving
section p = ℓ. The last complementary entry is the divided difference
of two polynomial expressions. All formulas work over any commutative ring.
-/

namespace Power.Contact
open MvPolynomial Power.Eight
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] (v : Params R)

def fifth (a b : R) : R :=
  a^5 + a^4*b + a^3*b^2 + a^2*b^3 + a*b^4 + b^5

def lastEntry (x y z a b p : R) : R :=
  let l := ell v x y
  let w := z + p - l
  fifth p l + v 45 * x^4 * (p+l) -
    (w+z) * (evenPart v a b z + (w^2 - quad v a b) *
      (mid v a b + v 40 * (w^2 + z^2)))

def entries (x y z a b p : R) : Fin 8 → R :=
  let w := z + p - ell v x y
  ![z - line v x y, psi v x y z,
    w^2 - quad v a b, evenPart v a b w,
    cubic v x y + other v a b, 30 * (cubic v x y - other v a b),
    p - ell v x y, lastEntry v x y z a b p]

private theorem divide (p l z q j r c : R) :
    let w := z + p - l
    (w^2 - q) * (j + r*w^2 + c*w^4) -
      (p-l) * ((w+z) * ((j+r*z^2+c*z^4) + (w^2-q)*(r+c*(w^2+z^2)))) =
    (z^2 - q) * (j + r*z^2 + c*z^4) := by
  dsimp only
  ring

theorem qform_entries (x y z a b p : R) :
    qform (entries v x y z a b p) =
      first v x y z + second v a b z + p^6 + v 45 * x^4 * p^2 := by
  let l := ell v x y
  let w := z + p - l
  have hd :
      (w^2 - quad v a b) * evenPart v a b w -
        (p-l) * ((w+z) * (evenPart v a b z + (w^2 - quad v a b) *
          (mid v a b + v 40 * (w^2 + z^2)))) =
        (z^2 - quad v a b) * evenPart v a b z :=
    divide p l z _ _ _ _
  change (z - line v x y) * psi v x y z +
      (w^2 - quad v a b) * evenPart v a b w +
      (cubic v x y + other v a b) * (30 * (cubic v x y - other v a b)) +
      (p-l) * (fifth p l + v 45 * x^4 * (p+l) -
        (w+z) * (evenPart v a b z + (w^2 - quad v a b) *
          (mid v a b + v 40 * (w^2 + z^2)))) =
      ((z - line v x y) * psi v x y z + 30 * cubic v x y ^ 2 -
       l ^ 6 - v 45 * x^4 * l ^ 2 - v 46 * z^6) +
      ((z^2 - quad v a b) * evenPart v a b z - 30 * other v a b ^ 2 + v 46 * z^6) +
      p^6 + v 45 * x^4 * p^2
  rw [← hd]
  unfold fifth
  ring

abbrev Ambient (R : Type*) [CommRing R] := MvPolynomial (Fin 6) R

def presentation : Fin 8 → Ambient R :=
  entries (C ∘ v) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)

def polynomial : Ambient R :=
  first (C ∘ v) (X 0) (X 1) (X 2) + second (C ∘ v) (X 3) (X 4) (X 2) +
    X 5 ^ 6 + C (v 45) * X 0 ^ 4 * X 5 ^ 2

theorem equation : qform (presentation v) = polynomial v :=
  qform_entries _ _ _ _ _ _ _

theorem map_entries (f : R →+* S) (x y z a b p : R) (i : Fin 8) :
    f (entries v x y z a b p i) =
      entries (f ∘ v) (f x) (f y) (f z) (f a) (f b) (f p) i := by
  fin_cases i <;>
    simp [entries, lastEntry, fifth, map_quad, map_line, map_ell, map_psi, map_cubic,
      map_other, map_evenPart, map_mid, map_ofNat]

theorem map_presentation (f : R →+* S) (i : Fin 8) :
    MvPolynomial.map f (presentation v i) = presentation (f ∘ v) i := by
  rw [presentation, map_entries, presentation]
  have hc : (MvPolynomial.map (σ := Fin 6) f) ∘ C ∘ v = C ∘ (f ∘ v) := by
    funext k
    simp
  simp only [hc, map_X]

theorem map_polynomial (f : R →+* S) :
    MvPolynomial.map f (polynomial v) = polynomial (f ∘ v) := by
  rw [← equation, ← equation]
  simp only [qform, map_add, map_mul, map_presentation]

theorem cuts {L : Type} [Field L] (u : Params L) (h : u 29 ≠ 0) : Cuts (presentation u) := by
  refine ⟨![u 0, u 1], ![u 2, u 3], ![u 29, u 30, u 31], ?_, ?_, ?_, h⟩
  all_goals simp [presentation, entries, line, ell, quad, mul_comm]

end
end Power.Contact
