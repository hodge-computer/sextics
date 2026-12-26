import HodgeComputer.Constructions.PolynomialCurves.AmbientPullback

/-!
# Cofactor transport on the sixth-root Fermat cover

Work over any field carrying the six physical derivatives and a sixth root T.
Keeping the Fermat parameters constant leaves five derivatives in the quotient.
The two nontrivial cofactor columns are computed via the radial derivative.

Based on the Fermat-cover construction by `fqlx` with OpenAI ChatGPT assistance.
The ambient calculation was prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace FermatCover.Ambient
open ResidueCalculus

structure Chart (L : Type*) [Field L] where
  D : Fin 6 → Derivation ℤ L L
  x : Fin 6 → L
  T : L
  coords : ∀ i j, D i (x j) = if j = i then 1 else 0
  root : T^6 = x 3^6 + x 5^6
  nonzero : T ≠ 0
  transverse : T^2 - x 4^2 ≠ 0
  first : x 3 ≠ 0

namespace Chart
variable {L : Type*} [Field L] (p : Chart L)

def a := p.x 3 / p.T
def b := p.x 5 / p.T
def radial := p.a • p.D 3 + p.b • p.D 5
def S := p.x 4^2 + p.T^2
def P := p.x 4 * p.T
def δ := p.T^2 - p.x 4^2
def J := 2 * p.a^5 * p.δ / p.T
def z : Fin 5 → L := ![p.x 0, p.x 1, p.x 2, p.S, p.P]

def E : Fin 5 → Derivation ℤ L L :=
  ![p.D 0, p.D 1, p.D 2,
    (2 * p.δ)⁻¹ • (p.T • p.radial - p.x 4 • p.D 4),
    p.δ⁻¹ • (p.T • p.D 4 - p.x 4 • p.radial)]

theorem a_ne : p.a ≠ 0 := div_ne_zero p.first p.nonzero

theorem fermat : p.a^6 + p.b^6 = 1 := by
  rw [a, b, div_pow, div_pow, ← add_div, ← p.root, div_self (pow_ne_zero _ p.nonzero)]

variable [CharZero L]

theorem dt (i : Fin 6) :
    p.D i p.T = p.a^5 * p.D i (p.x 3) + p.b^5 * p.D i (p.x 5) := by
  have h := congrArg (p.D i) p.root
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub] at h
  unfold a b
  field_simp [p.nonzero]
  linear_combination h / 6

omit [CharZero L] in
theorem radial_apply (u : L) :
    p.radial u = p.a * p.D 3 u + p.b * p.D 5 u := by
  simp [radial, _root_.smul_apply]

omit [CharZero L] in
theorem radial_x (i : Fin 6) :
    p.radial (p.x i) = p.a * p.D 3 (p.x i) + p.b * p.D 5 (p.x i) := p.radial_apply _

theorem dr : p.radial p.T = 1 := by
  simp [p.radial_apply, p.dt, p.coords]
  linear_combination p.fermat

theorem parameters (i : Fin 5) : p.E i p.a = 0 ∧ p.E i p.b = 0 := by
  have ha : p.x 3 = p.a * p.T := (div_mul_cancel₀ _ p.nonzero).symm
  have hb : p.x 5 = p.b * p.T := (div_mul_cancel₀ _ p.nonzero).symm
  have hd : p.E i (p.x 3) = p.a * p.E i p.T ∧ p.E i (p.x 5) = p.b * p.E i p.T := by
    fin_cases i <;> simp [E, _root_.smul_apply, p.dr, p.dt, p.radial_x, p.coords] <;> constructor <;> ring
  unfold a b
  rw [Derivation.leibniz_div, Derivation.leibniz_div, hd.1, hd.2, ha, hb]
  constructor <;> ring

theorem dual (i j : Fin 5) : p.E i (p.z j) = if j = i then 1 else 0 := by
  have hd : p.δ ≠ 0 := p.transverse
  fin_cases i <;> fin_cases j <;>
    simp [E, z, S, P, _root_.smul_apply, Derivation.leibniz,
      Derivation.leibniz_pow, p.dr, p.dt, p.radial_x, p.coords] <;>
    (try right) <;> field_simp <;> (try unfold δ) <;> ring

/-- Extension of the Fermat parameter field fixed by the five relative derivations. -/
abbrev constants := AmbientCurve.constants p.E

/-- Cofactor pullback of a quotient vector field, with zero parameter component. -/
def pull (w : Fin 5 → L) : Fin 6 → L :=
  let r := p.x 4 / p.T
  let h := p.a^5 * (w 3 - 2 * r * w 4)
  ![p.J * w 0, p.J * w 1, p.J * w 2, p.a * h,
    p.a^5 * (2 * w 4 - r * w 3), p.b * h]

theorem div_radial (v : L) :
    p.D 3 (p.a * v) + p.D 5 (p.b * v) = p.radial v + v / p.T := by
  rw [Derivation.leibniz, Derivation.leibniz, p.radial_apply]
  have h : p.D 3 p.a + p.D 5 p.b = 1 / p.T := by
    have ha : p.x 3 = p.a * p.T := (div_mul_cancel₀ _ p.nonzero).symm
    have hb : p.x 5 = p.b * p.T := (div_mul_cancel₀ _ p.nonzero).symm
    unfold a b
    rw [Derivation.leibniz_div, Derivation.leibniz_div]
    simp [p.dt, p.coords]
    rw [ha,hb]
    field_simp [p.nonzero]
    linear_combination -p.fermat
  simp only [smul_eq_mul]
  linear_combination v * h

theorem axial (i : Fin 6) (hi : i < 3) : p.D i p.J = 0 := by
  have hx (j : Fin 6) (hj : 3 ≤ j) : p.D i (p.x j) = 0 := by rw [p.coords, ite_eq_right (by omega)]
  have h : p.D i p.T = 0 := by rw [p.dt, hx 3 (by decide), hx 5 (by decide)]; ring
  simp [J, δ, a, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow,
    hx 3 (by decide), hx 4 (by decide), h, show p.D i 2 = 0 by simpa using (p.D i).map_natCast 2]

theorem divergence (w : Fin 5 → L) :
    fieldDivergence p.D (p.pull w) = p.J * fieldDivergence p.E w := by
  have hα : p.radial p.a = 0 := by
    unfold a
    rw [Derivation.leibniz_div, p.dr, p.radial_x]
    simp [p.coords, a, mul_div_cancel₀ _ p.nonzero]
  have hy : p.D 4 p.a = 0 := by
    simp [a, Derivation.leibniz_div, p.dt, p.coords]
  have hd : p.δ ≠ 0 := p.transverse
  simp [fieldDivergence, pull, Fin.sum_univ_succ, -Derivation.leibniz]
  rw [add_comm (p.D 4 _) (p.D 5 _), ← add_assoc (p.D 3 _), p.div_radial]
  rw [Derivation.leibniz (p.D 0), Derivation.leibniz (p.D 1), Derivation.leibniz (p.D 2),
    p.axial 0 (by decide), p.axial 1 (by decide), p.axial 2 (by decide)]
  have h2 (d : Derivation ℤ L L) : d 2 = 0 := by simpa using d.map_natCast 2
  simp [E, _root_.smul_apply, Derivation.leibniz, Derivation.leibniz_div,
    Derivation.leibniz_pow, hα, hy, p.dr, p.dt, p.radial_x, p.coords, h2]
  unfold J
  field_simp [p.nonzero]
  ring

end Chart

open MvPolynomial AmbientCurve

abbrev Poly (k : Type*) [CommRing k] := MvPolynomial (Fin 5) k

/-- Exactness for a double pole, with unrestricted additional poles. -/
def Exact {k : Type*} [Field k] (G U : Poly k) : Prop :=
  ∃ v : Fin 5 → FieldOf k 5,
    fieldDivergence (spatial k (FieldOf k 5)) v =
      algebraMap (Poly k) (FieldOf k 5) U / algebraMap (Poly k) (FieldOf k 5) G ^ 2

namespace Chart
variable {L : Type*} [Field L] [CharZero L] (p : Chart L)

def eval : Poly p.constants →+* L := eval₂Hom p.constants.subtype p.z

/-- The relative primitive pulls back across the cover with multiplier J. -/
theorem pullback (G U : Poly p.constants) (h : Exact G U) :
    ∃ w, fieldDivergence p.D w = p.J * (p.eval U / p.eval G ^ 2) := by
  have hc (i : Fin 5) (c : p.constants) : p.E i (p.constants.subtype c) = 0 :=
    c.property i
  obtain ⟨w, hw⟩ := AmbientCurve.substitute (K := FieldOf p.constants 5)
    p.constants.subtype p.z p.E hc p.dual U G 2 h
  exact ⟨p.pull w, (p.divergence w).trans (congrArg (p.J * ·) hw)⟩

def α : p.constants := ⟨p.a, fun i => (p.parameters i).1⟩
def β : p.constants := ⟨p.b, fun i => (p.parameters i).2⟩

/-- A single quotient density contributes the target and one nontrivial character. -/
theorem source :
    p.J * p.eval (C (1 / (2 * p.α^2)) * X 0^3 * X 3) =
      p.x 0^3 * p.x 3^3 * (1 - p.x 4^4 / p.T^4) := by
  simp only [eval, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', map_div₀,
    map_one, map_ofNat]
  change p.J * (1 / (2 * p.a^2) * p.x 0^3 * p.S) = _
  unfold J δ S
  rw [show p.x 3 = p.a * p.T from (div_mul_cancel₀ _ p.nonzero).symm]
  field_simp [p.a_ne, p.nonzero]
  ring

end Chart
end FermatCover.Ambient
