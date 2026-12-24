import HodgeComputer.Constructions.Cartier.PowerCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Separation from two rational derivative images

A nonzero scalar multiplier is enough in the Cartier recurrence, so the two
signs give the same obstruction. The Taylor homomorphism and the bound on
denominators are those of the two-parameter contact argument in
`short-power-five`. The duality step follows its coefficient projection.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation
open Power.Hasse Power.Place PowerSeries
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] series_char
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

section Diagonal
variable {R : Type*} [CommRing R] [CharP R 7] [IsDomain R]

/-- Extract the diagonal at the powers of seven. The scalar can be either
sign, or any nonzero constant of the residue domain. -/
theorem diagonal (α : PowerSeries (PowerSeries R)) (a : R) (ha : a ≠ 0)
    (hc : (outer (PowerSeries R))^[6] ((onCoeffs (outer R))^[6] α) = C (C a) * α^7)
    (h0 : coeff 0 (coeff 0 α) ≠ 0) (n : ℕ) :
    coeff (7^n - 1) (coeff (7^n - 1) α) ≠ 0 := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    let i := 7^n - 1
    have hi : 7^(n + 1) - 1 = 7 * i + 6 := by
      have : 0 < (7 : ℕ)^n := Nat.pow_pos (by decide)
      dsimp [i]
      rw [pow_succ]
      omega
    rw [hi]
    intro hz
    have h := congrArg (fun t => coeff (7*i) (coeff (7*i) t)) hc
    simp only [outer_iter, onCoeffs_iter, coeff_natCast_mul, hz, mul_zero, coeff_C_mul,
      coeff_seven] at h
    exact mul_ne_zero ha (pow_ne_zero 7 ih) h.symm

end Diagonal

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Separate the class of β in the quotient by the sum of the two images. -/
theorem functional (d e : Derivation K L L) (β : L)
    (hβ : ∀ x y, β ≠ d x + e y) :
    ∃ m : L →ₗ[K] K, (∀ x, m (d x) = 0) ∧ (∀ x, m (e x) = 0) ∧ m β = 1 := by
  let N := LinearMap.range (d.toLinearMap.coprod e.toLinearMap)
  have hn : N.mkQ β ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    rintro ⟨⟨x,y⟩, h⟩
    exact hβ x y h.symm
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one K hn
  have h (x y : L) : (g.comp N.mkQ) (d x + e y) = 0 := by
    have hz : N.mkQ (d x + e y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨(x,y), rfl⟩
    rw [LinearMap.comp_apply, hz, map_zero]
  exact ⟨g.comp N.mkQ, fun x => by simpa using h x 0, fun y => by simpa using h 0 y, hg⟩

abbrev Series := PowerSeries (PowerSeries (ZMod 7))
abbrev d₁ := outer (PowerSeries (ZMod 7))
abbrev d₂ := onCoeffs (outer (ZMod 7))

/-- A Cartier multiplier is allowed provided its constant value is nonzero. -/
def Recurs (α : Series) : Prop :=
  ∃ a : ZMod 7, a ≠ 0 ∧ d₁^[6] (d₂^[6] α) = C (C a) * α^7

theorem positive (α : Series) (h : d₁^[6] (d₂^[6] α) = α^7) : Recurs α :=
  ⟨1, one_ne_zero, by simpa using h⟩

theorem negative (α : Series) (h : d₁^[6] (d₂^[6] α) = -α^7) : Recurs α :=
  ⟨-1, neg_ne_zero.mpr one_ne_zero, by simpa using h⟩

variable [CharZero L] {σ : Type*} [Fintype σ] [DecidableEq σ]
  [Algebra (MvPolynomial σ ℚ) L] [IsFractionRing (MvPolynomial σ ℚ) L]
  {y : σ → localAt σ L}

/-- The two-variable Taylor expansion at the marked place. -/
def special (hy : Chart y) (i j : σ) : localAt σ L →+* Series :=
  two (hy.small i) (hy.small j) (π σ L)

/-- The input β needs to be regular only at the marked place. The potential
primitives x and z can have poles there. -/
theorem obstruct (hy : Chart y) (i j : σ) (β : localAt σ L) (α : Series)
    (he : special hy i j β = α) (hc : Recurs α) (h0 : coeff 0 (coeff 0 α) ≠ 0)
    (x z : L) : β.val ≠ dual y i x + dual y j z := by
  intro h
  obtain ⟨a, ha, hα⟩ := hc
  obtain ⟨n, w, hw, hn⟩ :=
    diagonal_divisible (hy.commute i j) (hy.big i) (hy.big j) (bounded σ L) x z
  apply diagonal α a ha hα h0 n
  rw [← he, special, two_coeff]
  apply π_div _ w hw
  rw [pair_val, h, hn]

/-- Interface for prescribed vertical derivations over an arbitrary ground field. -/
theorem separate (hy : Chart y) (i j : σ) (d e : Derivation K L L)
    (hd : d.restrictScalars ℤ = dual y i) (he : e.restrictScalars ℤ = dual y j)
    (β : localAt σ L) (α : Series) (hβ : special hy i j β = α)
    (hc : Recurs α) (h0 : coeff 0 (coeff 0 α) ≠ 0) :
    ∃ m : L →ₗ[K] K, (∀ x, m (d x) = 0) ∧ (∀ x, m (e x) = 0) ∧ m β.val = 1 := by
  apply functional
  intro x z
  change β.val ≠ d.restrictScalars ℤ x + e.restrictScalars ℤ z
  rw [hd, he]
  exact obstruct hy i j β α hβ hc h0 x z

end
end PfaffianCurrent.Separation
