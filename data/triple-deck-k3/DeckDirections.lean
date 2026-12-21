import Proposal.DeckSample

/-!
# A right inverse for the differential at the rational point

The finite table gives an integral preimage of twenty-four times every
weight-twelve invariant monomial. Cutting the entries to their required
grades commutes with the linearization because the grades in each pair
are complementary.
-/

namespace Deck.Grading
open MvPolynomial
noncomputable section
variable {K : Type*} [Field K] {g : Grade} {p : Poly K}

/-- Extract the bidegree-g terms. -/
def cut (g : Grade) : Poly K →ₗ[K] Poly K where
  toFun p := (basisMonomials (Fin 5) K).repr.symm
    (Finsupp.filter (fun a => wt a = g) ((basisMonomials (Fin 5) K).repr p))
  map_add' x y := by rw [map_add, Finsupp.filter_add, map_add]
  map_smul' c x := by rw [map_smul, Finsupp.filter_smul, map_smul, RingHom.id_apply]

@[simp] theorem cut_coeff (g : Grade) (p : Poly K) (a : Exp) :
    (cut g p).coeff a = if wt a = g then p.coeff a else 0 := by
  exact Finsupp.filter_apply (fun a => wt a = g) p.coeff a

theorem pure_cut (g : Grade) (p : Poly K) : Pure g (cut g p) := by
  intro a ha
  simp [ha]

theorem Pure.cut_eq (hp : Pure g p) : cut g p = p := by
  ext a
  by_cases h : wt a = g
  · simp [h]
  · simp [h, hp a h]

theorem Pure.cut_mul (hp : Pure g p) (h : Grade) (q : Poly K) :
    cut h (p * q) = p * cut (h - g) q := by
  ext a
  rw [cut_coeff, coeff_mul, coeff_mul]
  split
  · rename_i ha
    apply Finset.sum_congr rfl
    intro b hb
    by_cases he : wt b.1 = g
    · rw [← Finset.mem_antidiagonal.mp hb, wt_add, he, add_comm] at ha
      simp [eq_sub_iff_add_eq.mpr ha]
    · rw [hp _ he, zero_mul, zero_mul]
  · rename_i ha
    symm
    apply Finset.sum_eq_zero
    intro b hb
    by_cases he : wt b.1 = g
    · rw [← Finset.mem_antidiagonal.mp hb, wt_add, he, add_comm] at ha
      have ht : wt b.2 ≠ h - g := mt eq_sub_iff_add_eq.mp ha
      simp [ht]
    · rw [hp _ he, zero_mul]

end
end Deck.Grading

namespace Deck.Directions

open MvPolynomial Deck.Shape Deck.Grading Deck.Labels Deck.Sample KoszulTrace.KoszulMatrix
noncomputable section

abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

def rows : List Row := [
  (0,0,0,0,4), (0,0,0,2,2), (0,0,0,4,0), (0,0,3,0,2), (0,0,3,2,0),
  (0,0,6,0,0), (0,1,2,1,1), (0,2,1,0,2), (0,2,1,2,0), (0,2,4,0,0),
  (0,3,0,1,1), (0,4,2,0,0), (0,6,0,0,0), (1,0,2,1,1), (1,1,1,0,2),
  (1,1,1,2,0), (1,1,4,0,0), (1,2,0,1,1), (1,3,2,0,0), (1,5,0,0,0),
  (2,0,1,0,2), (2,0,1,2,0), (2,0,4,0,0), (2,1,0,1,1), (2,2,2,0,0),
  (2,4,0,0,0), (3,0,0,1,1), (3,1,2,0,0), (3,3,0,0,0), (4,0,2,0,0),
  (4,2,0,0,0), (5,1,0,0,0), (6,0,0,0,0)]

theorem exhaustive : ∀ x y a : Fin 7, ∀ u v : Fin 5,
    2 * ((x.val : ℤ) + y.val + a.val) + 3 * ((u.val : ℤ) + v.val) = 12 →
    2 * (a.val : ZMod 4) + u.val - v.val = 0 →
    (x.val,y.val,a.val,u.val,v.val) ∈ rows := by decide +kernel

def row (b : Exp) : Row := (b 0,b 1,b 2,b 3,b 4)

def mono (b : Row) : Poly ℚ :=
  X 0 ^ b.1 * X 1 ^ b.2.1 * X 2 ^ b.2.2.1 * X 3 ^ b.2.2.2.1 * X 4 ^ b.2.2.2.2

theorem mono_row (b : Exp) : mono (row b) = monomial b 1 := by
  simp [mono, row, monomial_eq, Finsupp.prod_pow, Fin.prod_univ_succ, mul_assoc]

theorem row_mem (b : Label degree) : row b.val ∈ rows :=
  let h : 2 * ((b.val 0 : ℤ) + b.val 1 + b.val 2) + 3 * ((b.val 3 : ℤ) + b.val 4) = 12 :=
    congrArg Prod.fst b.property
  exhaustive ⟨b.val 0, by omega⟩ ⟨b.val 1, by omega⟩ ⟨b.val 2, by omega⟩
    ⟨b.val 3, by omega⟩ ⟨b.val 4, by omega⟩ h (congrArg Prod.snd b.property)

section Table
local notation "x" => (X (0 : Fin 5) : Poly ℚ)
local notation "y" => (X (1 : Fin 5) : Poly ℚ)
local notation "a" => (X (2 : Fin 5) : Poly ℚ)
local notation "u" => (X (3 : Fin 5) : Poly ℚ)
local notation "v" => (X (4 : Fin 5) : Poly ℚ)

theorem preimages : ∀ b ∈ rows, ∃ W, polar Y W = 24 * mono b := by
  simp only [rows, List.forall_mem_cons]
  refine ⟨⟨![0, 0, 3*u*v, 3*u*v, -6*v^2, 0], ?_⟩,
    ⟨![0, 0, 6*u*v, 6*u*v, 0, 0], ?_⟩,
    ⟨![0, 0, 12*u*v, 12*u*v, 12*u^2, 0], ?_⟩,
    ⟨![0, 0, 0, 0, -4*a^3, 4*a^3], ?_⟩,
    ⟨![0, 0, 0, 0, 4*a^3, 8*a^3], ?_⟩,
    ⟨![4*a^2, 8*a^4 - 4*a^2*x*y, 0, 0, 0, 0], ?_⟩,
    ⟨![0, 0, 6*a^2*y, 6*a^2*y, 0, 0], ?_⟩,
    ⟨![0, 0, 0, 0, -4*a*y^2, 4*a*y^2], ?_⟩,
    ⟨![0, 0, 0, 0, 4*a*y^2, 8*a*y^2], ?_⟩,
    ⟨![4*y^2, 8*a^2*y^2 - 4*x*y^3, 0, 0, 0, 0], ?_⟩,
    ⟨![0, 0, 6*y^3, 6*y^3, 0, 0], ?_⟩,
    ⟨![8*x^2, -8*a^2*x^2 - 8*x^3*y, -12*a^2*y, 12*a^2*y, 0, 0], ?_⟩,
    ⟨![-16*a^2 - 24*x*y, 16*a^4 - 8*a^2*x*y, -12*y^3, 12*y^3, 0, 0], ?_⟩,
    ⟨![0, 0, 6*a^2*x, 6*a^2*x, 0, 0], ?_⟩,
    ⟨![0, 12*a*v^2, 0, 0, 4*a^3, -4*a^3], ?_⟩,
    ⟨![0, 12*a*u^2, 0, 0, -4*a^3, -8*a^3], ?_⟩,
    ⟨![-4*a^2, 4*a^4 + 4*a^2*x*y, 0, 0, 0, 0], ?_⟩,
    ⟨![0, 12*u*v*y, -6*a^2*y, -6*a^2*y, 0, 0], ?_⟩,
    ⟨![-4*y^2, 4*a^2*y^2 + 4*x*y^3, 0, 0, 0, 0], ?_⟩,
    ⟨![-8*x^2, 8*a^2*x^2 + 8*x^3*y + 12*y^4, 12*a^2*y, -12*a^2*y, 0, 0], ?_⟩,
    ⟨![0, 0, 0, 0, -4*a*x^2, 4*a*x^2], ?_⟩,
    ⟨![0, 0, 0, 0, 4*a*x^2, 8*a*x^2], ?_⟩,
    ⟨![4*x^2, 8*a^2*x^2 - 4*x^3*y, 0, 0, 0, 0], ?_⟩,
    ⟨![0, 12*u*v*x, -6*a^2*x, -6*a^2*x, 0, 0], ?_⟩,
    ⟨![4*a^2, -4*a^4 + 8*a^2*x*y, 0, 0, 0, 0], ?_⟩,
    ⟨![4*y^2, -4*a^2*y^2 + 8*x*y^3, 0, 0, 0, 0], ?_⟩,
    ⟨![0, 0, -6*u*v - 3*y^3, 6*u*v - 3*y^3, 0, 0], ?_⟩,
    ⟨![-4*x^2, 4*a^2*x^2 + 4*x^3*y, 0, 0, 0, 0], ?_⟩,
    ⟨![8*a^2 + 12*x*y, -8*a^4 + 4*a^2*x*y, 0, 0, 0, 0], ?_⟩,
    ⟨![2*y^2, -2*a^2*y^2 - 2*x*y^3, -6*a^2*x, 6*a^2*x, 0, 0], ?_⟩,
    ⟨![4*x^2, -4*a^2*x^2 + 8*x^3*y, 0, 0, 0, 0], ?_⟩,
    ⟨![-2*y^2, 2*a^2*y^2 + 12*x^4 + 2*x*y^3, 6*a^2*x, -6*a^2*x, 0, 0], ?_⟩,
    ⟨![-4*a^2 - 6*x*y, 4*a^4 - 2*a^2*x*y, -6*u*v - 12*x^3 - 3*y^3, 6*u*v - 3*y^3, 0, 0], ?_⟩, List.forall_mem_nil _⟩
  all_goals simp [polar, Y, mono]
  all_goals ring

end Table
end
end Deck.Directions
