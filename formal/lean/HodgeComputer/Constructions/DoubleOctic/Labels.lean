import HodgeComputer.Constructions.DoubleOctic.Grading
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Monomial bases and dimensions

A label is an actual exponent vector of the prescribed bidegree.
For finite counting the first three entries suffice. The fourth is
determined by the total degree. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Labels

open MvPolynomial Module DoubleOctic.Euler DoubleOctic.Grading
noncomputable section

abbrev Label (g : Grade) := {a : Exp // wt a = g}

abbrev Box (g : Grade) := Fin (g.1.toNat+1) × Fin (g.1.toNat+1) × Fin (g.1.toNat+1)

def last (g : Grade) (x : Box g) := g.1.toNat - (x.1.val + x.2.1.val + x.2.2.val)

def fill (g : Grade) (x : Box g) : Exp :=
  Finsupp.equivFunOnFinite.symm ![x.1.val, x.2.1.val, x.2.2.val, last g x]

def test (g : Grade) (x : Box g) : Grade :=
  ((x.1.val : ℤ) + x.2.1.val + x.2.2.val + last g x,
    (x.2.2.val : ZMod 2) + last g x)

@[simp] theorem wt_fill (g : Grade) (x : Box g) : wt (fill g x) = test g x := rfl

theorem bound {g : Grade} (a : Label g) (i : Fin 4) : a.val i < g.1.toNat + 1 := by
  have h := congrArg Prod.fst a.property
  change (a.val 0 : ℤ) + a.val 1 + a.val 2 + a.val 3 = g.1 at h
  fin_cases i <;> dsimp <;> omega

def trim {g : Grade} (a : Label g) : Box g :=
  (⟨_, bound a 0⟩, ⟨_, bound a 1⟩, ⟨_, bound a 2⟩)

theorem fill_trim {g : Grade} (a : Label g) : fill g (trim a) = a.val := by
  have h := congrArg Prod.fst a.property
  change (a.val 0 : ℤ) + a.val 1 + a.val 2 + a.val 3 = g.1 at h
  have h₃ : last g (trim a) = a.val 3 := by unfold last trim; dsimp; omega
  ext i
  unfold fill
  rw [h₃]
  fin_cases i <;> rfl

def equiv (g : Grade) : Label g ≃ {x : Box g // test g x = g} where
  toFun a := ⟨trim a, by rw [← wt_fill, fill_trim, a.property]⟩
  invFun x := ⟨fill g x, by rw [wt_fill, x.property]⟩
  left_inv a := Subtype.ext (fill_trim a)
  right_inv _ := rfl

instance (g : Grade) : Fintype (Label g) := Fintype.ofEquiv _ (equiv g).symm

theorem card (g : Grade) :
    Fintype.card (Label g) = (Finset.univ.filter (fun x : Box g => test g x = g)).card := by
  rw [Fintype.card_congr (equiv g), Fintype.card_subtype]

theorem count_octic : Fintype.card (Label (8, 0)) = 85 := by rw [card]; decide +kernel
theorem count_odd : Fintype.card (Label (8, 1)) = 80 := by rw [card]; decide +kernel
theorem count_quartic_odd : Fintype.card (Label (4, 1)) = 16 := by rw [card]; decide +kernel
theorem count_quartic_even : Fintype.card (Label (4, 0)) = 19 := by rw [card]; decide +kernel
theorem count_quadric_odd : Fintype.card (Label (2, 1)) = 4 := by rw [card]; decide +kernel
theorem count_quadric_even : Fintype.card (Label (2, 0)) = 6 := by rw [card]; decide +kernel
theorem count_sextic_even : Fintype.card (Label (6, 0)) = 44 := by rw [card]; decide +kernel

variable {g : Grade} {K : Type*} [Field K]

/-- Assemble all coefficients in one homogeneous sign space. -/
def assemble (g : Grade) : (Label g → K) →ₗ[K] Poly K where
  toFun v := ∑ a : Label g, monomial a.val (v a)
  map_add' v w := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_monomial]

theorem pure_assemble (v : Label g → K) : Pure g (assemble g v) := by
  apply pure_sum
  intro a _
  have h := pure_monomial a.val (v a)
  rwa [a.property] at h

theorem coeff_assemble (v : Label g → K) (a : Label g) :
    (assemble g v).coeff a.val = v a := by
  classical
  change (∑ b : Label g, monomial b.val (v b)).coeff a.val = _
  rw [coeff_sum]
  simp only [coeff_monomial, Subtype.val_inj]
  simp

theorem assemble_coeff {p : Poly K} (hp : Pure g p) :
    assemble g (fun a => p.coeff a.val) = p := by
  ext a
  by_cases h : wt a = g
  · exact coeff_assemble _ ⟨a, h⟩
  · rw [pure_assemble _ _ h, hp _ h]

/-- Coordinates in the monomial basis. -/
def coordinates (K : Type*) [Field K] (g : Grade) : piece K g ≃ₗ[K] (Label g → K) where
  toFun p a := p.val.coeff a.val
  map_add' _ _ := rfl
  map_smul' c p := by ext a; exact coeff_smul _ _ _
  invFun v := ⟨assemble g v, pure_assemble v⟩
  left_inv p := Subtype.ext (assemble_coeff p.property)
  right_inv v := funext (coeff_assemble v)

instance (K : Type*) [Field K] (g : Grade) : Module.Finite K (piece K g) :=
  Module.Finite.equiv (coordinates K g).symm

theorem dimension (K : Type*) [Field K] (g : Grade) :
    finrank K (piece K g) = Fintype.card (Label g) := by
  rw [(coordinates K g).finrank_eq, finrank_pi]

end
end DoubleOctic.Labels
