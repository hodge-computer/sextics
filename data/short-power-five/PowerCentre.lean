import Proposal.PowerPresentation
import Proposal.PowerSample

/-!
# The marked point and its two tangent vectors

All computations in this file take place in characteristic seven. Dual
numbers evaluate the actual derivative of each entry, including the divided
difference in the last slot.
-/

namespace Power.Contact
open MvPolynomial DoubleOctic.Directions Power.Sample TrivSqZeroExt
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def value : Params (ZMod 7) := fun i => center i

theorem presentation_value : presentation value = Y := by
  funext i
  fin_cases i <;>
    simp [presentation, entries, Y, line, ell, psi, quad, evenPart, low, mid, cubic,
      other, value, center, U, lastEntry, fifth, map_ofNat] <;>
    grind only

theorem polynomial_value : polynomial value =
    ∑ i : Fin 6, C (![2, 5, 2, 6, 5, 1] i : ZMod 7) * X i ^ 6 := by
  simp [polynomial, first, second, line, ell, psi, quad, evenPart, low, mid, cubic,
    other, value, center, map_ofNat, Fin.sum_univ_succ]
  grind only

abbrev D := TrivSqZeroExt (P (ZMod 7)) (P (ZMod 7))

def directionValue (c : Params ℤ) (i : Fin 47) : D := (center i, c i)

def jet (c : Params ℤ) (i : Fin 8) : P (ZMod 7) :=
  (entries (directionValue c) (inl (X 0)) (inl (X 1)) (inl (X 2))
    (inl (X 3)) (inl (X 4)) (inl (X 5)) i).snd

private theorem f30 : (30 : D).fst = 30 := fst_natCast 30
private theorem s30 : (30 : D).snd = 0 := snd_natCast 30
private theorem direction_fst (c : Params ℤ) (i : Fin 47) :
    (directionValue c i).fst = (center i : P (ZMod 7)) := rfl

private theorem direction_snd (c : Params ℤ) (i : Fin 47) :
    (directionValue c i).snd = (c i : P (ZMod 7)) := rfl

theorem jet_t : jet tvec = V := by
  funext i
  fin_cases i <;> simp [jet, entries, V, line, ell, psi, quad, evenPart, low, mid, cubic,
    other, center, U2, lastEntry, fifth, direction_fst, direction_snd, tvec, f30, s30,
    nsmul_eq_mul] <;> grind only

theorem jet_k : jet kvec = W := by
  funext i
  fin_cases i <;> simp [jet, entries, W, line, ell, psi, quad, evenPart, low, mid, cubic,
    other, center, U, U2, lastEntry, fifth, direction_fst, direction_snd, kvec, f30, s30] <;> grind only

end
end Power.Contact
