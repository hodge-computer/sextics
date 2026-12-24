import HodgeComputer.Constructions.Cartier.PowerCoordinates
import Proposal.PowerContactCalculus
import HodgeComputer.Constructions.DoubleOctic.Seed

/-!
# A two-dimensional generic fibre

Start with the affine family of contact data whose tangent columns are given
by the table. The output coefficients, together with the two auxiliary
parameters, are local coordinates. The first block gives a copy of the
generic family. The remaining derivations are relative to this copy.
-/

namespace Power.Place
open DoubleOctic.Differential Power.Hasse Matrix
noncomputable section
variable {σ L : Type*} [Field L] [CharZero L] [DecidableEq σ] [Fintype σ]
  [Algebra (MvPolynomial σ ℚ) L] [IsFractionRing (MvPolynomial σ ℚ) L]
  {y : σ → localAt σ L}

def Chart.deriv (hy : Chart y) (i : σ) : Derivation ℤ (localAt σ L) (localAt σ L) :=
  onRing (dual y i) fun x hx => by simpa using hy.small i 1 x hx

@[simp] theorem Chart.val_deriv (hy : Chart y) (i : σ) (x : localAt σ L) :
    (hy.deriv i x).val = dual y i x.val := rfl

theorem Chart.res_deriv_raw (hy : Chart y) (i j : σ) :
    π σ L (hy.deriv i (raw L j)) = if j = i then 1 else 0 := by
  have he : hy.deriv i (raw L j) = (tangent y)⁻¹ i j := Subtype.ext (dual_var i j)
  rw [he]
  change (π σ L).mapMatrix (tangent y)⁻¹ i j = _
  rw [hy.map_inverse, Matrix.one_apply]
  split_ifs with h₁ h₂ h₃ <;> first | rfl | exact (h₂ h₁.symm).elim | exact (h₁ h₃.symm).elim

theorem Chart.independent (hy : Chart y) : AlgebraicIndependent ℚ (fun j => (y j).val) := by
  apply DoubleOctic.Differential.independent
  intro v
  refine ⟨∑ i, v i • dual y i, fun j => ?_⟩
  have he (s : Finset σ) :
      (∑ i ∈ s, v i • dual y i) (y j).val = ∑ i ∈ s, v i * dual y i (y j).val := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, _root_.add_apply, ih]
      rfl
  rw [he]
  simp [hy.dual_apply]

end
end Power.Place

namespace Power.Contact
open MvPolynomial Power.Labels Power.Place DoubleOctic.Differential
noncomputable section

/-- Integral lifts of the two kernel directions and a right inverse modulo seven. -/
structure Directions where
  column : Axis → Params ℤ
  table (i : Axis) (j : Base) :
    delta (fun a => (center a : ZMod 7)) (fun a => (column i a : ZMod 7)) j =
      if Sum.inl j = i then 1 else 0
  first : column (.inr 0) = tvec
  second : column (.inr 1) = kvec

namespace Directions

variable (w : Directions)

def move {R : Type*} [CommRing R] (x : Axis → R) : Params R :=
  fun a => center a + ∑ i, (w.column i a : R) * x i

variable (L : Type) [Field L] [CharZero L]
  [Algebra (MvPolynomial Axis ℚ) L] [IsFractionRing (MvPolynomial Axis ℚ) L]

def sectionAt : Params (localAt Axis L) := w.move (raw L)

def coord : Axis → localAt Axis L
  | .inl j => params (w.sectionAt L) j
  | .inr k => raw L (.inr k)

omit [CharZero L] in
@[simp] theorem at_zero (a : Fin 47) :
    π Axis L (w.sectionAt L a) = (center a : ZMod 7) := by
  simp [sectionAt, move]

theorem pd_section (i : Axis) (a : Fin 47) :
    pd L i (w.sectionAt L a) = (w.column i a : localAt Axis L) := by
  have dz (n : ℤ) : pd L i n = 0 := by simp
  simp only [sectionAt, move, map_add, map_sum, Derivation.leibniz, smul_eq_mul, dz,
    mul_zero, zero_add, add_zero, pd_raw, mul_ite, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem chart : Chart (w.coord L) := by
  intro i j
  cases j with
  | inl j =>
    rw [coord, deriv_params, map_delta]
    have h0 : π Axis L ∘ w.sectionAt L = fun a => (center a : ZMod 7) := funext (w.at_zero L)
    have hi : π Axis L ∘ pd L i ∘ w.sectionAt L = fun a => (w.column i a : ZMod 7) := by
      funext a
      simp [pd_section]
    rw [h0, hi, w.table]
  | inr j =>
    rw [coord, pd_raw]
    split <;> simp

theorem deriv_section (i : Axis) (a : Fin 47) :
    π Axis L ((w.chart L).deriv i (w.sectionAt L a)) = (w.column i a : ZMod 7) := by
  simp only [sectionAt, move, map_add, map_sum, Derivation.leibniz, smul_eq_mul, map_mul,
    (w.chart L).res_deriv_raw, raw_zero]
  simp

def base (j : Base) : L := (w.coord L (.inl j)).val / 6

theorem independent_base : AlgebraicIndependent ℚ (w.base L) := by
  apply DoubleOctic.Differential.independent
  intro v
  let u : Axis → L := Sum.elim (fun j => 6 * v j) (fun _ => 0)
  let D := fun i => dual (w.coord L) i
  let δ := ∑ i, u i • D i
  refine ⟨δ, fun j => ?_⟩
  have h (s : Finset Axis) (z : L) :
      (∑ i ∈ s, u i • D i) z = ∑ i ∈ s, u i * D i z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, _root_.add_apply, ih]
      rfl
  rw [base, δ.leibniz_div_const _ _ (show δ 6 = 0 from δ.map_natCast 6), smul_eq_mul]
  dsimp only [δ]
  rw [h]
  dsimp only [D]
  simp only [(w.chart L).dual_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, u, Sum.elim_inl]
  field_simp

def axisD (i : Fin 2) : Derivation ℤ L L := dual (w.coord L) (.inr i)

theorem fixed_base (i : Fin 2) (j : Base) : w.axisD L i (w.base L j) = 0 := by
  rw [base, Derivation.leibniz_div_const _ _ _ (show w.axisD L i 6 = 0 from (w.axisD L i).map_natCast 6)]
  simp [axisD, (w.chart L).dual_apply]

variable {K : Type} [Field K] [CharZero K]
  [Algebra (MvPolynomial Base ℚ) K] [IsFractionRing (MvPolynomial Base ℚ) K] [Algebra K L]

theorem surface : Algebra.trdeg K L ≤ 2 := by
  have h := trdeg_add_eq ℚ K (A := L)
  rw [DoubleOctic.Seed.dimension Base, DoubleOctic.Seed.dimension Axis,
    show Fintype.card Axis = Fintype.card Base + 2 from
      (Fintype.card_sum (α := Base) (β := Fin 2)).trans (by rw [Fintype.card_fin])] at h
  by_contra! hn
  have hc : (3 : Cardinal) ≤ Algebra.trdeg K L := by
    convert (Cardinal.natCast_add_one_le_iff (n := 2)).mpr hn using 1
    norm_num
  have he : (Fintype.card Base : Cardinal) + 3 ≤ ↑(Fintype.card Base + 2) :=
    (add_le_add le_rfl hc).trans_eq h
  have hn' : ¬ (Fintype.card Base : Cardinal) + 3 ≤ ↑(Fintype.card Base + 2) := by
    exact_mod_cast (by omega : ¬ Fintype.card Base + 3 ≤ Fintype.card Base + 2)
  exact hn' he

end Directions
end
end Power.Contact
