import Proposal.PfChartFiber

/-!
# The field of the thirty-nine non-pivot coordinates

The affine frame is invertible over characteristic zero. Thus adjoining
the three pivots c, N₂₀,₂ and N₂₁,₂ to the other coordinates recovers all
the original variables of the ambient rational function field.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation

open Matrix Power.Place DoubleOctic.Differential MvPolynomial
noncomputable section

variable (L : Type) [Field L] [CharZero L]
  [Algebra (MvPolynomial Parameters ℚ) L] [IsFractionRing (MvPolynomial Parameters ℚ) L]

def dataAt : Input L := fun a => (entry L a).val

def affine (E : Type) [Field E] : Matrix Parameters Parameters E :=
  (Int.castRingHom E).mapMatrix axes

private theorem castInt_apply (E : Type) [Field E] (i : ℤ) : Int.castRingHom E i = (i : E) := rfl

include L in
theorem affine_unit (E : Type) [Field E] [CharZero E] : IsUnit (affine E).det := by
  rw [affine, ← RingHom.map_det, isUnit_iff_ne_zero, castInt_apply]
  exact Int.cast_ne_zero.mpr (axes_det L)

omit [CharZero L] [IsFractionRing (MvPolynomial Parameters ℚ) L] in
theorem coordinates (i : Parameters) :
    dataAt L (index i) = center (index i) + (affine L *ᵥ variableAt L) i := by
  change (localAt Parameters L).subtype (entry L (index i)) = _
  simp only [entry, map_add, map_intCast, map_sum, map_mul]
  rfl

theorem independent : AlgebraicIndependent ℚ (dataAt L) := by
  apply DoubleOctic.Differential.independent
  intro v
  let u := (affine L)⁻¹ *ᵥ (v ∘ index)
  refine ⟨along u, fun a => ?_⟩
  obtain ⟨i, rfl⟩ := index.surjective a
  rw [coordinates]
  have h : (affine L *ᵥ u) i = v (index i) := by
    unfold u
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (affine_unit L L), one_mulVec]
    rfl
  refine Eq.trans ?_ h
  simp only [map_add, Derivation.map_intCast, zero_add, mulVec, dotProduct, map_sum,
    Derivation.leibniz, smul_eq_mul, along_X, affine, RingHom.mapMatrix_apply,
    Matrix.map_apply, castInt_apply, mul_zero, add_zero]

/-- Increasing enumeration of the slots other than 0, 27, 31. -/
def other (i : Fin 39) : Fin 42 :=
  ⟨if i.val < 26 then i.val+1 else if i.val < 29 then i.val+2 else i.val+3, by split_ifs <;> omega⟩

theorem other_inj : Function.Injective other := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [other] at he
  split_ifs at he <;> exact Fin.ext (by omega)

theorem other_independent : AlgebraicIndependent ℚ (dataAt L ∘ other) :=
  (independent L).comp other other_inj

variable (B : Type) [Field B] [CharZero B] [Algebra (MvPolynomial (Fin 39) ℚ) B]
  [IsFractionRing (MvPolynomial (Fin 39) ℚ) B]

def pivotEmbedding : B →ₐ[ℚ] L :=
  IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp (other_independent L))

theorem pivotEmbedding_apply (i : Fin 39) :
    pivotEmbedding L B (variableAt B i) = dataAt L (other i) := by
  trans MvPolynomial.aeval (dataAt L ∘ other) (X i : MvPolynomial (Fin 39) ℚ)
  · exact IsFractionRing.lift_algebraMap
      (algebraicIndependent_iff_injective_aeval.mp (other_independent L)) (X i)
  · exact aeval_X _ _

variable [Algebra B L]

def unpivot (i : Fin 42) : Fin 39 :=
  ⟨if i.val < 27 then i.val-1 else if i.val < 31 then i.val-2 else i.val-3, by split_ifs <;> omega⟩

theorem other_unpivot (i : Fin 42) (hi : i ≠ 0) (hj : i ≠ 27) (hk : i ≠ 31) :
    other (unpivot i) = i := by
  apply Fin.ext
  simp only [other, unpivot]
  split_ifs <;> omega

def pivots : IntermediateField B L :=
  IntermediateField.adjoin B {dataAt L 0, dataAt L 27, dataAt L 31}

variable (hmap : ∀ i : Fin 39, algebraMap B L (variableAt B i) = dataAt L (other i))

include hmap in
omit [CharZero L] [IsFractionRing (MvPolynomial Parameters ℚ) L] [CharZero B] [IsFractionRing (MvPolynomial (Fin 39) ℚ) B] in
theorem data_mem (i : Fin 42) : dataAt L i ∈ pivots L B := by
  by_cases h : i = 0 ∨ i = 27 ∨ i = 31
  · apply IntermediateField.subset_adjoin
    rcases h with rfl | rfl | rfl <;> simp
  push Not at h
  have he := hmap (unpivot i)
  rw [other_unpivot i h.1 h.2.1 h.2.2] at he
  rw [← he]
  exact IntermediateField.algebraMap_mem _ _

include hmap in
omit [IsFractionRing (MvPolynomial (Fin 39) ℚ) B] in
theorem variable_mem (i : Parameters) : variableAt L i ∈ pivots L B := by
  let e := (algebraMap B L).mapMatrix (m := Parameters)
  have he : e (affine B) = affine L := by
    ext a b
    change algebraMap B L ((axes a b : ℤ) : B) = ((axes a b : ℤ) : L)
    rw [map_intCast]
  have hi : e (affine B)⁻¹ * affine L = 1 := by
    rw [← he, ← map_mul, Matrix.nonsing_inv_mul _ (affine_unit L B), map_one]
  have hm (j : Parameters) : (affine L *ᵥ variableAt L) j ∈ pivots L B := by
    have h := data_mem L B hmap (index j)
    rw [coordinates] at h
    simpa only [add_sub_cancel_left] using
      (pivots L B).sub_mem h ((pivots L B).intCast_mem (center (index j)))
  have hx : e (affine B)⁻¹ *ᵥ (affine L *ᵥ variableAt L) = variableAt L := by
    rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
  rw [← hx]
  unfold Matrix.mulVec dotProduct
  apply IntermediateField.sum_mem
  intro j _
  exact (pivots L B).mul_mem ((pivots L B).algebraMap_mem ((affine B)⁻¹ i j)) (hm j)

include hmap in
omit [IsFractionRing (MvPolynomial (Fin 39) ℚ) B] in
theorem generate : pivots L B = ⊤ := by
  have hpoly (p : MvPolynomial Parameters ℚ) :
      algebraMap (MvPolynomial Parameters ℚ) L p ∈ pivots L B := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h : algebraMap (MvPolynomial Parameters ℚ) L (C c) = algebraMap B L (c : B) := by
        rw [map_ratCast]
        exact
          (IsScalarTower.algebraMap_apply ℚ (MvPolynomial Parameters ℚ) L c).symm
      rw [h]
      exact (pivots L B).algebraMap_mem _
    | add p q hp hq =>
      rw [map_add]
      exact (pivots L B).add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact (pivots L B).mul_mem hp (variable_mem L B hmap i)
  apply top_unique
  intro x _
  obtain ⟨p, d, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial Parameters ℚ) x
  exact (pivots L B).div_mem (hpoly p) (hpoly d)

end
end PfaffianCurrent.Separation.Presentation
