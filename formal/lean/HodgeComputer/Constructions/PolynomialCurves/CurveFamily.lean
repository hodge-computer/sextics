import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeComputer.Constructions.PolynomialCurves.AmbientCurve
import HodgeComputer.Constructions.PolynomialCurves.WeightedCurves

/-!
# A polynomial path to a coordinate hyperplane

Choose a root of one moving coordinate over the algebraic closure.
Rescale the path there, then adjoin only its finitely many coefficients.
Prepared with OpenAI Codex assistance.
-/

namespace VariableLevels

open Polynomial AmbientCurve

universe u

variable {n : ℕ} {ι : Type*} {k : Type u} [Field k]

private theorem curve_level_of_map {E K : Type*} [Field E] [Field K]
    [Algebra k E] [Algebra k K] (φ : E →ₐ[k] K) (w : Fin n → ℕ)
    (x : Fin n → E) (b : Slots w → E) (p : MvPolynomial (Fin n) k)
    (hp : MvPolynomial.aeval (curve w (φ ∘ x) (φ ∘ b)) p =
      C (MvPolynomial.aeval (φ ∘ x) p)) :
    MvPolynomial.aeval (curve w x b) p = C (MvPolynomial.aeval x p) := by
  have hmap (i) : mapAlgHom φ (curve w x b i) = curve w (φ ∘ x) (φ ∘ b) i := by
    simp [curve, Polynomial.map_sum]
  apply (show Function.Injective (mapAlgHom φ) from map_injective φ.toRingHom φ.injective)
  rw [MvPolynomial.comp_aeval_apply]
  simp only [hmap, hp]
  change _ = Polynomial.map φ.toRingHom (C (MvPolynomial.aeval x p))
  rw [map_C]
  exact congrArg C (MvPolynomial.comp_aeval_apply x φ p).symm

private theorem endpoint [Fintype ι] {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    (w : Fin n → ℕ) (x : Fin n → K) (W : ι → MvPolynomial (Fin n) k)
    (h : ∑ l, (W l).weightedTotalDegree w < ∑ i, w i) :
    ∃ (b : Slots w → K) (i : Fin n), (curve w x b i).eval 1 = 0 ∧
      ∀ l, MvPolynomial.aeval (curve w x b) (W l) = C (MvPolynomial.aeval x (W l)) := by
  obtain ⟨b,hb,he⟩ := exists_level_curve w x W h
  obtain ⟨⟨i,j⟩, hij⟩ := Function.ne_iff.mp hb
  have hi : (curve w x b i).degree ≠ 0 := by
    intro hd
    apply hij
    have h0 := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr hd.le)
    rw [← curve_coeff w x b i j, h0]
    simp
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root _ hi
  let a : Slots w → K := fun s => b s * r^(s.2.val+1)
  refine ⟨a,i,?_,fun l => ?_⟩
  · change (curve w x b i).eval r = 0 at hr
    simpa [curve, eval_finsetSum, a] using hr
  · let f := (compRingHom (C r * X)).comp (MvPolynomial.aeval (R := k) (curve w x b)).toRingHom
    have hf : f = (MvPolynomial.aeval (R := k) (curve w x a)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro u
        simp [f, Polynomial.algebraMap_apply]
      · intro u
        simp [f, curve, a, mul_pow, mul_assoc]
    have hl := (RingHom.congr_fun hf (W l)).symm
    change MvPolynomial.aeval (curve w x a) (W l) =
      (MvPolynomial.aeval (curve w x b) (W l)).comp (C r * X) at hl
    rw [he, C_comp] at hl
    exact hl

/-- Choose a level-preserving polynomial path from the generic point to a
coordinate hyperplane over a finite extension of its function field. -/
theorem curveFamily [Fintype ι] [CharZero k]
    (w : Fin n → ℕ) (W : ι → MvPolynomial (Fin n) k)
    (h : ∑ l, (W l).weightedTotalDegree w < ∑ i, w i)
    {P : Prop}
    (applyFamily : ∀ (E : Type u) [Field E] [CharZero E] [Algebra k E]
      [Algebra (FieldOf k n) E] [IsScalarTower k (FieldOf k n) E]
      [Module.Finite (FieldOf k n) E] (c : Fin n → Polynomial E),
      (∀ p : MvPolynomial (Fin n) k, evalRingHom 0 (MvPolynomial.aeval c p) =
        ev (FieldOf k n) E p) →
      (∃ i, (c i).eval 1 = 0) →
      (∀ l, MvPolynomial.aeval c (W l) = C (ev (FieldOf k n) E (W l))) → P) : P := by
  let F := FieldOf k n
  let K := AlgebraicClosure F
  let x : Fin n → F := algebraMap (MvPolynomial (Fin n) k) F ∘ MvPolynomial.X
  obtain ⟨b,i,hi,he⟩ := endpoint w (algebraMap F K ∘ x) W h
  let E := IntermediateField.adjoin F (Set.range b)
  have : Finite (Set.range b) := Set.finite_range b
  have : Module.Finite F E := IntermediateField.finiteDimensional_adjoin
    (fun z _ => Algebra.IsIntegral.isIntegral z)
  let a : Slots w → E := fun j => ⟨b j, IntermediateField.subset_adjoin F _ (Set.mem_range_self j)⟩
  let ψ := IsScalarTower.toAlgHom k F E
  let φ := E.val.restrictScalars k
  have hφ : φ ∘ (ψ ∘ x) = algebraMap F K ∘ x := by
    funext j
    exact (IsScalarTower.algebraMap_apply F E K (x j)).symm
  have hx : (MvPolynomial.aeval (R := k) (ψ ∘ x)).toRingHom = ev F E := by
    apply MvPolynomial.ringHom_ext
    · intro u
      change MvPolynomial.aeval (ψ ∘ x) (MvPolynomial.C u) = _
      rw [MvPolynomial.aeval_C]
      exact (IsScalarTower.algebraMap_apply k F E u).trans
        (congrArg (algebraMap F E) (IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) F u))
    · intro j
      change MvPolynomial.aeval (ψ ∘ x) (MvPolynomial.X j : MvPolynomial (Fin n) k) = _
      rw [MvPolynomial.aeval_X]
      rfl
  let c := curve w (ψ ∘ x) a
  refine applyFamily E c ?_ ⟨i, ?_⟩ (fun l => ?_)
  · have hz : (evalRingHom 0).comp (MvPolynomial.aeval (R := k) c).toRingHom =
        (MvPolynomial.aeval (R := k) (ψ ∘ x)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro u
        simp [Polynomial.algebraMap_apply]
      · intro j
        simp [c, curve, eval_finsetSum]
    exact fun p => RingHom.congr_fun (hz.trans hx) p
  · apply φ.injective
    have hmap : (curve w (ψ ∘ x) a i).map φ.toRingHom = curve w (algebraMap F K ∘ x) b i := by
      rw [← hφ]
      change _ = curve w (φ ∘ (ψ ∘ x)) (φ ∘ a) i
      simp [curve, Polynomial.map_sum]
    rw [map_zero]
    change φ.toRingHom ((curve w (ψ ∘ x) a i).eval 1) = 0
    rw [← eval_map_apply, map_one, hmap, hi]
  · rw [← hx]
    exact curve_level_of_map φ w (ψ ∘ x) a (W l) (by rw [hφ]; exact he l)

end VariableLevels
