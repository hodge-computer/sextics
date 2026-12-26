import HodgeComputer.Constructions.PolynomialCurves.CurveFamily
import HodgeComputer.Constructions.PolynomialCurves.Specialization
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Algebra

/-!
# Weighted integration on variable levels

Keep one initial coordinate as an extra level. Tangency forces the
corresponding component of the integrated field to vanish. Extracting the
constant Laurent coefficient in this parameter gives the required field.
Prepared with OpenAI Codex assistance for `benediamond`.
-/

noncomputable section
namespace VariableLevels
open Polynomial AmbientCurve ResidueCalculus TwistedDeRham.Specialization
open scoped nonZeroDivisors

variable {k : Type*} [Field k] {n : ℕ} {ι : Type*}

private abbrev Poly (k : Type*) [Field k] (n : ℕ) := MvPolynomial (Fin n) k

attribute [local instance] Polynomial.algebra in
/-- Regard the first coordinate of the enlarged rational field as a
rational parameter over the field of the remaining coordinates. -/
private theorem with_parameter (k : Type*) [Field k] (n : ℕ) {P : Prop}
    (useParam : ∀ [Algebra (Polynomial (FieldOf k n)) (FieldOf k (n+1))]
      [IsFractionRing (Polynomial (FieldOf k n)) (FieldOf k (n+1))],
      (∀ p : Poly k n, algebraMap _ (FieldOf k (n+1)) (MvPolynomial.rename Fin.succ p) =
        algebraMap (Polynomial (FieldOf k n)) (FieldOf k (n+1))
          (C (algebraMap _ (FieldOf k n) p))) →
      algebraMap (Poly k (n+1)) (FieldOf k (n+1)) (MvPolynomial.X 0) =
        s (FieldOf k n) (FieldOf k (n+1)) → P) : P := by
  let R := Poly k n
  let B := FieldOf k n
  let L := FieldOf k (n+1)
  let e := MvPolynomial.finSuccEquiv k n
  let φ := (algebraMap (Poly k (n+1)) L).comp e.symm.toRingEquiv.toRingHom
  let : Algebra R[X] L := φ.toAlgebra
  let : IsFractionRing R[X] L := IsFractionRing.of_ringEquiv_left e.symm.toRingEquiv
    (fun _ => rfl)
  let M := (R⁰).map (C : R →+* R[X])
  let : IsLocalization M B[X] := Polynomial.isLocalization R⁰ B
  have hM : M ≤ (R[X])⁰ := by
    rintro _ ⟨r,hr,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (map_ne_zero_iff C C_injective |>.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hr))
  let ψ := Localization.mapToFractionRing L M B[X] hM
  let : Algebra B[X] L := ψ.toRingHom.toAlgebra
  let : IsScalarTower R[X] B[X] L := IsScalarTower.of_algebraMap_eq fun p => (ψ.commutes p).symm
  let : IsFractionRing B[X] L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M B[X] L
  have h (p : Poly k (n+1)) : algebraMap _ L p =
      algebraMap B[X] L (algebraMap R[X] B[X] (e p)) := by
    rw [← IsScalarTower.algebraMap_apply]
    change _ = algebraMap _ L (e.symm (e p))
    rw [e.symm_apply_apply]
  apply useParam
  · intro p
    have he : e.toAlgHom.comp (MvPolynomial.rename Fin.succ) = CAlgHom (R := k) (A := R) := by
      ext i
      simp [e, MvPolynomial.finSuccEquiv_X_succ]
    rw [h, show e (MvPolynomial.rename Fin.succ p) = C p from DFunLike.congr_fun he p,
      Polynomial.algebraMap_def, coe_mapRingHom, map_C]
  · rw [h, show e (MvPolynomial.X 0) = X from MvPolynomial.finSuccEquiv_X_zero,
      Polynomial.algebraMap_def, coe_mapRingHom, map_X]
    rfl

private theorem spatial_eval (i : Fin n) (p : Poly k n) :
    spatial k (FieldOf k n) i (algebraMap _ (FieldOf k n) p) =
      algebraMap _ (FieldOf k n) (MvPolynomial.pderiv i p) :=
  extendRingDerivation_apply (integerPartial i) p

private theorem spatial_parameter [Algebra (Polynomial (FieldOf k n)) (FieldOf k (n+1))]
    [IsFractionRing (Polynomial (FieldOf k n)) (FieldOf k (n+1))]
    (hc : ∀ p : Poly k n, algebraMap _ (FieldOf k (n+1)) (MvPolynomial.rename Fin.succ p) =
      algebraMap (Polynomial (FieldOf k n)) (FieldOf k (n+1))
        (C (algebraMap _ (FieldOf k n) p)))
    (hx : algebraMap (Poly k (n+1)) (FieldOf k (n+1)) (MvPolynomial.X 0) =
      s (FieldOf k n) (FieldOf k (n+1))) (i : Fin n) (z : FieldOf k (n+1)) :
    spatial k (FieldOf k (n+1)) i.succ z =
      space _ (FieldOf k (n+1)) (spatial k (FieldOf k n) i) z := by
  let D := spatial k (FieldOf k n) i
  let E := space _ (FieldOf k (n+1)) D
  have h (p : Poly k n) : spatial k (FieldOf k (n+1)) i.succ
      (algebraMap _ (FieldOf k (n+1)) (MvPolynomial.rename Fin.succ p)) =
      E (algebraMap _ (FieldOf k (n+1)) (MvPolynomial.rename Fin.succ p)) := by
    rw [spatial_eval, MvPolynomial.pderiv_rename (Fin.succ_injective _), hc, hc]
    symm
    refine (extendRingDerivation_apply (L := FieldOf k (n+1)) (P := Polynomial (FieldOf k n))
      (coefficientPolynomialDerivation D) (C (algebraMap _ (FieldOf k n) p))).trans ?_
    exact congrArg (algebraMap (Polynomial (FieldOf k n)) (FieldOf k (n+1)))
      ((coefficientPolynomialDerivation_C D _).trans (congrArg C (spatial_eval i p)))
  refine derivations_agree_quotient_fraction (RingHom.id (Poly k (n+1))) (fun a => ⟨a,rfl⟩)
    (RingHom.id (FieldOf k (n+1))) (spatial k (FieldOf k (n+1)) i.succ) E ?_ ?_ z
  · intro a
    simpa only [RingHom.id_apply, MvPolynomial.rename_C] using h (MvPolynomial.C a)
  · intro j
    induction j using Fin.cases with
    | zero =>
      simp only [RingHom.id_apply]
      rw [spatial_eval, hx, show E _ = 0 from space_s _ _ D]
      simp [MvPolynomial.pderiv_X]
    | succ j => simpa only [RingHom.id_apply, MvPolynomial.rename_X] using h (MvPolynomial.X j)

/-- Weighted integration on variable levels. Every polynomial is the
divergence of a rational vector field tangent to all the given levels. -/
theorem weighted_integration [CharZero k] [Fintype ι] (w : Fin n → ℕ)
    (W : ι → MvPolynomial (Fin n) k)
    (h : ∑ l, (W l).weightedTotalDegree w < ∑ i, w i) (A : MvPolynomial (Fin n) k) :
    ∃ V : Fin n → FieldOf k n, (∀ l, ∑ i, V i * spatial k (FieldOf k n) i
      (algebraMap _ (FieldOf k n) (W l)) = 0) ∧
      fieldDivergence (spatial k (FieldOf k n)) V = algebraMap _ (FieldOf k n) A := by
  apply curveFamily w W h
  intro E _ _ _ _ _ _ c hi hl
  let : Algebra.EssFiniteType k (FieldOf k n) := fractionRing_essFiniteType k (Poly k n)
  let f (l : Option ι) : Poly k (n+1) :=
    l.elim (MvPolynomial.X 0) (fun j => MvPolynomial.rename Fin.succ (W j))
  obtain ⟨T, ht, hd⟩ := of_injective (E := E) (FieldOf k n) (trdeg_spatial k n) (FieldOf k (n+1))
    (trdeg_spatial k _) c hi f hl (MvPolynomial.rename Fin.succ A)
  have hz : T 0 = 0 := by
    have ht0 := ht none
    simpa [f, spatial_eval, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite] using ht0
  apply with_parameter k n
  intro _ _ hc hx
  refine AmbientCurve.specialize (spatial k (FieldOf k n))
    (fun j i => spatial k (FieldOf k n) i (algebraMap _ (FieldOf k n) (W j)))
    (algebraMap _ (FieldOf k n) A)
    (fun i => T i.succ) (fun j => ?_) ?_
  · have hj := ht (some j)
    rw [Fin.sum_univ_succ, hz, zero_mul, zero_add] at hj
    simp only [f, Option.elim_some, spatial_eval, MvPolynomial.pderiv_rename
      (Fin.succ_injective n)] at hj
    simpa only [spatial_eval, hc] using hj
  · rw [fieldDivergence, Fin.sum_univ_succ, hz, map_zero, zero_add, hc] at hd
    simp_rw [spatial_parameter hc hx] at hd
    exact hd

/-- Single-level form, suitable for `AmbientCurve.pole`. -/
theorem weighted_tangent [CharZero k] (w : Fin n → ℕ) (f : MvPolynomial (Fin n) k)
    (h : f.weightedTotalDegree w < ∑ i, w i) (A : MvPolynomial (Fin n) k) :
    ∃ T : Fin n → FieldOf k n, (∑ i, T i * spatial k (FieldOf k n) i
      (algebraMap _ (FieldOf k n) f)) = 0 ∧
      fieldDivergence (spatial k (FieldOf k n)) T = algebraMap _ (FieldOf k n) A := by
  obtain ⟨T,ht,hd⟩ := weighted_integration w (fun _ : Unit => f) (by simpa using h) A
  exact ⟨T,ht (),hd⟩

end VariableLevels
