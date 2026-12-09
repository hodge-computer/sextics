import Proposal.GeometricMovingConormalQuotient
import Proposal.GeometricContractionAlong
import Proposal.GeometricSurfaceAdjunction
import Proposal.GeometricCartierNormalLift
import Mathlib.RingTheory.Smooth.Basic

/-!
# Ordinary adjunction for a smooth principal curve in a framed surface

The map is the existing `quotientDifferential` applied to the actual
derivation `x ↦ df ∧ dx`. A normalized derivation along the quotient is
constructed from principal regularity and formal smoothness. Contraction
provides its left inverse; a two-element Kähler basis gives an explicit
preimage of the canonical volume and proves surjectivity.

The statements use ordinary Lean proof terms. Development elaboration and
independent kernel replay are recorded separately from full certificate verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2PrincipalSmoothAdjunction

open Module
open scoped TensorProduct
open CycleQ2LiteralMovingResidueAdjunction
open CycleQ2LiteralAbelJacobiContraction
open CycleQ2GeometricSurfaceAdjunction
open CycleQ2GeometricCartierNormalLift

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The quotient is the actual principal closed subscheme. -/
abbrev CurveRing (f : R) := R ⧸ eqIdeal f

omit [Algebra ℂ R] in
private theorem equation_zero (f : R) :
    algebraMap R (CurveRing f) f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))

/-- Formal smoothness of the quotient represents the normalized principal
normal by an actual derivation of the ambient ring along the quotient. -/
theorem exists_normalized_derivation (f : R) (hf : IsSMulRegular R f)
    [Algebra.FormallySmooth ℂ (CurveRing f)] :
    ∃ v : Derivation ℂ R (CurveRing f), v f = 1 := by
  let I := RingHom.ker (algebraMap R (CurveRing f))
  have hI : I = Ideal.span {f} := Ideal.mk_ker
  let e : I := ⟨f, equation_zero f⟩
  let E := principalIdealEquiv I f hf hI
  let c : I →ₗ[R] CurveRing f := (Algebra.linearMap R (CurveRing f)).comp E.symm.toLinearMap
  have hc : ∀ x y : I, c (x * y) = 0 := by
    intro x y
    change c ((x : R) • y) = 0
    rw [map_smul]
    change algebraMap R (CurveRing f) (x : R) * c y = 0
    rw [x.property, zero_mul]
  let ν : I.Cotangent →ₗ[R] CurveRing f := Ideal.Cotangent.lift c hc
  have he : E 1 = e := by
    apply Subtype.ext
    change 1 * f = f
    exact one_mul f
  have hν : ν (I.toCotangent e) = 1 := by
    change algebraMap R (CurveRing f) (E.symm e) = 1
    rw [← he, LinearEquiv.symm_apply_apply, map_one]
  let q := IsScalarTower.toAlgHom ℂ R (CurveRing f)
  have hsurj : Function.Surjective (algebraMap R (CurveRing f)) :=
    Ideal.Quotient.mk_surjective
  have hs : Function.Surjective q.kerSquareLift :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ hsurj
  have hz : RingHom.ker q.kerSquareLift.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  let s := Algebra.FormallySmooth.liftOfSurjective
    (AlgHom.id ℂ (CurveRing f)) q.kerSquareLift hs ⟨2, hz⟩
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := ℂ) hsurj).symm
    ⟨s, Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _⟩
  let v : Derivation ℂ R (CurveRing f) :=
    (ν ∘ₗ l ∘ₗ TensorProduct.mk R (CurveRing f) (KaehlerDifferential ℂ R) 1).compDer
      (KaehlerDifferential.D ℂ R)
  refine ⟨v, ?_⟩
  exact (congrArg ν (LinearMap.congr_fun hl (I.toCotangent e))).trans hν

abbrev TwoForms := ⋀[R]^2 (KaehlerDifferential ℂ R)

/-- Normal-first exterior multiplication on ordinary ambient differentials. -/
def wedgeEquation (f : R) : KaehlerDifferential ℂ R →ₗ[R] TwoForms (R := R) where
  toFun β := exteriorPower.ιMulti R 2 ![KaehlerDifferential.D ℂ R f, β]
  map_add' x y := by
    have h : Function.update ![KaehlerDifferential.D ℂ R f, x] 1 =
        fun z => ![KaehlerDifferential.D ℂ R f, z] := by
      funext z i
      fin_cases i <;> rfl
    simpa only [h] using
      (exteriorPower.ιMulti R 2).map_update_add ![KaehlerDifferential.D ℂ R f, x] 1 x y
  map_smul' a x := by
    have h : Function.update ![KaehlerDifferential.D ℂ R f, x] 1 =
        fun z => ![KaehlerDifferential.D ℂ R f, z] := by
      funext z i
      fin_cases i <;> rfl
    change exteriorPower.ιMulti R 2 ![KaehlerDifferential.D ℂ R f, a • x] =
      a • exteriorPower.ιMulti R 2 ![KaehlerDifferential.D ℂ R f, x]
    simpa only [h] using
      (exteriorPower.ιMulti R 2).map_update_smul ![KaehlerDifferential.D ℂ R f, x] 1 a x

def wedgeDerivation (f : R) : Derivation ℂ R (TwoForms (R := R)) :=
  (wedgeEquation f).compDer (KaehlerDifferential.D ℂ R)

theorem wedgeDerivation_equation (f : R) : wedgeDerivation f f = 0 := by
  change exteriorPower.ιMulti R 2
    ![KaehlerDifferential.D ℂ R f, KaehlerDifferential.D ℂ R f] = 0
  exact (exteriorPower.ιMulti R 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

/-- This is precisely the ordinary conormal wedge in the existing quotient API. -/
def adjunction (f : R) :
    KaehlerDifferential ℂ (CurveRing f) →ₗ[CurveRing f]
      Numerators (M := TwoForms (R := R)) f :=
  quotientDifferential f (wedgeDerivation f) (wedgeDerivation_equation f)

private abbrev numeratorMap (f : R) := (eqModule (M := TwoForms (R := R)) f).mkQ

theorem adjunction_map (f : R) (ω : KaehlerDifferential ℂ R) :
    adjunction f (KaehlerDifferential.map ℂ ℂ R (CurveRing f) ω) =
      numeratorMap f (wedgeEquation f ω) := by
  have h : (adjunction f).restrictScalars R ∘ₗ
      KaehlerDifferential.map ℂ ℂ R (CurveRing f) =
      numeratorMap f ∘ₗ wedgeEquation f := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    change adjunction f
      (KaehlerDifferential.map ℂ ℂ R (CurveRing f) (KaehlerDifferential.D ℂ R x)) = _
    rw [KaehlerDifferential.map_D]
    exact quotientDifferential_D f (wedgeDerivation f) (wedgeDerivation_equation f) x
  exact LinearMap.congr_fun h ω

private theorem contraction_multiples (f : R) (v : Derivation ℂ R (CurveRing f)) :
    eqModule (M := TwoForms (R := R)) f ≤ LinearMap.ker (contractRestrict v) := by
  intro σ hσ
  rw [eqModule, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hσ
  obtain ⟨τ, -, rfl⟩ := hσ
  rw [LinearMap.mem_ker, map_smul]
  change algebraMap R (CurveRing f) f • contractRestrict v τ = 0
  rw [equation_zero, zero_smul]

/-- Contraction along the normalized normal, reduced modulo the equation. -/
def contraction (f : R) (v : Derivation ℂ R (CurveRing f)) :
    Numerators (M := TwoForms (R := R)) f →ₗ[R]
      KaehlerDifferential ℂ (CurveRing f) :=
  (eqModule (M := TwoForms (R := R)) f).liftQ (contractRestrict v)
    (contraction_multiples f v)

theorem contraction_mk (f : R) (v : Derivation ℂ R (CurveRing f))
    (σ : TwoForms (R := R)) :
    contraction f v (numeratorMap f σ) = contractRestrict v σ := rfl

/-- The actual normal-first wedge has a left inverse on ordinary quotient forms. -/
theorem contraction_adjunction (f : R) (v : Derivation ℂ R (CurveRing f))
    (hv : v f = 1) (ω : KaehlerDifferential ℂ (CurveRing f)) :
    contraction f v (adjunction f ω) = ω := by
  obtain ⟨α, rfl⟩ := KaehlerDifferential.map_surjective_of_surjective
    ℂ ℂ R (CurveRing f) Ideal.Quotient.mk_surjective ω
  rw [adjunction_map, contraction_mk]
  change contractRestrict v
    (exteriorPower.ιMulti R 2 ![KaehlerDifferential.D ℂ R f, α]) = _
  rw [contractRestrict_conormal v f (equation_zero f) α, hv, one_smul]

private abbrev volume (b : Basis (Fin 2) R (KaehlerDifferential ℂ R)) :
    TwoForms (R := R) := exteriorPower.ιMulti R 2 b

private theorem wedge_basis_zero (f : R) (b : Basis (Fin 2) R (KaehlerDifferential ℂ R)) :
    wedgeEquation f (b 0) = -(b.repr (KaehlerDifferential.D ℂ R f) 1) • volume b := by
  apply (determinantEquiv b).injective
  change determinantEquiv b
    (exteriorPower.ιMulti R 2 ![KaehlerDifferential.D ℂ R f, b 0]) =
      determinantEquiv b (-(b.repr (KaehlerDifferential.D ℂ R f) 1) •
        exteriorPower.ιMulti R 2 b)
  rw [determinantEquiv_pair, map_smul, determinantEquiv_wedge]
  simp only [Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    mul_zero, mul_one, zero_sub, smul_eq_mul]

private theorem wedge_basis_one (f : R) (b : Basis (Fin 2) R (KaehlerDifferential ℂ R)) :
    wedgeEquation f (b 1) = b.repr (KaehlerDifferential.D ℂ R f) 0 • volume b := by
  apply (determinantEquiv b).injective
  change determinantEquiv b
    (exteriorPower.ιMulti R 2 ![KaehlerDifferential.D ℂ R f, b 1]) =
      determinantEquiv b (b.repr (KaehlerDifferential.D ℂ R f) 0 •
        exteriorPower.ιMulti R 2 b)
  rw [determinantEquiv_pair, map_smul, determinantEquiv_wedge]
  simp only [Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    mul_zero, mul_one, sub_zero, smul_eq_mul]

/-- A normalized normal supplies an explicit preimage of the ambient volume. -/
theorem volume_in_range (f : R) (b : Basis (Fin 2) R (KaehlerDifferential ℂ R))
    (v : Derivation ℂ R (CurveRing f)) (hv : v f = 1) :
    ∃ β : KaehlerDifferential ℂ (CurveRing f),
      adjunction f β = numeratorMap f (volume b) := by
  let p := KaehlerDifferential.map ℂ ℂ R (CurveRing f)
  let a := v.liftKaehlerDifferential (b 0)
  let c := v.liftKaehlerDifferential (b 1)
  let r := b.repr (KaehlerDifferential.D ℂ R f) 0
  let s := b.repr (KaehlerDifferential.D ℂ R f) 1
  have hnorm : a * algebraMap R (CurveRing f) r +
      c * algebraMap R (CurveRing f) s = 1 := by
    have h := congrArg v.liftKaehlerDifferential
      (basis_two_decomposition b (KaehlerDifferential.D ℂ R f))
    simpa only [map_add, map_smul, Algebra.smul_def,
      Derivation.liftKaehlerDifferential_comp_D, hv, mul_comm] using h
  refine ⟨a • p (b 1) - c • p (b 0), ?_⟩
  rw [map_sub, map_smul, map_smul, adjunction_map, adjunction_map,
    wedge_basis_one, wedge_basis_zero, map_smul, map_smul]
  change a • (algebraMap R (CurveRing f) r • numeratorMap f (volume b)) -
    c • (algebraMap R (CurveRing f) (-s) • numeratorMap f (volume b)) = _
  rw [map_neg, neg_smul, smul_neg, sub_neg_eq_add, smul_smul, smul_smul,
    ← add_smul, hnorm, one_smul]

/-- The proved ordinary conormal wedge is onto on a rank-two ambient frame. -/
theorem adjunction_surjective_of_normalized (f : R)
    (b : Basis (Fin 2) R (KaehlerDifferential ℂ R))
    (v : Derivation ℂ R (CurveRing f)) (hv : v f = 1) :
    Function.Surjective (adjunction f) := by
  obtain ⟨β, hβ⟩ := volume_in_range f b v hv
  intro z
  obtain ⟨σ, rfl⟩ := (eqModule (M := TwoForms (R := R)) f).mkQ_surjective z
  refine ⟨determinantEquiv b σ • β, ?_⟩
  change (adjunction f).restrictScalars R (determinantEquiv b σ • β) = _
  rw [map_smul]
  change determinantEquiv b σ • adjunction f β = _
  rw [hβ, ← map_smul]
  congr 1
  apply (determinantEquiv b).injective
  rw [map_smul, determinantEquiv_wedge, smul_eq_mul, mul_one]

/-- Ordinary adjunction for the actual smooth principal quotient, with no
assumed inverse, determinant condition, or adjunction-isomorphism premise. -/
theorem adjunction_bijective (f : R) (hf : IsSMulRegular R f)
    [Algebra.FormallySmooth ℂ (CurveRing f)]
    (b : Basis (Fin 2) R (KaehlerDifferential ℂ R)) :
    Function.Bijective (adjunction f) := by
  obtain ⟨v, hv⟩ := exists_normalized_derivation f hf
  refine ⟨?_, adjunction_surjective_of_normalized f b v hv⟩
  intro x y hxy
  calc
    x = contraction f v (adjunction f x) := (contraction_adjunction f v hv x).symm
    _ = contraction f v (adjunction f y) := congrArg (contraction f v) hxy
    _ = y := contraction_adjunction f v hv y

end CycleQ2PrincipalSmoothAdjunction
end

#print axioms CycleQ2PrincipalSmoothAdjunction.exists_normalized_derivation
#print axioms CycleQ2PrincipalSmoothAdjunction.adjunction_bijective
