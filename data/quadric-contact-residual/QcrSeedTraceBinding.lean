import Proposal.QcrSeedSpecialization
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

/-!
# Seed-local affine bases and specialization of multiplication trace

The homogeneous bases give a free rank-eighty module on the chart `ell1 = 1`.
Its canonical maps to the seed chart and the existing generic affine chart are
base changes over the projection polynomial rings, and multiplication trace
commutes with both maps.

The existing generic chart used here is `curveAffineRing1`: its coordinate is
`ell0 / ell1`. The frozen `curveFiberAlgebra` uses the opposite coordinate.

The scalar multiplication trace-residue of a degree-six projective fraction
does not descend to projective cohomology. Subsequent sections prove Gauss
descent over the seed-local coefficient ring, construct both rational fibers,
and specialize their multiplication traces. They also identify the reciprocal
coordinate map and its differential factor `-t⁻²`.

The remaining binding to `concreteTraceCoeff` requires seed trace-discriminant
nonvanishing, the reciprocal generic-fiber identification, and the
adjunction-normalized differential cocycle comparison. No concrete spread or
nonvanishing export is claimed here.
-/

set_option autoImplicit false

noncomputable section

namespace QcrSeedTraceBinding

open QcrPfaffianSeed QcrPfaffianFamily QcrCurveIncidence QcrTraceForm
open QcrTraceFormInstance QcrSeedBindingConcrete QcrSeedSpecialization
open HodgeComputer.CechDeRham
open scoped BigOperators TensorProduct

local instance localPolyGradedAlgebra :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 6) SeedLocalRing) :=
  MvPolynomial.gradedAlgebra

abbrev localCurveMap : MvPolynomial (Fin 6) SeedLocalRing →ₐ[SeedLocalRing] LocalCurve :=
  Ideal.Quotient.mkₐ SeedLocalRing (curveIdeal localB localQ)

theorem localCurveIdeal_homogeneous :
    (curveIdeal localB localQ).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin 6) SeedLocalRing) := by
  apply Ideal.IsHomogeneous.sup
  · apply Ideal.homogeneous_span
    rintro _ ⟨i, rfl⟩
    exact ⟨4, familyPf_homogeneous localParameters i⟩
  · apply Ideal.homogeneous_span
    rintro _ ⟨⟩
    exact ⟨2, familyQ_homogeneous localParameters⟩

theorem localCurveGrading_one_mem : (1 : LocalCurve) ∈ localCurveGrading 0 :=
  ⟨1, MvPolynomial.isHomogeneous_one _ _, map_one localCurveMap⟩

theorem localCurveGrading_mul_mem {i j : ℕ} {x y : LocalCurve}
    (hx : x ∈ localCurveGrading i) (hy : y ∈ localCurveGrading j) :
    x * y ∈ localCurveGrading (i + j) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  exact ⟨f * g, hf.mul hg, map_mul localCurveMap f g⟩

instance localCurveGrading_gradedMonoid : SetLike.GradedMonoid localCurveGrading where
  one_mem := localCurveGrading_one_mem
  mul_mem _ _ _ _ hx hy := localCurveGrading_mul_mem hx hy

/-- The homogeneous decomposition of the seed-local curve. -/
instance localCurveGrading_gradedAlgebra : GradedAlgebra localCurveGrading := by
  classical
  let toDS : MvPolynomial (Fin 6) SeedLocalRing →ₗ[SeedLocalRing] DirectSum ℕ (fun n ↦ localCurveGrading n) :=
    (DirectSum.lmap fun n ↦
      { toFun := fun x ↦ ⟨localCurveMap x.1, ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }).comp
      (DirectSum.decomposeLinearEquiv (MvPolynomial.homogeneousSubmodule (Fin 6) SeedLocalRing)).toLinearMap
  have hker : ∀ f ∈ curveIdeal localB localQ, toDS f = 0 := by
    intro f hf
    ext n
    change localCurveMap
        ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 6) SeedLocalRing) f n).1) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (localCurveIdeal_homogeneous n hf)
  let decompAdd : LocalCurve →+ DirectSum ℕ (fun n ↦ localCurveGrading n) :=
    QuotientAddGroup.lift (curveIdeal localB localQ).toAddSubgroup toDS.toAddMonoidHom hker
  let decomp : LocalCurve →ₗ[SeedLocalRing] DirectSum ℕ (fun n ↦ localCurveGrading n) :=
    { toAddHom := decompAdd.toAddHom
      map_smul' := fun c q ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
        change toDS (c • f) = c • toDS f
        exact map_smul toDS c f }
  have hdecomp_mk (f : MvPolynomial (Fin 6) SeedLocalRing) (n : ℕ) :
      ((decomp (localCurveMap f) n : localCurveGrading n) : LocalCurve) =
        localCurveMap
          ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 6) SeedLocalRing) f n).1) :=
    rfl
  refine
    { one_mem := localCurveGrading_one_mem
      mul_mem := fun _ _ _ _ hx hy ↦ localCurveGrading_mul_mem hx hy
      decompose' := decomp
      left_inv := fun q ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
        change DirectSum.coeAddMonoidHom localCurveGrading (decomp (localCurveMap f)) =
          localCurveMap f
        have hsum : f = ∑ n ∈ (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 6) SeedLocalRing) f).support,
            (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 6) SeedLocalRing) f n).1 := by
          have h := DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule (Fin 6) SeedLocalRing) f
          exact h.symm
        conv_rhs => rw [hsum, map_sum]
        rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
        refine Finset.sum_subset ?_ ?_
        · intro n hn
          rw [DFinsupp.mem_support_iff] at hn ⊢
          intro h0
          apply hn
          apply Subtype.ext
          rw [hdecomp_mk, h0]
          exact map_zero _
        · intro n _ hn
          rw [DFinsupp.notMem_support_iff] at hn
          have h0 := congrArg Subtype.val hn
          rw [hdecomp_mk] at h0
          exact h0
      right_inv := fun x ↦ by
        induction x using DirectSum.induction_on with
        | zero => exact map_zero decomp
        | of n y =>
          obtain ⟨f, hf, hy⟩ := y.2
          ext m
          rw [DirectSum.coeAddMonoidHom_of, ← hy]
          change ((decomp (localCurveMap f) m : localCurveGrading m) : LocalCurve) = _
          rw [hdecomp_mk]
          by_cases hmn : m = n
          · subst hmn
            rw [DirectSum.decompose_of_mem_same _ hf, DirectSum.of_eq_same]
            exact hy
          · rw [DirectSum.decompose_of_mem_ne _ hf (Ne.symm hmn), map_zero,
              DirectSum.of_eq_of_ne (β := fun i ↦ localCurveGrading i) n m y hmn]
            rfl
        | add x y hx hy => rw [map_add, map_add, hx, hy] }

theorem dfinsupp_basis_apply {R ι : Type*} {M : ι → Type*} {η : ι → Type*}
    [CommRing R] [DecidableEq ι] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (b : ∀ i, Module.Basis (η i) R (M i)) (j : Σ i, η i) :
    DFinsupp.basis b j = DFinsupp.single j.1 (b j.1 j.2) := by
  classical
  apply (DFinsupp.basis b).repr.injective
  rw [Module.Basis.repr_self]
  change Finsupp.single j 1 = (sigmaFinsuppLequivDFinsupp R).symm
    (DFinsupp.mapRange (fun i x ↦ (b i).repr x) (fun i ↦ map_zero (b i).repr)
      (DFinsupp.single j.1 (b j.1 j.2)))
  rw [DFinsupp.mapRange_single, Module.Basis.repr_self]
  apply (sigmaFinsuppLequivDFinsupp R).injective
  rw [LinearEquiv.apply_symm_apply]
  exact sigmaFinsuppEquivDFinsupp_single j (1 : R)

abbrev ParameterBasisIndex := Σ _ : ArtinianBasisIndex, Fin 2 →₀ ℕ

def homogeneousIndexEquiv : (Σ d, HomogeneousBasisIndex d) ≃ ParameterBasisIndex where
  toFun j := ⟨j.2.1, j.2.2.val⟩
  invFun j := ⟨j.1.1.val + j.2.degree, j.1, ⟨j.2, rfl⟩⟩
  left_inv := by
    rintro ⟨d, i, m, hm⟩
    dsimp
    subst d
    rfl
  right_inv _ := rfl

def localTotalBasis : Module.Basis ParameterBasisIndex SeedLocalRing LocalCurve :=
  ((DFinsupp.basis localHomogeneousBasis).map
    (DirectSum.decomposeLinearEquiv localCurveGrading).symm).reindex homogeneousIndexEquiv

theorem localTotalBasis_apply (j : ParameterBasisIndex) :
    localTotalBasis j = localCurveMap (parameterMonomial j.2) * localBasisLift j.1 := by
  classical
  rw [localTotalBasis, Module.Basis.reindex_apply, Module.Basis.map_apply,
    dfinsupp_basis_apply]
  rw [DirectSum.decomposeLinearEquiv_symm_apply]
  change (DirectSum.decompose localCurveGrading).symm
    (DirectSum.of _ _ (localHomogeneousBasis _ (homogeneousIndexEquiv.symm j).2)) = _
  rw [DirectSum.decompose_symm_of]
  change (localHomogeneousBasis (j.1.1.val + j.2.degree)
    ⟨j.1, ⟨j.2, rfl⟩⟩ : LocalCurve) = _
  rw [localHomogeneousBasis_apply]
  change localCurveMap (parameterMonomial j.2 * localBasisPolynomial j.1) = _
  exact map_mul localCurveMap _ _

abbrev LocalParameterRing := MvPolynomial (Fin 2) SeedLocalRing

def localEll0 : LocalCurve := localCurveMap QcrSeedTrace.ell0

def localEll1 : LocalCurve := localCurveMap QcrSeedTrace.ell1

def localParameterMap : LocalParameterRing →ₐ[SeedLocalRing] LocalCurve :=
  MvPolynomial.aeval ![localEll0, localEll1]

instance : Algebra LocalParameterRing LocalCurve := localParameterMap.toRingHom.toAlgebra

instance : IsScalarTower SeedLocalRing LocalParameterRing LocalCurve :=
  IsScalarTower.of_algebraMap_eq fun c ↦ (MvPolynomial.aeval_C _ c).symm

theorem localParameterMap_monomial (m : Fin 2 →₀ ℕ) :
    localParameterMap (MvPolynomial.monomial m 1) = localCurveMap (parameterMonomial m) := by
  rw [localParameterMap, MvPolynomial.aeval_monomial]
  simp only [map_one, one_mul, parameterMonomial, map_mul, map_pow]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  rfl

def localParameterBasisMap :
    (ArtinianBasisIndex → LocalParameterRing) →ₗ[LocalParameterRing] LocalCurve :=
  Fintype.linearCombination LocalParameterRing localBasisLift

def parameterPolynomialBasis : Module.Basis ParameterBasisIndex SeedLocalRing
    (ArtinianBasisIndex → LocalParameterRing) :=
  Pi.basis (fun _ ↦ MvPolynomial.basisMonomials (Fin 2) SeedLocalRing)

theorem localParameterBasisMap_basis (j : ParameterBasisIndex) :
    localParameterBasisMap (parameterPolynomialBasis j) = localTotalBasis j := by
  classical
  rw [parameterPolynomialBasis, Pi.basis_apply, MvPolynomial.coe_basisMonomials]
  rw [localParameterBasisMap, Fintype.linearCombination_apply_single, Algebra.smul_def]
  exact (congrArg (fun x ↦ x * localBasisLift j.1)
    (localParameterMap_monomial j.2)).trans (localTotalBasis_apply j).symm

theorem localParameterBasisMap_bijective : Function.Bijective localParameterBasisMap := by
  have h := localParameterBasisMap_basis
  generalize hf : localParameterBasisMap = f at h ⊢
  generalize hb : parameterPolynomialBasis = b at h
  generalize hc : localTotalBasis = c at h
  have he : f.restrictScalars SeedLocalRing =
      (b.equiv c (Equiv.refl ParameterBasisIndex)).toLinearMap := by
    apply b.ext
    intro j
    simpa only [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
      Module.Basis.equiv_apply, Equiv.refl_apply] using h j
  change Function.Bijective (f.restrictScalars SeedLocalRing)
  rw [he]
  exact (b.equiv c (Equiv.refl ParameterBasisIndex)).bijective

/-- The eighty fixed homogeneous lifts freely generate over the two parameters. -/
def localParameterBasis : Module.Basis ArtinianBasisIndex LocalParameterRing LocalCurve :=
  Module.Basis.ofEquivFun
    (LinearEquiv.ofBijective localParameterBasisMap localParameterBasisMap_bijective).symm

theorem localParameterBasis_apply (i : ArtinianBasisIndex) :
    localParameterBasis i = localBasisLift i := by
  classical
  rw [localParameterBasis, Module.Basis.coe_ofEquivFun]
  change localParameterBasisMap (Pi.single i 1) = _
  simp only [localParameterBasisMap, Fintype.linearCombination_apply_single, one_smul]

instance localCurve_parameter_free : Module.Free LocalParameterRing LocalCurve :=
  Module.Free.of_basis localParameterBasis

instance localCurve_parameter_finite : Module.Finite LocalParameterRing LocalCurve :=
  Module.Finite.of_basis localParameterBasis

theorem localCurve_parameter_finrank : Module.finrank LocalParameterRing LocalCurve = 80 := by
  rw [Module.finrank_eq_card_basis localParameterBasis, artinianBasisIndex_card]

section ParameterQuotient

variable (R : Type*) [CommRing R]

def affineParameterIdeal : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {MvPolynomial.X 1 - 1}

abbrev AffineParameterRing := MvPolynomial (Fin 2) R ⧸ affineParameterIdeal R

def parameterDehom : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval ![Polynomial.X, 1]

def affineParameterToPolynomial : AffineParameterRing R →ₐ[R] Polynomial R :=
  Ideal.Quotient.liftₐ _ (parameterDehom R) (by
    intro a ha
    have h : affineParameterIdeal R ≤ RingHom.ker (parameterDehom R).toRingHom := by
      rw [affineParameterIdeal, Ideal.span_le]
      rintro _ ⟨⟩
      simp [parameterDehom]
    exact h ha)

def polynomialToAffineParameter : Polynomial R →ₐ[R] AffineParameterRing R :=
  Polynomial.aeval (Ideal.Quotient.mk (affineParameterIdeal R) (MvPolynomial.X 0))

theorem affineParameter_X1 :
    Ideal.Quotient.mk (affineParameterIdeal R) (MvPolynomial.X 1) = 1 := by
  apply sub_eq_zero.mp
  rw [← map_one (Ideal.Quotient.mk (affineParameterIdeal R)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

def affineParameterEquiv : AffineParameterRing R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom (affineParameterToPolynomial R) (polynomialToAffineParameter R)
    (by
      ext
      simp [affineParameterToPolynomial, polynomialToAffineParameter,
        parameterDehom, Ideal.Quotient.liftₐ])
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro j
      fin_cases j <;>
        simp [affineParameterToPolynomial, polynomialToAffineParameter,
          parameterDehom, Ideal.Quotient.liftₐ, affineParameter_X1])

end ParameterQuotient

abbrev LocalAffineParameterRing := AffineParameterRing SeedLocalRing

/-- The actual affine quotient obtained by setting the second hyperplane equal to one. -/
abbrev LocalCurveAffine0 := LocalCurve ⧸
  Ideal.map (algebraMap LocalParameterRing LocalCurve) (affineParameterIdeal SeedLocalRing)

theorem localAffineIdeal_eq :
    Ideal.map (algebraMap LocalParameterRing LocalCurve) (affineParameterIdeal SeedLocalRing) =
      Ideal.span {localEll1 - 1} := by
  rw [affineParameterIdeal, Ideal.map_span, Set.image_singleton]
  congr 2
  rw [map_sub, map_one]
  exact congrArg (· - 1) (MvPolynomial.aeval_X ![localEll0, localEll1] 1)

def localAffineQuotientBasis :
    Module.Basis ArtinianBasisIndex LocalAffineParameterRing LocalCurveAffine0 :=
  (localParameterBasis.baseChange LocalAffineParameterRing).map
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor LocalCurve
      (affineParameterIdeal SeedLocalRing)).symm.toLinearEquiv

instance localAffinePolynomialAlgebra : Algebra (Polynomial SeedLocalRing) LocalCurveAffine0 :=
  ((algebraMap LocalAffineParameterRing LocalCurveAffine0).comp
    (affineParameterEquiv SeedLocalRing).symm.toRingHom).toAlgebra

/-- Dehomogenizing the eighty homogeneous lifts gives a basis over the affine parameter ring. -/
def localAffineBasis :
    Module.Basis ArtinianBasisIndex (Polynomial SeedLocalRing) LocalCurveAffine0 :=
  localAffineQuotientBasis.mapCoeffs (affineParameterEquiv SeedLocalRing).toRingEquiv
    (fun c x ↦ by
      change algebraMap LocalAffineParameterRing LocalCurveAffine0
        ((affineParameterEquiv SeedLocalRing).symm (affineParameterEquiv SeedLocalRing c)) * x = _
      rw [AlgEquiv.symm_apply_apply, Algebra.smul_def])

instance localAffine_free : Module.Free (Polynomial SeedLocalRing) LocalCurveAffine0 :=
  Module.Free.of_basis localAffineBasis

instance localAffine_finite : Module.Finite (Polynomial SeedLocalRing) LocalCurveAffine0 :=
  Module.Finite.of_basis localAffineBasis

theorem localAffine_finrank :
    Module.finrank (Polynomial SeedLocalRing) LocalCurveAffine0 = 80 := by
  rw [Module.finrank_eq_card_basis localAffineBasis, artinianBasisIndex_card]

theorem localAffineBasis_apply (i : ArtinianBasisIndex) :
    localAffineBasis i = Ideal.Quotient.mk _ (localBasisLift i) := by
  rw [localAffineBasis, Module.Basis.mapCoeffs_apply, localAffineQuotientBasis,
    Module.Basis.map_apply, Module.Basis.baseChange_apply, localParameterBasis_apply]
  apply (Algebra.TensorProduct.quotIdealMapEquivQuotTensor LocalCurve
    (affineParameterIdeal SeedLocalRing)).injective
  rw [AlgEquiv.toLinearEquiv_apply, AlgEquiv.apply_symm_apply,
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]

theorem localAffine_trace_one :
    Algebra.trace (Polynomial SeedLocalRing) LocalCurveAffine0 1 = 80 := by
  simpa only [map_one, localAffine_finrank, nsmul_eq_mul, mul_one, Nat.cast_ofNat] using
    Algebra.trace_algebraMap (R := Polynomial SeedLocalRing) (S := LocalCurveAffine0) 1

abbrev SeedAffineParameterRing := AffineParameterRing SeedField

abbrev seedAffineIdeal : Ideal QcrSeedTraceST.SeedCurve :=
  Ideal.map (algebraMap SeedParameterRing QcrSeedTraceST.SeedCurve)
    (affineParameterIdeal SeedField)

def SeedCurveAffine0 := QcrSeedTraceST.SeedCurve ⧸ seedAffineIdeal

instance : CommRing SeedCurveAffine0 :=
  inferInstanceAs (CommRing (QcrSeedTraceST.SeedCurve ⧸ seedAffineIdeal))

abbrev seedAffineMap : QcrSeedTraceST.SeedCurve →+* SeedCurveAffine0 :=
  Ideal.Quotient.mk seedAffineIdeal

instance seedAffineQuotientAlgebra : Algebra SeedAffineParameterRing SeedCurveAffine0 :=
  Ideal.Quotient.algebraQuotientMapQuotient
    (R := SeedParameterRing) (S := QcrSeedTraceST.SeedCurve) (p := affineParameterIdeal SeedField)

def seedAffineTensorEquiv : SeedCurveAffine0 ≃ₐ[SeedAffineParameterRing]
    SeedAffineParameterRing ⊗[SeedParameterRing] QcrSeedTraceST.SeedCurve :=
  Algebra.TensorProduct.quotIdealMapEquivQuotTensor QcrSeedTraceST.SeedCurve
    (affineParameterIdeal SeedField)

theorem seedAffineTensorEquiv_mk (a : QcrSeedTraceST.SeedCurve) :
    seedAffineTensorEquiv (seedAffineMap a) = 1 ⊗ₜ[SeedParameterRing] a := rfl

def seedAffineQuotientBasis :
    Module.Basis ArtinianBasisIndex SeedAffineParameterRing SeedCurveAffine0 :=
  (seedParameterBasis.baseChange SeedAffineParameterRing).map
    seedAffineTensorEquiv.symm.toLinearEquiv

instance seedAffinePolynomialAlgebra : Algebra (Polynomial SeedField) SeedCurveAffine0 :=
  ((algebraMap SeedAffineParameterRing SeedCurveAffine0).comp
    (affineParameterEquiv SeedField).symm.toRingHom).toAlgebra

def seedAffineBasis : Module.Basis ArtinianBasisIndex (Polynomial SeedField) SeedCurveAffine0 :=
  seedAffineQuotientBasis.mapCoeffs (affineParameterEquiv SeedField).toRingEquiv
    (fun c x ↦ by
      change algebraMap SeedAffineParameterRing SeedCurveAffine0
        ((affineParameterEquiv SeedField).symm (affineParameterEquiv SeedField c)) * x = _
      rw [AlgEquiv.symm_apply_apply, Algebra.smul_def])

theorem seedAffineBasis_apply (i : ArtinianBasisIndex) :
    seedAffineBasis i = seedAffineMap (seedBasisLift i) := by
  rw [seedAffineBasis, Module.Basis.mapCoeffs_apply, seedAffineQuotientBasis,
    Module.Basis.map_apply, Module.Basis.baseChange_apply, seedParameterBasis_apply]
  apply seedAffineTensorEquiv.injective
  rw [AlgEquiv.toLinearEquiv_apply, AlgEquiv.apply_symm_apply, seedAffineTensorEquiv_mk]

instance seedAffine_free : Module.Free (Polynomial SeedField) SeedCurveAffine0 :=
  Module.Free.of_basis seedAffineBasis

instance seedAffine_finite : Module.Finite (Polynomial SeedField) SeedCurveAffine0 :=
  Module.Finite.of_basis seedAffineBasis

theorem seedAffine_finrank : Module.finrank (Polynomial SeedField) SeedCurveAffine0 = 80 := by
  rw [Module.finrank_eq_card_basis seedAffineBasis, artinianBasisIndex_card]

def localCurveToSeed : LocalCurve →+* QcrSeedTraceST.SeedCurve :=
  Ideal.Quotient.lift _ (QcrSeedTraceST.curveMap.toRingHom.comp
    (MvPolynomial.map seedLocalEval)) (by
      intro p hp
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have h := curveIdeal_image_mem (MvPolynomial.map seedLocalEval) localB localQ p hp
      change MvPolynomial.map seedLocalEval p ∈ curveIdeal
        (localB.map (MvPolynomial.map (algebraMap SeedLocalRing SeedField)))
        (MvPolynomial.map (algebraMap SeedLocalRing SeedField) localQ) at h
      rw [localB_specialize, localQ_specialize, seedB6_curveIdeal] at h
      exact h)

theorem localCurveToSeed_mk (p : MvPolynomial (Fin 6) SeedLocalRing) :
    localCurveToSeed (localCurveMap p) =
      QcrSeedTraceST.curveMap (MvPolynomial.map seedLocalEval p) := rfl

theorem localCurveToSeed_basis (i : ArtinianBasisIndex) :
    localCurveToSeed (localBasisLift i) = seedBasisLift i := by
  change QcrSeedTraceST.curveMap (MvPolynomial.map seedLocalEval (localBasisPolynomial i)) = _
  rw [localBasisPolynomial_specialize]
  rfl

theorem localCurveToSeed_ell0 : localCurveToSeed localEll0 = seedEll0 := by
  simp only [localEll0, localCurveToSeed_mk, QcrSeedTrace.ell0, map_add, MvPolynomial.map_X]
  rfl

theorem localCurveToSeed_ell1 : localCurveToSeed localEll1 = seedEll1 := by
  simp only [localEll1, localCurveToSeed_mk, QcrSeedTrace.ell1, map_add, MvPolynomial.map_X]
  rfl

def localCurveToSeedAffine : LocalCurve →+* SeedCurveAffine0 :=
  seedAffineMap.comp localCurveToSeed

theorem seedAffine_ell1 : seedAffineMap seedEll1 = 1 := by
  apply sub_eq_zero.mp
  rw [← map_one seedAffineMap, ← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have h := Ideal.mem_map_of_mem (algebraMap SeedParameterRing QcrSeedTraceST.SeedCurve)
    (Ideal.subset_span (Set.mem_singleton (MvPolynomial.X 1 - 1)))
  simpa only [seedAffineIdeal, affineParameterIdeal, map_sub, map_one, seedParameterMap_X1] using h

def localAffineToSeed : LocalCurveAffine0 →+* SeedCurveAffine0 :=
  Ideal.Quotient.lift _ localCurveToSeedAffine (by
    intro a ha
    have h : Ideal.map (algebraMap LocalParameterRing LocalCurve)
        (affineParameterIdeal SeedLocalRing) ≤ RingHom.ker localCurveToSeedAffine := by
      rw [localAffineIdeal_eq, Ideal.span_le]
      rintro _ ⟨⟩
      change localCurveToSeedAffine (localEll1 - 1) = 0
      simp only [localCurveToSeedAffine, RingHom.comp_apply, map_sub, map_one,
        localCurveToSeed_ell1, seedAffine_ell1, sub_self]
    exact h ha)

theorem localAffineToSeed_basis (i : ArtinianBasisIndex) :
    localAffineToSeed (localAffineBasis i) = seedAffineBasis i := by
  rw [localAffineBasis_apply, seedAffineBasis_apply]
  change seedAffineMap (localCurveToSeed (localBasisLift i)) = _
  rw [localCurveToSeed_basis]

instance polynomialSeedAlgebra : Algebra (Polynomial SeedLocalRing) (Polynomial SeedField) :=
  (Polynomial.mapRingHom seedLocalEval).toAlgebra

instance localPolynomialSeedAffineAlgebra : Algebra (Polynomial SeedLocalRing) SeedCurveAffine0 :=
  ((algebraMap (Polynomial SeedField) SeedCurveAffine0).comp
    (Polynomial.mapRingHom seedLocalEval)).toAlgebra

instance localPolynomialSeedAffineTower :
    IsScalarTower (Polynomial SeedLocalRing) (Polynomial SeedField) SeedCurveAffine0 :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem localAffine_algebraMap_X :
    algebraMap (Polynomial SeedLocalRing) LocalCurveAffine0 Polynomial.X =
      Ideal.Quotient.mk _ localEll0 := by
  change algebraMap LocalAffineParameterRing LocalCurveAffine0
    (Polynomial.aeval (Ideal.Quotient.mk _ (MvPolynomial.X 0)) Polynomial.X) = _
  rw [Polynomial.aeval_X]
  change Ideal.Quotient.mk _ (localParameterMap (MvPolynomial.X 0)) = _
  rw [localParameterMap, MvPolynomial.aeval_X]
  rfl

theorem seedAffine_algebraMap_X :
    algebraMap (Polynomial SeedField) SeedCurveAffine0 Polynomial.X =
      seedAffineMap seedEll0 := by
  change algebraMap SeedAffineParameterRing SeedCurveAffine0
    (Polynomial.aeval (Ideal.Quotient.mk _ (MvPolynomial.X 0)) Polynomial.X) = _
  rw [Polynomial.aeval_X]
  change seedAffineMap (seedParameterMap (MvPolynomial.X 0)) = _
  rw [seedParameterMap, MvPolynomial.aeval_X]
  rfl

theorem localAffine_algebraMap_C (c : SeedLocalRing) :
    algebraMap (Polynomial SeedLocalRing) LocalCurveAffine0 (Polynomial.C c) =
      Ideal.Quotient.mk _ (localCurveMap (MvPolynomial.C c)) := by
  change algebraMap LocalAffineParameterRing LocalCurveAffine0
    (Polynomial.aeval (Ideal.Quotient.mk _ (MvPolynomial.X 0)) (Polynomial.C c)) = _
  rw [Polynomial.aeval_C]
  change Ideal.Quotient.mk _ (localParameterMap (MvPolynomial.C c)) = _
  rw [localParameterMap, MvPolynomial.aeval_C]
  rfl

theorem seedAffine_algebraMap_C (c : SeedField) :
    algebraMap (Polynomial SeedField) SeedCurveAffine0 (Polynomial.C c) =
      seedAffineMap (QcrSeedTraceST.curveMap (MvPolynomial.C c)) := by
  change algebraMap SeedAffineParameterRing SeedCurveAffine0
    (Polynomial.aeval (Ideal.Quotient.mk _ (MvPolynomial.X 0)) (Polynomial.C c)) = _
  rw [Polynomial.aeval_C]
  change seedAffineMap (seedParameterMap (MvPolynomial.C c)) = _
  rw [seedParameterMap, MvPolynomial.aeval_C]
  rfl

theorem localAffineToSeed_commutes (p : Polynomial SeedLocalRing) :
    localAffineToSeed (algebraMap (Polynomial SeedLocalRing) LocalCurveAffine0 p) =
      algebraMap (Polynomial SeedLocalRing) SeedCurveAffine0 p := by
  have h : localAffineToSeed.comp (algebraMap (Polynomial SeedLocalRing) LocalCurveAffine0) =
      algebraMap (Polynomial SeedLocalRing) SeedCurveAffine0 := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, localAffine_algebraMap_C]
      change seedAffineMap (localCurveToSeed (localCurveMap (MvPolynomial.C c))) =
        algebraMap (Polynomial SeedField) SeedCurveAffine0
          (Polynomial.map seedLocalEval (Polynomial.C c))
      rw [localCurveToSeed_mk, MvPolynomial.map_C, Polynomial.map_C, seedAffine_algebraMap_C]
    · change localAffineToSeed
        (algebraMap (Polynomial SeedLocalRing) LocalCurveAffine0 Polynomial.X) =
        algebraMap (Polynomial SeedField) SeedCurveAffine0 (Polynomial.map seedLocalEval Polynomial.X)
      rw [localAffine_algebraMap_X, Polynomial.map_X, seedAffine_algebraMap_X]
      change seedAffineMap (localCurveToSeed localEll0) = _
      rw [localCurveToSeed_ell0]
  exact DFunLike.congr_fun h p

def localAffineSpecialization : LocalCurveAffine0 →ₐ[Polynomial SeedLocalRing] SeedCurveAffine0 where
  __ := localAffineToSeed
  commutes' := localAffineToSeed_commutes

theorem isBaseChange_of_basis_map {R S M N ι : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (b : Module.Basis ι R M) (c : Module.Basis ι S N)
    (f : M →ₗ[R] N) (h : ∀ i, f (b i) = c i) : IsBaseChange S f := by
  let e := (b.baseChange S).equiv c (Equiv.refl ι)
  apply IsBaseChange.of_equiv e
  have he : (e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R S M 1) = f := by
    apply b.ext
    intro i
    change e (1 ⊗ₜ[R] b i) = f (b i)
    rw [← Module.Basis.baseChange_apply, h]
    exact Module.Basis.equiv_apply _ _ _ _
  exact LinearMap.congr_fun he

/-- Specialization of the actual affine quotient is polynomial base change. -/
theorem localAffineSpecialization_isBaseChange :
    IsBaseChange (Polynomial SeedField) localAffineSpecialization.toLinearMap := by
  have h := localAffineToSeed_basis
  generalize hf : localAffineSpecialization.toLinearMap = f
  have hmap : ∀ i, f (localAffineBasis i) = seedAffineBasis i := by
    intro i
    rw [← hf]
    exact h i
  exact isBaseChange_of_basis_map localAffineBasis seedAffineBasis f hmap

/-- The integral multiplication trace specializes to the trace on the seed chart. -/
theorem localAffine_trace_specialize (a : LocalCurveAffine0) :
    Algebra.trace (Polynomial SeedField) SeedCurveAffine0 (localAffineSpecialization a) =
      Polynomial.map seedLocalEval (Algebra.trace (Polynomial SeedLocalRing) LocalCurveAffine0 a) :=
  algebra_trace_eq_of_baseChange localAffineSpecialization
    localAffineSpecialization_isBaseChange a

theorem seedAffine_trace_one :
    Algebra.trace (Polynomial SeedField) SeedCurveAffine0 1 = 80 := by
  simpa only [map_one, seedAffine_finrank, nsmul_eq_mul, mul_one, Nat.cast_ofNat] using
    Algebra.trace_algebraMap (R := Polynomial SeedField) (S := SeedCurveAffine0) 1

section PolynomialQuotientBaseChange

variable (R S σ : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- Polynomial quotient presentations commute with extension of coefficients. -/
def polynomialQuotientTensorEquiv (I : Ideal (MvPolynomial σ R)) :
    S ⊗[R] (MvPolynomial σ R ⧸ I) ≃ₐ[S]
      MvPolynomial σ S ⧸ I.map (MvPolynomial.map (algebraMap R S)) :=
  (Algebra.TensorProduct.tensorQuotientEquiv S (MvPolynomial σ R) S I).trans
    (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv R S) (by
      let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) R S
      let j : MvPolynomial σ R →+* S ⊗[R] MvPolynomial σ R :=
        Algebra.TensorProduct.includeRight.toRingHom
      have he : e.toRingHom.comp j = MvPolynomial.map (algebraMap R S) := by
        apply RingHom.ext
        intro p
        exact (MvPolynomial.algebraTensorAlgEquiv_tmul R S 1 p).trans (one_smul _ _)
      exact (congrArg (fun f ↦ I.map f) he.symm).trans (Ideal.map_map j e.toRingHom).symm))

theorem polynomialQuotientTensorEquiv_tmul_mk (I : Ideal (MvPolynomial σ R))
    (s : S) (p : MvPolynomial σ R) :
    polynomialQuotientTensorEquiv R S σ I (s ⊗ₜ[R] Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk _ (s • MvPolynomial.map (algebraMap R S) p) := by
  rw [polynomialQuotientTensorEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul, Ideal.quotientEquivAlg_mk,
    MvPolynomial.algebraTensorAlgEquiv_tmul]

end PolynomialQuotientBaseChange

def seedBaseToField : SeedBase →+* PfaffianField :=
  (algebraMap PfaffianPoly PfaffianField).comp (MvPolynomial.map (Int.castRingHom ℂ))

theorem seedBaseToField_injective : Function.Injective seedBaseToField :=
  (IsFractionRing.injective PfaffianPoly PfaffianField).comp
    (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective)

def seedLocalToField : SeedLocalRing →+* PfaffianField :=
  IsLocalization.lift (M := seedPrime.primeCompl) (g := seedBaseToField) (by
    intro s
    apply isUnit_iff_ne_zero.mpr
    intro hs
    have hz : s.val = 0 := seedBaseToField_injective (hs.trans (map_zero _).symm)
    exact s.property (hz ▸ Ideal.zero_mem seedPrime))

theorem seedLocalToField_algebraMap (a : SeedBase) :
    seedLocalToField (algebraMap SeedBase SeedLocalRing a) = seedBaseToField a :=
  IsLocalization.lift_eq _ a

instance localFieldAlgebra : Algebra SeedLocalRing PfaffianField := seedLocalToField.toAlgebra

theorem localParameters_toField (j : Fin 42) :
    seedLocalToField (localParameters j) = genericParameters j := by
  rw [localParameters, seedLocalToField_algebraMap]
  simp only [seedBaseToField, RingHom.comp_apply, MvPolynomial.map_X]
  rfl

theorem localB_toField :
    localB.map (MvPolynomial.map seedLocalToField) = familyB genericParameters := by
  rw [localB, map_familyB]
  simp only [localParameters_toField]

theorem localQ_toField :
    MvPolynomial.map seedLocalToField localQ = familyQ genericParameters := by
  rw [localQ, map_familyQ]
  simp only [localParameters_toField]

theorem curveIdeal_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (B : Matrix (Fin 5) (Fin 5) R) (q : R) :
    (curveIdeal B q).map f = curveIdeal (B.map f) (f q) := by
  rw [curveIdeal, curveIdeal, Ideal.map_sup, surfaceIdeal, surfaceIdeal,
    Ideal.map_span, Ideal.map_span, Set.image_singleton]
  congr 2
  ext y
  constructor
  · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, pf5_map f B i⟩
  · rintro ⟨i, rfl⟩
    exact ⟨pf5 B i, ⟨i, rfl⟩, (pf5_map f B i).symm⟩

theorem localCurveIdeal_toField :
    (curveIdeal localB localQ).map (MvPolynomial.map seedLocalToField) = genericCurveIdeal := by
  rw [curveIdeal_map, localB_toField, localQ_toField]
  rfl

def localAffineDirectIdeal : Ideal (MvPolynomial (Fin 6) SeedLocalRing) :=
  curveIdeal localB localQ ⊔ Ideal.span {QcrSeedTrace.ell1 - 1}

abbrev LocalCurveAffineDirect := MvPolynomial (Fin 6) SeedLocalRing ⧸ localAffineDirectIdeal

theorem localAffineIdeal_eq_map :
    Ideal.map (algebraMap LocalParameterRing LocalCurve) (affineParameterIdeal SeedLocalRing) =
      Ideal.map localCurveMap.toRingHom (Ideal.span {QcrSeedTrace.ell1 - 1}) := by
  rw [localAffineIdeal_eq, Ideal.map_span, Set.image_singleton, map_sub, map_one]
  rfl

def localAffineDirectEquiv : LocalCurveAffine0 ≃ₐ[SeedLocalRing] LocalCurveAffineDirect :=
  (Ideal.quotientEquivAlgOfEq SeedLocalRing localAffineIdeal_eq_map).trans
    (DoubleQuot.quotQuotEquivQuotSupₐ SeedLocalRing (curveIdeal localB localQ)
      (Ideal.span {QcrSeedTrace.ell1 - 1}))

theorem localAffineDirectEquiv_mk (p : MvPolynomial (Fin 6) SeedLocalRing) :
    localAffineDirectEquiv (Ideal.Quotient.mk _ (localCurveMap p)) =
      Ideal.Quotient.mk localAffineDirectIdeal p := rfl

theorem localAffineDirectIdeal_toField :
    localAffineDirectIdeal.map (MvPolynomial.map (algebraMap SeedLocalRing PfaffianField)) =
      curveAffineIdeal 1 := by
  change localAffineDirectIdeal.map (MvPolynomial.map seedLocalToField) = _
  rw [localAffineDirectIdeal, Ideal.map_sup, localCurveIdeal_toField,
    Ideal.map_span, Set.image_singleton, map_sub, map_one]
  simp only [QcrSeedTrace.ell1, map_add, MvPolynomial.map_X]
  rfl

/-- Coefficient extension identifies the local affine chart with the existing generic chart. -/
def localAffineGenericTensorEquiv :
    PfaffianField ⊗[SeedLocalRing] LocalCurveAffine0 ≃ₐ[PfaffianField] curveAffineRing1 :=
  ((Algebra.TensorProduct.congr (AlgEquiv.refl : PfaffianField ≃ₐ[PfaffianField] PfaffianField)
    localAffineDirectEquiv).trans
      (polynomialQuotientTensorEquiv SeedLocalRing PfaffianField (Fin 6) localAffineDirectIdeal)).trans
    (Ideal.quotientEquivAlgOfEq PfaffianField localAffineDirectIdeal_toField)

theorem localAffineGenericTensorEquiv_tmul_mk (c : PfaffianField)
    (p : MvPolynomial (Fin 6) SeedLocalRing) :
    localAffineGenericTensorEquiv (c ⊗ₜ[SeedLocalRing] Ideal.Quotient.mk _ (localCurveMap p)) =
      curveAffineQuotient 1 (c • MvPolynomial.map seedLocalToField p) := by
  rw [localAffineGenericTensorEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  simp only [AlgEquiv.toAlgHom_apply, AlgEquiv.coe_refl, id_eq]
  rw [localAffineDirectEquiv_mk, polynomialQuotientTensorEquiv_tmul_mk]
  rfl

def localAffineToGeneric : LocalCurveAffine0 →ₐ[SeedLocalRing] curveAffineRing1 :=
  (localAffineGenericTensorEquiv.toAlgHom.restrictScalars SeedLocalRing).comp
    Algebra.TensorProduct.includeRight

theorem localAffineToGeneric_mk (p : MvPolynomial (Fin 6) SeedLocalRing) :
    localAffineToGeneric (Ideal.Quotient.mk _ (localCurveMap p)) =
      curveAffineQuotient 1 (MvPolynomial.map seedLocalToField p) := by
  change localAffineGenericTensorEquiv
    ((1 : PfaffianField) ⊗ₜ[SeedLocalRing] Ideal.Quotient.mk _ (localCurveMap p)) = _
  rw [localAffineGenericTensorEquiv_tmul_mk, one_smul]

theorem localAffineToGeneric_isBaseChange :
    IsBaseChange PfaffianField localAffineToGeneric.toLinearMap :=
  IsBaseChange.of_equiv localAffineGenericTensorEquiv.toLinearEquiv (fun _ ↦ rfl)

instance localFieldPolynomialAlgebra :
    Algebra (Polynomial SeedLocalRing) (Polynomial PfaffianField) :=
  Polynomial.algebra SeedLocalRing PfaffianField

instance localPolynomialGenericAlgebra : Algebra (Polynomial SeedLocalRing) curveAffineRing1 :=
  @RingHom.toAlgebra (Polynomial SeedLocalRing) curveAffineRing1 inferInstance inferInstance
    ((algebraMap (Polynomial PfaffianField) curveAffineRing1).comp
      (Polynomial.mapRingHom seedLocalToField))

instance localPolynomialGenericTower :
    IsScalarTower (Polynomial SeedLocalRing) (Polynomial PfaffianField) curveAffineRing1 :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance localAffinePolynomialTower :
    IsScalarTower SeedLocalRing (Polynomial SeedLocalRing) LocalCurveAffine0 :=
  IsScalarTower.of_algebraMap_eq fun c ↦ (localAffine_algebraMap_C c).symm

theorem localAffineToGeneric_poly_commutes (p : Polynomial SeedLocalRing) :
    localAffineToGeneric (algebraMap (Polynomial SeedLocalRing) LocalCurveAffine0 p) =
      algebraMap (Polynomial SeedLocalRing) curveAffineRing1 p := by
  have h : localAffineToGeneric.toRingHom.comp
      (algebraMap (Polynomial SeedLocalRing) LocalCurveAffine0) =
      algebraMap (Polynomial SeedLocalRing) curveAffineRing1 := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        localAffine_algebraMap_C, localAffineToGeneric_mk, MvPolynomial.map_C]
      change curveAffineQuotient 1 (MvPolynomial.C (seedLocalToField c)) =
        curveProjectionAlgebra1 (Polynomial.map seedLocalToField (Polynomial.C c))
      rw [Polynomial.map_C, curveProjectionAlgebra1, Polynomial.aeval_C]
      rfl
    · change localAffineToGeneric
        (algebraMap (Polynomial SeedLocalRing) LocalCurveAffine0 Polynomial.X) =
        curveProjectionAlgebra1 (Polynomial.map seedLocalToField Polynomial.X)
      rw [localAffine_algebraMap_X, Polynomial.map_X, curveProjectionAlgebra1, Polynomial.aeval_X]
      change localAffineToGeneric (Ideal.Quotient.mk _ (localCurveMap QcrSeedTrace.ell0)) = _
      rw [localAffineToGeneric_mk]
      simp only [QcrSeedTrace.ell0, map_add, MvPolynomial.map_X]
      rfl
  exact DFunLike.congr_fun h p

def localAffineGenericSpecialization :
    LocalCurveAffine0 →ₐ[Polynomial SeedLocalRing] curveAffineRing1 where
  __ := localAffineToGeneric.toRingHom
  commutes' := localAffineToGeneric_poly_commutes

instance localAffineGenericAlgebra : Algebra LocalCurveAffine0 curveAffineRing1 :=
  @RingHom.toAlgebra LocalCurveAffine0 curveAffineRing1 inferInstance inferInstance
    localAffineToGeneric.toRingHom

instance localAffineGenericTower : IsScalarTower SeedLocalRing LocalCurveAffine0 curveAffineRing1 :=
  IsScalarTower.of_algebraMap_eq fun c ↦ (localAffineToGeneric.commutes c).symm

instance localPolynomialAffineGenericTower :
    IsScalarTower (Polynomial SeedLocalRing) LocalCurveAffine0 curveAffineRing1 :=
  IsScalarTower.of_algebraMap_eq fun p ↦ (localAffineToGeneric_poly_commutes p).symm

instance localFieldPolynomialGenericTower :
    IsScalarTower SeedLocalRing (Polynomial PfaffianField) curveAffineRing1 :=
  IsScalarTower.to₁₃₄ SeedLocalRing PfaffianField (Polynomial PfaffianField) curveAffineRing1

instance localGenericCoefficientPushout :
    Algebra.IsPushout SeedLocalRing PfaffianField LocalCurveAffine0 curveAffineRing1 :=
  ⟨localAffineToGeneric_isBaseChange⟩

/-- Generic specialization is also base change over the projection polynomial ring. -/
theorem localAffineGenericSpecialization_isBaseChange :
    IsBaseChange (Polynomial PfaffianField) localAffineGenericSpecialization.toLinearMap := by
  have : Algebra.IsPushout SeedLocalRing LocalCurveAffine0 PfaffianField curveAffineRing1 :=
    Algebra.IsPushout.symm inferInstance
  have h := (Algebra.IsPushout.comp_iff SeedLocalRing (Polynomial SeedLocalRing) PfaffianField
    (Polynomial PfaffianField) (T := LocalCurveAffine0) (T' := curveAffineRing1)).mp this
  exact (Algebra.IsPushout.symm h).out

/-- The chosen rank-eighty basis on the existing generic affine chart. -/
def genericAffineBasis : Module.Basis ArtinianBasisIndex (Polynomial PfaffianField) curveAffineRing1 :=
  localAffineGenericSpecialization_isBaseChange.basis localAffineBasis

theorem genericAffineBasis_apply (i : ArtinianBasisIndex) :
    genericAffineBasis i = curveAffineQuotient 1
      (MvPolynomial.map seedLocalToField (localBasisPolynomial i)) := by
  rw [genericAffineBasis, IsBaseChange.basis_apply, localAffineBasis_apply]
  exact localAffineToGeneric_mk _

instance genericAffine_free : Module.Free (Polynomial PfaffianField) curveAffineRing1 :=
  Module.Free.of_basis genericAffineBasis

theorem genericAffine_finrank :
    Module.finrank (Polynomial PfaffianField) curveAffineRing1 = 80 := by
  rw [Module.finrank_eq_card_basis genericAffineBasis, artinianBasisIndex_card]

theorem localAffine_trace_toGeneric (a : LocalCurveAffine0) :
    Algebra.trace (Polynomial PfaffianField) curveAffineRing1 (localAffineGenericSpecialization a) =
      Polynomial.map seedLocalToField (Algebra.trace (Polynomial SeedLocalRing) LocalCurveAffine0 a) := by
  exact @algebra_trace_eq_of_baseChange
    (Polynomial SeedLocalRing) (Polynomial PfaffianField) LocalCurveAffine0 curveAffineRing1
    inferInstance inferInstance inferInstance inferInstance
    localFieldPolynomialAlgebra localAffinePolynomialAlgebra localPolynomialGenericAlgebra
    inferInstance localPolynomialGenericTower localAffine_free localAffine_finite
    localAffineGenericSpecialization localAffineGenericSpecialization_isBaseChange a

/-- A degree-six projective boundary used to distinguish scalar trace from differential trace. -/
def seedRawTraceBoundary : seedGradedPieces.piece 24 :=
  ⟨seedEll0 ^ 8 * seedEll1 ^ 16, by
    change seedEll0 ^ 8 * seedEll1 ^ 16 ∈ seedCurveGrading 24
    convert SetLike.mul_mem_graded (SetLike.pow_mem_graded 8 seedEll0_mem)
        (SetLike.pow_mem_graded 16 seedEll1_mem) using 1⟩

theorem seedRawTraceBoundary_class_zero :
    projTwoOpenClass seedGradedPieces 6 8 seedRawTraceBoundary = 0 := by
  apply not_ne_iff.mp
  intro h
  apply (projTwoOpenH1_injective_of_regular seedGradedPieces seedRegularPair 6 8
    seedRawTraceBoundary).mp h
  exact mem_twoPowerIdeal.mpr ⟨0, seedEll0 ^ 8 * seedEll1 ^ 7, by
    change seedEll0 ^ 8 * seedEll1 ^ 16 = _
    ring⟩

/-- The scalar trace-residue expression at denominator exponent nine. -/
def seedRawLevel8Trace (q : seedGradedPieces.piece 24) : SeedField :=
  laurentPolyRes SeedField
    ((Algebra.trace (Polynomial SeedField) SeedCurveAffine0 (seedAffineMap q.val)).toLaurent *
      LaurentPolynomial.T (-9))

theorem seedRawLevel8Trace_boundary : seedRawLevel8Trace seedRawTraceBoundary = 80 := by
  have hq : seedAffineMap seedRawTraceBoundary.val =
      algebraMap (Polynomial SeedField) SeedCurveAffine0 (Polynomial.X ^ 8) := by
    change seedAffineMap (seedEll0 ^ 8 * seedEll1 ^ 16) = _
    rw [map_mul, map_pow, map_pow, seedAffine_ell1, one_pow, mul_one,
      map_pow, seedAffine_algebraMap_X]
  rw [seedRawLevel8Trace, hq, Algebra.trace_algebraMap, seedAffine_finrank]
  simp only [nsmul_eq_mul, map_mul, map_natCast, map_pow, Polynomial.toLaurent_X,
    LaurentPolynomial.T_pow]
  norm_num only [Int.reduceMul, mul_assoc, ← LaurentPolynomial.T_add, Int.reduceAdd]
  change ((80 : LaurentPolynomial SeedField) * LaurentPolynomial.T (-1)).coeff (-1) = 80
  rw [show (80 : LaurentPolynomial SeedField) = LaurentPolynomial.C (80 : SeedField) from
      (map_natCast LaurentPolynomial.C 80).symm,
    ← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_eq_same

/-- Raw scalar trace-residue cannot be the functional on the projective degree-six quotient. -/
theorem seedRawLevel8Trace_does_not_descend :
    ¬ ∃ τ : ProjTwoOpenH1 seedGradedPieces 6 →ₗ[SeedField] SeedField,
      ∀ q : seedGradedPieces.piece 24,
        τ (projTwoOpenClass seedGradedPieces 6 8 q) = seedRawLevel8Trace q := by
  rintro ⟨τ, hτ⟩
  have h := hτ seedRawTraceBoundary
  rw [seedRawTraceBoundary_class_zero, map_zero, seedRawLevel8Trace_boundary] at h
  exact deg80_ne_zero_mod109 h.symm

section PrimitiveDescent

/-- A polynomial quotient by a primitive polynomial descends through any field embedding
of a GCD domain, even when the target field is larger than its fraction field. -/
theorem primitive_polynomial_quotient_lifts
    {R F : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field F]
    (f : R →+* F) (hf : Function.Injective f) (P Q : Polynomial R)
    (hQ : Q.IsPrimitive) (H : Polynomial F)
    (h : Polynomial.map f Q * H = Polynomial.map f P) :
    ∃ H₀ : Polynomial R, Polynomial.map f H₀ = H := by
  let g : FractionRing R →+* F := IsFractionRing.lift hf
  have hg : g.comp (algebraMap R (FractionRing R)) = f :=
    RingHom.ext (IsFractionRing.lift_algebraMap hf)
  have hd : Polynomial.map (algebraMap R (FractionRing R)) Q ∣
      Polynomial.map (algebraMap R (FractionRing R)) P := by
    apply (Polynomial.map_dvd_map' g).mp
    simpa only [Polynomial.map_map, hg] using (show Polynomial.map f Q ∣
      Polynomial.map f P from ⟨H, h.symm⟩)
  obtain ⟨H₀, hH₀⟩ := hQ.dvd_of_fraction_map_dvd_fraction_map hd
  refine ⟨H₀, ?_⟩
  apply mul_left_cancel₀ ((Polynomial.map_ne_zero_iff hf).mpr hQ.ne_zero)
  rw [← Polynomial.map_mul, ← hH₀, h]

instance seedLocal_uniqueFactorization : UniqueFactorizationMonoid SeedLocalRing :=
  UniqueFactorizationMonoid.of_isLocalization seedPrime.primeCompl SeedLocalRing

theorem seedLocalToField_injective : Function.Injective seedLocalToField := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq seedPrime.primeCompl
    seedLocalToField).mpr
  intro a b
  rw [seedLocalToField_algebraMap, seedLocalToField_algebraMap]
  constructor
  · intro h
    simpa only [seedLocalToField_algebraMap] using congrArg seedLocalToField h
  · intro h
    exact congrArg (algebraMap SeedBase SeedLocalRing) (seedBaseToField_injective h)

/-- Nonzero reduction of a coefficient is precisely the unit condition in the seed-local ring. -/
theorem seedLocalEval_ne_zero_iff_isUnit (a : SeedLocalRing) :
    seedLocalEval a ≠ 0 ↔ IsUnit a := by
  change seedResidueEquiv (IsLocalRing.residue SeedLocalRing a) ≠ 0 ↔ _
  rw [EmbeddingLike.map_ne_zero_iff, IsLocalRing.residue_ne_zero_iff_isUnit]

/-- A polynomial surviving seed specialization is primitive over the local coefficient ring. -/
theorem seedPrimitive_of_map_ne_zero (Q : Polynomial SeedLocalRing)
    (hQ : Polynomial.map seedLocalEval Q ≠ 0) : Q.IsPrimitive := by
  rintro r ⟨q, hq⟩
  apply (seedLocalEval_ne_zero_iff_isUnit r).mp
  intro hr
  apply hQ
  rw [hq, Polynomial.map_mul, Polynomial.map_C, hr, Polynomial.C_0, zero_mul]

/-- Gauss descent for the exact seed-local and characteristic-zero coefficient rings. -/
theorem seedLocal_polynomial_quotient_lifts (P Q : Polynomial SeedLocalRing)
    (hQ : Polynomial.map seedLocalEval Q ≠ 0) (H : Polynomial PfaffianField)
    (h : Polynomial.map seedLocalToField Q * H = Polynomial.map seedLocalToField P) :
    ∃ H₀ : Polynomial SeedLocalRing, Polynomial.map seedLocalToField H₀ = H :=
  primitive_polynomial_quotient_lifts seedLocalToField seedLocalToField_injective P Q
    (seedPrimitive_of_map_ne_zero Q hQ) H h

end PrimitiveDescent

section ReciprocalFiberMap

/-- The second affine chart maps into the frozen generic fiber through the overlap. -/
def curveAffine1ToFiber : curveAffineRing1 →+* curveFiberAlgebra :=
  curveOverlapToFiberRing.comp curveOverlapChart1Map

theorem curveAffine0ToFiber_coordinate :
    curveAffine0ToFiber curveAffineCoordinate0 =
      algebraMap (RatFunc PfaffianField) curveFiberAlgebra
        (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X) := by
  rw [show curveAffineCoordinate0 =
    algebraMap (Polynomial PfaffianField) curveAffineRing0 Polynomial.X from
      (Polynomial.aeval_X curveAffineCoordinate0).symm]
  exact (IsScalarTower.algebraMap_apply (Polynomial PfaffianField)
    curveAffineRing0 curveFiberAlgebra Polynomial.X).symm.trans
      (IsScalarTower.algebraMap_apply (Polynomial PfaffianField)
        (RatFunc PfaffianField) curveFiberAlgebra Polynomial.X)

theorem curveAffine1ToFiber_constant (c : PfaffianField) :
    curveAffine1ToFiber (algebraMap PfaffianField curveAffineRing1 c) =
      algebraMap (RatFunc PfaffianField) curveFiberAlgebra
        (algebraMap PfaffianField (RatFunc PfaffianField) c) := by
  change curveOverlapToFiberRing
    (curveOverlapEquiv.symm (algebraMap PfaffianField curveOverlapRing1 c)) = _
  rw [AlgEquiv.commutes]
  change curveOverlapToFiberRing
    (curveOverlapMap0 (algebraMap PfaffianField curveAffineRing0 c)) = _
  rw [curveOverlapToFiberRing_map0]
  have hc : algebraMap PfaffianField curveAffineRing0 c =
      algebraMap (Polynomial PfaffianField) curveAffineRing0 (Polynomial.C c) :=
    (Polynomial.aeval_C curveAffineCoordinate0 c).symm
  rw [hc]
  exact (IsScalarTower.algebraMap_apply (Polynomial PfaffianField)
    curveAffineRing0 curveFiberAlgebra (Polynomial.C c)).symm.trans
      (IsScalarTower.algebraMap_apply (Polynomial PfaffianField)
        (RatFunc PfaffianField) curveFiberAlgebra (Polynomial.C c))

theorem curveAffine1ToFiber_coordinate :
    curveAffine1ToFiber curveAffineCoordinate1 =
      algebraMap (RatFunc PfaffianField) curveFiberAlgebra
        (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X)⁻¹ := by
  have hi : curveOverlapChart1Map curveAffineCoordinate1 =
      IsLocalization.Away.invSelf (S := curveOverlapRing) curveAffineCoordinate0 :=
    (curveOverlapTransition_base 0 curveAffineCoordinate1).trans
      (curveOverlapChartMap_coordinate 0)
  have hm := congrArg curveOverlapToFiberRing
    (IsLocalization.Away.mul_invSelf (S := curveOverlapRing) curveAffineCoordinate0)
  change curveOverlapToFiberRing
    (curveOverlapMap0 curveAffineCoordinate0 *
      IsLocalization.Away.invSelf (S := curveOverlapRing) curveAffineCoordinate0) =
      curveOverlapToFiberRing 1 at hm
  rw [map_mul, map_one, curveOverlapToFiberRing_map0, curveAffine0ToFiber_coordinate] at hm
  have hx : algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X ≠ 0 := by
    intro h
    exact Polynomial.X_ne_zero ((IsFractionRing.injective
      (Polynomial PfaffianField) (RatFunc PfaffianField)) (h.trans (map_zero _).symm))
  have hr :
      algebraMap (RatFunc PfaffianField) curveFiberAlgebra
          (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X)⁻¹ *
        algebraMap (RatFunc PfaffianField) curveFiberAlgebra
          (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X) = 1 := by
    rw [← map_mul]
    exact (congrArg (algebraMap (RatFunc PfaffianField) curveFiberAlgebra)
      (@inv_mul_cancel₀ (RatFunc PfaffianField) inferInstance
        (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X) hx)).trans
      (map_one _)
  calc
    _ = 1 * curveAffine1ToFiber curveAffineCoordinate1 := (one_mul _).symm
    _ = _ := by
      rw [← hr, mul_assoc]
      change _ * (_ * curveOverlapToFiberRing (curveOverlapChart1Map curveAffineCoordinate1)) = _
      rw [hi, hm, mul_one]

/-- The parameter map into the frozen fiber is exactly the reciprocal-field embedding. -/
theorem curveAffine1ToFiber_polynomial (P : Polynomial PfaffianField) :
    curveAffine1ToFiber (algebraMap (Polynomial PfaffianField) curveAffineRing1 P) =
      algebraMap (RatFunc PfaffianField) curveFiberAlgebra
        (ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P)) := by
  have h : curveAffine1ToFiber.comp
      (algebraMap (Polynomial PfaffianField) curveAffineRing1) =
      (algebraMap (RatFunc PfaffianField) curveFiberAlgebra).comp
        (ratFuncInv.toRingHom.comp
          (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField))) := by
    apply Polynomial.ringHom_ext
    · intro c
      change curveAffine1ToFiber (Polynomial.aeval curveAffineCoordinate1 (Polynomial.C c)) =
        algebraMap (RatFunc PfaffianField) curveFiberAlgebra
          (ratFuncInv (algebraMap PfaffianField (RatFunc PfaffianField) c))
      rw [Polynomial.aeval_C, ratFuncInv.commutes]
      exact curveAffine1ToFiber_constant c
    · change curveAffine1ToFiber (Polynomial.aeval curveAffineCoordinate1 Polynomial.X) =
        algebraMap (RatFunc PfaffianField) curveFiberAlgebra
          (ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X))
      rw [Polynomial.aeval_X, ratFuncInv_X]
      exact curveAffine1ToFiber_coordinate
  exact DFunLike.congr_fun h P

/-- The actual map from the seed-local affine chart into the frozen generic fiber. -/
def localAffineToFiber : LocalCurveAffine0 →+* curveFiberAlgebra :=
  curveAffine1ToFiber.comp localAffineToGeneric.toRingHom

theorem localAffineToFiber_polynomial (P : Polynomial SeedLocalRing) :
    localAffineToFiber (algebraMap (Polynomial SeedLocalRing) LocalCurveAffine0 P) =
      algebraMap (RatFunc PfaffianField) curveFiberAlgebra
        (ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField)
          (Polynomial.map seedLocalToField P))) := by
  change curveAffine1ToFiber (localAffineToGeneric
    (algebraMap (Polynomial SeedLocalRing) LocalCurveAffine0 P)) = _
  rw [localAffineToGeneric_poly_commutes]
  exact curveAffine1ToFiber_polynomial _

end ReciprocalFiberMap

section SeedRationalLocalization

/-- Denominators whose polynomial reduction at the seed is nonzero. -/
def seedRationalDenominators : Submonoid (Polynomial SeedLocalRing) :=
  (nonZeroDivisors (Polynomial SeedField)).comap (Polynomial.mapRingHom seedLocalEval)

theorem mem_seedRationalDenominators (Q : Polynomial SeedLocalRing) :
    Q ∈ seedRationalDenominators ↔ Polynomial.map seedLocalEval Q ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero

/-- The rational parameter ring that retains specialization at the seed. -/
def SeedRationalRing := Localization seedRationalDenominators

instance : CommRing SeedRationalRing :=
  inferInstanceAs (CommRing (Localization seedRationalDenominators))

instance : Algebra (Polynomial SeedLocalRing) SeedRationalRing :=
  inferInstanceAs (Algebra (Polynomial SeedLocalRing) (Localization seedRationalDenominators))

instance : IsLocalization seedRationalDenominators SeedRationalRing :=
  inferInstanceAs (IsLocalization seedRationalDenominators
    (Localization seedRationalDenominators))

def localPolynomialToRat : Polynomial SeedLocalRing →+* RatFunc PfaffianField :=
  (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField)).comp
    (Polynomial.mapRingHom seedLocalToField)

def localPolynomialToSeedRat : Polynomial SeedLocalRing →+* RatFunc SeedField :=
  (algebraMap (Polynomial SeedField) (RatFunc SeedField)).comp
    (Polynomial.mapRingHom seedLocalEval)

theorem localPolynomialToRat_injective : Function.Injective localPolynomialToRat :=
  (IsFractionRing.injective (Polynomial PfaffianField) (RatFunc PfaffianField)).comp
    (Polynomial.map_injective seedLocalToField seedLocalToField_injective)

/-- Generic specialization of the seed-preserving rational ring. -/
def seedRationalToGeneric : SeedRationalRing →+* RatFunc PfaffianField :=
  IsLocalization.lift (M := seedRationalDenominators) (g := localPolynomialToRat) (by
    intro Q
    refine IsUnit.mk0 (G₀ := RatFunc PfaffianField) _ ?_
    intro h
    have hQ : Q.val = 0 := localPolynomialToRat_injective (h.trans (map_zero _).symm)
    exact (mem_seedRationalDenominators Q.val).mp Q.property
      (hQ ▸ Polynomial.map_zero seedLocalEval))

/-- Seed specialization to the rational function field exists for every allowed denominator. -/
def seedRationalToSeed : SeedRationalRing →+* RatFunc SeedField :=
  IsLocalization.lift (M := seedRationalDenominators) (g := localPolynomialToSeedRat) (by
    intro Q
    refine IsUnit.mk0 (G₀ := RatFunc SeedField) _ ?_
    intro h
    apply (mem_seedRationalDenominators Q.val).mp Q.property
    exact (IsFractionRing.injective (Polynomial SeedField) (RatFunc SeedField))
      (h.trans (map_zero _).symm))

instance : Nontrivial SeedRationalRing := seedRationalToSeed.domain_nontrivial

theorem seedRationalToGeneric_algebraMap (P : Polynomial SeedLocalRing) :
    seedRationalToGeneric (algebraMap (Polynomial SeedLocalRing) SeedRationalRing P) =
      localPolynomialToRat P := IsLocalization.lift_eq _ P

theorem seedRationalToSeed_algebraMap (P : Polynomial SeedLocalRing) :
    seedRationalToSeed (algebraMap (Polynomial SeedLocalRing) SeedRationalRing P) =
      localPolynomialToSeedRat P := IsLocalization.lift_eq _ P

theorem seedRationalToGeneric_injective : Function.Injective seedRationalToGeneric := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq seedRationalDenominators
    seedRationalToGeneric).mpr
  intro P Q
  constructor
  · exact congrArg seedRationalToGeneric
  · intro h
    rw [seedRationalToGeneric_algebraMap, seedRationalToGeneric_algebraMap] at h
    exact congrArg (algebraMap (Polynomial SeedLocalRing) SeedRationalRing)
      (localPolynomialToRat_injective h)

/-- Polynomiality in the generic fiber descends to an actual integral polynomial. -/
theorem seedRational_polynomial_lifts (a : SeedRationalRing) (H : Polynomial PfaffianField)
    (h : seedRationalToGeneric a =
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) H) :
    ∃ H₀ : Polynomial SeedLocalRing,
      algebraMap (Polynomial SeedLocalRing) SeedRationalRing H₀ = a ∧
      Polynomial.map seedLocalToField H₀ = H := by
  obtain ⟨⟨P, Q⟩, hPQ⟩ := IsLocalization.surj seedRationalDenominators a
  have he := congrArg seedRationalToGeneric hPQ
  rw [map_mul, seedRationalToGeneric_algebraMap, seedRationalToGeneric_algebraMap, h] at he
  have hprod : Polynomial.map seedLocalToField Q.val * H =
      Polynomial.map seedLocalToField P := by
    apply IsFractionRing.injective (Polynomial PfaffianField) (RatFunc PfaffianField)
    rw [map_mul, mul_comm]
    exact he
  obtain ⟨H₀, hH₀⟩ := seedLocal_polynomial_quotient_lifts P Q.val
    ((mem_seedRationalDenominators Q.val).mp Q.property) H hprod
  refine ⟨H₀, seedRationalToGeneric_injective ?_, hH₀⟩
  rw [seedRationalToGeneric_algebraMap, h]
  exact congrArg (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField)) hH₀

/-- The descended polynomial gives the seed rational function by ordinary coefficient reduction. -/
theorem seedRational_polynomial_specialization (a : SeedRationalRing)
    (H : Polynomial PfaffianField)
    (h : seedRationalToGeneric a =
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) H) :
    ∃ H₀ : Polynomial SeedLocalRing,
      Polynomial.map seedLocalToField H₀ = H ∧
      seedRationalToSeed a = algebraMap (Polynomial SeedField) (RatFunc SeedField)
        (Polynomial.map seedLocalEval H₀) := by
  obtain ⟨H₀, hH₀, hmap⟩ := seedRational_polynomial_lifts a H h
  exact ⟨H₀, hmap, hH₀ ▸ seedRationalToSeed_algebraMap H₀⟩

end SeedRationalLocalization

section RationalCurveAndDiscriminant

/-- The finite free affine curve over the seed-preserving rational parameter ring. -/
abbrev SeedRationalCurve := SeedRationalRing ⊗[Polynomial SeedLocalRing] LocalCurveAffine0

def seedRationalCurveBasis :
    Module.Basis ArtinianBasisIndex SeedRationalRing SeedRationalCurve :=
  localAffineBasis.baseChange SeedRationalRing

instance seedRationalCurve_free : Module.Free SeedRationalRing SeedRationalCurve :=
  Module.Free.of_basis seedRationalCurveBasis

instance seedRationalCurve_finite : Module.Finite SeedRationalRing SeedRationalCurve :=
  Module.Finite.of_basis seedRationalCurveBasis

theorem seedRationalCurve_finrank : Module.finrank SeedRationalRing SeedRationalCurve = 80 := by
  rw [Module.finrank_eq_card_basis seedRationalCurveBasis, artinianBasisIndex_card]

/-- Localization of the affine multiplication trace is ordinary finite-free base change. -/
theorem seedRationalCurve_trace_local (a : LocalCurveAffine0) :
    Algebra.trace SeedRationalRing SeedRationalCurve
      (1 ⊗ₜ[Polynomial SeedLocalRing] a) =
    algebraMap (Polynomial SeedLocalRing) SeedRationalRing
      (Algebra.trace (Polynomial SeedLocalRing) LocalCurveAffine0 a) :=
  @algebra_trace_eq_of_baseChange
    (Polynomial SeedLocalRing) SeedRationalRing LocalCurveAffine0 SeedRationalCurve
    inferInstance inferInstance inferInstance inferInstance
    inferInstance localAffinePolynomialAlgebra inferInstance inferInstance inferInstance
    localAffine_free localAffine_finite Algebra.TensorProduct.includeRight
    (TensorProduct.isBaseChange (Polynomial SeedLocalRing) LocalCurveAffine0 SeedRationalRing) a

/-- Trace-pairing matrices commute with a certified finite-free base change. -/
theorem traceMatrix_eq_of_baseChange
    {R S A B ι : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    [Module.Free R A] [Module.Finite R A]
    (φ : A →ₐ[R] B) (hφ : IsBaseChange S φ.toLinearMap)
    (b : ι → A) (c : ι → B) (hc : ∀ i, c i = φ (b i)) :
    Algebra.traceMatrix S c = (Algebra.traceMatrix R b).map (algebraMap R S) := by
  ext i j
  change Algebra.trace S B (c i * c j) = algebraMap R S (Algebra.trace R A (b i * b j))
  rw [hc i, hc j, ← map_mul]
  exact algebra_trace_eq_of_baseChange φ hφ (b i * b j)

/-- The trace discriminant for the chosen integral affine basis. -/
def localProjectionDiscriminant : Polynomial SeedLocalRing := by
  classical
  exact (Algebra.traceMatrix (Polynomial SeedLocalRing) localAffineBasis).det

/-- The trace discriminant for the matching basis on the seed affine chart. -/
def seedProjectionDiscriminant : Polynomial SeedField := by
  classical
  exact (Algebra.traceMatrix (Polynomial SeedField) seedAffineBasis).det

theorem localProjectionTraceMatrix_specialize :
    Algebra.traceMatrix (Polynomial SeedField) seedAffineBasis =
      (Algebra.traceMatrix (Polynomial SeedLocalRing) localAffineBasis).map
        (Polynomial.mapRingHom seedLocalEval) := by
  exact @traceMatrix_eq_of_baseChange
    (Polynomial SeedLocalRing) (Polynomial SeedField) LocalCurveAffine0 SeedCurveAffine0
    ArtinianBasisIndex inferInstance inferInstance inferInstance inferInstance
    polynomialSeedAlgebra localAffinePolynomialAlgebra localPolynomialSeedAffineAlgebra
    seedAffinePolynomialAlgebra localPolynomialSeedAffineTower localAffine_free localAffine_finite
    localAffineSpecialization localAffineSpecialization_isBaseChange localAffineBasis
    seedAffineBasis (fun i ↦ (localAffineToSeed_basis i).symm)

/-- Reduction of the integral discriminant is the actual seed trace discriminant. -/
theorem localProjectionDiscriminant_specialize :
    Polynomial.map seedLocalEval localProjectionDiscriminant = seedProjectionDiscriminant := by
  classical
  unfold localProjectionDiscriminant seedProjectionDiscriminant
  rw [localProjectionTraceMatrix_specialize]
  exact RingHom.map_det (Polynomial.mapRingHom seedLocalEval) _

/-- This is the precise nonvanishing obligation for inverting the projection discriminant
without losing the seed specialization. -/
theorem localProjectionDiscriminant_mem_iff :
    localProjectionDiscriminant ∈ seedRationalDenominators ↔ seedProjectionDiscriminant ≠ 0 := by
  rw [mem_seedRationalDenominators, localProjectionDiscriminant_specialize]

end RationalCurveAndDiscriminant

section SeedRationalCurveSpecialization

/-- A named copy of the seed function field with consistent scalar structures. -/
def SeedFunctionField := RatFunc SeedField

instance : Field SeedFunctionField := inferInstanceAs (Field (RatFunc SeedField))

instance : Algebra (Polynomial SeedField) SeedFunctionField :=
  inferInstanceAs (Algebra (Polynomial SeedField) (RatFunc SeedField))

instance : IsFractionRing (Polynomial SeedField) SeedFunctionField :=
  inferInstanceAs (IsFractionRing (Polynomial SeedField) (RatFunc SeedField))

instance localPolynomialSeedRationalAlgebra :
    Algebra (Polynomial SeedLocalRing) SeedFunctionField := localPolynomialToSeedRat.toAlgebra

instance seedRationalSeedAlgebra : Algebra SeedRationalRing SeedFunctionField :=
  seedRationalToSeed.toAlgebra

instance localPolynomialSeedRationalTower :
    IsScalarTower (Polynomial SeedLocalRing) (Polynomial SeedField) SeedFunctionField :=
  IsScalarTower.of_algebraMap_eq (R := Polynomial SeedLocalRing)
    (S := Polynomial SeedField) (A := SeedFunctionField) fun _ ↦ rfl

instance seedRationalSeedTower :
    IsScalarTower (Polynomial SeedLocalRing) SeedRationalRing SeedFunctionField :=
  IsScalarTower.of_algebraMap_eq fun P ↦ (seedRationalToSeed_algebraMap P).symm

/-- The rational fiber of the actual seed affine quotient. -/
def SeedGenericCurve := SeedFunctionField ⊗[Polynomial SeedField] SeedCurveAffine0

instance : CommRing SeedGenericCurve :=
  inferInstanceAs (CommRing (SeedFunctionField ⊗[Polynomial SeedField] SeedCurveAffine0))

instance : Algebra (Polynomial SeedField) SeedGenericCurve :=
  inferInstanceAs (Algebra (Polynomial SeedField)
    (SeedFunctionField ⊗[Polynomial SeedField] SeedCurveAffine0))

instance : Algebra SeedFunctionField SeedGenericCurve :=
  inferInstanceAs (Algebra SeedFunctionField
    (SeedFunctionField ⊗[Polynomial SeedField] SeedCurveAffine0))

instance : IsScalarTower (Polynomial SeedField) SeedFunctionField SeedGenericCurve :=
  inferInstanceAs (IsScalarTower (Polynomial SeedField) SeedFunctionField
    (SeedFunctionField ⊗[Polynomial SeedField] SeedCurveAffine0))

instance localPolynomialSeedGenericAlgebra : Algebra (Polynomial SeedLocalRing) SeedGenericCurve :=
  ((algebraMap SeedFunctionField SeedGenericCurve).comp localPolynomialToSeedRat).toAlgebra

instance seedRationalSeedGenericAlgebra : Algebra SeedRationalRing SeedGenericCurve :=
  ((algebraMap SeedFunctionField SeedGenericCurve).comp seedRationalToSeed).toAlgebra

instance localPolynomialSeedGenericRatTower :
    IsScalarTower (Polynomial SeedLocalRing) SeedFunctionField SeedGenericCurve :=
  IsScalarTower.of_algebraMap_eq (R := Polynomial SeedLocalRing)
    (S := SeedFunctionField) (A := SeedGenericCurve) fun _ ↦ rfl

instance seedRationalSeedGenericRatTower :
    IsScalarTower SeedRationalRing SeedFunctionField SeedGenericCurve :=
  IsScalarTower.of_algebraMap_eq (R := SeedRationalRing)
    (S := SeedFunctionField) (A := SeedGenericCurve) fun _ ↦ rfl

instance localPolynomialSeedGenericPolyTower :
    IsScalarTower (Polynomial SeedLocalRing) (Polynomial SeedField) SeedGenericCurve :=
  IsScalarTower.to₁₂₄ (Polynomial SeedLocalRing) (Polynomial SeedField)
    SeedFunctionField SeedGenericCurve

instance localPolynomialSeedGenericLocalTower :
    IsScalarTower (Polynomial SeedLocalRing) SeedRationalRing SeedGenericCurve :=
  IsScalarTower.to₁₂₄ (Polynomial SeedLocalRing) SeedRationalRing
    SeedFunctionField SeedGenericCurve

def seedAffineToGeneric : SeedCurveAffine0 →ₐ[Polynomial SeedField] SeedGenericCurve :=
  Algebra.TensorProduct.includeRight

def localAffineToSeedGeneric : LocalCurveAffine0 →ₐ[Polynomial SeedLocalRing] SeedGenericCurve :=
  (seedAffineToGeneric.restrictScalars (Polynomial SeedLocalRing)).comp
    localAffineSpecialization

def seedGenericCurveBasis : Module.Basis ArtinianBasisIndex SeedFunctionField SeedGenericCurve :=
  seedAffineBasis.baseChange SeedFunctionField

theorem seedGenericCurveBasis_apply (i : ArtinianBasisIndex) :
    seedGenericCurveBasis i = seedAffineToGeneric (seedAffineBasis i) := by
  change (seedAffineBasis.baseChange SeedFunctionField) i =
    (1 : SeedFunctionField) ⊗ₜ[Polynomial SeedField] (seedAffineBasis i)
  exact Module.Basis.baseChange_apply _ _ _

theorem localAffineToSeedGeneric_isBaseChange :
    IsBaseChange SeedFunctionField localAffineToSeedGeneric.toLinearMap := by
  have hmap : ∀ i, localAffineToSeedGeneric (localAffineBasis i) = seedGenericCurveBasis i := by
    intro i
    rw [seedGenericCurveBasis_apply]
    exact congrArg seedAffineToGeneric (localAffineToSeed_basis i)
  generalize hf : localAffineToSeedGeneric.toLinearMap = f
  apply isBaseChange_of_basis_map localAffineBasis seedGenericCurveBasis f
  intro i
  rw [← hf]
  exact hmap i

/-- Specialization from the integral rational curve to the actual seed rational fiber. -/
def seedRationalCurveToSeedGeneric : SeedRationalCurve →ₐ[SeedRationalRing] SeedGenericCurve :=
  AlgHom.liftEquiv (Polynomial SeedLocalRing) SeedRationalRing LocalCurveAffine0 SeedGenericCurve
    localAffineToSeedGeneric

theorem seedRationalCurveToSeedGeneric_isBaseChange :
    IsBaseChange SeedFunctionField seedRationalCurveToSeedGeneric.toLinearMap := by
  apply (TensorProduct.isBaseChange (Polynomial SeedLocalRing) LocalCurveAffine0
    SeedRationalRing).of_comp
  have h : (seedRationalCurveToSeedGeneric.toLinearMap.restrictScalars
      (Polynomial SeedLocalRing)).comp
        (TensorProduct.mk (Polynomial SeedLocalRing) SeedRationalRing LocalCurveAffine0 1) =
      localAffineToSeedGeneric.toLinearMap := by
    ext a
    change (1 : SeedRationalRing) • localAffineToSeedGeneric a = localAffineToSeedGeneric a
    exact one_smul _ _
  rw [h]
  exact localAffineToSeedGeneric_isBaseChange

/-- Differential ratios, once constructed over the integral rational curve, have
multiplication traces that specialize to the actual seed rational fiber. -/
theorem seedRationalCurve_trace_specialize (a : SeedRationalCurve) :
    Algebra.trace SeedFunctionField SeedGenericCurve (seedRationalCurveToSeedGeneric a) =
      seedRationalToSeed (Algebra.trace SeedRationalRing SeedRationalCurve a) :=
  @algebra_trace_eq_of_baseChange SeedRationalRing SeedFunctionField
    SeedRationalCurve SeedGenericCurve inferInstance inferInstance inferInstance inferInstance
    seedRationalSeedAlgebra inferInstance seedRationalSeedGenericAlgebra inferInstance
    seedRationalSeedGenericRatTower seedRationalCurve_free seedRationalCurve_finite
    seedRationalCurveToSeedGeneric seedRationalCurveToSeedGeneric_isBaseChange a

end SeedRationalCurveSpecialization

theorem localAffineToGeneric_basis (i : ArtinianBasisIndex) :
    localAffineGenericSpecialization (localAffineBasis i) = genericAffineBasis i := by
  rw [genericAffineBasis, IsBaseChange.basis_apply]
  rfl

section GenericRationalCurveSpecialization

/-- A named copy of the existing chart, retaining its projection algebra structure. -/
def GenericAffineCurve := curveAffineRing1

instance : CommRing GenericAffineCurve := inferInstanceAs (CommRing curveAffineRing1)

instance : Algebra (Polynomial PfaffianField) GenericAffineCurve :=
  @RingHom.toAlgebra (Polynomial PfaffianField) GenericAffineCurve inferInstance inferInstance
    curveProjectionAlgebra1.toRingHom

def genericAffineCurveEquiv : curveAffineRing1 ≃ₐ[Polynomial PfaffianField] GenericAffineCurve where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

instance localPolynomialGenericCurveAlgebra :
    Algebra (Polynomial SeedLocalRing) GenericAffineCurve :=
  ((algebraMap (Polynomial PfaffianField) GenericAffineCurve).comp
    (Polynomial.mapRingHom seedLocalToField)).toAlgebra

instance localPolynomialGenericCurveTower :
    IsScalarTower (Polynomial SeedLocalRing) (Polynomial PfaffianField) GenericAffineCurve :=
  IsScalarTower.of_algebraMap_eq (R := Polynomial SeedLocalRing)
    (S := Polynomial PfaffianField) (A := GenericAffineCurve) fun _ ↦ rfl

def genericAffineCurveBasis :
    Module.Basis ArtinianBasisIndex (Polynomial PfaffianField) GenericAffineCurve :=
  genericAffineBasis.map genericAffineCurveEquiv.toLinearEquiv

def localAffineToGenericCurve : LocalCurveAffine0 →ₐ[Polynomial SeedLocalRing] GenericAffineCurve :=
  (genericAffineCurveEquiv.restrictScalars (Polynomial SeedLocalRing)).toAlgHom.comp
    localAffineGenericSpecialization

theorem localAffineToGenericCurve_basis (i : ArtinianBasisIndex) :
    localAffineToGenericCurve (localAffineBasis i) = genericAffineCurveBasis i := by
  rw [genericAffineCurveBasis, Module.Basis.map_apply]
  exact congrArg genericAffineCurveEquiv (localAffineToGeneric_basis i)

/-- A named copy of the generic function field with consistent scalar structures. -/
def GenericFunctionField := RatFunc PfaffianField

instance : Field GenericFunctionField := inferInstanceAs (Field (RatFunc PfaffianField))

instance : Algebra (Polynomial PfaffianField) GenericFunctionField :=
  inferInstanceAs (Algebra (Polynomial PfaffianField) (RatFunc PfaffianField))

instance : IsFractionRing (Polynomial PfaffianField) GenericFunctionField :=
  inferInstanceAs (IsFractionRing (Polynomial PfaffianField) (RatFunc PfaffianField))

instance localPolynomialGenericRationalAlgebra :
    Algebra (Polynomial SeedLocalRing) GenericFunctionField := localPolynomialToRat.toAlgebra

instance seedRationalGenericAlgebra : Algebra SeedRationalRing GenericFunctionField :=
  seedRationalToGeneric.toAlgebra

instance localPolynomialGenericRationalTower :
    IsScalarTower (Polynomial SeedLocalRing) (Polynomial PfaffianField) GenericFunctionField :=
  IsScalarTower.of_algebraMap_eq (R := Polynomial SeedLocalRing)
    (S := Polynomial PfaffianField) (A := GenericFunctionField) fun _ ↦ rfl

instance seedRationalGenericTower :
    IsScalarTower (Polynomial SeedLocalRing) SeedRationalRing GenericFunctionField :=
  IsScalarTower.of_algebraMap_eq fun P ↦ (seedRationalToGeneric_algebraMap P).symm

/-- The rational fiber of the existing generic affine quotient. -/
def GenericProjectionFiber := GenericFunctionField ⊗[Polynomial PfaffianField] GenericAffineCurve

instance : CommRing GenericProjectionFiber :=
  inferInstanceAs (CommRing (GenericFunctionField ⊗[Polynomial PfaffianField] GenericAffineCurve))

instance : Algebra (Polynomial PfaffianField) GenericProjectionFiber :=
  inferInstanceAs (Algebra (Polynomial PfaffianField)
    (GenericFunctionField ⊗[Polynomial PfaffianField] GenericAffineCurve))

instance : Algebra GenericFunctionField GenericProjectionFiber :=
  inferInstanceAs (Algebra GenericFunctionField
    (GenericFunctionField ⊗[Polynomial PfaffianField] GenericAffineCurve))

instance : IsScalarTower (Polynomial PfaffianField) GenericFunctionField GenericProjectionFiber :=
  inferInstanceAs (IsScalarTower (Polynomial PfaffianField) GenericFunctionField
    (GenericFunctionField ⊗[Polynomial PfaffianField] GenericAffineCurve))

instance localPolynomialGenericFiberAlgebra : Algebra (Polynomial SeedLocalRing) GenericProjectionFiber :=
  ((algebraMap GenericFunctionField GenericProjectionFiber).comp localPolynomialToRat).toAlgebra

instance seedRationalGenericFiberAlgebra : Algebra SeedRationalRing GenericProjectionFiber :=
  ((algebraMap GenericFunctionField GenericProjectionFiber).comp seedRationalToGeneric).toAlgebra

instance localPolynomialGenericFiberRatTower :
    IsScalarTower (Polynomial SeedLocalRing) GenericFunctionField GenericProjectionFiber :=
  IsScalarTower.of_algebraMap_eq (R := Polynomial SeedLocalRing)
    (S := GenericFunctionField) (A := GenericProjectionFiber) fun _ ↦ rfl

instance seedRationalGenericFiberRatTower :
    IsScalarTower SeedRationalRing GenericFunctionField GenericProjectionFiber :=
  IsScalarTower.of_algebraMap_eq (R := SeedRationalRing)
    (S := GenericFunctionField) (A := GenericProjectionFiber) fun _ ↦ rfl

instance localPolynomialGenericFiberPolyTower :
    IsScalarTower (Polynomial SeedLocalRing) (Polynomial PfaffianField) GenericProjectionFiber :=
  IsScalarTower.to₁₂₄ (Polynomial SeedLocalRing) (Polynomial PfaffianField)
    GenericFunctionField GenericProjectionFiber

instance localPolynomialGenericFiberLocalTower :
    IsScalarTower (Polynomial SeedLocalRing) SeedRationalRing GenericProjectionFiber :=
  IsScalarTower.to₁₂₄ (Polynomial SeedLocalRing) SeedRationalRing
    GenericFunctionField GenericProjectionFiber

def genericAffineToFiber : GenericAffineCurve →ₐ[Polynomial PfaffianField] GenericProjectionFiber :=
  Algebra.TensorProduct.includeRight

def localAffineToGenericFiber : LocalCurveAffine0 →ₐ[Polynomial SeedLocalRing] GenericProjectionFiber :=
  (genericAffineToFiber.restrictScalars (Polynomial SeedLocalRing)).comp
    localAffineToGenericCurve

def genericProjectionFiberBasis : Module.Basis ArtinianBasisIndex GenericFunctionField GenericProjectionFiber :=
  genericAffineCurveBasis.baseChange GenericFunctionField

theorem genericProjectionFiberBasis_apply (i : ArtinianBasisIndex) :
    genericProjectionFiberBasis i = genericAffineToFiber (genericAffineCurveBasis i) := by
  change (genericAffineCurveBasis.baseChange GenericFunctionField) i =
    (1 : GenericFunctionField) ⊗ₜ[Polynomial PfaffianField] (genericAffineCurveBasis i)
  exact Module.Basis.baseChange_apply _ _ _

theorem localAffineToGenericFiber_isBaseChange :
    IsBaseChange GenericFunctionField localAffineToGenericFiber.toLinearMap := by
  have hmap : ∀ i, localAffineToGenericFiber (localAffineBasis i) = genericProjectionFiberBasis i := by
    intro i
    rw [genericProjectionFiberBasis_apply]
    exact congrArg genericAffineToFiber (localAffineToGenericCurve_basis i)
  generalize hf : localAffineToGenericFiber.toLinearMap = f
  apply isBaseChange_of_basis_map localAffineBasis genericProjectionFiberBasis f
  intro i
  rw [← hf]
  exact hmap i

/-- Base change from the integral rational curve to the generic projection fiber. -/
def seedRationalCurveToGenericFiber : SeedRationalCurve →ₐ[SeedRationalRing] GenericProjectionFiber :=
  AlgHom.liftEquiv (Polynomial SeedLocalRing) SeedRationalRing LocalCurveAffine0 GenericProjectionFiber
    localAffineToGenericFiber

theorem seedRationalCurveToGenericFiber_isBaseChange :
    IsBaseChange GenericFunctionField seedRationalCurveToGenericFiber.toLinearMap := by
  apply (TensorProduct.isBaseChange (Polynomial SeedLocalRing) LocalCurveAffine0
    SeedRationalRing).of_comp
  have h : (seedRationalCurveToGenericFiber.toLinearMap.restrictScalars
      (Polynomial SeedLocalRing)).comp
        (TensorProduct.mk (Polynomial SeedLocalRing) SeedRationalRing LocalCurveAffine0 1) =
      localAffineToGenericFiber.toLinearMap := by
    ext a
    change (1 : SeedRationalRing) • localAffineToGenericFiber a = localAffineToGenericFiber a
    exact one_smul _ _
  rw [h]
  exact localAffineToGenericFiber_isBaseChange

/-- Differential ratios, once constructed over the integral rational curve, have
multiplication traces that map to the generic projection fiber. -/
theorem seedRationalCurve_trace_generic (a : SeedRationalCurve) :
    Algebra.trace GenericFunctionField GenericProjectionFiber (seedRationalCurveToGenericFiber a) =
      seedRationalToGeneric (Algebra.trace SeedRationalRing SeedRationalCurve a) :=
  @algebra_trace_eq_of_baseChange SeedRationalRing GenericFunctionField
    SeedRationalCurve GenericProjectionFiber inferInstance inferInstance inferInstance inferInstance
    seedRationalGenericAlgebra inferInstance seedRationalGenericFiberAlgebra inferInstance
    seedRationalGenericFiberRatTower seedRationalCurve_free seedRationalCurve_finite
    seedRationalCurveToGenericFiber seedRationalCurveToGenericFiber_isBaseChange a

end GenericRationalCurveSpecialization

/-- Generic polynomiality of a localized multiplication trace gives an integral polynomial
whose reduction is the trace on the actual seed rational fiber. -/
theorem rationalCurve_trace_polynomial_specialization (a : SeedRationalCurve)
    (H : Polynomial PfaffianField)
    (h : Algebra.trace GenericFunctionField GenericProjectionFiber
        (seedRationalCurveToGenericFiber a) =
      algebraMap (Polynomial PfaffianField) GenericFunctionField H) :
    ∃ H₀ : Polynomial SeedLocalRing,
      Polynomial.map seedLocalToField H₀ = H ∧
      Algebra.trace SeedFunctionField SeedGenericCurve (seedRationalCurveToSeedGeneric a) =
        algebraMap (Polynomial SeedField) SeedFunctionField (Polynomial.map seedLocalEval H₀) := by
  rw [seedRationalCurve_trace_generic] at h
  obtain ⟨H₀, hmap, hseed⟩ := seedRational_polynomial_specialization
    (Algebra.trace SeedRationalRing SeedRationalCurve a) H h
  exact ⟨H₀, hmap, (seedRationalCurve_trace_specialize a).trans hseed⟩

instance seedGenericCurve_free : Module.Free SeedFunctionField SeedGenericCurve :=
  Module.Free.of_basis seedGenericCurveBasis

instance seedGenericCurve_finite : Module.Finite SeedFunctionField SeedGenericCurve :=
  Module.Finite.of_basis seedGenericCurveBasis

theorem seedGenericCurve_finrank : Module.finrank SeedFunctionField SeedGenericCurve = 80 := by
  rw [Module.finrank_eq_card_basis seedGenericCurveBasis, artinianBasisIndex_card]

theorem seedGenericCurve_trace_one : Algebra.trace SeedFunctionField SeedGenericCurve 1 = 80 := by
  simpa only [map_one, seedGenericCurve_finrank, nsmul_eq_mul, mul_one, Nat.cast_ofNat] using
    Algebra.trace_algebraMap (R := SeedFunctionField) (S := SeedGenericCurve) 1

theorem genericProjectionFiber_finrank :
    Module.finrank GenericFunctionField GenericProjectionFiber = 80 := by
  rw [Module.finrank_eq_card_basis genericProjectionFiberBasis, artinianBasisIndex_card]

private lemma deRhamMap_iotaMulti {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (p : ℕ)
    (v : Fin p → KaehlerDifferential K A) :
    deRhamMap f p (exteriorPower.ιMulti A p v) =
      exteriorPower.ιMulti B p (fun i ↦ kaehlerMap f (v i)) := by
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ιMulti A p v) =
    ExteriorAlgebra.ιMulti B p (fun i ↦ kaehlerMap f (v i))
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 1

/-- Reciprocal projection coordinates multiply the differential top form by `-t⁻²`. -/
theorem reciprocal_deRham_topForm :
    deRhamMap (ratFuncInv.restrictScalars QcrSymbols.GenericField).toAlgHom 3 ratFuncTopForm =
      -((algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X)⁻¹ ^ 2) • ratFuncTopForm := by
  let σ : (RatFunc PfaffianField) →ₐ[QcrSymbols.GenericField] (RatFunc PfaffianField) := (ratFuncInv.restrictScalars QcrSymbols.GenericField).toAlgHom
  let t : (RatFunc PfaffianField) := algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X
  have ht : t ≠ 0 := by
    intro h
    exact Polynomial.X_ne_zero ((IsFractionRing.injective (Polynomial PfaffianField) (RatFunc PfaffianField))
      (h.trans (map_zero _).symm))
  have hDt_inv : KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) t⁻¹ =
      -(t⁻¹ ^ 2) • KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) t := by
    have hmul : KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (t * t⁻¹) = 0 := by
      rw [mul_inv_cancel₀ (G₀ := (RatFunc PfaffianField)) ht, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at hmul
    have h1 := congrArg (t⁻¹ • ·) hmul
    rw [smul_zero, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (G₀ := (RatFunc PfaffianField)) ht,
      one_smul, ← pow_two] at h1
    exact eq_neg_of_add_eq_zero_left h1 |>.trans (neg_smul _ _).symm
  rw [ratFuncTopForm_eq_iota, deRhamMap_iotaMulti]
  have hvec : (fun i : Fin 3 ↦ kaehlerMap σ
        (![KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (algebraMap PfaffianPoly (RatFunc PfaffianField) (MvPolynomial.X 40)),
          KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (algebraMap PfaffianPoly (RatFunc PfaffianField) (MvPolynomial.X 41)),
          KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) t] i)) =
      Function.update
        ![KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (algebraMap PfaffianPoly (RatFunc PfaffianField) (MvPolynomial.X 40)),
          KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (algebraMap PfaffianPoly (RatFunc PfaffianField) (MvPolynomial.X 41)),
          KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) t]
        2 (-(t⁻¹ ^ 2) • KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) t) := by
    funext i
    fin_cases i
    · change kaehlerMap σ (KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (algebraMap PfaffianPoly (RatFunc PfaffianField) (MvPolynomial.X 40))) = _
      rw [kaehlerMap_D]
      change KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (ratFuncInv (algebraMap PfaffianField (RatFunc PfaffianField) (algebraMap PfaffianPoly PfaffianField (MvPolynomial.X 40)))) = _
      rw [ratFuncInv.commutes]
      rfl
    · change kaehlerMap σ (KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (algebraMap PfaffianPoly (RatFunc PfaffianField) (MvPolynomial.X 41))) = _
      rw [kaehlerMap_D]
      change KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (ratFuncInv (algebraMap PfaffianField (RatFunc PfaffianField) (algebraMap PfaffianPoly PfaffianField (MvPolynomial.X 41)))) = _
      rw [ratFuncInv.commutes]
      rfl
    · change kaehlerMap σ (KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) t) = _
      rw [kaehlerMap_D]
      change KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (ratFuncInv t) = _
      rw [ratFuncInv_X, hDt_inv]
      simp [Function.update]
  have hupd : Function.update
      ![KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (algebraMap PfaffianPoly (RatFunc PfaffianField) (MvPolynomial.X 40)),
        KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (algebraMap PfaffianPoly (RatFunc PfaffianField) (MvPolynomial.X 41)),
        KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) t]
      2 (KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) t) =
      ![KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (algebraMap PfaffianPoly (RatFunc PfaffianField) (MvPolynomial.X 40)),
        KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) (algebraMap PfaffianPoly (RatFunc PfaffianField) (MvPolynomial.X 41)),
        KaehlerDifferential.D QcrSymbols.GenericField (RatFunc PfaffianField) t] := by
    funext i; fin_cases i <;> rfl
  rw [hvec, (exteriorPower.ιMulti (RatFunc PfaffianField) 3).map_update_smul, hupd]

/-- The coefficient transformation includes the differential factor as well as parameter inversion. -/
theorem reciprocal_deRham_smul_topForm (f : RatFunc PfaffianField) :
    deRhamMap (ratFuncInv.restrictScalars QcrSymbols.GenericField).toAlgHom 3
        (f • ratFuncTopForm) =
      (ratFuncInv f * -((algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField)
        Polynomial.X)⁻¹ ^ 2)) • ratFuncTopForm := by
  rw [deRhamMap_smul, reciprocal_deRham_topForm, smul_smul]
  rfl

end QcrSeedTraceBinding
