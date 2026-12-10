import Proposal.QcrSeedBindingConcrete
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard
import Mathlib.RingTheory.GradedAlgebra.RingHom

/-!
# Seed-local specialization

The coefficient ring is localized at the characteristic-109 seed. Its residue
field is identified with the field used by the certified seed complex.
-/

set_option autoImplicit false

noncomputable section

namespace QcrSeedSpecialization

open QcrPfaffianSeed QcrPfaffianFamily QcrCurveIncidence QcrTraceForm
open QcrTraceFormInstance QcrSeedBindingConcrete
open HodgeComputer.CechDeRham
open scoped BigOperators TensorProduct

abbrev SeedBase := MvPolynomial (Fin 42) ℤ
abbrev SeedField := QcrSeedTrace.k

/-- Evaluation of integral parameters at the characteristic-109 seed. -/
def seedBaseEval : SeedBase →+* SeedField :=
  MvPolynomial.eval₂Hom (Int.castRingHom SeedField) (fun j ↦ (tinySeedZ j : SeedField))

theorem seedBaseEval_surjective : Function.Surjective seedBaseEval := by
  intro x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨MvPolynomial.C z, MvPolynomial.eval₂Hom_C _ _ _⟩

/-- The maximal ideal of the integral seed point. -/
abbrev seedPrime : Ideal SeedBase := RingHom.ker seedBaseEval

instance seedPrime_isMaximal : seedPrime.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective seedBaseEval seedBaseEval_surjective

def SeedLocalRing := Localization.AtPrime seedPrime

instance : CommRing SeedLocalRing :=
  inferInstanceAs (CommRing (Localization.AtPrime seedPrime))

instance : Algebra SeedBase SeedLocalRing :=
  inferInstanceAs (Algebra SeedBase (Localization.AtPrime seedPrime))

instance : IsLocalization.AtPrime SeedLocalRing seedPrime :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime seedPrime) seedPrime)

instance : IsLocalRing SeedLocalRing :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime seedPrime))

instance : IsDomain SeedLocalRing :=
  inferInstanceAs (IsDomain (Localization.AtPrime seedPrime))

/-- The residue field of the seed-local coefficient ring is the certified seed field. -/
def seedResidueEquiv : IsLocalRing.ResidueField SeedLocalRing ≃+* SeedField :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal seedPrime SeedLocalRing).toRingEquiv.symm.trans
    (RingHom.quotientKerEquivOfSurjective seedBaseEval_surjective)

/-- Specialization on the local coefficient ring. -/
def seedLocalEval : SeedLocalRing →+* SeedField :=
  seedResidueEquiv.toRingHom.comp (IsLocalRing.residue SeedLocalRing)

theorem seedLocalEval_algebraMap (a : SeedBase) :
    seedLocalEval (algebraMap SeedBase SeedLocalRing a) = seedBaseEval a := by
  change (RingHom.quotientKerEquivOfSurjective seedBaseEval_surjective)
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal seedPrime SeedLocalRing).symm
      (Ideal.Quotient.mk _ (algebraMap SeedBase SeedLocalRing a))) = _
  rw [← IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk seedPrime SeedLocalRing a,
    AlgEquiv.symm_apply_apply, RingHom.quotientKerEquivOfSurjective_apply_mk]

instance seedLocalAlgebra : Algebra SeedLocalRing SeedField := seedLocalEval.toAlgebra

/-- The residue-field identification respects the local coefficient ring. -/
def seedResidueAlgEquiv : IsLocalRing.ResidueField SeedLocalRing ≃ₐ[SeedLocalRing] SeedField where
  __ := seedResidueEquiv
  commutes' _ := rfl

/-- Monomials in a free summand with grading shift `s`, at total degree `d`. -/
abbrev DegreeMonomial (σ : Type*) (s d : ℕ) := {m : σ →₀ ℕ // s + m.degree = d}

instance degreeMonomialFinite (σ : Type*) [Finite σ] (s d : ℕ) :
    Finite (DegreeMonomial σ s d) := by
  refine Set.Finite.to_subtype (s := {m : σ →₀ ℕ | s + m.degree = d}) ?_
  apply (Finsupp.finite_of_degree_le (σ := σ) d).subset
  intro m hm
  change s + m.degree = d at hm
  change m.degree ≤ d
  omega

/-- A homogeneous free summand, represented by its monomial coefficients. -/
abbrev DegreePiece (R σ : Type*) [CommRing R] (s d : ℕ) := DegreeMonomial σ s d →₀ R

section DegreePieces

variable (R σ : Type*) [CommRing R] (s d : ℕ)

/-- Include homogeneous monomial coefficients in the ambient polynomial ring. -/
def pieceExpand : DegreePiece R σ s d →ₗ[R] MvPolynomial σ R :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap.comp
    (Finsupp.lmapDomain R R (Subtype.val : DegreeMonomial σ s d → σ →₀ ℕ))

/-- Extract the homogeneous coefficients with the prescribed grading shift. -/
def pieceProject : MvPolynomial σ R →ₗ[R] DegreePiece R σ s d :=
  (Finsupp.lsubtypeDomain {m : σ →₀ ℕ | s + m.degree = d}).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp] theorem pieceProject_apply (p : MvPolynomial σ R) (m : DegreeMonomial σ s d) :
    pieceProject R σ s d p m = p.coeff m.1 := rfl

@[simp] theorem pieceExpand_coeff (v : DegreePiece R σ s d) (m : DegreeMonomial σ s d) :
    (pieceExpand R σ s d v).coeff m.1 = v m :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective v m

@[simp] theorem pieceProject_expand (v : DegreePiece R σ s d) :
    pieceProject R σ s d (pieceExpand R σ s d v) = v := by
  ext m
  exact pieceExpand_coeff R σ s d v m

theorem pieceExpand_injective : Function.Injective (pieceExpand R σ s d) :=
  Function.LeftInverse.injective (pieceProject_expand R σ s d)

/-- Coefficient projection realizes exactly the shifted homogeneous projector. -/
theorem pieceExpand_project (p : MvPolynomial σ R) :
    pieceExpand R σ s d (pieceProject R σ s d p) = shiftedHomogeneousComponent s d p := by
  classical
  ext m
  by_cases hm : s + m.degree = d
  · have hs : s ≤ d := by omega
    have hd : m.degree = d - s := by omega
    have he := pieceExpand_coeff R σ s d (pieceProject R σ s d p) ⟨m, hm⟩
    rw [he, pieceProject_apply]
    simp [shiftedHomogeneousComponent, hs, MvPolynomial.coeff_homogeneousComponent, hd]
  · have he : (pieceExpand R σ s d (pieceProject R σ s d p)).coeff m = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨i, hi⟩
      exact hm (hi ▸ i.2)
    rw [he]
    by_cases hs : s ≤ d
    · have hd : m.degree ≠ d - s := by omega
      simp [shiftedHomogeneousComponent, hs, MvPolynomial.coeff_homogeneousComponent, hd]
    · simp [shiftedHomogeneousComponent, hs]

/-- Each degree term is finite free over any coefficient ring. -/
theorem degreePiece_free : Module.Free R (DegreePiece R σ s d) := inferInstance

theorem degreePiece_finite [Finite σ] : Module.Finite R (DegreePiece R σ s d) := inferInstance

/-- Coefficient specialization commutes with homogeneous projection. -/
theorem pieceProject_map {S : Type*} [CommRing S] (φ : R →+* S)
    (p : MvPolynomial σ R) :
    pieceProject S σ s d (MvPolynomial.map φ p) =
      Finsupp.mapRange φ φ.map_zero (pieceProject R σ s d p) := by
  ext m
  exact MvPolynomial.coeff_map φ p m.1

/-- Coefficient specialization commutes with homogeneous inclusion. -/
theorem pieceExpand_map {S : Type*} [CommRing S] (φ : R →+* S)
    (v : DegreePiece R σ s d) :
    pieceExpand S σ s d (Finsupp.mapRange φ φ.map_zero v) =
      MvPolynomial.map φ (pieceExpand R σ s d v) := by
  apply (AddMonoidAlgebra.coeffLinearEquiv S).injective
  exact Finsupp.mapDomain_mapRange Subtype.val v φ φ.map_zero φ.map_add

/-- Base change on a homogeneous free summand is coefficientwise. -/
def degreeBaseChange (S : Type*) [CommRing S] [Algebra R S] :
    DegreePiece R σ s d →ₗ[R] DegreePiece S σ s d :=
  Finsupp.mapRange.linearMap (Algebra.linearMap R S)

theorem degreeBaseChange_isBaseChange (S : Type*) [CommRing S] [Algebra R S] :
    IsBaseChange S (degreeBaseChange R σ s d S) :=
  IsBaseChange.finsuppPow (DegreeMonomial σ s d) (IsBaseChange.linearMap R S)

end DegreePieces

/-- Degree `d` of the first free term in the curve resolution. -/
abbrev DegreeTerm1 (R σ : Type*) [CommRing R] (d : ℕ) :=
  (Fin 5 → DegreePiece R σ 4 d) × DegreePiece R σ 2 d

/-- Degree `d` of the second free term in the curve resolution. -/
abbrev DegreeTerm2 (R σ : Type*) [CommRing R] (d : ℕ) :=
  (Fin 5 → DegreePiece R σ 6 d) × (Fin 5 → DegreePiece R σ 6 d)

section DegreeComplex

variable (R σ : Type*) [CommRing R] (d : ℕ)

def term1Expand : DegreeTerm1 R σ d →ₗ[R]
    (Fin 5 → MvPolynomial σ R) × MvPolynomial σ R :=
  ((pieceExpand R σ 4 d).compLeft (Fin 5)).prodMap (pieceExpand R σ 2 d)

def term1Project : ((Fin 5 → MvPolynomial σ R) × MvPolynomial σ R) →ₗ[R]
    DegreeTerm1 R σ d :=
  ((pieceProject R σ 4 d).compLeft (Fin 5)).prodMap (pieceProject R σ 2 d)

def term2Expand : DegreeTerm2 R σ d →ₗ[R]
    (Fin 5 → MvPolynomial σ R) × (Fin 5 → MvPolynomial σ R) :=
  ((pieceExpand R σ 6 d).compLeft (Fin 5)).prodMap
    ((pieceExpand R σ 6 d).compLeft (Fin 5))

def term2Project : ((Fin 5 → MvPolynomial σ R) × (Fin 5 → MvPolynomial σ R)) →ₗ[R]
    DegreeTerm2 R σ d :=
  ((pieceProject R σ 6 d).compLeft (Fin 5)).prodMap
    ((pieceProject R σ 6 d).compLeft (Fin 5))

@[simp] theorem term1Project_expand (z : DegreeTerm1 R σ d) :
    term1Project R σ d (term1Expand R σ d z) = z := by
  apply Prod.ext
  · exact funext fun i ↦ pieceProject_expand R σ 4 d (z.1 i)
  · exact pieceProject_expand R σ 2 d z.2

@[simp] theorem term2Project_expand (z : DegreeTerm2 R σ d) :
    term2Project R σ d (term2Expand R σ d z) = z := by
  apply Prod.ext
  · exact funext fun i ↦ pieceProject_expand R σ 6 d (z.1 i)
  · exact funext fun i ↦ pieceProject_expand R σ 6 d (z.2 i)

theorem term1Expand_project (z : (Fin 5 → MvPolynomial σ R) × MvPolynomial σ R) :
    term1Expand R σ d (term1Project R σ d z) = curveDegreeProjection1 d z := by
  apply Prod.ext
  · exact funext fun i ↦ pieceExpand_project R σ 4 d (z.1 i)
  · exact pieceExpand_project R σ 2 d z.2

theorem term2Expand_project
    (z : (Fin 5 → MvPolynomial σ R) × (Fin 5 → MvPolynomial σ R)) :
    term2Expand R σ d (term2Project R σ d z) = curveDegreeProjection2 d z := by
  apply Prod.ext
  · exact funext fun i ↦ pieceExpand_project R σ 6 d (z.1 i)
  · exact funext fun i ↦ pieceExpand_project R σ 6 d (z.2 i)

theorem term1Expand_injective : Function.Injective (term1Expand R σ d) :=
  Function.LeftInverse.injective (term1Project_expand R σ d)

theorem term2Expand_injective : Function.Injective (term2Expand R σ d) :=
  Function.LeftInverse.injective (term2Project_expand R σ d)

variable {R σ}

/-- The first curve differential on finite homogeneous coefficient modules. -/
def degreeD1 (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R)) (q : MvPolynomial σ R) :
    DegreeTerm1 R σ d →ₗ[R] DegreePiece R σ 0 d :=
  (pieceProject R σ 0 d).comp
    (((curveD1 B q).restrictScalars R).comp (term1Expand R σ d))

/-- The second curve differential on finite homogeneous coefficient modules. -/
def degreeD2 (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R)) (q : MvPolynomial σ R) :
    DegreeTerm2 R σ d →ₗ[R] DegreeTerm1 R σ d :=
  (term1Project R σ d).comp
    (((curveD2 B q).restrictScalars R).comp (term2Expand R σ d))

variable (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R))
    (hB : ∀ i j, (B i j).IsHomogeneous 2) (hpf : ∀ i, (pf5 B i).IsHomogeneous 4)
    (q : MvPolynomial σ R) (hq : q.IsHomogeneous 2)

include hpf hq in
theorem expand_degreeD1 (z : DegreeTerm1 R σ d) :
    pieceExpand R σ 0 d (degreeD1 d B q z) = curveD1 B q (term1Expand R σ d z) := by
  change pieceExpand R σ 0 d (pieceProject R σ 0 d
    (curveD1 B q (term1Expand R σ d z))) = _
  rw [pieceExpand_project, curveD1_degree B hpf q hq]
  rw [← term1Expand_project, term1Project_expand]

include hB hpf hq

theorem expand_degreeD2 (z : DegreeTerm2 R σ d) :
    term1Expand R σ d (degreeD2 d B q z) = curveD2 B q (term2Expand R σ d z) := by
  change term1Expand R σ d (term1Project R σ d
    (curveD2 B q (term2Expand R σ d z))) = _
  rw [term1Expand_project, curveD2_degree B hB hpf q hq]
  rw [← term2Expand_project, term2Project_expand]

/-- The finite homogeneous differentials form a complex. -/
theorem degreeD1_D2 (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j) :
    (degreeD1 d B q).comp (degreeD2 d B q) = 0 := by
  apply LinearMap.ext
  intro z
  apply pieceExpand_injective R σ 0 d
  change pieceExpand R σ 0 d (degreeD1 d B q (degreeD2 d B q z)) =
    pieceExpand R σ 0 d 0
  rw [expand_degreeD1 d B hpf q hq, expand_degreeD2 d B hB hpf q hq, map_zero]
  exact LinearMap.congr_fun (curveD1_D2 B hd hs q) (term2Expand R σ d z)

/-- Exactness of the homogeneous complex follows by projecting an ambient boundary. -/
theorem degree_exact_of_exact (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j)
    (hex : Function.Exact (curveD2 B q) (curveD1 B q)) :
    Function.Exact (degreeD2 d B q) (degreeD1 d B q) := by
  intro z
  constructor
  · intro hz
    have hz' : curveD1 B q (term1Expand R σ d z) = 0 := by
      rw [← expand_degreeD1 d B hpf q hq, hz, map_zero]
    obtain ⟨w, hw⟩ := (hex _).mp hz'
    refine ⟨term2Project R σ d w, ?_⟩
    apply term1Expand_injective R σ d
    rw [expand_degreeD2 d B hB hpf q hq, term2Expand_project,
      ← curveD2_degree B hB hpf q hq, hw, ← term1Expand_project, term1Project_expand]
  · rintro ⟨w, rfl⟩
    exact LinearMap.congr_fun (degreeD1_D2 d B hB hpf q hq hd hs) w

end DegreeComplex

/-- The certified seed resolution is exact on finite free modules in every degree. -/
theorem seed_degree_exact (d : ℕ) :
    Function.Exact (degreeD2 d seedB6 seedQ6) (degreeD1 d seedB6 seedQ6) :=
  degree_exact_of_exact d seedB6 seedB6_homogeneous seedPf6_homogeneous seedQ6 seedQ6_homogeneous
    seedB6_diag seedB6_skew seedCurveComplex6_exact.1

section TensorExactness

variable {R S L M N L' M' N' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module R L] [Module R M] [Module R N]
    [AddCommGroup L'] [AddCommGroup M'] [AddCommGroup N']
    [Module R L'] [Module R M'] [Module R N']
    [Module S L'] [Module S M'] [Module S N']
    [IsScalarTower R S L'] [IsScalarTower R S M'] [IsScalarTower R S N']

/-- A compatible realization of base change transports exactness to tensor products. -/
theorem tensor_exact_of_baseChange (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (f' : L' →ₗ[S] M') (g' : M' →ₗ[S] N')
    (a : L →ₗ[R] L') (b : M →ₗ[R] M') (c : N →ₗ[R] N')
    (ha : IsBaseChange S a) (hb : IsBaseChange S b) (hc : IsBaseChange S c)
    (hf : ∀ x, b (f x) = f' (a x)) (hg : ∀ x, c (g x) = g' (b x))
    (hex : Function.Exact f' g') : Function.Exact (f.lTensor S) (g.lTensor S) := by
  have h₁ : (f'.restrictScalars R).comp (ha.equiv.restrictScalars R).toLinearMap =
      (hb.equiv.restrictScalars R).toLinearMap.comp (f.lTensor S) := by
    ext s x
    change f' (ha.equiv (s ⊗ₜ[R] x)) = hb.equiv (s ⊗ₜ[R] f x)
    rw [ha.equiv_tmul, hb.equiv_tmul, map_smul, ← hf]
  have h₂ : (g'.restrictScalars R).comp (hb.equiv.restrictScalars R).toLinearMap =
      (hc.equiv.restrictScalars R).toLinearMap.comp (g.lTensor S) := by
    ext s x
    change g' (hb.equiv (s ⊗ₜ[R] x)) = hc.equiv (s ⊗ₜ[R] g x)
    rw [hb.equiv_tmul, hc.equiv_tmul, map_smul, ← hg]
  exact (Function.Exact.iff_of_ladder_linearEquiv h₁ h₂).mp hex

end TensorExactness

section SeedLocalSplitting

variable {L M N : Type*} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module SeedLocalRing L] [Module SeedLocalRing M] [Module SeedLocalRing N]

/-- The concrete seed field and the abstract residue field give the same tensor exactness. -/
theorem residueTensor_exact_of_seedTensor (f : L →ₗ[SeedLocalRing] M)
    (g : M →ₗ[SeedLocalRing] N)
    (hex : Function.Exact (f.lTensor SeedField) (g.lTensor SeedField)) :
    Function.Exact (f.lTensor (IsLocalRing.ResidueField SeedLocalRing))
      (g.lTensor (IsLocalRing.ResidueField SeedLocalRing)) := by
  let e := seedResidueAlgEquiv.toLinearEquiv
  have h₁ : (f.lTensor SeedField).comp (e.rTensor L).toLinearMap =
      (e.rTensor M).toLinearMap.comp (f.lTensor (IsLocalRing.ResidueField SeedLocalRing)) := by
    ext a x
    rfl
  have h₂ : (g.lTensor SeedField).comp (e.rTensor M).toLinearMap =
      (e.rTensor N).toLinearMap.comp (g.lTensor (IsLocalRing.ResidueField SeedLocalRing)) := by
    ext a x
    rfl
  exact (Function.Exact.iff_of_ladder_linearEquiv h₁ h₂).mp hex

/-- Exactness over the certified seed field is the input to local freeness. -/
theorem seedLocal_free_coker [Module.Finite SeedLocalRing M]
    [Module.Finite SeedLocalRing N] [Module.Free SeedLocalRing N]
    (f : L →ₗ[SeedLocalRing] M) (g : M →ₗ[SeedLocalRing] N) (hgf : g.comp f = 0)
    (hex : Function.Exact (f.lTensor SeedField) (g.lTensor SeedField)) :
    Module.Free SeedLocalRing (N ⧸ LinearMap.range g) :=
  free_coker_of_exact_mod_maximal f g hgf (residueTensor_exact_of_seedTensor f g hex)

end SeedLocalSplitting

section DegreeBaseChange

variable (R S σ : Type*) [CommRing R] [CommRing S] [Algebra R S] (d : ℕ)

def term1BaseChange : DegreeTerm1 R σ d →ₗ[R] DegreeTerm1 S σ d :=
  ((degreeBaseChange R σ 4 d S).compLeft (Fin 5)).prodMap
    (degreeBaseChange R σ 2 d S)

def term2BaseChange : DegreeTerm2 R σ d →ₗ[R] DegreeTerm2 S σ d :=
  ((degreeBaseChange R σ 6 d S).compLeft (Fin 5)).prodMap
    ((degreeBaseChange R σ 6 d S).compLeft (Fin 5))

theorem term1BaseChange_isBaseChange : IsBaseChange S (term1BaseChange R S σ d) :=
  IsBaseChange.prodMap _ _
    (IsBaseChange.finitePow (Fin 5) (degreeBaseChange_isBaseChange R σ 4 d S))
    (degreeBaseChange_isBaseChange R σ 2 d S)

theorem term2BaseChange_isBaseChange : IsBaseChange S (term2BaseChange R S σ d) :=
  IsBaseChange.prodMap _ _
    (IsBaseChange.finitePow (Fin 5) (degreeBaseChange_isBaseChange R σ 6 d S))
    (IsBaseChange.finitePow (Fin 5) (degreeBaseChange_isBaseChange R σ 6 d S))

theorem term1Expand_baseChange (z : DegreeTerm1 R σ d) :
    term1Expand S σ d (term1BaseChange R S σ d z) =
      (fun i ↦ MvPolynomial.map (algebraMap R S) ((term1Expand R σ d z).1 i),
        MvPolynomial.map (algebraMap R S) (term1Expand R σ d z).2) := by
  apply Prod.ext
  · exact funext fun i ↦ pieceExpand_map R σ 4 d (algebraMap R S) (z.1 i)
  · exact pieceExpand_map R σ 2 d (algebraMap R S) z.2

theorem term2Expand_baseChange (z : DegreeTerm2 R σ d) :
    term2Expand S σ d (term2BaseChange R S σ d z) =
      (fun i ↦ MvPolynomial.map (algebraMap R S) ((term2Expand R σ d z).1 i),
        fun i ↦ MvPolynomial.map (algebraMap R S) ((term2Expand R σ d z).2 i)) := by
  apply Prod.ext
  · exact funext fun i ↦ pieceExpand_map R σ 6 d (algebraMap R S) (z.1 i)
  · exact funext fun i ↦ pieceExpand_map R σ 6 d (algebraMap R S) (z.2 i)

theorem term1BaseChange_project (z : (Fin 5 → MvPolynomial σ R) × MvPolynomial σ R) :
    term1BaseChange R S σ d (term1Project R σ d z) =
      term1Project S σ d
        (fun i ↦ MvPolynomial.map (algebraMap R S) (z.1 i),
          MvPolynomial.map (algebraMap R S) z.2) := by
  apply Prod.ext
  · exact funext fun i ↦ (pieceProject_map R σ 4 d (algebraMap R S) (z.1 i)).symm
  · exact (pieceProject_map R σ 2 d (algebraMap R S) z.2).symm

theorem degreeD1_baseChange
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R)) (q : MvPolynomial σ R)
    (z : DegreeTerm1 R σ d) :
    degreeBaseChange R σ 0 d S (degreeD1 d B q z) =
      degreeD1 d (B.map (MvPolynomial.map (algebraMap R S)))
        (MvPolynomial.map (algebraMap R S) q) (term1BaseChange R S σ d z) := by
  change Finsupp.mapRange (algebraMap R S) (map_zero _)
      (pieceProject R σ 0 d (curveD1 B q (term1Expand R σ d z))) =
    pieceProject S σ 0 d (curveD1 _ _ (term1Expand S σ d _))
  rw [← pieceProject_map, curveD1_map, term1Expand_baseChange]
  rfl

theorem degreeD2_baseChange
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R)) (q : MvPolynomial σ R)
    (z : DegreeTerm2 R σ d) :
    term1BaseChange R S σ d (degreeD2 d B q z) =
      degreeD2 d (B.map (MvPolynomial.map (algebraMap R S)))
        (MvPolynomial.map (algebraMap R S) q) (term2BaseChange R S σ d z) := by
  change term1BaseChange R S σ d
      (term1Project R σ d (curveD2 B q (term2Expand R σ d z))) =
    term1Project S σ d (curveD2 _ _ (term2Expand S σ d _))
  rw [term1BaseChange_project, curveD2_map, term2Expand_baseChange]
  rfl

end DegreeBaseChange

/-- Universal parameters viewed in the local ring at the seed. -/
def localParameters (j : Fin 42) : SeedLocalRing :=
  algebraMap SeedBase SeedLocalRing (MvPolynomial.X j)

def localB : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 6) SeedLocalRing) :=
  familyB localParameters
def localQ : MvPolynomial (Fin 6) SeedLocalRing := familyQ localParameters

theorem localParameters_specialize (j : Fin 42) :
    algebraMap SeedLocalRing SeedField (localParameters j) = (tinySeedZ j : SeedField) := by
  change seedLocalEval (algebraMap SeedBase SeedLocalRing (MvPolynomial.X j)) = _
  rw [seedLocalEval_algebraMap]
  exact MvPolynomial.eval₂Hom_X' (Int.castRingHom SeedField) (fun j ↦ (tinySeedZ j : SeedField)) j

theorem localB_specialize :
    localB.map (MvPolynomial.map (algebraMap SeedLocalRing SeedField)) = seedB6 := by
  rw [localB, map_familyB]
  simp only [localParameters_specialize]
  exact (map_familyB (Int.castRingHom SeedField) tinySeedZ).symm

theorem localQ_specialize :
    MvPolynomial.map (algebraMap SeedLocalRing SeedField) localQ = seedQ6 := by
  rw [localQ, map_familyQ]
  simp only [localParameters_specialize]
  exact (map_familyQ (Int.castRingHom SeedField) tinySeedZ).symm

/-- The local family's finite homogeneous complex specializes to the exact seed complex. -/
theorem localDegree_seedTensor_exact (d : ℕ) :
    Function.Exact ((degreeD2 d localB localQ).lTensor SeedField)
      ((degreeD1 d localB localQ).lTensor SeedField) := by
  refine tensor_exact_of_baseChange (R := SeedLocalRing) (S := SeedField)
    (degreeD2 d localB localQ) (degreeD1 d localB localQ)
    (degreeD2 d seedB6 seedQ6) (degreeD1 d seedB6 seedQ6)
    (term2BaseChange SeedLocalRing SeedField (Fin 6) d)
    (term1BaseChange SeedLocalRing SeedField (Fin 6) d)
    (degreeBaseChange SeedLocalRing (Fin 6) 0 d SeedField)
    (term2BaseChange_isBaseChange SeedLocalRing SeedField (Fin 6) d)
    (term1BaseChange_isBaseChange SeedLocalRing SeedField (Fin 6) d)
    (degreeBaseChange_isBaseChange SeedLocalRing (Fin 6) 0 d SeedField) ?_ ?_ (seed_degree_exact d)
  · intro z
    rw [degreeD2_baseChange, localB_specialize, localQ_specialize]
  · intro z
    rw [degreeD1_baseChange, localB_specialize, localQ_specialize]

theorem localDegree_complex (d : ℕ) :
    (degreeD1 d localB localQ).comp (degreeD2 d localB localQ) = 0 :=
  degreeD1_D2 d localB (familyB_homogeneous localParameters)
    (familyPf_homogeneous localParameters) localQ (familyQ_homogeneous localParameters)
    (familyB_diag localParameters) (familyB_skew localParameters)

/-- Finite presentation of a homogeneous piece of the seed-local family. -/
abbrev LocalDegreeCoker (d : ℕ) :=
  DegreePiece SeedLocalRing (Fin 6) 0 d ⧸
    LinearMap.range (degreeD1 (R := SeedLocalRing) d localB localQ)

/-- Every homogeneous cokernel of the actual local family is finite free. -/
instance localDegreeCoker_free (d : ℕ) : Module.Free SeedLocalRing (LocalDegreeCoker d) :=
  seedLocal_free_coker (degreeD2 (R := SeedLocalRing) d localB localQ)
    (degreeD1 (R := SeedLocalRing) d localB localQ)
    (localDegree_complex d) (localDegree_seedTensor_exact d)

section HomogeneousQuotient

variable (R σ : Type*) [CommRing R] (d : ℕ)

theorem pieceExpand_range : LinearMap.range (pieceExpand R σ 0 d) =
    MvPolynomial.homogeneousSubmodule σ R d := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    have he := pieceExpand_project R σ 0 d (pieceExpand R σ 0 d v)
    rw [pieceProject_expand] at he
    rw [he]
    simpa only [shiftedHomogeneousComponent, Nat.zero_le, ↓reduceIte, Nat.sub_zero] using
      MvPolynomial.homogeneousComponent_mem d (pieceExpand R σ 0 d v)
  · intro hp
    refine ⟨pieceProject R σ 0 d p, ?_⟩
    rw [pieceExpand_project]
    simpa only [shiftedHomogeneousComponent, Nat.zero_le, ↓reduceIte, Nat.sub_zero] using
      MvPolynomial.homogeneousComponent_eq_self hp

variable (J : Ideal (MvPolynomial σ R))

/-- The degree-`d` piece in a polynomial quotient. -/
def quotientDegree : Submodule R (MvPolynomial σ R ⧸ J) :=
  (MvPolynomial.homogeneousSubmodule σ R d).map (Ideal.Quotient.mkₐ R J).toLinearMap

def degreeToQuotient : DegreePiece R σ 0 d →ₗ[R] (MvPolynomial σ R ⧸ J) :=
  (Ideal.Quotient.mkₐ R J).toLinearMap.comp (pieceExpand R σ 0 d)

theorem degreeToQuotient_range : LinearMap.range (degreeToQuotient R σ d J) =
    quotientDegree R σ d J := by
  rw [degreeToQuotient, LinearMap.range_comp, pieceExpand_range]
  rfl

variable {R σ} (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R))
    (hpf : ∀ i, (pf5 B i).IsHomogeneous 4) (q : MvPolynomial σ R)
    (hq : q.IsHomogeneous 2)

include hpf hq

theorem degreeToQuotient_ker :
    LinearMap.ker (degreeToQuotient R σ d (curveIdeal B q)) =
      LinearMap.range (degreeD1 d B q) := by
  ext z
  change Ideal.Quotient.mk _ (pieceExpand R σ 0 d z) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, ← curveD1_range]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨term1Project R σ d w, ?_⟩
    apply pieceExpand_injective R σ 0 d
    rw [expand_degreeD1 d B hpf q hq, term1Expand_project,
      ← curveD1_degree B hpf q hq, hw, ← pieceExpand_project, pieceProject_expand]
  · rintro ⟨w, rfl⟩
    exact ⟨term1Expand R σ d w, (expand_degreeD1 d B hpf q hq w).symm⟩

/-- The finite homogeneous presentation presents the actual homogeneous quotient piece. -/
def degreeCokerEquiv :
    (DegreePiece R σ 0 d ⧸ LinearMap.range (degreeD1 d B q)) ≃ₗ[R]
      quotientDegree R σ d (curveIdeal B q) :=
  (Submodule.quotEquivOfEq _ _ (degreeToQuotient_ker d B hpf q hq).symm).trans
    ((degreeToQuotient R σ d (curveIdeal B q)).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (degreeToQuotient_range R σ d (curveIdeal B q))))

def degreeCokerEquivOfIdeal_eq (hJ : curveIdeal B q = J) :
    (DegreePiece R σ 0 d ⧸ LinearMap.range (degreeD1 d B q)) ≃ₗ[R]
      quotientDegree R σ d J := by
  subst J
  exact degreeCokerEquiv d B hpf q hq

end HomogeneousQuotient

abbrev LocalCurve := MvPolynomial (Fin 6) SeedLocalRing ⧸ curveIdeal localB localQ

def localCurveGrading (d : ℕ) : Submodule SeedLocalRing LocalCurve :=
  quotientDegree SeedLocalRing (Fin 6) d (curveIdeal localB localQ)

def localDegreeCokerEquiv (d : ℕ) : LocalDegreeCoker d ≃ₗ[SeedLocalRing] localCurveGrading d :=
  degreeCokerEquiv d localB (familyPf_homogeneous localParameters) localQ
    (familyQ_homogeneous localParameters)

/-- Every homogeneous piece of the universal family is free over the seed-local ring. -/
instance localCurveGrading_free (d : ℕ) : Module.Free SeedLocalRing (localCurveGrading d) :=
  Module.Free.of_equiv (localDegreeCokerEquiv d)

instance localCurveGrading_finite (d : ℕ) : Module.Finite SeedLocalRing (localCurveGrading d) :=
  Module.Finite.of_surjective (localDegreeCokerEquiv d).toLinearMap
    (localDegreeCokerEquiv d).surjective

section DegreeCokernelBaseChange

variable (R S σ : Type*) [CommRing R] [CommRing S] [Algebra R S] (d : ℕ)
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R)) (q : MvPolynomial σ R)

/-- Coefficient specialization descends to the homogeneous cokernels. -/
def degreeCokerBaseChange :
    (DegreePiece R σ 0 d ⧸ LinearMap.range (degreeD1 d B q)) →ₗ[R]
      (DegreePiece S σ 0 d ⧸ LinearMap.range
        (degreeD1 d (B.map (MvPolynomial.map (algebraMap R S)))
          (MvPolynomial.map (algebraMap R S) q))) :=
  (LinearMap.range (degreeD1 d B q)).liftQ
    (((LinearMap.range (degreeD1 d (B.map (MvPolynomial.map (algebraMap R S)))
      (MvPolynomial.map (algebraMap R S) q))).mkQ.restrictScalars R).comp
        (degreeBaseChange R σ 0 d S)) (by
    rintro _ ⟨z, rfl⟩
    change Submodule.Quotient.mk (degreeBaseChange R σ 0 d S (degreeD1 d B q z)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨term1BaseChange R S σ d z, (degreeD1_baseChange R S σ d B q z).symm⟩)

/-- Taking a homogeneous cokernel commutes with arbitrary coefficient base change. -/
theorem degreeCokerBaseChange_isBaseChange :
    IsBaseChange S (degreeCokerBaseChange R S σ d B q) := by
  apply IsBaseChange.of_right_exact S (term1BaseChange R S σ d)
    (degreeBaseChange R σ 0 d S) (degreeCokerBaseChange R S σ d B q)
    (f := degreeD1 d B q) (g := (LinearMap.range (degreeD1 d B q)).mkQ)
    (f' := degreeD1 d (B.map (MvPolynomial.map (algebraMap R S)))
      (MvPolynomial.map (algebraMap R S) q))
    (g' := (LinearMap.range (degreeD1 d (B.map (MvPolynomial.map (algebraMap R S)))
      (MvPolynomial.map (algebraMap R S) q))).mkQ)
  · exact LinearMap.ext (degreeD1_baseChange R S σ d B q)
  · apply LinearMap.ext
    intro z
    rfl
  · exact term1BaseChange_isBaseChange R S σ d
  · exact degreeBaseChange_isBaseChange R σ 0 d S
  · exact (degreeD1 d B q).exact_map_mkQ_range
  · exact Submodule.mkQ_surjective _
  · exact (degreeD1 d (B.map (MvPolynomial.map (algebraMap R S)))
      (MvPolynomial.map (algebraMap R S) q)).exact_map_mkQ_range
  · exact Submodule.mkQ_surjective _

def degreeCokerBaseChangeEquiv (B' : Matrix (Fin 5) (Fin 5) (MvPolynomial σ S))
    (q' : MvPolynomial σ S)
    (hB : B.map (MvPolynomial.map (algebraMap R S)) = B')
    (hq : MvPolynomial.map (algebraMap R S) q = q') :
    (S ⊗[R] (DegreePiece R σ 0 d ⧸ LinearMap.range (degreeD1 d B q))) ≃ₗ[S]
      (DegreePiece S σ 0 d ⧸ LinearMap.range (degreeD1 d B' q')) := by
  subst B'
  subst q'
  exact (degreeCokerBaseChange_isBaseChange R S σ d B q).equiv

end DegreeCokernelBaseChange

abbrev SeedDegreeCoker (d : ℕ) :=
  DegreePiece SeedField (Fin 6) 0 d ⧸ LinearMap.range (degreeD1 d seedB6 seedQ6)

def seedDegreeCokerEquiv (d : ℕ) : SeedDegreeCoker d ≃ₗ[SeedField] seedCurveGrading d :=
  degreeCokerEquivOfIdeal_eq d QcrSeedTraceST.curveIdeal seedB6 seedPf6_homogeneous
    seedQ6 seedQ6_homogeneous seedB6_curveIdeal

/-- Base change of a local homogeneous piece is precisely its certified seed fiber. -/
def localDegree_seedEquiv (d : ℕ) :
    (SeedField ⊗[SeedLocalRing] LocalDegreeCoker d) ≃ₗ[SeedField] SeedDegreeCoker d :=
  degreeCokerBaseChangeEquiv SeedLocalRing SeedField (Fin 6) d localB localQ
    seedB6 seedQ6 localB_specialize localQ_specialize

/-- Specialization of an actual homogeneous piece, identified with the seed's grading. -/
def localCurveGrading_seedEquiv (d : ℕ) :
    (SeedField ⊗[SeedLocalRing] localCurveGrading d) ≃ₗ[SeedField] seedCurveGrading d :=
  (LinearEquiv.baseChange SeedLocalRing SeedField _ _ (localDegreeCokerEquiv d).symm).trans
    ((localDegree_seedEquiv d).trans (seedDegreeCokerEquiv d))

theorem localDegreeCoker_finrank (d : ℕ) :
    Module.finrank SeedLocalRing (LocalDegreeCoker d) =
      Module.finrank SeedField (seedCurveGrading d) := by
  calc
    _ = Module.finrank SeedField (SeedField ⊗[SeedLocalRing] LocalDegreeCoker d) :=
      Module.finrank_baseChange.symm
    _ = _ := ((localDegree_seedEquiv d).trans (seedDegreeCokerEquiv d)).finrank_eq

/-- The local family's degree-`d` rank is exactly the dimension of the seed's degree-`d` piece. -/
theorem localCurveGrading_finrank (d : ℕ) :
    Module.finrank SeedLocalRing (localCurveGrading d) =
      Module.finrank SeedField (seedCurveGrading d) :=
  (localDegreeCokerEquiv d).finrank_eq.symm.trans (localDegreeCoker_finrank d)

theorem degreeMonomial_card (n s d : ℕ) :
    Nat.card (DegreeMonomial (Fin n) s d) =
      if s ≤ d then (n + (d - s) - 1).choose (d - s) else 0 := by
  classical
  by_cases h : s ≤ d
  · rw [ite_eq_left h]
    let e : DegreeMonomial (Fin n) s d ≃ Sym (Fin n) (d - s) :=
      ((Equiv.refl ((Fin n) →₀ ℕ)).subtypeEquiv (fun m ↦
        show (s + m.degree = d) ↔ m.sum (fun _ ↦ id) = d - s by
          change s + m.degree = d ↔ m.degree = d - s
          omega)).trans (Sym.equivNatSum (Fin n) (d - s)).symm
    rw [Nat.card_congr e, Sym.natCard_sym_eq_choose, Nat.card_fin]
  · rw [ite_eq_right h]
    have : IsEmpty (DegreeMonomial (Fin n) s d) := ⟨fun ⟨m, hm⟩ ↦ by omega⟩
    simp

theorem degreePiece_finrank (R : Type*) [CommRing R] [Nontrivial R] (n s d : ℕ) :
    Module.finrank R (DegreePiece R (Fin n) s d) =
      if s ≤ d then (n + (d - s) - 1).choose (d - s) else 0 := by
  classical
  let := Fintype.ofFinite (DegreeMonomial (Fin n) s d)
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, degreeMonomial_card]

/-- Degree `d` of the third term of the Pfaffian--quadric complex. -/
abbrev DegreeTerm3 (R σ : Type*) [CommRing R] (d : ℕ) :=
  DegreePiece R σ 10 d × (Fin 5 → DegreePiece R σ 8 d)

section HigherDegreeComplex

variable (R σ : Type*) [CommRing R] (d : ℕ)

def term3Expand : DegreeTerm3 R σ d →ₗ[R]
    (MvPolynomial σ R × (Fin 5 → MvPolynomial σ R)) :=
  (pieceExpand R σ 10 d).prodMap ((pieceExpand R σ 8 d).compLeft (Fin 5))

def term3Project : (MvPolynomial σ R × (Fin 5 → MvPolynomial σ R)) →ₗ[R]
    DegreeTerm3 R σ d :=
  (pieceProject R σ 10 d).prodMap ((pieceProject R σ 8 d).compLeft (Fin 5))

theorem term3Project_expand (z : DegreeTerm3 R σ d) :
    term3Project R σ d (term3Expand R σ d z) = z := by
  apply Prod.ext
  · exact pieceProject_expand R σ 10 d z.1
  · exact funext fun i ↦ pieceProject_expand R σ 8 d (z.2 i)

theorem term3Expand_project (z : MvPolynomial σ R × (Fin 5 → MvPolynomial σ R)) :
    term3Expand R σ d (term3Project R σ d z) = curveDegreeProjection3 d z := by
  apply Prod.ext
  · exact pieceExpand_project R σ 10 d z.1
  · exact funext fun i ↦ pieceExpand_project R σ 8 d (z.2 i)

theorem term3Expand_injective : Function.Injective (term3Expand R σ d) :=
  Function.LeftInverse.injective (term3Project_expand R σ d)

variable {R σ}

def degreeD3 (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R)) (q : MvPolynomial σ R) :
    DegreeTerm3 R σ d →ₗ[R] DegreeTerm2 R σ d :=
  (term2Project R σ d).comp
    (((curveD3 B q).restrictScalars R).comp (term3Expand R σ d))

def degreeD4 (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R)) (q : MvPolynomial σ R) :
    DegreePiece R σ 12 d →ₗ[R] DegreeTerm3 R σ d :=
  (term3Project R σ d).comp
    (((curveD4 B q).restrictScalars R).comp (pieceExpand R σ 12 d))

variable (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R))
    (hB : ∀ i j, (B i j).IsHomogeneous 2) (hpf : ∀ i, (pf5 B i).IsHomogeneous 4)
    (q : MvPolynomial σ R) (hq : q.IsHomogeneous 2)

include hB hpf hq in
theorem expand_degreeD3 (z : DegreeTerm3 R σ d) :
    term2Expand R σ d (degreeD3 d B q z) = curveD3 B q (term3Expand R σ d z) := by
  change term2Expand R σ d (term2Project R σ d
    (curveD3 B q (term3Expand R σ d z))) = _
  rw [term2Expand_project, curveD3_degree B hB hpf q hq]
  rw [← term3Expand_project, term3Project_expand]

include hpf hq in
theorem expand_degreeD4 (z : DegreePiece R σ 12 d) :
    term3Expand R σ d (degreeD4 d B q z) = curveD4 B q (pieceExpand R σ 12 d z) := by
  change term3Expand R σ d (term3Project R σ d
    (curveD4 B q (pieceExpand R σ 12 d z))) = _
  rw [term3Expand_project, curveD4_degree B hpf q hq]
  rw [← pieceExpand_project, pieceProject_expand]

include hB hpf hq

theorem degree_exact₂_of_exact (hex : Function.Exact (curveD3 B q) (curveD2 B q)) :
    Function.Exact (degreeD3 d B q) (degreeD2 d B q) := by
  intro z
  constructor
  · intro hz
    have hz' : curveD2 B q (term2Expand R σ d z) = 0 := by
      rw [← expand_degreeD2 d B hB hpf q hq, hz, map_zero]
    obtain ⟨w, hw⟩ := (hex _).mp hz'
    refine ⟨term3Project R σ d w, ?_⟩
    apply term2Expand_injective R σ d
    rw [expand_degreeD3 d B hB hpf q hq, term3Expand_project,
      ← curveD3_degree B hB hpf q hq, hw, ← term2Expand_project, term2Project_expand]
  · rintro ⟨w, rfl⟩
    apply term1Expand_injective R σ d
    rw [expand_degreeD2 d B hB hpf q hq, expand_degreeD3 d B hB hpf q hq, map_zero]
    exact (hex _).mpr ⟨term3Expand R σ d w, rfl⟩

theorem degree_exact₃_of_exact (hex : Function.Exact (curveD4 B q) (curveD3 B q)) :
    Function.Exact (degreeD4 d B q) (degreeD3 d B q) := by
  intro z
  constructor
  · intro hz
    have hz' : curveD3 B q (term3Expand R σ d z) = 0 := by
      rw [← expand_degreeD3 d B hB hpf q hq, hz, map_zero]
    obtain ⟨w, hw⟩ := (hex _).mp hz'
    refine ⟨pieceProject R σ 12 d w, ?_⟩
    apply term3Expand_injective R σ d
    rw [expand_degreeD4 d B hpf q hq, pieceExpand_project,
      ← curveD4_degree B hpf q hq, hw, ← term3Expand_project, term3Project_expand]
  · rintro ⟨w, rfl⟩
    apply term2Expand_injective R σ d
    rw [expand_degreeD3 d B hB hpf q hq, expand_degreeD4 d B hpf q hq, map_zero]
    exact (hex _).mpr ⟨pieceExpand R σ 12 d w, rfl⟩

omit hB in
theorem degreeD4_injective (hinj : Function.Injective (curveD4 B q)) :
    Function.Injective (degreeD4 d B q) := by
  intro z w h
  apply pieceExpand_injective R σ 12 d
  apply hinj
  simpa only [expand_degreeD4 d B hpf q hq] using congrArg (term3Expand R σ d) h

end HigherDegreeComplex

/-- The Euler characteristic of the finite homogeneous resolution, without subtraction. -/
theorem degreeCoker_euler (K : Type*) [Field K] (n d : ℕ)
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin n) K))
    (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j)
    (hB : ∀ i j, (B i j).IsHomogeneous 2) (hpf : ∀ i, (pf5 B i).IsHomogeneous 4)
    (q : MvPolynomial (Fin n) K) (hq : q.IsHomogeneous 2)
    (hex₁ : Function.Exact (curveD2 B q) (curveD1 B q))
    (hex₂ : Function.Exact (curveD3 B q) (curveD2 B q))
    (hex₃ : Function.Exact (curveD4 B q) (curveD3 B q))
    (hinj : Function.Injective (curveD4 B q)) :
    Module.finrank K (DegreePiece K (Fin n) 0 d ⧸ LinearMap.range (degreeD1 d B q)) +
        Module.finrank K (DegreeTerm1 K (Fin n) d) +
        Module.finrank K (DegreeTerm3 K (Fin n) d) =
      Module.finrank K (DegreePiece K (Fin n) 0 d) +
        Module.finrank K (DegreeTerm2 K (Fin n) d) +
        Module.finrank K (DegreePiece K (Fin n) 12 d) := by
  have h₀ := Submodule.finrank_quotient_add_finrank (LinearMap.range (degreeD1 d B q))
  have h₁ := (degreeD1 d B q).finrank_range_add_finrank_ker
  have h₂ := (degreeD2 d B q).finrank_range_add_finrank_ker
  have h₃ := (degreeD3 d B q).finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp (degree_exact_of_exact d B hB hpf q hq hd hs hex₁)] at h₁
  rw [LinearMap.exact_iff.mp (degree_exact₂_of_exact d B hB hpf q hq hex₂)] at h₂
  rw [LinearMap.exact_iff.mp (degree_exact₃_of_exact d B hB hpf q hq hex₃)] at h₃
  rw [LinearMap.finrank_range_of_inj (degreeD4_injective d B hpf q hq hinj)] at h₃
  omega

theorem seedReduction5_homogeneous {d : ℕ} {p : MvPolynomial (Fin 5) SeedField}
    (hp : p.IsHomogeneous d) : (seedReduction5 p).IsHomogeneous d :=
  firstCoordinateEval_homogeneous
    ((MvPolynomial.isHomogeneous_X SeedField 1).add
      (MvPolynomial.isHomogeneous_X SeedField 3)).neg hp

theorem seedB4_homogeneous (i j : Fin 5) : (seedB4 i j).IsHomogeneous 2 :=
  seedReduction5_B i j ▸ seedReduction5_homogeneous (seedB5_homogeneous i j)

theorem seedPf4_homogeneous (i : Fin 5) : (pf5 seedB4 i).IsHomogeneous 4 := by
  have hm : seedB5.map seedReduction5 = seedB4 := Matrix.ext seedReduction5_B
  rw [← hm]
  change (pf5 (fun i j ↦ seedReduction5 (seedB5 i j)) i).IsHomogeneous 4
  rw [pf5_map]
  exact seedReduction5_homogeneous (seedPf5_homogeneous i)

theorem seedQ4_homogeneous : seedQ4.IsHomogeneous 2 :=
  seedReduction5_Q ▸ seedReduction5_homogeneous seedQ5_homogeneous

/-- The actual eliminated seed's homogeneous quotient piece. -/
def artinianHomogeneousPiece (d : ℕ) : Submodule SeedField QcrSeedTrace.ArtinianSeed :=
  quotientDegree SeedField (Fin 4) d QcrSeedTrace.seedIdeal4

def artinianDegreeCokerEquiv (d : ℕ) :
    (DegreePiece SeedField (Fin 4) 0 d ⧸ LinearMap.range (degreeD1 d seedB4 seedQ4)) ≃ₗ[SeedField]
      artinianHomogeneousPiece d :=
  degreeCokerEquivOfIdeal_eq d QcrSeedTrace.seedIdeal4 seedB4 seedPf4_homogeneous
    seedQ4 seedQ4_homogeneous seedB4_curveIdeal

/-- The seed Hilbert function follows from the certified exact resolution. -/
theorem artinianHomogeneousPiece_finrank (d : Fin 9) :
    Module.finrank SeedField (artinianHomogeneousPiece d) = ![1, 4, 9, 16, 20, 16, 9, 4, 1] d := by
  have he := degreeCoker_euler SeedField 4 d seedB4 seedB4_diag seedB4_skew
    seedB4_homogeneous seedPf4_homogeneous seedQ4 seedQ4_homogeneous
    seedCurveComplex4_exact.1 seedCurveComplex4_exact.2.1
    seedCurveComplex4_exact.2.2.1 seedCurveComplex4_exact.2.2.2
  rw [(artinianDegreeCokerEquiv d).finrank_eq] at he
  simp only [DegreeTerm1, DegreeTerm2, DegreeTerm3, Module.finrank_prod,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, degreePiece_finrank] at he
  fin_cases d <;> norm_num [Nat.choose] at he ⊢ <;> omega

theorem artinianHomogeneousPiece_eq (d : ℕ) :
    artinianHomogeneousPiece d = QcrSeedTrace.artinianDegree d := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    change (Ideal.Quotient.mkₐ SeedField QcrSeedTrace.seedIdeal4) g ∈ _
    rw [g.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hdeg : m.sum (fun _ a ↦ a) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hg (MvPolynomial.mem_support_iff.mp hm)
    let a : QcrSeedTrace.E4 := (m 0, m 1, m 2, m 3)
    have hexp : QcrSeedTrace.exp4 a = m := by ext i; fin_cases i <;> rfl
    have htot : QcrSeedTrace.totalExp a = d := by
      rw [← hdeg, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_four]
      rfl
    rw [show MvPolynomial.monomial m (g.coeff m) =
      g.coeff m • MvPolynomial.monomial (QcrSeedTrace.exp4 a) (1 : SeedField) by
        rw [hexp]; simp [MvPolynomial.smul_monomial], map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, htot, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨MvPolynomial.monomial (QcrSeedTrace.exp4 a) 1, ?_, rfl⟩
    apply MvPolynomial.isHomogeneous_monomial
    exact (Finsupp.sum_fintype (QcrSeedTrace.exp4 a) (fun _ m ↦ m) (fun _ ↦ rfl)).trans
      (by rw [Fin.sum_univ_four]; exact ha)

theorem artinianHomogeneousPiece_eq_bot {d : ℕ} (hd : 9 ≤ d) :
    artinianHomogeneousPiece d = ⊥ :=
  (artinianHomogeneousPiece_eq d).trans (QcrSeedTrace.artinianDegree_eq_bot hd)

instance artinianHomogeneousPiece_finite (d : ℕ) :
    Module.Finite SeedField (artinianHomogeneousPiece d) :=
  Module.Finite.of_surjective (artinianDegreeCokerEquiv d).toLinearMap
    (artinianDegreeCokerEquiv d).surjective

theorem seedIdeal4_homogeneousComponent (d : ℕ) (p : MvPolynomial (Fin 4) SeedField)
    (hp : p ∈ QcrSeedTrace.seedIdeal4) :
    MvPolynomial.homogeneousComponent d p ∈ QcrSeedTrace.seedIdeal4 := by
  rw [← seedB4_curveIdeal, ← curveD1_range] at hp ⊢
  obtain ⟨z, rfl⟩ := hp
  refine ⟨curveDegreeProjection1 d z, ?_⟩
  simpa only [shiftedHomogeneousComponent, Nat.zero_le, ↓reduceIte, Nat.sub_zero] using
    (curveD1_degree seedB4 seedPf4_homogeneous seedQ4 seedQ4_homogeneous d z).symm

/-- Homogeneous projection on the actual Artinian quotient. -/
def artinianProjection (d : ℕ) :
    QcrSeedTrace.ArtinianSeed →ₗ[SeedField] artinianHomogeneousPiece d :=
  (QcrSeedTrace.seedIdeal4.restrictScalars SeedField).liftQ
    ((((Ideal.Quotient.mkₐ SeedField QcrSeedTrace.seedIdeal4).toLinearMap).comp
      (MvPolynomial.homogeneousComponent d)).codRestrict (artinianHomogeneousPiece d)
        (fun p ↦ ⟨_, MvPolynomial.homogeneousComponent_mem d p, rfl⟩)) (by
    intro p hp
    apply Subtype.ext
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (seedIdeal4_homogeneousComponent d p hp))

theorem artinianProjection_mk (d : ℕ) (p : MvPolynomial (Fin 4) SeedField) :
    (artinianProjection d (Ideal.Quotient.mk QcrSeedTrace.seedIdeal4 p) :
      QcrSeedTrace.ArtinianSeed) =
      Ideal.Quotient.mk QcrSeedTrace.seedIdeal4 (MvPolynomial.homogeneousComponent d p) := rfl

theorem artinianProjection_of_mem (m n : ℕ) (x : QcrSeedTrace.ArtinianSeed)
    (hx : x ∈ artinianHomogeneousPiece n) :
    (artinianProjection m x : QcrSeedTrace.ArtinianSeed) = if m = n then x else 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  change Ideal.Quotient.mk _ (MvPolynomial.homogeneousComponent m p) = _
  rw [MvPolynomial.homogeneousComponent_of_mem hp]
  by_cases h : m = n <;> simp [h]

/-- The degree-zero through degree-eight decomposition of the Artinian seed. -/
def artinianDecompose : QcrSeedTrace.ArtinianSeed →ₗ[SeedField]
    (∀ d : Fin 9, artinianHomogeneousPiece d) :=
  LinearMap.pi (fun d ↦ artinianProjection d)

def artinianReassemble : (∀ d : Fin 9, artinianHomogeneousPiece d) →ₗ[SeedField]
    QcrSeedTrace.ArtinianSeed :=
  ∑ d : Fin 9, (artinianHomogeneousPiece d).subtype.comp (LinearMap.proj d)

theorem artinianReassemble_decompose (x : QcrSeedTrace.ArtinianSeed) :
    artinianReassemble (artinianDecompose x) = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (∑ d : Fin 9, Ideal.Quotient.mk QcrSeedTrace.seedIdeal4
    (MvPolynomial.homogeneousComponent d p)) = Ideal.Quotient.mk QcrSeedTrace.seedIdeal4 p
  rw [Fin.sum_univ_eq_sum_range (fun d ↦ Ideal.Quotient.mk QcrSeedTrace.seedIdeal4
    (MvPolynomial.homogeneousComponent d p)) 9]
  let D := max 9 (p.totalDegree + 1)
  have hhigh (i : ℕ) (hi : 9 ≤ i) :
      Ideal.Quotient.mk QcrSeedTrace.seedIdeal4 (MvPolynomial.homogeneousComponent i p) = 0 := by
    have hm : Ideal.Quotient.mk QcrSeedTrace.seedIdeal4 (MvPolynomial.homogeneousComponent i p) ∈
        artinianHomogeneousPiece i := ⟨_, MvPolynomial.homogeneousComponent_mem i p, rfl⟩
    simpa only [artinianHomogeneousPiece_eq_bot hi, Submodule.mem_bot] using hm
  calc
    _ = ∑ i ∈ Finset.range D, Ideal.Quotient.mk QcrSeedTrace.seedIdeal4
        (MvPolynomial.homogeneousComponent i p) := by
      apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
      intro i _ hi
      exact hhigh i (by simpa only [Finset.mem_range, not_lt] using hi)
    _ = ∑ i ∈ Finset.range (p.totalDegree + 1), Ideal.Quotient.mk QcrSeedTrace.seedIdeal4
        (MvPolynomial.homogeneousComponent i p) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro i _ hi
      rw [MvPolynomial.homogeneousComponent_eq_zero (φ := p) (n := i) (by
        simp only [Finset.mem_range, not_lt] at hi; omega), map_zero]
    _ = _ := by rw [← map_sum, MvPolynomial.sum_homogeneousComponent]

theorem artinianDecompose_reassemble (x : ∀ d : Fin 9, artinianHomogeneousPiece d) :
    artinianDecompose (artinianReassemble x) = x := by
  apply funext
  intro m
  apply Subtype.ext
  change (artinianProjection m (∑ d : Fin 9, (x d : QcrSeedTrace.ArtinianSeed)) :
    QcrSeedTrace.ArtinianSeed) = (x m : QcrSeedTrace.ArtinianSeed)
  rw [map_sum]
  change (∑ d : Fin 9, (artinianProjection m (x d) : QcrSeedTrace.ArtinianSeed)) = _
  rw [Finset.sum_eq_single m]
  · rw [artinianProjection_of_mem m m (x m) (x m).property, ite_eq_left rfl]
  · intro d _ hdm
    rw [artinianProjection_of_mem m d (x d) (x d).property,
      ite_eq_right (fun h ↦ hdm (Fin.ext h.symm))]
  · simp

def artinianFiniteDecomposition : QcrSeedTrace.ArtinianSeed ≃ₗ[SeedField]
    (∀ d : Fin 9, artinianHomogeneousPiece d) :=
  LinearEquiv.ofLinearMap artinianDecompose artinianReassemble
    (LinearMap.ext artinianDecompose_reassemble) (LinearMap.ext artinianReassemble_decompose)

instance artinianSeed_finite : Module.Finite SeedField QcrSeedTrace.ArtinianSeed :=
  Module.Finite.of_surjective artinianFiniteDecomposition.symm.toLinearMap
    artinianFiniteDecomposition.symm.surjective

/-- The full Artinian seed has dimension eighty, deduced from its exact resolution. -/
theorem artinianSeed_finrank : Module.finrank SeedField QcrSeedTrace.ArtinianSeed = 80 := by
  rw [artinianFiniteDecomposition.finrank_eq, Module.finrank_pi_fintype]
  simp only [artinianHomogeneousPiece_finrank]
  norm_num [Fin.sum_univ_succ]

abbrev ArtinianBasisIndex :=
  Σ d : Fin 9, Fin (Module.finrank SeedField (artinianHomogeneousPiece d))

/-- An eighty-element basis organized by homogeneous degree. -/
def artinianHomogeneousBasis :
    Module.Basis ArtinianBasisIndex SeedField QcrSeedTrace.ArtinianSeed :=
  (Pi.basis (fun d : Fin 9 ↦ Module.finBasis SeedField (artinianHomogeneousPiece d))).map
    artinianFiniteDecomposition.symm

theorem artinianBasisIndex_card : Fintype.card ArtinianBasisIndex = 80 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, artinianHomogeneousPiece_finrank]
  norm_num [Fin.sum_univ_succ]

theorem sum_coe_pi_single {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Fintype ι] [DecidableEq ι] (V : ι → Submodule R M) (d : ι) (x : V d) :
    (∑ i : ι, ((Pi.single (M := fun i ↦ V i) d x) i : M)) = (x : M) := by
  rw [Finset.sum_eq_single d]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne (M := fun i ↦ V i) hi x]
    rfl
  · simp

theorem artinianReassemble_single (d : Fin 9) (x : artinianHomogeneousPiece d) :
    artinianReassemble (Pi.single d x) = (x : QcrSeedTrace.ArtinianSeed) :=
  sum_coe_pi_single (fun d : Fin 9 ↦ artinianHomogeneousPiece d) d x

theorem artinianHomogeneousBasis_mem (i : ArtinianBasisIndex) :
    artinianHomogeneousBasis i ∈ artinianHomogeneousPiece i.1 := by
  change artinianReassemble
    (Pi.basis (fun d : Fin 9 ↦ Module.finBasis SeedField (artinianHomogeneousPiece d)) i) ∈ _
  rw [Pi.basis_apply (fun d : Fin 9 ↦ Module.finBasis SeedField (artinianHomogeneousPiece d)) i]
  change artinianReassemble (Pi.single i.1
    (Module.finBasis SeedField (artinianHomogeneousPiece i.1) i.2)) ∈ _
  rw [artinianReassemble_single]
  exact (Module.finBasis SeedField (artinianHomogeneousPiece i.1) i.2).property

section TraceBaseChange

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- A compatible endomorphism has exactly the specialized integral multiplication trace. -/
theorem trace_eq_of_baseChange (ε : M →ₗ[R] N) (hε : IsBaseChange S ε)
    (f : M →ₗ[R] M) (g : N →ₗ[S] N) (hfg : ∀ x, ε (f x) = g (ε x)) :
    LinearMap.trace S N g = algebraMap R S (LinearMap.trace R M f) := by
  have he : g.comp hε.equiv.toLinearMap = hε.equiv.toLinearMap.comp (f.baseChange S) := by
    ext x
    change g (hε.equiv (1 ⊗ₜ[R] x)) = hε.equiv (1 ⊗ₜ[R] f x)
    simp only [hε.equiv_tmul, one_smul]
    exact (hfg x).symm
  have hg : g = hε.equiv.conj (f.baseChange S) := by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.conj_apply] using LinearMap.congr_fun he (hε.equiv.symm x)
  rw [hg, LinearMap.trace_conj', LinearMap.trace_baseChange]

end TraceBaseChange

section AlgebraTraceBaseChange

variable {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    [Module.Free R A] [Module.Finite R A]

/-- Multiplication trace commutes with any finite free algebra base change. -/
theorem algebra_trace_eq_of_baseChange (φ : A →ₐ[R] B) (hφ : IsBaseChange S φ.toLinearMap)
    (a : A) : Algebra.trace S B (φ a) = algebraMap R S (Algebra.trace R A a) := by
  rw [Algebra.trace_apply, Algebra.trace_apply]
  apply trace_eq_of_baseChange φ.toLinearMap hφ (Algebra.lmul R A a) (Algebra.lmul S B (φ a))
  intro x
  exact map_mul φ a x

end AlgebraTraceBaseChange

section GradedPairLifting

variable {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing A] [Algebra R A]

/-- A regular pair lets one divide a relation by the two parameters while remaining
inside the relation module. -/
theorem kernel_division_of_regular_pair (x y : R) (f : M →ₗ[R] A)
    (hsurj : Function.Surjective f)
    (hreg : ProjectiveRegularPair (algebraMap R A x) (algebraMap R A y))
    (hred : ∀ z, f z = 0 → ∃ r s, z = x • r + y • s)
    (z : M) (hz : f z = 0) :
    ∃ r s, f r = 0 ∧ f s = 0 ∧ z = x • r + y • s := by
  obtain ⟨r, s, he⟩ := hred z hz
  have hrel : algebraMap R A x * f r + algebraMap R A y * f s = 0 := by
    simpa only [map_add, map_smul, Algebra.smul_def] using (congrArg f he).symm.trans hz
  have hdiv : algebraMap R A x ∣ algebraMap R A y * f s :=
    ⟨-f r, by linear_combination hrel⟩
  obtain ⟨a, ha⟩ := hreg.second (f s) hdiv
  obtain ⟨v, hv⟩ := hsurj a
  refine ⟨r + y • v, s - x • v, ?_, ?_, ?_⟩
  · apply hreg.first
    simp only [map_add, map_smul, Algebra.smul_def, mul_zero]
    rw [hv]
    rw [ha] at hrel
    linear_combination hrel
  · simp only [map_sub, map_smul, Algebra.smul_def, hv, ha, sub_self]
  · rw [he, smul_add, smul_sub, smul_smul, smul_smul, mul_comm y x]
    abel

/-- Positive grading kills a module of relations equal to its two-parameter multiple. -/
theorem injective_of_graded_kernel_division (x y : R) (f : M →ₗ[R] A)
    (Q : ℕ → M →+ M) (hx : RaisesDegree x Q) (hy : RaisesDegree y Q)
    (hfin : ∀ z, ∃ s : Finset ℕ, z = ∑ n ∈ s, Q n z)
    (hdiv : ∀ z, f z = 0 → ∃ r s, f r = 0 ∧ f s = 0 ∧ z = x • r + y • s) :
    Function.Injective f := by
  have hp : ∀ n z, f z = 0 → Q n z = 0 := by
    intro n
    induction n with
    | zero =>
      intro z hz
      obtain ⟨r, s, _, _, he⟩ := hdiv z hz
      rw [he, map_add, hx.zero, hy.zero, add_zero]
    | succ n ih =>
      intro z hz
      obtain ⟨r, s, hr, hs, he⟩ := hdiv z hz
      rw [he, map_add, hx.succ, hy.succ, ih r hr, ih s hs, smul_zero, smul_zero, add_zero]
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨s, hs⟩ := hfin z
  rw [hs]
  exact Finset.sum_eq_zero fun n _ ↦ hp n z hz

/-- Surjectivity modulo two positive-degree parameters lifts by induction on degree. -/
theorem surjective_of_graded_pair_reduction (x y : R) (f : M →ₗ[R] A)
    (P : ℕ → M →+ M) (Q : ℕ → A →+ A)
    (hf : ∀ n z, Q n (f z) = f (P n z))
    (hx : RaisesDegree x Q) (hy : RaisesDegree y Q)
    (hfin : ∀ a, ∃ s : Finset ℕ, a = ∑ n ∈ s, Q n a)
    (hred : ∀ a, ∃ z r s, a = f z + x • r + y • s) : Function.Surjective f := by
  have hp : ∀ n a, Q n a ∈ LinearMap.range f := by
    intro n
    induction n with
    | zero =>
      intro a
      obtain ⟨z, r, s, he⟩ := hred a
      rw [he, map_add, map_add, hf, hx.zero, hy.zero, add_zero, add_zero]
      exact LinearMap.mem_range_self f _
    | succ n ih =>
      intro a
      obtain ⟨z, r, s, he⟩ := hred a
      rw [he, map_add, map_add, hf, hx.succ, hy.succ]
      exact (LinearMap.range f).add_mem
        ((LinearMap.range f).add_mem (LinearMap.mem_range_self f _)
          ((LinearMap.range f).smul_mem x (ih r)))
        ((LinearMap.range f).smul_mem y (ih s))
  intro a
  obtain ⟨s, hs⟩ := hfin a
  have ha : a ∈ LinearMap.range f := by
    rw [hs]
    exact (LinearMap.range f).sum_mem fun n _ ↦ hp n a
  exact ha

/-- Homogeneous lifts of a basis modulo a regular pair give a basis before reduction,
expressed as bijectivity of the map from the proposed free module. -/
theorem graded_basis_lift_of_regular_pair (x y : R) (f : M →ₗ[R] A)
    (P : ℕ → M →+ M) (Q : ℕ → A →+ A)
    (hf : ∀ n z, Q n (f z) = f (P n z))
    (hPx : RaisesDegree x P) (hPy : RaisesDegree y P)
    (hQx : RaisesDegree x Q) (hQy : RaisesDegree y Q)
    (hM : ∀ z, ∃ s : Finset ℕ, z = ∑ n ∈ s, P n z)
    (hA : ∀ a, ∃ s : Finset ℕ, a = ∑ n ∈ s, Q n a)
    (hreg : ProjectiveRegularPair (algebraMap R A x) (algebraMap R A y))
    (hspan : ∀ a, ∃ z r s, a = f z + x • r + y • s)
    (hker : ∀ z, f z = 0 → ∃ r s, z = x • r + y • s) : Function.Bijective f := by
  have hsurj := surjective_of_graded_pair_reduction x y f P Q hf hQx hQy hA hspan
  exact ⟨injective_of_graded_kernel_division x y f P hPx hPy hM
    (kernel_division_of_regular_pair x y f hsurj hreg hker), hsurj⟩

end GradedPairLifting

/-- Homogeneous polynomial representatives of the Artinian basis. -/
def artinianBasisPolynomial (i : ArtinianBasisIndex) : MvPolynomial (Fin 4) SeedField :=
  Classical.choose (artinianHomogeneousBasis_mem i)

theorem artinianBasisPolynomial_homogeneous (i : ArtinianBasisIndex) :
    (artinianBasisPolynomial i).IsHomogeneous i.1 :=
  (Classical.choose_spec (artinianHomogeneousBasis_mem i)).1

theorem artinianBasisPolynomial_mk (i : ArtinianBasisIndex) :
    Ideal.Quotient.mk QcrSeedTrace.seedIdeal4 (artinianBasisPolynomial i) =
      artinianHomogeneousBasis i :=
  (Classical.choose_spec (artinianHomogeneousBasis_mem i)).2

theorem include4_isHomogeneous {R : Type*} [CommRing R] {d : ℕ}
    {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous d) :
    (QcrSeedTrace.include4 p).IsHomogeneous d := by
  change (MvPolynomial.aeval
    ![MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4,
      (MvPolynomial.X 5 : MvPolynomial (Fin 6) R)] p).IsHomogeneous d
  simpa only [Nat.one_mul] using hp.aeval (n := 1)
    ![MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4,
      (MvPolynomial.X 5 : MvPolynomial (Fin 6) R)]
    (by intro i; fin_cases i <;> exact MvPolynomial.isHomogeneous_X R _)

def seedBasisLift (i : ArtinianBasisIndex) : QcrSeedTraceST.SeedCurve :=
  QcrSeedTraceST.curveMap (QcrSeedTrace.include4 (artinianBasisPolynomial i))

theorem seedBasisLift_mem (i : ArtinianBasisIndex) :
    seedBasisLift i ∈ seedCurveGrading i.1 :=
  ⟨_, include4_isHomogeneous (artinianBasisPolynomial_homogeneous i), rfl⟩

/-- Reduction of the seed curve by its two projection parameters. -/
def seedArtinianReduction : QcrSeedTraceST.SeedCurve →ₐ[SeedField] QcrSeedTrace.ArtinianSeed :=
  seedArtinianQuotEquiv.toAlgHom.comp
    (Ideal.Quotient.mkₐ SeedField (twoPowerIdeal seedEll0 seedEll1 1 1))

theorem seedArtinianReduction_lift (i : ArtinianBasisIndex) :
    seedArtinianReduction (seedBasisLift i) = artinianHomogeneousBasis i := by
  change Ideal.Quotient.mk QcrSeedTrace.seedIdeal4
    (QcrSeedTrace.eliminate (QcrSeedTrace.include4 (artinianBasisPolynomial i))) = _
  have he : (QcrSeedTrace.eliminate (R := SeedField)).comp QcrSeedTrace.include4 =
      AlgHom.id SeedField (MvPolynomial (Fin 4) SeedField) := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;> simp [QcrSeedTrace.eliminate, QcrSeedTrace.include4]
  rw [show QcrSeedTrace.eliminate (QcrSeedTrace.include4 (artinianBasisPolynomial i)) =
    artinianBasisPolynomial i from DFunLike.congr_fun he _, artinianBasisPolynomial_mk]

theorem seedArtinianReduction_eq_zero (a : QcrSeedTraceST.SeedCurve) :
    seedArtinianReduction a = 0 ↔ ∃ r s, a = seedEll0 * r + seedEll1 * s := by
  change seedArtinianQuotEquiv (Ideal.Quotient.mk _ a) = 0 ↔ _
  rw [map_eq_zero_iff _ seedArtinianQuotEquiv.injective, Ideal.Quotient.eq_zero_iff_mem,
    mem_twoPowerIdeal]
  simp only [pow_one]

abbrev SeedParameterRing := MvPolynomial (Fin 2) SeedField

def seedParameterMap : SeedParameterRing →ₐ[SeedField] QcrSeedTraceST.SeedCurve :=
  MvPolynomial.aeval ![seedEll0, seedEll1]

instance seedParameterAlgebra : Algebra SeedParameterRing QcrSeedTraceST.SeedCurve :=
  seedParameterMap.toRingHom.toAlgebra

theorem seedParameterMap_X0 : algebraMap SeedParameterRing QcrSeedTraceST.SeedCurve
    (MvPolynomial.X 0) = seedEll0 := MvPolynomial.aeval_X _ _

theorem seedParameterMap_X1 : algebraMap SeedParameterRing QcrSeedTraceST.SeedCurve
    (MvPolynomial.X 1) = seedEll1 := MvPolynomial.aeval_X _ _

def seedBasisMap : (ArtinianBasisIndex → SeedParameterRing) →ₗ[SeedParameterRing]
    QcrSeedTraceST.SeedCurve := Fintype.linearCombination SeedParameterRing seedBasisLift

theorem seedArtinianReduction_parameter (p : SeedParameterRing) :
    seedArtinianReduction (seedParameterMap p) =
      algebraMap SeedField QcrSeedTrace.ArtinianSeed (MvPolynomial.constantCoeff p) := by
  have he : seedArtinianReduction.comp seedParameterMap =
      (Algebra.ofId SeedField QcrSeedTrace.ArtinianSeed).comp
        (MvPolynomial.aeval (fun _ : Fin 2 ↦ (0 : SeedField))) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;>
      simp only [AlgHom.comp_apply, seedParameterMap, MvPolynomial.aeval_X,
        map_zero]
    · exact (seedArtinianReduction_eq_zero seedEll0).mpr ⟨1, 0, by ring⟩
    · exact (seedArtinianReduction_eq_zero seedEll1).mpr ⟨0, 1, by ring⟩
  have hp := DFunLike.congr_fun he p
  change seedArtinianReduction (seedParameterMap p) =
    algebraMap SeedField QcrSeedTrace.ArtinianSeed
      (MvPolynomial.aeval (fun _ : Fin 2 ↦ (0 : SeedField)) p) at hp
  rw [MvPolynomial.aeval_zero'] at hp
  exact hp

theorem seedArtinianReduction_basisMap (z : ArtinianBasisIndex → SeedParameterRing) :
    seedArtinianReduction (seedBasisMap z) =
      ∑ i, MvPolynomial.constantCoeff (z i) • artinianHomogeneousBasis i := by
  simp only [seedBasisMap, Fintype.linearCombination_apply, map_sum, Algebra.smul_def,
    map_mul, seedArtinianReduction_lift]
  change (∑ i, seedArtinianReduction (seedParameterMap (z i)) * _) = _
  simp only [seedArtinianReduction_parameter]
  apply Finset.sum_congr rfl
  intro i _
  exact (Algebra.smul_def (MvPolynomial.constantCoeff (z i))
    (artinianHomogeneousBasis i)).symm

theorem polynomial_pair_division {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 2) R) (hp : MvPolynomial.constantCoeff p = 0) :
    ∃ r s, p = MvPolynomial.X 0 * r + MvPolynomial.X 1 * s := by
  have h (q : MvPolynomial (Fin 2) R) : ∃ r s,
      q = MvPolynomial.C (MvPolynomial.constantCoeff q) +
        MvPolynomial.X 0 * r + MvPolynomial.X 1 * s := by
    induction q using MvPolynomial.induction_on with
    | C c => exact ⟨0, 0, by simp⟩
    | add p q hp hq =>
      obtain ⟨r, s, hr⟩ := hp
      obtain ⟨u, v, hu⟩ := hq
      refine ⟨r + u, s + v, ?_⟩
      simp only [map_add]
      linear_combination hr + hu
    | mul_X p j _ =>
      fin_cases j
      · exact ⟨p, 0, by simp [mul_comm]⟩
      · exact ⟨0, p, by simp [mul_comm]⟩
  obtain ⟨r, s, he⟩ := h p
  exact ⟨r, s, by simpa only [hp, map_zero, zero_add] using he⟩

theorem seedBasisMap_reduction_spans (a : QcrSeedTraceST.SeedCurve) :
    ∃ z r s, a = seedBasisMap z +
      (MvPolynomial.X 0 : SeedParameterRing) • r +
      (MvPolynomial.X 1 : SeedParameterRing) • s := by
  let z : ArtinianBasisIndex → SeedParameterRing := fun i ↦
    MvPolynomial.C (artinianHomogeneousBasis.repr (seedArtinianReduction a) i)
  have he : seedArtinianReduction (a - seedBasisMap z) = 0 := by
    rw [map_sub, seedArtinianReduction_basisMap]
    simp only [z, MvPolynomial.constantCoeff_C, artinianHomogeneousBasis.sum_repr, sub_self]
  obtain ⟨r, s, hrs⟩ := (seedArtinianReduction_eq_zero _).mp he
  refine ⟨z, r, s, ?_⟩
  simp only [Algebra.smul_def, seedParameterMap_X0, seedParameterMap_X1]
  linear_combination hrs

theorem seedBasisMap_reduction_kernel (z : ArtinianBasisIndex → SeedParameterRing)
    (hz : seedBasisMap z = 0) :
    ∃ r s, z = (MvPolynomial.X 0 : SeedParameterRing) • r +
      (MvPolynomial.X 1 : SeedParameterRing) • s := by
  classical
  have he : (∑ i, MvPolynomial.constantCoeff (z i) • artinianHomogeneousBasis i) = 0 := by
    rw [← seedArtinianReduction_basisMap, hz, map_zero]
  have hc (i : ArtinianBasisIndex) : MvPolynomial.constantCoeff (z i) = 0 := by
    have hi := congrArg (fun a ↦ artinianHomogeneousBasis.repr a i) he
    rw [artinianHomogeneousBasis.repr_sum_self] at hi
    simpa using hi
  choose r s hrs using fun i ↦ polynomial_pair_division (z i) (hc i)
  exact ⟨r, s, funext hrs⟩

def seedCurveProjection (n : ℕ) : QcrSeedTraceST.SeedCurve →+ QcrSeedTraceST.SeedCurve :=
  (GradedAlgebra.proj seedCurveGrading n).toAddMonoidHom

theorem seedCurveProjection_of_mem (n d : ℕ) (a : QcrSeedTraceST.SeedCurve)
    (ha : a ∈ seedCurveGrading d) :
    seedCurveProjection n a = if n = d then a else 0 := by
  by_cases h : n = d
  · subst n
    exact (DirectSum.decompose_of_mem_same seedCurveGrading ha).trans (ite_eq_left rfl).symm
  · exact (DirectSum.decompose_of_mem_ne seedCurveGrading ha (Ne.symm h)).trans
      (ite_eq_right h).symm

theorem seedCurveProjection_raisesDegree (j : Fin 2) :
    RaisesDegree (MvPolynomial.X j : SeedParameterRing) seedCurveProjection := by
  have hm : seedParameterMap (MvPolynomial.X j) ∈ seedCurveGrading 1 := by
    rw [seedParameterMap, MvPolynomial.aeval_X]
    fin_cases j
    · exact seedEll0_mem
    · exact seedEll1_mem
  constructor
  · intro z
    exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le seedCurveGrading hm (by omega)
  · intro n z
    change (DirectSum.decompose seedCurveGrading (seedParameterMap (MvPolynomial.X j) * z)
      (n + 1) : QcrSeedTraceST.SeedCurve) = _
    rw [show n + 1 = 1 + n by omega]
    exact DirectSum.coe_decompose_mul_add_of_left_mem seedCurveGrading hm

theorem shiftedHomogeneousComponent_C {R σ : Type*} [CommRing R]
    (s n : ℕ) (c : R) :
    shiftedHomogeneousComponent (σ := σ) s n (MvPolynomial.C c) =
      if n = s then MvPolynomial.C c else 0 := by
  by_cases hsn : s ≤ n
  · rw [shiftedHomogeneousComponent, ite_eq_left hsn,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C σ c)]
    by_cases h : n = s
    · subst n
      simp only [Nat.sub_self]
    · simp only [ite_eq_right h, ite_eq_right (show n - s ≠ 0 by omega)]
  · simp only [shiftedHomogeneousComponent, ite_eq_right hsn, LinearMap.zero_apply,
      ite_eq_right (show n ≠ s by omega)]

theorem seedParameterMap_mem {d : ℕ} {p : SeedParameterRing} (hp : p.IsHomogeneous d) :
    seedParameterMap p ∈ seedCurveGrading d := by
  let f : SeedParameterRing →ₐ[SeedField] QcrSeedTraceST.P :=
    MvPolynomial.aeval ![QcrSeedTrace.ell0, QcrSeedTrace.ell1]
  have hf : seedParameterMap = QcrSeedTraceST.curveMap.comp f := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;> simp [seedParameterMap, f, seedEll0, seedEll1]
  have hlin : ∀ j : Fin 2,
      (![QcrSeedTrace.ell0, QcrSeedTrace.ell1] j : QcrSeedTraceST.P).IsHomogeneous 1 := by
    intro j
    fin_cases j <;>
      exact ((MvPolynomial.isHomogeneous_X SeedField _).add
        (MvPolynomial.isHomogeneous_X SeedField _)).add
          (MvPolynomial.isHomogeneous_X SeedField _)
  refine ⟨f p, ?_, DFunLike.congr_fun hf p |>.symm⟩
  change (f p).IsHomogeneous d
  simpa only [f, Nat.one_mul] using hp.aeval (n := 1) _ hlin

def seedParameterGradedMap :
    MvPolynomial.homogeneousSubmodule (Fin 2) SeedField →+*ᵍ seedCurveGrading where
  __ := seedParameterMap.toRingHom
  map_mem := seedParameterMap_mem

theorem seedParameterMap_projection (n : ℕ) (p : SeedParameterRing) :
    seedCurveProjection n (seedParameterMap p) =
      seedParameterMap (MvPolynomial.homogeneousComponent n p) := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) SeedField) :=
    MvPolynomial.gradedAlgebra
  have hd : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 2) SeedField)
      p n : SeedParameterRing) = MvPolynomial.homogeneousComponent n p :=
    MvPolynomial.decomposition.decompose'_apply p n
  change (DirectSum.decompose seedCurveGrading (seedParameterGradedMap p) n :
    QcrSeedTraceST.SeedCurve) = seedParameterGradedMap (MvPolynomial.homogeneousComponent n p)
  exact (seedParameterGradedMap.map_directSumDecompose (x := p) (i := n)).symm.trans
    (congrArg seedParameterGradedMap hd)

theorem seedBasisLift_projection (i : ArtinianBasisIndex) (p : SeedParameterRing) :
    ∀ n, seedCurveProjection n (seedParameterMap p * seedBasisLift i) =
      seedParameterMap (shiftedHomogeneousComponent i.1 n p) * seedBasisLift i := by
  intro n
  by_cases hn : i.1.val ≤ n
  · change (DirectSum.decompose seedCurveGrading
      (seedParameterMap p * seedBasisLift i) n : QcrSeedTraceST.SeedCurve) = _
    rw [DirectSum.coe_decompose_mul_of_right_mem_of_le seedCurveGrading
      (seedBasisLift_mem i) hn]
    change seedCurveProjection (n - i.1.val) (seedParameterMap p) * seedBasisLift i = _
    rw [seedParameterMap_projection, shiftedHomogeneousComponent, ite_eq_left hn]
  · change (DirectSum.decompose seedCurveGrading
      (seedParameterMap p * seedBasisLift i) n : QcrSeedTraceST.SeedCurve) = _
    rw [DirectSum.coe_decompose_mul_of_right_mem_of_not_le seedCurveGrading
      (seedBasisLift_mem i) hn, shiftedHomogeneousComponent, ite_eq_right hn,
      LinearMap.zero_apply, map_zero, zero_mul]

def seedBasisProjection : ℕ → (ArtinianBasisIndex → SeedParameterRing) →+
    (ArtinianBasisIndex → SeedParameterRing) :=
  piDegreeProjection (fun i n ↦ (shiftedHomogeneousComponent i.1.val n).toAddMonoidHom)

theorem seedBasisMap_projection (n : ℕ) (z : ArtinianBasisIndex → SeedParameterRing) :
    seedCurveProjection n (seedBasisMap z) = seedBasisMap (seedBasisProjection n z) := by
  simp only [seedBasisMap, Fintype.linearCombination_apply, map_sum, Algebra.smul_def]
  exact Finset.sum_congr rfl fun i _ ↦ seedBasisLift_projection i (z i) n

/-- The homogeneous Artinian lifts form a free basis over the two projection parameters. -/
theorem seedBasisMap_bijective : Function.Bijective seedBasisMap := by
  classical
  apply graded_basis_lift_of_regular_pair (MvPolynomial.X 0) (MvPolynomial.X 1)
    seedBasisMap seedBasisProjection seedCurveProjection seedBasisMap_projection
  · exact RaisesDegree.pi fun i ↦ shiftedHomogeneousComponent_raisesDegree
      (MvPolynomial.isHomogeneous_X SeedField 0) i.1.val
  · exact RaisesDegree.pi fun i ↦ shiftedHomogeneousComponent_raisesDegree
      (MvPolynomial.isHomogeneous_X SeedField 1) i.1.val
  · exact seedCurveProjection_raisesDegree 0
  · exact seedCurveProjection_raisesDegree 1
  · exact finite_sum_of_reconstructs _
      (sum_piDegreeProjection _ fun i ↦ shiftedHomogeneousComponent_reconstructs i.1.val)
  · intro a
    exact ⟨(DirectSum.decompose seedCurveGrading a).support,
      (DirectSum.sum_support_decompose seedCurveGrading a).symm⟩
  · simpa only [seedParameterMap_X0, seedParameterMap_X1] using seedRegularPair
  · exact seedBasisMap_reduction_spans
  · exact seedBasisMap_reduction_kernel

def seedParameterBasis :
    Module.Basis ArtinianBasisIndex SeedParameterRing QcrSeedTraceST.SeedCurve :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective seedBasisMap seedBasisMap_bijective).symm

instance seedCurve_parameter_free : Module.Free SeedParameterRing QcrSeedTraceST.SeedCurve :=
  Module.Free.of_basis seedParameterBasis

instance seedCurve_parameter_finite : Module.Finite SeedParameterRing QcrSeedTraceST.SeedCurve :=
  Module.Finite.of_basis seedParameterBasis

theorem seedCurve_parameter_finrank :
    Module.finrank SeedParameterRing QcrSeedTraceST.SeedCurve = 80 := by
  rw [Module.finrank_eq_card_basis seedParameterBasis, artinianBasisIndex_card]

theorem seedParameterBasis_apply (i : ArtinianBasisIndex) :
    seedParameterBasis i = seedBasisLift i := by
  classical
  change Module.Basis.ofEquivFun
    (LinearEquiv.ofBijective seedBasisMap seedBasisMap_bijective).symm i = _
  rw [Module.Basis.coe_ofEquivFun]
  change seedBasisMap (Pi.single i 1) = _
  simp only [seedBasisMap, Fintype.linearCombination_apply_single, one_smul]

theorem seedCurve_parameter_trace_one :
    Algebra.trace SeedParameterRing QcrSeedTraceST.SeedCurve 1 = 80 := by
  simpa only [map_one, seedCurve_parameter_finrank, nsmul_eq_mul, mul_one, Nat.cast_ofNat] using
    Algebra.trace_algebraMap (R := SeedParameterRing) (S := QcrSeedTraceST.SeedCurve) 1

instance seedParameterTower :
    IsScalarTower SeedField SeedParameterRing QcrSeedTraceST.SeedCurve :=
  IsScalarTower.of_algebraMap_eq fun c ↦ (MvPolynomial.aeval_C _ c).symm

abbrev SeedBasisDegree (d : ℕ) :=
  ∀ i : ArtinianBasisIndex, DegreePiece SeedField (Fin 2) i.1.val d

def seedDegreeExpand (d : ℕ) : SeedBasisDegree d →ₗ[SeedField]
    (ArtinianBasisIndex → SeedParameterRing) :=
  LinearMap.pi fun i ↦ (pieceExpand SeedField (Fin 2) i.1.val d).comp (LinearMap.proj i)

def seedDegreeProject (d : ℕ) : (ArtinianBasisIndex → SeedParameterRing) →ₗ[SeedField]
    SeedBasisDegree d :=
  LinearMap.pi fun i ↦ (pieceProject SeedField (Fin 2) i.1.val d).comp (LinearMap.proj i)

theorem seedDegreeProject_expand (d : ℕ) (z : SeedBasisDegree d) :
    seedDegreeProject d (seedDegreeExpand d z) = z :=
  funext fun i ↦ pieceProject_expand SeedField (Fin 2) i.1.val d (z i)

theorem seedDegreeExpand_project (d : ℕ) (z : ArtinianBasisIndex → SeedParameterRing) :
    seedDegreeExpand d (seedDegreeProject d z) = seedBasisProjection d z :=
  funext fun i ↦ pieceExpand_project SeedField (Fin 2) i.1.val d (z i)

theorem seedDegreeExpand_projection (d : ℕ) (z : SeedBasisDegree d) :
    seedBasisProjection d (seedDegreeExpand d z) = seedDegreeExpand d z := by
  rw [← seedDegreeExpand_project, seedDegreeProject_expand]

theorem seedBasisMap_degree_mem (d : ℕ) (z : SeedBasisDegree d) :
    seedBasisMap (seedDegreeExpand d z) ∈ seedCurveGrading d := by
  have he : seedCurveProjection d (seedBasisMap (seedDegreeExpand d z)) =
      seedBasisMap (seedDegreeExpand d z) := by
    rw [seedBasisMap_projection, seedDegreeExpand_projection]
  rw [← he]
  exact (DirectSum.decompose seedCurveGrading _ d).property

/-- The homogeneous part of the free parameter-module presentation. -/
def seedDegreeBasisMap (d : ℕ) : SeedBasisDegree d →ₗ[SeedField] seedCurveGrading d :=
  ((seedBasisMap.restrictScalars SeedField).comp (seedDegreeExpand d)).codRestrict
    (seedCurveGrading d) (seedBasisMap_degree_mem d)

theorem seedDegreeBasisMap_bijective (d : ℕ) : Function.Bijective (seedDegreeBasisMap d) := by
  constructor
  · intro z w h
    have he := seedBasisMap_bijective.1 (congrArg Subtype.val h)
    exact Function.LeftInverse.injective (seedDegreeProject_expand d) he
  · intro a
    obtain ⟨z, hz⟩ := seedBasisMap_bijective.2 a
    refine ⟨seedDegreeProject d z, Subtype.ext ?_⟩
    change seedBasisMap (seedDegreeExpand d (seedDegreeProject d z)) = a
    rw [seedDegreeExpand_project, ← seedBasisMap_projection, hz]
    exact DirectSum.decompose_of_mem_same seedCurveGrading a.property

def seedDegreeBasisEquiv (d : ℕ) : SeedBasisDegree d ≃ₗ[SeedField] seedCurveGrading d :=
  LinearEquiv.ofBijective (seedDegreeBasisMap d) (seedDegreeBasisMap_bijective d)

abbrev HomogeneousBasisIndex (d : ℕ) :=
  Σ i : ArtinianBasisIndex, DegreeMonomial (Fin 2) i.1.val d

instance homogeneousBasisIndex_finite (d : ℕ) : Finite (HomogeneousBasisIndex d) := inferInstance

/-- The seed degree basis consists of all parameter monomials of the required shifted degree. -/
def seedHomogeneousBasis (d : ℕ) :
    Module.Basis (HomogeneousBasisIndex d) SeedField (seedCurveGrading d) :=
  (Pi.basis fun i : ArtinianBasisIndex ↦
    (Finsupp.basisSingleOne : Module.Basis (DegreeMonomial (Fin 2) i.1.val d)
      SeedField (DegreePiece SeedField (Fin 2) i.1.val d))).map
      (seedDegreeBasisEquiv d)

theorem pieceExpand_single {R σ : Type*} [CommRing R] (s d : ℕ)
    (m : DegreeMonomial σ s d) (c : R) :
    pieceExpand R σ s d (Finsupp.single m c) = MvPolynomial.monomial m.1 c := by
  simp only [pieceExpand, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rfl

theorem seedDegreeExpand_single (d : ℕ) (i : ArtinianBasisIndex)
    (v : DegreePiece SeedField (Fin 2) i.1.val d) :
    seedDegreeExpand d (Pi.single (M := fun i : ArtinianBasisIndex ↦
      DegreePiece SeedField (Fin 2) i.1.val d) i v) =
      Pi.single i (pieceExpand SeedField (Fin 2) i.1.val d v) := by
  classical
  apply funext
  intro j
  change pieceExpand SeedField (Fin 2) j.1.val d
    (Pi.single (M := fun i : ArtinianBasisIndex ↦ DegreePiece SeedField (Fin 2) i.1.val d)
      i v j) = _
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (M := fun i : ArtinianBasisIndex ↦
      DegreePiece SeedField (Fin 2) i.1.val d) h v, map_zero, Pi.single_eq_of_ne h]

theorem seedHomogeneousBasis_apply (d : ℕ) (j : HomogeneousBasisIndex d) :
    (seedHomogeneousBasis d j : QcrSeedTraceST.SeedCurve) =
      seedParameterMap (MvPolynomial.monomial j.2.val 1) * seedBasisLift j.1 := by
  classical
  change seedBasisMap (seedDegreeExpand d
    ((Pi.basis fun i : ArtinianBasisIndex ↦
      (Finsupp.basisSingleOne : Module.Basis (DegreeMonomial (Fin 2) i.1.val d)
        SeedField (DegreePiece SeedField (Fin 2) i.1.val d))) j)) = _
  rw [Pi.basis_apply, seedDegreeExpand_single]
  change seedBasisMap (Pi.single j.1
    (pieceExpand SeedField (Fin 2) j.1.1.val d (Finsupp.single j.2 1))) = _
  rw [pieceExpand_single]
  exact Fintype.linearCombination_apply_single SeedParameterRing seedBasisLift j.1 _

theorem seedLocalEval_surjective : Function.Surjective seedLocalEval := by
  intro a
  obtain ⟨p, hp⟩ := seedBaseEval_surjective a
  exact ⟨algebraMap SeedBase SeedLocalRing p, (seedLocalEval_algebraMap p).trans hp⟩

theorem homogeneousComponent_map {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (d : ℕ) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (MvPolynomial.homogeneousComponent d p) =
      MvPolynomial.homogeneousComponent d (MvPolynomial.map φ p) := by
  classical
  ext m
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
  split_ifs <;> simp only [map_zero]

/-- Homogeneous coefficient lifts to the seed-local ring. -/
def localArtinianBasisPolynomial (i : ArtinianBasisIndex) : MvPolynomial (Fin 4) SeedLocalRing :=
  MvPolynomial.homogeneousComponent i.1
    (Classical.choose (MvPolynomial.map_surjective seedLocalEval seedLocalEval_surjective
      (artinianBasisPolynomial i)))

theorem localArtinianBasisPolynomial_homogeneous (i : ArtinianBasisIndex) :
    (localArtinianBasisPolynomial i).IsHomogeneous i.1 :=
  MvPolynomial.homogeneousComponent_mem _ _

theorem localArtinianBasisPolynomial_specialize (i : ArtinianBasisIndex) :
    MvPolynomial.map seedLocalEval (localArtinianBasisPolynomial i) =
      artinianBasisPolynomial i := by
  rw [localArtinianBasisPolynomial, homogeneousComponent_map,
    Classical.choose_spec (MvPolynomial.map_surjective seedLocalEval seedLocalEval_surjective
      (artinianBasisPolynomial i)),
    MvPolynomial.homogeneousComponent_eq_self (artinianBasisPolynomial_homogeneous i)]

theorem include4_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : MvPolynomial (Fin 4) R) :
    MvPolynomial.map φ (QcrSeedTrace.include4 p) =
      QcrSeedTrace.include4 (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [QcrSeedTrace.include4]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, MvPolynomial.map_X]
    congr 1
    fin_cases j <;> simp [QcrSeedTrace.include4]

def localBasisPolynomial (i : ArtinianBasisIndex) : MvPolynomial (Fin 6) SeedLocalRing :=
  QcrSeedTrace.include4 (localArtinianBasisPolynomial i)

theorem localBasisPolynomial_homogeneous (i : ArtinianBasisIndex) :
    (localBasisPolynomial i).IsHomogeneous i.1 :=
  include4_isHomogeneous (localArtinianBasisPolynomial_homogeneous i)

theorem localBasisPolynomial_specialize (i : ArtinianBasisIndex) :
    MvPolynomial.map seedLocalEval (localBasisPolynomial i) =
      QcrSeedTrace.include4 (artinianBasisPolynomial i) := by
  rw [localBasisPolynomial, include4_map, localArtinianBasisPolynomial_specialize]

def localBasisLift (i : ArtinianBasisIndex) : LocalCurve :=
  Ideal.Quotient.mk (curveIdeal localB localQ) (localBasisPolynomial i)

theorem localBasisLift_mem (i : ArtinianBasisIndex) :
    localBasisLift i ∈ localCurveGrading i.1 :=
  ⟨_, localBasisPolynomial_homogeneous i, rfl⟩

section DegreeBaseChangeEvaluation

variable {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem degreeCokerEquiv_mk (d : ℕ)
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R))
    (hpf : ∀ i, (pf5 B i).IsHomogeneous 4) (q : MvPolynomial σ R)
    (hq : q.IsHomogeneous 2) (z : DegreePiece R σ 0 d) :
    (degreeCokerEquiv d B hpf q hq (Submodule.Quotient.mk z) :
      MvPolynomial σ R ⧸ curveIdeal B q) =
      Ideal.Quotient.mk (curveIdeal B q) (pieceExpand R σ 0 d z) := rfl

theorem degreeCokerEquivOfIdeal_eq_mk (d : ℕ) (J : Ideal (MvPolynomial σ R))
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R))
    (hpf : ∀ i, (pf5 B i).IsHomogeneous 4) (q : MvPolynomial σ R)
    (hq : q.IsHomogeneous 2) (hJ : curveIdeal B q = J) (z : DegreePiece R σ 0 d) :
    (degreeCokerEquivOfIdeal_eq d J B hpf q hq hJ (Submodule.Quotient.mk z) :
      MvPolynomial σ R ⧸ J) = Ideal.Quotient.mk J (pieceExpand R σ 0 d z) := by
  subst J
  rfl

theorem degreeCokerBaseChangeEquiv_tmul_mk (d : ℕ)
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ R)) (q : MvPolynomial σ R)
    (B' : Matrix (Fin 5) (Fin 5) (MvPolynomial σ S)) (q' : MvPolynomial σ S)
    (hB : B.map (MvPolynomial.map (algebraMap R S)) = B')
    (hq : MvPolynomial.map (algebraMap R S) q = q') (z : DegreePiece R σ 0 d) :
    degreeCokerBaseChangeEquiv R S σ d B q B' q' hB hq
      (1 ⊗ₜ[R] Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (degreeBaseChange R σ 0 d S z) := by
  subst B'
  subst q'
  change (degreeCokerBaseChange_isBaseChange R S σ d B q).equiv
    (1 ⊗ₜ[R] Submodule.Quotient.mk z) = _
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

end DegreeBaseChangeEvaluation

theorem localCurveGrading_seedEquiv_coker (d : ℕ) (z : DegreePiece SeedLocalRing (Fin 6) 0 d) :
    localCurveGrading_seedEquiv d
      (1 ⊗ₜ[SeedLocalRing] localDegreeCokerEquiv d (Submodule.Quotient.mk z)) =
      seedDegreeCokerEquiv d
        (Submodule.Quotient.mk (degreeBaseChange SeedLocalRing (Fin 6) 0 d SeedField z)) := by
  rw [localCurveGrading_seedEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  rw [localDegree_seedEquiv, degreeCokerBaseChangeEquiv_tmul_mk]

/-- The previously constructed homogeneous base change is coefficient specialization. -/
theorem localCurveGrading_seedEquiv_polynomial (d : ℕ)
    (p : MvPolynomial (Fin 6) SeedLocalRing) (hp : p.IsHomogeneous d) :
    (localCurveGrading_seedEquiv d (1 ⊗ₜ[SeedLocalRing]
      (⟨Ideal.Quotient.mk (curveIdeal localB localQ) p, ⟨p, hp, rfl⟩⟩ : localCurveGrading d)) :
        QcrSeedTraceST.SeedCurve) = QcrSeedTraceST.curveMap (MvPolynomial.map seedLocalEval p) := by
  let z := pieceProject SeedLocalRing (Fin 6) 0 d p
  have hz : pieceExpand SeedLocalRing (Fin 6) 0 d z = p := by
    rw [pieceExpand_project]
    simpa only [shiftedHomogeneousComponent, Nat.zero_le, ↓reduceIte, Nat.sub_zero] using
      MvPolynomial.homogeneousComponent_eq_self hp
  have he : localDegreeCokerEquiv d (Submodule.Quotient.mk z) =
      (⟨Ideal.Quotient.mk (curveIdeal localB localQ) p, ⟨p, hp, rfl⟩⟩ : localCurveGrading d) := by
    apply Subtype.ext
    change Ideal.Quotient.mk (curveIdeal localB localQ)
      (pieceExpand SeedLocalRing (Fin 6) 0 d z) = _
    rw [hz]
  rw [← he, localCurveGrading_seedEquiv_coker]
  change (seedDegreeCokerEquiv d (Submodule.Quotient.mk
    (degreeBaseChange SeedLocalRing (Fin 6) 0 d SeedField z)) : QcrSeedTraceST.SeedCurve) = _
  calc
    _ = Ideal.Quotient.mk QcrSeedTraceST.curveIdeal
        (pieceExpand SeedField (Fin 6) 0 d
          (degreeBaseChange SeedLocalRing (Fin 6) 0 d SeedField z)) :=
      degreeCokerEquivOfIdeal_eq_mk d QcrSeedTraceST.curveIdeal seedB6
        seedPf6_homogeneous seedQ6 seedQ6_homogeneous seedB6_curveIdeal _
    _ = _ := congrArg QcrSeedTraceST.curveMap
      ((pieceExpand_map SeedLocalRing (Fin 6) 0 d seedLocalEval z).trans
        (congrArg (MvPolynomial.map seedLocalEval) hz))

def parameterMonomial {R : Type*} [CommRing R] (m : Fin 2 →₀ ℕ) : MvPolynomial (Fin 6) R :=
  QcrSeedTrace.ell0 ^ m 0 * QcrSeedTrace.ell1 ^ m 1

theorem parameterMonomial_homogeneous {R : Type*} [CommRing R] (m : Fin 2 →₀ ℕ) :
    (parameterMonomial (R := R) m).IsHomogeneous m.degree := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  simpa only [parameterMonomial, QcrSeedTrace.ell0, QcrSeedTrace.ell1, Nat.one_mul] using
    (((MvPolynomial.isHomogeneous_X R 0).add (MvPolynomial.isHomogeneous_X R 2)).add
    (MvPolynomial.isHomogeneous_X R 4)).pow (m 0) |>.mul
      ((((MvPolynomial.isHomogeneous_X R 1).add (MvPolynomial.isHomogeneous_X R 3)).add
        (MvPolynomial.isHomogeneous_X R 5)).pow (m 1))

theorem parameterMonomial_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (m : Fin 2 →₀ ℕ) :
    MvPolynomial.map φ (parameterMonomial m) = parameterMonomial m := by
  simp only [parameterMonomial, QcrSeedTrace.ell0, QcrSeedTrace.ell1,
    map_mul, map_pow, map_add, MvPolynomial.map_X]

theorem seedParameterMap_monomial (m : Fin 2 →₀ ℕ) :
    seedParameterMap (MvPolynomial.monomial m 1) =
      QcrSeedTraceST.curveMap (parameterMonomial (R := SeedField) m) := by
  rw [seedParameterMap, MvPolynomial.aeval_monomial]
  simp only [map_one, one_mul, parameterMonomial, map_mul, map_pow]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  rfl

def localHomogeneousPolynomial (d : ℕ) (j : HomogeneousBasisIndex d) :
    MvPolynomial (Fin 6) SeedLocalRing :=
  parameterMonomial j.2.val * localBasisPolynomial j.1

theorem localHomogeneousPolynomial_homogeneous (d : ℕ) (j : HomogeneousBasisIndex d) :
    (localHomogeneousPolynomial d j).IsHomogeneous d := by
  have he : j.2.val.degree + j.1.1.val = d := (Nat.add_comm _ _).trans j.2.property
  have h := (parameterMonomial_homogeneous (R := SeedLocalRing) j.2.val).mul
    (localBasisPolynomial_homogeneous j.1)
  simpa only [localHomogeneousPolynomial, he] using h

def localHomogeneousLift (d : ℕ) (j : HomogeneousBasisIndex d) : localCurveGrading d :=
  ⟨Ideal.Quotient.mk (curveIdeal localB localQ) (localHomogeneousPolynomial d j),
    ⟨_, localHomogeneousPolynomial_homogeneous d j, rfl⟩⟩

theorem localHomogeneousPolynomial_specialize (d : ℕ) (j : HomogeneousBasisIndex d) :
    MvPolynomial.map seedLocalEval (localHomogeneousPolynomial d j) =
      parameterMonomial (R := SeedField) j.2.val *
        QcrSeedTrace.include4 (artinianBasisPolynomial j.1) :=
  (map_mul (MvPolynomial.map seedLocalEval)
    (parameterMonomial (R := SeedLocalRing) j.2.val) (localBasisPolynomial j.1)).trans
    (congrArg₂ (· * ·) (parameterMonomial_map seedLocalEval j.2.val)
      (localBasisPolynomial_specialize j.1))

theorem localHomogeneousLift_specialize_value (d : ℕ) (j : HomogeneousBasisIndex d) :
    (localCurveGrading_seedEquiv d ((1 : SeedField) ⊗ₜ[SeedLocalRing]
      (localHomogeneousLift d j : localCurveGrading d)) :
      QcrSeedTraceST.SeedCurve) = QcrSeedTraceST.curveMap
        (MvPolynomial.map seedLocalEval (localHomogeneousPolynomial d j)) := by
  have h := localCurveGrading_seedEquiv_polynomial d (localHomogeneousPolynomial d j)
    (localHomogeneousPolynomial_homogeneous d j)
  have he : localHomogeneousLift d j =
      (⟨Ideal.Quotient.mk (curveIdeal localB localQ) (localHomogeneousPolynomial d j),
        ⟨_, localHomogeneousPolynomial_homogeneous d j, rfl⟩⟩ : localCurveGrading d) := rfl
  exact (congrArg (fun x : localCurveGrading d ↦
    (localCurveGrading_seedEquiv d ((1 : SeedField) ⊗ₜ[SeedLocalRing] x) :
      QcrSeedTraceST.SeedCurve)) he).trans h

theorem localHomogeneousLift_specialize (d : ℕ) (j : HomogeneousBasisIndex d) :
    localCurveGrading_seedEquiv d ((1 : SeedField) ⊗ₜ[SeedLocalRing]
      (localHomogeneousLift d j : localCurveGrading d)) =
      seedHomogeneousBasis d j := by
  apply Subtype.ext
  calc
    _ = QcrSeedTraceST.curveMap (MvPolynomial.map seedLocalEval
        (localHomogeneousPolynomial d j)) :=
      localHomogeneousLift_specialize_value d j
    _ = QcrSeedTraceST.curveMap (parameterMonomial (R := SeedField) j.2.val) *
        seedBasisLift j.1 := by
      exact (congrArg QcrSeedTraceST.curveMap (localHomogeneousPolynomial_specialize d j)).trans
        (map_mul QcrSeedTraceST.curveMap _ _)
    _ = seedParameterMap (MvPolynomial.monomial j.2.val 1) * seedBasisLift j.1 :=
      congrArg (fun a ↦ a * seedBasisLift j.1) (seedParameterMap_monomial j.2.val).symm
    _ = _ := (seedHomogeneousBasis_apply d j).symm

/-- Nakayama surjectivity, using the concrete characteristic-109 residue field. -/
theorem seedLocal_surjective_of_seedTensor_surjective {M N : Type*}
    [AddCommGroup M] [Module SeedLocalRing M] [AddCommGroup N] [Module SeedLocalRing N]
    [Module.Finite SeedLocalRing N] (f : M →ₗ[SeedLocalRing] N)
    (hf : Function.Surjective (f.lTensor SeedField)) : Function.Surjective f := by
  let K := IsLocalRing.ResidueField SeedLocalRing
  have hex : Function.Exact (f.lTensor SeedField)
      ((0 : N →ₗ[SeedLocalRing] N).lTensor SeedField) := by
    simpa only [LinearMap.lTensor_zero] using
      (LinearMap.exact_zero_iff_surjective (SeedField ⊗[SeedLocalRing] N)
        (f.lTensor SeedField)).mpr hf
  have hres : Function.Surjective (f.lTensor K) := by
    have h := residueTensor_exact_of_seedTensor f (0 : N →ₗ[SeedLocalRing] N) hex
    simpa only [LinearMap.lTensor_zero, LinearMap.exact_zero_iff_surjective] using h
  let q := (LinearMap.range f).mkQ
  have hzero : Subsingleton (K ⊗[SeedLocalRing] (N ⧸ LinearMap.range f)) := by
    apply (subsingleton_iff_forall_eq 0).mpr
    intro z
    obtain ⟨y, rfl⟩ := q.lTensor_surjective K (Submodule.mkQ_surjective _) z
    exact (lTensor_exact K f.exact_map_mkQ_range (Submodule.mkQ_surjective _) y).mpr (hres y)
  have : Subsingleton (N ⧸ LinearMap.range f) :=
    (IsLocalRing.subsingleton_tensorProduct (R := SeedLocalRing)).mp hzero
  intro a
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mp
    (Subsingleton.elim (Submodule.Quotient.mk a) 0)

def localHomogeneousBasisMap (d : ℕ) :
    (HomogeneousBasisIndex d →₀ SeedLocalRing) →ₗ[SeedLocalRing] localCurveGrading d :=
  Finsupp.linearCombination SeedLocalRing (localHomogeneousLift d)

theorem localHomogeneousBasisMap_seed_single (d : ℕ) (j : HomogeneousBasisIndex d) :
    localCurveGrading_seedEquiv d ((localHomogeneousBasisMap d).baseChange SeedField
      ((1 : SeedField) ⊗ₜ[SeedLocalRing] Finsupp.single j 1)) = seedHomogeneousBasis d j := by
  have hsingle : localHomogeneousBasisMap d (Finsupp.single j 1) =
      localHomogeneousLift d j :=
    (Finsupp.linearCombination_single SeedLocalRing (v := localHomogeneousLift d) 1 j).trans
      (one_smul _ _)
  calc
    _ = localCurveGrading_seedEquiv d ((1 : SeedField) ⊗ₜ[SeedLocalRing]
        localHomogeneousBasisMap d (Finsupp.single j 1)) :=
      congrArg (localCurveGrading_seedEquiv d)
        (LinearMap.baseChange_tmul (A := SeedField) (localHomogeneousBasisMap d)
          1 (Finsupp.single j 1))
    _ = localCurveGrading_seedEquiv d ((1 : SeedField) ⊗ₜ[SeedLocalRing]
        localHomogeneousLift d j) :=
      congrArg (fun x : localCurveGrading d ↦
        localCurveGrading_seedEquiv d ((1 : SeedField) ⊗ₜ[SeedLocalRing] x)) hsingle
    _ = _ := localHomogeneousLift_specialize d j

theorem surjective_of_basis_preimages {R M N ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (b : Module.Basis ι R N) (v : ι → M)
    (hv : ∀ i, f (v i) = b i) : Function.Surjective f := by
  intro y
  refine ⟨(b.repr y).sum (fun i c ↦ c • v i), ?_⟩
  simp only [map_finsuppSum, map_smul, hv]
  exact b.linearCombination_repr y

theorem surjective_of_linearEquiv_comp {R M N P : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (f : M →ₗ[R] N) (e : N ≃ₗ[R] P)
    (h : Function.Surjective (e.toLinearMap.comp f)) : Function.Surjective f := by
  intro z
  obtain ⟨w, hw⟩ := h (e z)
  exact ⟨w, e.injective hw⟩

theorem localHomogeneousBasisMap_seed_surjective (d : ℕ) :
    Function.Surjective ((localHomogeneousBasisMap d).lTensor SeedField) := by
  have hp := localHomogeneousBasisMap_seed_single d
  generalize hf : localHomogeneousBasisMap d = f at hp ⊢
  generalize hE : localCurveGrading_seedEquiv d = E at hp
  generalize hb : seedHomogeneousBasis d = b at hp
  have h : Function.Surjective (E.toLinearMap.comp (f.baseChange SeedField)) := by
    refine surjective_of_basis_preimages (E.toLinearMap.comp (f.baseChange SeedField)) b
      (fun j ↦ (1 : SeedField) ⊗ₜ[SeedLocalRing] Finsupp.single j (1 : SeedLocalRing)) ?_
    exact hp
  have hs := surjective_of_linearEquiv_comp (f.baseChange SeedField) E h
  simpa only [LinearMap.baseChange_eq_lTensor] using hs

/-- All parameter monomials in the eighty fixed lifts form a basis in every degree. -/
theorem localHomogeneousBasisMap_bijective (d : ℕ) :
    Function.Bijective (localHomogeneousBasisMap d) := by
  classical
  let _ : Fintype (HomogeneousBasisIndex d) := Fintype.ofFinite _
  apply OrzechProperty.bijective_of_surjective_of_finrank_le (localHomogeneousBasisMap d)
    (seedLocal_surjective_of_seedTensor_surjective _ (localHomogeneousBasisMap_seed_surjective d))
  rw [Module.finrank_eq_card_basis
      (Finsupp.basisSingleOne : Module.Basis (HomogeneousBasisIndex d) SeedLocalRing
        (HomogeneousBasisIndex d →₀ SeedLocalRing)),
    localCurveGrading_finrank, Module.finrank_eq_card_basis (seedHomogeneousBasis d)]

def localHomogeneousBasis (d : ℕ) :
    Module.Basis (HomogeneousBasisIndex d) SeedLocalRing (localCurveGrading d) :=
  Module.Basis.ofRepr (LinearEquiv.ofBijective (localHomogeneousBasisMap d)
    (localHomogeneousBasisMap_bijective d)).symm

theorem localHomogeneousBasis_apply (d : ℕ) (j : HomogeneousBasisIndex d) :
    localHomogeneousBasis d j = localHomogeneousLift d j := by
  apply (localHomogeneousBasis d).repr.injective
  rw [Module.Basis.repr_self]
  change Finsupp.single j 1 =
    (LinearEquiv.ofBijective (localHomogeneousBasisMap d)
      (localHomogeneousBasisMap_bijective d)).symm (localHomogeneousLift d j)
  apply (LinearEquiv.ofBijective (localHomogeneousBasisMap d)
    (localHomogeneousBasisMap_bijective d)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (Finsupp.linearCombination_single SeedLocalRing (v := localHomogeneousLift d) 1 j).trans
    (one_smul _ _)

/-- The chosen local homogeneous bases reduce exactly to the seed homogeneous bases. -/
theorem localHomogeneousBasis_specialize (d : ℕ) (j : HomogeneousBasisIndex d) :
    localCurveGrading_seedEquiv d ((1 : SeedField) ⊗ₜ[SeedLocalRing]
      localHomogeneousBasis d j) = seedHomogeneousBasis d j :=
  (congrArg (fun x : localCurveGrading d ↦
    localCurveGrading_seedEquiv d ((1 : SeedField) ⊗ₜ[SeedLocalRing] x))
      (localHomogeneousBasis_apply d j)).trans (localHomogeneousLift_specialize d j)

end QcrSeedSpecialization
