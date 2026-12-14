import Proposal.GeometricSeedProjectiveFamily
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Proposal.GeometricSeedFamilyChart
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The Jacobian cover of the central seed fiber

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The actual projective seed maps to the genuine zero-parameter fiber

Evaluation of every cubic coefficient at zero sends the universal equation
to the original zero-cubic equation. It induces a degree-preserving map of
the actual cone quotients. Every target homogeneous class has a homogeneous
lift of the same degree, obtained by lifting its complex coefficients.
This proves the irrelevant-ideal condition for the native `Proj.map`.

The resulting global morphism commutes with the original coefficient-base
maps. It therefore factors through their actual scheme-theoretic pullback.
This file constructs that canonical fiber morphism and both projections;
it does not assert that the fiber morphism is an isomorphism. Such an
identification still requires the chartwise base-change comparison.

Prepared for `fqlx` with OpenAI ChatGPT
assistance, following Ben Diamond's geometric seed construction and the
earlier canonical incidence-specialization constructions in this project.
-/

noncomputable section

namespace CycleQ2SeedProjectiveSpecialization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open HomogeneousLocalization
open CycleQ2GeometricSeedSmooth CycleQ2GeometricIncidenceProj
  CycleQ2SeedFermatCone CycleQ2SeedFermatProj
  CycleQ2SeedCubicFamily CycleQ2SeedProjectiveFamily

local instance specializationFamilyCommRing (r : ℂ) : CommRing (FamilyRing r) :=
  Ideal.Quotient.commRing (familyIdeal r)

local instance specializationConeCommRing (r : ℂ) : CommRing (ConeRing r) :=
  Ideal.Quotient.commRing (Ideal.span {seedFamily r 0})

/-- The origin of the full invariant-cubic coefficient space. -/
def zeroCoefficientMap : ParameterRing →+* ℂ :=
  coefficientEvaluation (fun _ => 0)

@[simp] theorem zeroCoefficientMap_complex (c : ℂ) :
    zeroCoefficientMap (algebraMap ℂ ParameterRing c) = c :=
  coefficientEvaluation_algebraMap (fun _ => 0) c

def zeroPolynomialSpecialization : FamilyPolynomial →+* SeedPolynomial :=
  MvPolynomial.map zeroCoefficientMap

@[simp] theorem zeroPolynomialSpecialization_equation (r : ℂ) :
    zeroPolynomialSpecialization (familyEquation r) = seedFamily r 0 :=
  specialize_zero r

theorem familyIdeal_le_specialization_kernel (r : ℂ) :
    familyIdeal r ≤ RingHom.ker ((coneQuotient r).comp zeroPolynomialSpecialization) := by
  apply Ideal.span_le.mpr
  intro p hp
  obtain rfl := Set.mem_singleton_iff.mp hp
  change coneQuotient r (zeroPolynomialSpecialization (familyEquation r)) = 0
  rw [zeroPolynomialSpecialization_equation]
  exact coneEquation r

/-- Specialization through the original one-equation cone quotients. -/
def seedRingSpecialization (r : ℂ) : FamilyRing r →+* ConeRing r :=
  Ideal.Quotient.lift (familyIdeal r)
    ((coneQuotient r).comp zeroPolynomialSpecialization)
    (fun _ hp => familyIdeal_le_specialization_kernel r hp)

@[simp] theorem seedRingSpecialization_quotient (r : ℂ) (p : FamilyPolynomial) :
    seedRingSpecialization r (familyQuotient r p) =
      coneQuotient r (zeroPolynomialSpecialization p) := rfl

@[simp] theorem seedRingSpecialization_coefficient (r : ℂ) (a : ParameterRing) :
    seedRingSpecialization r (algebraMap ParameterRing (FamilyRing r) a) =
      algebraMap ℂ (ConeRing r) (zeroCoefficientMap a) := by
  change seedRingSpecialization r (familyQuotient r (C a)) = _
  rw [seedRingSpecialization_quotient]
  change coneQuotient r (MvPolynomial.map zeroCoefficientMap (C a)) = _
  rw [MvPolynomial.map_C]
  rfl

@[simp] theorem seedRingSpecialization_coordinate (r : ℂ) (j : Fin 5) :
    seedRingSpecialization r (familyCoordinate r j) = coordinateClass r j := by
  change coneQuotient r (MvPolynomial.map zeroCoefficientMap (X j)) = _
  rw [MvPolynomial.map_X]
  rfl

private theorem weightedHomogeneous_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {p : MvPolynomial (Fin 5) R} {n : ℕ}
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    (MvPolynomial.map f p).IsWeightedHomogeneous geometricWeight n := by
  intro d hd
  apply hp
  intro hz
  apply hd
  rw [MvPolynomial.coeff_map, hz, map_zero]

theorem seedRingSpecialization_homogeneous (r : ℂ) {n : ℕ} {a : FamilyRing r}
    (ha : a ∈ familyGrade r n) :
    seedRingSpecialization r a ∈ coneGrade r n := by
  obtain ⟨p, hp, rfl⟩ := ha
  change seedRingSpecialization r (familyQuotient r p) ∈ coneGrade r n
  rw [seedRingSpecialization_quotient]
  exact ⟨MvPolynomial.map zeroCoefficientMap p,
    weightedHomogeneous_map zeroCoefficientMap hp, rfl⟩

def seedGradedMap (r : ℂ) : familyGrade r →+*ᵍ coneGrade r where
  toRingHom := seedRingSpecialization r
  map_mem := fun ha => seedRingSpecialization_homogeneous r ha

/-- Lift each coefficient through the original complex algebra structure. -/
def coefficientLift : SeedPolynomial →+* FamilyPolynomial :=
  MvPolynomial.map (algebraMap ℂ ParameterRing)

@[simp] theorem zeroPolynomialSpecialization_coefficientLift (p : SeedPolynomial) :
    zeroPolynomialSpecialization (coefficientLift p) = p :=
  coefficientEvaluation_constantPolynomial (fun _ => 0) p

/-- The specialization is surjective in every original weighted degree. -/
theorem seedGradedMap_homogeneous_surjective (r : ℂ) (n : ℕ)
    (b : ConeRing r) (hb : b ∈ coneGrade r n) :
    ∃ a : FamilyRing r, a ∈ familyGrade r n ∧ seedGradedMap r a = b := by
  obtain ⟨p, hp, rfl⟩ := hb
  refine ⟨familyQuotient r (coefficientLift p),
    ⟨_, weightedHomogeneous_map (algebraMap ℂ ParameterRing) hp, rfl⟩, ?_⟩
  change seedRingSpecialization r (familyQuotient r (coefficientLift p)) = _
  rw [seedRingSpecialization_quotient, zeroPolynomialSpecialization_coefficientLift]
  rfl

theorem irrelevant_le_map_seedGradedMap (r : ℂ) :
    HomogeneousIdeal.irrelevant (coneGrade r) ≤
      (HomogeneousIdeal.irrelevant (familyGrade r)).map (seedGradedMap r) := by
  apply toIdeal_le_toIdeal_iff.mp
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro n hn b hb
  obtain ⟨a, ha, rfl⟩ := seedGradedMap_homogeneous_surjective r n b hb
  exact Ideal.mem_map_of_mem (seedGradedMap r)
    (HomogeneousIdeal.mem_irrelevant_of_mem (familyGrade r) hn ha)

/-- The canonical global morphism uses native projective functoriality. -/
def seedToFamily (r : ℂ) : threefold r ⟶ family r :=
  Proj.map (seedGradedMap r) (irrelevant_le_map_seedGradedMap r)

def zeroParameterMorphism : Spec (CommRingCat.of ℂ) ⟶ parameterScheme :=
  Spec.map (CommRingCat.ofHom zeroCoefficientMap)

section ProjectiveCoefficientNaturality

variable {A B σ τ : Type} [CommRing A] [CommRing B]
  [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

private theorem awayMap_fromZero (f : 𝒜 →+*ᵍ ℬ) (s : A) (a : 𝒜 0) :
    HomogeneousLocalization.Away.map f s
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s) a) =
      HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers (f s))
        (f.gradedZeroRingHom a) := by
  change HomogeneousLocalization.map f _
      (HomogeneousLocalization.mk ⟨0,a,1,by simp⟩) =
    HomogeneousLocalization.mk ⟨0,f.gradedZeroRingHom a,1,by simp⟩
  rw [HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · rfl
  · exact map_one f

/-- Naturality of the actual map to the degree-zero affine base. -/
private theorem projectiveMap_toSpecZero (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) :
    Proj.map f hf ≫ Proj.toSpecZero 𝒜 =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) := by
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s => ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f,
    Category.assoc]
  rw [Proj.awayι_comp_map_assoc f hf s.1.2 _ s.2.2,
    Proj.awayι_toSpecZero, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact awayMap_fromZero f s.2 a

private theorem projectiveMap_overBase {R S : Type} [CommRing R] [CommRing S]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (cA : R →+* 𝒜 0) (cB : S →+* ℬ 0) (c : R →+* S)
    (hc : ∀ a, f.gradedZeroRingHom (cA a) = cB (c a)) :
    Proj.map f hf ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom cA)) =
      (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom cB)) ≫
        Spec.map (CommRingCat.ofHom c) := by
  rw [← Category.assoc, projectiveMap_toSpecZero]
  simp only [Category.assoc]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact hc

end ProjectiveCoefficientNaturality

/-- The canonical global specialization respects the original parameter map. -/
theorem seedToFamily_overBase (r : ℂ) :
    seedToFamily r ≫ familyToParameters r =
      threefoldToComplex r ≫ zeroParameterMorphism := by
  dsimp only [seedToFamily, familyToParameters, threefoldToComplex, zeroParameterMorphism]
  apply projectiveMap_overBase (seedGradedMap r) (irrelevant_le_map_seedGradedMap r)
    (parameterCoefficient r) (coefficient r) zeroCoefficientMap
  intro a
  apply Subtype.ext
  exact seedRingSpecialization_coefficient r a

/-- The genuine scheme-theoretic fiber over zero cubic coefficients. -/
abbrev ZeroFiber (r : ℂ) := pullback zeroParameterMorphism (familyToParameters r)

/-- The original projective seed maps canonically into the actual zero fiber.
Proving that this map is an isomorphism is a separate base-change obligation. -/
def seedToZeroFiber (r : ℂ) : threefold r ⟶ ZeroFiber r :=
  pullback.lift (threefoldToComplex r) (seedToFamily r) (seedToFamily_overBase r).symm

@[reassoc, simp] theorem seedToZeroFiber_fst (r : ℂ) :
    seedToZeroFiber r ≫ pullback.fst zeroParameterMorphism (familyToParameters r) =
      threefoldToComplex r := by
  simp [seedToZeroFiber]

@[reassoc, simp] theorem seedToZeroFiber_snd (r : ℂ) :
    seedToZeroFiber r ≫ pullback.snd zeroParameterMorphism (familyToParameters r) =
      seedToFamily r := by
  simp [seedToZeroFiber]

end CycleQ2SeedProjectiveSpecialization

end

/-!
## Actual coefficient primes and zero specialization in the cubic family

The original parameter morphism is computed on its actual projective
points. Every point over the zero-coefficient parameter contains the
kernel of the original coefficient evaluation. For a polynomial ideal
with this coefficient-kernel property, specialization followed by the
original complex coefficient inclusion is the identity modulo that ideal.
Consequently its contracted complex prime contains the exact specialized
equation and derivatives used in the subsequent Jacobian-cover argument.

No identification of the global scheme fiber is assumed. These are
coefficient and prime-transport statements for the original family.
Prepared for `fqlx` with OpenAI ChatGPT assistance, following
Ben Diamond's geometric route and the earlier incidence-prime arguments.
-/

noncomputable section

namespace CycleQ2SeedFamilyZeroCoefficients

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open CycleQ2GeometricSeedSmooth CycleQ2SeedCubicFamily
  CycleQ2SeedProjectiveFamily CycleQ2SeedProjectiveSpecialization

local instance zeroFamilyCommRing (r : ℂ) : CommRing (FamilyRing r) :=
  Ideal.Quotient.commRing (familyIdeal r)

private theorem basicOpenToSpec_toLRSHom (r : ℂ) (f : FamilyRing r) :
    (Proj.basicOpenToSpec (familyGrade r) f).toLRSHom =
      ProjectiveSpectrum.Proj.toSpec (familyGrade r) f := by
  refine Eq.trans ?_
    (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_apply _ _ _).symm
  dsimp [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
  simp only [Category.assoc, ← Spec.map_comp]
  rfl

/-- Coefficient membership for the original projective parameter map. -/
theorem coefficient_mem_iff (r : ℂ) (x : family r) (a : ParameterRing) :
    a ∈ (familyToParameters r x).asIdeal ↔
      algebraMap ParameterRing (FamilyRing r) a ∈ x.asHomogeneousIdeal.toIdeal := by
  let x₁ : (Proj.basicOpen (familyGrade r) (1 : FamilyRing r)).toScheme :=
    ((Scheme.topIso (family r)).inv ≫
      (Scheme.isoOfEq (family r) (Proj.basicOpen_one (familyGrade r))).inv) x
  have hx₁ : x₁.1 = x := by
    have h := congrArg
      (fun f : (⊤ : (family r).Opens).toScheme ⟶ family r => (Scheme.topIso (family r)).inv ≫ f)
      (Scheme.isoOfEq_inv_ι (family r) (Proj.basicOpen_one (familyGrade r)))
    exact congrArg (fun f : family r ⟶ family r => f x)
      (h.trans (Scheme.toIso_inv_ι (family r)))
  change fromZeroRingHom (familyGrade r) (Submonoid.powers (1 : FamilyRing r))
      (parameterCoefficient r a) ∈
        ((Proj.basicOpenToSpec (familyGrade r) (1 : FamilyRing r)).toLRSHom.base
          x₁).asIdeal ↔ _
  rw [basicOpenToSpec_toLRSHom]
  change HomogeneousLocalization.mk
      (⟨0, parameterCoefficient r a, 1, one_mem _⟩ :
        NumDenSameDeg (familyGrade r) (Submonoid.powers (1 : FamilyRing r))) ∈
        ((ProjectiveSpectrum.Proj.toSpec (familyGrade r) (1 : FamilyRing r)).base
          x₁).asIdeal ↔ _
  rw [ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply]
  rw [parameterCoefficient_coe, hx₁]
  rfl

/-- Every actual point over zero contains every zero-evaluation coefficient. -/
theorem zero_kernel_mem_of_over_zero (r : ℂ) (x : family r)
    (s : Spec (CommRingCat.of ℂ))
    (hx : familyToParameters r x = zeroParameterMorphism s)
    (a : ParameterRing) (ha : zeroCoefficientMap a = 0) :
    algebraMap ParameterRing (FamilyRing r) a ∈ x.asHomogeneousIdeal.toIdeal := by
  apply (coefficient_mem_iff r x a).mp
  rw [hx]
  change zeroCoefficientMap a ∈ s.asIdeal
  rw [ha]
  exact Ideal.zero_mem _

/-- Contract through the original complex coefficient inclusion. -/
def specializedPrime (P : Ideal FamilyPolynomial) : Ideal SeedPolynomial :=
  P.comap coefficientLift

instance specializedPrime_isPrime (P : Ideal FamilyPolynomial) [P.IsPrime] :
    (specializedPrime P).IsPrime :=
  Ideal.IsPrime.comap coefficientLift

@[simp] theorem coordinate_mem_specializedPrime_iff
    (P : Ideal FamilyPolynomial) (j : Fin 5) :
    (X j : SeedPolynomial) ∈ specializedPrime P ↔ (X j : FamilyPolynomial) ∈ P := by
  change MvPolynomial.map (algebraMap ℂ ParameterRing) (X j) ∈ P ↔ _
  rw [MvPolynomial.map_X]

/-- Zero specialization is the identity modulo any ideal containing
the actual zero-coefficient kernel; no kernel presentation is needed. -/
theorem quotient_specialization (P : Ideal FamilyPolynomial)
    (hcoeff : ∀ a : ParameterRing, zeroCoefficientMap a = 0 → C a ∈ P)
    (p : FamilyPolynomial) :
    Ideal.Quotient.mk P (coefficientLift (zeroPolynomialSpecialization p)) =
      Ideal.Quotient.mk P p := by
  have h : (Ideal.Quotient.mk P).comp
      (coefficientLift.comp zeroPolynomialSpecialization) = Ideal.Quotient.mk P := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, coefficientLift, zeroPolynomialSpecialization,
        MvPolynomial.map_C]
      apply Ideal.Quotient.eq.mpr
      have hz : zeroCoefficientMap
          (algebraMap ℂ ParameterRing (zeroCoefficientMap a) - a) = 0 := by
        rw [map_sub, zeroCoefficientMap_complex, sub_self]
      simpa only [map_sub] using
        hcoeff (algebraMap ℂ ParameterRing (zeroCoefficientMap a) - a) hz
    · intro j
      simp only [RingHom.comp_apply, coefficientLift, zeroPolynomialSpecialization,
        MvPolynomial.map_X]
  exact RingHom.congr_fun h p

theorem specialization_mem (P : Ideal FamilyPolynomial)
    (hcoeff : ∀ a : ParameterRing, zeroCoefficientMap a = 0 → C a ∈ P)
    (p : FamilyPolynomial) (hp : p ∈ P) :
    zeroPolynomialSpecialization p ∈ specializedPrime P := by
  change coefficientLift (zeroPolynomialSpecialization p) ∈ P
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [quotient_specialization P hcoeff]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

/-- Differentiation in a geometric variable commutes with the actual
zero-coefficient specialization. -/
theorem zeroSpecialization_pderiv_equation (r : ℂ) (j : Fin 5) :
    zeroPolynomialSpecialization (pderiv j (familyEquation r)) =
      pderiv j (seedFamily r 0) := by
  change MvPolynomial.map zeroCoefficientMap (pderiv j (familyEquation r)) = _
  rw [← MvPolynomial.pderiv_map]
  change pderiv j (zeroPolynomialSpecialization (familyEquation r)) = _
  rw [zeroPolynomialSpecialization_equation]

end CycleQ2SeedFamilyZeroCoefficients

end

/-!
## An actual relative-dimension-three open of the full cubic family

Each normalized projective chart retains the five original variables and
the two relations `familyEquation r` and `z_i - 1`. For a different
coordinate `z_j`, the Jacobian columns `j,i` have determinant equal to the
class of `partial_j(familyEquation r)`. Localizing at this actual derivative
gives a submersive presentation with six generators and three relations,
so the patch is standard smooth of relative dimension three over the
unchanged full cubic coefficient ring.

The native normalized chart maps embed these patches as open subschemes
of the original projective family. Their actual union is smooth of
relative dimension three over the original parameter scheme. No assertion
that the patches cover the entire family is made, and no smoothness or
nonemptiness premise is supplied.

Prepared for `fqlx` with OpenAI ChatGPT assistance,
following Ben Diamond and the project's geometric argument.
-/

noncomputable section

namespace CycleQ2SeedFamilyJacobian

open MvPolynomial CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2SeedCubicFamily CycleQ2SeedProjectiveFamily
  CycleQ2SeedFamilyNormalized CycleQ2SeedFamilyChart

local instance jacobianNormalizedCommRing (r : ℂ) (i : Fin 4) :
    CommRing (NormalizedRing r i) := Ideal.Quotient.commRing (normalizedIdeal r i)

abbrev OtherCoordinate (i : Fin 4) := {j : Fin 5 // j ≠ i.castSucc}

def derivativeColumns (i : Fin 4) (j : OtherCoordinate i) : Fin 2 → Fin 5 :=
  ![j.1, i.castSucc]

theorem derivativeColumns_injective (i : Fin 4) (j : OtherCoordinate i) :
    Function.Injective (derivativeColumns i j) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact (j.2 hab).elim
  · exact (j.2 hab.symm).elim
  · rfl

/-- The relative derivative is taken in an original geometric variable,
with every cubic parameter treated as a coefficient. -/
def normalizedDerivative (r : ℂ) (i : Fin 4) (j : Fin 5) : NormalizedRing r i :=
  normalizedQuotient r i (pderiv j (familyEquation r))

def prePresentation (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    Algebra.PreSubmersivePresentation ParameterRing (NormalizedRing r i)
      (Fin 5) (Fin 2) :=
  Algebra.PreSubmersivePresentation.naive (v := normalizedRelation r i)
    (derivativeColumns i j) (derivativeColumns_injective i j)

theorem prePresentation_jacobian (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    (prePresentation r i j).jacobian = normalizedDerivative r i j.1 := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    Matrix.det_fin_two]
  simp only [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change normalizedQuotient r i
      (pderiv j.1 (familyEquation r) * pderiv i.castSucc (X i.castSucc - 1) -
        pderiv j.1 (X i.castSucc - 1) * pderiv i.castSucc (familyEquation r)) =
      normalizedQuotient r i (pderiv j.1 (familyEquation r))
  simp [MvPolynomial.pderiv_X, MvPolynomial.pderiv_one, Pi.single_apply, j.2, Ne.symm j.2]

/-- The actual principal localization at the computed relative derivative. -/
abbrev JacobianPatch (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :=
  Localization.Away (normalizedDerivative r i j.1)

theorem derivative_isUnit (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    IsUnit (algebraMap (NormalizedRing r i) (JacobianPatch r i j)
      (normalizedDerivative r i j.1)) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- Localization adds one actual inverse generator and its defining relation. -/
def localizedPresentation (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    Algebra.PreSubmersivePresentation ParameterRing (JacobianPatch r i j)
      (Unit ⊕ Fin 5) (Unit ⊕ Fin 2) :=
  (Algebra.PreSubmersivePresentation.localizationAway
    (JacobianPatch r i j) (normalizedDerivative r i j.1)).comp
      (prePresentation r i j)

theorem localizedPresentation_jacobian (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    (localizedPresentation r i j).jacobian =
      algebraMap (NormalizedRing r i) (JacobianPatch r i j)
          (normalizedDerivative r i j.1) *
        algebraMap (NormalizedRing r i) (JacobianPatch r i j)
          (normalizedDerivative r i j.1) := by
  rw [localizedPresentation,
    Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    prePresentation_jacobian,
    Algebra.PreSubmersivePresentation.localizationAway_jacobian,
    Algebra.smul_def]

def submersivePresentation (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    Algebra.SubmersivePresentation ParameterRing (JacobianPatch r i j)
      (Unit ⊕ Fin 5) (Unit ⊕ Fin 2) where
  toPreSubmersivePresentation := localizedPresentation r i j
  jacobian_isUnit := by
    rw [localizedPresentation_jacobian]
    exact (derivative_isUnit r i j).mul (derivative_isUnit r i j)

theorem submersivePresentation_dimension (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    (submersivePresentation r i j).dimension = 3 := by
  change Nat.card (Unit ⊕ Fin 5) - Nat.card (Unit ⊕ Fin 2) = 3
  norm_num [Nat.card_eq_fintype_card]

/-- Genuine standard smoothness of the computed relative Jacobian patch. -/
theorem patch_standardSmooth_dimension (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    Algebra.IsStandardSmoothOfRelativeDimension 3 ParameterRing (JacobianPatch r i j) :=
  (submersivePresentation r i j).isStandardSmoothOfRelativeDimension
    (submersivePresentation_dimension r i j)

def patchToNormalized (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    Spec (CommRingCat.of (JacobianPatch r i j)) ⟶ normalizedScheme r i :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (NormalizedRing r i) (JacobianPatch r i j)))

instance patchToNormalized_isOpenImmersion (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    IsOpenImmersion (patchToNormalized r i j) :=
  IsOpenImmersion.of_isLocalization (normalizedDerivative r i j.1)

def patchToFamily (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    Spec (CommRingCat.of (JacobianPatch r i j)) ⟶ family r :=
  patchToNormalized r i j ≫ normalizedChartToFamily r i

instance patchToFamily_isOpenImmersion (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    IsOpenImmersion (patchToFamily r i j) := by
  dsimp only [patchToFamily]
  infer_instance

theorem patchToFamily_overParameters (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    patchToFamily r i j ≫ familyToParameters r =
      Spec.map (CommRingCat.ofHom (algebraMap ParameterRing (JacobianPatch r i j))) := by
  rw [patchToFamily, Category.assoc, normalizedChartToFamily_overParameters,
    patchToNormalized, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact (IsScalarTower.algebraMap_apply ParameterRing (NormalizedRing r i)
    (JacobianPatch r i j) c).symm

theorem patchToFamily_smoothOfRelativeDimension (r : ℂ) (i : Fin 4)
    (j : OtherCoordinate i) :
    SmoothOfRelativeDimension 3 (patchToFamily r i j ≫ familyToParameters r) := by
  rw [patchToFamily_overParameters]
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 3)).mpr
  apply RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3))
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 3).mpr
    (patch_standardSmooth_dimension r i j)

/-- The patch's actual open image in the original projective family. -/
def jacobianOpen (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) : (family r).Opens :=
  (patchToFamily r i j).opensRange

theorem jacobianOpen_eq_image (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    jacobianOpen r i j =
      normalizedChartToFamily r i ''ᵁ PrimeSpectrum.basicOpen (normalizedDerivative r i j.1) := by
  change (patchToNormalized r i j ≫ normalizedChartToFamily r i).opensRange = _
  rw [Scheme.Hom.opensRange_comp]
  exact congrArg (fun W : (normalizedScheme r i).Opens =>
    normalizedChartToFamily r i ''ᵁ W)
      (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (NormalizedRing r i))
        (normalizedDerivative r i j.1))

theorem normalizedChartToFamily_preimage_jacobianOpen (r : ℂ) (i : Fin 4)
    (j : OtherCoordinate i) :
    normalizedChartToFamily r i ⁻¹ᵁ jacobianOpen r i j =
      PrimeSpectrum.basicOpen (normalizedDerivative r i j.1) := by
  rw [jacobianOpen_eq_image, Scheme.Hom.preimage_image_eq]

theorem jacobianOpen_smoothOfRelativeDimension (r : ℂ) (i : Fin 4)
    (j : OtherCoordinate i) :
    SmoothOfRelativeDimension 3 ((jacobianOpen r i j).ι ≫ familyToParameters r) := by
  let f := patchToFamily r i j
  have hr : Set.range f = Set.range f.opensRange.ι :=
    congrArg Opens.carrier f.opensRange.opensRange_ι.symm
  let e := IsOpenImmersion.isoOfRangeEq f f.opensRange.ι hr
  apply (MorphismProperty.cancel_left_of_respectsIso
    (P := @SmoothOfRelativeDimension 3) e.hom
    ((jacobianOpen r i j).ι ≫ familyToParameters r)).mp
  have he : e.hom ≫ f.opensRange.ι = f :=
    IsOpenImmersion.isoOfRangeEq_hom_fac f f.opensRange.ι hr
  change SmoothOfRelativeDimension 3 (e.hom ≫ f.opensRange.ι ≫ familyToParameters r)
  rw [← Category.assoc, he]
  exact patchToFamily_smoothOfRelativeDimension r i j

abbrev PatchIndex := Σ i : Fin 4, OtherCoordinate i

/-- The actual union of the derivative-localization patches. -/
def smoothOpen (r : ℂ) : (family r).Opens :=
  ⨆ q : PatchIndex, jacobianOpen r q.1 q.2

theorem jacobianOpen_le_smoothOpen (r : ℂ) (i : Fin 4) (j : OtherCoordinate i) :
    jacobianOpen r i j ≤ smoothOpen r :=
  le_iSup_of_le ⟨i, j⟩ le_rfl

/-- A nonvanishing computed derivative places the actual chart point in
the constructed relative-dimension-three open. -/
theorem mem_smoothOpen_of_derivative_not_mem (r : ℂ) (i : Fin 4)
    (j : OtherCoordinate i) (q : normalizedScheme r i)
    (h : normalizedDerivative r i j.1 ∉ q.asIdeal) :
    normalizedChartToFamily r i q ∈ smoothOpen r := by
  have hq : q ∈ normalizedChartToFamily r i ⁻¹ᵁ jacobianOpen r i j := by
    rw [normalizedChartToFamily_preimage_jacobianOpen]
    exact h
  exact jacobianOpen_le_smoothOpen r i j hq

/-- The union is smooth of relative dimension three over the unchanged
full coefficient parameter scheme. No cover of the entire family is used. -/
theorem smoothOpen_family_smoothOfRelativeDimension (r : ℂ) :
    SmoothOfRelativeDimension 3 ((smoothOpen r).ι ≫ familyToParameters r) := by
  let V : PatchIndex → (smoothOpen r).toScheme.Opens := fun q =>
    (smoothOpen r).ι ⁻¹ᵁ jacobianOpen r q.1 q.2
  have hV : (⨆ q : PatchIndex, V q) = ⊤ := by
    apply top_le_iff.mp
    intro x _
    have hx : x.1 ∈ smoothOpen r := x.2
    obtain ⟨q, hq⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨q, hq⟩
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 3) V hV
  intro q
  let U := jacobianOpen r q.1 q.2
  let g : (V q).toScheme ⟶ family r := (V q).ι ≫ (smoothOpen r).ι
  have hr : Set.range g ⊆ Set.range U.ι := by
    rintro x ⟨a, rfl⟩
    exact ⟨⟨g a, a.2⟩, rfl⟩
  let gLift := IsOpenImmersion.lift U.ι g hr
  have he : gLift ≫ U.ι = g := IsOpenImmersion.lift_fac U.ι g hr
  rw [← Category.assoc]
  change SmoothOfRelativeDimension 3 (g ≫ familyToParameters r)
  rw [← he, Category.assoc]
  exact IsZariskiLocalAtSource.comp
    (jacobianOpen_smoothOfRelativeDimension r q.1 q.2) gLift

theorem smoothOpen_family_smooth (r : ℂ) :
    Smooth ((smoothOpen r).ι ≫ familyToParameters r) := by
  letI := smoothOpen_family_smoothOfRelativeDimension r
  exact SmoothOfRelativeDimension.smooth 3 _

end CycleQ2SeedFamilyJacobian

end

/-!
## The whole actual zero fiber lies in the relative Jacobian open

Coefficient-prime transport places every projective point over zero in a
weight-one chart. In that chart, the literal normalization and the Fermat
equation exclude simultaneous vanishing of all remaining partials. These
are specializations of the original relative derivatives, so every actual
point over zero lies in the already constructed relative Jacobian open.
No global fiber isomorphism or fiberwise smoothness implication is assumed.

Prepared for `fqlx` with OpenAI ChatGPT assistance, following
Ben Diamond's geometric route and the project's incidence-prime method.
-/

noncomputable section

namespace CycleQ2SeedFamilyZeroCover

open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2GeometricSeedSmooth CycleQ2GeometricIncidenceProj
  CycleQ2SeedCubicFamily CycleQ2SeedProjectiveFamily
  CycleQ2SeedProjectiveSpecialization CycleQ2SeedFamilyZeroCoefficients
  CycleQ2SeedFamilyNormalized CycleQ2SeedFamilyChart CycleQ2SeedFamilyJacobian

theorem irrelevant_le_coordinateIdeal (r : ℂ) :
    (HomogeneousIdeal.irrelevant (familyGrade r)).toIdeal ≤
      Ideal.span (Set.range (familyCoordinate r)) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro n hn a ha
  obtain ⟨p, hp, rfl⟩ := ha
  have hpI : p ∈ MvPolynomial.idealOfVars (Fin 5) ParameterRing := by
    have hpow : p ∈ MvPolynomial.idealOfVars (Fin 5) ParameterRing ^ 1 := by
      apply (MvPolynomial.mem_pow_idealOfVars_iff' 1 p).mpr
      intro e he
      have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by omega)
      subst e
      by_contra hc
      have hz : 0 = n := by simpa only [map_zero] using hp hc
      omega
    simpa only [pow_one] using hpow
  have hmap : MvPolynomial.idealOfVars (Fin 5) ParameterRing ≤
      (Ideal.span (Set.range (familyCoordinate r))).comap (familyQuotient r) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨j, rfl⟩
  exact hmap hpI

theorem exists_coordinate_not_mem (r : ℂ) (x : family r) :
    ∃ j : Fin 5, familyCoordinate r j ∉ x.asHomogeneousIdeal.toIdeal := by
  classical
  by_contra! h
  apply x.not_irrelevant_le
  apply (irrelevant_le_coordinateIdeal r).trans
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact h j

/-- Every actual projective point over zero lies in a degree-one chart. -/
theorem exists_weightOne_of_over_zero (r : ℂ) (hr : r ^ 3 = 2)
    (s : Spec (CommRingCat.of ℂ)) (x : family r)
    (hx : familyToParameters r x = zeroParameterMorphism s) :
    ∃ i : Fin 4, x ∈ coordinateOpen r i := by
  classical
  change ∃ i : Fin 4, familyCoordinate r i.castSucc ∉ x.asHomogeneousIdeal.toIdeal
  letI : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  let P : Ideal FamilyPolynomial :=
    x.asHomogeneousIdeal.toIdeal.comap (familyQuotient r)
  letI : P.IsPrime := inferInstance
  have hcoeff : ∀ a : ParameterRing, zeroCoefficientMap a = 0 → C a ∈ P := by
    intro a ha
    exact zero_kernel_mem_of_over_zero r x s hx a ha
  have hF : familyEquation r ∈ P := by
    change familyQuotient r (familyEquation r) ∈ x.asHomogeneousIdeal.toIdeal
    rw [familyEquation_zero]
    exact Ideal.zero_mem _
  let J := specializedPrime P
  letI : J.IsPrime := inferInstance
  have hFseed : seedFamily r 0 ∈ J := by
    simpa only [zeroPolynomialSpecialization_equation] using
      specialization_mem P hcoeff (familyEquation r) hF
  by_contra! h
  have hz (i : Fin 4) : Ideal.Quotient.mk J (X i.castSucc) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (coordinate_mem_specializedPrime_iff P i.castSucc).mpr
    exact h i
  have hFzero := Ideal.Quotient.eq_zero_iff_mem.mpr hFseed
  rw [seedFamily_zero_of_cube_two r hr] at hFzero
  have hw3 : Ideal.Quotient.mk J (X (4 : Fin 5)) ^ 3 = 0 := by
    have h0 : Ideal.Quotient.mk J (X (0 : Fin 5)) = 0 := hz 0
    have h1 : Ideal.Quotient.mk J (X (1 : Fin 5)) = 0 := hz 1
    have h2 : Ideal.Quotient.mk J (X (2 : Fin 5)) = 0 := hz 2
    have h3 : Ideal.Quotient.mk J (X (3 : Fin 5)) = 0 := hz 3
    simpa only [map_add, map_pow, h0, h1, h2, h3,
      zero_pow (by decide : (6 : ℕ) ≠ 0), zero_add] using hFzero
  have hw : (X (4 : Fin 5) : FamilyPolynomial) ∈ P :=
    (coordinate_mem_specializedPrime_iff P 4).mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero hw3))
  obtain ⟨j, hj⟩ := exists_coordinate_not_mem r x
  fin_cases j
  · exact hj (h 0)
  · exact hj (h 1)
  · exact hj (h 2)
  · exact hj (h 3)
  · exact hj hw

private theorem exists_seedDerivative_not_mem (r : ℂ) (hr : r ^ 3 = 2)
    (i : Fin 4) (J : Ideal SeedPolynomial) [J.IsPrime]
    (hF : seedFamily r 0 ∈ J) (hi : (X i.castSucc - 1 : SeedPolynomial) ∈ J) :
    ∃ j : OtherCoordinate i, pderiv j.1 (seedFamily r 0) ∉ J := by
  classical
  by_contra! h
  have hz (j : OtherCoordinate i) : Ideal.Quotient.mk J (X j.1) = 0 := by
    have hδ := Ideal.Quotient.eq_zero_iff_mem.mpr (h j)
    rw [CycleQ2SeedFermatCone.zeroCubic_pderiv r hr j.1] at hδ
    simp only [map_mul, map_pow] at hδ
    have hc : IsUnit (CycleQ2SeedFermatCone.coordinateDegree j.1 : ℂ) := by
      apply isUnit_iff_ne_zero.mpr
      rcases j with ⟨j, hj⟩
      fin_cases j <;> norm_num [CycleQ2SeedFermatCone.coordinateDegree, Fin.ext_iff]
    have hc' : IsUnit (Ideal.Quotient.mk J
        (C (CycleQ2SeedFermatCone.coordinateDegree j.1 : ℂ))) :=
      hc.map ((Ideal.Quotient.mk J).comp MvPolynomial.C)
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hδ).resolve_left hc'.ne_zero)
  have hi' : Ideal.Quotient.mk J (X i.castSucc) = 1 := by
    have h₁ := Ideal.Quotient.eq_zero_iff_mem.mpr hi
    rw [map_sub, map_one] at h₁
    exact sub_eq_zero.mp h₁
  have hcoord (j : Fin 5) :
      Ideal.Quotient.mk J (X j) = if j = i.castSucc then 1 else 0 := by
    by_cases hj : j = i.castSucc
    · subst j
      exact hi'.trans (if_pos rfl).symm
    · simpa only [if_neg hj] using hz ⟨j, hj⟩
  have hFzero := Ideal.Quotient.eq_zero_iff_mem.mpr hF
  rw [seedFamily_zero_of_cube_two r hr] at hFzero
  simp only [map_add, map_pow, hcoord] at hFzero
  fin_cases i <;> norm_num [Fin.ext_iff] at hFzero

/-- At a normalized chart point over zero, one of the actual relative
derivatives is nonzero in its prime quotient. -/
theorem exists_derivative_not_mem_of_over_zero (r : ℂ) (hr : r ^ 3 = 2)
    (i : Fin 4) (s : Spec (CommRingCat.of ℂ)) (q : normalizedScheme r i)
    (hq : normalizedToParameters r i q = zeroParameterMorphism s) :
    ∃ j : OtherCoordinate i, normalizedDerivative r i j.1 ∉ q.asIdeal := by
  letI : q.asIdeal.IsPrime := q.isPrime
  let P : Ideal FamilyPolynomial := q.asIdeal.comap (normalizedQuotient r i)
  letI : P.IsPrime := inferInstance
  have hcoeff : ∀ a : ParameterRing, zeroCoefficientMap a = 0 → C a ∈ P := by
    intro a ha
    have hmem : a ∈ (normalizedToParameters r i q).asIdeal := by
      rw [hq]
      change zeroCoefficientMap a ∈ s.asIdeal
      rw [ha]
      exact Ideal.zero_mem _
    exact hmem
  have hF : familyEquation r ∈ P := by
    change normalizedQuotient r i (familyEquation r) ∈ q.asIdeal
    rw [normalizedEquation]
    exact Ideal.zero_mem _
  have hi : (X i.castSucc - 1 : FamilyPolynomial) ∈ P := by
    change normalizedQuotient r i (X i.castSucc - 1) ∈ q.asIdeal
    have hz := normalizedQuotient_relation r i 1
    change normalizedQuotient r i (X i.castSucc - 1) = 0 at hz
    rw [hz]
    exact Ideal.zero_mem _
  let J := specializedPrime P
  letI : J.IsPrime := inferInstance
  have hFseed : seedFamily r 0 ∈ J := by
    simpa only [zeroPolynomialSpecialization_equation] using
      specialization_mem P hcoeff (familyEquation r) hF
  have hiseed : (X i.castSucc - 1 : SeedPolynomial) ∈ J := by
    change coefficientLift (X i.castSucc - 1) ∈ P
    simpa only [coefficientLift, map_sub, map_one, MvPolynomial.map_X] using hi
  obtain ⟨j, hj⟩ := exists_seedDerivative_not_mem r hr i J hFseed hiseed
  refine ⟨j, fun hδ => hj ?_⟩
  have hδP : pderiv j.1 (familyEquation r) ∈ P := hδ
  simpa only [zeroSpecialization_pderiv_equation] using
    specialization_mem P hcoeff (pderiv j.1 (familyEquation r)) hδP

/-- The entire actual projective zero fiber lies in the constructed
relative-dimension-three open of the original parameter family. -/
theorem zeroFiber_mem_smoothOpen (r : ℂ) (hr : r ^ 3 = 2)
    (s : Spec (CommRingCat.of ℂ)) (x : family r)
    (hx : familyToParameters r x = zeroParameterMorphism s) :
    x ∈ smoothOpen r := by
  obtain ⟨i, hi⟩ := exists_weightOne_of_over_zero r hr s x hx
  obtain ⟨q, hq⟩ := exists_normalizedChart_preimage r i x hi
  have hbase : normalizedToParameters r i q = zeroParameterMorphism s := by
    change (Spec.map (CommRingCat.ofHom
      (algebraMap ParameterRing (NormalizedRing r i)))) q = _
    rw [← normalizedChartToFamily_overParameters]
    change familyToParameters r (normalizedChartToFamily r i q) = _
    rw [hq]
    exact hx
  obtain ⟨j, hj⟩ := exists_derivative_not_mem_of_over_zero r hr i s q hbase
  rw [← hq]
  exact mem_smoothOpen_of_derivative_not_mem r i j q hj

end CycleQ2SeedFamilyZeroCover

end
