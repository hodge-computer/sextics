import HodgeComputer.Constructions.FermatCover.CommonCoverDomain

/-!
Coupling-parameterized embeddings of the physical sextic coordinate ring into
the Fermat common cover and its base change to the Fermat coefficient field.

Adapted from `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT
assistance) and `DiamondJM`'s paired-coupling specialization (with Claude Code
assistance).
-/

noncomputable section

namespace FermatCover

open Polynomial ResidueCalculus

section PhysicalEmbedding

variable {K : Type*} [CommRing K]

/-- The common cover ring over `FermatBaseRing K` for coupling `c`. -/
abbrev FermatCommonCoverRing (K : Type*) [CommRing K] (c : Coupling) :=
  AdjoinRoot (commonCoverPolynomial (baseAlpha (R := K)) (baseSecond (R := K) c))

/-- The physical equation maps to the common-cover equation using `α⁶ + β⁶ = 1`. -/
theorem physicalPolynomial_commonCover (c : Coupling) :
    (physicalPolynomial (R := K) c).map physicalCoverCoefficientMap =
      commonCoverPolynomial (baseAlpha (R := K)) (baseSecond (R := K) c) := by
  have hY :
      (MvPolynomial.C (baseAlpha (R := K)) *
        (MvPolynomial.X 3 : MvPolynomial (Fin 4) (FermatBaseRing K))) ^ 6 +
      (MvPolynomial.C (baseBeta (R := K)) * MvPolynomial.X 3) ^ 6 =
        (MvPolynomial.X 3) ^ 6 := by
    rw [mul_pow, mul_pow, ← add_mul, ← map_pow, ← map_pow, ← map_add,
      fermat_base_relation, map_one, one_mul]
  have hC := congrArg
    (Polynomial.C : MvPolynomial (Fin 4) (FermatBaseRing K) →
      Polynomial (MvPolynomial (Fin 4) (FermatBaseRing K))) hY
  simp only [map_add, map_pow, map_mul] at hC
  cases c <;>
    (simp [physicalPolynomial, commonCoverPolynomial, physicalCoverCoefficientMap, baseSecond];
     linear_combination hC)

/-- Coordinate-domain map from the monic presentation of the physical sextic. -/
def physicalCommonCoverMap (c : Coupling) :
    AdjoinRoot (physicalPolynomial (R := K) c) →+* FermatCommonCoverRing K c :=
  AdjoinRoot.map physicalCoverCoefficientMap
    (physicalPolynomial (R := K) c)
    (commonCoverPolynomial (baseAlpha (R := K)) (baseSecond (R := K) c))
    (by rw [physicalPolynomial_commonCover])

private theorem adjoinRoot_map_injective_of_eq
    {C D : Type*} [CommRing C] [CommRing D]
    (φ : C →+* D) (hφ : Function.Injective φ)
    (f : Polynomial C) (hf : f.Monic) (g : Polynomial D)
    (hfg : f.map φ = g) (hdiv : g ∣ f.map φ) :
    Function.Injective (AdjoinRoot.map φ f g hdiv) := by
  subst g
  exact adjoinRoot_map_injective φ hφ f hf

end PhysicalEmbedding

section PhysicalInjectivity

variable {K : Type*} [Field K] [Infinite K] [IsAlgClosed K]

theorem physicalCommonCoverMap_injective (c : Coupling) :
    Function.Injective (physicalCommonCoverMap (K := K) c) :=
  adjoinRoot_map_injective_of_eq physicalCoverCoefficientMap
    physicalCoverCoefficientMap_injective _ (physicalPolynomial_monic c)
    _ (physicalPolynomial_commonCover c) _

end PhysicalInjectivity

section Domain

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K]

theorem fermatCommonCover_isDomain (c : Coupling) (eta : K) (heta : eta ^ 6 = -1) :
    IsDomain (FermatCommonCoverRing K c) := by
  let : IsDomain (FermatBaseRing K) := fermatCurve_adjoinRoot_isDomain
  let : CharZero (FermatBaseRing K) := fermat_base_charZero
  apply commonCover_adjoinRoot_isDomain
    (baseAlpha (R := K)) (baseSecond (R := K) c)
    (algebraMap K (FermatBaseRing K) eta)
  rw [← map_pow, heta, map_neg, map_one]

end Domain

section GenericBase

variable (K : Type*) [CommRing K]

abbrev FermatCoefficientField := FractionRing (FermatBaseRing K)

def genericBaseAlpha : FermatCoefficientField K :=
  algebraMap (FermatBaseRing K) (FermatCoefficientField K) baseAlpha

def genericBaseBeta : FermatCoefficientField K :=
  algebraMap (FermatBaseRing K) (FermatCoefficientField K) baseBeta

/-- The second coupling parameter in `FermatCoefficientField K` selected by `c`. -/
def genericSecond (c : Coupling) : FermatCoefficientField K :=
  algebraMap (FermatBaseRing K) (FermatCoefficientField K) (baseSecond (R := K) c)

@[simp] theorem genericSecond_split : genericSecond K .split = genericBaseBeta K := rfl
@[simp] theorem genericSecond_paired : genericSecond K .paired = genericBaseAlpha K := rfl

abbrev GenericCommonCoverRing (c : Coupling) :=
  AdjoinRoot (commonCoverPolynomial (genericBaseAlpha K) (genericSecond K c))

def physicalGenericCoverMap (c : Coupling) :
    AdjoinRoot (physicalPolynomial (R := K) c) →+* GenericCommonCoverRing K c :=
  (commonCoverBaseChange (algebraMap (FermatBaseRing K) (FermatCoefficientField K))
    baseAlpha (baseSecond c)).comp (physicalCommonCoverMap c)

@[simp] theorem physicalGenericCoverMap_root (c : Coupling) :
    physicalGenericCoverMap K c (AdjoinRoot.root (physicalPolynomial (R := K) c)) =
      AdjoinRoot.root
        (commonCoverPolynomial (genericBaseAlpha K) (genericSecond K c)) := by
  change commonCoverBaseChange
    (algebraMap (FermatBaseRing K) (FermatCoefficientField K)) baseAlpha (baseSecond c)
    (physicalCommonCoverMap c (AdjoinRoot.root (physicalPolynomial (R := K) c))) = _
  rw [physicalCommonCoverMap, AdjoinRoot.map_root, commonCoverBaseChange_root]
  rfl

@[simp] theorem physicalGenericCoverMap_coefficient (c : Coupling) (r : K) :
    physicalGenericCoverMap K c
      (algebraMap K (AdjoinRoot (physicalPolynomial (R := K) c)) r) =
      algebraMap K (GenericCommonCoverRing K c) r := by
  change commonCoverBaseChange
    (algebraMap (FermatBaseRing K) (FermatCoefficientField K)) baseAlpha (baseSecond c)
    (physicalCommonCoverMap c (AdjoinRoot.of _ (MvPolynomial.C r))) = _
  rw [physicalCommonCoverMap, AdjoinRoot.map_of]
  simp only [physicalCoverCoefficientMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  change commonCoverBaseChange
    (algebraMap (FermatBaseRing K) (FermatCoefficientField K)) baseAlpha (baseSecond c)
    (algebraMap (FermatBaseRing K) (FermatCommonCoverRing K c)
      (algebraMap K (FermatBaseRing K) r)) = _
  rw [commonCoverBaseChange_coefficient]
  exact (IsScalarTower.algebraMap_apply K (FermatBaseRing K)
    (GenericCommonCoverRing K c) r).symm

end GenericBase

section GenericInjectivity

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem physicalGenericCoverMap_injective (c : Coupling) :
    Function.Injective (physicalGenericCoverMap K c) := by
  let : IsDomain (FermatBaseRing K) := fermatCurve_adjoinRoot_isDomain
  exact (commonCoverBaseChange_injective
    (algebraMap (FermatBaseRing K) (FermatCoefficientField K))
    (IsFractionRing.injective _ _) baseAlpha (baseSecond c)).comp
      (physicalCommonCoverMap_injective c)

end GenericInjectivity

end FermatCover
end
