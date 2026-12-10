import HodgeComputer.Constructions.FermatCover.CoverFields
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus
import HodgeComputer.Constructions.ResidueCalculus.ResidueClearing
import HodgeComputer.Constructions.ResidueCalculus.ResidueDerivatives

/-!
The coupling-parameterized physical residue chart and its five commuting tangent
derivations in `X1, X2, Y0, Y1, Y2` with distinguished normal coordinate `X0`.

Adapted from `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT
assistance) and `DiamondJM`'s paired-coupling specialization (with Claude Code
assistance).
-/

noncomputable section

namespace FermatCover

open ResidueCalculus

attribute [local instance] physicalCoordinateRing_isDomain

local instance physicalDerivations_intAlgebra (c : Coupling) :
    Algebra ℤ (PhysicalFunctionField c) := Ring.toIntAlgebra _

def physicalRoot (c : Coupling) : PhysicalCoordinateRing c :=
  AdjoinRoot.root (physicalPolynomial (R := ℂ) c)

def physicalParameter (c : Coupling) (i : Fin 5) : PhysicalCoordinateRing c :=
  AdjoinRoot.of (physicalPolynomial (R := ℂ) c) (MvPolynomial.X i)

def physicalProjection (c : Coupling) : MvPolynomial (Fin 6) ℂ →+* PhysicalCoordinateRing c :=
  (AdjoinRoot.mk (physicalPolynomial (R := ℂ) c)).comp
    (MvPolynomial.finSuccEquiv ℂ 5).toRingHom

theorem physicalProjection_surjective (c : Coupling) :
    Function.Surjective (physicalProjection c) :=
  (AdjoinRoot.mk_surjective (g := physicalPolynomial (R := ℂ) c)).comp
    (MvPolynomial.finSuccEquiv ℂ 5).surjective

theorem physicalProjection_kernel (c : Coupling) (p : MvPolynomial (Fin 6) ℂ) :
    physicalProjection c p = 0 ↔ physicalSextic c ∣ p := by
  change AdjoinRoot.mk (physicalPolynomial (R := ℂ) c)
    (MvPolynomial.finSuccEquiv ℂ 5 p) = 0 ↔ _
  rw [AdjoinRoot.mk_eq_zero, ← physicalSextic_univariate]
  exact map_dvd_iff (MvPolynomial.finSuccEquiv ℂ 5)

@[simp] theorem physicalProjection_X_zero (c : Coupling) :
    physicalProjection c (MvPolynomial.X 0) = physicalRoot c := by
  change AdjoinRoot.mk (physicalPolynomial (R := ℂ) c)
    (MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero]
  rfl

@[simp] theorem physicalProjection_X_succ (c : Coupling) (i : Fin 5) :
    physicalProjection c (MvPolynomial.X i.succ) = physicalParameter c i := by
  change AdjoinRoot.mk (physicalPolynomial (R := ℂ) c)
    (MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.X i.succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ]
  rfl

def physicalResidueMap (c : Coupling) : MvPolynomial (Fin 6) ℂ →+* PhysicalFunctionField c :=
  (algebraMap (PhysicalCoordinateRing c) (PhysicalFunctionField c)).comp (physicalProjection c)

theorem physicalResidueMap_kernel (c : Coupling) (p : MvPolynomial (Fin 6) ℂ) :
    physicalResidueMap c p = 0 ↔ physicalSextic c ∣ p :=
  residue_fractionMap_kernel (physicalProjection c) (physicalSextic c)
    (physicalProjection_kernel c) p

@[simp] theorem physicalResidueMap_C (c : Coupling) (z : ℂ) :
    physicalResidueMap c (MvPolynomial.C z) = algebraMap ℂ (PhysicalFunctionField c) z := by
  change algebraMap (PhysicalCoordinateRing c) (PhysicalFunctionField c)
    (AdjoinRoot.mk (physicalPolynomial (R := ℂ) c)
      (MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.C z))) = _
  rw [show MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.C z) =
    Polynomial.C (MvPolynomial.C z) from (MvPolynomial.finSuccEquiv ℂ 5).commutes z]
  rfl

@[simp] theorem physicalResidueMap_X_zero (c : Coupling) :
    physicalResidueMap c (MvPolynomial.X 0) =
      algebraMap (PhysicalCoordinateRing c) (PhysicalFunctionField c) (physicalRoot c) := by
  simp [physicalResidueMap]

@[simp] theorem physicalResidueMap_X_succ (c : Coupling) (i : Fin 5) :
    physicalResidueMap c (MvPolynomial.X i.succ) =
      algebraMap (PhysicalCoordinateRing c) (PhysicalFunctionField c) (physicalParameter c i) := by
  simp [physicalResidueMap]

theorem physical_normal_ne_zero (c : Coupling) :
    physicalResidueMap c (integerPartial 0 (physicalSextic c)) ≠ 0 := by
  intro h
  exact physicalSextic_not_dvd_pderiv_zero c ((physicalResidueMap_kernel c _).mp h)

/-- Five commuting tangent derivations of the physical function field. -/
def physicalTangent (c : Coupling) (i : Fin 5) :
    Derivation ℤ (PhysicalFunctionField c) (PhysicalFunctionField c) :=
  residueTangent (K := PhysicalFunctionField c) (physicalProjection c)
    (physicalProjection_surjective c)
    (integerPartial 0) (integerPartial i.succ) (physicalSextic c)
    (physicalProjection_kernel c) (physical_normal_ne_zero c)

theorem physicalTangent_apply (c : Coupling) (i : Fin 5) (p : MvPolynomial (Fin 6) ℂ) :
    physicalTangent c i (physicalResidueMap c p) =
      physicalResidueMap c (integerPartial i.succ p) -
        physicalResidueMap c (integerPartial i.succ (physicalSextic c)) /
          physicalResidueMap c (integerPartial 0 (physicalSextic c)) *
            physicalResidueMap c (integerPartial 0 p) :=
  residueTangent_apply (K := PhysicalFunctionField c) (physicalProjection c)
    (physicalProjection_surjective c)
    (integerPartial 0) (integerPartial i.succ) (physicalSextic c)
    (physicalProjection_kernel c) (physical_normal_ne_zero c) p

theorem physicalTangents_commute (c : Coupling) (i j : Fin 5) :
    Function.Commute (physicalTangent c i) (physicalTangent c j) :=
  residueTangent_commute (K := PhysicalFunctionField c) (physicalProjection c)
    (physicalProjection_surjective c)
    (integerPartial 0) (integerPartial i.succ) (integerPartial j.succ) (physicalSextic c)
    (physicalProjection_kernel c) (physical_normal_ne_zero c)
    (integerPartial_commute i.succ 0) (integerPartial_commute j.succ 0)
    (integerPartial_commute i.succ j.succ)

@[simp] theorem physicalTangent_constant (c : Coupling) (i : Fin 5) (z : ℂ) :
    physicalTangent c i (physicalResidueMap c (MvPolynomial.C z)) = 0 := by
  rw [physicalTangent_apply]
  simp

@[simp] theorem physicalTangent_algebraMap (c : Coupling) (i : Fin 5) (z : ℂ) :
    physicalTangent c i (algebraMap ℂ (PhysicalFunctionField c) z) = 0 := by
  rw [← physicalResidueMap_C, physicalTangent_constant]

theorem physicalTangent_parameter (c : Coupling) (i j : Fin 5) :
    physicalTangent c i
      (algebraMap (PhysicalCoordinateRing c) (PhysicalFunctionField c) (physicalParameter c j)) =
        if j = i then 1 else 0 := by
  rw [← physicalResidueMap_X_succ, physicalTangent_apply,
    integerPartial_X_of_ne 0 j.succ (Fin.succ_ne_zero j)]
  simp only [map_zero, mul_zero, sub_zero]
  by_cases hij : j = i
  · subst j
    simp
  · have hs : j.succ ≠ i.succ := fun h => hij (Fin.succ_injective _ h)
    simp [integerPartial_X_of_ne _ _ hs, hij]

theorem physicalTangent_root (c : Coupling) (i : Fin 5) :
    physicalTangent c i
      (algebraMap (PhysicalCoordinateRing c) (PhysicalFunctionField c) (physicalRoot c)) =
      -physicalResidueMap c (integerPartial i.succ (physicalSextic c)) /
        physicalResidueMap c (integerPartial 0 (physicalSextic c)) := by
  rw [← physicalResidueMap_X_zero, physicalTangent_apply,
    integerPartial_X_of_ne i.succ 0 (Ne.symm (Fin.succ_ne_zero i)),
    integerPartial_X_self]
  simp only [map_zero, map_one, mul_one, zero_sub, neg_div]

end FermatCover
end
