import Proposal.GenericWeightedChartJacobian
import Proposal.GenericTopExteriorCoordinates
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Actual differential volume of a weighted chart transition

The published weighted coordinate substitution and its determinant induce
this equality of ordinary universal Kahler four-forms over any base ring.
This is an exact dependency extraction; no geometric transition premise
is added beyond the actual inverse-coordinate identity.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2HodgeNormalCoordinateChange
open Module
open CycleQ2LiteralThreefoldResidueCoordinates
  (linearValues linearDirections jacobianColumns jacobianColumns_det changedCoordinate)
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]

private def realization (x : Option (Fin 3) → R) :
    (Fin 4 → R) →ₗ[R] KaehlerDifferential K R :=
  (Pi.basisFun R (Fin 4)).constr R
    (fun l => KaehlerDifferential.D K R (x (finSuccEquiv 3 l)))

private theorem realization_basis (x : Option (Fin 3) → R) (l : Fin 4) :
    realization (K := K) x (Pi.basisFun R (Fin 4) l) =
      KaehlerDifferential.D K R (x (finSuccEquiv 3 l)) :=
  Basis.constr_basis _ _ _ _

private theorem realization_direction (i : Fin 4) (x : Option (Fin 3) → R) (l : Fin 4) :
    realization (K := K) x (linearDirections (R := R) i l) =
      KaehlerDifferential.D K R (linearValues i x l) := by
  refine Fin.succAboveCases i ?_ (fun a => ?_) l
  · simp [linearDirections,linearValues]
  · simp only [linearDirections,linearValues,Fin.insertNth_apply_succAbove,
      realization_basis,finSuccEquiv_succ]

private theorem realizedColumn (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → R) (t : R)
    (ht : t * x (some k) = 1) (l : Fin 4) :
    realization (K := K) x (jacobianColumns i k x t l) =
      KaehlerDifferential.D K R (changedCoordinate i (i.succAbove k) x t (finSuccEquiv 3 l)) := by
  have hinv := (KaehlerDifferential.D K R).leibniz_of_mul_eq_one ht
  induction l using Fin.cases with
  | zero =>
    simp only [jacobianColumns,Fin.cons_zero,map_sub,map_smul,realization_basis,
      finSuccEquiv_zero,finSuccEquiv_succ,changedCoordinate,Derivation.leibniz,
      Derivation.leibniz_pow,hinv,Nat.reduceSub,pow_one]
    rw [← Nat.cast_smul_eq_nsmul R]
    simp only [Nat.cast_ofNat,smul_smul]
    module
  | succ l =>
    simp only [jacobianColumns,Fin.cons_succ,map_sub,map_smul,realization_direction,
      realization_basis,finSuccEquiv_succ,changedCoordinate,Derivation.leibniz,hinv,
      linearValues,smul_smul]
    module

def coordinateVolume (x : Option (Fin 3) → R) : ⋀[R]^4 (KaehlerDifferential K R) :=
  exteriorPower.ιMulti R 4 (fun l => KaehlerDifferential.D K R (x (finSuccEquiv 3 l)))

theorem coordinateVolume_change (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → R) (t : R)
    (ht : t * x (some k) = 1) :
    coordinateVolume (K := K) (changedCoordinate i (i.succAbove k) x t) =
      ((-1 : R)^(i.val+(i.succAbove k).val)*t^6) • coordinateVolume (K := K) x := by
  have he := congrArg (exteriorPower.map 4 (realization (K := K) x))
    (CycleQ2ResidueWedgeLinear.topWedge_eq_det_smul
      (Pi.basisFun R (Fin 4)) (jacobianColumns i k x t))
  simpa only [exteriorPower.map_apply_ιMulti,map_smul,Function.comp_def,
    realizedColumn i k x t ht,realization_basis,coordinateVolume,jacobianColumns_det] using he

end CycleQ2HodgeNormalCoordinateChange
#print axioms CycleQ2HodgeNormalCoordinateChange.coordinateVolume_change
