import Proposal.QcrGysinBTFinalGlue

/-!
# Split logarithmic residues for the universal trace comparison

The concrete excised supported cup is defined below. The coefficient calculation
and splitting-field descent for logarithmic wedge residues are proved separately.
Identifying the projective trace of that class with these coordinate residues is
still a geometric obligation; the universal unit-normalized equality is not proved.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceBridge (sX hX)

namespace QcrGysinBTClosing

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] projectiveCurveSupportExcision
attribute [local irreducible] projectiveDivisorRestrictionHom supportedDivisorGysin
attribute [local irreducible] H_dR_cup H_dR_support_cup_right kunnethPushforward
attribute [local irreducible] H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] QcrHypersurfaceResidue.traceP5
attribute [local irreducible] projectiveExcisionTrace correspondenceTrace restrictedCurveTrace
attribute [local irreducible] QcrGysinClassClosing.gammaSupported

/-- The degree-twelve support group on the actual two projection charts. -/
abbrev ExcisionSupport :=
  H_dR_support (j := ambientP5L.homOfLE
    (inf_le_right : projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood ≤
      projectiveProjectionNeighbourhood))
    (sX := projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (hProjectiveOpen projectiveProjectionNeighbourhood)
    (hProjectiveOpen (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood)) 12

/-- Cup with the actual glued incidence class, followed by supported divisor Gysin
and excision. The variable is the entire fourth de Rham class. -/
def excisedSupportedCup (alpha : H_dR sX hX 4) : ExcisionSupport :=
  (projectiveCurveSupportExcision 12)
    (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
      (hProjectiveOpen projectiveCurveComplement) hAmbient hUC
      (H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
        QcrGysinClassClosing.gammaSupported
        (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)))

section SplitResidues

open scoped BigOperators

variable {K F E N : Type} [CommRing K] [Field F] [Field E] [Field N]
variable [Algebra K F] [Algebra K E] [Algebra K N] [Algebra F E] [Algebra F N]
variable [IsScalarTower K F E] [IsScalarTower K F N]
variable [Algebra.IsSeparable F E]

/-- After split-point coordinate expansions have been identified, the ordered
normal logarithmic residues of a cup product sum to the absolute differential trace.
This coefficient calculation does not identify the geometric projective trace
with these coordinate expansions. -/
theorem split_dlogWedge_residue_eq_differentialTrace {ι : Type} [Fintype ι]
    (sigma : ι → E →ₐ[F] N)
    (htrace : ∀ x : E, algebraMap F N (Algebra.trace F E x) = ∑ i, sigma i x)
    (c p q : ℕ) (omega₁ : deRhamModule K E p) (omega₂ : deRhamModule K E q)
    (eta : ι → iteratedLaurentRing
      (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c)
    (hconst : ∀ i, iteratedLaurentConstant
      (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c (eta i) =
        (deRhamMap ((sigma i).restrictScalars K) p omega₁).1) :
    (∑ i, iteratedLaurentResidue
      (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c
      (iteratedDlogCoefficient
        (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c *
        (eta i * iteratedLaurentConst
          (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c
          (deRhamMap ((sigma i).restrictScalars K) q omega₂).1))) =
      (deRhamMap (IsScalarTower.toAlgHom K F N) (p + q)
        (finiteDiffTrace K F E (p + q) (deRhamWedge K E p q omega₁ omega₂))).1 :=
  calc
    _ = ∑ i, (deRhamWedge K N p q
        (deRhamMap ((sigma i).restrictScalars K) p omega₁)
        (deRhamMap ((sigma i).restrictScalars K) q omega₂)).1 :=
      Finset.sum_congr rfl fun i _ ↦
        iteratedLaurent_dlog_deRhamWedge_residue c p q _ _ (eta i) (hconst i)
    _ = ∑ i, (deRhamMap ((sigma i).restrictScalars K) (p + q)
        (deRhamWedge K E p q omega₁ omega₂)).1 :=
      Finset.sum_congr rfl fun i _ ↦
        congrArg (fun omega : deRhamModule K N (p + q) ↦ omega.1)
          (deRhamMap_wedge ((sigma i).restrictScalars K) p q omega₁ omega₂).symm
    _ = _ := by
      simpa only [Submodule.coe_sum] using
        (congrArg (fun omega : deRhamModule K N (p + q) ↦ omega.1)
          (finiteDiffTrace_eq_sum_of_embeddings K F E N sigma htrace (p + q)
            (deRhamWedge K E p q omega₁ omega₂))).symm

/-- Injectivity on absolute differential forms descends the split logarithmic
residue calculation. The geometric calculation supplies `hsplit`. -/
theorem differentialTrace_wedge_eq_of_split_dlog_residues
    [Algebra.IsSeparable F N] {ι : Type} [Fintype ι]
    (sigma : ι → E →ₐ[F] N)
    (htrace : ∀ x : E, algebraMap F N (Algebra.trace F E x) = ∑ i, sigma i x)
    (c p q : ℕ) (omega₁ : deRhamModule K E p) (omega₂ : deRhamModule K E q)
    (eta : ι → iteratedLaurentRing
      (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c)
    (hconst : ∀ i, iteratedLaurentConstant
      (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c (eta i) =
        (deRhamMap ((sigma i).restrictScalars K) p omega₁).1)
    (theta : deRhamModule K F (p + q))
    (hsplit : (deRhamMap (IsScalarTower.toAlgHom K F N) (p + q) theta).1 =
      ∑ i, iteratedLaurentResidue
        (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c
        (iteratedDlogCoefficient
          (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c *
          (eta i * iteratedLaurentConst
            (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c
            (deRhamMap ((sigma i).restrictScalars K) q omega₂).1))) :
    theta = finiteDiffTrace K F E (p + q) (deRhamWedge K E p q omega₁ omega₂) :=
  deRhamMap_injective_of_isSeparable K F N (p + q)
    (Subtype.ext (hsplit.trans
      (split_dlogWedge_residue_eq_differentialTrace sigma htrace c p q
        omega₁ omega₂ eta hconst)))

end SplitResidues

end QcrGysinBTClosing
