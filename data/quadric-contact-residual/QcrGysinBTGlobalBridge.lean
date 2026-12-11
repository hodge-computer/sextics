import Proposal.QcrGysinBTCoherentGysin
import Proposal.QcrGysinBTMonicCover
import Proposal.QcrGysinBTMonicProjectiveTrace

/-!
# QcrGysinBTGlobalBridge

Consolidated module combining: `QcrGysinBTGlobalBridge`, `QcrGysinBTGlobalBridgeClose`, `QcrGysinBTGlobalBridgeSeal`.
-/

set_option autoImplicit false

section

/-!
# Formal cores for the coherent Gysin bridge

The local normalization, double-fiber identities, inverse-residue naturality,
first-denominator extraction, coefficient specification and factorization closing
lemma follow Astra’s checked appendices A–J. Residue cancellation is stated for
arbitrary smooth divisor data, before specializing the expensive concrete charts.

Support enlargement is constructed on compatible affine covers and transported to
canonical supported cohomology. Its ambient projection is unchanged. The dimension
argument uses alternating cochains and a form-vanishing hypothesis; it does not
assert truncation of ordinary non-alternating cochains. The transported monic
equations are proved to vanish on the first actual curve chart.

## Remaining geometric obligations

This module does not construct the monic complement on `ambientP5L`, prove its
support inclusion, or instantiate the seven-form bound there. The arbitrary-matrix
comparison with the actual principal-cover support map and the global comparison
carrying the two-open primitives are also outstanding. Accordingly,
`overlapGeometry_of_comparison` explicitly assumes both the actual trace
factorization and the global representative comparison. It is a conditional
closing interface, not a proof of the geometric comparison.

The two parallel numerator and projective-trace sealing modules are independent
of this file’s imports.
-/

noncomputable section
namespace QcrGysinBTGlobalBridge

section AppendixA
open HodgeComputer.CechDeRham QcrSymbols QcrGysinBTCoherentGysin QcrGysinBTCoherentGysinClose
def localCupUnit : GenericFieldˣ := -1
theorem localCupUnit_val : (localCupUnit : GenericField) = -1 := rfl
theorem localChartCompatibility {A : Type} [CommRing A] [Algebra GenericField A]
    (f : Fin 4 → A) (theta : deRhamModule GenericField A 3) :
    localizedTopFormToFraction f
      ((-1 : ℤ) ^ (3 * 3) •
        deRhamWedge GenericField (NormalLocalization f) 4 3
          (regularImmersionTheta (K := GenericField) (localizedNormalUnit f))
          (deRhamMap (IsScalarTower.toAlgHom GenericField A (NormalLocalization f)) 3 theta)) =
      (localCupUnit : GenericField) • coherentLocalGysinOnQuotient f
        (deRhamMap (Ideal.Quotient.mkₐ GenericField (Ideal.span (Set.range f))) 3 theta) := by
  rw [map_zsmul, localized_log_cup_eq_coherentLocalGysinOnQuotient, localCupUnit_val,
    show (-1 : ℤ) ^ (3 * 3) = -1 from rfl, neg_one_zsmul, neg_one_smul]

end AppendixA

section AppendixB

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrPfaffianFamily (PfaffianField)
open QcrGysinBTFourNormal
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] curveClass finiteCurveTrace

open QcrGysinBTCoherentGysin QcrGysinBTMonicFractions

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] supportedLogResidueEquiv logResidueCoverEquiv

open QcrGysinBTCoherentGysinClose
attribute [local irreducible] coherentLocalGysinOnQuotient localizedTopFormToFraction
section LocalSign
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
theorem localized_totalCup_coherent (f : Fin 4 → A) (theta : deRhamModule K A 3) :
    localizedTopFormToFraction f
      ((-1 : ℤ) ^ (3 * 3) •
        deRhamWedge K (NormalLocalization f) 4 3
          (regularImmersionTheta (K := K) (localizedNormalUnit f))
          (deRhamMap (IsScalarTower.toAlgHom K A (NormalLocalization f)) 3 theta)) =
      -coherentLocalGysinOnQuotient f
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) := by
  rw [map_zsmul, localized_log_cup_eq_coherentLocalGysinOnQuotient,
    show (-1 : ℤ) ^ (3 * 3) = -1 from rfl, neg_one_zsmul]
end LocalSign
section CupTerm
variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X)
theorem fourNormalCupTerm (x : cechObj s V.open_ 4 3)
    (y : cechObj s V.open_ 3 0) (α : Fin 4 → Fin V.m) :
    cechCupTerm s V 4 3 3 0 x y α =
      -deRhamWedge K (Sec s (V.inter α)) 4 3
        (deRhamSecRes s (opensInter_le_awFront (q₁ := 3) (q₂ := 0) V.open_ α) 4 (x (α ∘ awFront 3 0)))
        (deRhamSecRes s (opensInter_le_awBack (q₁ := 3) (q₂ := 0) V.open_ α) 3 (y (α ∘ awBack 3 0))) := by
  simp only [cechCupTerm, show (-1 : ℤ) ^ (3 * 3) = -1 from rfl, neg_one_zsmul]
end CupTerm

end AppendixB

section AppendixC
open HodgeComputer.CechDeRham QcrGysinBTFinal
section Enlargement
variable {K : Type} [CommRing K] {A B C : KComplex K}
def enlarge (f : KChainMap A B) (r : KChainMap B C) :
    KChainMap (KComplex.fib f) (KComplex.fib (r.comp f)) :=
  KComplex.fibMap (KChainMap.id A) r (by simp only [KChainMap.comp_id])
theorem enlarge_entries (f : KChainMap A B) (r : KChainMap B C)
    (n : ℤ) (x : (KComplex.fib f).obj n) :
    (enlarge f r).f n x = (x.1, r.f (n - 1) x.2) := rfl
theorem enlarge_forget (f : KChainMap A B) (r : KChainMap B C) :
    (KComplex.fibProj (r.comp f)).comp (enlarge f r) = KComplex.fibProj f := rfl
end Enlargement
section ProjectionNaturality
variable {K : Type} [CommRing K] {S T : KChainSquare K}
def doubleMap (j : KChainSquare.Map S T) :
    KChainMap (KComplex.fib S.comparison) (KComplex.fib T.comparison) :=
  KComplex.fibMap j.topFiberMap j.bottomFiberMap j.comparison_comm.symm
def supportMap (j : KChainSquare.Map S T) :
    KChainMap (KComplex.fib S.g) (KComplex.fib T.g) :=
  KComplex.fibMap j.a j.c j.comm_g.symm
theorem doubleProjection_natural (j : KChainSquare.Map S T) :
    (doubleFiberProjection T.f T.k T.g T.h T.comm).comp (doubleMap j) =
      (supportMap j).comp (doubleFiberProjection S.f S.k S.g S.h S.comm) := rfl
end ProjectionNaturality

section FourEntries
variable {K : Type} [CommRing K] {A B C D : KComplex K}
theorem doubleFiber_closed_12 (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f)
    (w : (KComplex.fib (KComplex.fibMap g h hsq)).obj 12) :
    (KComplex.fib (KComplex.fibMap g h hsq)).d 12 w = 0 ↔
      (A.d 12 w.1.1 = 0 ∧ f.f 12 w.1.1 = B.dEq (by decide : (11 : ℤ) + 1 = 12) w.1.2) ∧
      (g.f 12 w.1.1 = C.dEq (by decide : (11 : ℤ) + 1 = 12) w.2.1 ∧
        h.f 11 w.1.2 = k.f 11 w.2.1 - D.dEq (by decide : (10 : ℤ) + 1 = 11) w.2.2) := by
  change ((A.d 12 w.1.1, f.f 12 w.1.1 - B.dEq (by decide : (11 : ℤ) + 1 = 12) w.1.2),
    (g.f 12 w.1.1 - C.dEq (by decide : (11 : ℤ) + 1 = 12) w.2.1,
      h.f 11 w.1.2 - (k.f 11 w.2.1 - D.dEq (by decide : (10 : ℤ) + 1 = 11) w.2.2))) = 0 ↔ _
  simp only [Prod.mk_eq_zero, sub_eq_zero]
end FourEntries

end AppendixC

section AppendixD

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrPfaffianFamily (PfaffianField)
open QcrGysinBTFourNormal
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] curveClass finiteCurveTrace

open QcrGysinBTCoherentGysin QcrGysinBTMonicFractions

attribute [local irreducible] cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] supportedLogResidueEquiv logResidueCoverEquiv

open QcrHypersurfaceResidue
attribute [local irreducible] SmoothDivisorData.incl1
attribute [local irreducible] SmoothDivisorData.fibResMap
attribute [local irreducible] SmoothDivisorHom.logPullback SmoothDivisorHom.shift2ZPullback

theorem actualResidueEntries (w : incidenceLogComplex.obj 12) :
    (supportedResidueChain projectiveDivisorRestrictionHom).f 12 w =
      (projectiveHypersurfaceDivisorData.fibResMap.f 12 w.1,
        projectiveRestrictedDivisorData.fibResMap.f 11 w.2) := by
  unfold supportedResidueChain KComplex.fibMap
  rfl

end AppendixD

section AppendixE

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrPfaffianFamily (PfaffianField)
open QcrGysinBTFourNormal
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] curveClass finiteCurveTrace

open QcrGysinBTCoherentGysin QcrGysinBTMonicFractions

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] supportedLogResidueEquiv logResidueCoverEquiv

open QcrHypersurfaceResidue
attribute [local irreducible] SmoothDivisorData.logComplex SmoothDivisorData.incl1
attribute [local irreducible] SmoothDivisorData.shift2Z SmoothDivisorData.fibResMap
attribute [local irreducible] SmoothDivisorHom.logPullback SmoothDivisorHom.shift2ZPullback
attribute [local irreducible] doubleFiberProjection KComplex.fibSwap
section ResidueCancellation
variable {K : Type} [Field K] [CharZero K]
variable {M₁ U₁ Z₁ M₂ U₂ Z₂ : Scheme.{0}}
variable [M₁.IsSeparated] [U₁.IsSeparated] [Z₁.IsSeparated]
variable [M₂.IsSeparated] [U₂.IsSeparated] [Z₂.IsSeparated]
variable {sM₁ : M₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
variable {sZ₁ : Z₁ ⟶ Spec (CommRingCat.of K)}
variable {sM₂ : M₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
variable {sZ₂ : Z₂ ⟶ Spec (CommRingCat.of K)}
variable {j₁ : U₁ ⟶ M₁} {i₁ : Z₁ ⟶ M₁} {j₂ : U₂ ⟶ M₂} {i₂ : Z₂ ⟶ M₂}
variable {hj₁ : j₁ ≫ sM₁ = sU₁} {hi₁ : i₁ ≫ sM₁ = sZ₁}
variable {hj₂ : j₂ ≫ sM₂ = sU₂} {hi₂ : i₂ ≫ sM₂ = sZ₂}
variable {D₁ : SmoothDivisorData (K := K) hj₁ hi₁}
variable {D₂ : SmoothDivisorData (K := K) hj₂ hi₂}
variable {fM : M₂ ⟶ M₁} {fU : U₂ ⟶ U₁} {fZ : Z₂ ⟶ Z₁}
variable {hfM : fM ≫ sM₁ = sM₂} {hfU : fU ≫ sU₁ = sU₂} {hfZ : fZ ≫ sZ₁ = sZ₂}

/-- Residue cancellation before specializing the smooth divisor charts. -/
theorem gysin_eq_of_residue
    (F : SmoothDivisorHom D₁ D₂ hfM hfU hfZ)
    (hM₁ : Nonempty (FinAffineCover M₁)) (hM₂ : Nonempty (FinAffineCover M₂))
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂))
    (z : H_dR_support hfZ hZ₁ hZ₂ 10)
    (w : (KComplex.fib (logSupportRestriction F)).H 12)
    (hres : supportedLogResidueEquiv F hZ₁ hZ₂ w = z) :
    supportedDivisorGysin F hM₁ hM₂ hZ₁ hZ₂ z =
      H_dR_support_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 12
        ((doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
          F.logPullback F.incl1_natural).mapH 12 w) :=
  (congrArg (supportedDivisorGysin F hM₁ hM₂ hZ₁ hZ₂) hres.symm).trans
    (supportedDivisorGysin_supportedLogResidueEquiv F hM₁ hM₂ hZ₁ hZ₂ w)
end ResidueCancellation
end AppendixE

section AppendixF
open HodgeComputer.CechDeRham QcrGysinBTFinal
section InverseNaturality
variable {K : Type} [CommRing K]
variable {L₁ L₂ V₁ V₂ M₁ M₂ : Type}
variable [AddCommGroup L₁] [Module K L₁] [AddCommGroup L₂] [Module K L₂]
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
variable [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
theorem inverseResidue_natural (e₁ : L₁ ≃ₗ[K] V₁) (e₂ : L₂ ≃ₗ[K] V₂)
    (l : L₁ →ₗ[K] L₂) (v : V₁ →ₗ[K] V₂)
    (h : ∀ x, e₂ (l x) = v (e₁ x)) (x : V₁) :
    l (e₁.symm x) = e₂.symm (v x) :=
  e₂.injective ((h (e₁.symm x)).trans
    ((congrArg v (e₁.apply_symm_apply x)).trans (e₂.apply_symm_apply (v x)).symm))
theorem supportedGysin_natural (e₁ : L₁ ≃ₗ[K] V₁) (e₂ : L₂ ≃ₗ[K] V₂)
    (p₁ : L₁ →ₗ[K] M₁) (p₂ : L₂ →ₗ[K] M₂)
    (l : L₁ →ₗ[K] L₂) (v : V₁ →ₗ[K] V₂) (m : M₁ →ₗ[K] M₂)
    (hres : ∀ x, e₂ (l x) = v (e₁ x))
    (hproj : ∀ x, p₂ (l x) = m (p₁ x)) (x : V₁) :
    m (p₁ (e₁.symm x)) = p₂ (e₂.symm (v x)) :=
  (hproj (e₁.symm x)).symm.trans
    (congrArg p₂ (inverseResidue_natural e₁ e₂ l v hres x))
end InverseNaturality

section DegreeVanish
variable {K : Type} [CommRing K] {A B : KComplex K}
theorem fibProj_bijective_at (f : KChainMap A B) (n : ℤ)
    (hprev : Subsingleton (B.H (n - 1))) (hcur : Subsingleton (B.H n)) :
    Function.Bijective ((KComplex.fibProj f).mapH n) := by
  constructor
  · intro x y hxy
    have hz : (KComplex.fibProj f).mapH n (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    obtain ⟨b, hb⟩ := (KComplex.fib_exact_at_fib f n (x - y)).mp hz
    exact sub_eq_zero.mp (hb.symm.trans
      ((congrArg (KComplex.fibConnecting f n) (hprev.elim b 0)).trans (map_zero _)))
  · intro x
    exact (KComplex.fib_exact_at_A f n x).mp (hcur.elim _ _)
end DegreeVanish

end AppendixF

section AppendixG
open HodgeComputer.CechDeRham QcrGysinBTMonicFractions QcrGysinBTMonicCover
variable {R : Type} [CommRing R] {n : ℕ}
theorem existsUnique_firstNumerator (m : Fin n → Polynomial R)
    (hm : ∀ i, (m i).Monic)
    (z : GenFrac (MvPolynomial (Fin n) R) (mPoly m))
    (hz : ∀ i, mPoly m i • z = 0) :
    ∃! b : MonicQuot m, monicFirstDenominator m hm b = z := by
  obtain ⟨b, hb⟩ := (monicFirstDenominator_mem_range_iff m hm z).mpr hz
  exact ⟨b, hb, fun b' hb' ↦ (monicFirstDenominator_injective m hm) (hb'.trans hb.symm)⟩

end AppendixG

section AppendixH

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrPfaffianFamily (PfaffianField)
open QcrGysinBTFourNormal
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] curveClass finiteCurveTrace

open QcrGysinBTCoherentGysin QcrGysinBTMonicFractions

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] supportedLogResidueEquiv logResidueCoverEquiv

open QcrGysinBTMonicProjectiveTrace
abbrev OverlapForms := deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3
def laurentValue (h : ℤ →₀ PfaffianField) : RatFunc PfaffianField :=
  h.sum fun n c ↦ algebraMap PfaffianField (RatFunc PfaffianField) c *
    (RatFunc.X : RatFunc PfaffianField) ^ n
def dt : deRhamModule GenericField (RatFunc PfaffianField) 1 :=
  exteriorPower.ιMulti (RatFunc PfaffianField) 1
    (fun _ ↦ KaehlerDifferential.D GenericField (RatFunc PfaffianField) RatFunc.X)
def coefficientForm (β : deRhamModule GenericField PfaffianField 2) (h : ℤ →₀ PfaffianField) :
    deRhamModule GenericField (RatFunc PfaffianField) 3 :=
  laurentValue h • deRhamWedge GenericField (RatFunc PfaffianField) 2 1
    (deRhamMap (IsScalarTower.toAlgHom GenericField PfaffianField (RatFunc PfaffianField)) 2 β) dt
def RegularNumeratorSpec (β : deRhamModule GenericField PfaffianField 2)
    (N : OverlapForms → BoundedNumerator PfaffianField fiberMonicDegree) : Prop :=
  ∀ θ, coefficientForm β (QcrGysinBTMonicProjectiveTrace.topMonicCoeff (N θ)) = finiteCurveTrace θ

end AppendixH

section AppendixJ

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrPfaffianFamily (PfaffianField)
open QcrGysinBTFourNormal
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] curveClass finiteCurveTrace

open QcrGysinBTCoherentGysin QcrGysinBTMonicFractions

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] supportedLogResidueEquiv logResidueCoverEquiv

theorem overlapGeometry_of_factorization
    {V : Type} [AddCommGroup V] [Module GenericField V]
    (u : GenericFieldˣ) (A : H_dR sX hX 4 → V) (N : OverlapForms → V)
    (T : V →ₗ[GenericField] H_dR sP hP 2)
    (htrace : ∀ alpha, changedStdIncidenceTrace alpha = T (A alpha))
    (hbridge : ∀ (alpha : H_dR sX hX 4) (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0),
      curveClass z hz = H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha →
      ∀ L : TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
        3 (curveAltTopSlot z).val,
      A alpha = (u : GenericField) • N L.θ₀inf)
    (heval : ∀ θ, T (N θ) = ratFuncResidueClass (finiteCurveTrace θ)) :
    OverlapGeometry := by
  refine ⟨u, fun alpha z hz hrep L ↦ ?_⟩
  rw [htrace, hbridge alpha z hz hrep L, map_smul, heval]

end AppendixJ

section SupportEnlargementCore
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
section SupportEnlargement
variable {K : Type} [CommRing K] {X V U : Scheme}
variable [X.IsSeparated] [V.IsSeparated] [U.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sV : V ⟶ Spec (CommRingCat.of K)}
variable {sU : U ⟶ Spec (CommRingCat.of K)} {jV : V ⟶ X} {jU : U ⟶ V}
variable (hjV : jV ≫ sX = sV) (hjU : jU ≫ sV = sU)
variable (hX : Nonempty (FinAffineCover X)) (hV : Nonempty (FinAffineCover V))
variable (hU : Nonempty (FinAffineCover U))
variable (CX : FinAffineCover X) (CV : FinAffineCover V) (CU : FinAffineCover U)
variable (ρV : Fin CV.m → Fin CX.m) (hρV : ∀ i, CV.open_ i ≤ jV ⁻¹ᵁ CX.open_ (ρV i))
variable (ρU : Fin CU.m → Fin CV.m) (hρU : ∀ i, CU.open_ i ≤ jU ⁻¹ᵁ CV.open_ (ρU i))

def supportEnlargeOfCovers (n : ℤ) :
    H_dR_support hjV hX hV n →ₗ[K]
      H_dR_support (j := jU ≫ jV) (by rw [Category.assoc, hjV, hjU]) hX hU n :=
  supportMapOfCovers hjV (by rw [Category.assoc, hjV, hjU]) hX hV hX hU
    CX CV CX CU ρV hρV (ρV ∘ ρU)
    (fun i ↦ (hρU i).trans (fun _ hx ↦ hρV (ρU i) hx))
    (KChainMap.id _) (pullbackChainMap hjU CU CV ρU hρU)
    (by rw [KChainMap.comp_id]; exact (pullbackChainMap_comp hjU hjV CU CV CX ρU hρU ρV hρV).symm) n

theorem supportEnlargeOfCovers_forget (n : ℤ) (z : H_dR_support hjV hX hV n) :
    H_dR_support_to_H_dR (j := jU ≫ jV) (by rw [Category.assoc, hjV, hjU]) hX hU n
      (supportEnlargeOfCovers hjV hjU hX hV hU CX CV CU ρV hρV ρU hρU n z) =
      H_dR_support_to_H_dR hjV hX hV n z := by
  unfold supportEnlargeOfCovers supportMapOfCovers
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [H_dR_support_to_H_dR_equiv]
  erw [LinearMap.comp_apply, LinearEquiv.coe_coe, KComplex.fibMap_proj_mapH (K := K),
    KChainMap.mapH_id]
  erw [← H_dR_support_to_H_dR_equiv, LinearEquiv.apply_symm_apply]

/-- Enlarge support along a composable pair, choosing compatible affine covers. -/
def supportEnlarge (n : ℤ) :
    H_dR_support hjV hX hV n →ₗ[K]
      H_dR_support (j := jU ≫ jV) (by rw [Category.assoc, hjV, hjU]) hX hU n :=
  let CX := Classical.choice hX
  let exV := FinAffineCover.exists_refining_preimage hV jV CX
  let exU := FinAffineCover.exists_refining_preimage hU jU exV.choose
  supportEnlargeOfCovers hjV hjU hX hV hU CX exV.choose exU.choose
    exV.choose_spec.choose exV.choose_spec.choose_spec
    exU.choose_spec.choose exU.choose_spec.choose_spec n

theorem supportEnlarge_forget (n : ℤ) (z : H_dR_support hjV hX hV n) :
    H_dR_support_to_H_dR (j := jU ≫ jV) (by rw [Category.assoc, hjV, hjU]) hX hU n
      (supportEnlarge hjV hjU hX hV hU n z) = H_dR_support_to_H_dR hjV hX hV n z := by
  exact supportEnlargeOfCovers_forget hjV hjU hX hV hU _ _ _ _ _ _ _ n z

end SupportEnlargement

end SupportEnlargementCore

section DimensionBoundCore
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap

theorem bijective_of_equiv_square {A B C D : Type}
    (e₁ : A ≃ B) (e₂ : C ≃ D) (f : A → C) (g : B → D)
    (h : ∀ a, g (e₁ a) = e₂ (f a)) (hf : Function.Bijective f) : Function.Bijective g := by
  have hg : g = e₂ ∘ f ∘ e₁.symm := funext fun b ↦
    (congrArg g (e₁.apply_symm_apply b)).symm.trans (h (e₁.symm b))
  exact hg.symm ▸ e₂.bijective.comp (hf.comp e₁.symm.bijective)

theorem cohomology_subsingleton_of_obj {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) (h : Subsingleton (C.obj n)) : Subsingleton (C.H n) := by
  apply (C.H_subsingleton_iff n).mpr
  exact fun x _ ↦ (h.elim x 0).symm ▸ (C.boundaries n).zero_mem

section AlternatingBound
variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X)

omit [X.IsSeparated] in
theorem cechAltObj_subsingleton_above (d n : ℕ) (hn : d + V.m ≤ n)
    (hforms : ∀ p, d < p → ∀ q (α : Fin (q + 1) → Fin V.m),
      Subsingleton (deRhamSec s (V.inter α) p)) :
    Subsingleton ((cechAltComplex s V).obj (Int.ofNat n)) := by
  refine ⟨fun x y ↦ ?_⟩
  funext p q hpq
  by_cases hq : V.m ≤ q
  · exact (cechAltSubmodule_subsingleton_of_ge s V.open_ p q hq).elim _ _
  · exact Subtype.ext (funext fun α ↦
      (hforms p (by have := hpq.down; omega) q α).elim _ _)

theorem H_dR_subsingleton_above_of_forms
    (hX : Nonempty (FinAffineCover X)) (d n : ℕ) (hn : d + V.m ≤ n)
    (hforms : ∀ p, d < p → ∀ q (α : Fin (q + 1) → Fin V.m),
      Subsingleton (deRhamSec s (V.inter α) p)) :
    Subsingleton (H_dR s hX (Int.ofNat n)) := by
  exact @Equiv.subsingleton _ _
    (((cechAltIncl_isQuasiIso s V).equiv (Int.ofNat n)).trans
      (H_dR_equiv s hX V (Int.ofNat n))).symm.toEquiv
    (cohomology_subsingleton_of_obj _ _ (cechAltObj_subsingleton_above s V d n hn hforms))
end AlternatingBound

section ForgetSupport
variable {K : Type} [CommRing K] {X U : Scheme} [X.IsSeparated] [U.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
variable {j : U ⟶ X}

theorem forgetSupport_bijective_of_vanish (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ)
    (hprev : Subsingleton (H_dR sU hU (n - 1)))
    (hcur : Subsingleton (H_dR sU hU n)) :
    Function.Bijective (H_dR_support_to_H_dR hj hX hU n) := by
  obtain ⟨CU, ρ, hρ⟩ := FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)
  have hp : Subsingleton ((cechDeRhamComplex sU CU).H (n - 1)) :=
    @Equiv.subsingleton _ _ (H_dR_equiv sU hU CU (n - 1)).toEquiv hprev
  have hc : Subsingleton ((cechDeRhamComplex sU CU).H n) :=
    @Equiv.subsingleton _ _ (H_dR_equiv sU hU CU n).toEquiv hcur
  have hb := fibProj_bijective_at (pullbackChainMap hj CU (Classical.choice hX) ρ hρ) n hp hc
  exact bijective_of_equiv_square
    (H_dR_support_equiv hj hX hU (Classical.choice hX) CU ρ hρ n).toEquiv
    (H_dR_equiv sX hX (Classical.choice hX) n).toEquiv _ _
    (fun z ↦ H_dR_support_to_H_dR_equiv hj hX hU (Classical.choice hX) CU ρ hρ n z) hb
end ForgetSupport

end DimensionBoundCore

section FourOpenBound
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap

/-- Four complement opens and a seven-form bound make forgetting support bijective in degree 12. -/
theorem forgetSupport_bijective_twelve_of_fourCover
    {K : Type} [Field K] [CharZero K] {X U : Scheme} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (V : FinAffineCover U) (hm : V.m ≤ 4)
    (hforms : ∀ p, 7 < p → ∀ q (α : Fin (q + 1) → Fin V.m),
      Subsingleton (deRhamSec sU (V.inter α) p)) :
    Function.Bijective (H_dR_support_to_H_dR hj hX hU 12) :=
  forgetSupport_bijective_of_vanish hj hX hU 12
    (H_dR_subsingleton_above_of_forms sU V hU 7 11 (by omega) hforms)
    (H_dR_subsingleton_above_of_forms sU V hU 7 12 (by omega) hforms)

end FourOpenBound

section TransportedEquations
open HodgeComputer.CechDeRham QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBT QcrGysinBTMonicCover
/-- The monic equations transported back to the original homogeneous coordinates. -/
def originalMonicHomogPoly (k : Fin 4) : MvPolynomial (Fin 6) PfaffianField :=
  projectionPolynomialEquiv PfaffianField (monicHomogPoly k)

theorem originalMonicHomogPoly_affine0 (k : Fin 4) :
    curveAffineQuotient 0 (originalMonicHomogPoly k) = 0 := by
  have h := monicHomogPoly_aeval_affine k
  suffices he : curveAffineQuotient 0 (originalMonicHomogPoly k) =
      Polynomial.aeval (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))
        (monicDehomog0 k (monicHomogPoly k)) from he.trans h
  change ((curveAffineQuotient 0).comp (projectionPolynomialEquiv PfaffianField).toAlgHom)
      (monicHomogPoly k) =
    ((Polynomial.aeval (R := Polynomial PfaffianField)
      (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))).restrictScalars PfaffianField |>.comp
      (monicDehomog0 k)) (monicHomogPoly k)
  refine MvPolynomial.hom_congr_vars (R := PfaffianField) (S := curveAffineRing0) (σ := Fin 6)
    (f₁ := ((curveAffineQuotient 0).comp
      (projectionPolynomialEquiv PfaffianField).toAlgHom).toRingHom)
    (f₂ := ((Polynomial.aeval (R := Polynomial PfaffianField)
      (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))).restrictScalars PfaffianField |>.comp
        (monicDehomog0 k)).toRingHom) ?_ ?_ rfl
  · ext c
    simp
    change curveAffineQuotient 0 (projectionPolynomialEquiv PfaffianField (MvPolynomial.C c)) =
      curveProjectionAlgebra0 (Polynomial.C c)
    simp [projectionPolynomialEquiv, curveProjectionAlgebra0]
  · intro i hi _
    have hi' := monicHomogPoly_vars k hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
    rcases hi' with rfl | rfl | rfl
    · change curveAffineQuotient 0 (projectionPolynomialEquiv PfaffianField (MvPolynomial.X 0)) =
        Polynomial.aeval (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))
          (monicDehomog0 k (MvPolynomial.X 0))
      rw [show projectionPolynomialEquiv PfaffianField (MvPolynomial.X 0) = projectionForms 0 from
        projectionPolynomialEquiv_first PfaffianField 0, curveAffineQuotient_normalization]
      simp [monicDehomog0]
    · change curveAffineQuotient 0 (projectionPolynomialEquiv PfaffianField (MvPolynomial.X 1)) =
        Polynomial.aeval (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))
          (monicDehomog0 k (MvPolynomial.X 1))
      rw [show projectionPolynomialEquiv PfaffianField (MvPolynomial.X 1) = projectionForms 1 from
        projectionPolynomialEquiv_first PfaffianField 1]
      simp only [monicDehomog0, MvPolynomial.aeval_X, one_ne_zero, ite_false, ite_true,
        Polynomial.aeval_C]
      change curveAffineQuotient 0 (projectionForms 1) = curveProjectionAlgebra0 Polynomial.X
      simp only [curveProjectionAlgebra0, Polynomial.aeval_X]
      rfl
    · change curveAffineQuotient 0 (projectionPolynomialEquiv PfaffianField
          (MvPolynomial.X (Fin.natAdd 2 k))) =
        Polynomial.aeval (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))
          (monicDehomog0 k (MvPolynomial.X (Fin.natAdd 2 k)))
      simp only [monicDehomog0, MvPolynomial.aeval_X,
        QcrGysinBTGenFracTransform.normalIndex_ne_zero,
        QcrGysinBTGenFracTransform.normalIndex_ne_one, ite_false, ite_true, Polynomial.aeval_X]
      fin_cases k <;> simp [projectionPolynomialEquiv, projectionCoordinates]

end TransportedEquations

section ActualClasses

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrPfaffianFamily (PfaffianField)
open QcrGysinBTFourNormal
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] curveClass finiteCurveTrace

open QcrGysinBTCoherentGysin QcrGysinBTMonicFractions

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] supportedLogResidueEquiv logResidueCoverEquiv

open QcrGysinBTProductEvalClose
def ambientIncidenceClass (alpha : H_dR sX hX 4) :
    H_dR sAmbientP5L hAmbientP5L 12 :=
  H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
    rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
    (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
      (hProjectiveOpen projectiveCurveComplement) hAmbient hUC (incidenceSupportedCup alpha))
attribute [local irreducible] ambientIncidenceClass
def changedAmbientIncidenceClass (alpha : H_dR sX hX 4) :
    H_dR sAmbientP5L hAmbientP5L 12 :=
  H_dR_pullback QcrGysinBTProductEval.productInverseChange_comp_structure
    hAmbientP5L hAmbientP5L 12 (ambientIncidenceClass alpha)
attribute [local irreducible] changedAmbientIncidenceClass prodResidueH

/-- Coordinate transport for an arbitrary ambient class, before specializing its source. -/
theorem productTrace_changed (z : H_dR sAmbientP5L hAmbientP5L 12) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projChangedStdResidue z =
      prodResidueH (H_dR_pullback QcrGysinBTProductEval.productInverseChange_comp_structure
        hAmbientP5L hAmbientP5L 12 z) := by
  unfold prodResidueH
  exact productEvaluation_changed z

/-- Conditional closing interface. Both the actual trace factorization and the global
representative comparison are explicit hypotheses. -/
theorem overlapGeometry_of_comparison
    (u : GenericFieldˣ) (R : OverlapForms → H_dR sAmbientP5L hAmbientP5L 12)
    (htrace : ∀ alpha, changedStdIncidenceTrace alpha =
      prodResidueH (changedAmbientIncidenceClass alpha))
    (hbridge : ∀ (alpha : H_dR sX hX 4) (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0),
      curveClass z hz = H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha →
      ∀ L : TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
        3 (curveAltTopSlot z).val,
      changedAmbientIncidenceClass alpha = (u : GenericField) • R L.θ₀inf)
    (heval : ∀ θ, prodResidueH (R θ) = ratFuncResidueClass (finiteCurveTrace θ)) :
    OverlapGeometry :=
  overlapGeometry_of_factorization u changedAmbientIncidenceClass R prodResidueH htrace hbridge heval
end ActualClasses

end QcrGysinBTGlobalBridge

end

end

section

/-!
# Concrete prerequisites for closing the global support bridge

The transported monic equations are homogeneous and vanish on both actual
curve charts. Their normalized product-chart opens give a concrete twenty-four
open affine refinement of the monic complement. Absolute forms above degree
seven vanish on every affine ambient open and every affine open of an ambient
open subscheme. Consequently any four-open affine cover of such a subscheme
gives bijective forgetting of support in degree twelve.

The matrix relation gives the actual inclusion of principal complements, the
ordered adjugate identity, and compatibility of diagonal localization restriction
with the first-power Koszul determinant map.

The global affineness of each of the four monic opens, the support inclusion
for the curve immersion, the arbitrary-matrix canonical Cech transformation,
and the global supported-Gysin representative comparison remain unproved here.
In particular the twenty-four-open refinement does not establish the required
four-open bound, and the generic four-cover theorem is not its specialization.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTGlobalBridge QcrGysinBTMonicProjectiveTraceSeal

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement

namespace QcrGysinBTGlobalBridgeClose

theorem originalMonicHomogPoly_isHomogeneous (k : Fin 4) :
    (originalMonicHomogPoly k).IsHomogeneous
      (QcrGysinBTMonicFractions.fiberMonicDegree k) := by
  have hc (i : Fin 6) : (projectionCoordinates PfaffianField i).IsHomogeneous 1 := by
    fin_cases i <;> dsimp [projectionCoordinates]
    · exact ((MvPolynomial.isHomogeneous_X _ _).add
        (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
    · exact ((MvPolynomial.isHomogeneous_X _ _).add
        (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
    all_goals exact MvPolynomial.isHomogeneous_X _ _
  change (MvPolynomial.aeval (projectionCoordinates PfaffianField)
    (QcrGysinBTMonicCover.monicHomogPoly k)).IsHomogeneous _
  simpa only [one_mul] using
    (QcrGysinBTMonicCover.monicHomogPoly_isHomogeneous k).aeval _ hc

/-- The second curve chart embeds in its reciprocal overlap, by its free
module structure over the projection line. -/
theorem curveOverlapLocalizationMap_one_injective :
    Function.Injective (curveOverlapLocalizationMap 1) := by
  apply IsLocalization.injective (M := Submonoid.powers (curveAffineOtherCoordinate 1))
    (curveOverlapAt 1)
  rintro s ⟨n, rfl⟩
  have hx : curveAffineOtherCoordinate 1 =
      algebraMap (Polynomial PfaffianField) curveAffineRing1 Polynomial.X :=
    (Polynomial.aeval_X curveAffineCoordinate1).symm
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro a ha
    have hzero : (Polynomial.X ^ n : Polynomial PfaffianField) • a = 0 := by
      simpa only [Algebra.smul_def, map_pow, ← hx] using ha
    exact ((smul_eq_zero (R := Polynomial PfaffianField)).mp hzero).resolve_left
      (pow_ne_zero n Polynomial.X_ne_zero)
  · intro a ha
    have hzero : (Polynomial.X ^ n : Polynomial PfaffianField) • a = 0 := by
      simpa only [Algebra.smul_def, map_pow, ← hx] using
        (mul_comm (curveAffineOtherCoordinate 1 ^ n) a).trans ha
    exact ((smul_eq_zero (R := Polynomial PfaffianField)).mp hzero).resolve_left
      (pow_ne_zero n Polynomial.X_ne_zero)

/-- The rescaling map from chart one into the chart-zero overlap is injective. -/
theorem curveOverlapChartMap_zero_injective :
    Function.Injective (curveOverlapChartMap 0) := by
  intro x y hxy
  apply curveOverlapLocalizationMap_one_injective
  apply curveOverlapEquiv.symm.injective
  exact (curveOverlapTransition_base 0 x).trans
    (hxy.trans (curveOverlapTransition_base 0 y).symm)

/-- The transported monic equations vanish on the second actual curve chart too. -/
theorem originalMonicHomogPoly_affine1 (k : Fin 4) :
    curveAffineQuotient 1 (originalMonicHomogPoly k) = 0 := by
  apply curveOverlapChartMap_zero_injective
  rw [map_zero]
  refine (curveOverlapChartMap_quotient 0 (originalMonicHomogPoly k)).trans ?_
  rw [curveOverlapScale_homogeneous 0 _ _ (originalMonicHomogPoly_isHomogeneous k)]
  change curveOverlapInverse 0 ^ QcrGysinBTMonicFractions.fiberMonicDegree k *
    curveOverlapLocalizationMap 0 (curveAffineQuotient 0 (originalMonicHomogPoly k)) = 0
  rw [originalMonicHomogPoly_affine0, map_zero, mul_zero]

/-- The original-coordinate distinguished monic open. -/
def monicComplementOpen (k : Fin 4) : ambientP5L.Opens :=
  monicBasicOpen (originalMonicHomogPoly k)

/-- Complement of the common zero locus of the four transported monic equations. -/
def monicComplementUnion : ambientP5L.Opens :=
  ⨆ k : Fin 4, monicComplementOpen k

/-- The explicit affine chart pieces of the four distinguished opens. -/
def monicComplementChart (k : Fin 4) (j : Fin 6) : ambientP5L.Opens :=
  productChartBasicOpen j (originalMonicHomogPoly k)

theorem monicComplementChart_isAffine (k : Fin 4) (j : Fin 6) :
    IsAffineOpen (monicComplementChart k j) :=
  productChartBasicOpen_isAffine j (originalMonicHomogPoly k)

theorem monicComplementChart_le (k : Fin 4) (j : Fin 6) :
    monicComplementChart k j ≤ monicComplementUnion :=
  (productChartBasicOpen_le_monicBasicOpen j (originalMonicHomogPoly k)).trans
    (le_iSup monicComplementOpen k)

/-- Enumerate the twenty-four affine chart pieces in equation-first order. -/
def monicComplementChartFamily (i : Fin 24) : ambientP5L.Opens :=
  monicComplementChart ((finProdFinEquiv : Fin 4 × Fin 6 ≃ Fin 24).symm i).1
    ((finProdFinEquiv : Fin 4 × Fin 6 ≃ Fin 24).symm i).2

theorem monicComplementChartFamily_covers :
    ⨆ i, monicComplementChartFamily i = monicComplementUnion := by
  apply le_antisymm
  · exact iSup_le fun i ↦ monicComplementChart_le _ _
  · intro x hx
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hk
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨finProdFinEquiv (k, j), by
        simpa only [monicComplementChartFamily, Equiv.symm_apply_apply,
          monicComplementChart] using hj⟩

/-- A concrete affine cover of the support complement. Its twenty-four opens
are the standard-chart refinement of the four desired global opens. -/
def monicComplementChartCover : FinAffineCover monicComplementUnion.toScheme :=
  FinAffineCover.ofOpensFamily monicComplementChartFamily
    (fun _ ↦ monicComplementChart_le _ _)
    (fun _ ↦ monicComplementChart_isAffine _ _) monicComplementChartFamily_covers

/-- The dimension bound extends from standard charts to every affine ambient open. -/
theorem ambientAffine_forms_subsingleton {U : ambientP5L.Opens}
    (hU : IsAffineOpen U) (p : ℕ) (hp : 7 < p) :
    Subsingleton (deRhamSec sAmbientP5L U p) := by
  let V : Fin 6 → ambientP5L.Opens := fun j ↦ U ⊓ projectiveProductCover.open_ j
  have hV : ∀ j, IsAffineOpen (V j) := fun j ↦ hU.inf (projectiveProductCover.isAffine j)
  have hcov : ⨆ j, V j = U := by
    apply le_antisymm
    · exact iSup_le fun _ ↦ inf_le_left
    · intro x hx
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (show x ∈ ⨆ j, projectiveProductCover.open_ j from
          projectiveProductCover.covers.symm ▸ trivial)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hx, hj⟩
  have hinj := (cechAugExact_of_affine sAmbientP5L hU V hV hcov p).inj
  refine ⟨fun x y ↦ hinj ?_⟩
  funext α
  have hchart : projectiveProductCover.inter (fun _ : Fin 1 ↦ α 0) =
      projectiveProductCover.open_ (α 0) := by
    simp only [FinAffineCover.inter, opensInter, iInf_const]
  have hz : Subsingleton (deRhamSec sAmbientP5L
      (projectiveProductCover.inter (fun _ : Fin 1 ↦ α 0)) p) :=
    ⟨fun a b ↦ (QcrGysinBTProductEval.productForms_eq_zero (fun _ : Fin 1 ↦ α 0) p hp a).trans
      (QcrGysinBTProductEval.productForms_eq_zero (fun _ : Fin 1 ↦ α 0) p hp b).symm⟩
  rw [hchart] at hz
  let := hz
  have hz' := deRhamSec_subsingleton_of_le sAmbientP5L
    (IsAffineOpen.iInf fun i ↦ hV (α i)) (projectiveProductCover.isAffine (α 0))
    ((iInf_le (fun i ↦ V (α i)) 0).trans inf_le_right) p
  exact hz'.elim _ _

/-- The same bound on affine opens of any open subscheme of the ambient product. -/
theorem ambientOpenAffine_forms_subsingleton (U : ambientP5L.Opens)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (p : ℕ) (hp : 7 < p) :
    Subsingleton (deRhamSec (U.ι ≫ sAmbientP5L) V p) := by
  have := ambientAffine_forms_subsingleton (hV.image_of_isOpenImmersion U.ι) p hp
  exact (deRhamFormEquiv (R := GenericField) (A := Sec sAmbientP5L (U.ι ''ᵁ V))
    (KunnethPullbackAux.secOpenEquiv U.ι sAmbientP5L V)
    p).symm.injective.subsingleton

/-- A four-open affine cover of any ambient open suffices in degree twelve;
the differential-form hypothesis is discharged by the ambient dimension. -/
theorem forgetSupport_bijective_of_fourCover (U : ambientP5L.Opens)
    (V : FinAffineCover U.toScheme) (hm : V.m ≤ 4) :
    Function.Bijective (H_dR_support_to_H_dR (j := U.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L ⟨V⟩ 12) :=
  forgetSupport_bijective_twelve_of_fourCover rfl hAmbientP5L ⟨V⟩ V hm
    (fun p hp _ α ↦ ambientOpenAffine_forms_subsingleton U (V.inter_isAffine α) p hp)

/-- Form vanishing on every intersection of the concrete affine chart cover. -/
theorem monicComplementChartCover_forms_subsingleton (p : ℕ) (hp : 7 < p)
    (q : ℕ) (α : Fin (q + 1) → Fin monicComplementChartCover.m) :
    Subsingleton (deRhamSec (monicComplementUnion.ι ≫ sAmbientP5L)
      (monicComplementChartCover.inter α) p) :=
  ambientOpenAffine_forms_subsingleton monicComplementUnion
    (monicComplementChartCover.inter_isAffine α) p hp

section PrincipalComparison

open scoped BigOperators

/-- The actual principal-complement inclusion for a matrix relation. -/
theorem principalComplement_matrix_le {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) (f m : Fin 4 → Sec s ⊤)
    (M : Matrix (Fin 4) (Fin 4) (Sec s ⊤)) (hM : M.mulVec f = m) :
    basicOpenSup s m ≤ basicOpenSup s f :=
  basicOpenSup_le_of_span_le s m f (hM ▸ span_range_mulVec_le M f)

/-- The adjugate identity in the required order of the four denominators. -/
theorem matrix_adjugate_relation {A : Type} [CommRing A]
    (f m : Fin 4 → A) (M : Matrix (Fin 4) (Fin 4) A) (hM : M.mulVec f = m)
    (i : Fin 4) : M.det * f i = ∑ j, M.adjugate i j * m j := by
  have h := congrArg (fun v ↦ M.adjugate.mulVec v) hM
  change M.adjugate.mulVec (M.mulVec f) = M.adjugate.mulVec m at h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  exact congrFun h i

open QcrGysinBTMonicFractions QcrGysinBTGenFracTransform

/-- For diagonal matrices, the actual localization restriction agrees with
the determinant map from the first-power Koszul quotient. The general
matrix comparison is a separate obligation. -/
theorem diagonalFraction_koszul_compat {A T : Type*} [CommRing A]
    [AddCommGroup T] [Module A T] (f a : Fin 4 → A) (ω : T) :
    diagonalMap f a (genFrac ω f) =
      matrixTopKoszulToFraction (f := f) (g := fun i ↦ a i * f i) (Matrix.diagonal a)
        (by ext i; simp [Matrix.mulVec, dotProduct, Matrix.diagonal])
        ((topKoszulBoundaries (T := T) f).mkQ ω) := by
  rw [diagonalMap_genFrac, matrixTopKoszulToFraction_mk, Matrix.det_diagonal]

end PrincipalComparison

end QcrGysinBTGlobalBridgeClose

end

end

section

/-!
# The exact four-open monic complement

The normalized product-chart opens agree with the homogeneous distinguished
opens transported along the coefficient-field projective isomorphism. Thus the
monic complement has the exact four-open affine cover, and forgetting support
in degree twelve is a linear equivalence.

The curve-support inclusion, the canonical arbitrary-matrix Cech transformation,
and the global supported-Gysin representative comparison are not proved here.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose
open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTMonicProjectiveTraceFinal
open QcrHypersurfaceResidue
open QcrCurveSmooth

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement

namespace QcrGysinBTGlobalBridgeSeal

private def awayCast {A : Type} [CommRing A]
    {σ : Type} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {x y : A} (h : x = y) :
    HomogeneousLocalization.Away 𝒜 x ≃+* HomogeneousLocalization.Away 𝒜 y := by
  subst y
  exact RingEquiv.refl _

private theorem away_section_map_of_eq {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {d : ℕ} {x : A} {y : B} (hx : x ∈ 𝒜 d) (hxy : φ x = y)
    (hle : Proj.basicOpen ℬ y ≤ Proj.map φ hφ ⁻¹ᵁ Proj.basicOpen 𝒜 x)
    (z : HomogeneousLocalization.Away 𝒜 x) :
    ((Proj.map φ hφ).appLE (Proj.basicOpen 𝒜 x) (Proj.basicOpen ℬ y) hle).hom
      ((Proj.awayToSection 𝒜 x).hom z) =
    (Proj.awayToSection ℬ y).hom
      (awayCast (𝒜 := ℬ) hxy (HomogeneousLocalization.Away.map φ x z)) := by
  subst y
  exact congrArg (fun ψ ↦ ψ.hom z) (Proj.awayToSection_comp_appLE φ hφ hx)

private theorem coefficient_chart_sections (j : Fin 6)
    (z : ProjSecAway (projZeroEquiv GenericField 5) (MvPolynomial.X j)) :
    (fieldToGeneric.appLE (projOpen GenericField 5 j) (projOpen PfaffianField 5 j)
      (fieldToGeneric_preimage_projOpen j).symm.le).hom
      (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one z) =
      projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one (coefficientAwayMap j z) := by
  exact away_section_map_of_eq coefficientGraded _
    (mem_ProjGrad_X GenericField 5 j)
    (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from
      MvPolynomial.map_X _ _) _ z

private theorem inverse_preimage_chart (j : Fin 6) :
    ambientP5LIsoProj.inv ⁻¹ᵁ projectiveProductCover.open_ j =
      projOpen PfaffianField 5 j := by
  rw [← ambientP5LIsoProj_preimage_projOpen, ← Scheme.Hom.comp_preimage,
    Iso.inv_hom_id, Scheme.Hom.id_preimage]

private theorem productChartPolynomialEquiv_C (j : Fin 6) (c : PfaffianField) :
    productChartPolynomialEquiv j (MvPolynomial.C c) =
      secPullback projectiveProductData.h₁ (le_preimage_top projectivePrP _)
        (QcrGysinBinding.coefficientSectionsEquiv.symm c) := by
  change productChartPolynomialEquiv j (MvPolynomial.monomial 0 c) = _
  simp only [productChartPolynomialEquiv, AlgEquiv.trans_apply,
    AlgEquiv.symm_restrictScalars, AlgEquiv.restrictScalars_apply,
    MvPolynomial.algebraTensorAlgEquiv_symm_monomial,
    Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  change affineProductSectionsEquiv projectiveProductData
    ((QcrGysinBTStdResidue.stdCover).isAffine j)
    (QcrGysinBinding.coefficientSectionsEquiv.symm c ⊗ₜ[GenericField]
      (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly GenericField 5 j).symm 1))) = _
  erw [map_one, map_one, affineProductSectionsEquiv_tmul, map_one, mul_one]
  rfl

private theorem affineChart_sections_apply {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    (g : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion g]
    (hg : g ≫ sX = affineStructure K A) (U : X.Opens) (hU : g.opensRange = U)
    (x : Sec sX U) :
    QcrCurveSmooth.secEquivOfAffineChart sX g hg U hU x =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
        ((g.appLE U ⊤ (fun y _ ↦ hU ▸ show g y ∈ g.opensRange from ⟨y, rfl⟩)).hom x) := by
  subst U
  rfl

private theorem coefficientSectionsEquiv_apply (c : Sec QcrGysinClass.sP ⊤) :
    QcrGysinBinding.coefficientSectionsEquiv c =
      (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).hom.hom c := by
  erw [QcrGysinBinding.coefficientSectionsEquiv, affineChart_sections_apply]
  simp [Scheme.Hom.appLE]
  change (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).hom.hom
    (((Spec (CommRingCat.of PfaffianField)).presheaf.map (𝟙 (Opposite.op ⊤))).hom c) = _
  erw [(Spec (CommRingCat.of PfaffianField)).presheaf.map_id]
  rfl

private theorem productChartPolynomialEquiv_X (j : Fin 6) (i : Fin 5) :
    productChartPolynomialEquiv j (MvPolynomial.X i) =
      secPullback projectiveProductData.h₂ le_rfl
        (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
          (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
          ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))) := by
  simp only [productChartPolynomialEquiv, AlgEquiv.trans_apply,
    AlgEquiv.symm_restrictScalars, AlgEquiv.restrictScalars_apply,
    MvPolynomial.algebraTensorAlgEquiv_symm_X, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  change affineProductSectionsEquiv projectiveProductData
    (QcrGysinBTStdResidue.stdCover.isAffine j)
    (QcrGysinBinding.coefficientSectionsEquiv.symm 1 ⊗ₜ[GenericField]
      (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i)))) = _
  erw [affineProductSectionsEquiv_tmul, map_one, map_one, one_mul]
  rfl

private theorem inverse_polynomial_C (j : Fin 6) (c : PfaffianField) :
    (ambientP5LIsoProj.inv.appLE (projectiveProductCover.open_ j)
      (projOpen PfaffianField 5 j) (inverse_preimage_chart j).symm.le).hom
      (productChartPolynomialEquiv j (MvPolynomial.C c)) =
      projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly PfaffianField 5 j).symm (MvPolynomial.C c)) := by
  rw [productChartPolynomialEquiv_C]
  change (projectivePrP.appLE ⊤ (projectiveProductCover.open_ j) _ ≫
    ambientP5LIsoProj.inv.appLE (projectiveProductCover.open_ j)
      (projOpen PfaffianField 5 j) _).hom
        (QcrGysinBinding.coefficientSectionsEquiv.symm c) = _
  rw [Scheme.Hom.appLE_comp_appLE, ambientP5LIsoProj_inv_projectivePrP]
  have hc : QcrGysinBinding.coefficientSectionsEquiv.symm c =
      (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).inv.hom c := by
    apply (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).hom.hom
      (QcrGysinBinding.coefficientSectionsEquiv.symm c) =
        (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).commRingCatIsoToRingEquiv
          ((Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).commRingCatIsoToRingEquiv.symm c)
    rw [← coefficientSectionsEquiv_apply, AlgEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]
  rw [hc]
  change algebraMap PfaffianField (Sec (sProjSpace PfaffianField 5)
    (projOpen PfaffianField 5 j)) c = _
  exact ((projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
    (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one).commutes c).symm.trans
      (congrArg (projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one)
        ((projAwayEquivPoly PfaffianField 5 j).symm.commutes c).symm)

private theorem inverse_polynomial_X (j : Fin 6) (i : Fin 5) :
    (ambientP5LIsoProj.inv.appLE (projectiveProductCover.open_ j)
      (projOpen PfaffianField 5 j) (inverse_preimage_chart j).symm.le).hom
      (productChartPolynomialEquiv j (MvPolynomial.X i)) =
      projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly PfaffianField 5 j).symm (MvPolynomial.X i)) := by
  rw [productChartPolynomialEquiv_X]
  change (projectivePr5.appLE (projOpen GenericField 5 j)
      (projectiveProductCover.open_ j) _ ≫
    ambientP5LIsoProj.inv.appLE (projectiveProductCover.open_ j)
      (projOpen PfaffianField 5 j) _).hom
        (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
          (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
          ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))) = _
  erw [Scheme.Hom.appLE_comp_appLE]
  simp only [ambientP5LIsoProj_inv_projectivePr5]
  rw [coefficient_chart_sections]
  congr 1
  apply (projAwayEquivPoly PfaffianField 5 j).injective
  have he := RingHom.congr_fun (coefficientAwayMap_polynomial j)
    ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))
  change (projAwayEquivPoly PfaffianField 5 j)
    (coefficientAwayMap j ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))) =
      MvPolynomial.map genericToPfaffian ((projAwayEquivPoly GenericField 5 j)
        ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))) at he
  simpa only [AlgEquiv.apply_symm_apply, MvPolynomial.map_X] using he

/-- The concrete product-chart polynomial coordinates agree with the
coefficient-field projective coordinates under the ambient isomorphism. -/
theorem productChartPolynomialEquiv_pullback (j : Fin 6)
    (p : MvPolynomial (Fin 5) PfaffianField) :
    (ambientP5LIsoProj.inv.appLE (projectiveProductCover.open_ j)
      (projOpen PfaffianField 5 j) (inverse_preimage_chart j).symm.le).hom
      (productChartPolynomialEquiv j p) =
      projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly PfaffianField 5 j).symm p) := by
  have he :
      (ambientP5LIsoProj.inv.appLE (projectiveProductCover.open_ j)
        (projOpen PfaffianField 5 j) (inverse_preimage_chart j).symm.le).hom.comp
          (productChartPolynomialEquiv j).toRingHom =
      (projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one).toRingHom.comp
          (projAwayEquivPoly PfaffianField 5 j).symm.toRingHom :=
    MvPolynomial.ringHom_ext (inverse_polynomial_C j) (inverse_polynomial_X j)
  exact RingHom.congr_fun he p

private theorem homogeneousSection_isUnit {A σ : Type} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (f : A) (z : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f))
    (x : Proj 𝒜) (hx : x ∈ Proj.basicOpen 𝒜 f) :
    IsUnit ((Proj 𝒜).presheaf.germ (Proj.basicOpen 𝒜 f) x hx
      ((Proj.awayToSection 𝒜 f).hom (HomogeneousLocalization.mk z))) ↔
      (z.num : A) ∉ x.asHomogeneousIdeal := by
  have he := congrArg (fun ψ ↦ ψ.hom (HomogeneousLocalization.mk z))
    (ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 f x hx)
  change (Proj 𝒜).presheaf.germ (Proj.basicOpen 𝒜 f) x hx
      ((Proj.awayToSection 𝒜 f).hom (HomogeneousLocalization.mk z)) =
    (Proj.stalkIso' 𝒜 x).toCommRingCatIso.inv.hom
      (HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hx)
        (HomogeneousLocalization.mk z)) at he
  rw [he]
  change IsUnit ((Proj.stalkIso' 𝒜 x).symm
    (HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hx)
      (HomogeneousLocalization.mk z))) ↔ _
  erw [MulEquiv.isUnit_map (f := (Proj.stalkIso' 𝒜 x).symm),
    ← HomogeneousLocalization.isUnit_iff_isUnit_val,
    HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

private theorem homogeneousSection_basicOpen {A σ : Type} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (f : A) (z : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f)) :
    (Proj 𝒜).basicOpen ((Proj.awayToSection 𝒜 f).hom (HomogeneousLocalization.mk z)) =
      Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 (z.num : A) := by
  ext x
  by_cases hx : x ∈ Proj.basicOpen 𝒜 f
  · erw [Scheme.mem_basicOpen _ _ x hx, homogeneousSection_isUnit]
    exact (and_iff_right hx).symm
  · exact iff_of_false
      (fun h ↦ hx ((Proj 𝒜).basicOpen_le _ h)) (fun h ↦ hx h.1)

private theorem fieldChartPolynomial_basicOpen (j : Fin 6)
    {F : MvPolynomial (Fin 6) PfaffianField} {d : ℕ} (hF : F.IsHomogeneous d) :
    (ProjSpace PfaffianField 5).basicOpen
      (projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly PfaffianField 5 j).symm
          (dehomogPoly PfaffianField 5 j F))) =
      projOpen PfaffianField 5 j ⊓ fieldMonicBasicOpen F := by
  have hF' : F ∈ ProjGrad PfaffianField 5 (d • 1) := by
    change F.IsHomogeneous (d • 1)
    simpa only [smul_eq_mul, mul_one] using hF
  have he : (projAwayEquivPoly PfaffianField 5 j).symm
      (dehomogPoly PfaffianField 5 j F) =
      ProjSecAway.mk (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) d F hF' := by
    apply (projAwayEquivPoly PfaffianField 5 j).injective
    rw [AlgEquiv.apply_symm_apply, projAwayEquivPoly_mk]
  rw [he]
  exact homogeneousSection_basicOpen (ProjGrad PfaffianField 5) (MvPolynomial.X j)
    ⟨d • 1, ⟨F, hF'⟩,
      ⟨MvPolynomial.X j ^ d, SetLike.pow_mem_graded d (mem_ProjGrad_X PfaffianField 5 j)⟩,
      ⟨d, rfl⟩⟩

private theorem inverse_preimage_chartBasicOpen (j : Fin 6)
    {F : MvPolynomial (Fin 6) PfaffianField} {d : ℕ} (hF : F.IsHomogeneous d) :
    ambientP5LIsoProj.inv ⁻¹ᵁ productChartBasicOpen j F =
      projOpen PfaffianField 5 j ⊓ fieldMonicBasicOpen F := by
  have he := congrArg (fun a : Γ(ProjSpace PfaffianField 5, projOpen PfaffianField 5 j) ↦
      (ProjSpace PfaffianField 5).basicOpen a)
    (productChartPolynomialEquiv_pullback j (dehomogPoly PfaffianField 5 j F))
  erw [Scheme.basicOpen_appLE, fieldChartPolynomial_basicOpen j hF] at he
  have hle := ambientP5LIsoProj.inv.preimage_mono (productChartBasicOpen_le j F)
  rw [inverse_preimage_chart] at hle
  exact (inf_eq_right.mpr hle).symm.trans he

/-- The existing normalized-chart monic open is the exact transported
homogeneous distinguished open. -/
theorem monicComplementOpen_eq_preimage (k : Fin 4) :
    monicComplementOpen k =
      ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen (originalMonicHomogPoly k) := by
  have hi : ambientP5LIsoProj.inv ⁻¹ᵁ monicComplementOpen k =
      fieldMonicBasicOpen (originalMonicHomogPoly k) := by
    change ambientP5LIsoProj.inv ⁻¹ᵁ
      (⨆ j : Fin 6, productChartBasicOpen j (originalMonicHomogPoly k)) = _
    rw [Scheme.Hom.preimage_iSup]
    simp_rw [inverse_preimage_chartBasicOpen _ (originalMonicHomogPoly_isHomogeneous k)]
    rw [← iSup_inf_eq]
    have hcov : (⨆ j : Fin 6, projOpen PfaffianField 5 j) = ⊤ :=
      (projStdCover PfaffianField 5).covers
    rw [hcov, top_inf_eq]
  have he := congrArg (fun U ↦ ambientP5LIsoProj.hom ⁻¹ᵁ U) hi
  simpa only [← Scheme.Hom.comp_preimage, Iso.hom_inv_id,
    Scheme.Hom.id_preimage] using he

/-- Each of the four actual monic complement opens is affine. -/
theorem monicComplementOpen_isAffine (k : Fin 4) :
    IsAffineOpen (monicComplementOpen k) := by
  rw [monicComplementOpen_eq_preimage]
  exact (fieldMonicBasicOpen_isAffine (QcrGysinBTMonicCover.fiberMonicDegree_pos k)
    (originalMonicHomogPoly_isHomogeneous k)).preimage ambientP5LIsoProj.hom

/-- The exact four monic opens, without the twenty-four-chart refinement. -/
def monicComplementFourCover : FinAffineCover monicComplementUnion.toScheme :=
  FinAffineCover.ofOpensFamily monicComplementOpen
    (fun k ↦ le_iSup monicComplementOpen k)
    monicComplementOpen_isAffine rfl

theorem monicComplementFourCover_card : monicComplementFourCover.m = 4 := rfl

/-- Forgetting the common-zero-locus support is bijective in degree twelve. -/
theorem forgetSupport_monicComplement_bijective :
    Function.Bijective (H_dR_support_to_H_dR
      (j := monicComplementUnion.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12) :=
  forgetSupport_bijective_of_fourCover monicComplementUnion monicComplementFourCover
    (by decide)

/-- The supported and ambient groups with their actual generic-field scalars. -/
def forgetSupport_monicComplementEquiv :
    H_dR_support (j := monicComplementUnion.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12 ≃ₗ[GenericField]
      H_dR sAmbientP5L hAmbientP5L 12 :=
  LinearEquiv.ofBijective _ forgetSupport_monicComplement_bijective

end QcrGysinBTGlobalBridgeSeal

end

end
