import Proposal.QcrGysinClass
import Proposal.QcrHypersurfaceFinal
import Proposal.QcrCartierNonexact
import HodgeComputer.Constructions.CechDeRham.ResidueTraceBinding

/-!
# QcrGysinBinding

Consolidated module combining: `QcrGysinBinding`, `QcrGysinBindingFinal`.
-/

set_option autoImplicit false

section

/-!
# Pfaffian trace classes, direct curve-trace descent, and supported extraction

The affine comparison identifies the concrete closed trace forms with their classes on
`Spec PfaffianField` and kills exact two-forms. Trace compatibility, an invariant top trace,
and a character frame give a nonzero supported character eigenvector via the verified
Künneth extraction theorem.

The direct curve-trace construction uses the alternating two-open total complex. Its
boundary calculation separates the vertical Čech boundary from the horizontal differential;
the latter vanishes in affine de Rham cohomology by rational-function residue exactness.
Horizontal coordinate derivations commute with Laurent coefficients, and vertical derivatives
have zero residue. This constructs the unconditional direct curve trace. Four-forms vanish
on every affine curve open, so the actual Griffiths cocycles give total de Rham classes.

No reverse edge map to coherent cohomology is used. The global codimension-three Gysin
residue map and its comparison with Künneth pushforward remain to be constructed.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveSmooth QcrTraceFormInstance QcrCartierNonexact
open QcrGysinClass hiding sX hX iX
open QcrTraceForm
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrGriffithsBridge
open QcrHypersurfaceBridge (sX hX sXOpen jXOpen jXOpen_comp_sX hXOpen H_X_Rep H_X_Action_comp_sX
  projH4Chi H4XChi projH4Chi_idempotent projH4Chi_supported mem_H4XChi_iff)

namespace QcrGysinBinding

/-- Global sections of the coefficient spectrum, with its actual generic-field algebra. -/
def coefficientSectionsEquiv : Sec sP ⊤ ≃ₐ[GenericField] PfaffianField :=
  secEquivOfAffineChart (K := GenericField) (A := PfaffianField) sP (𝟙 P)
    (Category.id_comp sP) ⊤ (by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩)

/-- Affine de Rham comparison on the coefficient spectrum. -/
def embedPClass :
    (deRhamComplex GenericField PfaffianField).H 2 ≃ₗ[GenericField] H_dR sP hP 2 :=
  (QcrHypersurfaceResidue.deRhamComplexEquiv coefficientSectionsEquiv.symm 2).trans
    (QcrHypersurfaceResidue.H_dR_of_isAffine sP hP 2)

/-- Every relative two-form on the Pfaffian field is closed. -/
theorem pfaffianTwoForm_closed (ω : deRhamModule GenericField PfaffianField 2) :
    deRhamDiff GenericField PfaffianField 2 ω = 0 :=
  LinearMap.congr_fun
    (deRhamDiff_eq_zero_of_finrank GenericField PfaffianField 2
      (by rw [pfaffianKaehler_finrank])) ω

/-- The quotient map from two-forms to their de Rham classes. -/
def pfaffianTwoFormClass : deRhamModule GenericField PfaffianField 2 →ₗ[GenericField]
    (deRhamComplex GenericField PfaffianField).H 2 :=
  ((deRhamComplex GenericField PfaffianField).boundariesInCycles 2).mkQ.comp
    ((LinearMap.id : deRhamModule GenericField PfaffianField 2 →ₗ[GenericField]
      deRhamModule GenericField PfaffianField 2).codRestrict
      ((deRhamComplex GenericField PfaffianField).cycles 2) pfaffianTwoForm_closed)

/-- The affine cohomology class of a relative two-form. -/
def embedP : deRhamModule GenericField PfaffianField 2 →ₗ[GenericField] H_dR sP hP 2 :=
  embedPClass.toLinearMap.comp pfaffianTwoFormClass

/-- The affine embedding uses the same closed-form class as the Cartier obstruction. -/
theorem embedP_concreteTraceForm (a : Fin 33) :
    embedP (concreteTraceForm a) = embedPClass (concreteTraceFormClass a) := rfl

/-- Affine comparison preserves precisely the nonvanishing needed for trace extraction. -/
theorem embedP_concreteTraceForm_ne_zero_iff (a : Fin 33) :
    embedP (concreteTraceForm a) ≠ 0 ↔ concreteTraceFormClass a ≠ 0 := by
  rw [embedP_concreteTraceForm, ne_eq, embedPClass.map_eq_zero_iff]

/-- A two-open lift of each actual pulled-back Griffiths cocycle. -/
def pullbackGammaTwoOpenLift (a : Fin 33) :
    TwoOpenLift curveToK curveOpen0 curveOpen1 curveJacobianCover.open_ 3
      (pullbackGamma a) :=
  Classical.choice (exists_twoOpen_overlap_form curveToK
    curveOpen0_isAffine curveOpen1_isAffine curveJacobianCover.open_
    curveJacobianCover.isAffine curveJacobianCover.covers 3
    (pullbackGamma a) (pullbackGamma_closed a))

/-- The concrete residue evaluates any chosen lift to the concrete trace form. -/
theorem pullbackGammaTwoOpenLift_residue (a : Fin 33) :
    concreteCurveResidue.residue (pullbackGammaTwoOpenLift a).θ₀inf =
      concreteTraceForm a :=
  (concreteCurveResidue.mapH_mkH curveOpen0_isAffine curveOpen1_isAffine
    curveJacobianCover (pullbackGamma a) (pullbackGamma_closed a)
    (pullbackGammaTwoOpenLift a)).symm

/-- The evaluation input to the two-open binding constructor is unconditional. -/
theorem embedP_pullbackGammaTwoOpenLift_residue (a : Fin 33) :
    embedP (concreteCurveResidue.residue (pullbackGammaTwoOpenLift a).θ₀inf) =
      embedP (concreteTraceForm a) :=
  congrArg embedP (pullbackGammaTwoOpenLift_residue a)

/-- Three-form cochains are horizontally closed on the verified smooth curve cover. -/
theorem curveThreeCochain_closed {q : ℕ}
    (c : cechObj curveToK genericCurveSmoothCover.open_ 3 q) :
    cechDeRhamDH curveToK genericCurveSmoothCover 3 q c = 0 :=
  funext fun α ↦ genericCurveSmoothCover_inter_deRham_four_eq_zero α _

/-- The actual cochain identity that a projection to `H¹(Ω³)` would have to descend.
Vanishing of four-forms does not eliminate the first summand on the right. -/
theorem totalBoundary_topComponent
    (x : (cechDeRhamBicomplex curveToK genericCurveSmoothCover).totObj 3) :
    (cechDeRhamBicomplex curveToK genericCurveSmoothCover).totD 3 x 3 1 ⟨rfl⟩ =
      cechDeRhamDH curveToK genericCurveSmoothCover 2 1 (x 2 1 ⟨rfl⟩) +
        (-1 : ℤ) ^ 3 •
          cechDiff curveToK genericCurveSmoothCover.open_ 3 0 (x 3 0 ⟨rfl⟩) := rfl

/-- The product over the actual support-divisor complement. -/
def ambientOpenProductData :
    KProdData sP sXOpen (ambientDivisorComplement.ι ≫ sAmbientXL) :=
  ambientProductData.restrictRight U_G

/-- The open product inclusion used by supported Künneth extraction. -/
def ambientOpenProductHom : KProdHom ambientOpenProductData ambientProductData where
  fX := 𝟙 P
  fY := jXOpen
  fP := ambientDivisorComplement.ι
  hX := Category.id_comp sP
  hY := rfl
  hP := rfl
  h₁ := (Category.comp_id _).symm
  h₂ := (ambientProductData.restrictRight_π₂_ι U_G).symm

/-- The product complement factors through the complement of the curve image. -/
theorem ambientOpenProductHom_factors :
    ambientXL.homOfLE ambientDivisorComplement_le_UC ≫ U_C.ι = ambientOpenProductHom.fP :=
  ambientXL.homOfLE_ι ambientDivisorComplement_le_UC

/-- Pairing against a fixed fourth de Rham class, followed by the top trace. -/
def tracePairing (tauX : H_dR sX hX 8 →ₗ[GenericField] GenericField)
    (alpha : H_dR sX hX 4) : H_dR sX hX 4 →ₗ[GenericField] GenericField :=
  tauX.comp ((H_dR_cup sX hX 4 4).flip alpha)

/-- Cup naturality for a representation induced by scheme automorphisms. -/
theorem cohomologyRepresentation_cup {Z : Scheme.{0}} [Z.IsSeparated]
    (sZ : Z ⟶ Spec (CommRingCat.of GenericField)) (hZ : Nonempty (FinAffineCover Z))
    (act : Symmetry.H → (Z ⟶ Z)) (hOne : act 1 = 𝟙 Z)
    (hMul : ∀ g h, act (g * h) = act g ≫ act h) (hs : ∀ g, act g ≫ sZ = sZ)
    (g : Symmetry.H) (beta alpha : H_dR sZ hZ 4) :
    QcrHypersurfaceBridge.cohomologyRepresentation sZ hZ act hOne hMul hs 8 g
        (H_dR_cup sZ hZ 4 4 beta alpha) =
      H_dR_cup sZ hZ 4 4
        (QcrHypersurfaceBridge.cohomologyRepresentation sZ hZ act hOne hMul hs 4 g beta)
        (QcrHypersurfaceBridge.cohomologyRepresentation sZ hZ act hOne hMul hs 4 g alpha) :=
  H_dR_pullback_cup sZ (hs g) hZ hZ 4 4 beta alpha

/-- The actual hypersurface representation preserves the cup product. -/
theorem H_X_Rep_cup (g : Symmetry.H) (beta alpha : H_dR sX hX 4) :
    H_X_Rep 8 g (H_dR_cup sX hX 4 4 beta alpha) =
      H_dR_cup sX hX 4 4 (H_X_Rep 4 g beta) (H_X_Rep 4 g alpha) :=
  cohomologyRepresentation_cup sX hX QcrHypersurfaceBridge.H_X_Action
    QcrHypersurfaceBridge.H_X_Action_one QcrHypersurfaceBridge.H_X_Action_mul
    H_X_Action_comp_sX g beta alpha

/-- A functional invariant under the twisted representation is preserved by averaging. -/
theorem characterAverage_invariant_functional
    {V : Type} [AddCommGroup V] [Module GenericField V]
    (rho : Symmetry.H →* Module.End GenericField V) (ell : V →ₗ[GenericField] GenericField)
    (hinv : ∀ (g : Symmetry.H) (x : V), ell (Symmetry.twistedRepresentation rho g x) = ell x)
    (x : V) : ell (Symmetry.characterAverage rho x) = ell x := by
  norm_num [Symmetry.characterAverage, LinearMap.sum_apply, hinv, Symmetry.card_H]
  field_simp

/-- Trace invariance and the character of `alpha` make its pairing twist-invariant. -/
theorem tracePairing_twisted
    (tauX : H_dR sX hX 8 →ₗ[GenericField] GenericField)
    (htau : ∀ (g : Symmetry.H) (x : H_dR sX hX 8), tauX (H_X_Rep 8 g x) = tauX x)
    (alpha : H_dR sX hX 4)
    (halpha : ∀ g : Symmetry.H, H_X_Rep 4 g alpha = (Symmetry.chi g : GenericField) • alpha)
    (g : Symmetry.H) (beta : H_dR sX hX 4) :
    tracePairing tauX alpha (Symmetry.twistedRepresentation (H_X_Rep 4) g beta) =
      tracePairing tauX alpha beta := by
  calc
    _ = tauX (H_dR_cup sX hX 4 4 (H_X_Rep 4 g beta)
        ((Symmetry.chi g : GenericField) • alpha)) := by
      simp [tracePairing, Symmetry.twistedRepresentation]
    _ = tauX (H_dR_cup sX hX 4 4 (H_X_Rep 4 g beta) (H_X_Rep 4 g alpha)) :=
      congrArg (fun x ↦ tauX (H_dR_cup sX hX 4 4 (H_X_Rep 4 g beta) x)) (halpha g).symm
    _ = tauX (H_X_Rep 8 g (H_dR_cup sX hX 4 4 beta alpha)) :=
      congrArg tauX (H_X_Rep_cup g beta alpha).symm
    _ = _ := htau g (H_dR_cup sX hX 4 4 beta alpha)

/-- The character projector preserves pairing with a character eigenclass. -/
theorem tracePairing_projH4Chi
    (tauX : H_dR sX hX 8 →ₗ[GenericField] GenericField)
    (htau : ∀ (g : Symmetry.H) (x : H_dR sX hX 8), tauX (H_X_Rep 8 g x) = tauX x)
    (alpha : H_dR sX hX 4) (halpha : alpha ∈ H4XChi) (beta : H_dR sX hX 4) :
    tracePairing tauX alpha (projH4Chi beta) = tracePairing tauX alpha beta :=
  characterAverage_invariant_functional (H_X_Rep 4) (tracePairing tauX alpha)
    (tracePairing_twisted tauX htau alpha ((mem_H4XChi_iff alpha).mp halpha)) beta

section SupportedExtraction

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_cup

/-- A nonzero concrete trace class and verified trace compatibility produce a nonzero
supported character eigenvector. The adjoint identity follows from trace invariance. -/
theorem exists_nonzero_supported_chi_eigenvector_of_traceCompat
    (tauX : H_dR sX hX 8 →ₗ[GenericField] GenericField)
    (htau : ∀ (g : Symmetry.H) (x : H_dR sX hX 8), tauX (H_X_Rep 8 g x) = tauX x)
    (alphaFrame : Fin 33 → H_dR sX hX 4)
    (halpha : ∀ a : Fin 33, alphaFrame a ∈ H4XChi)
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (compat : ∀ a : Fin 33,
      TraceResidueCompatibility ambientProductData hP hX hAmbient hUC (j := U_C.ι) rfl
        3 2 4 8 (by decide) tauX gammaSupp (alphaFrame a) (embedP (concreteTraceForm a)))
    (hnonzero : ∃ a : Fin 33, concreteTraceFormClass a ≠ 0) :
    ∃ beta : H_dR sX hX 4, beta ≠ 0 ∧ beta ∈ H4XChi ∧
      H_dR_pullback jXOpen_comp_sX hXOpen hX 4 beta = 0 := by
  obtain ⟨a, ha⟩ := hnonzero
  obtain ⟨beta, hbeta, hproj, hvan, _⟩ :=
    exists_nonzero_supported_eigenvector_of_traceResidueCompatibility
      (K := GenericField) (j := U_C.ι) (sW := U_C.ι ≫ sAmbientXL)
      (sP := sP) (sX := sX) (sM := sAmbientXL) (sU := sXOpen)
      (sMU := ambientDivisorComplement.ι ≫ sAmbientXL)
      (g := ambientXL.homOfLE ambientDivisorComplement_le_UC)
      ambientProductData ambientOpenProductData ambientOpenProductHom rfl
      hP hX hAmbient hXOpen hAmbientDivisorComplement hUC rfl
      ambientOpenProductHom_factors 3 2 4 4 8 rfl rfl
      tauX gammaSupp (alphaFrame a) (embedP (concreteTraceForm a)) (compat a)
      ((embedP_concreteTraceForm_ne_zero_iff a).mpr ha)
      projH4Chi projH4Chi_idempotent projH4Chi_supported
      (fun beta ↦ (tracePairing_projH4Chi tauX htau (alphaFrame a) (halpha a) beta).symm)
  exact ⟨beta, hbeta, ⟨beta, hproj⟩, hvan⟩

/-- The concrete degree specialization of the fundamental-class trace binding `(BT)`. -/
theorem kunnethPushforward_gamma_cup_pullback_of_traceCompat
    (tauX : H_dR sX hX 8 →ₗ[GenericField] GenericField)
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (alpha : H_dR sX hX 4) (a : Fin 33)
    (compat : TraceResidueCompatibility ambientProductData hP hX hAmbient hUC
      (j := U_C.ι) rfl 3 2 4 8 (by decide) tauX gammaSupp alpha
        (embedP (concreteTraceForm a))) :
    kunnethPushforward ambientProductData hP hX hAmbient 2 8 tauX
      (H_dR_cup sAmbientXL hAmbient 6 4
        (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 gammaSupp)
        (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)) =
      embedP (concreteTraceForm a) :=
  kunnethPushforward_fundamentalClass_cup_pullback ambientProductData hP hX hAmbient hUC
    (j := U_C.ι) rfl 3 2 4 8 (by decide) tauX gammaSupp alpha
    (embedP (concreteTraceForm a)) compat

/-- Supported character extraction specialized to the exported hypersurface trace.
The invariant-trace, frame, supported-class, and compatibility inputs are explicit. -/
theorem exists_nonzero_supported_chi_eigenvector
    (htau : ∀ (g : Symmetry.H) (x : H_dR sX hX 8),
      QcrHypersurfaceBridge.traceX (H_X_Rep 8 g x) = QcrHypersurfaceBridge.traceX x)
    (alphaFrame : Fin 33 → H_dR sX hX 4)
    (halpha : ∀ a : Fin 33, alphaFrame a ∈ H4XChi)
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (compat : ∀ a : Fin 33,
      TraceResidueCompatibility ambientProductData hP hX hAmbient hUC (j := U_C.ι) rfl
        3 2 4 8 (by decide) QcrHypersurfaceBridge.traceX gammaSupp (alphaFrame a)
          (embedP (concreteTraceForm a)))
    (hnonzero : ∃ a : Fin 33, concreteTraceFormClass a ≠ 0) :
    ∃ beta : H_dR sX hX 4, beta ≠ 0 ∧ beta ∈ H4XChi ∧
      H_dR_pullback jXOpen_comp_sX hXOpen hX 4 beta = 0 :=
  exists_nonzero_supported_chi_eigenvector_of_traceCompat QcrHypersurfaceBridge.traceX
    htau alphaFrame halpha gammaSupp compat hnonzero

end SupportedExtraction

/-- Exact two-forms vanish under the affine de Rham comparison. -/
theorem embedP_exact (eta : deRhamModule GenericField PfaffianField 1) :
    embedP (deRhamDiff GenericField PfaffianField 1 eta) = 0 := by
  change embedPClass ((deRhamComplex GenericField PfaffianField).mkH 2
    (deRhamDiff GenericField PfaffianField 1 eta) _) = 0
  apply embedPClass.map_eq_zero_iff.mpr
  exact ((deRhamComplex GenericField PfaffianField).mkH_eq_zero_iff 2 _ _).mpr
    (((deRhamComplex GenericField PfaffianField).mem_boundaries_succ_iff 1 _).mpr
      ⟨eta, rfl⟩)

/-- The two-open affine cover supplies the curve's finite-cover witness. -/
theorem hCurve : Nonempty (FinAffineCover genericCurveScheme) := ⟨genericCurveAffineCover⟩

/-- On two opens, every alternating one-cochain is a Čech cocycle. -/
theorem twoOpenAltOne_closed (p : ℕ)
    (c : cechAltSubmodule curveToK genericCurveAffineCover.open_ p 1) :
    cechDiff curveToK genericCurveAffineCover.open_ p 1 c.val = 0 := by
  have hsub : Subsingleton ((cechAltBicomplex curveToK genericCurveAffineCover).obj p 2) :=
    cechAltSubmodule_subsingleton_of_ge curveToK genericCurveAffineCover.open_ p 2 (by decide)
  exact congrArg Subtype.val
    (hsub.elim ((cechAltBicomplex curveToK genericCurveAffineCover).dV p 1 c) 0)

/-- The coherent class of an alternating one-cochain on the two-open curve cover. -/
def twoOpenAltOneClass (p : ℕ) :
    cechAltSubmodule curveToK genericCurveAffineCover.open_ p 1 →ₗ[GenericField]
      H_cech curveToK genericCurveAffineCover p 1 :=
  ((cechFormComplex curveToK genericCurveAffineCover p).boundariesInCycles 1).mkQ.comp
    ((cechAltSubmodule curveToK genericCurveAffineCover.open_ p 1).subtype.codRestrict
      ((cechFormComplex curveToK genericCurveAffineCover p).cycles 1)
      (twoOpenAltOne_closed p))

/-- The `(3,1)` slot in the alternating two-open total complex. -/
def curveAltTopSlot :
    (cechAltComplex curveToK genericCurveAffineCover).obj 4 →ₗ[GenericField]
      cechAltSubmodule curveToK genericCurveAffineCover.open_ 3 1 where
  toFun z := z 3 1 ⟨rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Trace of a coherent three-form class, already valued in affine de Rham cohomology. -/
def curveTraceClass (V : FinAffineCover genericCurveScheme) :
    H_cech curveToK V 3 1 →ₗ[GenericField] H_dR sP hP 2 :=
  embedP.comp (concreteCurveResidue.mapH curveOpen0_isAffine curveOpen1_isAffine V)

/-- The trace functional on normalized total four-cochains.
Descent to cohomology additionally requires annihilation of overlap differentials. -/
def curveAltTraceFour : (cechAltComplex curveToK genericCurveAffineCover).obj 4
    →ₗ[GenericField] H_dR sP hP 2 :=
  (curveTraceClass genericCurveAffineCover).comp
    ((twoOpenAltOneClass 3).comp curveAltTopSlot)

/-- The coherent trace class can be evaluated using any two-open lift. -/
theorem curveTraceClass_mkH (V : FinAffineCover genericCurveScheme)
    (c : cechObj curveToK V.open_ 3 1) (hc : cechDiff curveToK V.open_ 3 1 c = 0)
    (lift : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) :
    curveTraceClass V ((cechFormComplex curveToK V 3).mkH 1 c hc) =
      embedP (concreteCurveResidue.residue lift.θ₀inf) :=
  congrArg embedP (concreteCurveResidue.mapH_mkH
    curveOpen0_isAffine curveOpen1_isAffine V c hc lift)

/-- The concrete pulled-back frame has the prescribed trace class. -/
theorem curveTraceClass_pullbackGamma (a : Fin 33) :
    curveTraceClass curveJacobianCover (pullbackGammaClass a) =
      embedP (concreteTraceForm a) := rfl

/-- Vertical boundaries vanish already in coherent cohomology. -/
theorem twoOpenAltOneClass_dV (p : ℕ)
    (c : cechAltSubmodule curveToK genericCurveAffineCover.open_ p 0) :
    twoOpenAltOneClass p ((cechAltBicomplex curveToK genericCurveAffineCover).dV p 0 c) =
      0 := by
  change (cechFormComplex curveToK genericCurveAffineCover p).mkH 1
    (cechDiff curveToK genericCurveAffineCover.open_ p 0 c.val) _ = 0
  exact ((cechFormComplex curveToK genericCurveAffineCover p).mkH_eq_zero_iff 1 _ _).mpr
    (((cechFormComplex curveToK genericCurveAffineCover p).mem_boundaries_succ_iff 0 _).mpr
      ⟨c.val, rfl⟩)

/-- Exactness of the overlap residue kills the horizontal part of a total boundary. -/
theorem curveTraceClass_dH_eq_zero
    (hdiff : ∀ theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 2,
      embedP (concreteCurveResidue.residue
        (deRhamDiff GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 2 theta)) = 0)
    (c : cechAltSubmodule curveToK genericCurveAffineCover.open_ 2 1) :
    curveTraceClass genericCurveAffineCover
      (twoOpenAltOneClass 3 ((cechAltBicomplex curveToK genericCurveAffineCover).dH 2 1 c)) =
        0 := by
  let lift := Classical.choice (exists_twoOpen_overlap_form curveToK
    curveOpen0_isAffine curveOpen1_isAffine genericCurveAffineCover.open_
    genericCurveAffineCover.isAffine genericCurveAffineCover.covers 2 c.val
    (twoOpenAltOne_closed 2 c))
  exact (curveTraceClass_mkH genericCurveAffineCover _
    (twoOpenAltOne_closed 3 ((cechAltBicomplex curveToK genericCurveAffineCover).dH 2 1 c))
    lift.diff).trans (hdiff lift.θ₀inf)

/-- Both summands of a normalized total boundary have zero trace in `H²_dR(P)`. -/
theorem curveAltTraceFour_boundary
    (hdiff : ∀ theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 2,
      embedP (concreteCurveResidue.residue
        (deRhamDiff GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 2 theta)) = 0)
    (x : (cechAltComplex curveToK genericCurveAffineCover).obj 3) :
    curveAltTraceFour ((cechAltComplex curveToK genericCurveAffineCover).d 3 x) = 0 := by
  have htop :
      curveAltTopSlot ((cechAltComplex curveToK genericCurveAffineCover).d 3 x) =
        (cechAltBicomplex curveToK genericCurveAffineCover).dH 2 1 (x 2 1 ⟨rfl⟩) +
          (-1 : ℤ) ^ 3 •
            (cechAltBicomplex curveToK genericCurveAffineCover).dV 3 0 (x 3 0 ⟨rfl⟩) := rfl
  change curveTraceClass genericCurveAffineCover (twoOpenAltOneClass 3
    (curveAltTopSlot ((cechAltComplex curveToK genericCurveAffineCover).d 3 x))) = 0
  rw [htop]
  erw [map_add, map_zsmul, twoOpenAltOneClass_dV, smul_zero, add_zero]
  exact curveTraceClass_dH_eq_zero hdiff (x 2 1 ⟨rfl⟩)

/-- Descent of the normalized trace through all total boundaries, assuming the local
residue sends overlap differentials to exact forms. -/
def curveAltTraceH
    (hdiff : ∀ theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 2,
      embedP (concreteCurveResidue.residue
        (deRhamDiff GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 2 theta)) = 0) :
    (cechAltComplex curveToK genericCurveAffineCover).H 4 →ₗ[GenericField] H_dR sP hP 2 :=
  ((cechAltComplex curveToK genericCurveAffineCover).boundariesInCycles 4).liftQ
    (curveAltTraceFour.comp ((cechAltComplex curveToK genericCurveAffineCover).cycles 4).subtype)
    (by
      intro z hz
      obtain ⟨x, hx⟩ :=
        ((cechAltComplex curveToK genericCurveAffineCover).mem_boundaries_succ_iff 3 z.val).mp hz
      exact (congrArg curveAltTraceFour hx).symm.trans (curveAltTraceFour_boundary hdiff x))

/-- Evaluation of the descended trace on a normalized cocycle. -/
theorem curveAltTraceH_mkH
    (hdiff : ∀ theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 2,
      embedP (concreteCurveResidue.residue
        (deRhamDiff GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 2 theta)) = 0)
    (z : (cechAltComplex curveToK genericCurveAffineCover).obj 4)
    (hz : (cechAltComplex curveToK genericCurveAffineCover).d 4 z = 0) :
    curveAltTraceH hdiff ((cechAltComplex curveToK genericCurveAffineCover).mkH 4 z hz) =
      curveAltTraceFour z := rfl

/-- Direct de Rham curve trace from a verified overlap exactness identity.
This map uses alternating two-open cochains and descends through total boundaries. -/
def curveTrace_dR_of_overlap_exact
    (hdiff : ∀ theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 2,
      embedP (concreteCurveResidue.residue
        (deRhamDiff GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 2 theta)) = 0) :
    H_dR curveToK hCurve 4 →ₗ[GenericField] H_dR sP hP 2 :=
  (curveAltTraceH hdiff).comp
    (((cechAltRetract curveToK genericCurveAffineCover).mapH 4).comp
      (H_dR_equiv curveToK hCurve genericCurveAffineCover 4).symm.toLinearMap)

/-- Evaluation on normalized cocycles is unchanged by inclusion into total cohomology. -/
theorem curveTrace_dR_of_overlap_exact_mkH
    (hdiff : ∀ theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 2,
      embedP (concreteCurveResidue.residue
        (deRhamDiff GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 2 theta)) = 0)
    (z : (cechAltComplex curveToK genericCurveAffineCover).obj 4)
    (hz : (cechAltComplex curveToK genericCurveAffineCover).d 4 z = 0) :
    curveTrace_dR_of_overlap_exact hdiff
      (H_dR_equiv curveToK hCurve genericCurveAffineCover 4
        ((cechAltIncl curveToK genericCurveAffineCover).mapH 4
          ((cechAltComplex curveToK genericCurveAffineCover).mkH 4 z hz))) =
      curveAltTraceFour z := by
  simp only [curveTrace_dR_of_overlap_exact, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  have hcomp := KChainMap.mapH_comp
    (cechAltRetract curveToK genericCurveAffineCover)
    (cechAltIncl curveToK genericCurveAffineCover) 4
  rw [cechAltRetract_comp_incl, KChainMap.mapH_id] at hcomp
  rw [← LinearMap.comp_apply (f := (cechAltRetract curveToK genericCurveAffineCover).mapH 4),
    ← hcomp, LinearMap.id_apply]
  exact curveAltTraceH_mkH hdiff z hz

/-- Rational-function Laurent residue followed by affine de Rham comparison. -/
def ratFuncResidueClass :
    deRhamModule GenericField (RatFunc PfaffianField) 3 →ₗ[GenericField] H_dR sP hP 2 :=
  embedP.comp ((laurentResModule GenericField
    (deRhamModule GenericField PfaffianField 2)).comp ratFuncExpand)

/-- Finite differential trace reduces overlap exactness to rational-function exactness. -/
theorem curveTraceData_residue_diff (D : CurveTraceData)
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 2) :
    embedP (D.toResidue.residue
      (deRhamDiff GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 2 theta)) =
      ratFuncResidueClass
        (deRhamDiff GenericField (RatFunc PfaffianField) 2
          (finiteDiffTrace GenericField (RatFunc PfaffianField) D.E 2
            (deRhamMap D.generic 2 theta))) := by
  change ratFuncResidueClass
    (finiteDiffTrace GenericField (RatFunc PfaffianField) D.E 3
      (deRhamMap D.generic 3
        (deRhamDiff GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 2 theta))) = _
  rw [deRhamMap_diff, ← finiteDiffTrace_diff]

/-- The concrete sum of component residues inherits rational-function exactness. -/
theorem concreteCurveResidue_diff_of_ratFunc_exact
    (hrat : ∀ eta : deRhamModule GenericField (RatFunc PfaffianField) 2,
      ratFuncResidueClass (deRhamDiff GenericField (RatFunc PfaffianField) 2 eta) = 0)
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 2) :
    embedP (concreteCurveResidue.residue
      (deRhamDiff GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 2 theta)) = 0 := by
  simp only [concreteCurveResidue, twoOpenResidueSum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_eq_zero fun P _ ↦
    (curveTraceData_residue_diff
      (curveTraceDataOfPrime P.1 ((mem_curveMaximalIdeals P.1).mp P.2)) theta).trans (hrat _)

/-- Direct curve trace with its only remaining input expressed over `RatFunc PfaffianField`. -/
def curveTrace_dR_of_ratFunc_exact
    (hrat : ∀ eta : deRhamModule GenericField (RatFunc PfaffianField) 2,
      ratFuncResidueClass (deRhamDiff GenericField (RatFunc PfaffianField) 2 eta) = 0) :
    H_dR curveToK hCurve 4 →ₗ[GenericField] H_dR sP hP 2 :=
  curveTrace_dR_of_overlap_exact (concreteCurveResidue_diff_of_ratFunc_exact hrat)

/-- The Laurent-series boundary formula vanishes after passing to affine de Rham classes. -/
theorem embedP_laurent_totalDiff_eq_zero
    (a : LaurentSeries (deRhamModule GenericField PfaffianField 2))
    (b : LaurentSeries (deRhamModule GenericField PfaffianField 1)) (epsilon : GenericField) :
    embedP (laurentResModule GenericField (deRhamModule GenericField PfaffianField 2)
      (epsilon • LaurentSeries.derivative GenericField a +
        b.map (deRhamDiff GenericField PfaffianField 1))) = 0 := by
  rw [laurentResModule_totalDiff]
  exact embedP_exact _

/-- Rational residue exactness follows from the explicit two-part differential expansion. -/
theorem ratFuncResidueClass_diff_of_expansion
    (eta : deRhamModule GenericField (RatFunc PfaffianField) 2)
    (a : LaurentSeries (deRhamModule GenericField PfaffianField 2))
    (b : LaurentSeries (deRhamModule GenericField PfaffianField 1)) (epsilon : GenericField)
    (hexpand : ratFuncExpand (deRhamDiff GenericField (RatFunc PfaffianField) 2 eta) =
      epsilon • LaurentSeries.derivative GenericField a +
        b.map (deRhamDiff GenericField PfaffianField 1)) :
    ratFuncResidueClass (deRhamDiff GenericField (RatFunc PfaffianField) 2 eta) = 0 := by
  change embedP (laurentResModule GenericField (deRhamModule GenericField PfaffianField 2)
    (ratFuncExpand (deRhamDiff GenericField (RatFunc PfaffianField) 2 eta))) = 0
  rw [hexpand]
  exact embedP_laurent_totalDiff_eq_zero a b epsilon

/-- A Čech three-form cocycle on the smooth cover gives a pure total four-cocycle. -/
def curvePureThreeClass
    (c : cechObj curveToK genericCurveSmoothCover.open_ 3 1)
    (hc : cechDiff curveToK genericCurveSmoothCover.open_ 3 1 c = 0) :
    H_dR curveToK hCurve 4 :=
  H_dR_equiv curveToK hCurve genericCurveSmoothCover 4
    (cechDeRhamLiftClass curveToK genericCurveSmoothCover 3 c 0 hc
      ((curveThreeCochain_closed c).trans (map_zero _).symm) (map_zero _))

/-- The actual hypersurface trace is invariant under every geometric symmetry. -/
theorem traceX_H_invariant (g : Symmetry.H) (x : H_dR sX hX 8) :
    QcrHypersurfaceBridge.traceX (H_X_Rep 8 g x) = QcrHypersurfaceBridge.traceX x :=
  QcrHypersurfaceFinal.traceX_H_invariant g x

/-- Degree-two rational differential forms have the basis induced by polynomial coordinates. -/
def ratFuncTwoFormBasis :
    Module.Basis (Set.powersetCard (Fin 3) 2) (RatFunc PfaffianField)
      (deRhamModule GenericField (RatFunc PfaffianField) 2) := by
  have : Algebra.FormallyEtale (Polynomial PfaffianField) (RatFunc PfaffianField) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial PfaffianField))
  exact ((polyKaehlerBasis.exteriorPower 2).baseChange (RatFunc PfaffianField)).map
    (deRhamModuleBaseChange GenericField (Polynomial PfaffianField) (RatFunc PfaffianField) 2)

/-- Index of the two horizontal coordinate differentials. -/
def ratFuncTwoFormHorizontalIndex : Set.powersetCard (Fin 3) 2 :=
  ⟨{0, 1}, by change ({0, 1} : Finset (Fin 3)).card = 2; decide⟩

/-- Index of a horizontal coordinate differential followed by `dt`. -/
def ratFuncTwoFormVerticalIndex (j : Fin 2) : Set.powersetCard (Fin 3) 2 :=
  ⟨{Fin.castAdd 1 j, 2}, by
    change ({Fin.castAdd 1 j, 2} : Finset (Fin 3)).card = 2
    fin_cases j <;> decide⟩

/-- The rational Laurent embedding is linear over the generic field. -/
def ratFuncLaurentScalar :
    RatFunc PfaffianField →ₗ[GenericField] LaurentSeries PfaffianField where
  toFun := ratFuncToLaurent
  map_add' := map_add ratFuncToLaurent
  map_smul' k x := by
    ext n
    simp only [RingHom.id_apply, HahnSeries.coeff_smul]
    rw [Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply GenericField PfaffianField (RatFunc PfaffianField),
      ratFuncToLaurent_pfaffian, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
    rfl

/-- Multiplying each Laurent coefficient by a fixed horizontal form is generic-field linear. -/
def laurentWithForm {V : Type} [AddCommGroup V] [Module PfaffianField V]
    [Module GenericField V] [IsScalarTower GenericField PfaffianField V] (v : V) :
    LaurentSeries PfaffianField →ₗ[GenericField] LaurentSeries V where
  toFun f := f.map (LinearMap.toSpanSingleton PfaffianField V v).toAddMonoidHom
  map_add' f g := by
    ext n
    change (f.coeff n + g.coeff n) • v = f.coeff n • v + g.coeff n • v
    exact add_smul _ _ _
  map_smul' k f := by
    ext n
    change (k • f).coeff n • v = k • (f.coeff n • v)
    rw [HahnSeries.coeff_smul, smul_assoc]

/-- Laurent expansion of a rational scalar, with a fixed horizontal form as coefficient. -/
def ratFuncLaurentWithForm {V : Type} [AddCommGroup V] [Module PfaffianField V]
    [Module GenericField V] [IsScalarTower GenericField PfaffianField V] (v : V) :
    RatFunc PfaffianField →ₗ[GenericField] LaurentSeries V :=
  (laurentWithForm v).comp ratFuncLaurentScalar

/-- A rational two-form coordinate, with scalars restricted to the generic field. -/
def ratFuncTwoFormCoord (i : Set.powersetCard (Fin 3) 2) :
    deRhamModule GenericField (RatFunc PfaffianField) 2 →ₗ[GenericField]
      RatFunc PfaffianField where
  toFun := ratFuncTwoFormBasis.coord i
  map_add' := map_add _
  map_smul' k omega := by
    change ratFuncTwoFormBasis.coord i
      (algebraMap GenericField (RatFunc PfaffianField) k • omega) =
        k • ratFuncTwoFormBasis.coord i omega
    rw [map_smul, smul_eq_mul]
    exact (Algebra.smul_def k (ratFuncTwoFormBasis.coord i omega)).symm

/-- Laurent expansion of the horizontal two-form part of a rational two-form. -/
def ratFuncTwoFormHorizontal :
    deRhamModule GenericField (RatFunc PfaffianField) 2 →ₗ[GenericField]
      LaurentSeries (deRhamModule GenericField PfaffianField 2) :=
  (ratFuncLaurentWithForm pfaffianTopForm).comp
    (ratFuncTwoFormCoord ratFuncTwoFormHorizontalIndex)

/-- Laurent expansion of the one-form coefficient of the final `dt` in a rational two-form. -/
def ratFuncTwoFormVertical :
    deRhamModule GenericField (RatFunc PfaffianField) 2 →ₗ[GenericField]
      LaurentSeries (deRhamModule GenericField PfaffianField 1) :=
  ∑ j : Fin 2,
    (ratFuncLaurentWithForm
      (exteriorPower.ιMulti PfaffianField 1 (fun _ ↦ pfaffianKaehlerBasis j))).comp
      (ratFuncTwoFormCoord (ratFuncTwoFormVerticalIndex j))

/-- The horizontal Laurent coefficients are the `(du₄₀ ∧ du₄₁)` coordinates. -/
theorem ratFuncTwoFormHorizontal_coeff
    (eta : deRhamModule GenericField (RatFunc PfaffianField) 2) (n : ℤ) :
    (ratFuncTwoFormHorizontal eta).coeff n =
      (ratFuncToLaurent (ratFuncTwoFormCoord ratFuncTwoFormHorizontalIndex eta)).coeff n •
        pfaffianTopForm := rfl

/-- The vertical Laurent coefficients record the two horizontal differentials before `dt`. -/
theorem ratFuncTwoFormVertical_coeff
    (eta : deRhamModule GenericField (RatFunc PfaffianField) 2) (n : ℤ) :
    (ratFuncTwoFormVertical eta).coeff n = ∑ j : Fin 2,
      (ratFuncToLaurent (ratFuncTwoFormCoord (ratFuncTwoFormVerticalIndex j) eta)).coeff n •
        exteriorPower.ιMulti PfaffianField 1 (fun _ ↦ pfaffianKaehlerBasis j) := by
  simp only [ratFuncTwoFormVertical, LinearMap.sum_apply, HahnSeries.coeff_sum,
    LinearMap.comp_apply]
  rfl

/-- The exactness assertion already holds for two-forms defined over the polynomial chart. -/
theorem ratFuncResidueClass_diff_polynomial
    (eta : deRhamModule GenericField (Polynomial PfaffianField) 2) :
    ratFuncResidueClass (deRhamDiff GenericField (RatFunc PfaffianField) 2
      (deRhamMap (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField)
        (RatFunc PfaffianField)) 2 eta)) = 0 := by
  rw [← deRhamMap_diff]
  change embedP ((ratFuncExpand
    (deRhamMap (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField)
      (RatFunc PfaffianField)) 3
      (deRhamDiff GenericField (Polynomial PfaffianField) 2 eta))).coeff (-1)) = 0
  rw [ratFuncExpand_polynomial _ (-1) (by decide), map_zero]

section ConcreteExtraction

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_cup

/-- For the exported trace, symmetry invariance is proved and no longer an extraction input. -/
theorem exists_nonzero_supported_chi_eigenvector_of_compatible_frame
    (alphaFrame : Fin 33 → H_dR sX hX 4)
    (halpha : ∀ a : Fin 33, alphaFrame a ∈ H4XChi)
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (compat : ∀ a : Fin 33,
      TraceResidueCompatibility ambientProductData hP hX hAmbient hUC (j := U_C.ι) rfl
        3 2 4 8 (by decide) QcrHypersurfaceBridge.traceX gammaSupp (alphaFrame a)
          (embedP (concreteTraceForm a)))
    (hnonzero : ∃ a : Fin 33, concreteTraceFormClass a ≠ 0) :
    ∃ beta : H_dR sX hX 4, beta ≠ 0 ∧ beta ∈ H4XChi ∧
      H_dR_pullback jXOpen_comp_sX hXOpen hX 4 beta = 0 :=
  exists_nonzero_supported_chi_eigenvector traceX_H_invariant
    alphaFrame halpha gammaSupp compat hnonzero

end ConcreteExtraction

section LaurentDerivations

attribute [local instance 1100] HahnSeries.instAlgebra

/-- Applying a derivation to Laurent coefficients is again a derivation. -/
def laurentCoefficientDerivation {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
    (delta : Derivation K L L) : Derivation K (LaurentSeries L) (LaurentSeries L) where
  toFun f := f.map delta.toLinearMap.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add delta.toLinearMap.toAddMonoidHom
  map_smul' k f := by
    ext n
    change delta (k • f.coeff n) = k • delta (f.coeff n)
    exact delta.map_smul k (f.coeff n)
  map_one_eq_zero' := by
    ext n
    change delta ((1 : LaurentSeries L).coeff n) = 0
    simp only [HahnSeries.coeff_one]
    split_ifs <;> simp
  leibniz' f g := by
    ext n
    change delta ((f * g).coeff n) =
      (f * g.map delta.toLinearMap.toAddMonoidHom.toZeroHom +
        g * f.map delta.toLinearMap.toAddMonoidHom.toZeroHom).coeff n
    rw [HahnSeries.coeff_mul, map_sum, HahnSeries.coeff_add,
      mul_comm g (f.map delta.toLinearMap.toAddMonoidHom.toZeroHom),
      HahnSeries.coeff_mul_right' g.isPWO_support
        (g.support_map_subset delta.toLinearMap.toAddMonoidHom.toZeroHom),
      HahnSeries.coeff_mul_left' f.isPWO_support
        (f.support_map_subset delta.toLinearMap.toAddMonoidHom.toZeroHom),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij _
    simp only [HahnSeries.map_coeff, Derivation.leibniz, smul_eq_mul]
    rw [mul_comm (g.coeff ij.2)]
    rfl

/-- Horizontal coefficient derivations commute with Laurent residue in characteristic zero
and in arbitrary characteristic. -/
theorem laurentCoefficientDerivation_residue
    {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
    (delta : Derivation K L L) (f : LaurentSeries L) :
    laurentResModule K L (laurentCoefficientDerivation delta f) =
      delta (laurentResModule K L f) := rfl

/-- Intertwining derivations on constants and the coordinate suffices on a rational field. -/
theorem ratFunc_derivation_map_of_generators
    {K L F : Type} [CommRing K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    (phi : RatFunc L →+* F) (d : Derivation K (RatFunc L) (RatFunc L))
    (e : Derivation K F F)
    (hC : ∀ a : L,
      phi (d (algebraMap (Polynomial L) (RatFunc L) (Polynomial.C a))) =
        e (phi (algebraMap (Polynomial L) (RatFunc L) (Polynomial.C a))))
    (hX : phi (d (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)) =
      e (phi (algebraMap (Polynomial L) (RatFunc L) Polynomial.X))) (f : RatFunc L) :
    phi (d f) = e (phi f) := by
  have hpoly (p : Polynomial L) :
      phi (d (algebraMap (Polynomial L) (RatFunc L) p)) =
        e (phi (algebraMap (Polynomial L) (RatFunc L) p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
        map_add, map_mul, map_nsmul, map_pow, hC, hX]
  induction f using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀, Derivation.leibniz_div, smul_eq_mul, map_mul, map_sub,
      map_pow, map_inv₀, hpoly]

/-- Coefficientwise differentiation of a Laurent monomial differentiates its coefficient. -/
theorem laurentCoefficientDerivation_single
    {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
    (delta : Derivation K L L) (n : ℤ) (a : L) :
    laurentCoefficientDerivation delta (HahnSeries.single n a) =
      HahnSeries.single n (delta a) := by
  ext m
  change delta ((HahnSeries.single n a).coeff m) = (HahnSeries.single n (delta a)).coeff m
  simp only [HahnSeries.coeff_single]
  split_ifs <;> simp

/-- The concrete rational Laurent embedding commutes with every horizontal derivation. -/
theorem ratFuncToLaurent_horizontal_derivation
    (d : Derivation GenericField (RatFunc PfaffianField) (RatFunc PfaffianField))
    (delta : Derivation GenericField PfaffianField PfaffianField)
    (hC : ∀ a : PfaffianField, d (algebraMap PfaffianField (RatFunc PfaffianField) a) =
      algebraMap PfaffianField (RatFunc PfaffianField) (delta a))
    (hX : d (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X) = 0)
    (f : RatFunc PfaffianField) :
    ratFuncToLaurent (d f) = laurentCoefficientDerivation delta (ratFuncToLaurent f) := by
  refine ratFunc_derivation_map_of_generators
    (K := GenericField) (L := PfaffianField) (F := LaurentSeries PfaffianField)
    ratFuncToLaurent d (laurentCoefficientDerivation delta) ?_ ?_ f
  · intro a
    change ratFuncToLaurent (d (algebraMap PfaffianField (RatFunc PfaffianField) a)) = _
    rw [hC, ratFuncToLaurent_pfaffian]
    change HahnSeries.single 0 (delta a) =
      laurentCoefficientDerivation delta
        (ratFuncToLaurent (algebraMap PfaffianField (RatFunc PfaffianField) a))
    rw [ratFuncToLaurent_pfaffian]
    exact (laurentCoefficientDerivation_single delta 0 a).symm
  · rw [hX, map_zero, ratFuncToLaurent_poly, Polynomial.coe_X, HahnSeries.ofPowerSeries_X,
      laurentCoefficientDerivation_single, delta.map_one_eq_zero, HahnSeries.single_eq_zero]

/-- Rational horizontal derivations commute with extraction of the residue coefficient. -/
theorem ratFuncResidue_horizontal_derivation
    (d : Derivation GenericField (RatFunc PfaffianField) (RatFunc PfaffianField))
    (delta : Derivation GenericField PfaffianField PfaffianField)
    (hC : ∀ a : PfaffianField, d (algebraMap PfaffianField (RatFunc PfaffianField) a) =
      algebraMap PfaffianField (RatFunc PfaffianField) (delta a))
    (hX : d (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X) = 0)
    (f : RatFunc PfaffianField) :
    (ratFuncToLaurent (d f)).coeff (-1) = delta ((ratFuncToLaurent f).coeff (-1)) :=
  congrArg (fun z : LaurentSeries PfaffianField ↦ z.coeff (-1))
    (ratFuncToLaurent_horizontal_derivation d delta hC hX f)

/-- The Euler operator multiplies the coefficient of `tⁿ` by `n`. -/
def laurentEulerSeries {L : Type} [CommRing L] (f : LaurentSeries L) : LaurentSeries L where
  coeff n := n • f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn hz ↦
    hn (by change n • f.coeff n = 0; rw [hz, smul_zero])

/-- The Euler operator does not enlarge the support. -/
theorem laurentEulerSeries_support {L : Type} [CommRing L] (f : LaurentSeries L) :
    (laurentEulerSeries f).support ⊆ f.support :=
  fun n hn hz ↦ hn (by change n • f.coeff n = 0; rw [hz, smul_zero])

/-- The Euler operator is a derivation of Laurent series. -/
def laurentEulerDerivation (K L : Type) [CommRing K] [CommRing L] [Algebra K L] :
    Derivation K (LaurentSeries L) (LaurentSeries L) where
  toFun := laurentEulerSeries
  map_add' f g := by
    ext n
    change n • (f.coeff n + g.coeff n) = n • f.coeff n + n • g.coeff n
    exact smul_add _ _ _
  map_smul' k f := by
    ext n
    change n • (k • f.coeff n) = k • (n • f.coeff n)
    exact smul_comm _ _ _
  map_one_eq_zero' := by
    ext n
    change n • (1 : LaurentSeries L).coeff n = 0
    by_cases hn : n = 0 <;> simp [hn]
  leibniz' f g := by
    ext n
    change n • (f * g).coeff n = (f * laurentEulerSeries g + g * laurentEulerSeries f).coeff n
    rw [HahnSeries.coeff_mul, Finset.smul_sum, HahnSeries.coeff_add,
      mul_comm g (laurentEulerSeries f),
      HahnSeries.coeff_mul_right' g.isPWO_support (laurentEulerSeries_support g),
      HahnSeries.coeff_mul_left' f.isPWO_support (laurentEulerSeries_support f),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij hij
    have hn : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
    change n • (f.coeff ij.1 * g.coeff ij.2) =
      f.coeff ij.1 * (ij.2 • g.coeff ij.2) + (ij.1 • f.coeff ij.1) * g.coeff ij.2
    rw [← hn, add_zsmul]
    simp only [zsmul_eq_mul]
    ring

/-- Multiplying the Euler derivation by `t⁻¹` gives the Laurent-coordinate derivative. -/
def laurentVerticalDerivation (K L : Type) [CommRing K] [CommRing L] [Algebra K L] :
    Derivation K (LaurentSeries L) (LaurentSeries L) :=
  HahnSeries.single (-1) (1 : L) • laurentEulerDerivation K L

/-- The Laurent-coordinate derivative has the usual coefficient formula. -/
theorem laurentVerticalDerivation_coeff
    (K L : Type) [CommRing K] [CommRing L] [Algebra K L]
    (f : LaurentSeries L) (n : ℤ) :
    (laurentVerticalDerivation K L f).coeff n = (n + 1) • f.coeff (n + 1) := by
  change (HahnSeries.single (-1) (1 : L) * laurentEulerSeries f).coeff n = _
  simp [HahnSeries.coeff_single_mul, laurentEulerSeries]

/-- The derivation agrees with the existing module-valued Laurent derivative. -/
theorem laurentVerticalDerivation_apply
    (K L : Type) [CommRing K] [CommRing L] [Algebra K L] (f : LaurentSeries L) :
    laurentVerticalDerivation K L f = LaurentSeries.derivative K f := by
  ext n
  rw [laurentVerticalDerivation_coeff]
  simp [LaurentSeries.derivative, LaurentSeries.hasseDeriv_coeff]

/-- Differentiating a Laurent monomial is valid for every integral exponent. -/
theorem laurentVerticalDerivation_single
    (K L : Type) [CommRing K] [CommRing L] [Algebra K L] (n : ℤ) (a : L) :
    laurentVerticalDerivation K L (HahnSeries.single n a) =
      HahnSeries.single (n - 1) (n • a) := by
  rw [laurentVerticalDerivation_apply, LaurentSeries.derivative, LaurentSeries.hasseDeriv_single]
  simp

/-- The rational Laurent embedding commutes with the derivative in the curve coordinate. -/
theorem ratFuncToLaurent_vertical_derivation
    (d : Derivation GenericField (RatFunc PfaffianField) (RatFunc PfaffianField))
    (hC : ∀ a : PfaffianField, d (algebraMap PfaffianField (RatFunc PfaffianField) a) = 0)
    (hX : d (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X) = 1)
    (f : RatFunc PfaffianField) :
    ratFuncToLaurent (d f) = LaurentSeries.derivative GenericField (ratFuncToLaurent f) := by
  rw [← laurentVerticalDerivation_apply]
  refine ratFunc_derivation_map_of_generators
    (K := GenericField) (L := PfaffianField) (F := LaurentSeries PfaffianField)
    ratFuncToLaurent d (laurentVerticalDerivation GenericField PfaffianField) ?_ ?_ f
  · intro a
    change ratFuncToLaurent (d (algebraMap PfaffianField (RatFunc PfaffianField) a)) = _
    rw [hC, map_zero]
    change 0 = laurentVerticalDerivation GenericField PfaffianField
      (ratFuncToLaurent (algebraMap PfaffianField (RatFunc PfaffianField) a))
    rw [ratFuncToLaurent_pfaffian]
    change 0 = laurentVerticalDerivation GenericField PfaffianField (HahnSeries.single 0 a)
    rw [laurentVerticalDerivation_single, zero_smul, HahnSeries.single_eq_zero]
  · rw [hX, map_one, ratFuncToLaurent_poly, Polynomial.coe_X, HahnSeries.ofPowerSeries_X,
      laurentVerticalDerivation_single]
    simp

/-- Rational derivatives in the curve coordinate have zero Laurent residue. -/
theorem ratFuncResidue_vertical_derivation
    (d : Derivation GenericField (RatFunc PfaffianField) (RatFunc PfaffianField))
    (hC : ∀ a : PfaffianField, d (algebraMap PfaffianField (RatFunc PfaffianField) a) = 0)
    (hX : d (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X) = 1)
    (f : RatFunc PfaffianField) : (ratFuncToLaurent (d f)).coeff (-1) = 0 := by
  rw [ratFuncToLaurent_vertical_derivation d hC hX]
  exact laurentRes_derivative PfaffianField (ratFuncToLaurent f)

end LaurentDerivations

section ExactCoordinateBasis

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
variable {n : ℕ} (phi : MvPolynomial (Fin n) K →ₐ[K] A)
variable (b : Module.Basis (Fin n) A (KaehlerDifferential K A))
variable (hb : ∀ i, b i = KaehlerDifferential.D K A (phi (MvPolynomial.X i)))

include hb

/-- Exact coordinate bases identify polynomial coordinate wedges after base change. -/
theorem coordinateFormBasis_map (r : ℕ) (S : Set.powersetCard (Fin n) r) :
    deRhamMap phi r (polyFormBasis K n r S) = b.exteriorPower r S := by
  apply Subtype.ext
  rw [deRhamMap_coe, polyFormBasis_coe, deRhamAlgMap_ιMulti]
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe,
    ExteriorAlgebra.ιMulti_family, Function.comp_def, hb, kaehlerMap_D]

/-- Wedges in an exact coordinate basis are closed in every characteristic. -/
theorem coordinateFormBasis_closed (r : ℕ) (S : Set.powersetCard (Fin n) r) :
    deRhamDiff K A r (b.exteriorPower r S) = 0 := by
  rw [← coordinateFormBasis_map phi b hb, ← deRhamMap_diff, polyFormBasis_closed, map_zero]

/-- A repeated coordinate differential gives zero in a coordinate wedge. -/
theorem coordinateFormBasis_coordinate_mul (r : ℕ) (S : Set.powersetCard (Fin n) r)
    (i : Fin n) (hi : i ∈ S.val) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D K A (phi (MvPolynomial.X i))) *
      (b.exteriorPower r S).val = 0 := by
  have h := congrArg (deRhamAlgMap phi) (polyFormBasis_coordinate_mul K n r S i hi)
  simpa only [map_mul, deRhamAlgMap_ι, kaehlerMap_D, ← deRhamMap_coe,
    coordinateFormBasis_map phi b hb, map_zero] using h

/-- Inserting a missing coordinate differential has the standard ordered wedge sign. -/
theorem coordinateFormBasis_insert {r : ℕ} (S : Set.powersetCard (Fin n) r)
    (i : Fin n) (hi : i ∉ S.val) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D K A (phi (MvPolynomial.X i))) *
      (b.exteriorPower r S).val =
        polyWedgeSign K S.val i •
          (b.exteriorPower (r + 1) (polyInsertIndex S i hi)).val := by
  have h := congrArg (deRhamAlgMap phi) (polyFormBasis_insert K S i hi)
  simpa only [map_mul, deRhamAlgMap_ι, kaehlerMap_D, map_smul, ← deRhamMap_coe,
    coordinateFormBasis_map phi b hb] using h

/-- The exterior differential in an exact coordinate basis, without a Frobenius assumption. -/
theorem coordinateFormBasis_diff {r : ℕ} (S : Set.powersetCard (Fin n) r) (a : A) :
    deRhamDiff K A r (a • b.exteriorPower r S) =
      ∑ i : Fin n, if hi : i ∈ S.val then 0 else
        ((b.coord i).compDer (KaehlerDifferential.D K A)) a •
          (polyWedgeSign K S.val i • b.exteriorPower (r + 1) (polyInsertIndex S i hi)) := by
  classical
  apply Subtype.ext
  change deRhamTotalDiff K A (a • (b.exteriorPower r S).val) = _
  have hc := congrArg Subtype.val (coordinateFormBasis_closed phi b hb r S)
  change deRhamTotalDiff K A (b.exteriorPower r S).val = 0 at hc
  rw [Algebra.smul_def, deRhamTotalDiff_mul, hc, mul_zero, add_zero,
    deRhamTotalDiff_algebraMap, ← b.sum_repr (KaehlerDifferential.D K A a), map_sum,
    Finset.sum_mul, Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_mul_assoc, hb]
  split_ifs with hi
  · rw [coordinateFormBasis_coordinate_mul phi b hb r S i hi, smul_zero]
    rfl
  · rw [coordinateFormBasis_insert phi b hb S i hi]
    rfl

end ExactCoordinateBasis

/-- The rational coordinate basis is obtained from the polynomial basis by localization. -/
def ratFuncKaehlerBasis :
    Module.Basis (Fin 3) (RatFunc PfaffianField)
      (KaehlerDifferential GenericField (RatFunc PfaffianField)) := by
  have : Algebra.FormallyEtale (Polynomial PfaffianField) (RatFunc PfaffianField) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial PfaffianField))
  exact (polyKaehlerBasis.baseChange (RatFunc PfaffianField)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField
      (Polynomial PfaffianField) (RatFunc PfaffianField))

/-- Localization sends each polynomial coordinate differential to its rational counterpart. -/
theorem ratFuncKaehlerBasis_apply (i : Fin 3) :
    ratFuncKaehlerBasis i =
      kaehlerMap (IsScalarTower.toAlgHom GenericField
        (Polynomial PfaffianField) (RatFunc PfaffianField)) (polyKaehlerBasis i) := by
  have : Algebra.FormallyEtale (Polynomial PfaffianField) (RatFunc PfaffianField) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial PfaffianField))
  simp only [ratFuncKaehlerBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]
  fin_cases i <;>
    simp [polyKaehlerBasis, Module.Basis.coe_mk, polyKaehlerGens, Fin.append,
      Fin.addCases, KaehlerDifferential.map_D, kaehlerMap_D]

/-- The three rational coordinates underlying the localized differential basis. -/
def ratFuncCoordinates : Fin 3 → RatFunc PfaffianField :=
  ![algebraMap PfaffianPoly (RatFunc PfaffianField) (MvPolynomial.X (40 : Fin 42)),
    algebraMap PfaffianPoly (RatFunc PfaffianField) (MvPolynomial.X (41 : Fin 42)),
    algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X]

/-- The rational coordinate basis consists of exact differentials. -/
theorem ratFuncKaehlerBasis_exact (i : Fin 3) :
    ratFuncKaehlerBasis i =
      KaehlerDifferential.D GenericField (RatFunc PfaffianField) (ratFuncCoordinates i) := by
  rw [ratFuncKaehlerBasis_apply]
  fin_cases i <;>
    simp [polyKaehlerBasis, Module.Basis.coe_mk, polyKaehlerGens, Fin.append,
      Fin.addCases, KaehlerDifferential.map_D, kaehlerMap_D] <;> rfl

/-- Exterior powers of the rational basis agree with localized polynomial coordinate forms. -/
theorem ratFuncFormBasis_map (r : ℕ) (S : Set.powersetCard (Fin 3) r) :
    deRhamMap (IsScalarTower.toAlgHom GenericField
      (Polynomial PfaffianField) (RatFunc PfaffianField)) r
        (polyKaehlerBasis.exteriorPower r S) = ratFuncKaehlerBasis.exteriorPower r S := by
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family, deRhamMap_ιMulti,
    ratFuncKaehlerBasis_apply, Function.comp_def]

/-- The two-form Laurent expansion uses the same exterior basis as rational differentiation. -/
theorem ratFuncTwoFormBasis_eq (S : Set.powersetCard (Fin 3) 2) :
    ratFuncTwoFormBasis S = ratFuncKaehlerBasis.exteriorPower 2 S := by
  have : Algebra.FormallyEtale (Polynomial PfaffianField) (RatFunc PfaffianField) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial PfaffianField))
  simp only [ratFuncTwoFormBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    deRhamModuleBaseChange_tmul, one_smul, ratFuncFormBasis_map]

/-- Top rational coordinate forms agree with the trace normalization. -/
theorem ratFuncFormBasis_top :
    ratFuncKaehlerBasis.exteriorPower 3 polyTopIdx = ratFuncTopForm := by
  rw [ratFuncTopForm_eq_map, polyDeRhamBasis3, ratFuncFormBasis_map]

/-- Rational coordinate differentiation in the localized exact basis. -/
def ratFuncCoordinateDerivation (i : Fin 3) :
    Derivation GenericField (RatFunc PfaffianField) (RatFunc PfaffianField) :=
  (ratFuncKaehlerBasis.coord i).compDer
    (KaehlerDifferential.D GenericField (RatFunc PfaffianField))

/-- Coordinate derivations evaluate to the Kronecker symbol on the chosen coordinates. -/
theorem ratFuncCoordinateDerivation_coordinate (i j : Fin 3) :
    ratFuncCoordinateDerivation i (ratFuncCoordinates j) = if j = i then 1 else 0 := by
  change ratFuncKaehlerBasis.coord i
    (KaehlerDifferential.D GenericField (RatFunc PfaffianField) (ratFuncCoordinates j)) = _
  rw [← ratFuncKaehlerBasis_exact]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- Horizontal basis vectors are preserved by the rational-function field inclusion. -/
theorem ratFuncKaehlerBasis_horizontal (j : Fin 2) :
    kaehlerMap (IsScalarTower.toAlgHom GenericField PfaffianField (RatFunc PfaffianField))
      (pfaffianKaehlerBasis j) = ratFuncKaehlerBasis (Fin.castAdd 1 j) := by
  rw [pfaffianKaehlerBasis_apply, kaehlerMap_D, ratFuncKaehlerBasis_exact]
  fin_cases j <;> rfl

/-- The rational differential of a coefficient has no vertical component. -/
theorem ratFuncDifferential_coefficient (a : PfaffianField) :
    KaehlerDifferential.D GenericField (RatFunc PfaffianField)
      (algebraMap PfaffianField (RatFunc PfaffianField) a) =
        ∑ j : Fin 2, algebraMap PfaffianField (RatFunc PfaffianField)
          (pfaffianKaehlerBasis.coord j (KaehlerDifferential.D GenericField PfaffianField a)) •
            ratFuncKaehlerBasis (Fin.castAdd 1 j) := by
  change KaehlerDifferential.D GenericField (RatFunc PfaffianField)
    ((IsScalarTower.toAlgHom GenericField PfaffianField (RatFunc PfaffianField)) a) = _
  rw [← kaehlerMap_D,
    ← pfaffianKaehlerBasis.sum_repr (KaehlerDifferential.D GenericField PfaffianField a),
    map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [kaehlerMap_smul, ratFuncKaehlerBasis_horizontal, pfaffianKaehlerBasis.sum_repr]
  rfl

/-- Horizontal coordinate derivations extend the corresponding coefficient derivations. -/
theorem ratFuncCoordinateDerivation_horizontal_C (j : Fin 2) (a : PfaffianField) :
    ratFuncCoordinateDerivation (Fin.castAdd 1 j)
      (algebraMap PfaffianField (RatFunc PfaffianField) a) =
        algebraMap PfaffianField (RatFunc PfaffianField)
          (((pfaffianKaehlerBasis.coord j).compDer
            (KaehlerDifferential.D GenericField PfaffianField)) a) := by
  change ratFuncKaehlerBasis.coord (Fin.castAdd 1 j)
    (KaehlerDifferential.D GenericField (RatFunc PfaffianField) _) = _
  rw [ratFuncDifferential_coefficient]
  fin_cases j <;>
    simp [Fin.sum_univ_two, Module.Basis.coord_apply, Module.Basis.repr_self]

/-- Vertical rational differentiation kills every coefficient. -/
theorem ratFuncCoordinateDerivation_vertical_C (a : PfaffianField) :
    ratFuncCoordinateDerivation 2
      (algebraMap PfaffianField (RatFunc PfaffianField) a) = 0 := by
  change ratFuncKaehlerBasis.coord 2
    (KaehlerDifferential.D GenericField (RatFunc PfaffianField) _) = _
  rw [ratFuncDifferential_coefficient]
  simp [Fin.sum_univ_two, Module.Basis.coord_apply, Module.Basis.repr_self]

/-- Rational differentiation of an arbitrary multiple of a coordinate two-form. -/
theorem ratFuncTwoForm_diff (S : Set.powersetCard (Fin 3) 2) (a : RatFunc PfaffianField) :
    deRhamDiff GenericField (RatFunc PfaffianField) 2 (a • ratFuncTwoFormBasis S) =
      ∑ i : Fin 3, if hi : i ∈ S.val then 0 else
        ratFuncCoordinateDerivation i a • (polyWedgeSign GenericField S.val i •
          ratFuncKaehlerBasis.exteriorPower 3 (polyInsertIndex S i hi)) := by
  rw [ratFuncTwoFormBasis_eq]
  exact coordinateFormBasis_diff (MvPolynomial.aeval ratFuncCoordinates)
    ratFuncKaehlerBasis (fun i ↦ by
      simpa only [MvPolynomial.aeval_X] using ratFuncKaehlerBasis_exact i) S a

/-- The top-coordinate functional has the required normalization on the rational volume form. -/
theorem ratFuncTopCoord_top : ratFuncTopCoord ratFuncTopForm = 1 := by
  rw [ratFuncTopForm_eq_map, ratFuncTopCoord_map_poly]
  simp [polyTopCoord, polyDeRhamBasis3]

/-- Only vertical differentiation contributes from the horizontal two-form. -/
theorem ratFuncTwoFormHorizontal_diff (a : RatFunc PfaffianField) :
    deRhamDiff GenericField (RatFunc PfaffianField) 2
      (a • ratFuncTwoFormBasis ratFuncTwoFormHorizontalIndex) =
        ratFuncCoordinateDerivation 2 a • ratFuncTopForm := by
  rw [ratFuncTwoForm_diff, Fin.sum_univ_three,
    dite_eq_left (show (0 : Fin 3) ∈ ratFuncTwoFormHorizontalIndex.val by decide),
    dite_eq_left (show (1 : Fin 3) ∈ ratFuncTwoFormHorizontalIndex.val by decide),
    dite_eq_right (show (2 : Fin 3) ∉ ratFuncTwoFormHorizontalIndex.val by decide)]
  simp only [zero_add, add_zero]
  rw [polyTopIdx_eq (polyInsertIndex ratFuncTwoFormHorizontalIndex 2 _), ratFuncFormBasis_top]
  norm_num [polyWedgeSign, ratFuncTwoFormHorizontalIndex, ratFuncTwoFormVerticalIndex,
    Finset.filter_insert, Finset.filter_singleton]

/-- The first vertical two-form contributes with the ordered wedge sign. -/
theorem ratFuncTwoFormVertical_zero_diff (a : RatFunc PfaffianField) :
    deRhamDiff GenericField (RatFunc PfaffianField) 2
      (a • ratFuncTwoFormBasis (ratFuncTwoFormVerticalIndex 0)) =
        -(ratFuncCoordinateDerivation 1 a • ratFuncTopForm) := by
  rw [ratFuncTwoForm_diff, Fin.sum_univ_three,
    dite_eq_left (show (0 : Fin 3) ∈ (ratFuncTwoFormVerticalIndex 0).val by decide),
    dite_eq_left (show (2 : Fin 3) ∈ (ratFuncTwoFormVerticalIndex 0).val by decide),
    dite_eq_right (show (1 : Fin 3) ∉ (ratFuncTwoFormVerticalIndex 0).val by decide)]
  simp only [zero_add, add_zero]
  rw [polyTopIdx_eq (polyInsertIndex (ratFuncTwoFormVerticalIndex 0) 1 _), ratFuncFormBasis_top]
  norm_num [polyWedgeSign, ratFuncTwoFormHorizontalIndex, ratFuncTwoFormVerticalIndex,
    Finset.filter_insert, Finset.filter_singleton]

/-- The second vertical two-form contributes positively. -/
theorem ratFuncTwoFormVertical_one_diff (a : RatFunc PfaffianField) :
    deRhamDiff GenericField (RatFunc PfaffianField) 2
      (a • ratFuncTwoFormBasis (ratFuncTwoFormVerticalIndex 1)) =
        ratFuncCoordinateDerivation 0 a • ratFuncTopForm := by
  rw [ratFuncTwoForm_diff, Fin.sum_univ_three,
    dite_eq_left (show (1 : Fin 3) ∈ (ratFuncTwoFormVerticalIndex 1).val by decide),
    dite_eq_left (show (2 : Fin 3) ∈ (ratFuncTwoFormVerticalIndex 1).val by decide),
    dite_eq_right (show (0 : Fin 3) ∉ (ratFuncTwoFormVerticalIndex 1).val by decide)]
  simp only [add_zero]
  rw [polyTopIdx_eq (polyInsertIndex (ratFuncTwoFormVerticalIndex 1) 0 _), ratFuncFormBasis_top]
  norm_num [polyWedgeSign, ratFuncTwoFormHorizontalIndex, ratFuncTwoFormVerticalIndex,
    Finset.filter_insert, Finset.filter_singleton]

section ResidueExactness

attribute [local irreducible] H_dR

/-- Cross derivatives of coefficient functions represent exact two-forms. -/
theorem embedP_cross_derivative (a b : PfaffianField) :
    embedP ((basisCoordinateDerivation pfaffianKaehlerBasis 0 b -
      basisCoordinateDerivation pfaffianKaehlerBasis 1 a) • pfaffianTopForm) = 0 := by
  let eta := (exteriorPower.oneEquiv PfaffianField
    (KaehlerDifferential GenericField PfaffianField)).symm
      (a • pfaffianKaehlerBasis 0 + b • pfaffianKaehlerBasis 1)
  have htop : exteriorPower.ιMulti PfaffianField 2 pfaffianKaehlerBasis =
      pfaffianTopForm := by
    rw [pfaffianTopForm_eq]
    congr 1
    funext j
    exact pfaffianKaehlerBasis_apply j
  have hd := deRhamDiff_one_coordinates pfaffianKaehlerBasis
    (fun j ↦ algebraMap PfaffianPoly PfaffianField (MvPolynomial.X (Fin.natAdd 40 j)))
    pfaffianKaehlerBasis_apply eta
  dsimp only at hd
  rw [htop] at hd
  have hd' : deRhamDiff GenericField PfaffianField 1 eta =
      (basisCoordinateDerivation pfaffianKaehlerBasis 0 b -
        basisCoordinateDerivation pfaffianKaehlerBasis 1 a) • pfaffianTopForm := by
    simpa only [eta, LinearEquiv.apply_symm_apply, map_add, map_smul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte, smul_eq_mul,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      mul_one, mul_zero, add_zero, zero_add, map_zero] using hd
  rw [← hd']
  exact embedP_exact eta

/-- A horizontal coefficient derivative times the volume form has zero de Rham class. -/
theorem embedP_coordinate_derivative (j : Fin 2) (f : PfaffianField) :
    embedP (basisCoordinateDerivation pfaffianKaehlerBasis j f • pfaffianTopForm) = 0 := by
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · simpa only [map_zero, sub_zero] using embedP_cross_derivative 0 f
  · simpa only [map_zero, map_neg, zero_sub, neg_neg] using embedP_cross_derivative (-f) 0

/-- Residue of a scalar multiple of the rational volume form. -/
theorem ratFuncResidueClass_smul_top (f : RatFunc PfaffianField) :
    ratFuncResidueClass (f • ratFuncTopForm) =
      embedP ((ratFuncToLaurent f).coeff (-1) • pfaffianTopForm) := by
  change embedP ((ratFuncExpand (f • ratFuncTopForm)).coeff (-1)) = _
  rw [ratFuncExpand_coeff, ratFuncTopCoord.map_smul, ratFuncTopCoord_top,
    smul_eq_mul, mul_one]

/-- All horizontal rational derivatives give exact residue forms. -/
theorem ratFuncResidueClass_horizontal_derivative (j : Fin 2) (f : RatFunc PfaffianField) :
    ratFuncResidueClass (ratFuncCoordinateDerivation (Fin.castAdd 1 j) f • ratFuncTopForm) =
      0 := by
  rw [ratFuncResidueClass_smul_top]
  have hx : ratFuncCoordinateDerivation (Fin.castAdd 1 j)
      (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X) = 0 := by
    change ratFuncCoordinateDerivation (Fin.castAdd 1 j) (ratFuncCoordinates 2) = 0
    rw [ratFuncCoordinateDerivation_coordinate]
    fin_cases j <;> rfl
  rw [ratFuncResidue_horizontal_derivation
    (ratFuncCoordinateDerivation (Fin.castAdd 1 j))
    (basisCoordinateDerivation pfaffianKaehlerBasis j)
    (ratFuncCoordinateDerivation_horizontal_C j) hx]
  exact embedP_coordinate_derivative j _

/-- Vertical rational derivatives have zero residue, before passing to cohomology. -/
theorem ratFuncResidueClass_vertical_derivative (f : RatFunc PfaffianField) :
    ratFuncResidueClass (ratFuncCoordinateDerivation 2 f • ratFuncTopForm) = 0 := by
  rw [ratFuncResidueClass_smul_top,
    ratFuncResidue_vertical_derivation (ratFuncCoordinateDerivation 2)
      ratFuncCoordinateDerivation_vertical_C
      (ratFuncCoordinateDerivation_coordinate 2 2), zero_smul, map_zero]

/-- Every exact rational three-form has zero residue class on the coefficient spectrum. -/
theorem ratFuncResidueClass_diff
    (eta : deRhamModule GenericField (RatFunc PfaffianField) 2) :
    ratFuncResidueClass (deRhamDiff GenericField (RatFunc PfaffianField) 2 eta) = 0 := by
  rw [← ratFuncTwoFormBasis.sum_repr eta, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro S _
  have hS : S = ratFuncTwoFormHorizontalIndex ∨ S = ratFuncTwoFormVerticalIndex 0 ∨
      S = ratFuncTwoFormVerticalIndex 1 := by
    rcases S with ⟨S, hS⟩
    change S.card = 2 at hS
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hS
    have hp : ({i, j} : Finset (Fin 3)) = {0, 1} ∨
        ({i, j} : Finset (Fin 3)) = {0, 2} ∨ ({i, j} : Finset (Fin 3)) = {1, 2} := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
    rcases hp with hp | hp | hp
    · exact Or.inl (Subtype.ext hp)
    · exact Or.inr (Or.inl (Subtype.ext hp))
    · exact Or.inr (Or.inr (Subtype.ext hp))
  rcases hS with rfl | rfl | rfl
  · rw [ratFuncTwoFormHorizontal_diff]
    exact ratFuncResidueClass_vertical_derivative _
  · rw [ratFuncTwoFormVertical_zero_diff, map_neg]
    have h := ratFuncResidueClass_horizontal_derivative 1
      (ratFuncTwoFormBasis.repr eta (ratFuncTwoFormVerticalIndex 0))
    exact (congrArg Neg.neg h).trans neg_zero
  · rw [ratFuncTwoFormVertical_one_diff]
    exact ratFuncResidueClass_horizontal_derivative 0 _

/-- The unconditional direct de Rham trace of the two-chart curve. -/
def curveTrace_dR : H_dR curveToK hCurve 4 →ₗ[GenericField] H_dR sP hP 2 :=
  curveTrace_dR_of_ratFunc_exact ratFuncResidueClass_diff

/-- The direct trace evaluates a normalized total cocycle by its residue component. -/
theorem curveTrace_dR_mkH
    (z : (cechAltComplex curveToK genericCurveAffineCover).obj 4)
    (hz : (cechAltComplex curveToK genericCurveAffineCover).d 4 z = 0) :
    curveTrace_dR
      (H_dR_equiv curveToK hCurve genericCurveAffineCover 4
        ((cechAltIncl curveToK genericCurveAffineCover).mapH 4
          ((cechAltComplex curveToK genericCurveAffineCover).mkH 4 z hz))) =
      curveAltTraceFour z :=
  curveTrace_dR_of_overlap_exact_mkH
    (concreteCurveResidue_diff_of_ratFunc_exact ratFuncResidueClass_diff) z hz

end ResidueExactness

/-- Vanishing of differential forms is preserved by an étale coefficient extension. -/
theorem deRhamModule_eq_zero_of_etale {A B : Type} [CommRing A] [CommRing B]
    [Algebra GenericField A] [Algebra GenericField B] (f : A →ₐ[GenericField] B)
    (hf : f.toRingHom.Etale) (p : ℕ) (hA : ∀ w : deRhamModule GenericField A p, w = 0)
    (w : deRhamModule GenericField B p) : w = 0 := by
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower GenericField A B :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (f.commutes k).symm
  have : Algebra.Etale A B := hf
  have : Subsingleton (deRhamModule GenericField A p) :=
    ⟨fun x y ↦ (hA x).trans (hA y).symm⟩
  apply (deRhamModuleBaseChange GenericField A B p).symm.injective
  exact Subsingleton.elim _ _

/-- The verified smooth-chart vanishing implies vanishing on every affine curve open. -/
theorem curveAffine_deRham_four_eq_zero {W : genericCurveScheme.Opens}
    (hW : IsAffineOpen W) (w : deRhamSec curveToK W 4) : w = 0 := by
  let V := fun i : Fin genericCurveSmoothCover.m ↦ genericCurveSmoothCover.open_ i ⊓ W
  have hV : ∀ i, IsAffineOpen (V i) := fun i ↦
    (genericCurveSmoothCover.isAffine i).inf hW
  have hcov : ⨆ i, V i = W := by
    apply le_antisymm
    · exact iSup_le fun _ ↦ inf_le_right
    · intro x hx
      have hxTop : x ∈ (⨆ i, genericCurveSmoothCover.open_ i) := by
        rw [genericCurveSmoothCover.covers]
        trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxTop
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi, hx⟩
  apply (cechAugExact_of_affine curveToK hW V hV hcov 4).inj
  rw [map_zero]
  funext alpha
  have hle : opensInter V alpha ≤ genericCurveSmoothCover.open_ (alpha 0) :=
    (opensInter_le V alpha 0).trans inf_le_left
  exact deRhamModule_eq_zero_of_etale (secRes curveToK hle)
    (QcrHypersurfaceBridge.secRes_etale curveToK
      (genericCurveSmoothCover.isAffine (alpha 0))
      (IsAffineOpen.iInf fun i ↦ hV (alpha i)) hle) 4
    (QcrCurveSmooth.genericCurveSmoothCover_deRham_four_eq_zero (alpha 0)) _

/-- Three-form cochains are closed on any finite affine curve cover. -/
theorem curveThreeCochain_closed_on (V : FinAffineCover genericCurveScheme) {q : ℕ}
    (c : cechObj curveToK V.open_ 3 q) : cechDeRhamDH curveToK V 3 q c = 0 := by
  funext alpha
  exact curveAffine_deRham_four_eq_zero (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _

/-- A pure three-form cocycle on any affine cover defines a total de Rham class. -/
def curvePureThreeClassOn (V : FinAffineCover genericCurveScheme)
    (c : cechObj curveToK V.open_ 3 1)
    (hc : cechDiff curveToK V.open_ 3 1 c = 0) : H_dR curveToK hCurve 4 :=
  H_dR_equiv curveToK hCurve V 4
    (cechDeRhamLiftClass curveToK V 3 c 0 hc
      ((curveThreeCochain_closed_on V c).trans (map_zero _).symm) (map_zero _))

/-- The actual pulled-back Griffiths cocycle, now in total de Rham cohomology. -/
def curveFrameClass (a : Fin 33) : H_dR curveToK hCurve 4 :=
  curvePureThreeClassOn curveJacobianCover (pullbackGamma a) (pullbackGamma_closed a)

/-- The actual frame cocycles are closed for both Čech and de Rham differentials. -/
def curveFrameClosedCocycle (a : Fin 33) : ClosedCechOne curveToK curveJacobianCover 3 where
  val := pullbackGamma a
  cech_closed := pullbackGamma_closed a
  deRham_closed := curveThreeCochain_closed_on curveJacobianCover (pullbackGamma a)

/-- Each concrete two-open frame lift is closed, including both affine splittings. -/
def pullbackGammaClosedTwoOpenLift (a : Fin 33) :
    ClosedTwoOpenLift curveToK curveOpen0 curveOpen1 curveJacobianCover.open_ 3
      (pullbackGamma a) where
  toTwoOpenLift := pullbackGammaTwoOpenLift a
  closed₀ := by
    funext alpha
    exact curveAffine_deRham_four_eq_zero
      (IsAffineOpen.iInf fun i ↦ (curveJacobianCover.isAffine (alpha i)).inf
        curveOpen0_isAffine) _
  closedInf := by
    funext alpha
    exact curveAffine_deRham_four_eq_zero
      (IsAffineOpen.iInf fun i ↦ (curveJacobianCover.isAffine (alpha i)).inf
        curveOpen1_isAffine) _
  closedOverlap := curveAffine_deRham_four_eq_zero
    (curveOpen0_isAffine.inf curveOpen1_isAffine) _

/-- Closing the two-open lift preserves its concrete trace evaluation. -/
theorem pullbackGammaClosedTwoOpenLift_residue (a : Fin 33) :
    embedP (concreteCurveResidue.residue (pullbackGammaClosedTwoOpenLift a).θ₀inf) =
      embedP (concreteTraceForm a) :=
  embedP_pullbackGammaTwoOpenLift_residue a

end QcrGysinBinding

end

end

section

/-!
# Curve trace evaluation and the final supported trace comparison

This module proves the direct curve-trace evaluation on the actual frame, by comparing
pure total curve classes across affine refinements. It also proves supported character
extraction from frame cup evaluations with any unit normalization.

The geometric comparison between Künneth pushforward and the curve trace remains the
explicit `FrameTraceBinding.eval_cup` input. No global Gysin trace comparison is asserted here.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrTraceForm QcrTraceFormInstance QcrCartierNonexact
open QcrGysinBinding QcrGriffithsBridge
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceBridge (sX hX jXOpen_comp_sX hXOpen H4XChi)

namespace QcrGysinBindingFinal

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_cup
attribute [local irreducible] H_dR.addCommGroup H_dR.module H_dR_cast

/-- A pure total curve cocycle is the two-component lift with zero four-form component. -/
def pureCurveCocycle (V : FinAffineCover genericCurveScheme)
    (c : cechObj curveToK V.open_ 3 1)
    (hc : cechDiff curveToK V.open_ 3 1 c = 0) :
    (cechDeRhamComplex curveToK V).cycles 4 :=
  cechDeRhamLift curveToK V 3 c 0 hc
    ((curveThreeCochain_closed_on V c).trans (map_zero _).symm) (map_zero _)

/-- Refinement preserves the pure total representative, including its zero top component. -/
theorem pureCurveCocycle_refinement {U V : FinAffineCover genericCurveScheme}
    (rho : Refinement U V) (c : cechObj curveToK U.open_ 3 1)
    (hc : cechDiff curveToK U.open_ 3 1 c = 0) :
    (refinementMap curveToK U V rho.index rho.le_open).f 4 (pureCurveCocycle U c hc).val =
      (pureCurveCocycle V (rho.cochainMap 3 1 c)
        (by rw [rho.cochainMap_diff, hc, map_zero])).val := by
  funext p q h alpha
  refine (refinementMap_apply curveToK U V rho.index rho.le_open
    4 p q h (pureCurveCocycle U c hc).val alpha).trans ?_
  have hd : p + q = 4 := h.down
  cases q with
  | zero =>
    have hp : p = 4 := by omega
    subst p
    exact (curveAffine_deRham_four_eq_zero
      (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _).trans
        (curveAffine_deRham_four_eq_zero
          (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _).symm
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 3 := by omega
      subst p
      rfl
    | succ q =>
      change deRhamSecRes curveToK _ p 0 = 0
      exact map_zero _

/-- Pure total classes are independent of an affine refinement. -/
theorem curvePureThreeClassOn_refinement {U V : FinAffineCover genericCurveScheme}
    (rho : Refinement U V) (c : cechObj curveToK U.open_ 3 1)
    (hc : cechDiff curveToK U.open_ 3 1 c = 0) :
    curvePureThreeClassOn V (rho.cochainMap 3 1 c)
      (by rw [rho.cochainMap_diff, hc, map_zero]) = curvePureThreeClassOn U c hc := by
  have hm := pureCurveCocycle_refinement rho c hc
  have he := LinearEquiv.congr_fun
    (H_dR_equiv_comp_coverIso curveToK hCurve U V 4)
    ((cechDeRhamComplex curveToK U).mkH 4 (pureCurveCocycle U c hc).val
      (pureCurveCocycle U c hc).property)
  dsimp only [LinearEquiv.trans_apply] at he
  have he' : H_dR_equiv curveToK hCurve V 4
      ((refinementMap curveToK U V rho.index rho.le_open).mapH 4
        ((cechDeRhamComplex curveToK U).mkH 4 (pureCurveCocycle U c hc).val
          (pureCurveCocycle U c hc).property)) = curvePureThreeClassOn U c hc := by
    rw [refinementMap_mapH_eq_coverIso]
    exact he
  refine Eq.trans ?_ he'
  apply congrArg (H_dR_equiv curveToK hCurve V 4)
  apply congrArg ((cechDeRhamComplex curveToK V).boundariesInCycles 4).mkQ
  exact Subtype.ext hm.symm

/-- The Jacobian cover carries its explicit refinement to the two curve charts. -/
def curveJacobianRefinement : Refinement genericCurveAffineCover curveJacobianCover where
  index i := (curveCoverEquiv i).1
  le_open i := curveJacobianOpenPair_le (curveCoverEquiv i).1 (curveCoverEquiv i).2

/-- The overlap is contained in both curve charts whenever its two indices differ. -/
theorem twoOpen_inter_le (alpha : Fin 2 → Fin 2) (h : alpha 0 ≠ alpha 1) :
    genericCurveAffineCover.inter alpha ≤ curveOpen0 ⊓ curveOpen1 := by
  intro x hx
  have h0 : x ∈ QcrCurveIncidence.genericCurveOpen (alpha 0) :=
    opensInter_le genericCurveAffineCover.open_ alpha 0 hx
  have h1 : x ∈ QcrCurveIncidence.genericCurveOpen (alpha 1) :=
    opensInter_le genericCurveAffineCover.open_ alpha 1 hx
  have ha : alpha 0 = 0 ∨ alpha 0 = 1 := by omega
  have hb : alpha 1 = 0 ∨ alpha 1 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (h (ha.trans hb.symm)).elim
  · rw [ha] at h0
    rw [hb] at h1
    exact ⟨h0, h1⟩
  · rw [ha] at h0
    rw [hb] at h1
    exact ⟨h1, h0⟩
  · exact (h (ha.trans hb.symm)).elim

/-- The ordered two-open representative of an overlap form. -/
def twoOpenCochain (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    cechObj curveToK genericCurveAffineCover.open_ 3 1 := fun (alpha : Fin 2 → Fin 2) ↦
  if h : alpha 0 = alpha 1 then 0 else
    if alpha 0 = 0 then deRhamSecRes curveToK (twoOpen_inter_le alpha h) 3 theta
    else -(deRhamSecRes curveToK (twoOpen_inter_le alpha h) 3 theta)

/-- The overlap cochain is alternating. -/
theorem twoOpenCochain_isAlt
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    IsAltCech curveToK genericCurveAffineCover.open_ (twoOpenCochain theta) := by
  constructor
  · intro alpha h
    change Fin 2 → Fin 2 at alpha
    have ha : alpha 0 = alpha 1 := by
      by_contra hn
      apply h
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    simp only [twoOpenCochain, ha, dite_eq_left]
  · intro alpha sigma
    change Fin 2 → Fin 2 at alpha
    have hs : sigma = 1 ∨ sigma = Equiv.swap 0 1 := by
      have : ∀ s : Equiv.Perm (Fin 2), s = 1 ∨ s = Equiv.swap 0 1 := by decide
      exact this sigma
    rcases hs with rfl | rfl
    · change twoOpenCochain theta alpha =
        (1 : ℤ) • deRhamSecRes curveToK (le_refl _) 3 (twoOpenCochain theta alpha)
      rw [one_zsmul]
      exact (LinearMap.congr_fun (deRhamSecRes_id curveToK _ 3) _).symm
    · have ha : alpha 0 = 0 ∨ alpha 0 = 1 := by omega
      have hb : alpha 1 = 0 ∨ alpha 1 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb
      all_goals
        have he : alpha = ![alpha 0, alpha 1] := by
          funext i
          fin_cases i <;> rfl
        rw [ha, hb] at he
        subst alpha
      · change (0 : deRhamSec curveToK _ 3) =
          (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) • deRhamSecRes curveToK _ 3 0
        rw [map_zero, smul_zero]
      · change -(deRhamSecRes curveToK _ 3 theta) =
          (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) •
            deRhamSecRes curveToK _ 3 (deRhamSecRes curveToK _ 3 theta)
        rw [deRhamSecRes_comp_apply]
        simp only [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide),
          Units.val_neg, Units.val_one, neg_one_zsmul]
      · change deRhamSecRes curveToK _ 3 theta =
          (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) •
            deRhamSecRes curveToK _ 3 (-(deRhamSecRes curveToK _ 3 theta))
        rw [map_neg, deRhamSecRes_comp_apply]
        simp only [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide),
          Units.val_neg, Units.val_one, neg_one_zsmul, neg_neg]
      · change (0 : deRhamSec curveToK _ 3) =
          (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) • deRhamSecRes curveToK _ 3 0
        rw [map_zero, smul_zero]

/-- The normalized two-open representative is automatically a Čech cocycle. -/
def twoOpenAltCochain (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    cechAltSubmodule curveToK genericCurveAffineCover.open_ 3 1 :=
  ⟨twoOpenCochain theta, twoOpenCochain_isAlt theta⟩

/-- A three-form Čech coboundary is a total boundary because four-forms vanish. -/
theorem pureCurve_boundary (V : FinAffineCover genericCurveScheme)
    (b : cechObj curveToK V.open_ 3 0) :
    (cechDeRhamBicomplex curveToK V).totD 3
      ((cechDeRhamBicomplex curveToK V).twoStep 2 0 (-b)) =
        (cechDeRhamBicomplex curveToK V).twoStep 3
          (cechDiff curveToK V.open_ 3 0 b) 0 := by
  funext p q h
  have hd : p + q = 4 := h.down
  have hp : p ≤ 4 := by omega
  have hq : q ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> try omega
  · change (0 : cechObj curveToK V.open_ 0 4) +
      (1 : ℤ) • cechDiff curveToK V.open_ 0 3 0 = 0
    simp only [map_zero, smul_zero, zero_add]
  · change cechDeRhamDH curveToK V 0 3 0 +
      (-1 : ℤ) ^ 1 • cechDiff curveToK V.open_ 1 2 0 = 0
    simp only [map_zero, smul_zero, zero_add]
  · change cechDeRhamDH curveToK V 1 2 0 +
      (-1 : ℤ) ^ 2 • cechDiff curveToK V.open_ 2 1 0 = 0
    simp only [map_zero, smul_zero, zero_add]
  · change cechDeRhamDH curveToK V 2 1 0 +
      (-1 : ℤ) ^ 3 • cechDiff curveToK V.open_ 3 0 ((-1 : ℤ) ^ 2 • (-b)) = _
    simp only [map_zero, zero_add, neg_one_sq, one_zsmul, map_neg]
    norm_num
    rfl
  · funext alpha
    exact (curveAffine_deRham_four_eq_zero
      (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _).trans
        (curveAffine_deRham_four_eq_zero
          (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _).symm

/-- Pure total classes identify three-form cocycles differing by a Čech coboundary. -/
theorem curvePureThreeClassOn_eq_of_coboundary (V : FinAffineCover genericCurveScheme)
    (c d : cechObj curveToK V.open_ 3 1)
    (hc : cechDiff curveToK V.open_ 3 1 c = 0)
    (hd : cechDiff curveToK V.open_ 3 1 d = 0)
    (b : cechObj curveToK V.open_ 3 0)
    (h : c - d = cechDiff curveToK V.open_ 3 0 b) :
    curvePureThreeClassOn V c hc = curvePureThreeClassOn V d hd := by
  apply congrArg (H_dR_equiv curveToK hCurve V 4)
  apply ((cechDeRhamComplex curveToK V).mkH_eq_mkH_iff 4 _ _ _ _).mpr
  apply ((cechDeRhamComplex curveToK V).mem_boundaries_succ_iff 3 _).mpr
  refine ⟨(cechDeRhamBicomplex curveToK V).twoStep 2 0 (-b), ?_⟩
  refine (pureCurve_boundary V b).trans ?_
  rw [← h]
  funext p q hpq
  have hn : p + q = 4 := hpq.down
  cases q with
  | zero =>
    have hp : p = 4 := by omega
    subst p
    funext alpha
    exact (curveAffine_deRham_four_eq_zero
      (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _).trans
        (curveAffine_deRham_four_eq_zero
          (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _).symm
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 3 := by omega
      subst p
      rfl
    | succ q =>
      change (0 : cechObj curveToK V.open_ p (q + 2)) = 0 - 0
      exact (sub_self _).symm

/-- The two affine splitting cochains, indexed by the original curve charts. -/
def liftSplitting {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) (s : Fin 2) :
    cechObj curveToK (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s) 3 0 := by
  refine Fin.cases L.b₀ (fun j ↦ ?_) s
  exact Fin.cases L.binf (fun k ↦ Fin.elim0 k) j

/-- Each splitting has the original three-form cocycle as its Čech differential. -/
theorem liftSplitting_diff {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) (s : Fin 2) :
    cechDiff curveToK (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s) 3 0
      (liftSplitting L s) = cechRes curveToK (fun _ ↦ inf_le_left) 3 1 c := by
  fin_cases s
  · exact L.hb₀
  · exact L.hbinf

/-- Evaluate a splitting after restriction to any open contained in its chart. -/
def liftValue {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) (s : Fin 2)
    (i : Fin V.m) {T : genericCurveScheme.Opens} (hi : T ≤ V.open_ i)
    (hs : T ≤ QcrCurveIncidence.genericCurveOpen s) : deRhamSec curveToK T 3 :=
  deRhamSecRes curveToK (le_iInf fun _ ↦ le_inf hi hs) 3
    (liftSplitting L s (fun _ ↦ i))

/-- Splitting evaluations commute with further restriction. -/
theorem liftValue_res {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) (s : Fin 2)
    (i : Fin V.m) {T T' : genericCurveScheme.Opens} (h : T' ≤ T)
    (hi : T ≤ V.open_ i) (hs : T ≤ QcrCurveIncidence.genericCurveOpen s) :
    deRhamSecRes curveToK h 3 (liftValue L s i hi hs) =
      liftValue L s i (h.trans hi) (h.trans hs) :=
  deRhamSecRes_comp_apply curveToK _ _ 3 _

/-- The difference of two splitting values is the restricted original cocycle. -/
theorem liftValue_difference {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) (s : Fin 2)
    (alpha : Fin 2 → Fin V.m) {T : genericCurveScheme.Opens}
    (hi : T ≤ V.inter alpha) (hs : T ≤ QcrCurveIncidence.genericCurveOpen s) :
    liftValue L s (alpha 1) (hi.trans (opensInter_le V.open_ alpha 1)) hs -
      liftValue L s (alpha 0) (hi.trans (opensInter_le V.open_ alpha 0)) hs =
        deRhamSecRes curveToK hi 3 (c alpha) := by
  have hT : T ≤ opensInter
      (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s) alpha :=
    le_iInf fun k ↦ le_inf (hi.trans (opensInter_le V.open_ alpha k)) hs
  have h := congrArg (deRhamSecRes curveToK hT 3)
    (congrFun (liftSplitting_diff L s) alpha)
  change deRhamSecRes curveToK hT 3
    (∑ k : Fin 2, (-1 : ℤ) ^ k.val • deRhamSecRes curveToK _ 3
      (liftSplitting L s (alpha ∘ k.succAbove))) = _ at h
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul, map_add, map_neg, deRhamSecRes_comp_apply] at h
  have h0 : alpha ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 ↦ alpha 1 := by
    funext i
    exact congrArg alpha (by fin_cases i; rfl)
  have h1 : alpha ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 ↦ alpha 0 := by
    funext i
    exact congrArg alpha (by fin_cases i; rfl)
  change deRhamSecRes curveToK _ 3 (liftSplitting L s (alpha ∘ (0 : Fin 2).succAbove)) +
      -(deRhamSecRes curveToK _ 3 (liftSplitting L s (alpha ∘ (1 : Fin 2).succAbove))) =
        deRhamSecRes curveToK hT 3 (deRhamSecRes curveToK _ 3 (c alpha)) at h
  rw [deRhamSecRes_comp_apply] at h
  have e0 := deRhamSecRes_cech_congr curveToK
    (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s)
    (liftSplitting L s) h0
    (hT.trans (opensInter_le_face
      (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s) alpha 0))
    (le_iInf fun _ ↦ le_inf (hi.trans (opensInter_le V.open_ alpha 1)) hs)
  have e1 := deRhamSecRes_cech_congr curveToK
    (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s)
    (liftSplitting L s) h1
    (hT.trans (opensInter_le_face
      (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s) alpha 1))
    (le_iInf fun _ ↦ le_inf (hi.trans (opensInter_le V.open_ alpha 0)) hs)
  convert! (congrArg₂ (fun x y ↦ x + -y) e0.symm e1.symm).trans h using 1
  simp only [liftValue, sub_eq_add_neg]
  rfl

/-- On the overlap, changing the affine splitting subtracts the overlap form. -/
theorem liftValue_switch {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c)
    (i : Fin V.m) {T : genericCurveScheme.Opens} (hi : T ≤ V.open_ i)
    (h0 : T ≤ curveOpen0) (h1 : T ≤ curveOpen1) :
    liftValue L 0 i hi h0 - liftValue L 1 i hi h1 =
      deRhamSecRes curveToK (le_inf h0 h1) 3 L.θ₀inf := by
  have hT : T ≤ opensInter (fun j ↦ V.open_ j ⊓ (curveOpen0 ⊓ curveOpen1))
      (fun _ : Fin 1 ↦ i) := le_iInf fun _ ↦ le_inf hi (le_inf h0 h1)
  have h := congrArg (deRhamSecRes curveToK hT 3)
    (congrFun L.hθ (fun _ ↦ i))
  change deRhamSecRes curveToK hT 3 (deRhamSecRes curveToK _ 3 L.θ₀inf) =
    deRhamSecRes curveToK hT 3
      (deRhamSecRes curveToK _ 3 (L.b₀ (fun _ ↦ i)) -
        deRhamSecRes curveToK _ 3 (L.binf (fun _ ↦ i))) at h
  rw [map_sub, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply,
    deRhamSecRes_comp_apply] at h
  exact h.symm

/-- Choose the splitting on the two-open chart containing each refined open. -/
def chosenSplitting {V : FinAffineCover genericCurveScheme}
    (rho : Refinement genericCurveAffineCover V) {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) :
    cechObj curveToK V.open_ 3 0 := fun alpha ↦
  liftValue L (rho.index (alpha 0)) (alpha 0) (opensInter_le V.open_ alpha 0)
    ((opensInter_le V.open_ alpha 0).trans (rho.le_open (alpha 0)))

/-- The chosen splitting differential is the difference of its restricted values. -/
theorem chosenSplitting_diff {V : FinAffineCover genericCurveScheme}
    (rho : Refinement genericCurveAffineCover V) {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c)
    (alpha : Fin 2 → Fin V.m) :
    cechDiff curveToK V.open_ 3 0 (chosenSplitting rho L) alpha =
      liftValue L (rho.index (alpha 1)) (alpha 1) (opensInter_le V.open_ alpha 1)
        ((opensInter_le V.open_ alpha 1).trans (rho.le_open (alpha 1))) -
      liftValue L (rho.index (alpha 0)) (alpha 0) (opensInter_le V.open_ alpha 0)
        ((opensInter_le V.open_ alpha 0).trans (rho.le_open (alpha 0))) := by
  change (∑ k : Fin 2, (-1 : ℤ) ^ k.val • deRhamSecRes curveToK _ 3
    (chosenSplitting rho L (alpha ∘ k.succAbove))) = _
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul]
  change deRhamSecRes curveToK _ 3 (liftValue L (rho.index (alpha 1)) (alpha 1) _ _) +
    -(deRhamSecRes curveToK _ 3 (liftValue L (rho.index (alpha 0)) (alpha 0) _ _)) = _
  rw [sub_eq_add_neg]
  exact congrArg₂ (fun x y ↦ x + -y)
    (deRhamSecRes_comp_apply curveToK _ _ 3 _)
    (deRhamSecRes_comp_apply curveToK _ _ 3 _)

/-- Equal chart indices give a zero overlap value. -/
theorem twoOpenCochain_res_same
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3)
    (alpha : Fin 2 → Fin 2) {T : genericCurveScheme.Opens}
    (h : T ≤ genericCurveAffineCover.inter alpha) (he : alpha 0 = alpha 1) :
    deRhamSecRes curveToK h 3 (twoOpenCochain theta alpha) = 0 := by
  have hz : twoOpenCochain theta alpha = 0 := dite_eq_left he
  exact (congrArg (deRhamSecRes curveToK h 3) hz).trans (map_zero _)

/-- The ordered overlap has positive residue sign. -/
theorem twoOpenCochain_res_zero_one
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3)
    (alpha : Fin 2 → Fin 2) {T : genericCurveScheme.Opens}
    (h : T ≤ genericCurveAffineCover.inter alpha)
    (ha : alpha 0 = 0) (hb : alpha 1 = 1) (hT : T ≤ curveOpen0 ⊓ curveOpen1) :
    deRhamSecRes curveToK h 3 (twoOpenCochain theta alpha) =
      deRhamSecRes curveToK hT 3 theta := by
  have he : alpha = ![0, 1] := by funext i; fin_cases i <;> assumption
  subst alpha
  exact deRhamSecRes_comp_apply curveToK _ _ 3 theta

/-- Reversing the ordered overlap reverses its residue sign. -/
theorem twoOpenCochain_res_one_zero
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3)
    (alpha : Fin 2 → Fin 2) {T : genericCurveScheme.Opens}
    (h : T ≤ genericCurveAffineCover.inter alpha)
    (ha : alpha 0 = 1) (hb : alpha 1 = 0) (hT : T ≤ curveOpen0 ⊓ curveOpen1) :
    deRhamSecRes curveToK h 3 (twoOpenCochain theta alpha) =
      -(deRhamSecRes curveToK hT 3 theta) := by
  have he : alpha = ![1, 0] := by funext i; fin_cases i <;> assumption
  subst alpha
  change deRhamSecRes curveToK h 3 (-(deRhamSecRes curveToK _ 3 theta)) = _
  rw [map_neg]
  exact congrArg Neg.neg (deRhamSecRes_comp_apply curveToK _ _ 3 theta)

/-- The chart index of a splitting value may be transported along an equality. -/
theorem liftValue_chart {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) {s t : Fin 2}
    (hst : s = t) (i : Fin V.m) {T : genericCurveScheme.Opens} (hi : T ≤ V.open_ i)
    (hs : T ≤ QcrCurveIncidence.genericCurveOpen s)
    (ht : T ≤ QcrCurveIncidence.genericCurveOpen t) :
    liftValue L s i hi hs = liftValue L t i hi ht := by
  subst t
  rfl

/-- The original cocycle and the refined overlap cocycle differ by a coboundary. -/
theorem chosenSplitting_coboundary {V : FinAffineCover genericCurveScheme}
    (rho : Refinement genericCurveAffineCover V) {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) :
    c - rho.cochainMap 3 1 (twoOpenCochain L.θ₀inf) =
      cechDiff curveToK V.open_ 3 0 (chosenSplitting rho L) := by
  funext alpha
  have hd := chosenSplitting_diff rho L alpha
  have hs0 : V.inter alpha ≤ QcrCurveIncidence.genericCurveOpen (rho.index (alpha 0)) :=
    (opensInter_le V.open_ alpha 0).trans (rho.le_open (alpha 0))
  have hs1 : V.inter alpha ≤ QcrCurveIncidence.genericCurveOpen (rho.index (alpha 1)) :=
    (opensInter_le V.open_ alpha 1).trans (rho.le_open (alpha 1))
  have ha : rho.index (alpha 0) = (0 : Fin 2) ∨ rho.index (alpha 0) = (1 : Fin 2) :=
    (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) _
  have hb : rho.index (alpha 1) = (0 : Fin 2) ∨ rho.index (alpha 1) = (1 : Fin 2) :=
    (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) _
  change c alpha - deRhamSecRes curveToK (rho.inter_le alpha) 3
    (twoOpenCochain L.θ₀inf (rho.index ∘ alpha)) = _
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have h0 : V.inter alpha ≤ curveOpen0 := by simpa only [ha] using hs0
    have d := liftValue_difference L 0 alpha le_rfl h0
    rw [deRhamSecRes_id] at d
    have e0 := liftValue_chart L ha (alpha 0) (opensInter_le V.open_ alpha 0) hs0 h0
    have e1 := liftValue_chart L hb (alpha 1) (opensInter_le V.open_ alpha 1) hs1 h0
    rw [e0, e1] at hd
    have he := twoOpenCochain_res_same L.θ₀inf (rho.index ∘ alpha)
      (rho.inter_le alpha) (ha.trans hb.symm)
    refine (congrArg (fun x : deRhamSec curveToK (V.inter alpha) 3 ↦ c alpha - x)
      he).trans ?_
    exact (sub_zero _).trans (d.symm.trans hd.symm)
  · have h0 : V.inter alpha ≤ curveOpen0 := by simpa only [ha] using hs0
    have h1 : V.inter alpha ≤ curveOpen1 := by simpa only [hb] using hs1
    have d := liftValue_difference L 0 alpha le_rfl h0
    rw [deRhamSecRes_id] at d
    have e0 := liftValue_chart L ha (alpha 0) (opensInter_le V.open_ alpha 0) hs0 h0
    have e1 := liftValue_chart L hb (alpha 1) (opensInter_le V.open_ alpha 1) hs1 h1
    rw [e0, e1] at hd
    have sw := liftValue_switch L (alpha 1) (opensInter_le V.open_ alpha 1) h0 h1
    have he := twoOpenCochain_res_zero_one L.θ₀inf (rho.index ∘ alpha)
      (rho.inter_le alpha) ha hb (le_inf h0 h1)
    refine (congrArg (fun x : deRhamSec curveToK (V.inter alpha) 3 ↦ c alpha - x)
      he).trans ?_
    refine (congrArg₂ (fun x y ↦ x - y) d.symm sw.symm).trans ?_
    refine Eq.trans ?_ hd.symm
    abel
  · have h1 : V.inter alpha ≤ curveOpen1 := by simpa only [ha] using hs0
    have h0 : V.inter alpha ≤ curveOpen0 := by simpa only [hb] using hs1
    have d := liftValue_difference L 1 alpha le_rfl h1
    rw [deRhamSecRes_id] at d
    have e0 := liftValue_chart L ha (alpha 0) (opensInter_le V.open_ alpha 0) hs0 h1
    have e1 := liftValue_chart L hb (alpha 1) (opensInter_le V.open_ alpha 1) hs1 h0
    rw [e0, e1] at hd
    have sw := liftValue_switch L (alpha 1) (opensInter_le V.open_ alpha 1) h0 h1
    have he := twoOpenCochain_res_one_zero L.θ₀inf (rho.index ∘ alpha)
      (rho.inter_le alpha) ha hb (le_inf h0 h1)
    refine (congrArg (fun x : deRhamSec curveToK (V.inter alpha) 3 ↦ c alpha - x)
      he).trans ?_
    refine (congrArg₂ (fun x y ↦ x - -y) d.symm sw.symm).trans ?_
    refine Eq.trans ?_ hd.symm
    abel
  · have h1 : V.inter alpha ≤ curveOpen1 := by simpa only [ha] using hs0
    have d := liftValue_difference L 1 alpha le_rfl h1
    rw [deRhamSecRes_id] at d
    have e0 := liftValue_chart L ha (alpha 0) (opensInter_le V.open_ alpha 0) hs0 h1
    have e1 := liftValue_chart L hb (alpha 1) (opensInter_le V.open_ alpha 1) hs1 h1
    rw [e0, e1] at hd
    have he := twoOpenCochain_res_same L.θ₀inf (rho.index ∘ alpha)
      (rho.inter_le alpha) (ha.trans hb.symm)
    refine (congrArg (fun x : deRhamSec curveToK (V.inter alpha) 3 ↦ c alpha - x)
      he).trans ?_
    exact (sub_zero _).trans (d.symm.trans hd.symm)

/-- A normalized overlap cochain has the residue of its original overlap form. -/
theorem twoOpenCochain_lift_residue
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3)
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_ 3
      (twoOpenCochain theta)) :
    concreteCurveResidue.residue L.θ₀inf = concreteCurveResidue.residue theta := by
  let : NeZero genericCurveAffineCover.m := ⟨by decide⟩
  have hi : curveOpen0 ⊓ curveOpen1 ≤ genericCurveAffineCover.inter ![0, 1] := by
    refine le_iInf fun i ↦ ?_
    fin_cases i
    · exact inf_le_left
    · exact inf_le_right
  have d0 := liftValue_difference L 1 ![0, 1] hi inf_le_right
  have et := twoOpenCochain_res_zero_one theta ![0, 1] hi rfl rfl le_rfl
  have d : liftValue L 1 1 inf_le_right inf_le_right -
      liftValue L 1 0 inf_le_left inf_le_right = theta :=
    d0.trans (et.trans (LinearMap.congr_fun (deRhamSecRes_id curveToK _ 3) theta))
  have sw : liftValue L 0 0 inf_le_left inf_le_left -
      liftValue L 1 0 inf_le_left inf_le_right = L.θ₀inf :=
    (liftValue_switch L 0 inf_le_left inf_le_left inf_le_right).trans
      (LinearMap.congr_fun (deRhamSecRes_id curveToK _ 3) L.θ₀inf)
  have h0 : concreteCurveResidue.residue (liftValue L 0 0 inf_le_left inf_le_left) = 0 :=
    (congrArg concreteCurveResidue.residue
      (liftValue_res L 0 0 inf_le_left le_rfl le_rfl)).symm.trans
        (concreteCurveResidue.regular₀ _)
  have h1 : concreteCurveResidue.residue (liftValue L 1 1 inf_le_right inf_le_right) = 0 :=
    (congrArg concreteCurveResidue.residue
      (liftValue_res L 1 1 inf_le_right le_rfl le_rfl)).symm.trans
        (concreteCurveResidue.regularInf _)
  calc
    _ = concreteCurveResidue.residue
        (liftValue L 0 0 inf_le_left inf_le_left -
          liftValue L 1 0 inf_le_left inf_le_right) :=
      congrArg concreteCurveResidue.residue sw.symm
    _ = -(concreteCurveResidue.residue (liftValue L 1 0 inf_le_left inf_le_right)) := by
      exact (map_sub concreteCurveResidue.residue _ _).trans
        ((congrArg (fun x ↦ x - concreteCurveResidue.residue
          (liftValue L 1 0 inf_le_left inf_le_right)) h0).trans (zero_sub _))
    _ = concreteCurveResidue.residue
        (liftValue L 1 1 inf_le_right inf_le_right -
          liftValue L 1 0 inf_le_left inf_le_right) := by
      exact ((map_sub concreteCurveResidue.residue _ _).trans
        ((congrArg (fun x ↦ x - concreteCurveResidue.residue
          (liftValue L 1 0 inf_le_left inf_le_right)) h1).trans (zero_sub _))).symm
    _ = _ := congrArg concreteCurveResidue.residue d

/-- Inclusion of a pure alternating cocycle preserves its total class and trace. -/
theorem curveTrace_dR_pure_alt
    (c : cechAltSubmodule curveToK genericCurveAffineCover.open_ 3 1) :
    curveTrace_dR (curvePureThreeClassOn genericCurveAffineCover c.val
      (twoOpenAltOne_closed 3 c)) =
        curveTraceClass genericCurveAffineCover (twoOpenAltOneClass 3 c) := by
  let B := cechAltBicomplex curveToK genericCurveAffineCover
  let z := B.twoStep 3 c 0
  have hz : (cechAltComplex curveToK genericCurveAffineCover).d 4 z = 0 :=
    B.twoStep_closed 3 c 0 (Subtype.ext (twoOpenAltOne_closed 3 c))
      (Subtype.ext ((curveThreeCochain_closed_on genericCurveAffineCover c.val).trans
        (map_zero _).symm)) (map_zero _)
  have he : curvePureThreeClassOn genericCurveAffineCover c.val (twoOpenAltOne_closed 3 c) =
      H_dR_equiv curveToK hCurve genericCurveAffineCover 4
        ((cechAltIncl curveToK genericCurveAffineCover).mapH 4
          ((cechAltComplex curveToK genericCurveAffineCover).mkH 4 z hz)) := by
    apply congrArg (H_dR_equiv curveToK hCurve genericCurveAffineCover 4)
    apply congrArg ((cechDeRhamComplex curveToK genericCurveAffineCover).boundariesInCycles 4).mkQ
    apply Subtype.ext
    funext p q hpq
    have hn : p + q = 4 := hpq.down
    cases q with
    | zero =>
      have hp : p = 4 := by omega
      subst p
      rfl
    | succ q =>
      cases q with
      | zero =>
        have hp : p = 3 := by omega
        subst p
        rfl
      | succ q => rfl
  exact (congrArg curveTrace_dR he).trans (curveTrace_dR_mkH z hz)

/-- The direct trace of the normalized pure overlap class is its affine residue class. -/
theorem curveTrace_dR_twoOpenCochain
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    curveTrace_dR (curvePureThreeClassOn genericCurveAffineCover (twoOpenCochain theta)
      (twoOpenAltOne_closed 3 (twoOpenAltCochain theta))) =
        embedP (concreteCurveResidue.residue theta) := by
  let L := Classical.choice (exists_twoOpen_overlap_form curveToK
    curveOpen0_isAffine curveOpen1_isAffine genericCurveAffineCover.open_
    genericCurveAffineCover.isAffine genericCurveAffineCover.covers 3 (twoOpenCochain theta)
    (twoOpenAltOne_closed 3 (twoOpenAltCochain theta)))
  exact (curveTrace_dR_pure_alt (twoOpenAltCochain theta)).trans
    ((curveTraceClass_mkH genericCurveAffineCover (twoOpenCochain theta)
      (twoOpenAltOne_closed 3 (twoOpenAltCochain theta)) L).trans
        (congrArg embedP (twoOpenCochain_lift_residue theta L)))

/-- The pure class on a refined cover equals its two-open overlap representative. -/
theorem curvePureThreeClassOn_eq_twoOpen {V : FinAffineCover genericCurveScheme}
    (rho : Refinement genericCurveAffineCover V) (c : cechObj curveToK V.open_ 3 1)
    (hc : cechDiff curveToK V.open_ 3 1 c = 0)
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) :
    curvePureThreeClassOn V c hc =
      curvePureThreeClassOn genericCurveAffineCover (twoOpenCochain L.θ₀inf)
        (twoOpenAltOne_closed 3 (twoOpenAltCochain L.θ₀inf)) := by
  have ht : cechDiff curveToK genericCurveAffineCover.open_ 3 1
      (twoOpenCochain L.θ₀inf) = 0 := twoOpenAltOne_closed 3 (twoOpenAltCochain L.θ₀inf)
  exact (curvePureThreeClassOn_eq_of_coboundary V c
    (rho.cochainMap 3 1 (twoOpenCochain L.θ₀inf)) hc
    (by
      exact (rho.cochainMap_diff 3 1 _).trans
        ((congrArg (rho.cochainMap 3 2) ht).trans (map_zero _))) (chosenSplitting rho L)
    (chosenSplitting_coboundary rho L)).trans
      (curvePureThreeClassOn_refinement rho (twoOpenCochain L.θ₀inf) ht)

/-- The unconditional direct curve trace evaluates the actual pulled-back frame. -/
theorem curveTrace_dR_pullbackGamma (a : Fin 33) :
    curveTrace_dR (curveFrameClass a) = embedP (concreteTraceForm a) := by
  have he := curvePureThreeClassOn_eq_twoOpen curveJacobianRefinement (pullbackGamma a)
    (pullbackGamma_closed a) (pullbackGammaClosedTwoOpenLift a).toTwoOpenLift
  exact (congrArg curveTrace_dR he).trans
    ((curveTrace_dR_twoOpenCochain (pullbackGammaClosedTwoOpenLift a).θ₀inf).trans
      (pullbackGammaClosedTwoOpenLift_residue a))

/-- The direct curve trace detects exactly the nonzero concrete trace classes. -/
theorem curveTrace_dR_curveFrameClass_ne_zero_iff (a : Fin 33) :
    curveTrace_dR (curveFrameClass a) ≠ 0 ↔ concreteTraceFormClass a ≠ 0 := by
  rw [curveTrace_dR_pullbackGamma]
  exact embedP_concreteTraceForm_ne_zero_iff a

/-- A nonzero trace form class already detects a nonzero total curve class. -/
theorem curveFrameClass_ne_zero (a : Fin 33) (ha : concreteTraceFormClass a ≠ 0) :
    curveFrameClass a ≠ 0 := by
  intro hz
  exact ((curveTrace_dR_curveFrameClass_ne_zero_iff a).mpr ha)
    ((congrArg curveTrace_dR hz).trans (map_zero _))

/-- Multiplication by a unit does not change whether a concrete trace class vanishes. -/
theorem unit_smul_embedP_concreteTraceForm_ne_zero_iff (c : GenericFieldˣ) (a : Fin 33) :
    (c : GenericField) • embedP (concreteTraceForm a) ≠ 0 ↔
      concreteTraceFormClass a ≠ 0 := by
  rw [smul_ne_zero_iff]
  exact (and_iff_right c.ne_zero).trans (embedP_concreteTraceForm_ne_zero_iff a)

/-- The frame cup evaluation needed for extraction, with a unit normalization.
This is the global trace comparison to be supplied by the geometric Gysin construction. -/
structure FrameTraceBinding
    (tauX : H_dR sX hX 8 →ₗ[GenericField] GenericField)
    (alphaFrame : Fin 33 → H_dR sX hX 4)
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6) where
  normalization : GenericFieldˣ
  eval_cup : ∀ a : Fin 33,
    kunnethPushforward ambientProductData hP hX hAmbient 2 8 tauX
      (H_dR_cup sAmbientXL hAmbient 6 4
        (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL)
          rfl hAmbient hUC 6 gammaSupp)
        (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 (alphaFrame a))) =
      (normalization : GenericField) • embedP (concreteTraceForm a)

/-- Frame evaluations alone give the supported character eigenvector; a supported
residue functional on all degree-ten classes is unnecessary for this implication. -/
theorem exists_nonzero_supported_chi_eigenvector_of_frameTraceBinding
    (tauX : H_dR sX hX 8 →ₗ[GenericField] GenericField)
    (htau : ∀ (g : Symmetry.H) (x : H_dR sX hX 8),
      tauX (QcrHypersurfaceBridge.H_X_Rep 8 g x) = tauX x)
    (alphaFrame : Fin 33 → H_dR sX hX 4)
    (halpha : ∀ a : Fin 33, alphaFrame a ∈ H4XChi)
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (binding : FrameTraceBinding tauX alphaFrame gammaSupp)
    (hnonzero : ∃ a : Fin 33, concreteTraceFormClass a ≠ 0) :
    ∃ beta : H_dR sX hX 4, beta ≠ 0 ∧ beta ∈ H4XChi ∧
      H_dR_pullback jXOpen_comp_sX hXOpen hX 4 beta = 0 := by
  obtain ⟨a, ha⟩ := hnonzero
  obtain ⟨beta, hbeta, hproj, hvan, _⟩ :=
    exists_nonzero_supported_eigenvector_of_trace_ne_zero
      (K := GenericField) (sP := sP) (sX := sX) (sM := sAmbientXL)
      (sU := QcrHypersurfaceBridge.sXOpen)
      (sMU := ambientDivisorComplement.ι ≫ sAmbientXL)
      ambientProductData ambientOpenProductData ambientOpenProductHom rfl
      hP hX hAmbient hXOpen hAmbientDivisorComplement 2 4 4 8 rfl tauX
      (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL)
        rfl hAmbient hUC 6 gammaSupp) (alphaFrame a)
      (curveSupportedClass_restrict_UG_eq_zero gammaSupp)
      ((binding.normalization : GenericField) • embedP (concreteTraceForm a))
      (by
        simp only [H_dR_cast_refl, LinearEquiv.refl_apply]
        convert! binding.eval_cup a using 1)
      ((unit_smul_embedP_concreteTraceForm_ne_zero_iff binding.normalization a).mpr ha)
      QcrHypersurfaceBridge.projH4Chi QcrHypersurfaceBridge.projH4Chi_idempotent
      QcrHypersurfaceBridge.projH4Chi_supported
      (fun beta ↦ by
        simp only [H_dR_cast_refl, LinearEquiv.refl_apply]
        change tracePairing tauX (alphaFrame a) beta =
          tracePairing tauX (alphaFrame a) (QcrHypersurfaceBridge.projH4Chi beta)
        exact (tracePairing_projH4Chi tauX htau (alphaFrame a) (halpha a) beta).symm)
  exact ⟨beta, hbeta, ⟨beta, hproj⟩, hvan⟩

/-- Conditional final extraction for the actual hypersurface trace, whose symmetry
invariance is already verified upstream. The geometric frame binding remains explicit. -/
theorem exists_nonzero_supported_chi_eigenvector
    (alphaFrame : Fin 33 → H_dR sX hX 4)
    (halpha : ∀ a : Fin 33, alphaFrame a ∈ H4XChi)
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (binding : FrameTraceBinding QcrHypersurfaceBridge.traceX alphaFrame gammaSupp)
    (hnonzero : ∃ a : Fin 33, concreteTraceFormClass a ≠ 0) :
    ∃ beta : H_dR sX hX 4, beta ≠ 0 ∧ beta ∈ H4XChi ∧
      H_dR_pullback jXOpen_comp_sX hXOpen hX 4 beta = 0 :=
  exists_nonzero_supported_chi_eigenvector_of_frameTraceBinding
    QcrHypersurfaceBridge.traceX QcrHypersurfaceFinal.traceX_H_invariant
    alphaFrame halpha gammaSupp binding hnonzero

end QcrGysinBindingFinal

end

end
