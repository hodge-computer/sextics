import Proposal.QcrGysinBTGlobalOuterNormal
import Proposal.QcrGysinBTMatrixUnionDet
import Proposal.QcrGysinBTGlobalOuterRowCup
import Proposal.QcrGysinBTGlobalOuterMV
import Proposal.QcrGysinBTOverlapDivisorBridge

/-!
# Determinant descent and intersection normal data

The ordered fraction realization agrees with the frozen inverse coefficient
roof, discharging ambient matrix invariance. The curve and vertex records use
`IntersectionNormalData`; their strict MV squares and positive chart units are
unconditional. The supported construction agrees with `globalGysinFromData`
on every coherent record.

An extension to arbitrary opens, the global right-wedge record, and the
four-normal overlap chart comparison are not established in this module.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrTraceFormInstance
open QcrTraceForm QcrGysinBT
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterNormal
open QcrGysinBTCurveCoverMV
open QcrGysinBTGlobalCurveGysinBridge QcrGysinBTGlobalCurveGysinCoherent
open QcrGysinBTGlobalCurveGysinQuasiIso QcrGysinBTCoherentRow
open QcrGysinBTMonicFractions QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTCoherentRowSeal
open QcrGysinBTHodge
open QcrGysinBTGlobalOuterRoof QcrGysinBTGlobalOuterFiber
open QcrGysinBTGlobalOuterSupport QcrGysinBTGlobalOuterPrism
open scoped BigOperators

namespace QcrGysinBTGlobalNormalInst

attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap
attribute [local irreducible] coefficientCoverEquiv principalToCoherentTwo

@[instance_reducible] private def formsGroup {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommGroup (deRhamModule K A p) := inferInstance

@[instance_reducible] private def formsMonoid {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommMonoid (deRhamModule K A p) :=
  (formsGroup (K := K) (A := A) p).toAddCommMonoid

@[instance_reducible] private def formsModule {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : Module K (deRhamModule K A p) := inferInstance

attribute [local instance 2000] formsGroup formsMonoid formsModule

@[instance_reducible] private def cohomologyGroup {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommGroup (C.H n) := inferInstance

@[instance_reducible] private def cohomologyMonoid {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommMonoid (C.H n) :=
  (cohomologyGroup C n).toAddCommMonoid

@[instance_reducible] private def cohomologyModule {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : Module K (C.H n) := inferInstance

@[instance_reducible] private def totalGroup {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : AddCommGroup (C.totObj n) := inferInstance

@[instance_reducible] private def totalMonoid {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : AddCommMonoid (C.totObj n) :=
  (totalGroup C n).toAddCommMonoid

@[instance_reducible] private def totalModule {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : Module K (C.totObj n) := inferInstance

attribute [local instance 2000] cohomologyGroup cohomologyMonoid cohomologyModule
  totalGroup totalMonoid totalModule

private theorem linearChoicePos {K A B : Type} [CommRing K]
    [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    {P : Prop} [Decidable P] (F : P → A →ₗ[K] B) (h : P) (x : A) :
    (if hp : P then F hp else 0) x = F h x := by
  rw [dite_eq_left h]

private theorem linearChoiceNeg {K A B : Type} [CommRing K]
    [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    {P : Prop} [Decidable P] (F : P → A →ₗ[K] B) (h : ¬ P) (x : A) :
    (if hp : P then F hp else 0) x = 0 := by
  rw [dite_eq_right h]
  rfl

section Realization

variable {K : Type} [Field K] [CharZero K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) (t : Fin 3 → Sec s W) (p : ℕ)

private def orderedRaw : algCechDeRhamObj K t p 3 →ₗ[K] cechObj s (basicOpenFam s t) p 2 :=
  LinearMap.pi fun γ ↦
    if hγ : StrictMono γ then
      (deRhamMap (localizationToIntersection s hW t
        (OrderEmbedding.ofStrictMono γ hγ)).toAlgHom p).comp
          (LinearMap.proj (OrderEmbedding.ofStrictMono γ hγ))
    else 0

private def orderedTop (g : algCechDeRhamObj K t p 3) :
    cechObj s (basicOpenFam s t) p 2 :=
  ((3 : ℕ).factorial : K) • cechAltProj s (basicOpenFam s t) p 2 (orderedRaw s hW t p g)

private theorem orderedTop_ord (g : algCechDeRhamObj K t p 3)
    (α : Fin 3 ↪o Fin 3) :
    orderedTop s hW t p g α =
      deRhamMap (localizationToIntersection s hW t α).toAlgHom p (g α) := by
  change ((3 : ℕ).factorial : K) • (((3 : ℕ).factorial : K)⁻¹ •
    ∑ τ : Equiv.Perm (Fin 3), (Equiv.Perm.sign τ : ℤ) •
      deRhamSecRes s (le_of_eq (opensInter_comp_perm (basicOpenFam s t) α τ).symm) p
        (orderedRaw s hW t p g (α ∘ τ))) = _
  rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 3)),
    one_smul]
  refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin 3)) ?_ ?_).trans ?_
  · intro τ _ hτ
    have hn : ¬ StrictMono ((α : Fin 3 → Fin 3) ∘ τ) := by
      intro h
      have hm : StrictMono (τ : Fin 3 → Fin 3) :=
        fun _ _ hij ↦ α.lt_iff_lt.mp (h hij)
      have he := ordEmb_fin_self_eq_refl (OrderEmbedding.ofStrictMono τ hm)
      exact hτ (Equiv.ext fun i ↦ congrArg (fun e : Fin 3 ↪o Fin 3 ↦ e i) he)
    have hz : orderedRaw s hW t p g (α ∘ τ) = 0 := by
      unfold orderedRaw
      exact linearChoiceNeg (K := K) (A := algCechDeRhamObj K t p 3)
        (B := deRhamSec s (opensInter (basicOpenFam s t) (α ∘ τ)) p)
        (fun hγ ↦ (deRhamMap (localizationToIntersection s hW t
          (OrderEmbedding.ofStrictMono (α ∘ τ) hγ)).toAlgHom p).comp
            (LinearMap.proj (OrderEmbedding.ofStrictMono (α ∘ τ) hγ))) hn g
    rw [hz, map_zero, smul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim
  · simp only [map_one, Units.val_one, one_zsmul]
    change deRhamSecRes s (le_refl (opensInter (basicOpenFam s t) α)) p
      (orderedRaw s hW t p g α) = _
    rw [deRhamSecRes_id, LinearMap.id_apply]
    exact linearChoicePos (K := K) (A := algCechDeRhamObj K t p 3)
      (B := deRhamSec s (opensInter (basicOpenFam s t) α) p)
      (fun hγ ↦ (deRhamMap (localizationToIntersection s hW t
        (OrderEmbedding.ofStrictMono _ hγ)).toAlgHom p).comp
          (LinearMap.proj (OrderEmbedding.ofStrictMono _ hγ))) α.strictMono g

private theorem orderedTop_restrict (g : algCechDeRhamObj K t p 3) :
    principalCoefficientRestriction s hW t p 2 (orderedTop s hW t p g) = g := by
  funext α
  change deRhamMap (localizationToIntersection s hW t α).symm.toAlgHom p
    (orderedTop s hW t p g α) = g α
  rw [orderedTop_ord]
  exact (formsEquiv (localizationToIntersection s hW t α) p).symm_apply_apply (g α)

private def topLift (ω : deRhamModule K (LocFull (Sec s W) t) p) :
    algCechDeRhamObj K t p 3 :=
  fun α ↦ deRhamMap (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset α by
    rw [ordEmb_fin_self_eq_refl α, ordFinset_refl])) p ω

omit [CharZero K] in
private theorem topLift_eval (ω : deRhamModule K (LocFull (Sec s W) t) p) :
    algCechDeRhamTopEval (K := K) t p (topLift s t p ω) = ω := by
  change deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
    (deRhamMap (locSubMapK (K := K) t _) p ω) = ω
  rw [← deRhamMap_comp_apply]
  have he : (locSubMapK (K := K) t (Finset.subset_univ _)).comp
      (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset (ordRefl 3) by
        rw [ordFinset_refl])) = AlgHom.id K (LocFull (Sec s W) t) := by
    apply AlgHom.ext
    intro a
    change locSubMap t (Finset.subset_univ (ordFinset (ordRefl 3)))
      (locSubMap t (show Finset.univ ⊆ ordFinset (ordRefl 3) by
        rw [ordFinset_refl]) a) = a
    rw [← AlgHom.comp_apply, locSubMap_comp, locSubMap_id]
    rfl
  rw [he, deRhamMap_id, LinearMap.id_apply]

private theorem principalRealization (x : GenFrac (deRhamSec s W p) t) :
    (principalCechToOrdered s hW t p).mapH 2
        (QcrGysinBTMatrixUnionDet.genFracToPrincipalCech s hW t p x) =
      fractionToAlgebraicColumn t p x := by
  apply (fractionToAlgebraicColumn t p).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  obtain ⟨y, rfl⟩ := (coherentFractionEquiv t p).symm.surjective x
  simp only [QcrGysinBTMatrixUnionDet.genFracToPrincipalCech, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  induction y using Submodule.Quotient.induction_on with
  | H ω =>
    unfold KChainMap.mapH
    change coherentQuotient t p (algCechDeRhamTopEval (K := K) t p
        (principalCoefficientRestriction s hW t p 2
          (orderedTop s hW t p (topLift s t p ω)))) =
      (coherentFractionEquiv t p).symm ((localDeRhamSub K (Sec s W) t p).mkQ ω)
    exact congrArg (coherentQuotient t p)
      ((congrArg (algCechDeRhamTopEval (K := K) t p)
        (orderedTop_restrict s hW t p (topLift s t p ω))).trans (topLift_eval s t p ω))

omit [CharZero K] in
private theorem principalComparison (z : (augFixedColumn s (basicOpenFam s t) p W).H 3) :
    (principalCechToOrdered s hW t p).mapH 2
        (((principalUnfix_isQuasiIso s t p).equiv 2)
          (augCoherentEquiv s (basicOpenFam s t) p W z)) =
      ((algebraicToOriginal t).colMap p).mapH 3
        ((principalAugColumnToAlgebraic s hW t p).mapH 3 z) := by
  unfold KChainMap.mapH
  induction z using Submodule.Quotient.induction_on with
  | H z => rfl

variable [X.IsSeparated]

private theorem canonicalPrincipalRealization (x : GenFrac (deRhamSec s W p) t) :
    (principalCechToOrdered s hW t p).mapH 2
        (principalFractionEquivOfQuasiIso s hW t p
          (principalAugColumnToAlgebraic_isQuasiIso s hW t p) x) =
      fractionToAlgebraicColumn t p x := by
  let e := (principalAugColumnToAlgebraic_isQuasiIso s hW t p).equiv 3
  let f := (algebraicToOriginal_isQuasiIso (K := K) t p).equiv 3
  exact (principalComparison s hW t p (e.symm (fractionToNormalizedColumn t p x))).trans
    ((congrArg f (e.apply_symm_apply (fractionToNormalizedColumn t p x))).trans
      (f.apply_symm_apply (fractionToAlgebraicColumn t p x)))

/-- Ordered Čech realization agrees with the frozen inverse coefficient roof. -/
theorem genFracToCoherentTwo_eq {m : ℕ} (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) {U : X.Opens} (hcov : ⨆ i, V i = U)
    (ht : W ⊓ U = ⨆ i, basicOpenFam s t i) (x : GenFrac (deRhamSec s W p) t) :
    QcrGysinBTMatrixUnionDet.genFracToCoherentTwo s hW V hV hcov t ht p x =
      QcrGysinBTGlobalCurveGysinQuasiIso.genFracToCoherentTwo s V hV hW hcov t ht p x := by
  change principalToCoherentTwo s V hV hW hcov t ht p
      (QcrGysinBTMatrixUnionDet.genFracToPrincipalCech s hW t p x) =
    principalToCoherentTwo s V hV hW hcov t ht p
      (principalFractionEquivOfQuasiIso s hW t p
        (principalAugColumnToAlgebraic_isQuasiIso s hW t p) x)
  exact congrArg (principalToCoherentTwo s V hV hW hcov t ht p)
    (((principalCechToOrdered_isQuasiIso s hW t p).equiv 2).injective
      ((principalRealization s hW t p x).trans (canonicalPrincipalRealization s hW t p x).symm))

end Realization

/-- The determinant numerator cancels the denominator transition in the frozen roof. -/
theorem ambientMatrixInvariant : QcrGysinBTGlobalOuterNormal.AmbientMatrixInvariant := by
  intro W hW M hM t ht htM a η
  have h := QcrGysinBTMatrixUnionDet.coherentTwo_mulVec_normalRowMap
    normalBase hW CW.toAmbient CW.toAmbient_isAffine CW.toAmbient_iSup M hM t ht a η
  simp only [genFracToCoherentTwo_eq] at h
  simpa only [QcrGysinBTGlobalOuterConcentrated.positiveCoherentChartMap,
    LinearMap.comp_apply, LinearEquiv.coe_coe, QcrGysinBTMatrixUnionDet.matrixQuotientEquiv]
    using h

/-- Unconditional normal data on all intersections of the incidence cover. -/
def curveNormalData : IntersectionNormalData normalBase CW.toAmbient iC curveCover.open_ :=
  QcrGysinBTGlobalOuterNormal.curveIntersectionNormalData ambientMatrixInvariant

/-- Unconditional normal data on all intersections at every projection vertex. -/
def mvNormalData (v : Vertex) :
    IntersectionNormalData normalBase CW.toAmbient iC (restrictedFamily v) :=
  QcrGysinBTGlobalOuterNormal.mvIntersectionNormalData ambientMatrixInvariant v

/-- The actual strict normal chain map on the incidence cover. -/
abbrev curveOuterNormalMap := QcrGysinBTGlobalOuterNormal.curveOuterNormalMap ambientMatrixInvariant

/-- The actual strict normal chain map at every projection vertex. -/
abbrev mvOuterNormalMap (v : Vertex) :=
  QcrGysinBTGlobalOuterNormal.mvOuterNormalMap ambientMatrixInvariant v

theorem mvUnionOpen0_comm : MVNormalSquare ambientMatrixInvariant .union .left le_sup_left :=
  QcrGysinBTGlobalOuterNormal.mvUnionOpen0_comm ambientMatrixInvariant

theorem mvUnionOpen1_comm : MVNormalSquare ambientMatrixInvariant .union .right le_sup_right :=
  QcrGysinBTGlobalOuterNormal.mvUnionOpen1_comm ambientMatrixInvariant

theorem mvOpen0Overlap_comm : MVNormalSquare ambientMatrixInvariant .left .overlap inf_le_left :=
  QcrGysinBTGlobalOuterNormal.mvOpen0Overlap_comm ambientMatrixInvariant

theorem mvOpen1Overlap_comm : MVNormalSquare ambientMatrixInvariant .right .overlap inf_le_right :=
  QcrGysinBTGlobalOuterNormal.mvOpen1Overlap_comm ambientMatrixInvariant

/-- Positive unit normalization on every regular incidence-cover intersection. -/
theorem curveNormalData_unit (b : ℕ) (α : Fin (b + 1) → Fin curveCover.m)
    (c : CurveDifferentialChart (opensInter curveCover.open_ α)) :
    curveNormalData.rowSlot 0 b α (QcrGysinBTCoherentRow.deRhamOne (K := GenericField)) =
      positiveCoherentUnitCochainOn normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
        CW.toAmbient_iSup c.generators
        ((inf_comm _ U_C).trans (curveComplement_eq_basicOpenSup_of_span _ c.isAffine
          c.generators c.ideal_eq)) :=
  QcrGysinBTGlobalOuterNormal.positiveCoherentNormalMap_one ambientMatrixInvariant c

/-- Positive unit normalization at every regular projection-vertex intersection. -/
theorem mvNormalData_unit (v : Vertex) (b : ℕ) (α : Fin (b + 1) → Fin coverSize)
    (c : CurveDifferentialChart (opensInter (restrictedFamily v) α)) :
    (mvNormalData v).rowSlot 0 b α (QcrGysinBTCoherentRow.deRhamOne (K := GenericField)) =
      positiveCoherentUnitCochainOn normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
        CW.toAmbient_iSup c.generators
        ((inf_comm _ U_C).trans (curveComplement_eq_basicOpenSup_of_span _ c.isAffine
          c.generators c.ideal_eq)) :=
  QcrGysinBTGlobalOuterNormal.positiveCoherentNormalMap_one ambientMatrixInvariant c

/-- The normal, Čech and fiber right-cup signs multiply to positive one. -/
theorem rightCupSign (a : ℕ) :
    (-1 : ℤ) ^ (3 * a) * (-1 : ℤ) ^ (2 * a) * (-1 : ℤ) ^ a = 1 :=
  positiveRightCupSign a

/-- The augmented-row sign cancels the normal right-wedge sign. -/
theorem augmentedCupSign (a : ℕ) : (-1 : ℤ) ^ (3 * a) * (-1 : ℤ) ^ (a * 3) = 1 :=
  positiveAugmentedCupSign a

section IntersectionBridge

variable {K : Type} [CommRing K] {X Z : Scheme}
variable {s : X ⟶ Spec (CommRingCat.of K)} {m : ℕ} {V : Fin m → X.Opens}
variable {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
variable {k : ℕ} {W : Fin k → X.Opens}

/-- Restrict a global coefficient record to exactly the slots used by outer totalization. -/
def intersectionOfCoherent (D : CoherentNormalData s V iZ hZ W) :
    IntersectionNormalData s V iZ W where
  map a _ α := D.rowSlot a (opensInter W α)
  diff a _ α x := D.rowSlot_diff a (opensInter W α) x
  res a _ _ _ _ h x := (D.rowSlot_natural a h x).symm

/-- Passing to intersection data preserves the frozen chain map literally. -/
theorem intersectionOuterNormalChainMap_of_coherent (D : CoherentNormalData s V iZ hZ W) :
    intersectionOuterNormalChainMap s V iZ (intersectionOfCoherent D) = outerNormalChainMap D := rfl

end IntersectionBridge

section SupportedBridge

variable {K : Type} [CommRing K] {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
variable {m : ℕ} (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U)
variable (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
variable (W : FinAffineCover X) (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
variable {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}

/-- The frozen support roof uses only intersection normal data. -/
def globalGysinFromIntersectionData (D : IntersectionNormalData s V iZ W.open_)
    (hW : OuterConcentrated s V W.open_)
    (haff : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W.open_ i))
    (hZcov : ⨆ i, iZ ⁻¹ᵁ W.open_ i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)) (n : ℕ) :
    H_dR (iZ ≫ s) hZ n →ₗ[K] H_dR_support (j := U.ι) (sX := s) rfl hX hU (n + 6) :=
  (augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU (n + 6)).toLinearMap.comp
    (((supportedRowFiberEquiv s V W.open_ hW (n + 6)).toLinearMap.comp
      ((shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 n).toLinearMap.comp
        ((intersectionOuterNormalChainMap s V iZ D).mapH n))).comp
      (H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haff hZcov) n).symm.toLinearMap)

/-- The intersection construction agrees with `globalGysinFromData` on every coherent record. -/
theorem globalGysinFromIntersectionData_of_coherent (D : CoherentNormalData s V iZ hZ W.open_)
    (hW : OuterConcentrated s V W.open_)
    (haff : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W.open_ i))
    (hZcov : ⨆ i, iZ ⁻¹ᵁ W.open_ i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)) (n : ℕ) :
    globalGysinFromIntersectionData s U V hVle hV hcov W ρ hρ
        (intersectionOfCoherent D) hW haff hZcov hX hU n =
      globalGysinFromData s U V hVle hV hcov W ρ hρ D hW haff hZcov hX hU n := rfl

end SupportedBridge

/-- Transport the original overlap forms to the source of the frozen normal map. -/
def overlapSourceTransport : QcrGysinBTOverlapDivisorBridge.OverlapSource →ₗ[GenericField]
    deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ X₀₁) 3 := by
  rw [show iC ≫ normalBase = curveToK from iC_comp_sAmbientXL, overlap_preimage]
  exact LinearMap.id

/-- The degree-three overlap normal image, before the divisor comparison. -/
def overlapNormalImage : QcrGysinBTOverlapDivisorBridge.OverlapSource →ₗ[GenericField]
    QcrGysinBTOverlapDivisorBridge.OverlapNormalRow :=
  (positiveCoherentNormalMap X₀₁ 3).comp overlapSourceTransport

theorem overlapNormalImage_apply (θ : QcrGysinBTOverlapDivisorBridge.OverlapSource) :
    overlapNormalImage θ = positiveCoherentNormalMap X₀₁ 3 (overlapSourceTransport θ) := rfl

end QcrGysinBTGlobalNormalInst
