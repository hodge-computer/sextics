import Proposal.QcrGysinBTGlobalOuterNormal
import Proposal.QcrGysinBTCoherentDivisorRepSeal

/-!
# Local regular-data normal images and affine descent on the overlap

This module consolidates the local overlap normal cochain data and its
affine localization and gluing:

1. **Local data for affine descent** (`QcrGysinBTGluedOverlapNormal`):
   restriction of overlap forms (`overlapSourceRestrict`), positive normal
   coefficients on regular-data affine opens (`localOverlapNormalImage`),
   finite principal unit covers (`exists_finite_overlap_unit_cover`,
   `finite_principal_cover`), and the closed outer zero-cocycle
   (`overlapNormalCochain`, `overlapNormalCocycle`).
2. **Affine localization and gluing** (`QcrGysinBTGluedOverlapClose`):
   localization of the fixed-degree finite Čech complex and its degree-two
   cohomology (`mapH_isLocalizedModule`, `coherentRes_isLocalizedModule`),
   partition-of-unity affine descent (`module_descent`, `affine_descent`),
   and the unique glued overlap normal image (`gluedOverlapNormalImage`)
   with its chart, complement, and retained-cover restrictions.
-/

set_option autoImplicit false

noncomputable section

/-! ## Part 1: Local data for affine descent of the overlap normal image -/

namespace QcrGysinBTGluedOverlapNormal

open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrTraceFormInstance
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTGlobalOuterNormal QcrGysinBTGlobalNormalInst
open QcrGysinBTCurveCoverMV QcrGysinBTOverlapDivisorBridge
open QcrGysinBTCoherentDescent QcrGysinBTRegularNumerator
open QcrGysinBTMVSourceGlue

attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing
attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap
attribute [local irreducible] coherentRes positiveCoherentNormalMap
attribute [local irreducible] overlapSourceTransport

@[instance_reducible] private def normalFormsGroup {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommGroup (deRhamModule K A p) := inferInstance

@[instance_reducible] private def normalFormsMonoid {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommMonoid (deRhamModule K A p) :=
  (normalFormsGroup (K := K) (A := A) p).toAddCommMonoid

@[instance_reducible] private def normalFormsModule {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : Module K (deRhamModule K A p) := inferInstance

@[instance_reducible] private def cohomologyGroup {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommGroup (C.H n) := inferInstance

@[instance_reducible] private def cohomologyMonoid {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommMonoid (C.H n) :=
  (cohomologyGroup C n).toAddCommMonoid

@[instance_reducible] private def cohomologyModule {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : Module K (C.H n) := inferInstance

attribute [local instance 2000] normalFormsGroup normalFormsMonoid normalFormsModule
  cohomologyGroup cohomologyMonoid cohomologyModule

private opaque sourceTransportData :
    {F : OverlapSource →ₗ[GenericField]
      deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ X₀₁) 3 // F = overlapSourceTransport} :=
  ⟨overlapSourceTransport, rfl⟩

private abbrev sourceTransport := sourceTransportData.val

/-- The original overlap form restricted to an ambient subopen of the overlap. -/
def overlapSourceRestrict {T : ambientXL.Opens} (h : T ≤ X₀₁) :
    OverlapSource →ₗ[GenericField] deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ T) 3 :=
  (deRhamSecRes (iC ≫ normalBase) (iC.preimage_mono h) 3).comp
    sourceTransport

/-- Positive normal coefficients on an open; naturality requires regular data. -/
def localOverlapNormalImage {T : ambientXL.Opens} (h : T ≤ X₀₁) :
    OverlapSource →ₗ[GenericField] coherentTwo sAmbientXL CW.toAmbient 6 T :=
  (positiveCoherentNormalMap T 3).comp (overlapSourceRestrict h)

theorem overlapSourceRestrict_comp {T U : ambientXL.Opens}
    (hU : U ≤ X₀₁) (h : T ≤ U) (θ : OverlapSource) :
    deRhamSecRes (iC ≫ normalBase) (iC.preimage_mono h) 3
        (overlapSourceRestrict hU θ) = overlapSourceRestrict (h.trans hU) θ := by
  exact deRhamSecRes_comp_apply (iC ≫ normalBase) _ _ 3 (sourceTransport θ)

theorem localOverlapNormalImage_restrict {T U : ambientXL.Opens}
    (hU : U ≤ X₀₁) (h : T ≤ U) (hUaff : IsAffineOpen U) (hTaff : IsAffineOpen T)
    (hDU : RegularData U hUaff) (hDT : RegularData T hTaff) (θ : OverlapSource) :
    coherentRes sAmbientXL CW.toAmbient 6 h (localOverlapNormalImage hU θ) =
      localOverlapNormalImage (h.trans hU) θ := by
  exact (positiveCoherentNormalMap_restrict ambientMatrixInvariant hUaff hTaff
    hDU hDT h 3 (overlapSourceRestrict hU θ)).symm.trans
      (congrArg (positiveCoherentNormalMap T 3) (overlapSourceRestrict_comp hU h θ))

/-- A differential chart supplies all the regular data used by naturality. -/
theorem regularData_of_chart {T : ambientXL.Opens} (c : CurveDifferentialChart T) :
    RegularData T c.isAffine := by
  exact Or.inr ⟨c.generators, curveChart_generators_regular c, c.ideal_eq,
    curveComplement_eq_basicOpenSup_of_span T c.isAffine c.generators c.ideal_eq,
    c.coordinates⟩

/-- Regular data restricts along every inclusion of affine opens. -/
theorem regularData_mono {T U : ambientXL.Opens}
    (hU : IsAffineOpen U) (hT : IsAffineOpen T) (h : T ≤ U)
    (hDU : RegularData U hU) : RegularData T hT := by
  exact hDU.elim (fun hcomp ↦ Or.inl (h.trans hcomp))
    (fun ⟨t, _, ht, _, hb⟩ ↦
      regularData_of_chart (curveChart_restrict
        (show CurveDifferentialChart U from ⟨hU, t, ht, hb⟩) hT h))

/-- The local positive images agree on every pairwise affine overlap. -/
theorem localOverlapNormalImage_compatible {T U : ambientXL.Opens}
    (hT : T ≤ X₀₁) (hU : U ≤ X₀₁) (hTaff : IsAffineOpen T) (hUaff : IsAffineOpen U)
    (hDT : RegularData T hTaff) (hDU : RegularData U hUaff) (θ : OverlapSource) :
    coherentRes sAmbientXL CW.toAmbient 6 (inf_le_left : T ⊓ U ≤ T)
        (localOverlapNormalImage hT θ) =
      coherentRes sAmbientXL CW.toAmbient 6 (inf_le_right : T ⊓ U ≤ U)
        (localOverlapNormalImage hU θ) := by
  exact (localOverlapNormalImage_restrict hT inf_le_left hTaff (hTaff.inf hUaff)
    hDT (regularData_mono hTaff (hTaff.inf hUaff) inf_le_left hDT) θ).trans
      (localOverlapNormalImage_restrict hU inf_le_right hUaff (hTaff.inf hUaff)
        hDU (regularData_mono hTaff (hTaff.inf hUaff) inf_le_left hDT) θ).symm

/-- Every local normal image vanishes on a principal open in the curve ideal. -/
theorem localOverlapNormalImage_complement (g : S)
    (hg : g ∈ overlapCurveIdeal) (θ : OverlapSource) :
    localOverlapNormalImage (W_le_overlap g) θ = 0 := by
  exact W_coherentTwo_eq_zero g hg 6 _

/-- On a differential chart the local coefficient is the prescribed chart map. -/
theorem localOverlapNormalImage_eq_chart {T : ambientXL.Opens}
    (h : T ≤ X₀₁) (c : CurveDifferentialChart T) :
    localOverlapNormalImage h = (curveChartNormalMap c 3).comp (overlapSourceRestrict h) := by
  exact congrArg (fun F ↦ F.comp (overlapSourceRestrict h))
    (positiveCoherentNormalMap_eq_chart ambientMatrixInvariant c 3)

/-- A finite subset of the chart denominators and curve ideal generates the unit ideal. -/
theorem exists_finite_overlap_unit_cover :
    ∃ F : Finset S,
      (F : Set S) ⊆ Set.range chartDenominator ∪ (overlapCurveIdeal : Set S) ∧
      Ideal.span (F : Set S) = ⊤ := by
  exact (Ideal.span_eq_top_iff_finite _).mp overlap_chart_cover_span

/-- A finite unit-ideal family in the overlap algebra is a geometric cover of the overlap. -/
theorem finite_principal_cover (F : Finset S) (hF : Ideal.span (F : Set S) = ⊤) :
    (⨆ g : F, W g.val) = X₀₁ := by
  let φ : S →+* Γ(ambientXL, X₀₁) :=
    (secToΓ sAmbientXL X₀₁).toRingHom.comp (overlapOn le_rfl)
  have hs : Ideal.span (φ '' (F : Set S)) = ⊤ :=
    (Ideal.map_span φ _).symm.trans
      ((congrArg (Ideal.map φ) hF).trans (Ideal.map_top φ))
  refine Eq.trans ?_ (X₀₁_isAffine.iSup_basicOpen_eq_self_iff.mpr hs)
  exact le_antisymm
    (iSup_le fun g ↦ le_iSup_of_le
      (⟨φ g.val, Set.mem_image_of_mem φ g.property⟩ : φ '' (F : Set S))
      (W_eq_basicOpen g.val).le)
    (iSup_le fun ⟨_, g, hg, rfl⟩ ↦
      le_iSup_of_le (⟨g, hg⟩ : F) (W_eq_basicOpen g).ge)

/-- Every tuple of the retained overlap cover lies in the overlap. -/
theorem overlapInter_le {q : ℕ} (α : Fin (q + 1) → Fin coverSize) :
    opensInter (restrictedFamily .overlap) α ≤ X₀₁ :=
  (opensInter_le (restrictedFamily .overlap) α 0).trans inf_le_left

/-- The actual local degree-six coefficients on the retained overlap cover. -/
def overlapNormalCochain : OverlapSource →ₗ[GenericField]
    (α : Fin 1 → Fin coverSize) →
      coherentTwo sAmbientXL CW.toAmbient 6 (opensInter (restrictedFamily .overlap) α) :=
  LinearMap.pi fun α ↦ localOverlapNormalImage (overlapInter_le α)

/-- This cochain is a matching family on every pair of cover members. -/
theorem overlapNormalCochain_compatible (θ : OverlapSource)
    (α β : Fin 1 → Fin coverSize) :
    coherentRes sAmbientXL CW.toAmbient 6 inf_le_left (overlapNormalCochain θ α) =
      coherentRes sAmbientXL CW.toAmbient 6
        (inf_le_right : opensInter (restrictedFamily .overlap) α ⊓
          opensInter (restrictedFamily .overlap) β ≤ _)
        (overlapNormalCochain θ β) := by
  exact localOverlapNormalImage_compatible (overlapInter_le α) (overlapInter_le β)
    (restrictedInter_isAffine .overlap α) (restrictedInter_isAffine .overlap β)
    (restrictedInter_regular_data .overlap α) (restrictedInter_regular_data .overlap β) θ

/-- The matching family is a closed outer Čech zero-cochain. -/
theorem overlapNormalCochain_closed (θ : OverlapSource) :
    (QcrGysinBTGlobalOuterRoof.coherentSections sAmbientXL CW.toAmbient 6).delta
      (restrictedFamily .overlap) 0 (overlapNormalCochain θ) = 0 := by
  refine funext fun α ↦ ?_
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
    coherentRes sAmbientXL CW.toAmbient 6
      (opensInter_le_face (restrictedFamily .overlap) α i)
      (overlapNormalCochain θ (α ∘ i.succAbove))) = 0
  have hres (i : Fin 2) :
      coherentRes sAmbientXL CW.toAmbient 6
          (opensInter_le_face (restrictedFamily .overlap) α i)
          (overlapNormalCochain θ (α ∘ i.succAbove)) =
        localOverlapNormalImage (overlapInter_le α) θ :=
    localOverlapNormalImage_restrict (overlapInter_le (α ∘ i.succAbove))
      (opensInter_le_face (restrictedFamily .overlap) α i)
      (restrictedInter_isAffine .overlap (α ∘ i.succAbove))
      (restrictedInter_isAffine .overlap α)
      (restrictedInter_regular_data .overlap (α ∘ i.succAbove))
      (restrictedInter_regular_data .overlap α) θ
  simp only [hres, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul, add_neg_cancel]

/-- The local image, retained as an actual outer Čech zero-cocycle. -/
def overlapNormalCocycle : OverlapSource →ₗ[GenericField]
    LinearMap.ker
      ((QcrGysinBTGlobalOuterRoof.coherentSections sAmbientXL CW.toAmbient 6).delta
        (restrictedFamily .overlap) 0) :=
  overlapNormalCochain.codRestrict _ overlapNormalCochain_closed

end QcrGysinBTGluedOverlapNormal

/-! ## Part 2: Affine localization and gluing of the overlap normal row -/

namespace QcrGysinBTGluedOverlapClose

open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClass QcrGysinClassClosing
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterNormal
open QcrGysinBTGluedOverlapNormal QcrGysinBTCurveCoverMV
open QcrGysinBTOverlapDivisorBridge QcrGysinBTRegularNumerator
open QcrGysinClassFinal QcrGysinBTCoherentDescent
open scoped BigOperators

private theorem secRes_basicOpen_unit {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {U : X.Opens} (a : Sec s U) :
    IsUnit (secRes s (X.basicOpen_le (secToΓ s U a)) a) :=
  X.toRingedSpace.isUnit_res_basicOpen (secToΓ s U a)

private theorem basicOpen_secRes {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {U W : X.Opens} (h : U ≤ W) (a : Sec s W) :
    X.basicOpen (secToΓ s U (secRes s h a)) = U ⊓ X.basicOpen (secToΓ s W a) :=
  X.basicOpen_res (secToΓ s W a) (homOfLE h).op

attribute [local irreducible] Sec Sec.commRing Sec.algebra secRes deRhamMap

@[instance_reducible] private def formsGroup {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommGroup (deRhamModule K A p) := inferInstance

@[instance_reducible] private def formsMonoid {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommMonoid (deRhamModule K A p) :=
  (formsGroup (K := K) (A := A) p).toAddCommMonoid

@[instance_reducible] private def formsModule {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : Module A (deRhamModule K A p) := inferInstance

attribute [local instance 2000] formsGroup formsMonoid formsModule

section Scalars

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable {W₀ U : X.Opens} (hU : U ≤ W₀) (p : ℕ)

@[instance_reducible] private def formsOver : Module (Sec s W₀) (deRhamSec s U p) :=
  Module.compHom _ (secRes s hU).toRingHom

private def formsResOver {T : X.Opens} (h : T ≤ U) :
    letI := formsOver s hU p
    letI := formsOver s (h.trans hU) p
    deRhamSec s U p →ₗ[Sec s W₀] deRhamSec s T p := by
  letI := formsOver s hU p
  letI := formsOver s (h.trans hU) p
  refine { toFun := deRhamSecRes s h p
           map_add' := map_add _
           map_smul' := ?_ }
  intro r x
  change deRhamSecRes s h p (secRes s hU r • x) =
    secRes s (h.trans hU) r • deRhamSecRes s h p x
  rw [deRhamSecRes_smul, ← AlgHom.comp_apply, secRes_comp]

private theorem formsResOver_localized {T : X.Opens} (h : T ≤ U)
    (hAff : IsAffineOpen U) (f : Sec s W₀)
    (hT : T = X.basicOpen (secToΓ s U (secRes s hU f))) :
    letI := formsOver s hU p
    letI := formsOver s (h.trans hU) p
    IsLocalizedModule (Submonoid.powers f) (formsResOver s hU p h) := by
  let := formsOver s hU p
  let := formsOver s (h.trans hU) p
  apply IsLocalizedModule.Away.mk_of_addCommGroup
  · have hu : IsUnit (secRes s h (secRes s hU f)) := by
      subst T
      exact secRes_basicOpen_unit s (secRes s hU f)
    have hu' : IsUnit (secRes s (h.trans hU) f) := by
      simpa only [← AlgHom.comp_apply, secRes_comp] using hu
    apply (Module.End.isUnit_iff _).mpr
    exact hu'.smul_bijective
  · intro y
    obtain ⟨n, x, hx⟩ := deRhamSec_eq_basicOpen_surj s hAff
      (secRes s hU f) hT h p y
    refine ⟨n, x, ?_⟩
    change secRes s (h.trans hU) (f ^ n) • y = deRhamSecRes s h p x
    simpa only [← AlgHom.comp_apply, secRes_comp, map_pow] using hx
  · intro x hx
    obtain ⟨n, hn⟩ := deRhamSec_eq_basicOpen_exists_of_eq_zero s hAff
      (secRes s hU f) hT h p x hx
    refine ⟨n, ?_⟩
    change secRes s hU (f ^ n) • x = 0
    simpa only [map_pow] using hn

include hU in
private theorem fixedInter_le (q : ℕ) (α : Fin (q + 1) → Fin m) :
    opensInter (fixedFamily V U) α ≤ W₀ :=
  ((opensInter_le (fixedFamily V U) α 0).trans inf_le_left).trans hU

@[instance_reducible] private def slotModule (q : ℕ) (α : Fin (q + 1) → Fin m) :
    Module (Sec s W₀) (deRhamSec s (opensInter (fixedFamily V U) α) p) :=
  Module.compHom _ (secRes s (fixedInter_le V hU q α)).toRingHom

@[instance_reducible] private def cochainModule (q : ℕ) :
    Module (Sec s W₀) (cechObj s (fixedFamily V U) p q) :=
  letI := slotModule s V hU p q
  Pi.module _ _ _

private def cochainDiff (q : ℕ) :
    letI := cochainModule s V hU p q
    letI := cochainModule s V hU p (q + 1)
    cechObj s (fixedFamily V U) p q →ₗ[Sec s W₀]
      cechObj s (fixedFamily V U) p (q + 1) := by
  letI := cochainModule s V hU p q
  letI := cochainModule s V hU p (q + 1)
  refine { toFun := cechDiff s (fixedFamily V U) p q
           map_add' := map_add _
           map_smul' := ?_ }
  intro r x
  funext α
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    deRhamSecRes s (opensInter_le_face (fixedFamily V U) α k) p
      (secRes s (fixedInter_le V hU q (α ∘ k.succAbove)) r • x (α ∘ k.succAbove))) =
    secRes s (fixedInter_le V hU (q + 1) α) r •
      ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
        deRhamSecRes s (opensInter_le_face (fixedFamily V U) α k) p
          (x (α ∘ k.succAbove))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deRhamSecRes_smul, ← AlgHom.comp_apply, secRes_comp, smul_comm]

/-- The fixed-degree Čech complex, with scalars in the containing affine open. -/
def affineColumn : KComplex (Sec s W₀) := by
  letI := cochainModule s V hU p
  exact KComplex.ofNat (cechObj s (fixedFamily V U) p)
    (cochainDiff s V hU p)
    (fun q ↦ LinearMap.ext fun x ↦
      LinearMap.congr_fun (cechDiff_comp_cechDiff s (fixedFamily V U) p q) x)

/-- The function-ring action on coherent degree-two cohomology. -/
@[instance_reducible] def coherentTwoModule :
    Module (Sec s W₀) (coherentTwo s V p U) :=
  inferInstanceAs (Module (Sec s W₀) ((affineColumn s V hU p).H 2))

private theorem fixedInter_mono {T : X.Opens} (h : T ≤ U) (q : ℕ)
    (α : Fin (q + 1) → Fin m) :
    opensInter (fixedFamily V T) α ≤ opensInter (fixedFamily V U) α :=
  le_iInf fun j ↦ (opensInter_le (fixedFamily V T) α j).trans
    (inf_le_inf_right (V (α j)) h)

private def cochainRes {T : X.Opens} (h : T ≤ U) (q : ℕ) :
    letI := cochainModule s V hU p q
    letI := cochainModule s V (h.trans hU) p q
    cechObj s (fixedFamily V U) p q →ₗ[Sec s W₀]
      cechObj s (fixedFamily V T) p q := by
  letI := cochainModule s V hU p q
  letI := cochainModule s V (h.trans hU) p q
  refine { toFun := (fixedRes s V p h).f q
           map_add' := map_add _
           map_smul' := ?_ }
  intro r x
  funext α
  change deRhamSecRes s (fixedInter_mono V h q α) p
    (secRes s (fixedInter_le V hU q α) r • x α) =
      secRes s (fixedInter_le V (h.trans hU) q α) r •
        deRhamSecRes s (fixedInter_mono V h q α) p (x α)
  rw [deRhamSecRes_smul, ← AlgHom.comp_apply, secRes_comp]

/-- Restriction as a map of complexes over the containing function ring. -/
def affineColumnRes {T : X.Opens} (h : T ≤ U) :
    KChainMap (affineColumn s V hU p) (affineColumn s V (h.trans hU) p) where
  f n := match n with
    | Int.ofNat q => cochainRes s V hU p h q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext fun x ↦ (fixedRes s V p h).comm_apply q x
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- Restriction of coherent cohomology is linear over the containing function ring. -/
def coherentResA {T : X.Opens} (h : T ≤ U) :
    letI := coherentTwoModule s V hU p
    letI := coherentTwoModule s V (h.trans hU) p
    coherentTwo s V p U →ₗ[Sec s W₀] coherentTwo s V p T :=
  (affineColumnRes s V hU p h).mapH 2

theorem coherentResA_apply {T : X.Opens} (h : T ≤ U) (x : coherentTwo s V p U) :
    coherentResA s V hU p h x = coherentRes s V p h x := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

end Scalars

section Localization

variable {R : Type} [CommRing R]

private theorem cohomology_scalar_unit (C : KComplex R) (r : R)
    (hu : ∀ n : ℤ, IsUnit (algebraMap R (Module.End R (C.obj n)) r)) :
    IsUnit (algebraMap R (Module.End R (C.H 2)) r) := by
  have hi (n : ℤ) : Function.Injective (fun x : C.obj n ↦ r • x) :=
    ((Module.End.isUnit_iff _).mp (hu n)).1
  have hs (n : ℤ) : Function.Surjective (fun x : C.obj n ↦ r • x) :=
    ((Module.End.isUnit_iff _).mp (hu n)).2
  apply (Module.End.isUnit_iff _).mpr
  constructor
  · intro x y hxy
    suffices ∀ z : C.H 2, r • z = 0 → z = 0 from
      sub_eq_zero.mp (this (x - y) (by
        change r • x = r • y at hxy
        rw [smul_sub, hxy, sub_self]))
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      change C.mkH 2 (r • z.val) _ = 0 at hz
      obtain ⟨b, hb⟩ := (C.mem_boundaries_succ_iff 1 _).mp
        ((C.mkH_eq_zero_iff _ _ _).mp hz)
      obtain ⟨c, hc⟩ := hs 1 b
      apply (C.mkH_eq_zero_iff 2 z.val z.property).mpr
      apply (C.mem_boundaries_succ_iff 1 z.val).mpr
      refine ⟨c, hi 2 ?_⟩
      exact (map_smul (C.d 1) r c).symm.trans ((congrArg (C.d 1) hc).trans hb)
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨c, hc⟩ := hs 2 z.val
      change r • c = z.val at hc
      have hd : C.d 2 c = 0 := hi 3 (by
        change r • C.d 2 c = r • 0
        rw [← map_smul, hc, z.property, smul_zero])
      exact ⟨C.mkH 2 c hd, congrArg (fun x : C.cycles 2 ↦
        (C.boundariesInCycles 2).mkQ x) (Subtype.ext hc)⟩

/-- Localization commutes with degree-two cohomology. -/
theorem mapH_isLocalizedModule {C D : KComplex R} (S : Submonoid R)
    (f : KChainMap C D) [∀ n, IsLocalizedModule S (f.f n)] :
    IsLocalizedModule S (f.mapH 2) := by
  refine ⟨fun r ↦ cohomology_scalar_unit D r.val
    (fun n ↦ IsLocalizedModule.map_units (f.f n) r), ?_, ?_⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      obtain ⟨⟨a, r⟩, ha⟩ := IsLocalizedModule.surj S (f.f 2) y.val
      change r.val • y.val = f.f 2 a at ha
      have hz : f.f 3 (C.d 2 a) = 0 := by
        have hf : D.d 2 (f.f 2 a) = f.f 3 (C.d 2 a) := f.comm_apply 2 a
        rw [← hf, ← ha, map_smul, y.property, smul_zero]
      obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff S (f.f 3)).mp hz
      have hcyc : C.d 2 (t.val • a) = 0 := (map_smul _ _ _).trans ht
      refine ⟨⟨C.mkH 2 (t.val • a) hcyc, t * r⟩, ?_⟩
      change D.mkH 2 ((t * r).val • y.val) _ =
        D.mkH 2 (f.f 2 (t.val • a)) _
      apply congrArg (fun z : D.cycles 2 ↦ (D.boundariesInCycles 2).mkQ z)
      apply Subtype.ext
      change (t * r).val • y.val = f.f 2 (t.val • a)
      rw [map_smul, ← ha, Submonoid.coe_mul, mul_smul]
  · intro x y hxy
    suffices ∀ z : C.H 2, f.mapH 2 z = 0 → ∃ r : S, r.val • z = 0 by
      obtain ⟨r, hr⟩ := this (x - y) (by rw [map_sub, hxy, sub_self])
      exact ⟨r, sub_eq_zero.mp ((smul_sub _ _ _).symm.trans hr)⟩
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨b, hb⟩ := (D.mem_boundaries_succ_iff 1 _).mp
        ((D.mkH_eq_zero_iff 2 _ _).mp hz)
      change D.d 1 b = f.f 2 z.val at hb
      obtain ⟨⟨c, r⟩, hc⟩ := IsLocalizedModule.surj S (f.f 1) b
      change r.val • b = f.f 1 c at hc
      have he : f.f 2 (r.val • z.val - (show C.obj 2 from C.d 1 c)) = 0 := by
        have hf : D.d 1 (f.f 1 c) = f.f 2 (C.d 1 c) := f.comm_apply 1 c
        dsimp only
        rw [map_sub, map_smul, ← hf, ← hc, map_smul, hb, sub_self]
      obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff S (f.f 2)).mp he
      refine ⟨t * r, ?_⟩
      change C.mkH 2 ((t * r).val • z.val) _ = 0
      apply (C.mkH_eq_zero_iff 2 _ _).mpr
      apply (C.mem_boundaries_succ_iff 1 _).mpr
      refine ⟨t.val • c, ?_⟩
      rw [map_smul, Submonoid.coe_mul, mul_smul]
      exact (sub_eq_zero.mp ((smul_sub _ _ _).symm.trans ht)).symm

end Localization

section ModuleDescent

variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
variable {ι : Type} [Fintype ι]
variable {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {P : ι → ι → Type} [∀ i j, AddCommGroup (P i j)] [∀ i j, Module R (P i j)]

/-- A compatible finite family of localizations glues by a partition of unity. -/
theorem module_descent (g : ι → R) (hg : Ideal.span (Set.range g) = ⊤)
    (res : ∀ i, M →ₗ[R] N i) [∀ i, IsLocalizedModule (Submonoid.powers (g i)) (res i)]
    (left : ∀ i j, N i →ₗ[R] P i j) (right : ∀ i j, N j →ₗ[R] P i j)
    [∀ i j, IsLocalizedModule (Submonoid.powers (g i)) (right i j)]
    (comm : ∀ i j x, right i j (res j x) = left i j (res i x))
    (a : ∀ i, N i) (ha : ∀ i j, left i j (a i) = right i j (a j)) :
    ∃! x : M, ∀ i, res i x = a i := by
  classical
  have hs (i : ι) := IsLocalizedModule.Away.surj (res i) (g i) (a i)
  choose n x hx using hs
  let n₀ := Finset.univ.sup n
  let x₀ (i : ι) : M := g i ^ (n₀ - n i) • x i
  have hx₀ (i : ι) : res i (x₀ i) = g i ^ n₀ • a i := by
    dsimp only [x₀]
    rw [map_smul, ← hx i, ← mul_smul, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]
  have hk (i j : ι) : ∃ k : ℕ,
      g i ^ k • (res j (x₀ i) - g i ^ n₀ • a j) = 0 := by
    have he : right i j (res j (x₀ i) - g i ^ n₀ • a j) = 0 := by
      rw [map_sub, comm i j (x₀ i), hx₀ i, map_smul, map_smul, ha i j, sub_self]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff
      (Submonoid.powers (g i)) (right i j)).mp he
    exact ⟨k, hk⟩
  choose k hk using hk
  let k₀ := Finset.univ.sup (fun ij : ι × ι ↦ k ij.1 ij.2)
  have hk₀ (i j : ι) :
      g i ^ k₀ • (res j (x₀ i) - g i ^ n₀ • a j) = 0 := by
    have hle : k i j ≤ k₀ :=
      Finset.le_sup (f := fun ij : ι × ι ↦ k ij.1 ij.2) (Finset.mem_univ (i, j))
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hk, smul_zero]
  let z (i : ι) : M := g i ^ k₀ • x₀ i
  have hz (i j : ι) : res j (z i) = g i ^ (k₀ + n₀) • a j := by
    dsimp only [z]
    rw [map_smul, pow_add, mul_smul]
    exact sub_eq_zero.mp ((smul_sub _ _ _).symm.trans (hk₀ i j))
  have hpow : Ideal.span (Set.range (fun i ↦ g i ^ (k₀ + n₀))) = ⊤ := by
    have he : Set.range (fun i ↦ g i ^ (k₀ + n₀)) =
        (fun r : R ↦ r ^ (k₀ + n₀)) '' Set.range g := by
      ext r
      simp
    rw [he]
    exact Ideal.span_pow_eq_top (Set.range g) hg (k₀ + n₀)
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show (1 : R) ∈ Ideal.span (Set.range (fun i ↦ g i ^ (k₀ + n₀))) by
      rw [hpow]; trivial)
  refine ⟨∑ i, b i • z i, ?_, ?_⟩
  · intro j
    simp only [map_sum, map_smul, hz, ← mul_smul, ← Finset.sum_smul]
    rw [hb, one_smul]
  · intro y hy
    apply sub_eq_zero.mp
    apply (Submodule.mem_bot R).mp
    apply Submodule.mem_of_span_eq_top_of_smul_pow_mem (⊥ : Submodule R M)
      (Set.range g) hg (y - ∑ i, b i • z i)
    rintro ⟨r, i, rfl⟩
    have he : res i (y - ∑ j, b j • z j) = 0 := by
      rw [map_sub, hy]
      simp only [map_sum, map_smul, hz, ← mul_smul, ← Finset.sum_smul]
      rw [hb, one_smul, sub_self]
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff
      (Submonoid.powers (g i)) (res i)).mp he
    exact ⟨n, hn⟩

end ModuleDescent

section AffineLocalization

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable {W₀ U : X.Opens} (hU : U ≤ W₀) (p : ℕ)

omit [X.IsSeparated] in
private theorem fixedInter_basicOpen (f : Sec s W₀) (q : ℕ)
    (α : Fin (q + 1) → Fin m) :
    opensInter (fixedFamily V (U ⊓ X.basicOpen (secToΓ s W₀ f))) α =
      X.basicOpen (secToΓ s (opensInter (fixedFamily V U) α)
        (secRes s (fixedInter_le V hU q α) f)) := by
  rw [basicOpen_secRes]
  change opensInter (fun i ↦ (U ⊓ X.basicOpen (secToΓ s W₀ f)) ⊓ V i) α =
    opensInter (fun i ↦ U ⊓ V i) α ⊓ X.basicOpen (secToΓ s W₀ f)
  rw [opensInter_inf_left_fam, opensInter_inf_left_fam]
  exact inf_right_comm U _ _

private theorem cochainRes_localized (hAff : IsAffineOpen U)
    (hV : ∀ i, IsAffineOpen (V i)) (f : Sec s W₀) (q : ℕ) :
    letI := cochainModule s V hU p q
    letI := cochainModule s V ((inf_le_left : U ⊓ X.basicOpen (secToΓ s W₀ f) ≤ U).trans hU) p q
    IsLocalizedModule (Submonoid.powers f)
      (cochainRes s V hU p (inf_le_left : U ⊓ X.basicOpen (secToΓ s W₀ f) ≤ U) q) := by
  let := cochainModule s V hU p q
  let := cochainModule s V ((inf_le_left : U ⊓ X.basicOpen (secToΓ s W₀ f) ≤ U).trans hU) p q
  let T := U ⊓ X.basicOpen (secToΓ s W₀ f)
  let hTU : T ≤ U := inf_le_left
  let (α : Fin (q + 1) → Fin m) := slotModule s V hU p q α
  let (α : Fin (q + 1) → Fin m) := slotModule s V (hTU.trans hU) p q α
  let ψ (α : Fin (q + 1) → Fin m) :=
    formsResOver s (fixedInter_le V hU q α) p (fixedInter_mono V hTU q α)
  have (α : Fin (q + 1) → Fin m) : IsLocalizedModule (Submonoid.powers f) (ψ α) :=
    formsResOver_localized s (fixedInter_le V hU q α) p (fixedInter_mono V hTU q α)
      (IsAffineOpen.iInf (fun j ↦ hAff.inf (hV (α j)))) f
      (fixedInter_basicOpen s V hU f q α)
  change IsLocalizedModule (Submonoid.powers f)
    (LinearMap.pi (fun α ↦ (ψ α).comp (LinearMap.proj α)))
  infer_instance

private theorem affineColumnRes_localized (hAff : IsAffineOpen U)
    (hV : ∀ i, IsAffineOpen (V i)) (f : Sec s W₀) (n : ℤ) :
    IsLocalizedModule (Submonoid.powers f)
      ((affineColumnRes s V hU p
        (inf_le_left : U ⊓ X.basicOpen (secToΓ s W₀ f) ≤ U)).f n) := by
  cases n with
  | ofNat q => exact cochainRes_localized s V hU p hAff hV f q
  | negSucc q =>
    let : Subsingleton ((affineColumn s V hU p).obj (Int.negSucc q)) :=
      inferInstanceAs (Subsingleton PUnit)
    let : Subsingleton ((affineColumn s V
        ((inf_le_left : U ⊓ X.basicOpen (secToΓ s W₀ f) ≤ U).trans hU) p).obj
          (Int.negSucc q)) := inferInstanceAs (Subsingleton PUnit)
    refine ⟨fun r ↦ ?_, fun y ↦ ⟨⟨0, 1⟩, Subsingleton.elim _ _⟩,
      fun _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
    have he : algebraMap (Sec s W₀) (Module.End (Sec s W₀)
        ((affineColumn s V
          ((inf_le_left : U ⊓ X.basicOpen (secToΓ s W₀ f) ≤ U).trans hU) p).obj
            (Int.negSucc q))) r.val = 1 := Subsingleton.elim _ _
    rw [he]
    exact isUnit_one

/-- Coherent cohomology on an affine open localizes on every principal subopen.
The scalars may be taken in any containing open. -/
theorem coherentRes_isLocalizedModule (hAff : IsAffineOpen U)
    (hV : ∀ i, IsAffineOpen (V i)) (f : Sec s W₀) :
    letI := coherentTwoModule s V hU p
    letI := coherentTwoModule s V
      ((inf_le_left : U ⊓ X.basicOpen (secToΓ s W₀ f) ≤ U).trans hU) p
    IsLocalizedModule (Submonoid.powers f)
      (coherentResA s V hU p
        (inf_le_left : U ⊓ X.basicOpen (secToΓ s W₀ f) ≤ U)) := by
  let (n : ℤ) := affineColumnRes_localized s V hU p hAff hV f n
  exact mapH_isLocalizedModule (Submonoid.powers f)
    (affineColumnRes s V hU p inf_le_left)

private theorem coherentRes_localized_of_eq (hAff : IsAffineOpen U)
    (hV : ∀ i, IsAffineOpen (V i)) (f : Sec s W₀) {T : X.Opens} (h : T ≤ U)
    (hT : T = U ⊓ X.basicOpen (secToΓ s W₀ f)) :
    letI := coherentTwoModule s V hU p
    letI := coherentTwoModule s V (h.trans hU) p
    IsLocalizedModule (Submonoid.powers f) (coherentResA s V hU p h) := by
  subst T
  exact coherentRes_isLocalizedModule s V hU p hAff hV f

include hU

/-- Unique affine gluing of coherent classes on a finite principal unit cover. -/
theorem affine_descent (hAff : IsAffineOpen U) (hV : ∀ i, IsAffineOpen (V i))
    {ι : Type} [Fintype ι] (g : ι → Sec s W₀) (hg : Ideal.span (Set.range g) = ⊤)
    (a : ∀ i, coherentTwo s V p (U ⊓ X.basicOpen (secToΓ s W₀ (g i))))
    (ha : ∀ i j,
      coherentRes s V p inf_le_left (a i) =
        coherentRes s V p
          (inf_le_right :
            (U ⊓ X.basicOpen (secToΓ s W₀ (g i))) ⊓
              (U ⊓ X.basicOpen (secToΓ s W₀ (g j))) ≤ _) (a j)) :
    ∃! x : coherentTwo s V p U, ∀ i,
      coherentRes s V p (inf_le_left : U ⊓ X.basicOpen (secToΓ s W₀ (g i)) ≤ U) x =
        a i := by
  let B (i : ι) := U ⊓ X.basicOpen (secToΓ s W₀ (g i))
  let hB (i : ι) : B i ≤ U := inf_le_left
  have hBaff (i : ι) : IsAffineOpen (B i) := by
    change IsAffineOpen (U ⊓ X.basicOpen (secToΓ s W₀ (g i)))
    rw [← basicOpen_secRes s hU (g i)]
    exact hAff.basicOpen _
  let := coherentTwoModule s V hU p
  let (i : ι) := coherentTwoModule s V ((hB i).trans hU) p
  let (i j : ι) := coherentTwoModule s V
    ((inf_le_left : B i ⊓ B j ≤ B i).trans ((hB i).trans hU)) p
  let res (i : ι) := coherentResA s V hU p (hB i)
  let left (i j : ι) := coherentResA s V ((hB i).trans hU) p
    (inf_le_left : B i ⊓ B j ≤ B i)
  let right (i j : ι) := coherentResA s V ((hB j).trans hU) p
    (inf_le_right : B i ⊓ B j ≤ B j)
  have (i : ι) : IsLocalizedModule (Submonoid.powers (g i)) (res i) :=
    coherentRes_isLocalizedModule s V hU p hAff hV (g i)
  have (i j : ι) : IsLocalizedModule (Submonoid.powers (g i)) (right i j) := by
    apply coherentRes_localized_of_eq s V ((hB j).trans hU) p
      (hBaff j) hV (g i)
    change (U ⊓ X.basicOpen (secToΓ s W₀ (g i))) ⊓
        (U ⊓ X.basicOpen (secToΓ s W₀ (g j))) =
          (U ⊓ X.basicOpen (secToΓ s W₀ (g j))) ⊓ X.basicOpen (secToΓ s W₀ (g i))
    simp only [inf_assoc, inf_left_comm, inf_comm, inf_left_idem]
  have hc (i j : ι) (x : coherentTwo s V p U) :
      right i j (res j x) = left i j (res i x) := by
    simp only [right, left, res, coherentResA_apply, coherentRes_comp]
  have hm (i j : ι) : left i j (a i) = right i j (a j) := by
    simpa only [left, right, coherentResA_apply] using ha i j
  simpa only [res, coherentResA_apply] using module_descent g hg res left right hc a hm

/-- The same affine descent statement with an explicitly identified principal family. -/
theorem affine_descent_of_eq (hAff : IsAffineOpen U) (hV : ∀ i, IsAffineOpen (V i))
    {ι : Type} [Fintype ι] (g : ι → Sec s W₀) (hg : Ideal.span (Set.range g) = ⊤)
    (T : ι → X.Opens) (hT : ∀ i, T i = U ⊓ X.basicOpen (secToΓ s W₀ (g i)))
    (hle : ∀ i, T i ≤ U) (a : ∀ i, coherentTwo s V p (T i))
    (ha : ∀ i j, coherentRes s V p inf_le_left (a i) =
      coherentRes s V p (inf_le_right : T i ⊓ T j ≤ _) (a j)) :
    ∃! x : coherentTwo s V p U, ∀ i, coherentRes s V p (hle i) x = a i := by
  have he : T = fun i ↦ U ⊓ X.basicOpen (secToΓ s W₀ (g i)) := funext hT
  subst T
  exact affine_descent s V hU p hAff hV g hg a ha

/-- Restrictions on a finite principal unit cover detect equality of coherent classes. -/
theorem coherent_eq_of_principal_cover (hAff : IsAffineOpen U)
    (hV : ∀ i, IsAffineOpen (V i)) {ι : Type} [Fintype ι]
    (g : ι → Sec s W₀) (hg : Ideal.span (Set.range g) = ⊤)
    (T : ι → X.Opens) (hT : ∀ i, T i = U ⊓ X.basicOpen (secToΓ s W₀ (g i)))
    (hle : ∀ i, T i ≤ U) (x y : coherentTwo s V p U)
    (hxy : ∀ i, coherentRes s V p (hle i) x = coherentRes s V p (hle i) y) : x = y := by
  have ha (i j : ι) :
      coherentRes s V p inf_le_left (coherentRes s V p (hle i) x) =
        coherentRes s V p (inf_le_right : T i ⊓ T j ≤ _)
          (coherentRes s V p (hle j) x) := by
    rw [coherentRes_comp, coherentRes_comp]
  exact (affine_descent_of_eq s V hU p hAff hV g hg T hT hle
    (fun i ↦ coherentRes s V p (hle i) x) ha).unique (fun _ ↦ rfl) (fun i ↦ (hxy i).symm)

omit hU in
/-- The restriction to `D(f)` is localization at the powers of `f`. -/
theorem coherentRes_basicOpen_isLocalizedModule (hAff : IsAffineOpen W₀)
    (hV : ∀ i, IsAffineOpen (V i)) (f : Sec s W₀) :
    letI := coherentTwoModule s V (le_refl W₀) p
    letI := coherentTwoModule s V (X.basicOpen_le (secToΓ s W₀ f)) p
    IsLocalizedModule (Submonoid.powers f)
      (coherentResA s V (le_refl W₀) p (X.basicOpen_le (secToΓ s W₀ f))) :=
  coherentRes_localized_of_eq s V (le_refl W₀) p hAff hV f _
    (inf_eq_right.mpr (X.basicOpen_le _)).symm

omit hU in
/-- Finset form of unique affine descent for the original principal opens. -/
theorem affine_descent_finset (hAff : IsAffineOpen W₀) (hV : ∀ i, IsAffineOpen (V i))
    (F : Finset (Sec s W₀)) (hF : Ideal.span (F : Set (Sec s W₀)) = ⊤)
    (a : ∀ f : F, coherentTwo s V p (X.basicOpen (secToΓ s W₀ f.val)))
    (ha : ∀ f g : F, coherentRes s V p inf_le_left (a f) =
      coherentRes s V p
        (inf_le_right : X.basicOpen (secToΓ s W₀ f.val) ⊓
          X.basicOpen (secToΓ s W₀ g.val) ≤ _) (a g)) :
    ∃! x : coherentTwo s V p W₀, ∀ f : F,
      coherentRes s V p (X.basicOpen_le (secToΓ s W₀ f.val)) x = a f := by
  classical
  have hr : Set.range (fun f : F ↦ f.val) = (F : Set (Sec s W₀)) := by
    ext x
    simp
  exact affine_descent_of_eq s V (le_refl W₀) p hAff hV (fun f : F ↦ f.val)
    (hr.symm ▸ hF) (fun f ↦ X.basicOpen (secToΓ s W₀ f.val))
    (fun f ↦ (inf_eq_right.mpr (X.basicOpen_le _)).symm)
    (fun f ↦ X.basicOpen_le (secToΓ s W₀ f.val)) a ha

omit hU in
/-- Coherent degree-two classes on an affine open are separated for every open cover. -/
theorem coherent_eq_of_open_cover (hAff : IsAffineOpen W₀) (hV : ∀ i, IsAffineOpen (V i))
    {ι : Type} (T : ι → X.Opens) (hle : ∀ i, T i ≤ W₀) (hcov : ⨆ i, T i = W₀)
    (x y : coherentTwo s V p W₀)
    (hxy : ∀ i, coherentRes s V p (hle i) x = coherentRes s V p (hle i) y) : x = y := by
  let G : Set Γ(X, W₀) := {a | ∃ i, X.basicOpen a ≤ T i}
  have hG : Ideal.span G = ⊤ := by
    apply hAff.self_le_iSup_basicOpen_iff.mp
    intro z hz
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.symm ▸ hz)
    obtain ⟨a, ha, hza⟩ := hAff.exists_basicOpen_le ⟨z, hi⟩ hz
    exact Opens.mem_iSup.mpr ⟨⟨a, i, ha⟩, hza⟩
  let e := secToΓ s W₀
  have hspan : Ideal.span (e.symm '' G) = ⊤ :=
    (Ideal.map_span e.symm.toRingHom G).symm.trans
      ((congrArg (Ideal.map e.symm.toRingHom) hG).trans (Ideal.map_top _))
  let := coherentTwoModule s V (le_refl W₀) p
  apply sub_eq_zero.mp
  apply (Submodule.mem_bot (Sec s W₀)).mp
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem (⊥ : Submodule (Sec s W₀)
    (coherentTwo s V p W₀)) (e.symm '' G) hspan (x - y)
  rintro ⟨_, a, ⟨i, hai⟩, rfl⟩
  have hzero : coherentRes s V p (X.basicOpen_le a) (x - y) = 0 := by
    have hi : coherentRes s V p (hle i) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hh := congrArg (coherentRes s V p hai) hi
    simpa only [coherentRes_comp, map_zero] using hh
  have he : secToΓ s W₀ (e.symm a) = a := e.apply_symm_apply a
  let D := X.basicOpen (secToΓ s W₀ (e.symm a))
  let hD : D ≤ W₀ := X.basicOpen_le _
  let := coherentTwoModule s V hD p
  have hl : IsLocalizedModule (Submonoid.powers (e.symm a))
      (coherentResA s V (le_refl W₀) p hD) :=
    coherentRes_basicOpen_isLocalizedModule s V p hAff hV (e.symm a)
  have hz : coherentResA s V (le_refl W₀) p hD (x - y) = 0 := by
    rw [coherentResA_apply]
    have hEq : D = X.basicOpen a := congrArg X.basicOpen he
    calc
      coherentRes s V p hD (x - y) =
          coherentRes s V p (le_of_eq hEq)
            (coherentRes s V p (X.basicOpen_le a) (x - y)) :=
        (coherentRes_comp s V p (X.basicOpen_le a) (le_of_eq hEq) _).symm
      _ = coherentRes s V p (le_of_eq hEq) 0 :=
        congrArg (coherentRes s V p (le_of_eq hEq)) hzero
      _ = 0 := map_zero _
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff
    (Submonoid.powers (e.symm a)) (coherentResA s V (le_refl W₀) p hD)).mp hz
  exact ⟨n, hn⟩

end AffineLocalization

section OverlapCover

private theorem smoothChart_normalization_range (a : SmoothIncidenceChart) :
    (smoothAmbientToNormalization 0 a.i a.j a.hij a.r a.hr a.v).opensRange =
      (ambientProjectionChart 0).basicOpen
        (ambientPolynomialMap 0 (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)) := by
  let A := AmbientChartRing 0
  let B := SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v
  let d := ambientPolynomialMap 0 (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)
  let : IsLocalization.Away d B := smoothAmbient_isLocalization 0 a.i a.j a.hij a.r a.hr a.v
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    IsOpenImmersion.of_isLocalization (R := A) (S := B) d
  have hr : (Spec.map (CommRingCat.ofHom (algebraMap A B))).opensRange =
      PrimeSpectrum.basicOpen d := by
    apply Opens.ext
    exact PrimeSpectrum.localization_away_comap_range B d
  simp only [smoothAmbientToNormalization, Scheme.Hom.opensRange_comp, hr]
  exact (Scheme.Hom.inv_image (Scheme.isoSpec (ambientProjectionChart 0))
    (PrimeSpectrum.basicOpen d)).trans
      (Scheme.toSpecΓ_preimage_basicOpen (ambientProjectionChart 0) d)

private theorem W_chart_le_smooth (a : SmoothIncidenceChart) :
    W (chartDenominator a) ≤ smoothAmbientOpen 0 a.i a.j a.hij a.r a.hr a.v := by
  have hW : W (chartDenominator a) =
      normalizationMap ''ᵁ (ambientProjectionChart 0).basicOpen
        (overlapPolynomialSections
          (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)) := by
    rw [Scheme.image_basicOpen]
    exact congrArg ambientXL.basicOpen
      (congrArg ((normalizationMap.appIso normalizationOverlap).inv.hom)
        (overlapChartSections_polynomial
          (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)))
  have hb : (ambientProjectionChart 0).basicOpen
      (overlapPolynomialSections (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)) =
        normalizationOverlap ⊓ (ambientProjectionChart 0).basicOpen
          (ambientPolynomialMap 0 (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)) :=
    (ambientProjectionChart 0).basicOpen_res _ (homOfLE le_top).op
  rw [hW, hb]
  change normalizationMap ''ᵁ _ ≤
    (smoothAmbientChart 0 a.i a.j a.hij a.r a.hr a.v).opensRange
  simp only [smoothAmbientChart_eq_normalization, Scheme.Hom.opensRange_comp,
    smoothChart_normalization_range]
  exact normalizationMap.image_mono inf_le_right

/-- The denominator chart inherits the frozen smooth differential coordinates. -/
def overlapDenominatorChart (a : SmoothIncidenceChart) :
    CurveDifferentialChart (W (chartDenominator a)) :=
  curveChart_restrict (smoothAmbientDifferentialChart 0 a.i a.j a.hij a.r a.hr a.v)
    (W_isAffine _) (W_chart_le_smooth a)

private def overlapUnitCover : {F : Finset S //
    (F : Set S) ⊆ Set.range chartDenominator ∪ (overlapCurveIdeal : Set S) ∧
      Ideal.span (F : Set S) = ⊤} :=
  ⟨exists_finite_overlap_unit_cover.choose, exists_finite_overlap_unit_cover.choose_spec⟩

private abbrev OverlapCoverIndex := overlapUnitCover.val

private def coverSection (i : OverlapCoverIndex) : Sec sAmbientXL X₀₁ :=
  overlapOn le_rfl i.val

private theorem coverSection_span : Ideal.span (Set.range coverSection) = ⊤ := by
  have hr : Set.range coverSection =
      (overlapOn le_rfl) '' (overlapUnitCover.val : Set S) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.property, hi⟩,
      fun ⟨g, hg, he⟩ ↦ ⟨⟨g, hg⟩, he⟩⟩
  rw [hr, ← Ideal.map_span, overlapUnitCover.property.2, Ideal.map_top]

private theorem coverRegular (i : OverlapCoverIndex) : RegularData (W i.val) (W_isAffine _) := by
  rcases overlapUnitCover.property.1 i.property with ⟨a, ha⟩ | hg
  · rw [← ha]
    exact regularData_of_chart (overlapDenominatorChart a)
  · exact Or.inl (W_le_complement i.val hg)

private theorem cover_principal (i : OverlapCoverIndex) :
    W i.val = X₀₁ ⊓ ambientXL.basicOpen (secToΓ sAmbientXL X₀₁ (coverSection i)) :=
  (W_eq_basicOpen i.val).trans (inf_eq_right.mpr (ambientXL.basicOpen_le _)).symm

private theorem overlap_glue_unique (θ : OverlapSource) :
    ∃! x : OverlapNormalRow, ∀ i : OverlapCoverIndex,
      coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap i.val) x =
        localOverlapNormalImage (W_le_overlap i.val) θ := by
  apply affine_descent_of_eq sAmbientXL CW.toAmbient (le_refl X₀₁) 6 X₀₁_isAffine
    CW.toAmbient_isAffine coverSection coverSection_span (fun i ↦ W i.val) cover_principal
    (fun i ↦ W_le_overlap i.val) (fun i ↦ localOverlapNormalImage (W_le_overlap i.val) θ)
  intro i j
  exact localOverlapNormalImage_compatible (W_le_overlap i.val) (W_le_overlap j.val)
    (W_isAffine _) (W_isAffine _) (coverRegular i) (coverRegular j) θ

private def gluedValue (θ : OverlapSource) : OverlapNormalRow :=
  (overlap_glue_unique θ).exists.choose

private theorem gluedValue_restrict (θ : OverlapSource) (i : OverlapCoverIndex) :
    coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap i.val) (gluedValue θ) =
      localOverlapNormalImage (W_le_overlap i.val) θ :=
  (overlap_glue_unique θ).exists.choose_spec i

/-- The unique coherent normal image obtained by affine partition-of-unity descent. -/
def gluedOverlapNormalImage : OverlapSource →ₗ[GenericField] OverlapNormalRow where
  toFun := gluedValue
  map_add' θ η := by
    apply (overlap_glue_unique (θ + η)).unique
      ((overlap_glue_unique (θ + η)).exists.choose_spec)
    intro i
    rw [map_add, gluedValue_restrict, gluedValue_restrict, map_add]
  map_smul' a θ := by
    apply (overlap_glue_unique (a • θ)).unique
      ((overlap_glue_unique (a • θ)).exists.choose_spec)
    intro i
    rw [map_smul, gluedValue_restrict, map_smul, RingHom.id_apply]

private theorem gluedOverlapNormalImage_restrict_cover (θ : OverlapSource)
    (i : OverlapCoverIndex) :
    coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap i.val)
      (gluedOverlapNormalImage θ) = localOverlapNormalImage (W_le_overlap i.val) θ :=
  gluedValue_restrict θ i

/-- On every affine regular-data subopen the glued image is the given local map. -/
theorem gluedOverlapNormalImage_restrict_regular {T : ambientXL.Opens} (hT : T ≤ X₀₁)
    (hAff : IsAffineOpen T) (hD : RegularData T hAff) (θ : OverlapSource) :
    coherentRes sAmbientXL CW.toAmbient 6 hT (gluedOverlapNormalImage θ) =
      localOverlapNormalImage hT θ := by
  apply coherent_eq_of_principal_cover sAmbientXL CW.toAmbient hT 6 hAff
    CW.toAmbient_isAffine coverSection coverSection_span (fun i ↦ T ⊓ W i.val)
    (fun i ↦ congrArg (T ⊓ ·) (W_eq_basicOpen i.val)) (fun _ ↦ inf_le_left)
  intro i
  have hIAff := hAff.inf (W_isAffine i.val)
  have hID := regularData_mono hAff hIAff inf_le_left hD
  calc
    coherentRes sAmbientXL CW.toAmbient 6 inf_le_left
        (coherentRes sAmbientXL CW.toAmbient 6 hT (gluedOverlapNormalImage θ)) =
      coherentRes sAmbientXL CW.toAmbient 6
        ((inf_le_left : T ⊓ W i.val ≤ T).trans hT) (gluedOverlapNormalImage θ) :=
          coherentRes_comp sAmbientXL CW.toAmbient 6 hT inf_le_left _
    _ = coherentRes sAmbientXL CW.toAmbient 6 inf_le_right
        (coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap i.val)
          (gluedOverlapNormalImage θ)) :=
      (coherentRes_comp sAmbientXL CW.toAmbient 6 (W_le_overlap i.val) inf_le_right _).symm
    _ = coherentRes sAmbientXL CW.toAmbient 6 inf_le_right
        (localOverlapNormalImage (W_le_overlap i.val) θ) :=
      congrArg (coherentRes sAmbientXL CW.toAmbient 6 inf_le_right)
        (gluedOverlapNormalImage_restrict_cover θ i)
    _ = localOverlapNormalImage
        ((inf_le_left : T ⊓ W i.val ≤ T).trans hT) θ :=
      localOverlapNormalImage_restrict (W_le_overlap i.val) inf_le_right
        (W_isAffine _) hIAff (coverRegular i) hID θ
    _ = coherentRes sAmbientXL CW.toAmbient 6 inf_le_left
        (localOverlapNormalImage hT θ) :=
      (localOverlapNormalImage_restrict hT inf_le_left hAff hIAff hD hID θ).symm

/-- Restriction agrees with every prescribed incidence-chart normal image. -/
theorem gluedOverlapNormalImage_restrict_chart (a : SmoothIncidenceChart) (θ : OverlapSource) :
    coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap (chartDenominator a))
      (gluedOverlapNormalImage θ) =
        localOverlapNormalImage (W_le_overlap (chartDenominator a)) θ :=
  gluedOverlapNormalImage_restrict_regular (W_le_overlap _) (W_isAffine _)
    (regularData_of_chart (overlapDenominatorChart a)) θ

/-- The restriction is the positive map for the actual inherited differential chart. -/
theorem gluedOverlapNormalImage_restrict_chart_map (a : SmoothIncidenceChart) (θ : OverlapSource) :
    coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap (chartDenominator a))
      (gluedOverlapNormalImage θ) =
        curveChartNormalMap (overlapDenominatorChart a) 3
          (overlapSourceRestrict (W_le_overlap (chartDenominator a)) θ) :=
  (gluedOverlapNormalImage_restrict_chart a θ).trans
    (LinearMap.congr_fun (localOverlapNormalImage_eq_chart
      (W_le_overlap (chartDenominator a)) (overlapDenominatorChart a)) θ)

/-- The glued normal image vanishes on every principal open in the curve ideal. -/
theorem gluedOverlapNormalImage_restrict_complement (g : S) (hg : g ∈ overlapCurveIdeal)
    (θ : OverlapSource) :
    coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap g) (gluedOverlapNormalImage θ) = 0 :=
  W_coherentTwo_eq_zero g hg 6 _

/-- Every retained outer zero-cochain coefficient is the restriction of the glued class. -/
theorem gluedOverlapNormalImage_restrict_cochain (θ : OverlapSource)
    (α : Fin 1 → Fin coverSize) :
    coherentRes sAmbientXL CW.toAmbient 6 (overlapInter_le α)
      (gluedOverlapNormalImage θ) = overlapNormalCochain θ α :=
  gluedOverlapNormalImage_restrict_regular (overlapInter_le α)
    (restrictedInter_isAffine .overlap α) (restrictedInter_regular_data .overlap α) θ

/-- In particular this holds for every single member of the retained overlap cover. -/
theorem gluedOverlapNormalImage_restrict_member (θ : OverlapSource) (i : Fin coverSize) :
    coherentRes sAmbientXL CW.toAmbient 6 (overlapInter_le (fun _ : Fin 1 ↦ i))
      (gluedOverlapNormalImage θ) = overlapNormalCochain θ (fun _ ↦ i) :=
  gluedOverlapNormalImage_restrict_cochain θ (fun _ ↦ i)

/-- The retained outer zero-cochain determines its affine global coefficient uniquely. -/
theorem gluedOverlapNormalImage_unique_cochain (θ : OverlapSource) (x : OverlapNormalRow)
    (hx : ∀ α : Fin 1 → Fin coverSize,
      coherentRes sAmbientXL CW.toAmbient 6 (overlapInter_le α) x = overlapNormalCochain θ α) :
    x = gluedOverlapNormalImage θ := by
  apply coherent_eq_of_open_cover sAmbientXL CW.toAmbient 6 X₀₁_isAffine
    CW.toAmbient_isAffine (restrictedFamily .overlap) (fun _ ↦ inf_le_left)
    (restrictedFamily_covers .overlap)
  intro i
  have hEq : opensInter (restrictedFamily .overlap) (fun _ : Fin 1 ↦ i) =
      restrictedFamily .overlap i :=
    le_antisymm (opensInter_le (restrictedFamily .overlap) (fun _ : Fin 1 ↦ i) 0)
      (le_iInf fun _ ↦ le_rfl)
  have hh := congrArg (coherentRes sAmbientXL CW.toAmbient 6 (le_of_eq hEq.symm))
    ((hx (fun _ ↦ i)).trans
      (gluedOverlapNormalImage_restrict_member θ i).symm)
  simpa only [coherentRes_comp] using hh

end OverlapCover

end QcrGysinBTGluedOverlapClose
