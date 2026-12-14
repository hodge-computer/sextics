import Proposal.IncidenceCupHyperplaneLinearPencil
import Proposal.IncidenceCupGenericEdge
import Proposal.IncidenceCupGlobal

section

/-!
# Restriction of the regular hyperplane edge to the pencil

A regular one-form on the time open whose generic restriction gives the
chosen differential basis defines an ambient logarithmic edge. Pulling this
edge along the generic test surface gives the normalized pencil class on
the same cover as the restricted first column.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceSupported.Hyperplane

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2RelativeHodgePencil (lineMap)
open CycleQ2ProjectiveLineStructure (structureMap)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2IncidenceBoundaryProjection (baseEquiv)
open CycleQ2IncidenceTimeTrace (logClass)
open CycleQ2MarkedTimeCohomology (forgetTime)
open scoped KaehlerDifferential

variable {K : Type} [Field K] {X P Z T : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
  {sZ : Z ⟶ Spec (CommRingCat.of K)} {p : P ⟶ X} (hp : p ≫ sX = sP)

section Time

variable {sT : T ⟶ Spec (CommRingCat.of K)} {u : T ⟶ P} (hu : u ≫ sP = sT)
  {L : Type} [Field L] [Algebra K L]
  {sL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)} (hL : sL = specBase K L)
  {l : T ⟶ Spec (CommRingCat.of L)} (hl : l ≫ sL = sT)
  {v : Spec (CommRingCat.of L) ⟶ X} (hv : v ≫ sX = sL) (ht : u ≫ p = l ≫ v)
  (ω : deRhamSec sX ⊤ 1) (e : Module.Basis (Fin 1) L Ω[L⁄K])

include ht in
omit [Algebra K L] in
private theorem time_square :
    (secPullback hu (le_preimage_top u ⊤)).comp (secPullback hp (le_preimage_top p ⊤)) =
    (secPullback hl (le_preimage_top l ⊤)).comp (secPullback hv (le_preimage_top v ⊤)) := by
  apply AlgHom.ext
  intro a
  refine (KunnethPullbackAux.appLE_appLE_apply u p ⊤ ⊤ ⊤ (le_preimage_top p ⊤)
    (le_preimage_top u ⊤) a).trans ?_
  rw [KunnethPullbackAux.appLE_eq_of_eq ht]
  exact (KunnethPullbackAux.appLE_appLE_apply l v ⊤ ⊤ ⊤ (le_preimage_top v ⊤)
    (le_preimage_top l ⊤) a).symm

include ht in
theorem negativeTime_generic
    (hω : deRhamMap (secPullback hv (le_preimage_top v ⊤)) 1 ω =
      deRhamMap (baseEquiv sL hL).toAlgHom 1
        (⟨ExteriorAlgebra.ι L (e 0), by simp⟩ : deRhamModule K L 1)) :
    deRhamMap (secPullback hu (le_preimage_top u ⊤)) 1
      (-deRhamMap (secPullback hp (le_preimage_top p ⊤)) 1 ω) = negativeTime hL hl e := by
  rw [map_neg, ← LinearMap.comp_apply, ← deRhamMap_comp, time_square hp hu hl hv ht,
    deRhamMap_comp, LinearMap.comp_apply, hω, ← LinearMap.comp_apply, ← deRhamMap_comp]
  rfl

end Time

variable {g : Z ⟶ P} [IsClosedImmersion g] (hg : g ≫ sP = sZ) (U : FinAffineCover P)
  {B : Type} [CommRing B] (t : Z ⟶ Spec (CommRingCat.of B))
  (f : T ⟶ Z) (L : Type) [Field L] [Algebra B L] [Algebra K L]
  (sL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (hL : sL = specBase K L)
  (π : T ⟶ pullback sL (structureMap K)) [IsFinite π] [T.IsSeparated]
  (hπ : π ≫ pullback.fst sL (structureMap K) ≫ sL = f ≫ sZ)

variable [Infinite K]
    (cart : IsPullback f (π ≫ pullback.fst sL (structureMap K)) t
      (Spec.map (CommRingCat.ofHom (algebraMap B L))))
    (hU : ∀ i, IsAffineOpen ((f ≫ g) ⁻¹ᵁ U.open_ i))
    {φ : CoeffRing →+* K} (q : P ⟶ threefold φ)
    (v : Spec (CommRingCat.of L) ⟶ X) (hv : v ≫ sX = sL)
    (ht : f ≫ g ≫ p = (π ≫ pullback.fst sL (structureMap K)) ≫ v)
    (ω : deRhamSec sX ⊤ 1) (e : Module.Basis (Fin 1) L Ω[L⁄K])
    (hω : deRhamMap (secPullback hv (le_preimage_top v ⊤)) 1 ω =
      deRhamMap (baseEquiv sL hL).toAlgHom 1
        (⟨ExteriorAlgebra.ι L (e 0), by simp⟩ : deRhamModule K L 1))
    (q' : T ⟶ threefold φ) (hsp : f ≫ g ≫ q = q')
    (a b : Fin 4 → K) (h : ∀ x, q' x ∈ linearOpen φ a ⊔ linearOpen φ b)
    (hline : π ≫ pullback.snd sL (structureMap K) = lineMap φ q' a b h)

local notation "ωP" => -deRhamMap (secPullback hp (le_preimage_top p ⊤)) 1 ω
local notation "W" => FinAffineCover.pullbackOfAffine U (f ≫ g) hU

omit [T.IsSeparated] [Infinite K] in
private theorem class_congr {m : ℕ} (s : T ⟶ Spec (CommRingCat.of K)) (V : Fin m → T.Opens)
    {x y : cechObj s V 2 1} (hx : cechDiff s V 2 1 x = 0) (hy : cechDiff s V 2 1 y = 0)
    (hxy : x = y) :
    (cechCohomComplex s V 2).mkH 1 x hx = (cechCohomComplex s V 2).mkH 1 y hy := by
  subst x
  rfl

include ht hω hsp hline in
/-- The coordinate hyperplane edge evaluates on the generic pencil as its
logarithmic class, with the original ordering of the two coordinates. -/
theorem genericEdgeClass_log
    (ι : Fin U.m → Fin 4) (hι : ∀ i, U.open_ i ≤ q ⁻¹ᵁ coordinateOpen φ (ι i))
    (b' : Fin 4 → K) :
    genericEdgeClass hg U t f L (π ≫ pullback.fst sL (structureMap K)) cart
      (restrictedEdge hg U (ofCoordinates q (ωP) U ι hι b').z
        (ofCoordinates q (ωP) U ι hι b').hz) = logClass sL hL π hπ e (W) := by
  have eq : (f ≫ g) ≫ q = q' := (Category.assoc f g q).trans hsp
  clear hsp
  subst q'
  have hl : (π ≫ pullback.fst sL (structureMap K)) ≫ sL = f ≫ sZ := (Category.assoc π _ _).trans hπ
  have hfg : (f ≫ g) ≫ sP = f ≫ sZ := by rw [Category.assoc, hg]
  let A : Fin U.m → Fin 4 → K := fun i ↦ Pi.single (ι i) (1 : K)
  have hA (i) : U.open_ i ≤ q ⁻¹ᵁ linearOpen φ (A i) := by
    unfold A
    rw [coordinate_eq]
    exact hι i
  have hW (i) : (W).open_ i ≤ ((f ≫ g) ≫ q) ⁻¹ᵁ linearOpen φ (A i) :=
    (f ≫ g).preimage_mono (hA i)
  have hu := negativeTime_generic (K := K) (X := X) (P := P) (T := T) (sX := sX)
    (sP := sP) (sT := f ≫ sZ) (p := p) (u := f ≫ g) (L := L) (sL := sL)
    (l := π ≫ pullback.fst sL (structureMap K)) (v := v)
    (hp := hp) (hu := hfg) (hL := hL) (hl := hl) (hv := hv)
    (ht := (Category.assoc f g p).trans ht) (ω := ω) (e := e) (hω := hω)
  have he := (linearEdge_pull q hfg (ωP) U A hA hU).trans
    (congrArg (fun c : deRhamSec (f ≫ sZ) ⊤ 1 ↦ linearEdge ((f ≫ g) ≫ q) c (W) A hW) hu)
  have hx := linearEdge_closed q (ωP) U A hA
  have hy := linearEdge_closed ((f ≫ g) ≫ q) (negativeTime hL hl e) (W) A hW
  have e₁ := forget_genericEdgeClass hg U t f L (π ≫ pullback.fst sL (structureMap K)) cart _ hx
  have e₂ := class_congr (f ≫ sZ) (inverseOpens (f ≫ g) U)
    (pull_one_closed hfg U 2 _ hx) hy he
  have e₃ := CycleQ2MarkedTimeCohomology.forgetTime_mkH (f ≫ sZ)
    (π ≫ pullback.fst sL (structureMap K)) (W).open_ 2 _ hy
  have e₄ := logClass_eq sL hL π hπ ((f ≫ g) ≫ q) a b h hline e (W) A hW
  exact ((forgetTime (f ≫ sZ) (π ≫ pullback.fst sL (structureMap K))
    (inverseOpens (f ≫ g) U) 2).injective
    (e₁.trans (e₂.trans e₃.symm))).trans e₄.symm

end CycleQ2IncidenceSupported.Hyperplane
end

end

section

/-!
## The generic value of the actual cup from one hyperplane calculation

The scalar used to transport the first column to the pencil logarithm
also transports the generic value of the traced incidence cup to its
value on the coordinate hyperplane edge. Both classes are first compared
on the induced generic cover, so no matching of affine chart choices on
the total space is required.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported
open CycleQ2GenericTraceCorner (genericCover genericCorner)
open CycleQ2MarkedFilteredPullback (pullRow)
open CycleQ2IncidenceBoundaryColumn (edge_closed)
open CycleQ2IncidenceCupRegular (genericVertex)
open CycleQ2CurveOpenGermComparison (toTargetField)
open CycleQ2GenericSmoothCurveGraph (TestSurface)
open CycleQ2IncidenceAtlasClass (testEmbedding testEmbedding_base)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2IncidenceTraceRow (column)

open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))

local notation "Q" => productBase (j ≫ c) ambientToField
local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let := CycleQ2IncidenceAtlasClass.productBase_smooth c j
  let : Smooth (Q) := SmoothOfRelativeDimension.smooth 4 (Q)
  exact LocallyOfFiniteType.isLocallyNoetherian (Q)

local notation "F" => incidenceAtlas V t r c hc j a ha hs

local notation "E" => testEmbedding V t r c hc j a ha
local notation "hE" => testEmbedding_base V t r c hc j a ha

open TopologicalSpace
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2MarkedTimeCohomology (timeScalar)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2GenericHodgeModel (genericHodgeIso)
open CycleQ2GenericTraceCorner (modelCover)
open CycleQ2GenericDoublePoleAtlas (transport_preimage)

variable (U : FinAffineCover D)
local notation "W" => KProdData.cover (A) U genericCover
local notation "g" => spatial (j ≫ c)
local notation "hg" => spatial_over (j ≫ c)

open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2IncidenceAtlasClass (testStructure)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2RelativeHodgePencil (lineMap)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2IncidenceBoundaryProjection (baseEquiv)
open CycleQ2IncidenceBoundaryColumn (edgeClass)
open CycleQ2IncidenceTimeTrace (logClass)
open CycleQ2MarkedTimeCohomology (forgetTime)
open scoped KaehlerDifferential

variable [IsIntegral C] [∀ i, Nonempty (U.open_ i)]

local notation "L" => GenericField c
local notation "p" => (E) ≫ pullback.fst (j ≫ c) ambientToField

local notation "lineBase" => CycleQ2ProjectiveLineStructure.structureMap genericField

/-- Proportionality of the two classes on the pencil suffices for the actual
coefficient over the test open, measured in its function field. -/
theorem genericVertex_hyperplane
    (R : FinAffineCover (pullback (j ≫ c) ambientToField))
    (ν : Refinement (W) R) (ρ : Refinement (incidenceAtlas V t r c hc j a ha hs).V R)
    (σ : Fin R.m → Fin gradientCover.m)
    (hσ : Subordinate (g) R gradientCover σ)
    (w : cechObj (Q) (W).open_ 4 3) (hw : cechDiff (Q) (W).open_ 4 3 w = 0)
    (b : cechObj (Q) R.open_ 4 2)
    (hb : ν.cochainMap 4 3 w - row V t r c hc j a ha hs R ρ σ hσ =
      cechDiff (Q) R.open_ 4 2 b) (i : Fin U.m)
    {B : Type} [CommRing B] [IsDomain B] [Algebra B (L)] [IsFractionRing B (L)]
    (m : D ⟶ Spec (CommRingCat.of B)) {T : Scheme.{0}} (f : T ⟶ TestSurface V t a)
    [T.IsSeparated] (sL : Spec (CommRingCat.of (L)) ⟶ Spec (CommRingCat.of genericField))
    (hL : sL = specBase genericField (L))
    (π : T ⟶ pullback sL (lineBase)) [IsFinite π]
    (cart : IsPullback f (π ≫ pullback.fst sL (lineBase)) ((p) ≫ m)
      (Spec.map (CommRingCat.ofHom (algebraMap B (L)))))
    (hι : ∀ r : B, toTargetField c j (U.open_ i) (timeScalar (j ≫ c) m (U.open_ i) r) =
      algebraMap B (L) r)
    (v : Spec (CommRingCat.of (L)) ⟶ D) (hv : v ≫ j ≫ c = sL)
    (ht : f ≫ (E) ≫ pullback.fst (j ≫ c) ambientToField = (π ≫ pullback.fst sL (lineBase)) ≫ v)
    (ω : deRhamSec (j ≫ c) ⊤ 1)
    (e : Module.Basis (Fin 1) (L) Ω[GenericField c⁄genericField])
    (hω : deRhamMap (secPullback hv (le_preimage_top v ⊤)) 1 ω =
      deRhamMap (baseEquiv sL hL).toAlgHom 1
        (⟨ExteriorAlgebra.ι (L) (e 0), by simp⟩ : deRhamModule genericField (L) 1))
    (s' : T ⟶ Spec (CommRingCat.of genericField)) (q' : T ⟶ threefold coeff)
    (hsp : f ≫ (E) ≫ (g) = q') (hes : f ≫ testStructure V t c j a = s')
    (hq' : q' ≫ toBase coeff = s') (hπ : π ≫ pullback.fst sL (lineBase) ≫ sL = s')
    (a₀ a₁ : Fin 4 → genericField) (h : ∀ x, q' x ∈ linearOpen coeff a₀ ⊔ linearOpen coeff a₁)
    (hline : π ≫ pullback.snd sL (lineBase) = lineMap coeff q' a₀ a₁ h)
    (G : FinAffineCover T) (σ' : Fin G.m → Fin gradientCover.m)
    (hσ' : ∀ j, G.open_ j ≤ q' ⁻¹ᵁ gradientCover.open_ (σ' j)) (d : L)
    (hd : d • (forgetTime s' (π ≫ pullback.fst sL (lineBase)) G.open_ 2).symm
      (edgeClass hq' G gradientCover σ' hσ' column) = logClass sL hL π hπ e G)
    (b' : Fin 4 → genericField) :
    letI := testSurface_separated V t r c hc j a ha
    let H := testHyperplane c j U R ν ω b'
    d • genericVertex c j U ((A).traceFamily genericCover genericCorner 1 U w) i =
    deRhamMap (toTargetField c j (U.open_ i)) 1
      ((F).functionalAt (A) U genericCover i genericCorner ν ρ (hE)
        (testEmbedding_ker V t r c hc j a ha hs) (restrictedEdge (hE) R H.z H.hz)) := by
  let := testSurface_separated V t r c hc j a ha
  have : IsAffineHom f := MorphismProperty.of_isPullback cart.flip (isAffineHom_of_isAffine _)
  have hR (k) : IsAffineOpen ((f ≫ (E)) ⁻¹ᵁ R.open_ k) := (R.isAffine k).preimage _
  have hπ' := hπ.trans hes.symm
  have hgen := genericEdgeClass_log_multiple (hE) R ((p) ≫ m) f (L) sL hL π hπ' cart hR
    (hg) gradientCover σ hσ column s' q' hsp hes hq' G σ' hσ' e d hd
  have hlog := Hyperplane.genericEdgeClass_log (A).h₁ (hE) R ((p) ≫ m) f (L) sL hL π
    hπ' cart hR (g) v hv ht ω e hω q' hsp a₀ a₁ h hline
    (fun k ↦ KProdData.coverSnd (mU := U.m) (mV := 4) (ν.index k))
    (coordinate_frames c j U R ν) b'
  exact genericVertex_proportional V t r c hc j a ha hs U R ν ρ σ hσ w hw b hb i
    m f (π ≫ pullback.fst sL (lineBase)) cart hι _ d (hlog.trans hgen.symm)

end CycleQ2IncidenceCupGlobal
end

end
