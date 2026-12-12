import Proposal.GeometricHodgeTwistConstantSections
import Proposal.GeometricRelativeRowSpecialization
import Proposal.GenericNativeHodgeComparison
import Proposal.IncidenceLaurentSpecialization
import Proposal.IncidenceTraceRow
import Proposal.MarkedCoefficientSpread
import Proposal.IncidenceCurveIntegration

/-!
# The gradient opens after coefficient change

On every subopen of a weight-one chart, pulling a homogeneous polynomial
along the projective coefficient morphism evaluates the coefficientwise
image in the new chart. In particular the gradient opens pull back exactly.

Adapted from the torus calculation in GeometricHodgeTwistConstantSections.
Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial
open CycleQ2GeometricHodgeThreefold CycleQ2HodgeTwistCoefficientChange
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2HodgeTwistRatios (normalized)
open CycleQ2WeightedChartTransition (gradientOpen normalOn gradientOpen_le evaluate evaluate_eq_normalized)
open CycleQ2GradedAwaySpecialization (awayMapOfEq_mk)

variable {R S : Type} [CommRing R] [CommRing S] (φ : CoeffRing →+* R) (ρ : R →+* S)
  (i : Fin 4) (U : (threefold φ).Opens) (W : (threefold (ρ.comp φ)).Opens)
  (hU : U ≤ coordinateOpen φ i) (hW : W ≤ coordinateOpen (ρ.comp φ) i)
  (h : W ≤ morphism φ ρ ⁻¹ᵁ U)

theorem pull_normalized {n : ℕ} (p : cone φ) (hp : p ∈ grade φ n) :
    (morphism φ ρ).appLE U W h (normalized φ i p hp U hU) =
      normalized (ρ.comp φ) i (gradedMap φ ρ p) ((gradedMap φ ρ).map_mem hp) W hW := by
  let z : ChartRing φ i := Away.mk (grade φ) (weightOne_mem_grade φ i) n p (by simpa using hp)
  have ht := ConcreteCategory.congr_hom (chart_section_square φ ρ i) z
  change (morphism φ ρ).appLE (coordinateOpen φ i) (coordinateOpen (ρ.comp φ) i)
      (morphism_preimage_coordinate φ ρ i).ge
      (Proj.awayToSection (grade φ) (coord φ i.castSucc) z) =
    Proj.awayToSection (grade (ρ.comp φ)) (coord (ρ.comp φ) i.castSucc) (chartMap φ ρ i z) at ht
  refine (CycleQ2ChartSectionPullback.restriction_square (morphism φ ρ) hU
    (morphism_preimage_coordinate φ ρ i).ge hW h
    (Proj.awayToSection (grade φ) (coord φ i.castSucc) z)).trans ?_
  rw [ht]
  apply congrArg ((threefold (ρ.comp φ)).presheaf.map (homOfLE hW).op)
  apply congrArg (Proj.awayToSection (grade (ρ.comp φ)) (coord (ρ.comp φ) i.castSucc))
  exact awayMapOfEq_mk (gradedMap φ ρ) (coord φ i.castSucc)
    (coord (ρ.comp φ) i.castSucc) (gradedMap_coord φ ρ i.castSucc)
    (weightOne_mem_grade φ i) (weightOne_mem_grade (ρ.comp φ) i) n p (by simpa using hp)

theorem pull_polynomial {n : ℕ} (p : MvPolynomial (Fin 5) R)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    (morphism φ ρ).appLE U W h (evaluate φ i U hU p) =
      evaluate (ρ.comp φ) i W hW (MvPolynomial.map ρ p) := by
  have hs : (MvPolynomial.map ρ p).IsWeightedHomogeneous geometricWeight n := by
    intro d hd
    apply hp
    intro hz
    apply hd
    rw [MvPolynomial.coeff_map, hz, map_zero]
  rw [evaluate_eq_normalized φ i U hU p hp, evaluate_eq_normalized (ρ.comp φ) i W hW _ hs]
  exact pull_normalized φ ρ i U W hU hW h (quotient φ p) (quotient_mem_grade φ p hp)

theorem pull_coordinate (j : Fin 5) :
    (morphism φ ρ).appLE U W h (evaluate φ i U hU (X j)) =
      evaluate (ρ.comp φ) i W hW (X j) := by
  rw [pull_polynomial φ ρ i U W hU hW h _ (isWeightedHomogeneous_X R geometricWeight j),
    MvPolynomial.map_X]

private theorem normal_eq (k : Fin 4) : normalOn φ i k =
    evaluate φ i (coordinateOpen φ i) le_rfl (pderiv (i.castSucc.succAbove k) (equation φ)) := by
  rw [normalOn, ← CycleQ2HodgeEuler.partial_succAbove]
  rfl

theorem pull_normal (k : Fin 4) :
    (morphism φ ρ).appLE _ _ (morphism_preimage_coordinate φ ρ i).ge (normalOn φ i k) =
      normalOn (ρ.comp φ) i k := by
  let j := i.castSucc.succAbove k
  have hb : ∀ l : Fin 5, geometricWeight l ≤ 6 := by intro l; fin_cases l <;> decide
  have hp : (pderiv j (equation φ)).IsWeightedHomogeneous geometricWeight (6 - geometricWeight j) :=
    (equation_homogeneous φ).pderiv (Nat.sub_add_cancel (hb j))
  rw [normal_eq, normal_eq, pull_polynomial φ ρ i _ _ le_rfl le_rfl _ _ hp,
    ← pderiv_map, equation_map]

theorem pull_gradient (k : Fin 4) :
    morphism φ ρ ⁻¹ᵁ gradientOpen φ i k = gradientOpen (ρ.comp φ) i k := by
  have he := Scheme.basicOpen_appLE (morphism φ ρ) _ _ (morphism_preimage_coordinate φ ρ i).ge (normalOn φ i k)
  rw [pull_normal] at he
  have hu : morphism φ ρ ⁻¹ᵁ gradientOpen φ i k ≤ coordinateOpen (ρ.comp φ) i :=
    ((morphism φ ρ).preimage_mono (gradientOpen_le φ i k)).trans (morphism_preimage_coordinate φ ρ i).le
  exact (inf_eq_right.mpr hu).symm.trans he.symm

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.pull_gradient

/-!
## The generic specialized column is the native incidence edge

The pullback of the projective test row from the raw coefficient family
is the edge of the original normalized column in the generic Hodge model,
on the same sixteen opens and in their specified order.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K genericCoeff rawPoint)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2RelativeColumn (patch fiberRow fiberRow_appLE chartEdge edge_eq_chart)
open CycleQ2GenericDoublePoleAtlas (gradientPatch gradientPatch_le_chart gradientCover indices chartIndex normalIndex)
open CycleQ2WeightedChartTransition (gradientOpen_le evaluate)
open CycleQ2HodgeTwistCoefficientChange (morphism)
open CycleQ2IncidenceTraceRow (column)
open CycleQ2GenericHodgeModel (generic_cartesian)

abbrev rawMap := morphism rawPoint genericCoeff
abbrev raw_over : rawMap ≫ toBase rawPoint = toBase coeff ≫ Spec.map (CommRingCat.ofHom genericCoeff) :=
  generic_cartesian.w.symm

theorem generic_patch (i : Fin 16) : rawMap ⁻¹ᵁ patch rawPoint i = gradientPatch i :=
  pull_gradient rawPoint genericCoeff (indices i).1 (indices i).2

private theorem native_edge (i j : Fin 16) (W : (threefold coeff).Opens) (hi : W ≤ gradientPatch i)
    (hj : W ≤ gradientPatch j) :
    chartEdge (B := Sec (toBase coeff) W) coeff
      (fun k => evaluate coeff (chartIndex i) W (hi.trans (gradientPatch_le_chart i)) (MvPolynomial.X k))
      0 (normalIndex i) (normalIndex j) = column.edge i j W hi hj := by
  refine (edge_eq_chart coeff 0 (chartIndex i) W (hi.trans (gradientPatch_le_chart i)) i j).symm.trans ?_
  unfold CycleQ2RelativeColumn.edge
  have he : CycleQ2RelativeColumn.numerator coeff 0 =
      CycleQ2NativeDoublePoleVertex.generic (CycleQ2NativeUpperFrame.upperPolynomial 0) :=
    CycleQ2MarkedColumnSpread.upper_generic 0
  rw [he]
  rfl

abbrev source := fun i => rawMap ⁻¹ᵁ patch rawPoint i

theorem native_row (α : Fin 2 → Fin 16)
    (h : opensInter gradientPatch α ≤ opensInter source α) :
    deRhamSecRes (toBase coeff) h 2 (fiberRow rawPoint genericCoeff (toBase coeff) rawMap raw_over 0 α) =
      column.edges α := by
  let i := α 0
  let j := α 1
  let W := opensInter gradientPatch α
  let O := opensInter (patch rawPoint) α
  have hO : O ≤ coordinateOpen rawPoint (chartIndex i) :=
    (opensInter_le (patch rawPoint) α 0).trans (gradientOpen_le _ _ _)
  have hi := opensInter_le gradientPatch α 0
  have hj := opensInter_le gradientPatch α 1
  have hW : W ≤ coordinateOpen coeff (chartIndex i) := hi.trans (gradientPatch_le_chart i)
  have hwf : W ≤ rawMap ⁻¹ᵁ O := opensInter_preimage_le (f := rawMap) (V := gradientPatch)
    (W := patch rawPoint) (fun l => (generic_patch l).ge) α
  rw [fiberRow_appLE rawPoint genericCoeff (toBase coeff) rawMap raw_over 0 α (chartIndex i) hO W h hwf]
  refine Eq.trans ?_ (native_edge i j W hi hj)
  apply congrArg (fun z : Fin 5 → Sec (toBase coeff) W => chartEdge coeff z 0 (normalIndex i) (normalIndex j))
  funext l
  exact pull_coordinate rawPoint genericCoeff (chartIndex i) O W hO hW hwf l

open CycleQ2RelativeHodgePullback (pull inter_le)
open CycleQ2RelativeColumn (fiberRow_pull pullback_restrict)

variable {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
    (q : X ⟶ threefold coeff) (hq : q ≫ toBase coeff = s)
    (r : X ⟶ threefold rawPoint) (hr : r ≫ toBase rawPoint = s ≫ Spec.map (CommRingCat.ofHom genericCoeff))
    (he : q ≫ rawMap = r)

include he in
theorem patch_eq (i : Fin 16) :
    r ⁻¹ᵁ patch rawPoint i = q ⁻¹ᵁ gradientPatch i := by
  subst r
  rw [Scheme.Hom.comp_preimage, generic_patch]

theorem native_pull :
    let W := fun i => r ⁻¹ᵁ patch rawPoint i
    pull hq W gradientPatch id (fun i => (patch_eq q r he i).le) 2 1 column.edges =
      fiberRow rawPoint genericCoeff s r hr 0 := by
  subst r
  intro W
  refine Eq.trans ?_ (fiberRow_pull genericCoeff hq rawPoint raw_over 0)
  funext α
  let hV := opensInter_mono (V := gradientPatch) (V' := source) (fun i => (generic_patch i).ge) α
  let hw := opensInter_preimage_le q (V := W) (W := gradientPatch)
    (fun i => (patch_eq q _ rfl i).le) α
  change deRhamMap (secPullback hq hw) 2 (column.edges α) = _
  rw [← native_row α hV]
  exact pullback_restrict hq hV hw 2 _

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.native_pull

/-!
## The finite pencil test on the native generic incidence edge

Identify the row specialized from the marked time chart with the coherent
class used to define component values on the generic graph. The comparison uses the
canonical Cartesian square of generic threefolds.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing)

local notation "K" => FractionRing MonicRing

open CycleQ2RelativeColumn (patch projectivePullClass columnPullAgrees specialize_hodgeClass)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2MonicGenericAmbientChart (rawPoint genericCoeff)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericDoublePoleAtlas (gradientCover gradientPatch gradientPatch_cover)
open CycleQ2IncidenceBoundaryColumn (edgeClass edge_closed)
open CycleQ2IncidenceTraceRow (column)
open CycleQ2RelativeRowSpecialization (onClass)
open CycleQ2MarkedTimeCohomology (forgetTime)
open CycleQ2GenericHodgeModel (generic_cartesian)

section Comparison

variable {X Y : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
    (g : Y ⟶ threefold rawPoint) (f : X ⟶ Y)
    (hf : f ≫ g ≫ toBase rawPoint = s ≫ Spec.map (CommRingCat.ofHom genericCoeff))

include hf in
/-- The induced spatial morphism to the generic threefold in its Hodge model. -/
def modelMap : X ⟶ threefold coeff := generic_cartesian.lift s (f ≫ g) ((Category.assoc _ _ _).trans hf).symm

theorem modelMap_over : modelMap s g f hf ≫ toBase coeff = s := generic_cartesian.lift_fst _ _ _

theorem modelMap_raw : modelMap s g f hf ≫ rawMap = f ≫ g := generic_cartesian.lift_snd _ _ _

include hf in
theorem generic_cover :
    (⨆ i, f ⁻¹ᵁ g ⁻¹ᵁ patch rawPoint i) = ⊤ := by
  apply top_unique
  intro x _
  have h : modelMap s g f hf x ∈ ⨆ i, gradientPatch i := by rw [gradientPatch_cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  exact Opens.mem_iSup.mpr ⟨i, (patch_eq _ _ (modelMap_raw s g f hf) i).ge hi⟩

variable (hA : ∀ i, IsAffineOpen (f ⁻¹ᵁ g ⁻¹ᵁ patch rawPoint i))

include hf hA in
def genericCover : FinAffineCover X :=
  ⟨16, fun i => f ⁻¹ᵁ g ⁻¹ᵁ patch rawPoint i, hA, generic_cover s g f hf⟩

/-- The native edge of the generic spatial map on the full gradient cover. -/
abbrev nativeEdge :=
  edgeClass (modelMap_over s g f hf) (genericCover s g f hf hA) gradientCover id
    (fun i => (patch_eq _ _ (modelMap_raw s g f hf) i).le) column

theorem native_class :
    let r := g ≫ toBase rawPoint
    let W := fun i => g ⁻¹ᵁ patch rawPoint i
    let U := fun i => f ⁻¹ᵁ W i
    onClass genericCoeff s r hf U W id (fun _ => le_rfl) 2 (projectivePullClass rawPoint r g rfl 0) =
      nativeEdge s g f hf hA := by
  intro r W U
  have hr : (f ≫ g) ≫ toBase rawPoint = s ≫ Spec.map (CommRingCat.ofHom genericCoeff) :=
    (Category.assoc _ _ _).trans hf
  obtain ⟨hz, he⟩ := specialize_hodgeClass rawPoint genericCoeff s (f ≫ g) hr 0
  have eq := columnPullAgrees rawPoint r g rfl genericCoeff s f hf 0
  have h := native_pull s _ (modelMap_over s g f hf) _ hr (modelMap_raw s g f hf)
  let C := cechCohomComplex s U 2
  refine (eq.trans he).trans ?_
  exact (C.mkH_eq_mkH_iff 1 _ _ hz (edge_closed (modelMap_over s g f hf) (genericCover s g f hf hA)
    gradientCover id (fun i => (patch_eq _ _ (modelMap_raw s g f hf) i).le) column)).mpr
    ((sub_eq_zero.mpr h.symm).symm ▸ Submodule.zero_mem _)

end Comparison

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.native_class
