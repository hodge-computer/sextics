import Proposal.GeometricRelativeColumnCharts
import Proposal.GeometricRelativeCoefficientQuotient
import Proposal.GeometricRelativeHodgePullback
import Proposal.GeometricWeightedChartSectionAlgebra

/-! The coefficient-relative Čech class on the normalized gradient charts of the projective sextic. -/

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase equation coordinateOpen equation_homogeneous)
open CycleQ2GenericDoublePoleAtlas (indices chartIndex normalIndex)
open CycleQ2WeightedChartTransition (gradientOpen gradientOpen_le evaluateAlg)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2MarkedColumnSpread (upperNumerator)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)

abbrev patch (i : Fin 16) := gradientOpen φ (chartIndex i) (indices i).2
abbrev coords (a : Fin 4) (W : (threefold φ).Opens) (ha : W ≤ coordinateOpen φ a) :=
  fun j : Fin 5 => evaluateAlg φ a W ha (X j)
abbrev invs (a : Fin 4) (W : (threefold φ).Opens) (ha : W ≤ coordinateOpen φ a) :=
  fun j : Fin 5 => Ring.inverse (evaluateAlg φ a W ha (pderiv j (equation φ)))

private theorem eval_eq (a : Fin 4) (W : (threefold φ).Opens) (ha : W ≤ coordinateOpen φ a) :
    aeval (coords φ a W ha) = evaluateAlg φ a W ha :=
  (aeval_unique (evaluateAlg φ a W ha)).symm

private theorem unit_eq (a : Fin 4) (W : (threefold φ).Opens) (ha : W ≤ coordinateOpen φ a)
    (i : Fin 16) (hi : W ≤ patch φ i) :
    invs φ a W ha (normalIndex i) * aeval (coords φ a W ha) (pderiv (normalIndex i) (equation φ)) = 1 := by
  rw [eval_eq]
  exact Ring.inverse_mul_cancel _ (CycleQ2WeightedChartTransition.normal_unit_in_frame φ (chartIndex i) a (indices i).2 W ha hi)

private theorem numerator_weight (n : Fin 33) : (numerator φ n).IsWeightedHomogeneous geometricWeight 6 := by
  intro m hm
  apply (weightedHomogeneousComponent_isWeightedHomogeneous (w := geometricWeight) 6 _ : (upperNumerator n).IsWeightedHomogeneous geometricWeight 6)
  intro h
  apply hm
  simpa only [numerator, coeff_map, upperNumerator] using (congrArg φ h).trans (map_zero φ)

def edge (n : Fin 33) (a : Fin 4) (W : (threefold φ).Opens) (ha : W ≤ coordinateOpen φ a)
    (i j : Fin 16) : deRhamSec (toBase φ) W 2 :=
  CycleQ2WeightedCechEdges.OverRing.edgeForm R geometricWeight (coords φ a W ha) (invs φ a W ha)
    (aeval (coords φ a W ha) (numerator φ n)) (normalIndex i) (normalIndex j)

/-- The normalized projective-chart expression uses the same relative edge
that specializes at both the marked point and the generic point. -/
theorem edge_eq_chart (n : Fin 33) (a : Fin 4) (W : (threefold φ).Opens)
    (ha : W ≤ coordinateOpen φ a) (i j : Fin 16) :
    edge φ n a W ha i j = chartEdge φ (coords φ a W ha) n (normalIndex i) (normalIndex j) := by
  have h : invs φ a W ha = inverseNormal φ (coords φ a W ha) := by
    funext l
    unfold invs inverseNormal
    rw [← pderiv_map, eval_eq]
    rfl
  rw [edge, h]
  rfl

private theorem change_frame (n : Fin 33) (a b : Fin 4) (W U : (threefold φ).Opens)
    (ha : W ≤ coordinateOpen φ a) (hb : U ≤ coordinateOpen φ b) (h : U ≤ W)
    (i j : Fin 16) (hi : W ≤ patch φ i) (hj : W ≤ patch φ j) :
    deRhamSecRes (toBase φ) h 2 (edge φ n a W ha i j) = edge φ n b U hb i j := by
  let z : (Sec (toBase φ) U)ˣ := CycleQ2HodgeTwistRatios.transition φ a b U (h.trans ha) hb
  refine CycleQ2WeightedCechEdges.OverRing.edgeForm_changeFrame R (secRes (toBase φ) h) z
    (coords φ a W ha) (invs φ a W ha) (coords φ b U hb) (invs φ b U hb) ?_ (equation φ) (numerator φ n) (equation_homogeneous φ) (numerator_weight φ n) (normalIndex i) (normalIndex j)
    (unit_eq φ a W ha i hi) (unit_eq φ a W ha j hj) (unit_eq φ b U hb i (h.trans hi)) (unit_eq φ b U hb j (h.trans hj))
  · funext l
    exact (CycleQ2WeightedChartTransition.evaluate_restrict φ a W ha U h (X l)).trans
      (CycleQ2WeightedChartTransition.coordinates_change φ a b U (h.trans ha) hb l)

private theorem frame_le (i : Fin 16) {W : (threefold φ).Opens} (hi : W ≤ patch φ i) :
    W ≤ coordinateOpen φ (chartIndex i) := hi.trans (gradientOpen_le φ _ _)

def ordered (n : Fin 33) (i j : Fin 16) (W : (threefold φ).Opens) (hi : W ≤ patch φ i) (_hj : W ≤ patch φ j) :=
  edge φ n (chartIndex i) W (frame_le φ i hi) i j

theorem restrict_ordered (n : Fin 33) (i j : Fin 16) (W U : (threefold φ).Opens)
    (hi : W ≤ patch φ i) (hj : W ≤ patch φ j) (h : U ≤ W) :
    deRhamSecRes (toBase φ) h 2 (ordered φ n i j W hi hj) = ordered φ n i j U (h.trans hi) (h.trans hj) :=
  change_frame φ n _ _ W U _ _ h _ _ hi hj

theorem triangle (n : Fin 33) (i j k : Fin 16) (W : (threefold φ).Opens)
    (hi : W ≤ patch φ i) (hj : W ≤ patch φ j) (hk : W ≤ patch φ k) :
    ordered φ n j k W hj hk - ordered φ n i k W hi hk + ordered φ n i j W hi hj = 0 := by
  let a := chartIndex i
  let ha := frame_le φ i hi
  have e := change_frame φ n (chartIndex j) a W W (frame_le φ j hj) ha le_rfl j k hj hk
  rw [deRhamSecRes_id, LinearMap.id_apply] at e
  change edge φ n (chartIndex j) W _ j k - edge φ n a W ha i k + edge φ n a W ha i j = 0
  rw [e]
  let hF : aeval (coords φ a W ha) (equation φ) = 0 := by
    rw [eval_eq]; exact CycleQ2WeightedChartTransition.evaluate_equation φ a W ha
  have hu (l : Fin 16) (hl : W ≤ patch φ l) :
      IsUnit (aeval (coords φ a W ha) (MvPolynomial.map φ (pderiv (normalIndex l) CycleQ2GenericSexticGradient.universalF))) := by
    rw [← pderiv_map, eval_eq]
    exact CycleQ2WeightedChartTransition.normal_unit_in_frame φ (chartIndex l) a (indices l).2 W ha hl
  simp only [edge_eq_chart]
  exact chart_triangle φ (coords φ a W ha) n _ _ _ hF (hu i hi) (hu j hj) (hu k hk)

def row (n : Fin 33) : cechObj (toBase φ) (patch φ) 2 1 :=
  fun α => ordered φ n (α 0) (α 1) _ (opensInter_le _ α 0) (opensInter_le _ α 1)

/-- On a double overlap the specialized row can be evaluated in any
coordinate frame containing the overlap. -/
theorem row_change_base_in_frame (n : Fin 33) (α : Fin 2 → Fin 16)
    (a : Fin 4) (ha : opensInter (patch φ) α ≤ coordinateOpen φ a)
    {L S : Type} [CommRing L] [CommRing S] [Algebra R L] [Algebra L S] [Algebra R S]
    [IsScalarTower R L S] (g : Sec (toBase φ) (opensInter (patch φ) α) →ₐ[R] S) :
    CycleQ2MarkedRelativeResidue.OverRing.relative R L 2 (deRhamMap g 2 (row φ n α)) =
      chartEdge ((algebraMap R L).comp φ)
        (g ∘ coords φ a _ ha)
        n (normalIndex (α 0)) (normalIndex (α 1)) := by
  let W := opensInter (patch φ) α
  have unit_normal (j : Fin 2) :
      IsUnit (aeval (coords φ a W ha) (MvPolynomial.map φ (pderiv (normalIndex (α j))
        CycleQ2GenericSexticGradient.universalF))) := by
    rw [← pderiv_map, eval_eq]
    exact CycleQ2WeightedChartTransition.normal_unit_in_frame φ _ a _ W ha (opensInter_le _ α j)
  have h := change_frame φ n (chartIndex (α 0)) a W W
    (frame_le φ (α 0) (opensInter_le _ α 0)) ha le_rfl _ _
    (opensInter_le _ α 0) (opensInter_le _ α 1)
  rw [deRhamSecRes_id, LinearMap.id_apply] at h
  change CycleQ2MarkedRelativeResidue.OverRing.relative R L 2
    (deRhamMap g 2 (edge φ n (chartIndex (α 0)) W _ (α 0) (α 1))) = _
  rw [h, edge_eq_chart]
  exact change_base φ _ g n _ _ (unit_normal 0) (unit_normal 1)

/-- Pulling the projective row to another coefficient algebra evaluates its two
normalized coordinates on the very same overlap. -/
theorem row_change_base (n : Fin 33) (α : Fin 2 → Fin 16)
    {L S : Type} [CommRing L] [CommRing S] [Algebra R L] [Algebra L S] [Algebra R S]
    [IsScalarTower R L S] (g : Sec (toBase φ) (opensInter (patch φ) α) →ₐ[R] S) :
    CycleQ2MarkedRelativeResidue.OverRing.relative R L 2 (deRhamMap g 2 (row φ n α)) =
      chartEdge ((algebraMap R L).comp φ)
        (g ∘ coords φ (chartIndex (α 0)) _ (frame_le φ (α 0) (opensInter_le _ α 0)))
        n (normalIndex (α 0)) (normalIndex (α 1)) :=
  row_change_base_in_frame φ n α (chartIndex (α 0))
    (frame_le φ (α 0) (opensInter_le _ α 0)) g

/-- Evaluate the row in the relative differentials of a scheme over a
quotient of the original coefficient ring. -/
theorem row_over_quotient (n : Fin 33) (α : Fin 2 → Fin 16)
    {L : Type} [CommRing L] (a : R →+* L) (ha : Function.Surjective a)
    {X : Scheme} (s : X ⟶ Spec (CommRingCat.of L)) (W : X.Opens)
    (g : Sec (toBase φ) (opensInter (patch φ) α) →ₐ[R] Sec (s ≫ Spec.map (CommRingCat.ofHom a)) W) :
    CycleQ2RelativeCoefficientQuotient.quotientForms a s W ha 2 (deRhamMap g 2 (row φ n α)) =
      chartEdge (B := Sec s W) (a.comp φ) (g ∘ coords φ (chartIndex (α 0)) _ (frame_le φ (α 0) (opensInter_le _ α 0)))
        n (normalIndex (α 0)) (normalIndex (α 1)) := by
  let : Algebra R L := a.toAlgebra
  let : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let : IsScalarTower R L (Sec s W) :=
    IsScalarTower.of_algebraMap_eq' (CycleQ2RelativeCoefficientQuotient.section_scalars a s W)
  exact row_change_base (L := L) (S := Sec s W) φ n α g

/-- The formula persists on the full preimage of each overlap under a scheme
morphism whose structure map factors through the quotient of coefficients. -/
theorem pull_row_over_quotient (n : Fin 33) (α : Fin 2 → Fin 16)
    {L : Type} [CommRing L] (a : R →+* L) (ha : Function.Surjective a)
    {X : Scheme} (s : X ⟶ Spec (CommRingCat.of L)) (f : X ⟶ threefold φ)
    (hf : f ≫ toBase φ = s ≫ Spec.map (CommRingCat.ofHom a)) :
    let U := fun i => f ⁻¹ᵁ patch φ i
    let g := CycleQ2RelativeHodgePullback.preimageSections hf (patch φ) α
    CycleQ2RelativeCoefficientQuotient.quotientRow a s U ha 2 1
      (CycleQ2RelativeHodgePullback.pull hf U (patch φ) id (fun _ => le_rfl) 2 1 (row φ n)) α =
      chartEdge (B := Sec s (opensInter U α)) (a.comp φ)
        (g ∘ coords φ (chartIndex (α 0)) _ (frame_le φ (α 0) (opensInter_le _ α 0)))
        n (normalIndex (α 0)) (normalIndex (α 1)) := by
  exact row_over_quotient φ n α a ha s _
    (CycleQ2RelativeHodgePullback.preimageSections hf (patch φ) α)

theorem closed (n : Fin 33) : cechDiff (toBase φ) (patch φ) 2 1 (row φ n) = 0 := by
  funext α
  change (∑ k : Fin 3, (-1 : ℤ)^k.val • deRhamSecRes (toBase φ)
    (opensInter_le_face (patch φ) α k) 2 ((row φ n) (α ∘ k.succAbove))) = 0
  rw [Fin.sum_univ_three]
  simp only [row, restrict_ordered]
  change (1 : ℤ) • ordered φ n (α 1) (α 2) _ _ _ + (-1 : ℤ) • ordered φ n (α 0) (α 2) _ _ _ +
    (1 : ℤ) • ordered φ n (α 0) (α 1) _ _ _ = 0
  simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using
    triangle φ n (α 0) (α 1) (α 2) (opensInter (patch φ) α) (opensInter_le _ α 0)
      (opensInter_le _ α 1) (opensInter_le _ α 2)

/-- The coherent Čech class on the union of the sixteen gradient patches. -/
def hodgeClass (n : Fin 33) :=
  (cechCohomComplex (toBase φ) (patch φ) 2).mkH 1 (row φ n) (closed φ n)

end CycleQ2RelativeColumn

#print axioms CycleQ2RelativeColumn.hodgeClass
#print axioms CycleQ2RelativeColumn.row_change_base
#print axioms CycleQ2RelativeColumn.row_over_quotient
#print axioms CycleQ2RelativeColumn.pull_row_over_quotient
