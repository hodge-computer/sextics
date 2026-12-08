import Proposal.GeometricHodgeEulerSheafCoefficients

/-! # Weighted changes of chart for the normalized hypersurface coordinates -/
noncomputable section

namespace CycleQ2WeightedChartTransition

open AlgebraicGeometry CategoryTheory MvPolynomial
open CycleQ2GeometricHodgeThreefold CycleQ2HodgeEuler CycleQ2HodgeEulerChartBinding
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2HodgeTwistRatios (transition normalized_change)
open CycleQ2GeometricProjectiveCurve.Twisted (res)

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)
  (i j : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i) (hj : V ≤ coordinateOpen φ j)

/-- The actual chart element as a section on any smaller open of the hypersurface. -/
def onChart : chart φ i →+* Γ(threefold φ,V) :=
  (CycleQ2HodgeEulerSheaf.sectionMap φ i V hi).comp (chartEquiv φ i).symm.toRingHom

/-- Restrict the given polynomial after setting the chart coordinate to one. -/
def evaluate : MvPolynomial (Fin 5) R →+* Γ(threefold φ,V) :=
  (onChart φ i V hi).comp ((chartMap φ i).toRingHom.comp (dehom i).toRingHom)

theorem evaluate_restrict (W : (threefold φ).Opens) (h : W ≤ V) (p : MvPolynomial (Fin 5) R) :
    res (threefold φ).sheaf h (evaluate φ i V hi p) =
      evaluate φ i W (h.trans hi) p :=
  CycleQ2GeometricProjectiveCurve.Twisted.res_comp (threefold φ).sheaf hi h _

theorem evaluate_eq_normalized (p : MvPolynomial (Fin 5) R) {n : ℕ}
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    evaluate φ i V hi p = CycleQ2HodgeTwistRatios.normalized φ i (quotient φ p)
      (quotient_mem_grade φ p hp) V hi := by
  change res _ _ ((Proj.awayToSection _ _)
    ((chartEquiv φ i).symm (chartMap φ i (dehom i p)))) = _
  rw [← chartEquiv_fraction φ i n p hp, AlgEquiv.symm_apply_apply]
  rfl

theorem evaluate_change (p : MvPolynomial (Fin 5) R) {n : ℕ}
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    evaluate φ i V hi p = ((transition φ i j V hi hj : Γ(threefold φ,V)) ^ n) *
      evaluate φ j V hj p := by
  rw [evaluate_eq_normalized φ i V hi p hp, evaluate_eq_normalized φ j V hj p hp]
  exact normalized_change φ i j _ _ V hi hj

theorem coordinates_change (k : Fin 5) :
    evaluate φ i V hi (X k) =
      (transition φ i j V hi hj : Γ(threefold φ,V)) ^ geometricWeight k * evaluate φ j V hj (X k) :=
  evaluate_change φ i j V hi hj _ (isWeightedHomogeneous_X R geometricWeight k)

theorem normal_change (k : Fin 5) :
    evaluate φ i V hi (pderiv k (equation φ)) =
      (transition φ i j V hi hj : Γ(threefold φ,V)) ^ (6 - geometricWeight k) *
        evaluate φ j V hj (pderiv k (equation φ)) :=
  evaluate_change φ i j V hi hj _ ((equation_homogeneous φ).pderiv (Nat.sub_add_cancel (by fin_cases k <;> decide)))

section Atlas

def normalOn (k : Fin 4) : Γ(threefold φ,coordinateOpen φ i) :=
  onChart φ i _ le_rfl (chartMap φ i (pderiv k (F φ i)))

def gradientOpen (k : Fin 4) : (threefold φ).Opens :=
  (threefold φ).basicOpen (normalOn φ i k)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On the affine chart the nonvanishing open of a chart section is the
principal open of its original polynomial residue class. -/
theorem affine_chart_basicOpen (a : chart φ i) :
    ((affineChart φ i).inv ≫ (coordinateOpen φ i).ι) ⁻¹ᵁ
      (threefold φ).basicOpen (onChart φ i _ le_rfl a) = PrimeSpectrum.basicOpen a := by
  let U := coordinateOpen φ i
  let e := affineChart φ i
  have h : e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen a = U.ι ⁻¹ᵁ (threefold φ).basicOpen
        (onChart φ i U le_rfl a) := by
    change (Proj.basicOpenToSpec (grade φ) (coord φ i.castSucc) ≫ Spec.map (CommRingCat.ofHom (chartEquiv φ i).symm.toRingHom)) ⁻¹ᵁ PrimeSpectrum.basicOpen a = _
    rw [Scheme.Hom.comp_preimage,SpecMap_preimage_basicOpen,Proj.basicOpenToSpec,
      Scheme.Hom.comp_preimage,SpecMap_preimage_basicOpen]
    simp only [onChart, CycleQ2HodgeEulerSheaf.sectionMap, RingHom.comp_apply]
    exact U.toSpecΓ_preimage_basicOpen _
  change (e.inv ≫ U.ι) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage, ← h, ← Scheme.Hom.comp_preimage, Iso.inv_hom_id,
    Scheme.Hom.id_preimage]

theorem gradientOpen_le (k : Fin 4) : gradientOpen φ i k ≤ coordinateOpen φ i :=
  (threefold φ).basicOpen_le _

theorem gradientOpen_affine (k : Fin 4) : IsAffineOpen (gradientOpen φ i k) :=
  (show IsAffineOpen (coordinateOpen φ i) from IsAffine.of_isIso (affineChart φ i).hom).basicOpen _

theorem gradientOpen_cover (hvertex : IsUnit (φ vertexCoefficient))
    (hspan : ∀ a : Fin 4,
      Ideal.span (Set.range (fun k : Fin 4 => chartMap φ a (pderiv k (F φ a)))) = ⊤) :
    (⨆ a : Fin 4, ⨆ k : Fin 4, gradientOpen φ a k) = ⊤ := by
  have hc (a : Fin 4) : (⨆ k, gradientOpen φ a k) = coordinateOpen φ a := by
    have hh := congrArg (Ideal.map (onChart φ a _ le_rfl)) (hspan a)
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at hh
    have hs : Ideal.span (Set.range (normalOn φ a)) = ⊤ := hh
    simpa only [gradientOpen, iSup_range] using
      iSup_basicOpen_of_span_eq_top (coordinateOpen φ a) _ hs
  simpa only [hc] using coordinateOpens_cover φ hvertex

theorem evaluate_normal_isUnit (k : Fin 4) (h : V ≤ gradientOpen φ i k) :
    IsUnit (evaluate φ i V (h.trans (gradientOpen_le φ i k))
      (pderiv (i.castSucc.succAbove k) (equation φ))) := by
  let U := coordinateOpen φ i
  let n := normalOn φ i k
  have hu := (threefold φ).toRingedSpace.isUnit_res_basicOpen n
  have hv := hu.map (res (threefold φ).sheaf h)
  change IsUnit (res _ h (res _ (gradientOpen_le φ i k) n)) at hv
  have hv' : IsUnit (res (threefold φ).sheaf (h.trans (gradientOpen_le φ i k)) n) :=
    (congrArg IsUnit (CycleQ2GeometricProjectiveCurve.Twisted.res_comp (threefold φ).sheaf
      (gradientOpen_le φ i k) h n)).mp hv
  have he : n = evaluate φ i U le_rfl (pderiv (i.castSucc.succAbove k) (equation φ)) :=
    congrArg (onChart φ i U le_rfl) (partial_succAbove φ i k).symm
  have hc := congrArg (res (threefold φ).sheaf (h.trans (gradientOpen_le φ i k))) he
  exact (congrArg IsUnit (hc.trans (evaluate_restrict φ i U le_rfl V _ _))).mp hv'

end Atlas

private theorem scaled_inverse {A : Type} [CommRing A] {u n m a b : A}
    (h : n = u*m) (ha : a*n = 1) (hb : b*m = 1) : b = u*a := by
  calc
    b = b * (a*n) := by rw [ha, mul_one]
    _ = (b*m) * (u*a) := by rw [h]; ring
    _ = u*a := by rw [hb, one_mul]

theorem inverse_change (k : Fin 5) (a b : Γ(threefold φ,V))
    (ha : a * evaluate φ i V hi (pderiv k (equation φ)) = 1)
    (hb : b * evaluate φ j V hj (pderiv k (equation φ)) = 1) :
    b = (transition φ i j V hi hj : Γ(threefold φ,V))^(6-geometricWeight k) * a :=
  scaled_inverse (normal_change φ i j V hi hj k) ha hb

private theorem weight_cases (k : Fin 5) : geometricWeight k = 1 ∨ geometricWeight k = 2 := by
  fin_cases k <;> decide

/-- Edge coefficient p/(fₖ fₗ) in the two chart frames, with the actual inverses. -/
theorem edge_coefficient_change (p : MvPolynomial (Fin 5) R) (hp : p.IsWeightedHomogeneous geometricWeight 6)
    (k l : Fin 5) (a b a' b' : Γ(threefold φ,V))
    (ha : a * evaluate φ i V hi (pderiv k (equation φ)) = 1)
    (hb : b * evaluate φ j V hj (pderiv k (equation φ)) = 1)
    (ha' : a' * evaluate φ i V hi (pderiv l (equation φ)) = 1)
    (hb' : b' * evaluate φ j V hj (pderiv l (equation φ)) = 1) :
    (transition φ i j V hi hj : Γ(threefold φ,V)) ^ (6 - geometricWeight k - geometricWeight l) *
      (evaluate φ i V hi p * a * a') = evaluate φ j V hj p * b * b' := by
  rw [inverse_change φ i j V hi hj k a b ha hb, inverse_change φ i j V hi hj l a' b' ha' hb',
    evaluate_change φ i j V hi hj p hp]
  rcases weight_cases k with h | h <;> rcases weight_cases l with h' | h' <;> rw [h,h'] <;> ring

/-- Coefficient of the vertex relative to the common homogeneous volume
with the k-th coordinate omitted. -/
def density (p : MvPolynomial (Fin 5) R) (k : Fin 5) (a : Γ(threefold φ,V)) : Γ(threefold φ,V) :=
  a^2 * evaluate φ i V hi (pderiv k p) -
    evaluate φ i V hi p * a^3 * evaluate φ i V hi (pderiv k (pderiv k (equation φ)))

theorem vertex_coefficient_change (p : MvPolynomial (Fin 5) R) (hp : p.IsWeightedHomogeneous geometricWeight 6)
    (k : Fin 5) (a b : Γ(threefold φ,V))
    (ha : a * evaluate φ i V hi (pderiv k (equation φ)) = 1)
    (hb : b * evaluate φ j V hj (pderiv k (equation φ)) = 1) :
    (transition φ i j V hi hj : Γ(threefold φ,V)) ^ (6 - geometricWeight k) *
      density φ i V hi p k a = density φ j V hj p k b := by
  have hw : 6 - geometricWeight k + geometricWeight k = 6 :=
    Nat.sub_add_cancel (by fin_cases k <;> decide)
  have hw' : 6 - geometricWeight k - geometricWeight k + geometricWeight k = 6 - geometricWeight k :=
    Nat.sub_add_cancel (by fin_cases k <;> decide)
  rw [density, density, inverse_change φ i j V hi hj k a b ha hb,
    evaluate_change φ i j V hi hj p hp, evaluate_change φ i j V hi hj _ (hp.pderiv hw),
    evaluate_change φ i j V hi hj _ (((equation_homogeneous φ).pderiv hw).pderiv hw')]
  rcases weight_cases k with h | h <;> rw [h] <;> ring

end CycleQ2WeightedChartTransition

/-! Indexing of the four coordinate frames and their four available normals. -/
namespace CycleQ2GenericDoublePoleAtlas

def indices : Fin 16 ≃ Fin 4 × Fin 4 := (@finProdFinEquiv 4 4).symm

def chartIndex (n : Fin 16) : Fin 4 := (indices n).1

/-- Ambient index of the chosen invertible derivative on this chart. -/
def normalIndex (n : Fin 16) : Fin 5 := (chartIndex n).castSucc.succAbove (indices n).2

end CycleQ2GenericDoublePoleAtlas

#print axioms CycleQ2WeightedChartTransition.coordinates_change
#print axioms CycleQ2WeightedChartTransition.normal_change

#print axioms CycleQ2WeightedChartTransition.vertex_coefficient_change
#print axioms CycleQ2WeightedChartTransition.edge_coefficient_change
