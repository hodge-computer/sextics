import Proposal.GeometricCartierOrbit
import Proposal.GeometricMarkedDoublePole
import Proposal.GeometricWeightedVertexOrientation

/-!
# The diagonal character of the double-pole residue

A diagonal coordinate substitution acts on the signed vertex three-form and the
ordered edge two-form by the numerator character times the coordinate determinant.
Sections of the original gradient patches use the inverse gradient of each
selected normal. The last lemmas account for the constant rescaling on a
weight-one projective coordinate chart.
-/

noncomputable section
namespace CycleQ2DiagonalResidue
open MvPolynomial HodgeComputer.CechDeRham CycleQ2WeightedHorizontal
open CycleQ2WeightedEdgeOrientation (I edge edgeOdd signed complement)
open CycleQ2WeightedVertexOrientation (vertexForm vertexOdd)
open CycleQ2WeightedCechEdges (edgeForm bracket)
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

/-- Diagonal substitution on the five homogeneous coordinates. -/
def diagonal (t : I → k) : MvPolynomial I k →ₐ[k] MvPolynomial I k :=
  aeval (fun j => C (t j) * X j)

def moved (t : I → k) (x : I → A) : I → A := fun j => algebraMap k A (t j) * x j

theorem ev_move (t : I → k) (x : I → A) (p : MvPolynomial I k) :
    aeval (moved t x) p = aeval x (diagonal t p) := by
  have h : aeval (moved t x) = (aeval x).comp (diagonal t) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [moved, diagonal]
  exact AlgHom.congr_fun h p

theorem deriv_diagonal (t : I → k) (i : I) (p : MvPolynomial I k) :
    pderiv i (diagonal t p) = C (t i) * diagonal t (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [diagonal]
  | add p q hp hq => simp [map_add, hp, hq, mul_add]
  | mul_X p j hp =>
    by_cases hij : i = j
    · subst j
      simp only [pderiv_mul, map_mul, map_add, diagonal, aeval_X, pderiv_C, zero_mul, zero_add,
        pderiv_X_self, mul_one] at hp ⊢
      rw [hp]
      ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [pderiv_mul, map_mul, diagonal, aeval_X, pderiv_C, zero_mul,
        pderiv_X_of_ne hji, mul_zero, add_zero] at hp ⊢
      rw [hp]
      ring

theorem first_factor (t : I → k) (i : I) (p : MvPolynomial I k) (c : k)
    (hp : diagonal t p = C c * p) :
    C (t i) * diagonal t (pderiv i p) = C c * pderiv i p := by
  rw [← deriv_diagonal, hp, pderiv_C_mul]

theorem second_factor (t : I → k) (i : I) (f : MvPolynomial I k)
    (hf : diagonal t f = f) :
    C (t i)^2 * diagonal t (pderiv i (pderiv i f)) = pderiv i (pderiv i f) := by
  have h := congrArg (pderiv i) (deriv_diagonal t i f)
  rw [hf, pderiv_C_mul, deriv_diagonal] at h
  rw [pow_two, mul_assoc]
  exact h.symm

/-- The first derivative and Hessian terms have the same normal and numerator characters. -/
theorem vertex_factor (t : I → k) (x : I → A) (f p : MvPolynomial I k) (c : k)
    (hf : diagonal t f = f) (hp : diagonal t p = C c * p) (i : I) (a : A) :
    CycleQ2DoublePoleWeights.vertex (moved t x) f p i (algebraMap k A (t i) * a) =
      (algebraMap k A c * algebraMap k A (t i)) * CycleQ2DoublePoleWeights.vertex x f p i a := by
  have h₁ := congrArg (aeval x) (first_factor t i p c hp)
  have h₂ := congrArg (aeval x) (second_factor t i f hf)
  simp only [map_mul, map_pow, aeval_C] at h₁ h₂
  simp only [CycleQ2DoublePoleWeights.vertex, ev_move, hp, map_mul, aeval_C]
  linear_combination (norm := ring) algebraMap k A (t i) * a^2 * h₁ -
    (algebraMap k A c * aeval x p * algebraMap k A (t i) * a^3) * h₂

theorem chart_factor (t : I → k) (w : I → ℕ) (x : I → A) (i : I) (l : List I) :
    chartForm k w (moved t x) i l = (((i::l).map fun j => algebraMap k A (t j)).prod) •
      chartForm k w x i l := by
  let s := fun j => algebraMap k A (t j)
  have hd (j : I) : KaehlerDifferential.D k A (moved t x j) = s j • KaehlerDifferential.D k A (x j) := by
    simp only [moved, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, s]
  have hc (j : I) : (w j : A) * moved t x j = s j * ((w j : A) * x j) := by
    dsimp [moved, s]
    ring
  apply Subtype.ext
  change horizontal (fun j => (w j : A) * moved t x j) (fun j => KaehlerDifferential.D k A (moved t x j)) _ =
    _ • horizontal _ _ _
  simp only [hc, hd]
  exact (CycleQ2WeightedHorizontal.scale s (fun j => (w j : A)*x j)
    (fun j => KaehlerDifferential.D k A (x j)) (i::l)).2

private theorem signed_smul {M : Type*} [AddCommGroup M] [Module A M] (b : Bool) (c : A) (v : M) :
    signed b (c • v) = c • signed b v := by cases b <;> simp [signed]

/-- The signed vertex is invariant when the numerator cancels the coordinate determinant. -/
theorem vertex_equivariant (t : I → k) (w : I → ℕ) (x : I → A)
    (f p : MvPolynomial I k) (c : k) (hf : diagonal t f = f)
    (hp : diagonal t p = C c * p) (hdet : c * ∏ j, t j = 1) (i : I) (a : A) :
    vertexForm k w (moved t x) f p i (algebraMap k A (t i) * a) = vertexForm k w x f p i a := by
  let s := fun j => algebraMap k A (t j)
  have h := congrArg (algebraMap k A) hdet
  rw [map_mul, map_prod, map_one, Fin.prod_univ_succAbove s i] at h
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] at h
  change algebraMap k A c * (s i * (s (i.succAbove 0) * (s (i.succAbove 1) *
    (s (i.succAbove 2) * s (i.succAbove 3))))) = 1 at h
  rw [vertexForm, vertexForm, chart_factor,
    signed_smul (A := A) (vertexOdd i) _
      (chartForm k w x (i.succAbove 0) [i.succAbove 1, i.succAbove 2, i.succAbove 3]),
    vertex_factor _ _ _ _ _ hf hp]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, smul_smul]
  congr 1
  change algebraMap k A c * s i * _ * (s _ * (s _ * (s _ * s _))) = _
  linear_combination (norm := ring) CycleQ2DoublePoleWeights.vertex x f p i a * h

private def idx (i j : I) : Fin 5 → I :=
  ![i, j, complement i j 0, complement i j 1, complement i j 2]

private theorem idx_bijective : ∀ i j : I, i ≠ j → Function.Bijective (idx i j) := by decide

/-- The same determinant cancellation fixes every ordered edge, including repeated normals. -/
theorem edge_equivariant (t : I → k) (w : I → ℕ) (x u : I → A)
    (p : A) (c : k) (hdet : c * ∏ j, t j = 1) (i j : I) :
    edgeForm k w (moved t x) (fun n => algebraMap k A (t n) * u n)
      (algebraMap k A c * p) i j = edgeForm k w x u p i j := by
  by_cases hij : i = j
  · subst j
    simp
  let s := fun j => algebraMap k A (t j)
  let e := Equiv.ofBijective (idx i j) (idx_bijective i j hij)
  have h := congrArg (algebraMap k A) hdet
  rw [map_mul, map_prod, map_one, ← e.prod_comp s] at h
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] at h
  change algebraMap k A c * (s i * (s j * (s (complement i j 0) *
    (s (complement i j 1) * s (complement i j 2))))) = 1 at h
  simp only [edgeForm, edge, ite_eq_right hij]
  let v := complement i j
  change _ • signed (edgeOdd i j) (chartForm k w (moved t x) (v 0) [v 1, v 2]) =
    _ • signed (edgeOdd i j) (chartForm k w x (v 0) [v 1, v 2])
  rw [chart_factor, signed_smul (A := A) (edgeOdd i j) _ (chartForm k w x (v 0) [v 1, v 2])]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, smul_smul]
  congr 1
  change algebraMap k A c * p * (s i * u i) * (s j * u j) * (s (v 0) * (s (v 1) * s (v 2))) = _
  dsimp only [v]
  linear_combination (norm := ring) (p * u i * u j) * h

def physical (z : k) : I → k := ![z^2, z^2, z, 1, 1]

theorem det_physical (z : k) (hz : z^3 = 1) : z * ∏ j, physical z j = 1 := by
  have h : (∏ j, physical z j) = z^2*z^2*z := by
    simp [physical, Fin.prod_univ_succ, mul_assoc]
  rw [h, show z * (z^2*z^2*z) = (z^3)^2 by ring, hz, one_pow]

theorem marked_character (z : k) :
    diagonal (physical z) (X 2 * X 3^3 * X 4) =
      C z * (X 2 * X 3^3 * X 4) := by
  simp [diagonal, physical, mul_assoc]

theorem physical_eq (z : k) : diagonal (physical z) = CycleQ2SeedCyclicAction.polynomialAction z := by
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases j <;> simp [diagonal, physical, CycleQ2SeedCyclicAction.actionValues]

/-- The homogeneous gradient section is an eigenvector for the literal polynomial substitution. -/
theorem physical_gradient (z : k) (hz : z^3 = 1) (f : MvPolynomial I k)
    (hf : CycleQ2SeedCyclicAction.polynomialAction z f = f) (i : I) :
    CycleQ2SeedCyclicAction.polynomialAction z (pderiv i f) =
      C ((physical z i)⁻¹) * pderiv i f := by
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  have hi : physical z i ≠ 0 := by fin_cases i <;> simp [physical, hz']
  have h := first_factor (physical z) i f 1 (by rw [physical_eq, hf, map_one, one_mul])
  rw [physical_eq, map_one, one_mul] at h
  calc
    _ = C ((physical z i)⁻¹) * (C (physical z i) *
      CycleQ2SeedCyclicAction.polynomialAction z (pderiv i f)) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hi, map_one, one_mul]
    _ = _ := by rw [h]

/-- Only gradient components invertible on the given intersection are used. -/
theorem mapped_inverse (g : A →ₐ[k] A) (t : I → k) (x : I → A)
    (hxy : g ∘ x = moved t x) (f : MvPolynomial I k) (hf : diagonal t f = f)
    (i : I) (a : A) (ha : a * aeval x (pderiv i f) = 1) :
    g a = algebraMap k A (t i) * a := by
  have hg := congrArg g ha
  rw [map_mul, map_one, comp_aeval_apply] at hg
  change g a * aeval (g ∘ x) (pderiv i f) = 1 at hg
  rw [hxy] at hg
  have hd := congrArg (aeval x) (deriv_diagonal t i f)
  rw [hf] at hd
  simp only [map_mul, aeval_C] at hd
  rw [← ev_move] at hd
  have h' : (algebraMap k A (t i) * a) * aeval (moved t x) (pderiv i f) = 1 := by
    rw [mul_right_comm, ← hd, mul_comm, ha]
  exact left_inv_eq_right_inv hg ((mul_comm _ _).trans h')

theorem vertex_section_fixed (g : A →ₐ[k] A) (t : I → k) (w : I → ℕ) (x : I → A)
    (hxy : g ∘ x = moved t x) (f p : MvPolynomial I k) (c : k)
    (hf : diagonal t f = f) (hp : diagonal t p = C c * p) (hdet : c * ∏ j, t j = 1)
    (i : I) (a : A) (ha : a * aeval x (pderiv i f) = 1) :
    deRhamMap g 3 (vertexForm k w x f p i a) = vertexForm k w x f p i a := by
  rw [CycleQ2WeightedVertexOrientation.vertexForm_map, hxy,
    mapped_inverse g t x hxy f hf i a ha, vertex_equivariant t w x f p c hf hp hdet]

theorem edge_section_fixed (g : A →ₐ[k] A) (t : I → k) (w : I → ℕ) (x u : I → A)
    (hxy : g ∘ x = moved t x) (f p : MvPolynomial I k) (c : k)
    (hf : diagonal t f = f) (hp : diagonal t p = C c * p) (hdet : c * ∏ j, t j = 1)
    (i j : I) (hi : u i * aeval x (pderiv i f) = 1) (hj : u j * aeval x (pderiv j f) = 1) :
    deRhamMap g 2 (edgeForm k w x u (aeval x p) i j) = edgeForm k w x u (aeval x p) i j := by
  rw [CycleQ2WeightedCechEdges.edgeForm_map, comp_aeval_apply]
  change edgeForm k w (g ∘ x) (g ∘ u) (aeval (g ∘ x) p) i j = _
  rw [hxy, ev_move, hp, map_mul, aeval_C, ← edge_equivariant t w x u (aeval x p) c hdet i j]
  simp only [edgeForm, Function.comp_apply, mapped_inverse g t x hxy f hf i (u i) hi,
    mapped_inverse g t x hxy f hf j (u j) hj]

/-- The constant used to make the selected homogeneous coordinate equal to one. -/
def inFrame (w : I → ℕ) (t : I → k) (b : k) : I → k := fun j => b ^ w j * t j

variable (w : I → ℕ) (t : I → k) (b : k)

theorem diagonal_inFrame {n : ℕ} (p : MvPolynomial I k) (hp : p.IsWeightedHomogeneous w n) :
    diagonal (inFrame w t b) p = C (b^n) * diagonal t p := by
  let y := fun i : I => C (t i) * (X i : MvPolynomial I k)
  have h : (fun i : I => C (inFrame w t b i) * X i) =
      CycleQ2DoublePoleWeights.scale w (C b) y := by
    funext i
    simp only [inFrame, y, CycleQ2DoublePoleWeights.scale, map_mul, map_pow, mul_assoc]
  rw [diagonal, h, CycleQ2DoublePoleWeights.eval_scale hp, ← map_pow]
  rfl

theorem character_inFrame {n : ℕ} (p : MvPolynomial I k) (hp : p.IsWeightedHomogeneous w n)
    (c : k) (hc : diagonal t p = C c * p) (hb : b^n = 1) :
    diagonal (inFrame w t b) p = C c * p := by
  rw [diagonal_inFrame w t b p hp, hb, map_one, one_mul, hc]

theorem determinant_inFrame (c : k) (hc : c * ∏ j, t j = 1) (hb : b^(∑ j, w j) = 1) :
    c * ∏ j, inFrame w t b j = 1 := by
  simp only [inFrame, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hb, one_mul, hc]

open CycleQ2GeometricIncidenceProj (geometricWeight)

/-- Coordinate characters after normalizing the weight-one chart anchor. -/
def markedChartScale (z : k) (a : Fin 4) : I → k :=
  inFrame geometricWeight (physical z) ((physical z a.castSucc)^2)

private theorem anchor_six (z : k) (hz : z^3 = 1) (a : Fin 4) :
    ((physical z a.castSucc)^2)^6 = 1 := by
  have h : physical z a.castSucc ^ 3 = 1 := by
    have h₆ : (z^2)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
    fin_cases a <;> simp [physical, hz, h₆]
  rw [← pow_mul, show 2 * 6 = 3 * 4 by decide, pow_mul, h, one_pow]

/-- On each of the four projective charts, the sextic has character one and
the marked numerator has the inverse determinant character. -/
theorem marked_chart_characters (z : k) (hz : z^3 = 1) (a : Fin 4)
    (f : MvPolynomial I k) (hf : f.IsWeightedHomogeneous geometricWeight 6)
    (hfix : CycleQ2SeedCyclicAction.polynomialAction z f = f) :
    diagonal (markedChartScale z a) f = f ∧
    diagonal (markedChartScale z a) (X 2 * X 3^3 * X 4) = C z * (X 2 * X 3^3 * X 4) ∧
    z * ∏ j, markedChartScale z a j = 1 := by
  have h₆ := anchor_six z hz a
  have hm : (X 2 * X 3^3 * X 4 : MvPolynomial I k).IsWeightedHomogeneous geometricWeight 6 := by
    rw [← CycleQ2MarkedDoublePole.first_monomial]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  refine ⟨?_, character_inFrame geometricWeight (physical z) _ _ hm z (marked_character z) h₆, ?_⟩
  · simpa only [markedChartScale, map_one, one_mul] using character_inFrame geometricWeight (physical z) _ f hf 1
      (by rw [physical_eq, hfix, map_one, one_mul]) h₆
  · apply determinant_inFrame geometricWeight (physical z) _ z (det_physical z hz)
    exact h₆

end CycleQ2DiagonalResidue
end

#print axioms CycleQ2DiagonalResidue.physical_gradient
#print axioms CycleQ2DiagonalResidue.vertex_section_fixed
#print axioms CycleQ2DiagonalResidue.edge_section_fixed
#print axioms CycleQ2DiagonalResidue.character_inFrame
#print axioms CycleQ2DiagonalResidue.determinant_inFrame
#print axioms CycleQ2DiagonalResidue.marked_chart_characters
