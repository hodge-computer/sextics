import Proposal.GeometricTriplePoleMixed
import Proposal.GeometricWeightedVertexOrientation
import Proposal.GeometricDoublePoleVertexClosure

/-! # Differentiating the edges of a weight-twelve residue -/

noncomputable section
namespace CycleQ2TriplePoleVertex
variable {A I : Type} [CommRing A]

/-- First derivative of the pole-three edge coefficient in the eight indicated arguments. -/
def edgeJet (b s t bi bj fii fij fjj db ds dt dbi dbj dfii dfij dfjj : A) : A :=
  -(s^3*t*fii + s^2*t^2*fij + s*t^3*fjj) * db +
    ((2*s*t*bi + t^2*bj) - b*(3*s^2*t*fii + 2*s*t^2*fij + t^3*fjj)) * ds +
    ((s^2*bi + 2*s*t*bj) - b*(s^3*fii + 2*s^2*t*fij + 3*s*t^2*fjj)) * dt +
    (s^2*t)*dbi + (s*t^2)*dbj + (-b*s^3*t)*dfii + (-b*s^2*t^2)*dfij + (-b*s*t^3)*dfjj

/-- Coordinate partial of the normalized coefficient, differentiating each inverse
normal derivative before restricting to the hypersurface. -/
def edgePartial (b : A) (B₁ u : I → A) (B₂ F₂ : I → I → A) (F₃ : I → I → I → A)
    (i j a : I) : A :=
  edgeJet b (u i) (u j) (B₁ i) (B₁ j) (F₂ i i) (F₂ i j) (F₂ j j)
    (B₁ a) (-(u i)^2 * F₂ a i) (-(u j)^2 * F₂ a j) (B₂ a i) (B₂ a j)
    (F₃ a i i) (F₃ a i j) (F₃ a j j)

open MvPolynomial KaehlerDifferential HodgeComputer.CechDeRham
open CycleQ2TriplePoleMixed (edgeCoefficient)
variable {K : Type} [Field K] [Algebra K A] [Fintype I]

private def edgeLinear {M : Type} [AddCommGroup M] [Module A M]
    (b s t bi bj fii fij fjj : A) (db ds dt dbi dbj dfii dfij dfjj : M) : M :=
  -(s^3*t*fii + s^2*t^2*fij + s*t^3*fjj) • db +
    ((2*s*t*bi + t^2*bj) - b*(3*s^2*t*fii + 2*s*t^2*fij + t^3*fjj)) • ds +
    ((s^2*bi + 2*s*t*bj) - b*(s^3*fii + 2*s^2*t*fij + 3*s*t^2*fjj)) • dt +
    (s^2*t) • dbi + (s*t^2) • dbj + (-b*s^3*t) • dfii +
    (-b*s^2*t^2) • dfij + (-b*s*t^3) • dfjj

private theorem summingJets {M : Type} [AddCommGroup M] [Module A M] (b : A) (B₁ u : I → A)
    (B₂ F₂ : I → I → A) (F₃ : I → I → I → A) (i j : I) (v : I → M) :
    (∑ a, edgePartial b B₁ u B₂ F₂ F₃ i j a • v a) =
      edgeLinear b (u i) (u j) (B₁ i) (B₁ j) (F₂ i i) (F₂ i j) (F₂ j j)
        (∑ a, B₁ a • v a) (-(u i)^2 • (∑ a, F₂ a i • v a)) (-(u j)^2 • (∑ a, F₂ a j • v a))
        (∑ a, B₂ a i • v a) (∑ a, B₂ a j • v a) (∑ a, F₃ a i i • v a)
        (∑ a, F₃ a i j • v a) (∑ a, F₃ a j j • v a) := by
  simp only [edgePartial,edgeJet,edgeLinear,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

private theorem polynomialDifferential (φ : MvPolynomial I K →ₐ[K] A) (p : MvPolynomial I K) :
    (∑ a, φ (pderiv a p) • D K A (φ (X a))) = D K A (φ p) := by
  have h := (mvPolynomialBasis K I).sum_repr (D K _ p)
  simpa only [mvPolynomialBasis_repr_apply, mvPolynomialBasis_apply, map_sum, kaehlerMap_smul,
    kaehlerMap_D] using congrArg (kaehlerMap φ) h

private theorem jetDifferential (b s t bi bj fii fij fjj : A) :
    D K A (s*t*((s*bi-b*s^2*fii)+(t*bj-b*t^2*fjj)-b*s*t*fij)) =
      edgeLinear b s t bi bj fii fij fjj (D K A b) (D K A s) (D K A t) (D K A bi)
        (D K A bj) (D K A fii) (D K A fij) (D K A fjj) := by
  simp only [edgeLinear, map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    Nat.reduceSub, pow_one]
  module

/-- The eight directional derivative terms of Q give its actual Kähler differential
in every chart carrying inverses to the two chosen gradient entries. -/
theorem edgePartial_differential (φ : MvPolynomial I K →ₐ[K] A) (f p : MvPolynomial I K)
    (u : I → A) (i j : I) (hi : u i * φ (pderiv i f) = 1) (hj : u j * φ (pderiv j f) = 1) :
    D K A (edgeCoefficient (φ p) (fun a => φ (pderiv a p)) u
      (fun a b => φ (pderiv a (pderiv b f))) i j) =
      ∑ a, edgePartial (φ p) (fun t => φ (pderiv t p)) u
        (fun s t => φ (pderiv s (pderiv t p))) (fun s t => φ (pderiv s (pderiv t f)))
        (fun r s t => φ (pderiv r (pderiv s (pderiv t f)))) i j a • D K A (φ (X a)) := by
  rw [summingJets]
  simp only [polynomialDifferential]
  rw [← (D K A).leibniz_of_mul_eq_one hi, ← (D K A).leibniz_of_mul_eq_one hj]
  exact jetDifferential (K := K) _ _ _ _ _ _ _ _

private theorem polynomialEuler (w : I → ℕ) (φ : MvPolynomial I K →ₐ[K] A)
    (p : MvPolynomial I K) {d : ℕ} (hp : p.IsWeightedHomogeneous w d) :
    (∑ a, φ (pderiv a p) • ((w a : A) * φ (X a))) = d * φ p := by
  have h := congrArg φ hp.sum_weight_X_mul_pderiv
  simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm, nsmul_eq_mul] using h

private theorem eulerInverse (u y n : A) (hu : u*y=1) : -u^2 * (n*y) = -n * u := by
  linear_combination (-n*u)*hu

private theorem jetEuler (b s t bi bj fii fij fjj wi wj : A) :
    edgeLinear b s t bi bj fii fij fjj ((12:A)*b) (-(6-wi)*s) (-(6-wj)*t)
      ((12-wi)*bi) ((12-wj)*bj) ((6-wi-wi)*fii) ((6-wj-wi)*fij) ((6-wj-wj)*fjj) =
    (wi+wj-6)*(s*t*((s*bi-b*s^2*fii)+(t*bj-b*t^2*fjj)-b*s*t*fij)) := by
  simp only [edgeLinear, smul_eq_mul]
  ring

/-- Q has the opposite weight to the Euler contraction on the complementary
three coordinates. The normal-pair weight bounds hold for all native sextic weights. -/
theorem edgePartial_euler (w : I → ℕ) (φ : MvPolynomial I K →ₐ[K] A) (f p : MvPolynomial I K)
    (hf : f.IsWeightedHomogeneous w 6) (hp : p.IsWeightedHomogeneous w 12)
    (e : Fin 5 ≃ I) (hw : w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) = 6)
    (hii : 2*w (e 0) ≤ 6) (hjj : 2*w (e 1) ≤ 6) (u : I → A)
    (hi : u (e 0) * φ (pderiv (e 0) f) = 1) (hj : u (e 1) * φ (pderiv (e 1) f) = 1) :
    (∑ a, edgePartial (φ p) (fun t => φ (pderiv t p)) u
      (fun s t => φ (pderiv s (pderiv t p))) (fun s t => φ (pderiv s (pderiv t f)))
      (fun r s t => φ (pderiv r (pderiv s (pderiv t f)))) (e 0) (e 1) a * ((w a : A) * φ (X a))) =
      -((w (e 2) : A) + w (e 3) + w (e 4)) * edgeCoefficient (φ p)
        (fun a => φ (pderiv a p)) u (fun a b => φ (pderiv a (pderiv b f))) (e 0) (e 1) := by
  let i := e 0
  let j := e 1
  change 2*w i ≤ 6 at hii
  change 2*w j ≤ 6 at hjj
  change w i + w j + _ + _ + _ = 6 at hw
  have h₀ := hf.pderiv (i := i) (show 6-w i+w i=6 by omega)
  have h₁ := hf.pderiv (i := j) (show 6-w j+w j=6 by omega)
  have b₀ := hp.pderiv (i := i) (show 12-w i+w i=12 by omega)
  have b₁ := hp.pderiv (i := j) (show 12-w j+w j=12 by omega)
  have h₀₀ := h₀.pderiv (i := i) (show 6-w i-w i+w i=6-w i by omega)
  have h₀₁ := h₁.pderiv (i := i) (show 6-w j-w i+w i=6-w j by omega)
  have h₁₁ := h₁.pderiv (i := j) (show 6-w j-w j+w j=6-w j by omega)
  change (∑ a, edgePartial (φ p) _ u _ _ _ i j a • ((w a : A) * φ (X a))) = _
  rw [summingJets, polynomialEuler w φ p hp,
    polynomialEuler w φ _ h₀, polynomialEuler w φ _ h₁, polynomialEuler w φ _ b₀,
    polynomialEuler w φ _ b₁, polynomialEuler w φ _ h₀₀, polynomialEuler w φ _ h₀₁,
    polynomialEuler w φ _ h₁₁]
  simp only [smul_eq_mul, Nat.cast_ofNat, Nat.cast_sub (show w i ≤ 6-w i by omega),
    Nat.cast_sub (show w i ≤ 6-w j by omega), Nat.cast_sub (show w j ≤ 6-w j by omega),
    Nat.cast_sub (show w i ≤ 6 by omega), Nat.cast_sub (show w j ≤ 6 by omega),
    Nat.cast_sub (show w i ≤ 12 by omega), Nat.cast_sub (show w j ≤ 12 by omega)]
  rw [eulerInverse _ _ _ hi, eulerInverse _ _ _ hj, jetEuler]
  have hA : (w i : A) + w j + w (e 2) + w (e 3) + w (e 4) = 6 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : A)) hw
  change ((w i : A) + w j - 6) * _ = -((w (e 2) : A) + w (e 3) + w (e 4)) * _
  apply congrArg (· * _)
  linear_combination hA

end CycleQ2TriplePoleVertex
end

#print axioms CycleQ2TriplePoleVertex.edgePartial_differential
#print axioms CycleQ2TriplePoleVertex.edgePartial_euler

noncomputable section
namespace CycleQ2TriplePoleVertex
open MvPolynomial

variable {I A : Type} [CommRing A]

/-- The coefficient of the normalized triple-pole vertex, including the factor 2!.
Here the inverse gradient is differentiated in the ambient coordinates. -/
def vertexCoefficient (b : A) (B₁ u : I → A) (B₂ F₂ : I → I → A)
    (F₃ : I → I → I → A) (i : I) : A :=
  u i ^ 3 * B₂ i i - 3 * u i ^ 4 * B₁ i * F₂ i i +
    b * (3 * u i ^ 5 * F₂ i i ^ 2 - u i ^ 4 * F₃ i i i)

/-- After taking either normal derivative of the edge coefficient, the
opposite vertex correction gives the same conormal multiplier. -/
theorem edge_normal_identity (b : A) (B₁ u : I → A) (B₂ F₂ : I → I → A)
    (F₃ : I → I → I → A) (i j : I)
    (hb : B₂ j i = B₂ i j) (hf : F₂ j i = F₂ i j)
    (h₁ : F₃ j i i = F₃ i i j) (h₂ : F₃ j i j = F₃ i j j) :
    u i * (edgePartial b B₁ u B₂ F₂ F₃ i j i + vertexCoefficient b B₁ u B₂ F₂ F₃ j) =
      u j * (edgePartial b B₁ u B₂ F₂ F₃ i j j + vertexCoefficient b B₁ u B₂ F₂ F₃ i) := by
  simp only [edgePartial,edgeJet,vertexCoefficient,hb,hf,h₁,h₂]
  ring

/-- The two corrected components are a common multiple of the two partials
of the original defining equation after restriction to their gradient overlap. -/
theorem edge_normal_conormal {K : Type} [CommRing K] [Algebra K A]
    (φ : MvPolynomial I K →ₐ[K] A) (f p : MvPolynomial I K)
    (u : I → A) (i j : I)
    (hi : u i * φ (pderiv i f) = 1) (hj : u j * φ (pderiv j f) = 1) :
    let dB := fun s => φ (pderiv s p)
    let B₂ := fun s t => φ (pderiv s (pderiv t p))
    let F₂ := fun s t => φ (pderiv s (pderiv t f))
    let F₃ := fun s t r => φ (pderiv s (pderiv t (pderiv r f)))
    let dQ := edgePartial (φ p) dB u B₂ F₂ F₃ i j
    let V := vertexCoefficient (φ p) dB u B₂ F₂ F₃
    let M := u i * (dQ i + V j)
    dQ i + V j = M * φ (pderiv i f) ∧ dQ j + V i = M * φ (pderiv j f) := by
  intro dB B₂ F₂ F₃ dQ V M
  have h₁ : F₃ j i i = F₃ i i j := by
    change φ (pderiv j (pderiv i (pderiv i f))) = φ (pderiv i (pderiv i (pderiv j f)))
    rw [pderiv_comm j i (pderiv i f), pderiv_comm j i f]
  have h := edge_normal_identity (φ p) dB u B₂ F₂ F₃ i j
    (congrArg φ (pderiv_comm j i p)) (congrArg φ (pderiv_comm j i f))
    h₁ (congrArg φ (pderiv_comm j i (pderiv j f)))
  change M = u j * (dQ j + V i) at h
  constructor
  · change _ = u i * (dQ i + V j) * φ (pderiv i f)
    rw [mul_right_comm,hi,one_mul]
  · rw [h,mul_right_comm,hj,one_mul]

end CycleQ2TriplePoleVertex
end
#print axioms CycleQ2TriplePoleVertex.edge_normal_identity
#print axioms CycleQ2TriplePoleVertex.edge_normal_conormal

/-! # The differential and conormal equation for a triple-pole edge -/
noncomputable section
namespace CycleQ2TriplePoleVertex
open MvPolynomial HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2WeightedHorizontal (chartForm horizontal wedge polynomial_conormal_sum)
variable {K A I : Type} [Field K] [CommRing A] [Algebra K A] [Fintype I]

private theorem d_scalar (a : A) (v : DeRhamAlg K A) :
    deRhamTotalDiff K A (a • v) =
      ExteriorAlgebra.ι A (D K A a) * v + a • deRhamTotalDiff K A v := by
  simp only [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes]

/-- In homogeneous coordinates the derivative of the edge with coefficient Q is
the negative sum of the three-form contractions weighted by the partials of Q. -/
theorem differential_edge (w : I → ℕ) (x c : I → A) (Q : A) (l m n : I)
    (hd : D K A Q = ∑ a, c a • D K A (x a))
    (he : ∑ a, c a * ((w a : A) * x a) = -((w l : A) + w m + w n) * Q) :
    deRhamDiff K A 2 (Q • chartForm K w x l [m,n]) =
      -(∑ a, c a • chartForm K w x a [l,m,n]) := by
  let E := fun a => (w a : A) * x a
  let d := fun a => D K A (x a)
  let v := wedge (A := A) d [l,m,n]
  let h := horizontal E d [l,m,n]
  have dh : deRhamTotalDiff K A h = ((w l : A) + w m + w n) • v := by
    simpa only [h,v,E,d,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_add,add_assoc]
      using CycleQ2HomogeneousDoublePolePair.d_horizontal (k := K) w x [l,m,n]
  have hc : (∑ a, c a * E a) = -((w l : A) + w m + w n) * Q := he
  apply Subtype.ext
  simp only [NegMemClass.coe_neg,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  change deRhamTotalDiff K A (Q • h) = -(∑ a, c a • (E a • v - ExteriorAlgebra.ι A (d a) * h))
  rw [d_scalar, dh]
  simp only [smul_sub,smul_smul,Finset.sum_sub_distrib,← Finset.sum_smul,hc,
    ← smul_mul_assoc,← map_smul,← Finset.sum_mul,← map_sum]
  rw [← hd, neg_mul, mul_comm ((w l : A) + w m + w n) Q, neg_smul]
  abel

private theorem horizontal_same (w : I → ℕ) (x : I → A) (i j k : I) :
    chartForm K w x i [i,j,k] = 0 := by
  apply Subtype.ext
  let E := fun a => (w a : A) * x a
  let d := fun a => D K A (x a)
  let t := ExteriorAlgebra.ι A (d i)
  let h := horizontal E d [j,k]
  let v := wedge (A := A) d [j,k]
  change E i • (t * v) - t * (E i • v - t * h) = 0
  rw [mul_sub, mul_smul_comm, ← mul_assoc t t h, show t * t = 0 from ExteriorAlgebra.ι_sq_zero _,
    zero_mul, sub_zero, sub_self]

private theorem horizontal_repeated (w : I → ℕ) (x : I → A) (l m n : I) :
    let H := fun t => chartForm K w x t [l,m,n]
    H l = 0 ∧ H m = 0 ∧ H n = 0 := by
  dsimp only
  refine ⟨horizontal_same w x l m n,?_,?_⟩
  · rw [CycleQ2WeightedFormSwaps.swap₂ K w x m l m n, horizontal_same w x m l n, neg_zero]
  · rw [CycleQ2WeightedFormSwaps.swap₃ K w x n l m n,
      CycleQ2WeightedFormSwaps.swap₂ K w x n l n m, horizontal_same w x n l m, neg_zero, neg_zero]

/-- Upon inverting two gradient entries, the weighted Euler equation on Q
and the equality of the two normal jet multipliers give the ordered edge differential. -/
theorem ordered_from_jets
    (w : I → ℕ) (φ : MvPolynomial I K →ₐ[K] A) (f : MvPolynomial I K) {d : ℕ}
    (hf : f.IsWeightedHomogeneous w d) (hf₀ : φ f = 0) (e : Fin 5 ≃ I)
    (u v : A) (hu : u * φ (pderiv (e 0) f) = 1) (hv : v * φ (pderiv (e 1) f) = 1)
    (Q : A) (c : I → A) (V₀ V₁ : A)
    (hd : D K A Q = ∑ a, c a • D K A (φ (X a)))
    (he : ∑ a, c a * ((w a : A) * φ (X a)) = -((w (e 2) : A) + w (e 3) + w (e 4)) * Q)
    (hm : u * (c (e 0) + V₁) = v * (c (e 1) + V₀)) :
    let x := fun a => φ (X a)
    let H := fun a => chartForm K w x a [e 2,e 3,e 4]
    deRhamDiff K A 2 (Q • chartForm K w x (e 2) [e 3,e 4]) =
      V₁ • H (e 0) + V₀ • H (e 1) := by
  intro x H
  let F := fun a => φ (pderiv a f)
  let M := u * (c (e 0) + V₁)
  have h₀ : c (e 0) + V₁ = M * F (e 0) := by
    change _ = u * (c (e 0) + V₁) * φ (pderiv (e 0) f)
    rw [mul_right_comm,hu,one_mul]
  have h₁ : c (e 1) + V₀ = M * F (e 1) := by
    change _ = (u * (c (e 0) + V₁)) * φ (pderiv (e 1) f)
    rw [hm,mul_right_comm,hv,one_mul]
  obtain ⟨h₂,h₃,h₄⟩ := horizontal_repeated (K := K) w x (e 2) (e 3) (e 4)
  change H (e 2) = 0 at h₂
  change H (e 3) = 0 at h₃
  change H (e 4) = 0 at h₄
  have red (s : I → A) : ∑ a, s a • H a = s (e 0) • H (e 0) + s (e 1) • H (e 1) := by
    rw [← e.sum_comp (fun a => s a • H a)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, h₂,h₃,h₄,smul_zero, add_zero]
  have hF : (∑ a, F a • H a) = 0 := polynomial_conormal_sum w φ f hf hf₀ [e 2,e 3,e 4]
  rw [red] at hF
  have hs := congrArg (fun z : deRhamModule K A 3 => M • z) hF
  simp only [smul_add, smul_smul,← h₀,← h₁,add_smul,smul_zero] at hs
  have h : deRhamDiff K A 2 (Q • chartForm K w x (e 2) [e 3,e 4]) = -(∑ a, c a • H a) :=
    differential_edge w x c Q (e 2) (e 3) (e 4) hd he
  rw [h,red]
  linear_combination (norm := abel) -hs

end CycleQ2TriplePoleVertex
#print axioms CycleQ2TriplePoleVertex.differential_edge
#print axioms CycleQ2TriplePoleVertex.ordered_from_jets

noncomputable section
namespace CycleQ2TriplePoleVertex

open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2WeightedHorizontal (chartForm)
open CycleQ2WeightedVertexOrientation (vertexOdd pair_of_ordered_coefficients)
open CycleQ2WeightedEdgeOrientation (signed)
open CycleQ2TriplePoleMixed (poleThreeEdge edgeCoefficient)

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
local notation "I" => Fin 5

/-- The three-form in the gradient chart with normal i for a pole of order three. -/
def poleThreeVertex (w : I → ℕ) (φ : MvPolynomial I K →ₐ[K] A)
    (f p : MvPolynomial I K) (u : I → A) (i : I) : deRhamModule K A 3 :=
  vertexCoefficient (φ p) (fun a => φ (pderiv a p)) u
    (fun a b => φ (pderiv a (pderiv b p))) (fun a b => φ (pderiv a (pderiv b f)))
    (fun a b c => φ (pderiv a (pderiv b (pderiv c f)))) i •
    signed (vertexOdd i) (chartForm K w (fun a => φ (X a)) (i.succAbove 0)
      [i.succAbove 1, i.succAbove 2, i.succAbove 3])

/-- On every ordered gradient overlap, the two weight-twelve vertex residues
differ by the exterior differential of their edge. -/
theorem vertex_difference (w : I → ℕ) (φ : MvPolynomial I K →ₐ[K] A)
    (f p : MvPolynomial I K) (hf : f.IsWeightedHomogeneous w 6)
    (hp : p.IsWeightedHomogeneous w 12) (hF : φ f = 0) (hw : ∑ a, w a = 6)
    (u : I → A) (i j : I) (hwi : 2 * w i ≤ 6) (hwj : 2 * w j ≤ 6)
    (hi : u i * φ (pderiv i f) = 1) (hj : u j * φ (pderiv j f) = 1) :
    deRhamDiff K A 2 (poleThreeEdge K w φ f p u i j) =
      poleThreeVertex w φ f p u j - poleThreeVertex w φ f p u i := by
  let dB := fun a => φ (pderiv a p)
  let B₂ := fun a b => φ (pderiv a (pderiv b p))
  let F₂ := fun a b => φ (pderiv a (pderiv b f))
  let F₃ := fun a b c => φ (pderiv a (pderiv b (pderiv c f)))
  let V := vertexCoefficient (φ p) dB u B₂ F₂ F₃
  let Q := edgeCoefficient (φ p) dB u F₂ i j
  let c := edgePartial (φ p) dB u B₂ F₂ F₃ i j
  apply pair_of_ordered_coefficients K w (fun a => φ (X a)) Q (V i) (V j) i j (fun h => congrArg V h)
  intro e h₀ h₁
  subst i
  subst j
  have he : w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) = 6 := by
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, add_zero, add_assoc]
      using (e.sum_comp w).trans hw
  apply ordered_from_jets w φ f hf hF e _ _ hi hj Q c
  · exact edgePartial_differential φ f p u _ _ hi hj
  · exact edgePartial_euler w φ f p hf hp e he hwi hwj u hi hj
  · obtain ⟨_, h⟩ := edge_normal_conormal φ f p u (e 0) (e 1) hi hj
    change c (e 1) + V (e 0) = u (e 0) * (c (e 0) + V (e 1)) * φ (pderiv (e 1) f) at h
    rw [h, mul_left_comm, hj, mul_one]

end CycleQ2TriplePoleVertex
end

#print axioms CycleQ2TriplePoleVertex.vertex_difference

/-! # The triple-pole vertex on normalized weighted charts -/
noncomputable section
namespace CycleQ2TriplePoleVertex

open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2WeightedVertexOrientation (vertexOdd)
open CycleQ2WeightedEdgeOrientation (signed)
open CycleQ2WeightedHorizontal (chartForm chartForm_rescale chartForm_map)
open CycleQ2DoublePoleWeights (sexticWeight eval_scale scale scaleInverse)

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
local notation "I" => Fin 5

/-- Numerator obtained by clearing the fifth power of the normal gradient. -/
def clearedVertex (f p : MvPolynomial I K) (i : I) : MvPolynomial I K :=
  let d := pderiv i
  let f₁ := d f
  let f₂ := d f₁
  let h := f₁ * d p - p * f₂
  f₁ * d h - 3 * (h * f₂)

private theorem vertex_fraction (φ : MvPolynomial I K →ₐ[K] A) (f p : MvPolynomial I K)
    (u : I → A) (i : I) (hi : u i * φ (pderiv i f) = 1) :
    vertexCoefficient (φ p) (fun a => φ (pderiv a p)) u
      (fun a b => φ (pderiv a (pderiv b p))) (fun a b => φ (pderiv a (pderiv b f)))
      (fun a b c => φ (pderiv a (pderiv b (pderiv c f)))) i =
      u i ^ 5 * φ (clearedVertex f p i) := by
  simp only [vertexCoefficient, clearedVertex, map_add, map_sub, Derivation.leibniz,
    smul_eq_mul, map_mul, map_ofNat]
  linear_combination (-u i ^ 3 * φ (pderiv i (pderiv i p)) * (1 + u i * φ (pderiv i f)) +
    3 * u i ^ 4 * φ (pderiv i p) * φ (pderiv i (pderiv i f)) +
    φ p * u i ^ 4 * φ (pderiv i (pderiv i (pderiv i f)))) * hi

theorem clearedVertex_weight (f p : MvPolynomial I K)
    (hf : f.IsWeightedHomogeneous sexticWeight 6) (hp : p.IsWeightedHomogeneous sexticWeight 12)
    (i : I) : (clearedVertex f p i).IsWeightedHomogeneous sexticWeight (4 * (6 - sexticWeight i)) := by
  let m := sexticWeight i
  have hm : m ≤ 2 := (show ∀ i, sexticWeight i ≤ 2 by decide) i
  have hf₁ := hf.pderiv (i := i) (show 6 - m + m = 6 by omega)
  have hf₂ := hf₁.pderiv (i := i) (show 6 - 2*m + m = 6 - m by omega)
  have hp₁ := hp.pderiv (i := i) (show 12 - m + m = 12 by omega)
  have h₁ := hf₁.mul hp₁
  have h₂ := hp.mul hf₂
  rw [show 6 - m + (12 - m) = 18 - 2*m by omega] at h₁
  rw [show 12 + (6 - 2*m) = 18 - 2*m by omega] at h₂
  have hh := h₁.sub h₂
  have hd := hh.pderiv (i := i) (show 18 - 3*m + m = 18 - 2*m by omega)
  have h₃ := hf₁.mul hd
  have h₄ := hh.mul hf₂
  rw [show 6 - m + (18 - 3*m) = 4 * (6-m) by omega] at h₃
  rw [show 18 - 2*m + (6 - 2*m) = 4 * (6-m) by omega] at h₄
  unfold clearedVertex
  apply h₃.sub
  rw [show ∀ x : MvPolynomial I K, 3 * x = x + x + x from fun x => by ring]
  exact (h₄.add h₄).add h₄

theorem poleThreeVertex_closed (w : I → ℕ) (φ : MvPolynomial I K →ₐ[K] A)
    (f p : MvPolynomial I K) (u : I → A) (i a : I) (hne : a ≠ i) (ha : φ (X a) = 1)
    (hF : φ f = 0) (hi : u i * φ (pderiv i f) = 1) :
    deRhamDiff K A 3 (poleThreeVertex w φ f p u i) = 0 := by
  have h := CycleQ2DoublePoleVertexClosure.sorted_fraction_closed w φ
    (clearedVertex f p i) f i a hne ha hF (u i) hi 5
  unfold poleThreeVertex
  rw [vertex_fraction φ f p u i hi]
  cases hs : vertexOdd i <;> simpa only [signed, hs, Bool.false_eq_true, ite_false,
    ite_true, smul_neg, map_neg, neg_eq_zero] using h

/-- Restricting or changing a projective frame preserves the pole-three vertex,
including the factor contributed by the Euler contraction. -/
theorem poleThreeVertex_changeFrame {B : Type} [CommRing B] [Algebra K B]
    (g : A →ₐ[K] B) (z : Bˣ) (x u : I → A) (y v : I → B)
    (hxy : g ∘ x = scale sexticWeight (z : B) y) (f p : MvPolynomial I K)
    (hf : f.IsWeightedHomogeneous sexticWeight 6) (hp : p.IsWeightedHomogeneous sexticWeight 12)
    (i : I) (hi : u i * aeval x (pderiv i f) = 1) (hi' : v i * aeval y (pderiv i f) = 1) :
    deRhamMap g 3 (poleThreeVertex sexticWeight (aeval x) f p u i) =
      poleThreeVertex sexticWeight (aeval y) f p v i := by
  let m := 6 - sexticWeight i
  let l := [i.succAbove 1, i.succAbove 2, i.succAbove 3]
  let j := i.succAbove 0
  have hw : ((j :: l).map sexticWeight).sum = m :=
    (show ∀ i : I, ([i.succAbove 0,i.succAbove 1,i.succAbove 2,i.succAbove 3].map sexticWeight).sum =
      6 - sexticWeight i by decide) i
  have hu := CycleQ2WeightedCechEdges.gradientInverse_changeFrame K g z x y hxy f hf i (u i) (v i) hi hi'
  have hβ : g (u i ^ 5 * aeval x (clearedVertex f p i)) * (z : B)^m =
      v i ^ 5 * aeval y (clearedVertex f p i) := by
    rw [map_mul, map_pow, comp_aeval_apply]
    change g (u i) ^ 5 * aeval (g ∘ x) _ * (z : B)^m = _
    rw [hxy, eval_scale (clearedVertex_weight f p hf hp i), hu]
    change (((↑z⁻¹ : B)^m * v i)^5 * ((z : B)^(4*m) * _) * (z : B)^m) = _
    rw [Nat.mul_comm 4 m, pow_mul]
    have hc : (↑z⁻¹ : B)^m * (z : B)^m = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
    linear_combination (norm := ring)
      (v i ^ 5 * aeval y (clearedVertex f p i) *
        (((↑z⁻¹ : B)^m * (z : B)^m)^4 + ((↑z⁻¹ : B)^m * (z : B)^m)^3 +
         ((↑z⁻¹ : B)^m * (z : B)^m)^2 + ((↑z⁻¹ : B)^m * (z : B)^m) + 1)) * hc
  unfold poleThreeVertex
  rw [vertex_fraction _ f p u i hi, vertex_fraction _ f p v i hi']
  simp only [aeval_X]
  have hform : deRhamMap g 3 (chartForm K sexticWeight x j l) =
      (z : B)^m • chartForm K sexticWeight y j l := by
    change deRhamMap g l.length (chartForm K sexticWeight x j l) = _
    rw [chartForm_map K g sexticWeight x j l, hxy]
    unfold scale
    rw [chartForm_rescale, hw]
  change deRhamMap g 3 (_ • signed (vertexOdd i) (chartForm K sexticWeight x j l)) =
    _ • signed (vertexOdd i) (chartForm K sexticWeight y j l)
  rw [deRhamMap_smul]
  cases vertexOdd i <;> simp only [signed, ite_true, ite_false, Bool.false_eq_true,
    map_neg, hform, smul_neg, smul_smul, hβ]

/-- The pullbacks of two vertex representatives agree once the coordinates
and the chosen inverse normal agree in the common algebra. -/
theorem vertex_map_eq {B R : Type} [CommRing B] [CommRing R] [Algebra K B] [Algebra K R]
    (g : A →ₐ[K] R) (h : B →ₐ[K] R) (w : I → ℕ) (x : I → A) (y : I → B)
    (f p : MvPolynomial I K) (u : I → A) (v : I → B) (i : I)
    (hx : g ∘ x = h ∘ y) (hu : g (u i) = h (v i)) :
    deRhamMap g 3 (poleThreeVertex w (aeval x) f p u i) =
      deRhamMap h 3 (poleThreeVertex w (aeval y) f p v i) := by
  unfold poleThreeVertex vertexCoefficient
  simp only [aeval_X, deRhamMap_smul, map_sub, map_add, map_mul, map_pow, map_ofNat,
    comp_aeval_apply, hu]
  have hxy : (fun a => g (x a)) = fun a => h (y a) := hx
  cases vertexOdd i <;> simp only [signed, ite_true, ite_false, Bool.false_eq_true, map_neg]
  all_goals
    erw [chartForm_map K g w x _ _, chartForm_map K h w y _ _]
    simp only [hx, hxy]

end CycleQ2TriplePoleVertex
end
#print axioms CycleQ2TriplePoleVertex.poleThreeVertex_closed
