import HodgeComputer.Constructions.EllipticPoints.Horizontal

/-!
# The two levels of the double-pole residue cocycle

The vertex on Fᵢ ≠ 0 is ∂ᵢ(P/Fᵢ) · ιᵢΩ/Fᵢ. On a double overlap
the correction is P · ιᵢιⱼΩ/(FᵢFⱼ). The Čech–de Rham sign in degree
four requires d(edgeᵢⱼ) = vertexᵢ − vertexⱼ.
-/

noncomputable section
namespace EllipticPoints.Projective
open Interior HodgeComputer.CechDeRham

variable {A : Type} [CommRing A] [Algebra ℂ A] (x : Index → A)

def vertex (i : Index) (a : A) : deRhamModule ℂ A 4 :=
  ⟨(factor x i a * a) • vertexBase x i,
    Submodule.smul_mem _ _ (mem₂ x x (axis i) order)⟩

def edge (i j : Index) (a b : A) : deRhamModule ℂ A 3 :=
  ⟨pair x a b • edgeBase x i j,
    Submodule.smul_mem _ _ (mem₃ x x (axis j) (axis i) order)⟩

theorem d_vertexBase (i : Index) :
    deRhamTotalDiff ℂ A (vertexBase x i) = (-5 : A) • face x i := by
  rw [vertexBase, d₂ x (axis_const i)]
  norm_num [order, face]

theorem d_edgeBase (i j : Index) :
    deRhamTotalDiff ℂ A (edgeBase x i j) = (4 : A) • pairFace x i j := by
  rw [edgeBase, d₃ x (axis_const j) (axis_const i)]
  norm_num [order, pairFace]

theorem diagonal (i : Index) (a b : A) : edge x i i a b = 0 := by
  apply Subtype.ext
  change pair x a b • edgeBase x i i = 0
  rw [edgeBase, diag₃, smul_zero]

variable {x} {i j k l : Index} {a b c : A}

theorem vertex_closed (hx : equation x = 0) (hl : x l = 1) (ha : grad x F i * a = 1) :
    deRhamDiff ℂ A 4 (vertex x i a) = 0 := by
  apply Subtype.ext
  change deRhamTotalDiff ℂ A ((factor x i a * a) • vertexBase x i) = 0
  have hf := face_zero hx hl ha
  rw [d_smul, d_vertexBase, hf, (vertexJet x ha).differential, ← arrow, arrow_vertex,
    hf, omega_zero hx ha]
  simp

theorem common_volume (hx : equation x = 0)
    (ha : grad x F i * a = 1) (hb : grad x F j * b = 1) :
    a • vertexBase x i = b • vertexBase x j := by
  have h := congrArg ((a*b) • ·) (vertex_relation hx i j)
  rw [smul_smul, smul_smul, mul_assoc, mul_comm b, hb, mul_one,
    mul_comm _ (grad x F i), ← mul_assoc, ha, one_mul] at h
  exact h

theorem pairJet_i (ha : grad x F i * a = 1) (hb : grad x F j * b = 1) :
    (pairJet x ha hb).slope i =
      b * (factor x i a - pair x a b * grad x (MvPolynomial.pderiv j F) i) := by
  rw [pairJet_slope, factor, pair]
  ring

theorem pairJet_j (ha : grad x F i * a = 1) (hb : grad x F j * b = 1) :
    (pairJet x ha hb).slope j =
      a * (factor x j b - pair x a b * grad x (MvPolynomial.pderiv j F) i) := by
  have hm : grad x (MvPolynomial.pderiv i F) j = grad x (MvPolynomial.pderiv j F) i := by
    rw [grad, grad, MvPolynomial.pderiv_comm]
  rw [pairJet_slope, factor, pair, hm]
  ring

theorem edge_diff (hx : equation x = 0)
    (ha : grad x F i * a = 1) (hb : grad x F j * b = 1) :
    deRhamDiff ℂ A 3 (edge x i j a b) = vertex x i a - vertex x j b := by
  apply Subtype.ext
  change deRhamTotalDiff ℂ A (pair x a b • edgeBase x i j) =
    (factor x i a * a) • vertexBase x i - (factor x j b * b) • vertexBase x j
  rw [d_smul, d_edgeBase, (pairJet x ha hb).differential, ← arrow, arrow_edge,
    (pairJet x ha hb).euler, pairJet_weight, pairJet_i ha hb, pairJet_j ha hb]
  simp only [Int.cast_neg, Int.cast_ofNat, mul_comm b (factor x i a - _),
    mul_comm a (factor x j b - _), mul_smul, common_volume hx ha hb]
  module

theorem triangle (hx : equation x = 0)
    (ha : grad x F i * a = 1) (hb : grad x F j * b = 1) (hc : grad x F k * c = 1) :
    edge x j k b c - edge x i k a c + edge x i j a b = 0 := by
  apply Subtype.ext
  change pair x b c • edgeBase x j k - pair x a c • edgeBase x i k +
    pair x a b • edgeBase x i j = 0
  have h := congrArg ((MvPolynomial.aeval x numerator * a * b * c) • ·) (edge_relation hx i j k)
  have ea : MvPolynomial.aeval x numerator * a * b * c * grad x F i = pair x b c := by
    rw [pair, show MvPolynomial.aeval x numerator * a * b * c * grad x F i =
      MvPolynomial.aeval x numerator * b * c * (grad x F i * a) by ring, ha, mul_one]
  have eb : MvPolynomial.aeval x numerator * a * b * c * grad x F j = pair x a c := by
    rw [pair, show MvPolynomial.aeval x numerator * a * b * c * grad x F j =
      MvPolynomial.aeval x numerator * a * c * (grad x F j * b) by ring, hb, mul_one]
  have ec : MvPolynomial.aeval x numerator * a * b * c * grad x F k = pair x a b := by
    rw [pair, mul_assoc _ c, mul_comm c, hc, mul_one]
  simp only [smul_sub, smul_add, smul_smul, ea, eb, ec, smul_zero] at h
  rw [add_comm, ← add_sub_assoc, add_comm, add_sub_assoc, add_comm]
  exact h

end EllipticPoints.Projective
