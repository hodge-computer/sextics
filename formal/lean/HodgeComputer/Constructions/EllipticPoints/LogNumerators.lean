import HodgeComputer.Constructions.EllipticPoints.LogPole
import HodgeComputer.Constructions.EllipticPoints.PoleReduction
import HodgeComputer.Constructions.EllipticPoints.FrameChange

/-!
# Polynomial numerators of the reduced form and the Čech correction

At a vertex the denominator is F Fᵢ³. On an edge it is F FᵢFⱼ.
We clear only the invertible partial derivatives in the log numerator.
The two identities in the ambient polynomial ring require no localization.
-/

noncomputable section
namespace EllipticPoints.Projective
open Interior HodgeComputer.CechDeRham MvPolynomial

abbrev coord : Index → P := MvPolynomial.X

def slopeNum (i : Index) : P :=
  pderiv i numerator * pderiv i F - numerator * pderiv i (pderiv i F)

def reducedNum (i : Index) : E P :=
  (slopeNum i * pderiv i F) • omegaForm coord

def overlapNum (i j : Index) : E P :=
  numerator • (pderiv i F • vertexBase coord j - pderiv j F • vertexBase coord i)

theorem reduced_log (i : Index) :
    reducedNum i = logNum F (slopeNum i • vertexBase coord i)
      ((6 * slopeNum i) • face coord i) := by
  have h := arrow_vertex coord i (grad coord F)
  rw [arrow, ← chain, euler _ _ homogeneous, grad, aeval_X_left_apply,
    aeval_X_left_apply, Nat.cast_ofNat] at h
  rw [reducedNum, logNum, mul_smul_comm, h]
  module

theorem overlap_log (i j : Index) :
    overlapNum i j = logNum F (numerator • edgeBase coord i j)
      (-(6 * numerator) • pairFace coord i j) := by
  have h := arrow_edge coord i j (grad coord F)
  rw [arrow, ← chain, euler _ _ homogeneous, grad, grad, aeval_X_left_apply,
    aeval_X_left_apply, aeval_X_left_apply, Nat.cast_ofNat] at h
  rw [overlapNum, logNum, mul_smul_comm, h]
  module

variable {A : Type} [CommRing A] [Algebra ℂ A] (x : Index → A)

theorem eval_coord : (aeval x) ∘ coord = x := by ext i; exact aeval_X _ _

theorem eval_omega : deRhamAlgMap (aeval x) (omegaForm coord) = omegaForm x := by
  rw [omegaForm, map_w₁, eval_coord, omegaForm]

theorem eval_vertexBase (i : Index) :
    deRhamAlgMap (aeval x) (vertexBase coord i) = vertexBase x i := by
  rw [vertexBase, map_w₂, eval_coord, map_axis, vertexBase]

theorem eval_edgeBase (i j : Index) :
    deRhamAlgMap (aeval x) (edgeBase coord i j) = edgeBase x i j := by
  rw [edgeBase, map_w₃, eval_coord, map_axis, map_axis, edgeBase]

variable {x} {i j : Index} {a b u : A}

theorem eval_slopeNum (ha : grad x F i * a = 1) :
    aeval x (slopeNum i) * a^2 = factor x i a := by
  rw [slopeNum, map_sub, map_mul, map_mul, factor, ← grad, ← grad, ← grad]
  rw [sub_mul, show grad x numerator i * grad x F i * a ^ 2 =
    grad x numerator i * (grad x F i * a) * a by ring, ha]
  ring

theorem reduced_on_complement (ha : grad x F i * a = 1) (u : A) :
    a^3 • onComplement (aeval x) u (reducedNum i) = (singlePole x i a u).val := by
  rw [onComplement, reducedNum, map_smul_E, map_mul, eval_omega, ← grad,
    smul_smul, smul_smul]
  change _ = (factor x i a * u) • omegaForm x
  rw [← eval_slopeNum ha, show a^3 * u * (aeval x (slopeNum i) * grad x F i) =
    aeval x (slopeNum i) * a^2 * u * (grad x F i * a) by ring, ha, mul_one]

theorem overlap_on_complement (ha : grad x F i * a = 1) (hb : grad x F j * b = 1)
    (u : A) :
    (a*b) • onComplement (aeval x) u (overlapNum i j) =
      (correction x j b u).val - (correction x i a u).val := by
  rw [onComplement, overlapNum, map_smul_E, map_sub, map_smul_E, map_smul_E,
    eval_vertexBase, eval_vertexBase, ← grad, ← grad]
  change _ = (aeval x numerator * b * u) • vertexBase x j -
    (aeval x numerator * a * u) • vertexBase x i
  have h₁ : a*b*u * aeval x numerator * grad x F i = aeval x numerator * b * u := by
    rw [show a*b*u * aeval x numerator * grad x F i =
      aeval x numerator * b * u * (grad x F i * a) by ring, ha, mul_one]
  have h₂ : a*b*u * aeval x numerator * grad x F j = aeval x numerator * a * u := by
    rw [show a*b*u * aeval x numerator * grad x F j =
      aeval x numerator * a * u * (grad x F j * b) by ring, hb, mul_one]
  rw [smul_smul, smul_smul, smul_sub, smul_smul, smul_smul, h₁, h₂]

theorem reduced_residue (hx : equation x = 0) (ha : grad x F i * a = 1) :
    a^3 • logRes (aeval x) (pderiv i) a (reducedNum i) = (vertex x i a).val := by
  rw [reduced_log, logRes_eq ((eval_F x).trans hx) ha, map_smul_E,
    eval_vertexBase, smul_smul]
  change _ = (factor x i a * a) • vertexBase x i
  rw [← eval_slopeNum ha]
  module

theorem overlap_residue (hx : equation x = 0) (ha : grad x F i * a = 1)
    (j : Index) (b : A) :
    (a*b) • logRes (aeval x) (pderiv i) a (overlapNum i j) = (edge x i j a b).val := by
  rw [overlap_log, logRes_eq ((eval_F x).trans hx) ha, map_smul_E, eval_edgeBase]
  change _ = (aeval x numerator * a * b) • edgeBase x i j
  module

end EllipticPoints.Projective
