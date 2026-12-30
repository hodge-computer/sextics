import HodgeComputer.Constructions.EllipticPoints.FirstOrder
import HodgeComputer.Constructions.EllipticPoints.RescaleForms

/-!
# Conormal identities for projective residues

We work in a complex algebra with a tuple x satisfying F(x)=0.
Write Ω for Euler's contraction of the ordered volume form,
Uᵢ for ιᵢΩ and Vᵢⱼ for ιᵢιⱼΩ. The four identities for wedging
with dF are used without division until a specified partial is a unit.
-/

noncomputable section
namespace EllipticPoints.Projective
open Interior HodgeComputer.CechDeRham

abbrev order : List Index := List.finRange 6

theorem mem_order (i : Index) : i ∈ order := List.mem_finRange i

variable {A : Type} [CommRing A] [Algebra ℂ A]

def axis (i : Index) (j : Index) : A := if j = i then 1 else 0

theorem axis_const (i j : Index) : dx (axis (A := A) i j) = 0 := by
  unfold axis
  split <;> simp

variable (x : Index → A)

def omegaForm : E A := w₁ (dx ∘ x) x order
def face (i : Index) : E A := w₁ (dx ∘ x) (axis (A := A) i) order
def vertexBase (i : Index) : E A := w₂ (dx ∘ x) x (axis (A := A) i) order
def pairFace (i j : Index) : E A := w₂ (dx ∘ x) (axis (A := A) j) (axis (A := A) i) order
def edgeBase (i j : Index) : E A := w₃ (dx ∘ x) x (axis (A := A) j) (axis (A := A) i) order

def arrow (v : Index → A) : E A := ∑ p, v p • dx (x p)

theorem dx_vertex (i p : Index) :
    dx (x p) * vertexBase x i = axis (A := A) i p • omegaForm x - x p • face x i :=
  (exterior_dx x).wedge₂ x (axis (A := A) i) (mem_order p)

theorem dx_edge (i j p : Index) :
    dx (x p) * edgeBase x i j = x p • pairFace x i j -
      axis (A := A) j p • vertexBase x i + axis (A := A) i p • vertexBase x j :=
  (exterior_dx x).wedge₃ x (axis (A := A) j) (axis (A := A) i) (mem_order p)

theorem dx_corner (i j k p : Index) :
    dx (x p) * w₄ (dx ∘ x) x (axis (A := A) k) (axis (A := A) j) (axis (A := A) i) order =
      -x p • w₃ (dx ∘ x) (axis (A := A) k) (axis (A := A) j) (axis (A := A) i) order +
      axis (A := A) k p • edgeBase x i j - axis (A := A) j p • edgeBase x i k + axis (A := A) i p • edgeBase x j k :=
  (exterior_dx x).wedge₄ x (axis (A := A) k) (axis (A := A) j) (axis (A := A) i) (mem_order p)

omit [Algebra ℂ A] in
theorem sum_axis (i : Index) (v : Index → A) : ∑ p, v p * axis (A := A) i p = v i := by
  simp [axis]

theorem arrow_vertex (i : Index) (v : Index → A) :
    arrow x v * vertexBase x i = v i • omegaForm x - (∑ p, x p * v p) • face x i := by
  simp only [arrow, Finset.sum_mul, smul_mul_assoc, dx_vertex, smul_sub, smul_smul,
    Finset.sum_sub_distrib, ← Finset.sum_smul, sum_axis, mul_comm (v _) (x _)]

theorem arrow_edge (i j : Index) (v : Index → A) :
    arrow x v * edgeBase x i j = (∑ p, x p * v p) • pairFace x i j -
      v j • vertexBase x i + v i • vertexBase x j := by
  simp only [arrow, Finset.sum_mul, smul_mul_assoc, dx_edge, smul_sub, smul_add, smul_smul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, sum_axis,
    mul_comm (v _) (x _)]

theorem arrow_corner (i j k : Index) (v : Index → A) :
    arrow x v * w₄ (dx ∘ x) x (axis (A := A) k) (axis (A := A) j) (axis (A := A) i) order =
      -(∑ p, x p * v p) • w₃ (dx ∘ x) (axis (A := A) k) (axis (A := A) j) (axis (A := A) i) order +
      v k • edgeBase x i j - v j • edgeBase x i k + v i • edgeBase x j k := by
  simp only [arrow, Finset.sum_mul, smul_mul_assoc, dx_corner, smul_sub, smul_add, smul_smul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, sum_axis,
    mul_neg, Finset.sum_neg_distrib, mul_comm (v _) (x _)]

variable {x}

theorem conormal (hF : equation x = 0) :
    arrow x (grad x F) = 0 ∧ ∑ p, x p * grad x F p = 0 := by
  constructor
  · rw [arrow, ← chain, eval_F, hF, map_zero]
  · rw [euler x F homogeneous, eval_F, hF, mul_zero]

theorem omega_zero (hF : equation x = 0) {i : Index} {a : A} (hi : grad x F i * a = 1) :
    omegaForm x = 0 := by
  have h := arrow_vertex x i (grad x F)
  rw [(conormal hF).1, (conormal hF).2, zero_mul, zero_smul, sub_zero] at h
  have u : IsUnit (grad x F i) := isUnit_of_mul_isUnit_left (hi.symm ▸ isUnit_one)
  exact u.smul_eq_zero.mp h.symm

theorem face_zero (hF : equation x = 0) {l i : Index} {a : A} (hl : x l = 1)
    (hi : grad x F i * a = 1) : face x i = 0 := by
  have h := dx_vertex x i l
  rw [hl, Derivation.map_one_eq_zero, zero_mul, omega_zero hF hi, smul_zero, one_smul] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem vertex_relation (hF : equation x = 0) (i j : Index) :
    grad x F j • vertexBase x i = grad x F i • vertexBase x j := by
  have h := arrow_edge x i j (grad x F)
  rw [(conormal hF).1, (conormal hF).2, zero_mul, zero_smul, zero_sub] at h
  exact (neg_add_eq_zero.mp h.symm)

theorem edge_relation (hF : equation x = 0) (i j k : Index) :
    grad x F k • edgeBase x i j - grad x F j • edgeBase x i k +
      grad x F i • edgeBase x j k = 0 := by
  have h := arrow_corner x i j k (grad x F)
  rw [(conormal hF).1, (conormal hF).2, zero_mul, neg_zero, zero_smul, zero_add] at h
  exact h.symm

end EllipticPoints.Projective
