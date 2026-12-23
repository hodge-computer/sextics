import HodgeComputer.Constructions.EllipticPoints.ReflectionPolynomial

/-!
# Reflection on the double-pole residue forms

For a diagonal change of coordinates the ordered wedge and its contractions
transform by the product of all signs when the contracted vectors are
transported too. Both parts of the Čech cocycle are fixed.
-/

noncomputable section
namespace EllipticPoints.Interior

variable {I A B : Type} [CommRing A] [Ring B] [Algebra A B]
  (σ : I → A) (D : I → B) (a b c : I → A)

omit [CommRing A] in
theorem entries {T : Type} [SMul A T] (f : I → T) (i : I) :
    (σ • f) i = σ i • f i := rfl

theorem diagonal₀ (l : List I) :
    w₀ (σ • D) l = (l.map σ).prod • w₀ D l := by
  induction l with
  | nil => simp [w₀]
  | cons i l ih =>
    rw [w₀, w₀, ih, entries, smul_mul_assoc, mul_smul_comm, smul_smul,
      List.map_cons, List.prod_cons]

theorem diagonal₁ (l : List I) :
    w₁ (σ • D) (σ • a) l = (l.map σ).prod • w₁ D a l := by
  induction l with
  | nil => simp [w₁]
  | cons i l ih =>
    rw [w₁, w₁, diagonal₀, ih, entries, entries, smul_eq_mul,
      smul_mul_assoc, mul_smul_comm, List.map_cons, List.prod_cons]
    module

theorem diagonal₂ (l : List I) :
    w₂ (σ • D) (σ • a) (σ • b) l = (l.map σ).prod • w₂ D a b l := by
  induction l with
  | nil => simp [w₂]
  | cons i l ih =>
    rw [w₂, w₂, diagonal₁, diagonal₁, ih, entries, entries, entries, smul_eq_mul, smul_eq_mul,
      smul_mul_assoc, mul_smul_comm, List.map_cons, List.prod_cons]
    module

theorem diagonal₃ (l : List I) :
    w₃ (σ • D) (σ • a) (σ • b) (σ • c) l = (l.map σ).prod • w₃ D a b c l := by
  induction l with
  | nil => simp [w₃]
  | cons i l ih =>
    rw [w₃, w₃, diagonal₂, diagonal₂, diagonal₂, ih, entries, entries, entries, entries,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_mul_assoc, mul_smul_comm, List.map_cons, List.prod_cons]
    module

variable (t : A)

theorem right₂ (l : List I) : w₂ D a (t • b) l = t • w₂ D a b l := by
  induction l with
  | nil => simp [w₂]
  | cons i l ih =>
    rw [w₂, ih, left₁, w₂, Pi.smul_apply, smul_eq_mul, mul_smul_comm]
    module

theorem middle₃ (l : List I) : w₃ D a (t • b) c l = t • w₃ D a b c l := by
  induction l with
  | nil => simp [w₃]
  | cons i l ih =>
    rw [w₃, ih, left₂, right₂, w₃, Pi.smul_apply, smul_eq_mul, mul_smul_comm]
    module

theorem right₃ (l : List I) : w₃ D a b (t • c) l = t • w₃ D a b c l := by
  induction l with
  | nil => simp [w₃]
  | cons i l ih =>
    rw [w₃, ih, right₂, right₂, w₃, Pi.smul_apply, smul_eq_mul, mul_smul_comm]
    module

end EllipticPoints.Interior

namespace EllipticPoints.Projective.Reflection
open Interior MvPolynomial
variable {A : Type} [CommRing A]

theorem determinant : (order.map (ε (A := A))).prod = -1 := by
  rw [show order = [0,1,2,3,4,5] from by decide]
  simp [ε]

theorem signed_axis (i : Index) : (ε (A := A)) • axis i = (ε i : A) • axis (A := A) i := by
  funext j
  by_cases h : j = i <;> simp [axis,h]

variable [Algebra ℂ A] (x : Index → A)

theorem d_change : dx ∘ changeSign x = (ε (A := A)) • (dx ∘ x) := by
  funext i
  have he : dx (ε i : A) = 0 := by unfold ε; split <;> simp
  rw [Function.comp_apply,changeSign,Derivation.leibniz,he,smul_zero,add_zero]
  rfl

theorem neg_omega : omegaForm (changeSign x) = -omegaForm x := by
  unfold omegaForm
  rw [d_change, show changeSign x = ε (A := A) • x from rfl, diagonal₁, determinant,
    neg_one_smul]

theorem numerator_omega :
    aeval (changeSign x) numerator • omegaForm (changeSign x) =
      aeval x numerator • omegaForm x := by rw [neg_P,neg_omega,neg_smul,smul_neg,neg_neg]

theorem vertex_sign (i : Index) :
    (ε i : A) • vertexBase (changeSign x) i = -vertexBase x i := by
  have h := diagonal₂ (ε (A := A)) (dx ∘ x) x (axis i) order
  rw [signed_axis, right₂, determinant, neg_one_smul] at h
  rw [vertexBase, d_change]
  exact h

theorem edge_sign (i j : Index) :
    (ε i * ε j : A) • edgeBase (changeSign x) i j = -edgeBase x i j := by
  have h := diagonal₃ (ε (A := A)) (dx ∘ x) x (axis j) (axis i) order
  rw [signed_axis, signed_axis, right₃, middle₃, smul_smul, determinant, neg_one_smul] at h
  rw [edgeBase, d_change]
  exact h

theorem factor_sign (i : Index) (a : A) :
    factor (changeSign x) i (ε i*a) = -factor x i a := by
  rw [factor, factor, grad_P, neg_P, diagonal_F]
  unfold ε
  split <;> ring

theorem vertex_fixed (i : Index) (a : A) :
    vertex (changeSign x) i (ε i*a) = vertex x i a := by
  apply Subtype.ext
  change (factor (changeSign x) i (ε i*a) * (ε i*a)) • vertexBase (changeSign x) i =
    (factor x i a * a) • vertexBase x i
  rw [factor_sign, mul_comm (ε i) a, ← mul_assoc, mul_smul, vertex_sign, neg_mul, neg_smul,
    smul_neg, neg_neg]

theorem edge_fixed (i j : Index) (a b : A) :
    edge (changeSign x) i j (ε i*a) (ε j*b) = edge x i j a b := by
  apply Subtype.ext
  change pair (changeSign x) (ε i*a) (ε j*b) • edgeBase (changeSign x) i j =
    pair x a b • edgeBase x i j
  have h : pair (changeSign x) (ε i*a) (ε j*b) = -pair x a b * (ε i * ε j) := by
    rw [pair, neg_P, pair]
    ring
  rw [h, mul_smul, edge_sign, neg_smul, smul_neg, neg_neg]

theorem inverse_sign {i : Index} {a : A} (h : grad x F i * a = 1) :
    grad (changeSign x) F i * (ε i*a) = 1 := by
  rw [grad_F,mul_mul_mul_comm,ε_sq,one_mul,h]

end EllipticPoints.Projective.Reflection
