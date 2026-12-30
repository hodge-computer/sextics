import HodgeComputer.Constructions.EllipticPoints.LocalResidue

/-!
# Naturality of the double-pole cocycle

These identities let us use arbitrary normalized representatives of a
projective point, over arbitrary complex algebras including rings of sections.
-/

noncomputable section
namespace EllipticPoints.Projective
open Interior HodgeComputer.CechDeRham MvPolynomial

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {x : Index → A} {y : Index → B} {i j : Index} {a b : A}

theorem eval_map (φ : A →ₐ[ℂ] B) (x : Index → A) (p : P) :
    φ (aeval x p) = aeval (φ ∘ x) p := by
  have e : φ.comp (aeval x) = aeval (φ ∘ x) := by ext; simp
  exact AlgHom.congr_fun e p

theorem grad_map (φ : A →ₐ[ℂ] B) (x : Index → A) (p : P) (i : Index) :
    φ (grad x p i) = grad (φ ∘ x) p i := eval_map _ _ _

theorem map_axis (φ : A →ₐ[ℂ] B) (i : Index) :
    φ ∘ axis i = axis i := by
  funext l
  simp [axis]

theorem vertex_map (φ : A →ₐ[ℂ] B) (x : Index → A) (i : Index) (a : A) :
    deRhamMap φ 4 (vertex x i a) = vertex (φ ∘ x) i (φ a) := by
  apply Subtype.ext
  change deRhamAlgMap φ ((factor x i a * a) • vertexBase x i) =
    (factor (φ ∘ x) i (φ a) * φ a) • vertexBase (φ ∘ x) i
  simp only [factor, map_smul_E, map_mul, map_sub, eval_map, grad_map,
    vertexBase, map_w₂, map_axis]

theorem edge_map (φ : A →ₐ[ℂ] B) (x : Index → A) (i j : Index) (a b : A) :
    deRhamMap φ 3 (edge x i j a b) = edge (φ ∘ x) i j (φ a) (φ b) := by
  apply Subtype.ext
  change deRhamAlgMap φ (pair x a b • edgeBase x i j) =
    pair (φ ∘ x) (φ a) (φ b) • edgeBase (φ ∘ x) i j
  simp only [pair, map_smul_E, map_mul, eval_map, edgeBase, map_w₃, map_axis]

theorem normal_scale (t : A) (x : Index → A) (i : Index) :
    grad (t • x) F i = t^5 * grad x F i :=
  eval_scale (n := 5) (homogeneous.pderiv (i := i)) t x

theorem inverse_scale {t a' : A} (ha : grad x F i * a = 1)
    (ha' : grad (t • x) F i * a' = 1) : t^5 * a' = a := by
  rw [normal_scale, mul_comm _ (grad _ _ _), mul_assoc] at ha'
  exact left_inv_eq_right_inv ((mul_comm _ _).trans ha') ha

theorem factor_scale {t a' : A} (h : t^5 * a' = a) :
    factor (t • x) i a' = factor x i a := by
  subst a
  unfold factor grad
  rw [eval_scale (n := 5) (numerator_homogeneous.pderiv (i := i)),
    eval_scale numerator_homogeneous,
    eval_scale (n := 4) ((homogeneous.pderiv (i := i)).pderiv (i := i))]
  ring

theorem vertex_scale {t a' : A} (ht : IsUnit t)
    (ha : grad x F i * a = 1) (ha' : grad (t • x) F i * a' = 1) :
    vertex (t • x) i a' = vertex x i a := by
  have h := inverse_scale ha ha'
  apply Subtype.ext
  change (factor (t • x) i a' * a') • vertexBase (t • x) i =
    (factor x i a * a) • vertexBase x i
  rw [factor_scale h, vertexBase, vertexBase, frame₂ _ _ _ ht order (by decide), smul_smul,
    mul_assoc, mul_comm a', h]

theorem edge_scale {t a' b' : A} (ht : IsUnit t)
    (ha : grad x F i * a = 1) (ha' : grad (t • x) F i * a' = 1)
    (hb : grad x F j * b = 1) (hb' : grad (t • x) F j * b' = 1) :
    edge (t • x) i j a' b' = edge x i j a b := by
  apply Subtype.ext
  change pair (t • x) a' b' • edgeBase (t • x) i j = pair x a b • edgeBase x i j
  rw [edgeBase, edgeBase, frame₃ _ _ _ _ ht order (by decide), smul_smul]
  congr 1
  rw [pair, pair, eval_scale numerator_homogeneous, ← inverse_scale ha ha', ← inverse_scale hb hb']
  ring

theorem vertex_change (φ : A →ₐ[ℂ] B) {t a' : B}
    (ht : IsUnit t) (hy : y = t • (φ ∘ x)) (ha : grad x F i * a = 1)
    (ha' : grad y F i * a' = 1) :
    deRhamMap φ 4 (vertex x i a) = vertex y i a' := by
  subst y
  rw [vertex_map]
  exact (vertex_scale ht (by rw [← grad_map, ← map_mul, ha, map_one]) ha').symm

theorem edge_change (φ : A →ₐ[ℂ] B) {t a' b' : B}
    (ht : IsUnit t) (hy : y = t • (φ ∘ x)) (ha : grad x F i * a = 1)
    (ha' : grad y F i * a' = 1) (hb : grad x F j * b = 1)
    (hb' : grad y F j * b' = 1) :
    deRhamMap φ 3 (edge x i j a b) = edge y i j a' b' := by
  subst y
  rw [edge_map]
  exact (edge_scale ht (by rw [← grad_map, ← map_mul, ha, map_one]) ha'
    (by rw [← grad_map, ← map_mul, hb, map_one]) hb').symm

end EllipticPoints.Projective
