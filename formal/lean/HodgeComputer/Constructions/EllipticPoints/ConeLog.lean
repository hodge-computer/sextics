import HodgeComputer.Constructions.EllipticPoints.AmbientResidue
import HodgeComputer.Constructions.EllipticPoints.LogChange

/-!
# The two logarithmic coefficients as forms in each gradient ring

These formulas work directly in the modules of four- and three-forms.
The terms proportional to F are the regular parts in the logarithmic
presentation, before passing from the cone chart to the hypersurface.
-/

noncomputable section
namespace EllipticPoints.Projective.Pole
open HodgeComputer.CechDeRham Poincare MvPolynomial Interior

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {x : Index → A} {i j : Index} {a b u : A}

def regV (x : Index → A) (i : Index) (a : A) : Ω A 5 :=
  ⟨(6 * factor x i a * a) • face x i,Submodule.smul_mem _ _ (mem₁ x (axis i) order)⟩

def regE (x : Index → A) (i j : Index) (a b : A) : Ω A 4 :=
  ⟨(-(6 * pair x a b)) • pairFace x i j,Submodule.smul_mem _ _ (mem₂ x (axis j) (axis i) order)⟩

theorem logV (ha : grad x F i * a = 1) :
    (num (aeval x F) (vertex x i a) (regV x i a)).val = factor x i a • omegaForm x := by
  have e := arrow_vertex x i (grad x F)
  rw [arrow,← chain,euler _ _ homogeneous,Nat.cast_ofNat] at e
  change dx (aeval x F) * ((factor x i a * a) • vertexBase x i)
    + aeval x F • (6 * factor x i a * a) • face x i = _
  rw [mul_smul_comm,e,smul_sub,smul_smul,show factor x i a * a * grad x F i =
    factor x i a * (grad x F i * a) by ring,ha,mul_one]
  module

theorem logE (ha : grad x F i * a = 1) (hb : grad x F j * b = 1) :
    (num (aeval x F) (edge x i j a b) (regE x i j a b)).val =
      (aeval x numerator * b) • vertexBase x j - (aeval x numerator * a) • vertexBase x i := by
  have e := arrow_edge x i j (grad x F)
  rw [arrow,← chain,euler _ _ homogeneous,Nat.cast_ofNat] at e
  change dx (aeval x F) * (pair x a b • edgeBase x i j)
    + aeval x F • (-(6 * pair x a b)) • pairFace x i j = _
  have ha' : pair x a b * grad x F i = aeval x numerator * b := by
    rw [pair,show aeval x numerator * a * b * grad x F i =
      aeval x numerator * b * (grad x F i * a) by ring,ha,mul_one]
  have hb' : pair x a b * grad x F j = aeval x numerator * a := by
    rw [pair,show aeval x numerator * a * b * grad x F j =
      aeval x numerator * a * (grad x F j * b) by ring,hb,mul_one]
  rw [mul_smul_comm,e,smul_add,smul_sub,smul_smul,smul_smul,smul_smul,hb',ha']
  module

theorem correction_map (φ : A →ₐ[ℂ] B) (x : Index → A) (i : Index) (a u : A) :
    deRhamMap φ 4 (correction x i a u) = correction (φ ∘ x) i (φ a) (φ u) := by
  apply Subtype.ext
  change deRhamAlgMap φ ((aeval x numerator * a * u) • vertexBase x i) =
    (aeval (φ ∘ x) numerator * φ a * φ u) • vertexBase (φ ∘ x) i
  rw [map_smul_E,map_mul,map_mul,eval_map,vertexBase,map_w₂,map_axis]
  rfl

variable (φ : A →ₐ[ℂ] B) {v : B}

theorem vertex_log (ha : grad x F i * a = 1) (hv : aeval (φ ∘ x) F * v = 1) :
    Log φ (aeval x F) (doublePole (φ ∘ x) v + d (correction (φ ∘ x) i (φ a) v))
      (vertex x i a) (regV x i a) := by
  have hd : grad (φ ∘ x) F i * φ a = 1 := by rw [← grad_map,← map_mul,ha,map_one]
  rw [Log,d,reduce_pole hd hv]
  apply Subtype.ext
  change φ (aeval x F) • (factor (φ ∘ x) i (φ a) * v) • omegaForm (φ ∘ x) =
    deRhamAlgMap φ (num _ _ _).val
  rw [logV ha,map_smul_E,omegaForm,omegaForm,map_w₁,eval_map,smul_smul,
    show aeval (φ ∘ x) F * (factor (φ ∘ x) i (φ a) * v) =
      factor (φ ∘ x) i (φ a) * (aeval (φ ∘ x) F * v) by ring,hv,mul_one]
  simp only [factor,map_sub,map_mul,grad_map,eval_map]

theorem edge_log (ha : grad x F i * a = 1) (hb : grad x F j * b = 1)
    (hv : aeval (φ ∘ x) F * v = 1) :
    Log φ (aeval x F)
      (correction (φ ∘ x) j (φ b) v - correction (φ ∘ x) i (φ a) v)
      (edge x i j a b) (regE x i j a b) := by
  apply Subtype.ext
  change φ (aeval x F) • ((aeval (φ ∘ x) numerator * φ b * v) • vertexBase (φ ∘ x) j -
      (aeval (φ ∘ x) numerator * φ a * v) • vertexBase (φ ∘ x) i) =
    deRhamAlgMap φ (num _ _ _).val
  rw [logE ha hb,map_sub,map_smul_E,map_smul_E,map_mul,map_mul,eval_map,eval_map]
  simp only [vertexBase,map_w₂,map_axis]
  rw [smul_sub,smul_smul,smul_smul,mul_left_comm (aeval _ F) _ v,hv,mul_one,
    mul_left_comm (aeval _ F) _ v,hv,mul_one]

end EllipticPoints.Projective.Pole
