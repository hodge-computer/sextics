import HodgeComputer.Constructions.EllipticPoints.SelectedForm
import HodgeComputer.Constructions.EllipticPoints.PoleReduction

/-!
# The ordered five-form in the affine chart

All identities are in the exterior algebra of the ambient complex
algebra, before restriction to the fourfold.
-/

noncomputable section
namespace EllipticPoints.Projective.Chart
open Forms Interior HodgeComputer.CechDeRham MvPolynomial

variable {A : Type} [CommRing A] [Algebra ℂ A] (x : Fin 4 → A)

abbrev θ : E A := (volume ℂ x).val
def J (w : A) : A := w^6 - aeval x Affine.g

theorem θ_eq : θ x = dx (x 0) * (dx (x 1) * (dx (x 2) * dx (x 3))) := by
  change ExteriorAlgebra.ιMulti A 4 (KaehlerDifferential.D ℂ A ∘ x) = _
  simp only [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,
    Function.comp_apply,mul_one,dx_eq]
  rfl

theorem θ_comm (u : A) : dx u * θ x = θ x * dx u := by
  rw [θ_eq,← mul_assoc,dx_anticomm u,neg_mul,mul_assoc,← mul_assoc (dx u),
    dx_anticomm u,neg_mul,mul_neg,neg_neg,mul_assoc (dx (x 1)),
    ← mul_assoc (dx u),dx_anticomm u,neg_mul,mul_neg,mul_neg,mul_assoc (dx (x 2)),
    dx_anticomm u,mul_neg,mul_neg,mul_neg,neg_neg]
  simp only [mul_assoc]

theorem face_zero {y : Index → A} (hy : y 0 = 1) : face y 5 = 0 := by
  have h := dx_vertex y 5 0
  simp [axis,hy] at h
  exact h

theorem vertex_atOne (χ : ℂ) (w : A) :
    vertexBase (atOne χ x w) 5 = θ x := by
  rw [vertex_orientation _ (show atOne χ x w 0 = 1 from rfl)]
  rfl

theorem omega_atOne (χ : ℂ) (w : A) :
    omegaForm (atOne χ x w) = algebraMap ℂ A χ • (θ x * dx w) := by
  have h := dx_vertex (atOne χ x w) 5 5
  rw [face_zero (show atOne χ x w 0 = 1 from rfl), vertex_atOne,
    show axis (A := A) 5 5 = 1 by simp [axis],one_smul,smul_zero,sub_zero] at h
  rw [← h,show atOne χ x w 5 = algebraMap ℂ A χ * w from rfl,Derivation.leibniz,
    Derivation.map_algebraMap,smul_zero,add_zero,smul_mul_assoc,θ_comm]

theorem dF_vertex {y : Index → A} (hy : y 0 = 1) :
    dx (aeval y F) * vertexBase y 5 = grad y F 5 • omegaForm y := by
  rw [chain,← arrow,arrow_vertex,face_zero hy,smul_zero,sub_zero]

theorem F_chart (χ : ℂ) (hχ : χ^6 = -1) (w : A) :
    aeval (atOne χ x w) F = -J x w := by
  rw [eval_F,equation_atOne χ hχ,J,neg_sub]

theorem wedge_J (w : A) :
    θ x * dx (J x w) = (6 * w^5) • (θ x * dx w) := by
  obtain ⟨χ,hχ⟩ := root_exists
  have h := dF_vertex (show atOne χ x w 0 = 1 from rfl)
  rw [F_chart x χ hχ,vertex_atOne,omega_atOne,grad_v,
    show atOne χ x w 5 = algebraMap ℂ A χ * w from rfl,
    map_neg,neg_mul,θ_comm,smul_smul] at h
  have h₁ : (6 : A) * (algebraMap ℂ A χ * w)^5 * algebraMap ℂ A χ = -(6 * w^5) := by
    rw [show (6 : A) * (algebraMap ℂ A χ * w)^5 * algebraMap ℂ A χ =
      6 * w^5 * (algebraMap ℂ A χ)^6 by ring,← map_pow,hχ,map_neg,map_one]
    ring
  rwa [h₁,neg_smul,neg_inj] at h

end EllipticPoints.Projective.Chart
