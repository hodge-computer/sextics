import HodgeComputer.Constructions.EllipticPoints.PoleRestriction
import HodgeComputer.Constructions.EllipticPoints.CechAugment

/-!
# Pulling regular forms on D₊(F) into the gradient charts

The ring map for any tuple evaluates p/Fⁿ, for p homogeneous of degree
6n. Because the ratios have weight zero these maps agree under every
restriction. They give a chain map into the ambient total complex.
-/

noncomputable section
namespace EllipticPoints.Projective.Pole
open HodgeComputer.CechDeRham Poincare MvPolynomial
open AmbientSpace (O pull pull_part exists_part)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {q k : ℕ} (α : Tuple Slot q)

def fromO : O →ₐ[ℂ] B α := pull _ _ (value_invF α)

variable {α} {β : Tuple Slot k}

theorem scale_invF (h : Subtuple α β) :
    j β (scale h)^6 * resB h (invF α) = invF β := by
  have he := congrArg (resB h) (value_invF α)
  rw [map_mul,eval_map,resB_x,map_one] at he
  exact invF_scale (value_invF β) he

theorem resB_fromO (h : Subtuple α β) :
    (resB h).comp (fromO α) = fromO β := by
  apply AlgHom.ext
  intro a
  obtain ⟨n,p,hp,rfl⟩ := exists_part a
  rw [AlgHom.comp_apply,fromO,fromO,pull_part,pull_part,map_mul,map_pow,eval_map,
    resB_x,eval_scale hp,Nat.mul_comm n 6,pow_mul,mul_comm _ (aeval _ _),
    mul_assoc,← mul_pow,scale_invF]

def augment : KChainMap (deRhamComplex ℂ O) punctured.bicomp.tot :=
  punctured.augment fromO resB_fromO

theorem vertex_global (α : Tuple Slot 0) :
    augment.f 5 AmbientSpace.globalForm 5 0 ⟨rfl⟩ α = doublePole (xb α) (invF α) :=
  AmbientSpace.global_pull _ _ (value_invF α)

end EllipticPoints.Projective.Pole
