import HodgeComputer.Constructions.EllipticPoints.AmbientSquare
import HodgeComputer.Constructions.EllipticPoints.Coniveau

/-!
# The projective pole and its Poincaré residue modulo coniveau one

Start in H⁵ of the genuine complement. Restrict to the ambient open,
take the affine cohomological residue and then pass to the function
field. The global Čech residue has exactly this generic value. Any
global class with this generic value gives the same support test.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace
open Forms HodgeComputer.CechDeRham EllipticPoints.Affine CyclicCover.Skew
open Chart.Ambient (B res residue_of_original)
open Coniveau
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev ComplementH := H_dR (specBase ℂ O) (cover O) 5

variable (χ : ℂ) (hχ : χ^6 = -1)

/-- Restriction to the open of the complement, then residue along J = 0. -/
def residueOnChart : ComplementH →ₗ[ℂ] (deRhamComplex ℂ U).H 4 :=
  res.comp ((affineClass ℂ B 5).symm.toLinearMap.comp
    (H_dR_pullback (specOver (toOpen χ hχ)) (cover B) (cover O) 5))

/-- A cohomological map to the function field, defined for every ambient class. -/
def genericRes : ComplementH →ₗ[ℂ] (deRhamComplex ℂ Cover).H 4 :=
  ((deRhamComplexMap toField).mapH 4).comp (residueOnChart χ hχ)

theorem residue_chart :
    residueOnChart χ hχ complementClass = regularClass χ := by
  rw [residueOnChart,LinearMap.comp_apply,LinearMap.comp_apply,restrict_complement,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,residue_of_original]

theorem residue_compatibility :
    residueOnChart χ hχ complementClass = onChart χ hχ 4 residue :=
  (residue_chart χ hχ).trans (chart_residue χ hχ).symm

theorem generic_compatibility :
    genericRes χ hχ complementClass = atGeneric χ hχ 4 residue :=
  congrArg ((deRhamComplexMap toField).mapH 4) (residue_compatibility χ hχ)

theorem ambient_zero :
    genericRes χ hχ complementClass = 0 ↔ Solvable := by
  rw [generic_compatibility,generic_residue]
  exact (Skew.generic_support χ hχ).symm

/-- The germ of the Poincaré residue determines a unique class modulo
the subspace supported on divisors. -/
theorem extension_iff (R : Cohomology 4) :
    atGeneric χ hχ 4 R = genericRes χ hχ complementClass ↔
      (N₁ χ hχ).mkQ R = (N₁ χ hχ).mkQ residue := by
  rw [generic_compatibility,same_generic,← sub_eq_zero,← map_sub,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,mem_iff]

theorem criterion_of_generic (R : Cohomology 4)
    (h : atGeneric χ hχ 4 R = genericRes χ hχ complementClass) :
    Solvable ↔ CartierSupport R := by
  refine (ambient_zero χ hχ).symm.trans ?_
  rw [← h]
  exact (kernel χ hχ 3 R).trans (cartier_iff R)

theorem criterion : Solvable ↔ CartierSupport residue := by
  obtain ⟨ξ,hξ⟩ := root_exists
  exact criterion_of_generic ξ hξ residue (generic_compatibility ξ hξ).symm

end EllipticPoints.Projective.AmbientSpace
