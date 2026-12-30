import HodgeComputer.Constructions.EllipticPoints.CohomologicalResidue

/-!
# Restriction to the function field and the first coniveau step

On this integral fourfold any positive-degree algebraic de Rham class
is supported on a divisor precisely when its restriction to the function
field vanishes. In particular a computation on the dense chart determines
the global residue modulo the subspace of classes supported on divisors.
-/

noncomputable section
namespace EllipticPoints.Projective.Coniveau
open HodgeComputer.CechDeRham Forms CyclicCover.Skew EllipticPoints.Affine

variable (χ : ℂ) (hχ : χ^6 = -1)

def onChart (n : ℤ) : Cohomology n →ₗ[ℂ] (deRhamComplex ℂ U).H n :=
  (affineClass ℂ U n).symm.toLinearMap.comp
    (H_dR_pullback (embedding_over χ hχ) (cover U) covered n)

def atGeneric (n : ℤ) : Cohomology n →ₗ[ℂ] (deRhamComplex ℂ Cover).H n :=
  ((deRhamComplexMap toField).mapH n).comp (onChart χ hχ n)

theorem onChart_eq {n : ℤ} (R : Cohomology n) :
    affineClass ℂ U n (onChart χ hχ n R) =
      H_dR_pullback (embedding_over χ hχ) (cover U) covered n R :=
  LinearEquiv.apply_symm_apply _ _

theorem kernel (p : ℕ) (R : Cohomology (↑p+1)) :
    atGeneric χ hχ _ R = 0 ↔ DivisorSupport R := by
  rw [atGeneric,LinearMap.comp_apply,
    support_iff_chart _ (embedding_over χ hχ) R _ (onChart_eq χ hχ R).symm]
  exact generic_class_iff_away (p := p) Cover (onChart χ hχ _ R)

theorem same_generic (R R' : Cohomology 4) :
    atGeneric χ hχ 4 R = atGeneric χ hχ 4 R' ↔ CartierSupport (R-R') := by
  rw [← sub_eq_zero,← map_sub]
  exact (kernel χ hχ 3 _).trans (cartier_iff _)

theorem chart_residue : onChart χ hχ 4 residue = regularClass χ := by
  apply (affineClass ℂ U 4).injective
  rw [onChart_eq,pull_residue]

theorem generic_residue : atGeneric χ hχ 4 residue = Skew.residueClass χ := by
  rw [atGeneric,LinearMap.comp_apply,chart_residue,class_toField]

def N₁ : Submodule ℂ (Cohomology 4) := LinearMap.ker (atGeneric χ hχ 4)

theorem mem_iff (R : Cohomology 4) : R ∈ N₁ χ hχ ↔ CartierSupport R :=
  (kernel χ hχ 3 R).trans (cartier_iff R)

theorem independent (χ' : ℂ) (hχ' : χ'^6 = -1) : N₁ χ hχ = N₁ χ' hχ' := by
  ext R
  rw [mem_iff,mem_iff]

/-- Restriction identifies the quotient with its image in field cohomology. -/
def faithful : (Cohomology 4 ⧸ N₁ χ hχ) ≃ₗ[ℂ] LinearMap.range (atGeneric χ hχ 4) :=
  (atGeneric χ hχ 4).quotKerEquivRange

theorem modulo_support :
    (N₁ χ hχ).mkQ residue = 0 ↔ Solvable := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,mem_iff,cartier_criterion]

end EllipticPoints.Projective.Coniveau
