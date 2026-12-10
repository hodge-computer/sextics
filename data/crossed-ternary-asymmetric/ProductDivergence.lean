import Proposal.EllipticKernels
import HodgeComputer.Constructions.EllipticCompanions.ProductSplitting

/- Prepared with OpenAI Codex assistance for contributor 1337isnot1337.
See solution.md for the construction, provenance, and prior-work credit. -/

noncomputable section
namespace CrossedProductField

open Polynomial ResidueCalculus CrossedFanoElliptic CrossedElliptic
open EllipticCompanions.ProductSplitting
open scoped BigOperators

abbrev Base := EllipticCompanions.ProductSplitting.Base
abbrev F := EllipticCompanions.ProductSplitting.F
abbrev firstIndex := EllipticCompanions.ProductSplitting.firstIndex
abbrev secondIndex := EllipticCompanions.ProductSplitting.secondIndex
abbrev firstMap := EllipticCompanions.ProductSplitting.firstMap
abbrev secondMap := EllipticCompanions.ProductSplitting.secondMap
abbrev baseD := EllipticCompanions.ProductSplitting.baseD
abbrev baseD_polynomial := EllipticCompanions.ProductSplitting.baseD_polynomial

abbrev p : F := EllipticCompanions.ProductSplitting.p basePolynomial
abbrev q : F := EllipticCompanions.ProductSplitting.q basePolynomial
abbrev K := EllipticCompanions.ProductSplitting.K basePolynomial basePolynomial
abbrev inclusion := EllipticCompanions.ProductSplitting.inclusion basePolynomial basePolynomial
abbrev coordinates := EllipticCompanions.ProductSplitting.coordinates basePolynomial basePolynomial
abbrev phi := EllipticCompanions.ProductSplitting.phi basePolynomial basePolynomial
abbrev psi := EllipticCompanions.ProductSplitting.psi basePolynomial basePolynomial
abbrev D := EllipticCompanions.ProductSplitting.D basePolynomial basePolynomial
abbrev DX := EllipticCompanions.ProductSplitting.DX basePolynomial basePolynomial
abbrev DY := EllipticCompanions.ProductSplitting.DY basePolynomial basePolynomial
abbrev u := EllipticCompanions.ProductSplitting.u basePolynomial basePolynomial
abbrev v := EllipticCompanions.ProductSplitting.v basePolynomial basePolynomial

local instance : Algebra ℤ F := Ring.toIntAlgebra _
local instance : Algebra ℤ K := Ring.toIntAlgebra _

lemma basePolynomial_ne_zero : (basePolynomial : EllipticCompanions.ProductSplitting.P2) ≠ 0 := by
  intro h
  have hh := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ))) h
  norm_num [basePolynomial] at hh

lemma p_ne_zero : p ≠ 0 :=
  EllipticCompanions.ProductSplitting.p_ne_zero basePolynomial basePolynomial_ne_zero

lemma q_ne_zero : q ≠ 0 :=
  EllipticCompanions.ProductSplitting.q_ne_zero basePolynomial basePolynomial_ne_zero

lemma u_ne_zero : u ≠ 0 :=
  EllipticCompanions.ProductSplitting.u_ne_zero basePolynomial basePolynomial basePolynomial_ne_zero

lemma v_ne_zero : v ≠ 0 :=
  EllipticCompanions.ProductSplitting.v_ne_zero basePolynomial basePolynomial basePolynomial_ne_zero

def alpha : K := coordinates 0 ^ 4 * coordinates 1 / u ^ 4
def beta : K := coordinates 2 / v ^ 2

lemma DX_beta (i : Fin 2) : DX i beta = 0 := by
  have hr : DX i (coordinates 2) = 0 := by
    fin_cases i <;>
      simp [EllipticCompanions.ProductSplitting.DX,
        EllipticCompanions.ProductSplitting.D_coordinate]
  have hv : DX i v = 0 :=
    EllipticCompanions.ProductSplitting.DX_v basePolynomial basePolynomial basePolynomial_ne_zero i
  simp only [beta, Derivation.leibniz_div, Derivation.leibniz_pow, hr, hv,
    smul_eq_mul, smul_zero, mul_zero, sub_self]

theorem ordinary_product_divergence : ∃ U : Fin 4 → K, (∑ i, D i (U i)) = alpha * beta := by
  apply ordinary_product_divergence_left basePolynomial basePolynomial
    basePolynomial_ne_zero basePolynomial_ne_zero alpha beta
  · have hφsrc : (phi (MvPolynomial.X 0)) ^ 4 * phi (MvPolynomial.X 1) / u ^ 4 = alpha := by
      rw [phi_X, phi_X]; rfl
    rw [← hφsrc]
    exact first_scalar_primitive phi (phi_injective _ _) u u_ne_zero (u_cube _ _)
      (DX 0) (DX 1) (DX_phi_C _ _ 0) (DX_phi_C _ _ 1) (DX_phi_X _ _ 0) (DX_phi_X _ _ 1)
  · have hψsrc : psi (MvPolynomial.X 0) / v ^ 2 = beta := by rw [psi_X]; rfl
    rw [← hψsrc]
    exact second_scalar_primitive psi (psi_injective _ _) v v_ne_zero (v_cube _ _)
      (DY 0) (DY 1) (DY_psi_C _ _ 0) (DY_psi_C _ _ 1) (DY_psi_X _ _ 0) (DY_psi_X _ _ 1)
  · exact DX_beta

abbrev weight : K := EllipticCompanions.ProductSplitting.weight basePolynomial basePolynomial 4 2

abbrev connection (i : Fin 4) : F :=
  EllipticCompanions.ProductSplitting.connection basePolynomial basePolynomial 4 2 i

def source : F := algebraMap Base F (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 * MvPolynomial.X 2)

lemma weighted_source : weight * (alpha * beta) = inclusion source := by
  simp only [EllipticCompanions.ProductSplitting.weight, alpha, beta, source, map_mul, map_pow,
    EllipticCompanions.ProductSplitting.coordinates]
  field_simp [u_ne_zero, v_ne_zero]

theorem weighted_divergence :
    ∃ W : Fin 4 → F, (∑ i, (baseD i (W i) + W i * connection i)) = source :=
  weighted_divergence_of_ordinary basePolynomial basePolynomial
    basePolynomial_ne_zero basePolynomial_ne_zero 4 2 source (alpha * beta)
    ordinary_product_divergence weighted_source

end CrossedProductField
end
