import Proposal.CertificateClearing
import HodgeComputer.Constructions.EllipticCompanions.ProductSplitting

/-!
Target-specific product and weighted descent for `split-ternary-q2`, conditional
on two supplied companion scalar primitives. The splitting field, product
contraction, and weighted normalized-trace descent are imported from
`EllipticCompanions.ProductSplitting` (adapted from `1337isnot1337`'s accepted
crossed-ternary construction). Prepared with OpenAI Codex assistance for
contributor `fqlx`. No primitive existence is asserted by this conditional assembly.
-/

noncomputable section
namespace SplitTernaryProduct

open Polynomial ResidueCalculus CrossedElliptic
open EllipticCompanions.ProductSplitting
open SplitTernaryPhysical (firstPolynomial secondPolynomial
  firstPolynomial_ne_zero secondPolynomial_ne_zero)
open scoped BigOperators

abbrev Base := EllipticCompanions.ProductSplitting.Base
abbrev F := EllipticCompanions.ProductSplitting.F
abbrev P2 := EllipticCompanions.ProductSplitting.P2
abbrev firstIndex := EllipticCompanions.ProductSplitting.firstIndex
abbrev secondIndex := EllipticCompanions.ProductSplitting.secondIndex
abbrev baseD := EllipticCompanions.ProductSplitting.baseD

abbrev p := SplitTernaryPhysical.p
abbrev q := SplitTernaryPhysical.q
abbrev source := SplitTernaryPhysical.source

abbrev K := EllipticCompanions.ProductSplitting.K firstPolynomial secondPolynomial
abbrev inclusion := EllipticCompanions.ProductSplitting.inclusion firstPolynomial secondPolynomial
abbrev coordinates := EllipticCompanions.ProductSplitting.coordinates firstPolynomial secondPolynomial
abbrev phi := EllipticCompanions.ProductSplitting.phi firstPolynomial secondPolynomial
abbrev psi := EllipticCompanions.ProductSplitting.psi firstPolynomial secondPolynomial
abbrev D := EllipticCompanions.ProductSplitting.D firstPolynomial secondPolynomial
abbrev DX := EllipticCompanions.ProductSplitting.DX firstPolynomial secondPolynomial
abbrev DY := EllipticCompanions.ProductSplitting.DY firstPolynomial secondPolynomial
abbrev u := EllipticCompanions.ProductSplitting.u firstPolynomial secondPolynomial
abbrev v := EllipticCompanions.ProductSplitting.v firstPolynomial secondPolynomial

local instance : Algebra ℤ F := Ring.toIntAlgebra _
local instance : Algebra ℤ K := Ring.toIntAlgebra _

abbrev phi_injective := EllipticCompanions.ProductSplitting.phi_injective firstPolynomial secondPolynomial
abbrev psi_injective := EllipticCompanions.ProductSplitting.psi_injective firstPolynomial secondPolynomial
abbrev phi_X := EllipticCompanions.ProductSplitting.phi_X firstPolynomial secondPolynomial
abbrev psi_X := EllipticCompanions.ProductSplitting.psi_X firstPolynomial secondPolynomial
abbrev DX_phi_C := EllipticCompanions.ProductSplitting.DX_phi_C firstPolynomial secondPolynomial
abbrev DY_psi_C := EllipticCompanions.ProductSplitting.DY_psi_C firstPolynomial secondPolynomial
abbrev DX_phi_X := EllipticCompanions.ProductSplitting.DX_phi_X firstPolynomial secondPolynomial
abbrev DY_psi_X := EllipticCompanions.ProductSplitting.DY_psi_X firstPolynomial secondPolynomial
abbrev u_cube := EllipticCompanions.ProductSplitting.u_cube_inclusion firstPolynomial secondPolynomial
abbrev v_cube := EllipticCompanions.ProductSplitting.v_cube_inclusion firstPolynomial secondPolynomial

lemma u_ne_zero : u ≠ 0 :=
  EllipticCompanions.ProductSplitting.u_ne_zero firstPolynomial secondPolynomial firstPolynomial_ne_zero

lemma v_ne_zero : v ≠ 0 :=
  EllipticCompanions.ProductSplitting.v_ne_zero firstPolynomial secondPolynomial secondPolynomial_ne_zero

lemma phi_p : phi firstPolynomial = inclusion p := rfl
lemma psi_q : psi secondPolynomial = inclusion q := rfl

def alpha : K := coordinates 0 ^ 4 * coordinates 1 ^ 3 / u ^ 5
def beta : K := coordinates 2 ^ 3 * coordinates 3 ^ 2 / v ^ 4

lemma DY_alpha (i : Fin 2) : DY i alpha = 0 := by
  have hx : DY i (coordinates 0) = 0 := by
    fin_cases i <;>
      simp [EllipticCompanions.ProductSplitting.DY, EllipticCompanions.ProductSplitting.D_coordinate]
  have ha : DY i (coordinates 1) = 0 := by
    fin_cases i <;>
      simp [EllipticCompanions.ProductSplitting.DY, EllipticCompanions.ProductSplitting.D_coordinate]
  have hu : DY i u = 0 :=
    EllipticCompanions.ProductSplitting.DY_u firstPolynomial secondPolynomial firstPolynomial_ne_zero i
  simp [alpha, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, hx, ha, hu]

/-- The ordinary primitive supplied by the second companion. Its preservation
clause is stated for arbitrary derivations killing that block and its root. -/
def OrdinaryPrimitive : Prop :=
  ∃ bf cr cz : E K,
    (delta bf + coefficient (DY 0) cr + coefficient (DY 1) cz = algebraMap K (E K) beta) ∧
    ∀ Z : Derivation ℤ K K, (∀ P : P2, Z (psi P) = 0) → Z v = 0 →
      coefficient Z bf = 0 ∧ coefficient Z cr = 0 ∧ coefficient Z cz = 0

/-- The theta primitive supplied by the first, higher-pole companion. -/
def ThetaPrimitive : Prop :=
  ∃ bg cx ca : E K,
    (delta bg + coefficient (DX 0) cx + coefficient (DX 1) ca = algebraMap K (E K) alpha * thetaRatio) ∧
    ∀ Z : Derivation ℤ K K, (∀ P : P2, Z (phi P) = 0) → Z u = 0 →
      coefficient Z bg = 0 ∧ coefficient Z cx = 0 ∧ coefficient Z ca = 0

theorem ordinary_product_divergence (hOrdinary : OrdinaryPrimitive) (hTheta : ThetaPrimitive) :
    ∃ U : Fin 4 → K, (∑ i, D i (U i)) = alpha * beta :=
  ordinary_product_divergence_right firstPolynomial secondPolynomial
    firstPolynomial_ne_zero secondPolynomial_ne_zero alpha beta hOrdinary hTheta DY_alpha

abbrev weight : K := EllipticCompanions.ProductSplitting.weight firstPolynomial secondPolynomial 5 4

abbrev connection (i : Fin 4) : F :=
  EllipticCompanions.ProductSplitting.connection firstPolynomial secondPolynomial 5 4 i

lemma weighted_source : weight * (alpha * beta) = inclusion source := by
  simp only [EllipticCompanions.ProductSplitting.weight, alpha, beta,
    SplitTernaryPhysical.source, SplitTernaryPhysical.sourcePolynomial,
    map_mul, map_pow, EllipticCompanions.ProductSplitting.coordinates]
  field_simp [u_ne_zero, v_ne_zero]

theorem weighted_divergence_with_connection (hOrdinary : OrdinaryPrimitive) (hTheta : ThetaPrimitive) :
    ∃ W : Fin 4 → F, (∑ i, (baseD i (W i) + W i * connection i)) = source :=
  weighted_divergence_of_ordinary firstPolynomial secondPolynomial
    firstPolynomial_ne_zero secondPolynomial_ne_zero 5 4 source (alpha * beta)
    (ordinary_product_divergence hOrdinary hTheta) weighted_source

/-- The precise weighted identity consumed by physical transport and clearing. -/
theorem weighted_divergence (hOrdinary : OrdinaryPrimitive) (hTheta : ThetaPrimitive) :
    ∃ W : Fin 4 → F,
      (∑ i, baseD i (W i)) - 5 * SplitTernaryPhysical.directionalP W / (3 * p) -
        4 * SplitTernaryPhysical.directionalQ W / (3 * q) = source := by
  obtain ⟨W, hW⟩ := weighted_divergence_with_connection hOrdinary hTheta
  refine ⟨W, ?_⟩
  have hsum : (∑ i, W i * connection i) =
      -5 * SplitTernaryPhysical.directionalP W / (3 * p) -
        4 * SplitTernaryPhysical.directionalQ W / (3 * q) := by
    calc
      _ = (∑ i, ((-(5 / (3 * p))) * (W i * baseD i p) + (-(4 / (3 * q))) * (W i * baseD i q))) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold connection EllipticCompanions.ProductSplitting.connection
        norm_num
        ring
      _ = (-(5 / (3 * p))) * (∑ i, W i * baseD i p) + (-(4 / (3 * q))) * (∑ i, W i * baseD i q) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by unfold SplitTernaryPhysical.directionalP SplitTernaryPhysical.directionalQ; ring
  rw [Finset.sum_add_distrib, hsum] at hW
  linear_combination hW

/-- Conditional assembly: the two actual companion primitives are the only
remaining existence inputs; no such primitives are asserted here. -/
theorem certificate_of_companion_primitives (hOrdinary : OrdinaryPrimitive) (hTheta : ThetaPrimitive) :
    HodgeComputer.HasCertificate SplitTernaryPhysical.physicalF 2 SplitTernaryPhysical.physicalA := by
  obtain ⟨W, hW⟩ := weighted_divergence hOrdinary hTheta
  exact SplitTernaryPhysical.physical_certificate_of_weighted_divergence W hW

end SplitTernaryProduct
end
