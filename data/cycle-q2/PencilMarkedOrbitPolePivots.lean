import Proposal.PencilMarkedOrbitPoleQuotient
import Proposal.SegreLocalSections

/-! The original matrix-entry basic opens furnish Cartier charts for the
three-component pole quotient on each affine projective chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CycleQ2PencilMarkedOrbitPolePivots
open CycleQ2SeedProjectiveImageChart CycleQ2PencilMarkedOrbitChartQuotient
  CycleQ2PencilMarkedOrbitPoleQuotient CycleQ2LinkageIdealPrincipal

variable (i a b : Fin 3)
abbrev entry := (chartFactorData i).matrix a b
abbrev A := Localization.Away (entry i a b)
abbrev mapTo := algebraMap (AffineRing i) (A i a b)
abbrev equation := mapTo i a b ((chartFactorData i).left a)

theorem cover : (⨆ p : Fin 3 × Fin 3, PrimeSpectrum.basicOpen (entry i p.1 p.2)) = ⊤ :=
  PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (chartFactorData i).entries_generate

private theorem linkage_regular : Function.Injective (fun z : A i a b =>
    (mapTo i a b) (chartFactorData i).linkage * z) :=
  localization_mul_injective (Submonoid.powers (entry i a b)) (A i a b) _ (chartFactorData i).regular

private abbrev factor := mapFactorData (chartFactorData i) (mapTo i a b) (linkage_regular i a b)
private theorem entry_unit : IsUnit ((factor i a b).matrix a b) :=
  IsLocalization.Away.algebraMap_isUnit (entry i a b)

theorem regular_equation : IsSMulRegular (A i a b) (equation i a b) :=
  (factors_regular _ _ _ _ (factor i a b).regular (entry_unit i a b) ((factor i a b).product a b)).1

theorem equation_span : J i (mapTo i a b) = Ideal.span {equation i a b} := by
  let F := factor i a b
  apply ideal_eq_selected F.leftIdeal F.rightIdeal F.linkage (F.left a) (F.right b) (F.matrix a b)
    F.regular (entry_unit i a b) (F.left_mem a) (F.right_mem b) (F.product a b)
  intro x hx y hy
  exact Ideal.mem_span_singleton.mp (F.ideals_product (Ideal.mul_mem_mul hx hy))

/-- The residue decomposition has no principality or regularity hypotheses
on the actual localized matrix charts. -/
def poleQuotient :
    (dual i (mapTo i a b) ⧸ LinearMap.range (regular i (mapTo i a b))) ≃ₗ[A i a b]
      (∀ j, A i a b ⧸ piece i (mapTo i a b) j) :=
  quotient i (mapTo i a b) _ (equation_span i a b) (regular_equation i a b)

end CycleQ2PencilMarkedOrbitPolePivots
#print axioms CycleQ2PencilMarkedOrbitPolePivots.cover
#print axioms CycleQ2PencilMarkedOrbitPolePivots.poleQuotient
