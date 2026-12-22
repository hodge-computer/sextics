import Proposal.Radial
import Proposal.Section

/-! Remaining regularity criterion on the physical cone. -/
noncomputable section
namespace SymmetricSexticResidual.Slope
open MvPolynomial SymmetricPiola K5Field

/-- WP times the lifted field is polynomial on the sextic and has
vanishing radial minors along W=0. No chosen Euler coefficient is needed. -/
def Regular (w : Fin 4 → K5) : Prop :=
  ∃ (d : Poly5) (n : Fin 4 → Poly5) (L : Fin 6 → Poly6),
    toK5 d ≠ 0 ∧ (∀ i, toK5 (n i) = toK5 d * w i) ∧
    (∀ i, (L i).IsHomogeneous 345) ∧
    (∀ i, ∃ h : IsLegal (piolaFraction d n i),
      residueMap (L i) = residueMap (QY*P) * specX ⟨piolaFraction d n i,h⟩) ∧
    ∀ i, Radial.vanishes sextic (X 0 * L i - X i * L 0)

/-- Conditional on regularity, the certificate has exactly P as denominator. -/
theorem verify342 (w : Fin 4 → K5) (heq : srcX + resDivW w = 0)
    (hr : Regular w) :
    ∃ M R, HodgeComputer.Verify (n := 5) sextic source 6 1 P M R := by
  obtain ⟨d,n,L,hd,hn,hl,hv,hr⟩ := hr
  obtain ⟨B,M,hb,hm,he⟩ := Radial.homogeneous_lift L hl hr
  have hQ := residueMap_QY_ne
  have hP := section_legal
  have hC : residueMap (QY*P) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hP
  refine ⟨M, verify_of_fraction w heq d hd n hn P M hP section_hom hm B (QY*P)
    hb (QY_isHomogeneous.mul section_hom) hC ?_⟩
  intro i
  obtain ⟨hi,hi'⟩ := hv i
  refine ⟨hi,?_⟩
  specialize he i
  rw [map_sub,map_mul,hi',map_mul,map_mul] at he
  rw [map_mul]
  field_simp
  linear_combination -he

end SymmetricSexticResidual.Slope
