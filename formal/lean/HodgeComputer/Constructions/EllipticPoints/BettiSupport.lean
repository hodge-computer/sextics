import HodgeComputer.Constructions.EllipticPoints.Singular
import HodgeComputer.Constructions.EllipticPoints.ComplexOpens
import HodgeComputer.Constructions.EllipticPoints.Cartier

/-!
# Topological divisor support on the complex fourfold

All restrictions here are pullbacks on singular cohomology, defined with
the ordinary complex topology. Only the choice of the open uses Proj.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry Singular

abbrev Betti := Singular.H Points 4

def bettiRes (U : X.Opens) : Betti →ₗ[ℂ] Singular.H (complexOpen U) 4 :=
  pull (inc (complexOpen U)) 4

def BettiSupport (r : Betti) : Prop :=
  ∃ D : EffectiveCartier, bettiRes D.complement r = 0

theorem betti_shrink {U V : X.Opens} (h : U ≤ V) {r : Betti} (hv : bettiRes V r = 0) :
    bettiRes U r = 0 :=
  zero_of_subset (complexOpen_mono h) hv

theorem betti_of_open {V : X.Opens} (hne : V ≠ ⊥) {r : Betti} (h : bettiRes V r = 0) :
    BettiSupport r := by
  obtain ⟨s,hs⟩ := refine_open hne
  refine ⟨s.divisor,?_⟩
  rw [s.divisor_complement]
  exact betti_shrink (hs.trans (inf_le_left.trans inf_le_left)) h

theorem betti_iff_open (r : Betti) :
    BettiSupport r ↔ ∃ V : X.Opens, V ≠ ⊥ ∧ bettiRes V r = 0 := by
  constructor
  · rintro ⟨D,h⟩
    exact ⟨_,D.nonempty,h⟩
  · rintro ⟨V,hne,h⟩
    exact betti_of_open hne h

theorem betti_iff_section (r : Betti) :
    BettiSupport r ↔ ∃ s : Section, bettiRes s.complement r = 0 := by
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨s,hs⟩ := refine_open D.nonempty
    exact ⟨s,betti_shrink (hs.trans (inf_le_left.trans inf_le_left)) h⟩
  · rintro ⟨s,h⟩
    exact betti_of_open s.nonempty h

theorem betti_iff_polynomial (r : Betti) :
    BettiSupport r ↔ ∃ s : Section,
      pull (inc {z : Points | MvPolynomial.aeval z.val.rep s.poly ≠ 0}) 4 r = 0 := by
  refine (betti_iff_section r).trans (exists_congr fun s => ?_)
  have he : complexOpen s.complement = {z : Points | MvPolynomial.aeval z.val.rep s.poly ≠ 0} :=
    Set.ext fun z => complex_section z s
  unfold bettiRes
  rw [he]

theorem betti_scale (r : Betti) {t : ℂ} (ht : t ≠ 0) :
    BettiSupport (t • r) ↔ BettiSupport r := by
  unfold BettiSupport
  exact exists_congr fun D => by rw [map_smul, smul_eq_zero, or_iff_right ht]

end EllipticPoints.Projective
