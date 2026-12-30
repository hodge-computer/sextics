import HodgeComputer.Constructions.EllipticPoints.SingularSupport
import HodgeComputer.Constructions.EllipticPoints.NormSupport
import HodgeComputer.Constructions.EllipticPoints.CohomologicalResidue

/-!
# A singular cocycle with support on an explicit polynomial divisor

A relative cocycle is a function on actual continuous four-simplices.
Its value is zero whenever the image avoids the prescribed hypersurface.
The criterion for any Betti class is unconditional. Identifying the
singular image of the algebraic residue uses the comparison map.
-/

noncomputable section
namespace EllipticPoints.Explicit
open CyclicCover.Skew Projective Singular Analytic

def off (S : Poly) := {z : Points | MvPolynomial.aeval z.val.rep (polynomial S) ≠ 0}

/-- The vanishing condition expressed without a restriction morphism. -/
def cocycleOn (r : Betti) (S : Poly) : Prop :=
  ∃ c : C(simplex 4,Points) → ℂ, representative r c ∧
    ∀ σ : C(simplex 4,Points), (∀ x, MvPolynomial.aeval (σ x).val.rep (polynomial S) ≠ 0) →
      c σ = 0

theorem cocycle_iff (r : Betti) (S : Poly) :
    cocycleOn r S ↔ pull (inc (off S)) 4 r = 0 := by
  rw [← support_iff]
  refine exists_congr fun c => and_congr_right fun _ => forall_congr' fun σ => ?_
  have he : Set.range σ ⊆ off S ↔
      ∀ x, MvPolynomial.aeval (σ x).val.rep (polynomial S) ≠ 0 :=
    ⟨fun h x => h ⟨x,rfl⟩, fun h _ ⟨x,hx⟩ => hx ▸ h x⟩
  rw [he]

theorem cochain_res (r : Betti) {S : Poly} (hs : S ≠ 0) :
    cocycleOn r S ↔ bettiRes (divisor hs).complement r = 0 := by
  have he : complexOpen (divisor hs).complement = off S := by
    rw [complement]
    exact Set.ext fun z => complex_patch z (homogeneous S)
  rw [cocycle_iff,bettiRes,he]

theorem cocycle_support (r : Betti) :
    BettiSupport r ↔ ∃ S : Poly, S ≠ 0 ∧ cocycleOn r S := by
  rw [Cyclic.cofinal_singular]
  exact exists_congr fun _ => Iff.intro
    (fun ⟨hs,h⟩ => ⟨hs,(cochain_res r hs).mpr h⟩)
    (fun ⟨hs,h⟩ => ⟨hs,(cochain_res r hs).mp h⟩)

theorem fixed_cocycle (C : DeRhamComparison) {S : Poly} (hs : S ≠ 0) :
    cocycleOn (bettiResidue C) S ↔ RestrictedPair S :=
  (cochain_res _ hs).trans (fixed_betti_criterion hs C)

theorem cocycle_criterion (C : DeRhamComparison) :
    Solvable ↔ ∃ S : Poly, S ≠ 0 ∧ cocycleOn (bettiResidue C) S :=
  (singular_via_residue C).trans (cocycle_support _)

end EllipticPoints.Explicit
