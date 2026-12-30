import HodgeComputer.Constructions.EllipticPoints.BettiSupport
import HodgeComputer.Constructions.EllipticPoints.CartierCriterion

/-!
# A precise comparison theorem input for the Betti interpretation

This file proves a conditional transfer. No comparison theorem is added
as an axiom. The input asks for naturality and injectivity on affine
opens for the whole degree-four vector spaces. It has no residue or
support condition. The projective comparison need not be injective.
-/

noncomputable section
namespace EllipticPoints.Projective
open CategoryTheory HodgeComputer.CechDeRham Forms

abbrev sectionRes (s : Section) :=
  H_dR_pullback s.overBase (cover (Part s.value)) covered 4

/-- Only the indicated part of a natural de Rham comparison is needed.
The domain on each open is computed directly by regular forms. -/
structure ComparisonOnSections where
  onX : Cohomology 4 →ₗ[ℂ] Betti
  onSection (s : Section) :
    (deRhamComplex ℂ (Part s.value)).H 4 →ₗ[ℂ] Singular.H (complexOpen s.complement) 4
  injective (s : Section) : Function.Injective (onSection s)
  natural (s : Section) (x : Cohomology 4) :
    bettiRes s.complement (onX x) =
      onSection s ((affineClass ℂ (Part s.value) 4).symm (sectionRes s x))

private theorem affine_detects {A E : Type} [CommRing A] [Algebra ℂ A] [AddCommGroup E]
    [Module ℂ E] {i : space A ⟶ X} (hi : i ≫ base = specBase ℂ A)
    {g : (deRhamComplex ℂ A).H 4 →ₗ[ℂ] E} (hg : Function.Injective g)
    (x : Cohomology 4) {y : E}
    (h : y = g ((affineClass ℂ A 4).symm (H_dR_pullback hi (cover A) covered 4 x))) :
    y = 0 ↔ Vanishes hi (cover A) x := by
  rw [h, map_eq_zero_iff _ hg, map_eq_zero_iff _ (affineClass ℂ A 4).symm.injective]
  rfl

namespace ComparisonOnSections
variable (C : ComparisonOnSections)

theorem vanishing (s : Section) (x : Cohomology 4) :
    bettiRes s.complement (C.onX x) = 0 ↔ Vanishes s.overBase (cover (Part s.value)) x :=
  affine_detects s.overBase (C.injective s) x (C.natural s x)

theorem support (x : Cohomology 4) :
    BettiSupport (C.onX x) ↔ DivisorSupport x :=
  (betti_iff_section _).trans (exists_congr fun s => C.vanishing s x)

/-- Under comparison the statement is literal singular cohomology on
the subspace of complex projective five-space. -/
theorem criterion : Solvable ↔ BettiSupport (C.onX residue) :=
  algebraic_criterion.trans (C.support residue).symm

theorem normalized {t : ℂ} (ht : t ≠ 0) :
    Solvable ↔ BettiSupport (t • C.onX residue) :=
  C.criterion.trans (betti_scale _ ht).symm

end ComparisonOnSections
end EllipticPoints.Projective

namespace EllipticPoints.Skew
open Polynomial IntermediateField CyclicCover.Skew Change.Skew Ambient
open Projective (BettiSupport ComparisonOnSections residue)

theorem singular_equation (C : ComparisonOnSections) :
    (∃ u v : Base, 6/5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3) ↔
      BettiSupport (C.onX residue) :=
  C.criterion

theorem singular_moving (C : ComparisonOnSections)
    (h q : Param[X]) (red : Pencil.Reduces P.toPoly h q)
    (r s α : K) (hr : aeval r (Pencil.Q P) = 0)
    (hs : s^2 = aeval r P.toPoly) (hα : α^3 = algebraMap Param K P.a) :
    BettiSupport (C.onX residue) ↔
      OverMarking d (adjoin Param {r,s,α}) (aeval r (Pencil.R h q) / (α*s)) :=
  (singular_equation C).symm.trans (theoremA h q red r s α hr hs hα)

end EllipticPoints.Skew
