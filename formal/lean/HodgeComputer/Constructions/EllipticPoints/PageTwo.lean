import HodgeComputer.Constructions.EllipticPoints.ResidueSquare
import HodgeComputer.Constructions.EllipticPoints.CocycleCriterion
import HodgeComputer.Constructions.EllipticPoints.ReflectionBetti

/-!
# The divisor-support argument on page 2

The polynomial F uses the unique homogenization in a of the G on page 1,
as specified in Projective.equation. Both cohomology theories use the
same global residue. Only the singular statement requires comparison.
-/

noncomputable section
namespace EllipticPoints.PageTwo
open CyclicCover.Skew Change.Skew Ambient Polynomial IntermediateField Analytic

/-- Equation (1) in the rational function field in b,c,d,e. -/
def equationOne : Prop :=
  ∃ u v : Base, 6 / 5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3

/-- Equation (2) over a finite extension of a valid marking field.
The degree of the marking field and the nonzero coefficient are included. -/
def equationTwo : Prop :=
  ∃ (h q : Param[X]) (r s α : Skew.K),
    Pencil.Reduces Skew.P.toPoly h q ∧ aeval r (Pencil.Q Skew.P) = 0 ∧
    s^2 = aeval r Skew.P.toPoly ∧ α^3 = algebraMap Param Skew.K Skew.P.a ∧
    MarkingDegree.adjoinDegree Param {r,s,α} = 24 ∧
    aeval r (Pencil.R h q) / (α*s) ≠ 0 ∧
    OverMarking d (adjoin Param {r,s,α}) (aeval r (Pencil.R h q) / (α*s))

theorem moving : equationOne ↔ equationTwo := by
  constructor
  · intro h₁
    obtain ⟨h,q,r,s,α,red,hr,hs,hα,hd,hf,hm⟩ := Skew.skew_criterion
    exact ⟨h,q,r,s,α,red,hr,hs,hα,hd,hf,hm.mp h₁⟩
  · rintro ⟨h,q,r,s,α,red,hr,hs,hα,_,_,hm⟩
    exact (Skew.theoremA h q red r s α hr hs hα).mpr hm

open Projective

/-- The cohomological Poincaré residue of a³d³ Ω/F² on projective space. -/
def R : Cohomology 4 := AmbientSpace.resX AmbientSpace.complementClass

/-- The global map sends the ambient class to the explicit residue cocycle. -/
theorem computed : R = residue := AmbientSpace.pole_image

/-- The support test comes from the same restriction square for every input. -/
theorem criterion : equationOne ↔ CartierSupport R := by
  obtain ⟨χ,hχ⟩ := root_exists
  exact (AmbientSpace.ambient_zero χ hχ).symm.trans
    (AmbientSpace.support_iff_generic χ hχ _).symm

/-- The full assertion in algebraic de Rham cohomology.
The class and the cohomology groups are constructed in this development. -/
theorem algebraic :
    (equationOne ↔ ∃ D : EffectiveCartier, D.restriction 4 R = 0) ∧
    ((∃ D : EffectiveCartier, D.restriction 4 R = 0) ↔ equationTwo) :=
  ⟨criterion,criterion.symm.trans moving⟩

/-- The assertion for singular cohomology of the complex points, with
Grothendieck's general comparison theorem as an explicit parameter. -/
theorem singular (C : DeRhamComparison) :
    (equationOne ↔ ∃ D : EffectiveCartier, bettiRes D.complement (toBetti C R) = 0) ∧
    ((∃ D : EffectiveCartier, bettiRes D.complement (toBetti C R) = 0) ↔ equationTwo) :=
  let e := criterion.trans (compare_support C R).symm
  ⟨e,e.symm.trans moving⟩

/-- The restriction test for any fixed divisor is independent of the
choice of natural comparison isomorphism. -/
theorem comparison_independent (C C' : DeRhamComparison) (D : EffectiveCartier) :
    bettiRes D.complement (toBetti C R) = 0 ↔ bettiRes D.complement (toBetti C' R) = 0 :=
  (compare_cartier C D R).trans (compare_cartier C' D R).symm

/-- A more precise form of the algebraic criterion. The divisor is fixed
in advance, and the allowed denominators are visible in the conclusion. -/
theorem fixed (S : Poly) (hs : S ≠ 0) :
    (Explicit.divisor hs).restriction 4 R = 0 ↔
      ∃ (m : ℕ) (a b : Poly),
        let u := algebraMap Poly Base a / (G * algebraMap Poly Base S)^m
        let v := algebraMap Poly Base b / (G * algebraMap Poly Base S)^m
        6/5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3 := by
  rw [computed,Explicit.fixed_divisor_criterion]
  simp only [Explicit.RestrictedPair,Explicit.frac,Explicit.Solves,map_mul,Affine.g_eq]

/-- At the level of cochains, the representative can be chosen to vanish
on every continuous four-simplex which avoids the same polynomial divisor. -/
theorem simplices (C : DeRhamComparison) :
    equationOne ↔ ∃ S : Poly, S ≠ 0 ∧ Explicit.cocycleOn (toBetti C R) S := by
  rw [computed]
  exact Explicit.cocycle_criterion C

/-- For a degree-d supporting hypersurface the cyclic norm gives an
explicit base polynomial of degree at most 6d. -/
theorem degree (s : Section) (h : s.divisor.restriction 4 R = 0) :
    let N := Explicit.Cyclic.normPoly s
    N ≠ 0 ∧ N.totalDegree ≤ 6 * s.degree ∧ Explicit.RestrictedPair N :=
  Explicit.Cyclic.recover_section s (by rwa [← computed])

/-- Any global extension of the residue computed on the dense open gives
the same criterion. This statement only requires agreement at the generic
point with the cohomological residue of the class on ℙ⁵ ∖ X. -/
theorem extension (χ : ℂ) (hχ : χ^6 = -1) (R : Cohomology 4)
    (h : Coniveau.atGeneric χ hχ 4 R =
      AmbientSpace.genericRes χ hχ AmbientSpace.complementClass) :
    (equationOne ↔ ∃ D : EffectiveCartier, D.restriction 4 R = 0) ∧
    ((∃ D : EffectiveCartier, D.restriction 4 R = 0) ↔ equationTwo) :=
  let e := AmbientSpace.criterion_of_generic χ hχ R h
  ⟨e,e.symm.trans moving⟩

end EllipticPoints.PageTwo
