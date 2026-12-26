import HodgeComputer.Constructions.EllipticPoints.LocalEquation

/-!
# Effective Cartier divisors on the projective fourfold

A finite affine presentation consists of regular local equations whose
restrictions on each overlap differ by a unit. The complement carries
its induced scheme structure, and has a finite affine cover by principal
opens. We prove that it is nonempty from the regularity of the equations.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham TopologicalSpace
open scoped nonZeroDivisors

structure EffectiveCartier where
  charts : FinAffineCover X
  eqn (i : Fin charts.m) : Sec base (charts.open_ i)
  regular (i) : eqn i ∈ (Sec base (charts.open_ i))⁰
  glue (i j : Fin charts.m) :
    let V := charts.open_ i ⊓ charts.open_ j
    ∃ u : Sec base V, IsUnit u ∧
      secRes base (show V ≤ charts.open_ i from inf_le_left) (eqn i) =
        u * secRes base (show V ≤ charts.open_ j from inf_le_right) (eqn j)

namespace EffectiveCartier

variable (D : EffectiveCartier)

abbrev principal (i : Fin D.charts.m) := X.basicOpen (secToΓ base _ (D.eqn i))

def complement : X.Opens := ⨆ i, D.principal i

theorem affine (i : Fin D.charts.m) : IsAffineOpen (D.principal i) :=
  (D.charts.isAffine i).basicOpen _

theorem covered : Nonempty (FinAffineCover D.complement.toScheme) :=
  ⟨FinAffineCover.ofOpensFamily D.principal (le_iSup _) D.affine rfl⟩

theorem nonempty : D.complement ≠ ⊥ := by
  have ht : generic ∈ ⨆ i, D.charts.open_ i := by rw [D.charts.covers]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ht
  let V := D.charts.open_ i
  have : Nontrivial Γ(X,V) := PrimeSpectrum.nontrivial (V.toSpecΓ ⟨generic,hi⟩)
  have : Nontrivial (Sec base V) :=
    (secToΓ base V).surjective.nontrivial
  intro h
  have h₁ : D.principal i = ⊥ := le_bot_iff.mp ((le_iSup D.principal i).trans_eq h)
  have h₂ := (D.charts.isAffine i).fromSpec_preimage_basicOpen (secToΓ base _ (D.eqn i))
  unfold principal at h₁
  rw [h₁, Scheme.Hom.preimage_bot] at h₂
  obtain ⟨n,hn⟩ := (PrimeSpectrum.basicOpen_eq_bot_iff _).mp h₂.symm
  have he : D.eqn i ^ n = 0 := (secToΓ base V).injective (by rw [map_pow, map_zero]; exact hn)
  exact nonZeroDivisors.ne_zero (pow_mem (D.regular i) n) he

abbrev structureMap := D.complement.ι ≫ base

theorem overBase : D.complement.ι ≫ base = D.structureMap := rfl

/-- Restriction to the complement with its induced open subscheme structure. -/
abbrev restriction (n : ℤ) :=
  H_dR_pullback D.overBase D.covered Projective.covered n

end EffectiveCartier

namespace Section
variable (s : Section)

def divisor : EffectiveCartier where
  charts := standard
  eqn := s.localEqn
  regular := s.localEqn_regular
  glue i j := s.localEqn_glue i j inf_le_left inf_le_right

theorem divisor_complement : s.divisor.complement = s.complement := by
  change (⨆ i : Index, X.basicOpen (secToΓ base _ (s.localEqn i))) = _
  simp_rw [s.localEqn_open]
  rw [← iSup_inf_eq, show (⨆ i : Index, patch (c i)) = ⊤ from standard.covers, top_inf_eq]

end Section

variable {n : ℤ}

/-- It makes no difference whether we use the complement of an arbitrary
effective Cartier divisor or just a single hypersurface section. -/
theorem cartier_iff (r : Cohomology n) :
    DivisorSupport r ↔ ∃ D : EffectiveCartier, D.restriction n r = 0 := by
  change DivisorSupport r ↔ ∃ D : EffectiveCartier, Forms.Vanishes D.overBase D.covered r
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s.divisor,Forms.vanishes_mono s.overBase s.divisor.overBase s.divisor.covered ?_ hs⟩
    rw [Scheme.Opens.opensRange_ι, s.divisor_complement, s.range]
  · rintro ⟨D,hD⟩
    exact support_of_open D.overBase D.covered (by
      rw [Scheme.Opens.opensRange_ι]; exact D.nonempty) hD

end EllipticPoints.Projective
