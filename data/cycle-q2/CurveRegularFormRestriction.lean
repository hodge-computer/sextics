import Proposal.CurveNormalGeometry
import Proposal.GeometricCechRegularOneForms

/-!
# A regular one-form on a proper curve is not exact on any nonempty open

On an integral proper curve over a field of characteristic zero that is smooth of relative
dimension one, a nonzero compatible family of regular one-forms has a nonzero class in the
first de Rham cohomology of every nonempty open subscheme. The class is nonzero on the curve
because a global function on an integral proper scheme has zero differential, and restriction
to a nonempty open is injective in degree one on a normal curve. Both facts are proved in the
two imported modules; this file only composes them, in the shared Čech–de Rham model.

This is the last step of the argument for the remaining statement of the entry point: once
the curve-valued cup trace on the test open is identified with the restriction of such a
family of regular one-forms on the parameter curve, it is nonzero.

Prepared for fqlx with Claude assistance.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2CurveRegularFormRestriction

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {k : Type} [Field k] [CharZero k] {C D : Scheme.{0}} [IsIntegral C]
  [C.IsSeparated] [D.IsSeparated] [Nonempty D]
  (c : C ⟶ Spec (CommRingCat.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : D ⟶ C) [IsOpenImmersion j]

/-- The class of a nonzero compatible closed family of regular one-forms on the curve stays
nonzero after restriction to a nonempty open subscheme. -/
theorem pullback_regularClass_ne_zero
    (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
    (hdim : ∀ U : C.affineOpens, Ring.KrullDimLE 1 Γ(C, U.1))
    (hD : Nonempty (FinAffineCover D)) (hC : Nonempty (FinAffineCover C))
    (U : FinAffineCover C) (ω : cechObj c U.open_ 1 0)
    (hδ : cechDiff c U.open_ 1 0 ω = 0) (hd : cechDeRhamDH c U 1 0 ω = 0) (hω : ω ≠ 0) :
    H_dR_pullback (f := j) (sX := j ≫ c) (sY := c) rfl hD hC 1
      (H_dR_equiv c hC U 1 ((cechDeRhamComplex c U).mkH 1
        (CycleQ2CechRegularOneForms.regularCochain c U ω)
        (CycleQ2CechRegularOneForms.regularCochain_closed c U ω hδ hd))) ≠ 0 := by
  intro h
  refine CycleQ2CechRegularOneForms.regularClass_ne_zero c U hC ω hδ hd hω ?_
  exact CycleQ2CurveNormalGeometry.H_dR_pullback_one_injective c j hstalk hdim hD hC
    (h.trans (map_zero _).symm)

end CycleQ2CurveRegularFormRestriction

end
