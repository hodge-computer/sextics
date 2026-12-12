import Proposal.CurveDeRhamOpenInjection

/-!
# Algebraic chart hypotheses for the actual curve restriction map

A finite-type affine chart with a rank-one generic cotangent space cannot
be a field. The generic rank itself follows from one ordinary affine
cotangent frame, using the original localization map.

Prepared with OpenAI ChatGPT assistance. Development elaboration and
independent kernel replay are recorded separately from full verification.
-/

set_option autoImplicit false

noncomputable section
open Module
open scoped KaehlerDifferential

namespace CycleQ2CurveChartAlgebra

variable {k A F : Type} [Field k] [CharZero k] [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.FiniteType k A] [Field F] [Algebra k F]
  [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]

theorem not_isField_of_generic_rank_one
    (hrank : Module.finrank F Ω[F⁄k] = 1) : ¬ IsField A := by
  intro hA
  have hsur : Function.Surjective (IsScalarTower.toAlgHom k A F) :=
    (IsFractionRing.surjective_iff_isField (R := A) (K := F)).mpr hA
  let : Algebra.FiniteType k F := Algebra.FiniteType.of_surjective
    (IsScalarTower.toAlgHom k A F) hsur
  let : Module.Finite k F := finite_of_finite_type_of_isJacobsonRing k F
  let : Algebra.FormallyUnramified k F := Algebra.FormallyUnramified.of_isSeparable k F
  have hz : Module.finrank F Ω[F⁄k] = 0 := Module.finrank_zero_of_subsingleton
  exact Nat.zero_ne_one (hz.symm.trans hrank)

theorem generic_rank_of_basis (n : ℕ) (b : Basis (Fin n) A Ω[A⁄k]) :
    Module.finrank F Ω[F⁄k] = n := by
  let : Module.Free A Ω[A⁄k] := Module.Free.of_basis b
  let : IsLocalizedModule (nonZeroDivisors A) (KaehlerDifferential.map k k A F) :=
    KaehlerDifferential.isLocalizedModule_map _ _ _ (nonZeroDivisors A)
  rw [Module.finrank_of_isLocalizedModule_of_free F
    (nonZeroDivisors A) (KaehlerDifferential.map k k A F), Module.finrank_eq_card_basis b]
  exact Fintype.card_fin n

end CycleQ2CurveChartAlgebra

namespace CycleQ2CurveChartGeometry

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
  (s : X ⟶ Spec (CommRingCat.of k))

local instance sectionDomain (U : X.Opens) [Nonempty U] : IsDomain (Sec s U) :=
  inferInstanceAs (IsDomain Γ(X,U))

local instance sectionFieldAlgebra (U : X.Opens) [Nonempty U] :
    Algebra (Sec s U) (GenericField s) := (toField s U).toRingHom.toAlgebra

local instance sectionFieldTower (U : X.Opens) [Nonempty U] :
    IsScalarTower k (Sec s U) (GenericField s) :=
  IsScalarTower.of_algebraMap_eq fun c => ((toField s U).commutes c).symm

theorem affine_not_isField (U : X.Opens) [Nonempty U]
    [Algebra.FiniteType k (Sec s U)] (hU : IsAffineOpen U)
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1) :
    ¬ IsField (Sec s U) := by
  let : IsFractionRing (Sec s U) (GenericField s) :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  exact CycleQ2CurveChartAlgebra.not_isField_of_generic_rank_one hrank

theorem generic_rank_of_affine_basis (U : X.Opens) [Nonempty U]
    [Algebra.FiniteType k (Sec s U)] (hU : IsAffineOpen U)
    (n : ℕ) (b : Basis (Fin n) (Sec s U) Ω[Sec s U⁄k]) :
    Module.finrank (GenericField s) Ω[GenericField s⁄k] = n := by
  let : IsFractionRing (Sec s U) (GenericField s) :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  exact CycleQ2CurveChartAlgebra.generic_rank_of_basis n b

variable {Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [Nonempty Y]
  (j : Y ⟶ X) [IsOpenImmersion j] (V : FinAffineCover X)
  [∀ i, Nonempty (V.open_ i)]
  [∀ α : Fin 1 → Fin V.m, IsDedekindDomain (Sec s (V.inter α))]
  [∀ α : Fin 1 → Fin V.m, Algebra.FiniteType k (Sec s (V.inter α))]

include V in

/-- The public restriction theorem needs no separate non-field assumption. -/
theorem H_dR_pullback_one_injective
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1)
    (hY : Nonempty (FinAffineCover Y)) (hX : Nonempty (FinAffineCover X)) :
    Function.Injective
      (H_dR_pullback (f := j) (sX := j ≫ s) (sY := s) rfl hY hX 1) := by
  apply CycleQ2CurveDeRhamOpenInjection.H_dR_pullback_one_injective s j V
    (fun α => affine_not_isField s (V.inter α) (V.inter_isAffine α) hrank) hrank hY hX

end CycleQ2CurveChartGeometry
end

#print axioms CycleQ2CurveChartAlgebra.not_isField_of_generic_rank_one
#print axioms CycleQ2CurveChartAlgebra.generic_rank_of_basis
#print axioms CycleQ2CurveChartGeometry.H_dR_pullback_one_injective
