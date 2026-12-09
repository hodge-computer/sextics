import Proposal.CurveChartGeometry
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Concrete normal-curve geometry for degree-one restriction

The actual section rings are normal because their localizations are the
original valuation stalks. Finite type and the original affine dimension
bound then give Dedekind chart rings. Smooth relative dimension one fixes
the generic cotangent rank, using a native standard smooth presentation.

Prepared with OpenAI ChatGPT assistance. Elaboration and independent kernel
replay are recorded separately from full certificate verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2CurveNormalGeometry

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Module
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections
open scoped KaehlerDifferential

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
  (s : X ⟶ Spec (CommRingCat.of k))

local instance sectionDomain (U : X.Opens) [Nonempty U] : IsDomain (Sec s U) :=
  inferInstanceAs (IsDomain Γ(X,U))

omit [CharZero k] in
theorem sections_integrallyClosed
    (hstalk : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    IsIntegrallyClosed (Sec s U) := by
  change IsIntegrallyClosed Γ(X,U)
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ hP
  let y : PrimeSpectrum Γ(X,U) := ⟨P, hP.isPrime⟩
  have hy : hU.fromSpec y ∈ U := by
    have h := Set.mem_range_self (f := hU.fromSpec) y
    change hU.fromSpec y ∈ hU.fromSpec.opensRange at h
    rw [hU.opensRange_fromSpec] at h
    exact h
  let R := X.presheaf.stalk (hU.fromSpec y)
  let : ValuationRing R := hstalk (hU.fromSpec y)
  let : IsIntegrallyClosed R :=
    (ValuationRing.integers R (FractionRing R)).isIntegrallyClosed
  let : Algebra Γ(X,U) R :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec y, hy⟩
  let : IsLocalization.AtPrime R P := hU.isLocalization_stalk' y hy
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.ringEquivOfRingEquiv R (Localization.AtPrime P)
      (RingEquiv.refl Γ(X,U)) P.primeCompl.map_id)

omit [CharZero k] [IsIntegral X] in
theorem sections_finiteType [LocallyOfFiniteType s]
    (U : X.Opens) (hU : IsAffineOpen U) : Algebra.FiniteType k (Sec s U) := by
  change (secStrHom s U).FiniteType
  exact (s.finiteType_appLE (isAffineOpen_top _) hU (le_preimage_top s U)).comp
    (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)

theorem sections_dedekind [LocallyOfFiniteType s]
    (hstalk : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (hdim : ∀ U : X.affineOpens, Ring.KrullDimLE 1 Γ(X,U.1))
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    IsDedekindDomain (Sec s U) := by
  let : Algebra.FiniteType k (Sec s U) := sections_finiteType s U hU
  let : IsNoetherianRing (Sec s U) := Algebra.FiniteType.isNoetherianRing k _
  let : IsIntegrallyClosed (Sec s U) := sections_integrallyClosed s hstalk U hU
  let : Ring.KrullDimLE 1 (Sec s U) := hdim ⟨U, hU⟩
  let : Ring.DimensionLEOne (Sec s U) :=
    ⟨fun hP hp => Ideal.IsPrime.isMaximal_of_ne_bot hp hP⟩
  let : IsDedekindRing (Sec s U) :=
    { (inferInstance : IsNoetherianRing (Sec s U)),
      (inferInstance : Ring.DimensionLEOne (Sec s U)),
      (inferInstance : IsIntegrallyClosed (Sec s U)) with }
  infer_instance

omit [CharZero k] in
private theorem exact_basis {A : Type} [CommRing A] [Algebra k A]
    (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n k A] :
    Nonempty (Basis (Fin n) A Ω[A⁄k]) := by
  classical
  obtain ⟨ι, σ, hσ, hι, P, hn⟩ :=
    (inferInstance : Algebra.IsStandardSmoothOfRelativeDimension n k A).out
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  let J := (↥((Set.range P.map)ᶜ : Set ι))
  let : Fintype J := Fintype.ofFinite _
  have hj : Fintype.card J = n := by
    change Fintype.card ((Set.range P.map)ᶜ : Set ι) = n
    rw [Fintype.card_compl_set, Set.card_range_of_injective P.map_inj]
    simpa only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card] using hn
  exact ⟨P.basisKaehler.reindex (Fintype.equivFinOfCardEq hj)⟩

theorem generic_rank_of_smooth (n : ℕ) [SmoothOfRelativeDimension n s] :
    Module.finrank (GenericField s) Ω[GenericField s⁄k] = n := by
  have : Smooth s := SmoothOfRelativeDimension.smooth n s
  obtain ⟨U, _, V, hV, hx, hle, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := n) (f := s) (genericPoint X)
  have hU : U = ⊤ := by
    apply top_unique
    intro y _
    rw [show y = s (genericPoint X) from Subsingleton.elim _ _]
    exact hle hx
  subst U
  let : Nonempty V := ⟨⟨genericPoint X, hx⟩⟩
  let : Algebra.FiniteType k (Sec s V) := sections_finiteType s V hV
  have hIso : RingHom.IsStandardSmoothOfRelativeDimension 0
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom :=
    RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (asIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).commRingCatIsoToRingEquiv
  have hstd : RingHom.IsStandardSmoothOfRelativeDimension n (secStrHom s V) := by
    change RingHom.IsStandardSmoothOfRelativeDimension n
      ((s.appLE ⊤ V hle).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
    simpa only [Nat.add_zero] using hs.comp hIso
  let : Algebra.IsStandardSmoothOfRelativeDimension n k (Sec s V) := hstd.toAlgebra
  obtain ⟨b⟩ := exact_basis (k := k) (A := Sec s V) n
  exact CycleQ2CurveChartGeometry.generic_rank_of_affine_basis s V hV n b

omit [IsIntegral X] in
/-- Empty opens can be removed from the existing finite cover. -/
theorem exists_nonempty_cover (hX : Nonempty (FinAffineCover X)) :
    ∃ V : FinAffineCover X, ∀ i, Nonempty (V.open_ i) := by
  classical
  let U := Classical.choice hX
  let t : Finset (Fin U.m) := Finset.univ.filter fun i => Nonempty (U.open_ i)
  let e : Fin t.card ≃ t :=
    (finCongr (Fintype.card_coe t).symm).trans (Fintype.equivFin t).symm
  let V : FinAffineCover X := {
    m := t.card
    open_ := fun i => U.open_ (e i).1
    isAffine := fun i => U.isAffine (e i).1
    covers := by
      apply le_antisymm le_top
      intro x _
      have hx : x ∈ ⨆ i, U.open_ i := by rw [U.covers]; trivial
      rw [Opens.mem_iSup] at hx ⊢
      obtain ⟨i, hi⟩ := hx
      have hit : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨x, hi⟩⟩⟩
      exact ⟨e.symm ⟨i, hit⟩, by simpa using hi⟩ }
  refine ⟨V, ?_⟩
  intro i
  exact (Finset.mem_filter.mp (e i).2).2

variable {Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [Nonempty Y]
  (j : Y ⟶ X) [IsOpenImmersion j] [SmoothOfRelativeDimension 1 s]

/-- Native valuation stalks and affine dimension suffice for restriction
injectivity on the original public de Rham group. -/
theorem H_dR_pullback_one_injective
    (hstalk : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (hdim : ∀ U : X.affineOpens, Ring.KrullDimLE 1 Γ(X,U.1))
    (hY : Nonempty (FinAffineCover Y)) (hX : Nonempty (FinAffineCover X)) :
    Function.Injective
      (H_dR_pullback (f := j) (sX := j ≫ s) (sY := s) rfl hY hX 1) := by
  have : Smooth s := SmoothOfRelativeDimension.smooth 1 s
  obtain ⟨V, hV⟩ := exists_nonempty_cover (X := X) hX
  let : ∀ i, Nonempty (V.open_ i) := hV
  let : ∀ α : Fin 1 → Fin V.m, IsDedekindDomain (Sec s (V.inter α)) :=
    fun α => sections_dedekind s hstalk hdim (V.inter α) (V.inter_isAffine α)
  let : ∀ α : Fin 1 → Fin V.m, Algebra.FiniteType k (Sec s (V.inter α)) :=
    fun α => sections_finiteType s (V.inter α) (V.inter_isAffine α)
  exact CycleQ2CurveChartGeometry.H_dR_pullback_one_injective s j V
    (generic_rank_of_smooth s 1) hY hX

end CycleQ2CurveNormalGeometry
end

#print axioms CycleQ2CurveNormalGeometry.sections_dedekind
#print axioms CycleQ2CurveNormalGeometry.generic_rank_of_smooth
#print axioms CycleQ2CurveNormalGeometry.H_dR_pullback_one_injective
