import Proposal.GeometricLiteralAbelJacobiSeedLift
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! On a three-row Jacobian chart of the moving curve, the differential
of the coordinate outside the selected minor generates the ordinary forms. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2PencilMarkedCurveJacobianFrame
open MvPolynomial Module CycleQ2IncidenceDehomogenizedChart CycleQ2LiteralAbelJacobiSeedLift
variable {S : Type} [CommRing S] (v : Fin 3 → ChartPolynomial S) (q : Fin 3 ↪ Option (Fin 3))
private def presentation : Algebra.SubmersivePresentation S (JacobianRing v q)
    (Unit ⊕ Option (Fin 3)) (Unit ⊕ Fin 3) := by
  let P := threeRowPresentation v q
  exact {
    toPreSubmersivePresentation :=
      (Algebra.PreSubmersivePresentation.localizationAway (JacobianRing v q) P.jacobian).comp P
    jacobian_isUnit := by
      have hu : IsUnit (algebraMap (EquationRing v) (JacobianRing v q) P.jacobian) :=
        IsLocalization.Away.algebraMap_isUnit P.jacobian
      simpa only [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def] using hu.mul hu }

abbrev FreeIndex := ((Set.range q)ᶜ : Set (Option (Fin 3)))
private abbrev embed : FreeIndex q → Unit ⊕ Option (Fin 3) := fun k => Sum.inr k.val

private theorem frame_compl : IsCompl (Set.range (embed q)) (Set.range (presentation v q).map) := by
  suffices h : Set.range (embed q) = (Set.range (presentation v q).map)ᶜ by
    rw [h]
    exact isCompl_compl.symm
  ext k
  cases k with
  | inl a =>
    constructor
    · rintro ⟨_,h⟩
      cases h
    · intro h
      exact False.elim (h ⟨Sum.inl a,rfl⟩)
  | inr k =>
    constructor
    · rintro ⟨j,hj⟩ ⟨a,h⟩
      have hk : j.val = k := Sum.inr.inj hj
      cases a with
      | inl a => cases h
      | inr a => exact j.property ⟨a,(Sum.inr.inj h).trans hk.symm⟩
    · intro h
      refine ⟨⟨k,?_⟩,rfl⟩
      rintro ⟨a,rfl⟩
      exact h ⟨Sum.inr a,rfl⟩

def basis : Basis (FreeIndex q) (JacobianRing v q) Ω[JacobianRing v q⁄S] :=
  (presentation v q).basisKaehlerOfIsCompl (f := embed q)
    (Sum.inr_injective.comp Subtype.val_injective) (frame_compl v q)

theorem basis_apply (k : FreeIndex q) : basis v q k = KaehlerDifferential.D S (JacobianRing v q)
    (algebraMap (EquationRing v) (JacobianRing v q) (Ideal.Quotient.mk _ (X k.val))) :=
  Algebra.SubmersivePresentation.basisKaehlerOfIsCompl_apply _ _ _ _

theorem free_unique : ∃ k : FreeIndex q, ∀ j, j=k := by
  classical
  apply Fintype.card_eq_one_iff.mp
  change Fintype.card ↥(Set.range q)ᶜ = 1
  rw [Fintype.card_compl_set,Fintype.card_range]
  decide

/-- Every one-form on the Jacobian chart is a unique multiple of the
literal complementary coordinate differential. -/
theorem unique_coefficient (k : FreeIndex q) (ω : Ω[JacobianRing v q⁄S]) :
    ∃! r : JacobianRing v q, r • KaehlerDifferential.D S (JacobianRing v q)
      (algebraMap (EquationRing v) (JacobianRing v q) (Ideal.Quotient.mk _ (X k.val))) = ω := by
  classical
  rw [←basis_apply]
  let b := basis v q
  let : Unique (FreeIndex q) := ⟨⟨k⟩,fun j => by obtain ⟨u,h⟩ := free_unique q; exact (h j).trans (h k).symm⟩
  refine ⟨b.repr ω k,?_,?_⟩
  · exact (Fintype.sum_unique (fun j => b.repr ω j • b j)).symm.trans (b.sum_repr ω)
  · intro r hr
    have eq := congrArg (fun s => b.repr s k) hr
    simpa [b] using eq

end CycleQ2PencilMarkedCurveJacobianFrame
#print axioms CycleQ2PencilMarkedCurveJacobianFrame.unique_coefficient
