import Proposal.GeometricLiteralIncidenceTimeFamily
import Proposal.GeometricFirstOrderNeighborhood
import Proposal.GeometricFirstOrderChartReduction

/-! Pull the incidence curve back to a pointed open in the time curve and
identify its first-order fiber. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace CycleQ2LiteralAbelJacobiTimeFamily

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  CycleQ2LiteralIncidenceTimeCurve CycleQ2IncidenceEtaleParameter
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2IncidenceFirstOrder
  CycleQ2FirstOrderNeighborhood CycleQ2FirstOrderCurve
  CycleQ2IncidenceSeedFiberCover CycleQ2IncidenceChartFiberScheme
  CycleQ2IncidenceProperNeighborhood CycleQ2RelativeConstantCurve
  CycleQ2RelativeCurveNeighborhood CycleQ2FirstOrderChartReduction

variable (V : parameterScheme.Opens)

abbrev timeOpen := toIncidence ⁻¹ᵁ V

/-- Pullback of the original incidence family to the fixed-sextic open. -/
abbrev family (t : Fin 3 → ℂ) :=
  pullback (toIncidence ∣_ V) ((relativeCurveToBase incidencePoint t) ∣_ V)

def projection (t : Fin 3 → ℂ) : family V t ⟶ (timeOpen V).toScheme := pullback.fst _ _

private theorem seed_mem (hV : seedBasePoint ∈ V) (s : Spec (CommRingCat.of ℂ)) :
    seed s ∈ timeOpen V := by
  change (seed ≫ toIncidence) s ∈ V
  rw [seed_to_incidence, Subsingleton.elim s default]
  exact hV

def seedLift (hV : seedBasePoint ∈ V) : Spec (CommRingCat.of ℂ) ⟶ (timeOpen V).toScheme :=
  IsOpenImmersion.lift (timeOpen V).ι seed (by rintro _ ⟨s, rfl⟩; exact ⟨⟨_, seed_mem V hV s⟩, rfl⟩)

@[reassoc (attr := simp)] theorem seedLift_fac (hV : seedBasePoint ∈ V) :
    seedLift V hV ≫ (timeOpen V).ι = seed := IsOpenImmersion.lift_fac _ _ _

def tangentLift (hV : seedBasePoint ∈ V) :
    Spec (CommRingCat.of (DualNumber ℂ)) ⟶ (timeOpen V).toScheme :=
  IsOpenImmersion.lift (timeOpen V).ι timeTangent (by
    rintro _ ⟨s, rfl⟩
    refine ⟨⟨_, ?_⟩, rfl⟩
    change (timeTangent ≫ toIncidence) s ∈ V
    rw [timeTangent_to_incidence, firstOrderParameterPoint_apply]
    exact hV)

@[reassoc (attr := simp)] theorem tangentLift_fac (hV : seedBasePoint ∈ V) :
    tangentLift V hV ≫ (timeOpen V).ι = timeTangent := IsOpenImmersion.lift_fac _ _ _

theorem tangentLift_at_seed (hV : seedBasePoint ∈ V) :
    firstOrderClosedPoint ≫ tangentLift V hV = seedLift V hV := by
  apply (cancel_mono (timeOpen V).ι).mp
  simp only [Category.assoc, tangentLift_fac, seedLift_fac, timeTangent_at_seed]

theorem tangentLift_nonconstant (hV : seedBasePoint ∈ V) :
    tangentLift V hV ≠ structureDual ≫ seedLift V hV := by
  intro he
  apply timeTangent_nonconstant
  simpa only [Category.assoc, tangentLift_fac, seedLift_fac] using
    (congrArg (fun f => f ≫ (timeOpen V).ι) he)

variable (t : Fin 3 → ℂ)

private theorem tangent_pullback (hV : seedBasePoint ∈ V) :
    IsPullback (pullback.fst (tangentLift V hV) (projection V t))
      (pullback.snd _ _ ≫ pullback.snd (toIncidence ∣_ V) _ ≫
        ((relativeCurveToBase incidencePoint t) ⁻¹ᵁ V).ι)
      firstOrderParameterPoint (relativeCurveToBase incidencePoint t) := by
  have h₁ := (IsPullback.of_hasPullback (tangentLift V hV) (projection V t)).paste_vert
    (IsPullback.of_hasPullback (toIncidence ∣_ V) ((relativeCurveToBase incidencePoint t) ∣_ V))
  have h₂ := h₁.paste_vert (isPullback_morphismRestrict (relativeCurveToBase incidencePoint t) V)
  simpa only [Category.assoc, morphismRestrict_ι, tangentLift_fac_assoc,
    timeTangent_to_incidence] using h₂

/-- The pointed germ on the one-dimensional open is the original first-order scheme. -/
def firstOrderIso (hV : seedBasePoint ∈ V) :
    firstOrderCurve t ≅ pullback (tangentLift V hV) (projection V t) :=
  (firstOrderCurve_isPullback t).flip.isoPullback ≪≫ (tangent_pullback V t hV).isoPullback.symm

@[reassoc, simp] theorem firstOrderIso_toBase (hV : seedBasePoint ∈ V) :
    (firstOrderIso V t hV).hom ≫ pullback.fst _ _ = firstOrderCurveToBase t := by
  simp [firstOrderIso]

/-- The germ comparison commutes with its projection to the original projective section family. -/
@[reassoc, simp] theorem firstOrderIso_toOriginal (hV : seedBasePoint ∈ V) :
    (firstOrderIso V t hV).hom ≫ pullback.snd _ _ ≫
      pullback.snd (toIncidence ∣_ V) _ ≫ ((relativeCurveToBase incidencePoint t) ⁻¹ᵁ V).ι =
        firstOrderCurveToOriginalCurve t := by
  simp [firstOrderIso]

end CycleQ2LiteralAbelJacobiTimeFamily
end
#print axioms CycleQ2LiteralAbelJacobiTimeFamily.firstOrderIso_toBase
#print axioms CycleQ2LiteralAbelJacobiTimeFamily.firstOrderIso_toOriginal
