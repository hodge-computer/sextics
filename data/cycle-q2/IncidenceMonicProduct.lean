import Proposal.IncidenceSplitTrace
import Proposal.IncidenceFiberComparison

/-!
# The monic threefold as the product over the splitting field

Identify the two projections on the extended monic model and transport
the affine rectangle calculation to them. This allows the coherent
trace on the extended product to use the same threefold as the closed
fiber degree calculation.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open TopologicalSpace KunnethPullbackAux
open CycleQ2GenericHodgeModel (morphism_overBase coordinate_awaySquare genericHodgeIso
  genericHodgeIso_over)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2HodgeTwistCoefficientChange (morphism)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2MonicGenericSmooth (coeff)

section Product

variable {k : Type} [Field k] {X Y P : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
  {p : P ⟶ X} {q : P ⟶ Y} (h : IsPullback p q sX sY)

private theorem image_rect (U : X.Opens) (V : Y.Opens) :
    h.isoPullback.hom ''ᵁ prodRect p q U V =
      prodRect (pullback.fst sX sY) (pullback.snd sX sY) U V := by
  have e : prodRect p q U V = h.isoPullback.hom ⁻¹ᵁ
      prodRect (pullback.fst sX sY) (pullback.snd sX sY) U V := by
    rw [prodRect, prodRect, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
      ← Scheme.Hom.comp_preimage, h.isoPullback_hom_fst, h.isoPullback_hom_snd]
  rw [e, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_of_isIso, top_inf_eq]

private theorem section_comp {Z : Scheme.{0}} (s : Z ⟶ Spec (CommRingCat.of k))
    (f : P ⟶ Z) (g : pullback sX sY ⟶ Z) (e : h.isoPullback.hom ≫ g = f)
    (hf : f ≫ s = p ≫ sX) (hg : g ≫ s = pullback.fst sX sY ≫ sX)
    (hp : h.isoPullback.hom ≫ pullback.fst sX sY ≫ sX = p ≫ sX)
    (A : Z.Opens) (U : P.Opens) (V : (pullback sX sY).Opens)
    (hu : U ≤ f ⁻¹ᵁ A) (hv : V ≤ g ⁻¹ᵁ A) (he : U ≤ h.isoPullback.hom ⁻¹ᵁ V) (x : Sec s A) :
    secPullback hf hu x = secPullback hp he (secPullback hg hv x) := by
  change (f.appLE A U hu).hom x =
    (h.isoPullback.hom.appLE V U he).hom ((g.appLE A V hv).hom x)
  erw [appLE_appLE_apply h.isoPullback.hom g A V U hv he x, appLE_eq_of_eq e]

/-- The affine rectangle condition follows from the Cartesian square. -/
def asProduct : KProdData sX sY (p ≫ sX) where
  π₁ := p
  π₂ := q
  h₁ := rfl
  h₂ := h.w.symm
  rect_affine {U V} hU hV := by
    rw [← h.isoPullback.hom.isAffineOpen_iff_of_isOpenImmersion, image_rect]
    exact (KProdData.ofPullback sX sY).rect_affine hU hV
  rect_bij {U V} hU hV := by
    have hp : h.isoPullback.hom ≫ pullback.fst sX sY ≫ sX = p ≫ sX := by
      rw [← Category.assoc, h.isoPullback_hom_fst]
    have he := (image_rect h U V) ▸ (h.isoPullback.hom.preimage_image_eq (prodRect p q U V)).ge
    refine tensor_lift_bijective_transfer _ _ AlgEquiv.refl AlgEquiv.refl
      (secPullback hp he) (bijective_appLE_of_eq _ (image_rect h U V) _)
      ?_ (ofPullback_rect_bij sX sY hU hV)
    intro a b
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_mul]
    exact congrArg₂ (· * ·)
      (section_comp h sX p _ h.isoPullback_hom_fst rfl rfl hp _ _ _ _ _ he a)
      (section_comp h sY q _ h.isoPullback_hom_snd h.w.symm pullback.condition.symm hp _ _ _ _ _ he b)

end Product

section Extension

variable {k : Type} [Field k] (E : Type) [Field E] [Algebra k E]

/-- The four weight-one charts give a Cartesian square over any field extension. -/
theorem monic_cartesian (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1) :
    IsPullback (toBase ((algebraMap k E).comp φ)) (morphism φ (algebraMap k E))
      (specBase k E) (toBase φ) := by
  apply CycleQ2LiteralAmbientProjFiberGluing.isPullback_of_away
    (CycleQ2HodgeTwistCoefficientChange.gradedMap φ (algebraMap k E))
    (CycleQ2HodgeTwistCoefficientChange.gradedMap_irrelevant φ (algebraMap k E))
    (specBase k E) (toBase φ) (toBase ((algebraMap k E).comp φ))
    (morphism_overBase (S := E) φ).symm
    (fun i : Fin 4 => coord φ i.castSucc) (fun _ => 1)
    (weightOne_mem_grade φ) (fun _ => by decide)
  · apply top_unique
    intro z _
    have hz : pullback.snd (specBase k E) (toBase φ) z ∈ ⨆ i, coordinateOpen φ i := by
      rw [coordinateOpens_cover φ (hm.symm ▸ isUnit_one)]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  · exact coordinate_awaySquare (S := E) φ

end Extension

variable (E : Type) [Field E] [Algebra genericField E]

open CycleQ2MonicGenericAmbientChart (genericCoeff_vertex)

abbrev extendedCoeff := (algebraMap genericField E).comp coeff

abbrev spatialProjection : threefold (extendedCoeff E) ⟶ genericAmbient :=
  morphism coeff (algebraMap genericField E) ≫ genericHodgeIso.hom

theorem extended_cartesian : IsPullback (toBase (extendedCoeff E)) (spatialProjection E)
    (specBase genericField E) ambientToField := by
  refine (monic_cartesian E coeff genericCoeff_vertex).of_iso
    (Iso.refl _) (Iso.refl _) genericHodgeIso (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · rw [Iso.refl_hom, Category.id_comp]
  · simp
  · rw [Iso.refl_hom, Category.comp_id]; exact genericHodgeIso_over.symm

/-- On the splitting field the monic model is a product with the generic ambient. -/
def monicProduct : KProdData (specBase genericField E) ambientToField
    (toBase (extendedCoeff E) ≫ specBase genericField E) :=
  asProduct (extended_cartesian E)

theorem extended_monic : extendedCoeff E vertexCoefficient = 1 := by
  rw [extendedCoeff, RingHom.comp_apply, show coeff vertexCoefficient = 1 from genericCoeff_vertex,
    map_one]

theorem extended_gradient (i : Fin 4) :
    Ideal.span (Set.range (CycleQ2HodgeEulerContractionCharts.gradientEntry
      (CycleQ2HodgeNormalFirstChart.polynomial (extendedCoeff E) i))) = ⊤ :=
  CycleQ2HodgeNormalFirstChart.gradient_span _ _
    (chartGradient_span _ (CycleQ2MonicGenericSmooth.gradientOpen_unit.map
      (algebraMap genericField E)) i)

theorem extended_smooth : SmoothOfRelativeDimension 3 (toBase (extendedCoeff E)) := by
  have h := monic_cartesian E coeff genericCoeff_vertex
  let := CycleQ2MonicGenericSmooth.explicit_projective_smooth
  have h' := smoothOfRelativeDimension_comp 0 3 h.isoPullback.hom
    (pullback.fst (specBase genericField E) (toBase coeff))
  rwa [h.isoPullback_hom_fst] at h'

end CycleQ2IncidenceCupGlobal
end

#print axioms CycleQ2IncidenceCupGlobal.monicProduct
#print axioms CycleQ2IncidenceCupGlobal.extended_smooth
