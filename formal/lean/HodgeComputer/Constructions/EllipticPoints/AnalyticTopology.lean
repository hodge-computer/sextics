import HodgeComputer.Constructions.EllipticPoints.SchemePoints

/-!
# The classical topology via all affine charts

A set of complex points is open if its preimage in every affine open
chart is open in the topology of pointwise evaluation. This definition
gives the expected topology on affines and makes the point map of any
open immersion continuous. We prove openness separately.
-/

noncomputable section
namespace EllipticPoints.Analytic
open AlgebraicGeometry CategoryTheory Forms Topology

variable {X Y : Scheme} {s : X ⟶ Scalar} {t : Y ⟶ Scalar}
  {f : X ⟶ Y} {A : Type} [CommRing A] [Algebra ℂ A]
  {i : space A ⟶ X}

def chart (hi : i ≫ s = specBase ℂ A) (a : AffPt A) : Pt s :=
  Pt.push hi a.point

theorem chart_mem [IsOpenImmersion i] (hi : i ≫ s = specBase ℂ A) (x : Pt s) :
    x ∈ Set.range (chart hi) ↔ x.center ∈ i.opensRange := by
  rw [← Pt.mem_range hi]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.point,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := AffPt.point_surjective y
    exact ⟨a,rfl⟩

instance pointTopology : TopologicalSpace (Pt s) where
  IsOpen U := ∀ {A : Type} [CommRing A] [Algebra ℂ A]
    {i : space A ⟶ X} [IsOpenImmersion i] (hi : i ≫ s = specBase ℂ A),
      IsOpen (chart hi ⁻¹' U)
  isOpen_univ := by intro A _ _ j _ h; exact isOpen_univ
  isOpen_inter U V hU hV := by
    intro A _ _ j _ h
    exact (hU h).inter (hV h)
  isOpen_sUnion S hS := by
    intro A _ _ j _ h
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun V hV => hS V hV h

theorem isOpen_iff {U : Set (Pt s)} :
    IsOpen U ↔ ∀ {A : Type} [CommRing A] [Algebra ℂ A]
      {i : space A ⟶ X} [IsOpenImmersion i] (hi : i ≫ s = specBase ℂ A),
        IsOpen (chart hi ⁻¹' U) := Iff.rfl

theorem continuous_chart [IsOpenImmersion i] (hi : i ≫ s = specBase ℂ A) :
    Continuous (chart hi) :=
  continuous_def.mpr fun _ h => isOpen_iff.mp h hi

theorem continuous_push [IsOpenImmersion f] (hf : f ≫ t = s) : Continuous (Pt.push hf) := by
  apply continuous_def.mpr
  intro V hV
  apply isOpen_iff.mpr
  intro A _ _ j _ hj
  have he : (j ≫ f) ≫ t = specBase ℂ A := by rw [Category.assoc, hf, hj]
  have heq : Pt.push hf ∘ chart hj = chart he :=
    funext fun x => (Pt.push_comp hj hf he x.point).symm
  rw [← Set.preimage_comp, heq]
  exact isOpen_iff.mp hV he

def map [IsOpenImmersion f] (hf : f ≫ t = s) : C(Pt s,Pt t) :=
  ⟨Pt.push hf, continuous_push hf⟩

theorem chart_spec {B : Type} [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) :
    chart (specOver φ) = AffPt.point ∘ AffPt.pre φ :=
  funext fun b => (AffPt.point_pre φ b).symm

theorem continuous_point : Continuous (AffPt.point (A := A)) := by
  have h : AffPt.point (A := A) =
      chart (i := 𝟙 (space A)) (Category.id_comp (specBase ℂ A)) := by
    funext x
    exact Pt.ext (Category.comp_id _).symm
  rw [h]
  exact continuous_chart _

theorem isOpenMap_point : IsOpenMap (AffPt.point (A := A)) := by
  intro V hV
  apply isOpen_iff.mpr
  intro B _ _ j _ hj
  obtain ⟨φ,rfl⟩ := spec_exists hj
  rw [chart_spec φ,Set.preimage_comp,Set.preimage_image_eq _ AffPt.point_injective]
  exact hV.preimage (AffPt.pre φ).continuous

def specHomeo (A : Type) [CommRing A] [Algebra ℂ A] :
    AffPt A ≃ₜ Pt (specBase ℂ A) :=
  (Equiv.ofBijective _ ⟨AffPt.point_injective,AffPt.point_surjective⟩).toHomeomorphOfContinuousOpen
    continuous_point isOpenMap_point

end EllipticPoints.Analytic
