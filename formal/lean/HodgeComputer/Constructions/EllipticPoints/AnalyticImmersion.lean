import HodgeComputer.Constructions.EllipticPoints.AnalyticTopology

/-!
# Zariski open immersions induce classical open embeddings

For a point in a target affine chart, refine the inverse image of the
scheme open to a principal neighborhood. The affine point then lifts
continuously by the universal property of localization.
-/

noncomputable section
namespace EllipticPoints.Analytic
open AlgebraicGeometry CategoryTheory Forms Topology

variable {X Y : Scheme} {s : X ⟶ Scalar} {t : Y ⟶ Scalar}
  {f : X ⟶ Y} [IsOpenImmersion f] {A : Type} [CommRing A] [Algebra ℂ A]
  {i : space A ⟶ Y} [IsOpenImmersion i]

theorem chart_lift (hf : f ≫ t = s) (hi : i ≫ t = specBase ℂ A)
    (x : AffPt A) (hx : (chart hi x).center ∈ f.opensRange) :
    ∃ (a : A) (_ : x ∈ AffPt.basic a) (l : C(AffPt.basic a,Pt s)),
      ∀ y, Pt.push hf (l y) = chart hi y.val := by
  have hh : x.point.center ∈ i ⁻¹ᵁ f.opensRange := hx
  obtain ⟨_,⟨a,rfl⟩,ha,hle⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    hh (i ⁻¹ᵁ f.opensRange).isOpen
  let m := specMap (away ℂ a)
  have hle' : m.opensRange ≤ i ⁻¹ᵁ f.opensRange := by unfold m; rw [principal_range]; exact hle
  have he : Set.range (m ≫ i) ⊆ Set.range f := by
    rintro _ ⟨z,rfl⟩
    exact hle' (show m z ∈ m.opensRange from ⟨z,rfl⟩)
  let j := IsOpenImmersion.lift f (m ≫ i) he
  have hj : j ≫ f = m ≫ i := IsOpenImmersion.lift_fac _ _ _
  have hb : j ≫ s = specBase ℂ (Localization.Away a) := by
    rw [← hf,← Category.assoc,hj,Category.assoc,hi]
    exact specOver _
  have hj' : IsOpenImmersion j := by
    have : IsOpenImmersion (j ≫ f) := by rw [hj]; infer_instance
    exact IsOpenImmersion.of_comp j f
  refine ⟨a,(x.mem_basic a).mp ha,⟨chart hb ∘ AffPt.awayPt a,
    (continuous_chart hb).comp (AffPt.continuous_awayPt a)⟩,?_⟩
  intro y
  have he' := AffPt.point_pre (away ℂ a) (AffPt.awayPt a y)
  rw [AffPt.pre_awayPt] at he'
  apply Pt.ext
  change ((AffPt.awayPt a y).point.mor ≫ j) ≫ f = y.val.point.mor ≫ i
  rw [Category.assoc, hj, ← Category.assoc]
  exact congrArg (· ≫ i) (congrArg Pt.mor he'.symm)

theorem open_push (hf : f ≫ t = s) : IsOpenMap (Pt.push hf) := by
  intro V hV
  apply isOpen_iff.mpr
  intro A _ _ i _ hi
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨p,hp,he⟩ := hx
  have hm : (chart hi x).center ∈ f.opensRange :=
    (Pt.mem_range hf _).mp ⟨p,he⟩
  obtain ⟨a,ha,l,hl⟩ := chart_lift hf hi x hm
  refine ⟨Subtype.val '' (l ⁻¹' V),?_,(AffPt.basic_isOpen a).isOpenMap_subtype_val _
    (hV.preimage l.continuous),?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨l y,hy,hl y⟩
  · refine ⟨⟨x,ha⟩,?_,rfl⟩
    have hlp : l ⟨x,ha⟩ = p := Pt.injective hf ((hl _).trans he.symm)
    change l _ ∈ V
    rwa [hlp]

theorem openEmbedding (hf : f ≫ t = s) : IsOpenEmbedding (Pt.push hf) :=
  isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuous_push hf,Pt.injective hf,open_push hf⟩

theorem openEmbedding_chart {j : space A ⟶ X} [IsOpenImmersion j]
    (hj : j ≫ s = specBase ℂ A) : IsOpenEmbedding (chart hj) :=
  (openEmbedding hj).comp (specHomeo A).isOpenEmbedding

end EllipticPoints.Analytic
