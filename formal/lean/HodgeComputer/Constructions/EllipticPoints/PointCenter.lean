import HodgeComputer.Constructions.EllipticPoints.PointCharts

/-!
# Identifying the scheme point of a complex projective line

A positive-degree homogeneous equation can be tested either by
evaluation on the line or by testing membership at the center of
the corresponding morphism from Spec ℂ.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace Analytic MvPolynomial

theorem exists_coordinate (x : X) : ∃ i, x ∈ patch (c i) := by
  have hx : x ∈ ⨆ i, standard.open_ i := by rw [standard.covers]; trivial
  exact Opens.mem_iSup.mp hx

theorem eq_of_patches {x y : X}
    (h : ∀ (n : ℕ) (p : P), p.IsHomogeneous n → (x ∈ patch (q p) ↔ y ∈ patch (q p))) :
    x = y := by
  apply Inseparable.eq
  apply inseparable_iff_forall_isOpen.mpr
  intro V hV
  constructor
  · intro hx
    obtain ⟨n,p,hp,hm,hl⟩ := homogeneous_neighborhood (V := ⟨V,hV⟩) (z := x) hx
    exact hl ((h n p hp).mp hm)
  · intro hy
    obtain ⟨n,p,hp,hm,hl⟩ := homogeneous_neighborhood (V := ⟨V,hV⟩) (z := y) hy
    exact hl ((h n p hp).mpr hm)

theorem eq_of_positive_patches {x y : X} {i : Index} (hx : x ∈ patch (c i))
    (hy : y ∈ patch (c i))
    (h : ∀ (n : ℕ) (p : P), 0 < n → p.IsHomogeneous n →
      (x ∈ patch (q p) ↔ y ∈ patch (q p))) : x = y := by
  apply eq_of_patches
  intro n p hp
  have hh := h (n+1) _ (Nat.succ_pos _) (hp.mul (isHomogeneous_X ℂ i))
  rw [map_mul,patch,Proj.basicOpen_mul,Opens.mem_inf,Opens.mem_inf] at hh
  exact ⟨fun u => (hh.mp ⟨u,hx⟩).1,fun u => (hh.mpr ⟨u,hy⟩).1⟩

variable (i : Index)

abbrev affineChart : PatchPt i → Pt base := chart (incl_over (c_mem i) (by decide))

theorem affineChart_open : IsOpenEmbedding (affineChart i) :=
  openEmbedding_chart (incl_over (c_mem i) (by decide))

theorem affineChart_range (x : Pt base) :
    x ∈ Set.range (affineChart i) ↔ x.center ∈ patch (c i) := by
  refine (chart_mem (incl_over (c_mem i) (by decide)) x).trans ?_
  exact iff_of_eq (congrArg (fun V : X.Opens => x.center ∈ V)
    (Proj.opensRange_awayι grade (c i) (c_mem i) (by decide)))

theorem affineChart_mem (a : PatchPt i) : (affineChart i a).center ∈ patch (c i) :=
  (affineChart_range i _).mp ⟨a,rfl⟩

theorem affineChart_positive (a : PatchPt i) {p : P} {n : ℕ}
    (hn : 0 < n) (hp : p.IsHomogeneous n) :
    (affineChart i a).center ∈ patch (q p) ↔ aeval (chartTuple i a) p ≠ 0 := by
  change a.point.center ∈ incl (c_mem i) (by decide) ⁻¹ᵁ patch (q p) ↔ _
  rw [incl,patch,Proj.awayι_preimage_basicOpen grade (c_mem i) (by decide)
      (show q p ∈ grade n from ⟨p,hp,rfl⟩) hn,loc_elem hp,chartTuple,← eval_map]
  exact a.mem_basic _

theorem line_center (a : PatchPt i) :
    pointOf (lineChart i a) = (affineChart i a).center := by
  refine eq_of_positive_patches (show pointOf (lineChart i a) ∈ patch (c i)
    from lineChart_mem i a) (affineChart_mem i a) ?_
  intro n p hn hp
  exact (line_mem _ _ _ hp).trans (affineChart_positive i a hn hp).symm

theorem center_chart_injective :
    Function.Injective (fun a : PatchPt i => (affineChart i a).center) := by
  intro a b h
  exact AffPt.center_injective ((incl (c_mem i) (by decide)).isOpenEmbedding.injective h)

theorem center_injective : Function.Injective (Pt.center (s := base)) := by
  intro x y h
  obtain ⟨k,hk⟩ := exists_coordinate x.center
  obtain ⟨a,rfl⟩ := (affineChart_range k x).mpr hk
  obtain ⟨b,rfl⟩ := (affineChart_range k y).mpr (h ▸ hk)
  exact congrArg (affineChart k) (center_chart_injective k h)

theorem pointOf_injective : Function.Injective pointOf := by
  intro x y h
  obtain ⟨k,hk⟩ := exists_coordinate (pointOf x)
  let a : ComplexPatch k := ⟨x,hk⟩
  let b : ComplexPatch k := ⟨y,show pointOf y ∈ patch (c k) from h ▸ hk⟩
  have he : evalChart k a = evalChart k b := by
    apply center_chart_injective
    dsimp only
    rw [← line_center,← line_center,lineChart_evalChart,lineChart_evalChart]
    exact h
  exact (lineChart_evalChart k a).symm.trans
    ((congrArg (lineChart k) he).trans (lineChart_evalChart k b))

end EllipticPoints.Projective
