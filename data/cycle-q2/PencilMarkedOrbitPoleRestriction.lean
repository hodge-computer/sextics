import Proposal.PencilMarkedOrbitOverlapNormal
import Proposal.SegreLocalSections

/-! Restriction of inverse-ideal functionals on the original surface. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitPoleRestriction
open AlgebraicGeometry CategoryTheory CycleQ2SeedProjectiveImageChart
  CycleQ2SeedProjectiveImageCocycle CycleQ2PencilMarkedOrbitOverlapNormal
  CycleQ2PencilMarkedOrbitPoleQuotient CycleQ2GeometricAffineChartSections
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2SegreFactorSequence CycleQ2SegreLinkageDuality

private theorem affine_regular {R : Type} [CommRing R] (c : R)
    (hc : Function.Injective (fun z : R => c*z)) (U : (Spec (CommRingCat.of R)).Opens) :
    Function.Injective (fun z : CycleQ2GeometricAffineDifferentialSheaf.AffineSections R U => algebraMap R _ c * z) := by
  intro s t h
  apply Subtype.ext
  funext x
  apply CycleQ2LinkageIdealPrincipal.localization_mul_injective x.1.asIdeal.primeCompl
    (StructureSheaf.Localizations R x.1) c hc
  exact congrArg (fun k : CycleQ2GeometricAffineDifferentialSheaf.AffineSections R U => k.1 x) h

/-- Linkage remains regular on every subopen of each original affine chart. -/
theorem regular_on (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) :
    Function.Injective (fun z : Γ(Surface,V) => chartSectionMap i V hi (chartFactorData i).linkage * z) := by
  let e := chartSectionIso (coordinateAffineChart 57 1 i.succ) (Over.mk (homOfLE hi))
  intro s t h
  apply e.commRingCatIsoToRingEquiv.injective
  change e.hom s = e.hom t
  apply affine_regular _ (chartFactorData i).regular
    ((chartOpensEquiv (coordinateAffineChart 57 1 i.succ)).functor.obj (Over.mk (homOfLE hi)))
  have he : e.hom (chartSectionMap i V hi (chartFactorData i).linkage) =
      algebraMap (AffineRing i) (CycleQ2GeometricAffineDifferentialSheaf.AffineSections (AffineRing i)
        ((chartOpensEquiv (coordinateAffineChart 57 1 i.succ)).functor.obj (Over.mk (homOfLE hi)))) (chartFactorData i).linkage :=
    e.inv_hom_id_apply _
  have hh := congrArg e.hom h
  rw [map_mul,map_mul,he] at hh
  exact hh

section Rings
variable {R T : Type} [CommRing R] [CommRing T] (g : R →+* T) (I : Ideal R) (K : Ideal T)
    (eq : I.map g = K)
abbrev sendIdeal (x : I) : K := ⟨g x,eq.le (Ideal.mem_map_of_mem g x.property)⟩

theorem ext_on_image {N : Type} [AddCommGroup N] [Module T N] (v w : K →ₗ[T] N)
    (h : ∀ x : I, v (sendIdeal g I K eq x) = w (sendIdeal g I K eq x)) : v = w := by
  let D := (LinearMap.ker (v-w)).map K.subtype
  have H : I.map g ≤ D := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    refine ⟨sendIdeal g I K eq ⟨x,hx⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    exact sub_eq_zero.mpr (h ⟨x,hx⟩)
  ext x
  obtain ⟨y,hy,ey⟩ := H (eq.ge x.property)
  have e : y = x := Subtype.ext ey
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (e ▸ hy))

variable (F : FactorData R) (hr : Function.Injective fun z : T => g F.linkage * z)
    (L : Ideal T) (hl : F.leftIdeal.map g = L)

include hr in
/-- The extension is uniquely determined on the image of the source ideal. -/
theorem exists_unique_extension (v : F.leftIdeal →ₗ[R] R) :
    ∃! w : L →ₗ[T] T, ∀ x : F.leftIdeal, w (sendIdeal g F.leftIdeal L hl x) = g (v x) := by
  let y := (rightEquivLeftDual F).symm v
  let G := mapFactorData F g hr
  let y' := mappedRight F g hr y
  let k := LinearEquiv.ofEq (R := T) L G.leftIdeal hl.symm
  let w := (pairing G y').comp k.toLinearMap
  have hw (x : F.leftIdeal) : w (sendIdeal g F.leftIdeal L hl x) = g (v x) := by
    have hx : k (sendIdeal g F.leftIdeal L hl x) = mappedLeft F g hr x := Subtype.ext rfl
    change pairing G y' (k _) = _
    rw [hx,mapFactorData_pairing]
    exact congrArg g (LinearMap.congr_fun ((rightEquivLeftDual F).apply_symm_apply v) x)
  exact ⟨w,hw,fun u hu => ext_on_image g F.leftIdeal L hl u w (fun x => (hu x).trans (hw x).symm)⟩
end Rings

variable (i a : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) {W : Surface.Opens} (h : W ≤ V) (ha : W ≤ Patch a)
abbrev pole := dual i (chartSectionMap i V hi)
abbrev mapOrbit := sendIdeal (resMap V h) _ _ (orbit_res i a V hi h ha)

private theorem section_extends (v : pole i V hi) :
    ∃! w : pole a W ha, ∀ x : orbitSections i V hi, w (mapOrbit i a V hi h ha x) = resMap V h (v x) := by
  let F := mapFactorData (chartFactorData i) (chartSectionMap i V hi) (regular_on i V hi)
  have hl : (resMap V h) F.linkage = chartSectionMap i W (h.trans hi) (chartFactorData i).linkage :=
    chartSection_naturality (coordinateAffineChart 57 1 i.succ)
      (V := Over.mk (homOfLE (h.trans hi))) (W := Over.mk (homOfLE hi))
      (Over.homMk (show W ⟶ V from homOfLE h)) _
  apply exists_unique_extension (resMap V h) F _ (orbitSections a W ha) (orbit_res i a V hi h ha) v
  rw [hl]
  exact regular_on i W _

def restrictPole (v : pole i V hi) : pole a W ha := (section_extends i a V hi h ha v).exists.choose

theorem restrictPole_image (v : pole i V hi) (x : orbitSections i V hi) :
    restrictPole i a V hi h ha v (mapOrbit i a V hi h ha x) = resMap V h (v x) :=
  (section_extends i a V hi h ha v).exists.choose_spec x

theorem restrictPole_ext (u v : pole a W ha)
    (H : ∀ x : orbitSections i V hi, u (mapOrbit i a V hi h ha x) = v (mapOrbit i a V hi h ha x)) : u = v :=
  ext_on_image _ _ _ (orbit_res i a V hi h ha) _ _ H

end CycleQ2PencilMarkedOrbitPoleRestriction
#print axioms CycleQ2PencilMarkedOrbitPoleRestriction.regular_on
#print axioms CycleQ2PencilMarkedOrbitPoleRestriction.exists_unique_extension
