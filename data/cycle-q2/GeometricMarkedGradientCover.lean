import Proposal.GeometricMarkedGradientOpens
import Proposal.GeometricMarkedPivotComparison

/-! Comparison of marked lifts on the gradient opens.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
noncomputable section
namespace CycleQ2MarkedHomogeneousLifts
open MvPolynomial CycleQ2MarkedNormalRegularity CycleQ2GeometricIncidenceProj CycleQ2LiteralAbelJacobiEquations
open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer CycleQ2IncidenceDehomogenizedChart
open CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference CycleQ2WeightedCechEdges
open CycleQ2IncidenceChartDerivatives
open HodgeComputer.CechDeRham AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Type} [CommRing S] [Algebra ℂ S]

omit [Algebra ℂ S] in
private theorem inv_unique {d u v : S} (h : u*d=1) (k : v*d=1) : u=v := by
  calc
    u = u*(v*d) := by rw [k,mul_one]
    _ = v*(u*d) := by ring
    _ = v := by rw [h,mul_one]

theorem same_anchor_any (i : Fin 4) (a b : Option (Fin 3)) (f : T i →ₐ[ℂ] S) (u : Fin 5 → S)
    (ha : gradientUnit i a f (u (chartIndex i a))) (hb : gradientUnit i b f (u (chartIndex i b))) :
    gauge i b f _ hb = gauge i a f _ ha + residueEdge i f u (chartIndex i a) (chartIndex i b) := by
  let R := T i
  let g := AlgHom.id ℂ R
  let A := chartIndex i a
  let B := chartIndex i b
  let x := physicalPartial i g A
  let y := physicalPartial i g B
  let d := x*y
  let Z := Localization.Away d
  let m := IsScalarTower.toAlgHom ℂ R Z
  let v j := Ring.inverse (physicalPartial i m j)
  have hd : IsUnit (m x * m y) := (map_mul m x y) ▸ IsLocalization.Away.algebraMap_isUnit (S := Z) d
  have hv := (physical_gradientUnit i a m (v A)).mpr (Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_left hd))
  have hv' := (physical_gradientUnit i b m (v B)).mpr (Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_right hd))
  let : Algebra.FormallySmooth ℂ R := by
    have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) :=
      letI := CycleQ2LiteralAmbientCharts.affine_smooth i
      SmoothOfRelativeDimension.smooth 3 _
    exact (RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)).formallySmooth
  let : Algebra.FormallySmooth R Z := Algebra.FormallySmooth.of_isLocalization (Submonoid.powers d)
  let : Algebra.FormallySmooth ℂ Z := Algebra.FormallySmooth.comp ℂ R Z
  have hr : IsRegular (m (q i (wPolynomial i))) := map_regular_localization R Z (Submonoid.powers d) _ (w_regular i)
  have hh := same_anchor i a b m v hv hv' hr
  have hf : IsUnit (f d) := by
    change IsUnit (f (x*y)); rw [map_mul]
    exact (isUnit_iff_exists_inv'.mpr ⟨_,(physical_gradientUnit i a f _).mp ha⟩).mul
      (isUnit_iff_exists_inv'.mpr ⟨_,(physical_gradientUnit i b f _).mp hb⟩)
  let L : Z →ₐ[ℂ] S := IsLocalization.Away.liftAlgHom d (f := f) hf
  have hm : L.comp m = f := by
    apply AlgHom.ext
    intro r
    exact IsLocalization.Away.lift_eq (S := Z) (g := f.toRingHom) _ hf r
  have ha' := gradientUnit_map L i a m _ hv
  have hb' := gradientUnit_map L i b m _ hv'
  rw [hm] at ha' hb'
  have ea : L (v A) = u A := inv_unique ha' ha
  have eb : L (v B) = u B := inv_unique hb' hb
  have e := congrArg (deRhamMap L 2) hh
  simp only [map_add,gauge_map,residueEdge_map] at e
  have er : residueEdge i f (L ∘ v) A B = residueEdge i f u A B := by
    unfold residueEdge edgeForm; simp only [Function.comp_apply, ea, eb]
  change gauge i b (L.comp m) (L (v B)) _ = gauge i a (L.comp m) (L (v A)) _ + residueEdge i (L.comp m) (L ∘ v) A B at e
  simpa only [hm,ea,eb,er] using e
end CycleQ2MarkedHomogeneousLifts
#print axioms CycleQ2MarkedHomogeneousLifts.same_anchor_any
