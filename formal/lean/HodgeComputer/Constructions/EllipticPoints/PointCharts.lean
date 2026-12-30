import HodgeComputer.Constructions.EllipticPoints.AnalyticImmersion
import HodgeComputer.Constructions.EllipticPoints.ComplexOpens
import HodgeComputer.Constructions.EllipticPoints.SmoothPart
import HodgeComputer.Constructions.EllipticPoints.SelectedPatch

/-!
# Normalization of complex lines on the six standard charts

The affine points of D₊(xᵢ) are identified with projective points by
the coordinate ratios. The inverse is continuous even though a global
choice of a projective representative need not be continuous.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory Topology Analytic MvPolynomial

theorem ratioContinuous (i j : Index) :
    Continuous (fun z : {z : Plane // z.rep i ≠ 0} => z.val.rep j / z.val.rep i) := by
  let V := {z : Plane | z.rep i ≠ 0}
  let m := Projectivization.mk' ℂ (V := Vector)
  have h := (Projectivization.isOpenQuotientMap_mk' (K := ℂ) (V := Vector)).restrictPreimage V
  apply h.isQuotientMap.continuous_iff.mpr
  let f : (m ⁻¹' V) → Vector := fun v => v.val.val
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  have hi (v : (m ⁻¹' V)) : f v i ≠ 0 := by
    have hv : (m v.val).rep i ≠ 0 := v.property
    obtain ⟨t,ht⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.val.val v.val.property
    intro e
    change v.val.val i = 0 at e
    apply hv
    change (Projectivization.mk ℂ v.val.val v.val.property).rep i = 0
    rw [← ht,Units.smul_def,Pi.smul_apply,smul_eq_mul,e,mul_zero]
  have hc : Continuous fun v : (m ⁻¹' V) => f v j / f v i :=
    ((continuous_apply j).comp hf).div ((continuous_apply i).comp hf) hi
  refine hc.congr ?_
  intro v
  change v.val.val j / v.val.val i =
    (Projectivization.mk ℂ v.val.val v.val.property).rep j /
      (Projectivization.mk ℂ v.val.val v.val.property).rep i
  obtain ⟨t,ht⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.val.val v.val.property
  rw [← ht,Units.smul_def,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_div_mul_left _ _ t.ne_zero]

abbrev ComplexPatch (i : Index) := complexOpen (patch (c i))
abbrev PatchPt (i : Index) := AffPt (Part (c i))

variable (i : Index)

def chartTuple (a : PatchPt i) : Vector := a.eval ∘ ratio i

theorem chartTuple_self (a : PatchPt i) : chartTuple i a i = 1 := by
  rw [chartTuple,Function.comp_apply,ratio_self,map_one]

theorem tuple_nonzero (a : PatchPt i) : chartTuple i a ≠ 0 := by
  intro h
  have he := chartTuple_self i a
  rw [h,Pi.zero_apply] at he
  exact zero_ne_one he

theorem chartTuple_equation (a : PatchPt i) : equation (chartTuple i a) = 0 := by
  rw [chartTuple,← eval_F,← eval_map,eval_F,equation_ratio,map_zero]

def lineChart (a : PatchPt i) : Points :=
  complexLine _ (tuple_nonzero i a) (chartTuple_equation i a)

theorem lineChart_mem (a : PatchPt i) : lineChart i a ∈ ComplexPatch i := by
  apply (line_mem _ _ _ (isHomogeneous_X ℂ i)).mpr
  rw [aeval_X,chartTuple_self]
  exact one_ne_zero

theorem continuous_lineChart : Continuous (lineChart i) := by
  have hc : Continuous (chartTuple i) :=
    continuous_pi fun j => AffPt.continuous_eval (ratio i j)
  exact (Projectivization.continuous_mk hc (tuple_nonzero i)).subtype_mk _

theorem line_nonzero (z : ComplexPatch i) : z.val.val.rep i ≠ 0 :=
  (complex_coord _ _).mp z.property

def evalChart (z : ComplexPatch i) : PatchPt i :=
  ⟨chartEvaluation z.val.property (line_nonzero i z).isUnit⟩

theorem evalChart_ratio (z : ComplexPatch i) (j : Index) :
    (evalChart i z).eval (ratio i j) = z.val.val.rep j / z.val.val.rep i := by
  rw [eq_div_iff (line_nonzero i z),mul_comm]
  exact chartEvaluation_ratio z.val.property (line_nonzero i z).isUnit j

theorem ratioContinuous_on {T : Type} [TopologicalSpace T] (j : Index) (x : T → Plane)
    (hx : Continuous x) (h : ∀ t, (x t).rep i ≠ 0) :
    Continuous fun t => (x t).rep j / (x t).rep i := by
  let g : T → {v : Plane // v.rep i ≠ 0} := fun t => ⟨x t,h t⟩
  have hg : Continuous g := continuous_induced_rng.mpr hx
  have hc := Continuous.comp (ratioContinuous i j) hg
  unfold Function.comp at hc
  exact hc

theorem evalChart_one (j : Index) :
    Continuous (fun z : ComplexPatch i => (evalChart i z).eval (ratio i j)) := by
  have h : Continuous fun z : ComplexPatch i => z.val.val :=
    continuous_subtype_val.comp continuous_subtype_val
  simp only [evalChart_ratio]
  exact ratioContinuous_on i j (fun z : ComplexPatch i => z.val.val) h (line_nonzero i)

theorem continuous_evalChart : Continuous (evalChart i) :=
  AffPt.continuous_of_generators (f := evalChart i) (ratio i) (ratio_surjective i)
    (evalChart_one i)

theorem lineChart_evalChart (z : ComplexPatch i) : lineChart i (evalChart i z) = z.val := by
  apply Subtype.ext
  change Projectivization.mk ℂ _ _ = z.val.val
  refine Eq.trans ?_ (Projectivization.mk_rep z.val.val)
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(z.val.val.rep i)⁻¹,?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul,chartTuple,Function.comp_apply,evalChart_ratio,div_eq_mul_inv,mul_comm]

end EllipticPoints.Projective
