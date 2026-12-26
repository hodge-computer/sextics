import HodgeComputer.Constructions.EllipticPoints.AmbientDescent

/-!
# A global representative on the complement of the projective hypersurface

The expression P Ω/F² on the cone descends to a unique regular five-form
on Spec O = D₊(F). Multiplying by (xᵢ⁶/F)⁵ exhibits its local preimages,
and the covering argument gives existence without a choice of frame.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace
open Forms HodgeComputer.CechDeRham MvPolynomial Interior
attribute [local instance] MvPolynomial.gradedAlgebra

def localNumerator (i : Index) : deRhamModule ℂ O 5 :=
  ⟨divF numerator_homogeneous • omegaForm (z i),
    Submodule.smul_mem _ _ (omega_mem (z i))⟩

theorem local_formula (i : Index) :
    deRhamMap val 5 (localNumerator i) = val (S i)^5 • doublePole x u := by
  apply Subtype.ext
  change deRhamAlgMap val (divF numerator_homogeneous • omegaForm (z i)) =
    val (S i)^5 • (aeval x numerator * (u*u)) • omegaForm x
  have e : deRhamAlgMap val (omegaForm (z i)) = omegaForm (scale i • x) := by
    rw [omegaForm,map_w₁,val_z,omegaForm]
  rw [map_smul_E,e,omega_scale,scale_six,val_divF,smul_smul,smul_smul]
  congr 1
  ring

/-- The ideal of coefficients for which descent is possible contains one. -/
theorem exists_form :
    ∃ w : deRhamModule ℂ O 5, deRhamMap val 5 w = doublePole x u := by
  let f : deRhamModule ℂ O 5 →ₗ[O] deRhamModule ℂ L 5 :=
    { toFun := deRhamMap val 5
      map_add' := map_add _
      map_smul' := fun r a => by
        rw [deRhamMap_smul,RingHom.id_apply,← algebraMap_smul L r]
        rfl }
  let g := LinearMap.toSpanSingleton O _ (doublePole x u)
  let I : Ideal O := f.range.comap g
  have h : 1 ∈ I := by
    apply cover_one
    intro i
    refine ⟨5,localNumerator i,?_⟩
    change deRhamMap val 5 (localNumerator i) = S i ^ 5 • doublePole x u
    rw [← algebraMap_smul L (S i ^ 5),map_pow]
    exact local_formula _
  obtain ⟨w,hw⟩ := h
  change deRhamMap val 5 w = (1 : O) • doublePole x u at hw
  exact ⟨w,hw.trans (one_smul _ _)⟩

def globalForm : deRhamModule ℂ O 5 := exists_form.choose

theorem global_val : deRhamMap val 5 globalForm = doublePole x u := exists_form.choose_spec

theorem global_unique : ∃! w : deRhamModule ℂ O 5, deRhamMap val 5 w = doublePole x u :=
  ⟨globalForm,global_val,fun _ h => injective 5 (h.trans global_val.symm)⟩

theorem global_closed : deRhamDiff ℂ O 5 globalForm = 0 := by
  apply injective 6
  rw [deRhamMap_diff,global_val,doublePole_closed Fu,map_zero]

def globalClass : (deRhamComplex ℂ O).H 5 := classOf globalForm global_closed

variable {B : Type} [CommRing B] [Algebra ℂ B]
  (y : Index → B) (r : B) (hr : aeval y F * r = 1)

theorem global_pull : deRhamMap (pull y r hr) 5 globalForm = doublePole y r := by
  rw [pull,deRhamMap_comp,LinearMap.comp_apply,global_val]
  apply Subtype.ext
  change deRhamAlgMap (substitute y r hr) ((aeval x numerator * (u*u)) • omegaForm x) =
    (aeval y numerator * (r*r)) • omegaForm y
  rw [map_smul_E,map_mul,subst_eval,map_mul,subst_u,omegaForm,map_w₁,subst_x,omegaForm]

theorem class_pull :
    (deRhamComplexMap (pull y r hr)).mapH 5 globalClass =
      classOf (doublePole y r) (doublePole_closed hr) := by
  refine (map_classOf _ globalForm global_closed).trans ?_
  exact (show ∀ (t : deRhamModule ℂ B 5) (h : deRhamDiff ℂ B 5 t = 0),
    t = doublePole y r → classOf t h = classOf (doublePole y r) (doublePole_closed hr)
    from by rintro _ _ rfl; rfl) _ _ (global_pull y r hr)

end EllipticPoints.Projective.AmbientSpace
