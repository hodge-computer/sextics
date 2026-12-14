import Proposal.PencilMarkedCanonicalFrames
import Proposal.GeometricIntrinsicNormal

/-! Reading a pole section in the canonical cubic frame and the negatively
twisted ideal frame gives the orbit functional of degree seven. The inverse
is a compatible linear map on every subopen, hence a section of the internal Hom. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedPoleSheaf
open CategoryTheory Opposite AlgebraicGeometry CycleQ2SeedProjectiveImageCocycle
  CycleQ2PencilMarkedOrbitDivisorCharts CycleQ2PencilMarkedOrbitDivisorSequence
  CycleQ2PencilMarkedOrbitDivisorLine CycleQ2PencilMarkedOrbitPoleRestriction
  CycleQ2GeometricIntrinsicNormal CycleQ2GeometricModuleLocalIso CycleQ2PencilMarkedOrbitOverlapNormal
  CycleQ2SeedSectionSheafLocal
open CycleQ2SurfaceCoordinateFrames (CanonicalForms)
open CycleQ2PencilMarkedCanonicalFrames (frame frame_res)
variable (M : Surface.Modules)
structure IdealCoordinates where
  atChart (A : Chart) : Γ(M,A.V) ≃ₗ[scalar A] ideal A
  restrict {A B : Chart} (h : B.V ≤ A.V) (s : Γ(M,A.V)) :
    moved h (atChart A s) = coefficient 4 h • atChart B (moduleRes M h s)

abbrev localHom (V : Surface.Opens) := LocalLinearHom Surface.sheaf M CanonicalForms V
abbrev poleSheaf := addSheaf (moduleHomSheaf Surface.sheaf M CanonicalForms)
variable {M} (D : IdealCoordinates M)
abbrev eval (A : Chart) (H : localHom M A.V) := localLinearHomEvaluate Surface.sheaf M CanonicalForms A.V H
abbrev homRes {A B : Chart} (h : B.V ≤ A.V) := restrictLocalLinearHom Surface.sheaf M CanonicalForms (homOfLE h).op

def readPole (A : Chart) (H : localHom M A.V) : poles A :=
  (frame A).toLinearMap.comp ((eval A H).comp (D.atChart A).symm.toLinearMap)

theorem read_app (A : Chart) (H : localHom M A.V) (s : Γ(M,A.V)) :
    readPole D A H (D.atChart A s) = frame A (eval A H s) :=
  congrArg (fun y => frame A (eval A H y)) ((D.atChart A).symm_apply_apply s)

private theorem degree_sum {A B : Chart} (h : B.V ≤ A.V) :
    coefficient 4 h * coefficient 3 h = coefficient 7 h :=
  (congrArg Units.val (pow_add (transitionUnit A.i B.i B.V (h.trans A.within) B.within) 4 3)).symm

theorem read_res {A B : Chart} (h : B.V ≤ A.V) (H : localHom M A.V) :
    readPole D B (homRes h H) = poleRes 7 h (readPole D A H) := by
  apply restrictPole_ext A.i B.i A.V A.within h B.within
  intro x
  obtain ⟨s,rfl⟩ := (D.atChart A).surjective x
  calc
    _ = readPole D B (homRes h H) (coefficient 4 h • D.atChart B (moduleRes M h s)) :=
      congrArg (readPole D B _) (D.restrict h s)
    _ = coefficient 4 h * frame B (moduleRes CanonicalForms h (eval A H s)) := by
      rw [map_smul,read_app]
      exact congrArg (fun y => coefficient 4 h * frame B y)
        (localLinearHomEvaluate_restrict Surface.sheaf M CanonicalForms (homOfLE h) H s)
    _ = coefficient 7 h * resMap A.V h (frame A (eval A H s)) := by rw [frame_res,←mul_assoc,degree_sum]
    _ = _ := (congrArg (fun y : scalar A => coefficient 7 h * resMap A.V h y) (read_app D A H s).symm).trans
      (poleRes_image 7 h _ _).symm

abbrev subChart (A : Chart) (V : Over A.V) : Chart := ⟨V.left,A.i,V.hom.le.trans A.within⟩
private theorem same_coefficient {A B : Chart} (h : B.V ≤ A.V) (hi : A.i=B.i) (n : ℕ) : coefficient n h = 1 := by
  rcases A with ⟨V,i,hiA⟩
  rcases B with ⟨W,j,hjB⟩
  dsimp only at hi
  subst j
  change (transitionUnit i i W _ _ ^ n).val = 1
  rw [transitionUnit_self,one_pow,Units.val_one]

private def localMap (A : Chart) (v : poles A) (V : Over A.V) :
    Γ(M,V.left) →ₗ[Γ(Surface,V.left)] Γ((show Surface.Modules from CanonicalForms),V.left) :=
  let B := subChart A V
  (frame B).symm.toLinearMap.comp ((poleRes 7 (A := A) (B := B) V.hom.le v).comp (D.atChart B).toLinearMap)

private theorem localMap_natural (A : Chart) (v : poles A) {V W : Over A.V} (f : W ⟶ V) (s : Γ(M,V.left)) :
    localMap D A v W (moduleRes M f.left.le s) = moduleRes CanonicalForms f.left.le (localMap D A v V s) := by
  let B := subChart A V
  let C := subChart A W
  let h : C.V ≤ B.V := f.left.le
  apply (frame C).injective
  have d := D.restrict (A := B) (B := C) h s
  rw [same_coefficient h rfl 4,one_smul] at d
  let w := poleRes 7 (A := A) (B := B) V.hom.le v
  have cw := poleRes_comp 7 (A := A) (B := B) (C := C) V.hom.le h v
  calc
    _ = poleRes 7 (A := A) (B := C) W.hom.le v (D.atChart C (moduleRes M h s)) := (frame C).apply_symm_apply _
    _ = poleRes 7 h w (moved h (D.atChart B s)) :=
      (congrArg (poleRes 7 (A := A) (B := C) W.hom.le v) d.symm).trans
        (LinearMap.congr_fun cw.symm _)
    _ = resMap B.V h (w (D.atChart B s)) := by
      rw [poleRes_image]
      change coefficient 7 h * _ = _
      rw [same_coefficient h rfl 7,one_mul]
      rfl
    _ = _ := by
      rw [frame_res (A := B) (B := C) h,same_coefficient h rfl 3,one_mul]
      exact congrArg (resMap B.V h) ((frame B).apply_symm_apply _).symm

def lift (A : Chart) (v : poles A) : localHom M A.V :=
  ⟨{ app V := AddCommGrpCat.ofHom (localMap D A v V.unop).toAddMonoidHom
     naturality {V W} f := by
       apply ConcreteCategory.hom_ext
       intro s
       exact localMap_natural D A v f.unop s },
    fun V r s => (localMap D A v V).map_smul (show Γ(Surface,V.left) from r) s⟩

theorem read_lift (A : Chart) (v : poles A) : readPole D A (lift D A v) = v := by
  ext x
  obtain ⟨s,rfl⟩ := (D.atChart A).surjective x
  rw [read_app]
  exact ((frame A).apply_symm_apply _).trans (LinearMap.congr_fun (poleRes_self 7 v) _)

theorem lift_read (A : Chart) (H : localHom M A.V) : lift D A (readPole D A H) = H := by
  apply localLinearHom_ext
  intro V s
  let B := subChart A V
  have eq := read_res D (A := A) (B := B) V.hom.le H
  apply (frame B).injective
  refine ((frame B).apply_symm_apply _).trans ((LinearMap.congr_fun eq.symm (D.atChart B s)).trans ?_)
  refine (read_app D B _ s).trans (congrArg (frame B) ?_)
  exact ConcreteCategory.congr_hom (presheafHom_map_app_op_mk_id (F := M.val.presheaf)
    (G := CanonicalForms.val.presheaf) V.hom H.val) s

def coord (A : Chart) : localHom M A.V ≃+ poles A where
  toFun := readPole D A
  invFun := lift D A
  left_inv := lift_read D A
  right_inv := read_lift D A
  map_add' H K := by
    ext x
    exact (frame A).map_add _ _

def model : Model (poleGroups 7) (poleSheaf M) where
  coord := coord D
  natural h s := read_res D h s

def poleIso : (sequence 7).X₂ ≅ poleSheaf M := CycleQ2PencilMarkedOrbitDivisorLine.modelIso (model D)

end CycleQ2PencilMarkedPoleSheaf
#print axioms CycleQ2PencilMarkedPoleSheaf.poleIso
