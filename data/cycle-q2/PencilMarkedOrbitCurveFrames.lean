import Proposal.PencilMarkedOrbitCurveTwists
import Proposal.PencilMarkedOrbitLine
import Proposal.GeometricNormalSheafComparison

/-! The two native normal frames and the two pencil frames use the same
hyperplane transition as the projective curve obtained from the surface. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitCurveFrames
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace MvPolynomial HomogeneousLocalization
  CycleQ2PencilMarkedOrbitCurveTwists CycleQ2PencilMarkedOrbitCurveKernel CycleQ2SeedProjectiveImageCocycle
  CycleQ2GeometricSurfaceCurveCharts CycleQ2GeometricProjectiveCurve CycleQ2SeedTrace
  CycleQ2NormalConnecting CycleQ2GeometricSeedNormalIdeals CycleQ2CartierSurfaceGrading
  CycleQ2SurfaceCoordinateSections CycleQ2HodgeAtlasLine CycleQ2GeometricCanonicalGluing
  CycleQ2NormalTransitionBinding
open CycleQ2GeometricProjectiveAffine (firstProjectivePatch_le_firstCoordinate secondProjectivePatch_le_secondCoordinate)

theorem U_eq (j : Fin 3) : U j = coordinateProjectivePatch 57 1 j.succ := coordinateCurvePreimage 57 1 j.succ

abbrev curveRatio (j i : Fin 3) := CycleQ2GeometricDehomogenizedCharts.homogeneousFraction 57 1 j.succ
  1 (X i.succ) (isHomogeneous_X ℂ i.succ)
abbrev ratioSection (j i : Fin 3) := Proj.awayToSection (curveGrade 57 1) (curveMap 57 1 (X j.succ)) (curveRatio j i)

private theorem full_ratio (j i : Fin 3) :
    coordinateSectionMap 57 1 j.succ (polynomialSection j (Patch j) le_rfl (X i.succ.castSucc)) = ratioSection j i := by
  have hp : (X i.succ.castSucc : WeightedPoly).IsWeightedHomogeneous weight 1 := by
    simpa only [CycleQ2GeometricSurfaceDehomogenizedCharts.weight_castSucc] using
      isWeightedHomogeneous_X ℂ weight i.succ.castSucc
  let f := CycleQ2GeometricSurfaceDehomogenizedCharts.homogeneousFraction 57 1 j.succ 1 (X i.succ.castSucc) hp
  have he := coordinatePolynomialSection_fraction 57 1 j.succ (Patch j) le_rfl 1 _ hp
  have h : polynomialSection j (Patch j) le_rfl (X i.succ.castSucc) =
      Proj.awayToSection (surfaceGrade 57 1) (CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1 (X j.succ.castSucc)) f :=
    he.trans (ConcreteCategory.congr_hom (Surface.presheaf.map_id _) _)
  have e : coordinateCurveMap 57 1 j.succ f = curveRatio j i := by
    have hs : substitute (X i.succ.castSucc) = X i.succ := by
      fin_cases i <;> simp [substitute]
    exact (coordinateCurveMap_homogeneousFraction 57 1 j.succ 1 _ hp).trans (by simp only [hs])
  exact (congrArg (coordinateSectionMap 57 1 j.succ) h).trans
    ((coordinateSectionMap_awayToSection 57 1 j.succ f).trans (congrArg (Proj.awayToSection _ _) e))

theorem unit_section (i j : Fin 3) (W : C₀.Opens) (a : W ≤ U i) (b : W ≤ U j) :
    (unit i j W a b : Γ(C₀,W)) = C₀.presheaf.map (homOfLE (b.trans (U_eq j).le)).op (ratioSection j i) := by
  let V := Patch i ⊓ Patch j
  let P := polynomialSection j (Patch j) le_rfl (X i.succ.castSucc)
  have c : W ≤ original ⁻¹ᵁ V := le_inf a b
  have hV := polynomialSection_restrict j (Patch j) V inf_le_right le_rfl (X i.succ.castSucc)
  change pull c (polynomialSection j V inf_le_right (X i.succ.castSucc)) = _
  exact (congrArg (pull c) hV.symm).trans
    ((ConcreteCategory.congr_hom (original.map_appLE c (homOfLE (show V ≤ Patch j from inf_le_right)).op) P).trans
      ((ConcreteCategory.congr_hom (original.appLE_map (U_eq j).ge (homOfLE (b.trans (U_eq j).le)).op) P).symm.trans
        (congrArg (C₀.presheaf.map (homOfLE (b.trans (U_eq j).le)).op) (full_ratio j i))))

open CycleQ2PencilMarkedOrbitOverlap in
theorem pencil_transition :
    unit 2 0 both (CycleQ2PencilMarkedOrbitLine.rr.trans (U_eq 2).ge) (CycleQ2PencilMarkedOrbitLine.ell.trans (U_eq 0).ge) =
      Units.map CycleQ2PencilMarkedOrbitLine.overlapIso.hom.hom.toMonoidHom transition := by
  apply Units.ext
  rw [unit_section]
  let a : Away G x := curveRatio 0 2
  have h := congrArg (fun f => f a) (Proj.awayMap_awayToSection G hy (show z = x*y from rfl)).symm
  refine h.trans (congrArg CycleQ2PencilMarkedOrbitLine.overlapIso.hom ?_)
  apply HomogeneousLocalization.val_injective
  have hu := frameCoordinate_isUnit 57 1 z x y rfl
  apply hu.mul_right_cancel
  change (r₁ a).val * A x = (ratio 3).val * A x
  rw [ratioY]
  have ha : a.val * algebraMap R (Localization.Away x) x = algebraMap R (Localization.Away x) y := by
    change (Away.mk G hx 1 y _).val * _ = _
    rw [Away.val_mk,Localization.mk_eq_mk']
    simpa only [map_pow,pow_one] using (IsLocalization.mk'_spec (Localization.Away x) y (⟨x ^ 1,1,rfl⟩ : Submonoid.powers x))
  simpa only [map_mul,awayRestriction_base,awayRestriction_val] using
    congrArg (awayRestriction 57 1 x y z rfl) ha

theorem quartic_transition :
    let W := overlapProjectivePatch 57 1
    let a : W ≤ U 1 := ((overlapProjectivePatch_eq 57 1).le.trans inf_le_right).trans
      ((secondProjectivePatch_le_secondCoordinate 57 1).trans (U_eq 1).ge)
    let b : W ≤ U 0 := ((overlapProjectivePatch_eq 57 1).le.trans inf_le_left).trans
      ((firstProjectivePatch_le_firstCoordinate 57 1).trans (U_eq 0).ge)
    unit 1 0 W a b = projectiveTransitionUnit 57 1 := by
  dsimp only
  apply Units.ext
  rw [unit_section]
  have e : ratioSection 0 1 = firstCurveRatioSection 57 1 := by
    unfold firstCurveRatioSection
    rw [CycleQ2GeometricProjectiveOverlap.coordinateRatio_eq_awayMk]
    rfl
  rw [e]
  exact firstCurveRatio_restrict_quartic 57 1

def localFrame (d : ℤ) (i : Fin 3) {V : C₀.Opens} (hV : V ≤ U i) :
    LocalFrame C₀.sheaf (line (twist d)) V where
  app W h := frameAt d i W (h.trans hV)
  naturality h b s := (coordinate_restrict (twist d) i (b.trans hV) h s).symm

def twoFrameIso (d : ℤ) (i j : Fin 3) {L R W : C₀.Opens} (h : W = L ⊓ R)
    (cover : L ⊔ R = ⊤) (a : L ≤ U i) (b : R ≤ U j) (t : Γ(C₀,W)ˣ)
    (ht : unit j i W ((h.le.trans inf_le_right).trans b) ((h.le.trans inf_le_left).trans a) ^ d = t) :
    line (twist d) ≅ TwistedModule.moduleSheaf C₀.sheaf L R W h t := by
  apply canonicalIsoOfOverlap C₀.sheaf L R W h t (line (twist d)) (localFrame d i a) (localFrame d j b) cover
  let ei := frameAt d i W ((h.le.trans inf_le_left).trans a)
  let ej := frameAt d j W ((h.le.trans inf_le_right).trans b)
  change ej.symm 1 = t.val • ei.symm 1
  apply ei.injective
  have eq := coordinate_transition (twist d) i j W ((h.le.trans inf_le_left).trans a) ((h.le.trans inf_le_right).trans b) (ej.symm 1)
  change ei (ej.symm 1) = (unit j i W _ _ ^ d).val * ej (ej.symm 1) at eq
  rw [ht,ej.apply_symm_apply,mul_one] at eq
  exact eq.trans ((ei.map_smul t.val (ei.symm 1)).trans
    ((congrArg (t.val • ·) (ei.apply_symm_apply 1)).trans (mul_one _))).symm

open CycleQ2PencilMarkedOrbitOverlap in
def pencilIso (d : ℕ) : lineSheaf (d : ℤ) ≅ CycleQ2PencilMarkedOrbitLine.F d := by
  let t := CycleQ2PencilMarkedOrbitLine.unit d
  have ht : unit 2 0 both (CycleQ2PencilMarkedOrbitLine.rr.trans (U_eq 2).ge)
      (CycleQ2PencilMarkedOrbitLine.ell.trans (U_eq 0).ge) ^ (d : ℤ) = t := by
    rw [zpow_natCast,pencil_transition]
    exact (map_pow _ _ d).symm
  let e := twoFrameIso (d : ℤ) 0 2 both_eq cover (U_eq 0).ge (U_eq 2).ge t ht
  exact (SheafOfModules.toSheaf _).mapIso e ≪≫ eqToIso (TwistedModule.moduleSheaf_toSheaf _ _ _ _ _ _)

open CycleQ2GeometricProjectiveNormalClass in
def negativeIso : line (twist (-2)) ≅ normalModuleSheaf 57 1 := by
  let a := (firstProjectivePatch_le_firstCoordinate 57 1).trans (U_eq 0).ge
  let b := (secondProjectivePatch_le_secondCoordinate 57 1).trans (U_eq 1).ge
  apply twoFrameIso (-2) 0 1 (overlapProjectivePatch_eq 57 1) (projective_twoOpen_cover 57 1 (by norm_num)) a b
  rw [quartic_transition]
  exact zpow_negSucc _ 1 |>.trans (inv_pow _ _).symm

end CycleQ2PencilMarkedOrbitCurveFrames
#print axioms CycleQ2PencilMarkedOrbitCurveFrames.pencil_transition
#print axioms CycleQ2PencilMarkedOrbitCurveFrames.quartic_transition
#print axioms CycleQ2PencilMarkedOrbitCurveFrames.negativeIso
#print axioms CycleQ2PencilMarkedOrbitCurveFrames.pencilIso
