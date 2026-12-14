import Proposal.GeometricCartierCechCup
import Proposal.GeometricRelativeRowSpecialization
import Proposal.GeometricRelativeCartierFamily
import Proposal.GeometricTwistedSheaf
import Proposal.GeometricIncidenceSexticModel
import Proposal.GeometricLiteralIncidenceCylinderMap
import Proposal.GeometricRelativeGradientRow
import Proposal.GeometricFirstOrderSurface

/-!
# Specialization of the projective Cartier class

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Coefficient specialization of the logarithmic cup and its second Čech class.
-/
noncomputable section
namespace CycleQ2CartierCechSpecialization
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2RelativeRowSpecialization (onRow onRow_differential)

variable {R L : Type} [CommRing R] [CommRing L] (a : R →+* L)
    {Y X : Scheme} {s : Y ⟶ Spec (CommRingCat.of L)} {b : X ⟶ Spec (CommRingCat.of R)}
    {f : Y ⟶ X} (hf : f ≫ b = s ≫ Spec.map (CommRingCat.ofHom a)) {n : ℕ} (U : Fin n → X.Opens)

def onPreimage (q : ℕ) : cechObj b U 3 q →+ cechObj s (fun i => f ⁻¹ᵁ U i) 3 q :=
  onRow a s b hf _ U id (fun _ => le_rfl) 3 q

theorem onPreimage_differential (q : ℕ) (x : cechObj b U 3 q) :
    cechDiff s _ 3 q (onPreimage a hf U q x) = onPreimage a hf U (q+1) (cechDiff b U 3 q x) :=
  onRow_differential a s b hf _ U id (fun _ => le_rfl) 3 q x
open CycleQ2SegreCech (unitDlog)
open CycleQ2ColumnCartierFaces (embedOne)
open CycleQ2RelativeRowSpecialization (changeForms)
open CycleQ2MarkedRelativeResidue.OverRing (relative)

theorem map_equationDifferential {B C : Type} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    (g : B →ₐ[R] C) (z : B) :
    deRhamMap g 1 (embedOne (KaehlerDifferential.D R B z)) = embedOne (KaehlerDifferential.D R C (g z)) := by
  apply Subtype.ext
  exact (deRhamAlgMap_ι g _).trans (congrArg (ExteriorAlgebra.ι C) (kaehlerMap_D g z))

private theorem logWedge_map {B C : Type} [CommRing B] [CommRing C] [Algebra R B]
    [Algebra R L] [Algebra L C] [Algebra R C] [IsScalarTower R L C]
    (g : B →ₐ[R] C) (z : Bˣ) (e : deRhamModule R B 2) :
    relative R L 3 (deRhamMap g 3 (deRhamWedge R B 1 2 (embedOne (unitDlog R z)) e)) =
      deRhamWedge L C 1 2 (embedOne (unitDlog L (Units.map g.toMonoidHom z)))
        (relative R L 2 (deRhamMap g 2 e)) := by
  rw [deRhamMap_wedge g 1 2]
  apply Subtype.ext
  simp only [relative, exteriorPower.coe_map, deRhamWedge_coe, map_mul]
  congr 1
  simp [embedOne, unitDlog, Algebra.smul_def, deRhamAlgMap_algebraMap, deRhamAlgMap_ι, kaehlerMap_D]

private theorem change_logWedge {W : Y.Opens} {B : Type} [CommRing B] [Algebra R B]
    (g : B →ₐ[R] Sec (s ≫ Spec.map (CommRingCat.ofHom a)) W) (z : Bˣ) (e : deRhamModule R B 2) :
    changeForms a s W 3 (deRhamMap g 3 (deRhamWedge R B 1 2 (embedOne (unitDlog R z)) e)) =
      deRhamWedge L (Sec s W) 1 2 (embedOne (unitDlog L ((Units.map g.toMonoidHom z : (Sec s W)ˣ))))
        (changeForms a s W 2 (deRhamMap g 2 e)) := by
  let : Algebra L (Sec s W) := Sec.algebra s W
  let : Algebra R L := a.toAlgebra
  let : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let : IsScalarTower R L (Sec s W) :=
    IsScalarTower.of_algebraMap_eq' (CycleQ2RelativeCoefficientQuotient.section_scalars a s W)
  exact logWedge_map (C := Sec s W) g z e

/-- The first slot of a Cartier numerator specializes to the differential
of the specialized equation. This also applies when that equation vanishes. -/
theorem change_equationWedge {W : Y.Opens} {B : Type} [CommRing B] [Algebra R B]
    (g : B →ₐ[R] Sec (s ≫ Spec.map (CommRingCat.ofHom a)) W) (z : B) (e : deRhamModule R B 2) :
    changeForms a s W 3 (deRhamMap g 3 (deRhamWedge R B 1 2 (embedOne (KaehlerDifferential.D R B z)) e)) =
      deRhamWedge L (Sec s W) 1 2 (embedOne (KaehlerDifferential.D L (Sec s W) (g z)))
        (changeForms a s W 2 (deRhamMap g 2 e)) := by
  let : Algebra L (Sec s W) := Sec.algebra s W
  let : Algebra R L := a.toAlgebra
  let : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let : IsScalarTower R L (Sec s W) :=
    IsScalarTower.of_algebraMap_eq' (CycleQ2RelativeCoefficientQuotient.section_scalars a s W)
  change relative R L 3 _ = deRhamWedge L _ 1 2 _ (relative R L 2 _)
  rw [deRhamMap_wedge g 1 2, map_equationDifferential]
  apply Subtype.ext
  simp only [relative, exteriorPower.coe_map, deRhamWedge_coe, map_mul]
  congr 1
  change ExteriorAlgebra.map (KaehlerDifferential.map R L (Sec s W) (Sec s W))
    (ExteriorAlgebra.ι (Sec s W) (KaehlerDifferential.D R (Sec s W) (g z))) = _
  rw [ExteriorAlgebra.map_apply_ι, KaehlerDifferential.map_D]
  simp [embedOne]

def restrictedUnit (z : ∀ i j : Fin n, ∀ {V : X.Opens}, V ≤ U i → V ≤ U j → (Sec b V)ˣ)
    (α : Fin 3 → Fin n) : (Sec s (opensInter (fun i => f ⁻¹ᵁ U i) α))ˣ :=
  Units.map (CycleQ2RelativeHodgePullback.preimageSections hf U α).toMonoidHom
    (z (α 1) (α 2) (opensInter_le U α 1) (opensInter_le U α 2))

/-- Restrict local Cartier equations to the same triple as the transition unit. -/
def restrictedEquation
    (g : ∀ i : Fin n, ∀ {V : X.Opens}, V ≤ U i → Sec b V) (α : Fin 3 → Fin n) (k : Fin 3) :
    Sec s (opensInter (fun i => f ⁻¹ᵁ U i) α) :=
  CycleQ2RelativeHodgePullback.preimageSections hf U α (g (α k) (opensInter_le U α k))

theorem restrictedEquation_change (g : ∀ i : Fin n, ∀ {V : X.Opens}, V ≤ U i → Sec b V)
    (z : ∀ i j : Fin n, ∀ {V : X.Opens}, V ≤ U i → V ≤ U j → (Sec b V)ˣ)
    (hg : ∀ i j {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j), g i hi = (z i j hi hj).val * g j hj)
    (α : Fin 3 → Fin n) :
    restrictedEquation a hf U g α 1 =
      (restrictedUnit a hf U z α).val * restrictedEquation a hf U g α 2 := by
  let φ := CycleQ2RelativeHodgePullback.preimageSections hf U α
  let hi := opensInter_le U α 1
  let hj := opensInter_le U α 2
  exact (congrArg φ (hg (α 1) (α 2) hi hj)).trans (map_mul φ _ _)

def restrictedEdge (c : cechObj b U 2 1) (α : Fin 3 → Fin n) :
    deRhamSec s (opensInter (fun i => f ⁻¹ᵁ U i) α) 2 :=
  changeForms a s _ 2 (deRhamMap (CycleQ2RelativeHodgePullback.preimageSections hf U α) 2
    (CycleQ2CartierCechCup.edge b U c (α 0) (α 1) (opensInter_le U α 0) (opensInter_le U α 1)))

def restrictedCup (c : cechObj b U 2 1)
    (z : ∀ i j : Fin n, ∀ {V : X.Opens}, V ≤ U i → V ≤ U j → (Sec b V)ˣ) :
    cechObj s (fun i => f ⁻¹ᵁ U i) 3 2 := fun α =>
  deRhamWedge L _ 1 2 (embedOne (unitDlog L (restrictedUnit a hf U z α))) (restrictedEdge a hf U c α)

theorem onPreimage_faces (c : cechObj b U 2 1)
    (z : ∀ i j : Fin n, ∀ {V : X.Opens}, V ≤ U i → V ≤ U j → (Sec b V)ˣ) :
    onPreimage a hf U 2 (CycleQ2CartierCechCup.faces b U c z) = restrictedCup a hf U c z := by
  funext α
  exact change_logWedge a (CycleQ2RelativeHodgePullback.preimageSections hf U α) _ _

private def onCycles : (cechCohomComplex b U 3).cycles 2 →+ (cechCohomComplex s (fun i => f ⁻¹ᵁ U i) 3).cycles 2 where
  toFun z := ⟨onPreimage a hf U 2 z.val, (onPreimage_differential a hf U 2 z.val).trans
    ((congrArg (onPreimage a hf U 3) z.property).trans (map_zero _))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def onH : (cechCohomComplex b U 3).H 2 →+ (cechCohomComplex s (fun i => f ⁻¹ᵁ U i) 3).H 2 :=
  QuotientAddGroup.map _ _ (onCycles a hf U) (by
    intro z hz
    obtain ⟨x,hx⟩ := ((cechCohomComplex b U 3).mem_boundaries_succ_iff 1 z.val).mp hz
    exact ((cechCohomComplex s (fun i => f ⁻¹ᵁ U i) 3).mem_boundaries_succ_iff 1 _).mpr ⟨onPreimage a hf U 1 x,
      (onPreimage_differential a hf U 1 x).trans (congrArg (onPreimage a hf U 2) hx)⟩)

theorem onH_mk (x : cechObj b U 3 2) (hx : cechDiff b U 3 2 x = 0)
    (y : cechObj s (fun i => f ⁻¹ᵁ U i) 3 2) (hy : cechDiff s _ 3 2 y = 0)
    (e : onPreimage a hf U 2 x = y) : onH a hf U ((cechCohomComplex b U 3).mkH 2 x hx) = (cechCohomComplex s (fun i => f ⁻¹ᵁ U i) 3).mkH 2 y hy := by
  subst y
  rfl

end CycleQ2CartierCechSpecialization
end

/-! Projective change of generator for the original incidence divisor.
-/

noncomputable section
namespace CycleQ2ProjectiveCartierTransitions
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open CycleQ2IncidenceUniversalChart CycleQ2IncidenceImageLine CycleQ2GeometricIncidenceProj
  CycleQ2UniversalCurveCartier CycleQ2RelativeConstantSection CycleQ2RelativeConstantCurve
  CycleQ2IncidenceGenericPointSemantics CycleQ2IncidenceEtaleParameter CycleQ2IncidenceBasepointOpen
  CycleQ2EtaleIncidenceCurve
open CycleQ2SegreCech (Chart)
open CycleQ2GeometricProjectiveCurve.Twisted (res res_comp)

variable {S : Type} [CommRing S] [Algebra ℂ S] (y : ParameterIndex → S)
local instance : CommRing (PointSurface y) := inferInstance

def normalized (p : Chart) (z : PointSurface y) (hz : z ∈ surfaceGrade y 14)
    {W : (surface y).Opens} (hp : W ≤ relativePivotOpen y p) : Γ(surface y, W) :=
  res (surface y).sheaf hp (Proj.awayToSection (surfaceGrade y) (basePivot y p)
    (Away.mk _ (relativePivot_homogeneous y p) 1 z (by simpa only [one_smul] using hz)))

abbrev ratio (p q : Chart) {W : (surface y).Opens} (hp : W ≤ relativePivotOpen y p) :=
  normalized y p (basePivot y (p.1, q.2)) (relativePivot_homogeneous y _) hp

private abbrev den (p : Chart) {W : (surface y).Opens} (hp : W ≤ relativePivotOpen y p) (x : W) :
    x.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨basePivot y p, hp x.property⟩

private theorem value (p : Chart) (z : PointSurface y) (hz : z ∈ surfaceGrade y 14)
    {W : (surface y).Opens} (hp : W ≤ relativePivotOpen y p) (x : W) :
    ((normalized y p z hz hp).val x).val = Localization.mk z (den y p hp x ^ 1) := rfl

theorem ratio_self (p : Chart) {W : (surface y).Opens} (hp : W ≤ relativePivotOpen y p) :
    ratio y p p hp = 1 := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  change ((normalized y p _ _ hp).val x).val = (1 : HomogeneousLocalization _ _).val
  rw [value, pow_one, HomogeneousLocalization.val_one]
  exact Localization.mk_self (den y p hp x)

variable (hM : CycleQ2SegreLocal.cofactors (curveMatrix (pointMap y)) = 0)

include hM in
private theorem minor (i j k l : Fin 3) :
    basePivot y (i,j) * basePivot y (k,l) = basePivot y (i,l) * basePivot y (k,j) :=
  CycleQ2SegreLocal.minors_of_cofactors_zero _ hM i j k l

private theorem multiply (p q : Chart) (a b c : PointSurface y)
    (ha : a ∈ surfaceGrade y 14) (hb : b ∈ surfaceGrade y 14) (hc : c ∈ surfaceGrade y 14)
    (e : a * b = c * basePivot y q) {W : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) (hq : W ≤ relativePivotOpen y q) :
    normalized y p a ha hp * normalized y q b hb hq = normalized y p c hc hp := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  change (((normalized y p a ha hp).val x) * ((normalized y q b hb hq).val x)).val =
    ((normalized y p c hc hp).val x).val
  rw [HomogeneousLocalization.val_mul, value, value, value, pow_one, pow_one,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, den]
  rw [e]
  ring

include hM in
theorem ratio_comp (p q r : Chart) {W : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) (hq : W ≤ relativePivotOpen y q) :
    ratio y p q hp * ratio y q r hq = ratio y p r hp :=
  multiply y p q _ _ _ _ _ _ (minor y hM p.1 q.2 q.1 r.2) hp hq

def unit (p q : Chart) {W : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) (hq : W ≤ relativePivotOpen y q) : Γ(surface y,W)ˣ where
  val := ratio y p q hp
  inv := ratio y q p hq
  val_inv := (ratio_comp y hM p q p hp hq).trans (ratio_self y p hp)
  inv_val := (ratio_comp y hM q p q hq hp).trans (ratio_self y q hq)

theorem unit_comp (p q r : Chart) {W : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) (hq : W ≤ relativePivotOpen y q) (hr : W ≤ relativePivotOpen y r) :
    unit y hM p q hp hq * unit y hM q r hq hr = unit y hM p r hp hr :=
  Units.ext (ratio_comp y hM p q r hp hq)

theorem unit_restrict (p q : Chart) {W V : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) (hq : W ≤ relativePivotOpen y q) (h : V ≤ W) :
    Units.map (res (surface y).sheaf h).toMonoidHom (unit y hM p q hp hq) =
      unit y hM p q (h.trans hp) (h.trans hq) :=
  Units.ext (res_comp _ _ _ _)

def equationOn (t : Fin 3 → ℂ) (p : Chart) {W : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) : Γ(surface y,W) :=
  res (surface y).sheaf hp (relativeEquationSection y t p)

theorem equation_change (t : Fin 3 → ℂ) (p q : Chart) {W : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) (hq : W ≤ relativePivotOpen y q) :
    equationOn y t p hp = (unit y hM p q hp hq : Γ(surface y,W)) * equationOn y t q hq := by
  apply Eq.symm
  refine multiply y p q (basePivot y (p.1,q.2)) (relativeEquation y t q.1)
    (relativeEquation y t p.1) (relativePivot_homogeneous y _) (relativeEquation_homogeneous y t _)
    (relativeEquation_homogeneous y t _) ?_ hp hq
  simp only [relativeEquation_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (minor y hM p.1 q.2 q.1 j)

theorem incidence_minors : CycleQ2SegreLocal.cofactors (curveMatrix (pointMap incidencePoint)) = 0 :=
  curveMatrix_cofactors incidencePoint original_incidence_equations leading_unit

theorem cover : (⨆ p : Chart, relativePivotOpen incidencePoint p) = ⊤ :=
  CycleQ2RelativeSectionIdeal.relativePivotOpen_cover incidencePoint basepoint_unit

end CycleQ2ProjectiveCartierTransitions
end

/-! The first native column cupped with the actual Cartier units on the
intersection of the projective gradient and divisor atlases.
-/

noncomputable section
namespace CycleQ2ProjectiveColumnFaces
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceImageLine CycleQ2GeometricIncidenceProj
  CycleQ2GeometricHodgeThreefoldIncidence CycleQ2IncidenceFamilyContainment
  CycleQ2IncidenceTimeCurve CycleQ2LiteralIncidenceCylinderMap CycleQ2RelativeConstantCurve
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2RelativeColumn (patch row)
open CycleQ2SegreCech (Chart unitDlog unitDlog_mul)
open CycleQ2ColumnCartierFaces (embedOne)
open CycleQ2ProjectiveCartierTransitions (incidence_minors)

abbrev φ := sexticEval universalPoint
abbrev T := surface incidencePoint

def ambient : T ⟶ threefold φ :=
  surfaceToThreefold incidencePoint ≫
    CycleQ2ThreefoldCoefficientMap.morphism sexticToParameter universalPoint incidencePoint
      universal_to_incidence ≫ (nativeIso universalPoint).inv

def base := ambient ≫ toBase φ

abbrev N := Fintype.card (Fin 16 × Chart)
def index : Fin N ≃ Fin 16 × Chart := (Fintype.equivFin _).symm
abbrev grad (i : Fin N) := (index i).1
abbrev pivot (i : Fin N) := (index i).2
def atlas (i : Fin N) : T.Opens := (ambient ⁻¹ᵁ patch φ (grad i)) ⊓ relativePivotOpen incidencePoint (pivot i)

private theorem union_refinement {X : Scheme} {ι κ ν : Type} (e : ν ≃ ι × κ)
    (U : ι → X.Opens) (V : κ → X.Opens) (hV : iSup V = ⊤) :
    (⨆ i, U (e i).1 ⊓ V (e i).2) = iSup U := by
  apply le_antisymm
  · exact iSup_le fun i => inf_le_left.trans (le_iSup U (e i).1)
  · refine iSup_le fun j => ?_
    conv_lhs => rw [← inf_top_eq (U j), ← hV, inf_iSup_eq]
    apply iSup_le
    intro p
    have h := le_iSup (fun i : ν => U (e i).1 ⊓ V (e i).2) (e.symm (j,p))
    simpa only [Equiv.apply_symm_apply] using h

theorem atlas_union : (⨆ i, atlas i) = ⨆ j, ambient ⁻¹ᵁ patch φ j :=
  union_refinement index (fun j => ambient ⁻¹ᵁ patch φ j) (relativePivotOpen incidencePoint)
    CycleQ2ProjectiveCartierTransitions.cover

private theorem atlas_le (i : Fin N) : atlas i ≤ ambient ⁻¹ᵁ patch φ (grad i) := inf_le_left

/-- Each projective Cartier chart lies in the gradient chart used by its column. -/
theorem atlas_le_gradient (i : Fin N) : atlas i ≤ ambient ⁻¹ᵁ patch φ (grad i) := atlas_le i

def column : cechObj base atlas 2 1 :=
  CycleQ2RelativeHodgePullback.pull (f := ambient) rfl atlas (patch φ) grad
    atlas_le 2 1 (row φ 0)

theorem column_closed : cechDiff base atlas 2 1 column = 0 := by
  exact (CycleQ2RelativeHodgePullback.differential (f := ambient) (s := base) rfl atlas
    (patch φ) grad atlas_le 2 1 (row φ 0)).trans (by rw [CycleQ2RelativeColumn.closed, map_zero])

def u (i j : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j) : (Sec base W)ˣ :=
  CycleQ2ProjectiveCartierTransitions.unit incidencePoint incidence_minors (pivot i) (pivot j)
    (hi.trans inf_le_right) (hj.trans inf_le_right)

private theorem u_comp (i j k : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j)
    (hk : W ≤ atlas k) : u i j hi hj * u j k hj hk = u i k hi hk :=
  CycleQ2ProjectiveCartierTransitions.unit_comp _ _ _ _ _ _ _ _

private theorem u_restrict (i j : Fin N) {W V : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j)
    (h : V ≤ W) : Units.map (secRes base h).toMonoidHom (u i j hi hj) = u i j (h.trans hi) (h.trans hj) :=
  CycleQ2ProjectiveCartierTransitions.unit_restrict _ _ _ _ _ _ _

def faces : cechObj base atlas 3 2 := CycleQ2CartierCechCup.faces base atlas column u

theorem closed : cechDiff base atlas 3 2 faces = 0 :=
  CycleQ2CartierCechCup.closed base atlas column column_closed u u_comp u_restrict

def cartierClass := (cechCohomComplex base atlas 3).mkH 2 faces closed

def equationOn (t : Fin 3 → ℂ) (i : Fin N) {W : T.Opens} (hi : W ≤ atlas i) : Sec base W :=
  CycleQ2ProjectiveCartierTransitions.equationOn incidencePoint t (pivot i) (hi.trans inf_le_right)

theorem equationOn_change (t : Fin 3 → ℂ) (i j : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j) :
    equationOn t i hi = (u i j hi hj : Sec base W) * equationOn t j hj :=
  CycleQ2ProjectiveCartierTransitions.equation_change incidencePoint incidence_minors t (pivot i) (pivot j)
    (hi.trans inf_le_right) (hj.trans inf_le_right)

def pole (t : Fin 3 → ℂ) (i j : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j) :
    deRhamSec base W 3 :=
  deRhamWedge CycleQ2IncidenceTimeCurve.SexticRing (Sec base W) 1 2
    (embedOne (KaehlerDifferential.D _ _ (equationOn t j hj))) (CycleQ2CartierCechCup.edge base atlas column i j hi hj)

/-- The numerator identity on every common projective open, in the frame of its final vertex. -/
theorem pole_boundary (t : Fin 3 → ℂ) (i j k : Fin N) {W : T.Opens}
    (hi : W ≤ atlas i) (hj : W ≤ atlas j) (hk : W ≤ atlas k) :
    pole t j k hj hk - pole t i k hi hk + (↑(u j k hj hk)⁻¹ : Sec base W) • pole t i j hi hj =
      equationOn t k hk • CycleQ2CartierCechCup.face base atlas column u i j k hi hj hk :=
  CycleQ2CartierCechCup.pole_boundary base atlas column column_closed u i j k hi hj hk _ _
    (CycleQ2ProjectiveCartierTransitions.equation_change incidencePoint incidence_minors t _ _ _ _)

end CycleQ2ProjectiveColumnFaces
end

/-! Pullback of the projective Cartier cocycle to the actual marked thickening.
The differential is taken over the field of constants of the marked sextic,
so the infinitesimal parameter survives until contraction.
-/
noncomputable section
namespace CycleQ2ProjectiveCartierSpecialization
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2GeometricIncidenceProj
open CycleQ2ProjectiveColumnFaces CycleQ2FirstOrderSurface CycleQ2IncidenceEtaleParameter
  CycleQ2IncidenceTimeCurve CycleQ2IncidenceFamilyContainment CycleQ2LiteralIncidenceCylinderMap
  CycleQ2GeometricHodgeThreefoldIncidence CycleQ2IncidenceFirstOrder CycleQ2LiteralIncidenceTimeCurve
open CycleQ2CartierCechSpecialization
open scoped DualNumber

def mark : CycleQ2IncidenceTimeCurve.SexticRing →+* ℂ := seedMap.comp sexticToParameter

def markedBase := firstOrderSurfaceToBase ≫ structureDual
def markedAtlas (i : Fin N) := firstOrderSurfaceToSurface ⁻¹ᵁ atlas i

theorem over_coefficients :
    firstOrderSurfaceToSurface ≫ base = markedBase ≫ Spec.map (CommRingCat.ofHom mark) := by
  have hb : base = surfaceToBase incidencePoint ≫ parameterToSextics := by
    have hi : (nativeIso universalPoint).inv ≫ CycleQ2GeometricHodgeThreefold.toBase φ =
        weightedThreefoldToBase universalPoint := by
      rw [← nativeIso_overBase, Iso.inv_hom_id_assoc]
    simp only [base, ambient, Category.assoc, hi, CycleQ2ThreefoldCoefficientMap.morphism_overBase]
    rw [← Category.assoc (surfaceToThreefold incidencePoint), surfaceToThreefold_toBase]
    rfl
  rw [hb, ← Category.assoc, firstOrderSurfaceToSurface_overBase, Category.assoc]
  change firstOrderSurfaceToBase ≫ Spec.map (CommRingCat.ofHom firstOrderMap.toRingHom) ≫
    Spec.map (CommRingCat.ofHom sexticToParameter) =
    (firstOrderSurfaceToBase ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[ε]))) ≫ _
  rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun g => firstOrderSurfaceToBase ≫ Spec.map g)
    (CommRingCat.hom_ext firstOrder_constant_sextic)

def specialize (q : ℕ) : cechObj base atlas 3 q →+ cechObj markedBase markedAtlas 3 q :=
  onPreimage (s := markedBase) (b := base) (f := firstOrderSurfaceToSurface)
    mark over_coefficients atlas q

theorem specialize_differential (q : ℕ) (x : cechObj base atlas 3 q) :
    cechDiff markedBase markedAtlas 3 q (specialize q x) = specialize (q+1) (cechDiff base atlas 3 q x) := by
  unfold specialize markedAtlas
  exact onPreimage_differential (s := markedBase) (b := base) (f := firstOrderSurfaceToSurface)
    mark over_coefficients atlas q x

/-- The marked triple is formed from the restricted Cartier unit and restricted column edge. -/
def markedFaces : cechObj markedBase markedAtlas 3 2 :=
  restrictedCup (s := markedBase) (b := base) (f := firstOrderSurfaceToSurface)
    mark over_coefficients atlas column u

theorem specialize_faces : specialize 2 faces = markedFaces := by
  unfold specialize markedFaces CycleQ2ProjectiveColumnFaces.faces
  exact onPreimage_faces (s := markedBase) (b := base) (f := firstOrderSurfaceToSurface)
    mark over_coefficients atlas column u

theorem marked_closed : cechDiff markedBase markedAtlas 3 2 markedFaces = 0 := by
  rw [← specialize_faces, specialize_differential, closed, map_zero]

def markedClass := (cechCohomComplex markedBase markedAtlas 3).mkH 2 markedFaces marked_closed

/-- Changing the global face representative by a boundary gives precisely
the restricted boundary on the pointed first-order surface. -/
theorem boundaries_specialize (x : cechObj base atlas 3 2)
    (h : ∃ b, cechDiff base atlas 3 1 b = x) :
    ∃ b, cechDiff markedBase markedAtlas 3 1 b = specialize 2 x := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨specialize 1 b, specialize_differential 1 b⟩

/-- Specialization on the quotient by all Čech coboundaries. -/
def specializeH : (cechCohomComplex base atlas 3).H 2 →+
    (cechCohomComplex markedBase markedAtlas 3).H 2 :=
  onH (s := markedBase) (b := base) (f := firstOrderSurfaceToSurface) mark over_coefficients atlas

theorem specializeH_cartierClass : specializeH cartierClass = markedClass := by
  unfold specializeH cartierClass markedClass markedAtlas
  exact onH_mk (s := markedBase) (b := base) (f := firstOrderSurfaceToSurface)
    mark over_coefficients atlas faces closed markedFaces marked_closed specialize_faces

end CycleQ2ProjectiveCartierSpecialization
end
