import Proposal.GeometricMarkedGradientOpens
import Proposal.GeometricMarkedPivotComparison
import Proposal.GeometricMarkedHodgeGauge
import Proposal.GeometricOrdinaryExteriorSections
import Proposal.GeometricLiteralThreefoldOrbitCech
import Proposal.GeometricFiniteCechHOneRefinement
import Proposal.GeometricFiniteCechOneAdditivity

/-!
# The marked double-pole test class on the gradient cover

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Comparison of marked lifts on the gradient opens.
-/
noncomputable section
namespace CycleQ2MarkedHomogeneousLifts
open MvPolynomial CycleQ2MarkedNormalRegularity CycleQ2GeometricIncidenceProj CycleQ2LiteralAbelJacobiEquations
open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer CycleQ2IncidenceDehomogenizedChart
open CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference CycleQ2WeightedCechEdges
open CycleQ2IncidenceChartDerivatives
open HodgeComputer.CechDeRham AlgebraicGeometry CategoryTheory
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

end

/-! The oriented homogeneous double-pole edges on the marked gradient cover represent the native class in H¹ of two-forms.
-/
noncomputable section
namespace CycleQ2MarkedGradientCover
open CategoryTheory Opposite AlgebraicGeometry MvPolynomial
open CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts CycleQ2LiteralAbelJacobiContraction
open CycleQ2MarkedHomogeneousLifts CycleQ2MarkedPivotAlgebra CycleQ2LiteralThreefoldTestEdges
open CycleQ2IncidenceChartDerivatives CycleQ2GeometricAffineChartSections CycleQ2GeometricSheafLocalIso
open CycleQ2GeometricSectionDifferentials CycleQ2GeometricSheafKaehlerMap CycleQ2OrdinaryExteriorSections
open CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps
open CycleQ2LiteralThreefoldLiftDifference CycleQ2LiteralThreefoldLiftTransition
open CycleQ2LiteralThreefoldTestClass CycleQ2LiteralThreefoldOrbitCech
open CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent CycleQ2FiniteCechRefinement CycleQ2FiniteCechHOne
open CycleQ2FiniteCechOneAdditivity CycleQ2InjectiveCech CycleQ2WeightedCechEdges
attribute [local instance] complexOn sourceFixedAlgebra sourceFixedTower
local instance : HasExt.{1} (AbSheaf (show TopCat from Threefold)) := HasExt.standard _

abbrev point (v : Vertex) (W : Threefold.Opens) (h : W ≤ patch v) :=
  chartAlgebraMap v.1 W (h.trans (patch_le v))

def chartInverses (i : Fin 4) (W : Threefold.Opens) (h : W ≤ fixedOpen i) (j : Fin 5) : RingOn W :=
  Ring.inverse (physicalPartial i (chartAlgebraMap i W h) j)

abbrev inverses (v : Vertex) (W : Threefold.Opens) (h : W ≤ patch v) :=
  chartInverses v.1 W (h.trans (patch_le v))

theorem valid (v : Vertex) (W : Threefold.Opens) (h : W ≤ patch v) :
    gradientUnit v.1 v.2 (point v W h) (inverses v W h (chartIndex v.1 v.2)) := by
  apply (physical_gradientUnit ..).mpr
  apply Ring.inverse_mul_cancel
  have he : physicalPartial v.1 (point v W h) (chartIndex v.1 v.2) =
      (point v W h) (den v.1 v.2) := by
    change chartEval v.1 (point v W h) (CycleQ2IncidenceDehomogenizedChart.dehomogenize v.1 _) = chartEval v.1 (point v W h) (pivotDerivative v.1 v.2 (CycleQ2LiteralAbelJacobiEquations.seedF v.1))
    rw [←seed_eq,derivative_dehomogenize]
  rw [he]
  exact unit_on v W h

def localGauge (v : Vertex) (W : Threefold.Opens) (h : W ≤ patch v) :=
  realize W (gauge v.1 v.2 (point v W h) _ (valid v W h))

theorem gauge_restrict (v : Vertex) {W U : Threefold.Opens} (h : W ≤ patch v) (k : U ≤ W) :
    res HodgeSheaf k (localGauge v W h) = localGauge v U (k.trans h) := by
  let r := sectionRestriction Threefold.sheaf coefficients k
  have eh : r.comp (point v W h) = point v U (k.trans h) := by
    apply AlgHom.ext; intro z
    exact chartSection_naturality (fixedChart v.1).symm
      (Over.homMk (homOfLE k) : Over.mk (homOfLE ((k.trans h).trans (patch_le v))) ⟶
         Over.mk (homOfLE (h.trans (patch_le v)))) z
  let a := chartIndex v.1 v.2
  have hu := gradientUnit_map r v.1 v.2 (point v W h) _ (valid v W h)
  rw [eh] at hu
  have eq : r (inverses v W h a) = inverses v U (k.trans h) a := by
    apply left_inv_eq_right_inv (a := chartEval v.1 (point v U _) (pivotDerivative v.1 v.2 (CycleQ2LiteralAbelJacobiEquations.seedF v.1)))
    · exact hu
    · rw [mul_comm]; exact valid v U (k.trans h)
  have e := toExterior_restrict Threefold.sheaf coefficients k 2 (gauge v.1 v.2 _ _ (valid v W h))
  change res HodgeSheaf k (localGauge v W h) =
    realize U (CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap r 2 _) at e
  rw [←map_two, gauge_map] at e
  dsimp only [a] at eq
  refine e.trans (congrArg (realize U) ?_)
  have cg {f f' : T v.1 →ₐ[ℂ] RingOn U} {u u' : RingOn U}
      (hf : f = f') (hv : u = u') (ha : gradientUnit v.1 v.2 f u)
      (hb : gradientUnit v.1 v.2 f' u') : gauge v.1 v.2 f u ha = gauge v.1 v.2 f' u' hb := by
    subst f'; subst u'; rfl
  exact cg eh eq _ _

abbrev idx (v : Vertex) := chartIndex v.1 v.2
abbrev nativeR := restrictOne fixedOpen patch Prod.fst patch_le (hodgeCocycle nativeEdge face).val
theorem nativeR_closed : IsOneCocycle HodgeSheaf patch nativeR :=
  restrictOne_closed fixedOpen patch Prod.fst patch_le _ (fun i j k W hi hj hk =>
    ((hodgeCocycle nativeEdge face).condition i j k W hi hj hk).symm)

def projectiveValue (a b : Vertex) (W : Threefold.Opens) (hb : W ≤ patch b) :=
  realize W (residueEdge b.1 (point b W hb) (inverses b W hb) (idx a) (idx b))

theorem increasing (i : Fin 4) (k : Fin 3) (a b : Option (Fin 3)) (hij : i < i.succAbove k)
    (W : Threefold.Opens) (ha : W ≤ patch (i,a)) (hb : W ≤ patch (i.succAbove k,b)) :
    edgeValue HodgeSheaf patch nativeR (i,a) (i.succAbove k,b) W ha hb +
        localGauge (i.succAbove k,b) W hb =
      localGauge (i,a) W ha + projectiveValue (i,a) (i.succAbove k,b) W hb := by
  let j := i.succAbove k
  let h := le_inf (ha.trans (patch_le _)) (hb.trans (patch_le _))
  let g := overlapAlgebraMap i k W h
  have hs : g.comp (sourceMap i k) = point (i,a) W ha := overlapAlgebraMap_source i k W h
  have ht : g.comp (fixedTargetMap i k) = point (j,b) W hb := overlapAlgebraMap_target i k W h
  have ea : gradientUnit i a (g.comp (sourceMap i k)) (inverses (i,a) W ha (idx (i,a))) := hs.symm ▸ valid (i,a) W ha
  have eb : gradientUnit j b (g.comp (fixedTargetMap i k)) (inverses (j,b) W hb (idx (j,b))) := ht.symm ▸ valid (j,b) W hb
  have e := congrArg (realize W) (edge_of_two_units i k g a b _ _ ea eb)
  rw [map_add,map_add] at e
  have old : edgeValue HodgeSheaf patch nativeR (i,a) (j,b) W ha hb =
      realize W (edgeAt i k g) := by
    rw [edgeValue_restrictOne,hodgeCocycle_edge_lt nativeEdge face i j hij,← realize_edge]
    have hk : slot i j hij = k := Fin.succAbove_right_injective (succAbove_slot i j hij)
    have hn (l : Fin 3) (z : W ≤ fixedOpen i ⊓ fixedOpen (i.succAbove l)) :
        realize W (restrictNative i l W z (nativeEdge i l)) =
          realize W (edgeAt i l (overlapAlgebraMap i l W z)) :=
      congrArg (realize W) (nativeEdge_restrict i l (overlapAlgebraMap i l W z))
    unfold CycleQ2LiteralThreefoldHodgeCech.edgeForm
    rw [hn]
    have eq (l : Fin 3) (z : W ≤ fixedOpen i ⊓ fixedOpen (i.succAbove l)) (hl : l = k) :
        realize W (edgeAt i l (overlapAlgebraMap i l W z)) = realize W (edgeAt i k g) := by
      subst l; rfl
    exact eq _ _ hk
  rw [old]
  simp only [hs,ht] at e
  exact e

def orderedValue (a b : Vertex) (W : Threefold.Opens) (ha : W ≤ patch a) (hb : W ≤ patch b) :=
  if b.1 < a.1 then -projectiveValue b a W ha else projectiveValue a b W hb

attribute [local instance] complexOn
private theorem reverse_edge {A : Type*} [AddCommGroup A] (x y a b p : A)
    (h : y + a = b + p) (hn : 0 = x + y) : x+b = a + -p := by
  linear_combination (norm := abel) -h - hn

private theorem increasingPair (W : Threefold.Opens) (u v : Vertex) (h : u.1 < v.1) (hu : W ≤ patch u) (hv : W ≤ patch v) :
    edgeValue HodgeSheaf patch nativeR u v W hu hv + localGauge v W hv =
      localGauge u W hu + projectiveValue u v W hv := by
  rcases u with ⟨i,p⟩; rcases v with ⟨j,q⟩
  change i < j at h
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt h)
  exact increasing i k p q h W hu hv

theorem nativeDiagonal (W : Threefold.Opens) (i : Fin 4) (p q : Option (Fin 3))
    (ha : W ≤ patch (i,p)) (hb : W ≤ patch (i,q)) :
    edgeValue HodgeSheaf patch nativeR (i,p) (i,q) W ha hb = 0 := by
  let c := (hodgeCocycle nativeEdge face).val
  have hc : IsOneCocycle HodgeSheaf fixedOpen c := fun i j k W hi hj hk =>
    ((hodgeCocycle nativeEdge face).condition i j k W hi hj hk).symm
  exact (edgeValue_restrictOne fixedOpen patch Prod.fst patch_le c _ _ W ha hb).trans
    (oneCocycle_diagonal c hc i W (ha.trans (patch_le _)))

private theorem equal_inverse {W : Threefold.Opens} {i : Fin 4} {p q : Option (Fin 3)}
    (ha : W ≤ patch (i,p)) (hb : W ≤ patch (i,q)) :
    inverses (i,p) W ha = inverses (i,q) W hb := rfl

private theorem equal_point {W : Threefold.Opens} {i : Fin 4} {p q : Option (Fin 3)}
    (ha : W ≤ patch (i,p)) (hb : W ≤ patch (i,q)) :
    point (i,p) W ha = point (i,q) W hb := rfl

private theorem form_compare (W : Threefold.Opens) (i : Fin 4) (p q : Option (Fin 3))
    (f g : CycleQ2LiteralAbelJacobiContraction.T i →ₐ[ℂ] RingOn W) (hf : f=g)
    (u v : Fin 5 → RingOn W) (hu : u=v)
    (hp : gradientUnit i p f (u (idx (i,p)))) (hq : gradientUnit i q g (v (idx (i,q)))) :
    realize W (gauge i q g _ hq) = realize W (gauge i p f _ hp)
      + realize W (residueEdge i g v (idx (i,p)) (idx (i,q))) := by
  subst g; subst v
  exact (congrArg (realize W) (same_anchor_any i p q f u hp hq)).trans ((realize W).map_add _ _)

theorem sameForms (W : Threefold.Opens) (i : Fin 4) (p q : Option (Fin 3))
    (ha : W ≤ patch (i,p)) (hb : W ≤ patch (i,q)) :
    localGauge (i,q) W hb = localGauge (i,p) W ha + projectiveValue (i,p) (i,q) W hb :=
  form_compare W i p q _ _ (equal_point ha hb) _ _ (equal_inverse ha hb)
    (valid (i,p) W ha) (valid (i,q) W hb)

theorem samePair (W : Threefold.Opens) (i : Fin 4) (p q : Option (Fin 3))
    (ha : W ≤ patch (i,p)) (hb : W ≤ patch (i,q)) :
    edgeValue HodgeSheaf patch nativeR (i,p) (i,q) W ha hb + localGauge (i,q) W hb =
      localGauge (i,p) W ha + projectiveValue (i,p) (i,q) W hb :=
  (congrArg (· + localGauge (i,q) W hb) (nativeDiagonal W i p q ha hb)).trans
    ((zero_add _).trans (sameForms W i p q ha hb))

theorem all_edges (a b : Vertex) (W : Threefold.Opens) (ha : W ≤ patch a) (hb : W ≤ patch b) :
    edgeValue HodgeSheaf patch nativeR a b W ha hb + localGauge b W hb =
      localGauge a W ha + orderedValue a b W ha hb := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · rw [orderedValue,if_neg (not_lt.mpr h.le)]
    exact increasingPair W a b h ha hb
  · rcases a with ⟨i,p⟩; rcases b with ⟨j,q⟩
    change i = j at h
    subst j
    rw [orderedValue,if_neg (lt_irrefl i)]
    exact samePair W i p q ha hb
  · rw [orderedValue,if_pos h]
    exact reverse_edge _ _ _ _ _ (increasingPair W b a h hb ha)
      ((oneCocycle_diagonal nativeR nativeR_closed a W ha).symm.trans
        (nativeR_closed a b a W ha hb ha))

def projectiveOne : One HodgeSheaf patch := fun a b =>
  orderedValue a b (patch a ⊓ patch b) inf_le_left inf_le_right

def vertexOne : CycleQ2FiniteCechDescent.Zero HodgeSheaf patch := fun a => localGauge a (patch a) le_rfl

private theorem solve_edge {A : Type*} [AddCommGroup A] (c a b p : A)
    (h : c+b=a+p) : p=c+(b-a) := by linear_combination (norm := abel) -h

theorem projectiveOne_eq : projectiveOne = nativeR + CycleQ2MarkedHodgeGauge.correction patch vertexOne := by
  funext a b
  let W := patch a ⊓ patch b
  have e := all_edges a b W inf_le_left inf_le_right
  have en : edgeValue HodgeSheaf patch nativeR a b W inf_le_left inf_le_right = nativeR a b :=
    res_self HodgeSheaf W _
  have eb := gauge_restrict b (W := patch b) (U := W) le_rfl inf_le_right
  have ea := gauge_restrict a (W := patch a) (U := W) le_rfl inf_le_left
  exact (solve_edge _ _ _ _ e).trans (congrArg₂ (· + ·) en (congrArg₂ (· - ·) eb.symm ea.symm))

theorem projectiveOne_closed : IsOneCocycle HodgeSheaf patch projectiveOne :=
  CycleQ2MarkedHodgeGauge.closed_of_edges patch vertexOne nativeR_closed projectiveOne_eq

def projectiveTestClass : Hodge21 := cechOneClass patch cover projectiveOne projectiveOne_closed

theorem projectiveTestClass_eq : projectiveTestClass = ambientTestClass :=
  (CycleQ2MarkedHodgeGauge.class_eq_of_edges patch vertexOne cover nativeR_closed projectiveOne_eq).trans
    (cechOneClass_refinement fixedOpen patch Prod.fst patch_le fixedOpen_cover cover _
      (fun i j k W hi hj hk => ((hodgeCocycle nativeEdge face).condition i j k W hi hj hk).symm))

end CycleQ2MarkedGradientCover

end
