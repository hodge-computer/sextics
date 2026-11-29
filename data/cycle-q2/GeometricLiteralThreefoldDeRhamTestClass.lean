import Proposal.GeometricLiteralThreefoldDeformedCocycle
import Proposal.GeometricLiteralThreefoldTestClass

/-!
# A filtered Čech–de Rham cocycle of total degree three

The vertex three-forms and the ordered overlap two-forms have total degree three
in the truncation beginning with two-forms. With total differential
`δ + (-1)^p d` in Čech degree `p`, the pair component is the target restriction
minus the source restriction minus the exterior derivative of the edge.
The triangle component uses the increasing triples of the four-chart cover.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldDeRhamTestClass

open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldResidueFrame
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldDeformedOverlap CycleQ2LiteralThreefoldDeformedCocycle
  CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralThreefoldTestEdges
  CycleQ2LiteralThreefoldTestClass CycleQ2ExteriorSectionNaturality
  CycleQ2LiteralThreefoldExteriorDerivative

attribute [local instance] CycleQ2LiteralThreefoldHodgeCech.complexOn

abbrev Vertices := ∀ i : Fin 4, CycleQ2LiteralThreefoldCartan.Forms (T i) 3
abbrev TotalThree := Vertices × NativeEdges

local instance vertexGroup (i : Fin 4) : AddCommGroup (CycleQ2LiteralThreefoldCartan.Forms (T i) 3) := inferInstance
local instance nativeEdgeGroup (i : Fin 4) (k : Fin 3) : AddCommGroup (NativeForms i k) := inferInstance
local instance verticesGroup : AddCommGroup Vertices := inferInstance
local instance nativeEdgesGroup : AddCommGroup NativeEdges := inferInstance
local instance totalThreeGroup : AddCommGroup TotalThree := inferInstance
abbrev VertexFour := ∀ (i a : Fin 4), CycleQ2LiteralThreefoldCartan.Forms (Patch i a) 4
abbrev PairThree := ∀ (i : Fin 4) (k : Fin 3) (a b : Fin 4),
  CycleQ2LiteralThreefoldCartan.Forms (CycleQ2LiteralThreefoldDeformedOverlap.Ring i k a b) 3
structure Triangle where
  i : Fin 4
  j : Fin 4
  k : Fin 4
  hij : i < j
  hjk : j < k

abbrev TripleTwo := ∀ t : Triangle, FormsOn (Triple t.i t.j t.k)
abbrev TotalFour := VertexFour × PairThree × TripleTwo

local instance : AddCommGroup VertexFour := inferInstance
local instance : AddCommGroup PairThree := inferInstance
local instance : AddCommGroup TripleTwo := inferInstance
local instance : AddCommGroup TotalFour := inferInstance

/-- The cotangent frame on each gradient open has three elements, so its fourth
exterior power vanishes. -/
theorem vertexFour_subsingleton (i a : Fin 4) :
    Subsingleton (CycleQ2LiteralThreefoldCartan.Forms (Patch i a) 4) := by
  constructor
  intro x y
  apply ((basis i a).exteriorPower 4).repr.injective
  ext s
  have h := Finset.card_le_univ s.1
  simp at h

/-- The family of common gradient localizations used to test the pair
component covers the entire spectrum of the original overlap ring. -/
theorem pair_cover (i : Fin 4) (k : Fin 3) :
    (⨆ a, ⨆ b, PrimeSpectrum.basicOpen (denominator i k a b)) = ⊤ := by
  apply top_unique
  intro p _
  obtain ⟨a, b, h⟩ := denominator_cover i k p
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, TopologicalSpace.Opens.mem_iSup.mpr ⟨b, h⟩⟩

/-- The mixed Čech and exterior differential on each common gradient open. -/
def pairDifferential (i : Fin 4) (k : Fin 3) (a b : Fin 4) :
    TotalThree →+ CycleQ2LiteralThreefoldCartan.Forms
      (CycleQ2LiteralThreefoldDeformedOverlap.Ring i k a b) 3 where
  toFun c :=
    exteriorDifferentialMap ((κ i k a b).comp (fixedTargetMap i k)) 3 (c.1 (i.succAbove k)) -
    exteriorDifferentialMap ((κ i k a b).comp (sourceMap i k)) 3 (c.1 i) -
    additive (basisOn i k a b) (exteriorDifferentialMap (κ i k a b) 2 (c.2 i k))
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; abel

/-- The alternating sum of the restricted two-forms in the actual triple-open
section ring. -/
def triangleDifferential (i j k : Fin 4) (hij : i < j) (hjk : j < k) :
    NativeEdges →+ FormsOn (Triple i j k) where
  toFun ω :=
    edgeForm ω i j hij _ inf_le_left +
    edgeForm ω j k hjk _ (le_inf (inf_le_left.trans inf_le_right) inf_le_right) -
    edgeForm ω i k (hij.trans hjk) _ (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  map_zero' := by simp [edgeForm]
  map_add' x y := by simp only [edgeForm, Pi.add_apply, map_add]; abel

/-- The degree-three differential of the filtered complex, evaluated on the
gradient covers of vertices and pairs. The vertex target is zero by
`vertexFour_subsingleton`. -/
def differential : TotalThree →+ TotalFour where
  toFun c := (0, fun i k a b => pairDifferential i k a b c,
    fun t => triangleDifferential t.i t.j t.k t.hij t.hjk c.2)
  map_zero' := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i k a b
      exact (pairDifferential i k a b).map_zero
    · funext t
      exact (triangleDifferential t.i t.j t.k t.hij t.hjk).map_zero
  map_add' x y := by
    refine Prod.ext (zero_add _).symm (Prod.ext ?_ ?_)
    · funext i k a b
      exact (pairDifferential i k a b).map_add x y
    · funext t
      exact (triangleDifferential t.i t.j t.k t.hij t.hjk).map_add x.2 y.2

/-- The sign on the vertex form uses the chosen total differential. -/
def testCochain : TotalThree := (fun i => -chartThreeForm i, nativeEdge)

private theorem pair_sign {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ C) (g : B →+ C) (x : A) (y : B) (z : C) (h : f x - g y = z) :
    g (-y) - f (-x) - z = 0 := by rw [map_neg, map_neg, neg_sub_neg, h, sub_self]

theorem testCochain_closed : differential testCochain = 0 := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i k a b
    exact pair_sign
      (exteriorDifferentialMap ((κ i k a b).comp (sourceMap i k)) 3).toAddMonoidHom
      (exteriorDifferentialMap ((κ i k a b).comp (fixedTargetMap i k)) 3).toAddMonoidHom
      _ _ _ (pair_patch i k a b)
  · funext t
    exact sub_eq_zero.mpr (face t.i t.j t.k t.hij t.hjk)

/-- The actual degree-three element in the kernel of the total differential. -/
def testCocycle : differential.ker := ⟨testCochain, testCochain_closed⟩

/-- The alternating Čech convention keeps the six increasing edges. -/
structure IncreasingEdge where
  i : Fin 4
  k : Fin 3
  inc : i < i.succAbove k

abbrev IncreasingEdges := ∀ e : IncreasingEdge, NativeForms e.i e.k
abbrev IncreasingThree := Vertices × IncreasingEdges
local instance increasingEdgesGroup : AddCommGroup IncreasingEdges := inferInstance
local instance increasingThreeGroup : AddCommGroup IncreasingThree := inferInstance
abbrev IncreasingPairThree :=
  ∀ (e : IncreasingEdge) (a b : Fin 4),
    CycleQ2LiteralThreefoldCartan.Forms (CycleQ2LiteralThreefoldDeformedOverlap.Ring e.i e.k a b) 3
abbrev IncreasingFour := VertexFour × IncreasingPairThree × TripleTwo

local instance : AddCommGroup IncreasingPairThree := inferInstance
local instance : AddCommGroup IncreasingFour := inferInstance

def increasingThree : TotalThree →+ IncreasingThree where
  toFun c := (c.1, fun e => c.2 e.i e.k)
  map_zero' := rfl
  map_add' _ _ := rfl

private def extendAt (i : Fin 4) (k : Fin 3) : IncreasingThree →+ NativeForms i k :=
  if h : i < i.succAbove k then
    { toFun := fun c => c.2 ⟨i, k, h⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  else 0

/-- Extend a cochain on the six increasing pairs by zero on the unused orientations. -/
def extendThree : IncreasingThree →+ TotalThree where
  toFun c := (c.1, fun i k => extendAt i k c)
  map_zero' := Prod.ext rfl (funext fun i => funext fun k => (extendAt i k).map_zero)
  map_add' x y := Prod.ext rfl (funext fun i => funext fun k => (extendAt i k).map_add x y)

theorem extendThree_at (c : TotalThree) (i : Fin 4) (k : Fin 3) (h : i < i.succAbove k) :
    (extendThree (increasingThree c)).2 i k = c.2 i k := by
  change extendAt i k (increasingThree c) = c.2 i k
  simp [extendAt, h, increasingThree]

def increasingFour : TotalFour →+ IncreasingFour where
  toFun c := (c.1, fun e a b => c.2.1 e.i e.k a b, c.2.2)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The degree-three differential on the increasing-index Čech complex. -/
def increasingDifferential : IncreasingThree →+ IncreasingFour :=
  increasingFour.comp (differential.comp extendThree)

private theorem pair_extend (c : TotalThree) (i : Fin 4) (k : Fin 3)
    (h : i < i.succAbove k) (a b : Fin 4) :
    pairDifferential i k a b (extendThree (increasingThree c)) = pairDifferential i k a b c := by
  apply congrArg (fun z => exteriorDifferentialMap ((κ i k a b).comp (fixedTargetMap i k)) 3
    (c.1 (i.succAbove k)) - exteriorDifferentialMap ((κ i k a b).comp (sourceMap i k)) 3 (c.1 i) -
    additive (basisOn i k a b) (exteriorDifferentialMap (κ i k a b) 2 z))
  exact extendThree_at c i k h

private theorem edgeForm_extend (c : TotalThree) (i j : Fin 4) (hij : i < j)
    (W : Threefold.Opens) (h : W ≤ CycleQ2LiteralAmbientCharts.fixedOpen i ⊓
        CycleQ2LiteralAmbientCharts.fixedOpen j) :
    edgeForm (extendThree (increasingThree c)).2 i j hij W h = edgeForm c.2 i j hij W h := by
  unfold edgeForm
  exact congrArg _ (extendThree_at c i (slot i j hij) (by simpa only [succAbove_slot] using hij))

private theorem triangle_extend (c : TotalThree) (t : Triangle) :
    triangleDifferential t.i t.j t.k t.hij t.hjk (extendThree (increasingThree c)).2 =
      triangleDifferential t.i t.j t.k t.hij t.hjk c.2 := by
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (edgeForm_extend c t.i t.j t.hij _ _)
    (edgeForm_extend c t.j t.k t.hjk _ _)) (edgeForm_extend c t.i t.k (t.hij.trans t.hjk) _ _)

private def nativeFour (c : TotalThree) : IncreasingFour :=
  (0, fun e a b => pairDifferential e.i e.k a b c,
    fun t => triangleDifferential t.i t.j t.k t.hij t.hjk c.2)

private theorem restrict_differential (c : TotalThree) :
    increasingFour (differential c) = nativeFour c := rfl

private theorem increasing_differential (c : IncreasingThree) :
    increasingDifferential c = nativeFour (extendThree c) := rfl

private theorem nativeFour_extend (c : TotalThree) :
    nativeFour (extendThree (increasingThree c)) = nativeFour c :=
  Prod.ext rfl (Prod.ext (funext fun e => funext fun a => funext fun b => pair_extend c e.i e.k e.inc a b)
    (funext fun t => triangle_extend c t))

theorem increasingDifferential_restrict (c : TotalThree) :
    increasingDifferential (increasingThree c) = increasingFour (differential c) :=
  (increasing_differential (increasingThree c)).trans
    ((nativeFour_extend c).trans (restrict_differential c).symm)

/-- The six increasing edges and four vertex forms give a cocycle in the
ordinary increasing-index Čech convention. -/
def increasingTestCocycle : increasingDifferential.ker :=
  ⟨increasingThree testCochain, (increasingDifferential_restrict testCochain).trans
    ((congrArg increasingFour testCochain_closed).trans increasingFour.map_zero)⟩

theorem faces_of_closed (c : differential.ker) (i j k : Fin 4) (hij : i < j) (hjk : j < k) :
    Face c.1.2 i j k hij hjk := by
  have h : differential c.1 = 0 := c.2
  exact sub_eq_zero.mp (congrArg (fun v : TotalFour => v.2.2 ⟨i, j, k, hij, hjk⟩) h)

/-- The edge of a filtered total cocycle defines a class in the derived
sheaf group H¹ of the exterior square of the cotangent sheaf. -/
def hodgeComponent (c : differential.ker) : Hodge21 :=
  hodgeClass c.1.2 (faces_of_closed c)

theorem hodgeComponent_testCocycle :
    hodgeComponent testCocycle = ambientTestClass := rfl

section NormalPoleComparison

open CycleQ2LiteralThreefoldVolumeVariationEvaluation
  CycleQ2LiteralThreefoldVolumeVariationPatch
  CycleQ2LiteralThreefoldCartan CycleQ2LiteralThreefoldSurfaceNormal

private theorem additive_sign {S : Type} [CommRing S] [Algebra ℂ S]
    (b : Module.Basis (Fin 3) S (OneForms S)) (n : ℕ) (η : Forms S 2) :
    additive b ((-1 : S)^n • η) = (-1 : S)^n • additive b η := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, mul_neg_one]
    exact (congrArg (additive b) (neg_smul ((-1 : S)^n) η)).trans
      (((additive b).map_neg (((-1 : S)^n) • η)).trans
        ((congrArg Neg.neg ih).trans (neg_smul ((-1 : S)^n) ((additive b) η)).symm))

/-- The first normal pole residue of the marked numerator with both actual
Čech conventions: projective chart orientation and the negative vertex term. -/
def normalPoleVertex (i j : Fin 4) : Forms (Patch i j) 3 :=
  -((-1 : Patch i j)^i.val •
    (normalPoleCoefficient i j • orderedVolume (basis i j)))

/-- The corresponding signed canonical-minus-normal contraction. -/
def normalPolePrimitive (i j : Fin 4) : Forms (Patch i j) 2 :=
  -((-1 : Patch i j)^i.val • normalPrimitive i j)

/-- The actual filtered test cocycle has the prescribed normal pole residue
as its local de Rham representative. Its Hodge edge remains `nativeEdge`,
whose marked curve evaluation is computed by `GeometricMarkedGysinNumerator`.
This equality is on the original gradient localization and supplies its
two-form boundary explicitly. -/
theorem testCochain_normal_pole (i j : Fin 4) :
    exteriorDifferentialMap (patchMap i j) 3 (testCochain.1 i) - normalPoleVertex i j =
      additive (basis i j) (normalPolePrimitive i j) := by
  have hv : exteriorDifferentialMap (patchMap i j) 3 (testCochain.1 i) =
      -((-1 : Patch i j)^i.val •
        (patchMap i j (chartCoefficient i) •
          exteriorDifferentialMap (patchMap i j) 3
            (CycleQ2LiteralThreefoldChartVolume.chartVolume i))) := by
    change exteriorDifferentialMap (patchMap i j) 3
      (-(chartCoefficient i • ((-1 : T i)^i.val •
        CycleQ2LiteralThreefoldChartVolume.chartVolume i))) = _
    rw [map_neg, map_smulₛₗ, map_smulₛₗ]
    simp only [map_pow, map_neg, map_one]
    rw [smul_comm]
  rw [hv, normalPoleVertex, normalPolePrimitive, map_neg, additive_sign]
  have h := congrArg (fun ω : Forms (Patch i j) 3 => -((-1 : Patch i j)^i.val • ω))
    (canonical_normal_difference i j)
  simpa only [smul_sub, neg_sub, neg_sub_neg, additive] using h

end NormalPoleComparison

end CycleQ2LiteralThreefoldDeRhamTestClass
end

#print axioms CycleQ2LiteralThreefoldDeRhamTestClass.vertexFour_subsingleton
#print axioms CycleQ2LiteralThreefoldDeRhamTestClass.pair_cover
#print axioms CycleQ2LiteralThreefoldDeRhamTestClass.testCocycle
#print axioms CycleQ2LiteralThreefoldDeRhamTestClass.increasingTestCocycle
#print axioms CycleQ2LiteralThreefoldDeRhamTestClass.hodgeComponent_testCocycle
#print axioms CycleQ2LiteralThreefoldDeRhamTestClass.testCochain_normal_pole

noncomputable section
namespace CycleQ2LiteralThreefoldDeRhamTestClass.MarkedFace
open Module MvPolynomial CycleQ2GeometricIncidenceProj CycleQ2IncidenceDehomogenizedChart
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueGluing
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldTestEdges
  CycleQ2LiteralThreefoldVolumeVariation.WeightedTransition
  CycleQ2LiteralThreefoldDeformedTransition.MarkedVolume
  CycleQ2GeometricSurfaceFirstOrder
open CycleQ2LiteralThreefoldResidueMinors (coordIndex signedOmitted signedOmitted_cross)
open CycleQ2LiteralThreefoldResidueContraction (interior interior_wedge)

set_option maxRecDepth 5000
private def value {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (t : ℕ) (c : Fin 4 → R) (e : Fin 4 → M) (v : Fin 4 → R) :=
  (-1 : R)^t • ∑ a, c a • contractedOmitted e v a

private theorem value_add {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (t : ℕ) (c : Fin 4 → R) (e : Fin 4 → M) (v w : Fin 4 → R) :
    value t c e (v+w) = value t c e v + value t c e w := by
  simp only [value, contractedOmitted, Pi.add_apply, add_smul, smul_add, Finset.sum_add_distrib]

private theorem normalized_minor {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (g c : Fin 4 → R) (w : Fin 4 → M) (hc : ∑ a, c a * g a = 1)
    (hw : ∑ a, g a • w a = 0) (j : Fin 4) :
    g j • (∑ a, c a • signedOmitted R w a) = signedOmitted R w j := by
  rw [Finset.smul_sum]
  calc
    _ = ∑ a, (c a * g a) • signedOmitted R w j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [smul_comm (g j), signedOmitted_cross g w hw a j, mul_smul]
    _ = _ := by rw [← Finset.sum_smul, hc, one_smul]

private theorem insert_volume {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (t : ℕ) (c : Fin 4 → R) (w : Fin 4 → R × M) :
    ((exteriorPower.map 2 (LinearMap.snd R R M)).comp (interior 2 (LinearMap.fst R R M)))
        ((-1 : R)^t • ∑ a, c a • signedOmitted R w a) =
      value t c (fun l => (w l).2) (fun l => (w l).1) := by
  simp only [value, signedOmitted, LinearMap.comp_apply, map_smul, map_sum, interior_wedge,
    map_zsmul, exteriorPower.map_apply_ιMulti]
  rfl

/-- Evaluate a coordinate change on a tuple consisting of a velocity and an
ordinary differential. Its three-form residue identity gives the corresponding
two-form identity by insertion in the first slot. -/
private theorem value_change {K S : Type} [CommRing K] [Algebra ℂ K] [CommRing S] [Algebra K S]
    (F : MvPolynomial (Fin 5) K) (hF : F.IsWeightedHomogeneous geometricWeight 6)
    (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → S) (t : S) (ht : t * x (some k) = 1)
    (hz : aeval x (dehomogenize i F) = 0) (d c c' : Fin 4 → S)
    (hc : ∑ l, c l * aeval x (pderiv (coordIndex l) (dehomogenize i F)) = 1)
    (hc' : ∑ l, c' l * aeval (changedCoordinate i (i.succAbove k) x t)
      (pderiv (coordIndex l) (dehomogenize (i.succAbove k) F)) = 1)
    (hd : ∑ l, aeval x (pderiv (coordIndex l) (dehomogenize i F)) * d l = 0) :
    value (i.succAbove k).val c'
      (fun l => KaehlerDifferential.D K S (changedCoordinate i (i.succAbove k) x t (coordIndex l)))
      (fun l => (normalizedCoordinates i k (withDirection x d) t (coordIndex l)).snd) =
    value i.val c (fun l => KaehlerDifferential.D K S (x (coordIndex l))) d := by
  let j := i.succAbove k
  let b := Pi.basisFun S (Fin 4)
  let v := jacobianColumns i k x t
  let a := fun l => aeval x (pderiv (coordIndex l) (dehomogenize i F))
  let a' := fun l => aeval (changedCoordinate i j x t) (pderiv (coordIndex l) (dehomogenize j F))
  let q := (rowFunctional d).prod (differentialRealization K x)
  have hb (l) : q (b l) = (d l, KaehlerDifferential.D K S (x (coordIndex l))) :=
    Prod.ext (Module.Basis.constr_basis _ _ _ _) (realization_basis K x l)
  have hv (l) : q (v l) = ((normalizedCoordinates i k (withDirection x d) t (coordIndex l)).snd,
      KaehlerDifferential.D K S (changedCoordinate i j x t (coordIndex l))) :=
    Prod.ext (directional_change i k x t d l).symm (realizedColumn K i k x t ht l)
  have hn := gradient_change F hF i k x t ht hz
  have hq : ∑ l, a l • q (b l) = 0 := by
    simp_rw [hb]
    apply Prod.ext
    · simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] using hd
    · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
      rw [Equiv.sum_comp coordIndex (fun l => aeval x (pderiv l (dehomogenize i F)) •
        KaehlerDifferential.D K S (x l))]
      have he := CycleQ2PolynomialChainRule.apply (aeval x) (KaehlerDifferential.D K S) (dehomogenize i F)
      simpa only [hz, map_zero, aeval_X] using he.symm
  have hq' : ∑ l, a' l • q (v l) = 0 := by
    have h := congrArg q hn
    simp only [map_sum, map_smul] at h
    exact h.trans ((congrArg (t^6 • ·) hq).trans (smul_zero _))
  have hdet : (-1 : S)^j.val * b.det v = t^6 * (-1)^i.val := by
    rw [Basis.det_apply, jacobianColumns_det, pow_add]
    have h : (-1 : S)^j.val * (-1)^j.val = 1 := by rw [← mul_pow]; simp
    change (-1 : S)^j.val * ((-1)^i.val * (-1)^j.val * t^6) = _
    linear_combination (-1 : S)^i.val*t^6*h
  have h := bezout_residue_change b q a a' c c' hc hc' v (t^6) _ _
    ((isUnit_of_dvd_one ⟨x (some k),ht.symm⟩ : IsUnit t).pow 6) hdet hn hq
    _ _ (normalized_minor a c (q ∘ b) hc hq) (normalized_minor a' c' (q ∘ v) hc' hq')
  let M := KaehlerDifferential K S
  have hi := congrArg ((exteriorPower.map 2 (LinearMap.snd S S M)).comp
    (interior 2 (LinearMap.fst S S M))) h
  rw [insert_volume, insert_volume] at hi
  simpa only [Function.comp_apply, hb, hv, j] using hi

section Marked
open CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiber
  CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
  CycleQ2LiteralThreefoldTriangleLifts.MarkedTriangle
open CycleQ2LiteralThreefoldChartLift.MarkedSpread
open CycleQ2LiteralThreefoldKodairaSpencer (test)
open CycleQ2LiteralThreefoldDeformedTransition.MarkedVolume (point eval_point weights_point)
open CycleQ2GeometricExteriorSheaf (exteriorMap)
open scoped CycleQ2LiteralThreefoldTriangleLifts.MarkedTriangle

variable {S : Type} [CommRing S] [Algebra ParameterAlgebra S]

private def chartValue {i : Fin 4} (φ : FamilyChart i →ₐ[ParameterAlgebra] S) (d : Fin 4 → S) :=
  value i.val (fun l => φ (familyWeight i (coordIndex l)))
    (fun l => KaehlerDifferential.D ParameterAlgebra S (point φ (coordIndex l))) d

/-- Restrict the overlap two-form along a homomorphism over the parameter algebra. -/
def restrictEdge {i : Fin 4} {k : Fin 3}
    (φ : MarkedDifference.Ring i k →ₐ[ParameterAlgebra] S) :=
  exteriorMap φ.toRingHom
    (CycleQ2LiteralThreefoldChartVolume.Relative.baseChangeWithD
      (AlgHom.id ℂ ParameterAlgebra) φ.toRingHom φ.commutes).val 2 (familyEdge i k)

private theorem restrictEdge_eq {i : Fin 4} {k : Fin 3}
    (φ : MarkedDifference.Ring i k →ₐ[ParameterAlgebra] S) :
    restrictEdge φ = chartValue (φ.comp (MarkedDifference.targetRestrictionAlg i k))
      (fun l => φ (MarkedDifference.coefficient i k (X (coordIndex l)))) := by
  let D := CycleQ2LiteralThreefoldChartVolume.Relative.baseChangeWithD
    (AlgHom.id ℂ ParameterAlgebra) φ.toRingHom φ.commutes
  apply map_oriented_edge φ.toRingHom D.val
  · intro a; rfl
  · intro a; rfl
  · intro a; exact D.property _

/-- Change from the middle chart coordinates to the last chart coordinates
after any further restriction of their common overlap. -/
private theorem chartValue_change (i : Fin 4) (k : Fin 3)
    (φ : MarkedDifference.Ring i k →ₐ[ParameterAlgebra] S) (d : Fin 4 → S)
    (hd : ∑ l, φ (MarkedDifference.sourceRestrictionAlg i k
      (familyBasePoint i (pderiv (coordIndex l) (familyEquation i)))) * d l = 0) :
    let f := φ.comp (MarkedDifference.sourceRestrictionAlg i k)
    let g := φ.comp (MarkedDifference.targetRestrictionAlg i k)
    chartValue g (fun l => (normalizedCoordinates i k (withDirection (point f) d)
        (φ (MarkedDifference.inversePivot i k)) (coordIndex l)).snd) = chartValue f d := by
  dsimp only
  let f := φ.comp (MarkedDifference.sourceRestrictionAlg i k)
  let g := φ.comp (MarkedDifference.targetRestrictionAlg i k)
  let t := φ (MarkedDifference.inversePivot i k)
  have hy : point g = changedCoordinate i (i.succAbove k) (point f) t := by
    funext a
    exact (congrArg φ (MarkedDifference.targetRestriction_coordinate i k a)).trans
      (map_changedCoordinate φ.toRingHom i (i.succAbove k) _ _ a)
  have ht : t * point f (some k) = 1 :=
    ((map_mul φ _ _).symm.trans (congrArg φ (MarkedDifference.inversePivot_mul i k))).trans (map_one φ)
  have hz : aeval (point f) (familyEquation i) = 0 := by
    rw [eval_point, familyBasePoint_equation, map_zero]
  have he := value_change (pointEquationF incidencePoint) (pointEquationF_homogeneous _) i k
    (point f) t ht hz d _ _ (weights_point f) (hy ▸ weights_point g)
  have hdt : ∑ l, aeval (point f) (pderiv (coordIndex l) (familyEquation i)) * d l = 0 := by
    simpa only [eval_point, f, AlgHom.comp_apply] using hd
  specialize he hdt
  unfold chartValue
  rw [hy]
  exact he

private theorem first_relation (i : Fin 4) (k : Fin 3)
    (φ : MarkedDifference.Ring i k →ₐ[ParameterAlgebra] S) :
    ∑ l, φ (MarkedDifference.targetRestrictionAlg i k (familyBasePoint (i.succAbove k) (pderiv (coordIndex l)
      (familyEquation (i.succAbove k))))) * φ (MarkedDifference.coefficient i k (X (coordIndex l))) = 0 := by
  let j := i.succAbove k
  let hz := CommonChart.deforms_of_coordinates (MarkedOverlap.coordinates i k) (familyEquation j)
    (test j) (MarkedOverlap.coordinates_equation i k)
  have h := (CommonChart.chart_gradient_relations (familyEquation j) (MarkedDifference.testPolynomial j)
    (MarkedSpread.denominator j) (MarkedDifference.sourceTaylor i k) hz
    (familyTaylor j) (fun _ => rfl) (familyTaylor_equation j)).1
  have h0 : (∑ l : Fin 4, MarkedDifference.targetRestrictionAlg i k
      (familyBasePoint j (pderiv (coordIndex l) (familyEquation j))) *
      MarkedDifference.coefficient i k (X (coordIndex l))) = 0 :=
    (Equiv.sum_comp coordIndex (fun a => MarkedDifference.targetRestrictionAlg i k
      (familyBasePoint j (pderiv a (familyEquation j))) * MarkedDifference.coefficient i k (X a))).trans h
  simpa only [map_sum, map_mul, map_zero] using congrArg φ h0

private theorem chartValue_cast {i j : Fin 4} (h : i = j)
    (f : FamilyChart i →ₐ[ParameterAlgebra] S) (g : FamilyChart j →ₐ[ParameterAlgebra] S)
    (hg : ∀ a, f (castChart h.symm a) = g a) (d : Fin 4 → S) :
    chartValue g d = chartValue f d := by
  subst j
  exact congrArg (fun z => chartValue z d) (AlgHom.ext fun a => (hg a).symm)

private theorem restricted_face (i : Fin 4) (k m n : Fin 3)
    (hl : (i.succAbove k).succAbove m = i.succAbove n)
    (L : MarkedDifference.Ring i k →ₐ[ParameterAlgebra] S)
    (M : MarkedDifference.Ring (i.succAbove k) m →ₐ[ParameterAlgebra] S)
    (G : MarkedDifference.Ring i n →ₐ[ParameterAlgebra] S)
    (hm : ∀ a, L (MarkedDifference.targetRestrictionAlg i k a) =
      M (MarkedDifference.sourceRestrictionAlg (i.succAbove k) m a))
    (he : ∀ a, M (MarkedDifference.targetRestrictionAlg (i.succAbove k) m (castChart hl.symm a)) =
      G (MarkedDifference.targetRestrictionAlg i n a))
    (hv : ∀ a : Fin 4, G (MarkedDifference.coefficient i n (X (coordIndex a))) =
      (normalizedCoordinates (i.succAbove k) m
        (withDirection (point (M.comp (MarkedDifference.sourceRestrictionAlg (i.succAbove k) m)))
          (fun b => L (MarkedDifference.coefficient i k (X (coordIndex b))))) (M (MarkedDifference.inversePivot (i.succAbove k) m)) (coordIndex a)).snd
      + M (MarkedDifference.coefficient (i.succAbove k) m (X (coordIndex a)))) :
    restrictEdge G = restrictEdge L + restrictEdge M := by
  let j := i.succAbove k
  let f := L.comp (MarkedDifference.targetRestrictionAlg i k)
  let f' := M.comp (MarkedDifference.sourceRestrictionAlg j m)
  let g := M.comp (MarkedDifference.targetRestrictionAlg j m)
  let g' := G.comp (MarkedDifference.targetRestrictionAlg i n)
  let v := fun l => L (MarkedDifference.coefficient i k (X (coordIndex l)))
  let u := fun l => M (MarkedDifference.coefficient j m (X (coordIndex l)))
  let t := M (MarkedDifference.inversePivot j m)
  let w := fun l => (normalizedCoordinates j m (withDirection (point f') v) t (coordIndex l)).snd
  have hff : f = f' := AlgHom.ext hm
  have h1 : chartValue g w = chartValue f' v := by
    apply chartValue_change j m M v
    change (∑ l, f' _ * v l) = 0
    rw [← hff]
    exact first_relation i k L

  have hvel : (fun l => G (MarkedDifference.coefficient i n (X (coordIndex l)))) = w + u := funext hv
  rw [restrictEdge_eq, restrictEdge_eq, restrictEdge_eq]
  change chartValue g' _ = chartValue f v + chartValue g u
  rw [chartValue_cast hl g g' he, hvel]
  change value _ _ _ (w+u) = _ + _
  rw [value_add]
  exact congrArg (· + chartValue g u) (h1.trans (congrArg (fun z => chartValue z v) hff.symm))

set_option maxHeartbeats 1800000 in
/-- On the simultaneous intersection the long edge is the sum of the two
successive restrictions, with all three edges retaining their chart orientations. -/
theorem familyEdge_face (i : Fin 4) (k m n : Fin 3)
    (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    restrictEdge (longEdgeAlg i k m n hl) =
      restrictEdge (firstEdgeAlg i k m n hl) + restrictEdge (middleEdgeAlg i k m n hl) := by
  let j := i.succAbove k
  let L := firstEdgeAlg i k m n hl
  let M := middleEdgeAlg i k m n hl
  let G := longEdgeAlg i k m n hl
  let f := L.comp (MarkedDifference.targetRestrictionAlg i k)
  let f' := M.comp (MarkedDifference.sourceRestrictionAlg j m)
  let v := fun l => L (MarkedDifference.coefficient i k (X (coordIndex l)))
  let u := fun l => M (MarkedDifference.coefficient j m (X (coordIndex l)))
  let t := M (MarkedDifference.inversePivot j m)
  let w := fun l => (normalizedCoordinates j m (withDirection (point f') v) t (coordIndex l)).snd
  have hff : f = f' := AlgHom.ext (full_middle i k m n hl)
  have hjet (a) : dualMap (shortEdges i k m n hl) (firstTangent i k m a) =
      withDirection (point f') v a := by
    apply TrivSqZeroExt.ext
    · change shortEdges i k m n hl (left i k m (MarkedDifference.source i k (X a)).fst) = point f' a
      rw [MarkedDifference.reduction, ← hff]
      rfl
    · change shortEdges i k m n hl (firstTangent i k m a).snd = v (coordIndex.symm a)
      rw [firstTangent_snd]
      simp only [v, Equiv.apply_symm_apply]
      rfl
  have hvel : (fun l => G (MarkedDifference.coefficient i n (X (coordIndex l)))) = w + u := by
    funext l
    have hn := congrArg TrivSqZeroExt.snd (normalizedCoordinates_map j m (firstTangent i k m)
      (nextInverse i k m) (shortEdges i k m n hl) (coordIndex l))
    rw [funext hjet] at hn
    exact (full_face i k m n hl (coordIndex l)).trans (congrArg (· + u l) hn)
  exact restricted_face i k m n hl L M G (full_middle i k m n hl)
    (full_last i k m n hl) (congrFun hvel)

end Marked

end CycleQ2LiteralThreefoldDeRhamTestClass.MarkedFace
end

#print axioms CycleQ2LiteralThreefoldDeRhamTestClass.MarkedFace.familyEdge_face

noncomputable section
namespace CycleQ2LiteralThreefoldDeRhamTestClass.MarkedTotal

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 60000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open Module MvPolynomial CycleQ2IncidenceEtaleParameter CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldLiftDifference CycleQ2LiteralThreefoldDeformedCocycle
  CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
  CycleQ2LiteralThreefoldTriangleLifts.MarkedTriangle
open CycleQ2LiteralThreefoldChartLift.MarkedSpread
open CycleQ2GeometricExteriorSheaf (exteriorMap)
open CycleQ2LiteralThreefoldChartVolume.Relative (baseChangeWithD)
open scoped CycleQ2LiteralThreefoldTriangleLifts.MarkedTriangle

local instance (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    Algebra ParameterAlgebra (FullRing i k m n hl) := fullCoefficients i k m n hl

section Vertex
open CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.JacobianFrame
variable {K : Type} [CommRing K] (F d : MvPolynomial (Option (Fin 3)) K) (a : Fin 4)
abbrev vertexGradient := closedPoint F d (pderiv (finSuccEquiv 3 a) F)
abbrev vertexPatch := Localization.Away (vertexGradient F d a)

/-- The retained differentials freely generate the relative cotangent
module on the indicated vertex gradient patch. -/
theorem vertexBasis :
    ∃ b : Basis (Fin 3) (vertexPatch F d a) (KaehlerDifferential K (vertexPatch F d a)), ∀ l,
      b l = KaehlerDifferential.D K _ (algebraMap (Closed F d) (vertexPatch F d a)
        (closedPoint F d (X (finSuccEquiv 3 (a.succAbove l))))) := by
  let g := IsScalarTower.toAlgHom K (Closed F d) (vertexPatch F d a)
  refine exists_basis_on_closed F d g ?_ a ?_
  · change @Algebra.FormallyEtale (Closed F d) _ _ _ (algebraMap (Closed F d) (vertexPatch F d a)).toAlgebra
    rw [toAlgebra_algebraMap]
    exact Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (vertexGradient F d a))
  · exact IsLocalization.Away.algebraMap_isUnit (vertexGradient F d a)

theorem vertexFour_subsingleton :
    Subsingleton (⋀[vertexPatch F d a]^4 (KaehlerDifferential K (vertexPatch F d a))) := by
  obtain ⟨b, _⟩ := vertexBasis F d a
  constructor
  intro u v
  apply (b.exteriorPower 4).repr.injective
  ext s
  have h := Finset.card_le_univ s.1
  simp at h
end Vertex

abbrev Form (S : Type) [CommRing S] [Algebra ParameterAlgebra S] (n : ℕ) :=
  ⋀[S]^n (KaehlerDifferential ParameterAlgebra S)

def pull {A S : Type} [CommRing A] [CommRing S] [Algebra ParameterAlgebra A]
    [Algebra ParameterAlgebra S] (f : A →ₐ[ParameterAlgebra] S) (n : ℕ) : Form A n →+ Form S n :=
  (exteriorMap f.toRingHom (baseChangeWithD (AlgHom.id ℂ ParameterAlgebra)
    f.toRingHom f.commutes).val n).toAddMonoidHom

abbrev Three := ((i : Fin 4) → Form (FamilyChart i) 3) ×
  ((i : Fin 4) → (k : Fin 3) → Form (MarkedDifference.Ring i k) 2)
abbrev VertexFour := (i a : Fin 4) → Form (vertexPatch (familyEquation i) (denominator i) a) 4
abbrev PairThree := (i : Fin 4) → (k : Fin 3) → (a j : Fin 4) → Form (GradientPair.Patch i k a j) 3
structure Face where
  i : Fin 4
  k : Fin 3
  m : Fin 3
  n : Fin 3
  last_eq : (i.succAbove k).succAbove m = i.succAbove n

abbrev TripleTwo := (t : Face) → Form (FullRing t.i t.k t.m t.n t.last_eq) 2
abbrev Four := VertexFour × PairThree × TripleTwo

local instance (S : Type) [CommRing S] [Algebra ParameterAlgebra S] (n : ℕ) :
    AddCommGroup (Form S n) := inferInstanceAs (AddCommGroup (⋀[S]^n (KaehlerDifferential ParameterAlgebra S)))
local instance : AddCommGroup Three := Prod.instAddCommGroup
local instance : AddCommGroup VertexFour := Pi.addCommGroup
local instance : AddCommGroup PairThree := Pi.addCommGroup
local instance : AddCommGroup TripleTwo := Pi.addCommGroup
local instance : AddCommGroup Four := Prod.instAddCommGroup

/-- The degree-three chart and overlap terms of the moving test, with the
same sign convention as on the marked fiber. -/
def cochain : Three := (fun i => -familyChartThreeForm i, familyEdge)

private def pairSum {I J : Type} (V : I → Type) (E : I → J → Type) {W : Type}
    [∀ i, AddCommGroup (V i)] [∀ i k, AddCommGroup (E i k)] [AddCommGroup W]
    (i t : I) (k : J) (s : V i →+ W) (v : V t →+ W) (d : E i k →+ W) :
    ((∀ l, V l) × (∀ l m, E l m)) →+ W where
  toFun c := v (c.1 t) - s (c.1 i) - d (c.2 i k)
  map_zero' := by simp
  map_add' u v := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; abel

private def pairPackage {I J : Type} (V : I → Type) (E : I → J → Type) {W : Type}
    [∀ i, AddCommGroup (V i)] [∀ i k, AddCommGroup (E i k)] [AddCommGroup W]
    (i t : I) (k : J) (s : V i →+ W) (v : V t →+ W) (d : E i k →+ W)
    (x : ∀ l, V l) (e : ∀ l m, E l m) (h : d (e i k) = s (x i) - v (x t)) :
    {f : ((∀ l, V l) × (∀ l m, E l m)) →+ W // f (fun l => -x l, e) = 0} :=
  ⟨pairSum V E i t k s v d, by
    change v (-(x t)) - s (-(x i)) - d (e i k) = 0
    rw [map_neg, map_neg, neg_sub_neg, ← h, sub_self]⟩

private theorem edgeDerivative_apply {R S : Type} [CommRing R] [CommRing S]
    [Algebra ParameterAlgebra R] [Algebra ParameterAlgebra S] (φ : R →ₐ[ParameterAlgebra] S)
    (b : Basis (Fin 3) S (KaehlerDifferential ParameterAlgebra S)) (ω : Form R 2) :
    ((MarkedEdge.additive b).comp (pull φ 2)) ω = MarkedEdge.frameExteriorD2 b (exteriorMap φ.toRingHom
      (baseChangeWithD (AlgHom.id ℂ ParameterAlgebra) φ.toRingHom φ.commutes).val 2 ω) := rfl

private abbrev sourceVertexMap (i : Fin 4) (k : Fin 3) (a j : Fin 4) :
    Form (FamilyChart i) 3 →+ Form (GradientPair.Patch i k a j) 3 :=
  (CycleQ2LiteralThreefoldDeformedTransition.MarkedVolume.pull
    ((GradientPair.restrict i k a j).comp (MarkedDifference.sourceRestrictionAlg i k)) 3).toAddMonoidHom

private abbrev targetVertexMap (i : Fin 4) (k : Fin 3) (a j : Fin 4) :
    Form (FamilyChart (i.succAbove k)) 3 →+ Form (GradientPair.Patch i k a j) 3 :=
  (CycleQ2LiteralThreefoldDeformedTransition.MarkedVolume.pull
    ((GradientPair.restrict i k a j).comp (MarkedDifference.targetRestrictionAlg i k)) 3).toAddMonoidHom

private abbrev targetFrame (i : Fin 4) (k : Fin 3) (a j : Fin 4) :=
  (GradientPair.target_basis i k a j).choose

private abbrev edgeDerivativeMap (i : Fin 4) (k : Fin 3) (a j : Fin 4) :
    Form (MarkedDifference.Ring i k) 2 →+ Form (GradientPair.Patch i k a j) 3 :=
  (MarkedEdge.additive (K := ParameterAlgebra) (A := GradientPair.Patch i k a j)
    (targetFrame i k a j)).comp (pull (GradientPair.restrict i k a j) 2)

private theorem edgeDerivative_eq (i : Fin 4) (k : Fin 3) (a j : Fin 4) :
    edgeDerivativeMap i k a j (familyEdge i k) =
      sourceVertexMap i k a j (familyChartThreeForm i) -
        targetVertexMap i k a j (familyChartThreeForm (i.succAbove k)) :=
  (edgeDerivative_apply (GradientPair.restrict i k a j) (targetFrame i k a j) (familyEdge i k)).trans
    (GradientPair.pair_patch i k a j (targetFrame i k a j) (GradientPair.target_basis i k a j).choose_spec)

private def pairComponent (i : Fin 4) (k : Fin 3) (a j : Fin 4) :
    {f : Three →+ Form (GradientPair.Patch i k a j) 3 // f cochain = 0} :=
  pairPackage (I := Fin 4) (J := Fin 3) (fun l => (Form (FamilyChart l) 3 : Type))
    (fun l m => (Form (MarkedDifference.Ring l m) 2 : Type))
    (W := (Form (GradientPair.Patch i k a j) 3 : Type)) i (i.succAbove k) k
    (sourceVertexMap i k a j) (targetVertexMap i k a j) (edgeDerivativeMap i k a j)
    familyChartThreeForm familyEdge (edgeDerivative_eq i k a j)

def pairDifferential (i : Fin 4) (k : Fin 3) (a j : Fin 4) :
    Three →+ Form (GradientPair.Patch i k a j) 3 := (pairComponent i k a j).val

private def edgeSum {I J V W : Type} (E : I → J → Type) [AddCommGroup V]
    [∀ i k, AddCommGroup (E i k)] [AddCommGroup W]
    (i t : I) (k m n : J) (x : E i k →+ W) (y : E t m →+ W) (z : E i n →+ W) :
    (V × (∀ i k, E i k)) →+ W where
  toFun c := x (c.2 i k) + y (c.2 t m) - z (c.2 i n)
  map_zero' := by simp
  map_add' u v := by simp only [Prod.snd_add, Pi.add_apply, map_add]; abel

def tripleDifferential (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    Three →+ Form (FullRing i k m n hl) 2 :=
  edgeSum (V := (l : Fin 4) → Form (FamilyChart l) 3)
    (fun l p => Form (MarkedDifference.Ring l p) 2) i (i.succAbove k) k m n
    (pull (firstEdgeAlg i k m n hl) 2) (pull (middleEdgeAlg i k m n hl) 2) (pull (longEdgeAlg i k m n hl) 2)

private def collectMaps {U V I J L : Type} [AddCommGroup U] [AddCommGroup V]
    (W : I → J → I → I → Type) (Z : L → Type)
    [∀ i k a j, AddCommGroup (W i k a j)] [∀ f, AddCommGroup (Z f)]
    (p : ∀ i k a j, U →+ W i k a j) (t : ∀ f, U →+ Z f) :
    U →+ (V × (∀ i k a j, W i k a j) × (∀ f, Z f)) where
  toFun c := (0, fun i k a j => p i k a j c, fun f => t f c)
  map_zero' := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i k a j
      exact map_zero _
    · funext t
      exact map_zero _
  map_add' u v := by
    refine Prod.ext (zero_add _).symm (Prod.ext ?_ ?_)
    · funext i k a j
      exact map_add _ u v
    · funext t
      exact map_add _ u v

/-- The mixed differential of the marked relative chart calculations. Its
vertex component takes values in the zero fourth exterior powers on the
gradient charts. -/
def differential : Three →+ Four :=
  collectMaps (V := VertexFour) (fun i k a j => Form (GradientPair.Patch i k a j) 3)
    (fun f : Face => Form (FullRing f.i f.k f.m f.n f.last_eq) 2) pairDifferential
    (fun f => tripleDifferential f.i f.k f.m f.n f.last_eq)

theorem triple_closed (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    tripleDifferential i k m n hl cochain = 0 :=
  sub_eq_zero.mpr (CycleQ2LiteralThreefoldDeRhamTestClass.MarkedFace.familyEdge_face i k m n hl).symm

theorem pair_closed (i : Fin 4) (k : Fin 3) (a j : Fin 4) :
    pairDifferential i k a j cochain = 0 := (pairComponent i k a j).property

/-- The relative test has zero degree-four boundary on the marked vertex,
pair and triple charts. -/
theorem cochain_closed : differential cochain = 0 := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i k a j
    exact pair_closed i k a j
  · funext t
    exact triple_closed t.i t.k t.m t.n t.last_eq

def testCocycle : differential.ker := ⟨cochain, cochain_closed⟩

open CycleQ2LiteralThreefoldChartVolume
attribute [local instance] CycleQ2LiteralThreefoldDeRhamTestClass.totalThreeGroup

/-- Specialization on the chart and overlap components of the degree-three cochain. -/
def toMarkedFiber : Three →+ CycleQ2LiteralThreefoldDeRhamTestClass.TotalThree where
  toFun c := (fun i => familyExteriorSpecialization i 3 (c.1 i),
    fun i k => MarkedEdge.specializeForms i k (AlgHom.id ℂ _) 2 (c.2 i k))
  map_zero' := by
    apply Prod.ext
    · funext i
      exact map_zero _
    · funext i k
      exact map_zero _
  map_add' u v := by
    apply Prod.ext
    · funext i
      exact map_add _ _ _
    · funext i k
      exact map_add _ _ _

theorem toMarkedFiber_cochain :
    toMarkedFiber cochain = CycleQ2LiteralThreefoldDeRhamTestClass.testCochain := by
  apply Prod.ext
  · funext i
    change familyExteriorSpecialization i 3 (-familyChartThreeForm i) = -_
    rw [map_neg, familyChartThreeForm_seed]
  · funext i k
    exact familyEdge_seed i k (AlgHom.id ℂ _)

/-- The specialized test as an element of the original cycle group. -/
def specializedTestCocycle : CycleQ2LiteralThreefoldDeRhamTestClass.differential.ker :=
  ⟨toMarkedFiber testCocycle.1, by
    change CycleQ2LiteralThreefoldDeRhamTestClass.differential (toMarkedFiber cochain) = 0
    rw [toMarkedFiber_cochain]
    exact CycleQ2LiteralThreefoldDeRhamTestClass.testCochain_closed⟩

theorem specializedTestCocycle_eq :
    specializedTestCocycle = CycleQ2LiteralThreefoldDeRhamTestClass.testCocycle :=
  Subtype.ext toMarkedFiber_cochain

theorem specialized_hodgeComponent :
    CycleQ2LiteralThreefoldDeRhamTestClass.hodgeComponent specializedTestCocycle =
      CycleQ2LiteralThreefoldTestClass.ambientTestClass := by
  rw [specializedTestCocycle_eq, CycleQ2LiteralThreefoldDeRhamTestClass.hodgeComponent_testCocycle]

end CycleQ2LiteralThreefoldDeRhamTestClass.MarkedTotal
end

#print axioms CycleQ2LiteralThreefoldDeRhamTestClass.MarkedTotal.testCocycle
#print axioms CycleQ2LiteralThreefoldDeRhamTestClass.MarkedTotal.specialized_hodgeComponent

#print axioms CycleQ2LiteralThreefoldDeRhamTestClass.MarkedTotal.cochain_closed
#print axioms CycleQ2LiteralThreefoldDeRhamTestClass.MarkedTotal.toMarkedFiber_cochain
