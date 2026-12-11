import Proposal.GeometricProjectiveCoordinatePullback
import Proposal.OriginalComplexCubeRoot
import Proposal.GeometricDiagonalResidue
import Proposal.GeometricProtectedPencilDensity
import Proposal.GeometricSupportedUpperRank

/-! The order-three projection of the protected pole-three residue. The first
normal chart is stable, and its vertex form is fixed. All three projective
translates therefore have the same pullback at the protected field point. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 500000
noncomputable section
namespace CycleQ2ProtectedPencilProjector
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2DiagonalResidue CycleQ2WeightedHorizontal CycleQ2TriplePoleVertex
open CycleQ2WeightedEdgeOrientation (I signed)
open CycleQ2WeightedVertexOrientation (vertexOdd)

private theorem normal_derivative {k : Type} [Field k] {t : I → k} {i : I}
    (hi : t i = 1) {c : k} {q : MvPolynomial I k} (hq : diagonal t q = C c * q) :
    diagonal t (pderiv i q) = C c * pderiv i q := by
  simpa only [hi, map_one, one_mul] using first_factor t i q c hq

theorem fixed_normal_vertex {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (g : A →ₐ[k] A) (t : I → k) (x u : I → A) (w : I → ℕ) (i : I) (hi : t i = 1)
    (hxy : g ∘ x = moved t x) (f p : MvPolynomial I k) (c : k)
    (hf : diagonal t f = f) (hp : diagonal t p = C c * p) (hdet : c * ∏ j, t j = 1)
    (hu : u i * aeval x (pderiv i f) = 1) :
    deRhamMap g 3 (poleThreeVertex w (aeval x) f p u i) = poleThreeVertex w (aeval x) f p u i := by
  let s := fun j => algebraMap k A (t j)
  have heval {q : MvPolynomial I k} {b : k} (hq : diagonal t q = C b * q) :
      g (aeval x q) = algebraMap k A b * aeval x q := by
    rw [comp_aeval_apply]
    change aeval (g ∘ x) q = _
    rw [hxy, ev_move, hq, map_mul, aeval_C]
  have hf₀ : diagonal t f = C 1 * f := by simpa using hf
  have hf₂ := normal_derivative hi (normal_derivative hi hf₀)
  have hp₁ := normal_derivative hi hp
  have hinv : g (u i) = u i := by
    simpa only [hi, map_one, one_mul] using mapped_inverse g t x hxy f hf i (u i) hu
  let a := vertexCoefficient (aeval x p) (fun j => aeval x (pderiv j p)) u
    (fun j l => aeval x (pderiv j (pderiv l p))) (fun j l => aeval x (pderiv j (pderiv l f)))
    (fun j l m => aeval x (pderiv j (pderiv l (pderiv m f)))) i
  have ha : g a = algebraMap k A c * a := by
    dsimp only [a, vertexCoefficient]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hinv, heval hp, heval hp₁,
      heval (normal_derivative hi hp₁), heval hf₂, heval (normal_derivative hi hf₂), map_one, one_mul]
    ring
  let j := i.succAbove 0
  let l := [i.succAbove 1, i.succAbove 2, i.succAbove 3]
  have hsc : algebraMap k A c * ((j :: l).map s).prod = 1 := by
    have h := congrArg (algebraMap k A) hdet
    rw [map_mul, map_prod, map_one, Fin.prod_univ_succAbove s i] at h
    simpa [s, j, l, hi, Fin.prod_univ_succ] using h
  simp only [poleThreeVertex, aeval_X]
  change deRhamMap g 3 (a • signed (vertexOdd i) (chartForm k w x j l)) = _
  have hvol : deRhamMap g 3 (chartForm k w x j l) = ((j :: l).map s).prod • chartForm k w x j l := by
    change deRhamMap g l.length _ = _
    rw [chartForm_map, hxy, chart_factor]
  rw [deRhamMap_smul, ha]
  change _ = a • signed (vertexOdd i) (chartForm k w x j l)
  cases vertexOdd i <;> simp only [signed, ite_true, ite_false, Bool.false_eq_true, map_neg,
    hvol, smul_neg, smul_smul, mul_right_comm (algebraMap k A c) a, hsc, one_mul]
open AlgebraicGeometry CategoryTheory MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GenericOrbitAction
open CycleQ2DiagonalResidue
open CycleQ2ProtectedPencilAtlas
open CycleQ2ProtectedPencilPoint (U x u firstPatch)
open CycleQ2GeometricHodgeThreefold (equation equation_homogeneous)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2PencilFiberBoundary (F)

variable (z : F) (hz : z ^ 3 = 1)
abbrev rotation : T ⟶ T := (modelIso coefficients z hz).hom
theorem rotation_over : rotation z hz ≫ structureMap = structureMap := model_over coefficients z hz

private theorem patch_stable : U ≤ rotation z hz ⁻¹ᵁ U :=
  (model_preimage_gradient coefficients z hz 0 0).ge

private theorem chart_vertex_fixed :
    deRhamMap (secPullback (rotation_over z hz) (patch_stable z hz)) 3
      (atlas.chartVertex p 0 U (atlas.le_chart firstPatch) firstPatch) =
        atlas.chartVertex p 0 U (atlas.le_chart firstPatch) firstPatch := by
  let t := markedChartScale z 0
  let g := secPullback (rotation_over z hz) (patch_stable z hz)
  have hxy : g ∘ x = moved t x := by
    funext j
    change (rotation z hz).appLE U U _ (CycleQ2WeightedChartTransition.evaluateAlg coefficients 0 U _ (X j)) =
      algebraMap F (Sec structureMap U) (t j) * x j
    rw [show t j = coordinateScale z j * (coordinateScale z (0 : Fin 5) ^ 2) ^ geometricWeight j from mul_comm _ _]
    exact normalized_coordinate_pullback coefficients z hz 0 j U U _ _ (patch_stable z hz)
  have hf := marked_chart_characters z hz 0 (equation coefficients)
    (equation_homogeneous coefficients) (equation_fixed coefficients z hz)
  have hp : diagonal (physical z) p = C z * p := by
    rw [physical_eq]
    have hc : z * (z^2 * z^2 * z) = 1 := by linear_combination (z^3+1)*hz
    calc
      _ = C (z * (z^2 * z^2 * z)) * CycleQ2SeedCyclicAction.polynomialAction z p := by rw [hc,map_one,one_mul]
      _ = _ := by rw [map_mul, mul_assoc, (projective_characters z hz).2]
  have hdeg : ((physical z 0)^2)^12 = 1 := by
    have hc : physical z 0 ^ 3 = 1 := coordinateScale_cube z hz 0
    rw [← pow_mul, show 2*12 = 3*8 by decide, pow_mul, hc, one_pow]
  have ht : t 1 = 1 := by
    change ((z^2)^2) ^ 1 * z^2 = 1
    rw [pow_one]
    linear_combination (z^3+1)*hz
  exact fixed_normal_vertex g t x u geometricWeight 1 ht hxy (equation coefficients) p z hf.1
    (character_inFrame geometricWeight (physical z) _ p numerator_homogeneous z hp hdeg) hf.2.2
    (atlas.inverse firstPatch 0 U _ le_rfl)

open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2ProtectedProjectiveSupport (fieldCover)
open CycleQ2AffineResidueEvaluation (specBase)
local instance : T.IsSeparated := by change (Proj _).IsSeparated; infer_instance

abbrev rotateClass : H_dR (X := T) structureMap ⟨cover⟩ 3 →ₗ[F] H_dR (X := T) structureMap ⟨cover⟩ 3 :=
  H_dR_pullback (X := T) (Y := T) (rotation_over z hz) ⟨cover⟩ ⟨cover⟩ 3

private theorem translate_at_chart {K : Type} [Field K] {Y X : Scheme} [Y.IsSeparated] [X.IsSeparated]
    {s : Y ⟶ Spec (CommRingCat.of K)} {sx : X ⟶ Spec (CommRingCat.of K)} {C₀ : FinAffineCover Y}
    {f : MvPolynomial (Fin 5) K} (D : CycleQ2TriplePoleAtlas.Atlas s C₀ f)
    (hf : f.IsWeightedHomogeneous geometricWeight 6) (p : MvPolynomial (Fin 5) K)
    (hp : p.IsWeightedHomogeneous geometricWeight 12) (i : Fin C₀.m)
    (g : Y ⟶ Y) (hg : g ≫ s = s) (stable : C₀.open_ i ≤ g ⁻¹ᵁ C₀.open_ i)
    (fixed : deRhamMap (secPullback hg stable) 3 (D.chartVertex p (D.chart i) _ (D.le_chart i) i) =
      D.chartVertex p (D.chart i) _ (D.le_chart i) i)
    (B : FinAffineCover X) (j : X ⟶ Y) (hj : j ≫ s = sx) (hin : ⊤ ≤ j ⁻¹ᵁ C₀.open_ i) :
    ∀ (x : H_dR s ⟨C₀⟩ 3) (_ : x = D.residueClass hf p hp)
      (P : H_dR s ⟨C₀⟩ 3 →ₗ[K] H_dR s ⟨C₀⟩ 3) (_ : P = H_dR_pullback hg ⟨C₀⟩ ⟨C₀⟩ 3),
      H_dR_pullback hj ⟨B⟩ ⟨C₀⟩ 3 (P x) = H_dR_pullback hj ⟨B⟩ ⟨C₀⟩ 3 x := by
  rintro x rfl P rfl
  let U := C₀.open_ i
  have hjg : (j ≫ g) ≫ s = sx := by rw [Category.assoc, hg, hj]
  have hjgU : ⊤ ≤ (j ≫ g) ⁻¹ᵁ U := hin.trans (j.preimage_mono stable)
  have hsec : (secPullback hj hin).comp (secPullback hg stable) =
      secPullback hjg hjgU := by
    ext b
    exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE j g U U ⊤ stable hin) b
  have he : D.pulledVertex p hjg i hjgU = D.pulledVertex p hj i hin := by
    unfold CycleQ2TriplePoleAtlas.Atlas.pulledVertex
    rw [← hsec, deRhamMap_comp, LinearMap.comp_apply, fixed]
  have hmk {a b : deRhamModule K (Sec sx ⊤) 3}
      (ha : deRhamDiff K _ 3 a = 0) (hb : deRhamDiff K _ 3 b = 0) (h : a = b) :
      (deRhamComplex K _).mkH 3 a ha = (deRhamComplex K _).mkH 3 b hb := by subst b; rfl
  change ((H_dR_pullback hj ⟨B⟩ ⟨C₀⟩ 3).comp (H_dR_pullback hg ⟨C₀⟩ ⟨C₀⟩ 3)) (D.residueClass hf p hp) = _
  rw [← H_dR_pullback_comp]
  rw [D.pullback_residueClass _ _ _ hjg i hjgU B ⟨B⟩,
    D.pullback_residueClass _ _ _ hj i hin B ⟨B⟩, hmk _ _ he]

private theorem rotate_at (j : Spec (CommRingCat.of E) ⟶ T) (hj : j ≫ structureMap = specBase F E)
    (hin : ⊤ ≤ j ⁻¹ᵁ U) :
    H_dR_pullback (Y := T) hj ⟨fieldCover⟩ ⟨cover⟩ 3 (rotateClass z hz projectiveResidue) =
      H_dR_pullback (Y := T) hj ⟨fieldCover⟩ ⟨cover⟩ 3 projectiveResidue := by
  have fixed : deRhamMap (secPullback (rotation_over z hz) (patch_stable z hz)) 3
      (atlas.chartVertex p (atlas.chart firstPatch) (cover.open_ firstPatch) (atlas.le_chart firstPatch) firstPatch) =
        atlas.chartVertex p (atlas.chart firstPatch) (cover.open_ firstPatch) (atlas.le_chart firstPatch) firstPatch :=
    chart_vertex_fixed z hz
  have h := @translate_at_chart F _ T (Spec (CommRingCat.of E)) _ _ structureMap (specBase F E) cover
    (equation coefficients) atlas (equation_homogeneous coefficients) p numerator_homogeneous firstPatch
    (rotation z hz) (rotation_over z hz) (patch_stable z hz) fixed fieldCover j hj hin
    projectiveResidue rfl (rotateClass z hz) rfl
  exact h

private theorem twice_at_chart {K : Type} [Field K] {Y X : Scheme} [Y.IsSeparated] [X.IsSeparated]
    {s : Y ⟶ Spec (CommRingCat.of K)} {sx : X ⟶ Spec (CommRingCat.of K)}
    (hY : Nonempty (FinAffineCover Y)) (hX : Nonempty (FinAffineCover X))
    (g : Y ⟶ Y) (hg : g ≫ s = s) (U : Y.Opens) (stable : U ≤ g ⁻¹ᵁ U)
    (a : H_dR s hY 3) (P : H_dR s hY 3 →ₗ[K] H_dR s hY 3)
    (hP : P = H_dR_pullback hg hY hY 3)
    (once : ∀ (j : X ⟶ Y) (hj : j ≫ s = sx), ⊤ ≤ j ⁻¹ᵁ U →
      H_dR_pullback hj hX hY 3 (P a) = H_dR_pullback hj hX hY 3 a)
    (j : X ⟶ Y) (hj : j ≫ s = sx) (hi : ⊤ ≤ j ⁻¹ᵁ U) :
    let r := H_dR_pullback hj hX hY 3
    r (P a) = r a ∧ r (P (P a)) = r a := by
  subst P
  have hjg : (j ≫ g) ≫ s = sx := by rw [Category.assoc, hg, hj]
  have hgn : ⊤ ≤ (j ≫ g) ⁻¹ᵁ U := hi.trans (j.preimage_mono stable)
  have h := once j hj hi
  refine ⟨h, ?_⟩
  have hc := H_dR_pullback_comp hj hg hX hY hY 3
  exact (LinearMap.congr_fun hc _).symm.trans
    ((once (j ≫ g) hjg hgn).trans ((LinearMap.congr_fun hc a).trans h))

/-- The field-point restriction sees the same protected class after either rotation. -/
theorem field_translates :
    let r := H_dR_pullback (Y := T) CycleQ2ProtectedPencilPoint.point_over ⟨fieldCover⟩ ⟨cover⟩ 3
    let g := rotateClass z hz
    r (g projectiveResidue) = r projectiveResidue ∧
      r (g (g projectiveResidue)) = r projectiveResidue := by
  exact @twice_at_chart F _ T (Spec (CommRingCat.of E)) _ _ structureMap (specBase F E)
    ⟨cover⟩ ⟨fieldCover⟩ (rotation z hz) (rotation_over z hz) U (patch_stable z hz)
    projectiveResidue (rotateClass z hz) rfl (rotate_at z hz)
    CycleQ2ProtectedPencilPoint.point CycleQ2ProtectedPencilPoint.point_over CycleQ2ProtectedPencilPoint.in_patch

open CycleQ2SupportedFrame (orderThreeAverage cohomologyPullback_cube)

private theorem fixed_average {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (g : V →ₗ[K] V) (a : V) (h : g (g (g a)) = a) :
    g (orderThreeAverage g a) = orderThreeAverage g a := by
  change g ((3 : K)⁻¹ • (a + g a + g (g a))) = (3 : K)⁻¹ • (a + g a + g (g a))
  rw [map_smul, map_add, map_add, h]
  congr 1
  abel

private theorem restrict_average {K V W : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (g : V →ₗ[K] V) (r : V →ₗ[K] W) (a : V) (h₁ : r (g a) = r a) (h₂ : r (g (g a)) = r a) :
    r (orderThreeAverage g a) = r a := by
  change r ((3 : K)⁻¹ • (a + g a + g (g a))) = r a
  rw [map_smul, map_add, map_add, h₁, h₂, add_assoc, ← three_nsmul, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat,
    inv_smul_smul₀ (by norm_num : (3:K) ≠ 0)]

/-- Generic vanishing for an ordinary de Rham class supported on a proper closed subset. -/
private theorem vanish_at_point {K : Type} [Field K] {Y X : Scheme} [Y.IsSeparated] [X.IsSeparated]
    {s : Y ⟶ Spec (CommRingCat.of K)} {sx : X ⟶ Spec (CommRingCat.of K)}
    (hY : Nonempty (FinAffineCover Y)) (hX : Nonempty (FinAffineCover X))
    (j : X ⟶ Y) (hj : j ≫ s = sx) (V : Y.Opens) (inside : ∀ x, j x ∈ V)
    (hV : Nonempty (FinAffineCover V.toScheme)) (a : H_dR s hY 3)
    (ha : H_dR_pullback (f := V.ι) (sY := s) rfl hV hY 3 a = 0) :
    H_dR_pullback hj hX hY 3 a = 0 := by
  have hr : Set.range j ⊆ Set.range V.ι := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨_,inside y⟩,rfl⟩
  let k := IsOpenImmersion.lift V.ι j hr
  have hk : k ≫ V.ι = j := IsOpenImmersion.lift_fac _ _ _
  have ho : k ≫ (V.ι ≫ s) = sx := by rw [← Category.assoc, hk, hj]
  have h := LinearMap.congr_fun (H_dR_pullback_comp ho (show V.ι ≫ s = _ from rfl) hX hV hY 3) a
  rw [LinearMap.comp_apply,ha,map_zero] at h
  simpa only [hk] using h

open CycleQ2ProtectedPencilPoint (point point_over)
open CycleQ2ProtectedPencilDensity (fieldPoint_in_open)
open CycleQ2ProtectedProjectiveSupport (certificate_of_projective_vanishing zeroRestriction VanishesAtField)
private theorem zero_of_class {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {Y : Scheme} [Y.IsSeparated] {s : Y ⟶ Spec (CommRingCat.of k)} {V : FinAffineCover Y}
    {f : MvPolynomial (Fin 5) k} (D : CycleQ2TriplePoleAtlas.Atlas s V f)
    (hf : f.IsWeightedHomogeneous CycleQ2DoublePoleWeights.sexticWeight 6)
    (p : MvPolynomial (Fin 5) k) (hp : p.IsWeightedHomogeneous CycleQ2DoublePoleWeights.sexticWeight 12)
    {j : Spec (CommRingCat.of A) ⟶ Y} (hj : j ≫ s = CycleQ2AffineResidueEvaluation.specBase k A)
    (U : FinAffineCover (Spec (CommRingCat.of A))) (a : H_dR s ⟨V⟩ 3)
    (ha : a = D.residueClass hf p hp) (hz : H_dR_pullback hj ⟨U⟩ ⟨V⟩ 3 a = 0) :
    zeroRestriction D hf p hp hj U := by subst a; exact hz

private theorem zero_at_field (h : H_dR_pullback (Y := T) point_over ⟨fieldCover⟩ ⟨cover⟩ 3 projectiveResidue = 0) :
    VanishesAtField := by
  exact @zero_of_class F E _ _ _ T _ structureMap cover _ atlas
    (CycleQ2GeometricHodgeThreefold.equation_homogeneous coefficients) p numerator_homogeneous point point_over
    fieldCover projectiveResidue rfl h
local instance : CommSemiring F := (inferInstance : Field F).toCommSemiring

/-- The invariant projection of the actual protected projective class. -/
def projectedResidue := orderThreeAverage (rotateClass z hz) projectiveResidue

private theorem fixed_projective_average {K : Type} [Field K] {Y : Scheme} [Y.IsSeparated]
    (s : Y ⟶ Spec (CommRingCat.of K)) (hY : Nonempty (FinAffineCover Y))
    (g : Y ⟶ Y) (hg : g ≫ s = s) (cube : (g ≫ g) ≫ g = 𝟙 Y)
    (P : H_dR s hY 3 →ₗ[K] H_dR s hY 3) (hP : P = H_dR_pullback hg hY hY 3)
    (a : H_dR s hY 3) : P (orderThreeAverage P a) = orderThreeAverage P a := by
  subst P
  exact fixed_average _ _ (cohomologyPullback_cube s hY g hg cube 3 a)

theorem projected_fixed : rotateClass z hz (projectedResidue z hz) = projectedResidue z hz := by
  unfold projectedResidue
  exact @fixed_projective_average F _ T _ structureMap ⟨cover⟩ (rotation z hz) (rotation_over z hz)
    (model_cube coefficients z hz) (rotateClass z hz) rfl projectiveResidue

theorem restriction_projected :
    H_dR_pullback (Y := T) point_over ⟨fieldCover⟩ ⟨cover⟩ 3 (projectedResidue z hz) =
      H_dR_pullback (Y := T) point_over ⟨fieldCover⟩ ⟨cover⟩ 3 projectiveResidue :=
  restrict_average (rotateClass z hz) _ _ (field_translates z hz).1 (field_translates z hz).2

private def SupportedClass {K : Type} [Field K] {Y : Scheme} [Y.IsSeparated]
    (s : Y ⟶ Spec (CommRingCat.of K)) (hY : Nonempty (FinAffineCover Y)) (a : H_dR s hY 3) : Prop :=
  ∃ (V : Y.Opens) (_ : Dense (V : Set Y)) (hV : Nonempty (FinAffineCover V.toScheme)),
    H_dR_pullback (f := V.ι) (sY := s) rfl hV hY 3 a = 0

private theorem zero_of_supported {K : Type} [Field K] {Y X : Scheme} [Y.IsSeparated] [X.IsSeparated]
    {s : Y ⟶ Spec (CommRingCat.of K)} {sx : X ⟶ Spec (CommRingCat.of K)}
    (hY : Nonempty (FinAffineCover Y)) (hX : Nonempty (FinAffineCover X))
    (j : X ⟶ Y) (hj : j ≫ s = sx) (inside : ∀ (V : Y.Opens), Dense (V : Set Y) → ∀ x, j x ∈ V)
    (a : H_dR s hY 3) (hs : SupportedClass s hY a) : H_dR_pullback hj hX hY 3 a = 0 := by
  obtain ⟨V, hd, hV, h⟩ := hs
  exact vanish_at_point hY hX j hj V (inside V hd) hV a h

/-- Vanishing on a dense open of the protected pencil fiber. -/
def Supported (a : H_dR (X := T) structureMap ⟨cover⟩ 3) : Prop :=
  @SupportedClass F _ T _ structureMap ⟨cover⟩ a

private theorem projected_zero_at_point (hs : Supported (projectedResidue z hz)) :
    H_dR_pullback (Y := T) point_over ⟨fieldCover⟩ ⟨cover⟩ 3 (projectedResidue z hz) = 0 :=
  @zero_of_supported F _ T (Spec (CommRingCat.of E)) _ _ structureMap (specBase F E)
    ⟨cover⟩ ⟨fieldCover⟩ point point_over fieldPoint_in_open (projectedResidue z hz) hs

private theorem original_zero_at_point
    (h : H_dR_pullback (Y := T) point_over ⟨fieldCover⟩ ⟨cover⟩ 3 (projectedResidue z hz) = 0) :
    VanishesAtField :=
  zero_at_field ((restriction_projected z hz).symm.trans h)

/-- Divisor support of the projected class gives the original certificate. -/
theorem certificate_of_projected_support (hs : Supported (projectedResidue z hz)) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  certificate_of_projective_vanishing (original_zero_at_point z hz (projected_zero_at_point z hz hs))

/-- The divisor-support conclusion of the invariant-sector theorem on the protected generic fiber. -/
def InvariantSectorSupported : Prop :=
  ∀ a : H_dR (X := T) structureMap ⟨cover⟩ 3, rotateClass z hz a = a → Supported a

theorem certificate_of_invariant_sector_support (hs : InvariantSectorSupported z hz) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  certificate_of_projected_support z hz (hs (projectedResidue z hz) (projected_fixed z hz))

/-- The generator uses the same complex cube root as the marked family. -/
abbrev generatorRoot : F := algebraMap ℂ F CycleQ2LinkageComponentAlgebra.complexRoot

theorem generatorRoot_primitive : IsPrimitiveRoot generatorRoot 3 :=
  CycleQ2LinkageComponentAlgebra.complexRoot_primitive.map_of_injective (algebraMap ℂ F).injective

end CycleQ2ProtectedPencilProjector
end

#print axioms CycleQ2ProtectedPencilProjector.field_translates
#print axioms CycleQ2ProtectedPencilProjector.certificate_of_invariant_sector_support
