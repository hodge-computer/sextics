import Proposal.IncidenceMarkedDegree

/-!
# The unramified chart at every generic point of the incidence curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The unramified chart on the marked seed curve

On the plane X₃ = 0, the seed equations make the exceptional points
X₀ w = 0 algebraic in projective coordinates. No such point can lie on
a section with independent coefficients, because the matrix has an
active entry at every curve point.
-/

noncomputable section
namespace CycleQ2IncidenceVertical

open MvPolynomial
open CycleQ2IncidenceDehomogenizedChart
open CycleQ2LiteralAbelJacobiBertiniMinor
open CycleQ2RelativeCurveChart
open SmoothSeedTransverse (seed entry row row_expansion)
open CycleQ2FirstOrderCurveChartFlat CycleQ2LiteralAbelJacobiSeedLiftPoints
open CycleQ2IncidenceChartSeedFiber
open CycleQ2IncidenceEquations
open CycleQ2GeometricIncidenceProj
open CycleQ2IncidenceImageLine
open CycleQ2IncidenceJacobianNaturality
open CycleQ2IncidencePolynomialJacobianBinding

variable {L : Type} [Field L] [CharZero L]

private theorem cubic_algebraic {a b u z : L} (ha : IsAlgebraic ℚ a)
    (hb : IsAlgebraic ℚ b) (hu : IsAlgebraic ℚ u) (hne : u ≠ 0)
    (h : b + a * z ^ 2 - u * z ^ 3 = 0) : IsAlgebraic ℚ z := by
  let K := algebraicClosure ℚ L
  let c : K := ⟨a, mem_algebraicClosure_iff.mpr ha⟩
  let d : K := ⟨b, mem_algebraicClosure_iff.mpr hb⟩
  let e : K := ⟨u, mem_algebraicClosure_iff.mpr hu⟩
  refine IsAlgebraic.restrictScalars ℚ (S := K)
    ⟨Polynomial.C d + Polynomial.C c * Polynomial.X ^ 2 -
      Polynomial.C e * Polynomial.X ^ 3, ?_, ?_⟩
  · intro hz
    have eq := congrArg (fun p : Polynomial K => p.coeff 3) hz
    norm_num [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at eq
    exact hne (congrArg (fun x : K => (x : L)) eq)
  · simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h

/-- Divide by X₂ on the common exceptional locus. Its vanishing would
force all four weight-one coordinates to vanish. -/
private theorem exceptional_algebraic (x : Fin 4 → L) (w u : L) (i : Fin 4) (hi : x i = 1)
    (hu : u ^ 2 = -1) (h₃ : x 3 = 0) (hex : x 0 = 0 ∨ w = 0)
    (hf : x 0 ^ 6 + x 2 ^ 6 + w ^ 3 = 0)
    (hh : x 2 ^ 3 + x 0 * x 1 ^ 2 + x 0 ^ 3 - u * x 1 ^ 3 = 0) :
    (∀ j, IsAlgebraic ℚ (x j)) ∧ IsAlgebraic ℚ w := by
  have hu₀ : u ≠ 0 := by rintro rfl; norm_num at hu
  have hua : IsAlgebraic ℚ u := IsAlgebraic.of_pow (n := 2) (by decide)
    (by rw [hu]; exact (isAlgebraic_one (R := ℚ) (A := L)).neg)
  have h₂ : x 2 ≠ 0 := by
    intro h₂
    have h₀ : x 0 = 0 := hex.elim id fun hw => by simpa [h₂, hw] using hf
    have h₁ : x 1 = 0 := by simpa [h₀, h₂, hu₀] using hh
    fin_cases i <;> simp [h₀, h₁, h₂, h₃] at hi
  have h₀ : IsAlgebraic ℚ (x 0 / x 2) := by
    rcases hex with hx | hx
    · rw [hx, zero_div]
      exact isAlgebraic_zero
    have h : (x 0 / x 2) ^ 6 = -1 := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ h₂)]
      rw [hx] at hf
      linear_combination hf
    exact IsAlgebraic.of_pow (n := 6) (by decide) (by rw [h]; exact (isAlgebraic_one (R := ℚ) (A := L)).neg)
  have h₁ : IsAlgebraic ℚ (x 1 / x 2) := by
    apply cubic_algebraic h₀ ((isAlgebraic_one (R := ℚ) (A := L)).add (h₀.pow 3)) hua hu₀
    field_simp
    linear_combination hh
  have h (j : Fin 4) : IsAlgebraic ℚ (x j / x 2) := by
    fin_cases j <;> simp [h₀, h₁, h₂, h₃, isAlgebraic_zero, isAlgebraic_one]
  have ha := h i
  rw [hi, one_div] at ha
  have h₂a : IsAlgebraic ℚ (x 2) := by simpa using ha.inv
  have hx (j) : IsAlgebraic ℚ (x j) := by simpa [h₂] using (h j).mul h₂a
  refine ⟨hx, IsAlgebraic.of_pow (n := 3) (by decide) ?_⟩
  rw [eq_neg_of_add_eq_zero_right hf]
  exact (((hx 0).pow 6).add (h₂a.pow 6)).neg

variable [Algebra ℂ L]

/-- An active row of the seed matrix gives a nontrivial relation among the
section coefficients if the chart coordinates are all algebraic. -/
private theorem not_algebraic (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (i : Fin 4)
    (a b : Fin 3) (x : Option (Fin 3) → L)
    (hr : aeval x (row i t a) = 0) (hn : aeval x (entry i a b) ≠ 0)
    (hx : ∀ j, IsAlgebraic ℚ (x j)) : False := by
  let K := algebraicClosure ℚ L
  let v : Option (Fin 3) → K := fun j => ⟨x j, mem_algebraicClosure_iff.mpr (hx j)⟩
  let u (j : Fin 3) := aeval v (dehomogenize i (rawSeedMatrix (57 : ℚ) a j))
  have hu (j) : algebraMap K L (u j) = aeval x (entry i a j) := by
    have he := congrArg (fun M => M a j) (map_rawSeedMatrix (algebraMap ℚ ℂ) (57 : ℚ))
    change map (algebraMap ℚ ℂ) (rawSeedMatrix 57 a j) =
      rawSeedMatrix ((algebraMap ℚ ℂ) 57) a j at he
    rw [map_ofNat] at he
    rw [entry, CycleQ2SeedConeSection.pointMatrixPolynomial_seed, ← he,
      ← map_dehomogenize, aeval_map_algebraMap, show x = algebraMap K L ∘ v from rfl,
      aeval_algebraMap_apply]
  let g := IsScalarTower.toAlgHom ℚ ℂ L
  have hi := ((g.algebraicIndependent_iff g.injective).mpr ht).extendScalars K
  have h : ∑ j, u j • (g ∘ t) j = 0 := by
    rw [row_expansion, map_sum] at hr
    simp only [map_mul, aeval_C] at hr
    simp only [Algebra.smul_def, hu, mul_comm (aeval x _)]
    exact hr
  apply hn
  rw [← hu, Fintype.linearIndependent_iff.mp hi.linearIndependent u h b, map_zero]

/-- Physical weight-two coordinate in the shifted affine coordinates. -/
def weightTwo (i : Fin 4) : ChartPolynomial ℂ := X none - linearCoordinate i 2 ^ 2

private theorem bad_point (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (i : Fin 4) (a b : Fin 3) (x : Option (Fin 3) → L)
    (hs : ∀ n, aeval x (dehomogenizedEquations seed i n) = 0)
    (hr : aeval x (row i t a) = 0) (hn : aeval x (entry i a b) ≠ 0)
    (h₃ : aeval x (linearCoordinate (S := ℂ) i 3) = 0)
    (hex : aeval x (linearCoordinate (S := ℂ) i 0) = 0 ∨ aeval x (weightTwo i) = 0) : False := by
  let y (j) := aeval x (linearCoordinate (S := ℂ) i j)
  let w := aeval x (weightTwo i)
  let u := algebraMap ℂ L Complex.I
  have hu : u ^ 2 = -1 := by unfold u; rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hH := hs 1
  change aeval x (dehomogenize i (pointEquationH seed)) = 0 at hH
  rw [literal_pointEquationH] at hH
  have hF := hs 0
  change aeval x (dehomogenize i (pointEquationF seed)) = 0 at hF
  rw [literal_pointEquationF, smoothF, map_add, map_mul, map_add, map_mul, hH, zero_mul,
    add_zero, CycleQ2IncidenceEquations.seedG, CycleQ2SegreSeed.seedG_expanded] at hF
  have h3 : y 3 = 0 := h₃
  have he (j : Fin 5) : aeval x (dehomogenize (S := ℂ) i (X j)) =
      ![y 0, y 1, y 2, y 3, w] j := by
    induction j using Fin.lastCases with
    | last => rw [dehomogenize_last]; rfl
    | cast j => rw [dehomogenize_castSucc]; fin_cases j <;> rfl
  simp [smoothH, smoothB, smoothA, algHom_C, he, h3] at hF hH
  obtain ⟨hy, hw'⟩ := exceptional_algebraic y w u i (by simp [y]) hu h3 hex hF hH
  apply not_algebraic t ht i a b x hr hn
  rintro (_ | j)
  · have heq : x none = w + y 2 ^ 2 := by simp [w, y, weightTwo]
    rw [heq]
    exact hw'.add ((hy 2).pow 2)
  · simpa [y] using hy (i.succAbove j)

attribute [local instance] CycleQ2RelativeCurveChartFiber.seedCurveChartCommRing

/-- On any seed chart, if X₃ vanishes then both X₀ and w are nonzero. -/
theorem seed_chart (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (i : Fin 4)
    (z : PrimeSpectrum (AffineCurveChart seed t i))
    (h₃ : polynomialMap t i (linearCoordinate i 3) ∈ z.asIdeal) :
    polynomialMap t i (linearCoordinate i 0) ∉ z.asIdeal ∧
      polynomialMap t i (weightTwo i) ∉ z.asIdeal := by
  obtain ⟨p, hp⟩ := exists_seedPivot_notMem t i z
  let : z.asIdeal.IsPrime := z.isPrime
  let L := Ideal.ResidueField (R := AffineCurveChart seed t i) z.asIdeal
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let φ : AffineCurveChart seed t i →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ _ _
  let x := polynomialPoint t i φ ∘ X
  have hz (f : ChartPolynomial ℂ) : aeval x f = 0 ↔ polynomialMap t i f ∈ z.asIdeal := by
    rw [show x = polynomialPoint t i φ ∘ X from rfl, ← aeval_unique, polynomialPoint_apply]
    exact Ideal.algebraMap_residueField_eq_zero
  rw [seedPivot, affineMatrixEntry_polynomial] at hp
  have hn : aeval x (entry i p.1 p.2) ≠ 0 := mt (hz _).mp hp
  have h := bad_point t ht i p.1 p.2 x (surface_aeval t i φ) (row_aeval t i φ p.1) hn ((hz _).mpr h₃)
  exact ⟨fun he => h (.inl ((hz _).mpr he)), fun he => h (.inr ((hz _).mpr he))⟩

open CycleQ2MarkedGradientCover (den)
open CycleQ2MarkedPivotAlgebra (pivotDerivative derivative_dehomogenize)
open CycleQ2LiteralAbelJacobiEquations (seedF)
open CycleQ2LiteralAbelJacobiContraction (toCurve)

private theorem derivative :
    pderiv (4 : Fin 5) (pointEquationF seed) = 3 * X 4 ^ 2 := by
  rw [literal_pointEquationF]
  simp [smoothF, smoothK, smoothH, smoothA, smoothB, CycleQ2IncidenceEquations.seedG,
    CycleQ2SegreSeed.seedG_expanded]

private theorem vertical :
    pivotDerivative 0 none (seedF 0) = 3 * weightTwo 0 ^ 2 := by
  rw [seedF, derivative_dehomogenize]
  change dehomogenize (S := ℂ) 0 (pderiv (4 : Fin 5) (pointEquationF seed)) = _
  rw [derivative, map_mul, map_ofNat, map_pow]
  exact congrArg (fun z : ChartPolynomial ℂ => 3 * z ^ 2) (dehomogenize_last 0)

/-- The last homogeneous partial is a unit at every seed point of
chart zero outside the X₃-open. -/
theorem seed_vertical (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (z : PrimeSpectrum (AffineCurveChart seed t 0))
    (h₃ : polynomialMap t 0 (linearCoordinate 0 3) ∈ z.asIdeal) :
    toCurve t 0 (den 0 none) ∉ z.asIdeal := by
  have hw := (seed_chart t ht 0 z h₃).2
  change polynomialMap t 0 (pivotDerivative 0 none (seedF 0)) ∉ z.asIdeal
  rw [vertical, map_mul, map_pow, map_ofNat, sq]
  refine z.isPrime.mul_notMem (z.asIdeal.notMem_of_isUnit ?_) (z.isPrime.mul_notMem hw hw)
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (3 : ℂ) ≠ 0)).map
    (algebraMap ℂ (AffineCurveChart seed t 0))

end CycleQ2IncidenceVertical
end

/-!
## A two-open cover over the marked local base

On the seed, the complement of the chosen gradient chart lies in the
affine X₃-chart. Properness propagates this cover from the closed fiber
to the family over the local time ring.
-/

noncomputable section
namespace CycleQ2IncidenceVertical

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open CycleQ2IncidenceDehomogenizedChart
open CycleQ2GeometricIncidenceProj
open CycleQ2IncidenceUniversalChart (ParameterIndex)
open CycleQ2RelativeCurveChart (affineSectionIdeal)
open CycleQ2LiteralAbelJacobiBertiniMinor (polynomialMap)
open CycleQ2SpecializedCurveCoordinateChart
open CycleQ2SpecializedProjectiveCurve
open CycleQ2LiteralAbelJacobiEvaluationFiber
open CycleQ2LiteralAbelJacobiContraction (toCurve)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame (Curve)
open CycleQ2LiteralAmbientCharts (fixedOpen chartInclusion)
open CycleQ2LiteralThreefoldVertexPoint (seed_chart_square)
open CycleQ2LiteralAbelJacobiQPullback (toThreefold)
open CycleQ2MarkedGradientCover (patch)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open SmoothSeedTransverse (seed)
open MvPolynomial HomogeneousLocalization

attribute [local instance] CycleQ2LiteralAbelJacobiContraction.seedChartCommRing

-- Use the ring structures under which the specialized chart maps were defined.
attribute [local instance] CycleQ2SpecializedProjectiveCurve.nativePointSurfaceCommRing
  CycleQ2SpecializedProjectiveCurve.nativeSpecializedCurveCommRing
  CycleQ2SpecializedCurveCoordinateChart.coordinateRingCommRing
  CycleQ2SpecializedCurveCoordinateChart.affineCurveChartCommRing
  CycleQ2SpecializedCurveCoordinateChart.specializedCoordinateCommRing

variable (t : Fin 3 → ℂ)

private theorem ratio_surface (y : ParameterIndex → ℂ) (i j : Fin 4) :
    Away.isLocalizationElem (coordinate_mem_grade y i) (coordinate_mem_grade y j) =
      coordinateRatio y i j.castSucc := by
  apply HomogeneousLocalization.val_injective
  simp only [Away.isLocalizationElem, coordinateRatio, homogeneousFraction,
    weight_castSucc, Away.val_mk, pow_one]

private theorem ratio_value (y : ParameterIndex → ℂ) (i j : Fin 4) :
    specializedCoordinateChartEquiv y t i (specializedCoordinateMap y t i
      (Away.isLocalizationElem (coordinate_mem_grade y i) (coordinate_mem_grade y j))) =
    Ideal.Quotient.mk (affineSectionIdeal y t i) (dehomogenizedMap y i (linearCoordinate i j)) := by
  rw [ratio_surface, specializedCoordinateChartEquiv_map, coordinateRatio,
    familyCoordinateChartEquiv_homogeneousFraction, dehomogenize_castSucc]

private theorem seed_preimage_aux (y : ParameterIndex → ℂ) (i j : Fin 4) :
    ((specializedCoordinateAffineChart y t i).inv ≫ (specializedCoordinatePatch y t i).ι) ⁻¹ᵁ
      specializedCoordinatePatch y t j = PrimeSpectrum.basicOpen
        (Ideal.Quotient.mk (affineSectionIdeal y t i) (dehomogenizedMap y i (linearCoordinate i j))) := by
  erw [specializedCoordinatePatch_eq_preimage y t j, ← Scheme.Hom.comp_preimage,
    specializedCoordinateAffineChart, Iso.trans_inv, Category.assoc, Category.assoc]
  dsimp only [specializedCoordinatePatch, specializedCurveToSurface, familyCoordinatePatch]
  erw [Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.awayι_comp_map _ _ (by decide) _ (coordinate_mem_grade y i),
    Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (coordinate_mem_grade y i) (by decide) (coordinate_mem_grade y j) (by decide)]
  exact congrArg (fun a => PrimeSpectrum.basicOpen a) (ratio_value t y i j)

/-- The preimage of the Xⱼ-chart in the Xᵢ-chart is cut out by Xⱼ/Xᵢ. -/
theorem seed_preimage (i j : Fin 4) :
    seedChart t i ⁻¹ᵁ specializedCoordinatePatch seed t j =
      PrimeSpectrum.basicOpen (polynomialMap t i (linearCoordinate i j)) :=
  seed_preimage_aux t seed i j

private theorem chart_zero (ht : AlgebraicIndependent ℚ t) (x : Curve t)
    (hx : x ∉ specializedCoordinatePatch seed t 3) :
    x ∈ specializedCoordinatePatch seed t 0 := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((seed_coordinate_cover t).ge
    (show x ∈ (⊤ : (Curve t).Opens) from trivial))
  obtain ⟨z, rfl⟩ : x ∈ (seedChart t i).opensRange := (seedChart_opensRange t i).ge hi
  have he : polynomialMap t i (linearCoordinate i 3) ∈ z.asIdeal := by
    by_contra h
    exact hx ((seed_preimage t i 3).ge h)
  exact (seed_preimage t i 0).ge (seed_chart t ht i z he).1

variable (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

/-- Points of the marked section outside the X₃-open lie on the
unramified part of chart zero. -/
theorem seed_cover (ht : AlgebraicIndependent ℚ t) (x : Curve t) :
    (seedToTime t V hV ≫ toThreefold V t) x ∈ patch (0, none) ⊔ fixedOpen 3 := by
  by_cases hx : x ∈ specializedCoordinatePatch seed t 3
  · exact Or.inr (CycleQ2LiteralThreefoldVertexPoint.seed_chart_within V t hV 3 hx)
  obtain ⟨z, rfl⟩ : x ∈ (seedChart t 0).opensRange :=
    (seedChart_opensRange t 0).ge (chart_zero t ht x hx)
  have he : polynomialMap t 0 (linearCoordinate 0 3) ∈ z.asIdeal := by
    by_contra h
    exact hx ((seed_preimage t 0 3).ge h)
  left
  change (seedChart t 0 ≫ (seedToTime t V hV ≫ toThreefold V t)) z ∈ patch (0, none)
  have e : seedChart t 0 ≫ (seedToTime t V hV ≫ toThreefold V t) =
      Spec.map (CommRingCat.ofHom (toCurve t 0).toRingHom) ≫ chartInclusion 0 :=
    seed_chart_square V t hV 0
  rw [e]
  exact ⟨Spec.map (CommRingCat.ofHom (toCurve t 0).toRingHom) z,
    seed_vertical t ht z he, rfl⟩

open CycleQ2IncidenceTimeTrace (projection overTime_proper seedLift
  seedLift_isPullback germLift_project residue residue_surjective)
open CycleQ2LiteralIncidenceRelativeSpread (Time)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2FirstOrderCurveSeedFiber (seedCurveToFirstOrderCurve)
open CycleQ2WeightedChartTransition (gradientOpen)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2RelativeColumn (coefficients markedToProjective marked_chart_preimage
  marked_gradient_preimage)
open IsLocalRing (closedPoint specializes_closedPoint)

private theorem full_of_closed_fiber {B k : Type} [CommRing B] [IsLocalRing B] [Field k]
    {X Y : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of B)} [IsProper p] {l : Y ⟶ X}
    {q : Y ⟶ Spec (CommRingCat.of k)} (r : B →+* k) (hr : Function.Surjective r)
    (h : IsPullback l q p (Spec.map (CommRingCat.ofHom r)))
    (U : X.Opens) (hU : ∀ y, l y ∈ U) : U = ⊤ := by
  let : IsLocalHom (CommRingCat.ofHom r).hom := IsLocalHom.of_surjective _ hr
  apply top_unique
  intro x _
  by_contra hx
  have hclosed := p.isClosedMap _ U.isOpen.isClosed_compl
  obtain ⟨z, hz, he⟩ := (specializes_closedPoint (p x)).mem_closed hclosed ⟨x, hx, rfl⟩
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback h z (closedPoint k)
    (he.trans (Spec_closedPoint (f := CommRingCat.ofHom r)).symm)
  exact hz (hy ▸ hU y)

variable {B : Type} [CommRing B] [IsLocalRing B] (a : Spec (CommRingCat.of B) ⟶ Time toRaw V)
  (v : B →+* DualNumber ℂ) (hv : Spec.map (CommRingCat.ofHom v) ≫ a = tangent V hV)

omit [IsLocalRing B] in
private theorem seed_project :
    seedLift t V hV a v hv ≫ projection t V a =
      (seedToTime t V hV ≫ toThreefold V t) ≫ markedToProjective := by
  rw [seedLift, Category.assoc, germLift_project]
  change seedCurveToFirstOrderCurve t ≫ germToTime t V hV ≫ toThreefold V t ≫ markedToProjective = _
  rw [seed_germ_to_time_assoc, Category.assoc]

private theorem cover_by_preimage {X Y Z W : Scheme.{0}}
    {l : X ⟶ Y} {p : Y ⟶ Z} {i : X ⟶ W} {j : W ⟶ Z}
    {U V : Z.Opens} {A B : W.Opens} (e : l ≫ p = i ≫ j)
    (hU : j ⁻¹ᵁ U = A) (hV : j ⁻¹ᵁ V = B) (h : ∀ x, i x ∈ A ⊔ B) :
    ∀ x, l x ∈ p ⁻¹ᵁ (U ⊔ V) := by
  intro x
  change (l ≫ p) x ∈ U ⊔ V
  rw [e]
  change i x ∈ j ⁻¹ᵁ (U ⊔ V)
  rw [Scheme.Hom.preimage_sup, hU, hV]
  exact h x

include hv in
/-- The common complement has empty closed fiber and therefore empty image. -/
theorem local_cover (ht : AlgebraicIndependent ℚ t) :
    projection t V a ⁻¹ᵁ (gradientOpen coefficients 0 3 ⊔ coordinateOpen coefficients 3) = ⊤ := by
  have := overTime_proper t V a
  exact full_of_closed_fiber (residue v) (residue_surjective V hV a v hv)
    (seedLift_isPullback t V hV a v hv) _
    (cover_by_preimage (seed_project t V hV a v hv) (marked_gradient_preimage 0 3 none rfl)
      (marked_chart_preimage 3) (seed_cover t V hV ht))

end CycleQ2IncidenceVertical
end

/-!
## Generic points of the marked projection

A component missed by the unramified chart would be contained in an affine
open. Its proper reduced closure would be finite over the time field. This
contradicts smooth relative dimension one on a nonempty open of that component.
-/

noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open CycleQ2BoundaryPointClosure (Model range_inclusion)

section Component
variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))
  [IsProper p] [SmoothOfRelativeDimension 1 p]

include p in
/-- A proper smooth curve has no component contained in an affine open.
The curve need not be geometrically connected. -/
theorem generic_of_affine_complement (U V : X.Opens) (hV : IsAffineOpen V)
    (hc : U ⊔ V = ⊤) (x : X) (hx : x ∈ genericPoints X) : x ∈ U := by
  by_contra hn
  let Z := Model X x
  let i : Z ⟶ X := CycleQ2BoundaryPointClosure.inclusion X x
  have he : i ⁻¹ᵁ V = ⊤ := by
    apply top_unique
    intro z _
    have hm : i z ∈ closure ({x} : Set X) := (range_inclusion X x) ▸ Set.mem_range_self z
    have h : i z ∉ U := closure_minimal (Set.singleton_subset_iff.mpr hn)
      U.isOpen.isClosed_compl hm
    exact Or.resolve_left (show i z ∈ U ⊔ V by rw [hc]; trivial) h
  have ha := hV.preimage i
  rw [he] at ha
  let : IsAffine (⊤ : Z.Opens).toScheme := ha
  let : IsAffine Z := IsAffine.of_isIso Z.topIso.inv
  let : IsFinite (i ≫ p) := IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨inferInstance, isAffineHom_of_isAffine _⟩
  let : IsLocallyArtinian Z := IsLocallyArtinian.of_locallyQuasiFinite (i ≫ p)
  have hdZ : _root_.IsDiscrete (closure ({x} : Set X)) := by
    rw [← range_inclusion X x]
    exact i.isClosedEmbedding.isInducing.isDiscrete_range
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  obtain ⟨W, ho, ⟨w, hw⟩, hW⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hx
  let O : X.Opens := ⟨W, ho⟩
  let : Nonempty O.toScheme := ⟨⟨w, hw⟩⟩
  let : DiscreteTopology O.toScheme := (hdZ.mono hW).to_subtype
  let : SmoothOfRelativeDimension 1 (O.ι ≫ p) := smoothOfRelativeDimension_comp 0 1 O.ι p
  have hd : 1 ≤ topologicalKrullDim O.toScheme := by
    simpa only [Nat.cast_one] using CycleQ2SmoothDimensionLower.le_topologicalKrullDim 1 (O.ι ≫ p)
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0)
    (hd.trans (topologicalKrullDim_zero_of_discreteTopology O.toScheme))

end Component

open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField genericPoint)
open CycleQ2GenericSmoothCurveGraph (fromTest toCurve TestSurface)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2MarkedGenericSurvives (SeedCompatible)
open CycleQ2MarkedParameterSpread (marked)
open CycleQ2IncidenceTimeTrace (generic_family_square spatial_affine rawMap pull_gradient
  marked_stalk_local projection)
open CycleQ2IncidenceBoundaryGenericFiber (XL fromGeneric)
open CycleQ2IncidenceBoundaryDimension (generic_smooth)
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2IncidenceBoundaryProjection (spatialMap)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2WeightedChartTransition (gradientOpen)
open CycleQ2RelativeColumn (coefficients)
open CycleQ2HodgeTwistCoefficientChange (morphism_preimage_coordinate)
open CycleQ2MonicGenericAmbientChart (genericCoeff rawPoint)

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  [IsIntegral C] [Nonempty D]
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (ht : AlgebraicIndependent ℚ t)
  (hV : seedBasePoint ∈ V) (seed : SeedCompatible t V hV c r j a)
  (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)

local notation "M" => fromTest V t r j a ha
local notation "p" => 𝟙 (Scheme.Hom.image (M)) ≫ Scheme.Hom.imageι (M) ≫ toCurve V t r
local notation "q" => spatialMap V t r c hc j a ha (𝟙 (Scheme.Hom.image (M)))
local notation "x₁" => pullback.fst (p) (fromGeneric c)
local notation "x₂" => pullback.snd (p) (fromGeneric c)
local notation "g" => (x₁) ≫ (q)

omit [Nonempty D] in
include ht seed hv in
private theorem generic_cover_pair :
    (g) ⁻¹ᵁ gradientOpen coeff 0 3 ⊔ (g) ⁻¹ᵁ coordinateOpen coeff 3 = ⊤ := by
  obtain ⟨b, hb⟩ := CycleQ2IncidenceMarkedFraction.exists_dual V hV
  obtain ⟨_, φ, _, hφ⟩ := CycleQ2IncidenceMarkedFraction.exists_of_seed t V hV c r j a seed v hv
  let u := (Time toRaw V).fromSpecStalk (marked V hV)
  obtain ⟨f, _, he⟩ := generic_family_square V t r c hc j a ha u v hv φ hφ
  have h := congrArg (fun W => f ⁻¹ᵁ W)
    (@CycleQ2IncidenceVertical.local_cover t V hV ((Time toRaw V).presheaf.stalk (marked V hV))
      _ (marked_stalk_local V hV) u b hb ht)
  erw [← Scheme.Hom.comp_preimage, he, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_sup,
    Scheme.Hom.preimage_top] at h
  change (g) ⁻¹ᵁ (rawMap ⁻¹ᵁ gradientOpen rawPoint 0 3 ⊔ rawMap ⁻¹ᵁ coordinateOpen rawPoint 3) = ⊤ at h
  rw [rawMap, pull_gradient, morphism_preimage_coordinate, Scheme.Hom.preimage_sup] at h
  exact h

include hs ht seed hv in
/-- Every component of the actual generic curve meets the required
vertical-gradient open. -/
theorem genericVertical : GenericVertical V t r c hc j a ha := by
  let : IsProper (p) := inferInstance
  have : SmoothOfRelativeDimension 1 (x₂) := by
    have hp : (p) = (M).imageι ≫ toCurve V t r := Category.id_comp _
    rw [hp]
    exact generic_smooth V t r c j a ha hs
  let : IsAffineHom (g) := spatial_affine V t r c hc j a ha
  have h₃ : IsAffineOpen (coordinateOpen coeff 3) :=
    IsAffine.of_isIso (CycleQ2HodgeNormalFirstChart.affineChart coeff 3).hom
  exact generic_of_affine_complement (x₂) _ _ (h₃.preimage (g))
    (generic_cover_pair V t r c hc j a ha ht hV seed v hv)

end CycleQ2IncidenceCupGlobal
end
