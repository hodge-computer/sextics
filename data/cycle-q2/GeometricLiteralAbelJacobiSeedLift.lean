import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Proposal.GeometricFirstOrderCurveChartFlat
import Proposal.GeometricSpecializedCurveCoordinateChart
import Proposal.GeometricLiteralAbelJacobiFamily
import Proposal.GeometricIncidenceChartDimension
import Proposal.GeometricLiteralAbelJacobiSeedLiftPoints

/-!
# The Jacobian criterion for a section on a matrix pivot chart

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

/-!
## Recovering a Jacobian minor on a smooth section chart

For three equations in four variables, a smooth curve neighborhood forces a maximal
Jacobian minor to survive at the original prime. A principal open neighborhood suffices,
as required when the displayed one-row equation for a section uses a matrix pivot.
-/

noncomputable section

open TensorProduct KaehlerDifferential MvPolynomial
open AlgebraicGeometry CategoryTheory

namespace CycleQ2LiteralAbelJacobiSeedLiftConverse

section Presentation

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {ι σ : Type*} [Fintype ι] (P : Algebra.Presentation R S ι σ)
variable (K : Type*) [Field K] [Algebra S K]

def evaluatedJacobian : Matrix σ ι K :=
  fun r i => algebraMap S K (aeval P.val (pderiv i (P.relation r)))

private def directional (v : ι → K) (f : MvPolynomial ι R) : K :=
  ∑ i, algebraMap S K (aeval P.val (pderiv i f)) * v i

private theorem directional_add (v : ι → K) (f g : MvPolynomial ι R) :
    directional P K v (f + g) = directional P K v f + directional P K v g := by
  simp [directional, add_mul, Finset.sum_add_distrib]

private theorem directional_mul (v : ι → K) (f g : MvPolynomial ι R) :
    directional P K v (f * g) =
      algebraMap S K (aeval P.val f) * directional P K v g +
      algebraMap S K (aeval P.val g) * directional P K v f := by
  simp only [directional, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
    add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private theorem directional_eq_zero (v : LinearMap.ker (evaluatedJacobian P K).mulVecLin)
    (f : MvPolynomial ι R) (hf : aeval P.val f = 0) : directional P K v f = 0 := by
  have hmem : f ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hf
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact congrFun v.property r
  | zero => simp [directional]
  | add x y hx hy hdx hdy =>
    have hx' := P.aeval_val_eq_zero (x := x) (by rw [← P.span_range_relation_eq_ker]; exact hx)
    have hy' := P.aeval_val_eq_zero (x := y) (by rw [← P.span_range_relation_eq_ker]; exact hy)
    simp [directional_add, hdx hx', hdy hy']
  | smul c x hx hdx =>
    have hx' := P.aeval_val_eq_zero (x := x) (by rw [← P.span_range_relation_eq_ker]; exact hx)
    change directional P K v (c * x) = 0
    simp [directional_mul, hx', hdx hx']

private theorem directional_congr (v : LinearMap.ker (evaluatedJacobian P K).mulVecLin)
    {f g : MvPolynomial ι R} (h : aeval P.val f = aeval P.val g) :
    directional P K v f = directional P K v g := by
  have hz := directional_eq_zero P K v (f - g) (by simp [h])
  simpa [directional, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using hz

variable [Algebra R K] [IsScalarTower R S K]

private def directionalDerivation (v : LinearMap.ker (evaluatedJacobian P K).mulVecLin) :
    Derivation R S K where
  toFun x := directional P K v (P.σ x)
  map_add' x y := by
    rw [← directional_add]
    apply directional_congr
    simp
  map_smul' r x := by
    have he : directional P K v (P.σ (r • x)) = directional P K v (C r * P.σ x) :=
      directional_congr P K v (by simp [Algebra.smul_def])
    change directional P K v (P.σ (r • x)) = r • directional P K v (P.σ x)
    rw [he, directional_mul]
    simp [directional, Algebra.smul_def, IsScalarTower.algebraMap_apply R S K]
  map_one_eq_zero' := by
    change directional P K v (P.σ 1) = 0
    rw [directional_congr P K v (f := P.σ 1) (g := 1) (by simp)]
    simp [directional]
  leibniz' x y := by
    change directional P K v (P.σ (x * y)) = x • directional P K v (P.σ y) + y • directional P K v (P.σ x)
    rw [directional_congr P K v (f := P.σ (x * y)) (g := P.σ x * P.σ y) (by simp)]
    simp [directional_mul, Algebra.smul_def]

def jacobianKernelToDerivation :
    LinearMap.ker (evaluatedJacobian P K).mulVecLin →ₗ[K] Derivation R S K where
  toFun := directionalDerivation P K
  map_add' v w := by
    ext x
    change directional P K (v.val + w.val) (P.σ x) = directional P K v.val (P.σ x) + directional P K w.val (P.σ x)
    simp [directional, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext x
    change directional P K (c • v.val) (P.σ x) = c • directional P K v.val (P.σ x)
    simp [directional, Finset.mul_sum, mul_left_comm]

theorem jacobianKernelToDerivation_injective :
    Function.Injective (jacobianKernelToDerivation P K) := by
  classical
  intro v w h
  apply Subtype.ext
  funext i
  have hv (a : LinearMap.ker (evaluatedJacobian P K).mulVecLin) :
      (jacobianKernelToDerivation P K a) (P.val i) = a.val i := by
    change directional P K a (P.σ (P.val i)) = _
    rw [directional_congr P K a (f := P.σ (P.val i)) (g := X i) (by simp)]
    simp [directional, pderiv_X, Pi.single_apply, apply_ite]
  exact (hv v).symm.trans ((congrArg (fun D : Derivation R S K => D (P.val i)) h).trans (hv w))

end Presentation

/-- A three-row matrix with four columns and tangent kernel of dimension at most
one admits an embedding of three columns defining an invertible minor. -/
private theorem exists_three_column_embedding_of_finrank_ker_le_one
    {K ι : Type*} [Field K] [Fintype ι] (hι : Fintype.card ι = 4)
    (A : Matrix (Fin 3) ι K)
    (h : Module.finrank K (LinearMap.ker A.mulVecLin) ≤ 1) :
    ∃ c : Fin 3 ↪ ι, (A.submatrix id c).det ≠ 0 := by
  classical
  have hrank : A.rank = 3 := by
    have hn := A.mulVecLin.finrank_range_add_finrank_ker
    change A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) =
      Module.finrank K (ι → K) at hn
    have hr := A.rank_le_card_height
    simp only [Module.finrank_pi, hι, Fintype.card_fin] at hn hr
    omega
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  let : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = 3 := by
    rw [← finrank_span_eq_card hli, hspan, ← A.rank_eq_finrank_span_cols, hrank]
  let e : Fin 3 ≃ κ := Fintype.equivOfCardEq (by simpa using hcard.symm)
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_cols_iff_isUnit.mp
  exact hli.comp e e.injective

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {K : Type u} [Field K] [Algebra S K] [Algebra R K] [IsScalarTower R S K]

private def fiberKaehlerEquiv (T : Type u) [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [Algebra T K] [IsScalarTower S T K] [Algebra.FormallyEtale S T] :
    K ⊗[S] Ω[S⁄R] ≃ₗ[K] K ⊗[T] Ω[T⁄R] :=
  (AlgebraTensorModule.cancelBaseChange S T K K _).symm ≪≫ₗ
    AlgebraTensorModule.congr (.refl K K) (tensorKaehlerEquivOfFormallyEtale R S T)

omit [Algebra R K] [IsScalarTower R S K] in
private theorem fiberKaehlerFinrank
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap R S)) :
    Module.finrank K (K ⊗[S] Ω[S⁄R]) = 1 := by
  obtain ⟨U, hU, hstd⟩ := h
  obtain ⟨s, hsU, hs⟩ : ∃ s ∈ U, algebraMap S K s ≠ 0 := by
    by_contra! hbad
    have hle : Ideal.span U ≤ RingHom.ker (algebraMap S K) := Ideal.span_le.mpr hbad
    rw [hU, top_le_iff] at hle
    exact RingHom.ker_ne_top _ hle
  let T := Localization.Away s
  let φ : T →+* K := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hs)
  let : Algebra T K := φ.toAlgebra
  have : IsScalarTower S T K := .of_algebraMap_eq' (IsLocalization.Away.lift_comp s _).symm
  have : Nontrivial T := φ.domain_nontrivial
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R T := by
    apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mp
    rw [IsScalarTower.algebraMap_eq R S T]
    exact hstd _ hsU
  have : Algebra.IsStandardSmooth R T := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have : Algebra.FormallyEtale S T := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers s)
  have hT : Module.finrank T Ω[T⁄R] = 1 := by
    simp [Module.finrank, Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := T) 1]
  rw [(fiberKaehlerEquiv (R := R) (S := S) (K := K) T).finrank_eq, Module.finrank_baseChange, hT]

private theorem tangentFinrank_of_fiberKaehlerFinrank
    (hK : Module.finrank K (K ⊗[S] Ω[S⁄R]) = 1) :
    Module.finrank K (Derivation R S K) = 1 := by
  have : Module.Finite K (K ⊗[S] Ω[S⁄R]) := Module.finite_of_finrank_eq_succ hK
  let d : (Ω[S⁄R] →ₗ[S] K) ≃ₗ[K] Derivation R S K :=
    { (linearMapEquivDerivation R S).toEquiv with
      map_add' := (linearMapEquivDerivation R S).map_add
      map_smul' := fun a f => by ext x; rfl }
  rw [← d.finrank_eq, (LinearMap.liftBaseChangeEquiv K).finrank_eq]
  exact Subspace.dual_finrank_eq.trans hK

/-- The tangent space to a presented chart has dimension one at a field-valued point
lying on an étale neighborhood of relative dimension one. -/
theorem tangentFinrank_of_smoothNeighborhood (T : Type u) [CommRing T] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T] [Algebra T K] [IsScalarTower S T K]
    [Algebra.FormallyEtale S T]
    (h : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R T)))) :
    Module.finrank K (Derivation R S K) = 1 := by
  apply tangentFinrank_of_fiberKaehlerFinrank
  rw [(fiberKaehlerEquiv (R := R) (S := S) (K := K) T).finrank_eq]
  apply fiberKaehlerFinrank
  exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mp h

private theorem exists_minor_of_tangentFinrank {ι : Type*} [Fintype ι]
    (P : Algebra.Presentation R S ι (Fin 3)) (hι : Fintype.card ι = 4)
    (h : Module.finrank K (Derivation R S K) = 1) :
    ∃ c : Fin 3 ↪ ι, ((evaluatedJacobian P K).submatrix id c).det ≠ 0 := by
  have : Module.Finite K (Derivation R S K) := Module.finite_of_finrank_eq_succ h
  apply exists_three_column_embedding_of_finrank_ker_le_one hι
  exact (LinearMap.finrank_le_finrank_of_injective (jacobianKernelToDerivation_injective P K)).trans h.le

/-- The rank of the fiber of the differential module alone detects a nonzero minor
for three equations in four coordinates. -/
theorem exists_minor_of_fiberKaehlerFinrank {ι : Type*} [Fintype ι]
    (P : Algebra.Presentation R S ι (Fin 3)) (hι : Fintype.card ι = 4)
    (h : Module.finrank K (K ⊗[S] Ω[S⁄R]) = 1) :
    ∃ c : Fin 3 ↪ ι, ((evaluatedJacobian P K).submatrix id c).det ≠ 0 :=
  exists_minor_of_tangentFinrank P hι (tangentFinrank_of_fiberKaehlerFinrank h)

omit [Algebra R K] [IsScalarTower R S K] in
private theorem exists_minor_of_smooth_away {ι : Type*} [Fintype ι]
    (P : Algebra.Presentation R S ι (Fin 3)) (hι : Fintype.card ι = 4)
    (s : S) (hs : algebraMap S K s ≠ 0)
    (h : SmoothOfRelativeDimension 1 (Spec.map
      (CommRingCat.ofHom (algebraMap R (Localization.Away s))))) :
    ∃ c : Fin 3 ↪ ι, ((evaluatedJacobian P K).submatrix id c).det ≠ 0 := by
  let T := Localization.Away s
  let φ : T →+* K := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hs)
  let : Algebra T K := φ.toAlgebra
  have : IsScalarTower S T K := .of_algebraMap_eq' (IsLocalization.Away.lift_comp s _).symm
  let : Algebra R K := ((algebraMap S K).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S K := .of_algebraMap_eq' rfl
  have : Algebra.FormallyEtale S T := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers s)
  exact exists_minor_of_tangentFinrank P hι
    (tangentFinrank_of_smoothNeighborhood (R := R) (S := S) (K := K) T h)

/-- On a principal open of a three-equation chart which is smooth of relative
dimension one, every prime in that open avoids a three-column Jacobian minor. -/
theorem exists_minor_notMem_of_smooth_away {ι : Type u} [Fintype ι]
    (v : Fin 3 → MvPolynomial ι R) (hι : Fintype.card ι = 4)
    (p : Ideal (MvPolynomial ι R ⧸ Ideal.span (Set.range v))) [p.IsPrime]
    (s : MvPolynomial ι R ⧸ Ideal.span (Set.range v)) (hs : s ∉ p)
    (h : SmoothOfRelativeDimension 1 (Spec.map
      (CommRingCat.ofHom (algebraMap R (Localization.Away s))))) :
    ∃ c : Fin 3 ↪ ι, Ideal.Quotient.mk (Ideal.span (Set.range v))
      (Matrix.of fun i j : Fin 3 => pderiv (c j) (v i)).det ∉ p := by
  let A := MvPolynomial ι R ⧸ Ideal.span (Set.range v)
  let P : Algebra.Presentation R A ι (Fin 3) := Algebra.Presentation.naive (v := v)
  obtain ⟨c, hc⟩ := exists_minor_of_smooth_away (K := p.ResidueField) P hι s
    (Ideal.algebraMap_residueField_eq_zero.not.mpr hs) h
  refine ⟨c, fun hmem => hc ?_⟩
  have he := Ideal.algebraMap_residueField_eq_zero.mpr hmem
  have hv : aeval P.val = Ideal.Quotient.mkₐ R (Ideal.span (Set.range v)) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X _ _
  rw [← he, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  change algebraMap A p.ResidueField (aeval P.val _) = algebraMap A p.ResidueField (Ideal.Quotient.mk _ _)
  exact congrArg (algebraMap A p.ResidueField) (DFunLike.congr_fun hv _)

end CycleQ2LiteralAbelJacobiSeedLiftConverse
end

/-!
## Three affine equations on a matrix-pivot chart of the incidence curve

After inverting the selected matrix entry, its row generates all section
equations on the surface. Thus the quotient by the two surface equations
and that row presents the actual localized section curve, over the same base.
-/

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralAbelJacobiSeedLiftAway

variable {S Q A : Type*} [CommRing S] [CommRing Q] [CommRing A]
  [Algebra S Q] [Algebra S A]
  (f : Q →ₐ[S] A) (u : Q) (hf : Function.Surjective f)
  (g : A →+* Localization.Away u)
  (hg : ∀ x, g (f x) = algebraMap Q (Localization.Away u) x)

/-- The induced map of the two pivot localizations is an algebra equivalence. -/
def awayEquiv : Localization.Away u ≃ₐ[S] Localization.Away (f u) := by
  apply AlgEquiv.ofBijective (Localization.awayMapₐ f u)
  refine ⟨?_, IsLocalization.Away.mapₐ_surjective_of_surjective u hf⟩
  change Function.Injective (Localization.awayMap f.toRingHom u)
  apply Localization.awayMap_injective_iff.mpr
  intro a ha
  have hzero : algebraMap Q (Localization.Away u) a = 0 := by
    rw [← hg, show f a = 0 from ha, map_zero]
  obtain ⟨⟨_, n, rfl⟩, h⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers u) (Localization.Away u) a).mp hzero
  exact ⟨n, h⟩

@[simp] theorem awayEquiv_algebraMap (x : Q) :
    awayEquiv f u hf g hg (algebraMap Q (Localization.Away u) x) =
      algebraMap A (Localization.Away (f u)) (f x) := by
  change Localization.awayMap f.toRingHom u (algebraMap Q (Localization.Away u) x) = _
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

end CycleQ2LiteralAbelJacobiSeedLiftAway

namespace CycleQ2LiteralAbelJacobiSeedLiftChart

open MvPolynomial
open CycleQ2IncidenceNormalForm CycleQ2IncidenceEquations CycleQ2IncidenceUniversalChart
  CycleQ2IncidenceImageLine CycleQ2IncidencePolynomialJacobianBinding
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceTraceGeometry
  CycleQ2IncidencePolynomialRelations CycleQ2IncidenceCoefficientRelations
  CycleQ2GeometricIncidenceProj CycleQ2IncidenceDehomogenizedChart
  CycleQ2RelativeConstantSection CycleQ2RelativeCurveChart CycleQ2FirstOrderCurveChartFlat
  CycleQ2SpecializedSectionIdeal CycleQ2UniversalCurveCartier

variable {S : Type} [CommRing S] [Algebra ℂ S]
variable (y : ParameterIndex → S) (t : Fin 3 → ℂ) (i : Fin 4) (p : CycleQ2SegreCech.Chart)

def chartEquations : Fin 3 → ChartPolynomial S :=
  Fin.snoc (dehomogenizedEquations y i) (dehomogenize i (relativeSectionPolynomial y t p.1))

def pivotPolynomial : ChartPolynomial S :=
  dehomogenize i (pointMatrixPolynomial y p.1 p.2)

abbrev RowRing := ChartPolynomial S ⧸ Ideal.span (Set.range (chartEquations y t i p))

def rowPivot : RowRing y t i p :=
  Ideal.Quotient.mk _ (pivotPolynomial y i p)

private def polyToCurve : ChartPolynomial S →+* AffineCurveChart y t i :=
  (Ideal.Quotient.mk _).comp (dehomogenizedMap y i)

private theorem polyToCurve_rel (j : Fin 3) :
    polyToCurve y t i (chartEquations y t i p j) = 0 := by
  induction j using Fin.lastCases with
  | last =>
    simp only [chartEquations, Fin.snoc_last]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨p.1, rfl⟩)
  | cast j =>
    simp only [chartEquations, Fin.snoc_castSucc, polyToCurve, RingHom.comp_apply,
      dehomogenizedMap_equation, map_zero]

def toCurve : RowRing y t i p →ₐ[S] AffineCurveChart y t i where
  toRingHom := Ideal.Quotient.lift _ (polyToCurve y t i) (by
    change Ideal.span (Set.range (chartEquations y t i p)) ≤ RingHom.ker (polyToCurve y t i)
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact polyToCurve_rel y t i p j)
  commutes' _ := rfl

@[simp] theorem toCurve_mk (a : ChartPolynomial S) :
    toCurve y t i p (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk (affineSectionIdeal y t i) (dehomogenizedMap y i a) := rfl

theorem toCurve_surjective : Function.Surjective (toCurve y t i p) := by
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩

theorem toCurve_rowPivot :
    toCurve y t i p (rowPivot y t i p) =
      Ideal.Quotient.mk (affineSectionIdeal y t i) (affineMatrixEntry y i p) := by
  rw [affineMatrixEntry_polynomial]
  rfl

private def surfaceToRow : DehomogenizedRing y i →+* RowRing y t i p :=
  Ideal.Quotient.lift _ (Ideal.Quotient.mk _) (by
    change chartIdeal (dehomogenizedEquations y i) ≤
      RingHom.ker (Ideal.Quotient.mk (Ideal.span (Set.range (chartEquations y t i p))))
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.subset_span
    exact ⟨j.castSucc, Fin.snoc_castSucc ..⟩)

private theorem selectedRow_zero :
    surfaceToRow y t i p (affineSectionEquation y t i p.1) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.subset_span
  exact ⟨Fin.last 2, Fin.snoc_last ..⟩

private abbrev RowAway := Localization.Away (rowPivot y t i p)

private def surfaceToRowAway : DehomogenizedRing y i →+* RowAway y t i p :=
  (algebraMap (RowRing y t i p) (RowAway y t i p)).comp (surfaceToRow y t i p)

variable [hS : Nontrivial S]
variable (he : ∀ q, aeval y ((presentation ℂ 57).equation q) = 0)
variable (hu : IsUnit (aeval y (leadingProduct ℂ)))

include he hu hS

private theorem imageRows_zero :
    (affineSectionIdeal y t i).map (surfaceToRowAway y t i p) = ⊥ := by
  let f := (surfaceToRowAway y t i p).comp (surfaceToDehomogenized y i)
  have hp : IsUnit (f (basePivot y p)) := by
    change IsUnit (surfaceToRowAway y t i p (affineMatrixEntry y i p))
    rw [affineMatrixEntry_polynomial]
    exact IsLocalization.Away.algebraMap_isUnit (rowPivot y t i p)
  have hsingle := image_rows_principal y t he hu f p hp
  rw [affineSectionIdeal, Ideal.map_span, ← Set.range_comp]
  change Ideal.span (Set.range (fun j => f (relativeEquation y t j))) = ⊥
  rw [hsingle]
  have hz : f (relativeEquation y t p.1) = 0 := by
    change algebraMap (RowRing y t i p) (RowAway y t i p)
      (surfaceToRow y t i p (affineSectionEquation y t i p.1)) = 0
    rw [selectedRow_zero, map_zero]
  rw [hz, Ideal.span_singleton_zero]

private def curveToRowAway : AffineCurveChart y t i →+* RowAway y t i p :=
  Ideal.Quotient.lift _ (surfaceToRowAway y t i p) (by
    change affineSectionIdeal y t i ≤ RingHom.ker (surfaceToRowAway y t i p)
    apply (Ideal.map_eq_bot_iff_le_ker _).mp
    exact imageRows_zero y t i p he hu)

private theorem curveToRowAway_toCurve (x : RowRing y t i p) :
    curveToRowAway y t i p he hu (toCurve y t i p x) =
      algebraMap (RowRing y t i p) (RowAway y t i p) x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

attribute [local irreducible] toCurve rowPivot

/-- On a matrix-pivot chart the literal three-equation presentation gives
the whole original section curve. -/
def pivotEquivOfRelations :
    Localization.Away (rowPivot y t i p) ≃ₐ[S]
      Localization.Away (toCurve y t i p (rowPivot y t i p)) :=
  @CycleQ2LiteralAbelJacobiSeedLiftAway.awayEquiv S (RowRing y t i p) (AffineCurveChart y t i)
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (toCurve y t i p) (rowPivot y t i p) (toCurve_surjective y t i p)
    (curveToRowAway y t i p he hu) (curveToRowAway_toCurve y t i p he hu)

private abbrev localizedClass {A : Type} [CommRing A] (v a : A) : Localization.Away v :=
  algebraMap A (Localization.Away v) a

theorem pivotEquivOfRelations_algebraMap (x : RowRing y t i p) :
    pivotEquivOfRelations y t i p he hu
        (localizedClass (A := RowRing y t i p) (rowPivot y t i p) x) =
      localizedClass (A := AffineCurveChart y t i)
        (toCurve y t i p (rowPivot y t i p)) (toCurve y t i p x) :=
  @CycleQ2LiteralAbelJacobiSeedLiftAway.awayEquiv_algebraMap S (RowRing y t i p)
    (AffineCurveChart y t i) inferInstance inferInstance inferInstance inferInstance inferInstance
    (toCurve y t i p) (rowPivot y t i p)
    (toCurve_surjective y t i p) (curveToRowAway y t i p he hu)
    (curveToRowAway_toCurve y t i p he hu) x

omit he hu hS

abbrev pivotEquiv :=
  pivotEquivOfRelations incidencePoint t i p
    (tracePoint_original_equations splitting.P splitting.B _ sliceCoordinate incidence_isTracePoint)
    (tracePoint_leading_unit splitting.P splitting.B _ sliceCoordinate incidence_isTracePoint)

theorem pivotEquiv_algebraMap (x : RowRing incidencePoint t i p) :
    pivotEquiv t i p
        (localizedClass (A := RowRing incidencePoint t i p) (rowPivot incidencePoint t i p) x) =
      localizedClass (A := AffineCurveChart incidencePoint t i)
        (toCurve incidencePoint t i p (rowPivot incidencePoint t i p)) (toCurve incidencePoint t i p x) :=
  pivotEquivOfRelations_algebraMap incidencePoint t i p
    (tracePoint_original_equations splitting.P splitting.B _ sliceCoordinate incidence_isTracePoint)
    (tracePoint_leading_unit splitting.P splitting.B _ sliceCoordinate incidence_isTracePoint) x

private abbrev seed := seedPoint (57 : ℂ) Complex.I

abbrev seedPivotEquiv :=
  pivotEquivOfRelations seed t i p seed_original_equations seed_leading_unit

theorem seedPivotEquiv_algebraMap (x : RowRing seed t i p) :
    seedPivotEquiv t i p
        (localizedClass (A := RowRing seed t i p) (rowPivot seed t i p) x) =
      localizedClass (A := AffineCurveChart seed t i)
        (toCurve seed t i p (rowPivot seed t i p)) (toCurve seed t i p x) :=
  pivotEquivOfRelations_algebraMap seed t i p seed_original_equations seed_leading_unit x

open CategoryTheory AlgebraicGeometry
open CycleQ2SpecializedProjectiveCurve CycleQ2SpecializedCurveCoordinateChart

private theorem smooth_open_precomp {U X Y : Scheme} (j : U ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Y) (h : SmoothOfRelativeDimension 1 f) :
    SmoothOfRelativeDimension 1 (j ≫ f) :=
  smoothOfRelativeDimension_comp 0 1 j f

private abbrev specToComplex (A : Type) [CommRing A] [Algebra ℂ A] :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ A))

private theorem smoothOfRelativeDimension_pivot {Q A : Type} [CommRing Q] [CommRing A]
    [Algebra ℂ Q] [Algebra ℂ A] (u : Q) (v : A)
    (e : Localization.Away u ≃ₐ[ℂ] Localization.Away v)
    (h : SmoothOfRelativeDimension 1 (specToComplex A)) :
    SmoothOfRelativeDimension 1 (specToComplex (Localization.Away u)) := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away v)))
  have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization v
  have hj : j ≫ specToComplex A = specToComplex (Localization.Away v) := by
    dsimp only [j, specToComplex]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq ℂ A (Localization.Away v)).symm
  have hv := smooth_open_precomp j _ h
  rw [hj] at hv
  let k := (Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op).hom
  have hk : k ≫ specToComplex (Localization.Away v) = specToComplex (Localization.Away u) := by
    change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ _ = _
    dsimp only [specToComplex]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext e.symm.toAlgHom.comp_algebraMap
  rw [← hk]
  exact smooth_open_precomp k _ hv

/-- A smooth seed section curve induces smooth maps of relative dimension one
on all of its literal three-polynomial pivot charts. -/
theorem seedRowPivot_smoothOfRelativeDimension
    (hc : SmoothOfRelativeDimension 1 (specializedCurveToBase seed t)) :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away (rowPivot seed t i p))))) := by
  apply smoothOfRelativeDimension_pivot (Q := RowRing seed t i p) (A := AffineCurveChart seed t i)
    (rowPivot seed t i p) (toCurve seed t i p (rowPivot seed t i p)) (seedPivotEquiv t i p)
  rw [specToComplex, ← specializedCoordinateAffineChart_overBase]
  apply smooth_open_precomp (specializedCoordinateAffineChart seed t i).inv
  exact smooth_open_precomp (specializedCoordinatePatch seed t i).ι _ hc

end CycleQ2LiteralAbelJacobiSeedLiftChart

end

end

/-!
## Jacobian smoothness of a one-row section on the incidence surface

On a matrix-pivot open the two surface equations and the selected section
row cut out the curve. A nonvanishing minor of these three equations gives
a relative dimension-one Jacobian patch over the original coefficient base.
-/

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralAbelJacobiSeedLift

open MvPolynomial CategoryTheory AlgebraicGeometry
open CycleQ2IncidenceDehomogenizedChart

section Jacobian

variable {S : Type} [CommRing S]
variable (v : Fin 3 → ChartPolynomial S) (q : Fin 3 ↪ Option (Fin 3))

abbrev EquationRing := ChartPolynomial S ⧸ Ideal.span (Set.range v)

def minorPolynomial : ChartPolynomial S :=
  (Matrix.of fun i j : Fin 3 => pderiv (q i) (v j)).det

def threeRowPresentation :
    Algebra.PreSubmersivePresentation S (EquationRing v) (Option (Fin 3)) (Fin 3) :=
  Algebra.PreSubmersivePresentation.naive (v := v) q q.injective

theorem threeRowPresentation_jacobian :
    (threeRowPresentation v q).jacobian =
      Ideal.Quotient.mk (Ideal.span (Set.range v)) (minorPolynomial v q) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  apply congrArg (Ideal.Quotient.mk (Ideal.span (Set.range v)))
  apply congrArg Matrix.det
  ext a b : 1
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rfl

abbrev JacobianRing := Localization.Away (threeRowPresentation v q).jacobian

theorem jacobianRing_standardSmooth : Algebra.IsStandardSmoothOfRelativeDimension 1 S
    (JacobianRing v q) := by
  let P := threeRowPresentation v q
  let Q : Algebra.SubmersivePresentation S (JacobianRing v q)
      (Unit ⊕ Option (Fin 3)) (Unit ⊕ Fin 3) := {
    toPreSubmersivePresentation :=
      (Algebra.PreSubmersivePresentation.localizationAway (JacobianRing v q) P.jacobian).comp P
    jacobian_isUnit := by
      have hu : IsUnit (algebraMap (EquationRing v) (JacobianRing v q) P.jacobian) :=
        IsLocalization.Away.algebraMap_isUnit P.jacobian
      simpa only [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def] using hu.mul hu }
  apply Q.isStandardSmoothOfRelativeDimension
  change Nat.card (Unit ⊕ Option (Fin 3)) - Nat.card (Unit ⊕ Fin 3) = 1
  norm_num [Nat.card_eq_fintype_card]

end Jacobian

private abbrev specToBase (S A : Type) [CommRing S] [CommRing A] [Algebra S A] :=
  Spec.map (CommRingCat.ofHom (algebraMap S A))

private theorem mem_smoothLocus_openImmersion_iff {X Y U : Scheme}
    (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : U) :
    j x ∈ f.smoothLocus ↔ x ∈ (j ≫ f).smoothLocus := by
  change x ∈ j ⁻¹ᵁ f.smoothLocus ↔ _
  rw [Scheme.Hom.preimage_smoothLocus_eq]

private def specAway {A : Type} [CommRing A] (u : A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away u)))

private instance specAwayOpen {A : Type} [CommRing A] (u : A) :
    IsOpenImmersion (specAway u) :=
  IsOpenImmersion.of_isLocalization u

private theorem exists_lift_away {A : Type} [CommRing A] (u : A)
    (z : Spec (CommRingCat.of A)) (hu : u ∉ z.asIdeal) :
    ∃ x, specAway u x = z := by
  change z ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away u)))
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away u) u]
  exact hu

theorem smoothAt_threeRowMinor {S : Type} [CommRing S] (v : Fin 3 → ChartPolynomial S)
    (q : Fin 3 ↪ Option (Fin 3))
    [LocallyOfFinitePresentation (specToBase S (EquationRing v))]
    (z : Spec (CommRingCat.of (EquationRing v)))
    (hz : Ideal.Quotient.mk (Ideal.span (Set.range v)) (minorPolynomial v q) ∉ z.asIdeal) :
    z ∈ (specToBase S (EquationRing v)).smoothLocus := by
  let u := (threeRowPresentation v q).jacobian
  obtain ⟨x, rfl⟩ := exists_lift_away u z (by rwa [show u = _ from threeRowPresentation_jacobian v q])
  apply (mem_smoothLocus_openImmersion_iff (specAway u) _ x).mpr
  have hcomp : specAway u ≫ specToBase S (EquationRing v) = specToBase S (JacobianRing v q) := by
    rw [specAway, specToBase, ← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq S (EquationRing v) (JacobianRing v q)).symm
  have hdim : SmoothOfRelativeDimension 1 (specToBase S (JacobianRing v q)) := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    apply RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1))
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr (jacobianRing_standardSmooth v q)
  have hs : Smooth (specToBase S (JacobianRing v q)) :=
    SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (specAway u ≫ specToBase S (EquationRing v)) := hcomp ▸ hs
  rw [Scheme.Hom.smoothLocus_eq_top]
  trivial

private theorem specMap_toBase {S Q A : Type} [CommRing S] [CommRing Q] [CommRing A]
    [Algebra S Q] [Algebra S A] (π : Q →ₐ[S] A) :
    Spec.map (CommRingCat.ofHom π.toRingHom) ≫ specToBase S Q = specToBase S A := by
  rw [specToBase, ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext π.comp_algebraMap

private theorem smoothAt_of_pivotEquiv {S Q A : Type} [CommRing S] [CommRing Q] [CommRing A]
    [Algebra S Q] [Algebra S A]
    [LocallyOfFinitePresentation (specToBase S Q)] [LocallyOfFinitePresentation (specToBase S A)]
    (π : Q →ₐ[S] A) (u : Q)
    (e : Localization.Away u ≃ₐ[S] Localization.Away (π u))
    (he : ∀ a, e (algebraMap Q (Localization.Away u) a) =
      algebraMap A (Localization.Away (π u)) (π a)) (z : Spec (CommRingCat.of A))
    (hu : π u ∉ z.asIdeal) (hz : (Spec.map (CommRingCat.ofHom π.toRingHom)) z ∈
      (specToBase S Q).smoothLocus) : z ∈ (specToBase S A).smoothLocus := by
  obtain ⟨x, rfl⟩ := exists_lift_away (π u) z hu
  let k := (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom
  let j := k ≫ specAway u
  have : IsOpenImmersion j := by dsimp only [j, k]; infer_instance
  have hj : j = specAway (π u) ≫ Spec.map (CommRingCat.ofHom π.toRingHom) := by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ _ = _
    dsimp only [specAway]
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext he)
  have hjx : j x ∈ (specToBase S Q).smoothLocus := by rw [hj]; exact hz
  have hs := (mem_smoothLocus_openImmersion_iff j (specToBase S Q) x).mp hjx
  apply (mem_smoothLocus_openImmersion_iff (specAway (π u)) (specToBase S A) x).mpr
  change ((specAway (π u) ≫ specToBase S A).stalkMap x).hom.FormallySmooth
  change ((j ≫ specToBase S Q).stalkMap x).hom.FormallySmooth at hs
  have hcomp : j ≫ specToBase S Q = specAway (π u) ≫ specToBase S A := by
    rw [hj, Category.assoc, specMap_toBase]
  rw [hcomp] at hs
  exact hs

open CategoryTheory.Limits
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover CycleQ2IncidenceFirstOrder
  CycleQ2FirstOrderCurve CycleQ2FirstOrderNeighborhood CycleQ2RelativeConstantCurve

/-- The original infinitesimal parameter factors through every open containing
its seed. As a result the original first-order curve inherits smoothness from
the relative family on any such open, for the same section vector. -/
theorem firstOrderCurve_smooth_of_neighborhood (t : Fin 3 → ℂ) (V : parameterScheme.Opens)
    (hseed : seedBasePoint ∈ V) (hs : Smooth ((relativeCurveToBase incidencePoint t) ∣_ V)) :
    Smooth (firstOrderCurveToBase t) := by
  let f := relativeCurveToBase incidencePoint t
  let j := IsOpenImmersion.lift V.ι firstOrderParameterPoint (by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨firstOrderParameterPoint z, (firstOrderParameterPoint_apply z).symm ▸ hseed⟩, rfl⟩)
  have hj : j ≫ V.ι = firstOrderParameterPoint := IsOpenImmersion.lift_fac _ _ _
  have hsq := (IsPullback.of_hasPullback (f ∣_ V) j).paste_horiz (isPullback_morphismRestrict f V).flip
  rw [hj] at hsq
  rw [← (firstOrderCurve_isPullback t).isoIsPullback_hom_snd _ _ hsq]
  infer_instance

open CycleQ2IncidencePolynomialJacobianBinding CycleQ2RelativeCurveChart
  CycleQ2RelativeCurveChartFiber CycleQ2FirstOrderCurveChartFlat
  CycleQ2RelativeCurveSeedProj CycleQ2SpecializedProjectiveCurve
  CycleQ2LiteralAbelJacobiFamily CycleQ2LiteralAbelJacobiSeedLiftPoints
  CycleQ2LiteralAbelJacobiSeedLiftChart

attribute [local instance] CycleQ2RelativeCurveChartFiber.incidenceCurveChartCommRing
  CycleQ2RelativeCurveChartFiber.seedCurveChartCommRing

private abbrev seed := seedPoint (57 : ℂ) Complex.I

/-- Pointwise Jacobian criterion on the actual seed chart primes for a fixed
vector. The selected row has an invertible matrix entry at the same prime. -/
def SeedMinorCover (t : Fin 3 → ℂ) : Prop :=
  ∀ (i : Fin 4) (z : PrimeSpectrum (AffineCurveChart seed t i)),
    ∃ (p : CycleQ2SegreCech.Chart) (q : Fin 3 ↪ Option (Fin 3)),
      Ideal.Quotient.mk (affineSectionIdeal seed t i) (seedPivot i p) ∉ z.asIdeal ∧
      curvePolynomialMap t i seed (minorPolynomial (chartEquations seed t i p) q) ∉ z.asIdeal

private instance equationRingLfp {S : Type} [CommRing S] (v : Fin 3 → ChartPolynomial S) :
    LocallyOfFinitePresentation (specToBase S (EquationRing v)) := by
  apply (LocallyOfFinitePresentation.SpecMap_iff _).mpr
  apply RingHom.finitePresentation_algebraMap.mpr
  exact Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range v))

private instance incidenceCurveLfp (t : Fin 3 → ℂ) :
    LocallyOfFinitePresentation (relativeCurveToBase incidencePoint t) := by
  have := CycleQ2RelativeRegularSection.parameter_noetherian
  have := CycleQ2RelativeCurveNeighborhood.relativeCurveToBase_proper incidencePoint t
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

theorem seed_mem_smoothCurveBase_of_minors (t : Fin 3 → ℂ) (h : SeedMinorCover t) :
    seedBasePoint ∈ smoothCurveBase t := by
  apply (seed_mem_smoothCurveBase_iff t).mpr
  intro x
  obtain ⟨i, z, _, hx⟩ := exists_seedChart_prime t x
  obtain ⟨p, q, hp, hq⟩ := h i z
  let v := chartEquations incidencePoint t i p
  let π := toCurve incidencePoint t i p
  let y := movingPrime t i z
  let j := movingChartToCurve t i
  let f := relativeCurveToBase incidencePoint t
  have hj : j ≫ f = specToBase ParameterAlgebra (AffineCurveChart incidencePoint t i) :=
    CycleQ2FirstOrderCurveCharts.originalCurveChart_overBase t i
  have : LocallyOfFinitePresentation (specToBase ParameterAlgebra (AffineCurveChart incidencePoint t i)) := by
    rw [← hj]
    infer_instance
  have hp' : π (rowPivot incidencePoint t i p) ∉ y.asIdeal := by
    rw [show π (rowPivot incidencePoint t i p) = _ from toCurve_rowPivot incidencePoint t i p]
    exact (pivot_notMem_movingPrime_iff t i z p).mpr hp
  have hq' : curvePolynomialMap t i incidencePoint (minorPolynomial v q) ∉ y.asIdeal := by
    apply (jacobianMinor_notMem_movingPrime_iff t i z v q).mpr
    change curvePolynomialMap t i seed (jacobianMinor
      (fun k => MvPolynomial.map seedMap (chartEquations incidencePoint t i p k)) q) ∉ z.asIdeal
    rw [chartEquations, sectionRows_map]
    exact hq
  have hs := smoothAt_threeRowMinor v q (PrimeSpectrum.comap π.toRingHom y) hq'
  have hloc := smoothAt_of_pivotEquiv π (rowPivot incidencePoint t i p) (pivotEquiv t i p)
    (pivotEquiv_algebraMap t i p) y hp' hs
  change (f.stalkMap (seedCurveToRelative t x)).hom.FormallySmooth
  rw [← hx]
  apply (mem_smoothLocus_openImmersion_iff j f y).mpr
  change ((j ≫ f).stalkMap y).hom.FormallySmooth
  rw [hj]
  exact hloc

/-- A smooth dimension-one original seed member supplies all the concrete
Jacobian minors of the same section after restricting to its matrix pivots. -/
theorem seedMinorCover_of_smooth_seed (t : Fin 3 → ℂ)
    (hs : SmoothOfRelativeDimension 1 (specializedCurveToBase seed t)) : SeedMinorCover t := by
  intro i z
  obtain ⟨p, hp⟩ := exists_seedPivot_notMem t i z
  let v := chartEquations seed t i p
  let π := toCurve seed t i p
  let P := z.asIdeal.comap π.toRingHom
  have hu : rowPivot seed t i p ∉ P := by
    change π (rowPivot seed t i p) ∉ z.asIdeal
    rw [show π (rowPivot seed t i p) = _ from toCurve_rowPivot seed t i p]
    exact hp
  obtain ⟨q, hq⟩ := CycleQ2LiteralAbelJacobiSeedLiftConverse.exists_minor_notMem_of_smooth_away
    v (by decide) P _ hu (seedRowPivot_smoothOfRelativeDimension t i p hs)
  refine ⟨p, q, hp, ?_⟩
  have htranspose : minorPolynomial v q = (Matrix.of fun a b : Fin 3 => pderiv (q b) (v a)).det :=
    Matrix.det_transpose _
  change Ideal.Quotient.mk (Ideal.span (Set.range v)) (minorPolynomial v q) ∉ P
  rwa [htranspose]

/-- The original section family and its unchanged first-order germ are smooth
once the three original equations pass the Jacobian test at the seed. -/
theorem smooth_neighborhood_of_seed_minors (t : Fin 3 → ℂ) (h : SeedMinorCover t) :
    Smooth (firstOrderCurveToBase t) ∧
    ∃ V : parameterScheme.Opens, seedBasePoint ∈ V ∧
      Smooth ((relativeCurveToBase incidencePoint t) ∣_ V) ∧
      IsProper ((relativeCurveToBase incidencePoint t) ∣_ V) ∧
      Function.Surjective ((relativeCurveToBase incidencePoint t) ∣_ V) := by
  have hx := (seed_mem_smoothCurveBase_iff t).mp (seed_mem_smoothCurveBase_of_minors t h)
  obtain ⟨V, hV, hs, hp, hsurj⟩ := (exists_smooth_proper_surjective_neighborhood_iff t).mpr hx
  exact ⟨firstOrderCurve_smooth_of_neighborhood t V hV hs, V, hV, hs, hp, hsurj⟩

/-- Smoothness of the original specialized seed in the expected dimension
gives a smooth proper surjective neighborhood of the same moving curve. -/
theorem smooth_neighborhood_of_smooth_seed (t : Fin 3 → ℂ)
    (hs : SmoothOfRelativeDimension 1 (specializedCurveToBase seed t)) :
    ∃ V : parameterScheme.Opens, seedBasePoint ∈ V ∧
      Smooth ((relativeCurveToBase incidencePoint t) ∣_ V) ∧
      IsProper ((relativeCurveToBase incidencePoint t) ∣_ V) ∧
      Function.Surjective ((relativeCurveToBase incidencePoint t) ∣_ V) :=
  (smooth_neighborhood_of_seed_minors t (seedMinorCover_of_smooth_seed t hs)).2

end CycleQ2LiteralAbelJacobiSeedLift

end

end
