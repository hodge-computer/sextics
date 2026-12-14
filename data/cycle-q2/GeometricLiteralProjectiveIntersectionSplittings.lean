import Proposal.GeometricLiteralProjectiveDualFamily

/-!
# Restriction and splitting on intersections of the deformation charts

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Actual finite intersections of the twelve projective deformation charts

The denominator is the product of the original chart denominators,
indexed by an actual finite set of the original twelve vertices.
Both native rings are genuine homogeneous localizations. The reduction
is induced by the original graded reduction and its affine Proj square
uses the actual finite intersection opens of the original schemes.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveIntersections

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
  CycleQ2CartierSurfaceGrading CycleQ2ProjectiveCartierIdeal
  CycleQ2GeometricSeedNormalIdeals CycleQ2LiteralGradedDeformation
  CycleQ2LiteralGradedReduction CycleQ2LiteralProjectiveDeformation
  CycleQ2GradedAwaySpecialization

abbrev Vertex := Fin 4 × Fin 3

def thickProduct (s : Finset Vertex) : GradedDeformation :=
  ∏ v ∈ s, chartDenominator v.1 v.2

def closedProduct (s : Finset Vertex) : SurfaceRing 57 1 :=
  ∏ v ∈ s, refinedDenominator 57 1 v.1 v.2

def productDegree (s : Finset Vertex) : ℕ :=
  ∑ v ∈ s, (coverDegree v.1 + 1)

theorem thickProduct_homogeneous (s : Finset Vertex) :
    thickProduct s ∈ deformationGrade (productDegree s) :=
  SetLike.prod_mem_graded deformationGrade _ _ (fun v _ => chartDenominator_homogeneous v.1 v.2)

theorem closedProduct_homogeneous (s : Finset Vertex) :
    closedProduct s ∈ surfaceGrade 57 1 (productDegree s) :=
  SetLike.prod_mem_graded (surfaceGrade 57 1) _ _
    (fun v _ => refinedDenominator_homogeneous 57 1 v.1 v.2)

theorem productDegree_pos {s : Finset Vertex} (hs : s.Nonempty) : 0 < productDegree s :=
  Finset.sum_pos (fun _ _ => by omega) hs

theorem reduction_thickProduct (s : Finset Vertex) :
    reductionGraded (thickProduct s) = closedProduct s := by
  rw [thickProduct, map_prod]
  exact Finset.prod_congr rfl (fun v _ => reduction_chartDenominator v.1 v.2)

theorem thickProduct_dvd {s t : Finset Vertex} (hst : s ⊆ t) : thickProduct s ∣ thickProduct t :=
  Finset.prod_dvd_prod_of_subset s t _ hst

theorem closedProduct_dvd {s t : Finset Vertex} (hst : s ⊆ t) : closedProduct s ∣ closedProduct t :=
  Finset.prod_dvd_prod_of_subset s t _ hst

theorem thickProduct_factor {s t : Finset Vertex} (hst : s ⊆ t) :
    thickProduct t = thickProduct s * thickProduct (t \ s) := by
  simpa only [thickProduct, mul_comm] using
    (Finset.prod_sdiff (f := fun v : Vertex => chartDenominator v.1 v.2) hst).symm

theorem closedProduct_factor {s t : Finset Vertex} (hst : s ⊆ t) :
    closedProduct t = closedProduct s * closedProduct (t \ s) := by
  simpa only [closedProduct, mul_comm] using
    (Finset.prod_sdiff (f := fun v : Vertex => refinedDenominator 57 1 v.1 v.2) hst).symm

abbrev ThickRing (s : Finset Vertex) := Away deformationGrade (thickProduct s)
abbrev ClosedRing (s : Finset Vertex) := Away (surfaceGrade 57 1) (closedProduct s)
abbrev ThickCone (s : Finset Vertex) := Localization.Away (thickProduct s)
abbrev ClosedCone (s : Finset Vertex) := Localization.Away (closedProduct s)

def thickOpen (s : Finset Vertex) : projectiveDeformation.Opens :=
  Proj.basicOpen deformationGrade (thickProduct s)

def closedOpen (s : Finset Vertex) : (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).Opens :=
  Proj.basicOpen (surfaceGrade 57 1) (closedProduct s)

theorem thickOpen_eq (s : Finset Vertex) : thickOpen s = ⨅ v ∈ s, chartOpen v.1 v.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [thickOpen, thickProduct]
  | @insert v s hv ih =>
    simp only [thickOpen, thickProduct, Finset.prod_insert hv, Proj.basicOpen_mul] at *
    simpa only [Finset.iInf_insert, chartOpen] using
      congrArg (fun U => chartOpen v.1 v.2 ⊓ U) ih

theorem closedOpen_eq (s : Finset Vertex) :
    closedOpen s = ⨅ v ∈ s, refinedOpen 57 1 v.1 v.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [closedOpen, closedProduct]
  | @insert v s hv ih =>
    simp only [closedOpen, closedProduct, Finset.prod_insert hv, Proj.basicOpen_mul] at *
    simpa only [Finset.iInf_insert, refinedOpen] using
      congrArg (fun U => refinedOpen 57 1 v.1 v.2 ⊓ U) ih

def nativeReduction (s : Finset Vertex) : ThickRing s →+* ClosedRing s :=
  awayMapOfEq reductionGraded (thickProduct s) (closedProduct s) (reduction_thickProduct s)

theorem nativeReduction_mk (s : Finset Vertex) (n : ℕ) (p : GradedDeformation)
    (hp : p ∈ deformationGrade (n • productDegree s)) :
    nativeReduction s (Away.mk deformationGrade (thickProduct_homogeneous s) n p hp) =
      Away.mk (surfaceGrade 57 1) (closedProduct_homogeneous s) n (reduction p) (reductionGraded.2 hp) :=
  awayMapOfEq_mk reductionGraded _ _ (reduction_thickProduct s)
    (thickProduct_homogeneous s) (closedProduct_homogeneous s) n p hp

theorem nativeReduction_surjective (s : Finset Vertex) : Function.Surjective (nativeReduction s) := by
  intro x
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective (surfaceGrade 57 1) (closedProduct_homogeneous s) x
  obtain ⟨q,hq,rfl⟩ := reduction_homogeneous_surjective _ p hp
  exact ⟨Away.mk deformationGrade (thickProduct_homogeneous s) n q hq, nativeReduction_mk s n q hq⟩

theorem closedFiber_preimage_thickOpen (s : Finset Vertex) :
    closedFiber ⁻¹ᵁ thickOpen s = closedOpen s := by
  change Proj.basicOpen (surfaceGrade 57 1) (reductionGraded (thickProduct s)) = _
  rw [reduction_thickProduct]
  rfl

@[reassoc] theorem nativeReduction_scheme_square (s : Finset Vertex) (hs : s.Nonempty) :
    Proj.awayι (surfaceGrade 57 1) (closedProduct s) (closedProduct_homogeneous s) (productDegree_pos hs) ≫
        closedFiber =
      Spec.map (CommRingCat.ofHom (nativeReduction s)) ≫
        Proj.awayι deformationGrade (thickProduct s) (thickProduct_homogeneous s) (productDegree_pos hs) :=
  awayι_comp_map_of_eq reductionGraded reduction_irrelevant_le _ _ (reduction_thickProduct s)
    (productDegree_pos hs) (thickProduct_homogeneous s) (closedProduct_homogeneous s)

end CycleQ2LiteralProjectiveIntersections

end

/-!
## Faithful epsilon coefficients on the actual finite chart intersections

The native reduction is the original graded reduction on the literal
product denominator. Its kernel and epsilon annihilator are computed
with all localization torsion retained. The faithful coefficient module
is the genuine reduced intersection ring with its genuine reduced action.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveIntersectionKernel

open HomogeneousLocalization CycleQ2CartierSurfaceGrading CycleQ2ProjectiveCartierIdeal
  CycleQ2GeometricSeedNormalIdeals CycleQ2LiteralGradedDeformation
  CycleQ2LiteralGradedReduction CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveIntersections

/-- The original epsilon is already homogeneous of degree zero. -/
def nativeEpsilon (s : Finset Vertex) : ThickRing s :=
  fromZeroRingHom deformationGrade (Submonoid.powers (thickProduct s))
    ⟨epsilonElement, epsilonElement_mem_grade⟩

theorem nativeEpsilon_val (s : Finset Vertex) :
    (nativeEpsilon s).val =
      algebraMap GradedDeformation (Localization.Away (thickProduct s)) epsilonElement := rfl

theorem nativeReduction_mk_eq_zero_iff (s : Finset Vertex) (n : ℕ)
    (p : GradedDeformation) (hp : p ∈ deformationGrade (n • (productDegree s))) :
    nativeReduction s (Away.mk deformationGrade (thickProduct_homogeneous s) n p hp) = 0 ↔
      ∃ k : ℕ, reduction (thickProduct s ^ k * p) = 0 := by
  rw [nativeReduction_mk, HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero,
    Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨⟨b,hb⟩,hz⟩
    obtain ⟨k,rfl⟩ := hb
    refine ⟨k, ?_⟩
    rw [map_mul, map_pow]
    change reductionGraded (thickProduct s) ^ k * reduction p = 0
    rw [reduction_thickProduct]
    exact hz
  · rintro ⟨k,hk⟩
    refine ⟨⟨closedProduct s ^ k,
      Submonoid.pow_mem _ (Submonoid.mem_powers _) _⟩, ?_⟩
    rw [map_mul, map_pow] at hk
    change reductionGraded (thickProduct s) ^ k * reduction p = 0 at hk
    rwa [reduction_thickProduct] at hk

theorem nativeKernel_eq_comap (s : Finset Vertex) :
    RingHom.ker (nativeReduction s) =
      ((RingHom.ker reduction.toRingHom).map
        (algebraMap GradedDeformation (Localization.Away (thickProduct s)))).comap
        (algebraMap (ThickRing s) (Localization.Away (thickProduct s))) := by
  ext x
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective deformationGrade (thickProduct_homogeneous s) x
  change nativeReduction s (Away.mk deformationGrade (thickProduct_homogeneous s) n p hp) = 0 ↔ _
  rw [nativeReduction_mk_eq_zero_iff]
  change (∃ k : ℕ, reduction (thickProduct s ^ k * p) = 0) ↔
    (Away.mk deformationGrade (thickProduct_homogeneous s) n p hp).val ∈
      (RingHom.ker reduction.toRingHom).map
        (algebraMap GradedDeformation (Localization.Away (thickProduct s)))
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_mem_map_algebraMap_iff]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨thickProduct s ^ k, ⟨k,rfl⟩, hk⟩
  · rintro ⟨t,⟨k,rfl⟩,hk⟩
    exact ⟨k,hk⟩

/-- The actual native kernel is generated by the original epsilon. -/
theorem nativeKernel_principal (s : Finset Vertex) :
    RingHom.ker (nativeReduction s) = Ideal.span ({nativeEpsilon s} : Set (ThickRing s)) := by
  rw [nativeKernel_eq_comap, reduction_kernel_principal, Ideal.map_span, Set.image_singleton,
    ← nativeEpsilon_val]
  exact CycleQ2GradedLocalizationProjection.principalIdeal_comap_val deformationGrade
    (thickProduct_homogeneous s) (nativeEpsilon s)

/-- No cancellation of chart denominators is assumed: the two sides use
exactly the same surviving localization torsion. -/
theorem nativeEpsilon_mul_eq_zero_iff (s : Finset Vertex) (x : ThickRing s) :
    nativeEpsilon s * x = 0 ↔ nativeReduction s x = 0 := by
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective deformationGrade (thickProduct_homogeneous s) x
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_zero, nativeEpsilon_val, Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff,
    nativeReduction_mk_eq_zero_iff]
  constructor
  · rintro ⟨⟨b,hb⟩,hz⟩
    obtain ⟨k,rfl⟩ := hb
    refine ⟨k, (epsilon_mul_eq_zero_iff _).mp ?_⟩
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hz
  · rintro ⟨k,hk⟩
    refine ⟨⟨thickProduct s ^ k,
      Submonoid.pow_mem _ (Submonoid.mem_powers _) _⟩, ?_⟩
    have hz := (epsilon_mul_eq_zero_iff _).mpr hk
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hz

theorem nativeReduction_epsilon (s : Finset Vertex) :
    nativeReduction s (nativeEpsilon s) = 0 := by
  apply (nativeEpsilon_mul_eq_zero_iff s _).mp
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_zero, nativeEpsilon_val,
    ← map_mul, epsilonElement_square, map_zero]

theorem nativeKernel_mul_zero (s : Finset Vertex) (x y : ThickRing s)
    (hx : nativeReduction s x = 0) (hy : nativeReduction s y = 0) : x * y = 0 := by
  have hx' : x ∈ Ideal.span ({nativeEpsilon s} : Set (ThickRing s)) := by
    rw [← nativeKernel_principal]
    exact hx
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton'.mp hx'
  rw [mul_assoc, (nativeEpsilon_mul_eq_zero_iff s y).mpr hy, mul_zero]

/-- A lift is used only to define the coefficient map. Its independence
is proved from the actual annihilator identity below. -/
def nativeLift (s : Finset Vertex) (x : ClosedRing s) : ThickRing s :=
  (nativeReduction_surjective s x).choose

theorem nativeLift_reduction (s : Finset Vertex) (x : ClosedRing s) :
    nativeReduction s (nativeLift s x) = x := (nativeReduction_surjective s x).choose_spec

def epsilonCoefficient (s : Finset Vertex) (x : ClosedRing s) : ThickRing s :=
  nativeEpsilon s * nativeLift s x

theorem epsilonCoefficient_of_reduction (s : Finset Vertex) (x : ThickRing s) :
    epsilonCoefficient s (nativeReduction s x) = nativeEpsilon s * x := by
  apply sub_eq_zero.mp
  rw [epsilonCoefficient, ← mul_sub, nativeEpsilon_mul_eq_zero_iff,
    map_sub, nativeLift_reduction, sub_self]

theorem reduction_epsilonCoefficient (s : Finset Vertex) (x : ClosedRing s) :
    nativeReduction s (epsilonCoefficient s x) = 0 := by
  rw [epsilonCoefficient, map_mul, nativeReduction_epsilon, zero_mul]

local instance nativeReductionAlgebra (s : Finset Vertex) :
    Algebra (ThickRing s) (ClosedRing s) := (nativeReduction s).toAlgebra

def epsilonLinear (s : Finset Vertex) : ClosedRing s →ₗ[ThickRing s] ThickRing s where
  toFun := epsilonCoefficient s
  map_add' x y := by
    obtain ⟨u,rfl⟩ := nativeReduction_surjective s x
    obtain ⟨v,rfl⟩ := nativeReduction_surjective s y
    rw [← map_add, epsilonCoefficient_of_reduction, epsilonCoefficient_of_reduction,
      epsilonCoefficient_of_reduction, mul_add]
  map_smul' z x := by
    obtain ⟨u,rfl⟩ := nativeReduction_surjective s x
    change epsilonCoefficient s (nativeReduction s z * nativeReduction s u) =
      z * epsilonCoefficient s (nativeReduction s u)
    rw [← map_mul, epsilonCoefficient_of_reduction, epsilonCoefficient_of_reduction]
    ring

theorem epsilonCoefficient_injective (s : Finset Vertex) :
    Function.Injective (epsilonCoefficient s) := by
  intro x y hxy
  apply sub_eq_zero.mp
  obtain ⟨u,hu⟩ := nativeReduction_surjective s (x - y)
  rw [← hu]
  apply (nativeEpsilon_mul_eq_zero_iff s u).mp
  rw [← epsilonCoefficient_of_reduction, hu]
  change epsilonLinear s (x - y) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hxy

/-- The faithful coefficient module is the original reduced chart ring,
with exactly the scalar action induced by the original reduction. -/
def epsilonKernelEquiv (s : Finset Vertex) :
    ClosedRing s ≃ₗ[ThickRing s] RingHom.ker (nativeReduction s) :=
  LinearEquiv.ofBijective
    ((epsilonLinear s).codRestrict _ (reduction_epsilonCoefficient s)) (by
      constructor
      · intro x y hxy
        exact epsilonCoefficient_injective s (congrArg Subtype.val hxy)
      · rintro ⟨z,hz⟩
        have hm : z ∈ Ideal.span ({nativeEpsilon s} : Set (ThickRing s)) := by
          rw [← nativeKernel_principal]
          exact hz
        obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.mp hm
        refine ⟨nativeReduction s u, Subtype.ext ?_⟩
        change epsilonCoefficient s (nativeReduction s u) = z
        rw [epsilonCoefficient_of_reduction, mul_comm, hu])

end CycleQ2LiteralProjectiveIntersectionKernel

end

/-!
## The genuine degree-zero projection on finite chart intersections

The original reduction commutes with the actual degree-zero projections
on every finite product denominator. Its ordinary kernel is the original
square-zero epsilon ideal. Projection is multiplicative on lifts of
native functions, using that same actual kernel and reduced action.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveIntersectionProjection

open HomogeneousLocalization CycleQ2CartierSurfaceGrading CycleQ2ProjectiveCartierIdeal
  CycleQ2GeometricSeedNormalIdeals CycleQ2LiteralGradedDeformation
  CycleQ2LiteralGradedReduction CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionKernel CycleQ2GradedLocalizationProjection

def ordinaryReduction (s : Finset Vertex) : ThickCone s →+* ClosedCone s :=
  IsLocalization.map (M := Submonoid.powers (thickProduct s))
    (T := Submonoid.powers (closedProduct s))
    (ClosedCone s) reduction.toRingHom (by
    rintro y ⟨n,rfl⟩
    change reduction (thickProduct s ^ n) ∈ Submonoid.powers (closedProduct s)
    rw [map_pow]
    change reductionGraded (thickProduct s) ^ n ∈ _
    rw [reduction_thickProduct]
    exact ⟨n,rfl⟩)

theorem ordinaryReduction_fraction (s : Finset Vertex) (n : ℕ) (p : GradedDeformation) :
    ordinaryReduction s (fraction (thickProduct s) n p) =
      fraction (closedProduct s) n (reduction p) := by
  unfold ordinaryReduction fraction
  rw [IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  change reduction (thickProduct s ^ n) = closedProduct s ^ n
  rw [map_pow]
  exact congrArg (fun x => x ^ n) (reduction_thickProduct s)

theorem ordinaryReduction_val (s : Finset Vertex) (x : ThickRing s) :
    ordinaryReduction s x.val = (nativeReduction s x).val := by
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective deformationGrade (thickProduct_homogeneous s) x
  rw [nativeReduction_mk, Away.val_mk, Away.val_mk, Localization.mk_eq_mk', Localization.mk_eq_mk']
  exact ordinaryReduction_fraction s n p

theorem reduction_projected_numerator (n : ℕ) (p : GradedDeformation) :
    reduction (GradedRing.proj deformationGrade n p) =
      GradedRing.proj (surfaceGrade 57 1) n (reduction p) :=
  reductionGraded.map_directSumDecompose

def thickProjection (s : Finset Vertex) : ThickCone s →+ ThickRing s :=
  degreeZeroAddHom deformationGrade (thickProduct_homogeneous s)

def closedProjection (s : Finset Vertex) : ClosedCone s →+ ClosedRing s :=
  degreeZeroAddHom (surfaceGrade 57 1) (closedProduct_homogeneous s)

theorem thickProjection_val (s : Finset Vertex) (x : ThickRing s) :
    thickProjection s x.val = x :=
  degreeZero_val deformationGrade (thickProduct_homogeneous s) x

theorem closedProjection_val (s : Finset Vertex) (x : ClosedRing s) :
    closedProjection s x.val = x :=
  degreeZero_val (surfaceGrade 57 1) (closedProduct_homogeneous s) x

/-- The cross-ring projection square uses the original graded reduction,
including all possible localization torsion. -/
theorem projection_reduction (s : Finset Vertex) (z : ThickCone s) :
    nativeReduction s (thickProjection s z) =
      closedProjection s (ordinaryReduction s z) := by
  obtain ⟨n,p,rfl⟩ := exists_fraction (thickProduct s) z
  change nativeReduction s (degreeZero deformationGrade (thickProduct_homogeneous s)
      (fraction (thickProduct s) n p)) = _
  rw [degreeZero_fraction, ordinaryReduction_fraction]
  change nativeReduction s (projectedFraction deformationGrade (thickProduct_homogeneous s) n p) =
    degreeZero (surfaceGrade 57 1) (closedProduct_homogeneous s)
      (fraction (closedProduct s) n (reduction p))
  rw [degreeZero_fraction]
  unfold projectedFraction
  rw [nativeReduction_mk]
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk, Localization.mk_eq_mk']
  congr 1
  exact reduction_projected_numerator _ p

theorem ordinaryReduction_fraction_eq_zero_iff (s : Finset Vertex) (n : ℕ)
    (p : GradedDeformation) :
    ordinaryReduction s (fraction (thickProduct s) n p) = 0 ↔
      ∃ k : ℕ, reduction (thickProduct s ^ k * p) = 0 := by
  rw [ordinaryReduction_fraction, fraction, IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨⟨b,hb⟩,hz⟩
    obtain ⟨k,rfl⟩ := hb
    refine ⟨k, ?_⟩
    rw [map_mul, map_pow]
    change reductionGraded (thickProduct s) ^ k * reduction p = 0
    rw [reduction_thickProduct]
    exact hz
  · rintro ⟨k,hk⟩
    refine ⟨⟨closedProduct s ^ k,
      Submonoid.pow_mem _ (Submonoid.mem_powers _) _⟩, ?_⟩
    rw [map_mul, map_pow] at hk
    change reductionGraded (thickProduct s) ^ k * reduction p = 0 at hk
    rwa [reduction_thickProduct] at hk

theorem ordinaryKernel_principal (s : Finset Vertex) :
    RingHom.ker (ordinaryReduction s) =
      Ideal.span ({algebraMap GradedDeformation (ThickCone s) epsilonElement} :
        Set (ThickCone s)) := by
  have he : RingHom.ker (ordinaryReduction s) = (RingHom.ker reduction.toRingHom).map
      (algebraMap GradedDeformation (ThickCone s)) := by
    ext z
    obtain ⟨n,p,rfl⟩ := exists_fraction (thickProduct s) z
    change ordinaryReduction s (fraction (thickProduct s) n p) = 0 ↔ _
    rw [ordinaryReduction_fraction_eq_zero_iff, fraction, IsLocalization.mk'_mem_map_algebraMap_iff]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨thickProduct s ^ k, ⟨k,rfl⟩, hk⟩
    · rintro ⟨t,⟨k,rfl⟩,hk⟩
      exact ⟨k,hk⟩
  rw [he, reduction_kernel_principal, Ideal.map_span, Set.image_singleton]

theorem ordinaryKernel_mul_zero (s : Finset Vertex) (x y : ThickCone s)
    (hx : ordinaryReduction s x = 0) (hy : ordinaryReduction s y = 0) : x * y = 0 := by
  have hx' : x ∈ Ideal.span ({algebraMap GradedDeformation (ThickCone s) epsilonElement} :
      Set (ThickCone s)) := by rw [← ordinaryKernel_principal]; exact hx
  have hy' : y ∈ Ideal.span ({algebraMap GradedDeformation (ThickCone s) epsilonElement} :
      Set (ThickCone s)) := by rw [← ordinaryKernel_principal]; exact hy
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton'.mp hx'
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton'.mp hy'
  calc
    _ = (u * v) * algebraMap GradedDeformation (ThickCone s)
        (epsilonElement * epsilonElement) := by rw [map_mul]; ring
    _ = 0 := by rw [epsilonElement_square, map_zero, mul_zero]

/-- Projection becomes multiplicative on the subring whose original
reductions are degree-zero fractions. This is the condition satisfied
by a genuine splitting evaluated on the native projective chart. -/
theorem thickProjection_mul (s : Finset Vertex) (x y : ThickCone s)
    (hx : ordinaryReduction s x = (nativeReduction s (thickProjection s x)).val)
    (hy : ordinaryReduction s y = (nativeReduction s (thickProjection s y)).val) :
    thickProjection s (x * y) = thickProjection s x * thickProjection s y := by
  have hdx : ordinaryReduction s (x - (thickProjection s x).val) = 0 := by
    rw [map_sub, ordinaryReduction_val, hx, sub_self]
  have hdy : ordinaryReduction s (y - (thickProjection s y).val) = 0 := by
    rw [map_sub, ordinaryReduction_val, hy, sub_self]
  have hzero := ordinaryKernel_mul_zero s (x - (thickProjection s x).val)
    (y - (thickProjection s y).val) hdx hdy
  have hprod : x * y = (thickProjection s x).val * y +
      x * (thickProjection s y).val - (thickProjection s x).val * (thickProjection s y).val := by
    linear_combination hzero
  rw [hprod, map_sub, map_add]
  change degreeZero deformationGrade (thickProduct_homogeneous s)
        ((thickProjection s x).val * y) +
      degreeZero deformationGrade (thickProduct_homogeneous s)
        (x * (thickProjection s y).val) -
      degreeZero deformationGrade (thickProduct_homogeneous s)
        ((thickProjection s x).val * (thickProjection s y).val) = _
  rw [degreeZero_mul_homogeneous, degreeZero_homogeneous_mul,
    degreeZero_mul_homogeneous, degreeZero_val]
  change thickProjection s x * thickProjection s y +
    thickProjection s x * thickProjection s y -
    thickProjection s x * thickProjection s y = _
  abel

end CycleQ2LiteralProjectiveIntersectionProjection

end

/-!
## Actual restriction maps on the finite projective intersections

Ordinary localization maps, homogeneous localization maps, and genuine
scheme section restrictions are bound to the same original product
factorization. Reduction, projection, and faithful epsilon coefficients
commute with these maps. The native restrictions satisfy the actual
composition law before any splitting difference or cup is assembled.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveIntersectionRestrictions

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
  CycleQ2GeometricSeedNormalIdeals CycleQ2CartierSurfaceGrading
  CycleQ2LiteralGradedDeformation CycleQ2LiteralGradedReduction
  CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionKernel CycleQ2LiteralProjectiveIntersectionProjection
  CycleQ2GradedLocalizationProjection

def thickConeRestriction {s t : Finset Vertex} (hst : s ⊆ t) : ThickCone s →ₐ[GradedDeformation] ThickCone t :=
  CycleQ2GeometricKernelLocalization.thickRestriction GradedDeformation (thickProduct_dvd hst)

def closedConeRestriction {s t : Finset Vertex} (hst : s ⊆ t) : ClosedCone s →ₐ[SurfaceRing 57 1] ClosedCone t :=
  CycleQ2GeometricKernelLocalization.thickRestriction (SurfaceRing 57 1) (closedProduct_dvd hst)

theorem thickConeRestriction_base {s t : Finset Vertex} (hst : s ⊆ t) (x : GradedDeformation) :
    thickConeRestriction hst (algebraMap GradedDeformation (ThickCone s) x) =
      algebraMap GradedDeformation (ThickCone t) x := (thickConeRestriction hst).commutes x

theorem closedConeRestriction_base {s t : Finset Vertex} (hst : s ⊆ t) (x : SurfaceRing 57 1) :
    closedConeRestriction hst (algebraMap (SurfaceRing 57 1) (ClosedCone s) x) =
      algebraMap (SurfaceRing 57 1) (ClosedCone t) x := (closedConeRestriction hst).commutes x

def thickRestriction {s t : Finset Vertex} (hst : s ⊆ t) : ThickRing s →+* ThickRing t :=
  HomogeneousLocalization.awayMap deformationGrade (thickProduct_homogeneous (t \ s)) (thickProduct_factor hst)

def closedRestriction {s t : Finset Vertex} (hst : s ⊆ t) : ClosedRing s →+* ClosedRing t :=
  HomogeneousLocalization.awayMap (surfaceGrade 57 1) (closedProduct_homogeneous (t \ s)) (closedProduct_factor hst)

theorem thickRestriction_val {s t : Finset Vertex} (hst : s ⊆ t) (x : ThickRing s) :
    (thickRestriction hst x).val = thickConeRestriction hst x.val :=
  homogeneousRestriction_val deformationGrade (thickProduct_homogeneous (t \ s))
    (thickProduct_factor hst) (thickConeRestriction hst) x

theorem closedRestriction_val {s t : Finset Vertex} (hst : s ⊆ t) (x : ClosedRing s) :
    (closedRestriction hst x).val = closedConeRestriction hst x.val :=
  homogeneousRestriction_val (surfaceGrade 57 1) (closedProduct_homogeneous (t \ s))
    (closedProduct_factor hst) (closedConeRestriction hst) x

theorem thickProjection_restrict {s t : Finset Vertex} (hst : s ⊆ t) (x : ThickCone s) :
    thickProjection t (thickConeRestriction hst x) = thickRestriction hst (thickProjection s x) :=
  degreeZero_naturality deformationGrade (thickProduct_homogeneous s)
    (thickProduct_homogeneous (t \ s)) (thickProduct_factor hst)
    (thickProduct_homogeneous t) (thickConeRestriction hst) x

theorem closedProjection_restrict {s t : Finset Vertex} (hst : s ⊆ t) (x : ClosedCone s) :
    closedProjection t (closedConeRestriction hst x) = closedRestriction hst (closedProjection s x) :=
  degreeZero_naturality (surfaceGrade 57 1) (closedProduct_homogeneous s)
    (closedProduct_homogeneous (t \ s)) (closedProduct_factor hst)
    (closedProduct_homogeneous t) (closedConeRestriction hst) x

theorem ordinaryReduction_base (s : Finset Vertex) (x : GradedDeformation) :
    ordinaryReduction s (algebraMap GradedDeformation (ThickCone s) x) =
      algebraMap (SurfaceRing 57 1) (ClosedCone s) (reduction x) := IsLocalization.map_eq _ x

theorem ordinaryReduction_restrict {s t : Finset Vertex} (hst : s ⊆ t) (x : ThickCone s) :
    ordinaryReduction t (thickConeRestriction hst x) = closedConeRestriction hst (ordinaryReduction s x) := by
  have he : (ordinaryReduction t).comp (thickConeRestriction hst).toRingHom =
      (closedConeRestriction hst).toRingHom.comp (ordinaryReduction s) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (thickProduct s))
    apply RingHom.ext
    intro z
    change ordinaryReduction t (thickConeRestriction hst _) = closedConeRestriction hst (ordinaryReduction s _)
    rw [thickConeRestriction_base, ordinaryReduction_base, ordinaryReduction_base, closedConeRestriction_base]
  exact RingHom.congr_fun he x

theorem nativeReduction_restrict {s t : Finset Vertex} (hst : s ⊆ t) (x : ThickRing s) :
    nativeReduction t (thickRestriction hst x) = closedRestriction hst (nativeReduction s x) := by
  apply HomogeneousLocalization.val_injective
  rw [← ordinaryReduction_val, thickRestriction_val, ordinaryReduction_restrict,
    ordinaryReduction_val, closedRestriction_val]

theorem thickConeRestriction_comp {s t u : Finset Vertex} (hst : s ⊆ t) (htu : t ⊆ u) (x : ThickCone s) :
    thickConeRestriction htu (thickConeRestriction hst x) = thickConeRestriction (hst.trans htu) x := by
  have he : (thickConeRestriction htu).comp (thickConeRestriction hst) = thickConeRestriction (hst.trans htu) := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (thickProduct s))
    apply RingHom.ext
    intro z
    change thickConeRestriction htu (thickConeRestriction hst _) = thickConeRestriction (hst.trans htu) _
    rw [thickConeRestriction_base, thickConeRestriction_base, thickConeRestriction_base]
  exact AlgHom.congr_fun he x

theorem closedConeRestriction_comp {s t u : Finset Vertex} (hst : s ⊆ t) (htu : t ⊆ u) (x : ClosedCone s) :
    closedConeRestriction htu (closedConeRestriction hst x) = closedConeRestriction (hst.trans htu) x := by
  have he : (closedConeRestriction htu).comp (closedConeRestriction hst) = closedConeRestriction (hst.trans htu) := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (closedProduct s))
    apply RingHom.ext
    intro z
    change closedConeRestriction htu (closedConeRestriction hst _) = closedConeRestriction (hst.trans htu) _
    rw [closedConeRestriction_base, closedConeRestriction_base, closedConeRestriction_base]
  exact AlgHom.congr_fun he x

theorem thickRestriction_comp {s t u : Finset Vertex} (hst : s ⊆ t) (htu : t ⊆ u) (x : ThickRing s) :
    thickRestriction htu (thickRestriction hst x) = thickRestriction (hst.trans htu) x := by
  apply HomogeneousLocalization.val_injective
  rw [thickRestriction_val, thickRestriction_val, thickRestriction_val, thickConeRestriction_comp]

theorem closedRestriction_comp {s t u : Finset Vertex} (hst : s ⊆ t) (htu : t ⊆ u) (x : ClosedRing s) :
    closedRestriction htu (closedRestriction hst x) = closedRestriction (hst.trans htu) x := by
  apply HomogeneousLocalization.val_injective
  rw [closedRestriction_val, closedRestriction_val, closedRestriction_val, closedConeRestriction_comp]

theorem thickRestriction_epsilon {s t : Finset Vertex} (hst : s ⊆ t) :
    thickRestriction hst (nativeEpsilon s) = nativeEpsilon t :=
  HomogeneousLocalization.awayMap_fromZeroRingHom deformationGrade
    (thickProduct_homogeneous (t \ s)) (thickProduct_factor hst) _

/-- The unique genuine epsilon coefficient is preserved, before any
choice of split representative or any sheaf cup is made. -/
theorem epsilonCoefficient_restrict {s t : Finset Vertex} (hst : s ⊆ t) (x : ClosedRing s) :
    thickRestriction hst (epsilonCoefficient s x) = epsilonCoefficient t (closedRestriction hst x) := by
  obtain ⟨y,rfl⟩ := nativeReduction_surjective s x
  rw [epsilonCoefficient_of_reduction, map_mul, thickRestriction_epsilon,
    ← nativeReduction_restrict, epsilonCoefficient_of_reduction]

theorem thickOpen_mono {s t : Finset Vertex} (hst : s ⊆ t) : thickOpen t ≤ thickOpen s :=
  Proj.basicOpen_mono deformationGrade _ _ (thickProduct_dvd hst)

theorem closedOpen_mono {s t : Finset Vertex} (hst : s ⊆ t) : closedOpen t ≤ closedOpen s :=
  Proj.basicOpen_mono (surfaceGrade 57 1) _ _ (closedProduct_dvd hst)

def thickSectionsEquiv (s : Finset Vertex) (hs : s.Nonempty) : ThickRing s ≃+* Γ(projectiveDeformation, thickOpen s) :=
  (Proj.basicOpenIsoAway deformationGrade (thickProduct s) (thickProduct_homogeneous s)
    (productDegree_pos hs)).commRingCatIsoToRingEquiv

def closedSectionsEquiv (s : Finset Vertex) (hs : s.Nonempty) :
    ClosedRing s ≃+* Γ(CycleQ2CartierProjectiveCover.projectiveSurface 57 1, closedOpen s) :=
  (Proj.basicOpenIsoAway (surfaceGrade 57 1) (closedProduct s) (closedProduct_homogeneous s)
    (productDegree_pos hs)).commRingCatIsoToRingEquiv

/-- These are the restrictions of the actual deformed structure sheaf. -/
theorem thickSectionsEquiv_restrict {s t : Finset Vertex}
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) (x : ThickRing s) :
    projectiveDeformation.presheaf.map (homOfLE (thickOpen_mono hst)).op (thickSectionsEquiv s hs x) =
      thickSectionsEquiv t ht (thickRestriction hst x) :=
  congrArg (fun k => k x) (Proj.awayMap_awayToSection deformationGrade
    (thickProduct_homogeneous (t \ s)) (thickProduct_factor hst)).symm

/-- These are the restrictions of the original closed structure sheaf. -/
theorem closedSectionsEquiv_restrict {s t : Finset Vertex}
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) (x : ClosedRing s) :
    (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).presheaf.map
        (homOfLE (closedOpen_mono hst)).op (closedSectionsEquiv s hs x) =
      closedSectionsEquiv t ht (closedRestriction hst x) :=
  congrArg (fun k => k x) (Proj.awayMap_awayToSection (surfaceGrade 57 1)
    (closedProduct_homogeneous (t \ s)) (closedProduct_factor hst)).symm

end CycleQ2LiteralProjectiveIntersectionRestrictions

end

/-!
## The same original singleton splittings on every actual intersection

A Cartier index is admissible when one of its three actual coordinate
charts belongs to the finite intersection. The original chosen singleton
splitting extends to that actual product localization. Its degree-zero
projection gives a genuine native ring splitting of the original reduction.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveIntersectionSplittings

open CycleQ2CartierSurfaceGrading CycleQ2ProjectiveCartierIdeal CycleQ2GeometricCartierNormalLift
  CycleQ2GeometricSeedNormalIdeals CycleQ2LiteralGradedDeformation
  CycleQ2LiteralGradedDeformationEquiv CycleQ2LiteralGradedReduction
  CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionKernel
  CycleQ2LiteralProjectiveIntersectionProjection CycleQ2LiteralCartierTransitionBinding
  CycleQ2LiteralCartierSplittings CycleQ2LiteralCartierOverlapSplittings
  CycleQ2GeometricSurfaceFirstOrder

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra

/-- A chart of this singleton cofactor index is among the intersection factors. -/
def Admissible (s : Finset Vertex) (a : Fin 4) : Prop := ∃ l : Fin 3, (a,l) ∈ s

theorem admissible_mono {s t : Finset Vertex} (hst : s ⊆ t) {a : Fin 4}
    (ha : Admissible s a) : Admissible t a := by
  obtain ⟨l,hl⟩ := ha
  exact ⟨l,hst hl⟩

theorem thickCartier_dvd {s : Finset Vertex} {a : Fin 4} (ha : Admissible s a) :
    cartierElement a ∣ thickProduct s := by
  obtain ⟨l,hl⟩ := ha
  refine ⟨coordinateElement l * ∏ v ∈ s.erase (a,l), chartDenominator v.1 v.2, ?_⟩
  change (∏ v ∈ s, chartDenominator v.1 v.2) = _
  rw [← Finset.mul_prod_erase s (fun v : Vertex => chartDenominator v.1 v.2) hl]
  exact mul_assoc _ _ _

theorem closedCartier_dvd {s : Finset Vertex} {a : Fin 4} (ha : Admissible s a) :
    coverElement 57 1 a ∣ closedProduct s := by
  obtain ⟨l,hl⟩ := ha
  refine ⟨CycleQ2GeometricSurfaceCoordinates.coordinateElement 57 1 l *
    ∏ v ∈ s.erase (a,l), refinedDenominator 57 1 v.1 v.2, ?_⟩
  change (∏ v ∈ s, refinedDenominator 57 1 v.1 v.2) = _
  rw [← Finset.mul_prod_erase s (fun v : Vertex => refinedDenominator 57 1 v.1 v.2) hl]
  exact mul_assoc _ _ _

def originalThickBaseMap (s : Finset Vertex) (a : Fin 4) (_ha : Admissible s a) : ThickBase →+* ThickCone s :=
  (algebraMap GradedDeformation (ThickCone s)).comp fromOriginal.toRingHom

def originalClosedBaseMap (s : Finset Vertex) (a : Fin 4) (_ha : Admissible s a) : ClosedBase →+* ClosedCone s :=
  (algebraMap (SurfaceRing 57 1) (ClosedCone s)).comp closedAlgEquiv.toRingHom

theorem fromOriginal_denominator (a : Fin 4) :
    fromOriginal (thickDenominator {a}) = cartierElement a := by
  change fromOriginal (originalPolynomial (polynomialProduct {a})) = _
  rw [fromOriginal_polynomial]
  simp only [polynomialProduct, Finset.prod_singleton]
  rfl

theorem closedAlgEquiv_denominator (a : Fin 4) :
    closedAlgEquiv (closedDenominator {a}) = coverElement 57 1 a := by
  exact (denominator_binding {a}).trans (by simp only [coverProduct, Finset.prod_singleton])

theorem originalThickBaseMap_denominator_unit (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    IsUnit (originalThickBaseMap s a ha (thickDenominator {a})) := by
  change IsUnit (algebraMap GradedDeformation (ThickCone s)
    (fromOriginal (thickDenominator {a})))
  rw [fromOriginal_denominator]
  exact IsLocalization.Away.isUnit_of_dvd (thickProduct s) (thickCartier_dvd ha)

theorem originalClosedBaseMap_denominator_unit (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    IsUnit (originalClosedBaseMap s a ha (closedDenominator {a})) := by
  change IsUnit (algebraMap (SurfaceRing 57 1) (ClosedCone s)
    (closedAlgEquiv (closedDenominator {a})))
  rw [closedAlgEquiv_denominator]
  exact IsLocalization.Away.isUnit_of_dvd (closedProduct s) (closedCartier_dvd ha)

def originalThickMap (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) : Thick {a} →+* ThickCone s :=
  IsLocalization.Away.lift (g := originalThickBaseMap s a ha) (thickDenominator {a})
    (originalThickBaseMap_denominator_unit s a ha)

def originalClosedMap (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) : CycleQ2LiteralCartierSplittings.ClosedRing {a} →+* ClosedCone s :=
  IsLocalization.Away.lift (g := originalClosedBaseMap s a ha) (closedDenominator {a})
    (originalClosedBaseMap_denominator_unit s a ha)

theorem originalThickMap_base (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (z : ThickBase) :
    originalThickMap s a ha (@Algebra.algebraMap ThickBase (Thick {a})
      (inferInstance : CommSemiring ThickBase) (inferInstance : Semiring (Thick {a})) inferInstance z) =
      originalThickBaseMap s a ha z :=
  IsLocalization.Away.lift_eq (thickDenominator {a}) (originalThickBaseMap_denominator_unit s a ha) z

theorem originalClosedMap_base (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (z : ClosedBase) :
    originalClosedMap s a ha (algebraMap ClosedBase (CycleQ2LiteralCartierSplittings.ClosedRing {a}) z) =
      originalClosedBaseMap s a ha z :=
  IsLocalization.Away.lift_eq (closedDenominator {a}) (originalClosedBaseMap_denominator_unit s a ha) z

theorem ordinaryReduction_base (s : Finset Vertex) (z : GradedDeformation) :
    ordinaryReduction s (algebraMap GradedDeformation (ThickCone s) z) =
      algebraMap (SurfaceRing 57 1) (ClosedCone s) (CycleQ2LiteralGradedReduction.reduction z) :=
  IsLocalization.map_eq _ z

theorem originalThickMap_reduction (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (z : Thick {a}) :
    ordinaryReduction s (originalThickMap s a ha z) = originalClosedMap s a ha (reductionMap {a} z) := by
  have he : (ordinaryReduction s).comp (originalThickMap s a ha) =
      (originalClosedMap s a ha).comp (reductionMap {a}).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (thickDenominator {a}))
    apply RingHom.ext
    intro x
    change ordinaryReduction s (originalThickMap s a ha _) = originalClosedMap s a ha (reductionMap {a} _)
    rw [originalThickMap_base, reductionMap_base, originalClosedMap_base]
    change ordinaryReduction s (algebraMap GradedDeformation (ThickCone s) (fromOriginal x)) =
      algebraMap (SurfaceRing 57 1) (ClosedCone s)
        (closedAlgEquiv (CycleQ2GeometricSurfaceFirstOrder.reduction equation perturbation x))
    rw [ordinaryReduction_base, reduction_eq_original, toOriginal_fromOriginal]
  exact RingHom.congr_fun he z

/-- The original singleton splitting, evaluated on original surface
functions and then extended into the coordinate-localized deformation. -/
def splittingBase (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) : SurfaceRing 57 1 →+* ThickCone s :=
  (originalThickMap s a ha).comp ((splitting {a} (by simp)).toRingHom.comp
    ((algebraMap ClosedBase (CycleQ2LiteralCartierSplittings.ClosedRing {a})).comp closedAlgEquiv.symm.toRingHom))

theorem splittingBase_reduction (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (x : SurfaceRing 57 1) :
    ordinaryReduction s (splittingBase s a ha x) =
      algebraMap (SurfaceRing 57 1) (ClosedCone s) x := by
  change ordinaryReduction s (originalThickMap s a ha
      (splitting {a} (by simp) (algebraMap ClosedBase (CycleQ2LiteralCartierSplittings.ClosedRing {a}) (closedAlgEquiv.symm x)))) = _
  rw [originalThickMap_reduction]
  change originalClosedMap s a ha (algebraMap (Thick {a}) (CycleQ2LiteralCartierSplittings.ClosedRing {a})
    (splitting {a} (by simp) _)) = _
  rw [splitting_reduction, originalClosedMap_base]
  change algebraMap (SurfaceRing 57 1) (ClosedCone s)
    (closedAlgEquiv (closedAlgEquiv.symm x)) = _
  rw [AlgEquiv.apply_symm_apply]

theorem ordinaryReduction_surjective (s : Finset Vertex) :
    Function.Surjective (ordinaryReduction s) := by
  intro x
  obtain ⟨n,p,rfl⟩ := CycleQ2GradedLocalizationProjection.exists_fraction (closedProduct s) x
  obtain ⟨q,hq⟩ := CycleQ2LiteralGradedReduction.reduction_surjective p
  exact ⟨CycleQ2GradedLocalizationProjection.fraction (thickProduct s) n q,
    (ordinaryReduction_fraction s n q).trans (congrArg
      (CycleQ2GradedLocalizationProjection.fraction (closedProduct s) n) hq)⟩

theorem isUnit_of_ordinaryReduction (s : Finset Vertex) (z : ThickCone s)
    (hz : IsUnit (ordinaryReduction s z)) : IsUnit z := by
  obtain ⟨u,hu⟩ := hz
  obtain ⟨b,hb⟩ := ordinaryReduction_surjective s (↑(u⁻¹) : ClosedCone s)
  have hk : ordinaryReduction s (z * b - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hb, ← hu, Units.mul_inv, sub_self]
  have hn : IsNilpotent (z * b - 1) :=
    ⟨2, by rw [pow_two]; exact ordinaryKernel_mul_zero s _ _ hk hk⟩
  have hp : IsUnit (z * b) := by
    have hi := hn.isUnit_add_one
    simpa only [sub_add_cancel] using hi
  exact isUnit_of_mul_isUnit_left hp

theorem splittingBase_denominator_unit (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    IsUnit (splittingBase s a ha (closedProduct s)) := by
  apply isUnit_of_ordinaryReduction s
  rw [splittingBase_reduction]
  exact IsLocalization.Away.algebraMap_isUnit (closedProduct s)

/-- The same chosen cone splitting extended along the actual new denominator. -/
def ordinarySplitting (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) : ClosedCone s →+* ThickCone s :=
  IsLocalization.Away.lift (g := splittingBase s a ha) (closedProduct s)
    (splittingBase_denominator_unit s a ha)

theorem ordinarySplitting_base (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (x : SurfaceRing 57 1) :
    ordinarySplitting s a ha (algebraMap (SurfaceRing 57 1) (ClosedCone s) x) = splittingBase s a ha x :=
  IsLocalization.Away.lift_eq _ (splittingBase_denominator_unit s a ha) x

theorem ordinarySplitting_reduction (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (x : ClosedCone s) :
    ordinaryReduction s (ordinarySplitting s a ha x) = x := by
  have he : (ordinaryReduction s).comp (ordinarySplitting s a ha) = RingHom.id (ClosedCone s) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (closedProduct s))
    apply RingHom.ext
    intro z
    change ordinaryReduction s (ordinarySplitting s a ha _) = _
    rw [ordinarySplitting_base, splittingBase_reduction]
    rfl
  exact RingHom.congr_fun he x

theorem projectedSplitting_reduction (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (x : CycleQ2LiteralProjectiveIntersections.ClosedRing s) :
    nativeReduction s (thickProjection s (ordinarySplitting s a ha x.val)) = x := by
  rw [projection_reduction, ordinarySplitting_reduction, closedProjection_val]

/-- An actual splitting on the genuine homogeneous-localization ring,
constructed from the already chosen original cone splitting. -/
def projectiveSplitting (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    CycleQ2LiteralProjectiveIntersections.ClosedRing s →+* ThickRing s where
  toFun x := thickProjection s (ordinarySplitting s a ha x.val)
  map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero, map_zero]
  map_one' := by
    rw [HomogeneousLocalization.val_one, map_one]
    simpa only [HomogeneousLocalization.val_one] using thickProjection_val s 1
  map_add' x y := by rw [HomogeneousLocalization.val_add, map_add, map_add]
  map_mul' x y := by
    rw [HomogeneousLocalization.val_mul, map_mul]
    apply thickProjection_mul s
    · rw [ordinarySplitting_reduction, projectedSplitting_reduction]
    · rw [ordinarySplitting_reduction, projectedSplitting_reduction]

theorem projectiveSplitting_reduction (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (x : CycleQ2LiteralProjectiveIntersections.ClosedRing s) :
    nativeReduction s (projectiveSplitting s a ha x) = x := projectedSplitting_reduction s a ha x

open CycleQ2LiteralProjectiveIntersectionRestrictions

/-- The same original singleton map survives every further actual
ordinary localization. The coordinate witness in Admissible is irrelevant. -/
theorem originalThickMap_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (a : Fin 4) (ha : Admissible s a) (z : Thick {a}) :
    thickConeRestriction hst (originalThickMap s a ha z) =
      originalThickMap t a (admissible_mono hst ha) z := by
  have he : (thickConeRestriction hst).toRingHom.comp (originalThickMap s a ha) =
      originalThickMap t a (admissible_mono hst ha) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (thickDenominator {a}))
    apply RingHom.ext
    intro x
    change thickConeRestriction hst (originalThickMap s a ha _) =
      originalThickMap t a (admissible_mono hst ha) _
    rw [originalThickMap_base, originalThickMap_base]
    exact thickConeRestriction_base hst (fromOriginal x)
  exact RingHom.congr_fun he z

theorem splittingBase_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (a : Fin 4) (ha : Admissible s a) (x : SurfaceRing 57 1) :
    thickConeRestriction hst (splittingBase s a ha x) =
      splittingBase t a (admissible_mono hst ha) x :=
  originalThickMap_restrict hst a ha _

/-- Uniqueness of localization extends the same singleton splitting,
including on intersections of different coordinate charts. -/
theorem ordinarySplitting_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (a : Fin 4) (ha : Admissible s a) (x : ClosedCone s) :
    thickConeRestriction hst (ordinarySplitting s a ha x) =
      ordinarySplitting t a (admissible_mono hst ha) (closedConeRestriction hst x) := by
  have he : (thickConeRestriction hst).toRingHom.comp (ordinarySplitting s a ha) =
      (ordinarySplitting t a (admissible_mono hst ha)).comp (closedConeRestriction hst).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (closedProduct s))
    apply RingHom.ext
    intro z
    change thickConeRestriction hst (ordinarySplitting s a ha _) =
      ordinarySplitting t a (admissible_mono hst ha) (closedConeRestriction hst _)
    rw [ordinarySplitting_base, closedConeRestriction_base, ordinarySplitting_base]
    exact splittingBase_restrict hst a ha z
  exact RingHom.congr_fun he x

/-- These are restrictions of one and the same original singleton
splitting, rather than independently chosen dehomogenized splittings. -/
theorem projectiveSplitting_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (a : Fin 4) (ha : Admissible s a) (x : CycleQ2LiteralProjectiveIntersections.ClosedRing s) :
    thickRestriction hst (projectiveSplitting s a ha x) =
      projectiveSplitting t a (admissible_mono hst ha) (closedRestriction hst x) := by
  change thickRestriction hst (thickProjection s (ordinarySplitting s a ha x.val)) =
    thickProjection t (ordinarySplitting t a (admissible_mono hst ha) (closedRestriction hst x).val)
  rw [← thickProjection_restrict, ordinarySplitting_restrict, ← closedRestriction_val]

end CycleQ2LiteralProjectiveIntersectionSplittings

end
