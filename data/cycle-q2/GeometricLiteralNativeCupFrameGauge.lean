import Proposal.GeometricLiteralNativeCartierTransitions

/-!
# The change of frame in the Chern and Kodaira–Spencer pairing

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Restriction of the original native Cartier transitions

The explicit normalized fractions, all six original forward lifts,
their oriented extensions, and the original Cartier generators commute
with the actual native structure-sheaf restrictions. Consequently the
closed transitions form the genuine compatible multiplicative cocycle
of the original inverse-ideal frames on the refined cover.
-/

noncomputable section

namespace CycleQ2LiteralNativeTransitionNaturality

open HomogeneousLocalization CycleQ2CartierSurfaceGrading
  CycleQ2LiteralGradedDeformation CycleQ2LiteralProjectiveDeformation
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionSplittings CycleQ2LiteralNativeHomogeneousFractions
  CycleQ2LiteralNativeTransitionUnits CycleQ2LiteralNativeCartierFrames
  CycleQ2LiteralNativeCartierTransitions

def restrictThickUnit {s t : Finset Vertex} (hst : s ⊆ t) : (ThickRing s)ˣ →* (ThickRing t)ˣ :=
  Units.map (thickRestriction hst).toMonoidHom

def restrictClosedUnit {s t : Finset Vertex} (hst : s ⊆ t) : (ClosedRing s)ˣ →* (ClosedRing t)ˣ :=
  Units.map (closedRestriction hst).toMonoidHom

theorem restrictThickUnit_neg {s t : Finset Vertex} (hst : s ⊆ t) (u : (ThickRing s)ˣ) :
    restrictThickUnit hst (-u) = -restrictThickUnit hst u := mapUnit_neg (thickRestriction hst) u

theorem normalizedConeUnit_restrict {s t : Finset Vertex} (hst : s ⊆ t) (v : Vertex) (hv : v ∈ s)
    {k : ℕ} (p : GradedDeformation) (hp : p ∈ deformationGrade k)
    (u : (ThickCone s)ˣ) (hu : (u : ThickCone s) = algebraMap GradedDeformation (ThickCone s) p)
    (u' : (ThickCone t)ˣ) (hu' : (u' : ThickCone t) = algebraMap GradedDeformation (ThickCone t) p) :
    restrictThickUnit hst (normalizedConeUnit s v hv p hp u hu) =
      normalizedConeUnit t v (hst hv) p hp u' hu' := by
  apply Units.ext
  change thickRestriction hst (normalizedConeUnit s v hv p hp u hu : ThickRing s) =
    (normalizedConeUnit t v (hst hv) p hp u' hu' : ThickRing t)
  rw [normalizedConeUnit_value, normalizedConeUnit_value, normalized_restrict]

theorem coordinateRatio_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    restrictThickUnit hst (coordinateRatio s v w hv hw) = coordinateRatio t v w (hst hv) (hst hw) :=
  normalizedConeUnit_restrict hst v hv (coordinateElement w.2) (coordinateElement_homogeneous w.2)
    (coordinateUnit s w hw) (coordinateUnit_value s w hw)
    (coordinateUnit t w (hst hw)) (coordinateUnit_value t w (hst hw))

theorem normalizedCartierUnit_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (v : Vertex) (hv : v ∈ s) (a : Fin 4) (ha : Admissible s a) :
    restrictThickUnit hst (normalizedCartierUnit s v hv a ha) =
      normalizedCartierUnit t v (hst hv) a (admissible_mono hst ha) :=
  normalizedConeUnit_restrict hst v hv (cartierElement a) (cartierElement_homogeneous a)
    (cartierUnit s a ha) (cartierUnit_value s a ha)
    (cartierUnit t a (admissible_mono hst ha)) (cartierUnit_value t a (admissible_mono hst ha))

theorem native01_restrict {s t : Finset Vertex} (hst : s ⊆ t) (l m : Fin 3)
    (hv : (0,l) ∈ s) (hw : (1,m) ∈ s) :
    restrictThickUnit hst (native01 s l m hv hw) = native01 t l m (hst hv) (hst hw) := by
  change restrictThickUnit hst (-(normalizedCartierUnit s (0,l) hv 0 ⟨l,hv⟩) *
    (normalizedCartierUnit s (0,l) hv 1 ⟨m,hw⟩)⁻¹ * coordinateRatio s (0,l) (1,m) hv hw ^ 2) =
    -(normalizedCartierUnit t (0,l) (hst hv) 0 ⟨l,hst hv⟩) *
    (normalizedCartierUnit t (0,l) (hst hv) 1 ⟨m,hst hw⟩)⁻¹ *
      coordinateRatio t (0,l) (1,m) (hst hv) (hst hw) ^ 2
  rw [map_mul, map_mul, map_inv, map_pow, restrictThickUnit_neg,
    normalizedCartierUnit_restrict, normalizedCartierUnit_restrict, coordinateRatio_restrict]

theorem native02_restrict {s t : Finset Vertex} (hst : s ⊆ t) (l m : Fin 3)
    (hv : (0,l) ∈ s) (hw : (2,m) ∈ s) :
    restrictThickUnit hst (native02 s l m hv hw) = native02 t l m (hst hv) (hst hw) :=
  normalizedConeUnit_restrict hst (0,l) hv (cartierElement 3) (cartierElement_homogeneous 3)
    _ _ _ _

theorem native03_restrict {s t : Finset Vertex} (hst : s ⊆ t) (l m : Fin 3)
    (hv : (0,l) ∈ s) (hw : (3,m) ∈ s) :
    restrictThickUnit hst (native03 s l m hv hw) = native03 t l m (hst hv) (hst hw) :=
  normalizedCartierUnit_restrict hst (0,l) hv 3 ⟨m,hw⟩

theorem native12_restrict {s t : Finset Vertex} (hst : s ⊆ t) (l m : Fin 3)
    (hv : (1,l) ∈ s) (hw : (2,m) ∈ s) :
    restrictThickUnit hst (native12 s l m hv hw) = native12 t l m (hst hv) (hst hw) :=
  normalizedCartierUnit_restrict hst (1,l) hv 2 ⟨m,hw⟩

theorem native13_restrict {s t : Finset Vertex} (hst : s ⊆ t) (l m : Fin 3)
    (hv : (1,l) ∈ s) (hw : (3,m) ∈ s) :
    restrictThickUnit hst (native13 s l m hv hw) = native13 t l m (hst hv) (hst hw) :=
  normalizedConeUnit_restrict hst (1,l) hv (cartierElement 2) (cartierElement_homogeneous 2)
    _ _ _ _

theorem nativeTransition_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    restrictThickUnit hst (nativeTransition s v w hv hw) =
      nativeTransition t v w (hst hv) (hst hw) := by
  rcases v with ⟨a,l⟩
  rcases w with ⟨b,m⟩
  fin_cases a <;> fin_cases b
  · change restrictThickUnit hst (coordinateRatio s (0,l) (0,m) hv hw ^ 2) = coordinateRatio t (0,l) (0,m) (hst hv) (hst hw) ^ 2
    rw [map_pow, coordinateRatio_restrict]
  · change restrictThickUnit hst (native01 s l m hv hw) = native01 t l m (hst hv) (hst hw)
    rw [native01_restrict]
  · change restrictThickUnit hst (native02 s l m hv hw) = native02 t l m (hst hv) (hst hw)
    rw [native02_restrict]
  · change restrictThickUnit hst (native03 s l m hv hw) = native03 t l m (hst hv) (hst hw)
    rw [native03_restrict]
  · change restrictThickUnit hst ((native01 s m l hw hv)⁻¹) = (native01 t m l (hst hw) (hst hv))⁻¹
    rw [map_inv, native01_restrict]
  · change restrictThickUnit hst (coordinateRatio s (1,l) (1,m) hv hw ^ 2) = coordinateRatio t (1,l) (1,m) (hst hv) (hst hw) ^ 2
    rw [map_pow, coordinateRatio_restrict]
  · change restrictThickUnit hst (native12 s l m hv hw) = native12 t l m (hst hv) (hst hw)
    rw [native12_restrict]
  · change restrictThickUnit hst (native13 s l m hv hw) = native13 t l m (hst hv) (hst hw)
    rw [native13_restrict]
  · change restrictThickUnit hst ((native02 s m l hw hv)⁻¹) = (native02 t m l (hst hw) (hst hv))⁻¹
    rw [map_inv, native02_restrict]
  · change restrictThickUnit hst ((native12 s m l hw hv)⁻¹) = (native12 t m l (hst hw) (hst hv))⁻¹
    rw [map_inv, native12_restrict]
  · change restrictThickUnit hst (1) = 1
    rw [map_one]
  · change restrictThickUnit hst (1) = 1
    rw [map_one]
  · change restrictThickUnit hst ((native03 s m l hw hv)⁻¹) = (native03 t m l (hst hw) (hst hv))⁻¹
    rw [map_inv, native03_restrict]
  · change restrictThickUnit hst ((native13 s m l hw hv)⁻¹) = (native13 t m l (hst hw) (hst hv))⁻¹
    rw [map_inv, native13_restrict]
  · change restrictThickUnit hst (1) = 1
    rw [map_one]
  · change restrictThickUnit hst (1) = 1
    rw [map_one]

theorem generator_restrict {s t : Finset Vertex} (hst : s ⊆ t) (v : Vertex) (hv : v ∈ s) :
    closedRestriction hst (generator s v hv) = generator t v (hst hv) := by
  rcases v with ⟨a,l⟩
  fin_cases a
  · change closedRestriction hst (generator s (0,l) hv) = generator t (0,l) (hst hv)
    rw [← reduced_normalized_first_generator s l hv, ← nativeReduction_restrict,
      normalized_restrict, reduced_normalized_first_generator]
  · change closedRestriction hst (generator s (1,l) hv) = generator t (1,l) (hst hv)
    rw [← reduced_normalized_second_generator s l hv, ← nativeReduction_restrict,
      normalized_restrict, reduced_normalized_second_generator]
  · change closedRestriction hst (generator s (2,l) hv) = generator t (2,l) (hst hv)
    rw [generator_third s l hv, generator_third t l (hst hv), map_one]
  · change closedRestriction hst (generator s (3,l) hv) = generator t (3,l) (hst hv)
    rw [generator_fourth s l hv, generator_fourth t l (hst hv), map_one]

theorem transition_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    restrictClosedUnit hst (transition s v w hv hw) = transition t v w (hst hv) (hst hw) := by
  apply Units.ext
  change closedRestriction hst (nativeReduction s (nativeTransition s v w hv hw : ThickRing s)) =
    nativeReduction t (nativeTransition t v w (hst hv) (hst hw) : ThickRing t)
  rw [← nativeReduction_restrict]
  exact congrArg (fun u : (ThickRing t)ˣ => nativeReduction t (u : ThickRing t))
    (nativeTransition_restrict hst v w hv hw)

theorem transition_self (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) : transition s v v hv hv = 1 := by
  apply Units.ext
  apply generator_regular s v hv
  change generator s v hv * (transition s v v hv hv : ClosedRing s) = generator s v hv * 1
  rw [mul_comm, transition_generator, mul_one]

theorem transition_reverse (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    transition s w v hw hv = (transition s v w hv hw)⁻¹ := by
  have h := transition_cocycle s v w v hv hw hv
  rw [transition_self] at h
  exact eq_inv_of_mul_eq_one_left
    ((mul_comm (transition s w v hw hv) (transition s v w hv hw)).trans h)

end CycleQ2LiteralNativeTransitionNaturality

end

/-!
## The original epsilon normalization on the actual product localizations

The ordinary intersection reduction has exactly the original epsilon
annihilator. Its faithful coefficient equivalence is constructed with
the actual reduced module action. The genuine degree-zero projection
preserves it. Transport of the original cone coefficient map has the
same normalization, including all possible localization torsion.
-/

noncomputable section

namespace CycleQ2LiteralIntersectionEpsilonTransport

open HomogeneousLocalization CycleQ2GeometricSeedNormalIdeals
  CycleQ2LiteralGradedDeformation CycleQ2LiteralGradedDeformationEquiv
  CycleQ2LiteralGradedReduction CycleQ2LiteralProjectiveDeformation
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionKernel
  CycleQ2LiteralProjectiveIntersectionProjection CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionSplittings CycleQ2LiteralConeIntersectionTransport
  CycleQ2GradedLocalizationProjection CycleQ2LiteralCartierTransitionBinding
  CycleQ2LiteralCartierOverlapSplittings

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra

def ordinaryEpsilon (s : Finset Vertex) : ThickCone s :=
  algebraMap GradedDeformation (ThickCone s) epsilonElement

theorem ordinaryEpsilon_native (s : Finset Vertex) :
    ordinaryEpsilon s = (nativeEpsilon s).val := (nativeEpsilon_val s).symm

theorem ordinaryEpsilon_mul_eq_zero_iff (s : Finset Vertex) (x : ThickCone s) :
    ordinaryEpsilon s * x = 0 ↔ ordinaryReduction s x = 0 := by
  obtain ⟨n,p,rfl⟩ := exists_fraction (thickProduct s) x
  change algebraMap GradedDeformation (ThickCone s) epsilonElement *
    IsLocalization.mk' (ThickCone s) p (powerDenominator (thickProduct s) n) = 0 ↔ _
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff,
    ordinaryReduction_fraction_eq_zero_iff]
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

theorem ordinaryReduction_epsilon (s : Finset Vertex) :
    ordinaryReduction s (ordinaryEpsilon s) = 0 := by
  rw [ordinaryEpsilon_native, ordinaryReduction_val, nativeReduction_epsilon, val_zero]

def ordinaryLift (s : Finset Vertex) (x : ClosedCone s) : ThickCone s :=
  (ordinaryReduction_surjective s x).choose

theorem ordinaryLift_reduction (s : Finset Vertex) (x : ClosedCone s) :
    ordinaryReduction s (ordinaryLift s x) = x := (ordinaryReduction_surjective s x).choose_spec

def ordinaryCoefficient (s : Finset Vertex) (x : ClosedCone s) : ThickCone s :=
  ordinaryEpsilon s * ordinaryLift s x

theorem ordinaryCoefficient_of_reduction (s : Finset Vertex) (z : ThickCone s) :
    ordinaryCoefficient s (ordinaryReduction s z) = ordinaryEpsilon s * z := by
  apply sub_eq_zero.mp
  rw [ordinaryCoefficient, ← mul_sub, ordinaryEpsilon_mul_eq_zero_iff,
    map_sub, ordinaryLift_reduction, sub_self]

theorem ordinaryCoefficient_reduction (s : Finset Vertex) (x : ClosedCone s) :
    ordinaryReduction s (ordinaryCoefficient s x) = 0 := by
  rw [ordinaryCoefficient, map_mul, ordinaryReduction_epsilon, zero_mul]

local instance ordinaryReductionAlgebra (s : Finset Vertex) : Algebra (ThickCone s) (ClosedCone s) :=
  (ordinaryReduction s).toAlgebra

def ordinaryCoefficientLinear (s : Finset Vertex) : ClosedCone s →ₗ[ThickCone s] ThickCone s where
  toFun := ordinaryCoefficient s
  map_add' x y := by
    obtain ⟨u,rfl⟩ := ordinaryReduction_surjective s x
    obtain ⟨v,rfl⟩ := ordinaryReduction_surjective s y
    rw [← map_add, ordinaryCoefficient_of_reduction, ordinaryCoefficient_of_reduction,
      ordinaryCoefficient_of_reduction, mul_add]
  map_smul' z x := by
    obtain ⟨u,rfl⟩ := ordinaryReduction_surjective s x
    change ordinaryCoefficient s (ordinaryReduction s z * ordinaryReduction s u) =
      z * ordinaryCoefficient s (ordinaryReduction s u)
    rw [← map_mul, ordinaryCoefficient_of_reduction, ordinaryCoefficient_of_reduction]
    ring

theorem ordinaryCoefficient_injective (s : Finset Vertex) : Function.Injective (ordinaryCoefficient s) := by
  intro x y hxy
  apply sub_eq_zero.mp
  obtain ⟨u,hu⟩ := ordinaryReduction_surjective s (x - y)
  rw [← hu]
  apply (ordinaryEpsilon_mul_eq_zero_iff s u).mp
  rw [← ordinaryCoefficient_of_reduction, hu]
  change ordinaryCoefficientLinear s (x - y) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hxy

def ordinaryKernelEquiv (s : Finset Vertex) :
    ClosedCone s ≃ₗ[ThickCone s] RingHom.ker (ordinaryReduction s) :=
  LinearEquiv.ofBijective
    ((ordinaryCoefficientLinear s).codRestrict _ (ordinaryCoefficient_reduction s)) (by
      constructor
      · intro x y hxy
        exact ordinaryCoefficient_injective s (congrArg Subtype.val hxy)
      · rintro ⟨z,hz⟩
        have hm : z ∈ Ideal.span ({ordinaryEpsilon s} : Set (ThickCone s)) := by
          change z ∈ Ideal.span ({algebraMap GradedDeformation (ThickCone s) epsilonElement} : Set (ThickCone s))
          rw [← ordinaryKernel_principal]
          exact hz
        obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.mp hm
        refine ⟨ordinaryReduction s u, Subtype.ext ?_⟩
        change ordinaryCoefficient s (ordinaryReduction s u) = z
        rw [ordinaryCoefficient_of_reduction, mul_comm, hu])

theorem projection_ordinaryCoefficient (s : Finset Vertex) (x : ClosedCone s) :
    thickProjection s (ordinaryCoefficient s x) =
      CycleQ2LiteralProjectiveIntersectionKernel.epsilonCoefficient s (closedProjection s x) := by
  obtain ⟨z,rfl⟩ := ordinaryReduction_surjective s x
  rw [ordinaryCoefficient_of_reduction, ordinaryEpsilon_native, ← projection_reduction,
    CycleQ2LiteralProjectiveIntersectionKernel.epsilonCoefficient_of_reduction]
  exact degreeZero_mul_homogeneous deformationGrade (thickProduct_homogeneous s) (nativeEpsilon s) z

theorem ordinaryEpsilon_restrict {s t : Finset Vertex} (hst : s ⊆ t) :
    thickConeRestriction hst (ordinaryEpsilon s) = ordinaryEpsilon t := thickConeRestriction_base hst epsilonElement

theorem ordinaryCoefficient_restrict {s t : Finset Vertex} (hst : s ⊆ t) (x : ClosedCone s) :
    thickConeRestriction hst (ordinaryCoefficient s x) =
      ordinaryCoefficient t (closedConeRestriction hst x) := by
  obtain ⟨z,rfl⟩ := ordinaryReduction_surjective s x
  rw [ordinaryCoefficient_of_reduction, map_mul, ordinaryEpsilon_restrict,
    ← ordinaryReduction_restrict, ordinaryCoefficient_of_reduction]

theorem transported_epsilon_one (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) :
    thickMap s t ht (CycleQ2GeometricSquareZeroSplittings.epsilon
      (CycleQ2LiteralCartierSplittings.kernelEquiv t) 1) = ordinaryEpsilon s := by
  have hb := CycleQ2GeometricSurfaceFirstOrder.localKernelEquiv_base
    equation perturbation (CycleQ2LiteralCartierSplittings.denominator t) equation_regular (1 : ClosedBase)
  rw [map_one] at hb
  change thickMap s t ht ((CycleQ2GeometricSurfaceFirstOrder.localKernelEquiv
    equation perturbation (CycleQ2LiteralCartierSplittings.denominator t) equation_regular) 1).val = _
  rw [hb]
  change thickMap s t ht (@Algebra.algebraMap ThickBase (OldThick t)
    (inferInstance : CommSemiring ThickBase) (inferInstance : Semiring (OldThick t)) inferInstance
      (CycleQ2GeometricSurfaceFirstOrder.epsilon equation perturbation 1)) = _
  rw [thickMap_base]
  change algebraMap GradedDeformation (ThickCone s)
    (fromOriginal (CycleQ2GeometricSurfaceFirstOrder.epsilon equation perturbation 1)) = _
  have he := CycleQ2LiteralGradedReduction.epsilonCoefficient_one
  change fromOriginal (CycleQ2GeometricSurfaceFirstOrder.epsilon equation perturbation
    (closedAlgEquiv.symm 1)) = epsilonElement at he
  rw [map_one] at he
  rw [he]
  rfl

theorem transported_epsilon (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (x : OldClosed t) :
    thickMap s t ht (CycleQ2GeometricSquareZeroSplittings.epsilon
      (CycleQ2LiteralCartierSplittings.kernelEquiv t) x) = ordinaryCoefficient s (closedMap s t ht x) := by
  obtain ⟨z,rfl⟩ := CycleQ2LiteralCartierSplittings.reduction_surjective t x
  have he := (CycleQ2GeometricSquareZeroSplittings.mul_epsilon
    (CycleQ2LiteralCartierSplittings.kernelEquiv t) z 1).symm
  rw [mul_one] at he
  rw [he, map_mul, transported_epsilon_one]
  change thickMap s t ht z * ordinaryEpsilon s =
    ordinaryCoefficient s (closedMap s t ht (reductionMap t z))
  rw [← reduction_thickMap, ordinaryCoefficient_of_reduction]
  exact mul_comm _ _

theorem projected_transported_epsilon (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (x : OldClosed t) :
    thickProjection s (thickMap s t ht (CycleQ2GeometricSquareZeroSplittings.epsilon
      (CycleQ2LiteralCartierSplittings.kernelEquiv t) x)) =
      CycleQ2LiteralProjectiveIntersectionKernel.epsilonCoefficient s (closedProjection s (closedMap s t ht x)) := by
  rw [transported_epsilon, projection_ordinaryCoefficient]

end CycleQ2LiteralIntersectionEpsilonTransport

end

/-!
## The same original splittings and derivations after transport

The original cone overlap splitting transports to the ordinary splitting
of the actual product localization. Both are extensions of the same
original singleton choice, as proved on original numerators and then by
localization uniqueness. The actual epsilon normalization identifies the
transported splitting difference, and its degree-zero projection is the
already constructed native complex derivation.
-/

noncomputable section

namespace CycleQ2LiteralIntersectionSplittingTransport

open CycleQ2GeometricSeedNormalIdeals CycleQ2LiteralGradedDeformation
  CycleQ2LiteralGradedReduction CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionProjection CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionSplittings CycleQ2LiteralProjectiveIntersectionComplex
  CycleQ2LiteralConeIntersectionTransport CycleQ2LiteralIntersectionEpsilonTransport
  CycleQ2LiteralCartierTransitionBinding CycleQ2LiteralCartierOverlapSplittings
  CycleQ2GeometricSquareZeroSplittings

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra
  CycleQ2LiteralIntersectionEpsilonTransport.ordinaryReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

theorem admits_singleton (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) : Admits s {a} := by
  intro b hb
  have h : b = a := Finset.mem_singleton.mp hb
  exact h ▸ ha

theorem thickMap_singleton (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a)
    (x : OldThick {a}) :
    thickMap s {a} (admits_singleton s a ha) x = originalThickMap s a ha x := by
  have he : (thickMap s {a} (admits_singleton s a ha)).toRingHom = originalThickMap s a ha := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (thickDenominator {a}))
    apply RingHom.ext
    intro z
    change thickMap s {a} (admits_singleton s a ha) _ = originalThickMap s a ha _
    rw [thickMap_base, originalThickMap_base]
    rfl
  exact RingHom.congr_fun he x

theorem closedMap_singleton (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a)
    (x : OldClosed {a}) :
    closedMap s {a} (admits_singleton s a ha) x = originalClosedMap s a ha x := by
  have he : (closedMap s {a} (admits_singleton s a ha)).toRingHom = originalClosedMap s a ha := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (closedDenominator {a}))
    apply RingHom.ext
    intro z
    change closedMap s {a} (admits_singleton s a ha) _ = originalClosedMap s a ha _
    rw [closedMap_base, originalClosedMap_base]
    rfl
  exact RingHom.congr_fun he x

theorem transported_splitting (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (a : Fin 4) (ha : a ∈ t) (x : OldClosed t) :
    thickMap s t ht (CycleQ2LiteralCartierKodairaSpencer.splittingOn a t ha x) =
      ordinarySplitting s a (ht a ha) (closedMap s t ht x) := by
  have he : (thickMap s t ht).toRingHom.comp
      (CycleQ2LiteralCartierKodairaSpencer.splittingOn a t ha).toRingHom =
      (ordinarySplitting s a (ht a ha)).comp (closedMap s t ht).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (closedDenominator t))
    apply RingHom.ext
    intro z
    change thickMap s t ht (CycleQ2LiteralCartierKodairaSpencer.splittingOn a t ha _) =
      ordinarySplitting s a (ht a ha) (closedMap s t ht _)
    have hb := overlapSplitting_base (s := {a}) (t := t) (by simp)
      (by simpa only [Finset.singleton_subset_iff] using ha) z
    change CycleQ2LiteralCartierKodairaSpencer.splittingOn a t ha
      (algebraMap ClosedBase (OldClosed t) z) =
      CycleQ2LiteralCartierOverlapSplittings.thickRestriction
        (s := {a}) (t := t) (by simpa only [Finset.singleton_subset_iff] using ha)
        (CycleQ2LiteralCartierSplittings.splitting {a} (by simp)
          (algebraMap ClosedBase (OldClosed {a}) z)) at hb
    rw [hb, thickMap_restrict_source]
    change thickMap s {a} (admits_singleton s a (ht a ha)) _ = _
    rw [thickMap_singleton, closedMap_base]
    change originalThickMap s a (ht a ha)
      (CycleQ2LiteralCartierSplittings.splitting {a} (by simp) (algebraMap ClosedBase (OldClosed {a}) z)) =
      ordinarySplitting s a (ht a ha) (algebraMap (SurfaceRing 57 1) (ClosedCone s) (closedAlgEquiv z))
    rw [ordinarySplitting_base]
    change _ = originalThickMap s a (ht a ha)
      (CycleQ2LiteralCartierSplittings.splitting {a} (by simp)
        (algebraMap ClosedBase (OldClosed {a}) (closedAlgEquiv.symm (closedAlgEquiv z))))
    rw [AlgEquiv.symm_apply_apply]
  exact RingHom.congr_fun he x

theorem ordinaryReduction_complex (s : Finset Vertex) (c : ℂ) :
    ordinaryReduction s (algebraMap ℂ (ThickCone s) c) = algebraMap ℂ (ClosedCone s) c := by
  rw [IsScalarTower.algebraMap_apply ℂ GradedDeformation (ThickCone s),
    CycleQ2LiteralProjectiveIntersectionRestrictions.ordinaryReduction_base, reduction.commutes]
  exact (IsScalarTower.algebraMap_apply ℂ (SurfaceRing 57 1) (ClosedCone s) c).symm

local instance ordinaryComplexReductionTower (s : Finset Vertex) : IsScalarTower ℂ (ThickCone s) (ClosedCone s) :=
  IsScalarTower.of_algebraMap_eq (fun c => (ordinaryReduction_complex s c).symm)

def ordinarySplittingAlgHom (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    ClosedCone s →ₐ[ℂ] ThickCone s where
  __ := ordinarySplitting s a ha
  commutes' := ordinarySplitting_complex s a ha

theorem ordinarySplittingAlgHom_reduction (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a)
    (x : ClosedCone s) : ordinaryReduction s (ordinarySplittingAlgHom s a ha x) = x :=
  ordinarySplitting_reduction s a ha x

def ordinaryKodairaSpencer (s : Finset Vertex) (a b : Fin 4) (ha : Admissible s a) (hb : Admissible s b) :
    Derivation ℂ (ClosedCone s) (ClosedCone s) :=
  difference (ordinaryKernelEquiv s) (ordinarySplittingAlgHom s a ha) (ordinarySplittingAlgHom s b hb)
    (ordinarySplittingAlgHom_reduction s a ha) (ordinarySplittingAlgHom_reduction s b hb)

theorem ordinary_epsilon_kodairaSpencer (s : Finset Vertex) (a b : Fin 4)
    (ha : Admissible s a) (hb : Admissible s b) (x : ClosedCone s) :
    ordinaryCoefficient s (ordinaryKodairaSpencer s a b ha hb x) =
      ordinarySplittingAlgHom s b hb x - ordinarySplittingAlgHom s a ha x :=
  epsilon_difference (ordinaryKernelEquiv s) (ordinarySplittingAlgHom s a ha) (ordinarySplittingAlgHom s b hb)
    (ordinarySplittingAlgHom_reduction s a ha) (ordinarySplittingAlgHom_reduction s b hb) x

theorem transported_kodairaSpencer (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (a b : Fin 4) (ha : a ∈ t) (hb : b ∈ t) (x : OldClosed t) :
    closedMap s t ht (CycleQ2LiteralCartierKodairaSpencer.kodairaSpencer t a b ha hb x) =
      ordinaryKodairaSpencer s a b (ht a ha) (ht b hb) (closedMap s t ht x) := by
  apply ordinaryCoefficient_injective s
  rw [← transported_epsilon, CycleQ2LiteralCartierKodairaSpencer.epsilon_kodairaSpencer,
    map_sub, transported_splitting, transported_splitting, ordinary_epsilon_kodairaSpencer]
  rfl

theorem projected_ordinaryKodairaSpencer (s : Finset Vertex) (a b : Fin 4)
    (ha : Admissible s a) (hb : Admissible s b) (x : ClosedRing s) :
    CycleQ2LiteralNativeKodairaSpencer.kodairaSpencer s a b ha hb x =
      closedProjection s (ordinaryKodairaSpencer s a b ha hb x.val) := by
  apply CycleQ2LiteralProjectiveIntersectionKernel.epsilonCoefficient_injective s
  rw [CycleQ2LiteralNativeKodairaSpencer.epsilon_kodairaSpencer,
    ← projection_ordinaryCoefficient, ordinary_epsilon_kodairaSpencer, map_sub]
  rfl

end CycleQ2LiteralIntersectionSplittingTransport

end

/-!
## Transport and projection of the original transition corrections

The actual unit-correction coefficients use the actual epsilon kernels
and the same original chosen splittings. Transport of an original cone
correction is the ordinary intersection correction of its transported
unit. For a native unit, projection of that ordinary correction is the
native correction. No homogeneous property is assumed for the chosen
ordinary splitting.
-/

noncomputable section

namespace CycleQ2LiteralIntersectionCorrectionTransport

open HomogeneousLocalization CycleQ2LiteralGradedDeformation CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionKernel CycleQ2LiteralProjectiveIntersectionProjection
  CycleQ2LiteralProjectiveIntersectionRestrictions CycleQ2LiteralProjectiveIntersectionSplittings
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2LiteralConeIntersectionTransport
  CycleQ2LiteralIntersectionEpsilonTransport CycleQ2LiteralIntersectionSplittingTransport
  CycleQ2LiteralNativeTransitionUnits CycleQ2GeometricSquareZeroSplittings

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra
  CycleQ2LiteralIntersectionEpsilonTransport.ordinaryReductionAlgebra
  CycleQ2LiteralIntersectionSplittingTransport.ordinaryComplexReductionTower
  CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

def ordinaryCorrection (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (u : (ThickCone s)ˣ) : ClosedCone s :=
  unitCorrection (ordinaryKernelEquiv s) (ordinarySplittingAlgHom s a ha)
    (ordinarySplittingAlgHom_reduction s a ha) u

def nativeCorrection (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (u : (ThickRing s)ˣ) : ClosedRing s :=
  unitCorrection (epsilonKernelEquiv s) (projectiveSplittingAlgHom s a ha)
    (projectiveSplittingAlgHom_reduction s a ha) u

theorem ordinaryCorrection_epsilon (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (u : (ThickCone s)ˣ) :
    ordinaryCoefficient s (ordinaryCorrection s a ha u) = normalizedUnitValue (ordinarySplittingAlgHom s a ha) u - 1 :=
  epsilon_unitCorrection (ordinaryKernelEquiv s) (ordinarySplittingAlgHom s a ha)
    (ordinarySplittingAlgHom_reduction s a ha) u

theorem nativeCorrection_epsilon (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (u : (ThickRing s)ˣ) :
    epsilonCoefficient s (nativeCorrection s a ha u) = normalizedUnitValue (projectiveSplittingAlgHom s a ha) u - 1 :=
  epsilon_unitCorrection (epsilonKernelEquiv s) (projectiveSplittingAlgHom s a ha)
    (projectiveSplittingAlgHom_reduction s a ha) u

theorem ordinaryCorrection_mul (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (u v : (ThickCone s)ˣ) :
    ordinaryCorrection s a ha (u * v) = ordinaryCorrection s a ha u + ordinaryCorrection s a ha v :=
  unitCorrection_mul (ordinaryKernelEquiv s) (ordinarySplittingAlgHom s a ha)
    (ordinarySplittingAlgHom_reduction s a ha) u v

theorem ordinaryCorrection_pow (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (u : (ThickCone s)ˣ) (n : ℕ) :
    ordinaryCorrection s a ha (u ^ n) = n • ordinaryCorrection s a ha u := by
  induction n with
  | zero =>
    rw [pow_zero, zero_nsmul]
    exact unitCorrection_one (ordinaryKernelEquiv s) (ordinarySplittingAlgHom s a ha)
      (ordinarySplittingAlgHom_reduction s a ha)
  | succ n ih =>
    rw [pow_succ, ordinaryCorrection_mul, ih, add_nsmul, one_nsmul]

theorem transported_reducedUnit (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) (u : (OldThick t)ˣ) :
    Units.map (closedMap s t ht).toMonoidHom (reducedUnit (C := OldClosed t) u) =
      reducedUnit (C := ClosedCone s) (transportedUnit s t ht u) := by
  apply Units.ext
  exact (reduction_thickMap s t ht (u : OldThick t)).symm

theorem transported_reducedUnit_inverse (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) (u : (OldThick t)ˣ) :
    closedMap s t ht (↑((reducedUnit (C := OldClosed t) u)⁻¹) : OldClosed t) =
      (↑((reducedUnit (C := ClosedCone s) (transportedUnit s t ht u))⁻¹) : ClosedCone s) :=
  congrArg (fun v : (ClosedCone s)ˣ => (↑(v⁻¹) : ClosedCone s)) (transported_reducedUnit s t ht u)

theorem normalizedUnitValue_transport (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (a : Fin 4) (ha : a ∈ t) (u : (OldThick t)ˣ) :
    thickMap s t ht (normalizedUnitValue (CycleQ2LiteralCartierKodairaSpencer.splittingOn a t ha) u) =
      normalizedUnitValue (ordinarySplittingAlgHom s a (ht a ha)) (transportedUnit s t ht u) := by
  unfold normalizedUnitValue
  rw [map_mul, transported_splitting, transported_reducedUnit_inverse]
  rfl

theorem ordinaryCorrection_transport (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (a : Fin 4) (ha : a ∈ t) (u : (OldThick t)ˣ) :
    closedMap s t ht (unitCorrection (CycleQ2LiteralCartierSplittings.kernelEquiv t)
      (CycleQ2LiteralCartierKodairaSpencer.splittingOn a t ha)
      (CycleQ2LiteralCartierKodairaSpencer.splittingOn_reduction a t ha) u) =
      ordinaryCorrection s a (ht a ha) (transportedUnit s t ht u) := by
  apply ordinaryCoefficient_injective s
  rw [← transported_epsilon, epsilon_unitCorrection, ordinaryCorrection_epsilon,
    map_sub, map_one, normalizedUnitValue_transport]

def closedValueUnit (s : Finset Vertex) : (ClosedRing s)ˣ →* (ClosedCone s)ˣ :=
  Units.map (algebraMap (ClosedRing s) (ClosedCone s)).toMonoidHom

theorem ordinary_reducedUnit_valueUnit (s : Finset Vertex) (u : (ThickRing s)ˣ) :
    reducedUnit (C := ClosedCone s) (valueUnit s u) =
      closedValueUnit s (reducedUnit (C := ClosedRing s) u) := by
  apply Units.ext
  exact ordinaryReduction_val s (u : ThickRing s)

theorem ordinary_reducedUnit_valueUnit_inverse (s : Finset Vertex) (u : (ThickRing s)ˣ) :
    (↑((reducedUnit (C := ClosedCone s) (valueUnit s u))⁻¹) : ClosedCone s) =
      ((↑((reducedUnit (C := ClosedRing s) u)⁻¹) : ClosedRing s)).val := by
  rw [ordinary_reducedUnit_valueUnit]
  rfl

theorem projection_normalizedUnitValue (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (u : (ThickRing s)ˣ) :
    thickProjection s (normalizedUnitValue (ordinarySplittingAlgHom s a ha) (valueUnit s u)) =
      normalizedUnitValue (projectiveSplittingAlgHom s a ha) u := by
  unfold normalizedUnitValue
  rw [valueUnit_value, ordinary_reducedUnit_valueUnit_inverse]
  exact CycleQ2GradedLocalizationProjection.degreeZero_mul_homogeneous deformationGrade
    (thickProduct_homogeneous s) (u : ThickRing s) _

theorem nativeCorrection_projected (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) (u : (ThickRing s)ˣ) :
    nativeCorrection s a ha u = closedProjection s (ordinaryCorrection s a ha (valueUnit s u)) := by
  apply epsilonCoefficient_injective s
  rw [nativeCorrection_epsilon, ← projection_ordinaryCoefficient, ordinaryCorrection_epsilon,
    map_sub, projection_normalizedUnitValue]
  have h : thickProjection s (1 : ThickCone s) = 1 := by
    simpa only [val_one] using thickProjection_val s 1
  rw [h]

end CycleQ2LiteralIntersectionCorrectionTransport

end

/-!
## The original coordinate frame-gauge correction

The actual native transition lift and the transported original cone unit
satisfy the original coordinate-power identity on every oriented pair.
The genuine unit-correction maps therefore give the precise native
correction = projected cone correction + coordinate frame gauge identity.
Coordinate errors retain the actual ordinary splitting and epsilon kernel.
-/

noncomputable section

namespace CycleQ2LiteralNativeFrameGauge

open HomogeneousLocalization CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionProjection CycleQ2LiteralProjectiveIntersectionSplittings
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2LiteralConeIntersectionTransport
  CycleQ2LiteralIntersectionEpsilonTransport CycleQ2LiteralIntersectionSplittingTransport
  CycleQ2LiteralIntersectionCorrectionTransport CycleQ2LiteralNativeHomogeneousFractions
  CycleQ2LiteralNativeTransitionUnits CycleQ2LiteralNativeCartierTransitions
  CycleQ2LiteralCartierLiftedTransitions CycleQ2GeometricSquareZeroSplittings

attribute [local instance] CycleQ2LiteralIntersectionEpsilonTransport.ordinaryReductionAlgebra
  CycleQ2LiteralIntersectionSplittingTransport.ordinaryComplexReductionTower
  CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

def frameDegree : Fin 4 → ℕ := ![2,2,0,0]

def coneTransition (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) : (ThickCone s)ˣ := by
  rcases v with ⟨a,l⟩
  rcases w with ⟨b,m⟩
  refine CycleQ2FourToFiniteCech.fourCases
    (P := fun a => ∀ b : Fin 4, (a,l) ∈ s → (b,m) ∈ s → (ThickCone s)ˣ)
    ?_ ?_ ?_ ?_ a b hv hw
  · intro b
    refine CycleQ2FourToFiniteCech.fourCases
      (P := fun b => (0,l) ∈ s → (b,m) ∈ s → (ThickCone s)ˣ) ?_ ?_ ?_ ?_ b
    · intro hv hw
      exact 1
    · intro hv hw
      exact transportedUnit s {0,1} (admits_pair s (0,l) (1,m) hv hw) lifted01
    · intro hv hw
      exact transportedUnit s {0,2} (admits_pair s (0,l) (2,m) hv hw) lifted02
    · intro hv hw
      exact transportedUnit s {0,3} (admits_pair s (0,l) (3,m) hv hw) lifted03
  · intro b
    refine CycleQ2FourToFiniteCech.fourCases
      (P := fun b => (1,l) ∈ s → (b,m) ∈ s → (ThickCone s)ˣ) ?_ ?_ ?_ ?_ b
    · intro hv hw
      exact (transportedUnit s {0,1} (admits_pair s (0,m) (1,l) hw hv) lifted01)⁻¹
    · intro hv hw
      exact 1
    · intro hv hw
      exact transportedUnit s {1,2} (admits_pair s (1,l) (2,m) hv hw) lifted12
    · intro hv hw
      exact transportedUnit s {1,3} (admits_pair s (1,l) (3,m) hv hw) lifted13
  · intro b
    refine CycleQ2FourToFiniteCech.fourCases
      (P := fun b => (2,l) ∈ s → (b,m) ∈ s → (ThickCone s)ˣ) ?_ ?_ ?_ ?_ b
    · intro hv hw
      exact (transportedUnit s {0,2} (admits_pair s (0,m) (2,l) hw hv) lifted02)⁻¹
    · intro hv hw
      exact (transportedUnit s {1,2} (admits_pair s (1,m) (2,l) hw hv) lifted12)⁻¹
    · intro hv hw
      exact 1
    · intro hv hw
      exact transportedUnit s {2,3} (admits_pair s (2,l) (3,m) hv hw) lifted23
  · intro b
    refine CycleQ2FourToFiniteCech.fourCases
      (P := fun b => (3,l) ∈ s → (b,m) ∈ s → (ThickCone s)ˣ) ?_ ?_ ?_ ?_ b
    · intro hv hw
      exact (transportedUnit s {0,3} (admits_pair s (0,m) (3,l) hw hv) lifted03)⁻¹
    · intro hv hw
      exact (transportedUnit s {1,3} (admits_pair s (1,m) (3,l) hw hv) lifted13)⁻¹
    · intro hv hw
      exact (transportedUnit s {2,3} (admits_pair s (2,m) (3,l) hw hv) lifted23)⁻¹
    · intro hv hw
      exact 1

theorem inverse_frame_relation {G : Type*} [CommGroup G] (u t x y : G) (h : u * x = t * y) :
    u⁻¹ * y = t⁻¹ * x := by
  apply mul_right_injective u
  calc
    u * (u⁻¹ * y) = y := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    _ = t⁻¹ * (t * y) := (inv_mul_cancel_left t y).symm
    _ = t⁻¹ * (u * x) := congrArg (fun z => t⁻¹ * z) h.symm
    _ = u * (t⁻¹ * x) := by ac_rfl

theorem nativeTransition_coordinate_formula (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    valueUnit s (nativeTransition s v w hv hw) * coordinateUnit s v hv ^ frameDegree v.1 =
      coneTransition s v w hv hw * coordinateUnit s w hw ^ frameDegree w.1 := by
  rcases v with ⟨a,l⟩
  rcases w with ⟨b,m⟩
  fin_cases a <;> fin_cases b
  · change valueUnit s (coordinateRatio s (0,l) (0,m) hv hw ^ 2) * coordinateUnit s (0,l) hv ^ 2 =
      (1) * coordinateUnit s (0,m) hw ^ 2
    rw [map_pow, ← mul_pow, coordinateRatio_mul, one_mul]
  · change valueUnit s (native01 s l m hv hw) * coordinateUnit s (0,l) hv ^ 2 =
      (transportedUnit s {0,1} (admits_pair s (0,l) (1,m) hv hw) lifted01) * coordinateUnit s (1,m) hw ^ 2
    exact native01_mul s l m hv hw
  · change valueUnit s (native02 s l m hv hw) * coordinateUnit s (0,l) hv ^ 2 =
      (transportedUnit s {0,2} (admits_pair s (0,l) (2,m) hv hw) lifted02) * coordinateUnit s (2,m) hw ^ 0
    simpa only [pow_zero, mul_one] using native02_mul s l m hv hw
  · change valueUnit s (native03 s l m hv hw) * coordinateUnit s (0,l) hv ^ 2 =
      (transportedUnit s {0,3} (admits_pair s (0,l) (3,m) hv hw) lifted03) * coordinateUnit s (3,m) hw ^ 0
    simpa only [pow_zero, mul_one] using native03_mul s l m hv hw
  · change valueUnit s ((native01 s m l hw hv)⁻¹) * coordinateUnit s (1,l) hv ^ 2 =
      ((transportedUnit s {0,1} (admits_pair s (0,m) (1,l) hw hv) lifted01)⁻¹) * coordinateUnit s (0,m) hw ^ 2
    rw [map_inv]
    apply inverse_frame_relation
    exact native01_mul s m l hw hv
  · change valueUnit s (coordinateRatio s (1,l) (1,m) hv hw ^ 2) * coordinateUnit s (1,l) hv ^ 2 =
      (1) * coordinateUnit s (1,m) hw ^ 2
    rw [map_pow, ← mul_pow, coordinateRatio_mul, one_mul]
  · change valueUnit s (native12 s l m hv hw) * coordinateUnit s (1,l) hv ^ 2 =
      (transportedUnit s {1,2} (admits_pair s (1,l) (2,m) hv hw) lifted12) * coordinateUnit s (2,m) hw ^ 0
    simpa only [pow_zero, mul_one] using native12_mul s l m hv hw
  · change valueUnit s (native13 s l m hv hw) * coordinateUnit s (1,l) hv ^ 2 =
      (transportedUnit s {1,3} (admits_pair s (1,l) (3,m) hv hw) lifted13) * coordinateUnit s (3,m) hw ^ 0
    simpa only [pow_zero, mul_one] using native13_mul s l m hv hw
  · change valueUnit s ((native02 s m l hw hv)⁻¹) * coordinateUnit s (2,l) hv ^ 0 =
      ((transportedUnit s {0,2} (admits_pair s (0,m) (2,l) hw hv) lifted02)⁻¹) * coordinateUnit s (0,m) hw ^ 2
    rw [map_inv]
    apply inverse_frame_relation
    simpa only [pow_zero, mul_one] using native02_mul s m l hw hv
  · change valueUnit s ((native12 s m l hw hv)⁻¹) * coordinateUnit s (2,l) hv ^ 0 =
      ((transportedUnit s {1,2} (admits_pair s (1,m) (2,l) hw hv) lifted12)⁻¹) * coordinateUnit s (1,m) hw ^ 2
    rw [map_inv]
    apply inverse_frame_relation
    simpa only [pow_zero, mul_one] using native12_mul s m l hw hv
  · change valueUnit s (1) * coordinateUnit s (2,l) hv ^ 0 =
      (1) * coordinateUnit s (2,m) hw ^ 0
    rw [map_one, pow_zero, pow_zero, mul_one]
  · change valueUnit s (native23 s) * coordinateUnit s (2,l) hv ^ 0 =
      (transportedUnit s {2,3} (admits_pair s (2,l) (3,m) hv hw) lifted23) * coordinateUnit s (3,m) hw ^ 0
    simpa only [pow_zero, mul_one] using native23_value s l m hv hw
  · change valueUnit s ((native03 s m l hw hv)⁻¹) * coordinateUnit s (3,l) hv ^ 0 =
      ((transportedUnit s {0,3} (admits_pair s (0,m) (3,l) hw hv) lifted03)⁻¹) * coordinateUnit s (0,m) hw ^ 2
    rw [map_inv]
    apply inverse_frame_relation
    simpa only [pow_zero, mul_one] using native03_mul s m l hw hv
  · change valueUnit s ((native13 s m l hw hv)⁻¹) * coordinateUnit s (3,l) hv ^ 0 =
      ((transportedUnit s {1,3} (admits_pair s (1,m) (3,l) hw hv) lifted13)⁻¹) * coordinateUnit s (1,m) hw ^ 2
    rw [map_inv]
    apply inverse_frame_relation
    simpa only [pow_zero, mul_one] using native13_mul s m l hw hv
  · change valueUnit s ((native23 s)⁻¹) * coordinateUnit s (3,l) hv ^ 0 =
      ((transportedUnit s {2,3} (admits_pair s (2,m) (3,l) hw hv) lifted23)⁻¹) * coordinateUnit s (2,m) hw ^ 0
    rw [map_inv]
    apply inverse_frame_relation
    simpa only [pow_zero, mul_one] using native23_value s m l hw hv
  · change valueUnit s (1) * coordinateUnit s (3,l) hv ^ 0 =
      (1) * coordinateUnit s (3,m) hw ^ 0
    rw [map_one, pow_zero, pow_zero, mul_one]

def coordinateError (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a)
    (v : Vertex) (hv : v ∈ s) : ClosedRing s :=
  closedProjection s (ordinaryCorrection s a ha (coordinateUnit s v hv))

def frameGauge (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) : ClosedRing s :=
  frameDegree w.1 • coordinateError s v.1 ⟨v.2,hv⟩ w hw -
    frameDegree v.1 • coordinateError s v.1 ⟨v.2,hv⟩ v hv

def projectedConeCorrection (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) : ClosedRing s :=
  closedProjection s (ordinaryCorrection s v.1 ⟨v.2,hv⟩ (coneTransition s v w hv hw))

theorem nativeCorrection_coordinate_formula (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a)
    (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    nativeCorrection s a ha (nativeTransition s v w hv hw) =
      closedProjection s (ordinaryCorrection s a ha (coneTransition s v w hv hw)) +
        (frameDegree w.1 • coordinateError s a ha w hw - frameDegree v.1 • coordinateError s a ha v hv) := by
  have h := congrArg (ordinaryCorrection s a ha)
    (nativeTransition_coordinate_formula s v w hv hw)
  rw [ordinaryCorrection_mul, ordinaryCorrection_mul, ordinaryCorrection_pow, ordinaryCorrection_pow] at h
  have hp := congrArg (closedProjection s) h
  rw [map_add, map_add, map_nsmul, map_nsmul, ← nativeCorrection_projected] at hp
  change nativeCorrection s a ha (nativeTransition s v w hv hw) =
    closedProjection s (ordinaryCorrection s a ha (coneTransition s v w hv hw)) +
      (frameDegree w.1 • closedProjection s (ordinaryCorrection s a ha (coordinateUnit s w hw)) -
        frameDegree v.1 • closedProjection s (ordinaryCorrection s a ha (coordinateUnit s v hv)))
  linear_combination hp

theorem nativeCorrection_frameGauge (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    nativeCorrection s v.1 ⟨v.2,hv⟩ (nativeTransition s v w hv hw) =
      projectedConeCorrection s v w hv hw + frameGauge s v w hv hw :=
  nativeCorrection_coordinate_formula s v.1 ⟨v.2,hv⟩ v w hv hw

theorem coneTransition_sameCartier (s : Finset Vertex) (a : Fin 4) (l m : Fin 3)
    (hv : (a,l) ∈ s) (hw : (a,m) ∈ s) : coneTransition s (a,l) (a,m) hv hw = 1 := by
  fin_cases a <;> rfl

theorem coordinateError_difference (s : Finset Vertex) (a b : Fin 4)
    (ha : Admissible s a) (hb : Admissible s b) (v : Vertex) (hv : v ∈ s) :
    coordinateError s a ha v hv - coordinateError s b hb v hv =
      closedProjection s ((ordinaryKodairaSpencer s a b ha hb).liftKaehlerDifferential
        (logDifferential (K := ℂ) (reducedUnit (C := ClosedCone s) (coordinateUnit s v hv)))) := by
  change closedProjection s (ordinaryCorrection s a ha (coordinateUnit s v hv)) -
    closedProjection s (ordinaryCorrection s b hb (coordinateUnit s v hv)) = _
  rw [← map_sub]
  exact congrArg (closedProjection s) (unitCorrection_change (ordinaryKernelEquiv s)
    (ordinarySplittingAlgHom s a ha) (ordinarySplittingAlgHom s b hb)
    (ordinarySplittingAlgHom_reduction s a ha) (ordinarySplittingAlgHom_reduction s b hb)
    (coordinateUnit s v hv))

end CycleQ2LiteralNativeFrameGauge

end

/-!
## The native Chern/KS contraction and its original frame gauge

The native scalar cup evaluates the already constructed native splitting
difference on the universal dlog of the actual inverse-ideal transition.
The projected cone cup uses the same original ordinary splitting choices
and the transported original cone transition. Their difference is the
explicit coordinate frame-gauge coboundary. Repeated original Cartier
indices are retained, rather than forced to give zero native cups.

These are actual local representatives. The global differential-sheaf
class comparison remains a further binding through the original sheaves.
-/

noncomputable section

namespace CycleQ2LiteralNativeCupFrameGauge

open CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionKernel
  CycleQ2LiteralProjectiveIntersectionProjection CycleQ2LiteralProjectiveIntersectionSplittings
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2LiteralIntersectionEpsilonTransport
  CycleQ2LiteralIntersectionSplittingTransport CycleQ2LiteralIntersectionCorrectionTransport
  CycleQ2LiteralNativeCartierTransitions CycleQ2LiteralNativeFrameGauge
  CycleQ2GeometricSquareZeroSplittings

attribute [local instance] CycleQ2LiteralIntersectionEpsilonTransport.ordinaryReductionAlgebra
  CycleQ2LiteralIntersectionSplittingTransport.ordinaryComplexReductionTower
  CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

def nativeCup (s : Finset Vertex) (u v w : Vertex) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) : ClosedRing s :=
  (CycleQ2LiteralNativeKodairaSpencer.vertexKodairaSpencer s u v hu hv).liftKaehlerDifferential
    (logDifferential (K := ℂ) (transition s v w hv hw))

def projectedConeCup (s : Finset Vertex) (u v w : Vertex) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) : ClosedRing s :=
  closedProjection s ((ordinaryKodairaSpencer s u.1 v.1 ⟨u.2,hu⟩ ⟨v.2,hv⟩).liftKaehlerDifferential
    (logDifferential (K := ℂ) (reducedUnit (C := ClosedCone s) (coneTransition s v w hv hw))))

def frameGaugeBoundary (s : Finset Vertex) (u v w : Vertex) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) : ClosedRing s :=
  frameGauge s v w hv hw - frameGauge s u w hu hw + frameGauge s u v hu hv

theorem nativeCup_corrections (s : Finset Vertex) (u v w : Vertex) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    nativeCup s u v w hu hv hw = nativeCorrection s u.1 ⟨u.2,hu⟩ (nativeTransition s v w hv hw) -
      nativeCorrection s v.1 ⟨v.2,hv⟩ (nativeTransition s v w hv hw) :=
  (unitCorrection_change (epsilonKernelEquiv s)
    (projectiveSplittingAlgHom s u.1 ⟨u.2,hu⟩) (projectiveSplittingAlgHom s v.1 ⟨v.2,hv⟩)
    (projectiveSplittingAlgHom_reduction s u.1 ⟨u.2,hu⟩)
    (projectiveSplittingAlgHom_reduction s v.1 ⟨v.2,hv⟩) (nativeTransition s v w hv hw)).symm

theorem projectedConeCup_corrections (s : Finset Vertex) (u v w : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    projectedConeCup s u v w hu hv hw =
      closedProjection s (ordinaryCorrection s u.1 ⟨u.2,hu⟩ (coneTransition s v w hv hw)) -
        closedProjection s (ordinaryCorrection s v.1 ⟨v.2,hv⟩ (coneTransition s v w hv hw)) := by
  rw [← map_sub]
  exact congrArg (closedProjection s) (unitCorrection_change (ordinaryKernelEquiv s)
    (ordinarySplittingAlgHom s u.1 ⟨u.2,hu⟩) (ordinarySplittingAlgHom s v.1 ⟨v.2,hv⟩)
    (ordinarySplittingAlgHom_reduction s u.1 ⟨u.2,hu⟩)
    (ordinarySplittingAlgHom_reduction s v.1 ⟨v.2,hv⟩) (coneTransition s v w hv hw)).symm

theorem frameGaugeBoundary_formula (s : Finset Vertex) (u v w : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    frameGaugeBoundary s u v w hu hv hw =
      frameDegree w.1 • (coordinateError s v.1 ⟨v.2,hv⟩ w hw - coordinateError s u.1 ⟨u.2,hu⟩ w hw) +
        frameDegree v.1 • (coordinateError s u.1 ⟨u.2,hu⟩ v hv - coordinateError s v.1 ⟨v.2,hv⟩ v hv) := by
  unfold frameGaugeBoundary frameGauge
  rw [smul_sub, smul_sub]
  abel

theorem nativeCup_eq_projectedConeCup_sub_boundary (s : Finset Vertex) (u v w : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    nativeCup s u v w hu hv hw =
      projectedConeCup s u v w hu hv hw - frameGaugeBoundary s u v w hu hv hw := by
  rw [nativeCup_corrections, projectedConeCup_corrections,
    nativeCorrection_coordinate_formula, nativeCorrection_coordinate_formula, frameGaugeBoundary_formula]
  rw [smul_sub, smul_sub]
  abel

theorem projectedConeCup_sameLastCartier (s : Finset Vertex) (u : Vertex) (a : Fin 4) (l m : Fin 3)
    (hu : u ∈ s) (hv : (a,l) ∈ s) (hw : (a,m) ∈ s) :
    projectedConeCup s u (a,l) (a,m) hu hv hw = 0 := by
  rw [projectedConeCup_corrections]
  have hz (b : Fin 4) (hb : Admissible s b) : ordinaryCorrection s b hb 1 = 0 :=
    unitCorrection_one (ordinaryKernelEquiv s) (ordinarySplittingAlgHom s b hb)
      (ordinarySplittingAlgHom_reduction s b hb)
  simp only [coneTransition_sameCartier, hz, map_zero, sub_self]

/-- The old cone last edge is one, but the actual mixed-coordinate native
cup retains this explicit coordinate error. -/
theorem nativeCup_repeated_index (s : Finset Vertex) (l m n : Fin 3)
    (hu : (0,l) ∈ s) (hv : (1,m) ∈ s) (hw : (1,n) ∈ s) :
    nativeCup s (0,l) (1,m) (1,n) hu hv hw =
      2 • ((coordinateError s 0 ⟨l,hu⟩ (1,n) hw - coordinateError s 1 ⟨m,hv⟩ (1,n) hw) -
        (coordinateError s 0 ⟨l,hu⟩ (1,m) hv - coordinateError s 1 ⟨m,hv⟩ (1,m) hv)) := by
  rw [nativeCup_eq_projectedConeCup_sub_boundary, projectedConeCup_sameLastCartier,
    zero_sub, frameGaugeBoundary_formula]
  change -(2 • (coordinateError s 1 ⟨m,hv⟩ (1,n) hw - coordinateError s 0 ⟨l,hu⟩ (1,n) hw) +
    2 • (coordinateError s 0 ⟨l,hu⟩ (1,m) hv - coordinateError s 1 ⟨m,hv⟩ (1,m) hv)) = _
  abel

end CycleQ2LiteralNativeCupFrameGauge

end
