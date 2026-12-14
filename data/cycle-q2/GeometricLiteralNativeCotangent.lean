import Proposal.GeometricSquareZeroCoefficientDerivation
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Proposal.GeometricLiteralNativeCupFrameGauge

/-!
# Changes of splitting in the reduced cotangent sequence

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The actual reduced cotangent module of a faithfully split square-zero ring

The module is the genuine scalar extension C tensor_E Omega(E/K).
Its original epsilon differential has a proved coefficient retraction.
The chosen original algebra splitting lifts Omega(C/K), and the two maps
give a genuine split cotangent sequence. No cotangent injectivity or
comparison equivalence is supplied as an assumption.
-/

noncomputable section

namespace CycleQ2GeometricSquareZeroReducedCotangent

open scoped TensorProduct
open CycleQ2GeometricSquareZeroSplittings
open CycleQ2GeometricSquareZeroCoefficientDerivation

variable {K E C : Type*} [CommRing K] [CommRing E] [CommRing C]
  [Algebra K E] [Algebra K C] [Algebra E C] [IsScalarTower K E C]

abbrev ReducedCotangent := C ⊗[E] KaehlerDifferential K E

def tensorOne : KaehlerDifferential K E →ₗ[E] ReducedCotangent (K := K) (E := E) (C := C) :=
  TensorProduct.mk E C (KaehlerDifferential K E) 1

def reducedUniversal : Derivation K E (ReducedCotangent (K := K) (E := E) (C := C)) :=
  (tensorOne (K := K) (E := E) (C := C)).compDer (KaehlerDifferential.D K E)

omit [Algebra K C] [IsScalarTower K E C] in
theorem thick_smul (b : E) (z : ReducedCotangent (K := K) (E := E) (C := C)) :
    b • z = algebraMap E C b • z :=
  (IsScalarTower.algebraMap_smul C b z).symm

def reductionMap : ReducedCotangent (K := K) (E := E) (C := C) →ₗ[C] KaehlerDifferential K C :=
  (KaehlerDifferential.map K K E C).liftBaseChange C

theorem reductionMap_D (b : E) :
    reductionMap (reducedUniversal (K := K) (E := E) (C := C) b) =
      KaehlerDifferential.D K C (algebraMap E C b) := by
  change (KaehlerDifferential.map K K E C).liftBaseChange C
    ((1 : C) ⊗ₜ[E] KaehlerDifferential.D K E b) = _
  rw [LinearMap.liftBaseChange_tmul,one_smul,KaehlerDifferential.map_D]

variable (e : C ≃ₗ[E] RingHom.ker (algebraMap E C))

def epsilonDifferential : ReducedCotangent (K := K) (E := E) (C := C) :=
  reducedUniversal (epsilon e 1)

def epsilonInclusion : C →ₗ[C] ReducedCotangent (K := K) (E := E) (C := C) :=
  LinearMap.toSpanSingleton C _ (epsilonDifferential (K := K) e)

theorem epsilonInclusion_apply (a : C) :
    epsilonInclusion (K := K) e a = a • epsilonDifferential (K := K) e := rfl

theorem reductionMap_epsilon : reductionMap (epsilonDifferential (K := K) e) = 0 := by
  rw [epsilonDifferential,reductionMap_D,reduction_epsilon,Derivation.map_zero]

theorem reductionMap_epsilonInclusion (a : C) : reductionMap (epsilonInclusion (K := K) e a) = 0 := by
  rw [epsilonInclusion_apply,map_smul,reductionMap_epsilon,smul_zero]

variable (σ : C →ₐ[K] E) (hσ : ∀ a, algebraMap E C (σ a) = a)

def coefficientRetraction : ReducedCotangent (K := K) (E := E) (C := C) →ₗ[C] C :=
  (coefficientDerivation e σ hσ).liftKaehlerDifferential.liftBaseChange C

theorem coefficientRetraction_D (b : E) :
    coefficientRetraction e σ hσ (reducedUniversal b) = coefficientDerivation e σ hσ b := by
  change (coefficientDerivation e σ hσ).liftKaehlerDifferential.liftBaseChange C
    ((1 : C) ⊗ₜ[E] KaehlerDifferential.D K E b) = _
  rw [LinearMap.liftBaseChange_tmul,one_smul,Derivation.liftKaehlerDifferential_comp_D]

theorem coefficientRetraction_epsilon : coefficientRetraction e σ hσ (epsilonDifferential (K := K) e) = 1 := by
  rw [epsilonDifferential,coefficientRetraction_D,coefficientDerivation_epsilon_one]

theorem coefficientRetraction_epsilonInclusion (a : C) :
    coefficientRetraction e σ hσ (epsilonInclusion (K := K) e a) = a := by
  rw [epsilonInclusion_apply,map_smul,coefficientRetraction_epsilon,smul_eq_mul,mul_one]

include σ hσ in
theorem epsilonInclusion_injective : Function.Injective (epsilonInclusion (K := K) e) := by
  intro a b h
  have he := congrArg (coefficientRetraction e σ hσ) h
  simpa only [coefficientRetraction_epsilonInclusion] using he

def splittingDerivation : Derivation K C (ReducedCotangent (K := K) (E := E) (C := C)) where
  toLinearMap := ((tensorOne (K := K) (E := E) (C := C)).restrictScalars K).comp
    ((KaehlerDifferential.D K E).toLinearMap.comp σ.toLinearMap)
  map_one_eq_zero' := by
    change tensorOne (KaehlerDifferential.D K E (σ 1)) = 0
    rw [map_one,Derivation.map_one_eq_zero,map_zero]
  leibniz' a b := by
    let δ := reducedUniversal (K := K) (E := E) (C := C)
    change δ (σ (a*b)) = a • δ (σ b) + b • δ (σ a)
    have hscalar (c : C) (z : ReducedCotangent (K := K) (E := E) (C := C)) : σ c • z = c • z :=
      (thick_smul (K := K) (σ c) z).trans (congrArg (fun d : C => d • z) (hσ c))
    calc
      _ = δ (σ a * σ b) := congrArg δ (map_mul σ a b)
      _ = σ a • δ (σ b) + σ b • δ (σ a) := δ.leibniz (σ a) (σ b)
      _ = _ := congrArg₂ (fun x y => x+y) (hscalar a _) (hscalar b _)

def splittingLift : KaehlerDifferential K C →ₗ[C] ReducedCotangent (K := K) (E := E) (C := C) :=
  (splittingDerivation (E := E) (C := C) σ hσ).liftKaehlerDifferential

theorem splittingLift_D (a : C) :
    splittingLift (E := E) σ hσ (KaehlerDifferential.D K C a) = reducedUniversal (σ a) :=
  (splittingDerivation σ hσ).liftKaehlerDifferential_comp_D a

theorem reductionMap_splittingLift :
    (reductionMap (K := K) (E := E) (C := C)).comp (splittingLift σ hσ) = LinearMap.id := by
  apply Derivation.liftKaehlerDifferential_unique
  apply DFunLike.ext
  intro a
  change reductionMap (splittingLift σ hσ (KaehlerDifferential.D K C a)) =
    KaehlerDifferential.D K C a
  rw [splittingLift_D,reductionMap_D,hσ]

theorem coefficientRetraction_splittingLift :
    (coefficientRetraction e σ hσ).comp (splittingLift σ hσ) = 0 := by
  apply Derivation.liftKaehlerDifferential_unique
  apply DFunLike.ext
  intro a
  change coefficientRetraction e σ hσ (splittingLift σ hσ (KaehlerDifferential.D K C a)) = 0
  rw [splittingLift_D,coefficientRetraction_D,coefficientDerivation_splitting]

include σ hσ in
theorem reducedUniversal_epsilon (a : C) :
    reducedUniversal (K := K) (E := E) (C := C) (epsilon e a) = a • epsilonDifferential (K := K) e := by
  have he : epsilon e a = σ a * epsilon e 1 := by
    simpa only [mul_one] using epsilon_mul_of_splitting e σ hσ a 1
  let δ := reducedUniversal (K := K) (E := E) (C := C)
  change δ (epsilon e a) = a • δ (epsilon e 1)
  calc
    _ = δ (σ a * epsilon e 1) := congrArg δ he
    _ = σ a • δ (epsilon e 1) + epsilon e 1 • δ (σ a) := δ.leibniz _ _
    _ = _ := by
      rw [thick_smul (K := K) (σ a),thick_smul (K := K) (epsilon e 1),hσ,
        reduction_epsilon,zero_smul,add_zero]

theorem reducedUniversal_reconstruction (b : E) :
    reducedUniversal (K := K) (E := E) (C := C) b =
      reducedUniversal (σ (algebraMap E C b)) +
        coefficientDerivation e σ hσ b • epsilonDifferential (K := K) e := by
  exact (congrArg (reducedUniversal (K := K) (E := E) (C := C)) (reconstruction e σ hσ b)).symm.trans
    (by rw [map_add,reducedUniversal_epsilon e σ hσ])

theorem split_reconstruction :
    (splittingLift σ hσ).comp reductionMap + (epsilonInclusion (K := K) e).comp (coefficientRetraction e σ hσ) =
      (LinearMap.id : ReducedCotangent (K := K) (E := E) (C := C) →ₗ[C] _) := by
  apply (LinearMap.liftBaseChangeEquiv C).symm.injective
  apply Derivation.liftKaehlerDifferential_unique
  apply DFunLike.ext
  intro b
  change splittingLift σ hσ (reductionMap (reducedUniversal b)) +
      epsilonInclusion (K := K) e (coefficientRetraction e σ hσ (reducedUniversal b)) = reducedUniversal b
  rw [reductionMap_D,splittingLift_D,coefficientRetraction_D,epsilonInclusion_apply]
  exact (reducedUniversal_reconstruction e σ hσ b).symm

def splitEquiv : ReducedCotangent (K := K) (E := E) (C := C) ≃ₗ[C] KaehlerDifferential K C × C where
  __ := (reductionMap (K := K) (E := E) (C := C)).prod (coefficientRetraction e σ hσ)
  invFun z := splittingLift σ hσ z.1 + epsilonInclusion (K := K) e z.2
  left_inv z := LinearMap.congr_fun (split_reconstruction e σ hσ) z
  right_inv z := by
    apply Prod.ext
    · change reductionMap (splittingLift σ hσ z.1 + epsilonInclusion (K := K) e z.2) = z.1
      rw [map_add,← LinearMap.comp_apply,reductionMap_splittingLift,
        LinearMap.id_apply,reductionMap_epsilonInclusion,add_zero]
    · change coefficientRetraction e σ hσ (splittingLift σ hσ z.1 + epsilonInclusion (K := K) e z.2) = z.2
      rw [map_add,← LinearMap.comp_apply,coefficientRetraction_splittingLift,
        LinearMap.zero_apply,coefficientRetraction_epsilonInclusion,zero_add]

include σ hσ in
theorem reductionMap_surjective : Function.Surjective (reductionMap (K := K) (E := E) (C := C)) := by
  intro ω
  exact ⟨splittingLift σ hσ ω,LinearMap.congr_fun (reductionMap_splittingLift σ hσ) ω⟩

include σ hσ in
theorem reductionMap_kernel (z : ReducedCotangent (K := K) (E := E) (C := C)) :
    reductionMap z = 0 ↔ ∃ a : C, epsilonInclusion (K := K) e a = z := by
  constructor
  · intro h
    refine ⟨coefficientRetraction e σ hσ z,?_⟩
    have hz := LinearMap.congr_fun (split_reconstruction e σ hσ) z
    change splittingLift σ hσ (reductionMap z) + epsilonInclusion (K := K) e (coefficientRetraction e σ hσ z) = z at hz
    simpa only [h,map_zero,zero_add] using hz
  · rintro ⟨a,rfl⟩
    exact reductionMap_epsilonInclusion e a

end CycleQ2GeometricSquareZeroReducedCotangent

end

/-!
## The fixed sign of the actual cotangent splitting change

Two original algebra splittings induce two lifts into the genuine
reduced cotangent tensor module. Their difference is the original
epsilon inclusion composed with the faithfully normalized derivation
tau-sigma. The coefficient retractions and the corresponding pair
coordinates have the complementary transition signs.
-/

noncomputable section

namespace CycleQ2GeometricSquareZeroCotangentChange

open CycleQ2GeometricSquareZeroSplittings CycleQ2GeometricSquareZeroCoefficientDerivation
  CycleQ2GeometricSquareZeroReducedCotangent

variable {K E C : Type*} [CommRing K] [CommRing E] [CommRing C]
  [Algebra K E] [Algebra K C] [Algebra E C] [IsScalarTower K E C]
  (e : C ≃ₗ[E] RingHom.ker (algebraMap E C))
  (σ : C →ₐ[K] E) (hσ : ∀ a, algebraMap E C (σ a) = a)
  (τ : C →ₐ[K] E) (hτ : ∀ a, algebraMap E C (τ a) = a)

theorem splittingLift_change_linear :
    splittingLift τ hτ - splittingLift σ hσ =
      (epsilonInclusion (K := K) e).comp (difference e σ τ hσ hτ).liftKaehlerDifferential := by
  apply Derivation.liftKaehlerDifferential_unique
  apply DFunLike.ext
  intro a
  change splittingLift τ hτ (KaehlerDifferential.D K C a) -
      splittingLift σ hσ (KaehlerDifferential.D K C a) =
    epsilonInclusion e ((difference e σ τ hσ hτ).liftKaehlerDifferential (KaehlerDifferential.D K C a))
  rw [splittingLift_D,splittingLift_D,Derivation.liftKaehlerDifferential_comp_D]
  calc
    _ = reducedUniversal (K := K) (E := E) (C := C) (τ a-σ a) :=
      (map_sub (reducedUniversal (K := K) (E := E) (C := C)) _ _).symm
    _ = reducedUniversal (K := K) (E := E) (C := C) (epsilon e (difference e σ τ hσ hτ a)) :=
      congrArg (reducedUniversal (K := K) (E := E) (C := C)) (epsilon_difference e σ τ hσ hτ a).symm
    _ = _ := reducedUniversal_epsilon e σ hσ _

theorem splittingLift_change (ω : KaehlerDifferential K C) :
    splittingLift τ hτ ω - splittingLift σ hσ ω =
      epsilonInclusion e ((difference e σ τ hσ hτ).liftKaehlerDifferential ω) :=
  LinearMap.congr_fun (splittingLift_change_linear e σ hσ τ hτ) ω

theorem coefficientRetraction_change_linear :
    coefficientRetraction e σ hσ - coefficientRetraction e τ hτ =
      (difference e σ τ hσ hτ).liftKaehlerDifferential.comp reductionMap := by
  apply (LinearMap.liftBaseChangeEquiv C).symm.injective
  apply Derivation.liftKaehlerDifferential_unique
  apply DFunLike.ext
  intro b
  change coefficientRetraction e σ hσ (reducedUniversal b) -
      coefficientRetraction e τ hτ (reducedUniversal b) =
    (difference e σ τ hσ hτ).liftKaehlerDifferential (reductionMap (reducedUniversal b))
  rw [coefficientRetraction_D,coefficientRetraction_D,reductionMap_D,
    Derivation.liftKaehlerDifferential_comp_D]
  exact coefficientDerivation_change e σ hσ τ hτ b

theorem coefficientRetraction_change (z : ReducedCotangent (K := K) (E := E) (C := C)) :
    coefficientRetraction e σ hσ z-coefficientRetraction e τ hτ z =
      (difference e σ τ hσ hτ).liftKaehlerDifferential (reductionMap z) :=
  LinearMap.congr_fun (coefficientRetraction_change_linear e σ hσ τ hτ) z

theorem splitCoordinates_change (z : ReducedCotangent (K := K) (E := E) (C := C)) :
    splitEquiv e τ hτ z =
      ((splitEquiv e σ hσ z).1,
        (splitEquiv e σ hσ z).2 -
          (difference e σ τ hσ hτ).liftKaehlerDifferential ((splitEquiv e σ hσ z).1)) := by
  apply Prod.ext
  · rfl
  · change coefficientRetraction e τ hτ z = coefficientRetraction e σ hσ z -
      (difference e σ τ hσ hτ).liftKaehlerDifferential (reductionMap z)
    have h := coefficientRetraction_change e σ hσ τ hτ z
    linear_combination (norm := abel) -h

end CycleQ2GeometricSquareZeroCotangentChange

end

/-!
## The original native reduced cotangent sequence and its KS change

Every term uses the original thick and reduced intersection rings,
their actual complex coefficients, the actual reduction, and the same
original singleton splittings. The tensor module is the literal reduced
cotangent module of that deformation. Its original d(epsilon) inclusion
is faithful, and its splitting changes by the already fixed native
Kodaira--Spencer derivation with positive sign.
-/

noncomputable section

namespace CycleQ2LiteralNativeCotangent

open scoped TensorProduct
open CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionKernel
  CycleQ2LiteralProjectiveIntersectionSplittings
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2LiteralNativeKodairaSpencer
  CycleQ2LiteralNativeCartierTransitions CycleQ2LiteralNativeCupFrameGauge
  CycleQ2GeometricSquareZeroSplittings CycleQ2GeometricSquareZeroReducedCotangent
  CycleQ2GeometricSquareZeroCotangentChange

attribute [local instance] CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

abbrev NativeCotangent (s : Finset Vertex) :=
  ReducedCotangent (K := ℂ) (E := ThickRing s) (C := ClosedRing s)

theorem epsilon_one (s : Finset Vertex) : epsilon (epsilonKernelEquiv s) 1 = nativeEpsilon s := by
  change epsilonCoefficient s 1 = nativeEpsilon s
  simpa only [map_one,mul_one] using epsilonCoefficient_of_reduction s (1 : ThickRing s)

def nativeEpsilonInclusion (s : Finset Vertex) : ClosedRing s →ₗ[ClosedRing s] NativeCotangent s :=
  epsilonInclusion (K := ℂ) (epsilonKernelEquiv s)

theorem nativeEpsilonInclusion_tmul (s : Finset Vertex) (a : ClosedRing s) :
    nativeEpsilonInclusion s a = a ⊗ₜ[ThickRing s] KaehlerDifferential.D ℂ (ThickRing s) (nativeEpsilon s) := by
  change a • ((1 : ClosedRing s) ⊗ₜ[ThickRing s]
    KaehlerDifferential.D ℂ (ThickRing s) (epsilon (epsilonKernelEquiv s) 1)) = _
  rw [epsilon_one]
  simp only [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

def nativeCotangentReduction (s : Finset Vertex) :
    NativeCotangent s →ₗ[ClosedRing s] KaehlerDifferential ℂ (ClosedRing s) :=
  reductionMap (K := ℂ) (E := ThickRing s) (C := ClosedRing s)

theorem nativeCotangentReduction_D (s : Finset Vertex) (b : ThickRing s) :
    nativeCotangentReduction s ((1 : ClosedRing s) ⊗ₜ[ThickRing s] KaehlerDifferential.D ℂ (ThickRing s) b) =
      KaehlerDifferential.D ℂ (ClosedRing s) (nativeReduction s b) :=
  reductionMap_D b

def nativeCotangentSplitting (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    KaehlerDifferential ℂ (ClosedRing s) →ₗ[ClosedRing s] NativeCotangent s :=
  splittingLift (projectiveSplittingAlgHom s a ha) (projectiveSplittingAlgHom_reduction s a ha)

def nativeCotangentRetraction (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    NativeCotangent s →ₗ[ClosedRing s] ClosedRing s :=
  coefficientRetraction (epsilonKernelEquiv s)
    (projectiveSplittingAlgHom s a ha) (projectiveSplittingAlgHom_reduction s a ha)

def nativeCotangentSplitEquiv (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    NativeCotangent s ≃ₗ[ClosedRing s] KaehlerDifferential ℂ (ClosedRing s) × ClosedRing s :=
  splitEquiv (epsilonKernelEquiv s)
    (projectiveSplittingAlgHom s a ha) (projectiveSplittingAlgHom_reduction s a ha)

theorem nativeEpsilonInclusion_retraction (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a)
    (x : ClosedRing s) : nativeCotangentRetraction s a ha (nativeEpsilonInclusion s x) = x :=
  coefficientRetraction_epsilonInclusion (epsilonKernelEquiv s)
    (projectiveSplittingAlgHom s a ha) (projectiveSplittingAlgHom_reduction s a ha) x

theorem nativeEpsilonInclusion_injective (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    Function.Injective (nativeEpsilonInclusion s) :=
  epsilonInclusion_injective (epsilonKernelEquiv s)
    (projectiveSplittingAlgHom s a ha) (projectiveSplittingAlgHom_reduction s a ha)

theorem nativeCotangentReduction_splitting (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    (nativeCotangentReduction s).comp (nativeCotangentSplitting s a ha) = LinearMap.id :=
  reductionMap_splittingLift (projectiveSplittingAlgHom s a ha) (projectiveSplittingAlgHom_reduction s a ha)

theorem nativeCotangentReduction_surjective (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    Function.Surjective (nativeCotangentReduction s) :=
  reductionMap_surjective (projectiveSplittingAlgHom s a ha) (projectiveSplittingAlgHom_reduction s a ha)

theorem nativeCotangentReduction_kernel (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a)
    (z : NativeCotangent s) : nativeCotangentReduction s z = 0 ↔
      ∃ x : ClosedRing s, nativeEpsilonInclusion s x = z :=
  reductionMap_kernel (epsilonKernelEquiv s)
    (projectiveSplittingAlgHom s a ha) (projectiveSplittingAlgHom_reduction s a ha) z

theorem nativeCotangentSplitting_change (s : Finset Vertex) (u v : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (ω : KaehlerDifferential ℂ (ClosedRing s)) :
    nativeCotangentSplitting s v.1 ⟨v.2,hv⟩ ω - nativeCotangentSplitting s u.1 ⟨u.2,hu⟩ ω =
      nativeEpsilonInclusion s ((vertexKodairaSpencer s u v hu hv).liftKaehlerDifferential ω) :=
  splittingLift_change (epsilonKernelEquiv s)
    (projectiveSplittingAlgHom s u.1 ⟨u.2,hu⟩) (projectiveSplittingAlgHom_reduction s u.1 ⟨u.2,hu⟩)
    (projectiveSplittingAlgHom s v.1 ⟨v.2,hv⟩) (projectiveSplittingAlgHom_reduction s v.1 ⟨v.2,hv⟩) ω

theorem nativeCotangentRetraction_change (s : Finset Vertex) (u v : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (z : NativeCotangent s) :
    nativeCotangentRetraction s u.1 ⟨u.2,hu⟩ z - nativeCotangentRetraction s v.1 ⟨v.2,hv⟩ z =
      (vertexKodairaSpencer s u v hu hv).liftKaehlerDifferential (nativeCotangentReduction s z) :=
  coefficientRetraction_change (epsilonKernelEquiv s)
    (projectiveSplittingAlgHom s u.1 ⟨u.2,hu⟩) (projectiveSplittingAlgHom_reduction s u.1 ⟨u.2,hu⟩)
    (projectiveSplittingAlgHom s v.1 ⟨v.2,hv⟩) (projectiveSplittingAlgHom_reduction s v.1 ⟨v.2,hv⟩) z

theorem nativeCotangentCoordinates_change (s : Finset Vertex) (u v : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (z : NativeCotangent s) :
    nativeCotangentSplitEquiv s v.1 ⟨v.2,hv⟩ z =
      ((nativeCotangentSplitEquiv s u.1 ⟨u.2,hu⟩ z).1,
        (nativeCotangentSplitEquiv s u.1 ⟨u.2,hu⟩ z).2 -
          (vertexKodairaSpencer s u v hu hv).liftKaehlerDifferential
            ((nativeCotangentSplitEquiv s u.1 ⟨u.2,hu⟩ z).1)) :=
  splitCoordinates_change (epsilonKernelEquiv s)
    (projectiveSplittingAlgHom s u.1 ⟨u.2,hu⟩) (projectiveSplittingAlgHom_reduction s u.1 ⟨u.2,hu⟩)
    (projectiveSplittingAlgHom s v.1 ⟨v.2,hv⟩) (projectiveSplittingAlgHom_reduction s v.1 ⟨v.2,hv⟩) z

def nativeCotangentTransitionLift (s : Finset Vertex) (u v : Vertex) (hu : u ∈ s) (hv : v ∈ s) :
    NativeCotangent s :=
  nativeCotangentSplitting s u.1 ⟨u.2,hu⟩ (logDifferential (K := ℂ) (transition s u v hu hv))

theorem nativeCotangentTransitionLift_boundary (s : Finset Vertex) (u v w : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    nativeCotangentTransitionLift s v w hv hw - nativeCotangentTransitionLift s u w hu hw +
      nativeCotangentTransitionLift s u v hu hv = nativeEpsilonInclusion s (nativeCup s u v w hu hv hw) := by
  have hα : logDifferential (K := ℂ) (transition s u w hu hw) =
      logDifferential (K := ℂ) (transition s u v hu hv) + logDifferential (K := ℂ) (transition s v w hv hw) := by
    rw [← transition_cocycle s u v w hu hv hw,logDifferential_mul]
  change nativeCotangentSplitting s v.1 ⟨v.2,hv⟩ (logDifferential (K := ℂ) (transition s v w hv hw)) -
      nativeCotangentSplitting s u.1 ⟨u.2,hu⟩ (logDifferential (K := ℂ) (transition s u w hu hw)) +
      nativeCotangentSplitting s u.1 ⟨u.2,hu⟩ (logDifferential (K := ℂ) (transition s u v hu hv)) = _
  rw [hα,map_add]
  calc
    _ = nativeCotangentSplitting s v.1 ⟨v.2,hv⟩ (logDifferential (K := ℂ) (transition s v w hv hw)) -
        nativeCotangentSplitting s u.1 ⟨u.2,hu⟩ (logDifferential (K := ℂ) (transition s v w hv hw)) := by abel
    _ = _ := nativeCotangentSplitting_change s u v hu hv _

end CycleQ2LiteralNativeCotangent

end
