import Proposal.SharedNativeConormalFaces
import Proposal.NativeModuleCech
import Proposal.KComplexShortExactConnecting

/-!
# The actual conormal connecting map on shared ordered Čech columns

SOURCE-ONLY: elaboration and independent kernel replay are pending.

The negative twist and Euler-kernel rows use their original sheaf sections
on every ordered tuple and their original restriction maps. The quotient
row is exactly cechObj for ordinary Ω[Sec/K] in form degree one. All three
degreewise exactness assertions use the actual chart localization and the
explicit unit-ideal certificate for its four derivatives. Repeated indices
in an ordered tuple are retained. The concrete generic specialization is
isolated in NativeGenericConormalConnecting.lean.

The resulting δ:H²(Ω¹)→H³(O(-6)) and its exactness concern these actual
K-linear columns. NativeConormalCechInjective.lean proves injectivity by
explicit Laurent primitives and actual Euler section lifts on these rows,
without an additive-sheaf cohomology comparison. The top twist row still
needs its comparison with the native four-face quotient.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeConormalCech

open AlgebraicGeometry CategoryTheory Opposite
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeCotangentEulerSheaf (ambient conormalMap)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_refl moduleRes_comp moduleRes_app)
open CycleQ2SharedNativeConormalFaces

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra
attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

abbrev negativeComplex := moduleComplex φ (twist φ (-6))
abbrev ambientComplex := moduleComplex φ (ambient φ)

/-- Exactly the ordinary degree-one row used by the shared native bicomplex. -/
abbrev oneFormComplex := cechCohomComplex (toBase φ) (coordinateOpen φ) 1

def conormalChain : KChainMap (negativeComplex φ) (ambientComplex φ) :=
  moduleHomChain φ (conormalMap φ)

/-- Every ordered tuple uses one of its actual coordinate anchors. The
face presentation is proved independent of that choice. -/
def toOneCochain (q : ℕ) : moduleCochains φ (ambient φ) q →ₗ[K]
    cechObj (toBase φ) (coordinateOpen φ) 1 q :=
  LinearMap.pi fun α =>
    (nativeToSharedOne φ (α 0) (opensInter (coordinateOpen φ) α)
      (opensInter_le (coordinateOpen φ) α 0)).comp (LinearMap.proj α)

theorem toOneCochain_comm (q : ℕ) (c : moduleCochains φ (ambient φ) q) :
    cechDiff (toBase φ) (coordinateOpen φ) 1 q (toOneCochain φ q c) =
      toOneCochain φ (q + 1) (moduleDiff φ (ambient φ) q c) := by
  funext α
  change (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
      deRhamSecRes (toBase φ) (opensInter_le_face (coordinateOpen φ) α j) 1
        (nativeToSharedOne φ ((α ∘ j.succAbove) 0)
          (opensInter (coordinateOpen φ) (α ∘ j.succAbove))
          (opensInter_le (coordinateOpen φ) (α ∘ j.succAbove) 0)
          (c (α ∘ j.succAbove)))) =
    nativeToSharedOne φ (α 0) (opensInter (coordinateOpen φ) α)
      (opensInter_le (coordinateOpen φ) α 0)
      (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
        moduleRes (ambient φ) (opensInter_le_face (coordinateOpen φ) α j)
          (c (α ∘ j.succAbove)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  apply congrArg (fun x => (-1 : ℤ)^j.val • x)
  exact (nativeToSharedOne_restrict φ ((α ∘ j.succAbove) 0)
    (opensInter_le (coordinateOpen φ) (α ∘ j.succAbove) 0)
    (opensInter_le_face (coordinateOpen φ) α j) (c (α ∘ j.succAbove))).trans
    (nativeToSharedOne_change φ ((α ∘ j.succAbove) 0) (α 0)
      (opensInter (coordinateOpen φ) α) _ _ _)

def toOneChain : KChainMap (ambientComplex φ) (oneFormComplex φ) where
  f n := by
    cases n with
    | ofNat q => exact toOneCochain φ q
    | negSucc _ => exact 0
  comm n := by
    cases n with
    | ofNat q =>
      change (cechDiff (toBase φ) (coordinateOpen φ) 1 q).comp (toOneCochain φ q) =
        (toOneCochain φ (q + 1)).comp (moduleDiff φ (ambient φ) q)
      exact LinearMap.ext (toOneCochain_comm φ q)
    | negSucc q =>
      cases q with
      | zero => exact LinearMap.ext fun _ => (toOneCochain φ 0).map_zero.symm
      | succ _ => exact LinearMap.ext fun _ => rfl

/-- Repeated coordinates in a shared ordered tuple give precisely the
same open as the original nonempty finite coordinate face. -/
theorem tupleOpen_eq_face {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    opensInter (coordinateOpen φ) α = (Finset.univ.image α).inf (coordinateOpen φ) := by
  classical
  apply le_antisymm
  · apply Finset.le_inf
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact opensInter_le (coordinateOpen φ) α j
  · apply le_iInf
    intro j
    exact Finset.inf_le (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

end CycleQ2NativeConormalCech

namespace CycleQ2SmoothConormalCech

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2HodgeCotangentEulerSheaf
  (ambient conormalMap pieceMap conormalMap_ι normalRaw normalComponent)
open CycleQ2SharedNativeConormalFaces (nativeToSharedOne)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2NativeConormalCech

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra
attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

include hg

theorem tuple_presentation {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Function.Injective ((conormalMap φ).app (opensInter (coordinateOpen φ) α)) ∧
      Function.Exact ((conormalMap φ).app (opensInter (coordinateOpen φ) α))
        (nativeToSharedOne φ (α 0) (opensInter (coordinateOpen φ) α)
          (opensInter_le (coordinateOpen φ) α 0)) ∧
      Function.Surjective
        (nativeToSharedOne φ (α 0) (opensInter (coordinateOpen φ) α)
          (opensInter_le (coordinateOpen φ) α 0)) := by
  classical
  rw [tupleOpen_eq_face φ α]
  let S := Finset.univ.image α
  have hα : α 0 ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  exact ⟨CycleQ2NativeRelativeConormalExact.conormal_section_injective φ (α 0)
      (S.inf (coordinateOpen φ)) (Finset.inf_le hα) (hg (α 0)),
    CycleQ2SharedNativeConormalFaces.shared_intersection_exact φ (α 0) S hα,
    CycleQ2SharedNativeConormalFaces.shared_intersection_surjective φ (α 0) S hα⟩

theorem conormalCochain_injective (q : ℕ) :
    Function.Injective (moduleHomCochain φ (conormalMap φ) q) := by
  intro a b hab
  funext α
  exact ((tuple_presentation φ hg) α).1 (congrFun hab α)

theorem toOneCochain_surjective (q : ℕ) : Function.Surjective (toOneCochain φ q) := by
  intro c
  choose b hb using fun α => ((tuple_presentation φ hg) α).2.2 (c α)
  exact ⟨b, funext hb⟩

theorem cochain_exact (q : ℕ) :
    Function.Exact (moduleHomCochain φ (conormalMap φ) q) (toOneCochain φ q) := by
  intro b
  constructor
  · intro hb
    have hpoint (α : Fin (q + 1) → Fin 4) := congrFun hb α
    choose a ha using fun α => (((tuple_presentation φ hg) α).2.1 (b α)).mp (hpoint α)
    exact ⟨a, funext ha⟩
  · rintro ⟨a, rfl⟩
    funext α
    exact (((tuple_presentation φ hg) α).2.1 _).mpr ⟨a α, rfl⟩

theorem conormalChain_injective (n : ℤ) : Function.Injective ((conormalChain φ).f n) := by
  cases n with
  | ofNat q => exact (conormalCochain_injective φ hg) q
  | negSucc q => exact fun _ _ _ => Subsingleton.elim _ _

theorem toOneChain_surjective (n : ℤ) : Function.Surjective ((toOneChain φ).f n) := by
  cases n with
  | ofNat q => exact (toOneCochain_surjective φ hg) q
  | negSucc q => exact fun x => ⟨PUnit.unit, Subsingleton.elim _ _⟩

theorem chain_exact (n : ℤ) :
    Function.Exact ((conormalChain φ).f n) ((toOneChain φ).f n) := by
  cases n with
  | ofNat q => exact (cochain_exact φ hg) q
  | negSucc q =>
    intro x
    exact ⟨fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

/-- The actual conormal connecting map on the shared ordinary one-form
column, for the original explicit chart-gradient unit-ideal certificate. -/
def delta2 : (oneFormComplex φ).H 2 →ₗ[K] (negativeComplex φ).H 3 :=
  CycleQ2KComplexShortExactConnecting.connecting (conormalChain φ) (toOneChain φ)
    (conormalChain_injective φ hg) (toOneChain_surjective φ hg) (chain_exact φ hg)

theorem lift_closed
    (b : moduleCochains φ (ambient φ) 2)
    (a : moduleCochains φ (CycleQ2HodgeThreefoldTwist.twist φ (-6)) 3)
    (ha : moduleHomCochain φ (conormalMap φ) 3 a =
      moduleDiff φ (ambient φ) 2 b) :
    moduleDiff φ (CycleQ2HodgeThreefoldTwist.twist φ (-6)) 3 a = 0 :=
  CycleQ2KComplexShortExactConnecting.lift_closed
    (conormalChain φ) (conormalChain_injective φ hg) b a ha

/-- The connecting image is the original derivative of an actual ambient
lift, divided by the actual injective conormal map, with positive sign. -/
theorem delta2_on_lift
    (c : cechObj (CycleQ2GeometricHodgeThreefold.toBase φ) (coordinateOpen φ) 1 2)
    (hc : cechDiff (CycleQ2GeometricHodgeThreefold.toBase φ) (coordinateOpen φ) 1 2 c = 0)
    (b : moduleCochains φ (ambient φ) 2) (hb : toOneCochain φ 2 b = c)
    (a : moduleCochains φ (CycleQ2HodgeThreefoldTwist.twist φ (-6)) 3)
    (ha : moduleHomCochain φ (conormalMap φ) 3 a =
      moduleDiff φ (ambient φ) 2 b) :
    (delta2 φ hg) ((oneFormComplex φ).mkH 2 c hc) =
      (negativeComplex φ).mkH 3 a ((lift_closed φ hg) b a ha) :=
  CycleQ2KComplexShortExactConnecting.connecting_on_lift
    (conormalChain φ) (toOneChain φ)
    (conormalChain_injective φ hg) (toOneChain_surjective φ hg) (chain_exact φ hg) c hc b hb a ha

theorem delta2_kernel :
    LinearMap.ker (delta2 φ hg) = LinearMap.range ((toOneChain φ).mapH 2) :=
  CycleQ2KComplexShortExactConnecting.connecting_kernel
    (conormalChain φ) (toOneChain φ)
    (conormalChain_injective φ hg) (toOneChain_surjective φ hg) (chain_exact φ hg)

theorem conormal_after_delta2 (x : (oneFormComplex φ).H 2) :
    (conormalChain φ).mapH 3 ((delta2 φ hg) x) = 0 :=
  CycleQ2KComplexShortExactConnecting.inclusion_connecting
    (conormalChain φ) (toOneChain φ)
    (conormalChain_injective φ hg) (toOneChain_surjective φ hg) (chain_exact φ hg) x

/-- Every original gradient multiplication kills the connecting image,
because it is an actual component of the original conormal morphism. -/
theorem gradient_after_delta2 (j : Fin 5) (x : (oneFormComplex φ).H 2) :
    (moduleHomChain φ (normalComponent φ j)).mapH 3 ((delta2 φ hg) x) = 0 := by
  have hm : conormalMap φ ≫ pieceMap φ j = normalComponent φ j := by
    rw [pieceMap, ← Category.assoc, conormalMap_ι, normalRaw, Pi.lift_comp_π]
  rw [← hm, moduleHomChain_comp, KChainMap.mapH_comp]
  change (moduleHomChain φ (pieceMap φ j)).mapH 3
    ((conormalChain φ).mapH 3 ((delta2 φ hg) x)) = 0
  rw [(conormal_after_delta2 φ hg), map_zero]

end CycleQ2SmoothConormalCech

#print axioms CycleQ2SmoothConormalCech.delta2
#print axioms CycleQ2SmoothConormalCech.delta2_on_lift
#print axioms CycleQ2SmoothConormalCech.delta2_kernel
#print axioms CycleQ2SmoothConormalCech.gradient_after_delta2
