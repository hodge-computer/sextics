import Proposal.NativePositiveNormalExact
import Proposal.NativeTwistCechVanishing
import Proposal.KComplexNormalConnecting

/-!
# The actual positive normal connecting map on ordered native module rows

SOURCE-ONLY: elaboration and independent kernel replay are pending.

The original normal map and its original categorical kernel give the
pointwise exact sequence. The affine gradient identity supplies the actual
section lifts. Laurent primitives of the five positive twists prove that
the resulting H⁰(O(6))→H¹(kernel normalMap) is surjective. Its kernel is the
image of the original normal morphism on H⁰. Identification with the
polynomial Jacobian quotient and with the ordinary Ω² row remains separate.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativePositiveNormalConnecting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeEulerSheaf (pieces raw normalMap)
open CycleQ2SeedSectionSheafLimits
open CycleQ2NativeConormalCech
open CycleQ2NativePositiveNormalExact (normalKernel normal_section_surjective)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

abbrev normalComplex := moduleComplex φ (normalKernel φ)
abbrev rawComplex := moduleComplex φ (raw φ)
abbrev positiveComplex := moduleComplex φ (twist φ 6)

def inclusionChain : KChainMap (normalComplex φ) (rawComplex φ) :=
  moduleHomChain φ (kernel.ι (normalMap φ))

def normalChain : KChainMap (rawComplex φ) (positiveComplex φ) :=
  moduleHomChain φ (normalMap φ)

theorem inclusionCochain_injective (q : ℕ) :
    Function.Injective (moduleHomCochain φ (kernel.ι (normalMap φ)) q) := by
  intro a b hab
  funext α
  apply (sectionKernelEquiv (normalMap φ) (opensInter (coordinateOpen φ) α)).injective
  apply Subtype.ext
  exact (sectionKernelEquiv_val (normalMap φ) (opensInter (coordinateOpen φ) α) (a α)).trans
    ((congrFun hab α).trans
      (sectionKernelEquiv_val (normalMap φ) (opensInter (coordinateOpen φ) α) (b α)).symm)

theorem cochain_exact (q : ℕ) :
    Function.Exact (moduleHomCochain φ (kernel.ι (normalMap φ)) q)
      (moduleHomCochain φ (normalMap φ) q) := by
  intro b
  constructor
  · intro hb
    let a : moduleCochains φ (normalKernel φ) q := fun α =>
      (sectionKernelEquiv (normalMap φ) (opensInter (coordinateOpen φ) α)).symm
        ⟨b α, congrFun hb α⟩
    refine ⟨a, ?_⟩
    funext α
    exact sectionKernelEquiv_symm_val (normalMap φ)
      (opensInter (coordinateOpen φ) α) ⟨b α, congrFun hb α⟩
  · rintro ⟨a, rfl⟩
    funext α
    change (kernel.ι (normalMap φ) ≫ normalMap φ).app
      (opensInter (coordinateOpen φ) α) (a α) = 0
    rw [kernel.condition]
    rfl

theorem inclusionChain_injective (n : ℤ) : Function.Injective ((inclusionChain φ).f n) := by
  cases n with
  | ofNat q => exact inclusionCochain_injective φ q
  | negSucc q =>
    change Function.Injective (0 : PUnit →ₗ[K] PUnit)
    exact fun _ _ _ => Subsingleton.elim _ _

theorem chain_exact (n : ℤ) :
    Function.Exact ((inclusionChain φ).f n) ((normalChain φ).f n) := by
  cases n with
  | ofNat q => exact cochain_exact φ q
  | negSucc q =>
    change Function.Exact (0 : PUnit →ₗ[K] PUnit) (0 : PUnit →ₗ[K] PUnit)
    intro x
    exact ⟨fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

variable (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

include hg in
theorem normalCochain_surjective (q : ℕ) :
    Function.Surjective (moduleHomCochain φ (normalMap φ) q) := by
  intro c
  change (α : Fin (q + 1) → Fin 4) → Γ(twist φ 6,opensInter (coordinateOpen φ) α) at c
  have hs (α : Fin (q + 1) → Fin 4) :
      ∃ b : Γ(raw φ,opensInter (coordinateOpen φ) α),
        (normalMap φ).app (opensInter (coordinateOpen φ) α) b = c α :=
    normal_section_surjective φ (α 0) (opensInter (coordinateOpen φ) α)
      (opensInter_le (coordinateOpen φ) α 0) (hg (α 0)) (c α)
  choose b hb using hs
  refine ⟨b, ?_⟩
  funext α
  exact hb α

include hg in
theorem normalChain_surjective (n : ℤ) : Function.Surjective ((normalChain φ).f n) := by
  cases n with
  | ofNat q => exact normalCochain_surjective φ hg q
  | negSucc q =>
    change Function.Surjective (0 : PUnit →ₗ[K] PUnit)
    exact fun x => ⟨PUnit.unit, Subsingleton.elim _ _⟩

def delta0 : (positiveComplex φ).H 0 →ₗ[K] (normalComplex φ).H 1 :=
  CycleQ2KComplexNormalConnecting.connecting (inclusionChain φ) (normalChain φ)
    (inclusionChain_injective φ) (normalChain_surjective φ hg) (chain_exact φ)

theorem delta0_kernel :
    LinearMap.ker (delta0 φ hg) = LinearMap.range ((normalChain φ).mapH 0) :=
  CycleQ2KComplexNormalConnecting.connecting_kernel (inclusionChain φ) (normalChain φ)
    (inclusionChain_injective φ) (normalChain_surjective φ hg) (chain_exact φ)

theorem delta0_normal_image (x : (rawComplex φ).H 0) :
    delta0 φ hg ((normalChain φ).mapH 0 x) = 0 := by
  change (normalChain φ).mapH 0 x ∈ LinearMap.ker (delta0 φ hg)
  rw [delta0_kernel]
  exact ⟨x,rfl⟩

variable (h : IsUnit (φ vertexCoefficient))

include h in
/-- The published Laurent primitives apply to all five positive twists in
this exact original positive Euler row. -/
theorem raw_one_primitive (c : moduleCochains φ (raw φ) 1)
    (hc : moduleDiff φ (raw φ) 1 c = 0) :
    ∃ b : moduleCochains φ (raw φ) 0, moduleDiff φ (raw φ) 0 b = c := by
  let cj (j : Fin 5) := moduleHomCochain φ (Pi.π (pieces φ) j) 1 c
  have hcj (j : Fin 5) : moduleDiff φ (pieces φ j) 1 (cj j) = 0 := by
    change moduleDiff φ (pieces φ j) 1
      (moduleHomCochain φ (Pi.π (pieces φ) j) 1 c) = 0
    rw [moduleHomCochain_comm, hc, map_zero]
  choose b hb using fun j : Fin 5 =>
    CycleQ2NativeTwistCechVanishing.one_primitive φ h
      (CycleQ2GeometricIncidenceProj.geometricWeight j : ℤ) (cj j) (hcj j)
  let B : moduleCochains φ (raw φ) 0 := fun α =>
    (sectionProductEquiv (pieces φ) (opensInter (coordinateOpen φ) α)).symm
      (fun j => b j α)
  have hB (j : Fin 5) : moduleHomCochain φ (Pi.π (pieces φ) j) 0 B = b j := by
    funext α
    exact sectionProductEquiv_symm_apply (pieces φ)
      (opensInter (coordinateOpen φ) α) (fun j => b j α) j
  refine ⟨B, ?_⟩
  funext α
  apply (sectionProductEquiv (pieces φ) (opensInter (coordinateOpen φ) α)).injective
  funext j
  have he := moduleHomCochain_comm φ (Pi.π (pieces φ) j) 0 B
  have hp := (congrArg (moduleDiff φ (pieces φ j) 0) (hB j)).trans (hb j)
  have hpoint := congrFun (he.symm.trans hp) α
  exact (sectionProductEquiv_apply (pieces φ) (opensInter (coordinateOpen φ) α)
    (moduleDiff φ (raw φ) 0 B α) j).trans
      (hpoint.trans (sectionProductEquiv_apply (pieces φ)
        (opensInter (coordinateOpen φ) α) (c α) j).symm)

include h in
theorem raw_hOne : Subsingleton ((rawComplex φ).H 1) := by
  apply subsingleton_of_forall_eq 0
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : moduleDiff φ (raw φ) 1 c.val = 0 := c.property
    change (rawComplex φ).mkH 1 c.val hc = 0
    obtain ⟨b,hb⟩ := raw_one_primitive φ h c.val hc
    exact ((rawComplex φ).mkH_eq_zero_iff 1 c.val hc).mpr
      (((rawComplex φ).mem_boundaries_succ_iff 0 c.val).mpr ⟨b,hb⟩)

include h in
/-- Every actual normal-kernel H¹ class is the boundary of an actual
compatible zero-cochain in O(6). -/
theorem delta0_surjective : Function.Surjective (delta0 φ hg) := by
  letI := raw_hOne φ h
  exact CycleQ2KComplexNormalConnecting.connecting_surjective
    (inclusionChain φ) (normalChain φ)
    (inclusionChain_injective φ) (normalChain_surjective φ hg) (chain_exact φ)

end CycleQ2NativePositiveNormalConnecting

#print axioms CycleQ2NativePositiveNormalConnecting.delta0
#print axioms CycleQ2NativePositiveNormalConnecting.delta0_kernel
#print axioms CycleQ2NativePositiveNormalConnecting.delta0_surjective
