import Proposal.NativeCanonicalTopFaces
import Proposal.NativeCanonicalTwoCech
import Proposal.NativeZeroTwistRow
import Proposal.NativeModuleGlobalSections

/-!
# The original top-form Cech column is the original zero-twist row

The isomorphism multiplies by the original oriented residue on each
coordinate face. The original restriction maps, repeated tuples, and
alternating differential are retained. Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeCanonicalTopCech

open AlgebraicGeometry CategoryTheory Opposite
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2NativeRelativeConormalExact (chartAlgebra)
open CycleQ2NativeCanonicalTopFaces (sharedEquiv sharedEquiv_restrict_change)
open CycleQ2NativeCanonicalTwoCech (tupleSubmonoid tuple_localization)
open CycleQ2NativeZeroTwistRow (frameToSec toZeroForm_change toZeroForm_restrict)
open CycleQ2DeRhamZeroCarrier (coefficientEquiv coefficient_pullback)
open CycleQ2NativeConormalCech
open CycleQ2SeedSectionSheafLocal (moduleRes)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra
attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)

theorem frameToSec_restrict_change (i : Fin 4)
    {V W : (threefold φ).Opens} (hi : V ≤ coordinateOpen φ i) (hW : W ≤ V)
    (j : Fin 4) (hj : W ≤ coordinateOpen φ j) (v : Γ(twist φ 0,V)) :
    secRes (toBase φ) hW (frameToSec φ i V hi v) =
      frameToSec φ j W hj (moduleRes (twist φ 0) hW v) := by
  have he := congrArg (coefficientEquiv (K := K) (A := Sec (toBase φ) W))
    ((toZeroForm_restrict φ i hi hW v).trans
      (toZeroForm_change φ i j W (hW.trans hi) hj
        (moduleRes (twist φ 0) hW v)))
  simpa only [coefficient_pullback, CycleQ2NativeZeroTwistRow.coefficient_toZeroForm] using he

/-- Actual multiplication by the canonical residue on one localized face. -/
def toTopForm (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i)
    (T : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hT : letI := chartAlgebra φ i V hi; IsLocalization T Γ(threefold φ,V)) :
    Γ(twist φ 0,V) ≃ₗ[K] deRhamSec (toBase φ) V 3 :=
  (frameToSec φ i V hi).trans (sharedEquiv φ hg i V hi T hT)

def tupleToTop {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Γ(twist φ 0,opensInter (coordinateOpen φ) α) ≃ₗ[K]
      deRhamSec (toBase φ) (opensInter (coordinateOpen φ) α) 3 :=
  toTopForm φ hg (α 0) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α)

theorem tupleToTop_face {q : ℕ} (α : Fin (q + 2) → Fin 4) (j : Fin (q + 2))
    (v : Γ(twist φ 0,opensInter (coordinateOpen φ) (α ∘ j.succAbove))) :
    deRhamSecRes (toBase φ) (opensInter_le_face (coordinateOpen φ) α j) 3
        (tupleToTop φ hg (α ∘ j.succAbove) v) =
      tupleToTop φ hg α
        (moduleRes (twist φ 0) (opensInter_le_face (coordinateOpen φ) α j) v) := by
  have he := sharedEquiv_restrict_change φ hg ((α ∘ j.succAbove) 0)
    (opensInter (coordinateOpen φ) (α ∘ j.succAbove))
    (opensInter_le (coordinateOpen φ) (α ∘ j.succAbove) 0)
    (tupleSubmonoid φ (α ∘ j.succAbove)) (tuple_localization φ (α ∘ j.succAbove))
    (opensInter_le_face (coordinateOpen φ) α j) (α 0)
    (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α)
    (frameToSec φ ((α ∘ j.succAbove) 0)
      (opensInter (coordinateOpen φ) (α ∘ j.succAbove))
      (opensInter_le (coordinateOpen φ) (α ∘ j.succAbove) 0) v)
  exact he.trans (congrArg (sharedEquiv φ hg (α 0) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0) (tupleSubmonoid φ α) (tuple_localization φ α))
      (frameToSec_restrict_change φ ((α ∘ j.succAbove) 0)
        (opensInter_le (coordinateOpen φ) (α ∘ j.succAbove) 0)
        (opensInter_le_face (coordinateOpen φ) α j) (α 0)
        (opensInter_le (coordinateOpen φ) α 0) v))

abbrev topFormComplex := cechCohomComplex (toBase φ) (coordinateOpen φ) 3

def toTopCochain (q : ℕ) :
    moduleCochains φ (twist φ 0) q →ₗ[K] cechObj (toBase φ) (coordinateOpen φ) 3 q :=
  LinearMap.pi fun α => (tupleToTop φ hg α).toLinearMap.comp (LinearMap.proj α)

theorem toTopCochain_comm (q : ℕ) (c : moduleCochains φ (twist φ 0) q) :
    cechDiff (toBase φ) (coordinateOpen φ) 3 q (toTopCochain φ hg q c) =
      toTopCochain φ hg (q + 1) (moduleDiff φ (twist φ 0) q c) := by
  funext α
  change (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
    deRhamSecRes (toBase φ) (opensInter_le_face (coordinateOpen φ) α j) 3
      (tupleToTop φ hg (α ∘ j.succAbove) (c (α ∘ j.succAbove)))) =
    tupleToTop φ hg α (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
      moduleRes (twist φ 0) (opensInter_le_face (coordinateOpen φ) α j)
        (c (α ∘ j.succAbove)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg (fun x => (-1 : ℤ)^j.val • x) (tupleToTop_face φ hg α j _)

def toTopChain : KChainMap (moduleComplex φ (twist φ 0)) (topFormComplex φ) :=
  CycleQ2KComplexOfNatChainMap.ofNat
    (X := moduleCochains φ (twist φ 0))
    (Y := cechObj (toBase φ) (coordinateOpen φ) 3)
    (moduleDiff φ (twist φ 0)) (cechDiff (toBase φ) (coordinateOpen φ) 3)
    ((moduleData φ (twist φ 0)).faceDiff_comp_faceDiff (coordinateOpen φ) 0)
    (cechDiff_comp_cechDiff (toBase φ) (coordinateOpen φ) 3)
    (toTopCochain φ hg) (fun q => LinearMap.ext (toTopCochain_comm φ hg q))

theorem toTopChain_bijective (n : ℤ) : Function.Bijective ((toTopChain φ hg).f n) := by
  cases n with
  | ofNat q =>
    constructor
    · intro c d he
      funext α
      exact (tupleToTop φ hg α).injective (congrFun he α)
    · intro c
      refine ⟨fun α => (tupleToTop φ hg α).symm (c α), ?_⟩
      funext α
      exact (tupleToTop φ hg α).apply_symm_apply (c α)
  | negSucc q =>
    change Function.Bijective (0 : PUnit →ₗ[K] PUnit)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ _⟩⟩

def cohomologyEquiv (n : ℤ) :
    (moduleComplex φ (twist φ 0)).H n ≃ₗ[K] (topFormComplex φ).H n :=
  CycleQ2KComplexPointwiseEquiv.cohomologyEquiv (toTopChain φ hg)
    (toTopChain_bijective φ hg) n

end CycleQ2NativeCanonicalTopCech

#print axioms CycleQ2NativeCanonicalTopCech.toTopChain
#print axioms CycleQ2NativeCanonicalTopCech.cohomologyEquiv
