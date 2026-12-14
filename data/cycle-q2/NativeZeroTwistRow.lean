import HodgeComputer.Constructions.CechDeRham.Local
import Proposal.KComplexPointwiseEquiv
import Proposal.KComplexOfNatChainMap
import Proposal.NativeModuleCech
import Proposal.GeometricHodgeThreefoldTwist

/-!
# The Čech comparison between zero-forms and the trivial twist

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Degree-zero forms and their actual pullbacks

The original exterior-power equivalence identifies ordinary zero-forms
with their coefficient algebra, naturally for the original deRhamMap.
-/

noncomputable section
namespace CycleQ2DeRhamZeroCarrier

open HodgeComputer.CechDeRham

universe u v
variable {K : Type u} [CommRing K] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]

def coefficientEquiv : deRhamModule K A 0 ≃ₗ[K] A :=
  (exteriorPower.zeroEquiv A (KaehlerDifferential K A)).restrictScalars K

theorem coefficient_pullback (f : A →ₐ[K] B) (ω : deRhamModule K A 0) :
    coefficientEquiv (deRhamMap f 0 ω) = f (coefficientEquiv ω) := by
  change exteriorPower.zeroEquiv B (KaehlerDifferential K B) (deRhamMap f 0 ω) =
    f (exteriorPower.zeroEquiv A (KaehlerDifferential K A) ω)
  have hω : ω ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A 0)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have he : deRhamMap f 0 (exteriorPower.ιMulti A 0 v) =
        exteriorPower.ιMulti B 0 Fin.elim0 := by
      apply Subtype.ext
      change deRhamAlgMap f (ExteriorAlgebra.ιMulti A 0 v) =
        ExteriorAlgebra.ιMulti B 0 Fin.elim0
      simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil, map_one]
    rw [he, exteriorPower.zeroEquiv_ιMulti, exteriorPower.zeroEquiv_ιMulti, map_one]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    rw [deRhamMap_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul, hx]

end CycleQ2DeRhamZeroCarrier
end

/-!
## The degree-zero twist and the actual zero-form Čech row

The original twist frame has transition exponent zero. It therefore
identifies the original ordered twist row with the original relative
zero-form row, preserving the structural coefficient action and every
restriction, including tuples with repeated indices.
-/

noncomputable section
namespace CycleQ2NativeZeroTwistRow

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeThreefoldTwist (twist chartFrame chartFrame_transition cocycle)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2SeedSectionSheafLocal (moduleRes)
open CycleQ2NativeConormalCech
open CycleQ2DeRhamZeroCarrier (coefficientEquiv coefficient_pullback)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

/-- The original zero-twist frame with its actual structural K-linearity. -/
def frameToSec (i : Fin 4) (W : (threefold φ).Opens) (hi : W ≤ coordinateOpen φ i) :
    Γ(twist φ 0,W) ≃ₗ[K] Sec (toBase φ) W where
  toFun x := (secToΓ (toBase φ) W).symm (chartFrame φ 0 i W hi x)
  invFun a := (chartFrame φ 0 i W hi).symm (secToΓ (toBase φ) W a)
  left_inv x := by simp only [RingEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  right_inv a := by simp only [LinearEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
  map_add' x y := by rw [map_add, map_add]
  map_smul' a x := by
    change chartFrame φ 0 i W hi (sectionCoefficients (toBase φ) W a • x) =
      sectionCoefficients (toBase φ) W a * chartFrame φ 0 i W hi x
    rw [map_smul]
    rfl

def toZeroForm (i : Fin 4) (W : (threefold φ).Opens) (hi : W ≤ coordinateOpen φ i) :
    Γ(twist φ 0,W) ≃ₗ[K] deRhamSec (toBase φ) W 0 :=
  (frameToSec φ i W hi).trans coefficientEquiv.symm

@[simp] theorem coefficient_toZeroForm (i : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (x : Γ(twist φ 0,W)) :
    coefficientEquiv (toZeroForm φ i W hi x) = frameToSec φ i W hi x :=
  coefficientEquiv.apply_symm_apply _

theorem toZeroForm_change (i j : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (hj : W ≤ coordinateOpen φ j) (x : Γ(twist φ 0,W)) :
    toZeroForm φ i W hi x = toZeroForm φ j W hj x := by
  apply coefficientEquiv.injective
  rw [coefficient_toZeroForm, coefficient_toZeroForm]
  change chartFrame φ 0 i W hi x = chartFrame φ 0 j W hj x
  rw [chartFrame_transition φ 0 i j W hi hj, zpow_zero, Units.val_one, one_mul]

theorem toZeroForm_restrict (i : Fin 4) {V W : (threefold φ).Opens}
    (hi : V ≤ coordinateOpen φ i) (h : W ≤ V) (x : Γ(twist φ 0,V)) :
    deRhamSecRes (toBase φ) h 0 (toZeroForm φ i V hi x) =
      toZeroForm φ i W (h.trans hi) (moduleRes (twist φ 0) h x) := by
  apply coefficientEquiv.injective
  rw [coefficient_pullback, coefficient_toZeroForm, coefficient_toZeroForm]
  exact (CycleQ2HodgeAtlasLine.coordinate_restrict (cocycle φ 0) i hi h x).symm

abbrev zeroFormComplex := cechCohomComplex (toBase φ) (coordinateOpen φ) 0

def toZeroCochain (q : ℕ) :
    moduleCochains φ (twist φ 0) q →ₗ[K] cechObj (toBase φ) (coordinateOpen φ) 0 q :=
  LinearMap.pi fun α =>
    (toZeroForm φ (α 0) (opensInter (coordinateOpen φ) α)
      (opensInter_le (coordinateOpen φ) α 0)).toLinearMap.comp (LinearMap.proj α)

theorem toZeroCochain_comm (q : ℕ) (c : moduleCochains φ (twist φ 0) q) :
    cechDiff (toBase φ) (coordinateOpen φ) 0 q (toZeroCochain φ q c) =
      toZeroCochain φ (q + 1) (moduleDiff φ (twist φ 0) q c) := by
  funext α
  change (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
      deRhamSecRes (toBase φ) (opensInter_le_face (coordinateOpen φ) α j) 0
        (toZeroForm φ ((α ∘ j.succAbove) 0)
          (opensInter (coordinateOpen φ) (α ∘ j.succAbove))
          (opensInter_le (coordinateOpen φ) (α ∘ j.succAbove) 0)
          (c (α ∘ j.succAbove)))) =
    toZeroForm φ (α 0) (opensInter (coordinateOpen φ) α)
      (opensInter_le (coordinateOpen φ) α 0)
      (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
        moduleRes (twist φ 0) (opensInter_le_face (coordinateOpen φ) α j)
          (c (α ∘ j.succAbove)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  apply congrArg (fun x => (-1 : ℤ)^j.val • x)
  exact (toZeroForm_restrict φ ((α ∘ j.succAbove) 0)
    (opensInter_le (coordinateOpen φ) (α ∘ j.succAbove) 0)
    (opensInter_le_face (coordinateOpen φ) α j) (c (α ∘ j.succAbove))).trans
    (toZeroForm_change φ ((α ∘ j.succAbove) 0) (α 0)
      (opensInter (coordinateOpen φ) α) _ _ _)

def toZeroChain : KChainMap (moduleComplex φ (twist φ 0)) (zeroFormComplex φ) :=
  CycleQ2KComplexOfNatChainMap.ofNat
    (X := moduleCochains φ (twist φ 0))
    (Y := cechObj (toBase φ) (coordinateOpen φ) 0)
    (moduleDiff φ (twist φ 0)) (cechDiff (toBase φ) (coordinateOpen φ) 0)
    ((moduleData φ (twist φ 0)).faceDiff_comp_faceDiff (coordinateOpen φ) 0)
    (cechDiff_comp_cechDiff (toBase φ) (coordinateOpen φ) 0)
    (toZeroCochain φ) (fun q => LinearMap.ext (toZeroCochain_comm φ q))

theorem toZeroChain_bijective (n : ℤ) : Function.Bijective ((toZeroChain φ).f n) := by
  cases n with
  | ofNat q =>
    constructor
    · intro c d he
      funext α
      apply (toZeroForm φ (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0)).injective
      exact congrFun he α
    · intro c
      refine ⟨fun α => (toZeroForm φ (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0)).symm (c α), ?_⟩
      funext α
      exact (toZeroForm φ (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0)).apply_symm_apply (c α)
  | negSucc q =>
    change Function.Bijective (0 : PUnit →ₗ[K] PUnit)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ _⟩⟩

/-- Actual cohomology equivalence induced by the original zero-twist frames. -/
def cohomologyEquiv (n : ℤ) :
    (moduleComplex φ (twist φ 0)).H n ≃ₗ[K] (zeroFormComplex φ).H n :=
  CycleQ2KComplexPointwiseEquiv.cohomologyEquiv (toZeroChain φ) (toZeroChain_bijective φ) n

end CycleQ2NativeZeroTwistRow
end
