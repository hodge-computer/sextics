import Proposal.NativeSixTwistAction
import Proposal.NativeModuleCech
import Proposal.KComplexOfNatChainMap

/-!
# The original cyclic pullback on every ordered twist row

The finite-face pullback is transported to the identical open represented
by each ordered tuple, including repeated indices. Its proven independence
of anchor handles deletion of the first tuple entry. All maps use the
original structural coefficient field and original module restrictions.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeTwistCechAction

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2SeedSectionSheafLocal (moduleRes)
open CycleQ2NativeConormalCech
open CycleQ2NativeSixTwistAction (Face twistPull twistPull_smul twistPull_restrict facePull_coefficient)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] (φ : CoeffRing →+* K) (z : K) (hz : z ^ 3 = 1)

/-- Coefficient-linearity follows from the actual base-preserving scheme map. -/
def faceLinear (n : ℤ) (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S) :
    Module.End K Γ(twist φ n,Face φ S) where
  toFun := twistPull φ z hz n S i hi
  map_add' := (twistPull φ z hz n S i hi).map_add
  map_smul' a s := by
    change twistPull φ z hz n S i hi (sectionCoefficients (toBase φ) (Face φ S) a • s) =
      sectionCoefficients (toBase φ) (Face φ S) a • twistPull φ z hz n S i hi s
    rw [twistPull_smul]
    exact congrArg (fun c : Γ(threefold φ,Face φ S) => c • twistPull φ z hz n S i hi s)
      (facePull_coefficient φ z hz S a)

/-- Transport along equality of the actual opens; no section carrier is replaced. -/
def transported (n : ℤ) (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (W : (threefold φ).Opens) (e : W = Face φ S) : Module.End K Γ(twist φ n,W) := by
  subst W
  exact faceLinear φ z hz n S i hi

theorem transported_restrict (n : ℤ) (S T : Finset (Fin 4)) (hST : S ⊆ T)
    (i j : Fin 4) (hi : i ∈ S) (hj : j ∈ T)
    (V W : (threefold φ).Opens) (eV : V = Face φ S) (eW : W = Face φ T)
    (h : W ≤ V) (s : Γ(twist φ n,V)) :
    moduleRes (twist φ n) h (transported φ z hz n S i hi V eV s) =
      transported φ z hz n T j hj W eW (moduleRes (twist φ n) h s) := by
  subst V
  subst W
  exact twistPull_restrict φ z hz n S T hST i j hi hj s

def tupleSet {q : ℕ} (α : Fin (q + 1) → Fin 4) : Finset (Fin 4) := Finset.univ.image α

theorem tupleSet_first {q : ℕ} (α : Fin (q + 1) → Fin 4) : α 0 ∈ tupleSet α :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩

theorem tupleOpen_eq_face {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    opensInter (coordinateOpen φ) α = Face φ (tupleSet α) := by
  apply le_antisymm
  · apply Finset.le_inf
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact opensInter_le (coordinateOpen φ) α j
  · apply le_iInf
    intro j
    exact Finset.inf_le (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

theorem tupleSet_face {q : ℕ} (α : Fin (q + 2) → Fin 4) (j : Fin (q + 2)) :
    tupleSet (α ∘ j.succAbove) ⊆ tupleSet α := by
  intro i hi
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_image.mpr ⟨j.succAbove k, Finset.mem_univ _, rfl⟩

def tupleLinear (n : ℤ) {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Module.End K Γ(twist φ n,opensInter (coordinateOpen φ) α) :=
  transported φ z hz n (tupleSet α) (α 0) (tupleSet_first α)
    (opensInter (coordinateOpen φ) α) (tupleOpen_eq_face φ α)

theorem tupleLinear_face (n : ℤ) {q : ℕ} (α : Fin (q + 2) → Fin 4) (j : Fin (q + 2))
    (s : Γ(twist φ n,opensInter (coordinateOpen φ) (α ∘ j.succAbove))) :
    moduleRes (twist φ n) (opensInter_le_face (coordinateOpen φ) α j)
        (tupleLinear φ z hz n (α ∘ j.succAbove) s) =
      tupleLinear φ z hz n α
        (moduleRes (twist φ n) (opensInter_le_face (coordinateOpen φ) α j) s) :=
  transported_restrict φ z hz n (tupleSet (α ∘ j.succAbove)) (tupleSet α)
    (tupleSet_face α j) ((α ∘ j.succAbove) 0) (α 0)
    (tupleSet_first (α ∘ j.succAbove)) (tupleSet_first α)
    (opensInter (coordinateOpen φ) (α ∘ j.succAbove)) (opensInter (coordinateOpen φ) α)
    (tupleOpen_eq_face φ (α ∘ j.succAbove)) (tupleOpen_eq_face φ α)
    (opensInter_le_face (coordinateOpen φ) α j) s

def twistCochain (n : ℤ) (q : ℕ) : Module.End K (moduleCochains φ (twist φ n) q) :=
  LinearMap.pi fun α => (tupleLinear φ z hz n α).comp (LinearMap.proj α)

theorem twistCochain_comm (n : ℤ) (q : ℕ) (c : moduleCochains φ (twist φ n) q) :
    moduleDiff φ (twist φ n) q (twistCochain φ z hz n q c) =
      twistCochain φ z hz n (q + 1) (moduleDiff φ (twist φ n) q c) := by
  funext α
  change (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
      moduleRes (twist φ n) (opensInter_le_face (coordinateOpen φ) α j)
        (tupleLinear φ z hz n (α ∘ j.succAbove) (c (α ∘ j.succAbove)))) =
    tupleLinear φ z hz n α
      (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
        moduleRes (twist φ n) (opensInter_le_face (coordinateOpen φ) α j)
          (c (α ∘ j.succAbove)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg (fun v => (-1 : ℤ)^j.val • v)
    (tupleLinear_face φ z hz n α j (c (α ∘ j.succAbove)))

/-- The actual all-degree twist action on the original ordered module complex. -/
def twistChain (n : ℤ) : KChainMap (moduleComplex φ (twist φ n)) (moduleComplex φ (twist φ n)) :=
  CycleQ2KComplexOfNatChainMap.ofNat
    (moduleDiff φ (twist φ n)) (moduleDiff φ (twist φ n))
    ((moduleData φ (twist φ n)).faceDiff_comp_faceDiff (coordinateOpen φ) 0)
    ((moduleData φ (twist φ n)).faceDiff_comp_faceDiff (coordinateOpen φ) 0)
    (twistCochain φ z hz n) (fun q => LinearMap.ext (twistCochain_comm φ z hz n q))

@[simp] theorem twistChain_ofNat (n : ℤ) (q : ℕ) :
    (twistChain φ z hz n).f (Int.ofNat q) = twistCochain φ z hz n q := rfl

theorem transported_multiply_eigen (n : ℕ) (p : MvPolynomial (Fin 5) K)
    (hp : p.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight n)
    (c : K) (hc : CycleQ2SeedCyclicAction.polynomialAction z p = MvPolynomial.C c * p)
    (k m : ℤ) (hm : (n : ℤ) + k = m)
    (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (W : (threefold φ).Opens) (e : W = Face φ S) (s : Γ(twist φ k,W)) :
    transported φ z hz m S i hi W e
        ((CycleQ2HodgeThreefoldTwist.multiply φ (CycleQ2GeometricHodgeThreefold.quotient φ p)
          (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) k m hm).app W s) =
      c • (CycleQ2HodgeThreefoldTwist.multiply φ (CycleQ2GeometricHodgeThreefold.quotient φ p)
          (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) k m hm).app W
            (transported φ z hz k S i hi W e s) := by
  subst W
  exact CycleQ2NativeSixTwistAction.twistPull_multiply_eigen φ z hz n p hp c hc
    k m hm S i hi s

/-- The polynomial multiplication square on the actual ordered tuple. -/
theorem tupleLinear_multiply_eigen (n : ℕ) (p : MvPolynomial (Fin 5) K)
    (hp : p.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight n)
    (c : K) (hc : CycleQ2SeedCyclicAction.polynomialAction z p = MvPolynomial.C c * p)
    (k m : ℤ) (hm : (n : ℤ) + k = m) {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (s : Γ(twist φ k,opensInter (coordinateOpen φ) α)) :
    tupleLinear φ z hz m α
        ((CycleQ2HodgeThreefoldTwist.multiply φ (CycleQ2GeometricHodgeThreefold.quotient φ p)
          (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) k m hm).app
            (opensInter (coordinateOpen φ) α) s) =
      c • (CycleQ2HodgeThreefoldTwist.multiply φ (CycleQ2GeometricHodgeThreefold.quotient φ p)
          (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) k m hm).app
            (opensInter (coordinateOpen φ) α) (tupleLinear φ z hz k α s) :=
  transported_multiply_eigen φ z hz n p hp c hc k m hm
    (tupleSet α) (α 0) (tupleSet_first α) (opensInter (coordinateOpen φ) α)
    (tupleOpen_eq_face φ α) s

end CycleQ2NativeTwistCechAction

#print axioms CycleQ2NativeTwistCechAction.faceLinear
#print axioms CycleQ2NativeTwistCechAction.twistCochain_comm
#print axioms CycleQ2NativeTwistCechAction.twistChain
#print axioms CycleQ2NativeTwistCechAction.tupleLinear_multiply_eigen
