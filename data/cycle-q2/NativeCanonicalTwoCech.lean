import Proposal.NativeCanonicalContractionFaces
import Proposal.NativeRelativeConormalFaces
import Proposal.NativeRelativeCarrier
import Proposal.NativeModuleCech
import Proposal.KComplexOfNatChainMap

/-!
# The actual positive normal quotient on the ordered ordinary two-form column

SOURCE-ONLY: elaboration and independent kernel replay are pending.

Every ordered tuple is an actual principal face of its first coordinate
chart, including tuples with repeated indices. The localization certificate
is proved from the original principal-open chart map. Contraction is then
transported through the original section-ring equivalence to deRhamSec in
degree two. The arbitrary-anchor restriction theorem proves commutation with
the original alternating Čech differential, including deletion of the first
vertex. Degreewise surjectivity and radial exactness concern these actual
ordered rows; no cohomology comparison or equivariance premise is introduced.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeCanonicalTwoCech

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeComputer.CechDeRham
open scoped KaehlerDifferential
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeEulerSheaf (normalMap)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeTwistLocalization (inverted)
open CycleQ2NativeRelativeConormalExact
  (chartAlgebra functions principal_localization)
open CycleQ2NativeRelativeConormalFaces (faceFunction principal_face)
open CycleQ2NativePositiveNormalExact
  (normalKernel radialToKernel radialToKernel_inclusion radial_section_injective)
open CycleQ2NativeCanonicalContractionFaces (toTwo toTwo_surjective toTwo_exact)
open CycleQ2NativeRelativeCarrier (lift liftEquiv lift_restrict)
open CycleQ2NativeConormalCech
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2SeedSectionSheafLocal (moduleRes)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra
attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

/-- Repeated indices retain their actual open: the ordered intersection is
the intersection over the finite image of the tuple. -/
theorem tupleOpen_eq_face {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    opensInter (coordinateOpen φ) α =
      (Finset.univ.image α).inf (coordinateOpen φ) := by
  classical
  apply le_antisymm
  · apply Finset.le_inf
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact opensInter_le (coordinateOpen φ) α j
  · apply le_iInf
    intro j
    exact Finset.inf_le (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

/-- The actual principal denominator for a finite coordinate face, pulled
back through the original affine coordinate-ring equivalence. -/
def faceSubmonoid (i : Fin 4) (S : Finset (Fin 4)) :
    Submonoid (CycleQ2HodgeEuler.chart φ i) :=
  Submonoid.powers ((functions φ i).symm
    (faceFunction φ i (inverted i S)))

private theorem localization_open_transport (i : Fin 4)
    (V W : (threefold φ).Opens) (e : V = W)
    (hV : V ≤ coordinateOpen φ i) (hW : W ≤ coordinateOpen φ i)
    (T : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hx : letI := chartAlgebra φ i V hV; IsLocalization T Γ(threefold φ,V)) :
    letI := chartAlgebra φ i W hW; IsLocalization T Γ(threefold φ,W) := by
  subst W
  exact hx

/-- No localization premise remains on an actual nonempty finite face. -/
theorem face_localization (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S) :
    letI := chartAlgebra φ i (S.inf (coordinateOpen φ)) (Finset.inf_le hi)
    IsLocalization (faceSubmonoid φ i S) Γ(threefold φ,S.inf (coordinateOpen φ)) := by
  exact localization_open_transport φ i _ _
    ((principal_face φ i (inverted i S)).trans
      (CycleQ2HodgeTwistFaces.face_inf φ i S hi))
    (CycleQ2NativeRelativeConormalExact.principal_le φ i
      (faceFunction φ i (inverted i S))) (Finset.inf_le hi) _
    (principal_localization φ i (faceFunction φ i (inverted i S)))

def tupleSubmonoid {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Submonoid (CycleQ2HodgeEuler.chart φ (α 0)) :=
  faceSubmonoid φ (α 0) (Finset.univ.image α)

/-- The chosen anchor of every ordered tuple has its proved original
localization certificate. Repetitions require no separate hypothesis. -/
theorem tuple_localization {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    letI := chartAlgebra φ (α 0) (opensInter (coordinateOpen φ) α)
      (opensInter_le (coordinateOpen φ) α 0)
    IsLocalization (tupleSubmonoid φ α) Γ(threefold φ,opensInter (coordinateOpen φ) α) := by
  classical
  have hα : α 0 ∈ Finset.univ.image α :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  exact localization_open_transport φ (α 0) _ _ (tupleOpen_eq_face φ α).symm
    (Finset.inf_le hα) (opensInter_le (coordinateOpen φ) α 0) _
    (face_localization φ (α 0) (Finset.univ.image α) hα)

variable (hg : ∀ i : Fin 4,
    Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)

variable (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i)
    (T : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hT : letI := chartAlgebra φ i V hi; IsLocalization T Γ(threefold φ,V))

/-- The contraction is linear for the genuine structural coefficient-field
action on the original normal-kernel section module. -/
def twoKLinear : Γ(normalKernel φ,V) →ₗ[K]
    deRhamModule K Γ(threefold φ,V) 2 where
  toFun := toTwo φ hg i V hi T hT
  map_add' := (toTwo φ hg i V hi T hT).map_add
  map_smul' a v := by
    change toTwo φ hg i V hi T hT (sectionCoefficients (toBase φ) V a • v) =
      a • toTwo φ hg i V hi T hT v
    rw [(toTwo φ hg i V hi T hT).map_smul]
    exact IsScalarTower.algebraMap_smul Γ(threefold φ,V) a
      (toTwo φ hg i V hi T hT v)

/-- The target is exactly the degree-two carrier of the shared ordinary
Čech–de Rham complex, using the inverse of its original secToΓ map. -/
def sharedToTwo : Γ(normalKernel φ,V) →ₗ[K] deRhamSec (toBase φ) V 2 :=
  (liftEquiv (toBase φ) 2 V).symm.toLinearMap.comp
    (twoKLinear φ hg i V hi T hT)

theorem lift_sharedToTwo (v : Γ(normalKernel φ,V)) :
    lift (toBase φ) 2 V (sharedToTwo φ hg i V hi T hT v) =
      toTwo φ hg i V hi T hT v :=
  (liftEquiv (toBase φ) 2 V).apply_symm_apply _

theorem sharedToTwo_surjective : Function.Surjective (sharedToTwo φ hg i V hi T hT) :=
  (liftEquiv (toBase φ) 2 V).symm.surjective.comp
    (toTwo_surjective φ hg i V hi T hT)

theorem sharedToTwo_exact :
    Function.Exact ((radialToKernel φ).app V) (sharedToTwo φ hg i V hi T hT) := by
  intro v
  change (liftEquiv (toBase φ) 2 V).symm (toTwo φ hg i V hi T hT v) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  exact toTwo_exact φ hg i V hi T hT v

/-- The shared carrier transport retains arbitrary-anchor face restriction,
with only the already proved source and target localization certificates. -/
theorem sharedToTwo_restrict_change {W : (threefold φ).Opens} (hW : W ≤ V)
    (j : Fin 4) (hj : W ≤ coordinateOpen φ j)
    (U : Submonoid (CycleQ2HodgeEuler.chart φ j))
    (hU : letI := chartAlgebra φ j W hj; IsLocalization U Γ(threefold φ,W))
    (v : Γ(normalKernel φ,V)) :
    deRhamSecRes (toBase φ) hW 2 (sharedToTwo φ hg i V hi T hT v) =
      sharedToTwo φ hg j W hj U hU (moduleRes (normalKernel φ) hW v) := by
  apply (liftEquiv (toBase φ) 2 W).injective
  change lift (toBase φ) 2 W
      (deRhamSecRes (toBase φ) hW 2 (sharedToTwo φ hg i V hi T hT v)) =
    lift (toBase φ) 2 W
      (sharedToTwo φ hg j W hj U hU (moduleRes (normalKernel φ) hW v))
  rw [← lift_restrict, lift_sharedToTwo, lift_sharedToTwo]
  exact CycleQ2NativeCanonicalContractionFaces.toTwo_restrict_change
    φ hg i V hi T hT hW j hj U hU v

/-- The actual ordered face map has no localization premise. -/
def tupleToTwo {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Γ(normalKernel φ,opensInter (coordinateOpen φ) α) →ₗ[K]
      deRhamSec (toBase φ) (opensInter (coordinateOpen φ) α) 2 :=
  sharedToTwo φ hg (α 0) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α)

theorem tupleToTwo_surjective {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Function.Surjective (tupleToTwo φ hg α) :=
  sharedToTwo_surjective φ hg (α 0) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α)

theorem tupleToTwo_exact {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Function.Exact ((radialToKernel φ).app (opensInter (coordinateOpen φ) α))
      (tupleToTwo φ hg α) :=
  sharedToTwo_exact φ hg (α 0) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α)

/-- Each face deletion uses the actual restriction even when the first
vertex, and therefore the selected anchor, changes. -/
theorem tupleToTwo_face {q : ℕ} (α : Fin (q + 2) → Fin 4) (j : Fin (q + 2))
    (v : Γ(normalKernel φ,opensInter (coordinateOpen φ) (α ∘ j.succAbove))) :
    deRhamSecRes (toBase φ) (opensInter_le_face (coordinateOpen φ) α j) 2
        (tupleToTwo φ hg (α ∘ j.succAbove) v) =
      tupleToTwo φ hg α
        (moduleRes (normalKernel φ) (opensInter_le_face (coordinateOpen φ) α j) v) :=
  sharedToTwo_restrict_change φ hg ((α ∘ j.succAbove) 0)
    (opensInter (coordinateOpen φ) (α ∘ j.succAbove))
    (opensInter_le (coordinateOpen φ) (α ∘ j.succAbove) 0)
    (tupleSubmonoid φ (α ∘ j.succAbove)) (tuple_localization φ (α ∘ j.succAbove))
    (opensInter_le_face (coordinateOpen φ) α j) (α 0)
    (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α) v

abbrev radialComplex := moduleComplex φ (twist φ 0)
abbrev normalComplex := moduleComplex φ (normalKernel φ)

/-- Precisely the original ordinary two-form column. -/
abbrev twoFormComplex := cechCohomComplex (toBase φ) (coordinateOpen φ) 2

def radialChain : KChainMap (radialComplex φ) (normalComplex φ) :=
  moduleHomChain φ (radialToKernel φ)

def toTwoCochain (q : ℕ) : moduleCochains φ (normalKernel φ) q →ₗ[K]
    cechObj (toBase φ) (coordinateOpen φ) 2 q :=
  LinearMap.pi fun α => (tupleToTwo φ hg α).comp (LinearMap.proj α)

theorem toTwoCochain_comm (q : ℕ) (c : moduleCochains φ (normalKernel φ) q) :
    cechDiff (toBase φ) (coordinateOpen φ) 2 q (toTwoCochain φ hg q c) =
      toTwoCochain φ hg (q + 1) (moduleDiff φ (normalKernel φ) q c) := by
  funext α
  change (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
      deRhamSecRes (toBase φ) (opensInter_le_face (coordinateOpen φ) α j) 2
        (tupleToTwo φ hg (α ∘ j.succAbove) (c (α ∘ j.succAbove)))) =
    tupleToTwo φ hg α
      (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
        moduleRes (normalKernel φ) (opensInter_le_face (coordinateOpen φ) α j)
          (c (α ∘ j.succAbove)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  apply congrArg (fun x => (-1 : ℤ)^j.val • x)
  exact tupleToTwo_face φ hg α j (c (α ∘ j.succAbove))

def toTwoChain : KChainMap (normalComplex φ) (twoFormComplex φ) :=
  CycleQ2KComplexOfNatChainMap.ofNat
    (X := moduleCochains φ (normalKernel φ))
    (Y := cechObj (toBase φ) (coordinateOpen φ) 2)
    (moduleDiff φ (normalKernel φ))
    (cechDiff (toBase φ) (coordinateOpen φ) 2)
    ((moduleData φ (normalKernel φ)).faceDiff_comp_faceDiff (coordinateOpen φ) 0)
    (cechDiff_comp_cechDiff (toBase φ) (coordinateOpen φ) 2)
    (toTwoCochain φ hg) (fun q => LinearMap.ext (toTwoCochain_comm φ hg q))

theorem toTwoCochain_surjective (q : ℕ) : Function.Surjective (toTwoCochain φ hg q) := by
  intro c
  choose b hb using fun α => tupleToTwo_surjective φ hg α (c α)
  exact ⟨b, funext hb⟩

theorem cochain_exact (q : ℕ) :
    Function.Exact (moduleHomCochain φ (radialToKernel φ) q) (toTwoCochain φ hg q) := by
  intro b
  constructor
  · intro hb
    have hpoint (α : Fin (q + 1) → Fin 4) := congrFun hb α
    choose a ha using fun α => (tupleToTwo_exact φ hg α (b α)).mp (hpoint α)
    exact ⟨a, funext ha⟩
  · rintro ⟨a, rfl⟩
    funext α
    exact (tupleToTwo_exact φ hg α _).mpr ⟨a α, rfl⟩

/-- Injectivity belongs to the original radial morphism on actual sections,
and hence also to its map into the original normal kernel. -/
theorem radialCochain_injective (q : ℕ) :
    Function.Injective (moduleHomCochain φ (radialToKernel φ) q) := by
  intro a b hab
  funext α
  apply radial_section_injective φ (α 0) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0)
  have he := congrArg ((kernel.ι (normalMap φ)).app (opensInter (coordinateOpen φ) α))
    (congrFun hab α)
  change (radialToKernel φ ≫ kernel.ι (normalMap φ)).app
      (opensInter (coordinateOpen φ) α) (a α) =
    (radialToKernel φ ≫ kernel.ι (normalMap φ)).app
      (opensInter (coordinateOpen φ) α) (b α) at he
  rwa [radialToKernel_inclusion] at he

theorem radialChain_injective (n : ℤ) : Function.Injective ((radialChain φ).f n) := by
  cases n with
  | ofNat q => exact radialCochain_injective φ q
  | negSucc q =>
    change Function.Injective (0 : PUnit →ₗ[K] PUnit)
    exact fun _ _ _ => Subsingleton.elim _ _

theorem toTwoChain_surjective (n : ℤ) : Function.Surjective ((toTwoChain φ hg).f n) := by
  cases n with
  | ofNat q => exact toTwoCochain_surjective φ hg q
  | negSucc q =>
    change Function.Surjective (0 : PUnit →ₗ[K] PUnit)
    exact fun x => ⟨PUnit.unit, Subsingleton.elim _ _⟩

theorem chain_exact (n : ℤ) :
    Function.Exact ((radialChain φ).f n) ((toTwoChain φ hg).f n) := by
  cases n with
  | ofNat q => exact cochain_exact φ hg q
  | negSucc q =>
    change Function.Exact (0 : PUnit →ₗ[K] PUnit) (0 : PUnit →ₗ[K] PUnit)
    intro x
    exact ⟨fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩,
      fun _ => Subsingleton.elim _ _⟩

end CycleQ2NativeCanonicalTwoCech

#print axioms CycleQ2NativeCanonicalTwoCech.face_localization
#print axioms CycleQ2NativeCanonicalTwoCech.tuple_localization
#print axioms CycleQ2NativeCanonicalTwoCech.tupleToTwo_face
#print axioms CycleQ2NativeCanonicalTwoCech.toTwoCochain_comm
#print axioms CycleQ2NativeCanonicalTwoCech.toTwoChain
#print axioms CycleQ2NativeCanonicalTwoCech.radialChain_injective
#print axioms CycleQ2NativeCanonicalTwoCech.toTwoChain_surjective
#print axioms CycleQ2NativeCanonicalTwoCech.chain_exact
