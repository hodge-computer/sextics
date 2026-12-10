import Proposal.QcrGysinBTGlobalOuterLaws
import Proposal.QcrGysinBTGlobalOuterFiber
import Proposal.QcrGysinBTGlobalOuterPrismCup

/-!
# Right cup on the augmented outer support row and mapping fiber

Consolidates the slotwise right-wedge action on the augmented support bicomplex,
its differential and normal-map laws, tail-extraction compatibility, the graded
outer Alexander–Whitney pairings (`PA_aug`, `PS_smart`, `PR_row`), the comparison
with the canonical mapping-fiber pairing (`PF_fiber`), and the positive right-cup
projection formula `outerFiberGysin_cup_right`.

The augmented support index contributes the Koszul factor `(-1)^(c * q)`. At
support index three this cancels the right-wedge sign of the positive normal map,
so the support roof, fiber comparison, and supported-row Gysin map all preserve
right cup with exact sign `+1`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin
open QcrGysinBTGlobalOuterRoof QcrGysinBTGlobalOuterFiber
open QcrGysinBTGlobalOuterLaws
open QcrGysinBTGlobalOuterPrismCup QcrGysinBTGlobalOuterPrismCupDone
open QcrGysinBTGlobalOuterPrismCupFinal
open QcrGysinBTGlobalOuterSupport QcrGysinBTCoherentRow QcrGysinBTCoherentRowCompat
open scoped BigOperators

namespace QcrGysinBTGlobalOuterRowCup

attribute [local instance 2000] CommRing.toCommSemiring CommSemiring.toSemiring CommRing.toRing
attribute [local irreducible] Sec Sec.commRing Sec.algebra

@[instance_reducible] private def formsGroup {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommGroup (deRhamModule K A p) := inferInstance

@[instance_reducible] private def formsMonoid {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommMonoid (deRhamModule K A p) :=
  (formsGroup (K := K) (A := A) p).toAddCommMonoid

@[instance_reducible] private def formsModule {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : Module K (deRhamModule K A p) := inferInstance

@[instance_reducible] private def cohomologyGroup {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommGroup (C.H n) := inferInstance

@[instance_reducible] private def cohomologyMonoid {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommMonoid (C.H n) :=
  (cohomologyGroup C n).toAddCommMonoid

@[instance_reducible] private def cohomologyModule {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : Module K (C.H n) := inferInstance

@[instance_reducible] private def totalGroup {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : AddCommGroup (C.totObj n) := inferInstance

@[instance_reducible] private def totalMonoid {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : AddCommMonoid (C.totObj n) :=
  (totalGroup C n).toAddCommMonoid

@[instance_reducible] private def totalModule {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : Module K (C.totObj n) := inferInstance

attribute [local instance 2000] formsGroup formsMonoid formsModule
  cohomologyGroup cohomologyMonoid cohomologyModule
  totalGroup totalMonoid totalModule

/-! ## Section 1: Coefficient operators and slotwise right cup -/

section Slotwise

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)

/-- A natural linear operation on coefficients below an open. -/
structure SectionOperator (U : X.Opens) (p r : ℕ) where
  map : ∀ T : X.Opens, T ≤ U → deRhamSec s T p →ₗ[K] deRhamSec s T r
  natural : ∀ (T S : X.Opens) (hT : T ≤ U) (h : S ≤ T) (x : deRhamSec s T p),
    map S (h.trans hT) (deRhamSecRes s h p x) = deRhamSecRes s h r (map T hT x)

variable {s}

def familyOperator {U : X.Opens} {p r : ℕ} {k : ℕ} (T : Fin k → X.Opens)
    (hT : ∀ i, T i ≤ U) (τ : SectionOperator s U p r) (c : ℕ) :
    cechObj s T p c →ₗ[K] cechObj s T r c where
  toFun x α := τ.map _ (opensInter_le_of_le hT α) (x α)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' a x := funext fun α ↦ (τ.map _ _).map_smul a (x α)

theorem familyOperator_diff {U : X.Opens} {p r : ℕ} {k : ℕ}
    (T : Fin k → X.Opens) (hT : ∀ i, T i ≤ U) (τ : SectionOperator s U p r)
    (c : ℕ) (x : cechObj s T p c) :
    familyOperator T hT τ (c + 1) (cechDiff s T p c x) =
      cechDiff s T r c (familyOperator T hT τ c x) := by
  funext α
  change τ.map (opensInter T α) _
      (∑ i : Fin (c + 2), (-1 : ℤ) ^ i.val •
        deRhamSecRes s (opensInter_le_face T α i) p (x (α ∘ i.succAbove))) =
    ∑ i : Fin (c + 2), (-1 : ℤ) ^ i.val •
      deRhamSecRes s (opensInter_le_face T α i) r
        (τ.map (opensInter T (α ∘ i.succAbove)) _ (x (α ∘ i.succAbove)))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, τ.natural]

def rightWedgeOperator (U : X.Opens) (p q : ℕ) (ω : deRhamSec s U q) :
    SectionOperator s U p (p + q) where
  map T h := ((deRhamWedge K (Sec s T) p q).flip (deRhamSecRes s h q ω)).restrictScalars K
  natural T S hT h x := by
    change deRhamWedge K (Sec s S) p q (deRhamSecRes s h p x)
      (deRhamSecRes s (h.trans hT) q ω) =
        deRhamSecRes s h (p + q) (deRhamWedge K (Sec s T) p q x
          (deRhamSecRes s hT q ω))
    rw [deRhamMap_wedge, deRhamSecRes_comp_apply]

variable (s)

/-- A coefficient operation on the augmented column, including its head. -/
def augOperator (U : X.Opens) {p r : ℕ} (τ : SectionOperator s U p r) :
    ∀ c, augFixedObj s V p U c →ₗ[K] augFixedObj s V r U c
  | 0 => τ.map U le_rfl
  | c + 1 => familyOperator (fixedFamily V U) (fun _ ↦ inf_le_left) τ c

theorem augOperator_diff (U : X.Opens) {p r : ℕ}
    (τ : SectionOperator s U p r) (c : ℕ) (x : augFixedObj s V p U c) :
    augOperator s V U τ (c + 1) (augFixedDV s V p U c x) =
      augFixedDV s V r U c (augOperator s V U τ c x) := by
  cases c with
  | zero =>
    funext α
    dsimp only [augOperator, augFixedDV, familyOperator, LinearMap.coe_mk, AddHom.coe_mk]
    exact τ.natural U _ le_rfl _ x
  | succ c => exact familyOperator_diff (fixedFamily V U) (fun _ ↦ inf_le_left) τ c x

/-- This is a map in the support direction; the ambient form need not be closed. -/
def augOperatorMap (U : X.Opens) {p r : ℕ} (τ : SectionOperator s U p r) :
    KChainMap (augFixedColumn s V p U) (augFixedColumn s V r U) where
  f n := match n with
    | Int.ofNat c => augOperator s V U τ c
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat c => LinearMap.ext fun x ↦ (augOperator_diff s V U τ c x).symm
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => rfl

/-- Unsigned right wedge before totalizing the augmented support direction. -/
def augRightWedge (U : X.Opens) (p q c : ℕ) (ω : deRhamSec s U q) :
    augFixedObj s V p U c →ₗ[K] augFixedObj s V (p + q) U c :=
  augOperator s V U (rightWedgeOperator U p q ω) c

/-- Right wedge with its internal totalization sign. -/
def augCupSlot (U : X.Opens) (p q c : ℕ) (ω : deRhamSec s U q) :
    augFixedObj s V p U c →ₗ[K] augFixedObj s V (p + q) U c :=
  (-1 : ℤ) ^ (c * q) • augRightWedge s V U p q c ω

/-- Natural coefficient operations preserve the vertical smart truncation. -/
def cutOperator (U : X.Opens) {p r : ℕ} (τ : SectionOperator s U p r)
    (c : ℕ) : cutSlot (augFixedBicomplex s V U) 3 p c →ₗ[K]
      cutSlot (augFixedBicomplex s V U) 3 r c :=
  (augOperator s V U τ c).restrict fun x hx ↦
    ⟨fun h ↦ (augOperator_diff s V U τ c x).symm.trans
      ((congrArg (augOperator s V U τ (c + 1)) (hx.1 h)).trans (map_zero _)),
      fun h ↦ (congrArg (augOperator s V U τ c) (hx.2 h)).trans (map_zero _)⟩

/-- Signed right cup on a slot of the smart truncation. -/
def smartCupSlot (U : X.Opens) (p q c : ℕ) (ω : deRhamSec s U q) :
    (smartTrunc (augFixedBicomplex s V U) 3).obj p c →ₗ[K]
      (smartTrunc (augFixedBicomplex s V U) 3).obj (p + q) c :=
  (-1 : ℤ) ^ (c * q) • cutOperator s V U (rightWedgeOperator U p q ω) c

/-- The support-row action descends the actual augmented coefficient operation. -/
def rowCupSlot (U : X.Opens) (p q c : ℕ) (ω : deRhamSec s U q) :
    (cohomologyRow (augFixedBicomplex s V U) 3).obj p c →ₗ[K]
      (cohomologyRow (augFixedBicomplex s V U) 3).obj (p + q) c where
  toFun x e := (-1 : ℤ) ^ (c * q) •
    (augOperatorMap s V U (rightWedgeOperator U p q ω)).mapH 3 (x e)
  map_add' x y := by
    funext e
    exact (congrArg (fun z ↦ (-1 : ℤ) ^ (c * q) • z)
      ((augOperatorMap s V U (rightWedgeOperator U p q ω)).mapH 3 |>.map_add
        (x e) (y e))).trans (smul_add _ _ _)
  map_smul' a x := by
    funext e
    exact (congrArg (fun z ↦ (-1 : ℤ) ^ (c * q) • z)
      ((augOperatorMap s V U (rightWedgeOperator U p q ω)).mapH 3 |>.map_smul
        a (x e))).trans (smul_comm _ _ _)

/-- Inclusion preserves signed right cup as an equality of representatives. -/
theorem smartIncl_cup_slot (U : X.Opens) (p q c : ℕ) (ω : deRhamSec s U q)
    (x : (smartTrunc (augFixedBicomplex s V U) 3).obj p c) :
    (smartTruncIncl (augFixedBicomplex s V U) 3).map (p + q) c
        (smartCupSlot s V U p q c ω x) =
      augCupSlot s V U p q c ω
        ((smartTruncIncl (augFixedBicomplex s V U) 3).map p c x) := rfl

/-- Projection preserves signed right cup, with no closedness assumption on the
ambient form and no additional sign. -/
theorem smartProj_cup_slot (U : X.Opens) (p q c : ℕ) (ω : deRhamSec s U q)
    (x : (smartTrunc (augFixedBicomplex s V U) 3).obj p c) :
    (smartProjection (augFixedBicomplex s V U) 3).map (p + q) c
        (smartCupSlot s V U p q c ω x) =
      rowCupSlot s V U p q c ω
        ((smartProjection (augFixedBicomplex s V U) 3).map p c x) := by
  funext e
  obtain ⟨rfl⟩ := e
  exact (map_zsmul ((augFixedColumn s V (p + q) U).boundariesInCycles 3).mkQ
    ((-1 : ℤ) ^ (3 * q))
    ⟨augRightWedge s V U p q 3 ω x.val,
      (augOperator_diff s V U (rightWedgeOperator U p q ω) 3 x.val).symm.trans
        ((congrArg (augOperator s V U (rightWedgeOperator U p q ω) 4)
          (x.property.1 rfl)).trans (map_zero _))⟩).symm

/-- Unsigned right wedge on coherent degree two, identified with augmented
degree three by the frozen comparison. -/
def coherentRightWedge (U : X.Opens) (p q : ℕ) (ω : deRhamSec s U q) :
    coherentTwo s V p U →ₗ[K] coherentTwo s V (p + q) U :=
  (augCoherentEquiv s V (p + q) U).toLinearMap.comp
    ((augOperatorMap s V U (rightWedgeOperator U p q ω)).mapH 3 |>.comp
      (augCoherentEquiv s V p U).symm.toLinearMap)

theorem rowCupSlot_coherent (U : X.Opens) (p q : ℕ) (ω : deRhamSec s U q)
    (x : (cohomologyRow (augFixedBicomplex s V U) 3).obj p 3) :
    augCoherentEquiv s V (p + q) U (rowCupSlot s V U p q 3 ω x ⟨rfl⟩) =
      (-1 : ℤ) ^ (3 * q) • coherentRightWedge s V U p q ω
        (augCoherentEquiv s V p U (x ⟨rfl⟩)) := by
  change augCoherentEquiv s V (p + q) U ((-1 : ℤ) ^ (3 * q) • _) = _
  rw [map_zsmul]
  rfl

/-- Transport of just the form index in a bicomplex. -/
def slotEq (B : KBicomplex K) {p r : ℕ} (h : p = r) (c : ℕ) :
    B.obj p c ≃ₗ[K] B.obj r c := by
  subst r
  exact LinearEquiv.refl K _

theorem map_slotEq {B C : KBicomplex K} (f : KBicomplexHom B C)
    {p r : ℕ} (h : p = r) (c : ℕ) (x : B.obj p c) :
    f.map r c (slotEq B h c x) = slotEq C h c (f.map p c x) := by
  subst r
  rfl

/-- Moving through the support differential introduces precisely the
change in the internal Koszul sign. -/
theorem augCupSlot_vertical (U : X.Opens) (p q c : ℕ)
    (ω : deRhamSec s U q) (x : augFixedObj s V p U c) :
    augCupSlot s V U p q (c + 1) ω (augFixedDV s V p U c x) =
      (-1 : ℤ) ^ q • augFixedDV s V (p + q) U c
        (augCupSlot s V U p q c ω x) := by
  change (-1 : ℤ) ^ ((c + 1) * q) •
      augOperator s V U (rightWedgeOperator U p q ω) (c + 1)
        (augFixedDV s V p U c x) = _
  rw [augOperator_diff]
  simp only [augCupSlot, LinearMap.smul_apply, map_zsmul, smul_smul, ← pow_add]
  rw [show (c + 1) * q = q + c * q by ring]
  rfl

private theorem slotEq_aug_zero_val {p r : ℕ} (U : X.Opens) (e : p = r)
    (x : augFixedObj s V p U 0) :
    (slotEq (augFixedBicomplex s V U) e 0 x).val = x.val := by
  subst r
  rfl

private theorem slotEq_aug_succ_val {p r : ℕ} (U : X.Opens) (e : p = r)
    (c : ℕ) (x : augFixedObj s V p U (c + 1))
    (α : Fin (c + 1) → Fin m) :
    (slotEq (augFixedBicomplex s V U) e (c + 1) x α).val = (x α).val := by
  subst r
  rfl

theorem horizontalCupSign (p q c : ℕ) :
    (-1 : ℤ) ^ (p + c) * (-1 : ℤ) ^ (c * (q + 1)) =
      (-1 : ℤ) ^ (c * q) * (-1 : ℤ) ^ p := by
  rw [← pow_add, ← pow_add,
    show p + c + c * (q + 1) = (c * q + p) + 2 * c by ring,
    pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The horizontal Leibniz identity includes the support-degree contribution
to the sign on the differential of the right factor. -/
theorem augCupSlot_horizontal (U : X.Opens) (p q c : ℕ)
    (ω : deRhamSec s U q) (x : augFixedObj s V p U c) :
    slotEq (augFixedBicomplex s V U) (by omega : (p + q) + 1 = (p + 1) + q) c
        (augFixedDH s V U (p + q) c (augCupSlot s V U p q c ω x)) =
      augCupSlot s V U (p + 1) q c ω (augFixedDH s V U p c x) +
        (-1 : ℤ) ^ (p + c) •
          (show augFixedObj s V (p + 1 + q) U c from
            slotEq (augFixedBicomplex s V U) (by omega : p + (q + 1) = (p + 1) + q) c
              (augCupSlot s V U p (q + 1) c (deRhamDiff K (Sec s U) q ω) x)) := by
  cases c with
  | zero =>
    change deRhamSec s U p at x
    apply Subtype.ext
    change _ = (augCupSlot s V U (p + 1) q 0 ω (augFixedDH s V U p 0 x)).val +
      (-1 : ℤ) ^ (p + 0) • (slotEq (augFixedBicomplex s V U)
        (by omega : p + (q + 1) = (p + 1) + q) 0
          (augCupSlot s V U p (q + 1) 0 (deRhamDiff K (Sec s U) q ω) x)).val
    rw [slotEq_aug_zero_val, slotEq_aug_zero_val]
    change (deRhamDiff K (Sec s U) (p + q)
      ((-1 : ℤ) ^ (0 * q) • deRhamWedge K (Sec s U) p q x
        (deRhamSecRes s le_rfl q ω))).val =
      ((-1 : ℤ) ^ (0 * q) • deRhamWedge K (Sec s U) (p + 1) q
        (deRhamDiff K (Sec s U) p x) (deRhamSecRes s le_rfl q ω)).val +
      (-1 : ℤ) ^ (p + 0) • ((-1 : ℤ) ^ (0 * (q + 1)) •
        deRhamWedge K (Sec s U) p (q + 1) x
          (deRhamSecRes s le_rfl (q + 1) (deRhamDiff K (Sec s U) q ω))).val
    simpa only [Nat.zero_mul, pow_zero, one_smul, deRhamSecRes_id,
      LinearMap.id_apply, Nat.add_zero] using deRhamDiff_wedge K (Sec s U) p q x ω
  | succ c =>
    change cechObj s (fixedFamily V U) p c at x
    funext α
    apply Subtype.ext
    change _ = (augCupSlot s V U (p + 1) q (c + 1) ω
      (augFixedDH s V U p (c + 1) x) α).val +
      (-1 : ℤ) ^ (p + (c + 1)) • (slotEq (augFixedBicomplex s V U)
        (by omega : p + (q + 1) = (p + 1) + q) (c + 1)
          (augCupSlot s V U p (q + 1) (c + 1) (deRhamDiff K (Sec s U) q ω) x) α).val
    rw [slotEq_aug_succ_val, slotEq_aug_succ_val]
    let T := opensInter (fixedFamily V U) α
    let hT : T ≤ U := opensInter_le_of_le (fun _ ↦ inf_le_left) α
    let ξ : deRhamSec s T p := x α
    change (deRhamDiff K (Sec s T) (p + q)
      ((-1 : ℤ) ^ ((c + 1) * q) • deRhamWedge K (Sec s T) p q ξ
        (deRhamSecRes s hT q ω))).val =
      ((-1 : ℤ) ^ ((c + 1) * q) • deRhamWedge K (Sec s T) (p + 1) q
        (deRhamDiff K (Sec s T) p ξ) (deRhamSecRes s hT q ω)).val +
      (-1 : ℤ) ^ (p + (c + 1)) • ((-1 : ℤ) ^ ((c + 1) * (q + 1)) •
        deRhamWedge K (Sec s T) p (q + 1) ξ
          (deRhamSecRes s hT (q + 1) (deRhamDiff K (Sec s U) q ω))).val
    rw [map_zsmul]
    change (-1 : ℤ) ^ ((c + 1) * q) •
        (deRhamDiff K (Sec s T) (p + q)
          (deRhamWedge K (Sec s T) p q ξ (deRhamSecRes s hT q ω))).val =
      (-1 : ℤ) ^ ((c + 1) * q) •
        (deRhamWedge K (Sec s T) (p + 1) q
          (deRhamDiff K (Sec s T) p ξ) (deRhamSecRes s hT q ω)).val +
      (-1 : ℤ) ^ (p + (c + 1)) • ((-1 : ℤ) ^ ((c + 1) * (q + 1)) •
        (deRhamWedge K (Sec s T) p (q + 1) ξ
          (deRhamSecRes s hT (q + 1) (deRhamDiff K (Sec s U) q ω))).val)
    have hd : deRhamSecRes s hT (q + 1) (deRhamDiff K (Sec s U) q ω) =
        deRhamDiff K (Sec s T) q (deRhamSecRes s hT q ω) :=
      deRhamMap_diff (secRes s hT) q ω
    rw [deRhamDiff_wedge, hd, smul_add, smul_smul, smul_smul, horizontalCupSign]

/-- Transport only the form degree in column cohomology. -/
def columnDegreeEq (B : KBicomplex K) {p r : ℕ} (e : p = r) :
    (KBicomplexHom.colComplex B p).H 3 ≃ₗ[K]
      (KBicomplexHom.colComplex B r).H 3 := by
  subst r
  exact LinearEquiv.refl K _

/-- Transport only the form degree of coherent support cohomology. -/
def coherentDegreeEq (U : X.Opens) {p r : ℕ} (e : p = r) :
    coherentTwo s V p U ≃ₗ[K] coherentTwo s V r U := by
  subst r
  exact LinearEquiv.refl K _

theorem augCoherentEquiv_degreeEq (U : X.Opens) {p r : ℕ} (e : p = r)
    (x : (augFixedColumn s V p U).H 3) :
    augCoherentEquiv s V r U (columnDegreeEq (augFixedBicomplex s V U) e x) =
      coherentDegreeEq s V U e (augCoherentEquiv s V p U x) := by
  subst r
  rfl

theorem rowInsert_degreeEq (B : KBicomplex K) {p r : ℕ} (e : p = r)
    (n : ℕ) (hp : p + 3 = n) (hr : r + 3 = n)
    (x : (KBicomplexHom.colComplex B p).H 3) :
    rowInsert B p n hp x = rowInsert B r n hr (columnDegreeEq B e x) := by
  subst r
  rfl

/-! ## Section 2: Internal and outer Alexander–Whitney right cup -/

/-- Extend a form-degree operation to the internal total, by zero in form
degrees below its displacement. -/
def internalCup {B C : KBicomplex K} (q : ℕ)
    (L : ∀ p c, B.obj p c →ₗ[K] C.obj (p + q) c)
    (n r : ℕ) (hr : n + q = r) : B.totObj n →ₗ[K] C.totObj r where
  toFun x p c h := if hp : q ≤ p then
    slotEq C (Nat.sub_add_cancel hp) c
      (L (p - q) c (x (p - q) c ⟨by have := h.down; omega⟩)) else 0
  map_add' x y := by
    funext p c h
    change (if hp : q ≤ p then slotEq C (Nat.sub_add_cancel hp) c
        (L (p - q) c (x (p - q) c ⟨by have := h.down; omega⟩ +
          y (p - q) c ⟨by have := h.down; omega⟩)) else 0) =
      (if hp : q ≤ p then slotEq C (Nat.sub_add_cancel hp) c
        (L (p - q) c (x (p - q) c ⟨by have := h.down; omega⟩)) else 0) +
      (if hp : q ≤ p then slotEq C (Nat.sub_add_cancel hp) c
        (L (p - q) c (y (p - q) c ⟨by have := h.down; omega⟩)) else 0)
    split_ifs with hp
    · exact ((slotEq C (Nat.sub_add_cancel hp) c).toLinearMap.comp
        (L (p - q) c)).map_add _ _
    · exact (zero_add _).symm
  map_smul' a x := by
    funext p c h
    change (if hp : q ≤ p then slotEq C (Nat.sub_add_cancel hp) c
        (L (p - q) c (a • x (p - q) c ⟨by have := h.down; omega⟩)) else 0) =
      a • (if hp : q ≤ p then slotEq C (Nat.sub_add_cancel hp) c
        (L (p - q) c (x (p - q) c ⟨by have := h.down; omega⟩)) else 0)
    split_ifs with hp
    · exact ((slotEq C (Nat.sub_add_cancel hp) c).toLinearMap.comp
        (L (p - q) c)).map_smul a _
    · exact (smul_zero _).symm

theorem internalCup_natural {B C : KBicomplex K} (f : KBicomplexHom B C)
    (q : ℕ) (L : ∀ p c, B.obj p c →ₗ[K] B.obj (p + q) c)
    (M : ∀ p c, C.obj p c →ₗ[K] C.obj (p + q) c)
    (hL : ∀ p c x, f.map (p + q) c (L p c x) = M p c (f.map p c x))
    (n r : ℕ) (hr : n + q = r) (x : B.totObj n) :
    f.totMap.f (Int.ofNat r) (internalCup q L n r hr x) =
      internalCup q M n r hr (f.totMap.f (Int.ofNat n) x) := by
  funext p c h
  change f.map p c (if hp : q ≤ p then
      slotEq B (Nat.sub_add_cancel hp) c
        (L (p - q) c (x (p - q) c ⟨by have := h.down; omega⟩)) else 0) =
    if hp : q ≤ p then slotEq C (Nat.sub_add_cancel hp) c
      (M (p - q) c (f.map (p - q) c (x (p - q) c ⟨by have := h.down; omega⟩))) else 0
  split_ifs with hp
  · exact (map_slotEq f (Nat.sub_add_cancel hp) c _).trans
      (congrArg (slotEq C (Nat.sub_add_cancel hp) c) (hL (p - q) c _))
  · exact map_zero _

/-- Evaluation where the form displacement has already been added. -/
theorem internalCup_add {B C : KBicomplex K} (q : ℕ)
    (L : ∀ p c, B.obj p c →ₗ[K] C.obj (p + q) c)
    (n r : ℕ) (hr : n + q = r) (x : B.totObj n)
    (p c : ℕ) (h : PLift ((p + q) + c = r)) :
    internalCup q L n r hr x (p + q) c h =
      L p c (x p c ⟨by have := h.down; omega⟩) := by
  have helper (j : ℕ) (hj : j = p) (e : j + q = p + q)
      (h' : PLift (j + c = n)) :
      slotEq C e c (L j c (x j c h')) =
        L p c (x p c ⟨by have := h.down; omega⟩) := by
    subst j
    rfl
  simp only [internalCup, LinearMap.coe_mk, AddHom.coe_mk,
    show q ≤ p + q by omega, dite_true]
  exact helper _ (by omega) _ _

/-- Components below the form displacement vanish. -/
theorem internalCup_lt {B C : KBicomplex K} (q : ℕ)
    (L : ∀ p c, B.obj p c →ₗ[K] C.obj (p + q) c)
    (n r : ℕ) (hr : n + q = r) (x : B.totObj n)
    (p c : ℕ) (h : PLift (p + c = r)) (hp : p < q) :
    internalCup q L n r hr x p c h = 0 := by
  simp only [internalCup, LinearMap.coe_mk, AddHom.coe_mk,
    show ¬q ≤ p by omega, dite_false]

private theorem internalCup_single {B C : KBicomplex K}
    (q : ℕ) (L : ∀ p c, B.obj p c →ₗ[K] C.obj (p + q) c)
    {n p c : ℕ} (h : p + c = n) (x : B.obj p c) :
    internalCup q L n (n + q) rfl (B.totSingle h x) =
      C.totSingle (by omega : (p + q) + c = n + q) (L p c x) := by
  funext r b e
  by_cases hr : r = p + q
  · subst r
    obtain rfl : b = c := by have := e.down; omega
    simpa only [B.totSingle_self, C.totSingle_self] using
      internalCup_add q L n (n + q) rfl (B.totSingle h x) p b e
  · simp only [internalCup, LinearMap.coe_mk, AddHom.coe_mk,
      C.totSingle_ne_p _ _ e hr]
    split_ifs with hp
    · rw [B.totSingle_ne_p h x _ (by omega : r - q ≠ p), map_zero, map_zero]
    · rfl

/-- Evaluation at an outer and an internal total degree. -/
def outerEval (B : BicomplexSections K X) {k : ℕ} (W : Fin k → X.Opens)
    (n r b : ℕ) (h : PLift (r + b = n)) (α : Fin (b + 1) → Fin k) :
    (B.total.outer W).totObj n →ₗ[K] (B.obj (opensInter W α)).totObj r where
  toFun x := x r b h α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inclusion of an intersection into any of its subtuple intersections. -/
theorem inter_subtuple {k b c : ℕ} (W : Fin k → X.Opens)
    (α : Fin (b + 1) → Fin k) (f : Fin (c + 1) → Fin (b + 1)) :
    opensInter W α ≤ opensInter W (α ∘ f) :=
  le_iInf fun i ↦ opensInter_le W α (f i)

/-- Alexander–Whitney right cup, including the internal and outer Koszul
signs. The second argument is a total ambient cochain, with all its form
and outer Čech components. -/
def outerCupTerm (B : BicomplexSections K X)
    (L : ∀ U p q c, deRhamSec s U q → (B.obj U).obj p c →ₗ[K]
      (B.obj U).obj (p + q) c)
    {k : ℕ} (W : Fin k → X.Opens) (n t : ℕ)
    (a : ((ambientSections s).outer W).totObj t)
    (r b : ℕ) (h : PLift (r + b = n + t)) (α : Fin (b + 1) → Fin k)
    (q : Fin (t + 1)) :
    (B.total.outer W).totObj n →ₗ[K] (B.obj (opensInter W α)).totObj r :=
      if hq : q.val ≤ r ∧ t - q.val ≤ b then
        let b₁ := b - (t - q.val)
        let b₂ := t - q.val
        let front : Fin (b₁ + 1) → Fin (b + 1) := fun i ↦ ⟨i.val, by dsimp [b₁]; omega⟩
        let back : Fin (b₂ + 1) → Fin (b + 1) := fun i ↦
          ⟨b₁ + i.val, by dsimp [b₁, b₂] at *; omega⟩
        let U := opensInter W α
        let ω := deRhamSecRes s (inter_subtuple W α back) q.val
          (a q.val b₂ ⟨by dsimp [b₂]; omega⟩ (α ∘ back))
        (-1 : ℤ) ^ (b₁ * q.val) •
          ((internalCup q.val (fun p c ↦ L U p q.val c ω) (r - q.val) r
            (Nat.sub_add_cancel hq.1)).comp
            (((B.res (inter_subtuple W α front)).totMap.f (Int.ofNat (r - q.val))).comp
              (outerEval B W n (r - q.val) b₁
                ⟨by have := h.down; dsimp [b₁]; omega⟩ (α ∘ front))))
      else 0

def outerCup (B : BicomplexSections K X)
    (L : ∀ U p q c, deRhamSec s U q → (B.obj U).obj p c →ₗ[K]
      (B.obj U).obj (p + q) c)
    {k : ℕ} (W : Fin k → X.Opens) (n t : ℕ)
    (a : ((ambientSections s).outer W).totObj t) :
    (B.total.outer W).totObj n →ₗ[K] (B.total.outer W).totObj (n + t) :=
  LinearMap.pi fun r ↦ LinearMap.pi fun b ↦ LinearMap.pi fun h ↦
    LinearMap.pi fun α ↦ ∑ q : Fin (t + 1), outerCupTerm s B L W n t a r b h α q

theorem outerCup_apply (B : BicomplexSections K X)
    (L : ∀ U p q c, deRhamSec s U q → (B.obj U).obj p c →ₗ[K]
      (B.obj U).obj (p + q) c)
    {k : ℕ} (W : Fin k → X.Opens) (n t : ℕ)
    (a : ((ambientSections s).outer W).totObj t) (x : (B.total.outer W).totObj n)
    (r b : ℕ) (h : PLift (r + b = n + t)) (α : Fin (b + 1) → Fin k) :
    outerCup s B L W n t a x r b h α =
      ∑ q : Fin (t + 1), outerCupTerm s B L W n t a r b h α q x := by
  exact LinearMap.sum_apply _ _ _

private theorem smul_comp_comp_zero
    {A B C D : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (f : C →ₗ[K] D) (g : B →ₗ[K] C) (e : A →ₗ[K] B) (t : ℤ) (x : A)
    (hx : e x = 0) : (t • f.comp (g.comp e)) x = 0 := by
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, hx, map_zero, smul_zero]

private theorem outerCupTerm_eq_zero (B : BicomplexSections K X)
    (L : ∀ U p q c, deRhamSec s U q → (B.obj U).obj p c →ₗ[K] (B.obj U).obj (p + q) c)
    {k : ℕ} (W : Fin k → X.Opens) (n t : ℕ) (a : ((ambientSections s).outer W).totObj t)
    (r b : ℕ) (h : PLift (r + b = n + t)) (α : Fin (b + 1) → Fin k) (j : Fin (t + 1))
    (x : (B.total.outer W).totObj n)
    (hx : ∀ (b' : ℕ) (h' : PLift (r - j.val + b' = n)) (β : Fin (b' + 1) → Fin k),
      x (r - j.val) b' h' β = 0) :
    outerCupTerm s B L W n t a r b h α j x = 0 := by
  unfold outerCupTerm
  split_ifs with hj
  · exact smul_comp_comp_zero _ _ _ _ x (hx _ _ _)
  · rfl

private theorem outerCupTerm_selected (B : BicomplexSections K X)
    (L : ∀ U p q c, deRhamSec s U q → (B.obj U).obj p c →ₗ[K] (B.obj U).obj (p + q) c)
    {k : ℕ} (W : Fin k → X.Opens) (n a b : ℕ) (α : Fin (b + 1) → Fin k)
    (z : ((ambientSections s).outer W).totObj (a + b))
    (x : (B.total.outer W).totObj n) (Y : (B.obj (opensInter W α)).totObj (n + a))
    (hY : ∀ front : Fin (0 + 1) → Fin (b + 1),
      internalCup a (fun p c ↦ L (opensInter W α) p a c
          (deRhamSecRes s (inter_subtuple W α id) a (z a b ⟨rfl⟩ (α ∘ id))))
        n (n + a) rfl
        ((B.res (inter_subtuple W α front)).totMap.f (Int.ofNat n)
          (x n 0 ⟨rfl⟩ (α ∘ front))) = Y) :
    outerCupTerm s B L W n (a + b) z (n + a) b ⟨by omega⟩ α ⟨a, by omega⟩ x = Y := by
  have helper (r b₁ b₂ : ℕ) (hr : r = n) (h₁ : b₁ = 0) (h₂ : b₂ = b)
      (front : Fin (b₁ + 1) → Fin (b + 1)) (back : Fin (b₂ + 1) → Fin (b + 1))
      (hb : ∀ i, (back i).val = b₁ + i.val)
      (e : PLift (r + b₁ = n)) (er : r + a = n + a) (ez : PLift (a + b₂ = a + b)) :
      (-1 : ℤ) ^ (b₁ * a) •
        internalCup a (fun p c ↦ L (opensInter W α) p a c
          (deRhamSecRes s (inter_subtuple W α back) a (z a b₂ ez (α ∘ back))))
          r (n + a) er
          ((B.res (inter_subtuple W α front)).totMap.f (Int.ofNat r)
            (x r b₁ e (α ∘ front))) = Y := by
    subst r b₁ b₂
    have hb' : back = id := funext fun i ↦ Fin.ext ((hb i).trans (Nat.zero_add i.val))
    subst back
    simp only [Nat.zero_mul, pow_zero, one_smul]
    exact hY front
  simp only [outerCupTerm, dite_eq_left (show a ≤ n + a ∧ a + b - a ≤ b by omega)]
  exact helper (n + a - a) (b - (a + b - a)) (a + b - a) (by omega) (by omega) (by omega) _ _
    (fun _ ↦ rfl) ⟨by omega⟩ (by omega) ⟨by omega⟩

private theorem outerCupTerm_of_not (B : BicomplexSections K X)
    (L : ∀ U p q c, deRhamSec s U q → (B.obj U).obj p c →ₗ[K] (B.obj U).obj (p + q) c)
    {k : ℕ} (W : Fin k → X.Opens) (n t : ℕ) (a : ((ambientSections s).outer W).totObj t)
    (r b : ℕ) (h : PLift (r + b = n + t)) (α : Fin (b + 1) → Fin k) (j : Fin (t + 1))
    (x : (B.total.outer W).totObj n) (hc : ¬(j.val ≤ r ∧ t - j.val ≤ b)) :
    outerCupTerm s B L W n t a r b h α j x = 0 := by
  simp only [outerCupTerm, dite_eq_right hc, LinearMap.zero_apply]

/-- Concrete right cup on the full outer augmented total. -/
def outerAugCup {k : ℕ} (W : Fin k → X.Opens) (n q : ℕ)
    (a : ((ambientSections s).outer W).totObj q) :
    (outerAugBicomplex s V W).totObj n →ₗ[K]
      (outerAugBicomplex s V W).totObj (n + q) :=
  outerCup s (augSections s V) (augCupSlot s V) W n q a

/-- Concrete right cup on the outer smart truncation. -/
def outerSmartCup {k : ℕ} (W : Fin k → X.Opens) (n q : ℕ)
    (a : ((ambientSections s).outer W).totObj q) :
    (((augSections s V).trunc 3).total.outer W).totObj n →ₗ[K]
      (((augSections s V).trunc 3).total.outer W).totObj (n + q) :=
  outerCup s ((augSections s V).trunc 3) (smartCupSlot s V) W n q a

/-- Concrete right cup on the outer supported row, obtained by descending
right wedge in the augmented column. -/
def outerRowCup {k : ℕ} (W : Fin k → X.Opens) (n q : ℕ)
    (a : ((ambientSections s).outer W).totObj q) :
    (((augSections s V).row 3).total.outer W).totObj n →ₗ[K]
      (((augSections s V).row 3).total.outer W).totObj (n + q) :=
  outerCup s ((augSections s V).row 3) (rowCupSlot s V) W n q a

theorem outerCup_natural {B C : BicomplexSections K X} (f : BicomplexSections.Map B C)
    (L : ∀ U p q c, deRhamSec s U q → (B.obj U).obj p c →ₗ[K]
      (B.obj U).obj (p + q) c)
    (M : ∀ U p q c, deRhamSec s U q → (C.obj U).obj p c →ₗ[K]
      (C.obj U).obj (p + q) c)
    (hL : ∀ U p q c ω x, (f.app U).map (p + q) c (L U p q c ω x) =
      M U p q c ω ((f.app U).map p c x))
    {k : ℕ} (W : Fin k → X.Opens) (n t : ℕ)
    (a : ((ambientSections s).outer W).totObj t) (x : (B.total.outer W).totObj n) :
    (f.total.outer W).totMap.f (Int.ofNat (n + t)) (outerCup s B L W n t a x) =
      outerCup s C M W n t a ((f.total.outer W).totMap.f (Int.ofNat n) x) := by
  funext r b h α
  change (f.app (opensInter W α)).totMap.f (Int.ofNat r)
      (outerCup s B L W n t a x r b h α) =
    outerCup s C M W n t a ((f.total.outer W).totMap.f (Int.ofNat n) x) r b h α
  erw [outerCup_apply, outerCup_apply, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  unfold outerCupTerm
  split_ifs with hq
  · dsimp only [LinearMap.smul_apply, LinearMap.comp_apply]
    erw [map_zsmul, internalCup_natural (f.app (opensInter W α)) q.val _ _
      (fun p c x ↦ hL _ p q.val c _ x) (r - q.val) r (Nat.sub_add_cancel hq.1)]
    apply congrArg (fun z ↦ (-1 : ℤ) ^ ((b - (t - q.val)) * q.val) • z)
    apply congrArg (internalCup q.val _ (r - q.val) r (Nat.sub_add_cancel hq.1))
    funext p c e
    exact f.natural _ p c _
  · exact map_zero _

theorem smartIncl_cup_right {k : ℕ} (W : Fin k → X.Opens) (n q : ℕ)
    (a : ((ambientSections s).outer W).totObj q)
    (x : (((augSections s V).trunc 3).total.outer W).totObj n) :
    (smartIncl s V W).f (Int.ofNat (n + q)) (outerSmartCup s V W n q a x) =
      outerAugCup s V W n q a ((smartIncl s V W).f (Int.ofNat n) x) :=
  outerCup_natural s ((augSections s V).incl 3) (smartCupSlot s V) (augCupSlot s V)
    (smartIncl_cup_slot s V) W n q a x

theorem smartProj_cup_right {k : ℕ} (W : Fin k → X.Opens) (n q : ℕ)
    (a : ((ambientSections s).outer W).totObj q)
    (x : (((augSections s V).trunc 3).total.outer W).totObj n) :
    (smartProj s V W).f (Int.ofNat (n + q)) (outerSmartCup s V W n q a x) =
      outerRowCup s V W n q a ((smartProj s V W).f (Int.ofNat n) x) :=
  outerCup_natural s ((augSections s V).projection 3) (smartCupSlot s V) (rowCupSlot s V)
    (smartProj_cup_slot s V) W n q a x

theorem internalCup_rowInsert (U : X.Opens) (p q : ℕ) (ω : deRhamSec s U q)
    (x : (augFixedColumn s V p U).H 3) :
    internalCup q (fun p c ↦ rowCupSlot s V U p q c ω)
        (p + 3) ((p + q) + 3) (by omega)
        (rowInsert (augFixedBicomplex s V U) p (p + 3) rfl x) =
      rowInsert (augFixedBicomplex s V U) (p + q) ((p + q) + 3) rfl
        ((-1 : ℤ) ^ (3 * q) •
          (augOperatorMap s V U (rightWedgeOperator U p q ω)).mapH 3 x) := by
  funext r c h e
  obtain ⟨rfl⟩ := e
  have hr : r = p + q := by have := h.down; omega
  subst r
  have helper (j : ℕ) (hj : j = p) (he : j + q = p + q)
      (hh : PLift (j + 3 = p + 3)) :
      slotEq (cohomologyRow (augFixedBicomplex s V U) 3) he 3
          (rowCupSlot s V U j q 3 ω
            (rowInsert (augFixedBicomplex s V U) p (p + 3) rfl x j 3 hh)) ⟨rfl⟩ =
        (-1 : ℤ) ^ (3 * q) •
          (augOperatorMap s V U (rightWedgeOperator U p q ω)).mapH 3 x := by
    subst j
    rfl
  simp only [internalCup, LinearMap.coe_mk, AddHom.coe_mk, Nat.le_add_left,
    ↓reduceDIte]
  exact helper _ (Nat.add_sub_cancel p q) _ _

/-- The frozen insertion formula, with arbitrary names for the total degrees. -/
theorem internalCup_rowInsert_degree (U : X.Opens) (p q n r : ℕ)
    (hn : p + 3 = n) (hr : (p + q) + 3 = r) (hnr : n + q = r)
    (ω : deRhamSec s U q) (x : (augFixedColumn s V p U).H 3) :
    internalCup q (fun p c ↦ rowCupSlot s V U p q c ω) n r hnr
        (rowInsert (augFixedBicomplex s V U) p n hn x) =
      rowInsert (augFixedBicomplex s V U) (p + q) r hr
        ((-1 : ℤ) ^ (3 * q) •
          (augOperatorMap s V U (rightWedgeOperator U p q ω)).mapH 3 x) := by
  subst n
  subst r
  exact internalCup_rowInsert s V U p q ω x

/-- The same coefficient right wedge on the unaugmented inner tail. -/
def tailCupSlot (U : X.Opens) (p q c : ℕ) (ω : deRhamSec s U q) :
    cechObj s (fixedFamily V U) p c →ₗ[K] cechObj s (fixedFamily V U) (p + q) c :=
  (-1 : ℤ) ^ (c * q) •
    familyOperator (fixedFamily V U) (fun _ ↦ inf_le_left) (rightWedgeOperator U p q ω) c

private theorem slotEq_aug_tail (U : X.Opens) {p r : ℕ} (e : p = r)
    (c : ℕ) (x : cechObj s (fixedFamily V U) p c) :
    (show cechObj s (fixedFamily V U) r c from
      slotEq (augFixedBicomplex s V U) e (c + 1) x) =
      slotEq (familyBicomplex s (fixedFamily V U)) e c x := by
  subst r
  rfl

/-- Removing the augmented slot cancels its extra right-cup sign. -/
theorem tailCupSign (n q c : ℕ) :
    (-1 : ℤ) ^ (n + q) * (-1 : ℤ) ^ ((c + 1) * q) =
      (-1 : ℤ) ^ (c * q) * (-1 : ℤ) ^ n := by
  rw [← pow_add, ← pow_add,
    show n + q + (c + 1) * q = (c * q + n) + 2 * q by ring,
    pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Signed tail extraction intertwines the concrete internal right cups,
strictly and with sign `+1`. -/
theorem localTailExtract_internalCup (U : X.Opens) (n q : ℕ)
    (ω : deRhamSec s U q) (x : (augFixedBicomplex s V U).totObj (n + 1)) :
    localTailExtract s V U (n + q)
        (internalCup q (fun p c ↦ augCupSlot s V U p q c ω)
          (n + 1) ((n + q) + 1) (by omega) x) =
      internalCup q (fun p c ↦ tailCupSlot s V U p q c ω) n (n + q) rfl
        (localTailExtract s V U n x) := by
  funext p c h
  change (-1 : ℤ) ^ (n + q) • (if hp : q ≤ p then
      slotEq (augFixedBicomplex s V U) (Nat.sub_add_cancel hp) (c + 1)
        (augCupSlot s V U (p - q) q (c + 1) ω
          (x (p - q) (c + 1) ⟨by have := h.down; omega⟩)) else 0) =
    if hp : q ≤ p then
      slotEq (familyBicomplex s (fixedFamily V U)) (Nat.sub_add_cancel hp) c
        (tailCupSlot s V U (p - q) q c ω
          ((-1 : ℤ) ^ n • x (p - q) (c + 1) ⟨by have := h.down; omega⟩)) else 0
  split_ifs with hp
  · let ξ : cechObj s (fixedFamily V U) (p - q) c :=
      x (p - q) (c + 1) ⟨by have := h.down; omega⟩
    have hs := slotEq_aug_tail s V U (Nat.sub_add_cancel hp) c
      (augCupSlot s V U (p - q) q (c + 1) ω ξ)
    refine (congrArg (fun y : cechObj s (fixedFamily V U) p c ↦
      (-1 : ℤ) ^ (n + q) • y) hs).trans ?_
    let F := familyOperator (fixedFamily V U) (fun _ ↦ inf_le_left)
      (rightWedgeOperator U (p - q) q ω) c
    let E : cechObj s (fixedFamily V U) (p - q + q) c ≃ₗ[K]
        cechObj s (fixedFamily V U) p c :=
      slotEq (familyBicomplex s (fixedFamily V U)) (Nat.sub_add_cancel hp) c
    change (-1 : ℤ) ^ (n + q) • E ((-1 : ℤ) ^ ((c + 1) * q) • F ξ) =
      E ((-1 : ℤ) ^ (c * q) • F ((-1 : ℤ) ^ n • ξ))
    simp only [map_zsmul, smul_smul]
    rw [tailCupSign]
  · exact smul_zero _

/-- Concrete outer right cup on the unaugmented inner tail. -/
def outerTailCup {k : ℕ} (W : Fin k → X.Opens) (n q : ℕ)
    (a : ((ambientSections s).outer W).totObj q) :
    ((tailSections s V).total.outer W).totObj n →ₗ[K]
      ((tailSections s V).total.outer W).totObj (n + q) :=
  outerCup s (tailSections s V) (tailCupSlot s V) W n q a

/-- Tail extraction with explicit names for the source and target degrees. -/
theorem localTailExtract_internalCup_reindex (U : X.Opens) (n q j r : ℕ)
    (hj : j = n + 1) (hr : n + q = r) (ω : deRhamSec s U q)
    (x : (augFixedBicomplex s V U).totObj j) :
    localTailExtract s V U r
        (internalCup q (fun p c ↦ augCupSlot s V U p q c ω)
          j (r + 1) (by omega) x) =
      internalCup q (fun p c ↦ tailCupSlot s V U p q c ω) n r hr
        (localTailExtract s V U n (cechTotCast (augFixedBicomplex s V U) hj x)) := by
  subst j
  subst r
  exact localTailExtract_internalCup s V U n q ω x

private theorem localTailExtract_internalCup_lt (U : X.Opens) (j q r : ℕ)
    (hj : j + q = r + 1) (hq : r < q) (ω : deRhamSec s U q)
    (x : (augFixedBicomplex s V U).totObj j) :
    localTailExtract s V U r
        (internalCup q (fun p c ↦ augCupSlot s V U p q c ω) j (r + 1) hj x) = 0 := by
  funext p c e
  change (-1 : ℤ) ^ r • internalCup (B := augFixedBicomplex s V U) (C := augFixedBicomplex s V U)
    q (fun p c ↦ augCupSlot s V U p q c ω) j (r + 1) hj x p (c + 1) _ = 0
  erw [internalCup_lt q _ j (r + 1) hj x p (c + 1) _ (by have := e.down; omega), smul_zero]

private theorem outer_component_degree (B : BicomplexSections K X)
    {k : ℕ} (W : Fin k → X.Opens) {n : ℕ} (x : (B.total.outer W).totObj n)
    (r r' b : ℕ) (h : PLift (r + b = n)) (h' : PLift (r' + b = n))
    (α : Fin (b + 1) → Fin k) (p c : ℕ)
    (e : PLift (p + c = r)) (e' : PLift (p + c = r')) :
    x r b h α p c e = x r' b h' α p c e' := by
  have hr : r = r' := e.down.symm.trans e'.down
  subst r'
  cases h
  cases h'
  cases e
  cases e'
  rfl

private theorem extract_outerCupTerm {k : ℕ} (W : Fin k → X.Opens)
    (n t r b : ℕ) (h : PLift (r + b = n + t))
    (a : ((ambientSections s).outer W).totObj t)
    (x : (outerAugBicomplex s V W).totObj (n + 1))
    (α : Fin (b + 1) → Fin k) (q : Fin (t + 1)) :
    localTailExtract s V (opensInter W α) r
        (outerCupTerm s (augSections s V) (augCupSlot s V) W (n + 1) t a
          (r + 1) b ⟨by have := h.down; omega⟩ α q x) =
      outerCupTerm s (tailSections s V) (tailCupSlot s V) W n t a
        r b h α q (tailExtract s V W n x) := by
  by_cases ht : q.val ≤ r ∧ t - q.val ≤ b
  · have ha : q.val ≤ r + 1 ∧ t - q.val ≤ b := by omega
    simp only [outerCupTerm, dite_eq_left ha, dite_eq_left ht]
    erw [LinearMap.smul_apply, map_zsmul, LinearMap.smul_apply]
    apply congrArg (fun y ↦ (-1 : ℤ) ^ ((b - (t - q.val)) * q.val) • y)
    erw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    erw [localTailExtract_internalCup_reindex s V _ (r - q.val) q.val
      (r + 1 - q.val) r (by omega) (Nat.sub_add_cancel ht.1)]
    let ω : deRhamSec s (opensInter W α) q.val :=
      deRhamSecRes s (inter_subtuple W α
        (fun i : Fin (t - q.val + 1) ↦ ⟨b - (t - q.val) + i.val, by omega⟩)) q.val
        (a q.val (t - q.val) ⟨by omega⟩
          (α ∘ fun i ↦ ⟨b - (t - q.val) + i.val, by omega⟩))
    apply congrArg (internalCup
      (B := familyBicomplex s (fixedFamily V (opensInter W α)))
      (C := familyBicomplex s (fixedFamily V (opensInter W α)))
      q.val (fun p c ↦ tailCupSlot s V (opensInter W α) p q.val c ω)
      (r - q.val) r (Nat.sub_add_cancel ht.1))
    funext p c e β
    change (-1 : ℤ) ^ (r - q.val) • deRhamSecRes s _ p
        (x (r + 1 - q.val) (b - (t - q.val)) _ _ p (c + 1) _ β) =
      deRhamSecRes s _ p ((-1 : ℤ) ^ (r - q.val) •
        x (r - q.val + 1) (b - (t - q.val)) _ _ p (c + 1) _ β)
    rw [map_zsmul]
    congr 3
    exact congrFun (outer_component_degree (augSections s V) W x _ _ _ _ _ _ _ _ _ _) β
  · by_cases ha : q.val ≤ r + 1 ∧ t - q.val ≤ b
    · simp only [outerCupTerm, dite_eq_left ha, dite_eq_right ht]
      erw [LinearMap.smul_apply, map_zsmul, LinearMap.comp_apply, LinearMap.comp_apply,
        localTailExtract_internalCup_lt s V _ (r + 1 - q.val) q.val r
          (by omega) (by omega)]
      exact smul_zero _
    · simp only [outerCupTerm, dite_eq_right ha, dite_eq_right ht]
      erw [LinearMap.zero_apply, map_zero]
      rfl

/-- Signed tail extraction preserves the full outer Alexander–Whitney right
cup. The only transport is the reassociation of the total degree. -/
theorem tailExtract_outerAugCup {k : ℕ} (W : Fin k → X.Opens) (n t : ℕ)
    (a : ((ambientSections s).outer W).totObj t)
    (x : (outerAugBicomplex s V W).totObj (n + 1)) :
    tailExtract s V W (n + t)
        (cechTotCast (outerAugBicomplex s V W)
          (by omega : (n + 1) + t = (n + t) + 1)
          (outerAugCup s V W (n + 1) t a x)) =
      outerTailCup s V W n t a (tailExtract s V W n x) := by
  funext r b h α
  change localTailExtract s V (opensInter W α) r
      (outerCup s (augSections s V) (augCupSlot s V) W (n + 1) t a x
        (r + 1) b ⟨by have := h.down; omega⟩ α) =
    outerCup s (tailSections s V) (tailCupSlot s V) W n t a
      (tailExtract s V W n x) r b h α
  erw [outerCup_apply, outerCup_apply, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ extract_outerCupTerm s V W n t r b h a x α q

/-! ## Section 3: Normal-map right-wedge law and conditional roof descent -/

section NormalSlot

variable {s V} {Z : Scheme} {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
variable {k : ℕ} {W : Fin k → X.Opens} (D : CoherentNormalData s V iZ hZ W)

/-- The signed right-wedge law of the positive normal map. The pullback
is the actual map of de Rham forms along `iZ` on the indicated open. -/
def NormalRightWedge : Prop :=
  ∀ (U : X.Opens) (a q : ℕ)
    (x : deRhamSec (iZ ≫ s) (iZ ⁻¹ᵁ U) a) (ω : deRhamSec s U q),
    D.map (a + q) U
        (deRhamWedge K (Sec (iZ ≫ s) (iZ ⁻¹ᵁ U)) a q x
          (deRhamMap (secPullback (f := iZ) rfl le_rfl) q ω)) =
      coherentDegreeEq s V U (by omega : (a + 3) + q = (a + q) + 3)
        ((-1 : ℤ) ^ (3 * q) • coherentRightWedge s V U (a + 3) q ω (D.map a U x))

/-- The support-degree-three Koszul sign turns the normal right-wedge
law into a strict positive equality on the retained column class. -/
theorem normalClass_cup_right (hcup : NormalRightWedge D)
    (U : X.Opens) (a q : ℕ)
    (x : deRhamSec (iZ ≫ s) (iZ ⁻¹ᵁ U) a) (ω : deRhamSec s U q) :
    columnDegreeEq (augFixedBicomplex s V U)
        (by omega : (a + 3) + q = (a + q) + 3)
        ((-1 : ℤ) ^ (3 * q) •
          (augOperatorMap s V U (rightWedgeOperator U (a + 3) q ω)).mapH 3
            ((augCoherentEquiv s V (a + 3) U).symm (D.map a U x))) =
      (augCoherentEquiv s V ((a + q) + 3) U).symm
        (D.map (a + q) U
          (deRhamWedge K (Sec (iZ ≫ s) (iZ ⁻¹ᵁ U)) a q x
            (deRhamMap (secPullback (f := iZ) rfl le_rfl) q ω))) := by
  apply (augCoherentEquiv s V ((a + q) + 3) U).injective
  rw [augCoherentEquiv_degreeEq, LinearEquiv.apply_symm_apply, map_zsmul]
  exact (hcup U a q x ω).symm

/-- The normal map commutes with right cup on the internal retained row.
There is no scalar multiplying either side of this identity. -/
theorem normalRow_cup_right (hcup : NormalRightWedge D)
    (U : X.Opens) (a q : ℕ)
    (x : deRhamSec (iZ ≫ s) (iZ ⁻¹ᵁ U) a) (ω : deRhamSec s U q) :
    internalCup q (fun p c ↦ rowCupSlot s V U p q c ω)
        (6 + a) (6 + (a + q)) (by omega) (D.rowSlot a U x) =
      D.rowSlot (a + q) U
        (deRhamWedge K (Sec (iZ ≫ s) (iZ ⁻¹ᵁ U)) a q x
          (deRhamMap (secPullback (f := iZ) rfl le_rfl) q ω)) := by
  change internalCup q (fun p c ↦ rowCupSlot s V U p q c ω)
      (6 + a) (6 + (a + q)) (by omega)
      (rowInsert (augFixedBicomplex s V U) (a + 3) (6 + a) (by omega)
        ((augCoherentEquiv s V (a + 3) U).symm (D.map a U x))) = _
  rw [internalCup_rowInsert_degree s V U (a + 3) q (6 + a) (6 + (a + q))
    (by omega) (by omega) (by omega)]
  refine (rowInsert_degreeEq (augFixedBicomplex s V U)
    (by omega : (a + 3) + q = (a + q) + 3) (6 + (a + q))
    (by omega) (by omega) _).trans ?_
  exact congrArg (rowInsert (augFixedBicomplex s V U) ((a + q) + 3)
    (6 + (a + q)) (by omega)) (normalClass_cup_right D hcup U a q x ω)

end NormalSlot

section Roof

variable {k : ℕ} (W : Fin k → X.Opens)
variable
  (PA : KComplex.GradedPairing (outerAugComplex s V W)
    ((ambientSections s).outer W).tot (outerAugComplex s V W))
  (PS : KComplex.GradedPairing (outerSmartTrunc s V W)
    ((ambientSections s).outer W).tot (outerSmartTrunc s V W))
  (PR : KComplex.GradedPairing (outerSupportedRow s V W)
    ((ambientSections s).outer W).tot (outerSupportedRow s V W))
variable
  (hPA : ∀ (n q : ℕ) x a, PA.cup (Int.ofNat n) (Int.ofNat q) x a =
    outerAugCup s V W n q a x)
  (hPS : ∀ (n q : ℕ) x a, PS.cup (Int.ofNat n) (Int.ofNat q) x a =
    outerSmartCup s V W n q a x)
  (hPR : ∀ (n q : ℕ) x a, PR.cup (Int.ofNat n) (Int.ofNat q) x a =
    outerRowCup s V W n q a x)

include hPA hPS in
/-- Any graded extensions of the concrete cup operations retain the strict
inclusion identity in every integer degree. -/
theorem smartIncl_cup_of_extensions (n q : ℤ)
    (x : (outerSmartTrunc s V W).obj n)
    (a : ((ambientSections s).outer W).tot.obj q) :
    (smartIncl s V W).f (n + q) (PS.cup n q x a) =
      PA.cup n q ((smartIncl s V W).f n x) a := by
  cases n with
  | negSucc n =>
    have hx : x = 0 := Subsingleton.elim (α := PUnit) _ _
    simp only [hx, map_zero, LinearMap.zero_apply]
  | ofNat n =>
    cases q with
    | negSucc q =>
      have ha : a = 0 := Subsingleton.elim (α := PUnit) _ _
      simp only [ha, map_zero]
    | ofNat q =>
      rw [hPS, hPA]
      exact smartIncl_cup_right s V W n q a x

include hPS hPR in
/-- Any graded extensions retain the strict projection identity. -/
theorem smartProj_cup_of_extensions (n q : ℤ)
    (x : (outerSmartTrunc s V W).obj n)
    (a : ((ambientSections s).outer W).tot.obj q) :
    (smartProj s V W).f (n + q) (PS.cup n q x a) =
      PR.cup n q ((smartProj s V W).f n x) a := by
  cases n with
  | negSucc n =>
    have hx : x = 0 := Subsingleton.elim (α := PUnit) _ _
    simp only [hx, map_zero, LinearMap.zero_apply]
  | ofNat n =>
    cases q with
    | negSucc q =>
      have ha : a = 0 := Subsingleton.elim (α := PUnit) _ _
      simp only [ha, map_zero]
    | ofNat q =>
      rw [hPS, hPR]
      exact smartProj_cup_right s V W n q a x

include hPA hPS in
theorem smartIncl_mapH_cup_of_extensions (n q : ℤ)
    (x : (outerSmartTrunc s V W).H n)
    (a : ((ambientSections s).outer W).tot.H q) :
    (smartIncl s V W).mapH (n + q) (PS.mapH n q x a) =
      PA.mapH n q ((smartIncl s V W).mapH n x) a := by
  simpa only [KChainMap.mapH_id, LinearMap.id_apply] using
    PS.mapH_natural PA (smartIncl s V W) (KChainMap.id _)
      (smartIncl s V W) (smartIncl_cup_of_extensions s V W PA PS hPA hPS) n q x a

include hPS hPR in
theorem smartProj_mapH_cup_of_extensions (n q : ℤ)
    (x : (outerSmartTrunc s V W).H n)
    (a : ((ambientSections s).outer W).tot.H q) :
    (smartProj s V W).mapH (n + q) (PS.mapH n q x a) =
      PR.mapH n q ((smartProj s V W).mapH n x) a := by
  simpa only [KChainMap.mapH_id, LinearMap.id_apply] using
    PS.mapH_natural PR (smartProj s V W) (KChainMap.id _)
      (smartProj s V W) (smartProj_cup_of_extensions s V W PS PR hPS hPR) n q x a

include hPA hPS hPR in
/-- The roof is right-linear with sign `+1` whenever its three concrete cup
operations have been promoted to the displayed graded pairings. -/
theorem outerRoofEquiv_cup_right_of_extensions (h : OuterConcentrated s V W)
    (n q : ℤ) (x : (outerAugComplex s V W).H n)
    (a : ((ambientSections s).outer W).tot.H q) :
    outerRoofEquiv s V W h (n + q) (PA.mapH n q x a) =
      PR.mapH n q (outerRoofEquiv s V W h n x) a := by
  obtain ⟨y, rfl⟩ := ((smartIncl_isQuasiIso s V W h).equiv n).surjective x
  change outerRoofEquiv s V W h (n + q)
      (PA.mapH n q ((smartIncl s V W).mapH n y) a) =
    PR.mapH n q (outerRoofEquiv s V W h n ((smartIncl s V W).mapH n y)) a
  rw [← smartIncl_mapH_cup_of_extensions s V W PA PS hPA hPS,
    outerRoofEquiv_incl, outerRoofEquiv_incl]
  exact smartProj_mapH_cup_of_extensions s V W PS PR hPS hPR n q y a

include hPA hPS hPR in
/-- Inverting the same roof preserves the positive right-cup identity. -/
theorem outerRoofEquiv_symm_cup_right_of_extensions (h : OuterConcentrated s V W)
    (n q : ℤ) (x : (outerSupportedRow s V W).H n)
    (a : ((ambientSections s).outer W).tot.H q) :
    (outerRoofEquiv s V W h (n + q)).symm (PR.mapH n q x a) =
      PA.mapH n q ((outerRoofEquiv s V W h n).symm x) a := by
  apply (outerRoofEquiv s V W h (n + q)).injective
  rw [LinearEquiv.apply_symm_apply,
    outerRoofEquiv_cup_right_of_extensions s V W PA PS PR hPA hPS hPR,
    LinearEquiv.apply_symm_apply]

end Roof

end Slotwise

/-! ## Section 4: Graded outer right-cup pairings -/

section Pairings

variable {K : Type} [CommRing K]

private theorem totSingle_add (B : KBicomplex K) {n p q : ℕ} (h : p + q = n)
    (x y : B.obj p q) : B.totSingle h (x + y) = B.totSingle h x + B.totSingle h y := by
  funext r b e
  simp only [KBicomplex.totSingle, Pi.add_apply]
  split_ifs with hp hq
  · subst r b
    rfl
  · exact (add_zero (0 : B.obj r b)).symm
  · exact (add_zero (0 : B.obj r b)).symm

private theorem totSingle_sum (B : KBicomplex K) (n : ℕ) (x : B.totObj n) :
    ∑ p : Fin (n + 1), B.totSingle (by omega : p.val + (n - p.val) = n)
      (x p.val (n - p.val) ⟨by omega⟩) = x := by
  funext p q e
  have hpq := e.down
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
  · have hq : n - p = q := by omega
    subst q
    exact B.totSingle_self _ _
  · intro b _ hb
    exact B.totSingle_ne_p _ _ _ (by simpa only [ne_eq, Fin.ext_iff] using hb.symm)
  · simp

private theorem totSingle_zero (B : KBicomplex K) {n p q : ℕ} (h : p + q = n) :
    B.totSingle h 0 = 0 := by
  funext r b e
  simp only [KBicomplex.totSingle, Pi.zero_apply]
  split_ifs with hp hq
  · subst r b
    rfl
  · rfl
  · rfl

private theorem totSingle_smul (B : KBicomplex K) {n p q : ℕ} (h : p + q = n)
    (k : ℤ) (x : B.obj p q) : B.totSingle h (k • x) = k • B.totSingle h x := by
  funext r b e
  simp only [KBicomplex.totSingle, Pi.smul_apply]
  split_ifs with hp hq
  · subst r b
    rfl
  · exact (smul_zero k).symm
  · exact (smul_zero k).symm

private theorem tot_linear_ext (B : KBicomplex K) {M : Type} [AddCommGroup M] [Module K M]
    (n : ℕ) (f g : B.totObj n →ₗ[K] M)
    (h : ∀ p q (e : p + q = n) v, f (B.totSingle e v) = g (B.totSingle e v)) : f = g := by
  ext x
  rw [← totSingle_sum B n x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ h _ _ _ _

private theorem totD_single (B : KBicomplex K) {n p q : ℕ} (e : p + q = n)
    (x : B.obj p q) :
    B.totD n (B.totSingle e x) =
      B.totSingle (by omega : (p + 1) + q = n + 1) (B.dH p q x) +
        (-1 : ℤ) ^ p • B.totSingle (by omega : p + (q + 1) = n + 1) (B.dV p q x) := by
  funext r b h
  have he := h.down
  by_cases hr : r = p + 1
  · have hb : b = q := by omega
    subst r b
    cases q <;> simp [KBicomplex.totSingle, KBicomplex.totD_succ_zero,
      KBicomplex.totD_succ_succ]
  · by_cases hr' : r = p
    · have hb : b = q + 1 := by omega
      subst r b
      cases p <;> simp [KBicomplex.totSingle, KBicomplex.totD_zero_succ,
        KBicomplex.totD_succ_succ]
    · cases r with
      | zero =>
        cases b with
        | zero => omega
        | succ b => simp [KBicomplex.totSingle, hr', KBicomplex.totD_zero_succ]
      | succ r =>
        have hne : r ≠ p := by omega
        cases b <;> simp [KBicomplex.totSingle, hr', hne,
          KBicomplex.totD_succ_zero, KBicomplex.totD_succ_succ]

private def singleLin (B : KBicomplex K) {n p q : ℕ} (h : p + q = n) :
    B.obj p q →ₗ[K] B.totObj n where
  toFun := B.totSingle h
  map_add' := totSingle_add B h
  map_smul' k x := by
    funext r b e
    simp only [KBicomplex.totSingle, Pi.smul_apply]
    split_ifs with hp hq
    · subst r b
      rfl
    · exact (smul_zero k).symm
    · exact (smul_zero k).symm

private def evalLin (B : KBicomplex K) {n p q : ℕ} (h : p + q = n) :
    B.totObj n →ₗ[K] B.obj p q where
  toFun x := x p q ⟨h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def totalProduct (A B C : KBicomplex K)
    (P : ∀ p q r t, A.obj p q →ₗ[K] B.obj r t →ₗ[K] C.obj (p + r) (q + t))
    (m n : ℕ) : A.totObj m →ₗ[K] B.totObj n →ₗ[K] C.totObj (m + n) :=
  ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
    ((P i.val (m - i.val) j.val (n - j.val)).compl₁₂
      (evalLin A (by omega)) (evalLin B (by omega))).compr₂
        (singleLin C (by omega))

private theorem totalProduct_apply (A B C : KBicomplex K)
    (P : ∀ p q r t, A.obj p q →ₗ[K] B.obj r t →ₗ[K] C.obj (p + r) (q + t))
    (m n : ℕ) (x : A.totObj m) (y : B.totObj n) :
    totalProduct A B C P m n x y =
      ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
        C.totSingle (by omega : (i.val + j.val) + ((m - i.val) + (n - j.val)) = m + n)
          (P i.val (m - i.val) j.val (n - j.val)
            (x i.val (m - i.val) ⟨by omega⟩) (y j.val (n - j.val) ⟨by omega⟩)) := by
  simp only [totalProduct, LinearMap.sum_apply, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, singleLin, evalLin, LinearMap.coe_mk, AddHom.coe_mk]

private theorem totalProduct_single (A B C : KBicomplex K)
    (P : ∀ p q r t, A.obj p q →ₗ[K] B.obj r t →ₗ[K] C.obj (p + r) (q + t))
    {m n p q r t : ℕ} (hm : p + q = m) (hn : r + t = n)
    (x : A.obj p q) (y : B.obj r t) :
    totalProduct A B C P m n (A.totSingle hm x) (B.totSingle hn y) =
      C.totSingle (by omega : (p + r) + (q + t) = m + n) (P p q r t x y) := by
  rw [totalProduct_apply]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (m + 1))]
  · rw [Finset.sum_eq_single (⟨r, by omega⟩ : Fin (n + 1))]
    · have hq : m - p = q := by omega
      have ht : n - r = t := by omega
      subst q t
      simp only [KBicomplex.totSingle_self]
    · intro j _ hj
      rw [B.totSingle_ne_p hn y _ (by simpa only [ne_eq, Fin.ext_iff] using hj),
        map_zero, totSingle_zero]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [A.totSingle_ne_p hm x _ (by simpa only [ne_eq, Fin.ext_iff] using hi),
      map_zero, LinearMap.zero_apply, totSingle_zero]
  · simp

private theorem cast_single (B : KBicomplex K) {m n p q : ℕ}
    (h : m = n) (e : p + q = m) (x : B.obj p q) :
    cechTotCast B h (B.totSingle e x) = B.totSingle (e.trans h) x := by
  subst n
  rfl

private theorem totalProduct_d_single (A B C : KBicomplex K)
    (mul : ∀ p q r t, A.obj p q →ₗ[K] B.obj r t →ₗ[K] C.obj (p + r) (q + t))
    (hH : ∀ p q r t x y,
      C.totSingle (by omega : (p + r + 1) + (q + t) = (p + q) + (r + t) + 1)
          (C.dH (p + r) (q + t) (mul p q r t x y)) =
        C.totSingle (by omega : ((p + 1) + r) + (q + t) = (p + q) + (r + t) + 1)
          (mul (p + 1) q r t (A.dH p q x) y) +
        (-1 : ℤ) ^ (p + q) •
          C.totSingle (by omega : (p + (r + 1)) + (q + t) = (p + q) + (r + t) + 1)
            (mul p q (r + 1) t x (B.dH r t y)))
    (hV : ∀ p q r t x y,
      (-1 : ℤ) ^ (p + r) •
        C.totSingle (by omega : (p + r) + (q + t + 1) = (p + q) + (r + t) + 1)
          (C.dV (p + r) (q + t) (mul p q r t x y)) =
        (-1 : ℤ) ^ p •
          C.totSingle (by omega : (p + r) + ((q + 1) + t) = (p + q) + (r + t) + 1)
            (mul p (q + 1) r t (A.dV p q x) y) +
        (-1 : ℤ) ^ (p + q) • (-1 : ℤ) ^ r •
          C.totSingle (by omega : (p + r) + (q + (t + 1)) = (p + q) + (r + t) + 1)
            (mul p q r (t + 1) x (B.dV r t y)))
    {m n p q r t : ℕ} (hm : p + q = m) (hn : r + t = n)
    (x : A.obj p q) (y : B.obj r t) :
    C.totD (m + n) (totalProduct A B C mul m n (A.totSingle hm x) (B.totSingle hn y)) =
      cechTotCast C (by omega : (m + 1) + n = m + n + 1)
        (totalProduct A B C mul (m + 1) n (A.totD m (A.totSingle hm x)) (B.totSingle hn y)) +
      (-1 : ℤ) ^ m • totalProduct A B C mul m (n + 1) (A.totSingle hm x)
        (B.totD n (B.totSingle hn y)) := by
  subst m n
  rw [totalProduct_single, totD_single, totD_single, totD_single]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
    totalProduct_single, cast_single, smul_add]
  rw [hH, hV]
  abel

private theorem totalProduct_d (A B C : KBicomplex K)
    (mul : ∀ p q r t, A.obj p q →ₗ[K] B.obj r t →ₗ[K] C.obj (p + r) (q + t))
    (hH : ∀ p q r t x y,
      C.totSingle (by omega : (p + r + 1) + (q + t) = (p + q) + (r + t) + 1)
          (C.dH (p + r) (q + t) (mul p q r t x y)) =
        C.totSingle (by omega : ((p + 1) + r) + (q + t) = (p + q) + (r + t) + 1)
          (mul (p + 1) q r t (A.dH p q x) y) +
        (-1 : ℤ) ^ (p + q) •
          C.totSingle (by omega : (p + (r + 1)) + (q + t) = (p + q) + (r + t) + 1)
            (mul p q (r + 1) t x (B.dH r t y)))
    (hV : ∀ p q r t x y,
      (-1 : ℤ) ^ (p + r) •
        C.totSingle (by omega : (p + r) + (q + t + 1) = (p + q) + (r + t) + 1)
          (C.dV (p + r) (q + t) (mul p q r t x y)) =
        (-1 : ℤ) ^ p •
          C.totSingle (by omega : (p + r) + ((q + 1) + t) = (p + q) + (r + t) + 1)
            (mul p (q + 1) r t (A.dV p q x) y) +
        (-1 : ℤ) ^ (p + q) • (-1 : ℤ) ^ r •
          C.totSingle (by omega : (p + r) + (q + (t + 1)) = (p + q) + (r + t) + 1)
            (mul p q r (t + 1) x (B.dV r t y)))
    (m n : ℕ) (x : A.totObj m) (y : B.totObj n) :
    C.totD (m + n) (totalProduct A B C mul m n x y) =
      cechTotCast C (by omega : (m + 1) + n = m + n + 1)
        (totalProduct A B C mul (m + 1) n (A.totD m x) y) +
      (-1 : ℤ) ^ m • totalProduct A B C mul m (n + 1) x (B.totD n y) := by
  rw [← totSingle_sum A m x, ← totSingle_sum B n y]
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact totalProduct_d_single A B C mul hH hV _ _ _ _

variable {X : Scheme}

private abbrev GForm (A : ℕ → LinearSections K X) (U : X.Opens) (p : ℕ) := (A p).obj U
private abbrev GObj (A : ℕ → LinearSections K X) {k : ℕ}
    (W : Fin k → X.Opens) (p q : ℕ) := (A p).cochains W q
private abbrev GRes (A : ℕ → LinearSections K X) {U T : X.Opens}
    (h : T ≤ U) (p : ℕ) := (A p).res h
private abbrev GDelta (A : ℕ → LinearSections K X) {k : ℕ}
    (W : Fin k → X.Opens) (p q : ℕ) := (A p).delta W q

private theorem gRes_comp (A : ℕ → LinearSections K X) {U T S : X.Opens}
    (h : T ≤ U) (h' : S ≤ T) (p : ℕ) (x : GForm A U p) :
    GRes A h' p (GRes A h p x) = GRes A (h'.trans h) p x :=
  (A p).res_comp h h' x

private theorem gRes_cochain_congr (A : ℕ → LinearSections K X) {k : ℕ}
    (W : Fin k → X.Opens) {p q : ℕ} (x : GObj A W p q)
    {α β : Fin (q + 1) → Fin k} (e : α = β) {T : X.Opens}
    (h : T ≤ opensInter W α) (h' : T ≤ opensInter W β) :
    GRes A h p (x α) = GRes A h' p (x β) := by
  subst β
  rfl

private theorem inter_finCongr {k q₁ q₂ : ℕ} (W : Fin k → X.Opens)
    (α : Fin (q₂ + 1) → Fin k) (h : q₁ + 1 = q₂ + 1) :
    opensInter W α = opensInter W (α ∘ finCongr h) := by
  cases h
  rfl

private theorem gMul_zsmul_left {A B C : ℕ → LinearSections K X}
    (mul : ∀ U p q, GForm A U p →ₗ[K] GForm B U q →ₗ[K] GForm C U (p + q))
    (U : X.Opens) (p q : ℕ) (n : ℤ) (x : GForm A U p) (y : GForm B U q) :
    mul U p q (n • x) y = n • mul U p q x y :=
  LinearMap.congr_fun (map_zsmul (mul U p q) n x) y

private theorem gMul_zsmul_right {A B C : ℕ → LinearSections K X}
    (mul : ∀ U p q, GForm A U p →ₗ[K] GForm B U q →ₗ[K] GForm C U (p + q))
    (U : X.Opens) (p q : ℕ) (n : ℤ) (x : GForm A U p) (y : GForm B U q) :
    mul U p q x (n • y) = n • mul U p q x y :=
  map_zsmul (mul U p q x) n y

private lemma awPair_delta {A B C : ℕ → LinearSections K X}
    (mul : ∀ U p q, GForm A U p →ₗ[K] GForm B U q →ₗ[K] GForm C U (p + q))
    (hnat : ∀ {U T} (h : T ≤ U) p q x y,
      GRes C h (p + q) (mul U p q x y) = mul T p q (GRes A h p x) (GRes B h q y))
    {k : ℕ} (W : Fin k → X.Opens) (p₁ q₁ p₂ q₂ : ℕ)
    (x : GObj A W p₁ q₁) (y : GObj B W p₂ q₂)
    (α : Fin ((q₁ + q₂ + 1) + 1) → Fin k) :
    GDelta C W (p₁ + p₂) (q₁ + q₂)
        (fun γ => mul (opensInter W γ) p₁ p₂
          (GRes A (opensInter_le_awFront W γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (GRes B (opensInter_le_awBack W γ) p₂ (y (γ ∘ awBack q₁ q₂)))) α =
      mul (opensInter W α) p₁ p₂
        (GRes A ((le_of_eq (inter_finCongr W α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awFront W (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
          (GDelta A W p₁ q₁ x ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂)))
        (GRes B ((le_of_eq (inter_finCongr W α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awBack W (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₂
          (y ((α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂))) +
      (-1 : ℤ) ^ q₁ •
        mul (opensInter W α) p₁ p₂
          (GRes A (opensInter_le_awFront W (q₁ := q₁) (q₂ := q₂ + 1) α) p₁
            (x (α ∘ awFront q₁ (q₂ + 1))))
          (GRes B (opensInter_le_awBack W (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
            (GDelta B W p₂ q₂ y (α ∘ awBack q₁ (q₂ + 1)))) := by
  let T : Fin ((q₁ + q₂ + 1) + 1) → GForm C (opensInter W α) (p₁ + p₂) := fun k =>
    (-1 : ℤ) ^ k.1 •
      mul (opensInter W α) p₁ p₂
        (GRes A ((opensInter_le_face W α k).trans (opensInter_le_awFront W (α ∘ k.succAbove)))
          p₁ (x ((α ∘ k.succAbove) ∘ awFront q₁ q₂)))
        (GRes B ((opensInter_le_face W α k).trans (opensInter_le_awBack W (α ∘ k.succAbove)))
          p₂ (y ((α ∘ k.succAbove) ∘ awBack q₁ q₂)))
  have hLHS : GDelta C W (p₁ + p₂) (q₁ + q₂)
      (fun γ => mul (opensInter W γ) p₁ p₂
        (GRes A (opensInter_le_awFront W γ) p₁ (x (γ ∘ awFront q₁ q₂)))
        (GRes B (opensInter_le_awBack W γ) p₂ (y (γ ∘ awBack q₁ q₂)))) α =
      ∑ k : Fin ((q₁ + q₂ + 1) + 1), T k := by
    change ∑ k : Fin ((q₁ + q₂ + 1) + 1), (-1 : ℤ) ^ k.1 •
        GRes C (opensInter_le_face W α k) (p₁ + p₂)
          (mul _ p₁ p₂ _ _) = _
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hnat, gRes_comp, gRes_comp]
  have hLHS_split : ∑ k : Fin ((q₁ + q₂ + 1) + 1), T k =
      (∑ i : Fin (q₁ + 1), T ⟨i.1, by omega⟩) +
      (∑ j : Fin (q₂ + 1), T ⟨q₁ + 1 + j.1, by omega⟩) := by
    let e : Fin (q₁ + 1) ⊕ Fin (q₂ + 1) ≃ Fin ((q₁ + q₂ + 1) + 1) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Fintype.sum_equiv e (fun z => T (e z)) T (fun _ => rfl), Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => congrArg T (Fin.ext (by simp [e]))
    · refine Finset.sum_congr rfl fun j _ => congrArg T (Fin.ext (by simp [e]))
  let M : GForm C (opensInter W α) (p₁ + p₂) :=
    (-1 : ℤ) ^ (q₁ + 1) •
      mul (opensInter W α) p₁ p₂
        (GRes A (le_iInf fun r : Fin (q₁ + 1) => opensInter_le W α ⟨r.1, by omega⟩)
          p₁ (x (fun r => α ⟨r.1, by omega⟩)))
        (GRes B (le_iInf fun r : Fin (q₂ + 1) => opensInter_le W α ⟨q₁ + 1 + r.1, by omega⟩)
          p₂ (y (fun r => α ⟨q₁ + 1 + r.1, by omega⟩)))
  have hR1 :
      mul (opensInter W α) p₁ p₂
        (GRes A ((le_of_eq (inter_finCongr W α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awFront W (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
          (GDelta A W p₁ q₁ x ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂)))
        (GRes B ((le_of_eq (inter_finCongr W α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awBack W (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₂
          (y ((α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂))) =
      (∑ i : Fin (q₁ + 1), T ⟨i.1, by omega⟩) + M := by
    change mul _ p₁ p₂
        (GRes A ((le_of_eq (inter_finCongr W α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
            (opensInter_le_awFront W (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
          (∑ i : Fin (q₁ + 2), _)) _ = _
    rw [map_sum, LinearMap.map_sum₂, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, gMul_zsmul_left, gRes_comp]
      dsimp only [T]
      have hf1 : ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂) ∘ i.castSucc.succAbove =
          (α ∘ (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awFront q₁ q₂ := by
        funext r
        dsimp only [Function.comp_apply, awFront, finCongr]
        by_cases hlt : r.castSucc < i.castSucc
        · have hlt' : (⟨r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc <
              (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) := by
            change r.1 < i.1; exact hlt
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
          congr 1
        · have hge : i.castSucc ≤ r.castSucc := le_of_not_gt hlt
          have hge' : (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) ≤
              (⟨r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc := by
            change i.1 ≤ r.1; exact hge
          rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge']
          congr 1
      have hf2 : (α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂ =
          (α ∘ (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awBack q₁ q₂ := by
        funext r
        dsimp only [Function.comp_apply, awBack, finCongr]
        have hge : (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) ≤
            (⟨q₁ + r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc := by
          change i.1 ≤ q₁ + r.1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        congr 1; apply Fin.ext; change q₁ + 1 + r.1 = (q₁ + r.1) + 1; omega
      exact congrArg ((-1 : ℤ) ^ i.1 • ·)
        (congrArg₂ (fun a b => mul (opensInter W α) p₁ p₂ a b)
          (gRes_cochain_congr A W x hf1 _ _)
          (gRes_cochain_congr B W y hf2 _ _))
    · rw [map_zsmul, gMul_zsmul_left, gRes_comp]
      dsimp only [M]
      have hval : (Fin.last (q₁ + 1)).1 = q₁ + 1 := rfl
      rw [hval]
      have hf1 : ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂) ∘ (Fin.last (q₁ + 1)).succAbove =
          (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) := by
        funext r
        simp [awFront, finCongr, Fin.succAbove_last]
      have hf2 : (α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂ =
          (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) := by
        funext r
        simp [awBack, finCongr]
      have hle1 : opensInter W α ≤ opensInter W (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) :=
        fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le W α ⟨r.1, by omega⟩ hx
      have hle2 : opensInter W α ≤ opensInter W (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) :=
        fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le W α ⟨q₁ + 1 + r.1, by omega⟩ hx
      exact congrArg ((-1 : ℤ) ^ (q₁ + 1) • ·)
        (congrArg₂ (fun a b => mul (opensInter W α) p₁ p₂ a b)
          (gRes_cochain_congr A W x hf1 _ hle1)
          (gRes_cochain_congr B W y hf2 _ hle2))
  have hR2 :
      (-1 : ℤ) ^ q₁ •
        mul (opensInter W α) p₁ p₂
          (GRes A (opensInter_le_awFront W (q₁ := q₁) (q₂ := q₂ + 1) α) p₁
            (x (α ∘ awFront q₁ (q₂ + 1))))
          (GRes B (opensInter_le_awBack W (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
            (GDelta B W p₂ q₂ y (α ∘ awBack q₁ (q₂ + 1)))) =
      (-M) + (∑ j : Fin (q₂ + 1), T ⟨q₁ + 1 + j.1, by omega⟩) := by
    change (-1 : ℤ) ^ q₁ • mul _ p₁ p₂ _
        (GRes B (opensInter_le_awBack W (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
          (∑ j : Fin (q₂ + 2), _)) = _
    rw [map_sum, map_sum, Fin.sum_univ_succ, smul_add, Finset.smul_sum]
    congr 1
    · rw [map_zsmul, gMul_zsmul_right, Fin.val_zero, pow_zero, one_zsmul,
          gRes_comp]
      dsimp only [M]
      have hsign : -((-1 : ℤ) ^ (q₁ + 1)) = (-1 : ℤ) ^ q₁ := by
        rw [pow_succ, mul_neg_one, neg_neg]
      rw [← neg_smul, hsign]
      have hf1 : α ∘ awFront q₁ (q₂ + 1) = (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) := by
        funext r; rfl
      have hf2 : (α ∘ awBack q₁ (q₂ + 1)) ∘ (0 : Fin (q₂ + 2)).succAbove =
          (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) := by
        funext r
        simp only [Function.comp_apply, awBack, Fin.succAbove_zero, Fin.val_succ]
        congr 1; apply Fin.ext; change q₁ + (r.1 + 1) = q₁ + 1 + r.1; omega
      have hle1 : opensInter W α ≤ opensInter W (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) :=
        fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le W α ⟨r.1, by omega⟩ hx
      have hle2 : opensInter W α ≤ opensInter W (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) :=
        fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le W α ⟨q₁ + 1 + r.1, by omega⟩ hx
      exact congrArg ((-1 : ℤ) ^ q₁ • ·)
        (congrArg₂ (fun a b => mul (opensInter W α) p₁ p₂ a b)
          (gRes_cochain_congr A W x hf1 _ hle1)
          (gRes_cochain_congr B W y hf2 _ hle2))
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, gMul_zsmul_right, ← mul_zsmul, ← pow_add,
          gRes_comp]
      dsimp only [T]
      have hsign : (-1 : ℤ) ^ (q₁ + j.succ.1) = (-1 : ℤ) ^ (q₁ + 1 + j.1) := by
        congr 1; simp [Fin.val_succ]; omega
      have hf1 : α ∘ awFront q₁ (q₂ + 1) =
          (α ∘ (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awFront q₁ q₂ := by
        funext r
        dsimp only [Function.comp_apply, awFront]
        have hlt : (⟨r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc <
            (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) := by
          change r.1 < q₁ + 1 + j.1; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
        rfl
      have hf2 : (α ∘ awBack q₁ (q₂ + 1)) ∘ j.succ.succAbove =
          (α ∘ (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awBack q₁ q₂ := by
        funext r
        dsimp only [Function.comp_apply, awBack]
        by_cases hlt : r.castSucc < j.succ
        · have hlt' : (⟨q₁ + r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc <
              (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) := by
            have hltv : r.1 < j.1 + 1 := hlt
            change q₁ + r.1 < q₁ + 1 + j.1; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
          rfl
        · have hge : j.succ ≤ r.castSucc := le_of_not_gt hlt
          have hge' : (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) ≤
              (⟨q₁ + r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc := by
            have hgev : j.1 + 1 ≤ r.1 := hge
            change q₁ + 1 + j.1 ≤ q₁ + r.1; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge']
          congr 1
      exact congrArg₂ (· • ·) hsign
        (congrArg₂ (fun a b => mul (opensInter W α) p₁ p₂ a b)
          (gRes_cochain_congr A W x hf1 _ _)
          (gRes_cochain_congr B W y hf2 _ _))
  rw [hLHS, hLHS_split, hR1, hR2]
  have hadd : ∀ {G : Type} [AddCommGroup G] (a b m : G), a + b = (a + m) + (-m + b) :=
    fun a b m => by abel
  exact hadd _ _ M

private def pi₂ {I M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {T : I → Type}
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    (f : ∀ i, M →ₗ[K] N →ₗ[K] T i) : M →ₗ[K] N →ₗ[K] ∀ i, T i :=
  LinearMap.mk₂ K (fun x y i ↦ f i x y)
    (fun x y z ↦ funext fun i ↦ (f i).map_add₂ x y z)
    (fun k x y ↦ funext fun i ↦ (f i).map_smul₂ k x y)
    (fun x y z ↦ funext fun i ↦ (f i x).map_add y z)
    (fun k x y ↦ funext fun i ↦ (f i x).map_smul k y)

private def evalRes (S : ℕ → LinearSections K X) {k q r : ℕ}
    (W : Fin k → X.Opens) (α : Fin (q + 1) → Fin k)
    (f : Fin (r + 1) → Fin (q + 1)) (p : ℕ) :
    (S p).cochains W r →ₗ[K] (S p).obj (opensInter W α) where
  toFun x := (S p).res (le_iInf fun i ↦ opensInter_le W α (f i)) (x (α ∘ f))
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

private def pairOuter {A B C : ℕ → LinearSections K X}
    (P : ∀ U p r, GForm A U p →ₗ[K] GForm B U r →ₗ[K] GForm C U (p + r))
    {k : ℕ} (W : Fin k → X.Opens) (p q r t : ℕ) :
    GObj A W p q →ₗ[K] GObj B W r t →ₗ[K] GObj C W (p + r) (q + t) :=
  pi₂ fun α ↦ (-1 : ℤ) ^ (q * r) •
    ((P (opensInter W α) p r).compl₁₂
      (evalRes A W α (awFront q t) p)
      (evalRes B W α (awBack q t) r))

private def gCast (A : ℕ → LinearSections K X) (U : X.Opens) {p q : ℕ}
    (h : p = q) : GForm A U p →ₗ[K] GForm A U q := h ▸ LinearMap.id

private theorem single_cast (B : KBicomplex K) {N p p' q : ℕ}
    (e : p = p') (h : p + q = N) (x : B.obj p q) :
    B.totSingle (by omega : p' + q = N)
      (Eq.ndrec (motive := fun z ↦ B.obj z q) x e) = B.totSingle h x := by
  subst p'
  rfl

private theorem awFormSign (p q r : ℕ) :
    (-1 : ℤ) ^ (q * r) * (-1 : ℤ) ^ p =
      (-1 : ℤ) ^ (p + q) * (-1 : ℤ) ^ (q * (r + 1)) := by
  rw [← pow_add, ← pow_add]
  conv_rhs =>
    rw [show p + q + q * (r + 1) = q * r + p + 2 * q by ring,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem pairOuter_horizontal (S T R : SectionsComplex K X)
    (mul : ∀ U p q, GForm S.sections U p →ₗ[K] GForm T.sections U q →ₗ[K] GForm R.sections U (p + q))
    (hleib : ∀ U p q x y, R.d (p + q) U (mul U p q x y) =
      gCast R.sections U (by omega : (p + 1) + q = (p + q) + 1)
        (mul U (p + 1) q (S.d p U x) y) +
      (-1 : ℤ) ^ p • mul U p (q + 1) x (T.d q U y))
    {k : ℕ} (W : Fin k → X.Opens) (p q r t : ℕ)
    (x : GObj S.sections W p q) (y : GObj T.sections W r t)
    (α : Fin (q + t + 1) → Fin k) :
    R.d (p + r) (opensInter W α) (pairOuter mul W p q r t x y α) =
      gCast R.sections (opensInter W α) (by omega : (p + 1) + r = p + r + 1)
        (pairOuter mul W (p + 1) q r t ((S.outer W).dH p q x) y α) +
      (-1 : ℤ) ^ (p + q) • pairOuter mul W p q (r + 1) t x
        ((T.outer W).dH r t y) α := by
  change R.d (p + r) _ ((-1 : ℤ) ^ (q * r) • mul _ p r
      (GRes S.sections _ p (x (α ∘ awFront q t)))
      (GRes T.sections _ r (y (α ∘ awBack q t)))) =
    gCast R.sections _ _ ((-1 : ℤ) ^ (q * r) • mul _ (p + 1) r
      (GRes S.sections _ (p + 1) (S.d p _ (x (α ∘ awFront q t))))
      (GRes T.sections _ r (y (α ∘ awBack q t)))) +
    (-1 : ℤ) ^ (p + q) • ((-1 : ℤ) ^ (q * (r + 1)) • mul _ p (r + 1)
      (GRes S.sections _ p (x (α ∘ awFront q t)))
      (GRes T.sections _ (r + 1) (T.d r _ (y (α ∘ awBack q t)))))
  rw [map_zsmul, hleib, smul_add, map_zsmul]
  dsimp only [GRes]
  erw [S.natural, T.natural]
  rw [smul_smul, smul_smul, awFormSign]

private theorem pairOuter_vertical {A B C : ℕ → LinearSections K X}
    (mul : ∀ U p q, GForm A U p →ₗ[K] GForm B U q →ₗ[K] GForm C U (p + q))
    (hnat : ∀ {U T} (h : T ≤ U) p q x y,
      GRes C h (p + q) (mul U p q x y) = mul T p q (GRes A h p x) (GRes B h q y))
    {k : ℕ} (W : Fin k → X.Opens) (p q r t : ℕ)
    (x : GObj A W p q) (y : GObj B W r t)
    (α : Fin (q + t + 1 + 1) → Fin k) :
    (-1 : ℤ) ^ (p + r) • GDelta C W (p + r) (q + t)
        (pairOuter mul W p q r t x y) α =
      GRes C (le_of_eq (inter_finCongr W α
          (by omega : (q + 1) + t + 1 = q + t + 1 + 1))) (p + r)
        (pairOuter mul W p (q + 1) r t ((-1 : ℤ) ^ p • GDelta A W p q x) y
          (α ∘ finCongr (by omega))) +
      (-1 : ℤ) ^ (p + q) • pairOuter mul W p q r (t + 1) x
        ((-1 : ℤ) ^ r • GDelta B W r t y) α := by
  have he : pairOuter mul W p q r t x y =
      (-1 : ℤ) ^ (q * r) • (fun γ ↦ mul (opensInter W γ) p r
        (GRes A (opensInter_le_awFront W γ) p (x (γ ∘ awFront q t)))
        (GRes B (opensInter_le_awBack W γ) r (y (γ ∘ awBack q t)))) := rfl
  rw [he, map_zsmul]
  change (-1 : ℤ) ^ (p + r) • (-1 : ℤ) ^ (q * r) •
    (_ : GForm C (opensInter W α) (p + r)) = _
  rw [awPair_delta mul hnat, smul_add, smul_add]
  change _ = GRes C _ (p + r) ((-1 : ℤ) ^ ((q + 1) * r) • mul _ p r
      (GRes A _ p ((-1 : ℤ) ^ p • GDelta A W p q x _)) (GRes B _ r (y _))) +
    (-1 : ℤ) ^ (p + q) • (-1 : ℤ) ^ (q * r) • mul _ p r
      (GRes A _ p (x _)) (GRes B _ r ((-1 : ℤ) ^ r • GDelta B W r t y _))
  rw [map_zsmul, hnat]
  erw [gRes_comp, gRes_comp]
  simp only [map_zsmul, LinearMap.smul_apply]
  congr 1
  · simp only [smul_smul, ← pow_add]
    congr 1
    congr 1
    ring
  · simp only [smul_smul, ← pow_add]
    congr 1
    congr 1
    ring

private theorem formCast_pi {A : ℕ → LinearSections K X} {k p p' q : ℕ}
    (W : Fin k → X.Opens) (e : p = p') (x : GObj A W p q) :
    Eq.ndrec (motive := fun z ↦ GObj A W z q) x e =
      fun α ↦ gCast A (opensInter W α) e (x α) := by
  subst p'
  rfl

private def tupleCast {A : ℕ → LinearSections K X} {k q q' : ℕ}
    (W : Fin k → X.Opens) (p : ℕ) (e : q = q') (x : GObj A W p q) : GObj A W p q' :=
  fun α ↦ GRes A (le_of_eq (inter_finCongr W α (congrArg (· + 1) e))) p
    (x (α ∘ finCongr (congrArg (· + 1) e)))

private theorem tupleCast_eq {A : ℕ → LinearSections K X} {k p q q' : ℕ}
    (W : Fin k → X.Opens) (e : q = q') (x : GObj A W p q) :
    tupleCast W p e x = (e ▸ x : GObj A W p q') := by
  subst q'
  funext α
  exact (A p).res_id _ _

private theorem single_qcast (B : KBicomplex K) {N p q q' : ℕ}
    (e : q = q') (h : p + q = N) (x : B.obj p q) :
    B.totSingle (by omega : p + q' = N) (e ▸ x) = B.totSingle h x := by
  subst q'
  rfl

section OuterBProduct

attribute [local irreducible] pairOuter

private theorem outerBProduct_horizontal (S T R : SectionsComplex K X)
    (mul : ∀ U p q, GForm S.sections U p →ₗ[K] GForm T.sections U q →ₗ[K] GForm R.sections U (p + q))
    (hleib : ∀ U p q x y, R.d (p + q) U (mul U p q x y) =
      gCast R.sections U (by omega : (p + 1) + q = (p + q) + 1)
        (mul U (p + 1) q (S.d p U x) y) +
      (-1 : ℤ) ^ p • mul U p (q + 1) x (T.d q U y))
    {k : ℕ} (W : Fin k → X.Opens) (p q r t : ℕ)
    (x : (S.outer W).obj p q) (y : (T.outer W).obj r t) :
    (R.outer W).totSingle (by omega : (p + r + 1) + (q + t) = (p + q) + (r + t) + 1)
        ((R.outer W).dH (p + r) (q + t) (pairOuter mul W p q r t x y)) =
      (R.outer W).totSingle (by omega : ((p + 1) + r) + (q + t) = (p + q) + (r + t) + 1)
        (pairOuter mul W (p + 1) q r t ((S.outer W).dH p q x) y) +
      (-1 : ℤ) ^ (p + q) •
        (R.outer W).totSingle (by omega : (p + (r + 1)) + (q + t) = (p + q) + (r + t) + 1)
          (pairOuter mul W p q (r + 1) t x ((T.outer W).dH r t y)) := by
  change GObj S.sections W p q at x
  change GObj T.sections W r t at y
  have he : (R.outer W).dH (p + r) (q + t)
      (pairOuter mul W p q r t x y) =
    Eq.ndrec (motive := fun z ↦ GObj R.sections W z (q + t))
      (pairOuter mul W (p + 1) q r t ((S.outer W).dH p q x) y)
      (Nat.succ_add p r) +
    (-1 : ℤ) ^ (p + q) • pairOuter mul W p q (r + 1) t x
      ((T.outer W).dH r t y) := by
    erw [formCast_pi]
    funext α
    exact pairOuter_horizontal S T R mul hleib W p q r t x y α
  erw [he]
  erw [totSingle_add, totSingle_smul, single_cast]

private theorem outerBProduct_vertical (S T R : SectionsComplex K X)
    (mul : ∀ U p q, GForm S.sections U p →ₗ[K] GForm T.sections U q →ₗ[K] GForm R.sections U (p + q))
    (hnat : ∀ {U T'} (h : T' ≤ U) p q x y,
      GRes R.sections h (p + q) (mul U p q x y) =
        mul T' p q (GRes S.sections h p x) (GRes T.sections h q y))
    {k : ℕ} (W : Fin k → X.Opens) (p q r t : ℕ)
    (x : (S.outer W).obj p q) (y : (T.outer W).obj r t) :
    (-1 : ℤ) ^ (p + r) •
      (R.outer W).totSingle (by omega : (p + r) + (q + t + 1) = (p + q) + (r + t) + 1)
        ((R.outer W).dV (p + r) (q + t) (pairOuter mul W p q r t x y)) =
      (-1 : ℤ) ^ p •
        (R.outer W).totSingle (by omega : (p + r) + ((q + 1) + t) = (p + q) + (r + t) + 1)
          (pairOuter mul W p (q + 1) r t ((S.outer W).dV p q x) y) +
      (-1 : ℤ) ^ (p + q) • (-1 : ℤ) ^ r •
        (R.outer W).totSingle (by omega : (p + r) + (q + (t + 1)) = (p + q) + (r + t) + 1)
          (pairOuter mul W p q r (t + 1) x ((T.outer W).dV r t y)) := by
  change GObj S.sections W p q at x
  change GObj T.sections W r t at y
  have he : (-1 : ℤ) ^ (p + r) • (R.outer W).dV (p + r) (q + t)
      (pairOuter mul W p q r t x y) =
    tupleCast W (p + r) (Nat.succ_add q t)
      (pairOuter mul W p (q + 1) r t
        ((-1 : ℤ) ^ p • (S.outer W).dV p q x) y) +
    (-1 : ℤ) ^ (p + q) • pairOuter mul W p q r (t + 1) x
      ((-1 : ℤ) ^ r • (T.outer W).dV r t y) := by
    funext α
    exact pairOuter_vertical mul hnat W p q r t x y α
  have ht := congrArg ((R.outer W).totSingle
    (by omega : (p + r) + (q + t + 1) = (p + q) + (r + t) + 1)) he
  rw [tupleCast_eq, totSingle_smul] at ht
  erw [totSingle_add, totSingle_smul, single_qcast] at ht
  erw [map_zsmul, LinearMap.smul_apply, map_zsmul, totSingle_smul, totSingle_smul] at ht
  exact ht

private def totalProductInt (A B C : KBicomplex K)
    (mul : ∀ p q r t, A.obj p q →ₗ[K] B.obj r t →ₗ[K] C.obj (p + r) (q + t)) : ∀ m n : ℤ,
    A.tot.obj m →ₗ[K] B.tot.obj n →ₗ[K] C.tot.obj (m + n)
  | .ofNat m, .ofNat n => totalProduct A B C mul m n
  | .negSucc _, _ => 0
  | .ofNat _, .negSucc _ => 0

private theorem objEq_totCast (B : KBicomplex K) {m n : ℕ} (h : m = n)
    (x : B.totObj m) : B.tot.objEq (congrArg Int.ofNat h) x = cechTotCast B h x := by
  subst n
  rfl

private def totalPairing (A B C : KBicomplex K)
    (mul : ∀ p q r t, A.obj p q →ₗ[K] B.obj r t →ₗ[K] C.obj (p + r) (q + t))
    (hH : ∀ p q r t x y,
      C.totSingle (by omega : (p + r + 1) + (q + t) = (p + q) + (r + t) + 1)
          (C.dH (p + r) (q + t) (mul p q r t x y)) =
        C.totSingle (by omega : ((p + 1) + r) + (q + t) = (p + q) + (r + t) + 1)
          (mul (p + 1) q r t (A.dH p q x) y) +
        (-1 : ℤ) ^ (p + q) •
          C.totSingle (by omega : (p + (r + 1)) + (q + t) = (p + q) + (r + t) + 1)
            (mul p q (r + 1) t x (B.dH r t y)))
    (hV : ∀ p q r t x y,
      (-1 : ℤ) ^ (p + r) •
        C.totSingle (by omega : (p + r) + (q + t + 1) = (p + q) + (r + t) + 1)
          (C.dV (p + r) (q + t) (mul p q r t x y)) =
        (-1 : ℤ) ^ p •
          C.totSingle (by omega : (p + r) + ((q + 1) + t) = (p + q) + (r + t) + 1)
            (mul p (q + 1) r t (A.dV p q x) y) +
        (-1 : ℤ) ^ (p + q) • (-1 : ℤ) ^ r •
          C.totSingle (by omega : (p + r) + (q + (t + 1)) = (p + q) + (r + t) + 1)
            (mul p q r (t + 1) x (B.dV r t y))) :
    KComplex.GradedPairing A.tot B.tot C.tot where
  cup := totalProductInt A B C mul
  leibniz a b x y := by
    cases a with
    | ofNat a =>
      cases b with
      | ofNat b =>
        change A.totObj a at x
        change B.totObj b at y
        change C.totD (a + b) (totalProduct A B C mul a b x y) = _
        rw [totalProduct_d A B C mul hH hV]
        congr 1
        exact (objEq_totCast C (Nat.succ_add a b) _).symm
      | negSucc b =>
        have hy : B.tot.d (Int.negSucc b) y = 0 := rfl
        have hz : totalProductInt A B C mul (Int.ofNat a + 1) (Int.negSucc b) = 0 := rfl
        rw [hz]
        simp only [hy, map_zero, totalProductInt, LinearMap.zero_apply, smul_zero, add_zero]
    | negSucc a =>
      have hx : A.tot.d (Int.negSucc a) x = 0 := rfl
      simp only [hx, map_zero, LinearMap.zero_apply, totalProductInt, smul_zero, add_zero]

end OuterBProduct

variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)

private theorem augCupSlot_add_form (U : X.Opens) (p q c : ℕ)
    (ω η : deRhamSec s U q) (x : augFixedObj s V p U c) :
    augCupSlot s V U p q c (ω + η) x =
      augCupSlot s V U p q c ω x + augCupSlot s V U p q c η x := by
  cases c with
  | zero =>
    change (-1 : ℤ) ^ (0 * q) • deRhamWedge K (Sec s U) p q x
      (deRhamSecRes s le_rfl q (ω + η)) = _
    rw [map_add, map_add, smul_add]
    rfl
  | succ c =>
    funext α
    change (-1 : ℤ) ^ ((c + 1) * q) • deRhamWedge K (Sec s _) p q (x α)
      (deRhamSecRes s _ q (ω + η)) = _
    rw [map_add, map_add, smul_add]
    rfl

private theorem augCupSlot_smul_form (U : X.Opens) (p q c : ℕ)
    (a : K) (ω : deRhamSec s U q) (x : augFixedObj s V p U c) :
    augCupSlot s V U p q c (a • ω) x = a • augCupSlot s V U p q c ω x := by
  cases c with
  | zero =>
    change (-1 : ℤ) ^ (0 * q) • deRhamWedge K (Sec s U) p q x
      (deRhamSecRes s le_rfl q (a • ω)) = _
    rw [map_smul, LinearMap.map_smul_of_tower]
    exact smul_comm _ _ _
  | succ c =>
    funext α
    change (-1 : ℤ) ^ ((c + 1) * q) • deRhamWedge K (Sec s _) p q (x α)
      (deRhamSecRes s _ q (a • ω)) = _
    rw [map_smul, LinearMap.map_smul_of_tower]
    exact smul_comm _ _ _

private def augSlotPair (U : X.Opens) (p q c : ℕ) :
    augFixedObj s V p U c →ₗ[K] deRhamSec s U q →ₗ[K]
      augFixedObj s V (p + q) U c :=
  LinearMap.mk₂ K (fun x ω ↦ augCupSlot s V U p q c ω x)
    (fun x y ω ↦ (augCupSlot s V U p q c ω).map_add x y)
    (fun a x ω ↦ (augCupSlot s V U p q c ω).map_smul a x)
    (fun x ω η ↦ augCupSlot_add_form s V U p q c ω η x)
    (fun a x ω ↦ augCupSlot_smul_form s V U p q c a ω x)

private def internalPair (U : X.Opens) (n q : ℕ) :
    (augFixedBicomplex s V U).totObj n →ₗ[K] deRhamSec s U q →ₗ[K]
      (augFixedBicomplex s V U).totObj (n + q) :=
  ∑ p : Fin (n + 1),
    ((augSlotPair s V U p.val q (n - p.val)).compl₁₂
      (evalLin (augFixedBicomplex s V U) (by omega)) LinearMap.id).compr₂
        (singleLin (augFixedBicomplex s V U) (by omega))

private theorem internalPair_apply (U : X.Opens) (n q : ℕ)
    (x : (augFixedBicomplex s V U).totObj n) (ω : deRhamSec s U q) :
    internalPair s V U n q x ω =
      internalCup q (fun p c ↦ augCupSlot s V U p q c ω) n (n + q) rfl x := by
  funext p c h
  simp only [internalPair, LinearMap.sum_apply, Finset.sum_apply]
  change (∑ i : Fin (n + 1), (augFixedBicomplex s V U).totSingle
    (by omega : (i.val + q) + (n - i.val) = n + q)
      (augCupSlot s V U i.val q (n - i.val) ω
        (x i.val (n - i.val) ⟨by omega⟩)) p c h) = _
  have helper (j d : ℕ) (he : j + q = p) (hd : d = c) (hn : j + d = n) :
      (augFixedBicomplex s V U).totSingle (by omega : (j + q) + d = n + q)
          (augCupSlot s V U j q d ω (x j d ⟨hn⟩)) p c h =
        slotEq (augFixedBicomplex s V U) he c
          (augCupSlot s V U j q c ω (x j c ⟨by omega⟩)) := by
    subst p d
    exact (augFixedBicomplex s V U).totSingle_self _ _
  by_cases hp : q ≤ p
  · rw [Finset.sum_eq_single (⟨p - q, by have := h.down; omega⟩ : Fin (n + 1))]
    · simp only [internalCup, LinearMap.coe_mk, AddHom.coe_mk, hp, dite_true]
      exact helper _ _ (Nat.sub_add_cancel hp) (by have := h.down; omega) (by have := h.down; omega)
    · intro i _ hi
      exact (augFixedBicomplex s V U).totSingle_ne_p _ _ _ (by
        simp only [ne_eq, Fin.ext_iff] at hi
        omega)
    · simp
  · simp only [internalCup, LinearMap.coe_mk, AddHom.coe_mk, hp, dite_false]
    apply Finset.sum_eq_zero
    intro i _
    exact (augFixedBicomplex s V U).totSingle_ne_p _ _ _ (by omega)

private theorem internalPair_sum (U : X.Opens) (n q : ℕ)
    (x : (augFixedBicomplex s V U).totObj n) (ω : deRhamSec s U q) :
    internalPair s V U n q x ω =
      ∑ p : Fin (n + 1), (augFixedBicomplex s V U).totSingle
        (by omega : (p.val + q) + (n - p.val) = n + q)
        (augCupSlot s V U p.val q (n - p.val) ω
          (x p.val (n - p.val) ⟨by omega⟩)) := by
  simp only [internalPair, LinearMap.sum_apply]
  rfl

private theorem internalPair_single (U : X.Opens) {n p c : ℕ}
    (hn : p + c = n) (q : ℕ) (x : augFixedObj s V p U c)
    (ω : deRhamSec s U q) :
    internalPair s V U n q ((augFixedBicomplex s V U).totSingle hn x) ω =
      (augFixedBicomplex s V U).totSingle (by omega : (p + q) + c = n + q)
        (augCupSlot s V U p q c ω x) := by
  rw [internalPair_sum, Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
  · have hc : n - p = c := by omega
    subst c
    erw [KBicomplex.totSingle_self]
  · intro i _ hi
    erw [(augFixedBicomplex s V U).totSingle_ne_p hn x _
      (by simpa only [ne_eq, Fin.ext_iff] using hi), map_zero, totSingle_zero]
  · simp

private theorem single_slotEq (B : KBicomplex K) {n p r c : ℕ}
    (e : p = r) (hn : p + c = n) (hn' : r + c = n) (x : B.obj p c) :
    B.totSingle hn' (slotEq B e c x) = B.totSingle hn x := by
  subst r
  rfl

private theorem internalPair_d_single (U : X.Opens) {n p c : ℕ}
    (hn : p + c = n) (q : ℕ) (x : augFixedObj s V p U c)
    (ω : deRhamSec s U q) :
    (augFixedBicomplex s V U).totD (n + q)
        (internalPair s V U n q ((augFixedBicomplex s V U).totSingle hn x) ω) =
      cechTotCast (augFixedBicomplex s V U) (by omega : (n + 1) + q = (n + q) + 1)
        (internalPair s V U (n + 1) q
          ((augFixedBicomplex s V U).totD n
            ((augFixedBicomplex s V U).totSingle hn x)) ω) +
      (-1 : ℤ) ^ n • internalPair s V U n (q + 1)
        ((augFixedBicomplex s V U).totSingle hn x) (deRhamDiff K (Sec s U) q ω) := by
  subst n
  erw [internalPair_single, totD_single, totD_single]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
    internalPair_single]
  erw [internalPair_single, internalPair_single, cast_single, cast_single]
  have hh := congrArg ((augFixedBicomplex s V U).totSingle
      (by omega : ((p + 1) + q) + c = (p + c + q) + 1))
    (augCupSlot_horizontal s V U p q c ω x)
  erw [totSingle_add] at hh
  erw [totSingle_smul (augFixedBicomplex s V U) _ ((-1 : ℤ) ^ (p + c))] at hh
  erw [single_slotEq (augFixedBicomplex s V U)
    (by omega : (p + q) + 1 = (p + 1) + q)
    (by omega : ((p + q) + 1) + c = (p + c + q) + 1) (by omega)] at hh
  erw [single_slotEq (augFixedBicomplex s V U)
    (by omega : p + (q + 1) = (p + 1) + q)
    (by omega : (p + (q + 1)) + c = (p + c + q) + 1) (by omega)] at hh
  have hv := congrArg (fun y : augFixedObj s V (p + q) U (c + 1) ↦
      (-1 : ℤ) ^ p • (augFixedBicomplex s V U).totSingle
        (by omega : (p + q) + (c + 1) = (p + c + q) + 1) y)
    (augCupSlot_vertical s V U p q c ω x)
  erw [totSingle_smul (augFixedBicomplex s V U) _ ((-1 : ℤ) ^ q),
    smul_smul, ← pow_add] at hv
  erw [hh, ← hv]
  exact add_right_comm _ _ _

private theorem internalPair_d (U : X.Opens) (n q : ℕ)
    (x : (augFixedBicomplex s V U).totObj n) (ω : deRhamSec s U q) :
    (augFixedBicomplex s V U).totD (n + q) (internalPair s V U n q x ω) =
      cechTotCast (augFixedBicomplex s V U) (by omega : (n + 1) + q = (n + q) + 1)
        (internalPair s V U (n + 1) q ((augFixedBicomplex s V U).totD n x) ω) +
      (-1 : ℤ) ^ n • internalPair s V U n (q + 1) x (deRhamDiff K (Sec s U) q ω) := by
  rw [← totSingle_sum (augFixedBicomplex s V U) n x]
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ internalPair_d_single s V U _ q _ ω

private theorem augCupSlot_res {U T : X.Opens} (h : T ≤ U)
    (p q c : ℕ) (x : augFixedObj s V p U c) (ω : deRhamSec s U q) :
    (augFixedBicomplexRes s V h).map (p + q) c (augCupSlot s V U p q c ω x) =
      augCupSlot s V T p q c (deRhamSecRes s h q ω)
        ((augFixedBicomplexRes s V h).map p c x) := by
  cases c with
  | zero =>
    change deRhamSec s U p at x
    change deRhamSecRes s h (p + q)
      ((-1 : ℤ) ^ (0 * q) • deRhamWedge K (Sec s U) p q x
        (deRhamSecRes s le_rfl q ω)) =
      (-1 : ℤ) ^ (0 * q) • deRhamWedge K (Sec s T) p q (deRhamSecRes s h p x)
        (deRhamSecRes s le_rfl q (deRhamSecRes s h q ω))
    simp only [Nat.zero_mul, pow_zero, one_smul, deRhamSecRes_id, LinearMap.id_apply]
    exact deRhamMap_wedge (secRes s h) p q x ω
  | succ c =>
    change cechObj s (fixedFamily V U) p c at x
    funext α
    let hα : opensInter (fixedFamily V T) α ≤ opensInter (fixedFamily V U) α :=
      le_iInf fun i ↦ (opensInter_le (fixedFamily V T) α i).trans
        (inf_le_inf_right (V (α i)) h)
    let hU : opensInter (fixedFamily V U) α ≤ U :=
      opensInter_le_of_le (fun _ ↦ inf_le_left) α
    let hT : opensInter (fixedFamily V T) α ≤ T :=
      opensInter_le_of_le (fun _ ↦ inf_le_left) α
    change deRhamSecRes s hα (p + q)
      ((-1 : ℤ) ^ ((c + 1) * q) •
        deRhamWedge K (Sec s (opensInter (fixedFamily V U) α)) p q (x α)
          (deRhamSecRes s hU q ω)) =
      (-1 : ℤ) ^ ((c + 1) * q) •
        deRhamWedge K (Sec s (opensInter (fixedFamily V T) α)) p q
          (deRhamSecRes s hα p (x α)) (deRhamSecRes s hT q (deRhamSecRes s h q ω))
    have hw := deRhamMap_wedge (secRes s hα) p q (x α) (deRhamSecRes s hU q ω)
    rw [map_zsmul]
    apply congrArg (fun y ↦ (-1 : ℤ) ^ ((c + 1) * q) • y)
    exact hw.trans (congrArg (deRhamWedge K (Sec s (opensInter (fixedFamily V T) α)) p q
      (deRhamSecRes s hα p (x α)))
        ((deRhamSecRes_comp_apply s hα hU q ω).trans
          (deRhamSecRes_comp_apply s hT h q ω).symm))

private theorem internalPair_res {U T : X.Opens} (h : T ≤ U) (n q : ℕ)
    (x : (augFixedBicomplex s V U).totObj n) (ω : deRhamSec s U q) :
    (augFixedBicomplexRes s V h).totMap.f (n + q) (internalPair s V U n q x ω) =
      internalPair s V T n q ((augFixedBicomplexRes s V h).totMap.f n x)
        (deRhamSecRes s h q ω) := by
  erw [internalPair_apply, internalPair_apply]
  exact internalCup_natural (augFixedBicomplexRes s V h) q _ _
    (fun p c x ↦ augCupSlot_res s V h p q c x ω) n (n + q) rfl x

private theorem gCast_total (B : BicomplexSections K X) (U : X.Opens)
    {n q : ℕ} (e : n = q) (x : (B.obj U).totObj n) :
    gCast B.total.sections U e x = cechTotCast (B.obj U) e x := by
  subst q
  rfl

private theorem internalPair_leibniz (U : X.Opens) (n q : ℕ)
    (x : GForm (augSections s V).total.sections U n)
    (ω : GForm (ambientSections s).sections U q) :
    (augSections s V).total.d (n + q) U (internalPair s V U n q x ω) =
      gCast (augSections s V).total.sections U (by omega : (n + 1) + q = (n + q) + 1)
        (internalPair s V U (n + 1) q ((augSections s V).total.d n U x) ω) +
      (-1 : ℤ) ^ n •
        (show GForm (augSections s V).total.sections U (n + (q + 1)) from
          internalPair s V U n (q + 1) x ((ambientSections s).d q U ω)) := by
  erw [gCast_total]
  exact internalPair_d s V U n q x ω

/-- Right cup on the augmented outer total, with the cohomological Leibniz law. -/
def PA_aug {k : ℕ} (W : Fin k → X.Opens) :
    KComplex.GradedPairing (outerAugComplex s V W)
      ((ambientSections s).outer W).tot (outerAugComplex s V W) :=
  totalPairing ((augSections s V).total.outer W) ((ambientSections s).outer W)
    ((augSections s V).total.outer W)
    (pairOuter (A := (augSections s V).total.sections)
      (B := (ambientSections s).sections)
      (C := (augSections s V).total.sections) (internalPair s V) W)
    (outerBProduct_horizontal (augSections s V).total (ambientSections s) (augSections s V).total
      (internalPair s V) (internalPair_leibniz s V) W)
    (outerBProduct_vertical (augSections s V).total (ambientSections s) (augSections s V).total
      (internalPair s V) (fun h n q x ω ↦ internalPair_res s V h n q x ω) W)

private theorem outerProduct_eq (B : BicomplexSections K X)
    (L : ∀ U p q c, deRhamSec s U q → (B.obj U).obj p c →ₗ[K]
      (B.obj U).obj (p + q) c)
    (Q : ∀ U n q, (B.obj U).totObj n →ₗ[K] deRhamSec s U q →ₗ[K] (B.obj U).totObj (n + q))
    (hQ : ∀ U n q x ω, Q U n q x ω =
      internalCup q (fun p c ↦ L U p q c ω) n (n + q) rfl x)
    {k : ℕ} (W : Fin k → X.Opens) (n t : ℕ)
    (x : (B.total.outer W).totObj n) (a : ((ambientSections s).outer W).totObj t) :
    totalProduct (B.total.outer W) ((ambientSections s).outer W) (B.total.outer W)
        (pairOuter Q W) n t x a = outerCup s B L W n t a x := by
  funext r b h α
  have selected (i : Fin (n + 1)) (j : Fin (t + 1)) (hr : i.val + j.val = r) :
      (B.total.outer W).totSingle
          (by omega : (i.val + j.val) + ((n - i.val) + (t - j.val)) = n + t)
          (pairOuter Q W i.val (n - i.val) j.val (t - j.val)
            (x i.val (n - i.val) ⟨by omega⟩) (a j.val (t - j.val) ⟨by omega⟩)) r b h α =
        outerCupTerm s B L W n t a r b h α j x := by
    have hb : (n - i.val) + (t - j.val) = b := by have := h.down; omega
    subst r b
    erw [KBicomplex.totSingle_self]
    have hc : j.val ≤ i.val + j.val ∧ t - j.val ≤ (n - i.val) + (t - j.val) := by omega
    simp only [outerCupTerm, dite_eq_left hc]
    dsimp only [LinearMap.smul_apply, LinearMap.comp_apply]
    erw [LinearMap.comp_apply, LinearMap.comp_apply]
    let xr : (B.obj (opensInter W α)).totObj i.val :=
      (B.res (opensInter_le_awFront W α)).totMap.f (Int.ofNat i.val)
        (x i.val (n - i.val) ⟨by omega⟩ (α ∘ awFront (n - i.val) (t - j.val)))
    let ωr : deRhamSec s (opensInter W α) j.val :=
      deRhamSecRes s (opensInter_le_awBack W α) j.val
        (a j.val (t - j.val) ⟨by omega⟩ (α ∘ awBack (n - i.val) (t - j.val)))
    change (-1 : ℤ) ^ ((n - i.val) * j.val) •
      Q (opensInter W α) i.val j.val xr ωr = _
    erw [hQ]
    have reindex (p d : ℕ) (hp : p = i.val) (hd : d = n - i.val)
        (front : Fin (d + 1) → Fin ((n - i.val) + (t - j.val) + 1))
        (back : Fin (t - j.val + 1) → Fin ((n - i.val) + (t - j.val) + 1))
        (hf : ∀ u, (front u).val = u.val)
        (hb : ∀ u, (back u).val = d + u.val)
        (hn : PLift (p + d = n)) (hr : p + j.val = i.val + j.val) :
        (-1 : ℤ) ^ ((n - i.val) * j.val) •
            internalCup j.val (fun p c ↦ L (opensInter W α) p j.val c ωr)
              i.val (i.val + j.val) rfl xr =
          (-1 : ℤ) ^ (d * j.val) •
            internalCup j.val (fun p c ↦ L (opensInter W α) p j.val c
                (deRhamSecRes s (inter_subtuple W α back) j.val
                  (a j.val (t - j.val) ⟨by omega⟩ (α ∘ back))))
              p (i.val + j.val) hr
              ((B.res (inter_subtuple W α front)).totMap.f (Int.ofNat p)
                (outerEval B W n p d hn (α ∘ front) x)) := by
      subst p d
      have hf' : front = awFront (n - i.val) (t - j.val) := by
        funext u
        exact Fin.ext (hf u)
      have hb' : back = awBack (n - i.val) (t - j.val) := by
        funext u
        exact Fin.ext (hb u)
      subst front back
      rfl
    exact reindex _ _ (Nat.add_sub_cancel i.val j.val)
      (Nat.add_sub_cancel (n - i.val) (t - j.val)) _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) _ _
  change outerEval B W (n + t) r b h α
    (totalProduct (B.total.outer W) ((ambientSections s).outer W) (B.total.outer W)
      (pairOuter Q W) n t x a) = _
  erw [totalProduct_apply, map_sum]
  simp only [map_sum]
  rw [Finset.sum_comm]
  erw [outerCup_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val ≤ r ∧ t - j.val ≤ b
  · rw [Finset.sum_eq_single (⟨r - j.val, by have := h.down; omega⟩ : Fin (n + 1))]
    · exact selected _ j (Nat.sub_add_cancel hj.1)
    · intro i _ hi
      exact congrFun ((B.total.outer W).totSingle_ne_p (n := n + t)
        (p₀ := i.val + j.val) (q₀ := (n - i.val) + (t - j.val)) (by omega) _ h (by
        simp only [ne_eq, Fin.ext_iff] at hi
        omega)) α
    · simp
  · simp only [outerCupTerm, hj, dite_false, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    exact congrFun ((B.total.outer W).totSingle_ne_p (n := n + t)
        (p₀ := i.val + j.val) (q₀ := (n - i.val) + (t - j.val)) (by omega) _ h
        (by have := h.down; omega)) α

/-- In natural degrees the augmented pairing is the frozen outer right cup. -/
theorem PA_aug_cup_nat {k : ℕ} (W : Fin k → X.Opens) (n q : ℕ)
    (x : (outerAugBicomplex s V W).totObj n)
    (a : ((ambientSections s).outer W).totObj q) :
    (PA_aug s V W).cup (Int.ofNat n) (Int.ofNat q) x a =
      outerAugCup s V W n q a x :=
  outerProduct_eq s (augSections s V) (augCupSlot s V) (internalPair s V)
    (internalPair_apply s V) W n q x a

private def pairingByInjection {A E B : KComplex K}
    (f : KChainMap B A) (hf : ∀ n, Function.Injective (f.f n))
    (P : KComplex.GradedPairing A E A)
    (Q : ∀ n q, B.obj n → E.obj q → B.obj (n + q))
    (hQ : ∀ n q x a, f.f (n + q) (Q n q x a) = P.cup n q (f.f n x) a) :
    KComplex.GradedPairing B E B where
  cup n q := LinearMap.mk₂ K (Q n q)
    (fun x y a ↦ hf _ (by simp only [map_add, hQ, LinearMap.add_apply]))
    (fun c x a ↦ hf _ (by simp only [map_smul, hQ, LinearMap.smul_apply]))
    (fun x a b ↦ hf _ (by simp only [map_add, hQ]))
    (fun c x a ↦ hf _ (by simp only [map_smul, hQ]))
  leibniz n q x a := by
    apply hf ((n + q) + 1)
    change f.f _ (B.d _ (Q n q x a)) =
      f.f _ (B.objEq (by omega : (n + 1) + q = (n + q) + 1)
          (Q (n + 1) q (B.d n x) a) +
        (n.negOnePow : ℤ) • B.objEq (by omega : n + (q + 1) = (n + q) + 1)
          (Q n (q + 1) x (E.d q a)))
    simp only [← f.comm_apply, map_add, map_zsmul, KComplex.chainMap_objEq, hQ]
    exact P.leibniz n q (f.f n x) a

private def smartCupInt {k : ℕ} (W : Fin k → X.Opens) : ∀ n q : ℤ,
    (outerSmartTrunc s V W).obj n → ((ambientSections s).outer W).tot.obj q →
      (outerSmartTrunc s V W).obj (n + q)
  | .ofNat n, .ofNat q => fun x a ↦ outerSmartCup s V W n q a x
  | .negSucc _, _ => fun _ _ ↦ 0
  | .ofNat _, .negSucc _ => fun _ _ ↦ 0

private theorem smartIncl_injective {k : ℕ} (W : Fin k → X.Opens) (n : ℤ) :
    Function.Injective ((smartIncl s V W).f n) := by
  cases n with
  | negSucc _ => exact fun _ _ _ ↦ Subsingleton.elim (α := PUnit) _ _
  | ofNat n =>
    intro x y h
    funext r b e α p c d
    apply Subtype.ext
    exact congrArg (fun z : (outerAugBicomplex s V W).totObj n ↦ z r b e α p c d) h

private theorem smartCupInt_incl {k : ℕ} (W : Fin k → X.Opens)
    (n q : ℤ) (x : (outerSmartTrunc s V W).obj n)
    (a : ((ambientSections s).outer W).tot.obj q) :
    (smartIncl s V W).f (n + q) (smartCupInt s V W n q x a) =
      (PA_aug s V W).cup n q ((smartIncl s V W).f n x) a := by
  cases n with
  | negSucc n =>
    have hx : x = 0 := Subsingleton.elim (α := PUnit) _ _
    simp only [hx, smartCupInt, map_zero, LinearMap.zero_apply]
  | ofNat n =>
    cases q with
    | negSucc q =>
      have ha : a = 0 := Subsingleton.elim (α := PUnit) _ _
      simp only [ha, smartCupInt, map_zero]
    | ofNat q =>
      erw [PA_aug_cup_nat]
      exact smartIncl_cup_right s V W n q a x

/-- The augmented right action restricted to the outer smart truncation. -/
def PS_smart {k : ℕ} (W : Fin k → X.Opens) :
    KComplex.GradedPairing (outerSmartTrunc s V W)
      ((ambientSections s).outer W).tot (outerSmartTrunc s V W) :=
  pairingByInjection (smartIncl s V W) (smartIncl_injective s V W)
    (PA_aug s V W) (smartCupInt s V W) (smartCupInt_incl s V W)

/-- The smart pairing agrees with the frozen operation in natural degrees. -/
theorem PS_smart_cup_nat {k : ℕ} (W : Fin k → X.Opens) (n q : ℕ)
    (x : (outerSmartTrunc s V W).obj (Int.ofNat n))
    (a : ((ambientSections s).outer W).tot.obj (Int.ofNat q)) :
    (PS_smart s V W).cup (Int.ofNat n) (Int.ofNat q) x a =
      outerSmartCup s V W n q a x := rfl

private def pairingBySurjection {A E B : KComplex K}
    (f : KChainMap A B) (hf : ∀ n, Function.Surjective (f.f n))
    (P : KComplex.GradedPairing A E A)
    (Q : ∀ n q, B.obj n → E.obj q → B.obj (n + q))
    (hQ : ∀ n q x a, f.f (n + q) (P.cup n q x a) = Q n q (f.f n x) a) :
    KComplex.GradedPairing B E B where
  cup n q := LinearMap.mk₂ K (Q n q)
    (by
      intro x y a
      obtain ⟨x, rfl⟩ := hf n x
      obtain ⟨y, rfl⟩ := hf n y
      rw [← map_add, ← hQ, map_add, LinearMap.add_apply, map_add, hQ, hQ])
    (by
      intro c x a
      obtain ⟨x, rfl⟩ := hf n x
      rw [← map_smul, ← hQ, map_smul, LinearMap.smul_apply, map_smul,
        hQ])
    (by
      intro x a b
      obtain ⟨x, rfl⟩ := hf n x
      rw [← hQ, ← hQ, ← hQ, map_add, map_add])
    (by
      intro c x a
      obtain ⟨x, rfl⟩ := hf n x
      rw [← hQ, ← hQ, map_smul, map_smul])
  leibniz n q x a := by
    obtain ⟨x, rfl⟩ := hf n x
    change B.d _ (Q n q (f.f n x) a) =
      B.objEq (by omega : (n + 1) + q = (n + q) + 1)
          (Q (n + 1) q (B.d n (f.f n x)) a) +
        (n.negOnePow : ℤ) • B.objEq (by omega : n + (q + 1) = (n + q) + 1)
          (Q n (q + 1) (f.f n x) (E.d q a))
    rw [← hQ, f.comm_apply, P.leibniz, map_add, map_zsmul,
      KComplex.chainMap_objEq, KComplex.chainMap_objEq, hQ, hQ, f.comm_apply]

private theorem projectionSlot_surjective (B : KBicomplex K) (r p c : ℕ) :
    Function.Surjective ((smartProjection B r).map p c) := by
  intro y
  by_cases hc : c = r
  · subst c
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective
      ((KBicomplexHom.colComplex B p).boundariesInCycles (Int.ofNat r)) (y ⟨rfl⟩)
    refine ⟨⟨z.val, ⟨fun _ ↦ z.property, fun h ↦ (by omega)⟩⟩, ?_⟩
    funext e
    exact hz
  · refine ⟨0, ?_⟩
    funext e
    exact (hc e.down).elim

private theorem smartProj_surjective {k : ℕ} (W : Fin k → X.Opens) (n : ℤ) :
    Function.Surjective ((smartProj s V W).f n) := by
  cases n with
  | negSucc _ => exact fun y ↦ ⟨0, Subsingleton.elim (α := PUnit) _ y⟩
  | ofNat n =>
    intro x
    have hs : ∀ r b (e : PLift (r + b = n)) (α : Fin (b + 1) → Fin k)
        p c (d : PLift (p + c = r)), ∃ y,
        (smartProjection (augFixedBicomplex s V (opensInter W α)) 3).map p c y =
          x r b e α p c d :=
      fun r b e α p c d ↦ projectionSlot_surjective _ 3 p c (x r b e α p c d)
    choose y hy using hs
    refine ⟨y, ?_⟩
    funext r b e α p c d
    exact hy r b e α p c d

private def rowCupInt {k : ℕ} (W : Fin k → X.Opens) : ∀ n q : ℤ,
    (outerSupportedRow s V W).obj n → ((ambientSections s).outer W).tot.obj q →
      (outerSupportedRow s V W).obj (n + q)
  | .ofNat n, .ofNat q => fun x a ↦ outerRowCup s V W n q a x
  | .negSucc _, _ => fun _ _ ↦ 0
  | .ofNat _, .negSucc _ => fun _ _ ↦ 0

private theorem rowCupInt_proj {k : ℕ} (W : Fin k → X.Opens)
    (n q : ℤ) (x : (outerSmartTrunc s V W).obj n)
    (a : ((ambientSections s).outer W).tot.obj q) :
    (smartProj s V W).f (n + q) ((PS_smart s V W).cup n q x a) =
      rowCupInt s V W n q ((smartProj s V W).f n x) a := by
  cases n with
  | negSucc n =>
    have hx : x = 0 := Subsingleton.elim (α := PUnit) _ _
    simp only [hx, rowCupInt, map_zero, LinearMap.zero_apply]
  | ofNat n =>
    cases q with
    | negSucc q =>
      have ha : a = 0 := Subsingleton.elim (α := PUnit) _ _
      simp only [ha, rowCupInt, map_zero]
    | ofNat q =>
      erw [PS_smart_cup_nat]
      exact smartProj_cup_right s V W n q a x

/-- The augmented right action descended to the supported row. -/
def PR_row {k : ℕ} (W : Fin k → X.Opens) :
    KComplex.GradedPairing (outerSupportedRow s V W)
      ((ambientSections s).outer W).tot (outerSupportedRow s V W) :=
  pairingBySurjection (smartProj s V W) (smartProj_surjective s V W)
    (PS_smart s V W) (rowCupInt s V W) (rowCupInt_proj s V W)

/-- The row pairing agrees with the frozen operation in natural degrees. -/
theorem PR_row_cup_nat {k : ℕ} (W : Fin k → X.Opens) (n q : ℕ)
    (x : (outerSupportedRow s V W).obj (Int.ofNat n))
    (a : ((ambientSections s).outer W).tot.obj (Int.ofNat q)) :
    (PR_row s V W).cup (Int.ofNat n) (Int.ofNat q) x a =
      outerRowCup s V W n q a x := rfl

/-- The inverse support roof commutes with right cup with sign `+1`. -/
theorem outerRoofEquiv_symm_cup_right {k : ℕ} (W : Fin k → X.Opens)
    (h : OuterConcentrated s V W) (n q : ℤ)
    (x : (outerSupportedRow s V W).H n)
    (a : ((ambientSections s).outer W).tot.H q) :
    (outerRoofEquiv s V W h (n + q)).symm ((PR_row s V W).mapH n q x a) =
      (PA_aug s V W).mapH n q ((outerRoofEquiv s V W h n).symm x) a :=
  outerRoofEquiv_symm_cup_right_of_extensions s V W
    (PA_aug s V W) (PS_smart s V W) (PR_row s V W)
    (PA_aug_cup_nat s V W) (PS_smart_cup_nat s V W) (PR_row_cup_nat s V W) h n q x a

/-! ## Section 5: Canonical mapping-fiber pairing comparison -/

private def innerPair (U : X.Opens) (n q : ℕ) :=
  totalProduct (familyBicomplex s (fixedFamily V U))
    (familyBicomplex s (fixedFamily V U)) (familyBicomplex s (fixedFamily V U))
    (pairOuter (A := (ambientSections s).sections) (B := (ambientSections s).sections)
      (C := (ambientSections s).sections)
      (fun T p r ↦ (deRhamWedge K (Sec s T) p r).restrictScalars₁₂ K K)
      (fixedFamily V U)) n q

private theorem localAugmentation_single (s : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (V : Fin m → X.Opens) (U : X.Opens) (n : ℕ) (x : deRhamSec s U n) :
    (localAugmentation s V U).f n x =
      (familyBicomplex s (fixedFamily V U)).totSingle (Nat.add_zero n)
        (cechAug s (fixedFamily V U) U (fun _ ↦ inf_le_left) n x) := by
  funext p a h
  cases a with
  | zero =>
    have hp : p = n := by have := h.down; omega
    subst p
    change _ = (familyBicomplex s (fixedFamily V U)).totSingle _ _ n 0 ⟨by omega⟩
    erw [KBicomplex.totSingle_self]
    rfl
  | succ a =>
    have hp : p ≠ n := by have := h.down; omega
    change 0 = (familyBicomplex s (fixedFamily V U)).totSingle _ _ p (a + 1) h
    erw [KBicomplex.totSingle_ne_p _ _ _ _ hp]

private theorem innerPair_right_single (U : X.Opens) {n p c : ℕ}
    (h : p + c = n) (q : ℕ) (x : cechObj s (fixedFamily V U) p c)
    (ω : deRhamSec s U q) :
    innerPair s V U n q ((familyBicomplex s (fixedFamily V U)).totSingle h x)
        ((localAugmentation s V U).f q ω) =
      internalCup q (fun p c ↦ tailCupSlot s V U p q c ω) n (n + q) rfl
        ((familyBicomplex s (fixedFamily V U)).totSingle h x) := by
  rw [localAugmentation_single]
  unfold innerPair
  erw [totalProduct_single, internalCup_single]
  congr 1
  funext β
  change (-1 : ℤ) ^ (c * q) • deRhamWedge K _ p q
      (deRhamSecRes s _ p (x (β ∘ awFront c 0)))
      (deRhamSecRes s _ q (deRhamSecRes s _ q ω)) =
    (-1 : ℤ) ^ (c * q) • deRhamWedge K _ p q (x β) (deRhamSecRes s _ q ω)
  apply congrArg (fun z ↦ (-1 : ℤ) ^ (c * q) • z)
  apply congrArg₂ (fun u v ↦ deRhamWedge K (Sec s (opensInter (fixedFamily V U) β)) p q u v)
  · exact LinearMap.congr_fun (deRhamSecRes_id s _ p) (x β)
  · exact deRhamSecRes_comp_apply s _ _ q ω

private def tailRight (U : X.Opens) (n q : ℕ) :
    (familyBicomplex s (fixedFamily V U)).totObj n →ₗ[K]
      deRhamSec s U q →ₗ[K] (familyBicomplex s (fixedFamily V U)).totObj (n + q) :=
  (innerPair s V U n q).compl₁₂ LinearMap.id ((localAugmentation s V U).f q)

private theorem tailRight_apply (U : X.Opens) (n q : ℕ)
    (x : (familyBicomplex s (fixedFamily V U)).totObj n) (ω : deRhamSec s U q) :
    tailRight s V U n q x ω =
      internalCup q (fun p c ↦ tailCupSlot s V U p q c ω) n (n + q) rfl x := by
  change innerPair s V U n q x ((localAugmentation s V U).f q ω) = _
  rw [← totSingle_sum (familyBicomplex s (fixedFamily V U)) n x]
  erw [map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ innerPair_right_single s V U _ q _ ω

private theorem PC_cup_nat (W : FinAffineCover X) (n q : ℕ)
    (x : (outerTail s V W.open_).obj (Int.ofNat n))
    (y : (outerTail s V W.open_).obj (Int.ofNat q)) :
    (PC s V W).cup (Int.ofNat n) (Int.ofNat q) x y =
      totalProduct ((tailSections s V).total.outer W.open_)
        ((tailSections s V).total.outer W.open_) ((tailSections s V).total.outer W.open_)
        (pairOuter (A := (tailSections s V).total.sections)
          (B := (tailSections s V).total.sections)
          (C := (tailSections s V).total.sections) (innerPair s V) W.open_) n q x y := rfl

private theorem PC_precomp_nat (W : FinAffineCover X) (n q : ℕ)
    (x : (outerTail s V W.open_).obj (Int.ofNat n))
    (a : ((ambientSections s).outer W.open_).tot.obj (Int.ofNat q)) :
    (PC s V W).cup (Int.ofNat n) (Int.ofNat q) x
        ((outerAugmentation s V W.open_).f (Int.ofNat q) a) =
      totalProduct ((tailSections s V).total.outer W.open_)
        ((ambientSections s).outer W.open_) ((tailSections s V).total.outer W.open_)
        (pairOuter (A := (tailSections s V).total.sections)
          (B := (ambientSections s).sections)
          (C := (tailSections s V).total.sections) (tailRight s V) W.open_) n q x a := by
  erw [PC_cup_nat, totalProduct_apply, totalProduct_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg (((tailSections s V).total.outer W.open_).totSingle _) ?_
  exact funext fun α ↦ congrArg
    (fun z ↦ (-1 : ℤ) ^ ((n - i.val) * j.val) •
      innerPair s V (opensInter W.open_ α) i.val j.val
        ((fixedBicomplexRes s V (opensInter_le_awFront W.open_ α)).totMap.f i.val
          (x i.val (n - i.val) _ (α ∘ awFront (n - i.val) (q - j.val)))) z)
    ((augmentation s V).natural j.val (opensInter_le_awBack W.open_ α)
      (a j.val (q - j.val) _ (α ∘ awBack (n - i.val) (q - j.val)))).symm

/-- The iterated pairing, restricted along augmentation, is the concrete tail action. -/
theorem PC_cup_outerTailCup (W : FinAffineCover X) (n q : ℕ)
    (x : (outerTail s V W.open_).obj (Int.ofNat n))
    (a : ((ambientSections s).outer W.open_).tot.obj (Int.ofNat q)) :
    (PC s V W).cup (Int.ofNat n) (Int.ofNat q) x
        ((outerAugmentation s V W.open_).f (Int.ofNat q) a) =
      outerTailCup s V W.open_ n q a x :=
  (PC_precomp_nat s V W n q x a).trans
    (outerProduct_eq s (tailSections s V) (tailCupSlot s V) (tailRight s V)
      (tailRight_apply s V) W.open_ n q x a)

private def formCast (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
    {p q : ℕ} (h : p = q) : deRhamSec s U p →ₗ[K] deRhamSec s U q :=
  h ▸ LinearMap.id

private def cupPiece (s : X ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover X)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj s W.open_ p₁ q₁) (y : cechObj s W.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin W.m) : deRhamSec s (W.inter α) p :=
  let γ := α ∘ finCongr (by omega : q₁ + q₂ + 1 = q + 1)
  (-1 : ℤ) ^ (q₁ * p₂) • formCast s _ hp
    (deRhamSecRes s (le_of_eq (inter_finCongr W.open_ α (by omega))) (p₁ + p₂)
      (deRhamWedge K (Sec s (W.inter γ)) p₁ p₂
        (deRhamSecRes s (opensInter_le_awFront W.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
        (deRhamSecRes s (opensInter_le_awBack W.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))))

private theorem cupPiece_zero_left (s : X ⟶ Spec (CommRingCat.of K))
    (W : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (y : cechObj s W.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin W.m) : cupPiece s W hp hq 0 y α = 0 := by
  let γ := α ∘ finCongr (by omega : q₁ + q₂ + 1 = q + 1)
  change (-1 : ℤ) ^ (q₁ * p₂) • formCast s _ hp
    (deRhamSecRes s _ (p₁ + p₂) (deRhamWedge K (Sec s (W.inter γ)) p₁ p₂
      (deRhamSecRes s _ p₁ 0) (deRhamSecRes s _ p₂ (y (γ ∘ awBack q₁ q₂))))) = 0
  simp only [map_zero, LinearMap.zero_apply, smul_zero]

private theorem cupPiece_zero_right (s : X ⟶ Spec (CommRingCat.of K))
    (W : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (x : cechObj s W.open_ p₁ q₁)
    (α : Fin (q + 1) → Fin W.m) : cupPiece s W hp hq x 0 α = 0 := by
  let γ := α ∘ finCongr (by omega : q₁ + q₂ + 1 = q + 1)
  change (-1 : ℤ) ^ (q₁ * p₂) • formCast s _ hp
    (deRhamSecRes s _ (p₁ + p₂) (deRhamWedge K (Sec s (W.inter γ)) p₁ p₂
      (deRhamSecRes s _ p₁ (x (γ ∘ awFront q₁ q₂))) (deRhamSecRes s _ p₂ 0))) = 0
  simp only [map_zero, smul_zero]

private theorem cupPiece_single (s : X ⟶ Spec (CommRingCat.of K))
    (W : FinAffineCover X) {p q r t a b : ℕ}
    (x : cechObj s W.open_ p q) (y : cechObj s W.open_ r t)
    (h : PLift (p + r + (q + t) = p + q + (r + t)))
    (ha : a = q) (hb : b = r) {c : ℕ} (hc : c = t)
    (h₁ : p + a = p + q) (h₂ : b + c = r + t)
    (hp : p + b = p + r) (hq : a + c = q + t)
    (α : Fin (q + t + 1) → Fin W.m) :
    cupPiece s W hp hq
        ((cechDeRhamBicomplex s W).totSingle rfl x p a ⟨h₁⟩)
        ((cechDeRhamBicomplex s W).totSingle rfl y b c ⟨h₂⟩) α =
      (cechDeRhamBicomplex s W).totSingle (by omega)
        (cechCupTerm s W p q r t x y) (p + r) (q + t) h α := by
  subst a b c
  erw [KBicomplex.totSingle_self, KBicomplex.totSingle_self, KBicomplex.totSingle_self]
  change (-1 : ℤ) ^ (q * r) • deRhamSecRes s (le_refl _) (p + r) _ = _
  rw [deRhamSecRes_id]
  rfl

private theorem cechCup_single (s : X ⟶ Spec (CommRingCat.of K))
    (W : FinAffineCover X) {m n p q r t : ℕ} (hm : p + q = m) (hn : r + t = n)
    (x : cechObj s W.open_ p q) (y : cechObj s W.open_ r t) :
    cechCup s W m n ((cechDeRhamBicomplex s W).totSingle hm x)
        ((cechDeRhamBicomplex s W).totSingle hn y) =
      (cechDeRhamBicomplex s W).totSingle
        (by omega : (p + r) + (q + t) = m + n) (cechCupTerm s W p q r t x y) := by
  subst m n
  funext a b h α
  by_cases ha : a = p + r
  · subst a
    have hb : b = q + t := by have := h.down; omega
    subst b
    change (∑ i : Fin (p + r + 1), _) = _
    rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (p + r + 1))]
    · rw [dite_eq_left (by change p ≤ p + q ∧ p + q - p ≤ q + t; omega)]
      change cupPiece s W (p₁ := p) (q₁ := p + q - p)
        (p₂ := p + r - p) (q₂ := q + t - (p + q - p))
        (by omega) (by omega) _ _ α = _
      exact cupPiece_single s W x y h (by omega) (by omega) (by omega) _ _ _ _ α
    · intro i _ hi
      split_ifs with hc
      · change cupPiece s W (by omega) (by omega) _ _ α = 0
        have hz := (cechDeRhamBicomplex s W).totSingle_ne_p rfl x
          (⟨by omega⟩ : PLift (i.val + (p + q - i.val) = p + q))
          (by simpa only [ne_eq, Fin.ext_iff] using hi)
        erw [hz]
        exact cupPiece_zero_left s W _ _ _ α
      · rfl
    · simp
  · erw [(cechDeRhamBicomplex s W).totSingle_ne_p _ _ h ha]
    change (∑ i : Fin (a + 1), _) = 0
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hc
    · change cupPiece s W (by omega) (by omega) _ _ α = 0
      by_cases hi : i.val = p
      · have hz := (cechDeRhamBicomplex s W).totSingle_ne_p rfl y
          (⟨by have := h.down; omega⟩ :
            PLift ((a - i.val) + (b - (p + q - i.val)) = r + t))
          (by omega : a - i.val ≠ r)
        erw [hz]
        exact cupPiece_zero_right s W _ _ _ α
      · have hz := (cechDeRhamBicomplex s W).totSingle_ne_p rfl x
          (⟨by omega⟩ : PLift (i.val + (p + q - i.val) = p + q)) hi
        erw [hz]
        exact cupPiece_zero_left s W _ _ _ α
    · rfl

private theorem cechCup_eq_totalProduct (s : X ⟶ Spec (CommRingCat.of K))
    (W : FinAffineCover X) (m n : ℕ) :
    cechCup s W m n = totalProduct (cechDeRhamBicomplex s W) (cechDeRhamBicomplex s W)
      (cechDeRhamBicomplex s W)
      (pairOuter (A := (ambientSections s).sections) (B := (ambientSections s).sections)
        (C := (ambientSections s).sections)
        (fun U p r ↦ (deRhamWedge K (Sec s U) p r).restrictScalars₁₂ K K) W.open_) m n := by
  apply tot_linear_ext (cechDeRhamBicomplex s W) m
  intro p q hm x
  apply tot_linear_ext (cechDeRhamBicomplex s W) n
  intro r t hn y
  erw [cechCup_single, totalProduct_single]
  rfl

private theorem PA_aug_total (W : FinAffineCover X) (n q : ℕ)
    (x : (outerAugComplex s V W.open_).obj (Int.ofNat n))
    (a : ((ambientSections s).outer W.open_).tot.obj (Int.ofNat q)) :
    (PA_aug s V W.open_).cup (Int.ofNat n) (Int.ofNat q) x a =
      totalProduct ((augSections s V).total.outer W.open_)
        ((ambientSections s).outer W.open_) ((augSections s V).total.outer W.open_)
        (pairOuter (A := (augSections s V).total.sections)
          (B := (ambientSections s).sections)
          (C := (augSections s V).total.sections) (internalPair s V) W.open_) n q x a := rfl

private theorem PA_total (W : FinAffineCover X) (n q : ℕ)
    (x : ((ambientSections s).outer W.open_).tot.obj (Int.ofNat n))
    (a : ((ambientSections s).outer W.open_).tot.obj (Int.ofNat q)) :
    (PA s W).cup (Int.ofNat n) (Int.ofNat q) x a =
      totalProduct ((ambientSections s).outer W.open_)
        ((ambientSections s).outer W.open_) ((ambientSections s).outer W.open_)
        (pairOuter (A := (ambientSections s).sections)
          (B := (ambientSections s).sections)
          (C := (ambientSections s).sections)
          (fun U p r ↦ (deRhamWedge K (Sec s U) p r).restrictScalars₁₂ K K)
          W.open_) n q x a :=
  LinearMap.congr_fun (LinearMap.congr_fun (cechCup_eq_totalProduct s W n q) x) a

private theorem head_internalPair (U : X.Opens) (n q : ℕ)
    (x : (augFixedBicomplex s V U).totObj n) (ω : deRhamSec s U q) :
    (headProjection s V).app (n + q) U (internalPair s V U n q x ω) =
      deRhamWedge K (Sec s U) n q ((headProjection s V).app n U x) ω := by
  rw [internalPair_apply]
  change internalCup (B := augFixedBicomplex s V U) (C := augFixedBicomplex s V U)
    q (fun p c ↦ augCupSlot s V U p q c ω) n (n + q) rfl x
    (n + q) 0 ⟨Nat.add_zero _⟩ = deRhamWedge K (Sec s U) n q (x n 0 ⟨Nat.add_zero _⟩) ω
  refine (internalCup_add (B := augFixedBicomplex s V U) (C := augFixedBicomplex s V U)
    q (fun p c ↦ augCupSlot s V U p q c ω) n (n + q) rfl x n 0 _).trans ?_
  change (-1 : ℤ) ^ (0 * q) • deRhamWedge K (Sec s U) n q
    (x n 0 ⟨Nat.add_zero _⟩) (deRhamSecRes s le_rfl q ω) = _
  simp only [Nat.zero_mul, pow_zero, one_smul, deRhamSecRes_id, LinearMap.id_apply]

private theorem map_single {A B : KBicomplex K} (f : KBicomplexHom A B)
    {n p q : ℕ} (e : p + q = n) (x : A.obj p q) :
    f.totMap.f n (A.totSingle e x) = B.totSingle e (f.map p q x) := by
  funext r b h
  change f.map r b (A.totSingle e x r b h) = B.totSingle e (f.map p q x) r b h
  simp only [KBicomplex.totSingle]
  split_ifs with hp hq
  · subst r b
    rfl
  · exact map_zero _
  · exact map_zero _

private theorem head_cup_nat (W : FinAffineCover X) (n q : ℕ)
    (x : (outerAugComplex s V W.open_).obj (Int.ofNat n))
    (a : ((ambientSections s).outer W.open_).tot.obj (Int.ofNat q)) :
    (outerHeadProjection s V W.open_).f (Int.ofNat (n + q))
        ((PA_aug s V W.open_).cup (Int.ofNat n) (Int.ofNat q) x a) =
      (PA s W).cup (Int.ofNat n) (Int.ofNat q)
        ((outerHeadProjection s V W.open_).f (Int.ofNat n) x) a := by
  erw [PA_aug_total, PA_total, totalProduct_apply, totalProduct_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  erw [map_single]
  refine congrArg (((ambientSections s).outer W.open_).totSingle _) ?_
  exact funext fun α ↦
    (map_zsmul ((headProjection s V).app (i.val + j.val) (opensInter W.open_ α))
      ((-1 : ℤ) ^ ((n - i.val) * j.val)) _).trans
      (congrArg (fun z ↦ (-1 : ℤ) ^ ((n - i.val) * j.val) • z)
        (head_internalPair s V _ i.val j.val
          ((augFixedBicomplexRes s V (opensInter_le_awFront W.open_ α)).totMap.f i.val
            (x i.val (n - i.val) _ (α ∘ awFront (n - i.val) (q - j.val))))
          (deRhamSecRes s (opensInter_le_awBack W.open_ α) j.val
            (a j.val (q - j.val) _ (α ∘ awBack (n - i.val) (q - j.val))))))

/-- The canonical fiber right action associated to the frozen augmentation. -/
def PF_fiber (W : FinAffineCover X) :
    KComplex.GradedPairing (KComplex.fib (outerAugmentation s V W.open_))
      ((ambientSections s).outer W.open_).tot
      (KComplex.fib (outerAugmentation s V W.open_)) :=
  KComplex.fibRightPairing (outerAugmentation s V W.open_) (PA s W)
    ((PC s V W).precompRight (outerAugmentation s V W.open_)) (hg s V W)

private theorem comparison_fst (W : FinAffineCover X) (z : ℤ)
    (x : (outerAugComplex s V W.open_).obj z) :
    ((outerFiberComparison s V W.open_).f z x).1 =
      (outerHeadProjection s V W.open_).f z x := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc _ => rfl

private theorem comparison_snd (W : FinAffineCover X) (n r : ℕ) (h : r = n + 1)
    (x : (outerAugBicomplex s V W.open_).totObj r) :
    ((outerFiberComparison s V W.open_).f (Int.ofNat r) x).2 =
      (outerTail s V W.open_).objEq (by subst r; exact natFiberPred n : Int.ofNat n = Int.ofNat r - 1)
        (tailExtract s V W.open_ n (cechTotCast (outerAugBicomplex s V W.open_) h x)) := by
  subst r
  rfl

/-- The strict fiber comparison preserves right cup in every positive degree. -/
theorem outerFiberComparison_cup_right_cochain (W : FinAffineCover X) (n q : ℕ)
    (x : (outerAugComplex s V W.open_).obj (Int.ofNat (n + 1)))
    (a : ((ambientSections s).outer W.open_).tot.obj (Int.ofNat q)) :
    (outerFiberComparison s V W.open_).f (Int.ofNat (n + 1) + Int.ofNat q)
        ((PA_aug s V W.open_).cup (Int.ofNat (n + 1)) (Int.ofNat q) x a) =
      (PF_fiber s V W).cup (Int.ofNat (n + 1)) (Int.ofNat q)
        ((outerFiberComparison s V W.open_).f (Int.ofNat (n + 1)) x) a := by
  apply Prod.ext
  · change _ = (PA s W).cup (Int.ofNat (n + 1)) (Int.ofNat q)
      ((outerFiberComparison s V W.open_).f (Int.ofNat (n + 1)) x).1 a
    rw [comparison_fst, comparison_fst]
    exact head_cup_nat s V W (n + 1) q x a
  · change _ = (outerTail s V W.open_).objEq _
      ((PC s V W).cup (Int.ofNat (n + 1) - 1) (Int.ofNat q)
        ((outerFiberComparison s V W.open_).f (Int.ofNat (n + 1)) x).2
        ((outerAugmentation s V W.open_).f (Int.ofNat q) a))
    erw [comparison_snd s V W n (n + 1) rfl,
      comparison_snd s V W (n + q) ((n + 1) + q) (by omega)]
    erw [KComplex.GradedPairing.cup_objEq_left, KComplex.objEq_objEq_apply]
    erw [PA_aug_cup_nat, PC_cup_outerTailCup]
    exact congrArg ((outerTail s V W.open_).objEq _)
      (tailExtract_outerAugCup s V W.open_ n q a x)

/-- The strict positive-degree fiber comparison descends with sign `+1`. -/
theorem outerFiberComparison_cup_right (W : FinAffineCover X) (n q : ℕ)
    (x : (outerAugComplex s V W.open_).H (Int.ofNat (n + 1)))
    (a : ((ambientSections s).outer W.open_).tot.H (Int.ofNat q)) :
    (outerFiberComparison s V W.open_).mapH (Int.ofNat (n + 1) + Int.ofNat q)
        ((PA_aug s V W.open_).mapH (Int.ofNat (n + 1)) (Int.ofNat q) x a) =
      (PF_fiber s V W).mapH (Int.ofNat (n + 1)) (Int.ofNat q)
        ((outerFiberComparison s V W.open_).mapH (Int.ofNat (n + 1)) x) a := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction a using Submodule.Quotient.induction_on with
    | H a =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
      exact Subtype.ext (outerFiberComparison_cup_right_cochain s V W n q x.val a.val)

/-! ## Section 6: Pullback, unit class, and fiber Gysin right-cup formula -/

section Pullback
variable {Y : Scheme} {sY : Y ⟶ Spec (CommRingCat.of K)} {f : Y ⟶ X}
variable (hf : f ≫ s = sY)

/-- The intersection inclusion for a geometric map of finite open families. -/
theorem familyPullbackInter {m k q : ℕ} (V : Fin m → X.Opens)
    (W : Fin k → Y.Opens) (ρ : Fin k → Fin m)
    (hρ : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i)) (α : Fin (q + 1) → Fin k) :
    opensInter W α ≤ f ⁻¹ᵁ opensInter V (ρ ∘ α) := by
  intro x hx
  exact (mem_opensInter V (ρ ∘ α) (f x)).mpr
    (fun i ↦ hρ (α i) ((mem_opensInter W α x).mp hx i))

/-- Pullback on arbitrary finite open families; neither family has to cover
its ambient scheme. -/
def familyPullback {m k : ℕ} (V : Fin m → X.Opens)
    (W : Fin k → Y.Opens) (ρ : Fin k → Fin m)
    (hρ : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i)) :
    KBicomplexHom (familyBicomplex s V) (familyBicomplex sY W) where
  map p q :=
    { toFun x α := deRhamMap (secPullback hf (familyPullbackInter V W ρ hρ α)) p
        (x (ρ ∘ α))
      map_add' _ _ := funext fun _ ↦ map_add _ _ _
      map_smul' _ _ := by funext α; exact (deRhamMap _ p).map_smul _ _ }
  commH p q x := funext fun _ ↦ deRhamMap_diff _ p (x _)
  commV p q x := by
    exact funext fun α ↦ (map_sum (deRhamMap
      (secPullback hf (familyPullbackInter V W ρ hρ α)) p) _ _).trans
        (Finset.sum_congr rfl fun i _ ↦ (map_zsmul _ _ _).trans
          (congrArg (fun z ↦ (-1 : ℤ) ^ i.val • z)
            (deRhamSecRes_secPullback hf (opensInter_le_face V (ρ ∘ α) i)
              (opensInter_le_face W α i) (familyPullbackInter V W ρ hρ α)
              (familyPullbackInter V W ρ hρ (α ∘ i.succAbove)) p (x _)).symm))

end Pullback

/-- Geometric pullback to the indexed preimage family. -/
def sourcePullbackChain {Z : Scheme} (iZ : Z ⟶ X) {k : ℕ} (W : Fin k → X.Opens) :
    KChainMap ((ambientSections s).outer W).tot
      (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot :=
  (familyPullback s (f := iZ) rfl W (fun i ↦ iZ ⁻¹ᵁ W i) id (fun _ ↦ le_rfl)).totMap

/-- Pullback of ambient cohomology along the actual scheme morphism. -/
def sourcePullback {Z : Scheme} (iZ : Z ⟶ X) {k : ℕ} (W : Fin k → X.Opens) (q : ℤ) :=
  (sourcePullbackChain s iZ W).mapH q

private def unitCochain {Y : Scheme} (t : Y ⟶ Spec (CommRingCat.of K))
    {k : ℕ} (T : Fin k → Y.Opens) : (familyBicomplex t T).totObj 0 :=
  fun p q (h : PLift (p + q = 0)) ↦ by
    have hp : p = 0 := by have := h.down; omega
    have hq : q = 0 := by have := h.down; omega
    subst p q
    exact fun _ ↦ deRhamOne (K := K)

private theorem unit_map {A B : Type} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) :
    deRhamMap φ 0 (deRhamOne (K := K)) = deRhamOne := by
  simp only [deRhamOne, deRhamMap_ιMulti]
  congr 1
  funext i
  exact Fin.elim0 i

private theorem unit_closed {A : Type} [CommRing A] [Algebra K A] :
    deRhamDiff K A 0 (deRhamOne (K := K)) = 0 := by
  apply Subtype.ext
  simp [deRhamDiff, deRhamOne, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_zero_apply]
  rw [← map_one (algebraMap A (DeRhamAlg K A)), deRhamTotalDiff_algebraMap,
    Derivation.map_one_eq_zero, map_zero]

private theorem unitCochain_closed {Y : Scheme} (t : Y ⟶ Spec (CommRingCat.of K))
    {k : ℕ} (T : Fin k → Y.Opens) :
    (familyBicomplex t T).totD 0 (unitCochain t T) = 0 := by
  funext p q h α
  cases p with
  | zero =>
    have hq : q = 1 := by have := h.down; omega
    subst q
    rw [KBicomplex.totD_zero_succ]
    change (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
      deRhamSecRes t (opensInter_le_face T α i) 0 (deRhamOne (K := K))) = 0
    simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one,
      pow_one, neg_smul, unit_map, add_neg_cancel]
  | succ p =>
    have hp : p = 0 := by have := h.down; omega
    have hq : q = 0 := by have := h.down; omega
    subst p q
    rw [KBicomplex.totD_succ_zero]
    exact unit_closed

/-- The constant unit class on an arbitrary indexed family. -/
def rowFamilyUnitClass {Y : Scheme} (t : Y ⟶ Spec (CommRingCat.of K))
    {k : ℕ} (T : Fin k → Y.Opens) : (familyBicomplex t T).tot.H 0 :=
  (familyBicomplex t T).tot.mkH 0 (unitCochain t T) (unitCochain_closed t T)

section Normal

variable {s V} {Z : Scheme} {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
variable {k : ℕ} {W : Fin k → X.Opens} (D : CoherentNormalData s V iZ hZ W)

private theorem normal_eval (n a b : ℕ) (h : PLift (6 + a + b = n + 6))
    (x : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).totObj n)
    (α : Fin (b + 1) → Fin k) :
    (outerNormalChainMap D).f (Int.ofNat n) x (6 + a) b h α =
      D.rowSlot a (opensInter W α)
        (deRhamSecRes (iZ ≫ s) (preimageInter iZ W α).ge a
          (x a b ⟨by have := h.down; omega⟩ α)) := by
  exact congrFun (shiftRowInclFun_add (((augSections s V).row 3).total.outer W)
    6 n _ a b h) α

private theorem normal_lt (n a b : ℕ) (h : PLift (a + b = n + 6)) (ha : a < 6)
    (x : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).totObj n) :
    (outerNormalChainMap D).f (Int.ofNat n) x a b h = 0 :=
  shiftRowInclFun_of_lt (((augSections s V).row 3).total.outer W) 6 n _ a b h (by omega)

private theorem sourceComparison_pullback (n a b : ℕ) (h : PLift (a + b = n))
    (x : ((ambientSections s).outer W).totObj n) (α : Fin (b + 1) → Fin k) :
    (sourceFamilyComparison s iZ W).totMap.f (Int.ofNat n)
        ((sourcePullbackChain s iZ W).f (Int.ofNat n) x) a b h α =
      deRhamMap (secPullback (f := iZ) rfl le_rfl) a (x a b h α) := by
  change deRhamSecRes (iZ ≫ s) _ a (deRhamMap (secPullback (f := iZ) rfl _) a _) = _
  exact (deRhamSecRes_secPullback (f := iZ) rfl le_rfl
    (preimageInter iZ W α).ge le_rfl _ a (x a b h α)).trans
      (congrArg (deRhamMap (secPullback (f := iZ) rfl le_rfl) a)
        (LinearMap.congr_fun (deRhamSecRes_id s _ a) (x a b h α)))

private theorem normal_pullback_eval (n a b : ℕ) (h : PLift (6 + a + b = n + 6))
    (x : ((ambientSections s).outer W).totObj n) (α : Fin (b + 1) → Fin k) :
    (outerNormalChainMap D).f (Int.ofNat n)
        ((sourcePullbackChain s iZ W).f (Int.ofNat n) x) (6 + a) b h α =
      D.rowSlot a (opensInter W α)
        (deRhamMap (secPullback (f := iZ) rfl le_rfl) a
          (x a b ⟨by have := h.down; omega⟩ α)) := by
  erw [normal_eval]
  exact congrArg (D.rowSlot a (opensInter W α)) (sourceComparison_pullback n a b _ x α)

private theorem normal_unit_eval (α : Fin 1 → Fin k) :
    (outerNormalChainMap D).f 0 (unitCochain (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))
        6 0 ⟨rfl⟩ α = D.rowSlot 0 (opensInter W α) (deRhamOne (K := K)) :=
  (normal_eval D 0 0 0 ⟨rfl⟩ _ α).trans
    (congrArg (D.rowSlot 0 (opensInter W α))
      (unit_map (secRes (iZ ≫ s) (preimageInter iZ W α).ge)))

private theorem normal_unit_restrict {U T : X.Opens} (h : T ≤ U) :
    (cohomologyRowMap (augFixedBicomplexRes s V h) 3).totMap.f 6
        (D.rowSlot 0 U (deRhamOne (K := K))) =
      D.rowSlot 0 T (deRhamOne (K := K)) :=
  (D.rowSlot_natural 0 h _).trans
    (congrArg (D.rowSlot 0 T) (unit_map (secRes (iZ ≫ s) (iZ.preimage_mono h))))

private def formEq {A : Type} [CommRing A] [Algebra K A] {p r : ℕ} (e : p = r) :
    deRhamModule K A p ≃ₗ[K] deRhamModule K A r := by
  subst r
  exact LinearEquiv.refl K _

private theorem formEq_val {A : Type} [CommRing A] [Algebra K A] {p r : ℕ}
    (e : p = r) (x : deRhamModule K A p) : (formEq e x).val = x.val := by
  subst r
  rfl

private theorem normalRow_degree (hcup : NormalRightWedge D) (U : X.Opens)
    (a q r : ℕ) (e : a + q = r)
    (x : deRhamSec (iZ ≫ s) (iZ ⁻¹ᵁ U) a) (ω : deRhamSec s U q) :
    internalCup q (fun p c ↦ rowCupSlot s V U p q c ω)
        (6 + a) (6 + r) (by omega) (D.rowSlot a U x) =
      D.rowSlot r U (formEq e
        (deRhamWedge K (Sec (iZ ≫ s) (iZ ⁻¹ᵁ U)) a q x
          (deRhamMap (secPullback (f := iZ) rfl le_rfl) q ω))) := by
  subst r
  exact normalRow_cup_right D hcup U a q x ω

private theorem normal_unit_internal (hcup : NormalRightWedge D) (U : X.Opens)
    (q : ℕ) (ω : deRhamSec s U q) :
    internalCup q (fun p c ↦ rowCupSlot s V U p q c ω)
        6 (6 + q) rfl (D.rowSlot 0 U (deRhamOne (K := K))) =
      D.rowSlot q U (deRhamMap (secPullback (f := iZ) rfl le_rfl) q ω) := by
  refine (normalRow_degree D hcup U 0 q q (Nat.zero_add q) (deRhamOne (K := K)) ω).trans ?_
  apply congrArg (D.rowSlot q U)
  apply Subtype.ext
  rw [formEq_val, deRhamWedge_coe]
  simp only [deRhamOne, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply, one_mul]

private theorem normalCup_selected (hcup : NormalRightWedge D) (a b : ℕ)
    (α : Fin (b + 1) → Fin k)
    (z : ((ambientSections s).outer W).totObj (a + b)) :
    outerCupTerm s ((augSections s V).row 3) (rowCupSlot s V) W 6 (a + b) z
        (6 + a) b ⟨by omega⟩ α ⟨a, by omega⟩
        ((outerNormalChainMap D).f 0 (unitCochain (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))) =
      D.rowSlot a (opensInter W α)
        (deRhamMap (secPullback (f := iZ) rfl le_rfl) a (z a b ⟨rfl⟩ α)) :=
  outerCupTerm_selected s ((augSections s V).row 3) (rowCupSlot s V) W 6 a b α z _ _
    (fun front ↦
      (congrArg (fun y ↦ internalCup a (fun p c ↦ rowCupSlot s V (opensInter W α) p a c
          (deRhamSecRes s (inter_subtuple W α id) a (z a b ⟨rfl⟩ (α ∘ id)))) 6 (6 + a) rfl
          ((((augSections s V).row 3).res (inter_subtuple W α front)).totMap.f (Int.ofNat 6) y))
        (normal_unit_eval D (α ∘ front))).trans
      ((congrArg (internalCup a (fun p c ↦ rowCupSlot s V (opensInter W α) p a c
          (deRhamSecRes s (inter_subtuple W α id) a (z a b ⟨rfl⟩ (α ∘ id)))) 6 (6 + a) rfl)
        (normal_unit_restrict D (inter_subtuple W α front))).trans
      ((normal_unit_internal D hcup (opensInter W α) a _).trans
        (congrArg (fun ω ↦ D.rowSlot a (opensInter W α)
          (deRhamMap (secPullback (f := iZ) rfl le_rfl) a ω))
          (LinearMap.congr_fun (deRhamSecRes_id s (opensInter W α) a) (z a b ⟨rfl⟩ α))))))

private theorem normalCup_term_zero (t r b : ℕ) (h : PLift (r + b = 6 + t))
    (z : ((ambientSections s).outer W).totObj t) (α : Fin (b + 1) → Fin k)
    (j : Fin (t + 1)) (hlt : r - j.val < 6) :
    outerCupTerm s ((augSections s V).row 3) (rowCupSlot s V) W 6 t z r b h α j
        ((outerNormalChainMap D).f 0 (unitCochain (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))) = 0 :=
  outerCupTerm_eq_zero s ((augSections s V).row 3) (rowCupSlot s V) W 6 t z r b h α j _
    (fun b' h' β ↦ congrFun (normal_lt D 0 (r - j.val) b' h' hlt _) β)

/-- The normal cochain in unshifted row degree `6+n`. -/
def normalCochain (n : ℕ)
    (x : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).totObj n) :
    (outerSupportedRow s V W).obj (6 + Int.ofNat n) :=
  cechTotCast (((augSections s V).row 3).total.outer W) (Nat.add_comm n 6)
    ((outerNormalChainMap D).f (Int.ofNat n) x)

/-- The outer normal map is strictly right-linear on pulled-back ambient cochains. -/
theorem outerNormalChainMap_cup_right_cochain (hcup : NormalRightWedge D) (q : ℕ)
    (z : ((ambientSections s).outer W).totObj q) :
    normalCochain D q ((sourcePullbackChain s iZ W).f (Int.ofNat q) z) =
      (PR_row s V W).cup 6 (Int.ofNat q)
        (normalCochain D 0 (unitCochain (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))) z := by
  refine Eq.trans ?_ (PR_row_cup_nat s V W 6 q _ z).symm
  funext r b h α
  change PLift (r + b = 6 + q) at h
  refine Eq.trans ?_ (outerCup_apply s ((augSections s V).row 3) (rowCupSlot s V) W 6 q z
    _ r b h α).symm
  change (outerNormalChainMap D).f (Int.ofNat q)
      ((sourcePullbackChain s iZ W).f (Int.ofNat q) z) r b ⟨by have := h.down; omega⟩ α = _
  by_cases hr : 6 ≤ r
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hq : q = a + b := by have := h.down; omega
    subst q
    rw [Finset.sum_eq_single (⟨a, by omega⟩ : Fin (a + b + 1))]
    · exact (normal_pullback_eval D (a + b) a b _ z α).trans
        (normalCup_selected D hcup a b α z).symm
    · intro j _ hj
      by_cases hc : j.val ≤ 6 + a ∧ (a + b) - j.val ≤ b
      · exact normalCup_term_zero D (a + b) (6 + a) b h z α j (by
          simp only [ne_eq, Fin.ext_iff] at hj
          omega)
      · exact outerCupTerm_of_not s ((augSections s V).row 3) (rowCupSlot s V) W 6 (a + b) z
          (6 + a) b h α j _ hc
    · simp
  · refine (congrFun (normal_lt D q r b _ (by omega) _) α).trans ?_
    exact (Finset.sum_eq_zero fun j _ ↦
      normalCup_term_zero D q r b h z α j (by omega)).symm

private theorem objEq_closed (C : KComplex K) {n r : ℤ} (e : n = r)
    (x : C.obj n) (hx : C.d n x = 0) : C.d r (C.objEq e x) = 0 := by
  subst r
  exact hx

private theorem H_equiv_mkH (C : KComplex K) {n r : ℤ} (e : n = r)
    (x : C.obj n) (hx : C.d n x = 0) :
    C.H_equiv e (C.mkH n x hx) =
      C.mkH r (C.objEq e x) (objEq_closed C e x hx) := by
  subst r
  rfl

/-- The induced normal map with its degree-six displacement made explicit. -/
def normalImage (q : ℕ)
    (x : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot.H (Int.ofNat q)) :
    (outerSupportedRow s V W).H (6 + Int.ofNat q) :=
  (outerSupportedRow s V W).H_equiv (add_comm (Int.ofNat q) 6)
    (shiftCohomologyEquiv (outerSupportedRow s V W) 6 (Int.ofNat q)
      ((outerNormalChainMap D).mapH (Int.ofNat q) x))

private theorem normalCochain_closed (n : ℕ)
    (x : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot.obj (Int.ofNat n))
    (hx : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot.d (Int.ofNat n) x = 0) :
    (outerSupportedRow s V W).d (6 + Int.ofNat n) (normalCochain D n x) = 0 := by
  have hd : (shiftComplex (outerSupportedRow s V W) 6).d (Int.ofNat n)
      ((outerNormalChainMap D).f (Int.ofNat n) x) = 0 := by
    rw [(outerNormalChainMap D).comm_apply, hx, map_zero]
  change (outerSupportedRow s V W).objEq
    (by omega : (Int.ofNat n + 6) + 1 = (Int.ofNat n + 1) + 6)
    ((outerSupportedRow s V W).d (Int.ofNat n + 6)
      ((outerNormalChainMap D).f (Int.ofNat n) x)) = 0 at hd
  have hz := ((outerSupportedRow s V W).objEq _).map_eq_zero_iff.mp hd
  change (outerSupportedRow s V W).d (6 + Int.ofNat n)
    (cechTotCast (((augSections s V).row 3).total.outer W) (Nat.add_comm n 6)
      ((outerNormalChainMap D).f (Int.ofNat n) x)) = 0
  erw [← objEq_totCast]
  exact objEq_closed (outerSupportedRow s V W) _ _ hz

private theorem normalImage_mkH (n : ℕ)
    (x : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot.obj (Int.ofNat n))
    (hx : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot.d (Int.ofNat n) x = 0) :
    normalImage D n ((familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot.mkH (Int.ofNat n) x hx) =
      (outerSupportedRow s V W).mkH (6 + Int.ofNat n) (normalCochain D n x)
        (normalCochain_closed D n x hx) := by
  unfold normalImage
  rw [KChainMap.mapH_mkH]
  change (outerSupportedRow s V W).H_equiv (add_comm (Int.ofNat n) 6)
    ((outerSupportedRow s V W).mkH (Int.ofNat n + 6)
      ((outerNormalChainMap D).f (Int.ofNat n) x) _) = _
  erw [H_equiv_mkH]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  exact Subtype.ext (objEq_totCast (((augSections s V).row 3).total.outer W) (Nat.add_comm n 6) _)

/-- Right cup with a pulled-back ambient class commutes with the normal map,
with the degree-six displacement explicit and exact sign `+1`. -/
theorem outerNormalChainMap_cup_right (hcup : NormalRightWedge D) (q : ℕ)
    (α : ((ambientSections s).outer W).tot.H (Int.ofNat q)) :
    normalImage D q (sourcePullback s iZ W (Int.ofNat q) α) =
      (PR_row s V W).mapH 6 (Int.ofNat q)
        (normalImage D 0 (rowFamilyUnitClass (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))) α := by
  induction α using Submodule.Quotient.induction_on with
  | H a =>
    change normalImage D q ((sourcePullbackChain s iZ W).mapH (Int.ofNat q)
      (((ambientSections s).outer W).tot.mkH (Int.ofNat q) a.val a.property)) = _
    erw [KChainMap.mapH_mkH, normalImage_mkH]
    change _ = (PR_row s V W).mapH 6 (Int.ofNat q)
      (normalImage D 0 ((familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot.mkH 0
        (unitCochain (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))
        (unitCochain_closed (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))))
      (((ambientSections s).outer W).tot.mkH (Int.ofNat q) a.val a.property)
    erw [normalImage_mkH, KComplex.GradedPairing.mapH_mkH]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    exact Subtype.ext (outerNormalChainMap_cup_right_cochain D hcup q a.val)

/-- Inverting the support roof preserves the normal projection formula with sign `+1`. -/
theorem outerAugGysin_cup_right (hcup : NormalRightWedge D)
    (h : OuterConcentrated s V W) (q : ℕ)
    (α : ((ambientSections s).outer W).tot.H (Int.ofNat q)) :
    (outerRoofEquiv s V W h (6 + Int.ofNat q)).symm
        (normalImage D q (sourcePullback s iZ W (Int.ofNat q) α)) =
      (PA_aug s V W).mapH 6 (Int.ofNat q)
        ((outerRoofEquiv s V W h 6).symm
          (normalImage D 0 (rowFamilyUnitClass (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)))) α := by
  rw [outerNormalChainMap_cup_right D hcup]
  exact outerRoofEquiv_symm_cup_right s V W h 6 (Int.ofNat q) _ α

end Normal

section FiberGysin

variable {s V} {Z : Scheme} {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
variable (W : FinAffineCover X) (D : CoherentNormalData s V iZ hZ W.open_)

/-- The canonical supported-row-to-fiber equivalence sends the normal image of
an ambient pullback to right cup with the normal unit, with exact sign `+1`. -/
theorem outerFiberGysin_cup_right (hcup : NormalRightWedge D)
    (h : OuterConcentrated s V W.open_) (q : ℕ)
    (α : ((ambientSections s).outer W.open_).tot.H (Int.ofNat q)) :
    supportedRowFiberEquiv s V W.open_ h (6 + Int.ofNat q)
        (normalImage D q (sourcePullback s iZ W.open_ (Int.ofNat q) α)) =
      (PF_fiber s V W).mapH 6 (Int.ofNat q)
        (supportedRowFiberEquiv s V W.open_ h 6
          (normalImage D 0 (rowFamilyUnitClass (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W.open_ i)))) α :=
  (congrArg ((outerFiberComparison s V W.open_).mapH (6 + Int.ofNat q))
      (outerAugGysin_cup_right D hcup h q α)).trans
    (outerFiberComparison_cup_right s V W 5 q _ α)

end FiberGysin

end Pairings

end QcrGysinBTGlobalOuterRowCup

/-! ## Compatibility namespace exports -/

namespace QcrGysinBTGlobalOuterRowCupClose
export QcrGysinBTGlobalOuterRowCup
  (augCupSlot_vertical horizontalCupSign augCupSlot_horizontal
   columnDegreeEq coherentDegreeEq augCoherentEquiv_degreeEq rowInsert_degreeEq
   internalCup_rowInsert_degree tailCupSlot tailCupSign localTailExtract_internalCup
   NormalRightWedge normalClass_cup_right normalRow_cup_right
   smartIncl_cup_of_extensions smartProj_cup_of_extensions
   smartIncl_mapH_cup_of_extensions smartProj_mapH_cup_of_extensions
   outerRoofEquiv_cup_right_of_extensions outerRoofEquiv_symm_cup_right_of_extensions)
end QcrGysinBTGlobalOuterRowCupClose

namespace QcrGysinBTGlobalOuterRowCupDone
export QcrGysinBTGlobalOuterRowCup
  (internalCup_add internalCup_lt outerTailCup
   localTailExtract_internalCup_reindex tailExtract_outerAugCup)
end QcrGysinBTGlobalOuterRowCupDone

namespace QcrGysinBTGlobalOuterRowCupPairings
export QcrGysinBTGlobalOuterRowCup
  (PA_aug PA_aug_cup_nat PS_smart PS_smart_cup_nat
   PR_row PR_row_cup_nat outerRoofEquiv_symm_cup_right)
end QcrGysinBTGlobalOuterRowCupPairings

namespace QcrGysinBTGlobalOuterRowCupEnd
abbrev familyUnitClass {K : Type} [CommRing K] {Y : Scheme}
    (t : Y ⟶ Spec (CommRingCat.of K)) {k : ℕ} (T : Fin k → Y.Opens) :
    (familyBicomplex t T).tot.H 0 :=
  QcrGysinBTGlobalOuterRowCup.rowFamilyUnitClass t T
export QcrGysinBTGlobalOuterRowCup
  (PC_cup_outerTailCup PF_fiber
   outerFiberComparison_cup_right_cochain outerFiberComparison_cup_right
   familyPullbackInter familyPullback sourcePullbackChain sourcePullback
   normalCochain outerNormalChainMap_cup_right_cochain normalImage
   outerNormalChainMap_cup_right outerAugGysin_cup_right outerFiberGysin_cup_right)
end QcrGysinBTGlobalOuterRowCupEnd
