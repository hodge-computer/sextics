import HodgeComputer.Constructions.CechDeRham.Bicomplex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp
import Proposal.OrderThreeFixedCohomology
import Proposal.KComplexPointwiseEquiv
import Proposal.GeometricRelativeHodgePullback
import HodgeComputer.Constructions.CechDeRham.Complex

/-!
# Bounding invariant de Rham cohomology in degree three by its four columns

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## A dimension bound from the actual diagonal of a first-quadrant bicomplex

The filtration below is defined using the actual total cocycles and the actual
total-cohomology quotient. A zero leading column class is removed by an explicit
single-slot coboundary. Thus no spectral-sequence convergence or degeneration
hypothesis is introduced. The final theorem is specialized to total degree three.

For the fixed-space application this theorem must be applied to the invariant
bicomplex, after identifying its column cohomology with invariant column
cohomology by the order-three averaging operator.
-/

noncomputable section

namespace CycleQ2BicomplexFiniteDiagonal

open HodgeComputer.CechDeRham Module

universe u v
variable {K : Type u} [Field K] (B : KBicomplex.{u,v} K)

def column (p : ℕ) : KComplex.{u,v} K :=
  KComplex.ofNat (B.obj p) (B.dV p) (B.dV_dV p)

def Filtered {n : ℕ} (p : ℕ) (z : B.totObj n) : Prop :=
  ∀ a b h, a < p → z a b h = 0

def closedGe (n p : ℕ) : Submodule K (B.totObj n) where
  carrier := {z | B.totD n z = 0 ∧ Filtered B p z}
  zero_mem' := ⟨map_zero _, fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx, fx⟩ ⟨hy, fy⟩
    refine ⟨by rw [map_add, hx, hy, add_zero], ?_⟩
    intro a b h ha
    change x a b h + y a b h = 0
    rw [fx _ _ _ ha, fy _ _ _ ha, add_zero]
  smul_mem' := by
    rintro c x ⟨hx, fx⟩
    refine ⟨by rw [map_smul, hx, smul_zero], ?_⟩
    intro a b h ha
    change c • x a b h = 0
    rw [fx _ _ _ ha, smul_zero]

def classMap (n p : ℕ) : closedGe B n p →ₗ[K] B.tot.H (n : ℤ) := by
  let j : closedGe B n p →ₗ[K] B.tot.cycles (n : ℤ) :=
    { toFun := fun z => ⟨z.val, z.property.1⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact (B.tot.boundariesInCycles (n : ℤ)).mkQ.comp j

def cohomGe (n p : ℕ) : Submodule K (B.tot.H (n : ℤ)) :=
  LinearMap.range (classMap B n p)

theorem cohomGe_antitone (n : ℕ) {p r : ℕ} (hpr : p ≤ r) :
    cohomGe B n r ≤ cohomGe B n p := by
  rintro x ⟨z, rfl⟩
  refine ⟨⟨z.val, z.property.1, ?_⟩, rfl⟩
  intro a b h ha
  exact z.property.2 a b h (lt_of_lt_of_le ha hpr)

theorem cohomGe_zero (n : ℕ) : cohomGe B n 0 = ⊤ := by
  apply top_unique
  intro x _
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    exact ⟨⟨z.val, z.property, fun _ _ _ ha => by omega⟩, rfl⟩

theorem cohomGe_above (n p : ℕ) (hnp : n < p) : cohomGe B n p = ⊥ := by
  apply bot_unique
  rintro x ⟨z, rfl⟩
  have hz : z.val = 0 := by
    funext a b h
    exact z.property.2 a b h (by have := h.down; omega)
  have ez : z = 0 := Subtype.ext hz
  simpa only [ez, map_zero] using (show (0 : B.tot.H (n : ℤ)) ∈
    (⊥ : Submodule K (B.tot.H (n : ℤ))) from Submodule.zero_mem _)

theorem leading_closed (p q : ℕ) (z : B.totObj (p + q))
    (hz : B.totD (p + q) z = 0) (fz : Filtered B p z) :
    B.dV p q (z p q ⟨rfl⟩) = 0 := by
  have h := congrFun (congrFun (congrFun hz p) (q + 1)) ⟨by omega⟩
  cases p with
  | zero => simpa only [KBicomplex.totD_zero_succ, Pi.zero_apply] using h
  | succ p =>
    rw [KBicomplex.totD_succ_succ, fz _ _ _ (by omega), map_zero, zero_add] at h
    have hh := congrArg (fun x => (-1 : ℤ) ^ (p + 1) • x) h
    simpa only [smul_smul, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_smul, Pi.zero_apply, smul_zero] using hh

/-- Remove an exact leading vertical component without changing the actual
total cohomology class. The sign is the sign in `KBicomplex.totD`. -/
theorem remove_exact_leading (p q : ℕ) (z : B.totObj (p + q + 1))
    (hz : B.totD (p + q + 1) z = 0) (fz : Filtered B p z)
    (b : B.obj p q) (hb : B.dV p q b = z p (q + 1) ⟨by omega⟩) :
    ∃ (v : B.totObj (p + q + 1)) (hv : B.totD (p + q + 1) v = 0),
      Filtered B (p + 1) v ∧
      B.tot.mkH ((p + q + 1 : ℕ) : ℤ) v hv =
        B.tot.mkH ((p + q + 1 : ℕ) : ℤ) z hz := by
  let w := B.totSingle (rfl : p + q = p + q) ((-1 : ℤ) ^ p • b)
  let v := z - B.totD (p + q) w
  have hdd : B.totD (p + q + 1) (B.totD (p + q) w) = 0 :=
    LinearMap.congr_fun (B.totD_comp_totD (p + q)) w
  have hv : B.totD (p + q + 1) v = 0 := by
    rw [show v = _ from rfl, map_sub, hz, hdd, sub_zero]
  refine ⟨v, hv, ?_, ?_⟩
  · intro a c h ha
    by_cases hap : a < p
    · change z a c h - B.totD (p + q) w a c h = 0
      rw [fz _ _ _ hap, B.totD_totSingle_lt rfl _ h hap, sub_zero]
    · have hap' : a = p := by omega
      have hc : c = q + 1 := by have := h.down; omega
      subst a c
      change z p (q + 1) h - B.totD (p + q) w p (q + 1) h = 0
      rw [B.totD_totSingle_self rfl _, map_zsmul, smul_smul,
        ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
        hb, sub_self]
  · symm
    apply (B.tot.mkH_eq_mkH_iff _ _ _ _ _).mpr
    apply (B.tot.mem_boundaries_succ_iff ((p + q : ℕ) : ℤ) _).mpr
    refine ⟨w, ?_⟩
    change B.totD (p + q) w = z - (z - B.totD (p + q) w)
    abel

def leadingMap (p q : ℕ) : closedGe B (p + q) p →ₗ[K] (column B p).H (q : ℤ) := by
  let j : closedGe B (p + q) p →ₗ[K] (column B p).cycles (q : ℤ) :=
    { toFun := fun z => ⟨z.val p q ⟨rfl⟩,
        leading_closed B p q z.val z.property.1 z.property.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact ((column B p).boundariesInCycles (q : ℤ)).mkQ.comp j

def nextSubmodule (n p : ℕ) : Submodule K (cohomGe B n p) :=
  (cohomGe B n (p + 1)).comap (cohomGe B n p).subtype

abbrev Graded (n p : ℕ) := cohomGe B n p ⧸ nextSubmodule B n p

def gradedMap (n p : ℕ) : closedGe B n p →ₗ[K] Graded B n p :=
  (nextSubmodule B n p).mkQ.comp (classMap B n p).rangeRestrict

theorem gradedMap_surjective (n p : ℕ) : Function.Surjective (gradedMap B n p) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    obtain ⟨z, hz⟩ := x.property
    refine ⟨z, ?_⟩
    change Submodule.Quotient.mk ((classMap B n p).rangeRestrict z) =
      Submodule.Quotient.mk x
    congr 1
    exact Subtype.ext hz

/-- The only geometric input to the dimension step is the column cohomology.
The necessary inclusion of kernels is proved by actual coboundary correction. -/
theorem leading_ker_le_graded_ker (p q : ℕ) :
    LinearMap.ker (leadingMap B p q) ≤ LinearMap.ker (gradedMap B (p + q) p) := by
  intro z hz
  change leadingMap B p q z = 0 at hz
  change (nextSubmodule B (p + q) p).mkQ
    ((classMap B (p + q) p).rangeRestrict z) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change classMap B (p + q) p z ∈ cohomGe B (p + q) (p + 1)
  cases q with
  | zero =>
    have hb := ((column B p).mkH_eq_zero_iff 0
      (z.val p 0 ⟨rfl⟩) (leading_closed B p 0 z.val z.property.1 z.property.2)).mp hz
    obtain ⟨b, hb⟩ := hb
    have hz0 : z.val p 0 ⟨rfl⟩ = 0 := by
      have hzero : (column B p).dEq (sub_add_cancel (0 : ℤ) 1) b = 0 := rfl
      exact hb.symm.trans hzero
    refine ⟨⟨z.val, z.property.1, ?_⟩, rfl⟩
    intro a c h ha
    by_cases hap : a < p
    · exact z.property.2 _ _ _ hap
    · have hpa : a = p := by omega
      have hc : c = 0 := by have := h.down; omega
      subst a c
      exact hz0
  | succ q =>
    obtain ⟨b, hb⟩ := ((column B p).mem_boundaries_succ_iff (q : ℤ) _).mp
      (((column B p).mkH_eq_zero_iff _ _
        (leading_closed B p (q + 1) z.val z.property.1 z.property.2)).mp hz)
    change B.dV p q b = z.val p (q + 1) ⟨rfl⟩ at hb
    obtain ⟨v, hv, fv, ev⟩ := remove_exact_leading B p q z.val
      z.property.1 z.property.2 b hb
    exact ⟨⟨v, hv, fv⟩, ev⟩

section RangeDescent
variable {V W P : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup P] [Module K P]

def descendRange (f : V →ₗ[K] W) (g : V →ₗ[K] P)
    (h : LinearMap.ker f ≤ LinearMap.ker g) : LinearMap.range f →ₗ[K] P :=
  ((LinearMap.ker f).liftQ g h).comp f.quotKerEquivRange.symm.toLinearMap

theorem descendRange_image (f : V →ₗ[K] W) (g : V →ₗ[K] P)
    (h : LinearMap.ker f ≤ LinearMap.ker g) (x : V) :
    descendRange f g h (f.rangeRestrict x) = g x := by
  have he : f.quotKerEquivRange.symm (f.rangeRestrict x) = f.ker.mkQ x :=
    f.quotKerEquivRange.symm_apply_apply (f.ker.mkQ x)
  change (f.ker.liftQ g h) (f.quotKerEquivRange.symm (f.rangeRestrict x)) = g x
  rw [he]
  rfl

theorem finite_of_kernel_control [Module.Finite K W]
    (f : V →ₗ[K] W) (g : V →ₗ[K] P)
    (h : LinearMap.ker f ≤ LinearMap.ker g) (hg : Function.Surjective g) :
    Module.Finite K P ∧ finrank K P ≤ finrank K W := by
  have hs : Function.Surjective (descendRange f g h) := by
    intro y
    obtain ⟨x, hx⟩ := hg y
    exact ⟨f.rangeRestrict x, (descendRange_image f g h x).trans hx⟩
  let : Module.Finite K P := Module.Finite.of_surjective (descendRange f g h) hs
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_surjective hs).trans
    (Submodule.finrank_le _)⟩

end RangeDescent

theorem graded_bound (p q : ℕ) [Module.Finite K ((column B p).H (q : ℤ))] :
    Module.Finite K (Graded B (p + q) p) ∧
      finrank K (Graded B (p + q) p) ≤ finrank K ((column B p).H (q : ℤ)) :=
  finite_of_kernel_control (leadingMap B p q) (gradedMap B (p + q) p)
    (leading_ker_le_graded_ker B p q) (gradedMap_surjective B (p + q) p)

theorem finite_step (p q : ℕ)
    [Module.Finite K (cohomGe B (p + q) (p + 1))]
    [Module.Finite K ((column B p).H (q : ℤ))] :
    Module.Finite K (cohomGe B (p + q) p) ∧
      finrank K (cohomGe B (p + q) p) ≤
        finrank K (cohomGe B (p + q) (p + 1)) +
          finrank K ((column B p).H (q : ℤ)) := by
  let e : nextSubmodule B (p + q) p ≃ₗ[K] cohomGe B (p + q) (p + 1) :=
    Submodule.comapSubtypeEquivOfLe (cohomGe_antitone B (p + q) (by omega))
  let : Module.Finite K (nextSubmodule B (p + q) p) :=
    Module.Finite.of_injective e.toLinearMap e.injective
  have hg := graded_bound B p q
  let : Module.Finite K (Graded B (p + q) p) := hg.1
  let : Module.Finite K (cohomGe B (p + q) p) :=
    Module.Finite.of_submodule_quotient (nextSubmodule B (p + q) p)
  refine ⟨inferInstance, ?_⟩
  have hd := (nextSubmodule B (p + q) p).finrank_quotient_add_finrank
  have he := e.finrank_eq
  dsimp only [Graded] at hg
  omega

/-- Total degree three is finite and bounded by its four actual column
cohomology groups. No vanishing of Hodge-to-de Rham differentials is used. -/
theorem total_three_bound
    [Module.Finite K ((column B 0).H 3)]
    [Module.Finite K ((column B 1).H 2)]
    [Module.Finite K ((column B 2).H 1)]
    [Module.Finite K ((column B 3).H 0)] :
    Module.Finite K (B.tot.H 3) ∧
      finrank K (B.tot.H 3) ≤
        finrank K ((column B 0).H 3) + finrank K ((column B 1).H 2) +
        finrank K ((column B 2).H 1) + finrank K ((column B 3).H 0) := by
  have e4 := cohomGe_above B 3 4 (by decide)
  let : Module.Finite K (cohomGe B 3 4) := by rw [e4]; infer_instance
  have d4 : finrank K (cohomGe B 3 4) = 0 := by rw [e4]; exact finrank_bot K _
  have h3 := finite_step B 3 0
  let : Module.Finite K (cohomGe B 3 3) := h3.1
  have h2 := finite_step B 2 1
  let : Module.Finite K (cohomGe B 3 2) := h2.1
  have h1 := finite_step B 1 2
  let : Module.Finite K (cohomGe B 3 1) := h1.1
  have h0 := finite_step B 0 3
  let : Module.Finite K (cohomGe B 3 0) := h0.1
  have hs : Function.Surjective (cohomGe B 3 0).subtype := by
    intro x
    exact ⟨⟨x, by rw [cohomGe_zero]; trivial⟩, rfl⟩
  let : Module.Finite K (B.tot.H 3) :=
    Module.Finite.of_surjective (cohomGe B 3 0).subtype hs
  refine ⟨inferInstance, ?_⟩
  have hd : finrank K (B.tot.H 3) ≤ finrank K (cohomGe B 3 0) :=
    LinearMap.finrank_le_finrank_of_surjective hs
  have hd3 : finrank K (cohomGe B 3 3) ≤
      finrank K (cohomGe B 3 4) + finrank K ((column B 3).H 0) := h3.2
  have hd2 : finrank K (cohomGe B 3 2) ≤
      finrank K (cohomGe B 3 3) + finrank K ((column B 2).H 1) := h2.2
  have hd1 : finrank K (cohomGe B 3 1) ≤
      finrank K (cohomGe B 3 2) + finrank K ((column B 1).H 2) := h1.2
  have hd0 : finrank K (cohomGe B 3 0) ≤
      finrank K (cohomGe B 3 1) + finrank K ((column B 0).H 3) := h0.2
  omega

end CycleQ2BicomplexFiniteDiagonal

end

/-!
## Fixed total cohomology from the four actual fixed columns

The action is degreewise on the original bicomplex and commutes with both
original differentials. The invariant bicomplex uses literal kernels of
that action minus the identity. No degeneration assertion is used.
-/

noncomputable section
namespace CycleQ2FixedBicomplexDimension

open HodgeComputer.CechDeRham Module
open CycleQ2BicomplexFiniteDiagonal (column)
open CycleQ2OrderThreeFixedCohomology (fixedComplex Fixed)

universe u v
variable {K : Type u} [Field K]

structure Morphism (B C : KBicomplex.{u,v} K) where
  f : ∀ p q, B.obj p q →ₗ[K] C.obj p q
  horizontal : ∀ p q x, C.dH p q (f p q x) = f (p + 1) q (B.dH p q x)
  vertical : ∀ p q x, C.dV p q (f p q x) = f p (q + 1) (B.dV p q x)

namespace Morphism
variable {B C : KBicomplex.{u,v} K} (F : Morphism B C)

def totalComponent (n : ℕ) : B.totObj n →ₗ[K] C.totObj n where
  toFun x p q h := F.f p q (x p q h)
  map_add' _ _ := by funext p q h; exact map_add _ _ _
  map_smul' r x := by funext p q h; exact map_smul _ _ _

theorem totalComponent_diff (n : ℕ) (x : B.totObj n) :
    C.totD n (F.totalComponent n x) = F.totalComponent (n + 1) (B.totD n x) := by
  funext p q h
  change C.totD n (F.totalComponent n x) p q h = F.f p q (B.totD n x p q h)
  cases p with
  | zero =>
    cases q with
    | zero => have := h.down; omega
    | succ q =>
      rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
      exact F.vertical 0 q _
  | succ p =>
    cases q with
    | zero =>
      rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
      exact F.horizontal p 0 _
    | succ q =>
      rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ, map_add, map_zsmul]
      exact congrArg₂ (fun a b => a + (-1 : ℤ) ^ (p + 1) • b)
        (F.horizontal p (q + 1) _) (F.vertical (p + 1) q _)

def totalMapComponent (n : ℤ) : B.tot.obj n →ₗ[K] C.tot.obj n :=
  match n with
    | Int.ofNat n => F.totalComponent n
    | Int.negSucc _ => 0

def totalMap : KChainMap B.tot C.tot where
  f := F.totalMapComponent
  comm n := by
    cases n with
    | ofNat n => exact LinearMap.ext (F.totalComponent_diff n)
    | negSucc n =>
      apply LinearMap.ext
      intro x
      change (0 : C.tot.obj (Int.negSucc n + 1)) =
        F.totalMapComponent (Int.negSucc n + 1) (0 : B.tot.obj (Int.negSucc n + 1))
      exact (map_zero _).symm

def columnMapComponent (p : ℕ) (n : ℤ) : (column B p).obj n →ₗ[K] (column C p).obj n :=
  match n with
    | Int.ofNat q => F.f p q
    | Int.negSucc _ => 0

def columnMap (p : ℕ) : KChainMap (column B p) (column C p) where
  f := F.columnMapComponent p
  comm n := by
    cases n with
    | ofNat q => exact LinearMap.ext (F.vertical p q)
    | negSucc q =>
      apply LinearMap.ext
      intro x
      change (0 : (column C p).obj (Int.negSucc q + 1)) =
        F.columnMapComponent p (Int.negSucc q + 1) (0 : (column B p).obj (Int.negSucc q + 1))
      exact (map_zero _).symm

end Morphism

variable {B : KBicomplex.{u,v} K} (a : Morphism B B)

abbrev FixedEntry (p q : ℕ) := LinearMap.ker (a.f p q - LinearMap.id)

theorem fixed_entry (p q : ℕ) (x : FixedEntry a p q) : a.f p q x.val = x.val :=
  sub_eq_zero.mp x.property

def fixedBicomplex : KBicomplex.{u,v} K where
  obj p q := FixedEntry a p q
  dH p q := {
    toFun x := ⟨B.dH p q x.val, by
      change a.f (p + 1) q (B.dH p q x.val) - B.dH p q x.val = 0
      rw [← a.horizontal, fixed_entry, sub_self]⟩
    map_add' _ _ := by apply Subtype.ext; exact map_add _ _ _
    map_smul' _ _ := by apply Subtype.ext; exact map_smul _ _ _ }
  dV p q := {
    toFun x := ⟨B.dV p q x.val, by
      change a.f p (q + 1) (B.dV p q x.val) - B.dV p q x.val = 0
      rw [← a.vertical, fixed_entry, sub_self]⟩
    map_add' _ _ := by apply Subtype.ext; exact map_add _ _ _
    map_smul' _ _ := by apply Subtype.ext; exact map_smul _ _ _ }
  dH_dH p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact B.dH_dH_apply p q x.val
  dV_dV p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact B.dV_dV_apply p q x.val
  comm p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact B.comm_apply p q x.val

def fixedInclusion : Morphism (fixedBicomplex a) B where
  f p q := (FixedEntry a p q).subtype
  horizontal _ _ _ := rfl
  vertical _ _ _ := rfl

theorem total_inclusion_fixed (n : ℤ) (x : (fixedBicomplex a).tot.obj n) :
    a.totalMap.f n ((fixedInclusion a).totalMap.f n x) =
      (fixedInclusion a).totalMap.f n x := by
  cases n with
  | ofNat n =>
    funext p q h
    exact fixed_entry a p q (x p q h)
  | negSucc n => exact Subsingleton.elim (α := PUnit) _ _

def totalFixedComparison :
    KChainMap (fixedBicomplex a).tot (fixedComplex B.tot a.totalMap) where
  f n := ((fixedInclusion a).totalMap.f n).codRestrict (Fixed B.tot a.totalMap n)
    (fun x => sub_eq_zero.mpr (total_inclusion_fixed a n x))
  comm n := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (fixedInclusion a).totalMap.comm_apply n x

theorem totalFixedComparison_bijective (n : ℤ) :
    Function.Bijective ((totalFixedComparison a).f n) := by
  cases n with
  | negSucc n =>
    constructor
    · exact fun _ _ _ => Subsingleton.elim (α := PUnit) _ _
    · intro y
      refine ⟨PUnit.unit, ?_⟩
      apply Subtype.ext
      exact Subsingleton.elim (α := PUnit) _ _
  | ofNat n =>
    constructor
    · intro x y h
      have he := congrArg Subtype.val h
      funext p q hn
      apply Subtype.ext
      exact congrFun (congrFun (congrFun he p) q) hn
    · intro y
      let x : (fixedBicomplex a).totObj n := fun p q h =>
        ⟨y.val p q h, by
          have hy := congrFun (congrFun (congrFun
            (CycleQ2OrderThreeFixedCohomology.fixed_eq B.tot a.totalMap n y) p) q) h
          exact sub_eq_zero.mpr hy⟩
      refine ⟨x, ?_⟩
      apply Subtype.ext
      rfl

theorem column_inclusion_fixed (p : ℕ) (n : ℤ)
    (x : (column (fixedBicomplex a) p).obj n) :
    (a.columnMap p).f n (((fixedInclusion a).columnMap p).f n x) =
      ((fixedInclusion a).columnMap p).f n x := by
  cases n with
  | ofNat q => exact fixed_entry a p q x
  | negSucc q => exact Subsingleton.elim (α := PUnit) _ _

def columnFixedComparison (p : ℕ) :
    KChainMap (column (fixedBicomplex a) p) (fixedComplex (column B p) (a.columnMap p)) where
  f n := (((fixedInclusion a).columnMap p).f n).codRestrict
    (Fixed (column B p) (a.columnMap p) n)
    (fun x => sub_eq_zero.mpr (column_inclusion_fixed a p n x))
  comm n := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact ((fixedInclusion a).columnMap p).comm_apply n x

theorem columnFixedComparison_bijective (p : ℕ) (n : ℤ) :
    Function.Bijective ((columnFixedComparison a p).f n) := by
  cases n with
  | negSucc q =>
    constructor
    · exact fun _ _ _ => Subsingleton.elim (α := PUnit) _ _
    · intro y
      refine ⟨PUnit.unit, ?_⟩
      apply Subtype.ext
      exact Subsingleton.elim (α := PUnit) _ _
  | ofNat q =>
    constructor
    · intro x y h
      exact Subtype.ext (congrArg Subtype.val h)
    · intro y
      exact ⟨⟨y.val, y.property⟩, Subtype.ext rfl⟩

variable [CharZero K]
  (ha : ∀ p q (x : B.obj p q), a.f p q (a.f p q (a.f p q x)) = x)

include ha in
theorem total_cube (n : ℤ) (x : B.tot.obj n) :
    a.totalMap.f n (a.totalMap.f n (a.totalMap.f n x)) = x := by
  cases n with
  | ofNat n =>
    funext p q h
    exact ha p q (x p q h)
  | negSucc n => exact Subsingleton.elim (α := PUnit) _ _

include ha in
theorem column_cube (p : ℕ) (n : ℤ) (x : (column B p).obj n) :
    (a.columnMap p).f n ((a.columnMap p).f n ((a.columnMap p).f n x)) = x := by
  cases n with
  | ofNat q => exact ha p q x
  | negSucc q => exact Subsingleton.elim (α := PUnit) _ _

abbrev FixedTotalH (n : ℤ) :=
  CycleQ2OrderThreeFixedCohomology.FixedH B.tot a.totalMap n

abbrev FixedColumnH (p : ℕ) (q : ℤ) :=
  CycleQ2OrderThreeFixedCohomology.FixedH (column B p) (a.columnMap p) q

/-- Invariant total cohomology uses the original action on the total complex. -/
def totalCohomologyEquiv (n : ℤ) :
    (fixedBicomplex a).tot.H n ≃ₗ[K] FixedTotalH a n :=
  (CycleQ2KComplexPointwiseEquiv.cohomologyEquiv (totalFixedComparison a)
    (totalFixedComparison_bijective a) n).trans
      (CycleQ2OrderThreeFixedCohomology.fixedCohomologyEquiv B.tot a.totalMap
        (total_cube a ha) n)

/-- Each invariant column uses its literal original cochain action. -/
def columnCohomologyEquiv (p : ℕ) (q : ℤ) :
    (column (fixedBicomplex a) p).H q ≃ₗ[K] FixedColumnH a p q :=
  (CycleQ2KComplexPointwiseEquiv.cohomologyEquiv (columnFixedComparison a p)
    (columnFixedComparison_bijective a p) q).trans
      (CycleQ2OrderThreeFixedCohomology.fixedCohomologyEquiv (column B p) (a.columnMap p)
        (column_cube a ha p) q)

variable
  [Module.Finite K (FixedColumnH a 0 3)]
  [Module.Finite K (FixedColumnH a 1 2)]
  [Module.Finite K (FixedColumnH a 2 1)]
  [Module.Finite K (FixedColumnH a 3 0)]

include ha in
/-- The four fixed diagonal groups control the original total fixed group,
without any Hodge-to-de Rham degeneration assumption. -/
theorem fixed_total_three_bound :
    Module.Finite K (FixedTotalH a 3) ∧
      finrank K (FixedTotalH a 3) ≤
        finrank K (FixedColumnH a 0 3) + finrank K (FixedColumnH a 1 2) +
        finrank K (FixedColumnH a 2 1) + finrank K (FixedColumnH a 3 0) := by
  let e₀ := columnCohomologyEquiv a ha 0 3
  let e₁ := columnCohomologyEquiv a ha 1 2
  let e₂ := columnCohomologyEquiv a ha 2 1
  let e₃ := columnCohomologyEquiv a ha 3 0
  let : Module.Finite K ((column (fixedBicomplex a) 0).H 3) :=
    Module.Finite.of_injective e₀.toLinearMap e₀.injective
  let : Module.Finite K ((column (fixedBicomplex a) 1).H 2) :=
    Module.Finite.of_injective e₁.toLinearMap e₁.injective
  let : Module.Finite K ((column (fixedBicomplex a) 2).H 1) :=
    Module.Finite.of_injective e₂.toLinearMap e₂.injective
  let : Module.Finite K ((column (fixedBicomplex a) 3).H 0) :=
    Module.Finite.of_injective e₃.toLinearMap e₃.injective
  obtain ⟨hfinite, hbound⟩ := CycleQ2BicomplexFiniteDiagonal.total_three_bound (fixedBicomplex a)
  let : Module.Finite K ((fixedBicomplex a).tot.H 3) := hfinite
  let e := totalCohomologyEquiv a ha 3
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, ?_⟩
  calc
    finrank K (FixedTotalH a 3) = finrank K ((fixedBicomplex a).tot.H 3) := e.finrank_eq.symm
    _ ≤ finrank K ((column (fixedBicomplex a) 0).H 3) +
        finrank K ((column (fixedBicomplex a) 1).H 2) +
        finrank K ((column (fixedBicomplex a) 2).H 1) +
        finrank K ((column (fixedBicomplex a) 3).H 0) := hbound
    _ = _ := by rw [e₀.finrank_eq, e₁.finrank_eq, e₂.finrank_eq, e₃.finrank_eq]

include ha in
theorem fixed_total_three_le_sixty_six
    (h₀ : finrank K (FixedColumnH a 0 3) = 0)
    (h₁ : finrank K (FixedColumnH a 1 2) ≤ 33)
    (h₂ : finrank K (FixedColumnH a 2 1) ≤ 33)
    (h₃ : finrank K (FixedColumnH a 3 0) = 0) :
    Module.Finite K (FixedTotalH a 3) ∧ finrank K (FixedTotalH a 3) ≤ 66 := by
  obtain ⟨hfinite, hbound⟩ := fixed_total_three_bound a ha
  exact ⟨hfinite, by omega⟩

end CycleQ2FixedBicomplexDimension
end

/-!
## The fixed-space bound on the original public de Rham carrier

The bicomplex action below is the original relative-form pullback, with
the identity refinement on an invariant affine cover. Its total map is
the original pullbackChainMap. The public fixed kernel is transported by
the already published H_dR_equiv, with its actual equivariance formula.
-/

noncomputable section
namespace CycleQ2CechFixedH3Dimension

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Module
open HodgeComputer.CechDeRham CycleQ2FixedBicomplexDimension

universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
  {s : X ⟶ Spec (CommRingCat.of K)} {τ : X ⟶ X}
  (hτs : τ ≫ s = s) (U : FinAffineCover X)
  (hU : ∀ i, U.open_ i ≤ τ ⁻¹ᵁ U.open_ i)

/-- The exact existing action on every ordinary relative Čech term. -/
def action : Morphism (cechDeRhamBicomplex s U) (cechDeRhamBicomplex s U) where
  f := CycleQ2RelativeHodgePullback.pull hτs U.open_ U.open_ id hU
  horizontal p q c := by
    funext α
    exact (deRhamMap_diff
      (secPullback hτs (CycleQ2RelativeHodgePullback.inter_le U.open_ U.open_ id hU α))
      p (c (id ∘ α))).symm
  vertical := CycleQ2RelativeHodgePullback.differential hτs U.open_ U.open_ id hU

omit [CharZero K] [X.IsSeparated] in
theorem totalMap_eq :
    (action hτs U hU).totalMap = pullbackChainMap hτs U U id hU := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q h α
    rfl
  | negSucc n => rfl

variable (hτ : (τ ≫ τ) ≫ τ = 𝟙 X)

include hτ in
private theorem section_cube (W : X.Opens) (hW : W ≤ τ ⁻¹ᵁ W) :
    (secPullback hτs hW).comp ((secPullback hτs hW).comp (secPullback hτs hW)) =
      AlgHom.id K (Sec s W) := by
  have hτ' : τ ≫ τ ≫ τ = 𝟙 X := by rw [← Category.assoc, hτ]
  have hid (e : W ≤ (τ ≫ τ ≫ τ) ⁻¹ᵁ W) :
      (τ ≫ τ ≫ τ).appLE W W e = 𝟙 Γ(X,W) := by
    rw [CycleQ2RelativeHodgePullback.appLE_of_eq hτ' e (by simp)]
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    change 𝟙 _ ≫ X.presheaf.map (𝟙 (op W)) = _
    rw [X.presheaf.map_id, Category.id_comp]
  ext x
  change (τ.appLE W W hW ≫ τ.appLE W W hW ≫ τ.appLE W W hW).hom x = x
  rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE, hid]
  rfl

include hτ in
theorem action_cube (p q : ℕ) (x : (cechDeRhamBicomplex s U).obj p q) :
    (action hτs U hU).f p q ((action hτs U hU).f p q
      ((action hτs U hU).f p q x)) = x := by
  let x' : cechObj s U.open_ p q := x
  change (action hτs U hU).f p q ((action hτs U hU).f p q
    ((action hτs U hU).f p q x')) = x'
  funext α
  let e : Sec s (U.inter α) →ₐ[K] Sec s (U.inter α) :=
    secPullback hτs (CycleQ2RelativeHodgePullback.inter_le U.open_ U.open_ id hU α)
  change deRhamMap e p (deRhamMap e p (deRhamMap e p (x' α))) = x' α
  rw [← LinearMap.comp_apply, ← deRhamMap_comp,
    ← LinearMap.comp_apply, ← deRhamMap_comp]
  have hc : (e.comp e).comp e = AlgHom.id K (Sec s (U.inter α)) := by
    exact (section_cube hτs hτ (U.inter α) _)
  rw [hc, deRhamMap_id]
  rfl

abbrev FixedColumn (p : ℕ) (q : ℤ) := FixedColumnH (action hτs U hU) p q

variable (hX : Nonempty (FinAffineCover X))

/-- The literal fixed kernel is transported through the original cover
equivalence, using the published pullback comparison. -/
def publicFixedEquiv (n : ℤ) :
    FixedTotalH (action hτs U hU) n ≃ₗ[K]
      LinearMap.ker (H_dR_pullback hτs hX hX n - LinearMap.id) := by
  refine CycleQ2KComplexPointwiseEquiv.fixedKernelEquiv
    (H_dR_equiv s hX U n) ((action hτs U hU).totalMap.mapH n)
    (H_dR_pullback hτs hX hX n) ?_
  intro x
  rw [H_dR_pullback_eq_pullbackChainMap hτs hX hX U U id hU n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [totalMap_eq]
  rfl

variable
  [Module.Finite K (FixedColumn hτs U hU 0 3)]
  [Module.Finite K (FixedColumn hτs U hU 1 2)]
  [Module.Finite K (FixedColumn hτs U hU 2 1)]
  [Module.Finite K (FixedColumn hτs U hU 3 0)]

include hτ in
/-- The actual four coherent fixed columns bound the original public fixed
H³, for any chosen finite-cover witness used to define that carrier. -/
theorem fixed_H_dR_three_bound :
    Module.Finite K (LinearMap.ker (H_dR_pullback hτs hX hX 3 - LinearMap.id)) ∧
      finrank K (LinearMap.ker (H_dR_pullback hτs hX hX 3 - LinearMap.id)) ≤
        finrank K (FixedColumn hτs U hU 0 3) + finrank K (FixedColumn hτs U hU 1 2) +
        finrank K (FixedColumn hτs U hU 2 1) + finrank K (FixedColumn hτs U hU 3 0) := by
  obtain ⟨hfinite, hbound⟩ := fixed_total_three_bound (action hτs U hU) (action_cube hτs U hU hτ)
  let : Module.Finite K (FixedTotalH (action hτs U hU) 3) := hfinite
  let e := publicFixedEquiv hτs U hU hX 3
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, e.finrank_eq.symm.trans_le hbound⟩

include hτ in
theorem fixed_H_dR_three_le_sixty_six
    (h₀ : finrank K (FixedColumn hτs U hU 0 3) = 0)
    (h₁ : finrank K (FixedColumn hτs U hU 1 2) ≤ 33)
    (h₂ : finrank K (FixedColumn hτs U hU 2 1) ≤ 33)
    (h₃ : finrank K (FixedColumn hτs U hU 3 0) = 0) :
    Module.Finite K (LinearMap.ker (H_dR_pullback hτs hX hX 3 - LinearMap.id)) ∧
      finrank K (LinearMap.ker (H_dR_pullback hτs hX hX 3 - LinearMap.id)) ≤ 66 := by
  obtain ⟨hfinite, hbound⟩ := fixed_H_dR_three_bound hτs U hU hτ hX
  exact ⟨hfinite, by omega⟩

end CycleQ2CechFixedH3Dimension
end
