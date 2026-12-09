import Proposal.OrderThreeFixedCohomology
import Proposal.BicomplexFiniteDiagonal
import Proposal.KComplexPointwiseEquiv

/-!
# Fixed total cohomology from the four actual fixed columns

The action is degreewise on the original bicomplex and commutes with both
original differentials. The invariant bicomplex uses literal kernels of
that action minus the identity. No degeneration assertion is used.

Prepared with OpenAI ChatGPT assistance. Development elaboration and
independent kernel replay are recorded separately from full verification.
-/

set_option autoImplicit false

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

#print axioms CycleQ2FixedBicomplexDimension.totalFixedComparison_bijective
#print axioms CycleQ2FixedBicomplexDimension.columnFixedComparison_bijective
#print axioms CycleQ2FixedBicomplexDimension.fixed_total_three_bound
#print axioms CycleQ2FixedBicomplexDimension.fixed_total_three_le_sixty_six
