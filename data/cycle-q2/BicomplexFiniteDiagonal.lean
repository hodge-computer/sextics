import HodgeComputer.Constructions.CechDeRham.Bicomplex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# A dimension bound from the actual diagonal of a first-quadrant bicomplex

Development-compiled and independently kernel-replayed with Lean 4.36.0
against the pinned proposal environment. The geometric column identifications
and protected proposal acceptance are separate obligations.

The filtration below is defined using the actual total cocycles and the actual
total-cohomology quotient. A zero leading column class is removed by an explicit
single-slot coboundary. Thus no spectral-sequence convergence or degeneration
hypothesis is introduced. The final theorem is specialized to total degree three.

For the fixed-space application this theorem must be applied to the invariant
bicomplex, after identifying its column cohomology with invariant column
cohomology by the order-three averaging operator.
-/

set_option autoImplicit false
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

#print axioms CycleQ2BicomplexFiniteDiagonal.total_three_bound
