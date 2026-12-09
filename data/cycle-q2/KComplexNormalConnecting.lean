import Proposal.KComplexShortExactConnecting

/-!
# Degree-zero connecting map for the actual positive normal sequence

CHECKED: Lean 4.36.0 elaboration and independent leanchecker replay passed.
This is a development check, separate from protected proposal acceptance.

This uses the original mapping fiber, the same explicit inclusion into it,
and degreewise exact cochain maps. Its positive sign is fixed by the lifted
cocycle formula. The companion native module supplies the actual kernel,
normal map, and chart-gradient surjectivity proof.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2KComplexNormalConnecting

open HodgeComputer.CechDeRham
open CycleQ2KComplexShortExactConnecting (toFiber)

universe u v
variable {K : Type u} [CommRing K] {A B C : KComplex.{u,v} K}
    (i : KChainMap A B) (g : KChainMap B C)
    (hi : ∀ n, Function.Injective (i.f n))
    (hg : ∀ n, Function.Surjective (g.f n))
    (hexact : ∀ n, Function.Exact (i.f n) (g.f n))

include hi hg in
theorem toFiber_H1_zero (x : A.H 1)
    (hx : (toFiber i g hexact).mapH 1 x = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    have ha0 : A.d 1 a.val = 0 := a.property
    change (toFiber i g hexact).mapH 1 (A.mkH 1 a.val ha0) = 0 at hx
    rw [KChainMap.mapH_mkH] at hx
    have hm := ((KComplex.fib g).mkH_eq_zero_iff 1 _ _).mp hx
    obtain ⟨w, hw⟩ := ((KComplex.fib g).mem_boundaries_succ_iff 0 _).mp hm
    have hwB : B.dEq (show (0 : ℤ) + 1 = 1 by decide) w.1 = i.f 1 a.val :=
      congrArg Prod.fst hw
    have hwC : g.f 0 w.1 - C.dEq (show ((0 - 1) : ℤ) + 1 = 0 by decide) w.2 = 0 :=
      congrArg Prod.snd hw
    obtain ⟨b, hb⟩ := hg (0 - 1) w.2
    have hz : g.f 0 (w.1 - B.dEq (show ((0 - 1) : ℤ) + 1 = 0 by decide) b) = 0 := by
      rw [map_sub, ← g.comm_dEq (show ((0 - 1) : ℤ) + 1 = 0 by decide) b, hb]
      exact hwC
    obtain ⟨t, ht⟩ := (hexact 0 _).mp hz
    have hdd : B.dEq (show (0 : ℤ) + 1 = 1 by decide)
        (B.dEq (show ((0 - 1) : ℤ) + 1 = 0 by decide) b) = 0 := by
      change B.d 0 (B.dEq (show ((0 - 1) : ℤ) + 1 = 0 by decide) b) = 0
      exact B.d_dEq (show ((0 - 1) : ℤ) + 1 = 0 by decide) b
    have hdt : A.dEq (show (0 : ℤ) + 1 = 1 by decide) t = a.val := by
      apply hi 1
      rw [← i.comm_dEq (show (0 : ℤ) + 1 = 1 by decide) t, ht, map_sub, hdd, sub_zero]
      exact hwB
    change A.mkH 1 a.val ha0 = 0
    apply (A.mkH_eq_zero_iff 1 _ _).mpr
    exact (A.mem_boundaries_succ_iff 0 _).mpr ⟨t, hdt⟩

include hi hg in
theorem toFiber_H1_injective : Function.Injective ((toFiber i g hexact).mapH 1) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply toFiber_H1_zero i g hi hg hexact (x - y)
  rw [map_sub, hxy, sub_self]

include hi hg in
theorem toFiber_H1_surjective : Function.Surjective ((toFiber i g hexact).mapH 1) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    have hz0 : (KComplex.fib g).d 1 z.val = 0 := z.property
    have hzB : B.d 1 z.val.1 = 0 := congrArg Prod.fst hz0
    have hzC : g.f 1 z.val.1 - C.dEq (show (0 : ℤ) + 1 = 1 by decide) z.val.2 = 0 :=
      congrArg Prod.snd hz0
    obtain ⟨b, hb⟩ := hg 0 z.val.2
    have hker : g.f 1 (z.val.1 - B.dEq (show (0 : ℤ) + 1 = 1 by decide) b) = 0 := by
      rw [map_sub, ← g.comm_dEq (show (0 : ℤ) + 1 = 1 by decide) b, hb]
      exact hzC
    obtain ⟨a, ha⟩ := (hexact 1 _).mp hker
    have hda : A.d 1 a = 0 := by
      apply hi (1 + 1)
      rw [map_zero, ← i.comm_apply 1 a, ha, map_sub, hzB,
        B.d_dEq (show (0 : ℤ) + 1 = 1 by decide), sub_self]
    refine ⟨A.mkH 1 a hda, ?_⟩
    rw [KChainMap.mapH_mkH]
    change (KComplex.fib g).mkH 1 (i.f 1 a, 0) _ =
      (KComplex.fib g).mkH 1 z.val hz0
    apply ((KComplex.fib g).mkH_eq_mkH_iff 1 _ _ _ _).mpr
    apply ((KComplex.fib g).mem_boundaries_succ_iff 0 _).mpr
    refine ⟨(-b, 0), Prod.ext ?_ ?_⟩
    · change B.dEq (show (0 : ℤ) + 1 = 1 by decide) (-b) = i.f 1 a - z.val.1
      rw [map_neg, ha]
      abel
    · change g.f 0 (-b) - C.dEq (show ((0 - 1) : ℤ) + 1 = 0 by decide) 0 =
        (0 : C.obj 0) - (show C.obj 0 from z.val.2)
      rw [map_neg, hb, map_zero, sub_zero, zero_sub]

def fiberH1Equiv : A.H 1 ≃ₗ[K] (KComplex.fib g).H 1 :=
  LinearEquiv.ofBijective ((toFiber i g hexact).mapH 1)
    ⟨toFiber_H1_injective i g hi hg hexact, toFiber_H1_surjective i g hi hg hexact⟩

/-- The positive connecting convention is the negative of the existing
mapping-fiber connecting map transported through the actual inclusion. -/
def connecting : C.H 0 →ₗ[K] A.H 1 :=
  -((fiberH1Equiv i g hi hg hexact).symm.toLinearMap.comp (KComplex.fibConnecting g 1))

include hi in
theorem lift_closed (b : B.obj 0) (a : A.obj 1)
    (ha : i.f 1 a = B.dEq (show (0 : ℤ) + 1 = 1 by decide) b) : A.d 1 a = 0 := by
  apply hi (1 + 1)
  rw [map_zero, ← i.comm_apply 1 a, ha]
  exact B.d_dEq (show (0 : ℤ) + 1 = 1 by decide) b

/-- The actual cocycle formula fixes the connecting sign: lift c to b,
write d(b)=i(a), and take the class of a. -/
theorem connecting_on_lift (c : C.obj 0) (hc : C.d 0 c = 0)
    (b : B.obj 0) (hb : g.f 0 b = c) (a : A.obj 1)
    (ha : i.f 1 a = B.dEq (show (0 : ℤ) + 1 = 1 by decide) b) :
    connecting i g hi hg hexact (C.mkH 0 c hc) =
      A.mkH 1 a (lift_closed i hi b a ha) := by
  apply (fiberH1Equiv i g hi hg hexact).injective
  change fiberH1Equiv i g hi hg hexact
      (-((fiberH1Equiv i g hi hg hexact).symm
        (KComplex.fibConnecting g 1 (C.mkH 0 c hc)))) = _
  rw [map_neg, LinearEquiv.apply_symm_apply]
  have hfneg : (KComplex.fib g).d 1 (0, -c) = 0 := by
    apply Prod.ext (map_zero _) ?_
    change g.f 1 0 - C.dEq (show (0 : ℤ) + 1 = 1 by decide) (-c) = 0
    rw [map_zero, map_neg, show C.dEq (show (0 : ℤ) + 1 = 1 by decide) c = 0 from hc,
      neg_zero, sub_self]
  have hneg : -(KComplex.fibConnecting g 1 (C.mkH 0 c hc)) =
      (KComplex.fib g).mkH 1 (0, -c) hfneg := by
    change -((KComplex.fib g).boundariesInCycles 1).mkQ ⟨(0, c), _⟩ =
      ((KComplex.fib g).boundariesInCycles 1).mkQ ⟨(0, -c), _⟩
    rw [← map_neg]
    apply congrArg ((KComplex.fib g).boundariesInCycles 1).mkQ
    apply Subtype.ext
    exact Prod.ext (neg_zero) rfl
  rw [hneg]
  change (KComplex.fib g).mkH 1 (0, -c) hfneg =
    (toFiber i g hexact).mapH 1 (A.mkH 1 a (lift_closed i hi b a ha))
  rw [KChainMap.mapH_mkH]
  apply ((KComplex.fib g).mkH_eq_mkH_iff 1 _ _ _ _).mpr
  apply ((KComplex.fib g).mem_boundaries_succ_iff 0 _).mpr
  refine ⟨(-b, 0), Prod.ext ?_ ?_⟩
  · change B.dEq (show (0 : ℤ) + 1 = 1 by decide) (-b) = (0 : B.obj 1) - i.f 1 a
    rw [map_neg, ha, zero_sub]
  · change g.f 0 (-b) - C.dEq (show ((0 - 1) : ℤ) + 1 = 0 by decide) 0 = -c - (0 : C.obj 0)
    rw [map_neg, hb, map_zero, sub_zero]

theorem connecting_eq_zero_iff (x : C.H 0) :
    connecting i g hi hg hexact x = 0 ↔ ∃ b : B.H 0, g.mapH 0 b = x := by
  change -((fiberH1Equiv i g hi hg hexact).symm (KComplex.fibConnecting g 1 x)) = 0 ↔ _
  rw [neg_eq_zero, LinearEquiv.map_eq_zero_iff]
  exact KComplex.fib_exact_at_B g 1 x

/-- Exactness at the original quotient cohomology, with no finiteness or
cohomology-vanishing premise. -/
theorem connecting_kernel :
    LinearMap.ker (connecting i g hi hg hexact) = LinearMap.range (g.mapH 0) := by
  ext x
  exact connecting_eq_zero_iff i g hi hg hexact x

theorem fiberH1Equiv_projection (x : A.H 1) :
    (KComplex.fibProj g).mapH 1 (fiberH1Equiv i g hi hg hexact x) = i.mapH 1 x := by
  have he : (KComplex.fibProj g).comp (toFiber i g hexact) = i := by
    ext n a
    rfl
  have hh := congrArg (fun f : KChainMap A B => f.mapH 1) he
  rw [KChainMap.mapH_comp] at hh
  exact LinearMap.congr_fun hh x

/-- The original inclusion kills the image of the connecting map. -/
theorem inclusion_connecting (x : C.H 0) :
    i.mapH 1 (connecting i g hi hg hexact x) = 0 := by
  change i.mapH 1 (-((fiberH1Equiv i g hi hg hexact).symm
    (KComplex.fibConnecting g 1 x))) = 0
  rw [map_neg, neg_eq_zero, ← fiberH1Equiv_projection i g hi hg hexact,
    LinearEquiv.apply_symm_apply]
  exact (KComplex.fib_exact_at_fib g 1 _).mpr ⟨x, rfl⟩

theorem connecting_injective [Subsingleton (B.H 0)] :
    Function.Injective (connecting i g hi hg hexact) := by
  intro x y he
  have hz : connecting i g hi hg hexact (x - y) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨b, hb⟩ := (connecting_eq_zero_iff i g hi hg hexact (x - y)).mp hz
  have hb0 : b = 0 := Subsingleton.elim _ _
  rw [hb0, map_zero] at hb
  exact sub_eq_zero.mp hb.symm

/-- Vanishing of the original middle H¹ makes the positive normal
connecting map surjective onto the original kernel H¹. -/
theorem connecting_surjective [Subsingleton (B.H 1)] :
    Function.Surjective (connecting i g hi hg hexact) := by
  intro x
  have hz : (KComplex.fibProj g).mapH 1 (fiberH1Equiv i g hi hg hexact x) = 0 := by
    rw [fiberH1Equiv_projection]
    exact Subsingleton.elim _ _
  obtain ⟨y,hy⟩ := (KComplex.fib_exact_at_fib g 1 _).mp hz
  refine ⟨-y, ?_⟩
  change -((fiberH1Equiv i g hi hg hexact).symm (KComplex.fibConnecting g 1 (-y))) = x
  rw [map_neg, map_neg, neg_neg, hy, LinearEquiv.symm_apply_apply]

end CycleQ2KComplexNormalConnecting

#print axioms CycleQ2KComplexNormalConnecting.connecting
#print axioms CycleQ2KComplexNormalConnecting.connecting_on_lift
#print axioms CycleQ2KComplexNormalConnecting.connecting_kernel
#print axioms CycleQ2KComplexNormalConnecting.connecting_surjective
