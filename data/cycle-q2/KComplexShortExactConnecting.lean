import HodgeComputer.Constructions.CechDeRham.Bicomplex

/-!
# Degree-two connecting map from actual degreewise exact cochain maps

Checked with Lean 4.36.0 and independent leanchecker replay. The native
conormal instantiation is a separate module with its own verification status.

The construction uses the existing mapping fiber. The explicit comparison
`a ↦ (i(a),0)` is proved bijective on H³ from the degreewise exact sequence.
The connecting map has the conventional positive sign on d of a lifted
cocycle; the existing fiber differential accounts for the minus sign in
its definition. The native conormal module instantiates all exactness inputs.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2KComplexShortExactConnecting

open HodgeComputer.CechDeRham

universe u v
variable {K : Type u} [CommRing K] {A B C : KComplex.{u,v} K}
    (i : KChainMap A B) (g : KChainMap B C)
    (hi : ∀ n, Function.Injective (i.f n))
    (hg : ∀ n, Function.Surjective (g.f n))
    (hexact : ∀ n, Function.Exact (i.f n) (g.f n))

include hexact in
theorem composition_zero (n : ℤ) (a : A.obj n) : g.f n (i.f n a) = 0 :=
  (hexact n (i.f n a)).mpr ⟨a, rfl⟩

def toFiber : KChainMap A (KComplex.fib g) where
  f n := (i.f n).prod (0 : A.obj n →ₗ[K] C.obj (n - 1))
  comm n := by
    apply LinearMap.ext
    intro a
    apply Prod.ext
    · exact i.comm_apply n a
    · change C.objEq (add_sub_cancel_right n 1).symm
        (g.f n (i.f n a) - C.dEq (sub_add_cancel n 1) 0) = 0
      rw [composition_zero i g hexact, map_zero, sub_self, map_zero]

include hi hg in
theorem toFiber_H3_zero (x : A.H 3)
    (hx : (toFiber i g hexact).mapH 3 x = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    have ha0 : A.d 3 a.val = 0 := a.property
    change (toFiber i g hexact).mapH 3 (A.mkH 3 a.val ha0) = 0 at hx
    rw [KChainMap.mapH_mkH] at hx
    have hm := ((KComplex.fib g).mkH_eq_zero_iff 3 _ _).mp hx
    obtain ⟨w, hw⟩ := ((KComplex.fib g).mem_boundaries_succ_iff 2 _).mp hm
    have hwB : B.dEq (show (2 : ℤ) + 1 = 3 by decide) w.1 = i.f 3 a.val :=
      congrArg Prod.fst hw
    have hwC : g.f 2 w.1 - C.dEq (show (1 : ℤ) + 1 = 2 by decide) w.2 = 0 :=
      congrArg Prod.snd hw
    obtain ⟨b, hb⟩ := hg 1 w.2
    have hz : g.f 2 (w.1 - B.dEq (show (1 : ℤ) + 1 = 2 by decide) b) = 0 := by
      rw [map_sub, ← g.comm_dEq (show (1 : ℤ) + 1 = 2 by decide) b, hb]
      exact hwC
    obtain ⟨t, ht⟩ := (hexact 2 _).mp hz
    have hdd : B.dEq (show (2 : ℤ) + 1 = 3 by decide)
        (B.dEq (show (1 : ℤ) + 1 = 2 by decide) b) = 0 := by
      change B.d 2 (B.dEq (show (1 : ℤ) + 1 = 2 by decide) b) = 0
      exact B.d_dEq (show (1 : ℤ) + 1 = 2 by decide) b
    have hdt : A.dEq (show (2 : ℤ) + 1 = 3 by decide) t = a.val := by
      apply hi 3
      rw [← i.comm_dEq (show (2 : ℤ) + 1 = 3 by decide) t, ht, map_sub, hdd, sub_zero]
      exact hwB
    change A.mkH 3 a.val ha0 = 0
    apply (A.mkH_eq_zero_iff 3 _ _).mpr
    exact (A.mem_boundaries_succ_iff 2 _).mpr ⟨t, hdt⟩

include hi hg in
theorem toFiber_H3_injective : Function.Injective ((toFiber i g hexact).mapH 3) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply toFiber_H3_zero i g hi hg hexact (x - y)
  rw [map_sub, hxy, sub_self]

include hi hg in
theorem toFiber_H3_surjective : Function.Surjective ((toFiber i g hexact).mapH 3) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    have hz0 : (KComplex.fib g).d 3 z.val = 0 := z.property
    have hzB : B.d 3 z.val.1 = 0 := congrArg Prod.fst hz0
    have hzC : g.f 3 z.val.1 - C.dEq (show (2 : ℤ) + 1 = 3 by decide) z.val.2 = 0 :=
      congrArg Prod.snd hz0
    obtain ⟨b, hb⟩ := hg 2 z.val.2
    have hker : g.f 3 (z.val.1 - B.dEq (show (2 : ℤ) + 1 = 3 by decide) b) = 0 := by
      rw [map_sub, ← g.comm_dEq (show (2 : ℤ) + 1 = 3 by decide) b, hb]
      exact hzC
    obtain ⟨a, ha⟩ := (hexact 3 _).mp hker
    have hda : A.d 3 a = 0 := by
      apply hi (3 + 1)
      rw [map_zero, ← i.comm_apply 3 a, ha, map_sub, hzB,
        B.d_dEq (show (2 : ℤ) + 1 = 3 by decide), sub_self]
    refine ⟨A.mkH 3 a hda, ?_⟩
    rw [KChainMap.mapH_mkH]
    change (KComplex.fib g).mkH 3 (i.f 3 a, 0) _ =
      (KComplex.fib g).mkH 3 z.val hz0
    apply ((KComplex.fib g).mkH_eq_mkH_iff 3 _ _ _ _).mpr
    apply ((KComplex.fib g).mem_boundaries_succ_iff 2 _).mpr
    refine ⟨(-b, 0), Prod.ext ?_ ?_⟩
    · change B.dEq (show (2 : ℤ) + 1 = 3 by decide) (-b) = i.f 3 a - z.val.1
      rw [map_neg, ha]
      abel
    · change g.f 2 (-b) - C.dEq (show (1 : ℤ) + 1 = 2 by decide) 0 =
        (0 : C.obj 2) - (show C.obj 2 from z.val.2)
      rw [map_neg, hb, map_zero, sub_zero, zero_sub]

def fiberH3Equiv : A.H 3 ≃ₗ[K] (KComplex.fib g).H 3 :=
  LinearEquiv.ofBijective ((toFiber i g hexact).mapH 3)
    ⟨toFiber_H3_injective i g hi hg hexact, toFiber_H3_surjective i g hi hg hexact⟩

/-- The positive connecting convention is the negative of the existing
mapping-fiber connecting map transported through the actual inclusion. -/
def connecting : C.H 2 →ₗ[K] A.H 3 :=
  -((fiberH3Equiv i g hi hg hexact).symm.toLinearMap.comp (KComplex.fibConnecting g 3))

include hi in
theorem lift_closed (b : B.obj 2) (a : A.obj 3)
    (ha : i.f 3 a = B.dEq (show (2 : ℤ) + 1 = 3 by decide) b) : A.d 3 a = 0 := by
  apply hi (3 + 1)
  rw [map_zero, ← i.comm_apply 3 a, ha]
  exact B.d_dEq (show (2 : ℤ) + 1 = 3 by decide) b

/-- The actual cocycle formula fixes the connecting sign: lift c to b,
write d(b)=i(a), and take the class of a. -/
theorem connecting_on_lift (c : C.obj 2) (hc : C.d 2 c = 0)
    (b : B.obj 2) (hb : g.f 2 b = c) (a : A.obj 3)
    (ha : i.f 3 a = B.dEq (show (2 : ℤ) + 1 = 3 by decide) b) :
    connecting i g hi hg hexact (C.mkH 2 c hc) =
      A.mkH 3 a (lift_closed i hi b a ha) := by
  apply (fiberH3Equiv i g hi hg hexact).injective
  change fiberH3Equiv i g hi hg hexact
      (-((fiberH3Equiv i g hi hg hexact).symm
        (KComplex.fibConnecting g 3 (C.mkH 2 c hc)))) = _
  rw [map_neg, LinearEquiv.apply_symm_apply]
  have hfneg : (KComplex.fib g).d 3 (0, -c) = 0 := by
    apply Prod.ext (map_zero _) ?_
    change g.f 3 0 - C.dEq (show (2 : ℤ) + 1 = 3 by decide) (-c) = 0
    rw [map_zero, map_neg, show C.dEq (show (2 : ℤ) + 1 = 3 by decide) c = 0 from hc,
      neg_zero, sub_self]
  have hneg : -(KComplex.fibConnecting g 3 (C.mkH 2 c hc)) =
      (KComplex.fib g).mkH 3 (0, -c) hfneg := by
    change -((KComplex.fib g).boundariesInCycles 3).mkQ ⟨(0, c), _⟩ =
      ((KComplex.fib g).boundariesInCycles 3).mkQ ⟨(0, -c), _⟩
    rw [← map_neg]
    apply congrArg ((KComplex.fib g).boundariesInCycles 3).mkQ
    apply Subtype.ext
    exact Prod.ext (neg_zero) rfl
  rw [hneg]
  change (KComplex.fib g).mkH 3 (0, -c) hfneg =
    (toFiber i g hexact).mapH 3 (A.mkH 3 a (lift_closed i hi b a ha))
  rw [KChainMap.mapH_mkH]
  apply ((KComplex.fib g).mkH_eq_mkH_iff 3 _ _ _ _).mpr
  apply ((KComplex.fib g).mem_boundaries_succ_iff 2 _).mpr
  refine ⟨(-b, 0), Prod.ext ?_ ?_⟩
  · change B.dEq (show (2 : ℤ) + 1 = 3 by decide) (-b) = (0 : B.obj 3) - i.f 3 a
    rw [map_neg, ha, zero_sub]
  · change g.f 2 (-b) - C.dEq (show (1 : ℤ) + 1 = 2 by decide) 0 = -c - (0 : C.obj 2)
    rw [map_neg, hb, map_zero, sub_zero]

theorem connecting_eq_zero_iff (x : C.H 2) :
    connecting i g hi hg hexact x = 0 ↔ ∃ b : B.H 2, g.mapH 2 b = x := by
  change -((fiberH3Equiv i g hi hg hexact).symm (KComplex.fibConnecting g 3 x)) = 0 ↔ _
  rw [neg_eq_zero, LinearEquiv.map_eq_zero_iff]
  exact KComplex.fib_exact_at_B g 3 x

/-- Exactness at the original quotient cohomology, with no finiteness or
cohomology-vanishing premise. -/
theorem connecting_kernel :
    LinearMap.ker (connecting i g hi hg hexact) = LinearMap.range (g.mapH 2) := by
  ext x
  exact connecting_eq_zero_iff i g hi hg hexact x

theorem fiberH3Equiv_projection (x : A.H 3) :
    (KComplex.fibProj g).mapH 3 (fiberH3Equiv i g hi hg hexact x) = i.mapH 3 x := by
  have he : (KComplex.fibProj g).comp (toFiber i g hexact) = i := by
    ext n a
    rfl
  have hh := congrArg (fun f : KChainMap A B => f.mapH 3) he
  rw [KChainMap.mapH_comp] at hh
  exact LinearMap.congr_fun hh x

/-- The original inclusion kills the image of the connecting map. -/
theorem inclusion_connecting (x : C.H 2) :
    i.mapH 3 (connecting i g hi hg hexact x) = 0 := by
  change i.mapH 3 (-((fiberH3Equiv i g hi hg hexact).symm
    (KComplex.fibConnecting g 3 x))) = 0
  rw [map_neg, neg_eq_zero, ← fiberH3Equiv_projection i g hi hg hexact,
    LinearEquiv.apply_symm_apply]
  exact (KComplex.fib_exact_at_fib g 3 _).mpr ⟨x, rfl⟩

theorem connecting_injective [Subsingleton (B.H 2)] :
    Function.Injective (connecting i g hi hg hexact) := by
  intro x y he
  have hz : connecting i g hi hg hexact (x - y) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨b, hb⟩ := (connecting_eq_zero_iff i g hi hg hexact (x - y)).mp hz
  have hb0 : b = 0 := Subsingleton.elim _ _
  rw [hb0, map_zero] at hb
  exact sub_eq_zero.mp hb.symm

end CycleQ2KComplexShortExactConnecting

#print axioms CycleQ2KComplexShortExactConnecting.connecting
#print axioms CycleQ2KComplexShortExactConnecting.connecting_on_lift
#print axioms CycleQ2KComplexShortExactConnecting.connecting_kernel
#print axioms CycleQ2KComplexShortExactConnecting.inclusion_connecting
