import HodgeComputer.Constructions.CechDeRham.Bicomplex
import Mathlib.Analysis.Complex.Basic

/-!
# Passing logarithmic reduction through a Čech total complex

A partial residue relation is only defined on logarithmic cochains. Each
single column can be reduced modulo an exterior derivative if its derivative
is logarithmic. Starting at the vertices and moving towards larger
intersections then gives a representative with every column logarithmic.
The same argument applies to a primitive of a logarithmic boundary.
-/

noncomputable section
namespace EllipticPoints.Poincare
open HodgeComputer.CechDeRham

structure ResidueLaw (B C : KBicomplex.{0,0} ℂ) where
  L : ∀ {p q}, B.obj (p+1) q → C.obj p q → Prop
  zero {p q} : L (0 : B.obj (p+1) q) 0
  sub {p q} {x x' : B.obj (p+1) q} {y y' : C.obj p q} :
    L x y → L x' y' → L (x-x') (y-y')
  smul {p q} {x : B.obj (p+1) q} {y : C.obj p q} (k : ℂ) :
    L x y → L (k • x) (k • y)
  unique {p q} {x : B.obj (p+1) q} {y y' : C.obj p q} :
    L x y → L x y' → y = y'
  dh {p q} {x : B.obj (p+1) q} {y : C.obj p q} :
    L x y → L (B.dH _ _ x) (-(C.dH _ _ y))
  dv {p q} {x : B.obj (p+1) q} {y : C.obj p q} :
    L x y → L (B.dV _ _ x) (C.dV _ _ y)
  reduce {p q} {x : B.obj (p+1) q} {y : C.obj (p+1) q} :
    L (B.dH _ _ x) y → ∃ z : B.obj p q, ∃ u, L (x - B.dH _ _ z) u
  bottom {q} {x : B.obj 0 q} {y : C.obj 0 q} :
    L (B.dH _ _ x) y → y = 0

namespace ResidueLaw
variable {B C : KBicomplex.{0,0} ℂ} (R : ResidueLaw B C) {p q n : ℕ}

theorem signed {x : B.obj (p+1) q} {y : C.obj p q} (k : ℤ) (h : R.L x y) :
    R.L (k • x) (k • y) := by
  simpa only [Int.cast_smul_eq_zsmul] using R.smul (k : ℂ) h

theorem add {x x' : B.obj (p+1) q} {y y' : C.obj p q} (h : R.L x y) (h' : R.L x' y') :
    R.L (x+x') (y+y') := by
  simpa only [zero_sub,sub_neg_eq_add] using R.sub h (R.sub R.zero h')

/-- The total residue drops the form degree by one, with no sign on
the cochain itself. Its differential picks up a minus sign. -/
def Total (x : B.totObj (n+1)) (y : C.totObj n) : Prop :=
  ∀ p q (h : p+q = n), R.L (x (p+1) q ⟨by omega⟩) (y p q ⟨h⟩)

def Through (k : ℕ) (x : B.totObj (n+1)) : Prop :=
  ∀ p q (_ : q < k) (_h : p+q = n), ∃ y, R.L (x (p+1) q ⟨by omega⟩) y

theorem Total.through {R : ResidueLaw B C} {x : B.totObj (n+1)} {y : C.totObj n}
    (h : R.Total x y) (k : ℕ) : R.Through k x := fun _ _ _ he => ⟨_,h _ _ he⟩

theorem total_of_through {x : B.totObj (n+1)} (h : R.Through (n+1) x) :
    ∃ y, R.Total x y := by
  have h' (p q : ℕ) (e : PLift (p+q=n)) := h p q (by have := e.down; omega) e.down
  exact ⟨fun p q e => (h' p q e).choose,fun p q e => (h' p q ⟨e⟩).choose_spec⟩

theorem horizontal {x : B.totObj (n+1)} {y : C.totObj (n+1)}
    (hd : R.Total (B.totD _ x) y) (h : R.Through q x) (he : p+q = n) :
    ∃ t, R.L (B.dH _ _ (x (p+1) q ⟨by omega⟩)) t := by
  have hx := hd (p+1) q (by omega)
  cases q with
  | zero =>
    rw [KBicomplex.totD_succ_zero] at hx
    exact ⟨_,hx⟩
  | succ q =>
    obtain ⟨v,hv⟩ := h (p+1) q (by omega) (by omega)
    rw [KBicomplex.totD_succ_succ] at hx
    have hh := R.sub hx (R.signed ((-1 : ℤ)^(p+2)) (R.dv hv))
    rw [add_sub_cancel_right] at hh
    exact ⟨_,hh⟩

theorem slot (B : KBicomplex.{0,0} ℂ) (h : p+q=n) (z : B.obj p q) :
    B.totD n (B.totSingle h z) (p+1) q ⟨by omega⟩ = B.dH _ _ z := by
  cases q with
  | zero => rw [KBicomplex.totD_succ_zero,KBicomplex.totSingle_self]
  | succ q =>
    rw [KBicomplex.totD_succ_succ,KBicomplex.totSingle_self,
      KBicomplex.totSingle_ne_p _ _ _ _ (by omega),map_zero,smul_zero,add_zero]

theorem earlier (B : KBicomplex.{0,0} ℂ) (h : p+q=n) (z : B.obj p q)
    {a b : ℕ} (he : a+b=n) (hb : b < q) :
    B.totD n (B.totSingle h z) (a+1) b ⟨by omega⟩ = 0 := by
  cases b with
  | zero =>
    rw [KBicomplex.totD_succ_zero,KBicomplex.totSingle_ne_p _ _ _ _ (by omega),map_zero]
  | succ b =>
    rw [KBicomplex.totD_succ_succ,KBicomplex.totSingle_ne_p _ _ _ _ (by omega),
      KBicomplex.totSingle_ne_p _ _ _ _ (by omega),map_zero,map_zero,smul_zero,add_zero]

theorem next {x : B.totObj (n+1)} {y : C.totObj (n+1)}
    (hd : R.Total (B.totD _ x) y) (h : R.Through q x) (hq : q ≤ n) :
    ∃ z : B.totObj n, R.Through (q+1) (x - B.totD n z) := by
  have he : n-q+q=n := by omega
  obtain ⟨_,hh⟩ := R.horizontal hd h he
  obtain ⟨z,v,hv⟩ := R.reduce hh
  refine ⟨B.totSingle he z,?_⟩
  intro a b hb e
  simp only [Pi.sub_apply]
  by_cases h' : b=q
  · subst b
    have ha : a=n-q := by omega
    subst a
    rw [slot]
    exact ⟨_,hv⟩
  · rw [earlier _ _ _ e (by omega),sub_zero]
    exact h a b (by omega) e

theorem square (B : KBicomplex.{0,0} ℂ) (x : B.totObj n) :
    B.totD _ (B.totD _ x) = 0 :=
  LinearMap.congr_fun (B.totD_comp_totD _) x

theorem reduce_total {x : B.totObj (n+1)} {y : C.totObj (n+1)}
    (hd : R.Total (B.totD _ x) y) :
    ∃ z : B.totObj n, ∃ u, R.Total (x - B.totD n z) u := by
  have step (q : ℕ) (hq : q ≤ n+1) : ∃ z, R.Through q (x - B.totD n z) := by
    induction q with
    | zero => exact ⟨0,fun _ _ h => by omega⟩
    | succ q ih =>
      obtain ⟨z,hz⟩ := ih (by omega)
      have hh : R.Total (B.totD _ (x - B.totD n z)) y := by
        rw [map_sub,square,sub_zero]
        exact hd
      obtain ⟨t,ht⟩ := R.next hh hz (by omega)
      exact ⟨z+t,by rw [map_add,← sub_sub]; exact ht⟩
  obtain ⟨z,hz⟩ := step (n+1) le_rfl
  exact ⟨z,R.total_of_through hz⟩

end ResidueLaw
end EllipticPoints.Poincare
