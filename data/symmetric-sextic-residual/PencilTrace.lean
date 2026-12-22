import Proposal.PencilChart
import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Horizontal divergence from the three singular conics. Only the
three base velocities have to be traced. The remaining velocity is fixed
by the prescribed derivative of the ratio of the discriminants. -/
noncomputable section
namespace SymmetricSexticResidual.ThreeConics.Data

variable {K : Type*} [Field K] [CharZero K] [Algebra ℤ K]

def scale (p : Data K) (t : K) := 4*p.S*p.T*p.j t/t

private theorem density (D : Derivation ℤ K K) (A d k t C : K)
    (ha : A ≠ 0) (hd : d ≠ 0) (hu : 1+t ≠ 0) (hv : 1+k*t ≠ 0) (hk : D k = 0)
    (h : C^2 = -16*A^3*d^2*(1+t)*(1+k*t)) :
    D C = C*(3*D A/(2*A) + D d/d + ((1+k*t)+k*(1+t))/(2*((1+t)*(1+k*t)))*D t) := by
  have hc : C ^ 2 ≠ 0 := by
    rw [h]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) (pow_ne_zero _ hd)) hu) hv
  have c : C ≠ 0 := fun he => hc (by rw [he]; norm_num)
  have e : D (C^2)/(C^2) =
      3*D A/A + 2*D d/d + ((1+k*t)+k*(1+t))/((1+t)*(1+k*t))*D t := by
    rw [h]
    simp only [map_add,map_neg,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
      nsmul_eq_mul,Nat.cast_ofNat,D.map_one_eq_zero,hk,show D 16 = 0 from D.map_natCast 16]
    have hv' : 1+t*k ≠ 0 := by rw [mul_comm t k]; exact hv
    field_simp
    ring
  rw [sq,Derivation.leibniz,smul_eq_mul] at e
  linear_combination (norm := (field_simp; ring)) C/2 * e

variable (p : Data K)

def coeff (D : Derivation ℤ K K) :=
  -(3*D (p.S*p.T)/(2*p.S*p.T)) - D p.d/p.d

/-- Input from one moving cubic surface. The two equations use the
normal velocity and the divergence in base coordinates, respectively. -/
structure Lift (D : Fin 3 → Derivation ℤ K K) (X Y t : K) (a : Fin 3 → K) : Prop where
  normal : (∑ i, a i * D i t) = -p.m X Y t / p.g' t
  divergence : (∑ i, D i (a i/p.g' t)) =
    -(p.m' X Y t - p.m X Y t*p.g'' t/p.g' t)/(p.g' t)^2

theorem contribute (D : Fin 3 → Derivation ℤ K K) (X Y t : K) (a : Fin 3 → K)
    (hs : p.S ≠ 0) (hT : p.T ≠ 0) (hd : p.d ≠ 0) (hk : ∀ i, D i p.k = 0)
    (hh : p.h t = 0) (ht : t ≠ 0) (hu : 1+t ≠ 0) (hv : p.V t ≠ 0)
    (ha : p.Lift D X Y t a) :
    (∑ i, (D i (p.scale t * (a i / p.g' t)) +
      p.scale t * (a i / p.g' t) * p.coeff (D i))) = p.horizontal X Y t := by
  have hs2 : p.scale t ^2 = -16*(p.S*p.T)^3*p.d^2*(1+t)*p.V t := by
    have h := gram p t
    rw [hh,mul_zero,zero_sub] at h
    unfold scale
    field_simp
    linear_combination 16*h
  have hterm (i : Fin 3) : D i (p.scale t * (a i / p.g' t)) +
      p.scale t * (a i / p.g' t) * p.coeff (D i) =
      p.scale t * D i (a i / p.g' t) +
        (p.scale t * p.logUV t / p.g' t) * (a i * D i t) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      density _ _ _ _ _ _ (mul_ne_zero hs hT) hd hu hv (hk i) hs2]
    unfold coeff logUV V
    rw [mul_assoc 2 p.S p.T]
    ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ha.normal, ha.divergence]
  unfold horizontal scale
  ring

def push (r : Fin 3 → K) (z : Fin 3 → Fin 3 → K) (i : Fin 3) :=
  ∑ j, p.scale (r j) * (z j i / p.g' (r j))

def source (X Y : K) := -2 * (p.dB X Y/p.d - p.B X Y*p.dd/p.d^2)

structure Roots (r : Fin 3 → K) : Prop where
  inj : Function.Injective r
  ok : ∀ i, p.h (r i) = 0 ∧ r i ≠ 0 ∧ 1+r i ≠ 0 ∧ p.V (r i) ≠ 0 ∧ p.g' (r i) ≠ 0

theorem push_divergence (D : Fin 3 → Derivation ℤ K K) (X Y : K)
    (r : Fin 3 → K) (z : Fin 3 → Fin 3 → K)
    (hs : p.S ≠ 0) (hT : p.T ≠ 0) (hd : p.d ≠ 0) (hp : p.P ≠ 0) (hk : p.k ≠ 1)
    (hc : ∀ i, D i p.k = 0) (hr : p.Roots r) (hz : ∀ j, p.Lift D X Y (r j) (z j)) :
    (∑ i, (D i (p.push r z i) + p.push r z i * p.coeff (D i))) = p.source X Y := by
  have h := p.variation X Y r hs hT hd hp hk (fun i => (hr.ok i).1) hr.inj
    (fun i => (hr.ok i).2.2.2.2) (fun i => (hr.ok i).2.1)
    (fun i => (hr.ok i).2.2.1) (fun i => (hr.ok i).2.2.2.1)
  simp only [push,map_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl ?_) h.2
  intro i _
  obtain ⟨hh,ht,hu,hv,_⟩ := hr.ok i
  exact p.contribute D X Y _ _ hs hT hd hc hh ht hu hv (hz i)

end SymmetricSexticResidual.ThreeConics.Data
