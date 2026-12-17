import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueTransport.CoordinateIndependence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Volume forms and changing a single coordinate

All intermediate residue fields have five independent coordinates.
A change of one coordinate has a two-term cofactor formula. It also
preserves commutation of the normalized coordinate derivatives.
Finite covers can be discarded by normalized trace.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired

open ResidueCalculus

abbrev Diff (K : Type*) [Field K] := Derivation ℤ K K
abbrev Directions (K : Type*) [Field K] := Fin 5 → Diff K

variable {K L : Type*} [Field K] [Field L]

/-- The coefficient of an exact top form in the given coordinates. -/
def Diverges (D : Directions K) (a : K) : Prop :=
  ∃ w : Fin 5 → K, fieldDivergence D w = a

namespace Diverges

variable {D : Directions K} {a b : K}

theorem zero : Diverges D 0 := ⟨0,by simp [fieldDivergence]⟩

theorem single (D : Directions K) (i : Fin 5) (x : K) : Diverges D (D i x) := by
  refine ⟨Pi.single i x,?_⟩
  rw [fieldDivergence,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same]
  intro j _ hj
  rw [Pi.single_eq_of_ne hj,map_zero]

theorem add (ha : Diverges D a) (hb : Diverges D b) : Diverges D (a+b) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨u+v,by simp only [fieldDivergence,Pi.add_apply,map_add,Finset.sum_add_distrib]⟩

theorem neg (ha : Diverges D a) : Diverges D (-a) := by
  obtain ⟨u,rfl⟩ := ha
  exact ⟨-u,by simp only [fieldDivergence,Pi.neg_apply,map_neg,Finset.sum_neg_distrib]⟩

theorem sub (ha : Diverges D a) (hb : Diverges D b) : Diverges D (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem scale (ha : Diverges D a) (c : K) (hc : ∀ i, D i c = 0) : Diverges D (c*a) := by
  obtain ⟨u,rfl⟩ := ha
  exact ⟨c • u,by simp only [fieldDivergence,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,
    Derivation.leibniz,hc,mul_zero,add_zero]⟩

theorem rat [CharZero K] (ha : Diverges D a) (c : ℚ) : Diverges D ((c : K)*a) :=
  ha.scale _ fun i => by
    rw [← Rat.smul_one_eq_cast, map_rat_smul, Derivation.map_one_eq_zero, smul_zero]

theorem sum {I : Type*} (s : Finset I) {a : I → K} (ha : ∀ i ∈ s, Diverges D (a i)) :
    Diverges D (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self _ _)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem descend [CharZero K] [Algebra K L] [Module.Finite K L]
    (h : Diverges (fun i => extendFiniteDerivation (L := L) (D i)) (algebraMap K L a)) :
    Diverges D a := by
  obtain ⟨v,hv⟩ := h
  refine ⟨fun i => Algebra.normalizedTrace K L (v i),?_⟩
  have h' := congrArg (Algebra.normalizedTrace K L) hv
  rw [fieldDivergence,map_sum,Algebra.normalizedTrace_algebraMap_apply_eq_self] at h'
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h'
  exact (finiteNormalizedTrace_derivation (D i) _ (extendFiniteDerivation_apply _) _).symm

end Diverges

/-- A coordinate chart includes the specified derivations on the ambient
field. They may already be extended across a finite cover. -/
structure Chart (K : Type*) [Field K] (x : Fin 5 → K) where
  D : Directions K
  coord : ∀ i j, D i (x j) = if j = i then 1 else 0
  commute : ∀ i j, Function.Commute (D i) (D j)

namespace Chart

variable {x : Fin 5 → K} (c : Chart K x)

theorem self (i : Fin 5) : c.D i (x i) = 1 := by rw [c.coord,ite_eq_left rfl]

theorem other {i j : Fin 5} (h : j ≠ i) : c.D i (x j) = 0 := by rw [c.coord,ite_eq_right h]

include c in
theorem ne (i : Fin 5) : x i ≠ 0 :=
  fun h => one_ne_zero ((c.self i).symm.trans (by rw [h,map_zero]))

theorem diff_ne (i : Fin 5) {z : K} (h : c.D i z ≠ 0) : z ≠ 0 :=
  fun hz => h (by rw [hz,map_zero])

def lift (L : Type*) [Field L] [CharZero K] [Algebra K L] [Module.Finite K L] :
    Chart L (algebraMap K L ∘ x) where
  D i := extendFiniteDerivation (c.D i)
  coord i j := by
    simp only [Function.comp_apply,extendFiniteDerivation_apply,c.coord]
    split <;> simp
  commute i j := extendFiniteDerivation_commute _ _ (c.commute i j)

def coeff (j : Fin 5) (z : K) (i : Fin 5) : K :=
  ((if j = i then 1 else 0) - c.D i z) / c.D j z

def move (j : Fin 5) (z : K) : Directions K :=
  fun i => c.D i + c.coeff j z i • c.D j

theorem move_apply (j : Fin 5) (z : K) (i : Fin 5) (a : K) :
    c.move j z i a = c.D i a + c.coeff j z i * c.D j a := rfl

theorem move_z (j : Fin 5) (z : K) (hz : c.D j z ≠ 0) (i : Fin 5) :
    c.move j z i z = if j = i then 1 else 0 := by
  rw [move_apply,coeff,div_mul_cancel₀ _ hz,add_sub_cancel]

theorem move_commute (j : Fin 5) (z : K) (hz : c.D j z ≠ 0) (i k : Fin 5) :
    Function.Commute (c.move j z i) (c.move j z k) := by
  let m := c.move j z i (c.coeff j z k) - c.move j z k (c.coeff j z i)
  have h (p : K) :
      c.move j z i (c.move j z k p) - c.move j z k (c.move j z i p) = m * c.D j p := by
    unfold m
    simp only [move_apply,map_add,Derivation.leibniz,smul_eq_mul]
    rw [c.commute i k p,c.commute i j p,c.commute k j p]
    ring
  have hm := h z
  rw [move_z _ _ _ hz,move_z _ _ _ hz] at hm
  have hm' : m = 0 := (mul_eq_zero.mp
    (hm.symm.trans (by split <;> split <;> simp))).resolve_right hz
  exact fun p => sub_eq_zero.mp ((h p).trans (by rw [hm',zero_mul]))

def change {y : Fin 5 → K} (j : Fin 5) (hz : c.D j (y j) ≠ 0)
    (h : ∀ i, i ≠ j → y i = x i) : Chart K y where
  D := c.move j (y j)
  coord i k := by
    by_cases he : k = j
    · subst k; exact c.move_z _ _ hz _
    rw [h _ he,move_apply,c.coord,c.other he,mul_zero,add_zero]
  commute := c.move_commute _ _ hz

theorem pull {j : Fin 5} {z a : K} (hz : c.D j z ≠ 0) (ha : Diverges (c.move j z) a) :
    Diverges c.D (c.D j z * a) := by
  obtain ⟨w,rfl⟩ := ha
  rw [fieldDivergence,Finset.mul_sum]
  apply Diverges.sum
  intro i _
  let b := (if j = i then (1 : K) else 0)
  have hb : c.D j b = 0 := by unfold b; split <;> simp
  have he : c.D j z * c.move j z i (w i) =
      c.D i (c.D j z * w i) + c.D j ((b - c.D i z) * w i) := by
    rw [move_apply,Derivation.leibniz,Derivation.leibniz,map_sub,hb,c.commute i j z]
    simp only [smul_eq_mul,coeff,b]
    field_simp
    ring
  rw [he]
  exact (Diverges.single _ _ _).add (Diverges.single _ _ _)

theorem pull_change {y : Fin 5 → K} (j : Fin 5) (hz : c.D j (y j) ≠ 0)
    (h : ∀ i, i ≠ j → y i = x i) {a : K}
    (ha : Diverges (c.change j hz h).D a) : Diverges c.D (c.D j (y j) * a) :=
  c.pull hz ha

theorem lift_D (L : Type*) [Field L] [CharZero K] [Algebra K L] [Module.Finite K L]
    (i : Fin 5) (a : K) :
    (c.lift L).D i (algebraMap K L a) = algebraMap K L (c.D i a) :=
  extendFiniteDerivation_apply _ _

theorem move_self (j : Fin 5) (z : K) (hz : c.D j z ≠ 0) (a : K) :
    c.move j z j a = c.D j a / c.D j z := by
  rw [move_apply,coeff,ite_eq_left rfl]
  field_simp
  ring

theorem move_of_zero {j : Fin 5} {z : K} {i : Fin 5} (hi : j ≠ i) (hz : c.D i z = 0) :
    c.move j z i = c.D i := by
  simp only [move,coeff,ite_eq_right hi,hz,sub_zero,zero_div,zero_smul,add_zero]

end Chart

/-- The common constants of a family of derivations. -/
def constants {I : Type*} (d : I → Diff K) : Subfield K where
  carrier := {x | ∀ i, d i x = 0}
  add_mem' := fun hx hy i => by rw [map_add,hx i,hy i,add_zero]
  zero_mem' := fun i => map_zero _
  neg_mem' := fun hx i => by rw [map_neg,hx i,neg_zero]
  mul_mem' := fun hx hy i => by rw [Derivation.leibniz,hx i,hy i,smul_zero,smul_zero,add_zero]
  one_mem' := fun i => Derivation.map_one_eq_zero _
  inv_mem' := fun _ hx i => by rw [Derivation.leibniz_inv,hx i,smul_zero]

theorem constant_eval_injective [CharZero K] {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → Diff K) (x : I → K) (h : ∀ i j, d i (x j) = if j=i then 1 else 0) :
    Function.Injective (MvPolynomial.eval₂Hom (constants d).subtype x) :=
  ResidueCoordinateIndependence.injective_of_coordinate_derivations _ x d (fun i a => a.property i) h

theorem dnum (d : Diff K) (n : ℕ) [n.AtLeastTwo] : d (OfNat.ofNat n) = 0 := by
  simpa only [Nat.cast_ofNat] using d.map_natCast (OfNat.ofNat n)

theorem d_i [CharZero K] (d : Diff K) {i : K} (hi : i^2 = -1) : d i = 0 := by
  have hn : i ≠ 0 := by intro h; simp [h] at hi
  have he := congrArg d hi
  rw [sq,Derivation.leibniz,smul_eq_mul,map_neg,Derivation.map_one_eq_zero,neg_zero,
    ← two_mul] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))).resolve_left hn


end OffPaired
