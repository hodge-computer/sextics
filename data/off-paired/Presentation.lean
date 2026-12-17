import Proposal.Sections
import HodgeComputer.Constructions.DoubleOctic.Homotopy
import HodgeComputer.Constructions.DoubleOctic.Specializes

/-!
# A moving quadratic presentation

In affine notation the sample is (s, a⁶+s⁶, 1+a⁶s⁶, X, 1+as⁷).
Freeze the a⁶ coefficient of the second form and set aside the
constant term of the translation of X. The remaining 140 parameters
will map submersively to the 140 coefficients of the cubic.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Moving

open MvPolynomial DoubleOctic.Directions DoubleOctic.Projection DoubleOctic.CliffordMatrix
  DoubleOctic.Homotopy DoubleOctic.Specializes

def width : Fin 5 → ℕ := ![6,6,6,4,8]
def sign : Fin 5 → ℕ := ![1,0,0,0,0]
def bound : Fin 5 → ℕ := ![0,0,0,0,2]

def allowed (i : Fin 5) (n : Exp) : Prop :=
  (i = 1 → n 1 ≠ 6 ∨ n 2 ≠ 0) ∧ (i = 3 → n 1 ≠ 0 ∨ n 2 ≠ 0)

instance (i n) : Decidable (allowed i n) := by unfold allowed; infer_instance

abbrev Slot (i : Fin 5) :=
  {j : Label (width i) (bound i) (sign i) // allowed i j.val}

abbrev Dir := Σ i, Slot i
abbrev Axis := Option Dir

theorem card_axis : Fintype.card Axis = 141 := by
  rw [Fintype.card_option,Fintype.card_sigma]
  have h (i : Fin 5) : Fintype.card (Slot i) = ![24,24,25,12,55] i := by
    rw [Fintype.card_subtype]
    fin_cases i <;> decide +kernel
  simp [h,Fin.sum_univ_succ]

variable {K L : Type*} [Field K] [Field L]

def sample (K : Type*) [Field K] : Fin 5 → P K :=
  ![monomial (pack 6 0 1 0) 1,
    monomial (pack 6 6 0 0) 1 + monomial (pack 6 0 6 0) 1,
    monomial (pack 6 0 0 0) 1 + monomial (pack 6 6 6 0) 1,
    monomial (pack 4 0 0 1) 1,
    monomial (pack 8 0 0 0) 1 + monomial (pack 8 1 7 0) 1]

def move : (Dir → K) →ₗ[K] (Fin 5 → P K) where
  toFun v := ∑ j, Pi.single j.fst (monomial j.snd.val.val (v j))
  map_add' v w := by simp only [Pi.add_apply,map_add,Pi.single_add,Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,← Pi.single_smul',smul_monomial]

theorem move_apply (v : Dir → K) (i : Fin 5) :
    move v i = ∑ j : Dir, if i = j.fst then monomial j.snd.val.val (v j) else 0 := by
  simp [move,Finset.sum_apply,Pi.single_apply]

theorem move_single (j : Dir) (c : K) :
    move (Pi.single j c) = Pi.single j.fst (monomial j.snd.val.val c) := by
  funext i
  rw [move_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,Pi.single_apply]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk,map_zero,ite_self]

def extra (a : K) : Fin 5 → P K := Pi.single 3 (monomial (pack 4 0 0 0) a)

def forms (x : Axis → K) : Fin 5 → P K :=
  sample K + move (x ∘ some) + extra (x none)

theorem forms_zero : forms (0 : Axis → K) = sample K := by
  change sample K + move 0 + extra 0 = _
  simp [extra]

def readout : P K →ₗ[K] (Col → K) where
  toFun p j := p.coeff j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def base (x : Axis → K) := readout (quad (forms x))

def variation (Y : Fin 5 → P K) : (Fin 5 → P K) →ₗ[K] (Col → K) where
  toFun z := readout (grad Y ⬝ᵥ z)
  map_add' a b := by rw [dotProduct_add,map_add]
  map_smul' a v := by rw [dotProduct_smul,map_smul,RingHom.id_apply]

def tangent (Y : Fin 5 → P K) := (variation Y).comp move

theorem tangent_single (Y : Fin 5 → P K) (j : Dir) :
    tangent Y (Pi.single j 1) = readout (grad Y j.fst * monomial j.snd.val.val 1) := by
  change readout (grad Y ⬝ᵥ move (Pi.single j 1)) = _
  rw [move_single,dotProduct_single]

theorem vertical_coeff (d : Derivation ℤ K K) (p : P K) (n : Exp) :
    (vertical d p).coeff n = d (p.coeff n) := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [vertical_monomial,coeff_monomial,coeff_monomial]
    split <;> simp
  | add p q hp hq =>
    rw [map_add]
    change (vertical d p).coeff n + (vertical d q).coeff n = d (p.coeff n + q.coeff n)
    rw [map_add,hp,hq]

theorem vertical_sample (d : Derivation ℤ K K) (i : Fin 5) :
    vertical d (sample K i) = 0 := by
  fin_cases i <;> simp [sample,vertical_monomial]

theorem vertical_forms (d : Derivation ℤ K K) (x : Axis → K) :
    (fun i => vertical d (forms x i)) = move (d ∘ x ∘ some) + extra (d (x none)) := by
  funext i
  simp only [forms,Pi.add_apply,map_add,vertical_sample,zero_add,move_apply,map_sum,
    extra,Pi.single_apply,apply_ite (vertical d),vertical_monomial,map_zero,
    Function.comp_apply]

theorem differential (d : Derivation ℤ K K) (x : Axis → K) :
    (d ∘ base x) = tangent (forms x) (d ∘ x ∘ some) + variation (forms x) (extra (d (x none))) := by
  rw [tangent,LinearMap.comp_apply,← map_add,← vertical_forms]
  funext j
  have h := congrArg (fun p : P K => p.coeff j.val)
    (DoubleOctic.Homotopy.chain (vertical d) (forms x))
  exact (vertical_coeff d (quad (forms x)) j.val).symm.trans h.symm

section Specialization
variable [Algebra K L] (t : Test K L)

theorem sample_map (i : Fin 5) :
    MvPolynomial.map (algebraMap K L) (sample K i) = sample L i := by
  fin_cases i <;> simp [sample]

theorem forms_test {x : Axis → L} {y : Axis → K}
    (h : ∀ j, t.rel (x j) (y j)) (i : Fin 5) : t.Poly (forms x i) (forms y i) := by
  simp only [forms,Pi.add_apply,move_apply,Function.comp_apply,extra,Pi.single_apply]
  refine t.poly_add (t.poly_add ?_ (t.poly_sum _ fun j => ?_)) ?_
  · rw [← sample_map (K := K)]
    exact t.poly_fixed _
  · split
    · exact t.poly_monomial _ (h _)
    · exact t.poly_zero
  · split
    · exact t.poly_monomial _ (h _)
    · exact t.poly_zero

theorem gradient_test {Y : Fin 5 → P L} {Z : Fin 5 → P K} (h : ∀ i, t.Poly (Y i) (Z i))
    (i : Fin 5) : t.Poly (grad Y i) (grad Z i) := by
  fin_cases i
  · change t.Poly (-2 * Y 0) (-2 * Z 0)
    rw [neg_mul,neg_mul,two_mul,two_mul]
    exact t.poly_neg (t.poly_add (h _) (h _))
  · exact h 2
  · exact h 1
  · exact h 4
  · exact h 3

theorem tangent_test {x : Axis → L} {y : Axis → K} (h : ∀ j, t.rel (x j) (y j)) :
    t.Mat (LinearMap.toMatrix' (tangent (forms x))) (LinearMap.toMatrix' (tangent (forms y))) := by
  intro i j
  rw [LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply,tangent_single,tangent_single]
  exact t.poly_mul (gradient_test t (forms_test t h) j.fst)
    (t.poly_monomial j.snd.val.val t.ones) i.val

end Specialization

end OffPaired.Moving
