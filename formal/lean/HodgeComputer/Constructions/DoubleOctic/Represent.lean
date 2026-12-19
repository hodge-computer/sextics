import HodgeComputer.Constructions.DoubleOctic.Twist
import HodgeComputer.Constructions.DoubleOctic.OddFrame
import HodgeComputer.Constructions.DoubleOctic.Expansion

/-!
# Simultaneous reduction over the generic and special points

A representation records a rational class and a specialized vector.
The common multiplier has value one at the special point. At poles at
most two we also track the degree-16 polynomial modulo the gradient
ideal to detect a nonzero relation.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Represent

open MvPolynomial DoubleOctic.SeedRelation DoubleOctic.Directions DoubleOctic.Euler DoubleOctic.Twist DoubleOctic.Grading
  DoubleOctic.Presentation DoubleOctic.Rank DoubleOctic.Separation DoubleOctic.OddFrame DoubleOctic.Specializes
noncomputable section

variable {K : Type} [Field K] {F : Type*} [Field F] [Algebra (Poly K) F]

/-- The sum of the 144 normalized rational functions. -/
def realize (H : F) : Vec K →+ F where
  toFun v := ∑ a : Frame, inc F (v a) * letter H (level a) (monomial a.val (1 : K))
  map_zero' := by simp
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]

theorem realize_smul (H : F) (c : K) (v : Vec K) :
    realize H (c • v) = inc F c * realize H v := by
  simp [realize, Finset.mul_sum, mul_assoc]

theorem realize_single (H : F) (a : Frame) (c : K) :
    realize H (Pi.single a c) = letter H (level a) (monomial a.val c) := by
  classical
  change (∑ b : Frame, inc F ((Pi.single a c : Vec K) b) *
    letter H (level b) (monomial b.val (1 : K))) = _
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), Pi.single_eq_same, letter_monomial _ c a]
  intro b _ hn
  rw [Pi.single_eq_of_ne hn, map_zero, zero_mul]

def highest : Vec K →ₗ[K] Poly K where
  toFun v := ∑ a : Frame, if level a = 2 then monomial a.val (v a) else 0
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  map_smul' c v := by
    simp [Finset.smul_sum, smul_ite, smul_monomial]

theorem highest_single (a : Frame) (c : K) :
    highest (Pi.single a c) = if level a = 2 then monomial a.val c else 0 := by
  change (∑ b : Frame, if level b = 2 then monomial b.val (Pi.single a c b) else 0) = _
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), Pi.single_eq_same]
  intro b _ hn
  simp [Pi.single_eq_of_ne hn]

theorem grad_scale {f p : Poly K} (hp : p ∈ gradient f) (c : K) :
    c • p ∈ gradient f := by
  rw [smul_eq_C_mul]
  exact (gradient f).mul_mem_left _ hp

variable [CharZero K] [IsFractionRing (Poly K) F]

abbrev fieldValue (F : Type*) [Field F] [Algebra (Poly K) F] (f : Poly K) :=
  algebraMap (Poly K) F f

def Rep (t : Test ℚ K) (f : Poly K) (track : Prop) (x : F) (y : Vec ℚ) (p : Poly K) : Prop :=
  ∃ (c : K) (v : Vec K), t.rel c 1 ∧ (∀ a, t.rel (v a) (y a)) ∧
    Exact K (fieldValue F f) (inc F c * x - realize (fieldValue F f) v) ∧
    (track → c • p - highest v ∈ gradient f)

variable {t : Test ℚ K} {f p q : Poly K} {track : Prop} {x z : F} {y w : Vec ℚ}

theorem rep_zero : Rep t f track (0 : F) 0 0 := by
  refine ⟨1, 0, t.ones, fun _ => t.zeros, ?_, ?_⟩
  · rw [mul_zero, map_zero, sub_zero]
    exact TwistedDeRham.twistedExact_zero
  · simp

theorem Rep.add (h : Rep t f track x y p) (h' : Rep t f track z w q) :
    Rep t f track (x+z) (y+w) (p+q) := by
  obtain ⟨a, u, ha, hu, he, hg⟩ := h
  obtain ⟨b, v, hb, hv, he', hg'⟩ := h'
  refine ⟨a*b, b • u + a • v, ?_, fun i => ?_, ?_, fun ht => ?_⟩
  · simpa only [mul_one] using t.mul ha hb
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using t.add (t.mul hb (hu i)) (t.mul ha (hv i))
  · rw [map_mul, map_add, realize_smul, realize_smul]
    convert (he.mul b).add (he'.mul a) using 1
    ring
  · rw [map_add, map_smul, map_smul]
    convert (gradient f).add_mem (grad_scale (hg ht) b) (grad_scale (hg' ht) a) using 1
    module

theorem Rep.scale (h : Rep t f track x y p) {a : K} {b : ℚ} (ha : t.rel a b) :
    Rep t f track (inc F a * x) (b • y) (a • p) := by
  obtain ⟨c, v, hc, hv, he, hg⟩ := h
  refine ⟨c, a • v, hc, fun i => t.mul ha (hv i), ?_, fun ht => ?_⟩
  · rw [realize_smul, mul_left_comm, ← mul_sub]
    exact he.mul _
  · rw [map_smul, smul_comm c a, ← smul_sub]
    exact grad_scale (hg ht) _

theorem Rep.divide (a : K) (ha : t.rel a 1)
    (h : Rep t f track (inc F a * x) y (a • p)) : Rep t f track x y p := by
  obtain ⟨c, v, hc, hv, he, hg⟩ := h
  refine ⟨c*a, v, ?_, hv, ?_, fun ht => ?_⟩
  · simpa only [mul_one] using t.mul hc ha
  · rwa [map_mul, mul_assoc]
  · rw [mul_smul]
    exact hg ht

theorem Rep.change (h : Rep t f track x y p) (hx : Exact K (fieldValue F f) (z-x))
    (hq : track → q-p ∈ gradient f) : Rep t f track z y q := by
  obtain ⟨c, v, hc, hv, he, hg⟩ := h
  refine ⟨c, v, hc, hv, ?_, fun ht => ?_⟩
  · convert (hx.mul c).add he using 1
    ring
  · convert (gradient f).add_mem (grad_scale (hq ht) c) (hg ht) using 1
    module

theorem Rep.weaken (h : Rep t f track x y p) {b : Prop} (hb : b → track) :
    Rep t f b x y p := by
  obtain ⟨c, v, hc, hv, he, hg⟩ := h
  exact ⟨c, v, hc, hv, he, hg ∘ hb⟩

theorem rep_sum {ι : Type*} (s : Finset ι) {u : ι → F} {v : ι → Vec ℚ} {P : ι → Poly K}
    (h : ∀ i, Rep t f track (u i) (v i) (P i)) :
    Rep t f track (∑ i ∈ s, u i) (∑ i ∈ s, v i) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact rep_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end
end DoubleOctic.Represent
