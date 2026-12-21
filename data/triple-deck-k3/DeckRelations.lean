import Proposal.DeckReduction

/-!
# Relations at the Fermat point

Following the DoubleOctic method we clear the coefficients of a relation
and use the first nonzero Taylor jet to detect a nonzero specialized vector.
-/

namespace Deck.Kernel

open MvPolynomial DoubleOctic.Directions Deck.Twist Deck.Grading
  Deck.OddFrame DoubleOctic.Specializes Deck.Represent
  Deck.Normal Deck.Labels Deck.Reduction Deck.Family DoubleOctic.Differential
open Deck.Family Deck.Labels
noncomputable section

abbrev Params := MvPolynomial Base ℚ

def atF : Params →ₐ[ℚ] ℚ := aeval (fun _ => 0)

variable (K : Type) [Field K] [CharZero K] [Algebra Params K] [IsFractionRing Params K]

def test : Test ℚ K := Test.atPoint (free (ι := Base) (F := K)) 0

omit [IsFractionRing Params K] in
theorem at_generic (p : Params) :
    aeval (variableAt K : Base → K) p = algebraMap Params K p := by
  have he : (aeval (variableAt K : Base → K) (R := ℚ)).toRingHom = algebraMap Params K := by
    apply ringHom_ext
    · intro r
      exact (aeval_C _ r).trans (IsScalarTower.algebraMap_apply ℚ Params K r)
    · exact fun i => aeval_X _ i
  exact DFunLike.congr_fun he _

theorem poly_at (p : Params) : (test K).rel (algebraMap Params K p) (atF p) :=
  ⟨p, at_generic K p, rfl⟩

theorem read {a : K} {b : ℚ} (h : (test K).rel a b) :
    ∃ p : Params, algebraMap Params K p = a ∧ atF p = b := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, (at_generic K p).symm.trans hp, hb⟩

variable {K}

/-- Clear all denominators in a homogeneous form without changing its grade. -/
theorem clear {g : Grade} {p : Poly K} (hp : Pure g p) :
    ∃ (c : K) (q : Poly ℚ), c ≠ 0 ∧ (test K).Poly (c • p) q := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors Params) (fun a : Label g => p.coeff a.val)
  let c := algebraMap Params K b.val
  have hc : c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Params K)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  have hh (a : Label g) : ∃ r : Params, algebraMap Params K r = (c • p).coeff a.val := by
    obtain ⟨r, hr⟩ := hb a
    rw [coeff_smul, smul_eq_mul]
    rw [Algebra.smul_def] at hr
    exact ⟨r, hr⟩
  choose r hr using hh
  refine ⟨c, assemble g (fun a => atF (r a)), hc, ?_⟩
  have he := Deck.Labels.assemble_rel (test K) (g := g)
    (v := fun a => (c • p).coeff a.val) (w := fun a => atF (r a))
    (fun a => (hr a) ▸ poly_at K (r a))
  rwa [assemble_coeff (hp.smul c)] at he

variable (K) (F : Type*) [Field F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

def Holds (v : Vec K) : Prop :=
  Exact K (generic K F) (realize (generic K F) v)

/-- Values of polynomial relations in the normalized frame. -/
def space : Submodule ℚ (Vec ℚ) where
  carrier := {y | ∃ v : Vec K, (∀ i, (test K).rel (v i) (y i)) ∧ Holds K F v}
  zero_mem' := by
    refine ⟨0, fun _ => (test K).zeros, ?_⟩
    unfold Holds
    rw [map_zero]
    exact TwistedDeRham.twistedExact_zero
  add_mem' := by
    rintro y z ⟨u, hu, he⟩ ⟨v, hv, he'⟩
    refine ⟨u+v, fun i => (test K).add (hu i) (hv i), ?_⟩
    unfold Holds
    rw [map_add]
    exact he.add he'
  smul_mem' := by
    rintro c y ⟨v, hv, he⟩
    refine ⟨algebraMap ℚ K c • v, fun i => (test K).mul ((test K).scalar c) (hv i), ?_⟩
    unfold Holds
    rw [realize_smul]
    exact Exact.mul he _

theorem polynomial_witness {y : Vec ℚ} (hy : y ∈ space K F) :
    ∃ v : Vec Params, (∀ i, atF (v i) = y i) ∧ Holds K F (algebraMap Params K ∘ v) := by
  obtain ⟨w, hw, he⟩ := hy
  choose v hv using fun i => read K (hw i)
  have h : algebraMap Params K ∘ v = w := funext fun i => (hv i).1
  exact ⟨v, fun i => (hv i).2, h ▸ he⟩

theorem represented {x : F} {y : Vec ℚ} {p : Poly K} {b : Prop}
    (h : Rep (test K) (universalForm K) b x y p) (hx : Exact K (generic K F) x) :
    y ∈ space K F := by
  obtain ⟨c, v, _, hv, he, _⟩ := h
  refine ⟨v, hv, ?_⟩
  have hh := (hx.mul c).sub he
  rwa [sub_sub_cancel] at hh

variable [CharZero F]

/-- A polynomial relation, known to be nonzero before specialization.
We use the degree-24 part of the representation to prove nonvanishing. -/
theorem nonzero (seed : Seed K F) :
    ∃ v : Vec Params, v ≠ 0 ∧ Holds K F (algebraMap Params K ∘ v) := by
  obtain ⟨G, hp, hg, he⟩ := seed
  obtain ⟨a, q, ha, hq⟩ := clear hp
  have hp' : Pure (pole 2) (a • G) := by
    rw [show pole 2 = (24, 2) by decide]
    exact hp.smul _
  have hr := Deck.Reduction.reduce pure_universalForm (at_zero free)
    (generic_ne (K := K) (F := F)) hp' hq
  obtain ⟨c, w, hc, hw, hw', hh⟩ := hr
  have hc' : c ≠ 0 := (test K).nonzero hc one_ne_zero
  have hn : w ≠ 0 := by
    rintro rfl
    have hh := hh le_rfl
    rw [ite_eq_left rfl, map_zero, sub_zero] at hh
    have h := grad_scale (grad_scale hh c⁻¹) a⁻¹
    rw [inv_smul_smul₀ hc', inv_smul_smul₀ ha] at h
    exact hg h
  choose v hv using fun i => read K (hw i)
  have hv' : algebraMap Params K ∘ v = w := funext fun i => (hv i).1
  refine ⟨v, ?_, ?_⟩
  · rintro rfl
    apply hn
    rw [← hv']
    funext i
    exact map_zero _
  · rw [hv']
    rw [letter_smul] at hw'
    have h := ((he.mul a).mul c).sub hw'
    unfold generic at h
    rwa [sub_sub_cancel] at h

omit [CharZero F] in
theorem of_full (h : space K F = ⊤) (v : Vec K) : Holds K F v := by
  classical
  have all (i : Frame) : Pi.single i 1 ∈ space K F := by rw [h]; exact Submodule.mem_top
  choose w hw using all
  let A := Matrix.of fun i j => w j i
  have ha : (test K).Mat A 1 := by
    intro i j
    have h := (hw j).1 i
    rw [Matrix.one_apply]
    simpa only [Pi.single_apply, A, Matrix.of_apply] using h
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ((test K).unit ha) v
  have he : (∑ j, c j • w j) = v := by
    rw [← hc]
    funext i
    simp [Finset.sum_apply, Matrix.mulVec, dotProduct, A, mul_comm]
  unfold Holds
  rw [← he, map_sum]
  apply TwistedDeRham.twistedExact_sum
  intro i _
  rw [realize_smul]
  exact Exact.mul (hw i).2 _

/-- Full span at the Fermat point implies rational exactness for every character-two
numerator in every allowable degree. -/
theorem all_poles (h : space K F = ⊤) (j : ℕ) (p : Poly K) (hp : Pure (pole j) p) :
    Exact K (generic K F) (letter (generic K F) j p) := by
  obtain ⟨a, q, ha, hq⟩ := clear hp
  have hr := Deck.Reduction.reduce pure_universalForm (at_zero free)
    (generic_ne (K := K) (F := F)) (hp.smul _) hq
  obtain ⟨c, w, hc, _, he, _⟩ := hr
  have hc' : c ≠ 0 := (test K).nonzero hc one_ne_zero
  have hw := of_full K F h w
  unfold Holds generic at hw
  have ht := he.add hw
  rw [sub_add_cancel, letter_smul] at ht
  exact Exact.unscale a ha (Exact.unscale c hc' ht)

theorem numerator (h : space K F = ⊤) (j : ℕ) (p : Poly K) (hp : Pure (pole j) p) :
    Exact K (generic K F) (-(algebraMap (Poly K) F p / generic K F ^ j)) := by
  have he := all_poles K F h j p hp
  rw [letter_apply, TwistedDeRham.symb, mul_div_assoc] at he
  have hs := he.scale (TwistedDeRham.rise F (1 : ℚ) j)⁻¹ (fun i => by
    rw [Derivation.leibniz_inv, TwistedDeRham.d_rise, smul_zero])
  rw [inv_mul_cancel_left₀ (TwistedDeRham.rise_ne (by norm_num : (0 : ℚ) < 1) j)] at hs
  exact hs.neg

end
end Deck.Kernel

namespace Deck.Jets

open MvPolynomial DoubleOctic.Directions Deck.Twist Deck.Grading
  Deck.OddFrame DoubleOctic.Specializes Deck.Represent
  Deck.Normal Deck.Labels Deck.Reduction Deck.Family DoubleOctic.Differential
  Deck.Kernel ResidueCalculus DoubleOctic.Projection
open Deck.Family Deck.Labels
noncomputable section

def jet : List Base → Params → Params
  | [], p => p
  | i :: s, p => jet s (pderiv i p)

/-- The vector produced at the special point by an iterated derivative. -/
def moment : List Base → Exp → Params → Vec ℚ
  | [], a, p => atF p • hit a
  | Sum.inl e :: s, a, p =>
      moment s a (pderiv (Sum.inl e) p) - moment s (a + e.val) p
  | Sum.inr i :: s, a, p => moment s a (pderiv (Sum.inr i) p)

variable (K : Type) [Field K] [CharZero K] [Algebra Params K] [IsFractionRing Params K]

def direction (i : Base) : Derivation ℤ K K :=
  extendRingDerivation (P := Params) (partialD ℚ i)

omit [CharZero K] in
theorem direction_map (i : Base) (p : Params) :
    direction K i (algebraMap Params K p) = algebraMap Params K (pderiv i p) :=
  extendRingDerivation_apply (P := Params) (L := K) (partialD ℚ i) p

omit [CharZero K] in
theorem direction_X (i j : Base) :
    direction K i (variableAt K j) = if j = i then 1 else 0 := by
  classical
  rw [variableAt, direction_map]
  by_cases h : j = i
  · subst j; simp
  · simp [pderiv_X_of_ne h, h]

theorem family_deriv (i : Base) :
    vertical (direction K i) (universalForm K) =
      Sum.elim (fun e : Label degree => monomial e.val 1) (fun _ => 0) i := by
  classical
  have hf : vertical (direction K i) (fermat K) = 0 := by
    rw [← fermat_map (algebraMap ℚ K)]
    exact vertical_map_zero _ (rat_zero _) _
  rw [universalForm, family, map_add, hf, zero_add]
  change vertical (direction K i) (∑ a : Label degree, monomial a.val
    (variableAt K (Sum.inl a : Base))) = _
  rw [map_sum]
  simp only [vertical_monomial, direction_X]
  cases i with
  | inl a =>
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp
    · intro b _ hb; simp [hb]
  | inr i => simp

variable (F : Type*) [Field F] [CharZero F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

def transport : List Base → F →+ F
  | [] => AddMonoidHom.id F
  | i :: s => (transport s).comp (TwistedDeRham.op (1 : ℚ) (generic K F) (param F (direction K i)))

omit [CharZero F] [CharZero K] in
theorem transport_exact {x : F} (h : Exact K (generic K F) x) (s : List Base) :
    Exact K (generic K F) (transport K F s x) := by
  induction s generalizing x with
  | nil => exact h
  | cons i s ih => exact ih (h.apply _ (param_dx _))

def term (j : ℕ) (a : Exp) (p : Params) : F :=
  letter (generic K F) j (monomial a (algebraMap Params K p))

theorem step (i : Base) (j : ℕ) (a : Exp) (p : Params) :
    TwistedDeRham.op (1 : ℚ) (generic K F) (param F (direction K i)) (term K F j a p) =
      term K F j a (pderiv i p) -
        Sum.elim (fun e : Label degree => term K F (j+1) (a+e.val) p) (fun _ => 0) i := by
  rw [term, param_letter (H := generic K F) (f := universalForm K) rfl generic_ne, vertical_monomial, direction_map,
    family_deriv]
  cases i <;> simp [term]

omit [CharZero F] in
theorem sub {x z : F} {y w : Vec ℚ} (h : Rep (test K) (universalForm K) False x y 0)
    (h' : Rep (test K) (universalForm K) False z w 0) :
    Rep (test K) (universalForm K) False (x - z) (y - w) 0 := by
  have hn := h'.scale ((test K).neg (test K).ones)
  simpa [sub_eq_add_neg] using h.add hn

theorem both (s : List Base) {j : ℕ} {a : Exp} (ha : wt a = pole j) (p : Params) :
    Rep (test K) (universalForm K) False (transport K F s (term K F j a p)) (moment s a p) 0 := by
  induction s generalizing j a p with
  | nil =>
    have hp := pure_monomial a (algebraMap Params K p)
    rw [ha] at hp
    have hr := Deck.Reduction.reduce pure_universalForm (at_zero free)
      (generic_ne (K := K) (F := F)) hp ((test K).poly_monomial a (poly_at K p))
    obtain ⟨c, v, hc, hv, he, _⟩ := hr
    rw [reduce_monomial] at hv
    exact ⟨c, v, hc, hv, he, False.elim⟩
  | cons i s ih =>
    rw [transport, AddMonoidHom.comp_apply, step]
    cases i with
    | inl e =>
      have ha' : wt (a+e.val) = pole (j+1) := by
        rw [wt_add, ha, e.property, pole_step]
      rw [Sum.elim_inl, map_sub, moment]
      exact sub K F (ih ha _) (ih ha' _)
    | inr i =>
      rw [Sum.elim_inr, sub_zero, moment]
      exact ih ha _

/-- Every iterated value of a polynomial relation belongs to the same
rational subspace at the Fermat point. -/
theorem moments_mem (v : Vec Params) (hv : Holds K F (algebraMap Params K ∘ v)) (s : List Base) :
    (∑ a : Frame, moment s a.val (v a)) ∈ space K F := by
  have hr := rep_sum Finset.univ (fun a : Frame => both K F s (level_eq a) (v a))
  apply represented K F hr
  rw [← map_sum]
  apply transport_exact
  unfold Holds at hv
  convert hv using 1
  apply Finset.sum_congr rfl
  intro a _
  exact letter_monomial _ (algebraMap Params K (v a)) a.val

end
end Deck.Jets

namespace Deck.Value

open MvPolynomial Deck.Grading Deck.OddFrame Deck.Kernel Deck.Jets
open Deck.Family Deck.Labels
noncomputable section

theorem vanish {q : Params} (hc : q = C (q.coeff 0)) (ha : atF q = 0) : q = 0 := by
  rw [hc, atF, aeval_C] at ha
  change q.coeff 0 = 0 at ha
  rw [hc, ha, map_zero]

theorem detects (p : Params) (h : ∀ s : List Base, atF (jet s p) = 0) : p = 0 := by
  suffices hc : ∀ n (q : Params), q.totalDegree ≤ n →
      (∀ s : List Base, atF (jet s q) = 0) → q = 0 from hc _ _ le_rfl h
  intro n
  induction n with
  | zero =>
    intro q hq he
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hq)
    exact vanish hc (he [])
  | succ n ih =>
    intro q hq he
    have hz (i : Base) : pderiv i q = 0 :=
      ih _ (DoubleOctic.Differential.drop hq i) (fun s => he (i :: s))
    have hc := DoubleOctic.Differential.constant q hz
    exact vanish hc (he [])

theorem shortest (v : Vec Params) (hv : v ≠ 0) :
    ∃ (s : List Base) (a : Frame), atF (jet s (v a)) ≠ 0 ∧
      ∀ (r : List Base), r.length < s.length → ∀ b, atF (jet r (v b)) = 0 := by
  classical
  have hn : ∃ n : ℕ, ∃ (s : List Base) (a : Frame), s.length = n ∧ atF (jet s (v a)) ≠ 0 := by
    by_contra! hz
    exact hv (funext fun a => detects _ (fun s => hz _ s a rfl))
  obtain ⟨s, a, he, h⟩ := Nat.find_spec hn
  refine ⟨s, a, h, fun r hr b => ?_⟩
  rw [he] at hr
  by_contra hh
  exact Nat.find_min hn hr ⟨r, b, rfl, hh⟩

theorem leading (s : List Base) (p : Params) (a : Exp)
    (h : ∀ r : List Base, r.length < s.length → atF (jet r p) = 0) :
    moment s a p = atF (jet s p) • hit a := by
  induction s generalizing a p with
  | nil => rfl
  | cons i s ih =>
    have hd (r : List Base) (hr : r.length < s.length) :
        atF (jet r (pderiv i p)) = 0 := h (i :: r) (by simpa)
    cases i with
    | inr i => exact ih _ _ hd
    | inl e =>
      have hp (r : List Base) (hr : r.length ≤ s.length) : atF (jet r p) = 0 :=
        h r (by simpa)
      rw [moment, ih _ _ hd, ih p (a + e.val) (fun r hr => hp r hr.le), hp s le_rfl,
        zero_smul, sub_zero]
      rfl

variable (K : Type) [Field K] [CharZero K] [Algebra Params K] [IsFractionRing Params K]
  (F : Type*) [Field F] [CharZero F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

theorem exists_value (seed : Deck.Twist.Seed K F) : ∃ y ∈ space K F, y ≠ 0 := by
  obtain ⟨v, hv, he⟩ := nonzero K F seed
  obtain ⟨s, a, hn, hs⟩ := shortest v hv
  refine ⟨_, moments_mem K F v he s, ?_⟩
  intro h
  have hm (b : Frame) :
      moment s b.val (v b) = atF (jet s (v b)) • (Pi.single b 1 : Vec ℚ) := by
    rw [leading s _ _ (fun r hr => hs r hr b), reduced]
  have ha := congrFun h a
  simp [hm, Finset.sum_apply, Pi.single_apply] at ha
  exact hn ha

theorem ne_bot (seed : Deck.Twist.Seed K F) : space K F ≠ ⊥ := by
  obtain ⟨v, hv, hn⟩ := exists_value K F seed
  intro he
  rw [he, Submodule.mem_bot] at hv
  exact hn hv

end
end Deck.Value
