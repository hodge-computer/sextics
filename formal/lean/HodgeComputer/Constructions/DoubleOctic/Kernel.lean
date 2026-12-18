import HodgeComputer.Constructions.DoubleOctic.Reduction

/-!
# Polynomial relations and their values at the Fermat point

We clear denominators in a relation before specializing its coordinates.
The specialization need not be nonzero at this stage. Full span at this
one point implies full generic span by a determinant with value one.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Kernel

open MvPolynomial DoubleOctic.SeedRelation DoubleOctic.Directions DoubleOctic.Euler DoubleOctic.Twist DoubleOctic.Grading
  DoubleOctic.Presentation DoubleOctic.Rank DoubleOctic.Separation DoubleOctic.OddFrame DoubleOctic.Specializes DoubleOctic.Represent
  DoubleOctic.Normal DoubleOctic.Labels DoubleOctic.Reduction DoubleOctic.Family DoubleOctic.Seed DoubleOctic.Differential DoubleOctic.Slice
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
  have he := DoubleOctic.Generic.assemble_rel (test K) (g := g)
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
    (h : Rep (test K) (oct K) b x y p) (hx : Exact K (generic K F) x) :
    y ∈ space K F := by
  obtain ⟨c, v, _, hv, he, _⟩ := h
  refine ⟨v, hv, ?_⟩
  have hh := (hx.mul c).sub he
  rwa [sub_sub_cancel] at hh

variable [CharZero F]

/-- A polynomial relation, known to be nonzero before specialization.
We use the degree-16 part of the representation to prove nonvanishing. -/
theorem nonzero :
    ∃ v : Vec Params, v ≠ 0 ∧ Holds K F (algebraMap Params K ∘ v) := by
  obtain ⟨G, hp, hg, he⟩ := seed_exact (K := K) (F := F)
  obtain ⟨a, q, ha, hq⟩ := clear hp
  have hp' : Pure (pole 2) (a • G) := by
    rw [show pole 2 = (16, 1) by decide]
    exact hp.smul _
  have hr := DoubleOctic.Reduction.reduce pure_oct (at_zero free)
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

/-- Full span at the Fermat point implies rational exactness for every odd
numerator in every allowable degree. -/
theorem all_poles (h : space K F = ⊤) (j : ℕ) (p : Poly K) (hp : Pure (pole j) p) :
    Exact K (generic K F) (letter (generic K F) j p) := by
  obtain ⟨a, q, ha, hq⟩ := clear hp
  have hr := DoubleOctic.Reduction.reduce pure_oct (at_zero free)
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
  have hs := he.scale (TwistedDeRham.rise F (1 / 2 : ℚ) j)⁻¹ (fun i => by
    rw [Derivation.leibniz_inv, TwistedDeRham.d_rise, smul_zero])
  rw [inv_mul_cancel_left₀ (TwistedDeRham.rise_ne (by norm_num : (0 : ℚ) < 1 / 2) j)] at hs
  exact hs.neg

end
end DoubleOctic.Kernel
