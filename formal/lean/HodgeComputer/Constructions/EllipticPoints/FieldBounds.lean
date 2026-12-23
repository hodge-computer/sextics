import HodgeComputer.Constructions.EllipticPoints.MarkingTrace
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Fields of definition for the moving points

The field construction in Section 9 of Diamond and Burns, *A Moving-Point Criterion
for Rational Exactness on a Skew Sextic*. Work in a fixed algebraic closure so
that the fields for different points can be compared directly.
-/

noncomputable section

namespace EllipticPoints.FieldBounds

open IntermediateField Module Polynomial

variable {K E : Type} [Field K] [Field E] [Algebra K E]

section Stable
variable [CharZero K] [IsAlgClosure K E]

/-- Restrict the embeddings of the field of all parameters to the generating set. -/
theorem joint_degree (s : Finset E)
    (hst : ∀ φ : E →ₐ[K] E, ∀ x ∈ s, φ x ∈ s) :
    finrank K (adjoin K (s : Set E)) ≤ s.card.factorial := by
  classical
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  let L := adjoin K (s : Set E)
  let image (f : L →ₐ[K] E) (x : s) : s :=
    ⟨f ⟨x, subset_adjoin K (s : Set E) x.2⟩, by
      have h := hst (f.liftNormal E) x x.2
      exact (f.liftNormal_commutes E (⟨x, subset_adjoin K (s : Set E) x.2⟩ : L)) ▸ h⟩
  have inj (f : L →ₐ[K] E) : Function.Injective (image f) := by
    intro x y h
    exact Subtype.ext (congrArg (fun a : L => a.val) (f.injective (congrArg Subtype.val h)))
  let perm (f : L →ₐ[K] E) : Equiv.Perm s :=
    Equiv.ofBijective _ (inj f).bijective_of_finite
  have hi : Function.Injective perm := by
    intro f g h
    exact adjoin_algHom_ext K fun x hx =>
      congrArg Subtype.val (DFunLike.congr_fun h (⟨x,hx⟩ : s))
  simpa only [AlgHom.card, Fintype.card_perm, Fintype.card_coe] using
    Fintype.card_le_of_injective perm hi

/-- Only the orbit of a single parameter matters for its own field. -/
theorem parameter_degree (s : Finset E)
    (hst : ∀ φ : E →ₐ[K] E, ∀ x ∈ s, φ x ∈ s) {x : E} (hx : x ∈ s) :
    finrank K K⟮x⟯ ≤ s.card := by
  classical
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  let image (f : K⟮x⟯ →ₐ[K] E) : s :=
    ⟨f (AdjoinSimple.gen K x), by
      have h := hst (f.liftNormal E) x hx
      exact (f.liftNormal_commutes E (AdjoinSimple.gen K x)) ▸ h⟩
  have hi : Function.Injective image := by
    intro f g h
    apply adjoin_algHom_ext K
    intro y hy
    obtain rfl : y = x := hy
    exact congrArg Subtype.val h
  simpa only [AlgHom.card, Fintype.card_coe] using Fintype.card_le_of_injective image hi

end Stable

/-- Adjoining a single sixth root. This works for zero radicands as well. -/
theorem one_radical (M : IntermediateField K E) [FiniteDimensional K M]
    (z : E) (hz : z ^ 6 ∈ M) :
    ∃ N : IntermediateField K E, FiniteDimensional K N ∧ M ≤ N ∧ z ∈ N ∧
      finrank K N ≤ 6 * finrank K M := by
  let a : M := ⟨z ^ 6, hz⟩
  have hmon := monic_X_pow_sub_C a (n := 6) (by decide)
  have heval : aeval z (X ^ 6 - C a) = 0 := by simp [a]
  have hi : IsIntegral M z := ⟨_, hmon, heval⟩
  have hd : finrank M (adjoin M {z}) ≤ 6 := by
    rw [adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd M z heval) hmon.ne_zero).trans_eq
      (natDegree_X_pow_sub_C a)
  have := adjoin.finiteDimensional hi
  refine ⟨(adjoin M {z}).restrictScalars K, ?_, ?_, mem_adjoin_simple_self M z, ?_⟩
  · change FiniteDimensional K (adjoin M {z})
    exact Module.Finite.trans M (adjoin M {z})
  · intro x hx
    exact (adjoin M {z}).algebraMap_mem ⟨x, hx⟩
  · change finrank K (adjoin M {z}) ≤ _
    rw [← finrank_mul_finrank K M, mul_comm]
    exact Nat.mul_le_mul_right _ hd

/-- One radical per slot, without any disjointness or irreducibility requirement. -/
theorem radicals {ι : Type} (M : IntermediateField K E) [FiniteDimensional K M]
    (s : Finset ι) (z : ι → E) (hz : ∀ i ∈ s, z i ^ 6 ∈ M) :
    ∃ N : IntermediateField K E, FiniteDimensional K N ∧ M ≤ N ∧
      (∀ i ∈ s, z i ∈ N) ∧ finrank K N ≤ 6 ^ s.card * finrank K M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨M, inferInstance, le_rfl, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨N, hN, hMN, hzN, hdN⟩ :=
      ih (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    obtain ⟨L, hL, hNL, hiL, hdL⟩ :=
      one_radical N (z i) (hMN (hz i (Finset.mem_insert_self i s)))
    refine ⟨L, hL, hMN.trans hNL, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hiL
      · exact hNL (hzN j hj)
    · rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
      exact hdL.trans (Nat.mul_le_mul_left 6 hdN)

theorem eval_mem (M : IntermediateField K E) (P : K[X]) {t : E} (ht : t ∈ M) :
    aeval t P ∈ M := by
  exact (M.aeval_coe ⟨t, ht⟩ P).symm ▸ (aeval (⟨t, ht⟩ : M) P).property

/-- The distinct nonzero roots of the substituted denominator, with multiplicities discarded. -/
def nonzeroRoots (S : K[X]) (E : Type) [Field E] [Algebra K E] : Finset E := by
  classical
  exact (S.rootSet_finite E).toFinset.erase 0

@[simp]
theorem mem_nonzeroRoots (S : K[X]) (x : E) :
    x ∈ nonzeroRoots S E ↔ x ≠ 0 ∧ x ∈ S.rootSet E := by
  classical
  simp [nonzeroRoots]

theorem nonzeroRoots_card (S : K[X]) :
    (nonzeroRoots S E).card ≤ S.natDegree := by
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard (fun _ hx => ((mem_nonzeroRoots S _).mp hx).2)
    (S.rootSet_finite E)).trans (S.ncard_rootSet_le E)

/-- The refined set of distinct finite parameters, omitting branches sent to infinity on E. -/
def parameters (S P : K[X]) (E : Type) [Field E] [Algebra K E] : Finset E := by
  classical
  exact ((nonzeroRoots S E).image fun x => (x ^ 2)⁻¹).filter fun t => aeval t P ≠ 0

@[simp]
theorem mem_parameters (S P : K[X]) (t : E) :
    t ∈ parameters S P E ↔ (∃ x ∈ nonzeroRoots S E, (x ^ 2)⁻¹ = t) ∧ aeval t P ≠ 0 := by
  classical
  simp only [parameters, Finset.mem_filter, Finset.mem_image]

theorem parameters_card (S P : K[X]) :
    (parameters S P E).card ≤ (nonzeroRoots S E).card := by
  classical
  exact (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem parameters_stable (S P : K[X]) (φ : E →ₐ[K] E) :
    ∀ t ∈ parameters S P E, φ t ∈ parameters S P E := by
  intro t ht
  obtain ⟨⟨x, hx, rfl⟩, htP⟩ := (mem_parameters S P t).mp ht
  obtain ⟨hx0, hxr⟩ := (mem_nonzeroRoots S x).mp hx
  refine (mem_parameters S P _).mpr ⟨⟨φ x, ?_, by simp⟩, ?_⟩
  · exact (mem_nonzeroRoots S _).mpr ⟨(map_ne_zero_iff φ φ.injective).mpr hx0, rootSet_mapsTo φ hxr⟩
  · rw [aeval_algHom_apply]
    exact (map_ne_zero_iff φ φ.injective).mpr htP

/-- Include the parameter t = 0 from ξ = ∞ only when the fibre degree drops. -/
def slots (S P : K[X]) (n : ℕ) (E : Type) [Field E] [Algebra K E] : Finset E := by
  classical
  exact if S.natDegree < n then insert 0 (parameters S P E) else parameters S P E

def delta (S : K[X]) (n : ℕ) : ℕ := if S.natDegree < n then 1 else 0

theorem mem_slots (S P : K[X]) (n : ℕ) (t : E) :
    t ∈ slots S P n E ↔ (t = 0 ∧ S.natDegree < n) ∨ t ∈ parameters S P E := by
  classical
  by_cases h : S.natDegree < n <;> simp [slots, h]

theorem slots_card (S P : K[X]) (n : ℕ) :
    (slots S P n E).card ≤ (parameters S P E).card + delta S n := by
  classical
  by_cases h : S.natDegree < n
  · simpa only [slots, delta, ite_eq_left h] using Finset.card_insert_le 0 (parameters S P E)
  · simp [slots, delta, h]

theorem total_count (S : K[X]) {n : ℕ} (hm : S.natDegree ≤ n) :
    (nonzeroRoots S E).card + delta S n ≤ n := by
  have hc := nonzeroRoots_card (E := E) S
  by_cases h : S.natDegree < n
  · rw [delta, ite_eq_left h]
    exact Nat.succ_le_of_lt (hc.trans_lt h)
  · simpa [delta, h] using hc.trans hm

theorem slots_eval_ne_zero (S P : K[X]) {n : ℕ} {t : E} (ht : t ∈ slots S P n E)
    (h0 : aeval (0 : E) P ≠ 0) : aeval t P ≠ 0 := by
  rcases (mem_slots S P n t).mp ht with ⟨rfl, _⟩ | hf
  · exact h0
  · exact ((mem_parameters S P t).mp hf).2

/-- The two coordinates of (11), with the marking data in the base field. -/
def point (r α s g : K) (t z : E) : E × E :=
  (MarkingTrace.xCoord (algebraMap K E r) (algebraMap K E α) t z,
    MarkingTrace.yCoord (algebraMap K E r) (algebraMap K E s) (algebraMap K E g) t z)

theorem point_mem (r α s g : K) (M : IntermediateField K E) {t z : E}
    (ht : t ∈ M) (hz : z ∈ M) :
    (point r α s g t z).1 ∈ M ∧ (point r α s g t z).2 ∈ M := by
  have hd := M.sub_mem ht (M.algebraMap_mem r)
  exact ⟨M.div_mem (M.mul_mem (M.neg_mem (M.algebraMap_mem α)) hd) (_root_.pow_mem hz 2),
    M.div_mem (M.add_mem (M.algebraMap_mem s) (M.mul_mem (M.algebraMap_mem g) hd))
      (_root_.pow_mem hz 3)⟩

section Bounds

variable [CharZero K] [IsAlgClosure K E]

theorem slot_degree (S P : K[X]) {n : ℕ} (hn : 0 < n) (hm : S.natDegree ≤ n)
    {t : E} (ht : t ∈ slots S P n E) :
    finrank K K⟮t⟯ ≤ n := by
  rcases (mem_slots S P n t).mp ht with ⟨rfl, _⟩ | hf
  · rw [adjoin_simple_eq_bot_iff.mpr (zero_mem _), IntermediateField.finrank_bot]
    exact hn
  · exact (parameter_degree _ (parameters_stable S P) hf).trans
      ((parameters_card S P).trans ((nonzeroRoots_card S).trans hm))

theorem point_degree (S P : K[X]) {n : ℕ} (hn : 0 < n) (hm : S.natDegree ≤ n)
    {t z : E} (ht : t ∈ slots S P n E) (hz : z ^ 6 = aeval t P)
    (r α s g : K) :
    finrank K K⟮(point r α s g t z).1, (point r α s g t z).2⟯ ≤ 6 * n := by
  have ht0 := mem_adjoin_simple_self K t
  have hz0 : z ^ 6 ∈ K⟮t⟯ := hz.symm ▸ eval_mem _ P ht0
  obtain ⟨M, hM, hL, hzM, hd⟩ := one_radical K⟮t⟯ z hz0
  obtain ⟨hX, hY⟩ := point_mem r α s g M (hL ht0) hzM
  have hle : K⟮(point r α s g t z).1, (point r α s g t z).2⟯ ≤ M := by
    rw [adjoin_le_iff]
    exact Set.insert_subset hX (Set.singleton_subset_iff.mpr hY)
  exact (finrank_le_of_le_right hle).trans (hd.trans
    (Nat.mul_le_mul_left 6 (slot_degree S P hn hm ht)))

/-- Common field bound for any consistent choice of the radical over each distinct
parameter. The factorial uses only the finite parameters, since 0 lies in K. -/
theorem common_degree (S P : K[X]) (n : ℕ) (z : E → E)
    (hz : ∀ t ∈ slots S P n E, z t ^ 6 = aeval t P) :
    ∃ M : IntermediateField K E, FiniteDimensional K M ∧
      (∀ t ∈ slots S P n E, t ∈ M ∧ z t ∈ M) ∧
      finrank K M ≤ 6 ^ ((parameters S P E).card + delta S n) *
        (parameters S P E).card.factorial := by
  let L := adjoin K (parameters S P E : Set E)
  have hL : ∀ t ∈ slots S P n E, t ∈ L := by
    intro t ht
    rcases (mem_slots S P n t).mp ht with ⟨rfl, _⟩ | hf
    · exact zero_mem L
    · exact subset_adjoin K _ hf
  obtain ⟨M, hM, hLM, hzM, hdM⟩ :=
    radicals L (slots S P n E) z (fun t ht => (hz t ht).symm ▸ eval_mem L P (hL t ht))
  refine ⟨M, hM, fun t ht => ⟨hLM (hL t ht), hzM t ht⟩, hdM.trans ?_⟩
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (slots_card S P n))
    (joint_degree _ (parameters_stable S P))

end Bounds

/-- The full orbit lies over the same field as a single radical, since K
already contains the sixth roots of unity. -/
theorem same_orbit (hsplit : (X ^ 6 - 1 : K[X]).Splits)
    (M : IntermediateField K E) {z w : E} (hz : z ∈ M)
    (heq : w ^ 6 = z ^ 6) : w ∈ M := by
  by_cases hz0 : z = 0
  · have hw : w = 0 := by simpa [hz0] using heq
    exact hw.symm ▸ zero_mem M
  have hζ : w / z ∈ (X ^ 6 - 1 : K[X]).rootSet E := by
    rw [mem_rootSet]
    refine ⟨?_, ?_⟩
    · rw [← C_1]
      exact (monic_X_pow_sub_C 1 (by decide : (6 : ℕ) ≠ 0)).ne_zero
    · simp [div_pow, heq, div_self (pow_ne_zero 6 hz0)]
  rw [← Splits.image_rootSet_algebraMap (hsplit.map (algebraMap K K))] at hζ
  obtain ⟨v, _, hv⟩ := hζ
  rw [← div_mul_cancel₀ w hz0, ← hv]
  exact M.mul_mem (M.algebraMap_mem v) hz

/-- Encode the cubic of (3) as a polynomial for the root and field calculations. -/
def pencil (A B c D : K) : K[X] := C A * X ^ 3 + C B * X ^ 2 + C c * X + C D

theorem pencil_eval (A B c D : K) (t : E) :
    aeval t (pencil A B c D) = MarkingTrace.P
      (algebraMap K E A) (algebraMap K E B) (algebraMap K E c) (algebraMap K E D) t := by
  simp [pencil, MarkingTrace.P]

theorem point_on_curve [CharZero E] {A B c D r α s g : K}
    (h : MarkingTrace.Marking A B c D r α s g)
    {t z : E} (hz : z ^ 6 = aeval t (pencil A B c D)) (hnz : z ≠ 0) :
    (point r α s g t z).2 ^ 2 = (point r α s g t z).1 ^ 3 + 1 := by
  let ι := algebraMap K E
  have he : MarkingTrace.Marking (ι A) (ι B) (ι c) (ι D) (ι r) (ι α) (ι s) (ι g) := by
    refine ⟨(map_ne_zero_iff ι ι.injective).mpr h.top, ?_, ?_, ?_,
      (map_ne_zero_iff ι ι.injective).mpr h.unit, ?_⟩
    · simpa [MarkingTrace.Q, map_ofNat] using congrArg ι h.root
    · simpa using congrArg ι h.cube
    · simpa [MarkingTrace.P] using congrArg ι h.sq
    · simpa [MarkingTrace.P', map_ofNat] using congrArg ι h.slope
  exact he.map t z hnz (hz.trans (pencil_eval A B c D t))

/-- Degree bounds for the entire family of candidate points in Section 9.
The coefficients belong to the marking field K. S is the univariate S* of
(22) and n is the original degree. Only S.natDegree ≤ n is needed here.
This theorem does not assert that a primitive has poles only at these points,
nor that the differential forms in (19) have descended to the chosen field. -/
theorem field_bounds [CharZero K] [CharZero E] [IsAlgClosure K E]
    (hsplit : (X ^ 6 - 1 : K[X]).Splits)
    {A B c D r α s g : K} (h : MarkingTrace.Marking A B c D r α s g) (hD : D ≠ 0)
    (S : K[X]) {n : ℕ} (hn : 0 < n) (hm : S.natDegree ≤ n) :
    let P := pencil A B c D
    let T := slots S P n E
    let q₀ := (nonzeroRoots S E).card
    let q₁ := (parameters S P E).card
    let δ := delta S n
    ∃ M : IntermediateField K E, FiniteDimensional K M ∧
      T.card ≤ q₁ + δ ∧ q₁ + δ ≤ q₀ + δ ∧ q₀ + δ ≤ n ∧
      finrank K M ≤ 6 ^ (q₁ + δ) * q₁.factorial ∧
      6 ^ (q₁ + δ) * q₁.factorial ≤ 6 ^ (q₀ + δ) * q₀.factorial ∧
      6 ^ (q₀ + δ) * q₀.factorial ≤ 6 ^ n * n.factorial ∧
      ∀ t ∈ T, (∃ z : E, z ^ 6 = aeval t P) ∧
        ∀ z : E, z ^ 6 = aeval t P →
          let Q := point r α s g t z
          z ≠ 0 ∧ Q.2 ^ 2 = Q.1 ^ 3 + 1 ∧ Q.1 ∈ M ∧ Q.2 ∈ M ∧
            finrank K K⟮Q.1, Q.2⟯ ≤ 6 * n := by
  classical
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  intro P T q₀ q₁ δ
  have hδ : q₀ + δ ≤ n := total_count S hm
  have hq : q₁ ≤ q₀ := parameters_card S P
  have hqδ := Nat.add_le_add_right hq δ
  have hz : ∀ t : E, ∃ z : E, z ^ 6 = aeval t P :=
    fun t => IsAlgClosed.exists_pow_nat_eq _ (by decide)
  choose z he using hz
  obtain ⟨M, hM, htz, hdeg⟩ := common_degree S P n z (fun t _ => he t)
  refine ⟨M, hM, slots_card S P n, hqδ, hδ, hdeg,
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hqδ) (Nat.factorial_le hq),
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hδ)
      (Nat.factorial_le ((Nat.le_add_right _ _).trans hδ)), ?_⟩
  intro t ht
  refine ⟨⟨z t, he t⟩, ?_⟩
  intro w hw Q
  have hP0 : aeval (0 : E) P ≠ 0 := by simp [P, pencil, hD]
  have hP := slots_eval_ne_zero S P ht hP0
  have hw0 : w ≠ 0 := by
    intro hw0
    exact hP (by simpa [hw0] using hw.symm)
  obtain ⟨htM, hzM⟩ := htz t ht
  have hwM := same_orbit hsplit M hzM (hw.trans (he t).symm)
  obtain ⟨hx, hy⟩ := point_mem r α s g M htM hwM
  exact ⟨hw0, point_on_curve h hw hw0, hx, hy, point_degree S P hn hm ht hw r α s g⟩

end EllipticPoints.FieldBounds
