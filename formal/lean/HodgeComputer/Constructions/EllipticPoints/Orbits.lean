import HodgeComputer.Constructions.EllipticPoints.FieldBounds
import HodgeComputer.Constructions.EllipticPoints.Average

/-!
# Combining the contributions over one parameter

Sections 8–9 of Diamond and Burns. Distinct points with the same parameter
are related by a sixth-root-of-unity action. Their closed vector fields can
be combined over one representative before taking the normalized trace.
-/

noncomputable section
namespace EllipticPoints.Orbits

open FieldBounds IntermediateField Module Polynomial

variable {K E I J R : Type} [Field K] [Field E] [CharZero E] [Fintype I] [Fintype J] [Fintype R]

theorem sixth_ne_zero {c : E} (hc : c ^ 6 = 1) : c ≠ 0 := by
  intro h
  simp [h] at hc

theorem sixth_constant (d : Derivation ℚ E E) {c : E} (hc : c ^ 6 = 1) : d c = 0 := by
  have h := congrArg d hc
  rw [Derivation.leibniz_pow, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))).resolve_left
    (pow_ne_zero _ (sixth_ne_zero hc))

/-- Here c is ζ⁻¹ in the paper. Consequently c, rather than ζ, is the
coefficient multiplying the closed form when we switch representatives. -/
theorem rescale (d : I → Derivation ℚ E E) {c : E} (hc : c ^ 6 = 1)
    (a y : E) (hy : y ≠ 0) (w : I → E) :
    pointTerm d (c ^ 2 * a) (c ^ 3 * y) w =
      pointTerm d a y (fun i => c * w i) := by
  have hc0 := sixth_ne_zero hc
  simp only [pointTerm, Derivation.leibniz, Derivation.leibniz_pow,
    sixth_constant _ hc, smul_eq_mul, smul_zero, mul_zero, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

/-- Combine closed total residues over a single chosen representative in
each fibre. Each input must already be closed, as branch residues need not be. -/
theorem combine (d : I → Derivation ℚ E E) (f : E) (a y : J → E)
    (h : MovingAt d f a y) (p : J → R) (rep : R → J)
    (horbit : ∀ j, ∃ c : E, c ^ 6 = 1 ∧
      a j = c ^ 2 * a (rep (p j)) ∧ y j = c ^ 3 * y (rep (p j))) :
    MovingAt d f (a ∘ rep) (y ∘ rep) := by
  classical
  choose c hc ha hy using horbit
  obtain ⟨he, hny, v, w, hw, hf⟩ := h
  let W (r : R) (i : I) := ∑ j with p j = r, c j * w j i
  refine ⟨fun r => he (rep r), fun r => hny (rep r), v, W, ?_, ?_⟩
  · intro r
    simp only [W, map_sum, Derivation.leibniz, smul_eq_mul, sixth_constant _ (hc _),
      mul_zero, add_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.mul_sum, hw j, mul_zero]
  · rw [hf, ← Finset.sum_fiberwise Finset.univ p (fun j => pointTerm d (a j) (y j) (w j))]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    calc
      _ = ∑ j with p j = r, pointTerm d (a (rep r)) (y (rep r)) (fun i => c j * w j i) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hp := (Finset.mem_filter.mp hj).2
        rw [ha j, hy j, hp, rescale d (hc j) _ _ (hny (rep r))]
      _ = _ := by
        simp only [pointTerm, Function.comp_apply, W, Finset.sum_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]

variable [Algebra K E]

omit [CharZero E] in
/-- Two choices of z over a fixed t give points in the same orbit. -/
theorem same_parameter (r α s g : K) (t z w : E)
    (h : w ^ 6 = z ^ 6) (hz : z ≠ 0) (hw : w ≠ 0) :
    ∃ c : E, c ^ 6 = 1 ∧
      (point r α s g t z).1 = c ^ 2 * (point r α s g t w).1 ∧
      (point r α s g t z).2 = c ^ 3 * (point r α s g t w).2 := by
  refine ⟨w / z, by rw [div_pow, h, div_self (pow_ne_zero 6 hz)], ?_, ?_⟩ <;>
    simp only [point, MarkingTrace.xCoord, MarkingTrace.yCoord] <;> field_simp

/-- One term per distinct parameter actually used. The representative is
one of the original terms, so its second coordinate remains nonzero. -/
theorem compress (d : I → Derivation ℚ E E) (f : E) (a y : J → E)
    (h : MovingAt d f a y) (r α s g : K)
    (T : Finset E) (P : K[X]) (t z : J → E)
    (ht : ∀ j, t j ∈ T) (hz : ∀ j, z j ≠ 0)
    (he : ∀ j, z j ^ 6 = aeval (t j) P)
    (hp : ∀ j, (a j, y j) = point r α s g (t j) (z j)) :
    ∃ (U : Type) (_ : Fintype U) (rep : U → J),
      Fintype.card U ≤ T.card ∧ MovingAt d f (a ∘ rep) (y ∘ rep) := by
  classical
  let p := Set.rangeFactorization t
  choose rep hrep using (Set.rangeFactorization_surjective (f := t))
  refine ⟨Set.range t, inferInstance, rep, ?_, combine d f a y h p rep ?_⟩
  · let inc (u : Set.range t) : T := ⟨u.val, by
      obtain ⟨j, hj⟩ := u.property
      exact hj ▸ ht j⟩
    have hi : Function.Injective inc := fun _ _ e =>
      Subtype.ext (congrArg (fun x : T => x.val) e)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective inc hi
  · intro j
    have htj : t (rep (p j)) = t j := congrArg Subtype.val (hrep (p j))
    have h6 : z (rep (p j)) ^ 6 = z j ^ 6 := by rw [he, htj, he]
    have hx (k : J) := congrArg Prod.fst (hp k)
    have hy (k : J) := congrArg Prod.snd (hp k)
    simp only at hx hy
    rw [hx j, hy j, hx (rep (p j)), hy (rep (p j)), htj]
    exact same_parameter r α s g _ _ _ h6 (hz j) (hz _)

/-- The support input left by the residue analysis of Sections 7–8 after
discarding constant terms and correcting infinity when the degree is full. -/
def Supported (S P : K[X]) (n : ℕ) (r α s g : K) (a y : J → E) : Prop :=
  ∀ j, ∃ t ∈ slots S P n E, ∃ z : E, z ^ 6 = aeval t P ∧
    (a j, y j) = point r α s g t z

/-- Theorems B and C after the support step. A moving identity, with no
bound on the number of initial terms, is regrouped by orbit and descended to
one finite field. The new family has at most q₁ + δ terms, with the degree
bounds of Section 9. No disjointness of the orbits or roots is assumed. -/
theorem bounded_identity [CharZero K] [IsAlgClosure K E]
    (hsplit : (X ^ 6 - 1 : K[X]).Splits)
    {A B c D r α s g : K} (h : MarkingTrace.Marking A B c D r α s g) (hD : D ≠ 0)
    (S : K[X]) {n : ℕ} (hn : 0 < n) (hm : S.natDegree ≤ n)
    (d : I → Derivation ℚ K K) (D' : I → Derivation ℚ E E)
    (hd : ∀ i x, D' i (algebraMap K E x) = algebraMap K E (d i x))
    (f : K) (a y : J → E) (hid : MovingAt D' (algebraMap K E f) a y)
    (hs : Supported S (pencil A B c D) n r α s g a y) :
    let q₀ := (nonzeroRoots S E).card
    let q₁ := (parameters S (pencil A B c D) E).card
    let δ := delta S n
    ∃ (M : IntermediateField K E) (_ : FiniteDimensional K M) (e : I → Derivation ℚ M M)
        (U : Type) (_ : Fintype U) (a' y' : U → M),
      (∀ i x, e i (algebraMap K M x) = algebraMap K M (d i x)) ∧
      MovingAt e (algebraMap K M f) a' y' ∧
      Fintype.card U ≤ q₁ + δ ∧ q₁ + δ ≤ q₀ + δ ∧ q₀ + δ ≤ n ∧
      finrank K M ≤ 6 ^ (q₁ + δ) * q₁.factorial ∧
      6 ^ (q₁ + δ) * q₁.factorial ≤ 6 ^ (q₀ + δ) * q₀.factorial ∧
      6 ^ (q₀ + δ) * q₀.factorial ≤ 6 ^ n * n.factorial ∧
      ∀ u, finrank K K⟮(a' u : E), (y' u : E)⟯ ≤ 6 * n := by
  classical
  intro q₀ q₁ δ
  let P := pencil A B c D
  let T := slots S P n E
  obtain ⟨M, hM, ht, hq, hδ, hdeg, hdeg', hdeg'', hslots⟩ :=
    field_bounds (E := E) hsplit h hD S hn hm
  unfold Supported at hs
  choose t htj z he hp using hs
  have info (j : J) := (hslots (t j) (htj j)).2 (z j) (he j)
  obtain ⟨U, hU, rep, hcard, horb⟩ :=
    compress D' _ a y hid r α s g T P t z htj (fun j => (info j).1) he hp
  have hcoord (j : J) :
      a j ∈ M ∧ y j ∈ M ∧ finrank K K⟮a j, y j⟯ ≤ 6 * n := by
    have hv := (info j).2.2
    rw [← hp j] at hv
    exact hv
  let a' (u : U) : M := ⟨a (rep u), (hcoord (rep u)).1⟩
  let y' (u : U) : M := ⟨y (rep u), (hcoord (rep u)).2.1⟩
  choose e hc using fun i => finite_derivation (d i) M
  refine ⟨M, hM, e, U, hU, a', y', hc, ?_, hcard.trans ht, hq, hδ,
    hdeg, hdeg', hdeg'', fun u => (hcoord (rep u)).2.2⟩
  apply movingAt_descent e D' (fun i => finite_compatible (d i) (D' i) (hd i) M (e i) (hc i))
  rw [IsScalarTower.algebraMap_apply K M E f] at horb
  exact horb

end EllipticPoints.Orbits
