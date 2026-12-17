import Proposal.Presentation
import HodgeComputer.Constructions.DoubleOctic.Differential

/-!
# Triangular rank test for the presentation

Covers the 85 even points of the 12 × 12 square with no elliptic
coordinate. The three binomial moves match two points whenever
one of them is already known. The odd form furnishes the starting
rectangle. The 55 other columns are multiples of X.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Moving

open MvPolynomial DoubleOctic.Homotopy DoubleOctic.Specializes DoubleOctic.Differential

theorem cover (Z : ℕ → ℕ → Prop)
    (c : ∀ u v, u ≤ 6 → v ≤ 6 → (u+v)%2 = 1 → Z u (v+1))
    (e : ∀ u v, u ≤ 6 → v ≤ 6 → (u+v)%2 = 0 → (u ≠ 6 ∨ v ≠ 0) →
      (Z u v ↔ Z (u+6) (v+6)))
    (f : ∀ u v, u ≤ 6 → v ≤ 6 → (u+v)%2 = 0 → (Z (u+6) v ↔ Z u (v+6)))
    (h : ∀ u v, u ≤ 4 → v ≤ 4 → (u+v)%2 = 0 → (u ≠ 0 ∨ v ≠ 0) →
      (Z u v ↔ Z (u+1) (v+7))) :
    ∀ u v, u ≤ 12 → v ≤ 12 → (u+v)%2 = 0 → Z u v := by
  have A (u v) (hu : u ≤ 6) (h₀ : 1 ≤ v) (hv : v ≤ 7) (hp : (u+v)%2 = 0) : Z u v := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    exact c u v hu (by omega) (by omega)
  have B (u v) (hu : u ≤ 6) (hv : v ≤ 7) (hp : (u+v)%2 = 0) : Z u v := by
    by_cases hv' : 1 ≤ v
    · exact A u v hu hv' hv hp
    obtain rfl : v = 0 := by omega
    by_cases h0 : u = 0
    · subst u
      exact (e 0 0 (by decide) (by decide) rfl (by decide)).mpr
        (A 6 6 (by decide) (by decide) (by decide) rfl)
    by_cases h6 : u = 6
    · subst u
      exact (f 0 0 (by decide) (by decide) rfl).mpr
        (A 0 6 (by decide) (by decide) (by decide) rfl)
    exact (h u 0 (by omega) (by decide) hp (Or.inl h0)).mpr
      (A _ _ (by omega) (by omega) (by omega) (by omega))
  have C (u v) (hu : u ≤ 12) (hu' : 6 ≤ u) (hv : v ≤ 12) (hv' : 6 < v)
      (hp : (u+v)%2 = 0) : Z u v := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' hu'
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' hv'.le
    exact (e u v (by omega) (by omega) (by omega) (by omega)).mp
      (B u v (by omega) (by omega) (by omega))
  have D (u v) (hu : u ≤ 6) (hv : v ≤ 12) (hp : (u+v)%2 = 0) : Z u v := by
    by_cases hv' : v ≤ 7
    · exact B u v hu hv' hp
    by_cases hu' : 6 ≤ u
    · exact C u v (by omega) hu' hv (by omega) hp
    by_cases h0 : u = 0
    · subst u
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 6 ≤ v)
      exact (f 0 v (by decide) (by omega) (by omega)).mp
        (B _ _ (by decide) (by omega) (by omega))
    by_cases h12 : v = 12
    · subst v
      exact (f u 6 hu (by decide) (by omega)).mp
        ((e u 0 hu (by decide) (by omega) (by omega)).mp (B _ _ hu (by decide) (by omega)))
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ u)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ v)
    exact (h u v (by omega) (by omega) (by omega) (by omega)).mp
      (B _ _ (by omega) (by omega) (by omega))
  intro u v hu hv hp
  by_cases hu' : u ≤ 6
  · exact D u v hu' hv hp
  by_cases hv' : 6 < v
  · exact C u v hu (by omega) hv hv' hp
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 6 ≤ u)
  exact (f u v (by omega) (by omega) (by omega)).mpr
    (D _ _ (by omega) (by omega) (by omega))

theorem packed {d r p u v w : ℕ} (hu : u+4*w ≤ d) (hv : v+4*w ≤ d) (hw : w ≤ r)
    (hp : (u+v)%2 = p) : Fits d r p (pack d u v w) := by
  change d-(u+4*w)+u+4*w = d ∧ v+(d-(v+4*w))+4*w = d ∧ w ≤ r ∧ (u+v)%2 = p
  exact ⟨by omega,by omega,hw,hp⟩

theorem pack_add {d u v w e i j k : ℕ} (hu : u+4*w ≤ d) (hv : v+4*w ≤ d)
    (hi : i+4*k ≤ e) (hj : j+4*k ≤ e) :
    pack d u v w + pack e i j k = pack (d+e) (u+i) (v+j) (w+k) := by
  ext a
  fin_cases a
  · change d-(u+4*w) + (e-(i+4*k)) = d+e-(u+i+4*(w+k))
    omega
  · rfl
  · rfl
  · rfl
  · change d-(v+4*w) + (e-(j+4*k)) = d+e-(v+j+4*(w+k))
    omega

private def image := LinearMap.range (tangent (sample ℚ))

private def hit (n : Exp) : Prop := readout (monomial n (1 : ℚ)) ∈ image

private theorem column (i : Fin 5) (n : Exp) (hn : Fits (width i) (bound i) (sign i) n)
    (ha : allowed i n) : readout (grad (sample ℚ) i * monomial n 1) ∈ image :=
  ⟨Pi.single ⟨i,⟨⟨n,hn⟩,ha⟩⟩ 1, tangent_single _ _⟩

private theorem binomial {a b n : Exp}
    (h : readout ((monomial a 1 + monomial b 1) * monomial n 1) ∈ image) :
    hit (n+a) ↔ hit (n+b) := by
  rw [add_mul,monomial_mul_monomial,monomial_mul_monomial,one_mul,map_add,add_comm a,add_comm b] at h
  exact ⟨fun ha => (image.add_mem_iff_right ha).mp h,
    fun hb => (image.add_mem_iff_left hb).mp h⟩

private theorem no_X : ∀ u v, u ≤ 12 → v ≤ 12 → (u+v)%2 = 0 → hit (pack 12 u v 0) := by
  apply cover
  · intro u v hu hv hp
    have hn : Fits 6 0 1 (pack 6 u v 0) := packed hu hv le_rfl hp
    have h := column 0 _ hn (by unfold allowed; simp)
    change readout (-2 * monomial (pack 6 0 1 0) 1 * monomial (pack 6 u v 0) 1) ∈ image at h
    rw [neg_mul,neg_mul,two_mul,add_mul,monomial_mul_monomial,one_mul,add_comm (pack 6 0 1 0),
      pack_add hu hv (by decide) (by decide),map_neg,map_add,← two_smul ℚ,
      ← neg_smul,image.smul_mem_iff (by norm_num : (-2 : ℚ) ≠ 0)] at h
    exact h
  · intro u v hu hv hp he
    have hn : Fits 6 0 0 (pack 6 u v 0) := packed hu hv le_rfl hp
    have h := column 1 _ hn ⟨fun _ => he,fun h => by contradiction⟩
    have h' := binomial (a := pack 6 0 0 0) (b := pack 6 6 6 0) (n := pack 6 u v 0) h
    rw [pack_add hu hv (by decide) (by decide), pack_add hu hv (by decide) (by decide)] at h'
    exact h'
  · intro u v hu hv hp
    have hn : Fits 6 0 0 (pack 6 u v 0) := packed hu hv le_rfl hp
    have h := column 2 _ hn (by unfold allowed; simp)
    have h' := binomial (a := pack 6 6 0 0) (b := pack 6 0 6 0) (n := pack 6 u v 0) h
    rw [pack_add hu hv (by decide) (by decide), pack_add hu hv (by decide) (by decide)] at h'
    exact h'
  · intro u v hu hv hp he
    have hn : Fits 4 0 0 (pack 4 u v 0) := packed hu hv le_rfl hp
    have h := column 3 _ hn ⟨fun h => by contradiction, fun _ => he⟩
    have h' := binomial (a := pack 8 0 0 0) (b := pack 8 1 7 0) (n := pack 4 u v 0) h
    rw [pack_add hu hv (by decide) (by decide), pack_add hu hv (by decide) (by decide)] at h'
    exact h'

private theorem hit_all (j : Col) : hit j.val := by
  obtain ⟨h,k,b,p⟩ := j.property
  rw [← label_pack j]
  cases he : j.val 3 with
  | zero => exact no_X _ _ (by omega) (by omega) p
  | succ w =>
    have hu : j.val 1 + 4*w ≤ 8 := by omega
    have hv : j.val 2 + 4*w ≤ 8 := by omega
    have hn : Fits 8 2 0 (pack 8 (j.val 1) (j.val 2) w) := packed hu hv (by omega) p
    have h' := column 4 _ hn (by unfold allowed; simp)
    change readout (monomial (pack 4 0 0 1) 1 * monomial (pack 8 _ _ w) 1) ∈ image at h'
    rw [monomial_mul_monomial,one_mul,add_comm (pack 4 0 0 1),
      pack_add hu hv (by decide) (by decide)] at h'
    exact h'

theorem onto_sample : Function.Surjective (tangent (sample ℚ)) := by
  intro v
  change v ∈ image
  have hv : readout (family v) = v := funext fun i => assemble_coeff v i
  rw [← hv,family,assemble_apply,map_sum]
  apply Submodule.sum_mem
  intro i _
  have h := image.smul_mem (v i) (show readout (monomial i.val 1) ∈ image from hit_all i)
  rwa [← map_smul,smul_monomial,smul_eq_mul,mul_one] at h

variable {L : Type} [Field L] [CharZero L]

theorem onto {x : Axis → L} (hx : AlgebraicIndependent ℚ x) :
    Function.Surjective (tangent (forms x)) := by
  let t := Test.atPoint hx 0
  apply t.surjective _ _ (tangent_test t (Test.variable_at hx 0))
  rw [forms_zero]
  exact onto_sample

variable [Algebra (MvPolynomial Axis ℚ) L] [IsFractionRing (MvPolynomial Axis ℚ) L]

/-- Prescribe all cubic velocities and the velocity of the reserved coefficient. -/
theorem prescribe (v : Col → L) (a : L) :
    ∃ d : Derivation ℤ L L, (∀ i, d (base (variableAt L) i) = v i) ∧
      d (variableAt L (none : Axis)) = a := by
  obtain ⟨z,hz⟩ := onto free (v - variation (forms (variableAt L)) (extra a))
  let u : Axis → L := fun j => Option.elim j a z
  refine ⟨along u,?_,along_X u none⟩
  have hu : along u ∘ variableAt L ∘ some = z := funext fun i => along_X u (some i)
  have h := differential (along u) (variableAt L)
  rw [hu,hz,along_X,show u none = a from rfl,sub_add_cancel] at h
  exact congrFun h

theorem independent_base :
    AlgebraicIndependent ℚ (base (variableAt L)) := by
  apply DoubleOctic.Differential.independent
  intro v
  obtain ⟨d,h,_⟩ := prescribe v 0
  exact ⟨d,h⟩

end OffPaired.Moving
