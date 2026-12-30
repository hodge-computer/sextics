import HodgeComputer.Constructions.EllipticPoints.CyclicCover
import HodgeComputer.Constructions.EllipticPoints.Pencil

/-!
# Transport of divergences to the cubic pencil

Section 2 of Diamond and Burns, *A Moving-Point Criterion for Rational
Exactness on a Skew Sextic*. In the order b,c,t,λ, use t = 1/d² and λ = e/d.
The Jacobian factor −d⁴/2 in (9) is common to both terms, so multiplication
by d⁴ suffices in the divergence comparison.
-/

noncomputable section
namespace EllipticPoints.Change
open ResidueCalculus Polynomial

variable {F : Type} [Field F]

/-- A divergence in the given ordered frame. -/
def Exact (δ : Fin 4 → Derivation ℤ F F) (s : F) : Prop :=
  ∃ v : Fin 4 → F, ∑ i, δ i (v i) = s

/-- New frame. Rows 2 and 3 differentiate in t and λ respectively. -/
def chart (δ : Fin 4 → Derivation ℤ F F) (d e : F) : Fin 4 → Derivation ℤ F F :=
  ![δ 0, δ 1, (-(d^3)/2) • δ 2 + (-(e*d^2)/2) • δ 3, d • δ 3]

theorem chart_t (δ : Fin 4 → Derivation ℤ F F) (d e x : F) :
    chart δ d e 2 x = -(d^3)/2 * δ 2 x + -(e*d^2)/2 * δ 3 x := rfl

theorem chart_l (δ : Fin 4 → Derivation ℤ F F) (d e x : F) :
    chart δ d e 3 x = d * δ 3 x := rfl

/-- Transport the vector density in the four coordinates, with the
common scalar −1/2 removed. -/
def push (d e : F) (v : Fin 4 → F) : Fin 4 → F :=
  ![d^4*v 0, d^4*v 1, -2*d*v 2, d^3*v 3 - e*d^2*v 2]

variable [CharZero F]

/-- The inverse density transformation exists on d ≠ 0. -/
theorem push_surj (d e : F) (hd : d ≠ 0) : Function.Surjective (push d e) := by
  intro u
  refine ⟨![u 0/d^4,u 1/d^4,-u 2/(2*d),(u 3-e*d*u 2/2)/d^3], ?_⟩
  funext i
  fin_cases i <;> simp [push] <;> field_simp
  ring

/-- The divergence identity includes differentiation of the transport matrix. -/
theorem push_div (δ : Fin 4 → Derivation ℤ F F) (d e : F)
    (h₀ : δ 0 d = 0) (h₁ : δ 1 d = 0) (h₂ : δ 2 d = 1)
    (h₃ : δ 3 d = 0) (he : δ 3 e = 1) (v : Fin 4 → F) :
    ∑ i, chart δ d e i (push d e v i) = d^4 * ∑ i, δ i (v i) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four, chart_t, chart_l]
  have hc (D : Derivation ℤ F F) : D 2 = 0 := by simpa using D.map_natCast 2
  change δ 0 (d^4*v 0) + δ 1 (d^4*v 1) +
    (-(d^3)/2 * δ 2 (-2*d*v 2) + -(e*d^2)/2 * δ 3 (-2*d*v 2)) +
    d * δ 3 (d^3*v 3 - e*d^2*v 2) = _
  simp only [map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, h₀, h₁, h₂, h₃, he, hc]
  ring

theorem change_iff (δ : Fin 4 → Derivation ℤ F F) (d e : F) (hd : d ≠ 0)
    (h₀ : δ 0 d = 0) (h₁ : δ 1 d = 0) (h₂ : δ 2 d = 1)
    (h₃ : δ 3 d = 0) (he : δ 3 e = 1) (s : F) :
    Exact δ s ↔ Exact (chart δ d e) (d^4*s) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨push d e v, push_div δ d e h₀ h₁ h₂ h₃ he v⟩
  · rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := push_surj d e hd u
    rw [push_div δ d e h₀ h₁ h₂ h₃ he] at hu
    exact ⟨v,mul_left_cancel₀ (pow_ne_zero 4 hd) hu⟩

omit [CharZero F] in
theorem exact_shift (δ : Fin 4 → Derivation ℤ F F) (s u : F) :
    Exact δ (δ 2 u + s) ↔ Exact δ s := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨![v 0,v 1,v 2-u,v 3], ?_⟩
    rw [Fin.sum_univ_four] at hv ⊢
    change δ 0 (v 0) + δ 1 (v 1) + δ 2 (v 2-u) + δ 3 (v 3) = _
    rw [map_sub]
    linear_combination hv
  · rintro ⟨v,hv⟩
    refine ⟨![v 0,v 1,v 2+u,v 3], ?_⟩
    rw [Fin.sum_univ_four] at hv ⊢
    change δ 0 (v 0) + δ 1 (v 1) + δ 2 (v 2+u) + δ 3 (v 3) = _
    rw [map_add]
    linear_combination hv

variable {k : Type} [Field k] [Algebra k F]

/-- A derivation annihilating the parameter field as a relative derivation. -/
def relative (D : Derivation ℤ F F) (h : ∀ a : k, D (algebraMap k F a) = 0) :
    Derivation k F F :=
  Derivation.mk'
    { toFun := D
      map_add' := map_add D
      map_smul' := by
        intro a x
        simp only [RingHom.id_apply, Algebra.smul_def, D.leibniz, h, mul_zero, add_zero]
        rfl }
    (fun x y => D.leibniz x y)

theorem t_rule (δ : Fin 4 → Derivation ℤ F F) (d e : F)
    (hd : d ≠ 0) (h₂ : δ 2 d = 1) (h₃ : δ 3 d = 0) :
    chart δ d e 2 (1/d^2) = 1 := by
  simp only [chart_t, Derivation.leibniz_div, Derivation.leibniz_pow,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, h₂, h₃]
  norm_num
  field_simp

/-- The equivalence in (9), including transport of arbitrary primitives. -/
theorem skew_iff (δ : Fin 4 → Derivation ℤ F F) (d e w : F) (hd : d ≠ 0) (hw : w ≠ 0)
    (h₀ : δ 0 d = 0) (h₁ : δ 1 d = 0) (h₂ : δ 2 d = 1)
    (h₃ : δ 3 d = 0) (he : δ 3 e = 1)
    (b c l : k) (hl : e/d = algebraMap k F l)
    (hk : ∀ a : k, chart δ d e 2 (algebraMap k F a) = 0)
    (cover : w^6 = Pencil.G (algebraMap k F b) (algebraMap k F c) d e)
    (h q : k[X]) (hr : Pencil.Reduces (Pencil.pencil b c l).toPoly h q) :
    Exact δ (CyclicCover.phi d w) ↔
    Exact (chart δ d e) (aeval (1/d^2) (Pencil.R h q) / (w/d)^5) := by
  have hi := Pencil.skew_reduction b c l hr (relative _ hk) hd hw
    (t_rule δ d e hd h₂ h₃) hl cover
  have eqn : d^4*CyclicCover.phi d w =
      chart δ d e 2 (aeval (1/d^2) h / (w/d)^5) + aeval (1/d^2) (Pencil.R h q) / (w/d)^5 := by
    change d^4 * (5/6 * d^3 / w^11) =
      relative _ hk (aeval (1/d^2) h / (w/d)^5) + _
    linear_combination -2 * hi
  rw [change_iff δ d e hd h₀ h₁ h₂ h₃ he, eqn, exact_shift]

omit [CharZero F] in
/-- A coordinate on which a relative derivation is nonzero is transcendental
in characteristic zero. -/
theorem transcendental [CharZero k] (D : Derivation k F F) (x : F) (h : D x = 1) :
    Transcendental k x := by
  intro ha
  have hp := (minpoly.irreducible ha.isIntegral).separable
  apply hp.aeval_derivative_ne_zero (minpoly.aeval k x)
  have hd := D.map_aeval (minpoly k x) x
  rw [minpoly.aeval, map_zero, h, smul_eq_mul, mul_one] at hd
  exact hd.symm

end EllipticPoints.Change

namespace EllipticPoints.Change.Skew
open CyclicCover.Skew ResidueCalculus Polynomial

def x (i : Fin 4) : Cover := algebraMap Base Cover (z i)
def δ (i : Fin 4) := extendFiniteDerivation (L := Cover) (deriv i)

theorem dx (i j : Fin 4) : δ i (x j) = if j = i then 1 else 0 := by
  have h := extendFiniteDerivation_apply (L := Cover) (deriv i) (z j)
  refine h.trans ?_
  rw [deriv_z]
  split <;> simp

theorem dx_const (i : Fin 4) (a : ℂ) : δ i (algebraMap ℂ Cover a) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ Base Cover, δ, extendFiniteDerivation_apply,
    IsScalarTower.algebraMap_apply ℂ Poly Base, MvPolynomial.algebraMap_eq]
  have h := extendRingDerivation_apply (P := Poly) (L := Base) (integerPartial (R := ℂ) i)
    (MvPolynomial.C a)
  have e : deriv i (algebraMap Poly Base (MvPolynomial.C a)) = 0 :=
    h.trans ((congrArg (algebraMap Poly Base) (integerPartial_C i a)).trans (map_zero _))
  rw [e, map_zero]

theorem x_ne (i : Fin 4) : x i ≠ 0 := by
  intro h
  have eq := dx i i
  rw [h, map_zero, ite_eq_left rfl] at eq
  exact zero_ne_one eq

def t := 1 / x 2 ^ 2
def l := x 3 / x 2
def Z := w / x 2
def τ := chart δ (x 2) (x 3)

theorem tau_l : τ 2 l = 0 := by
  simp only [τ, l, chart_t, Derivation.leibniz_div, smul_eq_mul, dx]
  norm_num
  have := x_ne 2
  field_simp
  simp

abbrev Param := IntermediateField.adjoin ℂ ({x 0, x 1, l} : Set Cover)
def b : Param := ⟨x 0, IntermediateField.subset_adjoin _ _ (by simp)⟩
def c : Param := ⟨x 1, IntermediateField.subset_adjoin _ _ (by simp)⟩
def lam : Param := ⟨l, IntermediateField.subset_adjoin _ _ (by simp)⟩

theorem tau_param (a : Param) : τ 2 (algebraMap Param Cover a) = 0 := by
  rcases a with ⟨a, ha⟩
  change τ 2 a = 0
  induction ha using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · norm_num [τ, chart_t, dx]
    · norm_num [τ, chart_t, dx]
    · exact tau_l
  | algebraMap a => simp [τ, chart_t, dx_const]
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | inv y _ hy => rw [Derivation.leibniz_inv, hy, smul_zero]
  | mul y z _ _ hy hz => rw [Derivation.leibniz, hy, hz, smul_zero, smul_zero, add_zero]

theorem cover : w^6 = Pencil.G (x 0) (x 1) (x 2) (x 3) := by
  rw [w_pow]
  simp only [G, x, Pencil.G, map_add, map_mul, map_sub, map_pow, map_div₀, map_one, map_ofNat]

theorem w_ne : w ≠ 0 := by
  intro h
  exact G_ne (by simpa [h] using w_pow.symm)

/-- For any reduction (4) of the actual skew pencil, transform the original
pair equation all the way to the divergence for Ψ over the cyclic cover. -/
theorem reduction (h q : Param[X]) (hr : Pencil.Reduces (Pencil.pencil b c lam).toPoly h q) :
    CyclicCover.PairEquation D T G (z 2) ↔
    Exact τ (aeval t (Pencil.R h q) / Z^5) := by
  refine lemma1.trans ?_
  exact skew_iff δ (x 2) (x 3) w (x_ne 2) w_ne
    (by rw [dx]; rfl) (by rw [dx]; rfl) (by rw [dx]; rfl)
    (by rw [dx]; rfl) (by rw [dx]; rfl)
    b c lam rfl tau_param cover h q hr

private theorem one_add_six_ne (A : Derivation ℤ Cover Cover) (y : Cover)
    (h : A y = 1) : 1 + y^6 ≠ 0 := by
  have hy : y ≠ 0 := by
    intro hz
    rw [hz, map_zero] at h
    exact zero_ne_one h
  intro hz
  have he := congrArg A hz
  rw [map_add, A.map_one_eq_zero, A.leibniz_pow, h, map_zero, zero_add,
    smul_eq_mul, mul_one, nsmul_eq_mul] at he
  norm_num [hy] at he

theorem tau_lam : τ 3 l = 1 := by
  rw [τ, l, chart_l, Derivation.leibniz_div]
  simp only [smul_eq_mul, dx]
  norm_num
  have := x_ne 2
  field_simp

/-- Nondegeneracy of the pencil in the actual subfield ℂ(b,c,λ). -/
theorem pencil_data :
    let p := Pencil.pencil b c lam
    p.a ≠ 0 ∧ p.discr ≠ 0 ∧ p.b ≠ 0 := by
  let S := IntermediateField.adjoin ℂ ({x 1, l} : Set Cover)
  let C₀ : S := ⟨x 1, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let L₀ : S := ⟨l, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have hc : 1 + C₀^6 ≠ 0 := by
    intro h
    apply one_add_six_ne (δ 1) (x 1) (by rw [dx]; rfl)
    simpa only [map_add, map_one, map_pow, map_zero] using! congrArg (algebraMap S Cover) h
  have hl : 1 + L₀^6 ≠ 0 := by
    intro h
    apply one_add_six_ne (τ 3) l tau_lam
    simpa only [map_add, map_one, map_pow, map_zero] using! congrArg (algebraMap S Cover) h
  have hl' : L₀ ≠ 0 := by
    intro h
    apply div_ne_zero (x_ne 3) (x_ne 2)
    simpa only [map_zero] using! congrArg (algebraMap S Cover) h
  have hk (a : S) : δ 0 (algebraMap S Cover a) = 0 := by
    rcases a with ⟨a, ha⟩
    change δ 0 a = 0
    induction ha using IntermediateField.adjoin_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · rw [dx]; rfl
      · norm_num [l, Derivation.leibniz_div, dx]
    | algebraMap a => exact dx_const _ _
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | inv y _ hy => rw [Derivation.leibniz_inv, hy, smul_zero]
    | mul y z _ _ hy hz => rw [Derivation.leibniz, hy, hz, smul_zero, smul_zero, add_zero]
  have hb : Transcendental S (x 0) :=
    transcendental (relative _ hk) _ (dx 0 0)
  obtain ⟨ha, hd⟩ := Pencil.generic (x 0) hb C₀ L₀ hc hl
  have hB := Pencil.second_coefficient (x 0) hb C₀ L₀ hl'
  dsimp only
  refine ⟨fun h => ha ?_, fun h => hd ?_, fun h => hB ?_⟩ <;>
    simpa only [Cubic.discr, Pencil.pencil, map_add, map_mul, map_neg, map_sub, map_pow,
      map_div₀, map_one, map_zero, map_ofNat] using! congrArg (algebraMap Param Cover) h

/-- The actual pencil has a unique polynomial reduction. The rational pair
equation is equivalent to the Ψ divergence for the resulting affine numerator. -/
theorem exists_reduction :
    ∃! r : Param[X] × Param[X],
      Pencil.Reduces (Pencil.pencil b c lam).toPoly r.1 r.2 ∧
      (Pencil.R r.1 r.2).natDegree ≤ 1 ∧ Pencil.R r.1 r.2 ≠ 0 ∧
      (CyclicCover.PairEquation D T G (z 2) ↔
        Exact τ (aeval t (Pencil.R r.1 r.2) / Z^5)) := by
  obtain ⟨ha, hd, hb⟩ := pencil_data
  have hs := Pencil.separable ha hd
  have hdeg := Cubic.natDegree_of_a_ne_zero ha
  obtain ⟨r, hr, hu⟩ := Pencil.reduce_unique hdeg hs
  exact ⟨r, ⟨hr, Pencil.affine hdeg hr, Pencil.nonzero ha hb hr, reduction r.1 r.2 hr⟩,
    fun r' hr' => hu r' hr'.1⟩

end EllipticPoints.Change.Skew
