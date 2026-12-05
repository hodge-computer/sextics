import Proposal.SupportedFrame
import Proposal.GeometricNormalizedCartierClass
import Proposal.GeometricCartierOrbit
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # The physical order-three action on the marked normal chart -/

noncomputable section

namespace CycleQ2HypersurfaceAction

variable {P S : Type*} [CommRing P] [CommRing S] (π : P →+* S)
  (hπ : Function.Surjective π) (f : P) (hker : ∀ p, π p = 0 ↔ f ∣ p)

include hker in
private theorem kernel_stable (e : P →+* P) (he : e f = f) :
    RingHom.ker π ≤ RingHom.ker (π.comp e) := by
  intro p hp
  change π (e p) = 0
  obtain ⟨q, rfl⟩ := (hker p).mp hp
  exact (hker _).mpr ⟨e q, by rw [map_mul, he]⟩

noncomputable def onRing (e : P →+* P) (he : e f = f) : S →+* S :=
  π.liftOfSurjective hπ ⟨π.comp e, kernel_stable π f hker e he⟩

theorem onRing_projection (e : P →+* P) (he : e f = f) (p : P) :
    onRing π hπ f hker e he (π p) = π (e p) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

include hπ hker in
noncomputable def ringEquiv (e : P ≃+* P) (he : e f = f) : S ≃+* S := by
  have hi : e.symm f = f := (e.toEquiv.symm_apply_eq.mpr he.symm)
  refine RingEquiv.ofRingHom (onRing π hπ f hker e.toRingHom he)
    (onRing π hπ f hker e.symm.toRingHom hi) ?_ ?_
  all_goals
    ext s
    obtain ⟨p, rfl⟩ := hπ s
    simp only [RingHom.comp_apply, onRing_projection, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply, RingHom.id_apply]

theorem ringEquiv_projection (e : P ≃+* P) (he : e f = f) (p : P) :
    ringEquiv π hπ f hker e he (π p) = π (e p) :=
  onRing_projection π hπ f hker e.toRingHom he p

variable (W : Type*) [Field W] [Algebra S W] [IsFractionRing S W]

noncomputable def onField (e : P ≃+* P) (he : e f = f) : W ≃+* W :=
  IsFractionRing.ringEquivOfRingEquiv (ringEquiv π hπ f hker e he)

theorem onField_value (e : P ≃+* P) (he : e f = f) (p : P) :
    onField π hπ f hker W e he (algebraMap S W (π p)) = algebraMap S W (π (e p)) := by
  rw [onField, IsFractionRing.ringEquivOfRingEquiv_algebraMap, ringEquiv_projection]

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Algebra K W] (c : R →+* P)
  (hc : ∀ r, algebraMap K W (algebraMap R K r) = algebraMap S W (π (c r)))

include hπ hker hc in
noncomputable def onFieldAlg (e : P ≃+* P) (he : e f = f) (hfix : ∀ r, e (c r) = c r) :
    W ≃ₐ[K] W where
  __ := onField π hπ f hker W e he
  commutes' a := by
    change onField π hπ f hker W e he (algebraMap K W a) = _
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective R a
    simp only [map_div₀, hc, onField_value, hfix]

theorem onFieldAlg_value (e : P ≃+* P) (he : e f = f) (hfix : ∀ r, e (c r) = c r) (p : P) :
    onFieldAlg π hπ f hker W c hc e he hfix (algebraMap S W (π p)) = algebraMap S W (π (e p)) :=
  onField_value π hπ f hker W e he p

end CycleQ2HypersurfaceAction

namespace CycleQ2MarkedChartAction
open MvPolynomial CycleQ2IncidenceNormalForm CycleQ2SeedCyclicAction
variable {R : Type} [CommRing R]

/-- The normalized diagonal substitution on x₀ = 1 in the order x₁, x₂, x₃, w. -/
def act (z : R) : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R :=
  aeval ![X 0, C (z^2) * X 1, C z * X 2, C (z^2) * X 3]

private theorem monomial_character (z : R) (e : FullExponent) (c : R) :
    let chart : MvPolynomial (Fin 5) R →ₐ[R] MvPolynomial (Fin 4) R := aeval (Fin.cases 1 X)
    act z (chart (monomial e c)) =
      C (z ^ (2*e 2 + e 3 + 2*e 4)) * chart (monomial e c) := by
  dsimp only
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cases_zero, Fin.cases_succ,
    Fin.reduceSucc, one_pow, one_mul, mul_one, MvPolynomial.algebraMap_eq, map_mul, map_pow,
    act, aeval_X, aeval_C, Matrix.cons_val_zero, pow_add, pow_mul]
  norm_num [mul_pow, ← pow_mul, Nat.mul_comm]
  ring

/-- Every coefficient of the monic family is fixed, including the leading w³. -/
theorem sextic_fixed (z : R) (hz : z^3 = 1) (c : FullSexticTailIndex → R) :
    let f : MvPolynomial (Fin 4) R := aeval (Fin.cases 1 X) (normalizedFullSextic c)
    act z f = f := by
  dsimp only
  simp only [normalizedFullSextic, map_add, map_sum]
  apply congrArg₂ (· + ·)
  · rw [monomial_character]
    simp [Fin.ext_iff, show z^6 = 1 by rw [show 6 = 3*2 by decide, pow_mul, hz, one_pow]]
  · apply Finset.sum_congr rfl
    intro j _
    rw [monomial_character]
    have hd := j.val.property.1
    have hc := j.val.property.2
    simp only [fullDegree, fullCharacter] at hd hc
    have h : (2*(j.val.val 2).val+(j.val.val 3).val+2*(j.val.val 4).val) % 3 = 0 := by omega
    rw [fullExponentOf_apply, fullExponentOf_apply, fullExponentOf_apply, pow_eq_mod_three z hz, h,
      pow_zero, map_one, one_mul]

/-- The normal variable x₁ is fixed, so normal differentiation commutes with the action. -/
theorem normal_commute (z : R) (p : MvPolynomial (Fin 4) R) :
    act z (pderiv 0 p) = pderiv 0 (act z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [act]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | mul_X a i ha =>
    simp only [pderiv_mul, map_mul, map_add, ha]
    congr 1
    have h : act z (pderiv (0 : Fin 4) (X i)) = pderiv 0 (act z (X i)) := by
      fin_cases i <;> norm_num [act, pderiv_C_mul, Pi.single_apply, Fin.ext_iff]
    rw [h]

private theorem act_inverse (z : R) (hz : z^3 = 1) :
    (act (z^2)).comp (act z) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  have hz' : C z ^ 3 = (1 : MvPolynomial (Fin 4) R) := by rw [← map_pow, hz, map_one]
  have hz6 : C z ^ 6 = (1 : MvPolynomial (Fin 4) R) := by
    rw [show 6 = 3*2 by decide, pow_mul, hz', one_pow]
  fin_cases i <;> norm_num [act] <;> ring_nf <;> simp [hz',hz6]

/-- The diagonal coefficient-linear automorphism on the unshifted affine polynomial chart. -/
def equiv (z : R) (hz : z^3 = 1) :
    MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R :=
  AlgEquiv.ofAlgHom (act z) (act (z^2)) (by
    have h := act_inverse (z^2) (by rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow])
    have hr : (z^2)^2 = z := by
      rw [← pow_mul, show 2*2=3+1 by decide, pow_succ, hz, one_mul]
    simpa only [hr] using h) (act_inverse z hz)

/-- The signed density acquires the character of its marked numerator. -/
theorem density_character {L : Type} [Field L] (z : R) (hz : z^3 = 1)
    (c : FullSexticTailIndex → R) (v : MvPolynomial (Fin 4) R →+* L)
    (σ : L →+* L) (hσ : ∀ p, σ (v p) = v (act z p)) :
    let f : MvPolynomial (Fin 4) R := aeval (Fin.cases 1 X) (normalizedFullSextic c)
    let n := pderiv 0 f
    let P : MvPolynomial (Fin 4) R := X 1 * X 2 ^ 3 * X 3
    let q := -(v P * v (pderiv 0 n)) / v n ^ 3
    σ q = v (C z) * q := by
  intro f n P q
  have hf : act z f = f := sextic_fixed z hz c
  have hn : act z n = n := (normal_commute z f).trans (congrArg (pderiv 0) hf)
  have hnn : act z (pderiv 0 n) = pderiv 0 n :=
    (normal_commute z n).trans (congrArg (pderiv 0) hn)
  have hp : act z P = C z * P := by
    have hz3 : (C z : MvPolynomial (Fin 4) R) ^ 3 = 1 := by rw [← map_pow, hz, map_one]
    have hz6 : (C z : MvPolynomial (Fin 4) R) ^ 6 = 1 := by rw [show 6 = 3*2 by decide, pow_mul, hz3, one_pow]
    simp [P, act]
    ring_nf
    simp [show (C z : MvPolynomial (Fin 4) R)^7 = C z by rw [pow_succ, hz6, one_mul]]
  dsimp only [q]
  rw [map_div₀, map_neg, map_mul, map_pow, hσ, hσ, hσ, hn, hnn, hp, map_mul]
  ring

open HodgeComputer.CechDeRham CycleQ2AffinePatchComparison

/-- The weights of the density and the three free affine coordinates cancel
under the order-three diagonal action. -/
private theorem orderThree_volume {K A : Type} [Field K] [CommRing A] [Algebra K A] (φ : A →ₐ[K] A) (ζ : K) (hζ : ζ ^ 3 = 1)
    (x y w density : A)
    (hx : φ x = algebraMap K A (ζ ^ 2) * x)
    (hy : φ y = algebraMap K A ζ * y)
    (hw : φ w = algebraMap K A (ζ ^ 2) * w)
    (hd : φ density = algebraMap K A ζ * density) :
    let a : Fin 3 → A := ![x,y,w]
    let ν := exteriorPower.ιMulti A 3 (KaehlerDifferential.D K A ∘ a)
    deRhamMap φ 3 (density • ν) = density • ν := by
  intro a ν
  let weights : Fin 3 → K := ![ζ ^ 2,ζ,ζ ^ 2]
  let D := KaehlerDifferential.D K A
  have ha (i : Fin 3) : φ (a i) = weights i • a i := by
    rw [Algebra.smul_def]
    fin_cases i <;> first | exact hx | exact hy | exact hw
  have hforms : D ∘ (φ ∘ a) = fun i => algebraMap K A (weights i) • (D ∘ a) i := by
    funext i
    change D (φ (a i)) = _
    rw [ha, Derivation.map_smul, IsScalarTower.algebraMap_smul]
    rfl
  have hprod : (algebraMap K A ζ * density) * ∏ i, algebraMap K A (weights i) = density := by
    have hz : algebraMap K A ζ ^ 3 = 1 := by rw [← map_pow, hζ, map_one]
    rw [Fin.prod_univ_three]
    change (algebraMap K A ζ * density) * ((algebraMap K A (ζ ^ 2)) * (algebraMap K A ζ) * (algebraMap K A (ζ ^ 2))) = density
    rw [map_pow]
    calc
      _ = ((algebraMap K A ζ)^3)^2 * density := by ring
      _ = density := by rw [hz]; simp
  dsimp only [ν]
  rw [deRhamMap_smul, deRhamMap_exact_triple, hd, hforms,
    AlternatingMap.map_smul_univ, smul_smul, hprod]

/-- On the unshifted chart, the evaluated marked three-form for the full
monic sextic family is fixed by the action induced by the physical substitution. -/
theorem marked_residue_invariant {K L : Type} [Field K] [Field L] [Algebra K L]
    (z : R) (hz : z^3 = 1) (ζ : K) (hζ : ζ^3 = 1)
    (c : FullSexticTailIndex → R) (v : MvPolynomial (Fin 4) R →+* L)
    (σ : L →ₐ[K] L) (hσ : ∀ p, σ (v p) = v (act z p)) (hbase : v (C z) = algebraMap K L ζ) :
    let f : MvPolynomial (Fin 4) R := aeval (Fin.cases 1 X) (normalizedFullSextic c)
    let n := pderiv 0 f
    let P : MvPolynomial (Fin 4) R := X 1 * X 2 ^ 3 * X 3
    let q := -(v P * v (pderiv 0 n)) / v n ^ 3
    let a : Fin 3 → L := ![v (X 1),v (X 2),v (X 3)]
    let ν := exteriorPower.ιMulti L 3 (KaehlerDifferential.D K L ∘ a)
    deRhamMap σ 3 (q • ν) = q • ν := by
  intro f n P q a ν
  apply orderThree_volume σ ζ hζ (v (X 1)) (v (X 2)) (v (X 3)) q
  · rw [hσ]
    simp [act, hbase]
  · rw [hσ]
    simp [act, hbase]
  · rw [hσ]
    simp [act, hbase]
  · exact (density_character z hz c v σ.toRingHom hσ).trans (congrArg (· * q) hbase)

section FunctionField
variable {K S L : Type} [Field K] [CommRing S] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L] [Algebra K L]
    (c : FullSexticTailIndex → R) (π : MvPolynomial (Fin 4) R →+* S)
    (hπ : Function.Surjective π)

private abbrev equation (c : FullSexticTailIndex → R) : MvPolynomial (Fin 4) R :=
  aeval (Fin.cases 1 X) (normalizedFullSextic c)

variable (hker : ∀ p, π p = 0 ↔ equation c ∣ p)
    (hc : ∀ r, algebraMap K L (algebraMap R K r) = algebraMap S L (π (C r)))

/-- The coefficient-linear action induced on the function field of the chart
whose relation is the normalized sextic. -/
def actionOfProjection (z : R) (hz : z ^ 3 = 1) : L ≃ₐ[K] L :=
  CycleQ2HypersurfaceAction.onFieldAlg π hπ (equation c) hker L C hc (equiv z hz).toRingEquiv
    (sextic_fixed z hz c) (equiv z hz).commutes

private theorem actionOfProjection_value (z : R) (hz : z^3 = 1) (p : MvPolynomial (Fin 4) R) :
    actionOfProjection c π hπ hker hc z hz (algebraMap S L (π p)) = algebraMap S L (π (act z p)) :=
  CycleQ2HypersurfaceAction.onFieldAlg_value π hπ (equation c) hker L C hc (equiv z hz).toRingEquiv
    (sextic_fixed z hz c) (equiv z hz).commutes p

/-- The actual induced function-field action fixes the evaluated first-column
three-form, for every coefficient specialization with the indicated hypersurface presentation. -/
theorem first_form_fixed (z : R) (hz : z ^ 3 = 1) :
    let v := (algebraMap S L).comp π
    let f := equation c
    let n := pderiv 0 f
    let P : MvPolynomial (Fin 4) R := X 1 * X 2 ^ 3 * X 3
    let density := -(v P * v (pderiv 0 n)) / v n ^ 3
    let a : Fin 3 → L := ![v (X 1),v (X 2),v (X 3)]
    let ν := exteriorPower.ιMulti L 3 (KaehlerDifferential.D K L ∘ a)
    deRhamMap (actionOfProjection c π hπ hker hc z hz).toAlgHom 3 (density • ν) = density • ν :=
  marked_residue_invariant z hz (algebraMap R K z) (by rw [← map_pow, hz, map_one])
    c ((algebraMap S L).comp π) _ (actionOfProjection_value c π hπ hker hc z hz) (hc z).symm

end FunctionField
end CycleQ2MarkedChartAction
end

#print axioms CycleQ2MarkedChartAction.first_form_fixed
