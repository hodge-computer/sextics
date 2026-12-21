import Proposal.PowerPropagation
import HodgeComputer.Constructions.TwistedDeRham.Specialization
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Specialization to the sparse sextic family

Adapt the denominator and line argument of DoubleOctic to six spatial variables
and the integral twist one. The shared singular specialization theorem handles
possible poles of the rational primitive over the target.
-/

namespace Power.ClearDenom

open MvPolynomial Power.Grading Power.Kernel Power.Twist Power.OddFrame
  Power.Family DoubleOctic.Directions Power.Labels
  Power.Normal DoubleOctic.Differential

noncomputable section

section Coefficients
variable {R : Type*} [CommRing R]

/-- A numerator of the twisted divergence after multiplication by
the equation and the square of the common denominator. -/
def current (H D : Poly R) (N : Fin 6 → Poly R) : Poly R :=
  ∑ i, (H * (D * pderiv i (N i) - N i * pderiv i D) -
    D * pderiv i H * N i)

def Cleared (j : ℕ) (H A D : Poly R) (N : Fin 6 → Poly R) : Prop :=
  current H D N * H ^ j = -(A * (H * D ^ 2))

section Evaluation
variable {F : Type*} [Field F]

theorem one_term (d : Derivation ℤ F F) {H D : F} (h : H ≠ 0) (hd : D ≠ 0) (a : F) :
    TwistedDeRham.op (1 : ℚ) H d (a / D) * (H * D ^ 2) =
      H * (D * d a - a * d D) - D * d H * a := by
  rw [TwistedDeRham.op_apply, Rat.cast_one,
    Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem evaluate (f : Poly R →+* F) (d : Fin 6 → Derivation ℤ F F)
    (hf : ∀ i q, d i (f q) = f (pderiv i q)) (j : ℕ) (H A D : Poly R)
    (N : Fin 6 → Poly R) (h : f H ≠ 0) (hd : f D ≠ 0) :
    (f (current H D N * H ^ j) = f (-(A * (H * D ^ 2)))) ↔
      ∑ i, TwistedDeRham.op (1 : ℚ) (f H) (d i) (f (N i) / f D) = -(f A / f H ^ j) := by
  have he : (∑ i, TwistedDeRham.op (1 : ℚ) (f H) (d i) (f (N i) / f D)) * (f H * f D ^ 2) =
      f (current H D N) := by
    rw [Finset.sum_mul, current, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_term _ h hd]
    simp only [hf, map_sub, map_mul]
  rw [map_mul, map_pow, ← he, map_neg, map_mul, map_mul, map_pow,
    ← neg_div, eq_div_iff (pow_ne_zero _ h), mul_right_comm, ← neg_mul]
  exact mul_left_inj' (mul_ne_zero h (pow_ne_zero _ hd))

end Evaluation

end Coefficients

def universal : Poly Params :=
  MvPolynomial.map (algebraMap ℚ Params) (fermat ℚ) +
    ∑ i : Base, monomial (direction i) (X i)

theorem universal_map {k : Type*} [Field k] (f : Params →+* k) :
    MvPolynomial.map f universal = normalized (fun i => f (X i)) := by
  rw [universal, map_add, map_sum, MvPolynomial.map_map, fermat_map]
  simp only [map_monomial, normalized, perturb]

attribute [local instance] MvPolynomial.algebraMvPolynomial

section Clearing
variable {R : Type} [CommRing R] [IsDomain R]
variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

abbrev coeffsOf (R : Type) [CommRing R] := (nonZeroDivisors R).map (C (σ := Fin 6))

variable (F : Type*) [Field F] [CharZero F]
  [Algebra (Poly R) F] [IsFractionRing (Poly R) F]

omit [CharZero F] in
theorem bridgeOf : ∃ g : Poly K →+* F,
    ∀ p, g (algebraMap (Poly R) (Poly K) p) = algebraMap (Poly R) F p := by
  have h (q : coeffsOf R) : IsUnit (algebraMap (Poly R) F q.val) := by
    obtain ⟨p, hp, he⟩ := q.property
    rw [← he, isUnit_iff_ne_zero, Ne,
      map_eq_zero_iff _ (IsFractionRing.injective (Poly R) F), C_eq_zero]
    exact mem_nonZeroDivisors_iff_ne_zero.mp hp
  exact ⟨IsLocalization.lift h, fun p => IsLocalization.lift_eq h p⟩

omit [IsFractionRing R K] [CharZero F] in
/-- Clear all six spatial components over a domain of parameters. -/
theorem of_exact [Algebra (Poly K) F] [IsScalarTower (Poly R) (Poly K) F]
    [IsFractionRing (Poly K) F] (j : ℕ) (H A : Poly R)
    (hnH : MvPolynomial.map (algebraMap R K) H ≠ 0)
    (hy : Exact K (algebraMap (Poly K) F (MvPolynomial.map (algebraMap R K) H))
      (-(algebraMap (Poly K) F (MvPolynomial.map (algebraMap R K) A) /
        algebraMap (Poly K) F (MvPolynomial.map (algebraMap R K) H) ^ j))) :
    ∃ (D : Poly R) (N : Fin 6 → Poly R), D ≠ 0 ∧ Cleared j H A D N := by
  let f := algebraMap (Poly R) F
  have hf (q : Poly R) :
      f q = algebraMap (Poly K) F (MvPolynomial.map (algebraMap R K) q) :=
    IsScalarTower.algebraMap_apply (Poly R) (Poly K) F q
  have ht (i : Fin 6) (q : Poly R) :
      dx K F i (f q) = f (pderiv i q) := by
    rw [hf, hf, dx_map]
    exact congrArg _ pderiv_map
  have hH : f H ≠ 0 := by
    rw [hf]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Poly K) F)).mpr hnH
  obtain ⟨w, hw⟩ := hy
  obtain ⟨D, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Poly R)) w
  have hd' : D.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp D.property
  have hn : f D.val ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr hd'
  choose N hN using hd
  have he (i : Fin 6) : f (N i) / f D.val = w i := by
    apply (div_eq_iff hn).mpr
    exact (hN i).trans (by rw [Algebra.smul_def, mul_comm])
  refine ⟨D.val, N, hd', IsFractionRing.injective (Poly R) F ?_⟩
  apply (evaluate f (dx K F) ht _ _ _ _ _ hH hn).mpr
  simp only [he, hf H, hf A]
  exact hw

end Clearing

variable (K : Type) [Field K] [CharZero K] [Algebra Params K] [IsFractionRing Params K]

abbrev coeffs := coeffsOf Params

variable (F : Type) [Field F] [CharZero F]
  [Algebra (Poly Params) F] [IsFractionRing (Poly Params) F]

omit [CharZero K] [CharZero F] in
theorem bridge : ∃ g : Poly K →+* F,
    ∀ p, g (algebraMap (Poly Params) (Poly K) p) = algebraMap (Poly Params) F p :=
  bridgeOf K F

theorem from_field (seed : SeedInput) [Algebra (Poly K) F] [IsScalarTower (Poly Params) (Poly K) F]
    [IsFractionRing (Poly K) F] (j : ℕ) (a : Exp) (ha : wt a = pole j) :
    ∃ (D : Poly Params) (N : Fin 6 → Poly Params), D ≠ 0 ∧
      Cleared j universal (monomial a 1) D N := by
  apply of_exact K F
  · rw [universal_map]
    intro hz
    have hn : generic K F ≠ 0 := generic_ne
    exact hn (congrArg (algebraMap (Poly K) F) hz |>.trans (map_zero _))
  · rw [universal_map, map_monomial, map_one]
    exact numerator K F (Power.Universal.full K F (seed K F)) j (monomial a 1)
      (by rw [← ha]; exact pure_monomial _ _)

theorem exists_cleared (seed : SeedInput) (j : ℕ) (a : Exp) (ha : wt a = pole j) :
    ∃ (D : Poly Params) (N : Fin 6 → Poly Params), D ≠ 0 ∧
      Cleared j universal (monomial a 1) D N := by
  let k := FractionRing Params
  let L := FractionRing (Poly Params)
  obtain ⟨g, hg⟩ := bridge k L
  let : Algebra (Poly k) L := g.toAlgebra
  have : IsScalarTower (Poly Params) (Poly k) L :=
    IsScalarTower.of_algebraMap_eq fun x => (hg x).symm
  have : IsFractionRing (Poly k) L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization coeffs (Poly k) L
  exact from_field k L seed j a ha

end
end Power.ClearDenom

namespace Power.Pencil

open MvPolynomial Power.Grading Power.Kernel Power.Twist Power.OddFrame
  Power.Family DoubleOctic.Directions Power.Labels
  Power.Normal DoubleOctic.Differential Power.ClearDenom
  DoubleOctic.Homotopy ResidueCalculus TwistedDeRham.Specialization

open scoped Polynomial
noncomputable section

variable {ι : Type} (k : Type) [Field k] [CharZero k]

theorem avoid {D : Poly (MvPolynomial ι ℚ)} (h : D ≠ 0) :
    ∃ u : ι → k, MvPolynomial.map (aeval u : (MvPolynomial ι ℚ) →ₐ[ℚ] k).toRingHom D ≠ 0 := by
  by_contra! hc
  apply h
  apply MvPolynomial.ext
  intro a
  have : Infinite k := Infinite.of_injective (algebraMap ℚ k) (algebraMap ℚ k).injective
  have hh : MvPolynomial.map (algebraMap ℚ k) (D.coeff a) = 0 := by
    apply MvPolynomial.funext
    intro u
    have he := congrArg (fun p : Poly k => p.coeff a) (hc u)
    rw [coeff_map] at he
    rw [eval_map, map_zero]
    exact he
  exact (map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℚ k).injective)).mp hh

variable {k} (B : Type*) [Field B] [Algebra (Poly k) B] [IsFractionRing (Poly k) B]

def path (t u : ι → k) (i : ι) : B[X] :=
  Polynomial.C (inc (K := k) B (t i)) + Polynomial.X * Polynomial.C (inc (K := k) B (u i - t i))

def coeffs (t u : ι → k) : (MvPolynomial ι ℚ) →+* B[X] :=
  eval₂Hom (Polynomial.C.comp ((inc (K := k) B).comp (algebraMap ℚ k))) (path B t u)

def along (t u : ι → k) : Poly (MvPolynomial ι ℚ) →+* B[X] :=
  eval₂Hom (coeffs B t u) (fun i => Polynomial.C (algebraMap (Poly k) B (X i)))

variable {B} {t u z : ι → k}

omit [IsFractionRing (Poly k) B] in
theorem evaluation (r : B) (hr : ∀ i, Polynomial.eval r (path B t u i) = inc (K := k) B (z i))
    (P : Poly (MvPolynomial ι ℚ)) : Polynomial.eval r (along B t u P) =
      algebraMap (Poly k) B (MvPolynomial.map (aeval z : (MvPolynomial ι ℚ) →ₐ[ℚ] k).toRingHom P) := by
  have he : (Polynomial.evalRingHom r).comp (coeffs B t u) =
      (inc (K := k) B).comp (aeval z : (MvPolynomial ι ℚ) →ₐ[ℚ] k).toRingHom := by
    apply ringHom_ext
    · intro x
      simp [coeffs]
    · intro i
      simp only [RingHom.comp_apply, coeffs, eval₂Hom_X', AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X]
      exact hr i
  have hp : (Polynomial.evalRingHom r).comp (along B t u) =
      (algebraMap (Poly k) B).comp
        (MvPolynomial.map (aeval z : (MvPolynomial ι ℚ) →ₐ[ℚ] k).toRingHom) := by
    apply ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, along, eval₂Hom_C, map_C]
      exact DFunLike.congr_fun he x
    · intro i
      simp [along]
  exact DFunLike.congr_fun hp P

omit [IsFractionRing (Poly k) B] in
theorem start (t u : ι → k) (P : Poly (MvPolynomial ι ℚ)) : Polynomial.constantCoeff (along B t u P) =
    algebraMap (Poly k) B (MvPolynomial.map (aeval t : (MvPolynomial ι ℚ) →ₐ[ℚ] k).toRingHom P) := by
  rw [Polynomial.constantCoeff_apply, Polynomial.coeff_zero_eq_eval_zero]
  exact evaluation _ (fun i => by simp [path]) _

theorem finish (t : ι → k) {D : Poly (MvPolynomial ι ℚ)}
    (h : MvPolynomial.map (aeval u : (MvPolynomial ι ℚ) →ₐ[ℚ] k).toRingHom D ≠ 0) : along B t u D ≠ 0 := by
  have he := evaluation (B := B) (t := t) (u := u) (z := u) 1
    (fun i => by simp [path]) D
  intro hz
  rw [hz, Polynomial.eval_zero] at he
  exact h ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp he.symm)

theorem fix (t u : ι → k) (i : Fin 6) (p : (MvPolynomial ι ℚ)) :
    extend (dx k B i) (coeffs B t u p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C x => rw [coeffs, eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply,
      extend_C, dx_inc, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j ih =>
    have hv : extend (dx k B i) (coeffs B t u (X j)) = 0 := by
      rw [coeffs, eval₂Hom_X', path, map_add, Derivation.leibniz, extend_X,
        extend_C, extend_C, dx_inc, dx_inc, map_zero, smul_zero, smul_zero, add_zero, add_zero]
    rw [map_mul, Derivation.leibniz, hv, ih, smul_zero, smul_zero, add_zero]

theorem spatial (t u : ι → k) (i : Fin 6) (P : Poly (MvPolynomial ι ℚ)) :
    extend (dx k B i) (along B t u P) = along B t u (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C x => rw [pderiv_C, map_zero, along, eval₂Hom_C, fix]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j ih =>
    have hv : extend (dx k B i) (along B t u (X j)) = along B t u (pderiv i (X j)) := by
      rw [along, eval₂Hom_X', extend_C, dx_map]
      change Polynomial.C (algebraMap (Poly k) B (pderiv i (X j))) = _
      by_cases he : j = i
      · subst j
        simp
      · simp [pderiv_X_of_ne he]
    simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, ih, hv]

variable (L : Type*) [Field L] [Algebra B[X] L] [IsFractionRing B[X] L]

def pencil (B : Type*) [Field B] [Algebra (Poly k) B] (L : Type*) [Field L]
    [Algebra B[X] L] (t u : ι → k) : Poly (MvPolynomial ι ℚ) →+* L :=
  (algebraMap B[X] L).comp (along B t u)

theorem rule (t u : ι → k) (i : Fin 6) (P : Poly (MvPolynomial ι ℚ)) :
    TwistedDeRham.Specialization.space B L (dx k B i) (pencil B L t u P) = pencil B L t u (pderiv i P) := by
  have heq : coefficientPolynomialDerivation (dx k B i) = extend (dx k B i) := by
    ext p n
    rfl
  rw [TwistedDeRham.Specialization.space, heq]
  exact (extendRingDerivation_apply (P := B[X]) (L := L) (extend (dx k B i))
    (along B t u P)).trans (congrArg (algebraMap B[X] L) (spatial t u i P))

omit [IsFractionRing (Poly k) B] [IsFractionRing B[X] L] in
theorem value (t u : ι → k) (P : Poly (MvPolynomial ι ℚ)) :
    At (pencil B L t u P)
      (algebraMap (Poly k) B (MvPolynomial.map (aeval t : (MvPolynomial ι ℚ) →ₐ[ℚ] k).toRingHom P)) := by
  rw [← start t u P]
  exact At.polynomial L _

/-- Specialize a cleared twisted divergence on a line avoiding the
common denominator. Only the value of H at the target must be nonzero. -/
theorem specialize_at [CharZero B] (t u : ι → k) {H A D : Poly (MvPolynomial ι ℚ)}
    {N : Fin 6 → Poly (MvPolynomial ι ℚ)} {j : ℕ}
    (hc : Cleared j H A D N)
    (hd : MvPolynomial.map (aeval u : MvPolynomial ι ℚ →ₐ[ℚ] k).toRingHom D ≠ 0)
    (hh : MvPolynomial.map (aeval t : MvPolynomial ι ℚ →ₐ[ℚ] k).toRingHom H ≠ 0) :
    let g := (algebraMap (Poly k) B).comp
      (MvPolynomial.map (aeval t : MvPolynomial ι ℚ →ₐ[ℚ] k).toRingHom)
    Exact k (g H) (-(g A / g H ^ j)) := by
  let T := FractionRing B[X]
  let f := pencil B T t u
  let d := fun i => TwistedDeRham.Specialization.space B T (dx k B i)
  let g := (algebraMap (Poly k) B).comp
    (MvPolynomial.map (aeval t : MvPolynomial ι ℚ →ₐ[ℚ] k).toRingHom)
  have hH : At (f H) (g H) := value T t u H
  have hA : At (f A) (g A) := value T t u A
  have hn : g H ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Poly k) B)).mpr hh
  have hn' : f H ≠ 0 := by
    intro h
    rw [h] at hH
    exact hn hH.zero
  have hu : f D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B[X] T)).mpr
    (finish (B := B) t hd)
  have he := (evaluate f d (rule T t u) j H A D N hn' hu).mp (congrArg f hc)
  exact TwistedDeRham.Specialization.specialize (D := dx k B) hH hn
    (hA.div (hH.pow j) (pow_ne_zero j hn)).neg ⟨_, he⟩

end
end Power.Pencil

namespace Power.Specialization

open MvPolynomial Power.Grading Power.Kernel Power.Twist Power.OddFrame
  Power.Family DoubleOctic.Directions Power.Labels
  Power.ClearDenom Power.Pencil TwistedDeRham
open scoped Polynomial
noncomputable section

variable {k : Type} [Field k] [CharZero k] (B : Type*) [Field B] [CharZero B]
  [Algebra (Poly k) B] [IsFractionRing (Poly k) B]

theorem along_line {t u : Base → k} {D : Poly Params}
    {N : Fin 6 → Poly Params} {a : Exp} {j : ℕ}
    (hc : Cleared j universal (monomial a 1) D N)
    (hd : MvPolynomial.map (aeval u : Params →ₐ[ℚ] k).toRingHom D ≠ 0)
    (hh : normalized t ≠ 0) :
    Exact k (algebraMap (Poly k) B (normalized t))
      (-(algebraMap (Poly k) B (monomial a 1) / algebraMap (Poly k) B (normalized t) ^ j)) := by
  have ha : MvPolynomial.map (aeval t : Params →ₐ[ℚ] k).toRingHom universal = normalized t := by
    rw [universal_map]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]
  have h := specialize_at (B := B) t u hc hd (ha.symm ▸ hh)
  simp only [RingHom.comp_apply, ha, map_monomial, map_one] at h
  exact h

variable {H : Poly k}

theorem one_monomial (seed : SeedInput) (hH : ∃ t : Base → k, normalized t = H) (hn : H ≠ 0)
    {a : Exp} {j : ℕ} (ha : wt a = pole j) (c : k) :
    Exact k (algebraMap (Poly k) B H)
      (-(algebraMap (Poly k) B (monomial a c) / algebraMap (Poly k) B H ^ j)) := by
  obtain ⟨t, rfl⟩ := hH
  obtain ⟨D, N, hd, hc⟩ := exists_cleared seed j a ha
  obtain ⟨u, hu⟩ := avoid k hd
  have h := (along_line B hc hu hn).mul c
  have hm : monomial a c = C c * monomial a (1 : k) := by
    rw [C_mul_monomial, mul_one]
  rw [hm, map_mul, mul_div_assoc]
  rwa [mul_neg] at h

theorem all (seed : SeedInput) (hH : ∃ t : Base → k, normalized t = H) (hn : H ≠ 0)
    (j : ℕ) (P : Poly k) (hp : Pure (pole j) P) :
    Exact k (algebraMap (Poly k) B H)
      (-(algebraMap (Poly k) B P / algebraMap (Poly k) B H ^ j)) := by
  rw [P.as_sum, map_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact twistedExact_sum _ (fun _ h => one_monomial B seed hH hn (hp.of_mem h) _)

end
end Power.Specialization

namespace PowerProof
open MvPolynomial Power.Grading Power.OddFrame Power.Twist Power.Labels Power.Family TwistedDeRham

theorem divide {F : Type*} [Field F] (d : Derivation ℤ F F)
    (x t : F) (ht : t ≠ 0) : d (x / t) = op 1 t d x / t := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, op_apply, Rat.cast_one]
  field_simp

theorem ordinary_normalized {K : Type} [Field K] [CharZero K] (F : Type*) [Field F] [CharZero F]
    [Algebra (Poly K) F] [IsFractionRing (Poly K) F] (seed : SeedInput)
    (f p : Poly K) (hf : ∃ r : Base → K, normalized r = f) (hn : f ≠ 0) (hp : Pure (pole 1) p) :
    ∃ w : Fin 6 → F, (∑ i, PowerData.spatial K F i (w i)) =
      algebraMap (Poly K) F p / (algebraMap (Poly K) F f)^2 := by
  obtain ⟨w, hw⟩ := (Power.Specialization.all F seed hf hn 1 p hp).neg
  refine ⟨fun i => w i / (algebraMap (Poly K) F f), ?_⟩
  simpa only [divide _ _ _ ((map_ne_zero_iff _ (IsFractionRing.injective (Poly K) F)).mpr hn),
    ← Finset.sum_div, neg_neg, pow_one, div_div, sq] using
      congrArg (· / algebraMap (Poly K) F f) hw

/-- The exact form at pole four propagates to every numerator at pole
two of odd a,b parity and even p parity, at every nonzero specialization. -/
theorem ordinary {K : Type} [Field K] [CharZero K] (F : Type*) [Field F] [CharZero F]
    [Algebra (Poly K) F] [IsFractionRing (Poly K) F] (seed : SeedInput)
    (r : Base → K) (f p : Poly K) (hf : f = family r) (hn : f ≠ 0)
    (hp : Pure (6, 1, 0) p) :
    ∃ w : Fin 6 → F, (∑ i, PowerData.spatial K F i (w i)) =
      algebraMap (Poly K) F p / (algebraMap (Poly K) F f)^2 := by
  rw [hf, six_normalized] at hn ⊢
  have hn' := right_ne_zero_of_mul hn
  have hp' : Pure (pole 1) p := by rwa [show pole 1 = (6, 1, 0) by decide]
  obtain ⟨w, hw⟩ := ordinary_normalized F seed _ p ⟨_, rfl⟩ hn' hp'
  refine ⟨fun i ↦ inc F ((6 : K)^2)⁻¹ * w i, ?_⟩
  change (∑ i, dx K F i (inc F ((6 : K)^2)⁻¹ * w i)) = _
  simp only [Derivation.leibniz, dx_inc, smul_eq_mul, mul_zero, add_zero, ← Finset.mul_sum]
  rw [show (∑ i, dx K F i (w i)) = _ from hw, map_mul, map_inv₀, map_pow,
    map_ofNat, map_ofNat, mul_pow, div_mul_eq_div_div]
  ring

end PowerProof
