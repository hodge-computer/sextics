import HodgeComputer.Constructions.KoszulTrace.GradedLattice
import HodgeComputer.Constructions.DoubleOctic.Euler

/-!
# Six-derivation polynomial chart and restriction at infinity

Instantiates the six-step regular local syzygy obstruction on the 5-variable
polynomial chart `K[x₀, x₁, y₀, y₁, u][t]` localized at `(t, x, y, u)` and
`(x, y, u)`, proving that no coordinate of the six-factor supertrace can have
a nonzero simple pole at `t = 0`.
-/

set_option autoImplicit false

namespace KoszulTrace.GradedChart

open Polynomial Matrix Module DoubleOctic.Parameters DoubleOctic.Pole DoubleOctic.LocalCalculus
  DoubleOctic.Chart DoubleOctic.Coordinate DoubleOctic.Block DoubleOctic.Fiber
  DoubleOctic.Directions DoubleOctic.Euler DoubleOctic.Restriction DoubleOctic.CliffordMatrix
  KoszulTrace.Supertrace KoszulTrace.GradedLattice

noncomputable section

/-- Five-variable spatial polynomial ring `(x₀, x₁, y₀, y₁, u)`. -/
abbrev Poly5 (K : Type*) [CommRing K] := MvPolynomial (Fin 5) K

/-- Five spatial derivatives followed by a coefficient derivation `d`. -/
def six {L : Type*} [CommRing L] (d : Derivation ℤ L L) :
    Fin 6 → Derivation ℤ (Poly5 L) (Poly5 L) :=
  Fin.lastCases (vertical d) (fun i => partialD L i)

@[simp] theorem six_spatial {L : Type*} [CommRing L] (d : Derivation ℤ L L) (i : Fin 5) :
    six d i.castSucc = partialD L i := Fin.lastCases_castSucc i

@[simp] theorem six_last {L : Type*} [CommRing L] (d : Derivation ℤ L L) :
    six d (Fin.last 5) = vertical d := Fin.lastCases_last

theorem six_commute {L : Type*} [CommRing L] (d : Derivation ℤ L L) (i j : Fin 6) :
    Function.Commute (six d i) (six d j) := by
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact Function.Commute.refl _
  · rw [six_last, six_spatial]; exact vertical_commute _ _
  · rw [six_last, six_spatial]; exact (vertical_commute _ _).symm
  · rw [six_spatial, six_spatial]; exact partials_commute _ _

/-- Six coefficient derivations, only the last (`t`-direction) active. -/
def lastOnly6 {L : Type*} [CommRing L] (d : Derivation ℤ L L) : Fin 6 → Derivation ℤ L L :=
  Fin.lastCases d (fun _ => 0)

@[simp] theorem lastOnly6_last {L : Type*} [CommRing L] (d : Derivation ℤ L L) :
    lastOnly6 d (Fin.last 5) = d := Fin.lastCases_last

@[simp] theorem lastOnly6_spatial {L : Type*} [CommRing L] (d : Derivation ℤ L L) (i : Fin 5) :
    lastOnly6 d i.castSucc = 0 := Fin.lastCases_castSucc i

/-- Six derivations on `(Poly5 K)[t]`: five spatial partials and `-t d/dt`. -/
def chart6 (K : Type*) [Field K] : Fin 6 → Derivation ℤ (Poly5 K)[X] (Poly5 K)[X] :=
  Fin.lastCases (logD (Poly5 K))
    (fun i => ResidueCalculus.coefficientPolynomialDerivation (partialD K i))

@[simp] theorem chart6_last {K : Type*} [Field K] :
    chart6 K (Fin.last 5) = logD (Poly5 K) := Fin.lastCases_last

@[simp] theorem chart6_spatial {K : Type*} [Field K] (i : Fin 5) :
    chart6 K i.castSucc = ResidueCalculus.coefficientPolynomialDerivation (partialD K i) :=
  Fin.lastCases_castSucc i

@[simp] theorem chart6_fixed {K : Type*} [Field K] (f : Poly5 K) :
    chart6 K 5 (C f) = 0 := by
  change chart6 K (Fin.last 5) (C f) = 0
  rw [chart6_last]
  change -X * derivative (C f) = 0
  rw [derivative_C, mul_zero]

@[simp] theorem chart6_space_apply {K : Type*} [Field K] (i : Fin 5) (p : Poly5 K) :
    chart6 K i.castSucc (C p) = C (partialD K i p) := by
  rw [chart6_spatial]
  exact ResidueCalculus.coefficientPolynomialDerivation_C (partialD K i) p

theorem chart6_reduction {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (π : Poly5 K →ₐ[K] R) (f : Poly5 K) (hf : ∀ i : Fin 5, π (partialD K i f) = 0)
    (j : Fin 6) : (chart6 K j (C f)).map π.toRingHom = 0 := by
  cases j using Fin.lastCases
  · simp
  · rename_i i
    rw [chart6_space_apply, Polynomial.map_C]
    exact (congrArg Polynomial.C (hf i)).trans (map_zero _)

private theorem on_base6 {K : Type*} [Field K] (j : Fin 6) (p : K[X]) :
    chart6 K j (p.map (algebraMap K (Poly5 K))) =
      (lastOnly6 (logD K) j p).map (algebraMap K (Poly5 K)) := by
  cases j using Fin.lastCases
  · erw [chart6_last, lastOnly6_last, logD_apply, logD_apply]
    rw [derivative_map, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_X]
  · rename_i i
    erw [chart6_spatial, lastOnly6_spatial]
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
    change partialD K i ((p.map (algebraMap K (Poly5 K))).coeff n) =
      ((0 : K[X]).map (algebraMap K (Poly5 K))).coeff n
    rw [coeff_map, MvPolynomial.algebraMap_eq, partialD_C, Polynomial.map_zero, coeff_zero]

universe u

/-- Lift six derivations to the generic localization at `origin`. -/
def lift6 {K P S : Type u} [Field K] [CommRing P] [Algebra K P] [CommRing S]
    (ε : P →ₐ[K] K) [Algebra P[X] S] [IsLocalization.AtPrime S (generic ε)]
    (d : Fin 6 → Derivation ℤ P[X] P[X]) : Fin 6 → Derivation ℤ S S :=
  fun j => extend (generic ε).primeCompl S (d j)

/-- Six derivations on the generic local ring of `(Poly5 K)[t]`. -/
def dirs6 (K S : Type u) [Field K] [CommRing S] [Algebra (Poly5 K)[X] S]
    [IsLocalization.AtPrime S (generic (zeroEval K (Fin 5)))] : Fin 6 → Derivation ℤ S S :=
  lift6 (zeroEval K (Fin 5)) (chart6 K)

@[simp] theorem dirs6_apply {K S : Type u} [Field K] [CommRing S]
    [Algebra (Poly5 K)[X] S] [IsLocalization.AtPrime S (generic (zeroEval K (Fin 5)))]
    (j : Fin 6) (p : (Poly5 K)[X]) :
    dirs6 K S j (algebraMap (Poly5 K)[X] S p) = algebraMap (Poly5 K)[X] S (chart6 K j p) :=
  extend_map _ _ _ _

theorem on_scalar6 {K S : Type u} {E : Type*} [Field K] [CommRing S] [Field E]
    [Algebra K[X] E] [IsFractionRing K[X] E]
    [Algebra (Poly5 K)[X] S] [IsLocalization.AtPrime S (generic (zeroEval K (Fin 5)))]
    (j : Fin 6) (c : E) :
    dirs6 K S j (scalar (zeroEval K (Fin 5)) E S c) =
      scalar (zeroEval K (Fin 5)) E S (lastOnly6 (logField K E) j c) := by
  apply intertwine (nonZeroDivisors K[X])
  intro p
  have he : lastOnly6 (logField K E) j (algebraMap K[X] E p) =
      algebraMap K[X] E (lastOnly6 (logD K) j p) := by
    cases j using Fin.lastCases
    · erw [lastOnly6_last, lastOnly6_last, logField_apply, logD_apply]
    · erw [lastOnly6_spatial, lastOnly6_spatial]; simp
  rw [scalar_poly, dirs6_apply, on_base6, he, scalar_poly]

theorem on_space6 {K S : Type u} [Field K] [CommRing S]
    [Algebra (Poly5 K)[X] S] [IsLocalization.AtPrime S (generic (zeroEval K (Fin 5)))]
    (i : Fin 5) (p : Poly5 K) :
    dirs6 K S i.castSucc (spatial (Poly5 K) S p) = spatial (Poly5 K) S (partialD K i p) := by
  rw [spatial, RingHom.comp_apply, dirs6_apply, chart6_space_apply, RingHom.comp_apply]

theorem fixed_space6 {K S : Type u} [Field K] [CommRing S]
    [Algebra (Poly5 K)[X] S] [IsLocalization.AtPrime S (generic (zeroEval K (Fin 5)))]
    (p : Poly5 K) :
    dirs6 K S (Fin.last 5) (spatial (Poly5 K) S p) = 0 := by
  simp [spatial, dirs6_apply]

/-- Regularity of the six-factor supertrace on the 5-variable polynomial chart. -/
theorem regular6 {K S : Type u} {C : Type*} [Field K] [CommRing S] [CommRing C] [Algebra K C]
    [Algebra (Poly5 K)[X] S] [IsLocalization.AtPrime S (generic (zeroEval K (Fin 5)))]
    (e : C →ₐ[K] K) (π : Poly5 K →ₐ[K] C) (hπ : ∀ p, e (π p) = zeroEval K (Fin 5) p)
    (f : (Poly5 K)[X]) (hf : ∀ j : Fin 6, (chart6 K j f).map π.toRingHom = 0)
    (hf5 : chart6 K 5 f = 0)
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (P : Matrix n m S) (Q : Matrix m n S)
    (hPQ : P * Q = algebraMap (Poly5 K)[X] S f • (1 : Matrix n n S))
    (hQP : Q * P = algebraMap (Poly5 K)[X] S f • (1 : Matrix m m S)) :
    Regular e (reduceAt (zeroEval K (Fin 5)) e π S hπ (sval (dirs6 K S) P Q)) := by
  let ε := zeroEval K (Fin 5)
  let R := Localization.AtPrime (origin ε)
  let M := (origin ε).primeCompl
  let N := (generic ε).primeCompl
  let := IsLocalization.localizationAlgebraOfSubmonoidLe R S M N (away ε)
  let := IsLocalization.localization_isScalarTower_of_submonoid_le R S M N (away ε)
  let := IsLocalization.isLocalization_of_submonoid_le R S M N (away ε)
  let := IsLocalization.AtPrime.isLocalRing S (generic ε)
  obtain ⟨s, hs, hm⟩ := parameters (K := K) (σ := Fin 5) R
  have hD (j : Fin 6) (a : R) : dirs6 K S j (algebraMap R S a) ∈ (algebraMap R S).range :=
    ⟨extend M R (chart6 K j) a, (tower M N (chart6 K j) a).symm⟩
  have he (j : Fin 6) :
      dirs6 K S j (algebraMap R S (algebraMap (Poly5 K)[X] R f)) =
        algebraMap (Poly5 K)[X] S (chart6 K j f) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact extend_map N S (chart6 K j) f
  have hx := sval_regular (N.map (algebraMap (Poly5 K)[X] R)) (dirs6 K S)
    (reduceAt ε e π S hπ) hD (algebraMap (Poly5 K)[X] R f)
    (fun j => by rw [he, reduceAt_apply, hf, map_zero])
    (by rw [he, hf5, map_zero]) s hs hm P Q
    (by rw [← IsScalarTower.algebraMap_apply]; exact hPQ)
    (by rw [← IsScalarTower.algebraMap_apply]; exact hQP)
  obtain ⟨r, hr⟩ := RingHom.mem_range.mp hx
  rw [← hr]
  exact from_origin (S := S) ε e π hπ r

private theorem action_rule6 {E L S : Type*} [Field E] [Field L] [Algebra E L] [CommRing S]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι E L) (j : E →+* S) (δ : Derivation ℤ L L)
    (d : Derivation ℤ E E) (D : Derivation ℤ S S)
    (hd : ∀ a, δ (algebraMap E L a) = algebraMap E L (d a))
    (hD : ∀ a, D (j a) = j (d a)) (c : L) :
    action b j (δ c) =
      adjust (action b j c) ((action b j c).map D) ((frame b δ).map j) := by
  have eq : ((Algebra.leftMulMatrix b c).map d).map j =
      ((Algebra.leftMulMatrix b c).map j).map D := by
    ext i k; exact (hD _).symm
  change (Algebra.leftMulMatrix b (δ c)).map j =
    adjust ((Algebra.leftMulMatrix b c).map j) (((Algebra.leftMulMatrix b c).map j).map D) _
  rw [multiplication_rule b δ d hd, adjust, Matrix.map_add _ (map_add j), eq,
    Matrix.map_sub _ (map_sub j), Matrix.map_mul, Matrix.map_mul]
  rfl

private theorem rule6 {K S : Type u} {E L : Type*} [Field K] [CommRing S] [Field E] [Field L]
    [Algebra E L] [Algebra K[X] E] [IsFractionRing K[X] E]
    [Algebra (Poly5 K)[X] S] [IsLocalization.AtPrime S (generic (zeroEval K (Fin 5)))]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι E L) (δ : Derivation ℤ L L)
    (hd : ∀ c, δ (algebraMap E L c) = algebraMap E L (logField K E c))
    (j : Fin 6) (p : Poly5 L) :
    rep (spatial (Poly5 K) S) (action b (scalar (zeroEval K (Fin 5)) E S)) (six δ j p) =
      adjust (rep (spatial (Poly5 K) S) (action b (scalar (zeroEval K (Fin 5)) E S)) p)
        ((rep (spatial (Poly5 K) S) (action b (scalar (zeroEval K (Fin 5)) E S)) p).map (dirs6 K S j))
        ((frame b (lastOnly6 δ j)).map (scalar (zeroEval K (Fin 5)) E S)) := by
  apply lift_rule
  · intro c
    have hc : six δ j (MvPolynomial.C c) = MvPolynomial.C (lastOnly6 δ j c) := by
      cases j using Fin.lastCases
      · rw [six_last, lastOnly6_last, vertical_C]
      · rw [six_spatial, lastOnly6_spatial, partialD_C]; simp
    have hδ (y : E) : lastOnly6 δ j (algebraMap E L y) =
        algebraMap E L (lastOnly6 (logField K E) j y) := by
      cases j using Fin.lastCases
      · rw [lastOnly6_last, lastOnly6_last, hd]
      · rw [lastOnly6_spatial, lastOnly6_spatial]; simp
    rw [hc, rep_C]
    exact action_rule6 b (scalar (zeroEval K (Fin 5)) E S) _ _ _ hδ (on_scalar6 j) c
  · intro s
    cases j using Fin.lastCases
    · rw [six_last, vertical_X, map_zero, fixed_space6, zero_smul]
    · rw [six_spatial, partialD_X, on_space6, partialD_X]
      split <;> simp

/-- No coordinate of the six-factor supertrace can have field trace `c / t` for nonzero `c`. -/
theorem no_residue6 {K : Type u} {E L R : Type*} [Field K] [Field E] [Field L] [CommRing R]
    [Algebra K[X] E] [IsFractionRing K[X] E]
    [Algebra K E] [IsScalarTower K K[X] E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [Algebra K R] {ι n m : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (e : R →ₐ[K] K) (π : Poly5 K →ₐ[K] R)
    (hπ : ∀ p, e (π p) = zeroEval K (Fin 5) p) (he : ∀ c, e c = 0 → IsNilpotent c)
    (ℓ : R →ₗ[K] K) (b : Basis ι E L)
    (δ : Derivation ℤ L L) (hd : ∀ c, δ (algebraMap E L c) = algebraMap E L (logField K E c))
    (f : Poly5 K) (hf : ∀ i : Fin 5, π (partialD K i f) = 0)
    (P : Matrix n m (Poly5 L)) (Q : Matrix m n (Poly5 L))
    (hPQ : P * Q = MvPolynomial.map (algebraMap K L) f • (1 : Matrix n n (Poly5 L)))
    (hQP : Q * P = MvPolynomial.map (algebraMap K L) f • (1 : Matrix m m (Poly5 L)))
    {c : K} (hc : algebraMap K[X] E X *
      Algebra.trace E L (coord L (ℓ.comp π.toLinearMap) (sval (six δ) P Q)) =
      algebraMap K[X] E (C c)) : c = 0 := by
  let ε := zeroEval K (Fin 5)
  let S := Localization.AtPrime (generic ε)
  let inc := spatial (Poly5 K) S
  let sc := scalar ε E S
  let ψ := rep inc (action b sc)
  let φ := reduceAt ε e π S hπ
  have hb : ψ (MvPolynomial.map (algebraMap K L) f) = inc f • (1 : Matrix ι ι S) :=
    rep_base inc (action b sc) (spatial_base ε b) f
  have hreg := regular6 (S := S) e π hπ (C f) (chart6_reduction π f hf)
    (chart6_fixed f) (expandRect ψ P) (expandRect ψ Q)
    (expandRect_prod_scalar ψ P Q hb hPQ) (expandRect_prod_scalar ψ Q P hb hQP)
  have hj (j : Fin 6) : φ (dirs6 K S j (inc f)) = 0 := by
    unfold φ inc spatial
    rw [RingHom.comp_apply, dirs6_apply, reduceAt_apply, chart6_reduction π f hf, map_zero]
  have ht := sval_restrict ψ φ (six δ) (dirs6 K S)
    (fun j => (frame b (lastOnly6 δ j)).map sc) (rule6 b δ hd) P Q hb hPQ hQP hj
  change Regular e (φ (sval (dirs6 K S) (expandRect ψ P) (expandRect ψ Q))) at hreg
  rw [ht] at hreg
  exact obstruct_coordinate e he _ hreg
    (trace_coordinate (S := S) ε e π hπ ℓ b (sval (six δ) P Q)) hc

end

end KoszulTrace.GradedChart
