import HodgeComputer.Constructions.DoubleOctic.Euler

/-!
# Restriction of scalars at infinity

The logarithmic derivative on K(u) extends to the finite extension L.
Consider the five-factor invariant in spatial and logarithmic derivative
order. The field trace of any one coordinate of this invariant cannot
have a nonzero simple pole at u = 0. Prepared with OpenAI Codex. Generalized to polynomial vector fields with Lean Beam.
-/

namespace DoubleOctic.AtInfinity

open Polynomial Matrix Module DoubleOctic.CliffordMatrix DoubleOctic.Block DoubleOctic.Fiber DoubleOctic.Coordinate DoubleOctic.Euler
  DoubleOctic.Directions DoubleOctic.Trace DoubleOctic.Restriction DoubleOctic.Chart DoubleOctic.Pole DoubleOctic.Parameters

noncomputable section
universe u
variable {K S : Type u} [Field K] [CommRing S]
  {E L : Type*} [Field E] [Field L] [Algebra E L]
  {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

theorem action_rule (b : Basis ι E L) (j : E →+* S) (δ : Derivation ℤ L L)
    (d : Derivation ℤ E E) (D : Derivation ℤ S S)
    (hd : ∀ a, δ (algebraMap E L a) = algebraMap E L (d a))
    (hD : ∀ a, D (j a) = j (d a)) (c : L) :
    action b j (δ c) =
      adjust (action b j c) ((action b j c).map D) ((frame b δ).map j) := by
  have eq : ((Algebra.leftMulMatrix b c).map d).map j =
      ((Algebra.leftMulMatrix b c).map j).map D := by
    ext i k
    exact (hD _).symm
  change (Algebra.leftMulMatrix b (δ c)).map j =
    adjust ((Algebra.leftMulMatrix b c).map j) (((Algebra.leftMulMatrix b c).map j).map D) _
  rw [multiplication_rule b δ d hd, adjust, Matrix.map_add _ (map_add j), eq,
    Matrix.map_sub _ (map_sub j), Matrix.map_mul, Matrix.map_mul]
  rfl

section VectorFields
variable {σ : Type}
variable [Algebra K[X] E] [IsFractionRing K[X] E]
  [Algebra (MvPolynomial σ K)[X] S] [IsLocalization.AtPrime S (generic (zeroEval K σ))]

local notation "ε" => zeroEval K σ
local notation "inc" => spatial (MvPolynomial σ K) S
local notation "sc" => scalar ε E S

theorem rule_fields (v : Fields K σ) (w : Fields L σ) (b : Basis ι E L) (δ : Derivation ℤ L L)
    (hd : ∀ c, δ (algebraMap E L c) = algebraMap E L (logField K E c))
    (hx : ∀ i s, rep inc (action b sc) (w.act i (MvPolynomial.X s)) =
      inc (v.act i (MvPolynomial.X s)) • (1 : Matrix ι ι S))
    (j : Fin 5) (p : MvPolynomial σ L) :
    rep inc (action b sc) (w.five δ j p) =
      adjust (rep inc (action b sc) p) ((rep inc (action b sc) p).map (v.dirs S j))
        ((frame b (lastOnly δ j)).map sc) := by
  apply lift_rule
  · intro c
    have hc : w.five δ j (MvPolynomial.C c) = MvPolynomial.C (lastOnly δ j c) := by
      cases j using Fin.lastCases
      · rw [Fields.five_last, lastOnly_last, vertical_C]
      · rw [Fields.five_spatial, lastOnly_spatial, w.constants]; simp
    have hδ (y : E) : lastOnly δ j (algebraMap E L y) =
        algebraMap E L (lastOnly (logField K E) j y) := by
      cases j using Fin.lastCases
      · rw [lastOnly_last, lastOnly_last, hd]
      · rw [lastOnly_spatial, lastOnly_spatial]; simp
    rw [hc, rep_C]
    exact action_rule b sc _ _ _ hδ (v.on_scalar j) c
  · intro s
    cases j using Fin.lastCases
    · rw [Fields.five_last, vertical_X, map_zero, v.fixed_space, zero_smul]
    · rename_i i
      rw [Fields.five_spatial, v.on_space]
      exact hx i s

variable [Fintype σ] {v : Fields K σ} {w : Fields L σ}
  [Algebra K E] [IsScalarTower K K[X] E] [Algebra K L] [IsScalarTower K E L]
  {R : Type*} [CommRing R] [Algebra K R]

/-- Regularity for the restricted trace on the polynomial chart. -/
theorem regular_restriction_fields (hv : v.Compatible w) (e : R →ₐ[K] K) (π : MvPolynomial σ K →ₐ[K] R)
    (hπ : ∀ p, e (π p) = ε p) (b : Basis ι E L)
    (δ : Derivation ℤ L L) (hd : ∀ c, δ (algebraMap E L c) = algebraMap E L (logField K E c))
    (f : MvPolynomial σ K) (hf : ∀ i, π (v.act i f) = 0)
    (B : Matrix n n (MvPolynomial σ L)) (hB : B * B = MvPolynomial.map (algebraMap K L) f •
      (1 : Matrix n n (MvPolynomial σ L))) :
    Regular e (reduceAt ε e π S hπ (rep inc (action b sc) (value (w.five δ) B)).trace) := by
  let ψ := rep inc (action b sc)
  let φ := reduceAt ε e π S hπ
  have hb : ψ (MvPolynomial.map (algebraMap K L) f) = inc f • (1 : Matrix ι ι S) :=
    rep_base inc (action b sc) (spatial_base ε b) f
  have hreg := regular e π hπ v.chart (C f) (v.chart_reduction π f hf)
    (v.chart_fixed f) (expand ψ B) (expand_square ψ B hb hB)
  have hj (j : Fin 5) : φ (v.dirs S j (inc f)) = 0 := by
    unfold φ spatial
    rw [RingHom.comp_apply, v.dirs_apply, reduceAt_apply, v.chart_reduction π f hf, map_zero]
  have hx (i : Fin 4) (s : σ) : ψ (w.act i (MvPolynomial.X s)) =
      inc (v.act i (MvPolynomial.X s)) • (1 : Matrix ι ι S) := by
    rw [hv i s]
    exact rep_base inc (action b sc) (spatial_base ε b) _
  have ht := value_restrict ψ φ (w.five δ) (v.dirs S)
    (fun j => (frame b (lastOnly δ j)).map sc) (rule_fields v w b δ hd hx) B hb hB hj
  rw [← ht]
  exact hreg

/-- No coordinate of the trace can have field trace c/u for nonzero c. -/
theorem no_residue_fields (hv : v.Compatible w) (e : R →ₐ[K] K)
    (π : MvPolynomial σ K →ₐ[K] R)
    (hπ : ∀ p, e (π p) = ε p) (he : ∀ c, e c = 0 → IsNilpotent c)
    (ℓ : R →ₗ[K] K) (b : Basis ι E L)
    (δ : Derivation ℤ L L) (hd : ∀ c, δ (algebraMap E L c) = algebraMap E L (logField K E c))
    (f : MvPolynomial σ K) (hf : ∀ i, π (v.act i f) = 0)
    (B : Matrix n n (MvPolynomial σ L)) (hB : B * B = MvPolynomial.map (algebraMap K L) f •
      (1 : Matrix n n (MvPolynomial σ L)))
    {c : K} (hc : algebraMap K[X] E X *
      Algebra.trace E L (coord L (ℓ.comp π.toLinearMap) (value (w.five δ) B)) =
      algebraMap K[X] E (C c)) : c = 0 := by
  let S := Localization.AtPrime (generic ε)
  exact obstruct_coordinate e he _
    (regular_restriction_fields (S := S) hv e π hπ b δ hd f hf B hB)
    (trace_coordinate (S := S) ε e π hπ ℓ b _) hc

end VectorFields

variable [Algebra K[X] E] [IsFractionRing K[X] E]
  [Algebra (Poly K)[X] S] [IsLocalization.AtPrime S (generic (zeroEval K (Fin 4)))]

local notation "ε" => zeroEval K (Fin 4)
local notation "inc" => spatial (Poly K) S
local notation "sc" => scalar ε E S

theorem rule (b : Basis ι E L) (δ : Derivation ℤ L L)
    (hd : ∀ c, δ (algebraMap E L c) = algebraMap E L (logField K E c))
    (j : Fin 5) (p : Poly L) :
    rep inc (action b sc) (five δ j p) =
      adjust (rep inc (action b sc) p) ((rep inc (action b sc) p).map (dirs K S j))
        ((frame b (lastOnly δ j)).map sc) := by
  apply rule_fields (Fields.standard K) (Fields.standard L) b _ hd
  intro i s
  change rep inc (action b sc) (partialD L i (MvPolynomial.X s)) =
    inc (partialD K i (MvPolynomial.X s)) • (1 : Matrix ι ι S)
  rw [partialD_X, partialD_X]
  split <;> simp

variable [Algebra K E] [IsScalarTower K K[X] E] [Algebra K L] [IsScalarTower K E L]
  {R : Type*} [CommRing R] [Algebra K R]

/-- Regularity for the restricted trace on the polynomial chart. -/
theorem regular_restriction (e : R →ₐ[K] K) (π : Poly K →ₐ[K] R)
    (hπ : ∀ p, e (π p) = ε p) (b : Basis ι E L)
    (δ : Derivation ℤ L L) (hd : ∀ c, δ (algebraMap E L c) = algebraMap E L (logField K E c))
    (f : Poly K) (hf : ∀ i, π (partialD K i f) = 0)
    (B : Matrix n n (Poly L)) (hB : B * B = MvPolynomial.map (algebraMap K L) f •
      (1 : Matrix n n (Poly L))) :
    Regular e (reduceAt ε e π S hπ (rep inc (action b sc) (value (five δ) B)).trace) :=
  regular_restriction_fields Fields.standard_compatible e π hπ b δ hd f hf B hB

/-- No coordinate of the trace can have field trace c/u for nonzero c. -/
theorem no_residue (e : R →ₐ[K] K) (π : Poly K →ₐ[K] R)
    (hπ : ∀ p, e (π p) = ε p) (he : ∀ c, e c = 0 → IsNilpotent c)
    (ℓ : R →ₗ[K] K) (b : Basis ι E L)
    (δ : Derivation ℤ L L) (hd : ∀ c, δ (algebraMap E L c) = algebraMap E L (logField K E c))
    (f : Poly K) (hf : ∀ i, π (partialD K i f) = 0)
    (B : Matrix n n (Poly L)) (hB : B * B = MvPolynomial.map (algebraMap K L) f •
      (1 : Matrix n n (Poly L)))
    {c : K} (hc : algebraMap K[X] E X *
      Algebra.trace E L (coord L (ℓ.comp π.toLinearMap) (value (five δ) B)) =
      algebraMap K[X] E (C c)) : c = 0 :=
  no_residue_fields Fields.standard_compatible e π hπ he ℓ b δ hd f hf B hB hc

end
end DoubleOctic.AtInfinity
