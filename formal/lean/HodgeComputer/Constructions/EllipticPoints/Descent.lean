import HodgeComputer.Constructions.EllipticPoints.Statements
import HodgeComputer.Constructions.EllipticPoints.Differentiation
import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace

/-!
# Normalized trace on the elliptic product

We reduce compatibility with differentiation over an arbitrary algebraic
extension to the finite-extension result in `ResidueCalculus`, element by
element. The application is to rational functions in one variable with an
algebraic extension of the coefficient field. This lets one split all poles
over an algebraic closure without choosing a common normal extension.
-/

noncomputable section
namespace EllipticPoints
open RatFunc

/-- The extension need not itself be finite. The simple extension generated
by each element is finite and contains its derivative. -/
theorem algebraicTrace_derivation {F L : Type*} [Field F] [Field L] [CharZero F]
    [CharZero L] [Algebra F L] [Algebra.IsIntegral F L]
    (D : Derivation ℚ F F) (E : Derivation ℚ L L)
    (compatible : ∀ a, E (algebraMap F L a) = algebraMap F L (D a)) (x : L) :
    Algebra.normalizedTrace F L (E x) = D (Algebra.normalizedTrace F L x) := by
  let : Differential F := ⟨D.restrictScalars ℤ⟩
  let : Differential L := ⟨E.restrictScalars ℤ⟩
  let : DifferentialAlgebra F L := ⟨compatible⟩
  let S := IntermediateField.adjoin F ({x} : Set L)
  let : FiniteDimensional F S :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let : Differential S := Differential.differentialFiniteDimensional F S
  let : DifferentialAlgebra F S := Differential.differentialAlgebraFiniteDimensional
  let y : S := IntermediateField.AdjoinSimple.gen F x
  have h : S.val (Differential.deriv y) = E x :=
    Differential.algHom_deriv' S.val S.val.injective y
  calc
    _ = Algebra.normalizedTrace F S (Differential.deriv y) := by
      rw [← h, Algebra.normalizedTrace_map]
    _ = D (Algebra.normalizedTrace F S y) :=
      ResidueCalculus.finiteNormalizedTrace_derivation (D.restrictScalars ℤ)
        Differential.deriv (fun a => deriv_algebraMap a) y
    _ = _ := congrArg D (Algebra.normalizedTrace_map F L S.val y).symm

variable {k K : Type} [Field k] [Field K] [CharZero k] [CharZero K]
  [Algebra k K] [Algebra.IsAlgebraic k K]

omit [CharZero k] [CharZero K] in
/-- Coefficient extension is algebraic also on the rational function field. -/
theorem ratFunc_integral [Algebra (RatFunc k) (RatFunc K)]
    (hC : ∀ a, algebraMap (RatFunc k) (RatFunc K) (C a) = C (algebraMap k K a))
    (hX : algebraMap (RatFunc k) (RatFunc K) X = X) :
    Algebra.IsIntegral (RatFunc k) (RatFunc K) := by
  have hc (a : K) : IsIntegral (RatFunc k) (C a) :=
    IsIntegral.map_of_comp_eq C C (RingHom.ext hC)
      (Algebra.IsAlgebraic.isAlgebraic (R := k) a).isIntegral
  have hx : IsIntegral (RatFunc k) (X : RatFunc K) := hX ▸ isIntegral_algebraMap
  have hp (p : Polynomial K) :
      IsIntegral (RatFunc k) (algebraMap (Polynomial K) (RatFunc K) p) := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => rw [map_add]; exact ihp.add ihq
    | monomial n a => rw [algebraMap_monomial]; exact (hc a).mul (hx.pow n)
  constructor
  intro z
  induction z using RatFunc.induction_on with
  | f p q _ => rw [div_eq_mul_inv]; exact (hp p).mul (hp q).inv

/-- A single linear retraction works simultaneously for all compatible
derivations on the two rational function fields. -/
theorem ratFunc_retraction (ι : RatFunc k →+* RatFunc K)
    (hC : ∀ a, ι (C a) = C (algebraMap k K a)) (hX : ι X = X) :
    ∃ T : RatFunc K →+ RatFunc k, (∀ a, T (ι a) = a) ∧
      (∀ a b, T (ι a * b) = a * T b) ∧
      ∀ (D : Derivation ℚ (RatFunc k) (RatFunc k)) (E : Derivation ℚ (RatFunc K) (RatFunc K)),
        (∀ a, E (ι a) = ι (D a)) → ∀ b, T (E b) = D (T b) := by
  let : Algebra (RatFunc k) (RatFunc K) := ι.toAlgebra
  let : Algebra.IsIntegral (RatFunc k) (RatFunc K) := ratFunc_integral hC hX
  let T := Algebra.normalizedTrace (RatFunc k) (RatFunc K)
  refine ⟨T.toAddMonoidHom, Algebra.normalizedTrace_algebraMap_apply_eq_self _ _, ?_,
    fun D E => algebraicTrace_derivation D E⟩
  intro a b
  change T (algebraMap (RatFunc k) (RatFunc K) a * b) = a * T b
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

section Inclusion
attribute [local instance] Polynomial.algebra

/-- Canonical embedding induced by extension of the coefficients. -/
def includeRat (k K : Type) [Field k] [Field K] [Algebra k K] :
    RatFunc k →+* RatFunc K := algebraMap (RatFunc k) (RatFunc K)

omit [CharZero k] [CharZero K] [Algebra.IsAlgebraic k K] in
theorem includeRat_poly (p : Polynomial k) :
    includeRat k K (algebraMap (Polynomial k) (RatFunc k) p) =
      algebraMap (Polynomial K) (RatFunc K) (p.map (algebraMap k K)) := by
  rw [includeRat, ← IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (RatFunc K)]
  exact IsScalarTower.algebraMap_apply (Polynomial k) (Polynomial K) (RatFunc K) p

omit [CharZero k] [CharZero K] [Algebra.IsAlgebraic k K] in
theorem includeRat_C (a : k) : includeRat k K (C a) = C (algebraMap k K a) := by
  rw [← RatFunc.algebraMap_C, includeRat_poly, Polynomial.map_C, RatFunc.algebraMap_C]

omit [CharZero k] [CharZero K] [Algebra.IsAlgebraic k K] in
theorem includeRat_X : includeRat k K X = X := by
  rw [← RatFunc.algebraMap_X, includeRat_poly, Polynomial.map_X, RatFunc.algebraMap_X]

end Inclusion

/-- Exactness of the even elliptic equation ascends and descends along
every algebraic extension of the coefficient field in characteristic zero. -/
theorem evenExact_iff {I : Type} [Fintype I]
    {d : I → Derivation ℚ k k} {d' : I → Derivation ℚ K K}
    {dx : Derivation ℚ (RatFunc k) (RatFunc k)}
    {dx' : Derivation ℚ (RatFunc K) (RatFunc K)}
    {B : I → Derivation ℚ (RatFunc k) (RatFunc k)}
    {B' : I → Derivation ℚ (RatFunc K) (RatFunc K)}
    (F : Frame d dx B) (F' : Frame d' dx' B')
    (compatible : ∀ i a, d' i (algebraMap k K a) = algebraMap k K (d i a)) (f : k) :
    EvenExact dx B f ↔ EvenExact dx' B' (algebraMap k K f) := by
  let ι := includeRat k K
  have hC : ∀ a, ι (C a) = C (algebraMap k K a) := includeRat_C
  have hX : ι X = X := includeRat_X
  have hdx : ∀ a, dx' (ι a) = ι (dx a) :=
    derivation_intertwines ι dx dx'
      (fun a => by rw [hC, F'.c, F.c, map_zero]) (by rw [hX, F'.x, F.x, map_one])
  have hB (i : I) : ∀ a, B' i (ι a) = ι (B i a) :=
    derivation_intertwines ι (B i) (B' i)
      (fun a => by rw [hC, F'.bc, compatible, F.bc, hC]) (by rw [hX, F'.bx, F.bx, map_zero])
  constructor
  · rintro ⟨h, s, he⟩
    refine ⟨ι h, ι ∘ s, ?_⟩
    simpa only [op, hC, map_add, map_mul, map_pow, map_one, map_ofNat, hX,
      map_sum, Function.comp_apply, hdx, hB] using congrArg ι he
  · rintro ⟨h, s, he⟩
    obtain ⟨T, left, linear, comm⟩ := ratFunc_retraction ι hC hX
    refine ⟨T h, T ∘ s, ?_⟩
    have h₁ : (3 * X^2 : RatFunc K) = ι (3 * X^2) := by rw [map_mul, map_ofNat, map_pow, hX]
    have h₂ : (2 * (X^3 + 1) : RatFunc K) = ι (2 * (X^3 + 1)) := by
      rw [map_mul, map_ofNat, map_add, map_pow, hX, map_one]
    have hb (i : I) (a : RatFunc K) : T (B' i a) = B i (T a) := comm _ _ (hB i) a
    rw [← hC, op, h₁, h₂] at he
    simpa only [left, map_add, linear, comm _ _ hdx, map_sum, hb, Function.comp_apply, op]
      using congrArg T he

end EllipticPoints
