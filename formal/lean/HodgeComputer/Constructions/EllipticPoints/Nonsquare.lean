import HodgeComputer.Constructions.EllipticPoints.Pencil
import HodgeComputer.Constructions.EllipticPoints.Noncube
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# The square-root step in the marking field

Lemma 2 of Diamond and Burns. At b = 0 the quartic has a simple root at 0.
Hensel lifting embeds its root field into the fraction field of power series.
The specialized constant term of P at this root obstructs squareness.
-/

noncomputable section
namespace EllipticPoints.Nonsquare
open Polynomial IntermediateField
open scoped PowerSeries

variable {F K E : Type} [Field F] [Field K] [Field E]
local notation "𝓞" => PowerSeries F
local notation "L" => FractionRing (PowerSeries F)
local notation "ι" => algebraMap (PowerSeries F) (FractionRing (PowerSeries F))
local notation "red" => PowerSeries.constantCoeff (R := F)

/-- Evaluation in a second field at another root preserves the square relation. -/
private theorem transport [Algebra K E] (Q P : K[X]) (hi : Irreducible Q)
    (r : E) (hr : aeval r Q = 0) (u : K⟮r⟯) (hu : (u : E)^2 = aeval r P)
    (φ : K →+* F) (z : F) (hz : Q.eval₂ φ z = 0) : ∃ v : F, v^2 = P.eval₂ φ z := by
  have halg : IsAlgebraic K r := ⟨Q, hi.ne_zero, hr⟩
  have hmem : (u : E) ∈ K⟮r⟯.toSubalgebra := u.property
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨g, hg⟩ := hmem
  change aeval r g = (u : E) at hg
  have hd : Q ∣ (g^2 - P) := (hi.dvd_iff_aeval_eq_zero hr).mp (by
    rw [map_sub, map_pow, hg, hu, sub_self])
  obtain ⟨q, hq⟩ := hd
  have h := congrArg (eval₂ φ z) hq
  rw [eval₂_sub, eval₂_pow, eval₂_mul, hz, zero_mul] at h
  exact ⟨_, sub_eq_zero.mp h⟩

private theorem residue_obstruction (p : 𝓞) (h : ∀ x : F, x^2 ≠ red p)
    (v : L) : v^2 ≠ ι p := by
  intro hv
  have hi : IsIntegral 𝓞 (v^2) := hv.symm ▸ isIntegral_algebraMap
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (show 0 < 2 by decide) hi
  have he : y^2 = p := by
    apply IsFractionRing.injective 𝓞 L
    rw [map_pow, hy, hv]
  exact h (red y) (by rw [← map_pow, he])

private theorem expansion_exists :
    ∃ φ : RatFunc F →+* L, φ RatFunc.X = ι PowerSeries.X ∧
      ∀ x : F, φ (RatFunc.C x) = ι (PowerSeries.C x) := by
  let g := (ι).comp Polynomial.coeToPowerSeries.ringHom
  have hg : Function.Injective g :=
    (IsFractionRing.injective 𝓞 L).comp (Polynomial.coe_injective F)
  refine ⟨IsFractionRing.lift hg, ?_, ?_⟩
  · rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
    simp [g]
  · intro x
    rw [← RatFunc.algebraMap_C, IsFractionRing.lift_algebraMap]
    simp [g]

private theorem hensel_quartic (a b c d : 𝓞) (hc : red c ≠ 0) (hd : red d = 0) :
    ∃ r : 𝓞, red r = 0 ∧ r^4 + a*r^3 + b*r^2 + c*r + d = 0 := by
  let f := X^4 + C a * X^3 + C b * X^2 + C c * X + C d
  have hm : f.Monic := by unfold f; monicity!
  let I : Ideal 𝓞 := Ideal.span {PowerSeries.X}
  have h0 : f.eval 0 ∈ I := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [f, hd]
  have h1 : IsUnit (Ideal.Quotient.mk I (f.derivative.eval 0)) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simpa [f, derivative_mul, derivative_X_pow] using hc
  obtain ⟨r, h, hred⟩ := HenselianRing.is_henselian f hm _ h0 h1
  rw [sub_zero, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hred
  exact ⟨r, hred, by simpa [IsRoot, f] using h⟩

variable [CharZero F]

/-- The specialization is a simple root as soon as the leading and linear
coefficients are units and the constant coefficient vanishes modulo b. -/
private theorem lift_zero (A B H D : 𝓞)
    (ha : red A ≠ 0) (hb : red B = 0) (hh : red H = 0) (hd : red D ≠ 0) :
    ∃ z : 𝓞, red z = 0 ∧
      3 * A^2 * z^4 + 4 * A * B * z^3 + 6 * A * H * z^2 + 12 * A * D * z +
        4 * B * D - H^2 = 0 := by
  let j := 3 * A^2
  have hj : red j ≠ 0 := by simp [j, ha, map_ofNat]
  have hu := PowerSeries.mul_inv_cancel j hj
  have hc : red (j⁻¹ * (12 * A * D)) ≠ 0 := by
    simp [PowerSeries.constantCoeff_inv, hj, ha, hd, map_ofNat]
  have h0 : red (j⁻¹ * (4 * B * D - H^2)) = 0 := by simp [hb, hh]
  obtain ⟨z, hz, he⟩ := hensel_quartic (j⁻¹ * (4 * A * B)) (j⁻¹ * (6 * A * H)) _ _ hc h0
  refine ⟨z, hz, ?_⟩
  change j * z^4 + _ + _ + _ + _ - _ = 0
  linear_combination j * he - (4 * A * B * z^3 + 6 * A * H * z^2 + 12 * A * D * z +
    4 * B * D - H^2) * hu

private theorem via_expansion [Algebra K E] (φ : K →+* L)
    (P : Cubic K) (A B H D : 𝓞)
    (ha : red A ≠ 0) (hb : red B = 0) (hh : red H = 0) (hd : ∀ x : F, x^2 ≠ red D)
    (ha' : φ P.a = ι A) (hb' : φ P.b = ι B) (hh' : φ P.c = ι H) (hd' : φ P.d = ι D)
    (hi : Irreducible (Pencil.Q P)) (r : E) (hr : aeval r (Pencil.Q P) = 0)
    (u : K⟮r⟯) : (u : E)^2 ≠ aeval r P.toPoly := by
  intro hu
  have hd₀ : red D ≠ 0 := fun he ↦ hd 0 (by simp [he])
  obtain ⟨z, hz, he⟩ := lift_zero A B H D ha hb hh hd₀
  have hq : (Pencil.Q P).eval₂ φ (ι z) = 0 := by
    rw [Pencil.quartic, eval₂_eq_eval_map]
    simpa only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, eval_sub, eval_add, eval_mul,
      eval_pow, eval_C, eval_X, eval_ofNat, ha', hb', hh', hd', map_sub, map_add, map_mul,
      map_pow, map_ofNat, map_zero] using congrArg ι he
  obtain ⟨v, hv⟩ := transport _ _ hi r hr u hu φ (ι z) hq
  apply residue_obstruction (A * z^3 + B * z^2 + H * z + D) (fun x ↦ by simpa [hz] using hd x) v
  simpa only [Cubic.toPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, ha', hb',
    hh', hd', map_add, map_mul, map_pow] using hv

/-- The root field of the irreducible marking quartic cannot contain the
square root of P(r). The parameter b is the uniformizer in the target
rational-function field. -/
theorem nonsquare [CharZero K] [Algebra K E] (e : K →+* RatFunc F)
    (b c l : K) (c₀ l₀ : F) (hb : e b = RatFunc.X) (hc : e c = RatFunc.C c₀)
    (hl : e l = RatFunc.C l₀) (hA : 1 + c₀ ^ 6 ≠ 0) (hD : ∀ x : F, x ^ 2 ≠ 1 + l₀ ^ 6)
    (hi : Irreducible (Pencil.Q (Pencil.pencil b c l))) (r : E)
    (hr : aeval r (Pencil.Q (Pencil.pencil b c l)) = 0) (u : K⟮r⟯) :
    (u : E)^2 ≠ aeval r (Pencil.pencil b c l).toPoly := by
  obtain ⟨φ, hx, hconst⟩ := expansion_exists (F := F)
  let a := PowerSeries.X (R := F)
  let c' := PowerSeries.C c₀
  let l' := PowerSeries.C l₀
  refine via_expansion (φ.comp e) _ (1 + a^6 + c'^6) (a*l'*(1 + a^2*c'))
    (a*l'*(1-l'^2)*PowerSeries.C (7 : F)⁻¹) (1 + l'^6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hi r hr u
  · simpa [a, c'] using hA
  · simp [a]
  · simp [a]
  · simpa [l'] using hD
  all_goals
    simp only [Pencil.pencil, RingHom.comp_apply, div_eq_mul_inv, map_add, map_mul, map_pow,
      map_sub, map_one, map_inv₀, map_ofNat, hb, hc, hl, hx, hconst, a, c', l']
  rw [← hconst (7 : F)⁻¹, map_inv₀ RatFunc.C, map_inv₀ φ, map_ofNat, map_ofNat]

/-- With z = λ⁻¹ the square class of 1 + λ⁶ is represented by the squarefree
polynomial z⁶ + 1. -/
theorem nonsquare_inv (u : RatFunc F) : u^2 ≠ 1 + ((RatFunc.X : RatFunc F)⁻¹)^6 := by
  let f : F[X] := X^6 - C (-1)
  have hs : f.Separable :=
    (X_pow_sub_C_separable_iff (by decide : 0 < 6) (show (-1 : F) ≠ 0 by norm_num)).mpr
      (by norm_num)
  have hd : 0 < f.natDegree := by rw [natDegree_X_pow_sub_C]; decide
  intro he
  apply Noncube.no_power hs.squarefree hd (by decide : 1 < 2) (u * RatFunc.X^3)
  rw [mul_pow, he]
  simp only [f, map_sub, map_pow, RatFunc.algebraMap_X, map_neg, map_one]
  have hx := RatFunc.X_ne_zero (K := F)
  field_simp
  ring

end EllipticPoints.Nonsquare
