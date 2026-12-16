import HodgeComputer.Constructions.DoubleOctic.ClearDenom
import HodgeComputer.Constructions.DoubleOctic.Removal
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# A line through the target avoiding a prescribed denominator

Choose an endpoint where one coefficient of the common denominator
is nonzero. Interpolate from the target to that endpoint, keeping all
spatial coordinates fixed. The resulting homomorphism intertwines
each spatial derivative and keeps the chosen polynomial nonzero.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Pencil

open MvPolynomial DoubleOctic.Euler DoubleOctic.Grading DoubleOctic.Kernel DoubleOctic.Twist DoubleOctic.OddFrame
  DoubleOctic.Family DoubleOctic.SeedRelation DoubleOctic.Slice DoubleOctic.Seed DoubleOctic.Directions DoubleOctic.Labels
  DoubleOctic.Presentation DoubleOctic.Normal DoubleOctic.Differential DoubleOctic.Line DoubleOctic.ClearDenom
  DoubleOctic.Homotopy ResidueCalculus

open scoped Polynomial
noncomputable section

variable (k : Type) [Field k] [CharZero k]

theorem avoid {D : Poly Params} (h : D ≠ 0) :
    ∃ u : Base → k, MvPolynomial.map (aeval u : Params →ₐ[ℚ] k).toRingHom D ≠ 0 := by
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

omit [CharZero k] in
theorem center {H : Poly k} (hh : Pure octic H) : ∃ t : Base → k, family t = H := by
  let t := Sum.elim (fun a : Label octic => (H - fermat k).coeff a.val)
    (fun _ : Fin 18 => (0 : k))
  refine ⟨t, ?_⟩
  exact (congrArg (fermat k + ·) (assemble_coeff (hh.sub pure_fermat))).trans (add_sub_cancel _ _)

variable {k} (B : Type*) [Field B] [Algebra (Poly k) B] [IsFractionRing (Poly k) B]

def path (t u : Base → k) (i : Base) : B[X] :=
  Polynomial.C (inc (K := k) B (t i)) + Polynomial.X * Polynomial.C (inc (K := k) B (u i - t i))

def coeffs (t u : Base → k) : Params →+* B[X] :=
  eval₂Hom (Polynomial.C.comp ((inc (K := k) B).comp (algebraMap ℚ k))) (path B t u)

def along (t u : Base → k) : Poly Params →+* B[X] :=
  eval₂Hom (coeffs B t u) (fun i => Polynomial.C (algebraMap (Poly k) B (X i)))

variable {B} {t u z : Base → k}

omit [IsFractionRing (Poly k) B] in
theorem evaluation (r : B) (hr : ∀ i, Polynomial.eval r (path B t u i) = inc (K := k) B (z i))
    (P : Poly Params) : Polynomial.eval r (along B t u P) =
      algebraMap (Poly k) B (MvPolynomial.map (aeval z : Params →ₐ[ℚ] k).toRingHom P) := by
  have he : (Polynomial.evalRingHom r).comp (coeffs B t u) =
      (inc (K := k) B).comp (aeval z : Params →ₐ[ℚ] k).toRingHom := by
    apply ringHom_ext
    · intro x
      simp [coeffs]
    · intro i
      simp only [RingHom.comp_apply, coeffs, eval₂Hom_X', AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X]
      exact hr i
  have hp : (Polynomial.evalRingHom r).comp (along B t u) =
      (algebraMap (Poly k) B).comp
        (MvPolynomial.map (aeval z : Params →ₐ[ℚ] k).toRingHom) := by
    apply ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, along, eval₂Hom_C, map_C]
      exact DFunLike.congr_fun he x
    · intro i
      simp [along]
  exact DFunLike.congr_fun hp P

omit [IsFractionRing (Poly k) B] in
theorem start (t u : Base → k) (P : Poly Params) : Polynomial.constantCoeff (along B t u P) =
    algebraMap (Poly k) B (MvPolynomial.map (aeval t : Params →ₐ[ℚ] k).toRingHom P) := by
  rw [Polynomial.constantCoeff_apply, Polynomial.coeff_zero_eq_eval_zero]
  exact evaluation _ (fun i => by simp [path]) _

theorem finish (t : Base → k) {D : Poly Params}
    (h : MvPolynomial.map (aeval u : Params →ₐ[ℚ] k).toRingHom D ≠ 0) : along B t u D ≠ 0 := by
  have he := evaluation (B := B) (t := t) (u := u) (z := u) 1
    (fun i => by simp [path]) D
  intro hz
  rw [hz, Polynomial.eval_zero] at he
  exact h ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp he.symm)

theorem fix (t u : Base → k) (i : Fin 4) (p : Params) :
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

theorem spatial (t u : Base → k) (i : Fin 4) (P : Poly Params) :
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
    [Algebra B[X] L] (t u : Base → k) : Poly Params →+* L :=
  (algebraMap B[X] L).comp (along B t u)

theorem rule (t u : Base → k) (i : Fin 4) (P : Poly Params) :
    DoubleOctic.Line.space B L (dx k B i) (pencil B L t u P) = pencil B L t u (pderiv i P) := by
  exact (extendRingDerivation_apply (P := B[X]) (L := L) (extend (dx k B i))
    (along B t u P)).trans (congrArg (algebraMap B[X] L) (spatial t u i P))

omit [IsFractionRing (Poly k) B] [IsFractionRing B[X] L] in
theorem value (t u : Base → k) (P : Poly Params) :
    At (pencil B L t u P)
      (algebraMap (Poly k) B (MvPolynomial.map (aeval t : Params →ₐ[ℚ] k).toRingHom P)) := by
  rw [← start t u P]
  exact At.polynomial L _

end
end DoubleOctic.Pencil
