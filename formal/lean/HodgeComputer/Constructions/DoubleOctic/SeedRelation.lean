import HodgeComputer.Constructions.DoubleOctic.Movement
import HodgeComputer.Constructions.DoubleOctic.Separation
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus

/-!
# A nonzero rational relation at pole order two

This combines separation of the determinant and the deformation over
a localization of the polynomial ring. The generic-family input consists
of polynomial hypotheses. The conclusion quantifies over actual rational
functions on four variables. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.SeedRelation

open DoubleOctic.CliffordMatrix DoubleOctic.Homotopy DoubleOctic.Movement DoubleOctic.Euler DoubleOctic.Directions
  DoubleOctic.Projection DoubleOctic.Separation DoubleOctic.Parameters ResidueCalculus MvPolynomial
noncomputable section

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {F : Type*} [Field F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

/-- Derivatives on rational functions in the four spatial variables. -/
def dx (K F : Type*) [Field K] [Field F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]
    (i : Fin 4) : Derivation ℤ F F :=
  extendRingDerivation (integerPartial (R := K) i)

@[simp] theorem dx_map (i : Fin 4) (p : Poly K) :
    dx K F i (algebraMap (Poly K) F p) = algebraMap (Poly K) F (partialD K i p) :=
  extendRingDerivation_apply (integerPartial i) p

theorem dx_extended (i : Fin 4) :
    dx K F i = DoubleOctic.LocalCalculus.extend (nonZeroDivisors (Poly K)) F (partialD K i) := by
  apply DFunLike.ext
  intro x
  exact DoubleOctic.LocalCalculus.intertwine (nonZeroDivisors (Poly K)) (RingHom.id F)
    (DoubleOctic.LocalCalculus.extend (nonZeroDivisors (Poly K)) F (partialD K i)) (dx K F i)
    (fun p => (dx_map i p).trans (DoubleOctic.LocalCalculus.extend_map
      (nonZeroDivisors (Poly K)) F (partialD K i) p).symm) x

/-- A common denominator over the base field for inverting the pair (h,b). -/
def Bezout (K : Type u) [Field K] [Algebra K L] (b h : Poly L) : Prop :=
  ∃ (p : Poly K) (_ : p ≠ 0) (a c : Poly L),
    a * h + c * b = MvPolynomial.map (algebraMap K L) p

/-- The tangent current in the smaller rational function field. -/
theorem current [CharZero L] (d : Derivation K L L) (m : L →ₗ[K] K)
    (hm : ∀ x, m (d x) = 0)
    (f : Poly K) (Y : Fin 5 → Poly L) (hy : quad Y = MvPolynomial.map (algebraMap K L) f)
    (hb : Bezout K (Y 1) (Y 3)) :
    ∃ w : Fin 4 → F, (∑ j, dx K F j (w j)) =
      algebraMap (Poly K) F (project m (jac (five (d.restrictScalars ℤ)) Y).det) ∧
      ∑ j, dx K F j (algebraMap (Poly K) F f) * w j = 0 := by
  let : Algebra (Poly K) (Poly L) := (MvPolynomial.map (algebraMap K L)).toAlgebra
  let M := nonZeroDivisors (Poly K)
  let T := Localization (Algebra.algebraMapSubmonoid (Poly L) M)
  let pr : Poly L →ₗ[Poly K] Poly K := {
    toFun := project m
    map_add' := map_add _
    map_smul' := fun p q => by
      rw [RingHom.id_apply, smul_eq_mul, Algebra.smul_def]
      exact project_mul m p q }
  let D := five (d.restrictScalars ℤ)
  have hsp (i : Fin 4) (p : Poly K) :
      D i.castSucc (algebraMap (Poly K) (Poly L) p) =
      algebraMap (Poly K) (Poly L) (partialD K i p) := by
    unfold D
    rw [five_spatial]
    exact pderiv_map
  have hv (p : Poly K) : D (Fin.last 4) (algebraMap (Poly K) (Poly L) p) = 0 := by
    unfold D
    rw [five_last]
    exact vertical_map_zero (d.restrictScalars ℤ) (fun x => d.map_algebraMap x) p
  have hp (i : Fin 4) (a : Poly L) : pr (D i.castSucc a) = partialD K i (pr a) := by
    unfold D
    rw [five_spatial]
    exact project_partial m i a
  have hk (a : Poly L) : pr (D (Fin.last 4) a) = 0 := by
    unfold D
    rw [five_last]
    exact project_vertical _ m hm a
  obtain ⟨p, hp₀, a, c, hac⟩ := hb
  have hden : Denominator M (Y 1) (Y 3) :=
    ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp₀, a, c, hac⟩
  simp only [dx_extended]
  exact descend M T D (partialD K) (five_commute _) hsp hv pr hp hk Y hden f hy

/-- The first rational divergence relation. The output keeps a nonzero
class in the Jacobian quotient. -/
theorem relation [CharZero K] [CharZero L] [Algebra.EssFiniteType K L]
    (hL : Algebra.trdeg K L ≤ 1) (d : Derivation K L L)
    (f : Poly K) (hI : (gradient f).radical = RingHom.ker (zeroEval K (Fin 4)).toRingHom)
    (Y : Fin 5 → Poly L) (hy : quad Y = MvPolynomial.map (algebraMap K L) f)
    (hb : Bezout K (Y 1) (Y 3))
    (hn : (jac (five (d.restrictScalars ℤ)) Y).det ∉
      Ideal.map (MvPolynomial.map (algebraMap K L)) (gradient f)) :
    ∃ (m : L →ₗ[K] K) (w : Fin 4 → F),
      let G := project m (jac (five (d.restrictScalars ℤ)) Y).det
      let H := algebraMap (Poly K) F f
      G ∉ gradient f ∧ ((∑ j, dx K F j (w j)) - (∑ j, dx K F j H * w j) / (2 * H) =
        algebraMap (Poly K) F G / H ^ 2) := by
  obtain ⟨m, hm, hg⟩ := separate hL d f hI Y hy hn
  obtain ⟨T, ht, h⟩ := current (F := F) d m hm f Y hy hb
  refine ⟨m, _, hg, (divide_tangent (dx K F) _ T h 2).trans ?_⟩
  rw [ht]

end
end DoubleOctic.SeedRelation
