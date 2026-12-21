import Proposal.PowerAssembly
import Proposal.PowerDetect
import Proposal.PowerProjection
import Proposal.PowerSeed
import Proposal.PowerTable
import Proposal.PowerWeight

/-!
# A nonzero exact symbol at pole four

The coefficient field of the universal sextic embeds into the field of
contact parameters. Its last two coordinates are vertical. The resulting
Cartier obstruction applies to a coordinate that separates the projected
Jacobian from the gradient ideal.
-/

namespace Power.Contact
open MvPolynomial Power.Family Power.Labels Power.Eight Power.Place Power.Twist
  DoubleOctic.Directions DoubleOctic.Differential
noncomputable section

theorem map_params {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Params R) (i : Base) : f (params v i) = params (f ∘ v) i := by
  have hc : (MvPolynomial.map (σ := Fin 3) f) ∘ C ∘ v = C ∘ (f ∘ v) := by
    funext j
    simp
  rcases i with a | b | u
  · rw [params, ← coeff_map, A, map_sub, map_first, hc, params, A]
    simp
  · rw [params, ← coeff_map, B, map_sub, map_second, hc, params, B]
    simp
  · rfl

namespace Directions
attribute [local instance] Power.Hasse.series_char
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable (w : Directions) (L : Type) [Field L] [CharZero L]
  [Algebra (MvPolynomial Axis ℚ) L] [IsFractionRing (MvPolynomial Axis ℚ) L]
  {K : Type} [Field K] [CharZero K] [Algebra (MvPolynomial Base ℚ) K]
  [IsFractionRing (MvPolynomial Base ℚ) K] [Algebra K L]

omit [CharZero K] [IsFractionRing (MvPolynomial Base ℚ) K]
    [IsFractionRing (MvPolynomial Axis ℚ) L] in
theorem mapped (he : ∀ p, algebraMap K L (algebraMap (MvPolynomial Base ℚ) K p) =
    aeval (w.base L) p) :
    polynomial (w.fieldPoint L) = MvPolynomial.map (algebraMap K L) (universalForm K) := by
  have h (j : Base) : algebraMap K L (variableAt K j) = w.base L j :=
    (he (X j)).trans (aeval_X _ _)
  rw [← family_params, universalForm, family_map]
  apply congrArg family
  funext j
  rw [Function.comp_apply, map_mul, map_ofNat, h, base, coord, mul_div_cancel₀ _ (by norm_num)]
  exact (map_params (localAt Axis L).subtype (w.sectionAt L) j).symm

theorem seed {F : Type} [Field F] [CharZero F] [Algebra (Power.Grading.Poly K) F]
    [IsFractionRing (Power.Grading.Poly K) F]
    (he : ∀ p, algebraMap K L (algebraMap (MvPolynomial Base ℚ) K p) = aeval (w.base L) p)
    (h0 : (Power.Sample.jacobian Power.Sample.Y Power.Sample.V Power.Sample.W).det.coeff
      Cartier.mark ≠ 0) : Seed K F := by
  have hfixed (i : Fin 2) := DoubleOctic.Seed.fixed (K := K) (x := w.base L) (w.axisD L i) (w.fixed_base L i) he
  let D (i : Fin 2) := DoubleOctic.Seed.relative (K := K) (w.axisD L i) (hfixed i)
  have hf (i : Fin 2) : vertical (w.axisD L i) (polynomial (w.fieldPoint L)) = 0 := by
    rw [w.mapped L he]
    exact vertical_map_zero _ (hfixed i) _
  have hm := w.mapped L he
  have dr (i : Fin 2) : (D i).restrictScalars ℤ = w.axisD L i := by
    apply DFunLike.ext
    intro x
    rfl
  have da (i : Fin 2) (x : L) : D i x = w.axisD L i x := rfl
  refine powerSeed (K := K) (L := L) (F := F) (S := Series) (surface L (K := K)) (D 0) (D 1)
    ?_ (localAt Axis L) (w.special L)
    (universalForm K) (presentation (w.fieldPoint L)) ((equation _).trans hm)
    (cuts _ (w.quad_nonzero L)) (pure_universalForm (L := K)) (w.initial L) ?_
    ?_ (polynomial (w.sectionAt L)) ?_ ?_ ?_
  · intro x
    simp only [da]
    exact (w.chart L).commute (.inr 0) (.inr 1) x
  · rw [dr, dr]
    exact w.ground L
  · rw [w.ground L]
    exact weight (w.fieldPoint L) (w.axisD L 0) (w.axisD L 1)
  · rw [map_polynomial]
    exact hm
  · exact w.diagonal L hf
  · intro u hu a b
    rw [da, da]
    rw [show Finsupp.equivFunOnFinite.symm ![4,1,4,1,4,4] = Cartier.mark from rfl] at hu
    exact w.obstruction L hf h0 u hu a b

end Directions

def chartData : Directions := ⟨vec, table, vec_t, vec_k⟩

theorem universal_of_value
    (h0 : (Power.Sample.jacobian Power.Sample.Y Power.Sample.V Power.Sample.W).det.coeff
      Cartier.mark ≠ 0) : SeedInput := by
  intro K F _ _ _ _ _ _ _ _
  let L := FractionRing (MvPolynomial Axis ℚ)
  have ht := algebraicIndependent_iff_injective_aeval.mp (chartData.independent_base L)
  let i : K →ₐ[ℚ] L := IsFractionRing.liftAlgHom ht
  let : Algebra K L := i.toRingHom.toAlgebra
  have he (p : MvPolynomial Base ℚ) :
      algebraMap K L (algebraMap (MvPolynomial Base ℚ) K p) = aeval (chartData.base L) p :=
    IsFractionRing.lift_algebraMap ht p
  exact chartData.seed L he h0

end
end Power.Contact
