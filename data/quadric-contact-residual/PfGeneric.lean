import Proposal.PfLocalPrimitive
import Proposal.PfChartPrimitive
import Proposal.PfOrbit
import Proposal.QcrSymbols

/-!
# Scalar extension of the detected relation

A retraction of the coefficient vector spaces detects membership in the
original gradient ideal. The rational primitive extends by the spatial
chain rule, since the coefficient map has no spatial dependence.

Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation
open MvPolynomial DoubleOctic.Projection DoubleOctic.LocalCalculus
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra

variable {K L : Type} [Field K] [Field L] {f g : Poly K}

private theorem gradient_reflect [Algebra K L]
    (h : MvPolynomial.map (algebraMap K L) g ∈ gradient (MvPolynomial.map (algebraMap K L) f)) :
    g ∈ gradient f := by
  obtain ⟨m, hm⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  have rev : project m (MvPolynomial.map (algebraMap K L) g) = g := by
    ext a
    rw [project_coeff, coeff_map, show algebraMap K L (g.coeff a) = g.coeff a • (1 : L) by
      rw [Algebra.smul_def, mul_one], map_smul, hm, smul_eq_mul, mul_one]
  refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i => project m (c i), ?_⟩
  rw [← rev, ← hc, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pderiv_map, mul_comm (c i), project_mul m, mul_comm]

private theorem change_exact (φ : K →+* L) (hg : Exact f g) :
    Exact (MvPolynomial.map φ f) (MvPolynomial.map φ g) := by
  let ι := algebraMap (Poly K) (RatFunc K)
  let κ := algebraMap (Poly L) (RatFunc L)
  have hinj : Function.Injective (κ.comp (MvPolynomial.map φ)) :=
    (IsFractionRing.injective _ _).comp (MvPolynomial.map_injective φ φ.injective)
  let Φ : RatFunc K →+* RatFunc L := IsFractionRing.lift hinj
  have hΦ (p : Poly K) : Φ (ι p) = κ (MvPolynomial.map φ p) :=
    IsFractionRing.lift_algebraMap hinj p
  have hd (i : Fin 6) (x : RatFunc K) : spatial L (RatFunc L) i (Φ x) =
      Φ (spatial K (RatFunc K) i x) := by
    apply intertwine (nonZeroDivisors (Poly K))
    intro p
    rw [spatial_poly, hΦ p, hΦ (pderiv i p), spatial_poly, pderiv_map]
  obtain ⟨w, hw⟩ := hg
  refine ⟨Φ ∘ w, ?_⟩
  simp only [Function.comp_apply, hd, ← map_sum, hw, map_div₀, map_pow]
  rw [hΦ g, hΦ f]

theorem Relation.map (φ : K →+* L) (hg : Relation f g) :
    Relation (MvPolynomial.map φ f) (MvPolynomial.map φ g) := by
  obtain ⟨hn, hw, h0, h1, he⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, change_exact φ he⟩
  · let : Algebra K L := φ.toAlgebra
    exact fun h => hn (gradient_reflect (L := L) h)
  · intro e h
    rw [coeff_map] at h
    exact hw (fun hh => h ((congrArg φ hh).trans (map_zero φ)))
  · rw [← map_rename, h0]
  · rw [← map_rename, h1]

end
end PfaffianCurrent.Separation

/-!
## Transport to the orbit-coordinate generic sextic

The inverse integer change of the quadratic-generator coordinates
embeds the fraction field of the forty output parameters over the
rationals into the generic complex orbit field.
-/

namespace PfaffianCurrent.Separation.Presentation
open MvPolynomial QcrMonomials QcrSymbols DoubleOctic.Differential
noncomputable section

abbrev Ground := FractionRing (MvPolynomial (Fin 40) ℚ)

private def toSeed : ParamPoly →+* ParamPoly :=
  MvPolynomial.eval₂Hom C (seedCoordinates X)

private theorem seed_X (i : Fin 40) : toSeed (X i) = seedCoordinates X i := by
  unfold toSeed
  exact MvPolynomial.eval₂_X _ _ _

private theorem seed_inj : Function.Injective toSeed := by
  let rev : ParamPoly →+* ParamPoly := MvPolynomial.eval₂Hom C (orbitCoordinates X)
  have h : rev.comp toSeed = RingHom.id ParamPoly := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [rev, toSeed]
    · intro i
      have hf : rev ∘ X = orbitCoordinates X := by
        funext j
        exact MvPolynomial.eval₂_X _ _ _
      rw [RingHom.comp_apply, seed_X, ← Function.comp_apply (f := rev),
        map_seed, hf, seed_orbit, RingHom.id_apply]
  exact (show Function.LeftInverse rev toSeed from fun a => DFunLike.congr_fun h a).injective

private def orbitEmbedding : Ground →+* GenericField :=
  IsFractionRing.lift (g := (algebraMap ParamPoly GenericField).comp
    (toSeed.comp (MvPolynomial.map (algebraMap ℚ ℂ))))
    ((IsFractionRing.injective _ _).comp (seed_inj.comp
      (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective)))

private theorem orbit_X (i : Fin 40) :
    orbitEmbedding (variableAt Ground i) =
      algebraMap ParamPoly GenericField (seedCoordinates X i) := by
  rw [orbitEmbedding, variableAt, IsFractionRing.lift_algebraMap,
    RingHom.comp_apply, RingHom.comp_apply, map_X, seed_X]

theorem orbit_equation : MvPolynomial.map orbitEmbedding (generic Ground) = genericF := by
  have he : orbitEmbedding ∘ variableAt Ground =
      algebraMap ParamPoly GenericField ∘ seedCoordinates X := funext orbit_X
  rw [generic, map_family, he, map_seed, family_seed, genericF, universalF]
  simp only [map_sum, map_mul, map_C, orbitPoly_map, Function.comp_apply]

theorem generic_relation (h : ∃ g : Poly Ground, Relation (generic Ground) g) :
    ∃ g : GenericSpatialPoly, Relation genericF g := by
  obtain ⟨g, hg⟩ := h
  rw [← orbit_equation]
  exact ⟨_, hg.map orbitEmbedding⟩

end
end PfaffianCurrent.Separation.Presentation
