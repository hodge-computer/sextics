import HodgeComputer.Constructions.EllipticPoints.PrescribedPoles
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Trace descent on the open GS ≠ 0

Multiplying a function regular with wS inverted by a suitable power of
GS clears all denominators upstairs. The resulting element is integral
over the polynomial ring, so its trace belongs to the polynomial ring.
-/

noncomputable section
namespace EllipticPoints.Explicit
open EllipticPoints.Affine CyclicCover.Skew Forms Polynomial

theorem trace_poly (b : R) :
    ∃ a : Poly, σ a = Algebra.trace Base Cover (embed b) := by
  let ψ : R →ₐ[Poly] Cover :=
    { toRingHom := embed.toRingHom
      commutes' x := by
        change embed (AdjoinRoot.of J x) = algebraMap Poly Cover x
        rw [embed,AdjoinRoot.liftAlgHom_of,IsScalarTower.algebraMap_apply Poly Base Cover]
        rfl }
  let : Module.Finite Poly R :=
    (AdjoinRoot.powerBasis' (show J.Monic from monic_X_pow_sub_C g (by decide))).finite
  have hi : IsIntegral Poly (embed b) := (IsIntegral.of_finite Poly b).map ψ
  exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := Base) hi)

theorem normalized_poly (b : R) :
    ∃ a : Poly, σ a = Algebra.normalizedTrace Base Cover (embed b) := by
  obtain ⟨a,ha⟩ := trace_poly b
  refine ⟨algebraMap ℂ Poly (6:ℂ)⁻¹ * a,?_⟩
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional,degree_six,LinearMap.smul_apply,
    Nat.cast_ofNat,smul_eq_mul,← ha,map_mul]
  congr 1
  rw [show σ (algebraMap ℂ Poly (6:ℂ)⁻¹) = algebraMap ℂ Base (6:ℂ)⁻¹ from
    (IsScalarTower.algebraMap_apply ℂ Poly Base _).symm, map_inv₀,map_ofNat]

theorem embed_of (a : Poly) : embed (AdjoinRoot.of J a) = algebraMap Base Cover (σ a) := by
  rw [embed,AdjoinRoot.liftAlgHom_of]
  rfl

theorem clear_both {S : Poly} (hs : S ≠ 0) (t : Principal S) :
    ∃ n : ℕ, ∃ b : R,
      algebraMap Base Cover (σ (g*S)^n) * genericMap hs t = embed b := by
  obtain ⟨l,u,hu⟩ := IsLocalization.Away.surj (polyMap S) t
  change t * (loc S (polyMap S))^l = loc S u at hu
  obtain ⟨m,b,hb⟩ := IsLocalization.Away.surj W u
  change u * (j W)^m = j b at hb
  have hu' := congrArg (genericMap hs) hu
  rw [map_mul,map_pow,generic_local,poly_field,generic_local] at hu'
  have hb' := congrArg toField hb
  rw [map_mul,map_pow,toField_j,toField_j,embed_W] at hb'
  let s := AdjoinRoot.of J S
  refine ⟨m+l,b * ((W^5 * s)^m * (W^6)^l),?_⟩
  have he : algebraMap Base Cover (σ (g*S)) = w^6 * embed s := by
    rw [map_mul,show σ g = G from g_eq,map_mul,← w_pow,embed_of]
  have h : genericMap hs t * (embed s)^l * w^m = embed b := by
    rw [embed_of,hu',hb']
  rw [map_pow,he,map_mul,← h,map_mul,map_pow,map_mul,map_pow,map_pow,map_pow,embed_W,
    pow_add,mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,
    show 6*m = m + 5*m from by omega,pow_add]
  ring

theorem trace_allowed {S : Poly} (hs : S ≠ 0) (t : Principal S) :
    Allowed (g*S) (Algebra.normalizedTrace Base Cover (genericMap hs t)) := by
  obtain ⟨n,b,hb⟩ := clear_both hs t
  obtain ⟨a,ha⟩ := normalized_poly b
  refine ⟨n,a,?_⟩
  rw [ha,← hb,← Algebra.smul_def,map_smul,smul_eq_mul]

end EllipticPoints.Explicit
