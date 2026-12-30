import HodgeComputer.Constructions.EllipticPoints.TracePoles

/-!
# Pole-preserving descent and elimination

The first-order trace identity and the two bracket computations of
Lemma 1 are used with their actual output vectors. The denominator
may gain powers, but no irreducible factor outside GS appears.
-/

noncomputable section
namespace EllipticPoints.Explicit
open EllipticPoints.Affine CyclicCover CyclicCover.Skew Change.Skew ResidueCalculus

theorem pair_from_twists (S : Poly) (hs : S ≠ 0) (a : Fin 4 → Base)
    (hr : ∀ i, Allowed (g*S) (a i))
    (ha : ∑ i, twist G (deriv i) (a i) = 5/6 * z 2^3 / G) :
    ∃ m : ℕ, ∃ a b : Poly, Solves (frac (g*S) m a) (frac (g*S) m b) := by
  have h := CyclicCover.recover deriv (z 0) (z 2) G G_ne commute
    (by simp [deriv_z]) (by simp [deriv_z]) (by simp [deriv_z])
    (by simp [deriv_z]) (by simp [deriv_z]) a ha
  have hp := (hr 2).sub ((Allowed.coord _ 0).mul (hr 1))
  have hq := (hr 3).sub ((Allowed.coord _ 2).mul (hr 1))
  have hu := ((hr 0).add hp.contact_twist).add hq.contact_twist.contact_twist
  have hv := (((hr 1).sub (hp.coordinate_twist 0)).sub
    (hq.contact_twist.coordinate_twist 0)).sub (hq.coordinate_twist 2)
  obtain ⟨m,b,c,hb,hc⟩ := Allowed.joint (mul_ne_zero g_ne hs) hu hv
  refine ⟨m,b,c,?_⟩
  rw [← hb,← hc]
  exact h

theorem normalized_twists (v : Fin 4 → Cover)
    (hv : ∑ i, δ i (v i) = phi (x 2) w) :
    ∑ i, twist G (deriv i) (Algebra.normalizedTrace Base Cover (w^5 * v i)) =
      5/6 * z 2^3 / G := by
  have he : ∑ i, twist (w^6) (δ i) (w^5 * v i) = 5/6 * x 2^3 / (w^6) := by
    simp only [untwist _ _ _ w_ne, ← Finset.mul_sum,hv,phi]
    field_simp [w_ne]
  rw [w_pow] at he
  apply finiteNormalizedTrace_firstOrder deriv δ
    (fun i => extendFiniteDerivation_apply (deriv i))
    (fun i => -(5/6 * (deriv i G / G))) (5/6 * z 2^3 / G) (fun i => w^5 * v i)
  simpa only [twist_apply,δ,extendFiniteDerivation_apply,x,map_div₀,map_mul,map_pow,
    map_ofNat,map_neg] using he

variable {S : Poly} (hs : S ≠ 0)

/-- The coefficients of a regular primitive, viewed in the function
field, have a divergence expression with a controlled denominator. -/
theorem descended_pair (v : Fin 4 → Principal S)
    (hv : ∑ i, δ i (genericMap hs (v i)) = phi (x 2) w) :
    ∃ m : ℕ, ∃ a b : Poly, Solves (frac (g*S) m a) (frac (g*S) m b) := by
  apply pair_from_twists S hs _ _ (normalized_twists (genericMap hs ∘ v) hv)
  intro i
  have h := trace_allowed hs ((loc S (j W))^5 * v i)
  rw [map_mul,map_pow,generic_local,toField_j,embed_W] at h
  exact h

end EllipticPoints.Explicit
