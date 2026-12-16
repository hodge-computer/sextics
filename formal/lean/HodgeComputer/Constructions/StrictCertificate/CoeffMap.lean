import HodgeComputer.Constructions.StrictCertificate.StrictData

/-!
# Change of coefficient ring

The two strict identities, homogeneity and constancy in the chosen
direction are polynomial conditions on the coefficients. We keep
nonvanishing separate so that it can be enforced by adjoining one inverse.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.CoeffMap

open MvPolynomial HodgeTestbed StrictCertificate.Axis

abbrev Poly (B : Type*) [CommRing B] := MvPolynomial I B

variable (B : Type*) [CommRing B] [Algebra ℚ B]

def extend : P ℚ →+* Poly B := MvPolynomial.map (algebraMap ℚ B)

theorem injective [Nontrivial B] : Function.Injective (extend B) :=
  MvPolynomial.map_injective _ (algebraMap ℚ B).injective

variable {B} {S : Type*} [CommRing S] [Algebra ℚ S] (f : B →ₐ[ℚ] S)

abbrev lift := MvPolynomial.map (σ := I) f.toRingHom

theorem trans (p : P ℚ) : lift f (extend B p) = extend S p := by
  rw [lift, extend, MvPolynomial.map_map, show f.toRingHom.comp (algebraMap ℚ B) =
    algebraMap ℚ S from RingHom.ext f.commutes]
  rfl

theorem direction (p : Poly B) (N : I → Poly B) :
    lift f (directional p N) = directional (lift f p) (fun i => lift f (N i)) := by
  simp only [directional, lift, map_sum, map_mul, pderiv_map]

theorem div (D : Poly B) (N : I → Poly B) :
    lift f (divergenceNumerator D N) =
      divergenceNumerator (lift f D) (fun i => lift f (N i)) := by
  simp only [divergenceNumerator, map_sub, map_mul, direction]
  simp only [divergence, lift, pderiv_map, map_sum]

structure System (F A : P ℚ) (j : ℕ) (D : Poly B) (N : I → Poly B) : Prop where
  fixed : pderiv 0 D + pderiv 1 D = 0
  den : D.IsHomogeneous j
  num : ∀ i, (N i).IsHomogeneous (j+1)
  normal : directional (extend B F) N = extend B A * D
  divergence : divergenceNumerator D N = 0

variable {F A : P ℚ} {D : Poly B} {N : I → Poly B} {j : ℕ}

theorem System.push (h : System F A j D N) :
    System F A j (lift f D) (fun i => lift f (N i)) where
  fixed := by
    have ht := congrArg (lift f) h.fixed
    simpa only [lift, map_add, pderiv_map, map_zero] using ht
  den := h.den.map _
  num i := (h.num i).map _
  normal := by
    have ht := congrArg (lift f) h.normal
    rwa [direction, trans, map_mul, trans] at ht
  divergence := by
    have ht := congrArg (lift f) h.divergence
    rwa [div, map_zero] at ht

theorem reflect (hf : Function.Injective f) {p : Poly B}
    (hp : (lift f p).IsHomogeneous j) : p.IsHomogeneous j := by
  intro a ha
  apply hp
  rw [lift, coeff_map]
  exact (map_ne_zero_iff f.toRingHom hf).mpr ha

theorem pull (hf : Function.Injective f)
    (h : System F A j (lift f D) (fun i => lift f (N i))) :
    System F A j D N := by
  have hi : Function.Injective (lift f) := MvPolynomial.map_injective _ hf
  refine ⟨hi ?_, reflect f hf h.den, fun i => reflect f hf (h.num i), hi ?_, hi ?_⟩
  · simpa only [lift, map_add, pderiv_map, map_zero] using h.fixed
  · rw [direction, trans, map_mul, trans, h.normal]
  · rw [div, h.divergence, map_zero]

theorem solution {K : Type*} [Field K] [Algebra ℚ K] {E : P K} {R : I → P K}
    (h : System F A j E R) (hne : E ≠ 0) :
    StrictCertificate.Strict.Solution (extend K F) (extend K A) :=
  ⟨j, E, R, ⟨hne, h.fixed⟩, h.den, h.num, h.normal, h.divergence⟩

end StrictCertificate.CoeffMap
end
