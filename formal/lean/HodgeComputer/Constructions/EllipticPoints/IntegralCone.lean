import HodgeComputer.Constructions.EllipticPoints.Dehomogenize

/-!
# Integrality of the whole cone

A homogeneous numerator vanishes at a = 1 only if it vanishes in the
graded ring. Here we crucially use that a is a non-zero-divisor, proved
before assuming integrality. The homogeneous prime test then applies.
-/

noncomputable section
namespace EllipticPoints.Projective
open MvPolynomial EllipticPoints.Affine
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.gradedAlgebra

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem equation_map (φ : Cone →ₐ[ℂ] B) : equation (φ ∘ c) = 0 := by
  have h := congrArg φ equation_zero
  simpa only [equation, map_add, map_sub, map_mul, map_pow, AlgHom.commutes, map_zero,
    Function.comp_apply] using h

theorem eval_q (φ : Cone →ₐ[ℂ] B) : aeval (φ ∘ c) = φ.comp q := by
  ext i
  rw [aeval_X]
  rfl

theorem equation_scale (t : B) (x : Fin 6 → B) :
    equation (t • x) = t^6 * equation x := by
  rw [← eval_F, ← eval_F, eval_scale homogeneous]

/-- Normalization of any point of the cone on the open a ≠ 0. -/
theorem normalize (χ : ℂ) (hχ : χ^6 = -1) (φ : Cone →ₐ[ℂ] B)
    (t : B) (ht : φ (c 0) * t = 1) :
    ∃ ψ : R →ₐ[ℂ] B, ∀ (n : ℕ) (x : Cone), x ∈ grade n →
      ψ (dehom χ hχ x) = t^n * φ x := by
  let z : Fin 6 → B := t • (φ ∘ c)
  have ha : z 0 = 1 := (mul_comm _ _).trans ht
  have he : equation z = 0 := by rw [show z = _ from rfl, equation_scale, equation_map, mul_zero]
  refine ⟨chartMap χ hχ ha he, ?_⟩
  intro n x hx
  obtain ⟨p,hp,rfl⟩ := hx
  change chartMap χ hχ ha he (dehom χ hχ (q p)) = t^n * φ (q p)
  rw [chartMap_dehom, show z = t • (φ ∘ c) from rfl, eval_scale (n := n) hp, eval_q]
  rfl

theorem dehom_faithful (χ : ℂ) (hχ : χ^6 = -1) {n : ℕ} {x : Cone} (hx : x ∈ grade n)
    (hz : dehom χ hχ x = 0) : x = 0 := by
  let φ := Forms.away ℂ (c 0)
  let t : Localization.Away (c 0) := IsLocalization.Away.invSelf (c 0)
  have ht : φ (c 0) * t = 1 := IsLocalization.Away.mul_invSelf _
  have hi : Function.Injective φ := IsLocalization.injective _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_left.mpr c_regular))
  obtain ⟨ψ,hψ⟩ := normalize χ hχ φ t ht
  have e := hψ n x hx
  rw [hz, map_zero] at e
  have hu : IsUnit t := isUnit_of_mul_isUnit_right (ht.symm ▸ isUnit_one)
  exact hi (((hu.pow n).smul_eq_zero.mp (show t^n • φ x = 0 from e.symm)).trans (map_zero φ).symm)

theorem prime_I : I.IsPrime := by
  obtain ⟨χ,hχ⟩ := root_exists
  have hz (p : P) : p ∈ I ↔ q p = 0 := Ideal.Quotient.eq_zero_iff_mem.symm
  apply homogeneous_I.isPrime_of_homogeneous_mem_or_mem
  · intro h
    have he := congrArg (dehom χ hχ) ((hz 1).mp (by rw [h]; trivial))
    rw [map_one, map_one, map_zero] at he
    exact one_ne_zero he
  · rintro x y ⟨m,hx⟩ ⟨n,hy⟩ hxy
    have he := congrArg (dehom χ hχ) ((hz _).mp hxy)
    rw [map_mul, map_mul, map_zero] at he
    rw [hz, hz]
    exact (mul_eq_zero.mp he).imp
      (dehom_faithful χ hχ (n := m) ⟨x,hx,rfl⟩) (dehom_faithful χ hχ (n := n) ⟨y,hy,rfl⟩)

instance coneDomain : IsDomain Cone :=
  letI := prime_I
  Ideal.Quotient.isDomain I

theorem a_ne : c 0 ≠ 0 := by
  intro h
  obtain ⟨χ,hχ⟩ := root_exists
  have he := congrArg (dehom χ hχ) h
  rw [dehom_c, map_zero] at he
  exact one_ne_zero he

theorem v_ne : c 5 ≠ 0 := by
  intro h
  obtain ⟨χ,hχ⟩ := root_exists
  have he := congrArg (dehom χ hχ) h
  rw [dehom_c, map_zero] at he
  exact (mul_ne_zero ((map_ne_zero (algebraMap ℂ R)).mpr (root_ne hχ)) W_ne) he

end EllipticPoints.Projective
