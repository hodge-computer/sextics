import HodgeComputer.Constructions.EllipticPoints.SelectedPatch

/-!
# The local equations of a hypersurface section

The degree-zero fraction s/xᵢᵈ is a non-zero-divisor on D₊(xᵢ).
Its invertibility locus in this affine chart is exactly D₊(s) ∩ D₊(xᵢ).
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham MvPolynomial
open scoped nonZeroDivisors

theorem patch_bijective {f : Cone} {n : ℕ} (hf : f ∈ grade n) (hn : 0 < n) :
    Function.Bijective (patchAlg hf hn) :=
  ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway grade f hf hn).hom

theorem nonzero_map {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (ψ : R →ₐ[ℂ] S) (hψ : Function.Bijective ψ) {v : R} (hv : v ∈ R⁰) :
    ψ v ∈ S⁰ := by
  refine mem_nonZeroDivisors_iff_left.mpr ?_
  intro y hy
  obtain ⟨r,rfl⟩ := hψ.2 y
  rw [← map_mul, ← map_zero ψ] at hy
  rw [mem_nonZeroDivisors_iff_left.mp hv _ (hψ.1 hy), map_zero]

theorem nonzero_reflect {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (ψ : R →ₐ[ℂ] S) (hψ : Function.Injective ψ) {v : R} (hv : ψ v ∈ S⁰) :
    v ∈ R⁰ := by
  refine mem_nonZeroDivisors_iff_left.mpr ?_
  intro y hy
  apply hψ
  rw [map_zero]
  exact mem_nonZeroDivisors_iff_left.mp hv _ (by rw [← map_mul, hy, map_zero])

namespace Section
variable (s : Section) (i : Index)

def polynomialAt : Part (c i) := aeval (ratio i) s.poly

theorem polynomialAt_regular : s.polynomialAt i ∈ (Part (c i))⁰ := by
  apply nonzero_reflect (valPart (c i)) (valPart_inj _)
  rw [polynomialAt, ratio_eval i s.poly s.homogeneous, val_fraction]
  refine mul_mem (IsLocalization.nonZeroDivisors_le_comap (.powers (c i))
    (Localization.Away (c i)) (mem_nonZeroDivisors_of_ne_zero s.nonzero)) ?_
  have hu : IsUnit (IsLocalization.Away.invSelf (S := Localization.Away (c i)) (c i)) :=
    isUnit_of_mul_isUnit_right ((IsLocalization.Away.mul_invSelf (S := Localization.Away (c i)) (c i)).symm ▸ isUnit_one)
  exact (hu.pow _).mem_nonZeroDivisors

def localEqn : Sec base (patch (c i)) :=
  patchAlg (c_mem i) (by decide) (s.polynomialAt i)

theorem localEqn_regular : s.localEqn i ∈ (Sec base (patch (c i)))⁰ :=
  nonzero_map _ (patch_bijective _ _) (s.polynomialAt_regular i)

theorem localEqn_res {V : X.Opens} (h : V ≤ patch (c i)) :
    secRes base h (s.localEqn i) = aeval (frame h) s.poly :=
  eval_map (sectionMap (c_mem i) (by decide) h) (ratio i) _

theorem localEqn_glue (j : Index) {V : X.Opens} (hi : V ≤ patch (c i))
    (hj : V ≤ patch (c j)) :
    ∃ u : Sec base V, IsUnit u ∧ secRes base hi (s.localEqn i) = u * secRes base hj (s.localEqn j) := by
  refine ⟨frame hi j ^ s.degree,(frame_unit hi hj).pow _,?_⟩
  rw [localEqn_res, localEqn_res, frame_change hi hj, eval_scale s.homogeneous, Pi.smul_apply, frame_self, smul_eq_mul, mul_one]

theorem polynomialAt_open :
    incl (c_mem i) (by decide) ⁻¹ᵁ s.complement = PrimeSpectrum.basicOpen (s.polynomialAt i) := by
  rw [incl, complement, patch, Proj.awayι_preimage_basicOpen grade
    (c_mem i) (by decide) s.value_mem s.pos]
  exact congrArg PrimeSpectrum.basicOpen (loc_elem s.homogeneous)

theorem localEqn_open :
    X.basicOpen (secToΓ base _ (s.localEqn i)) = patch (c i) ⊓ s.complement := by
  let V := patch (c i)
  let e := Proj.basicOpenIsoSpec grade (c i) (c_mem i) (by decide)
  have he := congrArg (fun W => e.hom ⁻¹ᵁ W) (s.polynomialAt_open i)
  change e.hom ⁻¹ᵁ (e.inv ≫ V.ι) ⁻¹ᵁ s.complement =
    (V.toSpecΓ ≫ Spec.map (Proj.awayToSection grade (c i))) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (s.polynomialAt i) at he
  erw [← Scheme.Hom.comp_preimage, Iso.hom_inv_id_assoc, Scheme.Hom.comp_preimage,
    SpecMap_preimage_basicOpen, Scheme.Opens.toSpecΓ_preimage_basicOpen] at he
  change V.ι ⁻¹ᵁ s.complement = V.ι ⁻¹ᵁ X.basicOpen (secToΓ base _ (s.localEqn i)) at he
  have h := congrArg (fun W => V.ι ''ᵁ W) he
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr (X.basicOpen_le _)] at h
  exact h.symm

end Section
end EllipticPoints.Projective
