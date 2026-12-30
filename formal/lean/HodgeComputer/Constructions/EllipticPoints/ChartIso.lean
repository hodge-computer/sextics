import HodgeComputer.Constructions.EllipticPoints.IntegralCone

/-!
# The degree-zero localization is the chart algebra

On D₊(a), the dehomogenizing map to R is an isomorphism. This uses
the quotient by the literal sextic equation throughout.
-/

noncomputable section
namespace EllipticPoints.Projective
open EllipticPoints.Affine HomogeneousLocalization

abbrev Part (f : Cone) := HomogeneousLocalization.Away grade f
def coefficient : ℂ →+* grade 0 := algebraMap ℂ (grade 0)
def coeffPart (f : Cone) : ℂ →+* Part f :=
  (fromZeroRingHom grade (Submonoid.powers f)).comp coefficient

instance partAlgebra (f : Cone) : Algebra ℂ (Part f) := (coeffPart f).toAlgebra

def valPart (f : Cone) : Part f →ₐ[ℂ] Localization.Away f where
  toRingHom := algebraMap (Part f) (Localization.Away f)
  commutes' t := by
    change Localization.mk (algebraMap ℂ Cone t) 1 = _
    rw [Localization.mk_one_eq_algebraMap]
    rfl

theorem valPart_inj (f : Cone) : Function.Injective (valPart f) :=
  HomogeneousLocalization.val_injective _

variable {f : Cone} {n d : ℕ}

theorem val_fraction (hf : f ∈ grade d) (s : Cone) (hs : s ∈ grade (n • d)) :
    valPart f (Away.mk grade hf n s hs) =
      algebraMap Cone (Localization.Away f) s * IsLocalization.Away.invSelf f ^ n := by
  change (Away.mk grade hf n s hs).val = _
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  rw [map_pow, mul_assoc, mul_comm (IsLocalization.Away.invSelf f ^ n), ← mul_pow,
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

/-- The six coordinates xⱼ/xᵢ on the i-th patch. -/
def ratio (i j : Fin 6) : Part (c i) :=
  Away.mk grade (c_mem i) 1 (c j) (by simpa only [one_smul] using c_mem j)

theorem val_ratio (i j : Fin 6) :
    valPart (c i) (ratio i j) =
      algebraMap Cone (Localization.Away (c i)) (c j) * IsLocalization.Away.invSelf (c i) := by
  rw [ratio, val_fraction, pow_one]

theorem ratio_self (i : Fin 6) : ratio i i = 1 := by
  apply valPart_inj
  rw [val_ratio, map_one, IsLocalization.Away.mul_invSelf]

theorem equation_ratio (i : Fin 6) : equation (ratio i) = 0 := by
  apply valPart_inj
  let t : Localization.Away (c i) := IsLocalization.Away.invSelf (c i)
  let φ := Forms.away ℂ (c i)
  have h : valPart (c i) ∘ ratio i = t • (φ ∘ c) := by
    funext k
    rw [Function.comp_apply, val_ratio, mul_comm]
    rfl
  have he : valPart (c i) (equation (ratio i)) = equation (valPart (c i) ∘ ratio i) := by
    simp only [equation, Function.comp_apply, map_add, map_sub, map_mul, map_pow, AlgHom.commutes]
  rw [he, h, equation_scale, equation_map, mul_zero, map_zero]

variable (χ : ℂ) (hχ : χ^6 = -1)

theorem dehom_a : dehom χ hχ (c 0) = 1 := dehom_c χ hχ 0

def toChart : Part (c 0) →ₐ[ℂ] R :=
  (Forms.awayLift (dehom χ hχ) (c 0) (by rw [dehom_a]; exact isUnit_one)).comp (valPart (c 0))

theorem toChart_fraction (s : Cone) (hs : s ∈ grade (n • 1)) :
    toChart χ hχ (Away.mk grade (c_mem 0) n s hs) = dehom χ hχ s := by
  let L := Forms.awayLift (dehom χ hχ) (c 0) (by rw [dehom_a]; exact isUnit_one)
  have h (x : Cone) : L (algebraMap Cone (Localization.Away (c 0)) x) = dehom χ hχ x :=
    AlgHom.congr_fun (Forms.awayLift_comp (dehom χ hχ) (c 0) (by rw [dehom_a]; exact isUnit_one)) x
  have h₁ : L (IsLocalization.Away.invSelf (c 0)) = 1 := by
    have e := congrArg L (IsLocalization.Away.mul_invSelf (c 0) (S := Localization.Away (c 0)))
    rw [map_mul, h, dehom_a, one_mul, map_one] at e
    exact e
  change L (valPart _ _) = _
  rw [val_fraction, map_mul, h, map_pow, h₁, one_pow, mul_one]

theorem toChart_ratio (i : Fin 6) : toChart χ hχ (ratio 0 i) = origin χ i := by
  rw [ratio, toChart_fraction, dehom_c]

theorem toChart_injective : Function.Injective (toChart χ hχ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨m,s,hs,rfl⟩ := Away.mk_surjective grade (c_mem 0) y
  rw [toChart_fraction] at hy
  apply valPart_inj
  rw [val_fraction, dehom_faithful χ hχ hs hy, map_zero, zero_mul, map_zero]

theorem toChart_surjective : Function.Surjective (toChart χ hχ) := by
  let g := chartMap χ hχ (ratio_self 0) (equation_ratio 0)
  have h : (toChart χ hχ).comp g = AlgHom.id ℂ R := by
    apply AdjoinRoot.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro i
      change toChart χ hχ (g (y i)) = y i
      rw [show g (y i) = _ from chartMap_y χ hχ (ratio_self 0) (equation_ratio 0) i]
      fin_cases i <;> simp [baseCoord, toChart_ratio, origin, atOne]
    · change toChart χ hχ (g W) = W
      rw [show g W = _ from chartMap_W χ hχ (ratio_self 0) (equation_ratio 0), rescale,
        map_mul, AlgHom.commutes, toChart_ratio]
      change algebraMap ℂ R χ⁻¹ * (algebraMap ℂ R χ * W) = W
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (root_ne hχ), map_one, one_mul]
  exact fun x => ⟨g x, AlgHom.congr_fun h x⟩

def chartIso : Part (c 0) ≃ₐ[ℂ] R := AlgEquiv.ofBijective (toChart χ hχ)
  ⟨toChart_injective χ hχ, toChart_surjective χ hχ⟩

end EllipticPoints.Projective
