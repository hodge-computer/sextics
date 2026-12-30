import HodgeComputer.Constructions.EllipticPoints.PairPrimitive
import HodgeComputer.Constructions.EllipticPoints.SmoothChart
import HodgeComputer.Constructions.EllipticPoints.PoincareLocalization

/-!
# A solution regular after inverting its specified denominator

Étaleness gives a free module of differentials on the cyclic chart. It
follows that an equality in the function field between forms regular
on a chosen principal open already holds on that very open.
-/

noncomputable section
namespace EllipticPoints.Explicit
open CyclicCover.Skew Forms HodgeComputer.CechDeRham EllipticPoints.Affine
open scoped nonZeroDivisors

theorem free_chart : Module.Free U (KaehlerDifferential ℂ U) := by
  let := chart_etale
  exact Module.Free.of_basis (((KaehlerDifferential.mvPolynomialBasis ℂ (Fin 4)).baseChange U).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ Poly U))

theorem toField_forms (p : ℕ) : Function.Injective (deRhamMap toField p) := by
  let := free_chart
  have := isLocalizedModule_deRhamModule ℂ U Cover U⁰ p
  intro x y h
  obtain ⟨s,he⟩ := (IsLocalizedModule.eq_iff_exists U⁰
    (deRhamMapA ℂ U Cover p)).mp h
  exact smul_right_injective (deRhamModule ℂ U p) (nonZeroDivisors.ne_zero s.property) he

theorem principal_forms (s : U) (φ : Localization.Away s →ₐ[ℂ] Cover)
    (h : φ.comp (away ℂ s) = toField) (p : ℕ) : Function.Injective (deRhamMap φ p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,η,he⟩ := Poincare.clear s p x
  change (away ℂ s s)^n • x = deRhamMap (away ℂ s) _ η at he
  have h' := congrArg (deRhamMap φ p) he
  rw [deRhamMap_smul,hx,smul_zero,← LinearMap.comp_apply,← deRhamMap_comp,h] at h'
  have he' := toField_forms p (h'.symm.trans (map_zero _).symm)
  rw [he',map_zero] at he
  exact ((show IsUnit (away ℂ s s) from IsLocalization.Away.algebraMap_isUnit s).pow n).smul_eq_zero.mp he

theorem poly_field (a : Poly) :
    toField (polyMap a) = algebraMap Base Cover (algebraMap Poly Base a) := by
  change toField (j (AdjoinRoot.of J a)) = _
  rw [toField_j,embed,AdjoinRoot.liftAlgHom_of]
  rfl

theorem poly_ne {s : Poly} (hs : s ≠ 0) : polyMap s ≠ 0 := by
  intro h
  have e := poly_field s
  rw [h,map_zero] at e
  exact hs ((IsFractionRing.injective Poly Base) (by
    rw [map_zero]; exact (map_eq_zero _).mp e.symm))

/-- Rational fractions in the base field with a common power of S as denominator. -/
def frac (S : Poly) (m : ℕ) (a : Poly) : Base :=
  algebraMap Poly Base a / (algebraMap Poly Base S)^m

abbrev Principal (S : Poly) := Localization.Away (polyMap S)
def loc (S : Poly) : U →ₐ[ℂ] Principal S := away ℂ (polyMap S)

def regular (S : Poly) (m : ℕ) (a : Poly) : Principal S :=
  loc S (polyMap a) * IsLocalization.Away.invSelf (polyMap S)^m

def genericMap {S : Poly} (hs : S ≠ 0) : Principal S →ₐ[ℂ] Cover :=
  awayLift toField (polyMap S) (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ toField_injective).mpr (poly_ne hs)))

theorem generic_loc {S : Poly} (hs : S ≠ 0) :
    (genericMap hs).comp (loc S) = toField := awayLift_comp _ _ _

theorem generic_local {S : Poly} (hs : S ≠ 0) (a : U) :
    genericMap hs (loc S a) = toField a := AlgHom.congr_fun (generic_loc hs) a

theorem generic_regular {S : Poly} (hs : S ≠ 0) (m : ℕ) (a : Poly) :
    genericMap hs (regular S m a) = algebraMap Base Cover (frac S m a) := by
  have e : loc S (polyMap S) * IsLocalization.Away.invSelf (polyMap S) = 1 :=
    IsLocalization.Away.mul_invSelf _
  have he := congrArg (genericMap hs) e
  rw [map_mul,generic_local,poly_field,map_one] at he
  rw [regular,map_mul,generic_local,poly_field,map_pow,eq_inv_of_mul_eq_one_right he,
    frac,map_div₀,map_pow,div_eq_mul_inv,inv_pow]

def regularPrimitive (χ : ℂ) (S : Poly) (m : ℕ) (a b : Poly) :=
  primitive χ (loc S ∘ coord) (loc S invW) (regular S m a) (regular S m b)

theorem regular_diff (χ : ℂ) {S : Poly} (hs : S ≠ 0) (m : ℕ) (a b : Poly)
    (h : Solves (frac S m a) (frac S m b)) :
    deRhamDiff ℂ (Principal S) 3 (regularPrimitive χ S m a b) =
      deRhamMap (loc S) 4 (form χ) := by
  apply principal_forms (polyMap S) (genericMap hs) (generic_loc hs) 4
  have he : genericMap hs ∘ (loc S ∘ coord) = Change.Skew.x := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,generic_local,toField_coord]
  rw [deRhamMap_diff,regularPrimitive,primitive_map,he,generic_local,toField_invW,
    generic_regular,generic_regular,primitive_generic χ h,← LinearMap.comp_apply,
    ← deRhamMap_comp,generic_loc,toField_form]

theorem regular_vanishing (χ : ℂ) {S : Poly} (hs : S ≠ 0) (m : ℕ) (a b : Poly)
    (h : Solves (frac S m a) (frac S m b)) :
    (deRhamComplexMap (loc S)).mapH 4 (regularClass χ) = 0 :=
  (map_zero_iff (p := 3) (loc S) (form χ) (closed_form χ)).mpr
    ⟨_,regular_diff χ hs m a b h⟩

end EllipticPoints.Explicit
