import HodgeComputer.Constructions.EllipticPoints.ChartRing
import HodgeComputer.Constructions.EllipticPoints.Spread

/-!
# The dense affine open w ≠ 0

Localizing the affine equation at w gives a domain with the same
fraction field. Every restriction in the proof comes from algebra maps.
-/

noncomputable section
namespace EllipticPoints.Affine
open CyclicCover.Skew Change.Skew Forms

instance domain : IsDomain R := embed_injective.isDomain _

theorem W_ne : W ≠ 0 := by
  intro h
  exact w_ne (embed_W.symm.trans (by rw [h, map_zero]))

theorem W_six : W^6 = AdjoinRoot.of J g := by
  apply embed_injective
  rw [map_pow, embed_W, w_pow, embed, AdjoinRoot.liftAlgHom_of, ← g_eq]
  rfl

/-- Any subfield of the cyclic function field containing the coordinate
ring must be the entire field. -/
theorem generates (S : Subfield Cover) (h : ∀ a, embed a ∈ S) (z : Cover) : z ∈ S := by
  have hP (p : Poly) : algebraMap Base Cover (algebraMap Poly Base p) ∈ S := by
    have he := h (AdjoinRoot.of J p)
    rw [embed, AdjoinRoot.liftAlgHom_of] at he
    exact he
  have hb (b : Base) : algebraMap Base Cover b ∈ S := by
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective Poly b
    rw [map_div₀]
    exact S.div_mem (hP p) (hP q)
  obtain ⟨z,hz⟩ := z
  induction hz using IntermediateField.adjoin_induction with
  | mem a ha =>
    obtain rfl := Set.mem_singleton_iff.mp ha
    change w ∈ S
    rw [← embed_W]
    exact h W
  | algebraMap a => exact hb a
  | add a b _ _ ha hb => exact S.add_mem ha hb
  | mul a b _ _ ha hb => exact S.mul_mem ha hb
  | inv a _ ha => exact S.inv_mem ha

/-- The affine chart after removing the branch divisor. -/
abbrev U := Localization.Away W

instance domainU : IsDomain U := Localization.Away.isDomain W_ne

def j : R →ₐ[ℂ] U := away ℂ W

theorem unit_W : IsUnit (j W) := IsLocalization.Away.algebraMap_isUnit W

def toField : U →ₐ[ℂ] Cover := awayLift embed W (by rw [embed_W]; exact w_ne.isUnit)

theorem toField_j (a : R) : toField (j a) = embed a :=
  AlgHom.congr_fun (awayLift_comp embed W (by rw [embed_W]; exact w_ne.isUnit)) a

theorem toField_injective : Function.Injective toField := by
  apply (injective_iff_map_eq_zero toField).mpr
  intro a he
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj W a
  change a * (j W)^n = j b at hb
  have h := congrArg toField hb
  rw [map_mul, he, zero_mul, toField_j] at h
  have hz : b = 0 := embed_injective (h.symm.trans (map_zero _).symm)
  rw [hz, map_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_right (unit_W.pow n).ne_zero

/-- Every affine chart equipped with this dense embedding has the
cyclic cover as its fraction field. -/
theorem frac_of_dense {A : Type} [CommRing A] [IsDomain A] [Algebra A Cover]
    (hi : Function.Injective (algebraMap A Cover))
    (h : ∀ a, ∃ b, algebraMap A Cover b = embed a) : IsFractionRing A Cover := by
  have : FaithfulSMul A Cover := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  let f := IsFractionRing.lift (K := FractionRing A) hi
  have hf (b : A) : f (algebraMap A (FractionRing A) b) = algebraMap A Cover b :=
    IsFractionRing.lift_algebraMap hi _
  apply IsFractionRing.of_field
  intro t
  have hmem : t ∈ f.fieldRange := generates f.fieldRange (fun a => by
    obtain ⟨b,hb⟩ := h a
    exact ⟨_,(hf b).trans hb⟩) t
  obtain ⟨u,rfl⟩ := hmem
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A u
  exact ⟨a,b,by rw [map_div₀,hf,hf]⟩

scoped instance coverAlg : Algebra U Cover := toField.toRingHom.toAlgebra
scoped instance tower : IsScalarTower ℂ U Cover :=
  IsScalarTower.of_algebraMap_eq fun z => (toField.commutes z).symm
scoped instance fraction : IsFractionRing U Cover :=
  frac_of_dense toField_injective (fun a => ⟨j a,toField_j a⟩)

end EllipticPoints.Affine
