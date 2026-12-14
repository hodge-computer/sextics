import Proposal.GeometricGradedAwaySpecialization
import Proposal.GeometricSurfaceCurveCharts

/-! Pullback on homogeneous projective fractions when the denominator
is scaled by a degree-zero unit. The formula remains valid on subopens. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitGradedRestriction
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
  CycleQ2GeometricSurfaceCurveCharts CycleQ2GradedAwaySpecialization
variable {A : Type} [CommRing A] [Algebra ℂ A] (G : ℕ → Submodule ℂ A) [GradedRing G]
  (f : G →+*ᵍ G) (hf : HomogeneousIdeal.irrelevant G ≤ (HomogeneousIdeal.irrelevant G).map f)
  (x : A) (c : Aˣ) (hfx : f x = x*c.val)

theorem scaledOpen : Proj.basicOpen G (x*c.val) = Proj.basicOpen G x := by
  rw [Proj.basicOpen_mul]
  have top : Proj.basicOpen G c.val = ⊤ := by
    apply top_unique
    rw [←Proj.basicOpen_one G]
    exact Proj.basicOpen_mono G _ _ c.isUnit.dvd
  rw [top,inf_top_eq]

include hfx in
theorem preimage : (Proj.map f hf) ⁻¹ᵁ Proj.basicOpen G x = Proj.basicOpen G x := by
  rw [Proj.map_preimage_basicOpen,hfx,scaledOpen]

private theorem scaled_homogeneous {n : ℕ} {a : A} (ha : a ∈ G (n • 1)) (hi : (c⁻¹ : Aˣ).val ∈ G 0) :
    f a * (c⁻¹ : Aˣ).val ^ n ∈ G (n • 1) := by
  have hfa : f a ∈ G (n • 1) := f.2 ha
  simpa only [nsmul_zero,add_zero] using SetLike.mul_mem_graded hfa (SetLike.pow_mem_graded n hi)

theorem fraction (hx : x ∈ G 1) (hc : c.val ∈ G 0) (hi : (c⁻¹ : Aˣ).val ∈ G 0)
    (n : ℕ) (a : A) (ha : a ∈ G (n • 1)) :
    let V := Proj.basicOpen G x
    (Proj.map f hf).appLE V V (preimage G f hf x c hfx).ge
      (Proj.awayToSection G x (Away.mk G hx n a ha)) =
    Proj.awayToSection G x (Away.mk G hx n (f a * (c⁻¹ : Aˣ).val ^ n) (scaled_homogeneous G f c ha hi)) := by
  let y := x*c.val
  let V := Proj.basicOpen G x
  let W := Proj.basicOpen G y
  have eq : W = V := scaledOpen G x c
  have hs := (preimage G f hf x c hfx).ge
  let ρ := (Proj G).presheaf.map (homOfLE eq.le).op
  have : IsIso ρ := inferInstanceAs (IsIso ((Proj G).presheaf.map (eqToHom eq).op))
  apply (ConcreteCategory.bijective_of_isIso ρ).injective
  let z := Away.mk G hx n a ha
  let v := Away.mk G hx n (f a * (c⁻¹ : Aˣ).val ^ n) (scaled_homogeneous G f c ha hi)
  have hleft := ConcreteCategory.congr_hom ((Proj.map f hf).appLE_map hs (homOfLE eq.le).op) (Proj.awayToSection G x z)
  have hm := ConcreteCategory.congr_hom (gradedAwayMapTo_section G G f hf x y hfx hx) z
  have hr := ConcreteCategory.congr_hom (Proj.awayMap_awayToSection G hc (show y = x*c.val from rfl)) v
  refine hleft.trans (hm.trans ((congrArg (Proj.awayToSection G y) ?_).trans hr))
  change awayMapOfEq f x y hfx z = awayMap G hc (show y=x*c.val from rfl) v
  have hy : y ∈ G 1 := by
    change x*c.val ∈ G 1
    rw [←hfx]
    exact f.2 hx
  dsimp only [z,v]
  rw [awayMapOfEq_mk f x y hfx hx hy,awayMap_mk]
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk]
  apply congrArg₂ Localization.mk _ rfl
  change f a = f a * (c⁻¹ : Aˣ).val ^ n * c.val ^ n
  rw [mul_assoc,←mul_pow,show (c⁻¹ : Aˣ).val * c.val = 1 from c.inv_val,one_pow,mul_one]

end CycleQ2PencilMarkedOrbitGradedRestriction
#print axioms CycleQ2PencilMarkedOrbitGradedRestriction.fraction
