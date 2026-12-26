import HodgeComputer.Constructions.EllipticPoints.AmbientProj

/-!
# A coordinate tuple with one invertible homogeneous polynomial

On an affine complex scheme the tuple defines a map to a projective
basic open. Its composite to projective space does not depend on the
choice of the invertible polynomial.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace
open AlgebraicGeometry CategoryTheory Forms MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

variable {T : Type} [CommRing T] [Algebra ℂ T] (y : Index → T) {p g : P} {d e : ℕ}

def value (hu : IsUnit (aeval y p)) : Away polyGrade p →+* T :=
  (Localization.awayLift (aeval y).toRingHom p hu).comp
    (algebraMap (Away polyGrade p) (Localization.Away p))

theorem value_mk (hp : p ∈ polyGrade d) (hu : IsUnit (aeval y p))
    (r : T) (hr : aeval y p * r = 1) (n : ℕ) (a : P) (ha : a ∈ polyGrade (n • d)) :
    value y hu (Away.mk _ hp n a ha) = aeval y a * r^n := by
  rw [value,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,Away.val_mk]
  exact Localization.awayLift_mk _ _ _ r hr _

def point (hp : p ∈ polyGrade d) (hd : 0 < d) (hu : IsUnit (aeval y p)) :
    space T ⟶ space₅ :=
  Spec.map (CommRingCat.ofHom (value y hu)) ≫ Proj.awayι polyGrade p hp hd

theorem lift_eval {A : Type} [CommRing A] {B : Type} [CommRing B]
    (φ : A →+* B) (f : A) (hf : IsUnit (φ f)) (a : A) :
    Localization.awayLift φ f hf (algebraMap A (Localization.Away f) a) = φ a :=
  IsLocalization.Away.lift_eq f (S := Localization.Away f) (g := φ) hf a

theorem value_mul (hg : g ∈ polyGrade e) {p' : P} (he : p' = p*g) (hu : IsUnit (aeval y p))
    (hv : IsUnit (aeval y p')) :
    (value y hv).comp (awayMap polyGrade hg he) = value y hu := by
  let ρ := algebraMap P (Localization.Away p')
  have hi : IsUnit (ρ p) := isUnit_of_dvd_unit (map_dvd _ ⟨_,he⟩)
    (IsLocalization.Away.algebraMap_isUnit p')
  have h : (Localization.awayLift (aeval y).toRingHom p' hv).comp
      (Localization.awayLift ρ p hi) = Localization.awayLift (aeval y).toRingHom p hu := by
    apply IsLocalization.ringHom_ext (Submonoid.powers p)
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply,lift_eval,ρ]
  apply RingHom.ext
  intro a
  simp only [value,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,val_awayMap]
  exact RingHom.congr_fun h a.val

theorem point_mul (hp : p ∈ polyGrade d) (hd : 0 < d) (hg : g ∈ polyGrade e)
    {p' : P} (he : p' = p*g) (hu : IsUnit (aeval y p)) (hv : IsUnit (aeval y p')) :
    point y hp hd hu =
    point y (show p' ∈ polyGrade (d+e) from he ▸ SetLike.mul_mem_graded hp hg)
      (by omega) hv := by
  rw [point,← value_mul y hg he hu hv,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc,
    Proj.SpecMap_awayMap_awayι polyGrade hp hd hg he]
  rfl

theorem point_eq (hp : p ∈ polyGrade d) (hd : 0 < d) (hg : g ∈ polyGrade e) (he : 0 < e)
    (hu : IsUnit (aeval y p)) (hv : IsUnit (aeval y g)) :
    point y hp hd hu = point y hg he hv := by
  have h : IsUnit (aeval y (p*g)) := by rw [map_mul]; exact hu.mul hv
  refine (point_mul y hp hd hg rfl hu h).trans ?_
  refine Eq.trans ?_ (point_mul y hg he hp (mul_comm p g) hv h).symm
  have hi {a b : ℕ} (h : a = b) (h₁ : p*g ∈ polyGrade a) (h₂ : p*g ∈ polyGrade b)
      (ha : 0 < a) (hb : 0 < b) :
      point y h₁ ha (by rw [map_mul]; exact hu.mul hv) =
        point y h₂ hb (by rw [map_mul]; exact hu.mul hv) := by
    subst b
    rfl
  exact hi (Nat.add_comm _ _) _ _ _ _

theorem value_map {R : Type} [CommRing R] [Algebra ℂ R] (φ : T →ₐ[ℂ] R)
    (hp : p ∈ polyGrade d) (hu : IsUnit (aeval y p)) (hu' : IsUnit (aeval (φ ∘ y) p)) :
    φ.toRingHom.comp (value y hu) = value (φ ∘ y) hu' := by
  apply RingHom.ext
  intro a
  obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective polyGrade hp a
  obtain ⟨r,hr⟩ := hu.exists_right_inv
  have hr' := congrArg φ hr
  rw [map_mul,eval_map,map_one] at hr'
  rw [RingHom.comp_apply,value_mk _ hp hu r hr,value_mk _ hp hu' _ hr']
  exact (show φ (aeval y b * r ^ n) = _ from by rw [map_mul,map_pow,eval_map])

theorem point_map {R : Type} [CommRing R] [Algebra ℂ R] (φ : T →ₐ[ℂ] R)
    (hp : p ∈ polyGrade d) (hd : 0 < d) (hu : IsUnit (aeval y p))
    (hu' : IsUnit (aeval (φ ∘ y) p)) :
    specMap φ ≫ point y hp hd hu = point (φ ∘ y) hp hd hu' := by
  rw [point,point,specMap,← Category.assoc,← Spec.map_comp,← value_map y φ hp hu hu']
  rfl

end EllipticPoints.Projective.AmbientSpace
