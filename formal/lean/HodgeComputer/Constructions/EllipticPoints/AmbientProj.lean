import HodgeComputer.Constructions.EllipticPoints.AmbientResidue
import HodgeComputer.Constructions.EllipticPoints.AffineComparison
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# The ambient projective complement

Use the ordinary grading of P = ℂ[a,b,c,d,e,v]. The affine open D₊(F)
in Proj(P) has coordinate ring O = (P[F⁻¹])₀. Work inside L = P[F⁻¹]
to check the descent and pullback of the five-form.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace
open AlgebraicGeometry CategoryTheory Forms MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev space₅ := Proj polyGrade
abbrev O := HomogeneousLocalization.Away polyGrade F
abbrev L := Localization.Away F
theorem hF : F ∈ polyGrade 6 := homogeneous
def coefficients : ℂ →+* polyGrade 0 := algebraMap ℂ (polyGrade 0)
def constants : ℂ →+* O := (fromZeroRingHom polyGrade (Submonoid.powers F)).comp coefficients
instance algebra : Algebra ℂ O := constants.toAlgebra

def structureMap : space₅ ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero polyGrade ≫ Spec.map (CommRingCat.ofHom coefficients)

abbrev inclusion : space O ⟶ space₅ := Proj.awayι polyGrade F hF (by decide)

theorem over : inclusion ≫ structureMap = specBase ℂ O := by
  rw [inclusion,structureMap,Proj.awayι_toSpecZero_assoc,← Spec.map_comp]
  rfl

theorem image : inclusion.opensRange = Proj.basicOpen polyGrade F :=
  Proj.opensRange_awayι _ _ _ _

def val : O →ₐ[ℂ] L where
  toRingHom := algebraMap O L
  commutes' t := by
    change Localization.mk (algebraMap ℂ P t) 1 = _
    rw [Localization.mk_one_eq_algebraMap]
    rfl

theorem val_injective : Function.Injective val := HomogeneousLocalization.val_injective _

def x : Index → L := away ℂ F ∘ MvPolynomial.X
def u : L := IsLocalization.Away.invSelf F

theorem ax : aeval x = away ℂ F := by
  ext i
  exact aeval_X _ _

theorem Fu : aeval x F * u = 1 := by
  rw [ax]
  exact IsLocalization.Away.mul_invSelf _

variable {p : P} {n : ℕ}

def part (hp : p.IsHomogeneous (n*6)) : O :=
  Away.mk polyGrade hF n p hp

theorem val_part (hp : p.IsHomogeneous (n*6)) :
    val (part hp) = aeval x p * u^n := by
  rw [ax]
  have h : p ∈ polyGrade (n • 6) := hp
  change (Away.mk polyGrade hF n p h).val =
    algebraMap P L p * (IsLocalization.Away.invSelf F)^n
  rw [Away.val_mk,Localization.mk_eq_mk',IsLocalization.mk'_eq_iff_eq_mul]
  rw [map_pow,mul_assoc,mul_comm (IsLocalization.Away.invSelf F ^ n),← mul_pow,
    IsLocalization.Away.mul_invSelf,one_pow,mul_one]

theorem exists_part (z : O) :
    ∃ (n : ℕ) (p : P) (hp : p.IsHomogeneous (n*6)), z = part hp := by
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective polyGrade hF z
  exact ⟨n,p,hp,rfl⟩

/-- Homogeneous ratio p/F in degree six. -/
def divF (hp : p.IsHomogeneous 6) : O := part (n := 1) hp

theorem val_divF (hp : p.IsHomogeneous 6) : val (divF hp) = aeval x p * u := by
  rw [divF,val_part,pow_one]

def scale (i : Index) : L := x i ^ 5 * u
def z (i j : Index) : O := divF ((isHomogeneous_X_pow i 5).mul (isHomogeneous_X ℂ j))
def S (i : Index) : O := divF (isHomogeneous_X_pow i 6)

theorem val_S (i : Index) : val (S i) = x i^6 * u := by
  rw [S,val_divF,map_pow,aeval_X]

theorem val_z (i : Index) : val ∘ z i = scale i • x := by
  funext j
  rw [Function.comp_apply,z,val_divF,map_mul,map_pow,aeval_X,aeval_X,Pi.smul_apply,
    smul_eq_mul,scale,mul_right_comm]

theorem scale_six (i : Index) : scale i ^ 6 = val (S i)^5 * u := by
  rw [val_S,scale,mul_pow,mul_pow,← pow_mul,← pow_mul]
  ring

theorem scale_eval (hp : p.IsHomogeneous (n*6)) (i : Index) :
    aeval (z i) p = S i ^ (5*n) * part hp := by
  apply val_injective
  rw [eval_map,val_z,eval_scale hp,map_mul,map_pow,val_part,Nat.mul_comm n 6,pow_mul,
    scale_six,mul_pow,← pow_mul]
  ring

theorem F_z (i : Index) : aeval (z i) F = S i ^ 5 := by
  apply val_injective
  rw [eval_map,val_z,eval_scale homogeneous,scale_six,mul_assoc,mul_comm u,Fu,mul_one,map_pow]

end EllipticPoints.Projective.AmbientSpace
