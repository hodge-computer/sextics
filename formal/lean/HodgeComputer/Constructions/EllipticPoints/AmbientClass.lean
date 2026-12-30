import HodgeComputer.Constructions.EllipticPoints.AmbientCut
import HodgeComputer.Constructions.EllipticPoints.ChartSupport

/-!
# The residue of the original five-form as a cohomology class

The correction is made in the complement ring B. A logarithmic
presentation in A then gives the image under H⁵(B) → H⁴(U).
-/

noncomputable section
namespace EllipticPoints.Projective.Chart.Ambient
open EllipticPoints.Affine Forms Poincare Interior HodgeComputer.CechDeRham

def s : B := IsLocalization.Away.invSelf f
def xb : Fin 4 → B := restrict ∘ x
def wb := restrict w
def rb := restrict r

theorem wb_rb : wb * rb = 1 := by rw [wb,rb,← map_mul,wr,map_one]

theorem jf : restrict f = Chart.J xb wb := by
  have e : restrict.comp (MvPolynomial.aeval x) = MvPolynomial.aeval xb := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  change restrict (Chart.J x w) = _
  rw [Chart.J,map_sub,map_pow,← AlgHom.comp_apply,e]
  rfl

theorem fs : Chart.J xb wb * s = 1 := by
  rw [← jf]
  exact IsLocalization.Away.mul_invSelf f

variable (χ : ℂ) (hχ : χ^6 = -1)

/-- This is the pullback of a³d³Ω/F² to a=1, v=χw with wJ invertible. -/
def original : Ω B 5 := doublePole (atOne χ xb wb) (-s)

def reduced : Ω B 5 := singlePole (atOne χ xb wb) 5 (invGrad χ rb) (-s)

def coeff : Ω A 4 := (algebraMap ℂ A χ * residueCoeff x r) • volume ℂ x

theorem coeff_map {K : Type} [CommRing K] [Algebra ℂ K] (φ : A →ₐ[ℂ] K) :
    deRhamMap φ 4 (coeff χ) = (algebraMap ℂ K χ * residueCoeff (φ ∘ x) (φ r)) •
      volume ℂ (φ ∘ x) := by
  simp only [coeff,deRhamMap_smul,map_volume,residueCoeff,map_mul,map_pow,
    AlgHom.commutes,Function.comp_apply]

theorem coeff_cut : deRhamMap cut 4 (coeff χ) = form χ := by
  rw [coeff_map,cut_x,cut_r]
  apply Subtype.ext
  change (algebraMap ℂ U χ * residueCoeff coord invW) • θ coord = _
  rw [mul_smul,page_two_residue]

theorem cancel_simple {K : Type} [CommRing K] [Algebra ℂ K] (v : Fin 4 → K)
    (t y j u : K) (h : j*u = 1) :
    j • t • (y*u) • (θ v * dx j) = dx j * ((t*y) • θ v) := by
  rw [mul_smul_comm, θ_comm, smul_smul, smul_smul,
    show j * t * (y * u) = t * y * (j * u) from by ring, h, mul_one]

include hχ

theorem original_closed : d (original χ) = 0 := doublePole_closed (invF_eq χ hχ xb fs)
theorem reduced_closed : d (reduced χ) = 0 :=
  singlePole_closed (invGrad_eq χ hχ xb wb_rb) (invF_eq χ hχ xb fs)

def ambientClass : Poincare.H B 5 := classOf (original χ) (original_closed χ hχ)

theorem same_class : ambientClass χ hχ = classOf (reduced χ) (reduced_closed χ hχ) :=
  same_ambient_class (invGrad_eq χ hχ xb wb_rb) (invF_eq χ hχ xb fs)

/-- The new representative has exactly the logarithmic coefficient computed
on page 2, retaining the coordinate-change factor χ. -/
theorem presentation : Log patch.j patch.f (reduced χ) (coeff χ) 0 := by
  change restrict f • reduced χ = deRhamMap restrict _ (num f (coeff χ) 0)
  rw [num,smul_zero,add_zero,wedge_map,jf,coeff_map]
  apply Subtype.ext
  change Chart.J xb wb • (singlePole _ _ _ _).val =
    dx (Chart.J xb wb) * ((algebraMap ℂ B χ * residueCoeff xb rb) • θ xb)
  rw [single_eq χ hχ xb wb_rb]
  exact cancel_simple _ _ _ _ _ fs

theorem residue_of_original : res (ambientClass χ hχ) = regularClass χ := by
  rw [same_class]
  refine (patch.residue_log cut patch_cut (p := 3) (presentation χ hχ)
    (reduced_closed χ hχ)).trans ?_
  apply (class_eq_iff (p := 3) _ _).mpr
  rw [coeff_cut,sub_self]
  exact ⟨0,map_zero _⟩

end EllipticPoints.Projective.Chart.Ambient
