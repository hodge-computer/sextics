import HodgeComputer.Constructions.EllipticPoints.ChartWedge

/-!
# Page 2 in the ambient chart, including χ

Let r and s denote the multiplicative inverses of w and J respectively.
The numerical divisions are taken in ℂ and then mapped to the algebra.
-/

noncomputable section
namespace EllipticPoints.Projective.Chart
open Interior HodgeComputer.CechDeRham MvPolynomial

variable {A : Type} [CommRing A] [Algebra ℂ A]
  (χ : ℂ) (hχ : χ^6 = -1) (x : Fin 4 → A) {w r s : A}

def invGrad (r : A) : A := -(algebraMap ℂ A (χ / 6)) * r^5

theorem numerator_eq (w : A) : aeval (atOne χ x w) numerator = x 2 ^ 3 := by
  rw [numerator,map_mul,map_pow,map_pow,aeval_X,aeval_X]
  change (1 : A) ^ 3 * x 2 ^ 3 = _
  rw [one_pow,one_mul]

include hχ in
theorem invGrad_eq (hr : w*r = 1) :
    grad (atOne χ x w) F 5 * invGrad χ r = 1 := by
  rw [grad_v,show atOne χ x w 5 = algebraMap ℂ A χ * w from rfl,invGrad]
  calc
    _ = -(6 * algebraMap ℂ A χ ^ 5 * algebraMap ℂ A (χ / 6)) * (w*r)^5 := by ring
    _ = -(algebraMap ℂ A (6 * χ ^ 5 * (χ / 6))) * (w*r)^5 := by
      rw [map_mul,map_mul,map_pow,map_ofNat]
    _ = 1 := by
      rw [show 6 * χ ^ 5 * (χ / 6) = χ^6 by ring,hχ,map_neg,map_one,hr]
      ring

include hχ in
theorem invF_eq (hs : J x w * s = 1) :
    aeval (atOne χ x w) F * (-s) = 1 := by rw [F_chart x χ hχ,neg_mul_neg,hs]

def residueCoeff (r : A) : A := algebraMap ℂ A (-5/36) * (x 2)^3 * r^11

include hχ in
theorem factor_eq (hr : w*r = 1) :
    factor (atOne χ x w) 5 (invGrad χ r) * invGrad χ r =
      algebraMap ℂ A χ * residueCoeff x r := by
  have hv : IsUnit (atOne χ x w 5) :=
    ((root_ne hχ).isUnit.map (algebraMap ℂ A)).mul
      (isUnit_of_mul_isUnit_left (hr.symm ▸ isUnit_one))
  have hn : IsUnit (36 : A) := nat_unit 36 (by decide)
  apply (hn.mul (hv.pow 11)).mul_right_inj.mp
  rw [local_coefficient (show atOne χ x w 0 = 1 from rfl) (invGrad_eq χ hχ x hr),
    residueCoeff, show atOne χ x w 5 = algebraMap ℂ A χ * w from rfl,
    show atOne χ x w 3 = x 2 from rfl]
  have h₁ : (36 : A) * algebraMap ℂ A (-5/36) = -5 := by
    rw [← map_ofNat (algebraMap ℂ A) 36,← map_mul,show (36:ℂ) * (-5/36) = -5 by norm_num,
      map_neg,map_ofNat]
  have h₂ : (algebraMap ℂ A χ)^12 = 1 := by
    rw [← map_pow,show 12 = (6:ℕ) * 2 from rfl,pow_mul,hχ,neg_sq,one_pow,map_one]
  calc
    _ = (36 * algebraMap ℂ A (-5/36)) * x 2 ^ 3 *
          (algebraMap ℂ A χ)^12 * (w*r)^11 := by rw [h₁,h₂,hr]; ring
    _ = _ := by ring

theorem double_eq (w s : A) :
    (doublePole (atOne χ x w) (-s)).val =
      algebraMap ℂ A χ • ((x 2^3 * s^2) • (θ x * dx w)) := by
  change (aeval _ numerator * (-s * -s)) • omegaForm _ = _
  rw [numerator_eq, omega_atOne]
  module

def primitive (r s : A) : E A :=
  (x 2^3 * algebraMap ℂ A (1/6) * r^5 * s) • θ x

theorem correction_eq (w r s : A) :
    (correction (atOne χ x w) 5 (invGrad χ r) (-s)).val =
      algebraMap ℂ A χ • primitive x r s := by
  change (aeval _ numerator * invGrad χ r * -s) • vertexBase _ 5 = _
  rw [numerator_eq, vertex_atOne, primitive, invGrad, show χ / 6 = χ * (1/6) by ring,
    map_mul]
  module

include hχ in
theorem single_eq (hr : w*r = 1) (s : A) :
    (singlePole (atOne χ x w) 5 (invGrad χ r) (-s)).val =
      algebraMap ℂ A χ • ((residueCoeff x r * s) • (θ x * dx (J x w))) := by
  have h := dF_vertex (show atOne χ x w 0 = 1 from rfl)
  have hn := invGrad_eq χ hχ x hr
  have h₁ := congrArg (invGrad χ r • ·) h
  rw [smul_smul,mul_comm (invGrad χ r),hn,one_smul,F_chart x χ hχ,vertex_atOne,
    map_neg,neg_mul,θ_comm] at h₁
  change (factor _ 5 (invGrad χ r) * -s) • omegaForm (atOne χ x w) = _
  rw [← h₁,smul_smul,show factor (atOne χ x w) 5 (invGrad χ r) * -s * invGrad χ r =
    -(factor (atOne χ x w) 5 (invGrad χ r) * invGrad χ r * s) by ring,
    factor_eq χ hχ x hr]
  module

/-- The two terms on the left differ from the corresponding projective
forms by the same constant χ. The right side is the logarithmic term,
with dJ on the right of the ordered four-form as printed on page 2. -/
theorem page_two (hr : w*r = 1) (hs : J x w * s = 1) :
    (x 2^3 * s^2) • (θ x * dx w) + deRhamTotalDiff ℂ A (primitive x r s) =
      (residueCoeff x r * s) • (θ x * dx (J x w)) := by
  obtain ⟨ζ,hζ⟩ := root_exists
  have h := reduce_pole (invGrad_eq ζ hζ x hr) (invF_eq ζ hζ x hs)
  have he := congrArg Subtype.val h
  rw [Submodule.coe_add,deRhamDiff_coe,double_eq,correction_eq,single_eq ζ hζ x hr,
    d_smul, Derivation.map_algebraMap,zero_mul,zero_add,← smul_add] at he
  exact ((root_ne hζ).isUnit.map (algebraMap ℂ A)).smul_left_cancel.mp he

/-- On the chosen open the logarithmic coefficient is the regular chart form. -/
theorem page_two_residue (χ : ℂ) :
    algebraMap ℂ Affine.U χ •
      (residueCoeff Affine.coord Affine.invW • θ Affine.coord) = (Affine.form χ).val := by
  change _ = Affine.scalar χ • θ Affine.coord
  rw [residueCoeff, Affine.scalar, map_mul, smul_smul]
  congr 1
  ring

end EllipticPoints.Projective.Chart
