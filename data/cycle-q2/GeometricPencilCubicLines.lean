import Proposal.GeometricMovingCurveDivisor
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! The plane cubic on the two pencils y = p x and b = q a. A linear
factor must be w = k S + h T, with S = x² and T = a². -/

noncomputable section
namespace CycleQ2PencilCubicLines
open MvPolynomial

/-- The quotient cubic in the coordinates S = x², T = a² and w. -/
def pairedCubic {k : Type} [CommRing k] (z m p q S T w : k) : k :=
  2*((1+p^6)*S^3+(1+q^6)*T^3+m*w^3)+p*q*S^2*T+z*q*T^2*w+z*p*S*w^2

/-- Twice the protected equation expressed in the coordinates of the two pencils. -/
theorem paired_equation {L : Type} [Field L] [Algebra ℂ L] (z p q x a w : L) :
    2 * aeval ![x,a,p*x,q*a,w] (CycleQ2ProtectedPencilQuotient.equation z) =
      pairedCubic z (1+z^6) p q (x^2) (a^2) w := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  simp [pairedCubic,CycleQ2ProtectedPencilQuotient.equation,map_ofNat]
  ring

section Formulas
variable {k : Type} [CommRing k]

private def equations {T : Type} [CommRing T] (z m p q k h : T) : Prop :=
  2*(1+p^6+m*k^3)+z*p*k^2=0 ∧
  6*m*k^2*h+p*q+2*z*p*k*h=0 ∧
  6*m*k*h^2+z*q*k+z*p*h^2=0 ∧
  2*(1+q^6+m*h^3)+z*q*h=0

private def denominator (m u : k) := m*u*(6+u)
private def top (z u : k) := 2*z^2*(3+u)

private def quadLead (m u : k) := 2*(m*u)^6
private def quadMid (z m u : k) := z^6*m*(2+u)
private def quadConst (z : k) := 2*z^6
private def quartLead (z m u : k) := 2*m^6*(6+u)^6*(top z u)^12
private def quartLin (z m u : k) := -(z^6)*(denominator m u)^9*m*(4+u)*(top z u)^3
private def quartConst (z m u : k) := 2*z^6*(denominator m u)^12

private def normEquation (a b c e f g : k) : k :=
  let C := e*(-b^3+2*a*b*c)+f*a^3
  let D := e*(-b^2*c+a*c^2)+g*a^3
  a*D^2-b*C*D+c*C^2

private theorem eliminate (K a b c e f g : k) (hq : a*K^2+b*K+c=0)
    (ht : e*K^4+f*K+g=0) : normEquation a b c e f g = 0 := by
  let C := e*(-b^3+2*a*b*c)+f*a^3
  let D := e*(-b^2*c+a*c^2)+g*a^3
  have h : C*K+D=0 := by
    dsimp only [C,D]
    linear_combination a^3*ht - e*(a^2*K^2-a*b*K+b^2-a*c)*hq
  change a*D^2-b*C*D+c*C^2=0
  linear_combination C^2*hq + (a*(D-C*K)-b*C)*h

private def relation (z m u : k) :=
  normEquation (quadLead m u) (quadMid z m u) (quadConst z)
    (quartLead z m u) (quartLin z m u) (quartConst z m u)

/-- The polynomial obstruction to moving the line factor. -/
def obstruction (z m : k) : Polynomial k :=
  relation (Polynomial.C z) (Polynomial.C m) Polynomial.X

end Formulas

section Field
variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]

omit [CharZero k] in
private theorem eval_relation (z m : k) (u : L) :
    Polynomial.aeval u (obstruction z m) = relation (algebraMap k L z) (algebraMap k L m) u := by
  simp only [obstruction,relation,normEquation,quadLead,quadMid,quadConst,quartLead,quartLin,
    quartConst,denominator,top,map_add,map_mul,map_pow,map_neg,map_sub,map_ofNat,Polynomial.aeval_C,Polynomial.aeval_X]

theorem obstruction_ne_zero (z m : k) (hz : z ≠ 0) (hm : m ≠ 0) : obstruction z m ≠ 0 := by
  intro h
  have e := eval_relation z m (-3 : k)
  rw [h,map_zero] at e
  norm_num [relation,normEquation,quadLead,quadMid,quadConst,quartLead,quartLin,quartConst,
    denominator,top,Algebra.algebraMap_self] at e
  simp [hz,hm] at e

private theorem line_data {L : Type} [Field L] [CharZero L] (z m p q k h : L)
    (hz : z ≠ 0) (hm : m ≠ 0) (eqs : equations z m p q k h) :
    let u := z*p/(m*k)
    let H := top z u / denominator m u
    relation z m u = 0 ∧
      quadLead m u*(k^3)^2+quadMid z m u*k^3+quadConst z=0 ∧
      p=k*(m*u/z) ∧ h=k*H ∧ q=k^2*(-m*(6+u)*H^2/z) := by
  obtain ⟨ha,hb,hc,hd⟩ := eqs
  have hk : k ≠ 0 := by
    intro hk
    have hp : p ≠ 0 := by intro hh; norm_num [hh,hk] at ha
    have hq : q = 0 := (mul_eq_zero.mp (by simpa [hk] using hb : p*q=0)).resolve_left hp
    have hh : h = 0 := by simpa [hk,hz,hp] using hc
    norm_num [hq,hh] at hd
  have hh : h ≠ 0 := by
    intro he
    have hq : q = 0 := by simpa [he,hz,hk] using hc
    norm_num [he,hq] at hd
  let u := z*p/(m*k)
  have hpu : m*k*u = z*p := by dsimp [u]; field_simp
  have hp : p ≠ 0 := by
    intro he
    simp [he,hm,hk,hh] at hb
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero hz hp) (mul_ne_zero hm hk)
  have hqu : z*q = -m*(6+u)*h^2 := by
    apply (mul_right_cancel₀ hk)
    linear_combination hc + h^2*hpu
  have h6 : 6+u ≠ 0 := by
    intro he
    have hq : q = 0 := by simpa [he,hz] using hqu
    have hv : 2*m*k^2*h*(3+u) = 0 := by rw [hq] at hb; linear_combination hb+2*k*h*hpu
    have hu3 : 3+u = 0 := (mul_eq_zero.mp hv).resolve_left (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm) (pow_ne_zero _ hk)) hh)
    exact (by norm_num : (3:L) ≠ 0) (by linear_combination he-hu3)
  have hv : denominator m u ≠ 0 := mul_ne_zero (mul_ne_zero hm hu) h6
  have hs : h*denominator m u = k*top z u := by
    dsimp only [denominator,top]
    apply (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hm hk) hh))
    linear_combination -z^2*hb - (z*q+2*z^2*k*h)*hpu + m*k*u*hqu
  let H := top z u / denominator m u
  let P := m*u/z
  let Q := -m*(6+u)*H^2/z
  have hp' : p = k*P := by dsimp [P]; field_simp [hz]; linear_combination -hpu
  have hh' : h = k*H := by dsimp [H]; field_simp [hv]; exact hs
  have hq' : q = k^2*Q := by
    dsimp only [Q]
    field_simp [hz]
    rw [hh'] at hqu
    linear_combination hqu
  rw [hp'] at ha
  rw [hq',hh'] at hd
  have h₁ : quadLead m u*(k^3)^2+quadMid z m u*k^3+quadConst z=0 := by
    dsimp only [P,quadLead,quadMid,quadConst] at ha ⊢
    field_simp [hz] at ha
    linear_combination ha
  have h₂ : quartLead z m u*(k^3)^4+quartLin z m u*k^3+quartConst z m u=0 := by
    dsimp only [Q,H,quartLead,quartLin,quartConst] at hd ⊢
    field_simp [hz,hv] at hd
    linear_combination hd
  exact ⟨eliminate _ _ _ _ _ _ _ h₁ h₂,h₁,hp',hh',hq'⟩

/-- Every coefficient of a line factor in this two-parameter family of cubics
is algebraic over the constant field. Consequently these factors cannot move
in a curve over an algebraically closed constant field. -/
theorem line_coefficients_isAlgebraic (z m : k) (hz : z ≠ 0) (hm : m ≠ 0)
    (p q k₀ h : L)
    (hline : ∀ S T : L, pairedCubic (algebraMap k L z) (algebraMap k L m) p q S T (k₀*S+h*T) = 0) :
    IsAlgebraic k p ∧ IsAlgebraic k q ∧ IsAlgebraic k k₀ ∧ IsAlgebraic k h := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let i := algebraMap k L
  let u := i z*p/(i m*k₀)
  have eqs : equations (i z) (i m) p q k₀ h := by
    have e₀ := hline 1 0
    have e₁ := hline 0 1
    have eplus := hline 1 1
    have eminus := hline 1 (-1)
    dsimp only [pairedCubic] at e₀ e₁ eplus eminus
    dsimp only [i,equations]
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination e₀
    · linear_combination (eplus-eminus)/2-e₁
    · linear_combination (eplus+eminus)/2-e₀
    · linear_combination e₁
  obtain ⟨hr,ha₀,hp,hh,hq⟩ := line_data (i z) (i m) p q k₀ h ((map_ne_zero i).mpr hz)
    ((map_ne_zero i).mpr hm) eqs
  have hu : IsAlgebraic k u := ⟨obstruction z m, obstruction_ne_zero z m hz hm,
    (eval_relation ..).trans hr⟩
  let A := algebraicClosure k L
  let U : A := ⟨u,mem_algebraicClosure_iff.mpr hu⟩
  let Z := algebraMap k A z
  let M := algebraMap k A m
  let pol : Polynomial A := Polynomial.C (quadLead M U)*Polynomial.X^6 +
    Polynomial.C (quadMid Z M U)*Polynomial.X^3 + Polynomial.C (quadConst Z)
  have hz' : Z ≠ 0 := (map_ne_zero _).mpr hz
  have hpol : pol ≠ 0 := by
    intro he
    have := congrArg (Polynomial.eval (0:A)) he
    simp [pol,quadConst,hz'] at this
  have hk : IsAlgebraic A k₀ := by
    refine ⟨pol,hpol,?_⟩
    simp only [pol,map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    change quadLead (i m) u*k₀^6+quadMid (i z) (i m) u*k₀^3+quadConst (i z)=0
    simpa only [← pow_mul] using ha₀
  have hk' := hk.restrictScalars k
  let K : A := ⟨k₀,mem_algebraicClosure_iff.mpr hk'⟩
  let H := top Z U / denominator M U
  refine ⟨?_,?_,hk',?_⟩
  · rw [hp]
    exact mem_algebraicClosure_iff.mp (K*(M*U/Z)).property
  · rw [hq]
    exact mem_algebraicClosure_iff.mp (K^2*(-M*(6+U)*H^2/Z)).property
  · rw [hh]
    exact mem_algebraicClosure_iff.mp (K*H).property

omit [CharZero k] in
/-- An irreducible quotient cubic stays irreducible upon restoring the square
root of the ratio S/T. A root in a quadratic field would have degree three. -/
theorem irreducible_cubic_over_quadratic (f : Polynomial k) (hf : Irreducible f)
    (hd : f.natDegree = 3) (hL : Module.finrank k L = 2) :
    Irreducible (f.map (algebraMap k L)) := by
  have : FiniteDimensional k L := FiniteDimensional.of_finrank_pos (by omega)
  have hd' : (f.map (algebraMap k L)).natDegree = 3 := by simpa using hd
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hd'])
  intro x hx
  have he : Polynomial.aeval x f = 0 := by
    rw [← Polynomial.eval_map_algebraMap]
    exact hx
  have hdeg : f.natDegree = (minpoly k x).natDegree := by
    conv_lhs => rw [minpoly.Irreducible.eq_minpoly hf he]
    rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero)]
  have hg := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := k) x)
  rw [← hdeg,hd,hL] at hg
  omega

end Field
end CycleQ2PencilCubicLines
#print axioms CycleQ2PencilCubicLines.line_coefficients_isAlgebraic
#print axioms CycleQ2PencilCubicLines.irreducible_cubic_over_quadratic
