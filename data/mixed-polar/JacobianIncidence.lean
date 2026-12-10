import Proposal.JacobianModel
import HodgeComputer.Constructions.PolynomialCurves.WeierstrassConic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ComputeDegree

/-!
The integral thirteen-equation conic incidence for the mixed-polar Jacobian.
The coefficient-incidence method follows fqlx's shared constructions and the
accepted ternary-deformation proof. This module specializes that method to the
new weighted Jacobian equation; it does not assert the protected certificate.
Adapted from the accepted constructions of fqlx and hodgepodgeconjecture.
Prepared for benediamond with OpenAI Codex assistance.
-/
noncomputable section
namespace MixedPolarJacobianIncidence
open Polynomial
export WeierstrassConic (Coeff CurvePoly cv cp curve coefficientDeriv coefficientDeriv_coeff coefficientDeriv_C
  coefficientDeriv_X coefficientDeriv_ofNat slotCoordinate slotDegree curve_coefficientDeriv curveEval valueCurve curveEval_eq_valueCurve)
variable {R : Type*} [CommRing R]

/-- The fixed-alpha model, in curve-coordinate order R,X,Y. -/
def H (c₁ c₂ t : R) (v : Fin 3 → R) : R :=
  MixedPolarJacobian.equation c₁ c₂ 1 (v 0) t (v 1) (v 2)

def a8r (cOne cTwo r t : R) : R :=
  -432*cOne^4*cTwo^7*r*t^2 -216*cOne^4*cTwo^7*t^3 -648*cOne^4*cTwo*r^2*t -432*cOne^4*cTwo*r*t^2 +108*cOne^3*cTwo^7*r*t^2 +162*cOne^3*cTwo*r^2*t
def b256r (cOne cTwo r t : R) : R :=
  -5832*cOne^12*cTwo^12*r*t^4 -5832*cOne^12*cTwo^12*t^5 -17496*cOne^12*cTwo^6*r^2*t^3 -23328*cOne^12*cTwo^6*r*t^4 -5832*cOne^12*cTwo^6*t^5 -11664*cOne^12*r^3*t^2 -17496*cOne^12*r^2*t^3 -5832*cOne^12*r*t^4 +648*cOne^10*cTwo^12*r*t^4 +324*cOne^10*cTwo^12*t^5 +1944*cOne^10*cTwo^6*r^2*t^3 +1296*cOne^10*cTwo^6*r*t^4 +1296*cOne^10*r^3*t^2 +972*cOne^10*r^2*t^3 -140*cOne^9*cTwo^12*r*t^4 -16*cOne^9*cTwo^12*t^5 -420*cOne^9*cTwo^6*r^2*t^3 -64*cOne^9*cTwo^6*r*t^4 -280*cOne^9*r^3*t^2 -48*cOne^9*r^2*t^3 +6*cOne^8*cTwo^12*r*t^4 +18*cOne^8*cTwo^6*r^2*t^3 +12*cOne^8*r^3*t^2 -17496*cOne^6*cTwo^12*r^2*t^3 -23328*cOne^6*cTwo^12*r*t^4 -5832*cOne^6*cTwo^12*t^5 -46656*cOne^6*cTwo^6*r^3*t^2 -69984*cOne^6*cTwo^6*r^2*t^3 -23328*cOne^6*cTwo^6*r*t^4 -29160*cOne^6*r^4*t -46656*cOne^6*r^3*t^2 -17496*cOne^6*r^2*t^3 +972*cOne^4*cTwo^12*r^2*t^3 +648*cOne^4*cTwo^12*r*t^4 +2592*cOne^4*cTwo^6*r^3*t^2 +1944*cOne^4*cTwo^6*r^2*t^3 +1620*cOne^4*r^4*t +1296*cOne^4*r^3*t^2 -162*cOne^3*cTwo^12*r^2*t^3 -216*cOne^3*cTwo^9*r^3*t^2 -324*cOne^3*cTwo^9*r^2*t^3 -108*cOne^3*cTwo^9*r*t^4 -432*cOne^3*cTwo^6*r^3*t^2 -270*cOne^3*cTwo^3*r^4*t -432*cOne^3*cTwo^3*r^3*t^2 -162*cOne^3*cTwo^3*r^2*t^3 -270*cOne^3*r^4*t -11664*cTwo^12*r^3*t^2 -17496*cTwo^12*r^2*t^3 -5832*cTwo^12*r*t^4 -29160*cTwo^6*r^4*t -46656*cTwo^6*r^3*t^2 -17496*cTwo^6*r^2*t^3 -17496*r^5 -29160*r^4*t -11664*r^3*t^2

def gradient (c₁ c₂ t : R) (v : Fin 3 → R) : Fin 3 → R :=
  ![-a8r c₁ c₂ (v 0) t*(v 1)-b256r c₁ c₂ (v 0) t,
    -1296*(v 1)^2-MixedPolarJacobian.a8 c₁ c₂ 1 (v 0) t,864*(v 2)]

lemma H_map {S : Type*} [CommRing S] (f : R →+* S)
    (c₁ c₂ t : R) (v : Fin 3 → R) :
    f (H c₁ c₂ t v)=H (f c₁) (f c₂) (f t) (fun i => f (v i)) := by
  simp only [H,MixedPolarJacobian.equation,MixedPolarJacobian.a8,MixedPolarJacobian.a432,MixedPolarJacobian.b256,MixedPolarJacobian.b432,
    map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
lemma gradient_map {S : Type*} [CommRing S] (f : R →+* S)
    (c₁ c₂ t : R) (v : Fin 3 → R) (i : Fin 3) :
    f (gradient c₁ c₂ t v i)=gradient (f c₁) (f c₂) (f t) (fun j => f (v j)) i := by
  fin_cases i <;> simp [gradient,a8r,b256r,MixedPolarJacobian.a8,MixedPolarJacobian.a432,map_ofNat]

def equations (c₁ c₂ : R) (k : Fin 2 → R) (i : Fin 13) : Coeff R :=
  (H (cp c₁) (cp c₂) X (curve k)).coeff i.val

lemma H_coefficientDeriv (c₁ c₂ : R) (k : Fin 2 → R) (j : Fin 13) :
    coefficientDeriv j (H (cp c₁) (cp c₂) X (curve k)) =
      gradient (cp c₁) (cp c₂) X (curve k) (slotCoordinate j)*X^slotDegree j := by
  unfold H MixedPolarJacobian.equation MixedPolarJacobian.a8 MixedPolarJacobian.b256 MixedPolarJacobian.a432 MixedPolarJacobian.b432
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    coefficientDeriv_ofNat,
    cp,coefficientDeriv_C,MvPolynomial.pderiv_C,Polynomial.C_0,coefficientDeriv_X,
    add_zero,curve_coefficientDeriv,smul_eq_mul]
  fin_cases j <;> simp [gradient,a8r,b256r,MixedPolarJacobian.a8,MixedPolarJacobian.a432,slotCoordinate,slotDegree] <;> ring
lemma equations_pderiv (c₁ c₂ : R) (k : Fin 2 → R) (i j : Fin 13) :
    MvPolynomial.pderiv j (equations c₁ c₂ k i)=
      (gradient (cp c₁) (cp c₂) X (curve k) (slotCoordinate j)*X^slotDegree j).coeff i.val := by
  rw [equations,← coefficientDeriv_coeff,H_coefficientDeriv]
lemma H_natDegree_le (c₁ c₂ : R) (k : Fin 2 → R) :
    (H (cp c₁) (cp c₂) X (curve k)).natDegree ≤ 12 := by
  unfold H MixedPolarJacobian.equation MixedPolarJacobian.a8 MixedPolarJacobian.b256 MixedPolarJacobian.a432 MixedPolarJacobian.b432 curve cv cp
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  compute_degree

lemma equations_eval {S : Type*} [CommRing S] (c₁ c₂ : R) (k : Fin 2 → R)
    (f : R →+* S) (v : Fin 13 → S) (i : Fin 13) :
    MvPolynomial.eval₂Hom f v (equations c₁ c₂ k i)=
      (H (C (f c₁)) (C (f c₂)) X (curveEval k f v)).coeff i.val := by
  change (MvPolynomial.eval₂Hom f v) ((H (cp c₁) (cp c₂) X (curve k)).coeff i.val) = _
  rw [← Polynomial.coeff_map]
  congr 2
  change (Polynomial.mapRingHom (MvPolynomial.eval₂Hom f v)) (H (cp c₁) (cp c₂) X (curve k)) = _
  rw [H_map]
  simp only [Polynomial.coe_mapRingHom,cp,Polynomial.map_C,
    Polynomial.map_X,MvPolynomial.eval₂Hom_C]
  rfl
lemma equations_pderiv_eval {S : Type*} [CommRing S] (c₁ c₂ : R) (k : Fin 2 → R)
    (f : R →+* S) (v : Fin 13 → S) (i j : Fin 13) :
    MvPolynomial.eval₂Hom f v (MvPolynomial.pderiv j (equations c₁ c₂ k i))=
      (gradient (C (f c₁)) (C (f c₂)) X (curveEval k f v) (slotCoordinate j)*X^slotDegree j).coeff i.val := by
  rw [equations_pderiv,← Polynomial.coeff_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
  congr 3
  change (Polynomial.mapRingHom (MvPolynomial.eval₂Hom f v))
    (gradient (cp c₁) (cp c₂) X (curve k) (slotCoordinate j)) = _
  rw [gradient_map]
  simp only [Polynomial.coe_mapRingHom,cp,Polynomial.map_C,
    Polynomial.map_X,MvPolynomial.eval₂Hom_C]
  rfl

end MixedPolarJacobianIncidence
