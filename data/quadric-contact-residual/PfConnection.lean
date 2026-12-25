import Proposal.PfAlt

/-! # Differentiating a scaled retraction in a logarithmic direction -/
set_option autoImplicit false
namespace PfaffianCurrent.Compare
open Matrix
noncomputable section
variable {R V W : Type} [CommRing R] [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

def deriv (D : Diff R) (A : Matrix V W R) := A.map D

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
theorem deriv_mul {T : Type} (D : Diff R) (A : Matrix V W R) (B : Matrix W T R) :
    deriv D (A * B) = deriv D A * B + A * deriv D B := by
  ext i j
  simp only [deriv, Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

def nabla (D : Diff R) (w : R) (Z A : Matrix V V R) :=
  deriv D A + Z * A - A * Z - w • A

theorem square (D : Diff R) (w b f : R) (Z A : Matrix V V R)
    (ha : A * A = (b * f) • (1 : Matrix V V R)) (hb : D b = (w+w)*b) :
    A * nabla D w Z A + nabla D w Z A * A = (b * D f) • (1 : Matrix V V R) := by
  have he : deriv D A * A + A * deriv D A = D (b*f) • (1 : Matrix V V R) := by
    rw [← deriv_mul, ha]
    ext i j
    by_cases h : i = j <;> simp [deriv, h]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hb, add_smul, show f * ((w+w)*b) = w*(b*f)+w*(b*f) by ring,
    add_smul] at he
  simp only [nabla, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ha, Matrix.mul_one]
  rw [← Matrix.mul_assoc A A Z, ha, Matrix.smul_mul, Matrix.one_mul]
  rw [eq_sub_of_add_eq he]
  simp only [smul_smul]
  abel

omit [DecidableEq V] [DecidableEq W] in
theorem differentiate (D : Diff R) (w : R) (Z A : Matrix V V R)
    (U B : Matrix W W R) (H : Matrix V W R) (hh : A * H = H * B) :
    nabla D w Z A * H - H * nabla D w U B =
    (deriv D H + Z * H - H * U) * B - A * (deriv D H + Z * H - H * U) := by
  have he := congrArg (deriv D) hh
  rw [deriv_mul, deriv_mul] at he
  simp only [nabla, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hh]
  rw [← Matrix.mul_assoc A H U, hh, Matrix.mul_assoc, eq_sub_of_add_eq he]
  abel

namespace Retract
variable (r : Retract R V W)
def jet (D : Diff R) (w f : R) (Z : Matrix V V R) (U : Matrix W W R)
    (hA : r.A * r.A = (r.b * f) • (1 : Matrix V V R))
    (hB : r.B * r.B = (r.b * f) • (1 : Matrix W W R))
    (hH : r.A * r.H = r.H * r.B) (hb : D r.b = (w+w)*r.b) : r.Letter where
  X := nabla D w Z r.A
  Y := nabla D w U r.B
  K := deriv D r.H + Z * r.H - r.H * U
  f := D f
  ax := square D w _ _ Z _ hA hb
  by' := square D w _ _ U _ hB hb
  move := differentiate D w _ _ _ _ _ hH

end Retract
end
end PfaffianCurrent.Compare
