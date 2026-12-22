import Proposal.Mean
import Proposal.Components
import Proposal.PackedField

/-! Match the cleared table weights with the coefficients on either sheet. -/

set_option autoImplicit false
noncomputable section
namespace Reflection408
open MvPolynomial ReflectionLift Powers

theorem works (r : K)
    (f : Frame E Y P Q (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) (φ (X 4)) (φ (X 5)) r)
    (hne : vH φ r ≠ 0) :
    Works (vI r/(φ g*vH φ r)) (vJ r/vH φ r) (vB r/vH φ r) (vT r/vH φ r) := by
  let x := φ (X 0)
  let y := φ (X 1)
  let w := φ (X 2)
  let a := φ (X 3)
  let b := φ (X 4)
  let t := φ (X 5)
  let v := aff x y w a b r
  have hf : φ HodgeSubmission.F = sextic x y w a b t := by
    simp only [HodgeSubmission.F, sextic, x, y, w, a, b, t, map_add, map_mul, map_pow]
    ring
  have ha : φ HodgeSubmission.A = x^3*a*b*t := by
    simp only [HodgeSubmission.A, x, a, b, t, map_mul, map_pow]
  have hr : r^2 = -φ g := by rw [f.root, g, map_add, map_pow, map_pow]
  have hi : vI r/(φ g*vH φ r) = -vI r/(r^2*vH φ r) := by
    rw [hr, neg_mul, neg_div_neg_eq]
  rw [Works, hf, ha, hi]
  refine f.packed (a*b) (-Z x y a b r) (v 0) (v 1) (v 2) (v 3)
    (value φ eH r) (vH φ r) (vNA φ r) (vNB φ r) (vNC φ r) (vND φ r)
    (vJ r) (vB r) (vT r) (-vI r) rfl ?_ ?_ rfl rfl rfl (x_ne 1) hne rfl
    ?_ ?_ ?_ ?_ rfl rfl rfl ?_
  · dsimp [Z, x, y, a, b]
    ring
  · rw [neg_mul, neg_mul, neg_mul, neg_div_neg_eq]
    rfl
  · dsimp only [vNA, liftForm]
    apply congrArg (· * _)
    norm_num [value, val, eH, eNA]
    field_simp [f.root_ne, f.a_ne, f.b_ne]
  · dsimp only [vNB, liftForm]
    apply congrArg (· * _)
    norm_num [value, val, eH, eNB]
    field_simp [f.root_ne, f.a_ne, f.b_ne]
  · dsimp only [vNC, liftForm]
    apply congrArg (· * _)
    norm_num [value, val, eH, eNC]
    field_simp [f.root_ne, f.a_ne, f.b_ne]
  · dsimp only [vND, liftForm]
    apply congrArg (· * _)
    norm_num [value, val, eH, eND]
    field_simp [f.root_ne, f.w_ne]
  · dsimp [vI, a, b]
    ring

end Reflection408
