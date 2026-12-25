import Proposal.DelPezzo

/-!
# Six Taylor equations in the six jets

Allow a free additive constant in each equation after the first.
The Jacobian is obtained by applying the same differentiation formula
as in the divergence argument, now differentiating only a jet.

Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace CyclicTriple.Directions

open ResidueCalculus Polynomial

def endpoint (i : I) : MvPolynomial I Base :=
  MvPolynomial.C (MvPolynomial.X i)

def equations (i : I) : MvPolynomial I Base :=
  (path (MvPolynomial.C coupling) endpoint MvPolynomial.X).coeff (i.val+1) +
    MvPolynomial.C (param i)

private theorem partial_motion {R : Type} [CommRing R] (D : Derivation ℤ R R)
    (u : I → R) (j l : I) (hu : ∀ m, D (u m) = if m = j then 1 else 0) :
    motion D u 0 l =
      if l = j then 1 else 0 := by
  fin_cases l <;> simp [motion, hu]

theorem partial_equations (i j : I) :
    MvPolynomial.pderiv j (equations i) = J (MvPolynomial.C coupling) endpoint
      MvPolynomial.X i j := by
  have hc (i : I) : integerPartial j (endpoint i) = 0 := integerPartial_C _ _
  have hh (m : I) : integerPartial (R := Base) j (MvPolynomial.X m) =
      if m = j then 1 else 0 := by simp [Pi.single_apply]
  have hm (l : I) := partial_motion (integerPartial (R := Base) j) MvPolynomial.X j l hh
  have h := motion_row (integerPartial j) (MvPolynomial.C coupling) endpoint MvPolynomial.X 0
    (integerPartial_C _ _) ((hc _).trans (zero_mul _).symm)
    ((hc _).trans (zero_mul _).symm) (hc _) ((hc _).trans (zero_mul _).symm) i
  rw [equations, map_add, MvPolynomial.pderiv_C, add_zero]
  change MvPolynomial.pderiv j ((path (MvPolynomial.C coupling) endpoint MvPolynomial.X).coeff _) =
    (∑ l, J (MvPolynomial.C coupling) endpoint MvPolynomial.X i l *
      motion (integerPartial j) MvPolynomial.X 0 l) + _ * integerPartial j (endpoint 2) + _ +
      _ * (3*(endpoint 5)^2 * integerPartial j (endpoint 5)) at h
  simpa [hm, hc] using h

variable {L : Type} [CommRing L]

theorem eval_equations (f : Base →+* L) (u : I → L) (i : I) :
    MvPolynomial.eval₂Hom f u (equations i) =
      (path (f coupling) (fun l => f (MvPolynomial.X l)) u).coeff (i.val+1) +
        f (param i) := by
  rw [equations, map_add, ← coeff_map]
  simp [path, form, ca, cs, cz, endpoint]

theorem eval_jacobian (f : Base →+* L) (u : I → L) :
    (fun i j : I => MvPolynomial.eval₂Hom f u (MvPolynomial.pderiv i (equations j))) =
      (J (f coupling) (fun l => f (MvPolynomial.X l)) u).transpose := by
  funext i j
  rw [partial_equations, Matrix.transpose_apply]
  unfold J jac
  rw [← coeff_map]
  fin_cases i <;> simp [columns, ga, gs, gz, da, ds, dz, ca, cs, cz, endpoint]

end CyclicTriple.Directions
end

/-!
# A simple solution over the affine parameter space

At this endpoint the path is just 2 + (5/7) t³ + t⁶.
The auxiliary coefficients cancel its last two terms.

Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace CyclicTriple.Directions

open Polynomial ResidueCalculus

private def x : I → ℂ := ![0,1,0,0,0,1]
private def u : I → ℂ := ![1,0,0,0,0,0]
private def c : I → ℂ := ![0,0,-(5/7),0,0,-1]

private def specialize : Base →+* ℂ :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval c) x

private theorem seed_equations (i : I) :
    MvPolynomial.eval₂Hom specialize u (equations i) = 0 := by
  rw [eval_equations]
  have hp : path (5/7 : ℂ) x u = 1 + C (5/7 : ℂ)*X^3 + (X^6 + 1) := by
    simp [path, form, ca, cs, cz, x, u]
  have hc : specialize coupling = 5/7 := by simp [specialize, coupling]
  have hx : (fun j : I => specialize (MvPolynomial.X j)) = x := by
    funext j
    simp [specialize]
  rw [hc, hx, hp]
  fin_cases i <;> norm_num [coeff_one, coeff_X_pow, coeff_C_mul, param, specialize, c]

private def seedMatrix : Matrix I I ℂ :=
  !![0,3,0,2,0,0;
     0,0,3,0,2,0;
     15/7,0,0,0,0,2;
     0,0,0,5/7,0,0;
     0,0,0,0,5/7,0;
     6,0,0,0,0,5/7]

private theorem seed_J : J (5/7 : ℂ) x u = seedMatrix := by
  have ha : ga (5/7 : ℂ) x u = C (15/7 : ℂ)*X^2 + C (6 : ℂ)*X^5 := by
    have eq : (15/7 : ℂ) = 5/7*3 := by norm_num
    rw [eq]
    simp [Polynomial.C_ofNat, ga, da, x, u, ca, cs, cz]
    ring
  have hs : gs (5/7 : ℂ) x u = C (3 : ℂ) := by simp [Polynomial.C_ofNat, gs, ds, x, u, ca, cs, cz]
  have hz : gz (5/7 : ℂ) x u = C (2 : ℂ) + C (5/7 : ℂ)*X^3 := by
    simp [Polynomial.C_ofNat, gz, dz, x, u, ca, cs, cz]
  unfold J
  rw [ha, hs, hz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jac, columns, seedMatrix, coeff_mul_X_pow', coeff_C_mul, coeff_X_pow, coeff_C]

private def seedInverse : Matrix I I ℂ :=
  !![0,0,-35/513,0,0,98/513;
     1/3,0,0,-14/15,0,0;
     0,1/3,0,0,-14/15,0;
     0,0,0,7/5,0,0;
     0,0,0,0,7/5,0;
     0,0,98/171,0,0,-35/171]

private theorem seed_inverse : seedMatrix * seedInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, seedMatrix, seedInverse]

private theorem seed_jacobian :
    IsUnit (Matrix.det (fun i j : I => MvPolynomial.eval₂Hom specialize u
      (MvPolynomial.pderiv i (equations j)))) := by
  rw [eval_jacobian, Matrix.det_transpose]
  have hc : specialize coupling = 5/7 := by simp [specialize, coupling]
  have hx : (fun j : I => specialize (MvPolynomial.X j)) = x := by
    funext j
    simp [specialize]
  rw [hc, hx, seed_J]
  exact Matrix.isUnit_det_of_right_inverse seed_inverse

theorem nonempty_seed : Nontrivial (SquareEtaleRing equations) := by
  let : Algebra Base ℂ := specialize.toAlgebra
  exact square_system_jacobian_nontrivial equations u seed_equations seed_jacobian

end CyclicTriple.Directions
end

/-!
# The finite extension carrying a simple jet

Apply generic lifting at the simple point, with both the ambient point
and the five auxiliary coefficients in the base. Only the jet lives
in the finite extension.

Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace CyclicTriple.Directions
open ResidueCalculus

theorem lifted {P : Prop} (solve : ∀ (L : Type) [Field L] [CharZero L] [Algebra K L]
    [Module.Finite K L] [Algebra.IsSeparable K L] (u : I → L),
    let f := (algebraMap K L).comp (algebraMap Base K)
    let x := fun i : I => f (MvPolynomial.X i)
    (∀ i : I, (path (f coupling) x u).coeff (i.val+1) + f (param i) = 0) →
      IsUnit (J (f coupling) x u).det → P) : P := by
  let := nonempty_seed
  obtain ⟨M, hm, hfin, hsep, heq, hj⟩ :=
    squareGeneric_exists_fieldFactor equations (IsFractionRing.injective Base K)
  let L := (SquareGenericAlgebra K equations) ⧸ M
  let : Field L := Ideal.Quotient.field M
  let : CharZero L := charZero_of_injective_ringHom (f := algebraMap K L)
    (algebraMap K L).injective
  let u : I → L := squareGenericCoordinates equations M
  have hf : (algebraMap K L).comp (algebraMap Base K) = algebraMap Base L := by
    apply RingHom.ext
    intro p
    exact (IsScalarTower.algebraMap_apply Base K L p).symm
  refine solve L u ?_ ?_
  · intro i
    rw [hf, ← eval_equations]
    exact heq i
  ·
    rw [hf, ← Matrix.det_transpose, ← eval_jacobian]
    exact hj

end CyclicTriple.Directions
