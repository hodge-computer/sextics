import Proposal.GeometricProtectedPencilQuotient
import HodgeComputer.Constructions.CechDeRham.Local

/-! The protected pole-three form on the chart Z0=1 in the pencil v=lu.
The downstairs coordinates are ordered (x,w,y,b,l). -/
noncomputable section

namespace CycleQ2PencilMeromorphicForm
open HodgeComputer.CechDeRham MvPolynomial CycleQ2ProtectedPencilQuotient
open scoped KaehlerDifferential

variable {S : Type} [CommRing S] [Algebra ℂ S]

/-- The ordinary five-form in the displayed coordinate order. -/
def volume (x u y b v : S) : deRhamModule ℂ S 5 :=
  let d := KaehlerDifferential.D ℂ S
  exteriorPower.ιMulti S 5 ![d x, d u, d y, d b, d v]

private theorem update_last {M : Type*} (a b c d e z : M) :
    Function.update ![a,b,c,d,e] (4 : Fin 5) z = ![a,b,c,d,z] := by
  funext i
  fin_cases i <;> rfl

private theorem update_second {M : Type*} (a b c d e z : M) :
    Function.update ![a,b,c,d,e] (1 : Fin 5) z = ![a,z,c,d,e] := by
  funext i
  fin_cases i <;> rfl

theorem pencil_volume (x u y b l : S) :
    volume x u y b (l*u) = u • volume x u y b l := by
  let d := KaehlerDifferential.D ℂ S
  let alt := exteriorPower.ιMulti S 5 (M := Ω[S⁄ℂ])
  change alt ![d x,d u,d y,d b,d (l*u)] = _
  rw [d.leibniz, ← update_last _ _ _ _ (d l), alt.map_update_add,
    alt.map_update_smul, alt.map_update_smul, update_last, update_last]
  have hz := alt.map_eq_zero_of_eq ![d x,d u,d y,d b,d u] (i := 1) (j := 4) rfl (by decide)
  rw [hz, smul_zero, zero_add]
  rfl

theorem square_volume (x u y b l : S) :
    volume x (u^2) y b l = (2*u) • volume x u y b l := by
  let d := KaehlerDifferential.D ℂ S
  let alt := exteriorPower.ιMulti S 5 (M := Ω[S⁄ℂ])
  change alt ![d x,d (u^2),d y,d b,d l] = _
  rw [pow_two, d.leibniz, ← add_smul, ← two_mul, ← update_second _ (d u) _ _ _,
    alt.map_update_smul, update_second]
  rfl

theorem map_volume {T : Type} [CommRing T] [Algebra ℂ T] (f : S →ₐ[ℂ] T)
    (x u y b v : S) :
    deRhamMap f 5 (volume x u y b v) = volume (f x) (f u) (f y) (f b) (f v) := by
  apply Subtype.ext
  simp [volume, ExteriorAlgebra.ιMulti_apply, deRhamAlgMap_ι, kaehlerMap_D]

variable {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]

def weightedForm (x w y b l : K) : deRhamModule ℂ K 5 :=
  ((eval ![1,x,y,b,w] (numerator l)) / (2 * (eval ![1,x,y,b,w] (equation l)) ^ 3)) •
    volume x w y b l

def protectedForm (x u y b v : L) : deRhamModule ℂ L 5 :=
  (aeval ![1,x,u,y,b,v] HodgeSubmission.A /
    (aeval ![1,x,u,y,b,v] HodgeSubmission.F) ^ 3) • volume x u y b v

/-- Descent of the ambient meromorphic five-form, including its normalization. -/
theorem pull_weightedForm (f : K →ₐ[ℂ] L) (x w y b l : K) (u : L) (hu : f w = u^2) :
    deRhamMap f 5 (weightedForm x w y b l) =
      protectedForm (f x) u (f y) (f b) (f l * u) := by
  let z := ![1,f x,u,f y,f b,f l * u]
  have ha : f (eval ![1,x,y,b,w] (numerator l)) = aeval z HodgeSubmission.A := by
    simp [z, numerator, HodgeSubmission.A, hu]
    ring
  have hf : f (eval ![1,x,y,b,w] (equation l)) = aeval z HodgeSubmission.F := by
    simp [z, equation, HodgeSubmission.F, hu, AlgHom.commutes]
    ring
  rw [weightedForm, protectedForm, deRhamMap_smul, map_volume, hu, square_volume, pencil_volume,
    map_div₀, map_mul, map_ofNat, map_pow, ha, hf, smul_smul, smul_smul]
  congr 1
  change _ / (2 * _ ^ 3) * (2*u) = _ / _ ^ 3 * u
  have htwo : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using ((map_ne_zero (algebraMap ℂ L)).mpr (two_ne_zero : (2 : ℂ) ≠ 0))
  rw [div_mul_eq_div_div_swap, ← mul_assoc, div_mul_cancel₀ _ htwo]

/-- Pulling back a primitive on the weighted chart gives a primitive for the protected form. -/
theorem protected_exact_of_weighted_primitive (f : K →ₐ[ℂ] L) (x w y b l : K) (u : L)
    (hu : f w = u^2) (η : deRhamModule ℂ K 4)
    (hη : deRhamDiff ℂ K 4 η = weightedForm x w y b l) :
    deRhamDiff ℂ L 4 (deRhamMap f 4 η) = protectedForm (f x) u (f y) (f b) (f l * u) := by
  rw [← deRhamMap_diff, hη, pull_weightedForm f x w y b l u hu]

end CycleQ2PencilMeromorphicForm
#print axioms CycleQ2PencilMeromorphicForm.pull_weightedForm
