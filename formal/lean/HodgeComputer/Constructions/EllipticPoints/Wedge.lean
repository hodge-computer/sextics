import HodgeComputer.Constructions.EllipticPoints.Volume

/-!
# Pullback and differentiation of coordinate wedges

No independence of the coordinates is required. In particular these
identities apply both before and after restricting to a hypersurface.
-/

noncomputable section
namespace EllipticPoints.Forms
open HodgeComputer.CechDeRham

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {n : ℕ}

theorem map_volume (φ : A →ₐ[k] B) (x : Fin n → A) :
    deRhamMap φ n (volume k x) = volume k (φ ∘ x) := by
  apply Subtype.ext
  rw [deRhamMap_coe]
  change deRhamAlgMap φ (ExteriorAlgebra.ιMulti A n (KaehlerDifferential.D k A ∘ x)) =
    ExteriorAlgebra.ιMulti B n (KaehlerDifferential.D k B ∘ (φ ∘ x))
  induction n with
  | zero => rw [ExteriorAlgebra.ιMulti_zero_apply, ExteriorAlgebra.ιMulti_zero_apply, map_one]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply, map_mul,
      Function.comp_apply, deRhamAlgMap_ι, kaehlerMap_D]
    exact congrArg (_ * ·) (ih (Matrix.vecTail x))

/-- Wedge the differential of an input with the fixed ordered volume. -/
def normal (k : Type) [CommRing k] [Algebra k A] (x : Fin n → A) :
    Derivation k A (deRhamModule k A (n+1)) :=
  let f := (exteriorPower.ιMulti (M := Ω[A⁄k]) A (n+1)).curryLeft
  let L : Ω[A⁄k] →ₗ[A] deRhamModule k A (n+1) :=
    { toFun := fun a => f a (KaehlerDifferential.D k A ∘ x)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  L.compDer (KaehlerDifferential.D k A)

theorem normal_apply (x : Fin n → A) (a : A) :
    normal k x a = volume k (Matrix.vecCons a x) := by
  change exteriorPower.ιMulti (M := Ω[A⁄k]) A (n+1)
    (Matrix.vecCons (KaehlerDifferential.D k A a) (KaehlerDifferential.D k A ∘ x)) =
      exteriorPower.ιMulti (M := Ω[A⁄k]) A (n+1) _
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

theorem normal_coord (k : Type) [CommRing k] [Algebra k A] (x : Fin n → A) (i : Fin n) :
    normal k x (x i) = 0 := by
  rw [normal_apply]
  apply (exteriorPower.ιMulti (M := Ω[A⁄k]) A (n+1)).map_eq_zero_of_eq (i := 0) (j := i.succ)
  · simp
  · exact (Fin.succ_ne_zero i).symm

theorem diff_normal (k : Type) [CommRing k] [Algebra k A] (x : Fin n → A) (a : A) :
    deRhamDiff k A n (a • volume k x) = normal k x a := by
  rw [diff_smul_volume, normal_apply]

end EllipticPoints.Forms
