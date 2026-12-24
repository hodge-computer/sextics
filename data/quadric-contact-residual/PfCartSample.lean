import Proposal.PfCartDigit
import Proposal.PfChartDirections

/-!
# Pointwise evaluation of the Schur determinant

The columns of the Jacobian are evaluated by the same square-zero
extension as in the computation of the forty presentation coordinates.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Pivot.Sample
open Matrix Polynomial PfaffianCurrent.Separation.Presentation
noncomputable section

variable {R : Type*} [CommRing R]

def value (x : Fin 6 → R) (w : Input R) (t : R) : Fin 8 → R :=
  let z := ![x 0^2 + x 3^2, x 1^2 + x 4^2, x 2^2, x 5^2]
  let p := ![x 0*x 3, x 1*x 4, x 2*x 5]
  let M := skewBlock (w 0) t p (atN z w)
  let u := x 0^2 - x 3^2
  let v := w 41*(x 1^2 - x 4^2)
  schur M (x 1*x 4) t (u+v) ((u-v)*atForm z (r w))

abbrev JetAt (A : Type*) [CommRing A] := TrivSqZeroExt A A

def direction (j : Fin 8) (i : Fin 42) : ℤ :=
  if j = 6 then frame 40 i else if j = 7 then frame 41 i else 0

def raw (R : Type*) [CommRing R] (j : Fin 8) (i : Fin 42) : JetAt R :=
  (center i, direction j i)

def gx (x : Fin 6 → R) (j : Fin 8) (k : Fin 6) : JetAt R :=
  (x k, if j = k.castSucc.castSucc then 1 else 0)

def inverse (R : Type*) [CommRing R] (j : Fin 8) : JetAt R := (1, -(raw R j 0).snd)

def sample (x : Fin 6 → R) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j => (value (gx x j) (raw R j) (inverse R j) i).snd

def weight : Fin 6 → ℕ := ![7,1,49,343,0,2401]
def Z : Fin 6 → ℤ[X] := fun i => X ^ weight i

end
end PfaffianCurrent.Pivot.Sample

/-!
## Evaluation of the first-jet matrix by a change of ring
-/

namespace PfaffianCurrent.Pivot.Sample
open Matrix PfaffianCurrent.Separation.Presentation
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

def mapJet (f : R →+* S) : JetAt R →+* JetAt S where
  toFun x := (f x.fst,f x.snd)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add f a.fst b.fst
    · exact map_add f a.snd b.snd
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul f a.fst b.fst
    · change f (a.fst * b.snd + a.snd * b.fst) = f a.fst * f b.snd + f a.snd * f b.fst
      rw [map_add,map_mul,map_mul]

theorem map_block (f : R →+* S) (a t : R) (p : Fin 3 → R) (m : Fin 3 → Fin 3 → R) :
    (skewBlock a t p m).map f = skewBlock (f a) (f t) (f ∘ p) (fun i j => f (m i j)) := by
  unfold skewBlock
  rw [map_skew]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [last]

theorem map_minor (f : R →+* S) (M : Matrix (Fin 6) (Fin 6) R) (i j : Fin 6) :
    f (minor M i j) = minor (M.map f) i j := by simp [minor]

theorem map_schur (f : R →+* S) (M : Matrix (Fin 6) (Fin 6) R) (a t q r : R) (i : Fin 8) :
    f (schur M a t q r i) = schur (M.map f) (f a) (f t) (f q) (f r) i := by
  fin_cases i <;> simp [schur, map_minor]

theorem map_value (f : R →+* S) (x : Fin 6 → R) (w : Input R) (t : R) (i : Fin 8) :
    f (value x w t i) = value (f ∘ x) (f ∘ w) (f t) i := by
  have hp : f ∘ ![x 0*x 3,x 1*x 4,x 2*x 5] =
      ![f (x 0)*f (x 3), f (x 1)*f (x 4), f (x 2)*f (x 5)] := by
    ext j
    fin_cases j <;> simp
  unfold value
  rw [map_schur, map_block, hp]
  simp [atN, atForm, r, n]
  rfl

theorem map_sample (f : R →+* S) (x : Fin 6 → R) :
    f (sample x).det = (sample (f ∘ x)).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  have hx : mapJet f ∘ gx x j = gx (f ∘ x) j := by
    funext k
    apply TrivSqZeroExt.ext
    · rfl
    · change f (if j = k.castSucc.castSucc then 1 else 0) = if j = k.castSucc.castSucc then 1 else 0
      split <;> simp
  have hw : mapJet f ∘ raw R j = raw S j := by
    funext k
    apply TrivSqZeroExt.ext
    · exact map_intCast f (center k)
    · exact map_intCast f (direction j k)
  have ht : mapJet f (inverse R j) = inverse S j := by
    apply TrivSqZeroExt.ext
    · exact map_one f
    · change f (-(direction j 0 : R)) = -(direction j 0 : S)
      rw [map_neg,map_intCast]
  change (mapJet f (value (gx x j) (raw R j) (inverse R j) i)).snd =
    (value (gx (f ∘ x) j) (raw S j) (inverse S j) i).snd
  rw [map_value, hx, hw, ht]

end
end PfaffianCurrent.Pivot.Sample
