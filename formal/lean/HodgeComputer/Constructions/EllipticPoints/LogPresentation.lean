import HodgeComputer.Constructions.EllipticPoints.NormalForms

/-!
# Logarithmic presentations

For j : A → B inverting f, a form ω on B is presented by regular forms
α, β on A when f ω = df ∧ α + f β. The residue in a ring C on f = 0 is
the image of α. We prove uniqueness, additivity, and the sign of d here.
-/

noncomputable section
namespace EllipticPoints.Poincare
open HodgeComputer.CechDeRham Interior

variable {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing C] [Algebra ℂ C] {p : ℕ}

def num (f : A) (a : Ω A p) (b : Ω A (p+1)) : Ω A (p+1) := wedge f a + f • b

theorem num_val (f : A) (a : Ω A p) (b : Ω A (p+1)) :
    (num f a b).val = logNum f a.val b.val := rfl

theorem num_add (f : A) (a a' : Ω A p) (b b' : Ω A (p+1)) :
    num f (a+a') (b+b') = num f a b + num f a' b' := by
  apply Subtype.ext
  simp only [Submodule.coe_add,num_val,logNum,mul_add,smul_add]
  abel

theorem num_neg (f : A) (a : Ω A p) (b : Ω A (p+1)) :
    num f (-a) (-b) = -num f a b := by
  apply Subtype.ext
  simp only [Submodule.coe_neg,num_val,logNum,mul_neg,smul_neg]
  abel

theorem num_c (f : A) (k : ℂ) (a : Ω A p) (b : Ω A (p+1)) :
    num f (k • a) (k • b) = k • num f a b := by
  rw [show k • a = algebraMap ℂ A k • a from (algebraMap_smul A k a).symm]
  rw [num,wedge_mul,algebraMap_smul,smul_comm f k,num,smul_add]

/-- A presentation in the actual localized module. -/
def Log (j : A →ₐ[ℂ] B) (f : A) (ω : Ω B (p+1)) (a : Ω A p) (b : Ω A (p+1)) : Prop :=
  j f • ω = deRhamMap j _ (num f a b)

namespace Log
variable {j : A →ₐ[ℂ] B} {f : A} {ω ω' : Ω B (p+1)} {a a' : Ω A p} {b b' : Ω A (p+1)}

theorem add (h : Log j f ω a b) (g : Log j f ω' a' b') :
    Log j f (ω+ω') (a+a') (b+b') := by
  unfold Log at *
  rw [smul_add,h,g,num_add,map_add]

theorem neg (h : Log j f ω a b) : Log j f (-ω) (-a) (-b) := by
  unfold Log at *
  rw [smul_neg,h,num_neg,map_neg]

theorem sub (h : Log j f ω a b) (g : Log j f ω' a' b') :
    Log j f (ω-ω') (a-a') (b-b') := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem smul (h : Log j f ω a b) (k : ℂ) : Log j f (k • ω) (k • a) (k • b) := by
  unfold Log at *
  rw [smul_comm (j f) k,h,num_c,map_smul]

theorem regular (j : A →ₐ[ℂ] B) (f : A) (b : Ω A (p+1)) :
    Log j f (deRhamMap j _ b) (0 : Ω A p) b := by
  have h : wedge f (0 : Ω A p) = 0 := Subtype.ext (mul_zero _)
  rw [Log,num,h,zero_add,deRhamMap_smul]

theorem zero (j : A →ₐ[ℂ] B) (f : A) (p : ℕ) :
    Log j f 0 (0 : Ω A p) 0 := by simpa using regular j f (0 : Ω A (p+1))

theorem restrict (h : Log j f ω a b) (u : B) (hu : j f * u = 1) :
    ω.val = onComplement j u (logNum f a.val b.val) := by
  have e := congrArg (u • ·) (show _ = _ from h)
  rw [smul_smul,mul_comm u,hu,one_smul] at e
  exact congrArg Subtype.val e

theorem diff (h : Log j f ω a b) (hu : IsUnit (j f)) : Log j f (d ω) (-d a) (d b) := by
  obtain ⟨u,he⟩ := hu.exists_right_inv
  apply (show ∀ {x : Ω B (p+1+1)} {y : Ω A (p+1)} {z : Ω A (p+1+1)},
      x.val = onComplement j u (logNum f y.val z.val) → Log j f x y z from by
    intro x y z hx
    apply Subtype.ext
    change j f • x.val = deRhamAlgMap j (logNum f y.val z.val)
    rw [hx,onComplement,smul_smul,he,one_smul])
  change deRhamTotalDiff ℂ B ω.val = _
  rw [h.restrict u he,d_onComplement he]
  rfl

theorem unique (h : Log j f ω a b) (g : Log j f ω a' b')
    (hinj : Function.Injective (deRhamMap j (p+1)))
    (r : A →ₐ[ℂ] C) (hr : r f = 0) (D : Derivation ℂ A A) (hD : D f = 1) :
    deRhamMap r p a = deRhamMap r p a' := by
  have e := hinj (Eq.trans (Eq.symm h) g)
  have eq : logNum f a.val b.val = logNum f a'.val b'.val := congrArg Subtype.val e
  exact Subtype.ext (logRes_unique (D := D) (a := 1) hr (by rw [hD,map_one,one_mul]) eq)

end Log
end EllipticPoints.Poincare
