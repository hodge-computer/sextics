import HodgeComputer.Constructions.EllipticPoints.LogPresentation

/-!
# The highest pole of a differential form

If dω has at most a simple pole and fⁿ⁺¹ω is regular, differentiating
after clearing denominators forces df ∧ (fⁿ⁺¹ω) to be divisible by f.
Contraction by D with Df = 1 then splits the numerator.
-/

noncomputable section
namespace EllipticPoints.Poincare
open HodgeComputer.CechDeRham

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {p n : ℕ}

def divNat (n : ℕ) (x : Ω A p) : Ω A p := ((↑(n+1) : ℂ)⁻¹) • x

theorem divNat_mul (n : ℕ) (x : Ω A p) : divNat n ((n+1 : ℕ) • x) = x := by
  rw [divNat,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (by norm_cast),one_smul]

theorem mul_divNat (n : ℕ) (x : Ω A p) : (n+1 : ℕ) • divNat n x = x := by
  rw [divNat,smul_comm]
  exact divNat_mul n x

theorem wedge_neg (f : A) (x : Ω A p) : wedge f (-x) = -wedge f x :=
  Subtype.ext (mul_neg _ _)

theorem wedge_divNat (f : A) (n : ℕ) (x : Ω A p) :
    wedge f (divNat n x) = divNat n (wedge f x) := by
  rw [divNat,divNat,← algebraMap_smul A, wedge_mul, algebraMap_smul]

theorem interior_mul (D : Derivation ℂ A A) (f : A) (x : Ω A (p+1)) :
    interior D (f • x) = f • interior D x :=
  Subtype.ext (map_smul (Interior.contract D) f x.val)

/-- Data of a smooth equation on a chart and an injective localization
of its differential forms. The fraction and injectivity fields are
discharged from localization and freeness in the application. -/
structure Patch (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] where
  f : A
  j : A →ₐ[ℂ] B
  D : Derivation ℂ A A
  normal : D f = 1
  unit : IsUnit (j f)
  inj (q : ℕ) : Function.Injective (deRhamMap j q)
  fraction (q : ℕ) (x : Ω B q) : ∃ m : ℕ, ∃ a : Ω A q, j f ^ m • x = deRhamMap j q a

namespace Patch
variable (T : Patch A B)

def Order (n : ℕ) (ω : Ω B p) : Prop :=
  ∃ a : Ω A p, T.j T.f ^ n • ω = deRhamMap T.j p a

def Simple (ω : Ω B p) : Prop := ∃ a : Ω A p, T.j T.f • ω = deRhamMap T.j p a

theorem leading {ω : Ω B (p+1)} {γ : Ω A (p+1)} {κ : Ω A (p+1+1)}
    (ho : T.j T.f ^ (n+1) • ω = deRhamMap T.j _ γ)
    (hd : T.j T.f • d ω = deRhamMap T.j _ κ) :
    (n+1 : ℕ) • wedge T.f γ = T.f • (d γ - T.f^n • κ) := by
  apply T.inj
  rw [map_nsmul,wedge_map,← ho,wedge_mul,deRhamMap_smul,map_sub,← d_map,
    ← ho,diff_pow,deRhamMap_smul,map_pow,← hd,smul_smul (T.j T.f ^ n),← pow_succ,
    add_sub_cancel_right,smul_comm (T.j T.f) (n+1 : ℕ),smul_smul,← pow_succ']

theorem split_numerator {ω : Ω B (p+1)} {γ : Ω A (p+1)}
    (ho : T.j T.f ^ (n+1) • ω = deRhamMap T.j _ γ)
    (hd : T.Simple (d ω)) :
    ∃ a : Ω A p, ∃ b : Ω A (p+1), γ = num T.f a b := by
  obtain ⟨κ,hκ⟩ := hd
  have h := congrArg (divNat n) (T.leading ho hκ)
  rw [divNat_mul,divNat,smul_comm _ T.f] at h
  refine ⟨interior T.D γ,interior T.D (divNat n (d γ - T.f^n • κ)),?_⟩
  refine (split T.f T.D T.normal γ).trans ?_
  rw [h,interior_mul]
  rfl

theorem lower_diff {a : Ω B p} {ζ : Ω B p} (f : B) (he : f^(n+1) • ζ = a) :
    f^(n+2) • d ζ = f • d a - (n+1 : ℕ) • wedge f a := by
  rw [← he,diff_pow,smul_add,smul_comm f (n+1 : ℕ),smul_smul,← pow_succ',smul_smul,
    ← pow_succ',wedge_mul,add_sub_cancel_left]

theorem lower {ω : Ω B (p+1)} (ho : T.Order (n+2) ω) (hd : T.Simple (d ω)) :
    ∃ ζ : Ω B p, T.Order (n+1) (ω - d ζ) := by
  obtain ⟨γ,hγ⟩ := ho
  obtain ⟨a,b,rfl⟩ := T.split_numerator hγ hd
  let a' := -divNat n a
  obtain ⟨u,hu⟩ := (T.unit.pow (n+1)).exists_right_inv
  let ζ := u • deRhamMap T.j _ a'
  have hζ : T.j T.f ^ (n+1) • ζ = deRhamMap T.j _ a' := by
    unfold ζ
    rw [smul_smul,hu,one_smul]
  refine ⟨ζ,b - d a',T.unit.smul_left_cancel.mp ?_⟩
  rw [smul_smul,← pow_succ',smul_sub,hγ,lower_diff _ hζ,← wedge_map,← map_nsmul,
    d_map,num,map_add,map_sub,deRhamMap_smul,smul_sub]
  have ha : (n+1 : ℕ) • wedge T.f a' = -wedge T.f a := by
    rw [show a' = -divNat n a from rfl,wedge_neg,wedge_divNat,smul_neg,mul_divNat]
  rw [ha,map_neg]
  abel

end Patch
end EllipticPoints.Poincare
