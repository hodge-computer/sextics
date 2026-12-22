import HodgeTarget
import HodgeComputer.Constructions.FermatCover.FermatBase

/-! Weighted homogeneous expressions on the quadratic cover. Evaluation at
(0,0,0,0,1,i) is recorded alongside the values on the two generic sheets. -/

noncomputable section
namespace Reflection408
open HodgeComputer MvPolynomial

abbrev Poly := MvPolynomial (Fin 6) ℂ
def base : Fin 6 → ℂ := ![0,0,0,0,1,Complex.I]
def g : Poly := X 0 ^ 6 + X 5 ^ 6

theorem base_g : eval base g = -1 := by
  simp [g, base, show Complex.I ^ 6 = -1 by
    rw [show 6 = 2*3 by decide, pow_mul, Complex.I_sq]; norm_num]

theorem base_F : eval base HodgeSubmission.F = 0 := by
  simp [HodgeSubmission.F, base, show Complex.I ^ 6 = -1 by
    rw [show 6 = 2*3 by decide, pow_mul, Complex.I_sq]; norm_num]

theorem primeF : Prime HodgeSubmission.F := by
  exact (FermatCover.physicalSextic_irreducible .paired Complex.I (by
    rw [show 6 = 2*3 by decide, pow_mul, Complex.I_sq]; norm_num)).prime

theorem homF : HodgeSubmission.F.IsHomogeneous 6 :=
  FermatCover.physicalSextic_isHomogeneous .paired

theorem hg : Homogeneous g 6 := by
  apply Homogeneous.of_isHomogeneous
  exact ((isHomogeneous_X _ _).pow 6).add ((isHomogeneous_X _ _).pow 6)

variable {K : Type*} [Field K] (φ : Poly →+* K)

/-- An expression of degree n on the two sheets, with its value in a test fiber. -/
def Sheet (n : ℤ) (f : K → K) (u : ℂ → ℂ) : Prop :=
  ∃ P Q : Poly, Homogeneous P n ∧ Homogeneous Q (n-3) ∧
    (∀ r : K, r^2 = -φ g → f r = φ P + r*φ Q) ∧
    ∀ r : ℂ, r^2 = 1 → u r = eval base P + r*eval base Q

theorem Sheet.var (i : Fin 6) : Sheet φ 1 (fun _ => φ (X i)) (fun _ => base i) := by
  refine ⟨X i, 0, Homogeneous.of_isHomogeneous (isHomogeneous_X _ _),
    homogeneous_zero _, ?_, ?_⟩ <;> simp

theorem Sheet.root : Sheet φ 3 id id := by
  refine ⟨0, 1, homogeneous_zero _, ?_, ?_, ?_⟩
  · exact Homogeneous.of_isHomogeneous (isHomogeneous_one _ _)
  · simp
  · simp

theorem Sheet.int (c : ℤ) : Sheet φ 0 (fun _ => (c : K)) (fun _ => (c : ℂ)) := by
  refine ⟨C (c : ℂ), 0, Homogeneous.of_isHomogeneous (isHomogeneous_C _ _), homogeneous_zero _,
    ?_, ?_⟩ <;> simp

variable {φ} {n m : ℤ} {f h : K → K} {u v : ℂ → ℂ}

theorem Sheet.add (hf : Sheet φ n f u) (hh : Sheet φ n h v) :
    Sheet φ n (fun r => f r + h r) (fun r => u r + v r) := by
  obtain ⟨a,b,ha,hb,he,hp⟩ := hf
  obtain ⟨c,d,hc,hd,he',hp'⟩ := hh
  exact ⟨a+c,b+d,ha.add hc,hb.add hd,
    fun r hr => by dsimp; rw [he r hr, he' r hr, map_add, map_add]; ring,
    fun r hr => by dsimp; rw [hp r hr, hp' r hr, map_add, map_add]; ring⟩

theorem Sheet.mul (hf : Sheet φ n f u) (hh : Sheet φ m h v) :
    Sheet φ (n+m) (fun r => f r * h r) (fun r => u r * v r) := by
  obtain ⟨a,b,ha,hb,he,hp⟩ := hf
  obtain ⟨c,d,hc,hd,he',hp'⟩ := hh
  refine ⟨a*c + C (-1)* (g*(b*d)), a*d+b*c, (ha.mul hc).add ?_, ?_, ?_, ?_⟩
  · convert (hg.mul (hb.mul hd)).C_mul (-1) using 1
    omega
  · apply Homogeneous.add
    · convert ha.mul hd using 1; omega
    · convert hb.mul hc using 1; omega
  · intro r hr
    simp only [he r hr, he' r hr, map_add, map_mul, map_neg, map_one]
    linear_combination φ b*φ d*hr
  · intro r hr
    simp only [hp r hr, hp' r hr, map_add, map_mul, map_neg, map_one, base_g]
    linear_combination eval base b*eval base d*hr

theorem Sheet.pow (hf : Sheet φ n f u) (k : ℕ) :
    Sheet φ (n*k) (fun r => f r ^ k) (fun r => u r ^ k) := by
  induction k with
  | zero => simpa using Sheet.int φ 1
  | succ k ih => simpa only [Nat.cast_succ, mul_add, mul_one, pow_succ] using ih.mul hf

theorem Sheet.transfer {f' : K → K} {u' : ℂ → ℂ} (hf : Sheet φ n f u)
    (h : ∀ r : K, r^2 = -φ g → f' r = f r)
    (k : ∀ r : ℂ, r^2 = 1 → u' r = u r) : Sheet φ n f' u' := by
  obtain ⟨a,b,ha,hb,he,hp⟩ := hf
  exact ⟨a,b,ha,hb,fun r hr => (h r hr).trans (he r hr),
    fun r hr => (k r hr).trans (hp r hr)⟩

end Reflection408
