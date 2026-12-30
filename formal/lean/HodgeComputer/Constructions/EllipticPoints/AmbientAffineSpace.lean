import HodgeComputer.Constructions.EllipticPoints.AmbientPoint
import HodgeComputer.Constructions.EllipticPoints.AmbientCoordinates
import HodgeComputer.Constructions.EllipticPoints.OpenRestriction

/-!
# The ambient affine patch a = 1

The polynomial ring Q in the five coordinates b,c,d,e,w represents
D₊(a) with v = χw. This chart is defined before cutting by J or
inverting J.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace.Frame
open AlgebraicGeometry CategoryTheory Forms MvPolynomial HomogeneousLocalization
open Chart.Ambient (Q Z Y)
attribute [local instance] MvPolynomial.gradedAlgebra

def a : P := MvPolynomial.X 0
theorem ha : a ∈ polyGrade 1 := isHomogeneous_X _ _
abbrev R := Away polyGrade a
abbrev M := Localization.Away a
def l := away ℂ a
def t : M := IsLocalization.Away.invSelf a
def y := t • (l ∘ (MvPolynomial.X : Index → P))

theorem ya : y 0 = 1 := (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf a)

theorem frame_exists (χ : ℂ) (hχ : χ^6 = -1) :
    ∃ φ : Q →ₐ[ℂ] M, φ ∘ atOne χ Y Z = y := by
  let φ : Q →ₐ[ℂ] M := aeval (Fin.cons (rescale χ y) (baseCoord y))
  have hz : φ Z = rescale χ y := (aeval_X _ _).trans (Fin.cons_zero ..)
  have hy (i : Fin 4) : φ (Y i) = baseCoord y i := (aeval_X _ _).trans (Fin.cons_succ ..)
  refine ⟨φ,Eq.trans ?_ (recover χ hχ ya)⟩
  funext i
  fin_cases i <;> simp [atOne,hy,hz]

variable (χ : ℂ)

theorem unit {T : Type} [CommRing T] [Algebra ℂ T] (x : Fin 4 → T) (w : T) :
    IsUnit (aeval (atOne χ x w) a) := by
  rw [a,aeval_X]
  exact isUnit_one

def eval : R →+* Q := value (atOne χ Y Z) (unit χ Y Z)

theorem eval_fraction (n : ℕ) (p : P) (hp : p ∈ polyGrade (n • 1)) :
    eval χ (Away.mk _ ha n p hp) = aeval (atOne χ Y Z) p := by
  have h : aeval (atOne χ Y Z) a * 1 = 1 := by rw [a,aeval_X,mul_one]; rfl
  rw [eval,value_mk _ ha _ _ h,one_pow,mul_one]

variable (hχ : χ^6 = -1)

include hχ in
theorem injective : Function.Injective (eval χ) := by
  obtain ⟨φ,hφ⟩ := frame_exists χ hχ
  have he (b : R) : φ (eval χ b) = b.val := by
    obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective polyGrade ha b
    have hd : p.IsHomogeneous n := by
      rw [smul_eq_mul,mul_one] at hp
      exact hp
    have h : aeval (l ∘ (MvPolynomial.X : Index → P)) = l := by
      ext i
      exact aeval_X _ _
    rw [eval_fraction,eval_map,hφ,y,eval_scale hd,h,Away.val_mk,
      Localization.mk_eq_mk',eq_comm,IsLocalization.mk'_eq_iff_eq_mul]
    change algebraMap P M p = t^n * algebraMap P M p * algebraMap P M (a^n)
    rw [map_pow,mul_comm (t^n),mul_assoc,mul_comm (t^n),← mul_pow,
      show algebraMap P M a * t = 1 from IsLocalization.Away.mul_invSelf a,one_pow,mul_one]
  intro u v h
  exact HomogeneousLocalization.val_injective _ ((he u).symm.trans ((congrArg φ h).trans (he v)))

include hχ in
theorem surjective : Function.Surjective (eval χ) := by
  have rotate (j : Index) : atOne χ Y Z j ∈ (eval χ).range := by
    refine ⟨Away.mk polyGrade ha 1 (MvPolynomial.X j)
      (show MvPolynomial.X j ∈ polyGrade (1 • 1) from isHomogeneous_X _ _),?_⟩
    rw [eval_fraction,aeval_X]
  have constant (r : ℂ) : C r ∈ (eval χ).range := by
    refine ⟨Away.mk polyGrade ha 0 (C r)
      (show C r ∈ polyGrade (0 • 1) from isHomogeneous_C _ r),?_⟩
    rw [eval_fraction,aeval_C]
    rfl
  have hz : Z ∈ (eval χ).range := by
    have hv : C χ * Z ∈ (eval χ).range := rotate 5
    have h := (eval χ).range.mul_mem (constant χ⁻¹) hv
    rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ (root_ne hχ),map_one,one_mul] at h
  have hx (i : Fin 5) : MvPolynomial.X i ∈ (eval χ).range := by
    fin_cases i
    · exact hz
    · exact rotate 1
    · exact rotate 2
    · exact rotate 3
    · exact rotate 4
  intro p
  change p ∈ (eval χ).range
  induction p using MvPolynomial.induction_on with
  | C r => exact constant r
  | add p q hp hq => exact (eval χ).range.add_mem hp hq
  | mul_X p i hp => exact (eval χ).range.mul_mem hp (hx i)

def e : R ≃+* Q := RingEquiv.ofBijective (eval χ) ⟨injective χ hχ,surjective χ hχ⟩

end EllipticPoints.Projective.AmbientSpace.Frame
