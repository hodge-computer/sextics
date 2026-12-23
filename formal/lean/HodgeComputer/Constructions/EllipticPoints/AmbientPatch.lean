import HodgeComputer.Constructions.EllipticPoints.PoincareLocalization
import HodgeComputer.Constructions.EllipticPoints.ChartCalculation

/-!
# The smooth pair w ≠ 0, J = 0

Here A is the localization of a polynomial ring in five variables at w.
The complement has ring B = A[1/J]. The hypersurface has ring U, the
same cyclic chart used to pull back the projective residue. Index zero
is w for the polynomial equivalence, independently of the wedge order.
-/

noncomputable section
namespace EllipticPoints.Projective.Chart.Ambient
open EllipticPoints.Affine HodgeComputer.CechDeRham Forms Poincare MvPolynomial

abbrev Q := MvPolynomial (Fin 5) ℂ
def Z : Q := MvPolynomial.X 0
def Y (i : Fin 4) : Q := MvPolynomial.X i.succ
def f₀ : Q := Chart.J Y Z

def unpack : Q ≃ₐ[ℂ] Polynomial (CyclicCover.Skew.Poly) := finSuccEquiv ℂ 4
theorem unpack_Z : unpack Z = Polynomial.X := finSuccEquiv_X_zero
theorem unpack_Y (i : Fin 4) : unpack (Y i) = Polynomial.C (MvPolynomial.X i) :=
  finSuccEquiv_X_succ

theorem unpack_f₀ : unpack f₀ = Affine.J := by
  have h : unpack.toAlgHom.comp (aeval Y) =
      Polynomial.CAlgHom.comp (AlgHom.id ℂ CyclicCover.Skew.Poly) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X]
    exact unpack_Y i
  rw [f₀,Chart.J,map_sub,map_pow,unpack_Z]
  exact congrArg (Polynomial.X^6 - ·) (AlgHom.congr_fun h g)

def quotient : Q →ₐ[ℂ] R where
  toRingHom := (AdjoinRoot.mk Affine.J).comp unpack.toRingHom
  commutes' t := by
    change AdjoinRoot.mk Affine.J (unpack (algebraMap ℂ Q t)) = _
    rw [unpack.commutes]
    rfl

theorem quotient_Z : quotient Z = W := by
  change AdjoinRoot.mk _ (unpack Z) = _
  rw [unpack_Z,AdjoinRoot.mk_X]
  rfl

theorem quotient_Y (i : Fin 4) : quotient (Y i) = y i := by
  change AdjoinRoot.mk _ (unpack (Y i)) = _
  rw [unpack_Y,AdjoinRoot.mk_C]
  rfl

theorem quotient_surj : Function.Surjective quotient := by
  intro t
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective t
  obtain ⟨b,rfl⟩ := unpack.surjective p
  exact ⟨b,rfl⟩

theorem quotient_zero (a : Q) : quotient a = 0 ↔ f₀ ∣ a := by
  change AdjoinRoot.mk Affine.J (unpack a) = 0 ↔ _
  rw [AdjoinRoot.mk_eq_zero,← unpack_f₀]
  exact ⟨fun h => by simpa using map_dvd unpack.symm h, map_dvd unpack⟩

abbrev A := Localization.Away Z
instance domainA : IsDomain A := Localization.Away.isDomain (show Z ≠ 0 from X_ne_zero _)
instance freeA : Module.Free A (KaehlerDifferential ℂ A) := .of_basis (basis Z)

def ρ := away ℂ Z
def w := ρ Z
def x : Fin 4 → A := ρ ∘ Y
def f : A := Chart.J x w
def r : A := IsLocalization.Away.invSelf Z
theorem wr : w*r = 1 := IsLocalization.Away.mul_invSelf Z

theorem f_eq : ρ f₀ = f := by
  have h : ρ.comp (aeval Y) = aeval x := by
    ext i
    simp only [AlgHom.comp_apply,aeval_X]
    rfl
  rw [f₀,Chart.J,map_sub,map_pow,← AlgHom.comp_apply,h]
  rfl

def cut : A →ₐ[ℂ] U := awayLift (j.comp quotient) Z (by
  rw [AlgHom.comp_apply,quotient_Z]; exact unit_W)

theorem cut_ρ (a : Q) : cut (ρ a) = j (quotient a) :=
  AlgHom.congr_fun (awayLift_comp (j.comp quotient) Z (by
    rw [AlgHom.comp_apply,quotient_Z]; exact unit_W)) a

theorem cut_w : cut w = j W := by rw [w,cut_ρ,quotient_Z]

theorem cut_r : cut r = invW := by
  have hr := congrArg cut wr
  rw [map_mul,cut_w,map_one] at hr
  exact unit_W.mul_right_inj.mp (hr.trans mul_invW.symm)

theorem cut_x : cut ∘ x = coord := by
  funext i
  rw [Function.comp_apply,x,Function.comp_apply,cut_ρ,quotient_Y]
  rfl

theorem cut_f : cut f = 0 := by
  rw [← f_eq,cut_ρ,(quotient_zero f₀).mpr dvd_rfl,map_zero]

end EllipticPoints.Projective.Chart.Ambient
