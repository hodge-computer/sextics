import HodgeComputer.Constructions.EllipticPoints.AtlasLaw
import HodgeComputer.Constructions.EllipticPoints.AmbientCoordinates
import HodgeComputer.Constructions.EllipticPoints.GlobalResidue

/-!
# Affine rings for the simultaneous gradient patches

For a nonempty tuple of slots, invert the product of all the coordinates
and partials specified by those slots. On this cone the first partial,
after normalization, gives a derivation carrying F to one.
-/

noncomputable section
namespace EllipticPoints.Projective.Pole
open HodgeComputer.CechDeRham Forms Poincare MvPolynomial
open Chart.Ambient (away_ext)

variable {q : ℕ} (α : Tuple Slot q)

def index (s : Slot) : P := MvPolynomial.X (frameIndex s) * pderiv (normalIndex s) F

theorem partial_ne (i : Index) : pderiv i F ≠ 0 := by
  have he := euler (axis (A := ℂ) i) F homogeneous
  have hF : aeval (axis (A := ℂ) i) F = 1 := by
    rw [eval_F]
    fin_cases i <;> norm_num [equation,axis,Fin.ext_iff]
  rw [hF] at he
  intro h
  simp [axis,ite_mul,grad,h] at he

def den : P := ∏ i, index (α i)

theorem den_ne : den α ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ =>
  mul_ne_zero (X_ne_zero _) (partial_ne _)

abbrev A := Localization.Away (den α)
instance domain : IsDomain (A α) := Localization.Away.isDomain (den_ne α)
instance free : Module.Free (A α) (KaehlerDifferential ℂ (A α)) := .of_basis (basis (den α))

def ρ : P →ₐ[ℂ] A α := away ℂ (den α)
def x : Index → A α := ρ α ∘ MvPolynomial.X
def f : A α := ρ α F
abbrev B := Localization.Away (f α)
def j : A α →ₐ[ℂ] B α := away ℂ (f α)
def xb : Index → B α := j α ∘ x α
def invF : B α := IsLocalization.Away.invSelf (f α)

theorem aeval_x : aeval (x α) = ρ α := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [aeval_X]
  rfl

theorem f_eq : aeval (x α) F = f α := by rw [aeval_x]; rfl

theorem open_f : aeval (xb α) F = j α (f α) := by rw [xb,← eval_map,f_eq]

theorem value_invF : aeval (xb α) F * invF α = 1 := by
  rw [open_f]
  exact IsLocalization.Away.mul_invSelf _

variable {R : Type} [CommRing R] [Algebra ℂ R]
theorem unit_den (y : Index → R) :
    IsUnit (aeval y (den α)) ↔ ∀ i,
      IsUnit (y (frameIndex (α i))) ∧ IsUnit (grad y F (normalIndex (α i))) := by
  simp [den,index,IsUnit.prod_iff,IsUnit.mul_iff,grad]

theorem unit_pair (i : Fin (q+1)) :
    IsUnit (x α (frameIndex (α i))) ∧ IsUnit (grad (x α) F (normalIndex (α i))) := by
  refine (unit_den α (x α)).mp ?_ i
  rw [aeval_x]
  exact IsLocalization.Away.algebraMap_isUnit _

def invN (i : Fin (q+1)) : A α := ((unit_pair α i).2.exists_right_inv).choose

theorem grad_invN (i : Fin (q+1)) : grad (x α) F (normalIndex (α i)) * invN α i = 1 :=
  ((unit_pair α i).2.exists_right_inv).choose_spec

theorem open_invN (i : Fin (q+1)) :
    grad (xb α) F (normalIndex (α i)) * j α (invN α i) = 1 := by
  rw [xb,← grad_map,← map_mul,grad_invN,map_one]

theorem partial_eval (i : Index) (p : P) :
    partialD (den α) i (ρ α p) = ρ α (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change partialD _ _ (ρ α (algebraMap ℂ P c)) = _
    rw [AlgHom.commutes,Derivation.map_algebraMap,pderiv_C,map_zero]
  | add p t hp ht => rw [map_add,map_add,hp,ht,map_add,map_add]
  | mul_X p l hp =>
    rw [map_mul,Derivation.leibniz,hp,pderiv_mul,map_add,map_mul,map_mul,pderiv_X]
    simp [ρ,partialD_X,Pi.single_apply,mul_comm,add_comm]

def normalD : Derivation ℂ (A α) (A α) :=
  invN α 0 • partialD (den α) (normalIndex (α 0))

theorem normalD_f : normalD α (f α) = 1 := by
  change invN α 0 * partialD (den α) _ (ρ α F) = 1
  rw [partial_eval,mul_comm,← aeval_x]
  exact grad_invN α 0

def T : Patch (A α) (B α) := fromLocalization (f α) (normalD α) (normalD_f α) _

def lift (y : Index → R) (h : IsUnit (aeval y (den α))) : A α →ₐ[ℂ] R :=
  awayLift (aeval y) _ h

theorem lift_eval (y : Index → R) (h : IsUnit (aeval y (den α))) (p : P) :
    lift α y h (ρ α p) = aeval y p := AlgHom.congr_fun (awayLift_comp (aeval y) _ h) p

theorem lift_x (y : Index → R) (h : IsUnit (aeval y (den α))) :
    lift α y h ∘ x α = y := by
  funext i
  rw [Function.comp_apply,x,Function.comp_apply,lift_eval,aeval_X]

theorem ext_A (φ ψ : A α →ₐ[ℂ] R) (h : ∀ i, φ (x α i) = ψ (x α i)) :
    φ = ψ := away_ext _ _ _ (MvPolynomial.algHom_ext h)

theorem ext_B (φ ψ : B α →ₐ[ℂ] R) (h : ∀ i, φ (xb α i) = ψ (xb α i)) :
    φ = ψ := away_ext _ _ _ (ext_A α _ _ h)

end EllipticPoints.Projective.Pole
