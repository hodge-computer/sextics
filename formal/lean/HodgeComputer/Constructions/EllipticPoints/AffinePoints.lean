import HodgeComputer.Constructions.EllipticPoints.OpenRestriction
import Mathlib.Analysis.Complex.Basic

/-!
# The ordinary topology on complex points of an affine scheme

Give Hom_ℂ(A,ℂ) the topology of pointwise convergence. For any finite
algebra generating set this is the subspace topology in the corresponding
complex affine space. Principal localizations act by open inclusions.
-/

noncomputable section
namespace EllipticPoints.Analytic
open Topology Forms

@[ext] structure AffPt (A : Type) [CommRing A] [Algebra ℂ A] where
  eval : A →ₐ[ℂ] ℂ

namespace AffPt
variable {A B T : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [TopologicalSpace T]

instance : TopologicalSpace (AffPt A) :=
  TopologicalSpace.induced (fun x : AffPt A => (x.eval : A → ℂ)) inferInstance

theorem continuous_iff {f : T → AffPt A} :
    Continuous f ↔ ∀ a : A, Continuous fun t => (f t).eval a :=
  continuous_induced_rng.trans continuous_pi_iff

theorem continuous_eval (a : A) : Continuous fun x : AffPt A => x.eval a :=
  continuous_iff.mp continuous_id a

def pre (φ : A →ₐ[ℂ] B) : C(AffPt B, AffPt A) where
  toFun x := ⟨x.eval.comp φ⟩
  continuous_toFun := continuous_iff.mpr fun a => continuous_eval (φ a)

theorem continuous_of_generators {I : Type} {f : T → AffPt A} (v : I → A)
    (hv : Function.Surjective (MvPolynomial.aeval v : MvPolynomial I ℂ →ₐ[ℂ] A))
    (hf : ∀ i, Continuous fun t => (f t).eval (v i)) :
    Continuous f := by
  apply continuous_iff.mpr
  intro a
  obtain ⟨p,rfl⟩ := hv a
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C,AlgHom.commutes]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp => simp only [map_mul,MvPolynomial.aeval_X]; exact hp.mul (hf j)

def basic (a : A) := {x : AffPt A | x.eval a ≠ 0}

theorem basic_isOpen (a : A) : IsOpen (basic a) :=
  isOpen_ne_fun (continuous_eval a) continuous_const

def awayPt (a : A) (x : basic a) : AffPt (Localization.Away a) :=
  ⟨awayLift x.val.eval a (show x.val.eval a ≠ 0 from x.property).isUnit⟩

theorem awayPt_eval (a : A) (x : basic a) (b : A) :
    (awayPt a x).eval (algebraMap A (Localization.Away a) b) = x.val.eval b :=
  AlgHom.congr_fun (awayLift_comp x.val.eval a (show x.val.eval a ≠ 0 from x.property).isUnit) b

theorem pre_awayPt (a : A) (x : basic a) : pre (away ℂ a) (awayPt a x) = x.val :=
  AffPt.ext (AlgHom.ext (awayPt_eval a x))

theorem continuous_awayPt (a : A) : Continuous (awayPt a) := by
  apply continuous_iff.mpr
  intro t
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj a t
  have he (x : basic a) : (awayPt a x).eval t = x.val.eval b / x.val.eval a ^ n := by
    apply (eq_div_iff (pow_ne_zero n x.property)).mpr
    have h := congrArg (awayPt a x).eval hb
    rwa [map_mul, map_pow, awayPt_eval, awayPt_eval] at h
  simp only [he]
  exact ((continuous_eval b).comp continuous_subtype_val).div
    (((continuous_eval a).comp continuous_subtype_val).pow n) (fun x => pow_ne_zero n x.property)

end AffPt
end EllipticPoints.Analytic
