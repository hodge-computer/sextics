import Proposal.GeometricLiteralThreefoldTangentCoordinates
import Proposal.GeometricLiteralThreefoldLiftTransition

/-! A fixed chart lift and the cotangent functional of its dual point. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldLiftDifference

open MvPolynomial CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralThreefoldKodairaSpencer CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldTangentCoordinates

variable {i : Fin 4} {S : Type*} [CommRing S] [Algebra ℂ S]

/-- The first-order coordinates lie over the prescribed point of the fixed chart. -/
def LiesOver (x : Lift i S) (f : T i →ₐ[ℂ] S) : Prop :=
  ∀ a, (x.x a).fst = f (q i (X a))

theorem canonical_liesOver (i : Fin 4) (f : T i →ₐ[ℂ] S) : LiesOver (canonical i f) f :=
  canonical_fst i f

theorem eval_fst (x : Lift i S) (f : T i →ₐ[ℂ] S) (hx : LiesOver x f) (p : P) :
    (aeval x.x p).fst = f (q i p) := by
  have h : (TrivSqZeroExt.fstHom ℂ S S).comp (aeval x.x) = f.comp (q i) := by
    apply MvPolynomial.algHom_ext
    intro a
    simpa only [AlgHom.comp_apply, aeval_X, TrivSqZeroExt.fstHom_apply] using hx a
  exact AlgHom.congr_fun h p

/-- The infinitesimal coordinate of a dual point over a fixed complex algebra map. -/
def jetDerivation {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra A S]
    (v : A →ₐ[ℂ] Jet S) (hv : ∀ a, (v a).fst = algebraMap A S a) : Derivation ℂ A S :=
  jetDerivationOver v hv

end CycleQ2LiteralThreefoldLiftDifference
end
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2TangentPointDifferential

open CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

/-- The semilinear functional on differentials along an explicit affine point. -/
def covector (f : R →ₐ[ℂ] S) (v : R →ₐ[ℂ] Jet S) (hv : ∀ r, (v r).fst = f r) :
    KaehlerDifferential ℂ R →ₛₗ[f.toRingHom] S := by
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R S := IsScalarTower.of_algHom f
  let d := (jetDerivation v hv).liftKaehlerDifferential
  exact
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun r x => (d.map_smul r x).trans (Algebra.smul_def r (d x)) }

@[simp] theorem covector_D (f : R →ₐ[ℂ] S) (v : R →ₐ[ℂ] Jet S)
    (hv : ∀ r, (v r).fst = f r) (r : R) :
    covector f v hv (KaehlerDifferential.D ℂ R r) = (v r).snd := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ R S := IsScalarTower.of_algHom f
  exact Derivation.liftKaehlerDifferential_comp_D (jetDerivation v hv) r

theorem covector_add (f : R →ₐ[ℂ] S) (v w z : R →ₐ[ℂ] Jet S)
    (hv : ∀ r, (v r).fst = f r) (hw : ∀ r, (w r).fst = f r) (hz : ∀ r, (z r).fst = f r)
    (h : ∀ r, (z r).snd = (v r).snd + (w r).snd) :
    covector f z hz = covector f v hv + covector f w hw := by
  apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation ℂ R)
  intro r
  exact (covector_D _ _ _ _).trans ((h r).trans
    (congrArg₂ (· + ·) (covector_D _ _ _ _).symm (covector_D _ _ _ _).symm))

end CycleQ2TangentPointDifferential
end

#print axioms CycleQ2TangentPointDifferential.covector_D
#print axioms CycleQ2TangentPointDifferential.covector_add
