import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.Equiv.Basic

/-! A ring isomorphism carrying one ideal to another transports its normal
module. Evaluation commutes with transport on the ideal and the quotient. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2PencilMarkedOrbitNormalTransport
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
variable {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map e.toRingHom = J)
def onIdeal : I ≃ₛₗ[(e : R →+* S)] J where
  toFun x := ⟨e x,h.le (Ideal.mem_map_of_mem e x.property)⟩
  invFun y := ⟨e.symm y,by
    apply (Ideal.apply_mem_of_equiv_iff (f := e)).mp
    exact (e.apply_symm_apply y).symm ▸ h.ge y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (e.map_add x y)
  map_smul' a x := Subtype.ext (e.map_mul a x)

def onValue : (R ⧸ I) ≃ₛₗ[(e : R →+* S)] (S ⧸ J) where
  __ := (Ideal.quotientEquiv I J e h.symm).toAddEquiv
  map_smul' a q := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective q
    exact congrArg (Ideal.Quotient.mk J) (e.map_mul a r)

def normal : (I →ₗ[R] R ⧸ I) ≃ₛₗ[(e : R →+* S)] (J →ₗ[S] S ⧸ J) :=
  (onIdeal e I J h).arrowCongr (onValue e I J h)

theorem evaluate (v : I →ₗ[R] R ⧸ I) (x : I) :
    normal e I J h v (onIdeal e I J h x) = onValue e I J h (v x) := by
  change onValue e I J h (v ((onIdeal e I J h).symm (onIdeal e I J h x))) = _
  rw [LinearEquiv.symm_apply_apply]

end CycleQ2PencilMarkedOrbitNormalTransport
#print axioms CycleQ2PencilMarkedOrbitNormalTransport.evaluate
