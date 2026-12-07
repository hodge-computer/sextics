import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The paired-sign quotient of a hypersurface given by replacing its last
coordinate (w) with (u^2). The coefficient ring may contain the pencil parameter. -/
noncomputable section

namespace CycleQ2PencilDoubleCover
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R]
abbrev Pol (R : Type) [CommRing R] := MvPolynomial (Fin 5) R

def squareLast : Pol R →ₐ[R] Pol R :=
  aeval ![X 0, X 1, X 2, X 3, X 4 ^ 2]

def signLast : Pol R →ₐ[R] Pol R :=
  aeval ![X 0, X 1, X 2, X 3, -X 4]

theorem sign_squareLast : (signLast (R := R)).comp squareLast = squareLast := by
  ext i
  fin_cases i <;> simp [signLast, squareLast]

variable (f : Pol R)
abbrev Hyp := Pol R ⧸ Ideal.span {f}
abbrev cls := Ideal.Quotient.mkₐ R (Ideal.span {f})
abbrev w : Hyp f := cls f (X 4)
abbrev Source := Hyp (squareLast f)
abbrev u : Source f := cls (squareLast f) (X 4)
abbrev Model := QuadraticAlgebra (Hyp f) (w f) 0

theorem cls_self : cls f f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private def descend {S : Type} [CommRing S] [Algebra R S] (g : Pol R →ₐ[R] S) (h : g f = 0) :
    Hyp f →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ g (fun x hx => by
    have e : Ideal.span {f} ≤ RingHom.ker g.toRingHom := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)
    exact e hx)

def inclusion : Hyp f →ₐ[R] Source f :=
  descend f ((cls (squareLast f)).comp squareLast) (cls_self _)

theorem inclusion_cls (p : Pol R) :
    inclusion f (cls f p) = cls (squareLast f) (squareLast p) := rfl

theorem inclusion_w : inclusion f (w f) = u f ^ 2 := by
  rw [w, inclusion_cls]
  simp [squareLast, u]

def involution : Source f →ₐ[R] Source f :=
  descend (squareLast f) ((cls (squareLast f)).comp signLast) (by
    change cls (squareLast f) (signLast (squareLast f)) = 0
    rw [show signLast (squareLast f) = squareLast f from AlgHom.congr_fun sign_squareLast f, cls_self])

theorem involution_cls (p : Pol R) :
    involution f (cls (squareLast f) p) = cls (squareLast f) (signLast p) := rfl

theorem involution_inclusion (x : Hyp f) : involution f (inclusion f x) = inclusion f x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ x
  change cls (squareLast f) (signLast (squareLast p)) = cls (squareLast f) (squareLast p)
  exact congrArg _ (AlgHom.congr_fun sign_squareLast p)

theorem involution_u : involution f (u f) = -u f := by
  change cls (squareLast f) (signLast (X 4)) = -u f
  simp [signLast, u]

private abbrev constMap : Hyp f →ₐ[R] Model f := IsScalarTower.toAlgHom R _ _
private abbrev root : Model f := QuadraticAlgebra.omega
private abbrev toModelPoly : Pol R →ₐ[R] Model f :=
  aeval ![constMap f (cls f (X 0)), constMap f (cls f (X 1)),
    constMap f (cls f (X 2)), constMap f (cls f (X 3)), root f]

private theorem root_sq : root f ^ 2 = constMap f (w f) := by
  rw [pow_two]
  change (QuadraticAlgebra.omega : Model f) * QuadraticAlgebra.omega = _
  rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
  rfl

private theorem toModelPoly_squareLast : (toModelPoly f).comp squareLast = (constMap f).comp (cls f) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [toModelPoly, squareLast, root_sq, w]

def toModel : Source f →ₐ[R] Model f :=
  descend (squareLast f) (toModelPoly f) (by
    change ((toModelPoly f).comp squareLast) f = 0
    rw [toModelPoly_squareLast, AlgHom.comp_apply, cls_self, map_zero])

theorem toModel_inclusion (x : Hyp f) : toModel f (inclusion f x) = constMap f x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ x
  exact AlgHom.congr_fun (toModelPoly_squareLast f) p

theorem toModel_u : toModel f (u f) = root f := by
  change toModelPoly f (X 4) = _
  simp [toModelPoly]

private def fromModel : Model f →ₐ[R] Source f where
  toFun z := inclusion f z.re + inclusion f z.im * u f
  map_one' := by change inclusion f 1 + inclusion f 0 * u f = 1; rw [map_one, map_zero, zero_mul, add_zero]
  map_zero' := by change inclusion f 0 + inclusion f 0 * u f = 0; rw [map_zero, zero_mul, add_zero]
  map_add' x y := by simp; ring
  map_mul' x y := by simp [inclusion_w]; ring
  commutes' r := by
    change inclusion f (algebraMap R (Hyp f) r) + inclusion f 0 * u f = _
    simp

private theorem from_to : (fromModel f).comp (toModel f) = AlgHom.id R _ := by
  apply Ideal.Quotient.algHom_ext
  ext i
  change (fromModel f) (toModelPoly f (X i)) = cls (squareLast f) (X i)
  fin_cases i <;> simp [toModelPoly, fromModel, constMap, root, u] <;>
    change cls (squareLast f) (squareLast (X _)) = cls (squareLast f) (X _) <;> simp [squareLast]

private theorem to_from (z : Model f) : toModel f (fromModel f z) = z := by
  change toModel f (inclusion f z.re + inclusion f z.im * u f) = z
  rw [map_add, map_mul, toModel_inclusion, toModel_inclusion, toModel_u]
  change algebraMap _ _ z.re + algebraMap _ _ z.im * QuadraticAlgebra.omega = z
  rw [← Algebra.smul_def]
  exact (QuadraticAlgebra.mk_eq_add_smul_omega z.re z.im).symm

/-- The entire coordinate ring of the double cover is free on (1,u) over
the weighted hypersurface. This presentation includes the branch divisor. -/
def presentation : Source f ≃ₐ[R] Model f :=
  AlgEquiv.ofAlgHom (toModel f) (fromModel f) (AlgHom.ext (to_from f)) (from_to f)

theorem unique_expansion (z : Source f) : ∃! ab : Hyp f × Hyp f,
    inclusion f ab.1 + inclusion f ab.2 * u f = z := by
  refine ⟨((toModel f z).re, (toModel f z).im), (presentation f).symm_apply_apply z, ?_⟩
  rintro ⟨a,b⟩ h
  have e := congrArg (toModel f) h
  rw [map_add, map_mul, toModel_inclusion, toModel_inclusion, toModel_u] at e
  exact Prod.ext (by simpa [constMap, root] using congrArg QuadraticAlgebra.re e)
    (by simpa [constMap, root] using congrArg QuadraticAlgebra.im e)

/-- The polynomial sign acts by conjugation in the quadratic presentation. -/
theorem presentation_involution (z : Source f) :
    presentation f (involution f z) = star (presentation f z) := by
  obtain ⟨⟨a,b⟩,h,_⟩ := unique_expansion f z
  change inclusion f a + inclusion f b * u f = z at h
  rw [← h, map_add, map_mul, involution_inclusion, involution_inclusion, involution_u]
  change toModel f (inclusion f a + inclusion f b * -u f) =
    star (toModel f (inclusion f a + inclusion f b * u f))
  simp only [map_add, map_mul, map_neg, toModel_inclusion, toModel_u]
  ext <;> simp [root, constMap]
  ring

/-- Away from characteristic two the fixed ring is precisely the pullback
of the weighted equation ring. No condition on the branch coordinate is needed. -/
theorem fixed_iff [Invertible (2 : R)] (z : Source f) :
    involution f z = z ↔ ∃! a : Hyp f, inclusion f a = z := by
  obtain ⟨⟨a,b⟩, h, uniq⟩ := unique_expansion f z
  change inclusion f a + inclusion f b * u f = z at h
  constructor
  · intro hz
    have e := congrArg (involution f) h
    rw [map_add, map_mul, involution_inclusion, involution_inclusion, involution_u, hz] at e
    have hneg : inclusion f a + inclusion f (-b) * u f = z := by
      calc
        _ = inclusion f a + inclusion f b * -u f := by rw [map_neg]; ring
        _ = z := e
    have hb : -b = b := congrArg Prod.snd (uniq (a,-b) hneg)
    have htwo : (2 : Hyp f) * b = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp hb
    have hu : IsUnit (2 : Hyp f) := by simpa only [map_ofNat] using (isUnit_of_invertible (2 : R)).map (algebraMap R (Hyp f))
    have hzero := hu.mul_right_eq_zero.mp htwo
    subst b
    simp only [map_zero, zero_mul, add_zero] at h
    refine ⟨a,h,?_⟩
    intro c hc
    exact congrArg Prod.fst (uniq (c,0) (by simpa using hc))
  · rintro ⟨a, rfl, _⟩
    exact involution_inclusion f a

end CycleQ2PencilDoubleCover
#print axioms CycleQ2PencilDoubleCover.presentation
#print axioms CycleQ2PencilDoubleCover.fixed_iff
