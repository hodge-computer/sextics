import HodgeComputer.Constructions.EllipticPoints.SectionMap
import HodgeComputer.Constructions.EllipticPoints.GradientCover

/-!
# Frames and inverse normal derivatives on common subopens

Fractions of equal weight are evaluated at homogeneous primes, as
in the cycle-q2 contribution GeometricHodgeTwistRatios.lean.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory HomogeneousLocalization HodgeComputer.CechDeRham

variable {V : X.Opens} {i j k : Index} {d n : ℕ} {f : Cone}

local instance (z : X) : z.asHomogeneousIdeal.toIdeal.IsPrime := z.isPrime

abbrev den (h : V ≤ patch f) (z : V) :
    z.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨f,h z.property⟩

def atPrime (z : V) : Sec base V →+*
    Localization z.val.asHomogeneousIdeal.toIdeal.primeCompl where
  toFun s := ((secToΓ base V s).val z).val
  map_zero' := HomogeneousLocalization.val_zero
  map_one' := HomogeneousLocalization.val_one
  map_add' _ _ := HomogeneousLocalization.val_add _ _
  map_mul' _ _ := HomogeneousLocalization.val_mul _ _

theorem ext_prime {a b : Sec base V} (h : ∀ z : V, atPrime z a = atPrime z b) : a = b := by
  apply (secToΓ base V).injective
  apply Subtype.ext
  funext z
  exact HomogeneousLocalization.val_injective _ (h z)

private theorem value (hf : f ∈ grade d) (hd : 0 < d) (h : V ≤ patch f)
    (t : Cone) (ht : t ∈ grade (n • d)) (z : V) :
    atPrime z (sectionMap hf hd h (Away.mk grade hf n t ht)) =
      Localization.mk t (den h z ^ n) := rfl

theorem value_frame (hi : V ≤ patch (c i)) (z : V) (j : Index) :
    atPrime z (frame hi j) = Localization.mk (c j) (den hi z) := by
  rw [frame, ratio, value, pow_one]

theorem frame_mul (hi : V ≤ patch (c i)) (hj : V ≤ patch (c j)) (k : Index) :
    frame hi j * frame hj k = frame hi k := by
  apply ext_prime
  intro z
  rw [map_mul, value_frame, value_frame, value_frame, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, den]
  ring

theorem frame_unit (hi : V ≤ patch (c i)) (hj : V ≤ patch (c j)) : IsUnit (frame hi j) :=
  ⟨⟨_,frame hj i, (frame_mul hi hj i).trans (frame_self hi),
    (frame_mul hj hi j).trans (frame_self hj)⟩,rfl⟩

theorem frame_change (hi : V ≤ patch (c i)) (hj : V ≤ patch (c j)) :
    frame hi = frame hi j • frame hj := funext fun k => (frame_mul hi hj k).symm

theorem ratio_eval (i : Index) (p : P) (hp : p.IsHomogeneous n) :
    MvPolynomial.aeval (ratio i) p = Away.mk grade (c_mem i) n (q p)
      (by simpa using (show q p ∈ grade n from ⟨p,hp,rfl⟩)) := by
  apply valPart_inj
  let t : Localization.Away (c i) := IsLocalization.Away.invSelf (c i)
  have e : valPart (c i) ∘ ratio i = t • (Forms.away ℂ (c i) ∘ c) := by
    funext j
    rw [Function.comp_apply, val_ratio, mul_comm]
    rfl
  rw [eval_map, e, eval_scale hp, eval_q, AlgHom.comp_apply, val_fraction, mul_comm]
  rfl

theorem frame_eval (hi : V ≤ patch (c i)) (p : P) (hp : p.IsHomogeneous n) :
    MvPolynomial.aeval (frame hi) p = sectionMap (c_mem i) (by decide) hi
      (Away.mk grade (c_mem i) n (q p)
      (by simpa using (show q p ∈ grade n from ⟨p,hp,rfl⟩))) := by
  change MvPolynomial.aeval (sectionMap _ _ hi ∘ ratio i) p = _
  rw [← eval_map, ratio_eval i p hp]

/-- xᵢ⁵ / Fₖ, expressed in the frame xᵢ = 1. -/
def inverseNormal (i : Index) (hk : V ≤ patch (partialF k)) : Sec base V :=
  sectionMap (partialF_mem k) (by decide) hk
    (Away.mk grade (partialF_mem k) 1 (c i ^ 5) (by
      simpa using (SetLike.pow_mem_graded 5 (c_mem i))))

theorem inverse_normal (hi : V ≤ patch (c i)) (hk : V ≤ patch (partialF k)) :
    grad (frame hi) F k * inverseNormal i hk = 1 := by
  rw [grad, frame_eval hi _ (homogeneous.pderiv (i := k)), inverseNormal]
  apply ext_prime
  intro z
  rw [map_mul, map_one, value, value, pow_one, Localization.mk_mul]
  let u := (den hi z)^5 * den hk z
  have h : q (MvPolynomial.pderiv k F) * c i ^ 5 = (u : Cone) := by
    simp only [u, Submonoid.coe_mul, SubmonoidClass.coe_pow, den, partialF, mul_comm]
  rw [h]
  exact Localization.mk_self u

end EllipticPoints.Projective
