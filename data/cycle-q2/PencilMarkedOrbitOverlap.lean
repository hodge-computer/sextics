import Proposal.PencilMarkedOrbitNumerators
import Proposal.GeometricProjectiveFrames

/-! The two coordinate opens of the original marked orbit curve and the
primitive for every positive twist of degree at least two. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2PencilMarkedOrbitOverlap
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
  CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2SeedCechTheta CycleQ2GeometricProjectiveCurve
abbrev R := CurveRing 57 1
abbrev G := curveGrade 57 1
abbrev C₀ := projectiveCurve 57 1
abbrev Q := curveMap 57 1
abbrev x : R := Q (X 1)
abbrev y : R := Q (X 3)
abbrev z := x*y
abbrev hx := coordinate_mem_grade 57 1 1
abbrev hy := coordinate_mem_grade 57 1 3
theorem hz : z ∈ G 2 := SetLike.mul_mem_graded hx hy
abbrev lo : C₀.Opens := Proj.basicOpen G x
abbrev hi : C₀.Opens := Proj.basicOpen G y
abbrev both : C₀.Opens := Proj.basicOpen G z
theorem both_eq : both = lo ⊓ hi := Proj.basicOpen_mul _ _ _

/-- The coordinates x₁ and x₃ have no common zero on the marked orbit curve. -/
theorem cover : lo ⊔ hi = ⊤ := by
  apply top_le_iff.mp
  intro q hq
  have hcoords : q ∈ ⨆ j : Fin 4, coordinateProjectivePatch 57 1 j := by
    rw [coordinateProjectivePatches_cover]; trivial
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hcoords
  let I := q.asHomogeneousIdeal.toIdeal
  let J := I.comap Q
  haveI : I.IsPrime := q.isPrime
  haveI : J.IsPrime := Ideal.comap_isPrime _ I
  change x ∉ I ∨ y ∉ I
  by_contra! h
  have h1 : X 1 ∈ J := h.1
  have h3 : X 3 ∈ J := h.2
  have qrel : CycleQ2SeedTrace.relation 57 0 ∈ J := by
    change Q _ ∈ I; rw [curveMap_f1]; exact I.zero_mem
  have cubic : curveH 1 ∈ J := by
    change Q _ ∈ I; rw [curveMap_h]; exact I.zero_mem
  have eq : Ideal.Quotient.mk J (X 0 : Poly) ^ 2 = 0 := by
    have qq := Ideal.Quotient.eq_zero_iff_mem.mpr qrel
    change Ideal.Quotient.mk J (X 0 ^ 2 - MvPolynomial.C 57 * X 1 * X 3) = 0 at qq
    simpa only [map_sub,map_pow,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr h3,mul_zero,sub_zero] using qq
  have h0 : X 0 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero eq)
  have eq2 : Ideal.Quotient.mk J (X 2 : Poly)^3 = 0 := by
    have qq := Ideal.Quotient.eq_zero_iff_mem.mpr cubic
    simpa only [curveH,CycleQ2SeedTrace.h,b,map_add,map_sub,map_mul,map_pow,Ideal.Quotient.eq_zero_iff_mem.mpr h1,
      Ideal.Quotient.eq_zero_iff_mem.mpr h3,Ideal.Quotient.eq_zero_iff_mem.mpr h0,
      mul_zero,zero_mul,zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),zero_add,add_zero,sub_zero] using qq
  have h2 : X 2 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero eq2)
  apply hj
  change X j ∈ J
  fin_cases j <;> assumption

abbrev r₁ : Away G x →+* Away G z := awayMap G hy rfl
abbrev r₃ : Away G y →+* Away G z := awayMap G hx (mul_comm x y)
abbrev L := Localization.Away z
abbrev A := algebraMap R L

private theorem fraction_spec {f : R} {i : ℕ} (hf : f ∈ G i) (n : ℕ) (p : R) (hp : p ∈ G (n • i)) :
    (Away.mk G hf n p hp).val * algebraMap R (Localization.Away f) f ^ n =
      algebraMap R (Localization.Away f) p := by
  rw [Away.val_mk,Localization.mk_eq_mk',←map_pow]
  exact IsLocalization.mk'_spec _ _ _

private theorem restricted_spec {f g : R} (hf : f ∈ G 1) (hg : g ∈ G 1) (eq : z=f*g)
    (n : ℕ) (p : R) (hp : p ∈ G (n • 1)) :
    (awayMap G hg eq (Away.mk G hf n p hp)).val * A f ^ n = A p := by
  simpa only [map_mul,map_pow,awayRestriction_base,awayRestriction_val] using
    congrArg (awayRestriction 57 1 f g z eq) (fraction_spec hf n p hp)

private theorem sq (c : Fin 4) : Q (X c) ^ 2 ∈ G (1 • 2) := by
  simpa using SetLike.pow_mem_graded 2 (coordinate_mem_grade 57 1 c)

def ratio (c : Fin 4) : Away G z := Away.mk G hz 1 (Q (X c)^2) (sq c)

private theorem ratio_spec (c : Fin 4) : (ratio c).val * (A x * A y) = A (Q (X c))^2 := by
  simpa only [ratio,z,map_mul,map_pow,pow_one] using fraction_spec hz 1 _ (sq c)

private theorem unitX : IsUnit (A x) := frameCoordinate_isUnit 57 1 z x y rfl
private theorem unitY : IsUnit (A y) := frameCoordinate_isUnit 57 1 z y x (mul_comm x y)

theorem ratioY : (ratio 3).val * A x = A y := by
  apply unitY.mul_right_cancel
  simpa only [mul_assoc,pow_two,y] using ratio_spec 3

theorem ratioX : (ratio 1).val * A y = A x := by
  apply unitX.mul_right_cancel
  calc
    _ = (ratio 1).val * (A x * A y) := by ring
    _ = _ := by simpa [pow_two] using ratio_spec 1

def transition : (Away G z)ˣ where
  val := ratio 3
  inv := ratio 1
  val_inv := by
    apply HomogeneousLocalization.val_injective
    rw [val_mul,val_one]
    apply unitY.mul_right_cancel
    rw [mul_assoc,ratioX,ratioY,one_mul]
  inv_val := by
    apply HomogeneousLocalization.val_injective
    rw [val_mul,val_one]
    apply unitX.mul_right_cancel
    rw [mul_assoc,ratioY,ratioX,one_mul]

/-- Every regular function on the common open has two regular chart
primitives in the degree-d frames. -/
theorem primitives (d : ℕ) (hd : 2 ≤ d) (s : Away G z) :
    ∃ a : Away G x, ∃ b : Away G y, s = (transition : Away G z)^d * r₃ b - r₁ a := by
  obtain ⟨n,_,⟨p,hp,rfl⟩,rfl⟩ := Away.mk_surjective G hz s
  have hp' : p.IsHomogeneous (2*n) := by simpa [nsmul_eq_mul,Nat.mul_comm] using hp
  obtain ⟨u,v,hu,hv,eq⟩ := CycleQ2PencilMarkedOrbitNumerators.split d n hd (X 1 ^ d * p)
    (by simpa using ((isHomogeneous_X ℂ (1 : Fin 4)).pow d).mul hp')
  let a := Away.mk G hx (d+n) (Q v) (by simpa [nsmul_eq_mul] using curveMap_mem_grade 57 1 hv)
  let b := Away.mk G hy (d+n) (Q u) (by simpa [nsmul_eq_mul] using curveMap_mem_grade 57 1 hu)
  refine ⟨-a,b,?_⟩
  rw [map_neg,sub_neg_eq_add]
  apply HomogeneousLocalization.val_injective
  rw [val_add,val_mul,val_pow]
  let t := (ratio 3).val
  have hqp : Q p ∈ G (n • 2) := ⟨p,hp,rfl⟩
  let c := (Away.mk G hz n (Q p) hqp).val
  change c = t ^ d * (r₃ b).val + (r₁ a).val
  have cSpec : c * (A x*A y)^n = A (Q p) := by
    simpa only [c,z,map_mul] using fraction_spec hz n _ hqp
  have aSpec := restricted_spec hx hy rfl (d+n) (Q v) (by simpa using curveMap_mem_grade 57 1 hv)
  have bSpec := restricted_spec hy hx (mul_comm x y) (d+n) (Q u) (by simpa using curveMap_mem_grade 57 1 hu)
  change (r₁ a).val * A x ^ (d+n) = A (Q v) at aSpec
  change (r₃ b).val * A y ^ (d+n) = A (Q u) at bSpec
  have key := congrArg A eq
  simp only [map_mul,map_add,map_pow] at key
  change A x ^ d * A (Q p) = A x ^ n * A (Q u) + A y ^ n * A (Q v) at key
  have rt : t ^ d * A x ^ d = A y ^ d := by rw [← mul_pow,ratioY]
  apply ((unitX.pow (d+n)).mul (unitY.pow n)).mul_right_cancel
  calc
    c * (A x ^ (d+n) * A y ^ n) = A x ^ d * (c * (A x*A y)^n) := by ring
    _ = A x ^ n * A (Q u) + A y ^ n * A (Q v) := by rw [cSpec,key]
    _ = A x^n * ((r₃ b).val * A y^(d+n)) + A y^n * ((r₁ a).val * A x^(d+n)) := by rw [aSpec,bSpec]
    _ = _ := by rw [pow_add,←rt]; ring

end CycleQ2PencilMarkedOrbitOverlap
#print axioms CycleQ2PencilMarkedOrbitOverlap.cover
#print axioms CycleQ2PencilMarkedOrbitOverlap.primitives
