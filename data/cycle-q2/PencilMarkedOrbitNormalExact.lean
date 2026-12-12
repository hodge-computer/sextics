import Proposal.PencilMarkedOrbitNormal

/-! A short exact sequence on the entire affine orbit chart and every
localization. Its quotient consists of the three component normal modules. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CycleQ2PencilMarkedOrbitNormalExact
open CycleQ2PencilMarkedOrbitNormal CycleQ2PencilMarkedOrbitPoleQuotient
  CycleQ2PencilMarkedOrbitChartQuotient CycleQ2SeedProjectiveImageChart
  CycleQ2SegreFactorSequence CycleQ2SegreLinkageDuality

section Factor
variable {T : Type} [CommRing T] (F : FactorData T)
private theorem reconstruct (x : F.leftIdeal) :
    x = ∑ q, (weights F q * pairing F (rightElement F q.2) x) • leftElement F q.1 :=
  Subtype.ext (by simpa only [Submodule.coe_sum,Submodule.coe_smul,smul_eq_mul,leftElement]
    using left_reconstruction F x)

private theorem exchange (w : F.leftIdeal →ₗ[T] F.leftIdeal) (x y : F.leftIdeal) :
    (x:T) • w y = (w x:T) • y := by
  have h : (x:T) • y = (y:T) • x := Subtype.ext (mul_comm ..)
  calc
    (x:T) • w y = w ((x:T) • y) := (map_smul w _ _).symm
    _ = (y:T) • w x := by rw [h,map_smul]
    _ = (w x:T) • y := Subtype.ext (mul_comm ..)

private theorem endomorphism_scalar (w : F.leftIdeal →ₗ[T] F.leftIdeal) :
    ∃ r : T, ∀ x : F.leftIdeal, r*x.val = (w x).val := by
  let r := ∑ q, weights F q * pairing F (rightElement F q.2) (w (leftElement F q.1))
  refine ⟨r,fun x => ?_⟩
  have h (q : Fin 3 × Fin 3) := congrArg (pairing F (rightElement F q.2))
    (exchange F w x (leftElement F q.1))
  simp only [map_smul,smul_eq_mul,pairing_selected] at h
  calc
    r*x.val = ∑ q, weights F q * (x.val * pairing F (rightElement F q.2) (w (leftElement F q.1))) := by
      dsimp only [r]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ q, weights F q * (F.matrix q.1 q.2 * (w x).val) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [h q,mul_comm (w x).val]
    _ = (w x).val := by simp only [←mul_assoc,←Finset.sum_mul,weights_sum,one_mul]
end Factor

variable {T : Type} [CommRing T] (i : Fin 3) (f : AffineRing i →+* T)
  (hr : Function.Injective (fun z : T => f (chartFactorData i).linkage * z))
private abbrev F := mapFactorData (chartFactorData i) f hr

include hr in
theorem regular_injective : Function.Injective (regular i f) := by
  intro a b hab
  let F := F i f hr
  have h (q : Fin 3 × Fin 3) : a * F.matrix q.1 q.2 = b * F.matrix q.1 q.2 := by
    have eq : a • leftElement F q.1 = b • leftElement F q.1 :=
      Subtype.ext (LinearMap.congr_fun hab (leftElement F q.1))
    simpa only [map_smul,smul_eq_mul,pairing_selected] using
      congrArg (pairing F (rightElement F q.2)) eq
  calc
    a = a * (∑ q, weights F q * F.matrix q.1 q.2) := by rw [weights_sum,mul_one]
    _ = b * (∑ q, weights F q * F.matrix q.1 q.2) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      simpa only [mul_left_comm a (weights F q),mul_left_comm b (weights F q)] using
        congrArg (weights F q * ·) (h q)
    _ = b := by rw [weights_sum,mul_one]

include hr in
theorem kernel : LinearMap.ker (residues i f) = LinearMap.range (regular i f) := by
  ext v
  constructor
  · intro hz
    have mem (x : J i f) : v x ∈ J i f := by
      apply (orbit_eq_intersection i f).ge
      apply Ideal.mem_iInf.mpr
      intro j
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [←residue_apply i f j v x]
      exact LinearMap.congr_fun (congrFun (LinearMap.mem_ker.mp hz) j) _
    let w := v.codRestrict (J i f) mem
    obtain ⟨r,eq⟩ := endomorphism_scalar (F i f hr) w
    exact ⟨r,LinearMap.ext eq⟩
  · rintro ⟨r,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    apply (restrictEquiv i f j).injective
    ext x
    change residue i f j (regular i f r) (Submodule.inclusion (orbit_le i f j) x) = 0
    rw [residue_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((piece i f j).mul_mem_left r (orbit_le i f j x.property))

include hr in
theorem surjective : Function.Surjective (residues i f) := by
  intro n
  let F := F i f hr
  let z (j) : along i f j := restrictNormal i f j (n j)
  have lift (a : Fin 3) : ∃ t : T, ∀ j, Ideal.Quotient.mk (piece i f j) t = z j (leftElement F a) := by
    obtain ⟨u,hu⟩ := (split i f).surjective (fun j => z j (leftElement F a))
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective u
    exact ⟨t,fun j => by simpa only [split_mk] using congrFun hu j⟩
  choose b hb using lift
  let v : dual i f := ∑ q, (weights F q * b q.1) • pairing F (rightElement F q.2)
  refine ⟨v,?_⟩
  funext j
  apply (restrictEquiv i f j).injective
  ext x
  change residue i f j v (Submodule.inclusion (orbit_le i f j) x) = z j x
  rw [residue_apply]
  have hz := congrArg (z j) (reconstruct F x)
  rw [hz]
  simp only [v,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,map_sum,map_mul,map_smul]
  apply Finset.sum_congr rfl
  intro q _
  change (_ * Ideal.Quotient.mk (piece i f j) (b q.1)) * _ = (Ideal.Quotient.mk (piece i f j) (weights F q * pairing F (rightElement F q.2) x)) * _
  rw [hb,map_mul]
  exact mul_right_comm _ _ _

def quotient : (dual i f ⧸ LinearMap.range (regular i f)) ≃ₗ[T] (∀ j, normal i f j) :=
  (Submodule.quotEquivOfEq _ _ (kernel i f hr).symm).trans
    ((residues i f).quotKerEquivOfSurjective (surjective i f hr))

/-- The entire affine projective chart, without choosing a matrix pivot. -/
abbrev chart (i : Fin 3) := quotient i (RingHom.id (AffineRing i)) (chartFactorData i).regular

/-- The same exact quotient on every localization of the projective chart. -/
abbrev localized (i : Fin 3) (M : Submonoid (AffineRing i)) :=
  quotient (T := Localization M) i (algebraMap (AffineRing i) (Localization M))
    (CycleQ2SeedImageLocalization.localization_linkage_regular (chartFactorData i) M (Localization M))

end CycleQ2PencilMarkedOrbitNormalExact
#print axioms CycleQ2PencilMarkedOrbitNormalExact.chart
#print axioms CycleQ2PencilMarkedOrbitNormalExact.localized
