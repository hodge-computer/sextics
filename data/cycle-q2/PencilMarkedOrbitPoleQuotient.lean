import Proposal.PencilMarkedOrbitChartQuotient
import Proposal.GeometricCartierNormalLift

/-! On an orbit Cartier chart the quotient of inverse-ideal functionals by
regular functions has one coordinate on each translated curve. The coordinate
is evaluation on the actual generator, reduced modulo the component ideal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CycleQ2PencilMarkedOrbitPoleQuotient
open CycleQ2PencilMarkedOrbitChartQuotient CycleQ2SeedProjectiveImageChart CycleQ2GeometricCartierNormalLift
variable {T : Type} [CommRing T] (i : Fin 3) (f : AffineRing i →+* T)
abbrev J := (OrbitIdeal i).map f
abbrev dual := J i f →ₗ[T] T
abbrev regular : T →ₗ[T] dual i f := LinearMap.toSpanSingleton T _ (J i f).subtype
variable (q : T) (hq : J i f = Ideal.span {q})
private def generator : J i f := ⟨q, hq ▸ Ideal.subset_span (Set.mem_singleton q)⟩

def coordinates : dual i f →ₗ[T] (∀ j, T ⧸ piece i f j) where
  toFun v j := Ideal.Quotient.mk _ (v (generator i f q hq))
  map_add' a b := by ext j; exact map_add (Ideal.Quotient.mk _) _ _
  map_smul' r a := by funext j; exact (Ideal.Quotient.mk _).map_mul r _

variable (hr : IsSMulRegular T q)
include hr in
private theorem eval_injective : Function.Injective (fun v : dual i f => v (generator i f q hq)) := by
  intro a b e
  change a (generator i f q hq) = b (generator i f q hq) at e
  ext w
  obtain ⟨r,eq⟩ := (principalIdealEquiv (J i f) q hr hq).surjective w
  have eq' : r • generator i f q hq = w := eq
  rw [←eq',map_smul,map_smul,e]

include hr in
private theorem eval_surjective : Function.Surjective (fun v : dual i f => v (generator i f q hq)) := by
  intro r
  let e := principalIdealEquiv (J i f) q hr hq
  refine ⟨r • e.symm.toLinearMap,?_⟩
  have h : e 1 = generator i f q hq := Subtype.ext (one_mul _)
  change r * e.symm (generator i f q hq) = r
  rw [←h,LinearEquiv.symm_apply_apply,mul_one]

include hr in
theorem kernel : LinearMap.ker (coordinates i f q hq) = LinearMap.range (regular i f) := by
  ext v
  constructor
  · intro hz
    have hz' : (split i f) (Ideal.Quotient.mk _ (v (generator i f q hq))) = 0 := by
      funext j
      exact congrFun (LinearMap.mem_ker.mp hz) j
    have h := Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff (split i f) (split i f).injective).mp hz')
    obtain ⟨r,eq⟩ := Ideal.mem_span_singleton'.mp (hq.le h)
    exact ⟨r,eval_injective i f q hq hr eq⟩
  · rintro ⟨r,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change r*q ∈ piece i f j
    apply (piece i f j).mul_mem_left
    have H : J i f ≤ piece i f j := (orbit_eq_intersection i f).le.trans (iInf_le _ j)
    exact H (generator i f q hq).property

include hr in
theorem surjective : Function.Surjective (coordinates i f q hq) := by
  intro w
  obtain ⟨a,ha⟩ := (split i f).surjective w
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,hv⟩ := eval_surjective i f q hq hr r
  change v (generator i f q hq) = r at hv
  refine ⟨v,?_⟩
  funext j
  change Ideal.Quotient.mk _ (v (generator i f q hq)) = _
  rw [hv,←ha,split_mk]

def quotient : (dual i f ⧸ LinearMap.range (regular i f)) ≃ₗ[T] (∀ j, T ⧸ piece i f j) :=
  (Submodule.quotEquivOfEq _ _ (kernel i f q hq hr).symm).trans
    ((coordinates i f q hq).quotKerEquivOfSurjective (surjective i f q hq hr))

/-- Changing the local equation changes every residue coordinate by the
restriction of the same unit. -/
theorem change_generator (q' : T) (hq' : J i f = Ideal.span {q'}) (u : Tˣ)
    (hu : q' = (u:T)*q) (v : dual i f) (j : Fin 3) :
    coordinates i f q' hq' v j = Ideal.Quotient.mk _ (u:T) * coordinates i f q hq v j := by
  have eq : generator i f q' hq' = (u:T) • generator i f q hq := Subtype.ext hu
  change Ideal.Quotient.mk _ (v (generator i f q' hq')) = _
  rw [eq,map_smul]
  exact map_mul (Ideal.Quotient.mk _) _ _

/-- The equation of any other principal component is a unit on this component. -/
theorem other_equation_unit (j k : Fin 3) (hne : j ≠ k) (b : T)
    (hb : piece i f k = Ideal.span {b}) : IsUnit (Ideal.Quotient.mk (piece i f j) b) := by
  have hs := Ideal.isCoprime_iff_sup_eq.mp (pieces_coprime i f hne)
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp
    (show (1:T) ∈ piece i f j ⊔ piece i f k by rw [hs]; exact Submodule.mem_top)
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton'.mp (hb.le hv)
  apply isUnit_iff_exists_inv'.mpr
  refine ⟨Ideal.Quotient.mk _ t,?_⟩
  have he := congrArg (Ideal.Quotient.mk (piece i f j)) e
  rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hu,zero_add,←ht,map_mul,map_one] at he
  exact he

/-- Inclusion of the product ideal into a component ideal multiplies the
normal coordinate by the remaining factors of the local product equation. -/
theorem restrict_component (j : Fin 3) (a b : T) (hb : b ∈ piece i f j) (hp : q = a*b)
    (v : piece i f j →ₗ[T] T) :
    let incl := Submodule.inclusion ((orbit_eq_intersection i f).le.trans (iInf_le _ j))
    coordinates i f q hq (v.comp incl) j =
      Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ (v ⟨b,hb⟩) := by
  dsimp only
  have hi := (orbit_eq_intersection i f).le.trans (iInf_le _ j)
  have eq : (Submodule.inclusion hi) (generator i f q hq) = a • (⟨b,hb⟩ : piece i f j) :=
    Subtype.ext hp
  change Ideal.Quotient.mk _ (v ((Submodule.inclusion hi) (generator i f q hq))) = _
  rw [eq,map_smul]
  exact map_mul (Ideal.Quotient.mk _) _ _

end CycleQ2PencilMarkedOrbitPoleQuotient
#print axioms CycleQ2PencilMarkedOrbitPoleQuotient.quotient
#print axioms CycleQ2PencilMarkedOrbitPoleQuotient.change_generator
#print axioms CycleQ2PencilMarkedOrbitPoleQuotient.other_equation_unit
#print axioms CycleQ2PencilMarkedOrbitPoleQuotient.restrict_component
