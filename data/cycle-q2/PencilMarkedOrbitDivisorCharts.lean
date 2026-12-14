import Proposal.GeometricSeedOrbitDivisor
import Proposal.GeometricSeedProjectiveImageCocycle
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Proposal.GeometricCartierNormalLift
import Proposal.GeometricSeedImageLocalization
import Proposal.SegreLocalSections

/-!
# Local residues and restriction maps for the marked orbit divisor

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! The quotient of the original orbit ideal splits into the three translated
curve quotients on each projective chart, and after every change of rings. -/
noncomputable section
namespace CycleQ2PencilMarkedOrbitChartQuotient
open AlgebraicGeometry Function CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2SeedOrbitDivisor CycleQ2SeedLinkageComponents CycleQ2SeedLinkageOrbitCover
  CycleQ2LinkageComponentDecomposition CycleQ2LinkageComponentAlgebra
  CycleQ2SegreTangentLocal CycleQ2SeedCechLocalizedBasis CycleQ2CurveRestriction

abbrev root := rootValues complexRoot
abbrev component (i j : Fin 3) := originalCurveTranslateIdeal i (root j)

private theorem cone_coprime (i j k : Fin 3) (hne : j ≠ k) :
    localComponent .left (57:ℂ) Complex.I {i} (root j) ⊔
      localComponent .left (57:ℂ) Complex.I {i} (root k) = ⊤ := by
  let f := localScalar (57:ℂ) Complex.I {i}
  let g := algebraMap (SeedRing (57:ℂ) Complex.I) (ConeRing i)
  have hI : Complex.I ≠ 1 := fun h => by have e := congrArg Complex.im h; norm_num at e
  have cov := local_orbit_vertex_cover .left (57:ℂ) Complex.I (by norm_num) Complex.I_ne_zero hI {i}
    (Finset.singleton_nonempty i)
  rw [localLinkageIdeal_eq_generic] at cov
  have eq (j : Fin 3) : (f (root j))^3 = 1 := by
    rw [← map_pow,rootValues_cube complexRoot complexRoot_quadratic,map_one]
  have hu := complexRoot_units j k hne
  apply components_sup_top _ _ _ _ _ _ (eq j) (eq k)
  · simpa only [map_sub] using hu.1.map f
  · simpa only [map_sub,map_pow] using hu.2.map f
  · exact cov

theorem coprime (i : Fin 3) : Pairwise (IsCoprime on component i) := by
  intro j k h
  apply Ideal.isCoprime_iff_sup_eq.mpr
  rw [component,component,originalCurveTranslateIdeal_eq_component i _ (rootValues_cube _ complexRoot_quadratic _),
    originalCurveTranslateIdeal_eq_component i _ (rootValues_cube _ complexRoot_quadratic _)]
  simpa only [affineComponentIdeal,Ideal.map_sup,Ideal.map_top] using
    congrArg (Ideal.map (coneToChart i)) (cone_coprime i j k h)

variable {T : Type} [CommRing T] (i : Fin 3) (f : AffineRing i →+* T)
abbrev piece (j : Fin 3) := (component i j).map f

theorem pieces_coprime : Pairwise (IsCoprime on piece i f) := by
  intro j k h
  apply Ideal.isCoprime_iff_sup_eq.mpr
  simpa only [piece,Ideal.map_sup,Ideal.map_top] using
    congrArg (Ideal.map f) (Ideal.isCoprime_iff_sup_eq.mp (coprime i h))

theorem orbit_eq_intersection : (OrbitIdeal i).map f = ⨅ j, piece i f j := by
  have hp : (OrbitIdeal i).map f = ∏ j, piece i f j := by
    rw [orbitIdeal_eq_originalCurveTranslate_product,Ideal.map_mul,Ideal.map_mul,Fin.prod_univ_three]
    rfl
  rw [hp]
  simpa only [Finset.mem_univ,true_implies,iInf_pos] using
    (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s:=Finset.univ) (J:=piece i f) (fun _ _ _ _ h => pieces_coprime i f h))

/-- The map on each component is the original quotient of the same function. -/
def split : (T ⧸ (OrbitIdeal i).map f) ≃+* (∀ j, T ⧸ piece i f j) :=
  (Ideal.quotEquivOfEq (orbit_eq_intersection i f)).trans
    (Ideal.quotientInfRingEquivPiQuotient (piece i f) (pieces_coprime i f))

@[simp] theorem split_mk (r : T) (j : Fin 3) :
    split i f (Ideal.Quotient.mk _ r) j = Ideal.Quotient.mk _ r := by
  simp only [split,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,Ideal.quotientInfRingEquivPiQuotient_mk_apply]

def changeRings {U : Type} [CommRing U] (g : T →+* U) (J : Ideal (AffineRing i)) :
    (T ⧸ J.map f) →+* (U ⧸ J.map (g.comp f)) :=
  Ideal.quotientMap _ g (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_map]))

/-- Component projections commute with restriction, including restrictions
from a projective chart to a smaller common open. -/
theorem split_natural {U : Type} [CommRing U] (g : T →+* U) (s : T ⧸ (OrbitIdeal i).map f) (j : Fin 3) :
    split i (g.comp f) (changeRings i f g (OrbitIdeal i) s) j =
      changeRings i f g (component i j) (split i f s j) := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective s
  simp only [changeRings,Ideal.quotientMap_mk,split_mk]

abbrev sections (V : Surface.Opens) (hi : V ≤ Patch i) := split i (chartSectionMap i V hi)

end CycleQ2PencilMarkedOrbitChartQuotient

end

/-! On an orbit Cartier chart the quotient of inverse-ideal functionals by
regular functions has one coordinate on each translated curve. The coordinate
is evaluation on the actual generator, reduced modulo the component ideal. -/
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

end

/-! Intrinsic normals of the three disjoint translates. The map from each
component normal to the product ideal is precomposition with inclusion.
Its inverse is independent of the lift of the CRT idempotent. -/
noncomputable section
namespace CycleQ2PencilMarkedOrbitNormal
open CycleQ2SeedProjectiveImageChart CycleQ2PencilMarkedOrbitChartQuotient
  CycleQ2PencilMarkedOrbitPoleQuotient
variable {T : Type} [CommRing T] (i : Fin 3) (f : AffineRing i →+* T)

abbrev pieceQuot (j : Fin 3) := T ⧸ piece i f j
abbrev normal (j : Fin 3) := piece i f j →ₗ[T] pieceQuot i f j
abbrev along (j : Fin 3) := J i f →ₗ[T] pieceQuot i f j

theorem orbit_le (j : Fin 3) : J i f ≤ piece i f j :=
  (orbit_eq_intersection i f).le.trans (iInf_le _ j)

def restrictNormal (j : Fin 3) : normal i f j →ₗ[T] along i f j :=
  LinearMap.lcomp T _ (Submodule.inclusion (orbit_le i f j))

private theorem separator (j : Fin 3) : ∃ e : T, Ideal.Quotient.mk (piece i f j) e = 1 ∧
    ∀ k, k ≠ j → e ∈ piece i f k := by
  classical
  let δ (k : Fin 3) : pieceQuot i f k := if k = j then 1 else 0
  obtain ⟨x,hx⟩ := (split i f).surjective δ
  obtain ⟨e,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨e,?_,?_⟩
  · simpa [δ] using congrFun hx j
  · intro k hk
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [δ,hk] using congrFun hx k

private def extendBy (j : Fin 3) (e : T) (h : ∀ k, k ≠ j → e ∈ piece i f k) :
    piece i f j →ₗ[T] J i f where
  toFun x := ⟨e*x, (orbit_eq_intersection i f).ge <| Ideal.mem_iInf.mpr fun k => by
    by_cases hk : k = j
    · subst k
      exact (piece i f j).mul_mem_left _ x.property
    · exact (piece i f k).mul_mem_right _ (h k hk)⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' r x := Subtype.ext (show e*(r*x.val)=r*(e*x.val) by ring)

private theorem scalar_one (j : Fin 3) (e : T) (h : Ideal.Quotient.mk (piece i f j) e = 1)
    (y : pieceQuot i f j) : e • y = y :=
  (congrArg (· * y) h).trans (one_mul _)

theorem restrictNormal_bijective (j : Fin 3) : Function.Bijective (restrictNormal i f j) := by
  obtain ⟨e,he,hk⟩ := separator i f j
  let l := Submodule.inclusion (orbit_le i f j)
  let m := extendBy i f j e hk
  have h₁ (x : piece i f j) : l (m x) = e • x := Subtype.ext rfl
  have h₂ (x : J i f) : m (l x) = e • x := Subtype.ext rfl
  constructor
  · intro v w hv
    ext x
    have hx := LinearMap.congr_fun hv (m x)
    change v (l (m x)) = w (l (m x)) at hx
    simpa only [h₁,map_smul,scalar_one i f j e he] using hx
  · intro w
    refine ⟨w.comp m,?_⟩
    ext x
    change w (m (l x)) = w x
    rw [h₂,map_smul,scalar_one i f j e he]

def restrictEquiv (j : Fin 3) : normal i f j ≃ₗ[T] along i f j :=
  LinearEquiv.ofBijective _ (restrictNormal_bijective i f j)

/-- The component residue is characterized on the product ideal by reduction
of the value of the inverse-ideal functional. -/
def residue (j : Fin 3) : dual i f →ₗ[T] normal i f j :=
  (restrictEquiv i f j).symm.toLinearMap.comp
    (LinearMap.llcomp T (J i f) T (pieceQuot i f j) ((piece i f j).mkQ))

theorem residue_apply (j : Fin 3) (v : dual i f) (x : J i f) :
    residue i f j v (Submodule.inclusion (orbit_le i f j) x) =
      Ideal.Quotient.mk _ (v x) :=
  LinearMap.congr_fun ((restrictEquiv i f j).apply_symm_apply _) x

def residues : dual i f →ₗ[T] (∀ j, normal i f j) := LinearMap.pi (residue i f)

/-- Compatibility on the product ideal determines the residue on an entire
component, even if the change of rings changes the chart index. -/
theorem residue_natural {D : Type} [CommRing D] (a : Fin 3) (p : AffineRing a →+* D)
    (g : T →+* D) (h : ∀ j, piece i f j ≤ (piece a p j).comap g)
    (hJ : J i f ≤ (J a p).comap g) (v : dual i f) (w : dual a p)
    (hw : ∀ x : J i f, w ⟨g x,hJ x.property⟩ = g (v x))
    (j : Fin 3) (x : piece i f j) :
    residue a p j w ⟨g x,h j x.property⟩ =
      Ideal.quotientMap (piece a p j) g (h j) (residue i f j v x) := by
  obtain ⟨e,he,hk⟩ := separator i f j
  let y := extendBy i f j e hk x
  let z : J a p := ⟨g y,hJ y.property⟩
  let x' : piece a p j := ⟨g x,h j x.property⟩
  let ρ := Ideal.quotientMap (piece a p j) g (h j)
  have he' : Ideal.Quotient.mk (piece a p j) (g e) = 1 := by
    exact (congrArg ρ he).trans (map_one ρ)
  have h₁ : Submodule.inclusion (orbit_le i f j) y = e • x := Subtype.ext rfl
  have h₂ : Submodule.inclusion (orbit_le a p j) z = g e • x' := Subtype.ext (map_mul g _ _)
  have ev₁ := residue_apply i f j v y
  have ev₂ := residue_apply a p j w z
  rw [h₁,map_smul,scalar_one i f j e he] at ev₁
  rw [h₂,map_smul,scalar_one a p j _ he'] at ev₂
  change residue a p j w x' = ρ _
  rw [ev₂,ev₁]
  exact congrArg (Ideal.Quotient.mk _) (hw y)

end CycleQ2PencilMarkedOrbitNormal

end

/-! A short exact sequence on the entire affine orbit chart and every
localization. Its quotient consists of the three component normal modules. -/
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

end

/-! The intrinsic normal residue is compatible with the actual projective
coordinate changes and section restriction maps. -/
noncomputable section
namespace CycleQ2PencilMarkedOrbitOverlapNormal
open AlgebraicGeometry CategoryTheory MvPolynomial CycleQ2SeedTrace CycleQ2NormalConnecting
  CycleQ2GeometricSeedNormalIdeals CycleQ2CartierSurfaceGrading CycleQ2SeedCyclicAction
  CycleQ2GeometricCartierNormalLift CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2SeedOrbitDivisor CycleQ2PencilMarkedOrbitChartQuotient CycleQ2PencilMarkedOrbitPoleQuotient
  CycleQ2PencilMarkedOrbitNormal

private theorem action_weight (z : ℂ) {p : WeightedPoly} {d : ℕ} (h : p.IsWeightedHomogeneous weight d) :
    (polynomialAction z p).IsWeightedHomogeneous weight d := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using isWeightedHomogeneous_zero ℂ weight d
  | add p q hp hq ihp ihq => simpa only [map_add] using ihp.add ihq
  | monomial n c hn =>
    rw [polynomialAction_monomial]
    apply IsWeightedHomogeneous.C_mul
    exact isWeightedHomogeneous_monomial _ n c hn

private theorem equation_weight (a : Fin 3) : ∃ d, (curveEquations 57 1 a).IsWeightedHomogeneous weight d := by
  fin_cases a
  · exact ⟨2,originalF1_homogeneous 57⟩
  · exact ⟨2,originalF2_homogeneous⟩
  · exact ⟨3,thetaH_homogeneous 1⟩

variable (i a : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) (ha : V ≤ Patch a)
abbrev componentSections (j : Fin 3) := piece i (chartSectionMap i V hi) j
abbrev orbitSections := J i (chartSectionMap i V hi)

private theorem chart_generators (j : Fin 3) : componentSections i V hi j =
    Ideal.span (Set.range fun k : Fin 3 => polynomialSection i V hi (polynomialAction (root j) (curveEquations 57 1 k))) := by
  rw [componentSections,piece,component,originalCurveTranslateIdeal,Ideal.map_map,
    ambientCurveIdeal,Ideal.map_span,← Set.range_comp]
  rfl

private theorem piece_le (j : Fin 3) : componentSections a V ha j ≤ componentSections i V hi j := by
  rw [chart_generators,chart_generators]
  apply Ideal.span_le.mpr
  rintro _ ⟨k,rfl⟩
  obtain ⟨d,hd⟩ := equation_weight k
  dsimp only
  rw [polynomialSection_change i a V hi ha d _ (action_weight (root j) hd)]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k,rfl⟩)

theorem component_eq (j : Fin 3) : componentSections a V ha j = componentSections i V hi j :=
  le_antisymm (piece_le i a V hi ha j) (piece_le a i V ha hi j)

theorem orbit_eq : orbitSections a V ha = orbitSections i V hi := by
  simp only [orbitSections,J,orbit_eq_intersection]
  exact congrArg iInf (funext (component_eq i a V hi ha))

variable {W : Surface.Opens} (hw : W ≤ V) (hb : W ≤ Patch a)
abbrev resMap := (Surface.presheaf.map (homOfLE hw).op).hom

theorem component_res (j : Fin 3) :
    (componentSections i V hi j).map (resMap V hw) = componentSections a W hb j := by
  rw [component_eq i a W (hw.trans hi) hb,chart_generators,chart_generators,
    Ideal.map_span,← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  exact funext fun k => polynomialSection_restrict i V W hw hi _

theorem orbit_res : (orbitSections i V hi).map (resMap V hw) = orbitSections a W hb := by
  rw [orbit_eq i a W (hw.trans hi) hb]
  change ((OrbitIdeal i).map (chartSectionMap i V hi)).map _ = _
  rw [Ideal.map_map]
  apply congrArg (Ideal.map · (OrbitIdeal i))
  apply RingHom.ext
  intro r
  exact CycleQ2GeometricAffineChartSections.chartSection_naturality
    (CycleQ2GeometricSurfaceDehomogenizedCharts.coordinateAffineChart 57 1 i.succ)
    (V := Over.mk (homOfLE (hw.trans hi))) (W := Over.mk (homOfLE hi))
    (Over.homMk (show W ⟶ V from homOfLE hw)) r

/-- Changing the projective coordinate chart and restricting to a smaller
open carries the residue to the residue of the restricted functional. -/
theorem restrict_residue (v : dual i (chartSectionMap i V hi))
    (u : dual a (chartSectionMap a W hb))
    (hu : ∀ x : orbitSections i V hi,
      u ⟨resMap V hw x,(Ideal.map_le_iff_le_comap.mp (orbit_res i a V hi hw hb).le) x.property⟩ =
        resMap V hw (v x)) (j : Fin 3) (x : componentSections i V hi j) :
    let H := Ideal.map_le_iff_le_comap.mp (component_res i a V hi hw hb j).le
    residue a (chartSectionMap a W hb) j u ⟨resMap V hw x,H x.property⟩ =
      Ideal.quotientMap _ (resMap V hw) H (residue i (chartSectionMap i V hi) j v x) :=
  residue_natural i _ a _ _ (fun k => Ideal.map_le_iff_le_comap.mp (component_res i a V hi hw hb k).le)
    (Ideal.map_le_iff_le_comap.mp (orbit_res i a V hi hw hb).le) v u hu j x

end CycleQ2PencilMarkedOrbitOverlapNormal

end

/-! Restriction of inverse-ideal functionals on the original surface. -/

section

set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitPoleRestriction
open AlgebraicGeometry CategoryTheory CycleQ2SeedProjectiveImageChart
  CycleQ2SeedProjectiveImageCocycle CycleQ2PencilMarkedOrbitOverlapNormal
  CycleQ2PencilMarkedOrbitPoleQuotient CycleQ2GeometricAffineChartSections
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2SegreFactorSequence CycleQ2SegreLinkageDuality

private theorem affine_regular {R : Type} [CommRing R] (c : R)
    (hc : Function.Injective (fun z : R => c*z)) (U : (Spec (CommRingCat.of R)).Opens) :
    Function.Injective (fun z : CycleQ2GeometricAffineDifferentialSheaf.AffineSections R U => algebraMap R _ c * z) := by
  intro s t h
  apply Subtype.ext
  funext x
  apply CycleQ2LinkageIdealPrincipal.localization_mul_injective x.1.asIdeal.primeCompl
    (StructureSheaf.Localizations R x.1) c hc
  exact congrArg (fun k : CycleQ2GeometricAffineDifferentialSheaf.AffineSections R U => k.1 x) h

/-- Linkage remains regular on every subopen of each original affine chart. -/
theorem regular_on (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) :
    Function.Injective (fun z : Γ(Surface,V) => chartSectionMap i V hi (chartFactorData i).linkage * z) := by
  let e := chartSectionIso (coordinateAffineChart 57 1 i.succ) (Over.mk (homOfLE hi))
  intro s t h
  apply e.commRingCatIsoToRingEquiv.injective
  change e.hom s = e.hom t
  apply affine_regular _ (chartFactorData i).regular
    ((chartOpensEquiv (coordinateAffineChart 57 1 i.succ)).functor.obj (Over.mk (homOfLE hi)))
  have he : e.hom (chartSectionMap i V hi (chartFactorData i).linkage) =
      algebraMap (AffineRing i) (CycleQ2GeometricAffineDifferentialSheaf.AffineSections (AffineRing i)
        ((chartOpensEquiv (coordinateAffineChart 57 1 i.succ)).functor.obj (Over.mk (homOfLE hi)))) (chartFactorData i).linkage :=
    e.inv_hom_id_apply _
  have hh := congrArg e.hom h
  rw [map_mul,map_mul,he] at hh
  exact hh

section Rings
variable {R T : Type} [CommRing R] [CommRing T] (g : R →+* T) (I : Ideal R) (K : Ideal T)
    (eq : I.map g = K)
abbrev sendIdeal (x : I) : K := ⟨g x,eq.le (Ideal.mem_map_of_mem g x.property)⟩

theorem ext_on_image {N : Type} [AddCommGroup N] [Module T N] (v w : K →ₗ[T] N)
    (h : ∀ x : I, v (sendIdeal g I K eq x) = w (sendIdeal g I K eq x)) : v = w := by
  let D := (LinearMap.ker (v-w)).map K.subtype
  have H : I.map g ≤ D := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    refine ⟨sendIdeal g I K eq ⟨x,hx⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    exact sub_eq_zero.mpr (h ⟨x,hx⟩)
  ext x
  obtain ⟨y,hy,ey⟩ := H (eq.ge x.property)
  have e : y = x := Subtype.ext ey
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (e ▸ hy))

variable (F : FactorData R) (hr : Function.Injective fun z : T => g F.linkage * z)
    (L : Ideal T) (hl : F.leftIdeal.map g = L)

include hr in
/-- The extension is uniquely determined on the image of the source ideal. -/
theorem exists_unique_extension (v : F.leftIdeal →ₗ[R] R) :
    ∃! w : L →ₗ[T] T, ∀ x : F.leftIdeal, w (sendIdeal g F.leftIdeal L hl x) = g (v x) := by
  let y := (rightEquivLeftDual F).symm v
  let G := mapFactorData F g hr
  let y' := mappedRight F g hr y
  let k := LinearEquiv.ofEq (R := T) L G.leftIdeal hl.symm
  let w := (pairing G y').comp k.toLinearMap
  have hw (x : F.leftIdeal) : w (sendIdeal g F.leftIdeal L hl x) = g (v x) := by
    have hx : k (sendIdeal g F.leftIdeal L hl x) = mappedLeft F g hr x := Subtype.ext rfl
    change pairing G y' (k _) = _
    rw [hx,mapFactorData_pairing]
    exact congrArg g (LinearMap.congr_fun ((rightEquivLeftDual F).apply_symm_apply v) x)
  exact ⟨w,hw,fun u hu => ext_on_image g F.leftIdeal L hl u w (fun x => (hu x).trans (hw x).symm)⟩
end Rings

variable (i a : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) {W : Surface.Opens} (h : W ≤ V) (ha : W ≤ Patch a)
abbrev pole := dual i (chartSectionMap i V hi)
abbrev mapOrbit := sendIdeal (resMap V h) _ _ (orbit_res i a V hi h ha)

private theorem section_extends (v : pole i V hi) :
    ∃! w : pole a W ha, ∀ x : orbitSections i V hi, w (mapOrbit i a V hi h ha x) = resMap V h (v x) := by
  let F := mapFactorData (chartFactorData i) (chartSectionMap i V hi) (regular_on i V hi)
  have hl : (resMap V h) F.linkage = chartSectionMap i W (h.trans hi) (chartFactorData i).linkage :=
    chartSection_naturality (coordinateAffineChart 57 1 i.succ)
      (V := Over.mk (homOfLE (h.trans hi))) (W := Over.mk (homOfLE hi))
      (Over.homMk (show W ⟶ V from homOfLE h)) _
  apply exists_unique_extension (resMap V h) F _ (orbitSections a W ha) (orbit_res i a V hi h ha) v
  rw [hl]
  exact regular_on i W _

def restrictPole (v : pole i V hi) : pole a W ha := (section_extends i a V hi h ha v).exists.choose

theorem restrictPole_image (v : pole i V hi) (x : orbitSections i V hi) :
    restrictPole i a V hi h ha v (mapOrbit i a V hi h ha x) = resMap V h (v x) :=
  (section_extends i a V hi h ha v).exists.choose_spec x

theorem restrictPole_ext (u v : pole a W ha)
    (H : ∀ x : orbitSections i V hi, u (mapOrbit i a V hi h ha x) = v (mapOrbit i a V hi h ha x)) : u = v :=
  ext_on_image _ _ _ (orbit_res i a V hi h ha) _ _ H

end CycleQ2PencilMarkedOrbitPoleRestriction

end

end

/-! The degree-d twist of the orbit divisor sequence on chart opens.
All three restriction maps also allow a change of projective coordinates. -/
noncomputable section
namespace CycleQ2PencilMarkedOrbitDivisorCharts
open CategoryTheory AlgebraicGeometry CycleQ2SeedProjectiveImageCocycle
  CycleQ2PencilMarkedOrbitOverlapNormal CycleQ2PencilMarkedOrbitPoleRestriction
  CycleQ2PencilMarkedOrbitNormal CycleQ2PencilMarkedOrbitNormalExact
  CycleQ2PencilMarkedOrbitPoleQuotient
structure Chart where
  V : Surface.Opens
  i : Fin 3
  within : V ≤ Patch i

variable {A B C : Chart}
abbrev scalar (A : Chart) := Γ(Surface,A.V)
abbrev ideal (A : Chart) := orbitSections A.i A.V A.within
abbrev poles (A : Chart) := pole A.i A.V A.within
abbrev part (A : Chart) (j : Fin 3) := componentSections A.i A.V A.within j
abbrev normals (A : Chart) := ∀ j, part A j →ₗ[scalar A] scalar A ⧸ part A j
abbrev inc (A : Chart) := regular A.i (chartSectionMap A.i A.V A.within)
abbrev red (A : Chart) := residues A.i (chartSectionMap A.i A.V A.within)

def coefficient (d : ℕ) (h : B.V ≤ A.V) : scalar B :=
  ↑(transitionUnit A.i B.i B.V (h.trans A.within) B.within ^ d)

def scalarRes (d : ℕ) (h : B.V ≤ A.V) : scalar A →+ scalar B :=
  (AddMonoidHom.mulLeft (coefficient d h)).comp (resMap A.V h).toAddMonoidHom

private theorem ring_comp (h : B.V ≤ A.V) (k : C.V ≤ B.V) (x : scalar A) :
    resMap B.V k (resMap A.V h x) = resMap A.V (k.trans h) x :=
  (ConcreteCategory.congr_hom (Surface.presheaf.map_comp (homOfLE h).op (homOfLE k).op) x).symm

private theorem ring_id (x : scalar A) : resMap A.V (le_refl _) x = x :=
  ConcreteCategory.congr_hom (Surface.presheaf.map_id _) x

theorem scalarRes_self (d : ℕ) (x : scalar A) : scalarRes (A := A) (B := A) d le_rfl x = x := by
  change (↑(transitionUnit A.i A.i A.V A.within A.within ^ d) : scalar A) * _ = x
  rw [transitionUnit_self,one_pow,Units.val_one,one_mul]
  exact ring_id (A := A) x

theorem scalarRes_comp (d : ℕ) (h : B.V ≤ A.V) (k : C.V ≤ B.V) (x : scalar A) :
    scalarRes d k (scalarRes d h x) = scalarRes d (k.trans h) x := by
  have scale := congrArg Units.val (transitionUnit_restrict A.i B.i B.V C.V k (h.trans A.within) B.within)
  change resMap B.V k ↑(transitionUnit A.i B.i B.V (h.trans A.within) B.within) =
    ↑(transitionUnit A.i B.i C.V (k.trans (h.trans A.within)) (k.trans B.within)) at scale
  have hs : resMap B.V k (coefficient d h) =
      ↑(transitionUnit A.i B.i C.V (k.trans (h.trans A.within)) (k.trans B.within) ^ d) := by
    simpa only [coefficient,Units.val_pow_eq_pow_val,map_pow] using congrArg (· ^ d) scale
  change coefficient d k * resMap B.V k (coefficient d h * resMap A.V h x) = _ * _
  rw [map_mul,hs,ring_comp,←mul_assoc]
  exact congrArg (· * resMap A.V (k.trans h) x) (congrArg Units.val
    (transitionUnit_power_cocycle d A.i B.i C.i C.V _ _ _))

abbrev moved (h : B.V ≤ A.V) := mapOrbit A.i B.i A.V A.within h B.within
def poleRes (d : ℕ) (h : B.V ≤ A.V) : poles A →+ poles B where
  toFun v := coefficient d h • restrictPole A.i B.i A.V A.within h B.within v
  map_zero' := by
    apply restrictPole_ext A.i B.i A.V A.within h B.within
    intro x
    simp only [LinearMap.smul_apply,restrictPole_image,LinearMap.zero_apply,map_zero,smul_zero]
  map_add' v w := by
    apply restrictPole_ext A.i B.i A.V A.within h B.within
    intro x
    simp only [LinearMap.smul_apply,LinearMap.add_apply,restrictPole_image,map_add,smul_add]

theorem poleRes_image (d : ℕ) (h : B.V ≤ A.V) (v : poles A) (x : ideal A) :
    poleRes d h v (moved h x) = scalarRes d h (v x) := by
  change coefficient d h * restrictPole _ _ _ _ _ _ v (moved h x) = _
  rw [restrictPole_image]
  rfl

theorem poleRes_self (d : ℕ) (v : poles A) : poleRes (A := A) (B := A) d le_rfl v = v := by
  ext x
  have eq : moved (A := A) (B := A) le_rfl x = x := Subtype.ext (ring_id x.val)
  exact (congrArg ((poleRes d (le_refl A.V)) v) eq.symm).trans
    ((poleRes_image d le_rfl v x).trans (scalarRes_self d _))

theorem poleRes_comp (d : ℕ) (h : B.V ≤ A.V) (k : C.V ≤ B.V) (v : poles A) :
    poleRes d k (poleRes d h v) = poleRes d (k.trans h) v := by
  apply restrictPole_ext A.i C.i A.V A.within (k.trans h) C.within
  intro x
  have eq : moved k (moved h x) = moved (k.trans h) x := Subtype.ext (ring_comp h k x.val)
  change poleRes d k (poleRes d h v) (moved (k.trans h) x) = _
  rw [←eq,poleRes_image,poleRes_image,scalarRes_comp,poleRes_image]

theorem inc_natural (d : ℕ) (h : B.V ≤ A.V) (r : scalar A) :
    poleRes d h (inc A r) = inc B (scalarRes d h r) := by
  apply restrictPole_ext A.i B.i A.V A.within h B.within
  intro x
  change poleRes d h (inc A r) (moved h x) = _
  rw [poleRes_image]
  change coefficient d h * resMap A.V h (r*x.val) = (coefficient d h*resMap A.V h r)*resMap A.V h x.val
  rw [map_mul,mul_assoc]

theorem red_surjective (A : Chart) : Function.Surjective (red A) :=
  surjective A.i _ (regular_on A.i A.V A.within)
theorem red_kernel (A : Chart) : LinearMap.ker (red A) = LinearMap.range (inc A) :=
  CycleQ2PencilMarkedOrbitNormalExact.kernel A.i _ (regular_on A.i A.V A.within)
theorem inc_injective (A : Chart) : Function.Injective (inc A) :=
  regular_injective A.i _ (regular_on A.i A.V A.within)

private def liftNormal (n : normals A) : poles A := (red_surjective A n).choose
private theorem liftNormal_spec (n : normals A) : red A (liftNormal n) = n := (red_surjective A n).choose_spec

private theorem respects_kernel (d : ℕ) (h : B.V ≤ A.V) {v w : poles A} (e : red A v = red A w) :
    red B (poleRes d h v) = red B (poleRes d h w) := by
  have he : v-w ∈ LinearMap.ker (red A) := by rw [LinearMap.mem_ker,map_sub,e,sub_self]
  obtain ⟨r,hr⟩ := (red_kernel A).le he
  have hz := (red_kernel B).ge (LinearMap.mem_range_self (inc B) (scalarRes d h r))
  rw [LinearMap.mem_ker,←inc_natural,hr,map_sub,map_sub] at hz
  exact sub_eq_zero.mp hz

def normalRes (d : ℕ) (h : B.V ≤ A.V) : normals A →+ normals B where
  toFun n := red B (poleRes d h (liftNormal n))
  map_zero' := (respects_kernel d h ((liftNormal_spec (A := A) 0).trans (map_zero (red A)).symm)).trans
    (by rw [map_zero,map_zero])
  map_add' n m := by
    have H : red A (liftNormal (n+m)) = red A (liftNormal n + liftNormal m) := by
      rw [map_add,liftNormal_spec,liftNormal_spec,liftNormal_spec]
    exact (respects_kernel d h H).trans (by rw [map_add,map_add])

theorem red_natural (d : ℕ) (h : B.V ≤ A.V) (v : poles A) :
    normalRes d h (red A v) = red B (poleRes d h v) := respects_kernel d h (liftNormal_spec _)

theorem normalRes_self (d : ℕ) (n : normals A) : normalRes (A := A) (B := A) d le_rfl n = n := by
  obtain ⟨v,rfl⟩ := red_surjective A n
  rw [red_natural,poleRes_self]

theorem normalRes_comp (d : ℕ) (h : B.V ≤ A.V) (k : C.V ≤ B.V) (n : normals A) :
    normalRes d k (normalRes d h n) = normalRes d (k.trans h) n := by
  obtain ⟨v,rfl⟩ := red_surjective A n
  rw [red_natural,red_natural,red_natural,poleRes_comp]

end CycleQ2PencilMarkedOrbitDivisorCharts

end
