import Proposal.CurveRestrictionBases
import Proposal.GeometricProjectiveCharts
import Proposal.GeometricProjectiveFrames
import Proposal.GeometricAffineCohomology
import Proposal.GeometricThreeOpenH2

/-!
# Vanishing of first cohomology for twists of degree at least two on the orbit curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-! Homogeneous two-chart numerators on the original marked orbit curve. -/
noncomputable section
namespace CycleQ2PencilMarkedOrbitNumerators
open MvPolynomial CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2SeedCechTheta
open CycleQ2CurveRestriction (quadric cubic normal)
local notation "Q" => curveMap 57 1

private theorem quadric_zero : Q (quadric .left (57:ℂ)) = 0 := curveMap_f1 57 1

private theorem cubic_zero : Q (cubic .left (57:ℂ) Complex.I) = 0 := by
  have eq : cubic .left (57:ℂ) Complex.I = curveH 1 - X 0 * quadric .left (57:ℂ) := by
    simp only [cubic,curveH,h,b,quadric,map_one,map_sub,one_mul]
    ring
  rw [eq,map_sub,map_mul,curveMap_h,quadric_zero,mul_zero,sub_zero]

private theorem divide_monomial (j : Fin 4) (n k : ℕ) (e : Fin 4 →₀ ℕ) (c : ℂ)
    (h : n ≤ e j) (deg : e.degree = n+k) :
    ∃ p : Poly, p.IsHomogeneous k ∧ monomial e c = X j ^ n * p := by
  let a := Finsupp.single j n
  have ha : a ≤ e := Finsupp.single_le_iff.mpr h
  have eq : a + (e-a) = e := add_tsub_cancel_of_le ha
  have de := congrArg Finsupp.degree eq
  simp only [map_add,a,Finsupp.degree_single,deg] at de
  refine ⟨monomial (e-a) c, isHomogeneous_monomial _ (by dsimp only [a]; omega),?_⟩
  rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul]
  exact congrArg (fun q => monomial q c) eq.symm

/-- A homogeneous degree d+2n numerator splits over the two actual
projective coordinates x₁ and x₃, with homogeneous regular numerators. -/
theorem split (d n : ℕ) (hd : 2 ≤ d) (p : Poly) (hp : p.IsHomogeneous (d+2*n)) :
    ∃ a b : Poly, a.IsHomogeneous (d+n) ∧ b.IsHomogeneous (d+n) ∧
      Q p = Q (X 1 ^ n * a + X 3 ^ n * b) := by
  classical
  let f := normal .left (57:ℂ) Complex.I p
  have hf : f.IsHomogeneous (d+2*n) := CycleQ2CurveRestriction.normal_homogeneous _ _ _ hp
  obtain ⟨std,u,v,eq⟩ := CycleQ2CurveRestriction.normal_spec .left (57:ℂ) Complex.I p
  have heq : Q p = Q f := by
    rw [eq,map_add,map_add,map_mul,map_mul,quadric_zero,cubic_zero,mul_zero,mul_zero,zero_add,zero_add]
  let Splits (z : Poly) := ∃ a b : Poly, a.IsHomogeneous (d+n) ∧ b.IsHomogeneous (d+n) ∧
      z = X 1 ^ n * a + X 3 ^ n * b
  have each (e : Fin 4 →₀ ℕ) (he : e ∈ f.support) : Splits (monomial e (f.coeff e)) := by
    have hm := hf (MvPolynomial.mem_support_iff.mp he)
    simp only [Pi.one_def] at hm
    rw [← Finsupp.degree_eq_weight_one] at hm
    have lim := std e he
    change e 0 < 2 ∧ e 2 < 3 at lim
    have total : e 0 + e 1 + e 2 + e 3 = d+2*n := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_succ,add_assoc] using hm
    have deg : e.degree = n + (d+n) := by omega
    by_cases h1 : n ≤ e 1
    · obtain ⟨a,ha,ea⟩ := divide_monomial 1 n (d+n) e (f.coeff e) h1 deg
      exact ⟨a,0,ha,isHomogeneous_zero (Fin 4) ℂ (d+n),by simpa using ea⟩
    · obtain ⟨b,hb,eb⟩ := divide_monomial 3 n (d+n) e (f.coeff e) (by omega) deg
      exact ⟨0,b,isHomogeneous_zero (Fin 4) ℂ (d+n),hb,by simpa using eb⟩
  have sums (s : Finset (Fin 4 →₀ ℕ)) (hs : s ⊆ f.support) : Splits (∑ e ∈ s, monomial e (f.coeff e)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,0,isHomogeneous_zero (Fin 4) ℂ (d+n),isHomogeneous_zero (Fin 4) ℂ (d+n),by simp⟩
    | @insert e s he ih =>
      obtain ⟨a,b,ha,hb,h⟩ := each e (hs (Finset.mem_insert_self _ _))
      obtain ⟨a',b',ha',hb',h'⟩ := ih ((Finset.subset_insert _ _).trans hs)
      refine ⟨a+a',b+b',ha.add ha',hb.add hb',?_⟩
      rw [Finset.sum_insert he,h,h']
      ring
  obtain ⟨a,b,ha,hb,eq⟩ := sums f.support (by rfl)
  exact ⟨a,b,ha,hb,heq.trans (congrArg Q (f.as_sum.trans eq))⟩

end CycleQ2PencilMarkedOrbitNumerators

end

/-! The two coordinate opens of the original marked orbit curve and the
primitive for every positive twist of degree at least two. -/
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

end

/-! The actual degree-five hyperplane twist on the original orbit curve has
vanishing first sheaf cohomology. -/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitLine
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  TopologicalSpace Opposite HomogeneousLocalization CycleQ2GeometricProjectiveCurve
  CycleQ2GeometricSheafLocalIso CycleQ2GeometricProjectiveHOne
  CycleQ2ThreeOpenCechH2 CycleQ2GeometricConeCech.HZero CycleQ2PencilMarkedOrbitOverlap

local instance : HasExt.{1} (AddSheaf C₀) := HasExt.standard _
abbrev firstIso := Proj.basicOpenIsoAway G x hx (by decide)
abbrev secondIso := Proj.basicOpenIsoAway G y hy (by decide)
abbrev overlapIso := Proj.basicOpenIsoAway G z hz (by decide)
abbrev ell : both ≤ lo := both_eq.le.trans inf_le_left
abbrev rr : both ≤ hi := both_eq.le.trans inf_le_right
def unit (d : ℕ) : Γ(C₀,both)ˣ := Units.map overlapIso.hom.hom.toMonoidHom (transition ^ d)
def F (d : ℕ) : AddSheaf C₀ := Twisted.sheaf C₀.sheaf lo hi both both_eq (unit d)

def first (d : ℕ) : PatchIso (F d) (structureAdditiveSheaf C₀) lo where
  app := Twisted.firstLocalSectionsEquiv C₀.sheaf lo hi both both_eq (unit d)
  naturality h hO s := (Twisted.firstLocalSectionsEquiv_naturality C₀.sheaf lo hi both both_eq (unit d) h hO s).symm

def second (d : ℕ) : PatchIso (F d) (structureAdditiveSheaf C₀) hi where
  app := Twisted.secondLocalSectionsEquiv C₀.sheaf lo hi both both_eq (unit d)
  naturality h hO s := (Twisted.secondLocalSectionsEquiv_naturality C₀.sheaf lo hi both both_eq (unit d) h hO s).symm

private theorem left_section (a : Away G x) :
    C₀.presheaf.map (homOfLE ell).op (firstIso.hom a) = overlapIso.hom (r₁ a) :=
  congrArg (fun k => k a) (Proj.awayMap_awayToSection G hy (show z=x*y from rfl)).symm

private theorem right_section (a : Away G y) :
    C₀.presheaf.map (homOfLE rr).op (secondIso.hom a) = overlapIso.hom (r₃ a) :=
  congrArg (fun k => k a) (Proj.awayMap_awayToSection G hx (mul_comm x y)).symm

private theorem right_frame (d : ℕ) (v : (F d).obj.obj (op hi)) :
    (first d).app both ell (res (F d) rr v) =
      (unit d : Γ(C₀,both)) * C₀.presheaf.map (homOfLE rr).op ((second d).app hi le_rfl v) := by
  have z := Twisted.localSections_transition C₀.sheaf lo hi both both_eq (unit d)
    both le_rfl (res (F d) rr v)
  exact z.trans (congrArg₂ (· * ·) (Twisted.res_self C₀.sheaf both _) ((second d).naturality rr le_rfl v).symm)

private theorem primitives (d : ℕ) (hd : 2 ≤ d) (s : (F d).obj.obj (op both)) :
    ∃ (u : (F d).obj.obj (op lo)) (v : (F d).obj.obj (op hi)),
      res (F d) rr v - res (F d) ell u = s := by
  let p := overlapIso.inv ((first d).app both ell s)
  obtain ⟨a,b,e⟩ := CycleQ2PencilMarkedOrbitOverlap.primitives d hd p
  let u := ((first d).app lo le_rfl).symm (firstIso.hom a)
  let v := ((second d).app hi le_rfl).symm (secondIso.hom b)
  refine ⟨u,v,?_⟩
  apply ((first d).app both ell).injective
  rw [map_sub,right_frame,← (first d).naturality ell le_rfl u]
  have hu : (first d).app lo le_rfl u = firstIso.hom a := AddEquiv.apply_symm_apply _ _
  have hv : (second d).app hi le_rfl v = secondIso.hom b := AddEquiv.apply_symm_apply _ _
  rw [hu,hv,right_section]
  rw [show res (structureAdditiveSheaf C₀) ell (firstIso.hom a) = overlapIso.hom (r₁ a) from left_section a]
  have ep := congrArg overlapIso.hom e
  change overlapIso.hom (overlapIso.inv _) = _ at ep
  rw [Iso.inv_hom_id_apply] at ep
  have hu : (unit d : Γ(C₀,both)) = overlapIso.hom ((transition : Away G z)^d) := rfl
  rw [hu]
  rw [map_sub,map_mul] at ep
  exact ep.symm

private def square : (Opens.grothendieckTopology C₀).MayerVietorisSquare :=
  Opens.mayerVietorisSquare'
    { X₁ := both, X₂ := hi, X₃ := lo, X₄ := ⊤, f₁₂ := homOfLE rr, f₁₃ := homOfLE ell,
      f₂₄ := homOfLE le_top, f₃₄ := homOfLE le_top, fac := Subsingleton.elim _ _ }
    (cover.symm.trans (sup_comm lo hi)) (both_eq.trans (inf_comm lo hi))

/-- In particular H¹(E,O_E(5)) vanishes for the original orbit component. -/
theorem hOne (d : ℕ) (hd : 2 ≤ d) : Subsingleton ((F d).H' 1 ⊤) := by
  let M := F d
  let S := square
  let : Subsingleton ((M.cohomologyPresheaf 1).obj (op S.X₂)) :=
    affineFrameHOne_subsingleton (Proj.basicOpenIsoSpec G y hy (by decide)) M (overIsoOfPatchIso (second d))
  let : Subsingleton ((M.cohomologyPresheaf 1).obj (op S.X₃)) :=
    affineFrameHOne_subsingleton (Proj.basicOpenIsoSpec G x hx (by decide)) M (overIsoOfPatchIso (first d))
  apply subsingleton_of_forall_eq 0
  intro y
  obtain ⟨p,eq⟩ := delta_surjective M S y
  rw [← eq, delta_eq_zero_iff]
  obtain ⟨u,v,e⟩ := primitives d hd (sectionsEquiv M S.X₁ p)
  refine ⟨(sectionsEquiv M S.X₂).symm v,(sectionsEquiv M S.X₃).symm u,?_⟩
  apply (sectionsEquiv M S.X₁).injective
  simp only [map_sub,sectionsEquiv_naturality,AddEquiv.apply_symm_apply]
  exact e

end CycleQ2PencilMarkedOrbitLine

end

end
