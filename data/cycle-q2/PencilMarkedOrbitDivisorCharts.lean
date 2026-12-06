import Proposal.PencilMarkedOrbitPoleRestriction

/-! The degree-d twist of the orbit divisor sequence on chart opens.
All three restriction maps also allow a change of projective coordinates. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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
#print axioms CycleQ2PencilMarkedOrbitDivisorCharts.normalRes_comp
