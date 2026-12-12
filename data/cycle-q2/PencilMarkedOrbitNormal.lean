import Proposal.PencilMarkedOrbitPoleQuotient
import Proposal.GeometricSeedImageLocalization

/-! Intrinsic normals of the three disjoint translates. The map from each
component normal to the product ideal is precomposition with inclusion.
Its inverse is independent of the lift of the CRT idempotent. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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
#print axioms CycleQ2PencilMarkedOrbitNormal.restrictEquiv
#print axioms CycleQ2PencilMarkedOrbitNormal.residue_apply
