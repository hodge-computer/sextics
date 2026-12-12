import Proposal.GeometricCartierClosedCover
import Proposal.GeometricCartierFaceEvaluation
import Proposal.GeometricMarkedHodgeGauge

/-! Test a Čech identity on the common marked cover on the affine opens of
the actual first-order surface. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierMovingPoles
open CategoryTheory AlgebraicGeometry TopologicalSpace CycleQ2GeometricSheafLocalIso CycleQ2InjectiveCech

/-- A nonzero residue section survives on the closed inverse image of an
affine open of the thickening inside the prescribed projective overlap. -/
theorem affine_witness {X Y : Scheme.{0}} (f : X ⟶ Y) (hf : IsHomeomorph f)
    (F : AbSheaf X) {U : X.Opens} {P : Y.Opens} (hu : U ≤ f ⁻¹ᵁ P)
    (s : Sections F U) (hn : s ≠ 0) :
    ∃ (O : Y.Opens) (_ : IsAffineOpen O) (_ : O ≤ P) (h : f ⁻¹ᵁ O ≤ U), res F h s ≠ 0 := by
  classical
  by_contra hall
  apply hn
  apply TopCat.Presheaf.IsSheaf.section_ext F.property
  intro x hx
  let imageU : Y.Opens := ⟨f '' (U : Set X), hf.isOpenMap _ U.isOpen⟩
  have hxP : f x ∈ imageU ⊓ P := ⟨⟨x,hx,rfl⟩,hu hx⟩
  obtain ⟨O,hO,hxO,ho⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hxP
  have pre : f ⁻¹ᵁ imageU = U := Opens.ext (Set.preimage_image_eq _ hf.bijective.injective)
  have hOU : f ⁻¹ᵁ O ≤ U := pre ▸ f.preimage_mono (ho.trans inf_le_left)
  refine ⟨_,hOU,hxO,?_⟩
  change res F hOU s = res F hOU 0
  rw [map_zero]
  by_contra hne
  exact hall ⟨O,hO,ho.trans inf_le_right,hOU,hne⟩

end CycleQ2CartierMovingPoles

namespace CycleQ2CartierAffineEdgeDescent
open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2SeedProjectiveImageCocycle (Surface)
open CycleQ2ProjectiveCartierSpecialization (markedAtlas)
open CycleQ2LiteralMovingDivisorChern (pivotCover)
open CycleQ2FirstOrderSurface (firstOrderSurface)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion signed_homeomorph)
open CycleQ2CartierCommonCover (Index closedOpen)
open CycleQ2CartierFaceEvaluation (overlap)
open CycleQ2GeometricSheafLocalIso (res res_comp)
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2FiniteInjectiveCech (One edgeValue)
open CycleQ2FiniteCechDescent (Zero)
open CycleQ2MarkedHodgeGauge (correction)

abbrev pair {ι : Type} (i j : ι) : Fin 3 → ι := ![i,j,j]

section Scheme
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → X.Opens)
  (P : ι → ι → Y.Opens)
  {F : AbSheaf X}

private theorem detect (within : ∀ i j, U i ⊓ U j ≤ f ⁻¹ᵁ P i j) (hf : IsHomeomorph f) (c d : One F U)
    (agree : ∀ (i j : ι) (O : Y.Opens) (_ : IsAffineOpen O) (_ : O ≤ P i j)
      (hi : f ⁻¹ᵁ O ≤ U i) (hj : f ⁻¹ᵁ O ≤ U j),
      edgeValue F U c i j _ hi hj = edgeValue F U d i j _ hi hj) : c = d := by
  funext i j
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨O, hO, h, hW, hne⟩ := CycleQ2CartierMovingPoles.affine_witness f hf F
    (within i j) (c i j - d i j) hn
  apply hne
  rw [map_sub]
  exact sub_eq_zero.mpr (agree i j O hO h (hW.trans inf_le_left) (hW.trans inf_le_right))

private theorem edge_add (c d : One F U) (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) :
    edgeValue F U (c + d) i j W hi hj = edgeValue F U c i j W hi hj + edgeValue F U d i j W hi hj :=
  (res F (le_inf hi hj)).map_add _ _

private theorem edge_correction (u : Zero F U) (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) :
    edgeValue F U (correction U u) i j W hi hj = res F hj (u j) - res F hi (u i) := by
  unfold edgeValue correction
  rw [map_sub, res_comp, res_comp]

private theorem local_iff (within : ∀ i j, U i ⊓ U j ≤ f ⁻¹ᵁ P i j) (hf : IsHomeomorph f) (m g : One F U) (u : Zero F U) :
    m + g = correction U u ↔ ∀ (i j : ι) (O : Y.Opens) (_ : IsAffineOpen O) (_ : O ≤ P i j)
      (hi : f ⁻¹ᵁ O ≤ U i) (hj : f ⁻¹ᵁ O ≤ U j),
      edgeValue F U m i j _ hi hj + edgeValue F U g i j _ hi hj = res F hj (u j) - res F hi (u i) := by
  constructor
  · intro he i j O _ _ hi hj
    rw [← edge_add, he, edge_correction]
  · intro eqn
    apply detect f U P within hf
    intro i j O hO h hi hj
    rw [edge_add, edge_correction]
    exact eqn i j O hO h hi hj

private theorem within_pair {n : ℕ} (ρ : ι → Fin n) (A : Fin n → Y.Opens)
    (h : ∀ i, U i ≤ f ⁻¹ᵁ A (ρ i)) (i j : ι) :
    U i ⊓ U j ≤ f ⁻¹ᵁ opensInter A (fun k => ρ (pair i j k)) := by
  intro x hx
  apply (mem_opensInter A _ _).mpr
  intro k
  fin_cases k
  · exact h i hx.1
  · exact h j hx.2
  · exact h j hx.2

end Scheme

section Refinement
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (hf : IsHomeomorph f) {n : ℕ} {κ : Type}
  (A : Fin n → Y.Opens) (B : κ → X.Opens) {F : AbSheaf X}

private abbrev common (i : Fin n × κ) : X.Opens := f ⁻¹ᵁ A i.1 ⊓ B i.2
private abbrev tripleOpen (i j : Fin n × κ) := opensInter A (fun k => (pair i j k).1)

private theorem bound (i j : Fin n × κ) : common f A B i ⊓ common f A B j ≤ f ⁻¹ᵁ tripleOpen A i j :=
  within_pair f (common f A B) Prod.fst A (fun _ => inf_le_left) i j

include hf in
private theorem detectOnProduct (c d : One F (common f A B))
    (agree : ∀ (i j : Fin n × κ) (O : Y.Opens) (_ : IsAffineOpen O) (_ : O ≤ tripleOpen A i j)
      (hi : f ⁻¹ᵁ O ≤ common f A B i) (hj : f ⁻¹ᵁ O ≤ common f A B j),
      edgeValue F (common f A B) c i j _ hi hj = edgeValue F (common f A B) d i j _ hi hj) : c = d :=
  detect f (common f A B) (tripleOpen A) (bound f A B) hf c d agree

include hf in
/-- Detect equality on a named common cover and named triple opens by their
defining equalities. This retains the original restriction maps on both sides. -/
private theorem detectNamedProduct (U : Fin n × κ → X.Opens) (eu : ∀ i, U i = f ⁻¹ᵁ A i.1 ⊓ B i.2)
    (P : Fin n × κ → Fin n × κ → Y.Opens) (ep : ∀ i j, P i j = opensInter A (fun k => (pair i j k).1))
    (c d : One F U) (agree : ∀ (i j : Fin n × κ) (O : Y.Opens) (_ : IsAffineOpen O) (_ : O ≤ P i j)
      (hi : f ⁻¹ᵁ O ≤ U i) (hj : f ⁻¹ᵁ O ≤ U j), edgeValue F U c i j _ hi hj = edgeValue F U d i j _ hi hj) :
    c = d := by
  have hu : U = common f A B := funext eu
  have hp : P = tripleOpen A := funext (fun i => funext (ep i))
  subst U
  subst P
  exact detectOnProduct f hf A B c d agree

include hf in
/-- Affine triples determine a cochain when a local frame can be chosen
inside either native vertex open. -/
theorem detectFramedTriples (U : Fin n × κ → X.Opens) (eu : ∀ i, U i = f ⁻¹ᵁ A i.1 ⊓ B i.2)
    (P : (Fin 3 → Fin n × κ) → Y.Opens) (ep : ∀ α, P α = opensInter A (fun k => (α k).1))
    (D : X.Opens → Type*) (frame : ∀ b W, W ≤ B b → D W) (c d : One F U)
    (agree : ∀ (α : Fin 3 → Fin n × κ) (O : Y.Opens) (_ : IsAffineOpen O) (_ : O ≤ P α) (_ : D (f ⁻¹ᵁ O))
      (a k : Fin 3) (ha : f ⁻¹ᵁ O ≤ U (α a)) (hk : f ⁻¹ᵁ O ≤ U (α k)),
      edgeValue F U c (α a) (α k) _ ha hk = edgeValue F U d (α a) (α k) _ ha hk) : c = d := by
  refine detectNamedProduct f hf A B U eu (fun i j => P (pair i j)) (fun i j => ep (pair i j)) c d ?_
  intro i j O hO h hi hj
  exact agree (pair i j) O hO h (frame i.2 _ ((hi.trans (eu i).le).trans inf_le_right)) 0 1 hi hj

include hf in
private theorem coboundaryOnProduct (m g : One F (common f A B)) (u : Zero F (common f A B)) :
    m + g = correction (common f A B) u ↔
      ∀ (i j : Fin n × κ) (O : Y.Opens) (_ : IsAffineOpen O) (_ : O ≤ tripleOpen A i j)
        (hi : f ⁻¹ᵁ O ≤ common f A B i) (hj : f ⁻¹ᵁ O ≤ common f A B j),
        edgeValue F (common f A B) m i j _ hi hj + edgeValue F (common f A B) g i j _ hi hj =
          res F hj (u j) - res F hi (u i) :=
  local_iff f (common f A B) (tripleOpen A) (bound f A B) hf m g u

end Refinement

variable {F : AbSheaf Surface}

/-- Two cochains on the marked common cover are equal once they agree on
every affine lift of each ordered edge to the first-order surface. -/
abbrev eq_of_affine_edges := detectOnProduct signedInclusion signed_homeomorph markedAtlas pivotCover (F := F)

/-- On the actual marked common cover, the signed sum is the Čech coboundary
of the given vertices precisely when its restriction to every affine lift is
the second vertex minus the first. -/
abbrev sum_eq_coboundary_iff := coboundaryOnProduct signedInclusion signed_homeomorph markedAtlas pivotCover (F := F)

end CycleQ2CartierAffineEdgeDescent
end
#print axioms CycleQ2CartierAffineEdgeDescent.eq_of_affine_edges
#print axioms CycleQ2CartierAffineEdgeDescent.sum_eq_coboundary_iff
