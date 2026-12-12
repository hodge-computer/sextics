import Proposal.GeometricFiberColumnPullback
import Proposal.GeometricCartierCechCup

/-! Restriction and coefficient specialization of the native projective row
along a composite of scheme maps. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierGermEdge
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2RelativeColumn (pullback_restrict section_comp row patch fiberRow)
open CycleQ2RelativeRowSpecialization (changeForms)

/-- Pulling a restricted form through a coefficient change and two scheme
maps gives the form pulled along the composite, on the very same subopen. -/
private theorem pullThrough {R A : Type} [CommRing R] [CommRing A] (a : R →+* A)
    {X Y Z T : Scheme} {sx : X ⟶ Spec (CommRingCat.of A)} {sy : Y ⟶ Spec (CommRingCat.of A)}
    {sz : Z ⟶ Spec (CommRingCat.of R)} {st : T ⟶ Spec (CommRingCat.of R)}
    {k : X ⟶ Y} {m : Y ⟶ Z} {j : Z ⟶ T} {π : X ⟶ T}
    (hπ : π ≫ st = sx ≫ Spec.map (CommRingCat.ofHom a))
    (hk : k ≫ sy = sx) (hm : m ≫ sz = sy ≫ Spec.map (CommRingCat.ofHom a))
    (hj : j ≫ st = sz) (e : (k ≫ m) ≫ j = π)
    {W : X.Opens} {O S : Y.Opens} {D E : Z.Opens} {Q : T.Opens}
    (hw : W ≤ k ⁻¹ᵁ O) (ho : O ≤ S) (hs : S ≤ m ⁻¹ᵁ D)
    (hd : D ≤ E) (he : E ≤ j ⁻¹ᵁ Q) (hp : W ≤ π ⁻¹ᵁ Q)
    (p : ℕ) (z : deRhamSec st Q p) :
    deRhamMap (secPullback hk hw) p (deRhamSecRes sy ho p
      (changeForms a sy S p (deRhamMap (secPullback hm hs) p
        (deRhamSecRes sz hd p (deRhamMap (secPullback hj he) p z))))) =
      changeForms a sx W p (deRhamMap (secPullback hπ hp) p z) := by
  rw [pullback_restrict, section_comp a hk hm, pullback_restrict]
  apply congrArg (changeForms a sx W p)
  change ((deRhamMap _ p).comp (deRhamMap _ p)) z = _
  rw [← deRhamMap_comp]
  apply congrArg (fun g => deRhamMap g p z)
  ext x
  change (j.appLE _ _ _ ≫ (k ≫ m).appLE _ _ _).hom x = _
  rw [Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun g : Γ(T,Q) ⟶ Γ(X,W) => g.hom x)
    (CycleQ2RelativeHodgePullback.appLE_of_eq e _ _)

private theorem preimage_bound {X Y Z T : Scheme} (k : X ⟶ Y) (m : Y ⟶ Z) (j : Z ⟶ T)
    {U : Y.Opens} {V : Z.Opens} {P : T.Opens} (hu : U ≤ m ⁻¹ᵁ V) (hv : V ≤ j ⁻¹ᵁ P) :
    k ⁻¹ᵁ U ≤ ((k ≫ m) ≫ j) ⁻¹ᵁ P :=
  k.preimage_mono (hu.trans (m.preimage_mono hv))

private theorem pair_bound {X : Scheme} {ι : Type} {m : ℕ} (U : Fin m → X.Opens) (ρ : ι → Fin m)
    (i j : ι) {W : X.Opens} (hi : W ≤ U (ρ i)) (hj : W ≤ U (ρ j)) :
    W ≤ opensInter U (ρ ∘ ![i,j]) := by
  apply le_iInf
  intro n
  fin_cases n
  · exact hi
  · exact hj

/-- Specialize the chosen two-form column on the triple and restrict its
ordered edge to the given surface open. -/
def columnSection {R A : Type} [CommRing R] [CommRing A] (a : R →+* A) {Y Z : Scheme}
    (m : Y ⟶ Z) (sz : Z ⟶ Spec (CommRingCat.of R)) (sy : Y ⟶ Spec (CommRingCat.of A))
    (hm : m ≫ sz = sy ≫ Spec.map (CommRingCat.ofHom a)) {n : ℕ} (U : Fin n → Z.Opens)
    (c : cechObj sz U 2 1) (α : Fin 3 → Fin n) {O : Y.Opens}
    (h : O ≤ opensInter (fun i => m ⁻¹ᵁ U i) α) (l r : Fin 3) : deRhamSec sy O 2 :=
  deRhamSecRes sy h 2 (changeForms a sy _ 2 (deRhamMap (CycleQ2RelativeHodgePullback.preimageSections hm U α) 2
    (CycleQ2CartierCechCup.edge sz U c (α l) (α r) (opensInter_le U α l) (opensInter_le U α r))))

section Projection
variable {R A : Type} [CommRing R] [CommRing A] (ψ : CycleQ2GenericSexticGradient.CoeffRing →+* R)
  (a : R →+* A) {X Y Z : Scheme} (k : X ⟶ Y) (m : Y ⟶ Z) (j : Z ⟶ threefold ψ)
  (sx : X ⟶ Spec (CommRingCat.of A)) (sy : Y ⟶ Spec (CommRingCat.of A))
  (hk : k ≫ sy = sx) (hm : m ≫ (j ≫ toBase ψ) = sy ≫ Spec.map (CommRingCat.ofHom a))
  {n : ℕ} (U : Fin n → Z.Opens) (ρ : Fin n → Fin 16) (hU : ∀ i, U i ≤ j ⁻¹ᵁ patch ψ (ρ i))
  (α : Fin 3 → Fin n) {O : Y.Opens} (h : O ≤ opensInter (fun i => m ⁻¹ᵁ U i) α) (l r : Fin 3)

include hU h in
private theorem pairInProjection :
    k ⁻¹ᵁ O ≤ opensInter (fun i => ((k ≫ m) ≫ j) ⁻¹ᵁ patch ψ i) (ρ ∘ ![α l,α r]) := by
  apply pair_bound (fun i => ((k ≫ m) ≫ j) ⁻¹ᵁ patch ψ i) ρ
  · exact preimage_bound k m j (h.trans (opensInter_le _ α l)) (hU _)
  · exact preimage_bound k m j (h.trans (opensInter_le _ α r)) (hU _)

private def pulledSection (ω : deRhamSec sy O 2) : deRhamSec sx (k ⁻¹ᵁ O) 2 :=
  deRhamMap (secPullback hk (U := O) (V := k ⁻¹ᵁ O) le_rfl) 2 ω

private def specializedEdge : deRhamSec sy O 2 :=
  let S := opensInter (fun i => m ⁻¹ᵁ U i) α
  let sz := j ≫ toBase ψ
  let c := CycleQ2RelativeHodgePullback.pull (f := j) rfl U (patch ψ) ρ hU 2 1 (row ψ 0)
  deRhamSecRes sy h 2 (changeForms a sy S 2 (deRhamMap (CycleQ2RelativeHodgePullback.preimageSections hm U α) 2
    (CycleQ2CartierCechCup.edge sz U c (α l) (α r) (opensInter_le U α l) (opensInter_le U α r))))

/-- Pulling the surface row to the curve gives the original projective row
for every expression for the composite projection and the ordered pair. -/
theorem compareNative {π : X ⟶ threefold ψ} (e : (k ≫ m) ≫ j = π)
    (hπ : π ≫ toBase ψ = sx ≫ Spec.map (CommRingCat.ofHom a))
    (β : Fin 2 → Fin 16) (hβ : ρ ∘ ![α l,α r] = β)
    (hp : k ⁻¹ᵁ O ≤ opensInter (fun i => π ⁻¹ᵁ patch ψ i) β) :
    pulledSection k sx sy hk (specializedEdge ψ a m j sy hm U ρ hU α h l r) =
      deRhamSecRes sx hp 2 (fiberRow ψ a sx π hπ 0 β) := by
  subst β
  let b := ![α l,α r]
  let v := ρ ∘ b
  let H := CycleQ2RelativeHodgePullback.inter_le (f := m) (fun i => m ⁻¹ᵁ U i) U id (fun _ => le_rfl) α
  have K : opensInter U α ≤ opensInter U b :=
    pair_bound U id _ _ (opensInter_le U α l) (opensInter_le U α r)
  let J := CycleQ2RelativeHodgePullback.inter_le (f := j) U (patch ψ) ρ hU b
  let w := hp.trans (CycleQ2RelativeHodgePullback.inter_le (f := π)
    (fun i => π ⁻¹ᵁ patch ψ i) (patch ψ) id (fun _ => le_rfl) v)
  have composed := pullThrough a (k := k) (m := m) (j := j) (π := π) (sx := sx) (sy := sy)
    (sz := j ≫ toBase ψ) (st := toBase ψ) hπ hk hm rfl e (W := k ⁻¹ᵁ O) (O := O) (S := _)
    (D := opensInter U α) (E := opensInter U b) (Q := opensInter (patch ψ) v)
    le_rfl h H K J w 2 (row ψ 0 v)
  exact composed.trans (CycleQ2RelativeColumn.fiberRow_on_subopen ψ a π hπ 0 v hp).symm

/-- Comparison for a named column on the surface. Its identification with
the pulled universal row is made before restricting the actual two-form. -/
theorem compareColumn (sz : Z ⟶ Spec (CommRingCat.of R)) (hj : j ≫ toBase ψ = sz)
    (hs : m ≫ sz = sy ≫ Spec.map (CommRingCat.ofHom a)) (c : cechObj sz U 2 1)
    (hc : c = CycleQ2RelativeHodgePullback.pull (f := j) hj U (patch ψ) ρ hU 2 1 (row ψ 0))
    (ω : deRhamSec sy O 2) (hω : ω = columnSection a m sz sy hs U c α h l r)
    {π : X ⟶ threefold ψ} (e : (k ≫ m) ≫ j = π) (hπ : π ≫ toBase ψ = sx ≫ Spec.map (CommRingCat.ofHom a))
    (β : Fin 2 → Fin 16) (hβ : ρ ∘ ![α l, α r] = β)
    (hp : k ⁻¹ᵁ O ≤ opensInter (fun i => π ⁻¹ᵁ patch ψ i) β) :
    deRhamMap (secPullback hk (U := O) le_rfl) 2 ω =
      deRhamSecRes sx hp 2 (fiberRow ψ a sx π hπ 0 β) := by
  subst sz
  subst c
  subst ω
  exact compareNative ψ a k m j sx sy hk hs U ρ hU α h l r e hπ β hβ hp

/-- The curve open already lies in the required pair for the composite map. -/
theorem nativeOnComposite (hbase : ((k ≫ m) ≫ j) ≫ toBase ψ = sx ≫ Spec.map (CommRingCat.ofHom a))
    (α : Fin 3 → Fin n) {O : Y.Opens} (h : O ≤ opensInter (fun i => m ⁻¹ᵁ U i) α) (l r : Fin 3) :
    pulledSection k sx sy hk (specializedEdge ψ a m j sy hm U ρ hU α h l r) =
      deRhamSecRes sx (pairInProjection ψ k m j U ρ hU α h l r) 2
        (fiberRow ψ a sx ((k ≫ m) ≫ j) hbase 0 (ρ ∘ ![α l,α r])) :=
  compareNative ψ a k m j sx sy hk hm U ρ hU α h l r rfl hbase _ rfl (pairInProjection ψ k m j U ρ hU α h l r)

/-- On the intersection of a gradient chart with a second atlas, the first
projection supplies the refinement bound for every vertex. -/
abbrev compareOnRefinement (ρ : Fin n → Fin 16) (D : Fin n → Z.Opens) :=
  compareNative ψ a k m j sx sy hk hm (fun i => (j ⁻¹ᵁ patch ψ (ρ i)) ⊓ D i) ρ (fun _ => inf_le_left)

abbrev compareNamedOnRefinement (ρ : Fin n → Fin 16) (D : Fin n → Z.Opens) :=
  compareColumn ψ a k m j sx sy hk (fun i => (j ⁻¹ᵁ patch ψ (ρ i)) ⊓ D i) ρ (fun _ => inf_le_left)

abbrev nativeOnRefinement (ρ : Fin n → Fin 16) (D : Fin n → Z.Opens) :=
  nativeOnComposite ψ a k m j sx sy hk hm (fun i => (j ⁻¹ᵁ patch ψ (ρ i)) ⊓ D i) ρ (fun _ => inf_le_left)

end Projection

end CycleQ2CartierGermEdge
end

#print axioms CycleQ2CartierGermEdge.compareNative
#print axioms CycleQ2CartierGermEdge.nativeOnComposite
