import HodgeComputer.Constructions.CechDeRham.Local

/-! Pullback on a single coherent Čech row of relative forms, over a coefficient ring. -/
noncomputable section
namespace CycleQ2RelativeHodgePullback
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
universe u
variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {s : X ⟶ Spec (CommRingCat.of R)} {t : Y ⟶ Spec (CommRingCat.of R)}
  {f : X ⟶ Y} (hf : f ≫ t = s) {m n : ℕ} (U : Fin m → X.Opens) (V : Fin n → Y.Opens)
  (ρ : Fin m → Fin n) (hρ : ∀ i, U i ≤ f ⁻¹ᵁ V (ρ i))

/-- Equal scheme maps induce identical maps between sections on two
specified opens, for either proof of the required containment. -/
theorem appLE_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (e : f = g)
    {U : Y.Opens} {W : X.Opens} (hf : W ≤ f ⁻¹ᵁ U) (hg : W ≤ g ⁻¹ᵁ U) :
    f.appLE U W hf = g.appLE U W hg := by
  subst g
  rfl

include hρ in
theorem inter_le {q : ℕ} (α : Fin (q+1) → Fin m) :
    opensInter U α ≤ f ⁻¹ᵁ opensInter V (ρ ∘ α) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage]
  simp only [mem_opensInter] at hx ⊢
  exact fun k => hρ (α k) (hx k)

/-- The map on sections of the full preimage of a Čech overlap. -/
def preimageSections {q : ℕ} (α : Fin (q + 1) → Fin n) :
    Sec t (opensInter V α) →ₐ[R] Sec s (opensInter (fun i => f ⁻¹ᵁ V i) α) :=
  secPullback hf (inter_le (fun i => f ⁻¹ᵁ V i) V id (fun _ => le_rfl) α)

def pull (p q : ℕ) : cechObj t V p q →ₗ[R] cechObj s U p q where
  toFun c α := deRhamMap (secPullback hf (inter_le U V ρ hρ α)) p (c (ρ ∘ α))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' r c := funext fun α => map_smul (deRhamMap (secPullback hf (inter_le U V ρ hρ α)) p) r (c (ρ ∘ α))

theorem differential (p q : ℕ) (c : cechObj t V p q) :
    cechDiff s U p q (pull hf U V ρ hρ p q c) =
      pull hf U V ρ hρ p (q+1) (cechDiff t V p q c) := by
  funext α
  let h := fun {r : ℕ} (β : Fin (r + 1) → Fin m) => inter_le U V ρ hρ β
  change ∑ k : Fin (q+2), (-1 : ℤ)^k.val • deRhamSecRes s (opensInter_le_face U α k) p
      (deRhamMap (secPullback hf (h (α ∘ k.succAbove))) p (c (ρ ∘ α ∘ k.succAbove))) =
    deRhamMap (secPullback hf (h α)) p (∑ k : Fin (q+2), (-1 : ℤ)^k.val •
      deRhamSecRes t (opensInter_le_face V (ρ ∘ α) k) p (c ((ρ ∘ α) ∘ k.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  have eq : (secRes s (opensInter_le_face U α k)).comp (secPullback hf (h (α ∘ k.succAbove))) =
      (secPullback hf (h α)).comp (secRes t (opensInter_le_face V (ρ ∘ α) k)) := by
    ext a
    change (f.appLE _ _ _ ≫ X.presheaf.map _).hom a = (Y.presheaf.map _ ≫ f.appLE _ _ _).hom a
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    rfl
  change ((deRhamMap _ p).comp (deRhamMap _ p)) _ = ((deRhamMap _ p).comp (deRhamMap _ p)) _
  rw [← deRhamMap_comp, ← deRhamMap_comp, eq]
  rfl

end CycleQ2RelativeHodgePullback
#print axioms CycleQ2RelativeHodgePullback.differential
