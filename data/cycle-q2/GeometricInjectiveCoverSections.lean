import Proposal.GeometricCechSectionComparison
import Proposal.GeometricInjectiveTupleRows
import HodgeComputer.Constructions.CechDeRham.Complex

/-!
# Sections of an injective complex on an open union

The augmentation computes global sections of a bounded-below complex of injectives and commutes with restriction.

Prepared for fqlx with OpenAI ChatGPT assistance.
-/

section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace HodgeComputer.CechDeRham.SectionData

variable {X : Scheme.{0}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℤ)
    [∀ n, Injective (J.X n)]

/-- The sections of an injective sheaf complex on the union compute its entire ordered Čech total. -/
theorem injective_augmentation_at {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens)
    (h : ∀ i, V i ≤ W) (hc : W ≤ ⨆ i, V i) :
    (augment (ofSheafComplex J) V W h).IsQuasiIso := by
  let U : FormalCoproduct.{0} (Opens (show TopCat from X)) := ⟨Fin m, V⟩
  apply augment_isQuasiIso
  · intro p
    exact CycleQ2InjectiveTupleRows.augmentAt_injective U (J.X (.ofNat p)) W h hc
  · intro p x hx
    exact (CycleQ2InjectiveTupleRows.augmentAt_exact U (J.X (.ofNat p)) W h hc x hx).exists
  · intro p q x hx
    exact CycleQ2RelativeCechFreeOpen.injective_exact (J.X (.ofNat p)) U q x hx

theorem injective_augmentation (V : FinAffineCover X) :
    (augment (ofSheafComplex J) V.open_ ⊤ (fun _ => le_top)).IsQuasiIso :=
  injective_augmentation_at J V.open_ ⊤ (fun _ => le_top) V.covers.ge

/-- Convert between the cohomology of sections on the union and the ordered cover. -/
def injectiveSectionsEquiv {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens)
    (h : ∀ i, V i ≤ W) (hc : W ≤ ⨆ i, V i) (n : ℤ) :
    ((ofSheafComplex J).complex W).H n ≃+ ((ofSheafComplex J).bicomplex V).tot.H n :=
  AddEquiv.ofBijective ((augment (ofSheafComplex J) V W h).mapH n).toAddMonoidHom
    (injective_augmentation_at J V W h hc n)

/-- The sections recovered from a cover class commute with restricting that class to a
refinement on a smaller union. -/
theorem recovered_restrict {m l : ℕ} (U : Fin m → X.Opens) (V : Fin l → X.Opens)
    {W W' : X.Opens} (g : W' ≤ W) (h : ∀ i, U i ≤ W) (hU : W ≤ ⨆ i, U i)
    (k : ∀ i, V i ≤ W') (hV : W' ≤ ⨆ i, V i) (ρ : Fin l → Fin m) (hρ : ∀ i, V i ≤ U (ρ i))
    (n : ℤ) (z : ((ofSheafComplex J).bicomplex U).tot.H n) :
    (injectiveSectionsEquiv J V W' k hV n).symm
        ((refinement (ofSheafComplex J) U V ρ hρ).totMap.mapH n z) =
      (restrictSections (ofSheafComplex J) g).mapH n ((injectiveSectionsEquiv J U W h hU n).symm z) := by
  let F := ofSheafComplex J
  let e := injectiveSectionsEquiv J U W h hU n
  let v := e.symm z
  apply (injectiveSectionsEquiv J V W' k hV n).injective
  rw [AddEquiv.apply_symm_apply]
  have hv : (augment F U W h).mapH n v = z := e.apply_symm_apply _
  have hh := congrArg (fun f => (KChainMap.mapH f n) v) (restrict_augment F U h V ρ hρ g k)
  change (refinement F U V ρ hρ).totMap.mapH n z =
    (augment F V W' k).mapH n ((restrictSections F g).mapH n v)
  simpa only [KChainMap.mapH_comp, LinearMap.comp_apply, hv] using hh

end HodgeComputer.CechDeRham.SectionData
end
end
