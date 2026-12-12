import Proposal.GeometricFiberColumnPullback

/-! Localization of a coherent residue column detected on a marked fiber.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

noncomputable section
namespace CycleQ2RelativeRowSpecialization
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedRelativeResidue.OverRing (relative)
open CycleQ2RelativeCoefficientQuotient (section_scalars)
variable {R A : Type} [CommRing R] [CommRing A] (a : R →+* A)
    {X Y : Scheme} (s : X ⟶ Spec (CommRingCat.of A)) (t : Y ⟶ Spec (CommRingCat.of R)) {j : X ⟶ Y}
    (hj : j ≫ t = s ≫ Spec.map (CommRingCat.ofHom a))
    {m : ℕ} (U : Fin m → Y.Opens)
private theorem relative_scalar {S : Type} [CommRing S] [Algebra R A] [Algebra A S] [Algebra R S]
    [IsScalarTower R A S] (p : ℕ) (r : R) (z : deRhamModule R S p) :
    relative (A := S) R A p (r • z) = algebraMap R A r • relative (A := S) R A p z := by
  rw [← IsScalarTower.algebraMap_smul S r z, map_smul, ← IsScalarTower.algebraMap_smul S (algebraMap R A r),
    IsScalarTower.algebraMap_apply R A S]
private theorem change_scalar (W : X.Opens) (p : ℕ) (r : R) (z : deRhamSec (s ≫ Spec.map (CommRingCat.ofHom a)) W p) :
    changeForms a s W p (r • z) = a r • changeForms a s W p z := by
  let ra : Algebra R A := a.toAlgebra
  let aw : Algebra A (Sec s W) := Sec.algebra s W
  let rwA : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let tower : IsScalarTower R A (Sec s W) := IsScalarTower.of_algebraMap_eq' (section_scalars a s W)
  exact @relative_scalar R A _ _ (Sec s W) _ ra aw rwA tower p r z
theorem onRow_scalar (p q : ℕ) (r : R) (z : cechObj t U p q) :
    let V := fun i => j ⁻¹ᵁ U i
    onRow a s t hj V U id (fun _ => le_rfl) p q (r • z) =
      a r • onRow a s t hj V U id (fun _ => le_rfl) p q z := by
  funext α
  change changeForms a s _ p ((CycleQ2RelativeHodgePullback.pull hj _ U id (fun _ => le_rfl) p q) (r • z) α) = _
  rw [map_smul]
  exact change_scalar a s _ p r _
end CycleQ2RelativeRowSpecialization

namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2RelativeRowSpecialization (onRow onRow_scalar onRow_differential)
variable {R A : Type} [CommRing R] [Field A] (a : R →+* A)
    {X Y : Scheme} (s : X ⟶ Spec (CommRingCat.of A)) (t : Y ⟶ Spec (CommRingCat.of R)) {j : X ⟶ Y}
    (hj : j ≫ t = s ≫ Spec.map (CommRingCat.ofHom a))
    {m : ℕ} (U : Fin m → Y.Opens)
theorem annihilator_vanishes (p : ℕ) (z : cechObj t U p 1) (r : R)
    (h : ∃ x, cechDiff t U p 0 x = r • z)
    (hn : let V := fun i => j ⁻¹ᵁ U i
      ¬ ∃ y, cechDiff s V p 0 y = onRow a s t hj V U id (fun _ => le_rfl) p 1 z) : a r = 0 := by
  by_contra hr
  obtain ⟨x,hx⟩ := h
  let V := fun i => j ⁻¹ᵁ U i
  let F := fun q => onRow a s t hj V U id (fun _ => le_rfl) p q
  apply hn
  refine ⟨(a r)⁻¹ • F 0 x, ?_⟩
  rw [map_smul]
  change (a r)⁻¹ • cechDiff s V p 0 (onRow a s t hj V U id (fun _ => le_rfl) p 0 x) = _
  rw [onRow_differential, hx, onRow_scalar, inv_smul_smul₀ hr]
end CycleQ2RelativeColumn

namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2RelativeRowSpecialization (onRow onRow_pull)
open CycleQ2RelativeHodgePullback (pull)
variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)
    {Y : Scheme} (t : Y ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ threefold φ) (hg : g ≫ toBase φ = t)
    {A : Type} [Field A] (a : R →+* A) {X : Scheme} (s : X ⟶ Spec (CommRingCat.of A))
    (j : X ⟶ Y) (hj : j ≫ t = s ≫ Spec.map (CommRingCat.ofHom a))
abbrev pulledColumn (n : Fin 33) := pull hg (fun i => g ⁻¹ᵁ patch φ i) (patch φ) id (fun _ => le_rfl) 2 1 (row φ n)

include hj in
theorem column_annihilator (n : Fin 33) (f : X ⟶ threefold φ) (e : j ≫ g = f)
    (hf : f ≫ toBase φ = s ≫ Spec.map (CommRingCat.ofHom a))
    (hn : ¬ ∃ x, cechDiff s (fun i => f ⁻¹ᵁ patch φ i) 2 0 x = fiberRow φ a s f hf n)
    (r : R) (hr : ∃ y, cechDiff t (fun i => g ⁻¹ᵁ patch φ i) 2 0 y = r • pulledColumn φ t g hg n) : a r = 0 := by
  subst f
  apply annihilator_vanishes a s t hj _ 2 _ r hr
  have h₁ := onRow_pull a s hj hg (patch φ) 2 1 (row φ n)
  have h₂ := onRow_eq_fiberRow φ a s (j ≫ g) hf n
  exact fun ⟨y,hy⟩ => hn ⟨y,hy.trans (h₁.trans h₂)⟩
include hj in
/-- The column remains nonzero after inverting any coefficients nonzero at the marked point. -/
theorem column_localized_ne_zero (n : Fin 33) (f : X ⟶ threefold φ) (e : j ≫ g = f)
    (hf : f ≫ toBase φ = s ≫ Spec.map (CommRingCat.ofHom a))
    (hn : ¬ ∃ x, cechDiff s (fun i => f ⁻¹ᵁ patch φ i) 2 0 x = fiberRow φ a s f hf n)
    (S : Submonoid R) (hS : ∀ r : S, a r ≠ 0) :
    LocalizedModule.mkLinearMap S _ (projectivePullClass φ t g hg n) ≠ 0 := by
  let U := fun i => g ⁻¹ᵁ patch φ i
  let C := cechCohomComplex t U 2
  let z := pulledColumn φ t g hg n
  have hz : C.d 1 z = 0 := by
    change cechDiff t U 2 1 (pull hg U (patch φ) id _ 2 1 (row φ n)) = 0
    rw [CycleQ2RelativeHodgePullback.differential, closed, map_zero]
  intro h
  obtain ⟨r,hr⟩ := (IsLocalizedModule.eq_zero_iff S (LocalizedModule.mkLinearMap S (C.H 1))).mp h
  have hc : C.d 1 ((r : R) • z) = 0 :=
    ((C.d 1).map_smul (r : R) z).trans ((congrArg ((r : R) • ·) hz).trans (smul_zero _))
  change C.mkH 1 ((r : R) • z) hc = 0 at hr
  exact hS r (column_annihilator φ t g hg a s j hj n f e hf hn r
    ((C.mem_boundaries_succ_iff 0 _).mp ((C.mkH_eq_zero_iff 1 _ hc).mp hr)))

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.column_annihilator

#print axioms CycleQ2RelativeColumn.column_localized_ne_zero
