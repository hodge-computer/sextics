import Proposal.GeometricRelativeGradientRow

/-! Specialization of the coherent two-form class, with its specified representative,
from the coefficient base to a marked or generic fiber.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option Elab.async false
noncomputable section
namespace CycleQ2RelativeRowSpecialization
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2RelativeCoefficientQuotient (section_scalars relative_map)
open CycleQ2MarkedRelativeResidue.OverRing (relative)
variable {R A : Type} [CommRing R] [CommRing A] (a : R →+* A)
  {X : Scheme} (s : X ⟶ Spec (CommRingCat.of A))

/-- Pass from differentials relative to the original base to those relative to the new base. -/
def changeForms (W : X.Opens) (p : ℕ) : deRhamSec (s ≫ Spec.map (CommRingCat.ofHom a)) W p →+ deRhamSec s W p := by
  letI : Algebra R A := a.toAlgebra
  letI : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  letI : IsScalarTower R A (Sec s W) := IsScalarTower.of_algebraMap_eq' (section_scalars a s W)
  exact (relative (A := Sec s W) R A p).toAddMonoidHom

theorem changeForms_res {W V : X.Opens} (h : W ≤ V) (p : ℕ) (z : deRhamSec (s ≫ Spec.map (CommRingCat.ofHom a)) V p) :
    changeForms a s W p (deRhamSecRes _ h p z) =
      deRhamSecRes s h p (changeForms a s V p z) := by
  let : Algebra R A := a.toAlgebra
  let : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let : Algebra R (Sec s V) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) V
  let : IsScalarTower R A (Sec s W) := IsScalarTower.of_algebraMap_eq' (section_scalars a s W)
  let : IsScalarTower R A (Sec s V) := IsScalarTower.of_algebraMap_eq' (section_scalars a s V)
  exact relative_map (R := R) (secRes s h) p z

variable {Y : Scheme} (t : Y ⟶ Spec (CommRingCat.of R)) {f : X ⟶ Y} (hf : f ≫ t = (s ≫ Spec.map (CommRingCat.ofHom a)))
  {m n : ℕ} (U : Fin m → X.Opens) (V : Fin n → Y.Opens)
  (ρ : Fin m → Fin n) (hρ : ∀ i, U i ≤ f ⁻¹ᵁ V (ρ i))

/-- Pull back each overlap section and change its coefficient ring. -/
def onRow (p q : ℕ) : cechObj t V p q →+ cechObj s U p q where
  toFun z α := changeForms a s (opensInter U α) p (CycleQ2RelativeHodgePullback.pull (s := (s ≫ Spec.map (CommRingCat.ofHom a))) (t := t) (f := f) hf U V ρ hρ p q z α)
  map_zero' := by
    funext α
    rw [map_zero]
    exact map_zero _
  map_add' x y := by
    funext α
    rw [map_add]
    exact map_add _ _ _

theorem onRow_differential (p q : ℕ) (z : cechObj t V p q) :
    cechDiff s U p q (onRow a s t hf U V ρ hρ p q z) =
      onRow a s t hf U V ρ hρ p (q+1) (cechDiff t V p q z) := by
  funext α
  let x := CycleQ2RelativeHodgePullback.pull (s := (s ≫ Spec.map (CommRingCat.ofHom a))) (t := t) (f := f) hf U V ρ hρ p q z
  change (∑ k : Fin (q+2), (-1 : ℤ)^k.val • deRhamSecRes s (opensInter_le_face U α k) p
      (changeForms a s _ p (x (α ∘ k.succAbove)))) =
    changeForms a s _ p (CycleQ2RelativeHodgePullback.pull (s := (s ≫ Spec.map (CommRingCat.ofHom a))) (t := t) (f := f) hf U V ρ hρ p (q+1) (cechDiff t V p q z) α)
  rw [← CycleQ2RelativeHodgePullback.differential]
  change _ = changeForms a s _ p (∑ k : Fin (q+2), (-1 : ℤ)^k.val •
    deRhamSecRes (s ≫ Spec.map (CommRingCat.ofHom a)) (opensInter_le_face U α k) p (x (α ∘ k.succAbove)))
  simp only [map_sum, map_zsmul, changeForms_res]

variable (p : ℕ)
local notation "row" => onRow a s t hf U V ρ hρ p
local notation "source" => cechCohomComplex t V p
local notation "target" => cechCohomComplex s U p

private def cycles : (source).cycles 1 →+ (target).cycles 1 where
  toFun z := ⟨row 1 z.val, (onRow_differential a s t hf U V ρ hρ p 1 z.val).trans
    ((congrArg (row 2) z.property).trans (map_zero _))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The coefficient-change homomorphism on first coherent Čech cohomology. -/
def onClass : (source).H 1 →+ (target).H 1 :=
  QuotientAddGroup.map _ _ (cycles a s t hf U V ρ hρ p) (by
    intro z hz
    obtain ⟨b, hb⟩ := ((source).mem_boundaries_succ_iff 0 z.val).mp hz
    apply ((target).mem_boundaries_succ_iff 0 _).mpr
    refine ⟨row 0 b, ?_⟩
    exact (onRow_differential a s t hf U V ρ hρ p 0 b).trans (congrArg (row 1) hb))

theorem onClass_mk (z : cechObj t V p 1) (hz : cechDiff t V p 1 z = 0) :
    ∃ h, onClass a s t hf U V ρ hρ p ((source).mkH 1 z hz) = (target).mkH 1 (row 1 z) h :=
  ⟨(cycles a s t hf U V ρ hρ p ⟨z,hz⟩).property, rfl⟩

end CycleQ2RelativeRowSpecialization
#print axioms CycleQ2RelativeRowSpecialization.onClass_mk

namespace CycleQ2RelativeRowSpecialization
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
local notation "pull" => CycleQ2RelativeHodgePullback.pull
variable {R A : Type} [CommRing R] [CommRing A] (a : R →+* A)
    {X Y Z : Scheme} (s : X ⟶ Spec (CommRingCat.of A))
    {t : Y ⟶ Spec (CommRingCat.of R)} {u : Z ⟶ Spec (CommRingCat.of R)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom a)) (hg : g ≫ u = t)
    {m : ℕ} (V : Fin m → Z.Opens)

/-- Specializing a pulled-back row and evaluating the original row along the composite
give the same sections on every ordered overlap. -/
theorem onRow_pull (p q : ℕ) (z : cechObj u V p q) :
    let W := fun i => g ⁻¹ᵁ V i
    let U := fun i => f ⁻¹ᵁ W i
    onRow a s t hf U W id (fun _ => le_rfl) p q
      (pull hg W V id (fun _ => le_rfl) p q z) =
    onRow a s u (f := f ≫ g) (by rw [Category.assoc, hg, hf]) U V id (fun _ => le_rfl) p q z := by
  funext α
  apply congrArg (changeForms a s _ p)
  change ((deRhamMap (secPullback hf _) p).comp (deRhamMap (secPullback hg _) p)) (z α) =
    deRhamMap (secPullback (f := f ≫ g) (sY := u) (sX := s ≫ Spec.map (CommRingCat.ofHom a))
      (by rw [Category.assoc, hg, hf]) _) p (z α)
  rw [← deRhamMap_comp]
  apply congrArg (fun φ => deRhamMap φ p (z α))
  ext x
  change (g.appLE _ _ _ ≫ f.appLE _ _ _).hom x = ((f ≫ g).appLE _ _ _).hom x
  rw [← Scheme.Hom.appLE_comp_appLE]
end CycleQ2RelativeRowSpecialization
#print axioms CycleQ2RelativeRowSpecialization.onRow_pull

namespace CycleQ2RelativeRowSpecialization
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
variable {R A : Type} [CommRing R] [CommRing A] (a : R →+* A)
    {X Y Z : Scheme} (s : X ⟶ Spec (CommRingCat.of A))
    {t : Y ⟶ Spec (CommRingCat.of R)} {u : Z ⟶ Spec (CommRingCat.of R)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom a)) (hg : g ≫ u = t)
    {m : ℕ} (V : Fin m → Z.Opens) (p : ℕ)

/-- Specialization of a specified pulled-back class on first coherent cohomology. -/
theorem onClass_pull (z : cechObj u V p 1) (hz : cechDiff u V p 1 z = 0)
    (v : cechObj t (fun i => g ⁻¹ᵁ V i) p 1)
    (hv : cechDiff t (fun i => g ⁻¹ᵁ V i) p 1 v = 0)
    (he : v = CycleQ2RelativeHodgePullback.pull hg _ V id (fun _ => le_rfl) p 1 z)
    (x : (cechCohomComplex t (fun i => g ⁻¹ᵁ V i) p).H 1)
    (hx : x = (cechCohomComplex t (fun i => g ⁻¹ᵁ V i) p).mkH 1 v hv)
    (y : (cechCohomComplex u V p).H 1) (hy : y = (cechCohomComplex u V p).mkH 1 z hz) :
    let W := fun i => g ⁻¹ᵁ V i
    let U := fun i => f ⁻¹ᵁ W i
    onClass a s t hf U W id (fun _ => le_rfl) p x =
      onClass a s u (f := f ≫ g) (by rw [Category.assoc,hg,hf]) U V id (fun _ => le_rfl) p y := by
  subst x y
  let W := fun i => g ⁻¹ᵁ V i
  let U := fun i => f ⁻¹ᵁ W i
  have hc : (f ≫ g) ≫ u = s ≫ Spec.map (CommRingCat.ofHom a) := by rw [Category.assoc,hg,hf]
  obtain ⟨_, ea⟩ := onClass_mk a s t hf U W id (fun _ => le_rfl) p v hv
  obtain ⟨_, eb⟩ := onClass_mk a s u hc U V id (fun _ => le_rfl) p z hz
  refine ea.trans (Eq.trans ?_ eb.symm)
  apply ((cechCohomComplex s U p).mkH_eq_mkH_iff _ _ _ _ _).mpr
  have eqRow : onRow a s t hf U W id (fun _ => le_rfl) p 1 v =
      onRow a s u hc U V id (fun _ => le_rfl) p 1 z :=
    (congrArg (onRow a s t hf U W id (fun _ => le_rfl) p 1) he).trans
      (onRow_pull a s hf hg V p 1 z)
  exact (sub_eq_zero.mpr eqRow).symm ▸ Submodule.zero_mem _
end CycleQ2RelativeRowSpecialization
#print axioms CycleQ2RelativeRowSpecialization.onClass_pull

namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2RelativeRowSpecialization (changeForms onRow onClass)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2GenericDoublePoleAtlas (chartIndex normalIndex)
open CycleQ2RelativeCoefficientQuotient (section_scalars)

variable {R A : Type} [CommRing R] [CommRing A] (φ : CoeffRing →+* R) (a : R →+* A)
    {X : Scheme} (s : X ⟶ Spec (CommRingCat.of A)) (f : X ⟶ threefold φ)
    (hf : f ≫ toBase φ = s ≫ Spec.map (CommRingCat.ofHom a))

/-- The normalized chart expression after coefficient change on every preimage overlap. -/
def fiberRow (n : Fin 33) : cechObj s (fun i => f ⁻¹ᵁ patch φ i) 2 1 := fun α =>
  let U := fun i => f ⁻¹ᵁ patch φ i
  let g := CycleQ2RelativeHodgePullback.preimageSections hf (patch φ) α
  let i := α 0
  let h := (opensInter_le (patch φ) α 0).trans (CycleQ2WeightedChartTransition.gradientOpen_le φ _ _)
  chartEdge (B := Sec s (opensInter U α)) (a.comp φ)
    (g ∘ coords φ (chartIndex i) _ h) n (normalIndex i) (normalIndex (α 1))

/-- The normalized specialized edge is the coefficient change of the pulled-back row
on each overlap of the full gradient cover. -/
theorem onRow_eq_fiberRow (n : Fin 33) :
    onRow a s (toBase φ) hf (fun i => f ⁻¹ᵁ patch φ i) (patch φ) id
      (fun _ => le_rfl) 2 1 (row φ n) = fiberRow φ a s f hf n := by
  let U := fun i => f ⁻¹ᵁ patch φ i
  funext α
  let W := opensInter U α
  let ra : Algebra R A := a.toAlgebra
  let aw : Algebra A (Sec s W) := Sec.algebra s W
  let rwA : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let tower : IsScalarTower R A (Sec s W) := IsScalarTower.of_algebraMap_eq' (section_scalars a s W)
  exact @row_change_base R _ φ n α A (Sec s W) _ _ ra aw rwA tower
    (CycleQ2RelativeHodgePullback.preimageSections hf (patch φ) α)

/-- On a specialized overlap any common coordinate frame computes the original
native row, with the normal indices in the original Čech order. -/
theorem fiberRow_in_frame (n : Fin 33) (α : Fin 2 → Fin 16) (b : Fin 4)
    (hb : opensInter (patch φ) α ≤ CycleQ2GeometricHodgeThreefold.coordinateOpen φ b) :
    fiberRow φ a s f hf n α = chartEdge (B := Sec s (opensInter (fun i => f ⁻¹ᵁ patch φ i) α))
      (a.comp φ) (CycleQ2RelativeHodgePullback.preimageSections hf (patch φ) α ∘ coords φ b _ hb)
      n (normalIndex (α 0)) (normalIndex (α 1)) := by
  let U := fun i => f ⁻¹ᵁ patch φ i
  let W := opensInter U α
  let ra : Algebra R A := a.toAlgebra
  let aw : Algebra A (Sec s W) := Sec.algebra s W
  let rwA : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let tower : IsScalarTower R A (Sec s W) := IsScalarTower.of_algebraMap_eq' (section_scalars a s W)
  refine (congrFun (onRow_eq_fiberRow φ a s f hf n) α).symm.trans ?_
  exact @row_change_base_in_frame R _ φ n α b hb A (Sec s W) _ _ ra aw rwA tower
    (CycleQ2RelativeHodgePullback.preimageSections hf (patch φ) α)

/-- Restriction to any subopen of the fiber overlap uses the induced section
homomorphism and either projective coordinate frame. -/
theorem fiberRow_restrict_in_frame (n : Fin 33) (α : Fin 2 → Fin 16) (b : Fin 4)
    (hb : opensInter (patch φ) α ≤ CycleQ2GeometricHodgeThreefold.coordinateOpen φ b)
    (W : X.Opens) (hW : W ≤ opensInter (fun i => f ⁻¹ᵁ patch φ i) α) :
    deRhamSecRes s hW 2 (fiberRow φ a s f hf n α) =
      chartEdge (B := Sec s W) (a.comp φ)
        (((secRes (s ≫ Spec.map (CommRingCat.ofHom a)) hW).comp
          (CycleQ2RelativeHodgePullback.preimageSections hf (patch φ) α)) ∘ coords φ b _ hb)
        n (normalIndex (α 0)) (normalIndex (α 1)) := by
  let U := fun i => f ⁻¹ᵁ patch φ i
  let t := s ≫ Spec.map (CommRingCat.ofHom a)
  let g := CycleQ2RelativeHodgePullback.preimageSections hf (patch φ) α
  let r := secRes t hW
  let ra : Algebra R A := a.toAlgebra
  let aw : Algebra A (Sec s W) := Sec.algebra s W
  let rwA : Algebra R (Sec s W) := Sec.algebra t W
  let tower : IsScalarTower R A (Sec s W) := IsScalarTower.of_algebraMap_eq' (section_scalars a s W)
  have eq := congrFun (onRow_eq_fiberRow φ a s f hf n) α
  change changeForms a s _ 2 (deRhamMap g 2 (row φ n α)) = _ at eq
  rw [← eq, ← CycleQ2RelativeRowSpecialization.changeForms_res]
  change changeForms a s W 2 ((deRhamMap r 2).comp (deRhamMap g 2) (row φ n α)) = _
  rw [← deRhamMap_comp]
  exact @row_change_base_in_frame R _ φ n α b hb A (Sec s W) _ _ ra aw rwA tower (r.comp g)

/-- The restricted coordinates are sections pulled along the projective morphism. -/
theorem fiberRow_appLE (n : Fin 33) (α : Fin 2 → Fin 16) (b : Fin 4)
    (hb : opensInter (patch φ) α ≤ CycleQ2GeometricHodgeThreefold.coordinateOpen φ b)
    (W : X.Opens) (hW : W ≤ opensInter (fun i => f ⁻¹ᵁ patch φ i) α)
    (hwf : W ≤ f ⁻¹ᵁ opensInter (patch φ) α) :
    deRhamSecRes s hW 2 (fiberRow φ a s f hf n α) =
      chartEdge (B := Sec s W) (a.comp φ)
        (fun l => f.appLE _ W hwf (CycleQ2WeightedChartTransition.evaluate φ b _ hb (MvPolynomial.X l)))
        n (normalIndex (α 0)) (normalIndex (α 1)) := by
  rw [fiberRow_restrict_in_frame φ a s f hf n α b hb W hW]
  apply congrArg (fun z : Fin 5 → Sec s W => chartEdge (a.comp φ) z n _ _)
  funext l
  change (f.appLE _ _ _ ≫ X.presheaf.map _).hom _ = _
  rw [Scheme.Hom.appLE_map]
  rfl

/-- On the entire preimage cover the specialized class is represented by the original
column evaluated at the new coefficients, including at a residue field or function field. -/
theorem specialize_hodgeClass (n : Fin 33) :
    let U := fun i => f ⁻¹ᵁ patch φ i
    let edge := fiberRow φ a s f hf n
    ∃ h : cechDiff s U 2 1 edge = 0,
      onClass a s (toBase φ) hf U (patch φ) id (fun _ => le_rfl) 2 (hodgeClass φ n) =
        (cechCohomComplex s U 2).mkH 1 edge h := by
  let U := fun i => f ⁻¹ᵁ patch φ i
  obtain ⟨h, eq⟩ := CycleQ2RelativeRowSpecialization.onClass_mk a s (toBase φ) hf U
    (patch φ) id (fun _ => le_rfl) 2 (row φ n) (closed φ n)
  let edge := fiberRow φ a s f hf n
  have re := onRow_eq_fiberRow φ a s f hf n
  have hclosed : cechDiff s U 2 1 edge = 0 := (congrArg (cechDiff s U 2 1) re.symm).trans h
  refine ⟨hclosed, eq.trans ?_⟩
  apply ((cechCohomComplex s U 2).mkH_eq_mkH_iff _ _ _ _ _).mpr
  change _ - edge ∈ _
  rw [re, sub_self]
  exact Submodule.zero_mem _

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.specialize_hodgeClass

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2RelativeRowSpecialization (onClass onClass_pull)
open CycleQ2RelativeHodgePullback (pull differential)
variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)
    {Y : Scheme} (t : Y ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ threefold φ) (hg : g ≫ toBase φ = t)
    {A : Type} [CommRing A] (a : R →+* A) {X : Scheme} (s : X ⟶ Spec (CommRingCat.of A))
    (f : X ⟶ Y) (hf : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom a))

private theorem pullColumn_closed (n : Fin 33) :
    let W := fun i => g ⁻¹ᵁ patch φ i
    cechDiff t W 2 1 (pull hg W (patch φ) id (fun _ => le_rfl) 2 1 (row φ n)) = 0 :=
  (differential hg _ (patch φ) id (fun _ => le_rfl) 2 1 (row φ n)).trans
    ((congrArg (pull hg _ (patch φ) id (fun _ => le_rfl) 2 2) (closed φ n)).trans (map_zero _))

/-- The coherent projective column on the full preimage cover of a family. -/
def projectivePullClass (n : Fin 33) :=
  let W := fun i => g ⁻¹ᵁ patch φ i
  (cechCohomComplex t W 2).mkH 1 (pull hg W (patch φ) id (fun _ => le_rfl) 2 1 (row φ n))
    (pullColumn_closed φ t g hg n)

/-- Equality of the two geometric specialization maps on the specified column. -/
def ColumnPullAgrees (n : Fin 33) : Prop :=
  let V := patch φ
  let W := fun i => g ⁻¹ᵁ V i
  let U := fun i => f ⁻¹ᵁ W i
  onClass a s t hf U W id (fun _ => le_rfl) 2 (projectivePullClass φ t g hg n) =
    onClass a s (toBase φ) (f := f ≫ g) (by rw [Category.assoc, hg, hf]) U V id
      (fun _ => le_rfl) 2 (hodgeClass φ n)

theorem columnPullAgrees (n : Fin 33) : ColumnPullAgrees φ t g hg a s f hf n :=
  onClass_pull a s hf hg (patch φ) 2 (row φ n) (closed φ n) _ (pullColumn_closed φ t g hg n)
    rfl (projectivePullClass φ t g hg n) rfl (hodgeClass φ n) rfl
end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.columnPullAgrees

#print axioms CycleQ2RelativeColumn.fiberRow_appLE
