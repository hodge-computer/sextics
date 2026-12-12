import Proposal.GeometricMarkedTimeCohomology
import Proposal.GeometricRelativeRowSpecialization

/-! Restriction of the native upper columns to the generic point of a time family. -/
noncomputable section

namespace CycleQ2RelativeRowSpecialization

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {A k : Type} [CommRing A] [CommRing k] [Algebra A k] [Algebra.FormallyUnramified A k]
    {Y : Scheme} (s : Y ⟶ Spec (CommRingCat.of k)) {m : ℕ} (U : Fin m → Y.Opens)

private theorem change_bijective (W : Y.Opens) (p : ℕ) :
    Function.Bijective (changeForms (algebraMap A k) s W p) := by
  let : Algebra A (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom (algebraMap A k))) W
  let : IsScalarTower A k (Sec s W) := IsScalarTower.of_algebraMap_eq' (CycleQ2RelativeCoefficientQuotient.section_scalars (algebraMap A k) s W)
  exact CycleQ2RelativeCoefficientQuotient.relative_bijective_of_formallyUnramified (B := Sec s W)
    (R := A) (A := k) p

/-- Passing to the coefficient fraction field preserves and reflects boundaries
on the same time fiber. The statement holds for every formally unramified change
of coefficient ring. -/
theorem boundary_iff_change_coefficients (p q : ℕ)
    (z : cechObj (s ≫ Spec.map (CommRingCat.ofHom (algebraMap A k))) U p (q+1)) :
    (∃ x, cechDiff s U p q x =
      fun α => changeForms (algebraMap A k) s (opensInter U α) p (z α)) ↔
    ∃ y, cechDiff _ U p q y = z := by
  let change (n : ℕ) (x : cechObj (s ≫ Spec.map (CommRingCat.ofHom (algebraMap A k))) U p n) :
      cechObj s U p n := fun α => changeForms (algebraMap A k) s (opensInter U α) p (x α)
  have eq (y) : cechDiff s U p q (change q y) = change (q+1) (cechDiff _ U p q y) := by
    funext α
    change (∑ i : Fin (q+2), (-1 : ℤ)^i.val • deRhamSecRes s (opensInter_le_face U α i) p
      (changeForms (algebraMap A k) s _ p (y (α ∘ i.succAbove)))) =
      changeForms (algebraMap A k) s _ p (∑ i : Fin (q+2), (-1 : ℤ)^i.val •
        deRhamSecRes _ (opensInter_le_face U α i) p (y (α ∘ i.succAbove)))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, changeForms_res]
  constructor
  · rintro ⟨x, hx⟩
    choose y hy using fun α => (change_bijective (A := A) s (opensInter U α) p).surjective (x α)
    have ey : change q y = x := funext hy
    refine ⟨y, funext fun α => (change_bijective (A := A) s (opensInter U α) p).injective ?_⟩
    exact congrFun ((eq y).symm.trans ((congrArg (cechDiff s U p q) ey).trans hx)) α
  · rintro ⟨y, rfl⟩
    exact ⟨_, eq y⟩

end CycleQ2RelativeRowSpecialization

namespace CycleQ2RelativeColumn

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2RelativeHodgePullback CycleQ2MarkedTimeCohomology
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open Module TensorProduct IsLocalRing

/-- A native column on a fiber over a coefficient localization is a boundary
over the new coefficients exactly when its class over the original coefficients vanishes. -/
theorem fiber_boundary_iff_projective_zero {A k : Type} [CommRing A] [CommRing k]
    [Algebra A k] [Algebra.FormallyUnramified A k] (φ : CoeffRing →+* A)
    {Y : Scheme} (s : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ threefold φ)
    (hg : g ≫ toBase φ = s ≫ Spec.map (CommRingCat.ofHom (algebraMap A k))) (n : Fin 33) :
    (∃ v, cechDiff s (fun i => g ⁻¹ᵁ patch φ i) 2 0 v =
      fiberRow φ (algebraMap A k) s g hg n) ↔
      projectivePullClass φ (s ≫ Spec.map (CommRingCat.ofHom (algebraMap A k))) g hg n = 0 := by
  let U := fun i => g ⁻¹ᵁ patch φ i
  let t := s ≫ Spec.map (CommRingCat.ofHom (algebraMap A k))
  let C := cechCohomComplex t U 2
  rw [← onRow_eq_fiberRow]
  exact (CycleQ2RelativeRowSpecialization.boundary_iff_change_coefficients (A := A) s U 2 0
    (pull hg U (patch φ) id (fun _ => le_rfl) 2 1 (row φ n))).trans
    ((C.mem_boundaries_succ_iff 0 _).symm.trans (C.mkH_eq_zero_iff 1 _ _).symm)

variable {A B L : Type} [CommRing A] [CommRing B] [IsDomain B] [Field L]
  [Algebra B L] [IsFractionRing B L] (φ : CoeffRing →+* A)
  {X Y : Scheme} [NoetherianSpace X] (s : X ⟶ Spec (CommRingCat.of A))
  (t : X ⟶ Spec (CommRingCat.of B)) (g : X ⟶ threefold φ) (hg : g ≫ toBase φ = s)
  (f : Y ⟶ X) (l : Y ⟶ Spec (CommRingCat.of L))
  (cart : IsPullback f l t (Spec.map (CommRingCat.ofHom (algebraMap B L))))

abbrev columnCover := fun i => g ⁻¹ᵁ patch φ i

abbrev columnRow (n : Fin 33) :=
  pull hg (columnCover φ g) (patch φ) id (fun _ => le_rfl) 2 1 (row φ n)

omit [NoetherianSpace X] in
private theorem row_comp (n : Fin 33) :
    pull (f := f) (t := s) rfl (fun i => f ⁻¹ᵁ columnCover φ g i) (columnCover φ g)
        id (fun _ => le_rfl) 2 1 (columnRow φ s g hg n) =
    columnRow φ (f ≫ s) (f ≫ g) (by rw [Category.assoc, hg]) n := by
  funext α
  change ((deRhamMap (secPullback (f := f) (sY := s) rfl _) 2).comp
    (deRhamMap (secPullback hg _) 2)) (row φ n α) =
    deRhamMap (secPullback (f := f ≫ g) (sX := f ≫ s) (sY := toBase φ)
      (by rw [Category.assoc, hg]) _) 2 (row φ n α)
  rw [← deRhamMap_comp]
  apply congrArg (fun h => deRhamMap h 2 (row φ n α))
  ext a
  change (g.appLE _ _ _ ≫ f.appLE _ _ _).hom a = ((f ≫ g).appLE _ _ _).hom a
  rw [← Scheme.Hom.appLE_comp_appLE]

include cart in
/-- Exactness of a native column after generic time restriction is equivalent
to an actual boundary for a nonzero time multiple of its normalized edge row. -/
theorem generic_column_zero_iff_time_boundary (n : Fin 33) :
    projectivePullClass φ (f ≫ s) (f ≫ g) (by rw [Category.assoc, hg]) n = 0 ↔
      ∃ (r : B) (_ : r ≠ 0) (x : cechObj s (columnCover φ g) 2 0),
        ∀ α, cechDiff s (columnCover φ g) 2 0 x α =
          timeScalar s t (opensInter (columnCover φ g) α) r • columnRow φ s g hg n α := by
  let U := columnCover φ g
  let C := cechCohomComplex (f ≫ s) (fun i => f ⁻¹ᵁ U i) 2
  let z := columnRow φ s g hg n
  have eq := generic_boundary_iff s t U f L l cart 2 z
  rw [row_comp φ s g hg f n] at eq
  exact ((C.mkH_eq_zero_iff 1 _ _).trans (C.mem_boundaries_succ_iff 0 _)).trans eq

include cart in
/-- For the first native double-pole column, a nonzero class at the source and
the marked-to-generic fiber dimension bound rule out a generic boundary. -/
private theorem first_column_generic_ne_zero [IsLocalRing B]
    [Module.Finite B ((timeComplex s t (columnCover φ g) 2).H 1)]
    (hdim : finrank (ResidueField B) (ResidueField B ⊗[B] (timeComplex s t (columnCover φ g) 2).H 1) ≤
      finrank L (L ⊗[B] (timeComplex s t (columnCover φ g) 2).H 1))
    (hmarked : projectivePullClass φ s g hg 0 ≠ 0) :
    projectivePullClass φ (f ≫ s) (f ≫ g) (by rw [Category.assoc, hg]) 0 ≠ 0 := by
  let U := columnCover φ g
  let C := cechCohomComplex (f ≫ s) (fun i => f ⁻¹ᵁ U i) 2
  let z := columnRow φ s g hg 0
  have hz : cechDiff s U 2 1 z = 0 := by
    exact (differential hg U (patch φ) id (fun _ => le_rfl) 2 1 (row φ 0)).trans
      ((congrArg _ (closed φ 0)).trans (map_zero _))
  have h := generic_pull_not_boundary s t U f L l cart 2 hdim z hz hmarked
  rw [row_comp φ s g hg f 0] at h
  exact fun he => h ((C.mem_boundaries_succ_iff 0 _).mp ((C.mkH_eq_zero_iff 1 _ _).mp he))

include cart in
/-- It suffices to detect column zero on the actual specialized Čech row.
The specialization may use a first-order scheme over the marked field. -/
theorem first_column_generic_of_marked_row [IsLocalRing B]
    [Module.Finite B ((timeComplex s t (columnCover φ g) 2).H 1)]
    (hdim : finrank (ResidueField B) (ResidueField B ⊗[B] (timeComplex s t (columnCover φ g) 2).H 1) ≤
      finrank L (L ⊗[B] (timeComplex s t (columnCover φ g) 2).H 1))
    {k : Type} [CommRing k] (a : A →+* k) {Z : Scheme}
    (s₀ : Z ⟶ Spec (CommRingCat.of k)) (j : Z ⟶ X)
    (hj : j ≫ s = s₀ ≫ Spec.map (CommRingCat.ofHom a))
    (hmarked : ¬ ∃ v, cechDiff s₀ (fun i => (j ≫ g) ⁻¹ᵁ patch φ i) 2 0 v =
      fiberRow φ a s₀ (j ≫ g) (by rw [Category.assoc, hg, hj]) 0) :
    projectivePullClass φ (f ≫ s) (f ≫ g) (by rw [Category.assoc, hg]) 0 ≠ 0 := by
  apply first_column_generic_ne_zero φ s t g hg f l cart hdim
  intro he
  let C := cechCohomComplex s₀ (fun i => (j ≫ g) ⁻¹ᵁ patch φ i) 2
  obtain ⟨hc, hrow⟩ := specialize_hodgeClass φ a s₀ (j ≫ g)
    (by rw [Category.assoc, hg, hj]) 0
  have eq := columnPullAgrees φ s g hg a s₀ j hj 0
  let onMarked := CycleQ2RelativeRowSpecialization.onClass a s₀ s hj
    (fun i => j ⁻¹ᵁ columnCover φ g i) (columnCover φ g) id (fun _ => le_rfl) 2
  have hm : onMarked (projectivePullClass φ s g hg 0) = 0 := (congrArg onMarked he).trans onMarked.map_zero
  exact hmarked ((C.mem_boundaries_succ_iff 0 _).mp
    ((C.mkH_eq_zero_iff 1 _ hc).mp (hrow.symm.trans (eq.symm.trans hm))))

end CycleQ2RelativeColumn

#print axioms CycleQ2RelativeColumn.generic_column_zero_iff_time_boundary
#print axioms CycleQ2RelativeColumn.first_column_generic_of_marked_row

#print axioms CycleQ2RelativeColumn.fiber_boundary_iff_projective_zero
