import Proposal.GeometricRelativeRowSpecialization

/-! Pullback of the specialized column through a morphism over its coefficient field.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2RelativeRowSpecialization (changeForms onRow)
open CycleQ2RelativeCoefficientQuotient (section_scalars relative_map)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
variable {R A : Type} [CommRing R] [CommRing A] (a : R →+* A)
  {X Y Z : Scheme} {s : X ⟶ Spec (CommRingCat.of A)} {t : Y ⟶ Spec (CommRingCat.of A)}
  {r : Z ⟶ Spec (CommRingCat.of R)} {j : X ⟶ Y} {f : Y ⟶ Z}
  (hj : j ≫ t = s) (hf : f ≫ r = t ≫ Spec.map (CommRingCat.ofHom a))

private theorem change_pull {U : Y.Opens} {W : X.Opens} (h : W ≤ j ⁻¹ᵁ U) (p : ℕ)
    (z : deRhamSec (t ≫ Spec.map (CommRingCat.ofHom a)) U p) :
    deRhamMap (secPullback hj h) p (changeForms a t U p z) =
      changeForms a s W p (deRhamMap (secPullback (sX := s ≫ Spec.map (CommRingCat.ofHom a))
        (sY := t ≫ Spec.map (CommRingCat.ofHom a)) (f := j) (by rw [← Category.assoc, hj]) h) p z) := by
  let : Algebra R A := a.toAlgebra
  let : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let : Algebra R (Sec t U) := Sec.algebra (t ≫ Spec.map (CommRingCat.ofHom a)) U
  let : IsScalarTower R A (Sec s W) := IsScalarTower.of_algebraMap_eq' (section_scalars a s W)
  let : IsScalarTower R A (Sec t U) := IsScalarTower.of_algebraMap_eq' (section_scalars a t U)
  exact (relative_map (R := R) (secPullback hj h) p z).symm

/-- Restricting a differential form before pulling it to a smaller source open
uses the same section homomorphism as pulling it there directly. -/
theorem pullback_restrict {O U : Y.Opens} {W : X.Opens}
    (ho : U ≤ O) (hw : W ≤ j ⁻¹ᵁ U) (p : ℕ) (z : deRhamSec t O p) :
    deRhamMap (secPullback hj hw) p (deRhamSecRes t ho p z) =
      deRhamMap (secPullback hj (hw.trans (j.preimage_mono ho))) p z := by
  change ((deRhamMap _ p).comp (deRhamMap _ p)) z = _
  rw [← deRhamMap_comp]
  apply congrArg (fun f => deRhamMap f p z)
  ext x
  change (Y.presheaf.map (homOfLE ho).op ≫ j.appLE _ _ _).hom x = _
  rw [Scheme.Hom.map_appLE] <;> rfl

theorem section_comp {O : Z.Opens} {U : Y.Opens} {W : X.Opens}
    (hu : U ≤ f ⁻¹ᵁ O) (hw : W ≤ j ⁻¹ᵁ U) (p : ℕ) (z : deRhamSec r O p) :
    deRhamMap (secPullback hj hw) p (changeForms a t U p (deRhamMap (secPullback hf hu) p z)) =
    changeForms a s W p (deRhamMap (secPullback (f := j ≫ f)
      (sX := s ≫ Spec.map (CommRingCat.ofHom a)) (sY := r)
      (by rw [Category.assoc, hf, ← Category.assoc, hj]) (hw.trans (j.preimage_mono hu))) p z) := by
  rw [change_pull]
  change changeForms a s W p (((deRhamMap _ p).comp (deRhamMap _ p)) z) = _
  rw [← deRhamMap_comp]
  apply congrArg (fun k => changeForms a s W p (deRhamMap k p z))
  ext x
  change (f.appLE _ _ _ ≫ j.appLE _ _ _).hom x = ((j ≫ f).appLE _ _ _).hom x
  rw [← Scheme.Hom.appLE_comp_appLE]

variable (φ : CoeffRing →+* R) {g : Y ⟶ threefold φ}
  (hg : g ≫ toBase φ = t ≫ Spec.map (CommRingCat.ofHom a))

/-- The normalized row on a subopen is the coefficient change of a
single pullback from the same ordered projective pair. -/
theorem fiberRow_on_subopen {D : Type} [CommRing D] (φ : CoeffRing →+* D) (b : D →+* A)
    (g : Y ⟶ threefold φ) (hg : g ≫ toBase φ = t ≫ Spec.map (CommRingCat.ofHom b))
    (n : Fin 33) (β : Fin 2 → Fin 16) {W : Y.Opens} (h : W ≤ opensInter (fun i => g ⁻¹ᵁ patch φ i) β) :
    deRhamSecRes t h 2 (fiberRow φ b t g hg n β) =
      changeForms b t W 2 (deRhamMap (secPullback hg (h.trans
        (CycleQ2RelativeHodgePullback.inter_le _ (patch φ) id (fun _ => le_rfl) β))) 2 (row φ n β)) := by
  rw [← onRow_eq_fiberRow]
  change deRhamSecRes t h 2 (changeForms b t _ 2 (deRhamMap _ 2 _)) = _
  rw [← CycleQ2RelativeRowSpecialization.changeForms_res]
  apply congrArg (changeForms b t W 2)
  change ((deRhamMap _ 2).comp (deRhamMap _ 2)) _ = _
  rw [← deRhamMap_comp]
  apply congrArg (fun f => deRhamMap f 2 (row φ n β))
  ext x
  change (g.appLE _ _ _ ≫ Y.presheaf.map (homOfLE h).op).hom x = _
  rw [Scheme.Hom.appLE_map] <;> rfl

/-- The native fiber row on a composite is the ordinary pullback of the native row
on the intermediate fiber. -/
theorem fiberRow_pull (n : Fin 33) :
    let V := fun i => g ⁻¹ᵁ patch φ i
    let U := fun i => j ⁻¹ᵁ V i
    CycleQ2RelativeHodgePullback.pull hj U V id (fun _ => le_rfl) 2 1 (fiberRow φ a t g hg n) =
    fiberRow φ a s (j ≫ g) (by rw [Category.assoc, hg, ← Category.assoc, hj]) n := by
  let hc : (j ≫ g) ≫ toBase φ = s ≫ Spec.map (CommRingCat.ofHom a) := by
    rw [Category.assoc, hg, ← Category.assoc, hj]
  rw [← onRow_eq_fiberRow φ a t g hg n, ← onRow_eq_fiberRow φ a s (j ≫ g) hc n]
  funext α
  exact section_comp a hj hg _ _ 2 (row φ n α)

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.fiberRow_pull

noncomputable section
namespace CycleQ2RelativeColumn
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
private theorem inverse_equiv (e : A ≃ₐ[R] B) (a : A) : e (Ring.inverse a) = Ring.inverse (e a) := by
  by_cases h : IsUnit a
  · obtain ⟨u, rfl⟩ := h
    change e (Ring.inverse (u : A)) = Ring.inverse (((Units.map e.toMonoidHom u) : Bˣ) : B)
    rw [Ring.inverse_unit, Ring.inverse_unit]
    rfl
  · have h' : ¬ IsUnit (e a) := by
      intro h'
      exact h (by simpa using h'.map e.symm.toRingHom)
    rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ h', map_zero]
/-- A change of section-ring model transports the edge, even at a nonunit normal. -/
theorem chartEdge_equiv (e : A ≃ₐ[R] B) (φ : CoeffRing →+* R) (z : Fin 5 → A) (n : Fin 33) (i j : Fin 5) :
    deRhamMap e.toAlgHom 2 (chartEdge φ z n i j) = chartEdge φ (e ∘ z) n i j := by
  unfold chartEdge
  rw [CycleQ2WeightedCechEdges.OverRing.edgeForm_map]
  have invs : (e.toAlgHom ∘ inverseNormal φ z) = inverseNormal φ (e ∘ z) := by
    funext l
    change e (Ring.inverse _) = Ring.inverse _
    rw [inverse_equiv]
    exact congrArg Ring.inverse (comp_aeval_apply z e.toAlgHom _)
  rw [invs]
  exact congrArg (fun p => CycleQ2WeightedCechEdges.OverRing.edgeForm R _ _ _ p i j)
    (comp_aeval_apply z e.toAlgHom _)
end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.chartEdge_equiv

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2GenericSexticGradient (CoeffRing)
variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)
    {Y : Scheme} (t : Y ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ threefold φ) (hg : g ≫ toBase φ = t)
    {A : Type} [CommRing A] (a : R →+* A) {X : Scheme} (s : X ⟶ Spec (CommRingCat.of A))
    (j : X ⟶ Y) (hj : j ≫ t = s ≫ Spec.map (CommRingCat.ofHom a))

include hj in
/-- A boundary on the moving incidence family would still be a boundary on the marked first-order curve. -/
theorem pullClass_nonzero_of_fiber (n : Fin 33) (f : X ⟶ threefold φ) (e : j ≫ g = f)
    (hf : f ≫ toBase φ = s ≫ Spec.map (CommRingCat.ofHom a))
    (hn : ¬ ∃ x, cechDiff s (fun i => f ⁻¹ᵁ patch φ i) 2 0 x = fiberRow φ a s f hf n) :
    projectivePullClass φ t g hg n ≠ 0 := by
  subst f
  intro he
  let C := cechCohomComplex s (fun i => (j ≫ g) ⁻¹ᵁ patch φ i) 2
  obtain ⟨hc, hr⟩ := specialize_hodgeClass φ a s (j ≫ g) (by rw [Category.assoc, hg, hj]) n
  have eq := columnPullAgrees φ t g hg a s j hj n
  let F := CycleQ2RelativeRowSpecialization.onClass a s t hj (fun i => j ⁻¹ᵁ g ⁻¹ᵁ patch φ i)
    (fun i => g ⁻¹ᵁ patch φ i) id (fun _ => le_rfl) 2
  have hzero : F (projectivePullClass φ t g hg n) = 0 := (congrArg F he).trans F.map_zero
  exact hn ((C.mem_boundaries_succ_iff 0 _).mp
    ((C.mkH_eq_zero_iff 1 _ hc).mp (hr.symm.trans (eq.symm.trans hzero))))
end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.pullClass_nonzero_of_fiber
