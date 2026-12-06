import Proposal.PencilMarkedOrbitDivisorSequence

/-! The three projections of the marked pole residue commute with restriction.
They split the global quotient into individual twisted normal sheaves. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitDivisorSummands
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  CycleQ2SeedProjectiveImageCocycle CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitDivisorSequence CycleQ2PencilMarkedOrbitPoleRestriction
  CycleQ2PencilMarkedOrbitOverlapNormal CycleQ2PencilMarkedOrbitNormal

variable {A B C : Chart}
abbrev N (A : Chart) (j : Fin 3) := part A j →ₗ[scalar A] scalar A ⧸ part A j
abbrev Jmap (h : B.V ≤ A.V) (j : Fin 3) := component_res A.i B.i A.V A.within h B.within j
abbrev movePart (h : B.V ≤ A.V) (j : Fin 3) := sendIdeal (resMap A.V h) _ _ (Jmap h j)
abbrev quotientRes (h : B.V ≤ A.V) (j : Fin 3) := Ideal.quotientMap (part B j) (resMap A.V h)
  (Ideal.map_le_iff_le_comap.mp (Jmap h j).le)

theorem normalRes_image (d : ℕ) (h : B.V ≤ A.V) (n : normals A) (j : Fin 3) (x : part A j) :
    normalRes d h n j (movePart h j x) = coefficient d h • quotientRes h j (n j x) := by
  obtain ⟨v,rfl⟩ := red_surjective A n
  rw [red_natural]
  let ρ := residue B.i (chartSectionMap B.i B.V B.within) j
  let w := restrictPole A.i B.i A.V A.within h B.within v
  have ev := restrict_residue A.i B.i A.V A.within h B.within v w
    (restrictPole_image A.i B.i A.V A.within h B.within v) j x
  exact (LinearMap.congr_fun (ρ.map_smul (coefficient d h) w) (movePart h j x)).trans
    (congrArg (fun y : scalar B ⧸ part B j => coefficient d h • y) ev)

theorem component_only (d : ℕ) (h : B.V ≤ A.V) (j : Fin 3) {n m : normals A} (e : n j = m j) :
    normalRes d h n j = normalRes d h m j := by
  apply ext_on_image (resMap A.V h) (part A j) _ (Jmap h j)
  intro x
  exact (normalRes_image d h n j x).trans ((congrArg (fun (f : N A j) =>
    coefficient d h • quotientRes h j (f x)) e).trans (normalRes_image d h m j x).symm)

def single (A : Chart) (j : Fin 3) : N A j →+ normals A := AddMonoidHom.single (fun k => N A k) j

theorem single_same (A : Chart) (j : Fin 3) (x : N A j) : single A j x j = x :=
  Pi.single_eq_same (M := fun k => N A k) j x
theorem single_other (A : Chart) {i j : Fin 3} (h : i ≠ j) (x : N A i) : single A i x j = 0 :=
  Pi.single_eq_of_ne' (M := fun k => N A k) h x

def partRes (d : ℕ) (h : B.V ≤ A.V) (j : Fin 3) : N A j →+ N B j :=
  (Pi.evalAddMonoidHom _ j).comp ((normalRes d h).comp (single A j))

theorem project_natural (d : ℕ) (h : B.V ≤ A.V) (j : Fin 3) (n : normals A) :
    partRes d h j (n j) = normalRes d h n j := by
  exact component_only d h j (single_same A j (n j))

theorem single_natural (d : ℕ) (h : B.V ≤ A.V) (j : Fin 3) (s : N A j) :
    normalRes d h (single A j s) = single B j (partRes d h j s) := by
  funext k
  by_cases e : j = k
  · subst k
    exact (single_same B j _).symm
  · have hz : (single A j s) k = (0 : normals A) k := single_other A e s
    exact (component_only d h k hz).trans ((congrFun (map_zero (normalRes d h)) k).trans (single_other B e _).symm)

def component (d : ℕ) (j : Fin 3) : ChartGroups where
  group A := AddCommGrpCat.of (N A j)
  restrict h := partRes d h j
  self A x := by
    change normalRes d (A := A) (B := A) le_rfl (single A j x) j = x
    rw [normalRes_self]
    exact single_same A j x
  comp {A B C} h k x := by
    change normalRes d k (single B j (partRes d h j x)) j = normalRes d (k.trans h) (single A j x) j
    exact (congrArg (fun n : normals B => normalRes d k n j) (single_natural d h j x).symm).trans
      (congrFun (normalRes_comp d h k (single A j x)) j)

def project (d : ℕ) (j : Fin 3) : presheaf (normalGroups d) ⟶ presheaf (component d j) :=
  chartMap (fun A => Pi.evalAddMonoidHom (fun k => N A k) j) (fun h s => project_natural d h j s)

def inject (d : ℕ) (j : Fin 3) : presheaf (component d j) ⟶ presheaf (normalGroups d) :=
  chartMap (fun A => single A j) (fun h s => single_natural d h j s)

abbrev term (d : ℕ) (j : Fin 3) := sheafify.obj (presheaf (component d j))
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

theorem inj_project (d : ℕ) (i j : Fin 3) :
    inject d i ≫ project d j = if h : i = j then eqToHom (congrArg (fun k => presheaf (component d k)) h) else 0 := by
  split
  · subst j
    ext V s
    funext b
    change (single _ i (s b)) i = s b
    exact single_same _ _ _
  · rename_i h
    ext V s
    funext b
    change (single _ i (s b)) j = 0
    exact single_other _ h _

def quotientIso (d : ℕ) : (sequence d).X₃ ≅ biproduct (term d) where
  hom := biproduct.lift (fun i => sheafify.map (project d i))
  inv := biproduct.desc (fun i => sheafify.map (inject d i))
  hom_inv_id := by
    rw [biproduct.lift_desc]
    have eq : ∑ i, project d i ≫ inject d i = 𝟙 (presheaf (normalGroups d)) := by
      rw [Fin.sum_univ_three]
      ext V x
      funext b j
      let A := chooseChart V.unop b.down
      change single A 0 (x b 0) j + single A 1 (x b 1) j + single A 2 (x b 2) j = x b j
      have hp := Finset.univ_sum_single (x b : normals A)
      rw [Fin.sum_univ_three] at hp
      exact congrFun hp j
    have he := congrArg sheafify.map eq
    rw [Functor.map_sum] at he
    exact (Finset.sum_congr rfl (fun i _ => (sheafify.map_comp (project d i) (inject d i)).symm)).trans
      (he.trans (sheafify.map_id _))
  inv_hom_id := by
    apply biproduct.hom_ext
    intro j
    apply biproduct.hom_ext'
    intro i
    simp only [Category.assoc,biproduct.lift_π, biproduct.ι_desc_assoc, Category.id_comp, ←Functor.map_comp,inj_project]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]

end CycleQ2PencilMarkedOrbitDivisorSummands
#print axioms CycleQ2PencilMarkedOrbitDivisorSummands.normalRes_image
#print axioms CycleQ2PencilMarkedOrbitDivisorSummands.quotientIso
