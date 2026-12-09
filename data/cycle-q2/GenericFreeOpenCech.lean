import Proposal.GeometricSheafHZero
import Proposal.GeometricSheafLocalIso
import Proposal.GeometricThreeOpenH2
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.CategoryTheory.Limits.FormalCoproducts.ExtraDegeneracy
import Mathlib.CategoryTheory.Limits.Unit
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Topology.Sheaves.Limits
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

set_option autoImplicit false

section

/-!
# Finite Cech contractions for injective additive sheaves

The restriction maps of an injective sheaf are surjective by extension
along the free abelian sheaf maps of open inclusions. Combined with actual
sheaf gluing, this supplies finite Cech primitives. No local cohomology
vanishing or projective comparison is assumed.
-/

noncomputable section
namespace CycleQ2InjectiveCech

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CycleQ2GeometricSheafLocalIso CycleQ2GeometricConeCech.HZero

variable {X : TopCat.{0}}

abbrev AbSheaf (X : TopCat.{0}) :=
  Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

abbrev Sections (F : AbSheaf X) (U : Opens X) := F.obj.obj (op U)

def freeOpen (U : Opens X) : AbSheaf X :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

def freeOpenMap {U V : Opens X} (h : U ≤ V) : freeOpen U ⟶ freeOpen V :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).map
    (Functor.whiskerRight (yoneda.map (homOfLE h)) AddCommGrpCat.free)

instance freeOpenMap_mono {U V : Opens X} (h : U ≤ V) : Mono (freeOpenMap h) := by
  have : Mono (yoneda.map (homOfLE h)) := inferInstance
  have : Mono (Functor.whiskerRight (yoneda.map (homOfLE h)) AddCommGrpCat.free) :=
    inferInstance
  dsimp [freeOpen, freeOpenMap]
  exact Functor.map_mono _ _

def freeOpenSections (F : AbSheaf X) (U : Opens X) :
    (freeOpen U ⟶ F) ≃+ Sections F U :=
  (((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat).homAddEquiv
    (yoneda.obj U ⋙ AddCommGrpCat.free) F).trans
      (freeYonedaSections F.obj U))

theorem freeOpenSections_naturality (F : AbSheaf X) {U V : Opens X} (h : U ≤ V)
    (f : freeOpen V ⟶ F) :
    freeOpenSections F U (freeOpenMap h ≫ f) =
      res F h (freeOpenSections F V f) := by
  change freeYonedaSections F.obj U
    (((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat).homEquiv
      _ F) (freeOpenMap h ≫ f)) = _
  dsimp only [freeOpenMap]
  erw [(sheafificationAdjunction (Opens.grothendieckTopology X)
    AddCommGrpCat).homEquiv_naturality_left]
  exact freeYonedaSections_precomp F.obj (homOfLE h) _

/-- Every actual restriction map of an injective additive sheaf is surjective. -/
theorem injective_restriction_surjective (F : AbSheaf X) [Injective F]
    {U V : Opens X} (h : U ≤ V) : Function.Surjective (res F h) := by
  intro s
  let f : freeOpen U ⟶ F := (freeOpenSections F U).symm s
  refine ⟨freeOpenSections F V (Injective.factorThru f (freeOpenMap h)), ?_⟩
  erw [← freeOpenSections_naturality, Injective.comp_factorThru]
  exact (freeOpenSections F U).apply_symm_apply s

/-- A compatible family on subopens extends to any containing open for an
injective sheaf. The compatibility is stated on all common subopens. -/
theorem extend_family (F : AbSheaf X) [Injective F] {ι : Type}
    (U : ι → Opens X) (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (s : ∀ i, Sections F (U i))
    (hs : ∀ i j (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j),
      res F hi (s i) = res F hj (s j)) :
    ∃ t : Sections F V, ∀ i, res F (hUV i) t = s i := by
  have hc : TopCat.Presheaf.IsCompatible F.obj U s := by
    intro i j
    exact hs i j (U i ⊓ U j) inf_le_left inf_le_right
  obtain ⟨g, hg, -⟩ := (show TopCat.Sheaf AddCommGrpCat X from F).existsUnique_gluing U s hc
  obtain ⟨t, ht⟩ := injective_restriction_surjective F (iSup_le hUV) g
  refine ⟨t, fun i => ?_⟩
  have hh := congrArg (res F (le_iSup U i)) ht
  erw [res_comp] at hh
  exact hh.trans (hg i)

theorem extend_pair (F : AbSheaf X) [Injective F]
    (O U V : Opens X) (hU : U ≤ O) (hV : V ≤ O)
    (u : Sections F U) (v : Sections F V)
    (hc : ∀ (W : Opens X) (hWU : W ≤ U) (hWV : W ≤ V),
      res F hWU u = res F hWV v) :
    ∃ t : Sections F O, res F hU t = u ∧ res F hV t = v := by
  obtain ⟨g, hg, -⟩ := existsUnique_pair F (U ⊔ V) U V le_sup_left le_sup_right
    le_rfl u v hc
  obtain ⟨t, ht⟩ := injective_restriction_surjective F (sup_le hU hV) g
  refine ⟨t, ?_, ?_⟩
  · have hh := congrArg (res F (show U ≤ U ⊔ V from le_sup_left)) ht
    erw [res_comp] at hh
    exact hh.trans hg.1
  · have hh := congrArg (res F (show V ≤ U ⊔ V from le_sup_right)) ht
    erw [res_comp] at hh
    exact hh.trans hg.2

theorem extend_three (F : AbSheaf X) [Injective F]
    (O U V W : Opens X) (hU : U ≤ O) (hV : V ≤ O) (hW : W ≤ O)
    (u : Sections F U) (v : Sections F V) (w : Sections F W)
    (hUV : ∀ (P : Opens X) (hPU : P ≤ U) (hPV : P ≤ V),
      res F hPU u = res F hPV v)
    (hUW : ∀ (P : Opens X) (hPU : P ≤ U) (hPW : P ≤ W),
      res F hPU u = res F hPW w)
    (hVW : ∀ (P : Opens X) (hPV : P ≤ V) (hPW : P ≤ W),
      res F hPV v = res F hPW w) :
    ∃ t : Sections F O, res F hU t = u ∧ res F hV t = v ∧ res F hW t = w := by
  let A : Fin 3 → Opens X := ![U, V, W]
  let a : ∀ i, Sections F (A i) :=
    Fin.cases u (Fin.cases v (Fin.cases w (fun i => Fin.elim0 i)))
  have hA : ∀ i, A i ≤ O := by
    intro i
    fin_cases i
    · exact hU
    · exact hV
    · exact hW
  obtain ⟨t, ht⟩ := extend_family F A O hA a (by
    intro i j P hi hj
    fin_cases i <;> fin_cases j
    · rfl
    · exact hUV P hi hj
    · exact hUW P hi hj
    · exact (hUV P hj hi).symm
    · rfl
    · exact hVW P hi hj
    · exact (hUW P hj hi).symm
    · exact (hVW P hj hi).symm
    · rfl)
  exact ⟨t, ht 0, ht 1, ht 2⟩

/-- An injective additive sheaf has no degree-one Cech obstruction on four
opens. The vertex-zero primitive can be chosen to be zero. -/
theorem four_one_cocycle_has_primitive (F : AbSheaf X) [Injective F]
    (U₀ U₁ U₂ U₃ : Opens X)
    (c01 : Sections F (U₀ ⊓ U₁)) (c02 : Sections F (U₀ ⊓ U₂))
    (c03 : Sections F (U₀ ⊓ U₃)) (c12 : Sections F (U₁ ⊓ U₂))
    (c13 : Sections F (U₁ ⊓ U₃)) (c23 : Sections F (U₂ ⊓ U₃))
    (h012 : ∀ (W : Opens X) (h₀ : W ≤ U₀) (h₁ : W ≤ U₁) (h₂ : W ≤ U₂),
      res F (le_inf h₀ h₂) c02 =
        res F (le_inf h₀ h₁) c01 + res F (le_inf h₁ h₂) c12)
    (h013 : ∀ (W : Opens X) (h₀ : W ≤ U₀) (h₁ : W ≤ U₁) (h₃ : W ≤ U₃),
      res F (le_inf h₀ h₃) c03 =
        res F (le_inf h₀ h₁) c01 + res F (le_inf h₁ h₃) c13)
    (h023 : ∀ (W : Opens X) (h₀ : W ≤ U₀) (h₂ : W ≤ U₂) (h₃ : W ≤ U₃),
      res F (le_inf h₀ h₃) c03 =
        res F (le_inf h₀ h₂) c02 + res F (le_inf h₂ h₃) c23)
    (h123 : ∀ (W : Opens X) (h₁ : W ≤ U₁) (h₂ : W ≤ U₂) (h₃ : W ≤ U₃),
      res F (le_inf h₁ h₃) c13 =
        res F (le_inf h₁ h₂) c12 + res F (le_inf h₂ h₃) c23) :
    ∃ (q1 : Sections F U₁) (q2 : Sections F U₂) (q3 : Sections F U₃),
      res F inf_le_right q1 = c01 ∧ res F inf_le_right q2 = c02 ∧
      res F inf_le_right q3 = c03 ∧
      res F inf_le_right q2 - res F inf_le_left q1 = c12 ∧
      res F inf_le_right q3 - res F inf_le_left q1 = c13 ∧
      res F inf_le_right q3 - res F inf_le_left q2 = c23 := by
  obtain ⟨q1, hq1⟩ := injective_restriction_surjective F
    (show U₀ ⊓ U₁ ≤ U₁ from inf_le_right) c01
  obtain ⟨q2, hq20, hq21⟩ := extend_pair F U₂ (U₀ ⊓ U₂) (U₁ ⊓ U₂)
    inf_le_right inf_le_right c02 (c12 + res F inf_le_left q1) (by
      intro W hW0 hW1
      have h₀ : W ≤ U₀ := hW0.trans inf_le_left
      have h₁ : W ≤ U₁ := hW1.trans inf_le_left
      have h₂ : W ≤ U₂ := hW0.trans inf_le_right
      have hq1' : res F h₁ q1 = res F (le_inf h₀ h₁) c01 := by
        erw [← hq1, res_comp]
      erw [map_add, res_comp, hq1', add_comm]
      exact h012 W h₀ h₁ h₂)
  obtain ⟨q3, hq30, hq31, hq32⟩ := extend_three F U₃
    (U₀ ⊓ U₃) (U₁ ⊓ U₃) (U₂ ⊓ U₃) inf_le_right inf_le_right inf_le_right
    c03 (c13 + res F inf_le_left q1) (c23 + res F inf_le_left q2)
    (by
      intro W hW0 hW1
      have h₀ : W ≤ U₀ := hW0.trans inf_le_left
      have h₁ : W ≤ U₁ := hW1.trans inf_le_left
      have h₃ : W ≤ U₃ := hW0.trans inf_le_right
      have hq1' : res F h₁ q1 = res F (le_inf h₀ h₁) c01 := by
        erw [← hq1, res_comp]
      erw [map_add, res_comp, hq1', add_comm]
      exact h013 W h₀ h₁ h₃)
    (by
      intro W hW0 hW2
      have h₀ : W ≤ U₀ := hW0.trans inf_le_left
      have h₂ : W ≤ U₂ := hW2.trans inf_le_left
      have h₃ : W ≤ U₃ := hW0.trans inf_le_right
      have hq2' : res F h₂ q2 = res F (le_inf h₀ h₂) c02 := by
        erw [← hq20, res_comp]
      erw [map_add, res_comp, hq2', add_comm]
      exact h023 W h₀ h₂ h₃)
    (by
      intro W hW1 hW2
      have h₁ : W ≤ U₁ := hW1.trans inf_le_left
      have h₂ : W ≤ U₂ := hW2.trans inf_le_left
      have h₃ : W ≤ U₃ := hW1.trans inf_le_right
      have hq2' : res F h₂ q2 =
          res F (le_inf h₁ h₂) c12 + res F h₁ q1 := by
        have hh := congrArg (res F (le_inf h₁ h₂)) hq21
        simpa only [res_comp, map_add] using hh
      erw [map_add, map_add, res_comp, res_comp, hq2', h123 W h₁ h₂ h₃]
      abel)
  refine ⟨q1, q2, q3, hq1, hq20, hq30, ?_, ?_, ?_⟩
  · rw [hq21, add_sub_cancel_right]
  · rw [hq31, add_sub_cancel_right]
  · rw [hq32, add_sub_cancel_right]

/-- An injective additive sheaf has no degree-two Cech obstruction on four
opens. The three edges out of vertex zero can all be chosen to be zero;
the returned three sections are the remaining edges. -/
theorem four_two_cocycle_has_primitive (F : AbSheaf X) [Injective F]
    (U₀ U₁ U₂ U₃ : Opens X)
    (c012 : Sections F ((U₀ ⊓ U₁) ⊓ U₂))
    (c013 : Sections F ((U₀ ⊓ U₁) ⊓ U₃))
    (c023 : Sections F ((U₀ ⊓ U₂) ⊓ U₃))
    (c123 : Sections F ((U₁ ⊓ U₂) ⊓ U₃))
    (hc : ∀ (W : Opens X) (h₀ : W ≤ U₀) (h₁ : W ≤ U₁)
      (h₂ : W ≤ U₂) (h₃ : W ≤ U₃),
      res F (le_inf (le_inf h₁ h₂) h₃) c123 -
        res F (le_inf (le_inf h₀ h₂) h₃) c023 +
        res F (le_inf (le_inf h₀ h₁) h₃) c013 -
        res F (le_inf (le_inf h₀ h₁) h₂) c012 = 0) :
    ∃ (b12 : Sections F (U₁ ⊓ U₂))
      (b13 : Sections F (U₁ ⊓ U₃)) (b23 : Sections F (U₂ ⊓ U₃)),
      res F (inf_le_inf inf_le_right le_rfl) b12 = c012 ∧
      res F (inf_le_inf inf_le_right le_rfl) b13 = c013 ∧
      res F (inf_le_inf inf_le_right le_rfl) b23 = c023 ∧
      res F (inf_le_inf inf_le_right le_rfl) b23 -
        res F (inf_le_inf inf_le_left le_rfl) b13 +
        res F inf_le_left b12 = c123 := by
  obtain ⟨b12, h12⟩ := injective_restriction_surjective F
    (show (U₀ ⊓ U₁) ⊓ U₂ ≤ U₁ ⊓ U₂ from inf_le_inf inf_le_right le_rfl) c012
  obtain ⟨b13, h13⟩ := injective_restriction_surjective F
    (show (U₀ ⊓ U₁) ⊓ U₃ ≤ U₁ ⊓ U₃ from inf_le_inf inf_le_right le_rfl) c013
  obtain ⟨b23, h23⟩ := injective_restriction_surjective F
    (show (U₀ ⊓ U₂) ⊓ U₃ ≤ U₂ ⊓ U₃ from inf_le_inf inf_le_right le_rfl) c023
  let r123 : Sections F ((U₁ ⊓ U₂) ⊓ U₃) :=
    c123 - res F (inf_le_inf inf_le_right le_rfl) b23 +
      res F (inf_le_inf inf_le_left le_rfl) b13 - res F inf_le_left b12
  obtain ⟨t23, ht0, ht1⟩ := extend_pair F (U₂ ⊓ U₃)
    ((U₀ ⊓ U₂) ⊓ U₃) ((U₁ ⊓ U₂) ⊓ U₃)
    (inf_le_inf inf_le_right le_rfl) (inf_le_inf inf_le_right le_rfl)
    0 r123 (by
      intro W hW0 hW1
      have h₀ : W ≤ U₀ := hW0.trans (inf_le_left.trans inf_le_left)
      have h₁ : W ≤ U₁ := hW1.trans (inf_le_left.trans inf_le_left)
      have h₂ : W ≤ U₂ := hW0.trans (inf_le_left.trans inf_le_right)
      have h₃ : W ≤ U₃ := hW0.trans inf_le_right
      have h12' : res F (le_inf h₁ h₂) b12 =
          res F (le_inf (le_inf h₀ h₁) h₂) c012 := by
        erw [← h12, res_comp]
      have h13' : res F (le_inf h₁ h₃) b13 =
          res F (le_inf (le_inf h₀ h₁) h₃) c013 := by
        erw [← h13, res_comp]
      have h23' : res F (le_inf h₂ h₃) b23 =
          res F (le_inf (le_inf h₀ h₂) h₃) c023 := by
        erw [← h23, res_comp]
      simp only [map_zero, r123, map_sub, map_add, res_comp]
      erw [h12', h13', h23']
      exact (hc W h₀ h₁ h₂ h₃).symm)
  refine ⟨b12, b13, b23 + t23, h12, h13, ?_, ?_⟩
  · rw [map_add, h23, ht0, add_zero]
  · rw [map_add, ht1]
    dsimp only [r123]
    abel

#print axioms injective_restriction_surjective
#print axioms extend_family
#print axioms extend_pair
#print axioms extend_three
#print axioms four_one_cocycle_has_primitive
#print axioms four_two_cocycle_has_primitive

end CycleQ2InjectiveCech
end

end

noncomputable section

/-!
# Stalks of the free additive sheaf on an open

The restriction map between free-open sheaves becomes an isomorphism
at a point lying in both opens or in neither. This is checked using
the skyscraper adjunction. It is the local comparison needed to
contract a covering Čech resolution.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

namespace CycleQ2FreeOpenStalk

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat
open CycleQ2InjectiveCech (AbSheaf freeOpen freeOpenMap freeOpenSections freeOpenSections_naturality)

variable {X : TopCat.{0}} (x : X)

abbrev St := TopCat.Sheaf.forget AddCommGrpCat.{0} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x

variable [∀ U : Opens X, Decidable (x ∈ U)]

private theorem skyscraper_restrict_injective (A : AddCommGrpCat.{0}) {U V : Opens X}
    (h : U ≤ V) (hx : x ∈ U) :
    Function.Injective (((skyscraperSheaf x A).obj).map (homOfLE h).op) := by
  have e : IsIso (((skyscraperSheaf x A).obj).map (homOfLE h).op) := by
    change IsIso ((skyscraperPresheaf x A).map (homOfLE h).op)
    erw [skyscraperPresheaf_map, dite_eq_left hx]
    have heq : (skyscraperPresheaf x A).obj (op V) =
        (skyscraperPresheaf x A).obj (op U) := by
      simp only [skyscraperPresheaf_obj, ite_eq_left hx, ite_eq_left (h hx)]
    exact (eqToIso heq).isIso_hom
  exact (ConcreteCategory.bijective_of_isIso _).1

/-- The map of generators to a larger open is an isomorphism at all
points where the two opens have the same membership. -/
theorem map_isIso {U V : Opens X} (h : U ≤ V) (hx : x ∈ U ↔ x ∈ V) :
    IsIso ((St x).map (freeOpenMap h)) := by
  let S := St x
  let J := stalkSkyscraperSheafAdjunction (C := AddCommGrpCat.{0}) x
  haveI : PreservesFiniteLimits S :=
    TopCat.Sheaf.instPreservesFiniteLimitsCompPresheafForgetStalkFunctor x
  have : Mono (freeOpenMap h) := CycleQ2InjectiveCech.freeOpenMap_mono h
  haveI : S.PreservesMonomorphisms := by infer_instance
  haveI : Mono (S.map (freeOpenMap h)) := Functor.map_mono S (freeOpenMap h)
  haveI : Epi (S.map (freeOpenMap h)) := by
    constructor
    intro A p q hpq
    apply (J.homEquiv (freeOpen V) A).injective
    let F := skyscraperSheaf x A
    apply (freeOpenSections F V).injective
    by_cases hxU : x ∈ U
    · apply skyscraper_restrict_injective x A h hxU
      change CycleQ2GeometricSheafLocalIso.res F h (freeOpenSections F V ((J.homEquiv (freeOpen V) A) p)) =
        CycleQ2GeometricSheafLocalIso.res F h (freeOpenSections F V ((J.homEquiv (freeOpen V) A) q))
      erw [← freeOpenSections_naturality, ← freeOpenSections_naturality,
        ← J.homEquiv_naturality_left, ← J.homEquiv_naturality_left, hpq]
    · have hV : x ∉ V := fun hV => hxU (hx.mpr hV)
      let e := isTerminalSkyscraperSheafObjObjOfNotMem (p₀ := x) (A := A) (U := op V) hV
      exact (AddCommGrpCat.isZero_iff_subsingleton.mp e.isZero).elim _ _
  exact isIso_of_mono_of_epi (S.map (freeOpenMap h))

/-- Intersecting with a neighborhood of the point does not change
the free-open sheaf's stalk. -/
theorem intersection_isIso (U V : Opens X) (hx : x ∈ V) :
    IsIso ((St x).map (freeOpenMap (show U ⊓ V ≤ U from inf_le_left))) :=
  map_isIso x inf_le_left ⟨fun h => h.1, fun h => ⟨h,hx⟩⟩

end CycleQ2FreeOpenStalk

#print axioms CycleQ2FreeOpenStalk.intersection_isIso

end

noncomputable section

/-!
# The free-open diagram at a point

At a point outside an open, its free sheaf has zero stalk. At a point
in the open, the map to the free sheaf on the whole space is an
isomorphism. These are the two cases of the stalkwise Čech diagram.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

namespace CycleQ2FreeOpenAtPoint

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat
open CycleQ2InjectiveCech (AbSheaf freeOpen freeOpenMap freeOpenSections)
open CycleQ2FreeOpenStalk (St map_isIso)
open CycleQ2MayerVietorisRestriction (freeOpenSheaf)

variable {X : TopCat.{0}} (x : X)

abbrev functorAt : Opens X ⥤ AddCommGrpCat.{0} := freeOpenSheaf ⋙ St x
abbrev whole : AddCommGrpCat.{0} := (functorAt x).obj ⊤

theorem zero_outside {U : Opens X} (hx : x ∉ U) : IsZero ((functorAt x).obj U) := by
  classical
  let E := (functorAt x).obj U
  let F := skyscraperSheaf x E
  let J := stalkSkyscraperSheafAdjunction (C := AddCommGrpCat.{0}) x
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (J.homEquiv (freeOpen U) E).injective
  apply (freeOpenSections F U).injective
  exact (AddCommGrpCat.isZero_iff_subsingleton.mp
    (isTerminalSkyscraperSheafObjObjOfNotMem (p₀ := x) (A := E) (U := op U) hx).isZero).elim _ _

def intoWhole (U : Opens X) : (functorAt x).obj U ⟶ whole x :=
  (functorAt x).map (homOfLE le_top)

theorem inside_iso {U : Opens X} (hU : x ∈ U) : IsIso (intoWhole x U) := by
  classical
  change IsIso ((St x).map (freeOpenMap (show U ≤ ⊤ from le_top)))
  exact map_isIso x le_top ⟨fun _ => trivial,fun _ => hU⟩

@[reassoc]
theorem restrict_intoWhole {U V : Opens X} (h : U ≤ V) :
    (functorAt x).map (homOfLE h) ≫ intoWhole x V = intoWhole x U := by
  erw [intoWhole,intoWhole,← Functor.map_comp]
  exact congrArg (functorAt x).map (Subsingleton.elim _ _)

end CycleQ2FreeOpenAtPoint

#print axioms CycleQ2FreeOpenAtPoint.zero_outside
#print axioms CycleQ2FreeOpenAtPoint.inside_iso

end

noncomputable section

/-!
# The Čech diagram at a point

The formal coproduct at a point retains precisely the opens
containing the point. Finite intersections commute with this
operation. The resulting augmented Čech object is split by
any original member of the cover containing the point.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

namespace CycleQ2CechPointDiagram

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Simplicial
open CategoryTheory.Limits.FormalCoproduct

abbrev One := Discrete PUnit.{1}

abbrev one : One := ⟨PUnit.unit⟩

def oneTerminal : IsTerminal one :=
  IsTerminal.ofUniqueHom (fun A => eqToHom (Subsingleton.elim A one))
    (fun _ _ => Subsingleton.elim _ _)

variable {X : TopCat.{0}} (x : X)

abbrev pointIndices (U : FormalCoproduct.{0} (Opens X)) := {i : U.I // x ∈ U.obj i}

def pointFiber : FormalCoproduct.{0} (Opens X) ⥤ FormalCoproduct.{0} One where
  obj U := ⟨pointIndices x U,fun _ => one⟩
  map f := {
    f i := ⟨f.f i.1,(f.φ i.1).le i.2⟩
    φ _ := 𝟙 one }
  map_id _ := by rfl
  map_comp _ _ := by
    apply FormalCoproduct.hom_ext
    case h₁ => rfl
    case h₂ => intro i; exact Subsingleton.elim _ _

theorem mem_product {α : Type} [Finite α] (U : α → Opens X) :
    x ∈ (∏ᶜ U : Opens X) ↔ ∀ i, x ∈ U i := by
  have e : (∏ᶜ U : Opens X) = ⨅ i, U i :=
    le_antisymm (le_iInf fun i => (Pi.π U i).le)
      (Pi.lift (fun i => homOfLE (iInf_le U i))).le
  erw [e]
  change x ∈ (((⨅ i, U i) : Opens X) : Set X) ↔ _
  erw [Opens.coe_iInf,Set.mem_iInter]
  rfl

variable (U : FormalCoproduct.{0} (Opens X))

def powerIndices {α : Type} [Finite α] :
    pointIndices x (U.power α) ≃ (α → pointIndices x U) where
  toFun i a := ⟨i.1 a,(mem_product x (U.obj ∘ i.1)).mp i.2 a⟩
  invFun j := ⟨fun a => (j a).1,(mem_product x (fun a => U.obj (j a).1)).mpr (fun a => (j a).2)⟩
  left_inv i := Subtype.ext (funext (fun _ => rfl))
  right_inv j := funext fun _ => Subtype.ext rfl

def fiberPowerIso (α : Type) [Finite α] :
    (pointFiber x).obj (U.power α) ≅ ((pointFiber x).obj U).power α :=
  FormalCoproduct.isoOfComponents (powerIndices x U) (fun _ =>
    eqToIso (Subsingleton.elim _ _))

def cechIso : U.cech ⋙ pointFiber x ≅ ((pointFiber x).obj U).cech :=
  NatIso.ofComponents (fun n => fiberPowerIso x U (ToType n.unop)) (fun f => by
    apply FormalCoproduct.hom_ext
    case h₁ => rfl
    case h₂ => intro i; exact Subsingleton.elim _ _)

abbrev original := U.cech.augmentOfIsTerminal (isTerminalIncl _ (isTerminalTop (α := Opens X)))

abbrev augmentedFiber :=
  (((SimplicialObject.Augmented.whiskering _ _).obj (pointFiber x)).obj (original U))

abbrev augmentedCech :=
  ((pointFiber x).obj U).cech.augmentOfIsTerminal (isTerminalIncl _ oneTerminal)

private def terminalIso :
    (pointFiber x).obj ((incl (Opens X)).obj ⊤) ≅ (incl One).obj one :=
  FormalCoproduct.isoOfComponents
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨PUnit.unit,trivial⟩
      left_inv := fun i => Subtype.ext (show (PUnit.unit : PUnit) = (i.1 : PUnit) from Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
    (fun _ => Iso.refl one)

def augmentedIso : augmentedFiber x U ≅ augmentedCech x U :=
  Comma.isoMk (cechIso x U) (terminalIso x) (by
    ext n : 1
    apply (isTerminalIncl _ oneTerminal).hom_ext)

def extraDegeneracy (i : U.I) (hi : x ∈ U.obj i) :
    (augmentedFiber x U).ExtraDegeneracy :=
  SimplicialObject.Augmented.ExtraDegeneracy.ofIso (augmentedIso x U).symm
    (((pointFiber x).obj U).extraDegeneracyCech oneTerminal
      (i₀ := ⟨i,hi⟩) (𝟙 one))

end CycleQ2CechPointDiagram

#print axioms CycleQ2CechPointDiagram.extraDegeneracy

end

noncomputable section

/-!
# Comparing the actual stalkwise free-open Čech diagram

The stalk preserves the sums of free-open sheaves. Summands from
opens missing the point vanish. The other summands are identified
with the free-open stalk of the whole space by the actual
canonical maps. This comparison is natural in the formal diagram.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

namespace CycleQ2CechStalkEvaluation

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2FreeOpenStalk (St)
open CycleQ2FreeOpenAtPoint
open CycleQ2MayerVietorisRestriction (freeOpenSheaf)
open CycleQ2CechPointDiagram (One pointIndices pointFiber)
open CategoryTheory.Limits.FormalCoproduct

variable {X : TopCat.{0}} (x : X)

noncomputable local instance groupColimits : HasCoproducts.{0} AddCommGrpCat.{0} := fun J =>
  AddCommGrpCat.hasColimitsOfShape (J := Discrete J)
noncomputable local instance sheafColimits (X : TopCat.{0}) : HasCoproducts.{0} (AbSheaf X) := fun J => by
  letI : HasColimitsOfShape (Discrete J) AddCommGrpCat.{0} := groupColimits J
  letI : HasColimitsOfShape (Discrete J) ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0}) :=
    CategoryTheory.Limits.functorCategoryHasColimitsOfShape
  exact hasColimitsOfShape_of_reflective (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})

local instance sheafDiagramHasColimit {X : TopCat.{0}} {I : Type} (G : I → AbSheaf X) :
    HasColimit (Discrete.functor G) := (sheafColimits X I).has_colimit _

abbrev construct : FormalCoproduct.{0} (Opens X) ⥤ AbSheaf X :=
  (eval (Opens X) (AbSheaf X)).obj freeOpenSheaf

abbrev atStalk :=
  (eval (Opens X) AddCommGrpCat.{0}).obj (functorAt x)

abbrev constantFiber : FormalCoproduct.{0} One ⥤ AddCommGrpCat.{0} :=
  (eval One AddCommGrpCat.{0}).obj ((Functor.const One).obj (whole x))

abbrev filtered := pointFiber x ⋙ constantFiber x

variable (U : FormalCoproduct.{0} (Opens X))

private def toFiber : (atStalk x).obj U ⟶ (filtered x).obj U := by
  classical
  exact Sigma.desc fun i => if hi : x ∈ U.obj i then
    intoWhole x (U.obj i) ≫ Sigma.ι (fun _ : pointIndices x U => whole x) ⟨i,hi⟩
    else 0

private def fromFiber : (filtered x).obj U ⟶ (atStalk x).obj U :=
  Sigma.desc fun i : pointIndices x U =>
    letI := inside_iso x i.2
    inv (intoWhole x (U.obj i.1)) ≫ Sigma.ι ((functorAt x).obj ∘ U.obj) i.1

private theorem toFiber_mem (i : U.I) (hi : x ∈ U.obj i) :
    Sigma.ι ((functorAt x).obj ∘ U.obj) i ≫ toFiber x U =
      intoWhole x (U.obj i) ≫ Sigma.ι (fun _ : pointIndices x U => whole x) ⟨i,hi⟩ := by
  classical
  erw [toFiber,Sigma.ι_comp_desc,dite_eq_left hi]
  rfl

private theorem toFiber_not_mem (i : U.I) (hi : x ∉ U.obj i) :
    Sigma.ι ((functorAt x).obj ∘ U.obj) i ≫ toFiber x U = 0 := by
  classical
  erw [toFiber,Sigma.ι_desc,dif_neg hi]

private theorem fromFiber_apply (i : pointIndices x U) :
    letI := inside_iso x i.2
    Sigma.ι (fun _ : pointIndices x U => whole x) i ≫ fromFiber x U =
      inv (intoWhole x (U.obj i.1)) ≫ Sigma.ι ((functorAt x).obj ∘ U.obj) i.1 :=
  Sigma.ι_desc _ _

private def pointIsoApp : (atStalk x).obj U ≅ (filtered x).obj U where
  hom := toFiber x U
  inv := fromFiber x U
  hom_inv_id := by
    apply Sigma.hom_ext
    intro i
    change Sigma.ι ((functorAt x).obj ∘ U.obj) i ≫ toFiber x U ≫ fromFiber x U =
      Sigma.ι ((functorAt x).obj ∘ U.obj) i ≫ 𝟙 _
    by_cases h : x ∈ U.obj i
    · letI := inside_iso x h
      erw [← Category.assoc,toFiber_mem x U i h,Category.assoc,fromFiber_apply,
        IsIso.hom_inv_id_assoc,Category.comp_id]
    · erw [← Category.assoc,toFiber_not_mem x U i h,zero_comp]
      exact (zero_outside x h).eq_of_src _ _
  inv_hom_id := by
    apply Sigma.hom_ext
    intro i
    letI := inside_iso x i.2
    change Sigma.ι (fun _ : pointIndices x U => whole x) i ≫ fromFiber x U ≫ toFiber x U =
      Sigma.ι (fun _ : pointIndices x U => whole x) i ≫ 𝟙 _
    erw [← Category.assoc,fromFiber_apply,Category.assoc,toFiber_mem x U i.1 i.2,
      IsIso.inv_hom_id_assoc,Category.comp_id]
    rfl

def pointIso : atStalk x ≅ filtered x :=
  NatIso.ofComponents (pointIsoApp x) (fun {U V} f => by
    apply Sigma.hom_ext
    intro i
    change Sigma.ι ((functorAt x).obj ∘ U.obj) i ≫ (atStalk x).map f ≫ toFiber x V =
      Sigma.ι ((functorAt x).obj ∘ U.obj) i ≫ toFiber x U ≫ (filtered x).map f
    by_cases h : x ∈ U.obj i
    · have hv : x ∈ V.obj (f.f i) := (f.φ i).le h
      erw [← Category.assoc,← Category.assoc]
      change (Sigma.ι ((functorAt x).obj ∘ U.obj) i ≫
        Sigma.desc (fun a => (functorAt x).map (f.φ a) ≫
          Sigma.ι ((functorAt x).obj ∘ V.obj) (f.f a))) ≫ toFiber x V = _
      erw [Sigma.ι_desc,Category.assoc,toFiber_mem x V (f.f i) hv,toFiber_mem x U i h]
      change (functorAt x).map (f.φ i) ≫ intoWhole x (V.obj (f.f i)) ≫
          Sigma.ι (fun _ : pointIndices x V => whole x) ⟨f.f i,hv⟩ =
        (intoWhole x (U.obj i) ≫ Sigma.ι (fun _ : pointIndices x U => whole x) ⟨i,h⟩) ≫
          Sigma.desc (fun a : pointIndices x U =>
            𝟙 (whole x) ≫ Sigma.ι (fun _ : pointIndices x V => whole x) ⟨f.f a.1,(f.φ a.1).le a.2⟩)
      have hm : (functorAt x).map (f.φ i) ≫ intoWhole x (V.obj (f.f i)) =
          intoWhole x (U.obj i) := by
        have he : f.φ i = homOfLE (f.φ i).le := Subsingleton.elim _ _
        erw [he]
        exact restrict_intoWhole x (f.φ i).le
      erw [← Category.assoc,hm,Category.assoc,Sigma.ι_desc,Category.id_comp]
    · exact (zero_outside x h).eq_of_src _ _)

local instance : (St x).IsLeftAdjoint := by
  classical
  exact (stalkSkyscraperSheafAdjunction (C := AddCommGrpCat.{0}) x).isLeftAdjoint

private def evalStalkIsoApp : (atStalk x).obj U ≅ (construct (X := X) ⋙ St x).obj U := by
  let G : U.I → AbSheaf X := freeOpenSheaf.obj ∘ U.obj
  letI : HasColimit (Discrete.functor G) := (sheafColimits X U.I).has_colimit _
  exact (PreservesCoproduct.iso (St x) G).symm

def evalStalkIso : atStalk x ≅ construct (X := X) ⋙ St x :=
  NatIso.ofComponents (evalStalkIsoApp x) (fun {U V} f => by
    let G : U.I → AbSheaf X := freeOpenSheaf.obj ∘ U.obj
    let H : V.I → AbSheaf X := freeOpenSheaf.obj ∘ V.obj
    let K : AbSheaf X ⥤ AddCommGrpCat.{0} := St x
    let a (i : U.I) : G i ⟶ H (f.f i) := freeOpenSheaf.map (f.φ i)
    letI : HasColimit (Discrete.functor G) := (sheafColimits X U.I).has_colimit _
    letI : HasColimit (Discrete.functor H) := (sheafColimits X V.I).has_colimit _
    apply Sigma.hom_ext
    intro i
    change Sigma.ι (K.obj ∘ G) i ≫
        (Sigma.desc fun b => K.map (a b) ≫ Sigma.ι (K.obj ∘ H) (f.f b)) ≫ sigmaComparison K H =
      Sigma.ι (K.obj ∘ G) i ≫ sigmaComparison K G ≫
        K.map (Sigma.desc fun b => a b ≫ Sigma.ι H (f.f b))
    have hH : Sigma.ι (K.obj ∘ H) (f.f i) ≫ sigmaComparison K H = K.map (Sigma.ι H (f.f i)) :=
      ι_comp_sigmaComparison K H (f.f i)
    have hG : Sigma.ι (K.obj ∘ G) i ≫ sigmaComparison K G = K.map (Sigma.ι G i) :=
      ι_comp_sigmaComparison K G i
    calc
      _ = K.map (a i) ≫ K.map (Sigma.ι H (f.f i)) := by
        erw [← Category.assoc,Sigma.ι_desc,Category.assoc,hH]
      _ = _ := by
        erw [← Category.assoc,hG,← K.map_comp,← K.map_comp,Sigma.ι_desc])

/-- The literal sheaf stalkwise complex has the same diagram as the
actual cover membership complex. -/
def comparison : construct (X := X) ⋙ St x ≅ filtered x :=
  (evalStalkIso x).symm ≪≫ pointIso x

end CycleQ2CechStalkEvaluation

#print axioms CycleQ2CechStalkEvaluation.comparison

end

noncomputable section

/-!
# Stalks detect quasi-isomorphisms of abelian sheaf complexes

The exact stalk functor commutes with homology. The stalk criterion
for sheaf isomorphisms therefore detects quasi-isomorphisms degree
by degree, with no boundedness hypothesis.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

namespace CycleQ2StalkwiseQuasiIso

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2FreeOpenStalk (St)

variable {X : TopCat.{0}}

theorem short_quasiIso_iff {A B : ShortComplex (AbSheaf X)} (f : A ⟶ B) :
    ShortComplex.QuasiIso f ↔ ∀ x : X, ShortComplex.QuasiIso ((St x).mapShortComplex.map f) := by
  constructor
  · intro h x
    letI := h
    exact inferInstance
  · intro h
    erw [ShortComplex.quasiIso_iff,TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
    intro x
    let S := St x
    have e := (((Functor.mapArrowFunctor _ _).mapIso
      (ShortComplex.homologyFunctorIso S))).app (Arrow.mk f)
    exact ((MorphismProperty.isomorphisms AddCommGrpCat.{0}).arrow_mk_iso_iff e).1
      ((ShortComplex.quasiIso_iff _).1 (h x))

variable {ι : Type} {c : ComplexShape ι} {A B : HomologicalComplex (AbSheaf X) c}

theorem quasiIso_iff (f : A ⟶ B) :
    QuasiIso f ↔ ∀ x : X, QuasiIso (((St x).mapHomologicalComplex c).map f) := by
  constructor
  · intro h x
    letI := h
    exact inferInstance
  · intro h
    apply (_root_.quasiIso_iff f).mpr
    intro i
    erw [_root_.quasiIsoAt_iff,short_quasiIso_iff]
    intro x
    letI := h x
    exact (_root_.quasiIsoAt_iff _ _).mp
      (inferInstance : QuasiIsoAt (((St x).mapHomologicalComplex c).map f) i)

end CycleQ2StalkwiseQuasiIso

#print axioms CycleQ2StalkwiseQuasiIso.quasiIso_iff

end

noncomputable section

/-!
# The actual free-open Čech resolution

The alternating face complex of the original free-open sheaves
augments to the free sheaf on the entire space. At each stalk
a cover member through that point provides an extra degeneracy,
so the augmentation is a quasi-isomorphism in every degree.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

namespace CycleQ2CechFreeOpenResolution

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat
open AlgebraicTopology Simplicial
open CategoryTheory.Limits.FormalCoproduct
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2FreeOpenStalk (St)
open CycleQ2CechStalkEvaluation (construct filtered constantFiber)
open CycleQ2CechPointDiagram (original augmentedFiber)
open SimplicialObject.Augmented

variable {X : TopCat.{0}}
  (U : FormalCoproduct.{0} (Opens X))

abbrev augmented :=
  (((whiskering _ _).obj (construct (X := X))).obj (original U))

abbrev chains := AlternatingFaceMapComplex.obj (augmented U).left

abbrev augmentation :=
  AlternatingFaceMapComplex.ε.app (augmented U)

variable (x : X)

private abbrev allStalk :=
  (((whiskering _ _).obj (St x)).obj (augmented U))

private abbrev allFiltered :=
  (((whiskering _ _).obj (constantFiber x)).obj (augmentedFiber x U))

private def diagramIso : allStalk U x ≅ allFiltered U x :=
  (((whiskering _ _).mapIso (CycleQ2CechStalkEvaluation.comparison x)).app (original U))

private theorem stalk_augmentation_quasiIso (i : U.I) (hi : x ∈ U.obj i) :
    QuasiIso (AlternatingFaceMapComplex.ε.app (allStalk U x)) := by
  let ed := (CycleQ2CechPointDiagram.extraDegeneracy x U i hi).map (constantFiber x)
  let ed' := ExtraDegeneracy.ofIso (diagramIso U x).symm ed
  change QuasiIso ed'.homotopyEquiv.hom
  infer_instance

private def mappedChainsIso :
    ((St x).mapHomologicalComplex (ComplexShape.down ℕ)).obj (chains U) ≅
      AlternatingFaceMapComplex.obj (allStalk U x).left :=
  eqToIso (congrArg (fun F => F.obj (augmented U).left)
    (map_alternatingFaceMapComplex (St x)))

private def mappedSingleIso :
    ((St x).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      ((ChainComplex.single₀ (AbSheaf X)).obj (augmented U).right) ≅
      (ChainComplex.single₀ AddCommGrpCat.{0}).obj (allStalk U x).right :=
  (HomologicalComplex.singleMapHomologicalComplex (St x) (ComplexShape.down ℕ) 0).app
    (augmented U).right

private theorem mapped_augmentation :
    ((St x).mapHomologicalComplex (ComplexShape.down ℕ)).map (augmentation U) ≫
        (mappedSingleIso U x).hom =
      (mappedChainsIso U x).hom ≫ AlternatingFaceMapComplex.ε.app (allStalk U x) := by
  apply HomologicalComplex.to_single_hom_ext
  change (St x).map ((augmented U).hom.app (op ⦋0⦌)) ≫
      ((HomologicalComplex.singleMapHomologicalComplex (St x) (ComplexShape.down ℕ) 0).hom.app
        (augmented U).right).f 0 =
    (mappedChainsIso U x).hom.f 0 ≫ (allStalk U x).hom.app (op ⦋0⦌)
  erw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  dsimp only [mappedChainsIso, eqToIso]
  erw [HomologicalComplex.eqToHom_f]
  dsimp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    eqToIso]
  change (St x).map ((augmented U).hom.app (op ⦋0⦌)) ≫
      ((St x).map (𝟙 (augmented U).right) ≫ 𝟙 _) =
    𝟙 _ ≫ (St x).map ((augmented U).hom.app (op ⦋0⦌))
  simp only [Category.comp_id, Category.id_comp]
  erw [(St x).map_id (augmented U).right, Category.comp_id]

/-- The original free-open augmented complex is a resolution. -/
theorem augmentation_quasiIso (hcover : (⨆ i, U.obj i) = ⊤) : QuasiIso (augmentation U) := by
  apply (CycleQ2StalkwiseQuasiIso.quasiIso_iff (augmentation U)).2
  intro x
  have hv : x ∈ (⨆ i, U.obj i) := by rw [hcover]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hv
  let e : Arrow.mk (((St x).mapHomologicalComplex (ComplexShape.down ℕ)).map (augmentation U)) ≅
      Arrow.mk (AlternatingFaceMapComplex.ε.app (allStalk U x)) :=
    Arrow.isoMk (mappedChainsIso U x) (mappedSingleIso U x) (mapped_augmentation U x).symm
  exact (quasiIso_iff_of_arrow_mk_iso _ _ e).2 (stalk_augmentation_quasiIso U x i hi)

end CycleQ2CechFreeOpenResolution

#print axioms CycleQ2CechFreeOpenResolution.augmentation_quasiIso

end
