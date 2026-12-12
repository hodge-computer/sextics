import HodgeComputer.Constructions.CechDeRham.RegularImmersionCharts
import Proposal.IncidenceAtlasTransition
import Proposal.GeometricFilteredCup

/-!
# Extending differential forms across a differential chart of codimension two

On an affine chart cut out by a pair of differential coordinates, a form on
each of the two principal opens agreeing on the overlap extends uniquely to
the whole chart. We use the first two exactness statements for the augmented
Čech row of localizations. This works for each form degree separately.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {U : X.Opens}
    (hU : IsAffineOpen U) (t : Fin 2 → Sec sX U)

def piece (i : Fin 2) : X.Opens := X.basicOpen (secToΓ sX U (t i))

theorem piece_le (i : Fin 2) : piece sX t i ≤ U := X.basicOpen_le _

namespace Hartogs

def region (S : Finset (Fin 2)) : X.Opens := X.basicOpen (secToΓ sX U (prodSub t S))

theorem region_le (S : Finset (Fin 2)) : region sX t S ≤ U := X.basicOpen_le _

theorem region_le_piece {S : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ S) :
    region sX t S ≤ piece sX t i := by
  unfold region
  rw [basicOpen_prodSub sX t S ⟨i, hi⟩]
  exact Finset.inf_le hi

theorem region_single (α : Fin 1 ↪o Fin 2) :
    region sX t (ordFinset α) = piece sX t (α 0) := by
  have he : ordFinset α = {α 0} := by
    ext i
    simp [ordFinset]
  unfold region piece
  rw [he, prodSub_eq, Finset.prod_singleton]

theorem region_face (α : Fin 2 ↪o Fin 2) (i : Fin 2) :
    region sX t (ordFinset α) ≤ region sX t (ordFinset (ordFace i α)) := by
  rw [region_single]
  exact region_le_piece _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- The localization model of a region, including compatibility of its
algebra map with the restriction of regular functions. -/
def chart (S : Finset (Fin 2)) :
    {e : LocSub (Sec sX U) t S ≃ₐ[K] Sec sX (region sX t S) //
      ∀ a, e (algebraMap (Sec sX U) _ a) = secRes sX (region_le sX t S) a} := by
  let f := secRes sX (region_le sX t S)
  letI := f.toRingHom.toAlgebra
  haveI : IsLocalization.Away (prodSub t S) (Sec sX (region sX t S)) :=
    isLocalization_of_algebraMap_eq_local (Submonoid.powers (prodSub t S))
      (X.presheaf.map (homOfLE (region_le sX t S)).op).hom.toAlgebra
      f.toRingHom.toAlgebra (fun _ ↦ rfl) (hU.isLocalization_basicOpen _)
  let e := IsLocalization.algEquiv (Submonoid.powers (prodSub t S))
    (LocSub (Sec sX U) t S) (Sec sX (region sX t S))
  refine ⟨{ toRingEquiv := e.toRingEquiv, commutes' := ?_ }, e.commutes⟩
  intro k
  rw [IsScalarTower.algebraMap_apply K (Sec sX U) (LocSub (Sec sX U) t S)]
  exact (e.commutes _).trans (f.commutes k)

variable {S T : Finset (Fin 2)} (h : S ⊆ T) (hle : region sX t T ≤ region sX t S)

theorem chart_res :
    (chart sX hU t T).val.toAlgHom.comp (locSubMapK (K := K) t h) =
      (secRes sX hle).comp (chart sX hU t S).val.toAlgHom := by
  apply AlgHom.ext
  intro z
  suffices he : ((chart sX hU t T).val.toAlgHom.toRingHom.comp
      (locSubMapK (K := K) t h).toRingHom) =
      (secRes sX hle).toRingHom.comp (chart sX hU t S).val.toAlgHom.toRingHom from
    DFunLike.congr_fun he z
  apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t S))
  ext a
  change (chart sX hU t T).val (locSubMap t h (algebraMap (Sec sX U) _ a)) =
    secRes sX hle ((chart sX hU t S).val (algebraMap (Sec sX U) _ a))
  rw [locSubMap_algebraMap, (chart sX hU t T).property, (chart sX hU t S).property]
  exact (AlgHom.congr_fun (secRes_comp sX _ _) _).symm

variable (p : ℕ)

def translate (S : Finset (Fin 2)) :
    deRhamModule K (LocSub (Sec sX U) t S) p ≃ₗ[K] deRhamSec sX (region sX t S) p :=
  LinearEquiv.ofLinearMap (deRhamMap (chart sX hU t S).val.toAlgHom p)
    (deRhamMap (chart sX hU t S).val.symm.toAlgHom p)
    (LinearMap.ext (deRhamMap_algEquiv_apply_symm _ p))
    (LinearMap.ext (deRhamMap_algEquiv_symm_apply _ p))

theorem translate_res (x : deRhamModule K (LocSub (Sec sX U) t S) p) :
    translate sX hU t p T (deRhamMap (locSubMapK (K := K) t h) p x) =
      deRhamSecRes sX hle p (translate sX hU t p S x) := by
  change deRhamMap (chart sX hU t T).val.toAlgHom p _ =
    deRhamMap (secRes sX hle) p (deRhamMap (chart sX hU t S).val.toAlgHom p x)
  rw [← deRhamMap_comp_apply, chart_res sX hU t h hle, deRhamMap_comp_apply]

def augmentation (x : deRhamSec sX U p) : algCechDeRhamObj K t p 0 :=
  fun α ↦ deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p x

theorem augmentation_bijective : Function.Bijective (augmentation sX t p) := by
  constructor
  · intro x y hxy
    have h0 := congrFun hxy (ordEmpty 2)
    exact (Function.LeftInverse.injective
      (deRhamMap_algEquiv_symm_apply (locEmptyEquivK (K := K) t (ordEmpty 2)) p)) h0
  · intro g
    refine ⟨deRhamMap (locEmptyEquivK (K := K) t (ordEmpty 2)).symm.toAlgHom p
      (g (ordEmpty 2)), ?_⟩
    funext α
    rw [ordEmpty_unique α]
    exact deRhamMap_algEquiv_apply_symm _ _ _

theorem augmentation_d (x : deRhamSec sX U p) (α : Fin 1 ↪o Fin 2) :
    translate sX hU t p (ordFinset α)
      (algCechDeRhamDV (K := K) t p 0 (augmentation sX t p x) α) =
      deRhamSecRes sX (region_le sX t (ordFinset α)) p x := by
  let d := ordFinset_ordFace_subset 0 α
  have he : ((chart sX hU t (ordFinset α)).val.toAlgHom.comp
      (locSubMapK (K := K) t d)).comp (locEmptyEquivK (K := K) t (ordFace 0 α)).toAlgHom =
        secRes sX (region_le sX t (ordFinset α)) := by
    ext a
    change (chart sX hU t (ordFinset α)).val
      (locSubMap t d (algebraMap (Sec sX U) _ a)) = _
    rw [locSubMap_algebraMap, (chart sX hU t (ordFinset α)).property]
  change deRhamMap (chart sX hU t (ordFinset α)).val.toAlgHom p
    (∑ i : Fin 1, (-1 : ℤ)^i.val • deRhamMap
      (locSubMapK (K := K) t (ordFinset_ordFace_subset i α)) p
      (deRhamMap (locEmptyEquivK (K := K) t (ordFace i α)).toAlgHom p x)) = _
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul, ← deRhamMap_comp_apply,
    ← deRhamMap_comp_apply, he]

variable (w : ∀ i, deRhamSec sX (piece sX t i) p)

def localForms : algCechDeRhamObj K t p 1 :=
  fun α ↦ (translate sX hU t p (ordFinset α)).symm
    (deRhamSecRes sX (region_single sX t α).le p (w (α 0)))

theorem localForms_closed
    (hw : ∀ i j (O : X.Opens) (hi : O ≤ piece sX t i) (hj : O ≤ piece sX t j),
      deRhamSecRes sX hi p (w i) = deRhamSecRes sX hj p (w j)) :
    algCechDeRhamDV (K := K) t p 1 (localForms sX hU t p w) = 0 := by
  funext α
  apply (translate sX hU t p (ordFinset α)).injective
  change translate sX hU t p (ordFinset α)
    (∑ i : Fin 2, (-1 : ℤ)^i.val • deRhamMap
      (locSubMapK (K := K) t (ordFinset_ordFace_subset i α)) p
      (localForms sX hU t p w (ordFace i α))) = translate sX hU t p _ 0
  rw [Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, map_zero,
    translate_res sX hU t _ (region_face sX t α 0),
    translate_res sX hU t _ (region_face sX t α 1)]
  unfold localForms
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ = _
  rw [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero]
  exact hw _ _ _ _ _

theorem restrict_iff (x : deRhamSec sX U p) :
    (∀ i, deRhamSecRes sX (piece_le sX t i) p x = w i) ↔
      algCechDeRhamDV (K := K) t p 0 (augmentation sX t p x) = localForms sX hU t p w := by
  constructor
  · intro hx
    funext α
    apply (translate sX hU t p (ordFinset α)).injective
    rw [augmentation_d, localForms, LinearEquiv.apply_symm_apply, ← hx, deRhamSecRes_comp_apply]
  · intro he i
    let α := OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ i)
      (by intro a b hab; exact (hab.ne (Subsingleton.elim a b)).elim)
    have h := augmentation_d sX hU t p x α
    rw [he, localForms, LinearEquiv.apply_symm_apply] at h
    have h' := congrArg (deRhamSecRes sX (region_single sX t α).ge p) h.symm
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, deRhamSecRes_id] at h'
    exact h'

end Hartogs

open Hartogs

include hU in
/-- Hartogs extension for differential forms on an affine chart with
two permutably regular equations and free Kähler differentials. -/
theorem existsUnique_extension (hreg : IsPermRegular (Sec sX U) t)
    {ι : Type*} [LinearOrder ι] (b : Module.Basis ι (Sec sX U) (KaehlerDifferential K (Sec sX U)))
    (p : ℕ) (w : ∀ i, deRhamSec sX (piece sX t i) p)
    (hw : ∀ i j (O : X.Opens) (hi : O ≤ piece sX t i) (hj : O ≤ piece sX t j),
      deRhamSecRes sX hi p (w i) = deRhamSecRes sX hj p (w j)) :
    ∃! x : deRhamSec sX U p, ∀ i, deRhamSecRes sX (piece_le sX t i) p x = w i := by
  obtain ⟨g, hg⟩ := algCechDeRhamDV_exact_succ hreg b p 0 (by decide)
    (localForms sX hU t p w) (localForms_closed sX hU t p w hw)
  obtain ⟨x, rfl⟩ := (augmentation_bijective sX t p).2 g
  refine ⟨x, (restrict_iff sX hU t p w x).mpr hg, fun y hy ↦ ?_⟩
  apply (augmentation_bijective sX t p).1
  apply sub_eq_zero.mp
  apply algCechDeRhamDV_exact_zero hreg b (by decide)
  rw [map_sub, hg, (restrict_iff sX hU t p w y).mp hy, sub_self]

end CycleQ2IncidenceSupported
end

#print axioms CycleQ2IncidenceSupported.existsUnique_extension

/-!
## Extension on subdivisions of punctured affine charts

Gluing on an affine open and extending across the two coordinate equations
together give a unique regular extension of any matching family on a finite
affine cover of the punctured chart. The result applies to every affine
subopen of an atlas chart, including the charts in the complement.
-/

noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U : X.Opens} (hU : IsAffineOpen U)
    {m : ℕ} (V : Fin m → X.Opens) (hV : ∀ i, IsAffineOpen (V i)) (p : ℕ)

def Matches (w : ∀ i, deRhamSec sX (V i) p) : Prop :=
  ∀ i j (O : X.Opens) (hi : O ≤ V i) (hj : O ≤ V j),
    deRhamSecRes sX hi p (w i) = deRhamSecRes sX hj p (w j)

def Extends (h : ∀ i, V i ≤ U) : Prop :=
  ∀ w : ∀ i, deRhamSec sX (V i) p, Matches sX V p w →
    ∃! x : deRhamSec sX U p, ∀ i, deRhamSecRes sX (h i) p x = w i

include hU hV in
theorem affine_ext (hcov : ⨆ i, V i = U) (h : ∀ i, V i ≤ U) {x y : deRhamSec sX U p}
    (he : ∀ i, deRhamSecRes sX (h i) p x = deRhamSecRes sX (h i) p y) : x = y := by
  apply (cechAugExact_of_affine sX hU V hV hcov p).inj
  funext α
  have H := congrArg (deRhamSecRes sX (opensInter_le V α 0) p) (he (α 0))
  rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at H
  exact H

include hU hV in
theorem affine_extends (hcov : ⨆ i, V i = U) (h : ∀ i, V i ≤ U) : Extends sX V p h := by
  intro w hw
  let c : cechObj sX V p 0 := fun α ↦ deRhamSecRes sX (opensInter_le V α 0) p (w (α 0))
  have hc : cechDiff sX V p 0 c = 0 := by
    funext α
    change (∑ i : Fin 2, (-1 : ℤ)^i.val • deRhamSecRes sX (opensInter_le_face V α i) p
      (c (α ∘ i.succAbove))) = 0
    rw [Fin.sum_univ_two]
    unfold c
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
    change (1 : ℤ) • _ + (-1 : ℤ) • _ = _
    rw [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero]
    exact hw _ _ _ _ _
  obtain ⟨x, hx⟩ := (cechAugExact_of_affine sX hU V hV hcov p).exact0 c hc
  have he : ∀ i, deRhamSecRes sX (h i) p x = w i := by
    intro i
    let α : Fin 1 → Fin m := fun _ ↦ i
    have hi : V i ≤ opensInter V α := le_iInf fun _ ↦ le_rfl
    have h0 : deRhamSecRes sX (opensInter_le_of_le h α) p x =
        deRhamSecRes sX (opensInter_le V α 0) p (w i) := congrFun hx α
    have e := congrArg (deRhamSecRes sX hi p) h0
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, deRhamSecRes_id] at e
    exact e
  exact ⟨x, he, fun y hy ↦ affine_ext sX hU V hV p hcov h
    (fun i ↦ (hy i).trans (he i).symm)⟩

variable {n : ℕ} (A : Fin n → X.Opens) (hA : ∀ i, IsAffineOpen (A i))

omit [X.IsSeparated] in
private theorem cover_inter (O : X.Opens) (h : O ≤ ⨆ j, V j) :
    ⨆ j, O ⊓ V j = O := by
  ext x
  change x ∈ (⨆ j, O ⊓ V j) ↔ x ∈ O
  rw [Opens.mem_iSup]
  exact ⟨fun ⟨_, hx⟩ ↦ hx.1, fun hx ↦
    (Opens.mem_iSup.mp (h hx)).imp fun _ hy ↦ ⟨hx, hy⟩⟩

include hA hV in
/-- Transport the extension property along a change of affine cover of
the same open. -/
theorem extends_of_cover (h : ∀ i, V i ≤ U) (ha : ∀ i, A i ≤ U)
    (he : ⨆ i, A i = ⨆ j, V j)
    (hExt : Extends sX A p ha) : Extends sX V p h := by
  intro w hw
  have aux : ∀ i, ∃ z : deRhamSec sX (A i) p, ∀ j,
      deRhamSecRes sX (inf_le_left : A i ⊓ V j ≤ A i) p z =
      deRhamSecRes sX inf_le_right p (w j) := by
    intro i
    apply ExistsUnique.exists
    refine affine_extends sX (hA i) (fun j ↦ A i ⊓ V j) (fun j ↦ (hA i).inf (hV j)) p
      (cover_inter V (A i) ((le_iSup A i).trans he.le)) (fun _ ↦ inf_le_left)
      (fun j ↦ deRhamSecRes sX inf_le_right p (w j)) ?_
    intro j k O hj hk
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
    exact hw _ _ _ _ _
  choose z hz using aux
  have res (i j) (O : X.Opens) (hi : O ≤ A i) (hj : O ≤ V j) :
      deRhamSecRes sX hi p (z i) = deRhamSecRes sX hj p (w j) := by
    have e := congrArg (deRhamSecRes sX (le_inf hi hj) p) (hz i j)
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at e
    exact e
  have hmatch : Matches sX A p z := by
    intro i k O hi hk
    suffices H : deRhamSecRes sX (inf_le_left : A i ⊓ A k ≤ A i) p (z i) =
        deRhamSecRes sX inf_le_right p (z k) by
      have H' := congrArg (deRhamSecRes sX (le_inf hi hk) p) H
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at H'
      exact H'
    apply affine_ext sX ((hA i).inf (hA k)) (fun j ↦ (A i ⊓ A k) ⊓ V j)
      (fun j ↦ ((hA i).inf (hA k)).inf (hV j)) p
      (cover_inter V _ (inf_le_left.trans ((le_iSup A i).trans he.le))) (fun _ ↦ inf_le_left)
    intro j
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
    exact (res i j _ _ inf_le_right).trans (res k j _ _ inf_le_right).symm
  obtain ⟨x, hx, huniq⟩ := hExt z hmatch
  refine ⟨x, fun j ↦ ?_, fun y hy ↦ huniq y (fun i ↦ ?_)⟩
  · apply affine_ext sX (hV j) (fun i ↦ V j ⊓ A i) (fun i ↦ (hV j).inf (hA i)) p
      (cover_inter A _ ((le_iSup V j).trans he.ge)) (fun _ ↦ inf_le_left)
    intro i
    have e := res i j _ inf_le_right inf_le_left
    rw [← hx, deRhamSecRes_comp_apply] at e
    rw [deRhamSecRes_comp_apply]
    exact e
  · apply affine_ext sX (hA i) (fun j ↦ A i ⊓ V j) (fun j ↦ (hA i).inf (hV j)) p
      (cover_inter V _ ((le_iSup A i).trans he.le)) (fun _ ↦ inf_le_left)
    intro j
    rw [hz, ← hy, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

omit [X.IsSeparated] in
private theorem secPullback_identity {O : X.Opens} (h : U ≤ O) :
    secPullback (f := 𝟙 X) (Category.id_comp sX) (show U ≤ 𝟙 X ⁻¹ᵁ O from h) = secRes sX h := by
  ext a
  change (Scheme.Hom.appLE (𝟙 X) _ _ _).hom a = (X.presheaf.map _).hom a
  simp only [Scheme.Hom.appLE]
  change (𝟙 _ ≫ X.presheaf.map _).hom a = (X.presheaf.map _).hom a
  rw [Category.id_comp]
  rfl

variable [IsLocallyNoetherian X] [CharZero K] (I : X.IdealSheafData) (W : X.Opens)
    (hW : ∀ x : X, x ∈ W ↔ x ∉ I.support)

include hU hV hW in
/-- Any affine intersection below an atlas chart has the extension property
for forms of every degree, on every finite affine cover of its complement. -/
theorem atlas_extends {O : X.Opens} (hle : U ≤ O)
    (hO : O ≤ W ∨ Nonempty (DifferentialChart sX I 0 O))
    (hcov : ⨆ j, V j = W ⊓ U) (h : ∀ j, V j ≤ U) : Extends sX V p h := by
  rcases hO with hOW | hd
  · exact affine_extends sX hU V hV p (hcov.trans (inf_eq_right.mpr (hle.trans hOW))) h
  obtain ⟨d⟩ := hd
  let t := secRes sX hle ∘ d.generators
  have hpiece : ∀ i, piece sX t i = U ⊓ X.basicOpen (secToΓ sX O (d.generators i)) :=
    fun i ↦ Scheme.basicOpen_res X (secToΓ sX O (d.generators i)) (homOfLE hle).op
  have he : ⨆ i, piece sX t i = ⨆ j, V j := by
    simp_rw [hpiece]
    rw [← inf_iSup_eq, ← d.complement hW, hcov, inf_left_comm, inf_eq_left.mpr hle]
  obtain ⟨r, b, hb⟩ := d.coordinates
  obtain ⟨b', hb'⟩ := exists_differentialBasis_of_openPullback sX sX (𝟙 X) (Category.id_comp sX)
    hU d.isAffine (show U ≤ 𝟙 X ⁻¹ᵁ O from hle) b d.generators Sum.inl hb
  rw [secPullback_identity sX hle] at hb'
  let : IsNoetherianRing (Sec sX U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let : LinearOrder (Fin 2 ⊕ Fin r) :=
    LinearOrder.lift' (finSumFinEquiv (m := 2) (n := r)) finSumFinEquiv.injective
  exact extends_of_cover sX V hV p (piece sX t) (fun i ↦ hU.basicOpen _)
    h (piece_le sX t) he
    (existsUnique_extension sX hU t (isPermRegular_of_differentialBasis t b' hb') b' p)

end CycleQ2IncidenceSupported
end

#print axioms CycleQ2IncidenceSupported.atlas_extends

/-!
## The two ambient differentials of the mixed logarithmic edge

On an affine atlas intersection the mixed edge depends on the choice of
invertible equation in each chart. Both its exterior differential and
its Čech differential are independent of these choices. They extend
uniquely to regular forms on the entire intersection.
-/

noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {U : X.Opens}

section Edges

variable {t u v : Fin 2 → Sec sX U}
    (T : Transition K t u) (R : Transition K u v) (S : Transition K t v)
    {O P : X.Opens} {a b c a' b' c' : Fin 2}
    (ha : O ≤ piece sX t a) (hb : O ≤ piece sX u b) (hc : O ≤ piece sX v c)
    (ha' : O ≤ piece sX t a') (hb' : O ≤ piece sX u b') (hc' : O ≤ piece sX v c')

def inverseChoice : (Sec sX O)ˣ :=
  Units.map (secRes sX ha).toMonoidHom
    (show IsUnit (secRes sX (piece_le sX t a) (t a)) from
      X.toRingedSpace.isUnit_res_basicOpen (secToΓ sX U (t a))).unit

theorem inverseChoice_val (h : O ≤ U) :
    (inverseChoice sX ha : Sec sX O) = secRes sX h (t a) := by
  change secRes sX ha ((IsUnit.unit _ : (Sec sX (piece sX t a))ˣ) : Sec sX _) = _
  rw [IsUnit.unit_spec]
  exact AlgHom.congr_fun (secRes_comp sX _ _) _

theorem inverseChoice_res (h : P ≤ O) :
    Units.map (secRes sX h).toMonoidHom (inverseChoice sX ha) =
      inverseChoice sX (h.trans ha) := by
  apply Units.ext
  change secRes sX h (inverseChoice sX ha : Sec sX O) = _
  rw [inverseChoice_val sX ha (ha.trans (piece_le sX t a)),
    inverseChoice_val sX _ ((h.trans ha).trans (piece_le sX t a))]
  exact AlgHom.congr_fun (secRes_comp sX _ _) _

/-- The normalized two-form on a pair of principal pieces. -/
def mixedEdge : deRhamSec sX O 2 :=
  (T.map (secRes sX (ha.trans (piece_le sX t a)))).edge a b
    (inverseChoice sX ha) (inverseChoice sX hb)

theorem mixedEdge_res (h : P ≤ O) :
    deRhamSecRes sX h 2 (mixedEdge sX T ha hb) =
      mixedEdge sX T (h.trans ha) (h.trans hb) := by
  unfold mixedEdge deRhamSecRes
  rw [Transition.map_edge_comp, secRes_comp, inverseChoice_res, inverseChoice_res]

def logarithm : deRhamSec sX O 2 :=
  regularImmersionTheta (K := K) ![inverseChoice sX ha, inverseChoice sX ha']

theorem mixedEdge_diff :
    mixedEdge sX T ha' hb' - mixedEdge sX T ha hb =
      logarithm sX hb hb' - logarithm sX ha ha' := by
  let h := ha.trans (piece_le sX t a)
  exact (T.map (secRes sX h)).edge_diff ![a, a'] ![b, b']
    ![inverseChoice sX ha, inverseChoice sX ha'] ![inverseChoice sX hb, inverseChoice sX hb']
    (by intro i; fin_cases i
        · exact inverseChoice_val sX ha h
        · exact inverseChoice_val sX ha' h)
    (by intro i; fin_cases i
        · exact inverseChoice_val sX hb h
        · exact inverseChoice_val sX hb' h)

/-- The form in bidegree (3,1) over a double intersection. -/
def derivative : deRhamSec sX O 3 := deRhamDiff K _ 2 (mixedEdge sX T ha hb)

/-- The form in bidegree (2,2) over a triple intersection. -/
def defect : deRhamSec sX O 2 :=
  mixedEdge sX R hb hc - mixedEdge sX S ha hc + mixedEdge sX T ha hb

theorem derivative_res (h : P ≤ O) :
    deRhamSecRes sX h 3 (derivative sX T ha hb) =
      derivative sX T (h.trans ha) (h.trans hb) := by
  exact (deRhamMap_diff (secRes sX h) 2 _).trans
    (congrArg (deRhamDiff K _ 2) (mixedEdge_res sX T ha hb h))

theorem defect_res (h : P ≤ O) :
    deRhamSecRes sX h 2 (defect sX T R S ha hb hc) =
      defect sX T R S (h.trans ha) (h.trans hb) (h.trans hc) := by
  unfold defect
  rw [map_add, map_sub, mixedEdge_res, mixedEdge_res, mixedEdge_res]

theorem derivative_independent [CharZero K] :
    derivative sX T ha hb = derivative sX T ha' hb' := by
  unfold derivative
  apply sub_eq_zero.mp
  rw [← map_sub, mixedEdge_diff sX T ha' hb' ha hb, map_sub]
  unfold logarithm
  rw [regularImmersionTheta_closed, regularImmersionTheta_closed, sub_zero]

theorem defect_independent :
    defect sX T R S ha hb hc = defect sX T R S ha' hb' hc' := by
  have h₁ := mixedEdge_diff sX T ha hb ha' hb'
  have h₂ := mixedEdge_diff sX R hb hc hb' hc'
  have h₃ := mixedEdge_diff sX S ha hc ha' hc'
  unfold defect
  rw [sub_eq_iff_eq_add.mp h₁, sub_eq_iff_eq_add.mp h₂, sub_eq_iff_eq_add.mp h₃]
  abel

end Edges

section Extension

variable [X.IsSeparated] [IsLocallyNoetherian X] [CharZero K]
    (I : X.IdealSheafData) (W : X.Opens) (hW : ∀ x : X, x ∈ W ↔ x ∉ I.support)
    (hU : IsAffineOpen U) {D : X.Opens} (hle : U ≤ D)
    (hD : D ≤ W ∨ Nonempty (DifferentialChart sX I 0 D))

include hW hU hle hD in
private theorem extend_finite {ι : Type} [Fintype ι] (A : ι → X.Opens)
    (hA : ∀ i, IsAffineOpen (A i)) (hcov : ⨆ i, A i = W ⊓ U)
    (ha : ∀ i, A i ≤ U) (p : ℕ) (w : ∀ i, deRhamSec sX (A i) p)
    (hw : ∀ i j (O : X.Opens) (hi : O ≤ A i) (hj : O ≤ A j),
      deRhamSecRes sX hi p (w i) = deRhamSecRes sX hj p (w j)) :
    ∃! x : deRhamSec sX U p, ∀ i, deRhamSecRes sX (ha i) p x = w i := by
  let e := (Fintype.equivFin ι).symm
  have hcov' : ⨆ i, A (e i) = W ⊓ U := by rw [Equiv.iSup_comp, hcov]
  obtain ⟨x, hx, hu⟩ := atlas_extends sX hU (A ∘ e) (fun i ↦ hA (e i)) p I W hW
    hle hD hcov' (fun i ↦ ha (e i)) (fun i ↦ w (e i)) (fun i j ↦ hw (e i) (e j))
  refine ⟨x, fun i ↦ ?_, fun y hy ↦ hu y (fun i ↦ hy (e i))⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  exact hx j

variable {t u v : Fin 2 → Sec sX U}
    (T : Transition K t u) (R : Transition K u v) (S : Transition K t v)
    (ht : ⨆ i, piece sX t i = W ⊓ U) (hu : ⨆ i, piece sX u i = W ⊓ U)
    (hv : ⨆ i, piece sX v i = W ⊓ U)

include hW hU hle hD ht hu in
/-- The exterior differential of the mixed edge extends to one regular
three-form on the entire double intersection. -/
theorem derivative_extends :
    ∃! x : deRhamSec sX U 3, ∀ (a b : Fin 2) (O : X.Opens)
      (ha : O ≤ piece sX t a) (hb : O ≤ piece sX u b),
      deRhamSecRes sX (ha.trans (piece_le sX t a)) 3 x = derivative sX T ha hb := by
  let A (i : Fin 2 × Fin 2) := piece sX t i.1 ⊓ piece sX u i.2
  have hA : ∀ i, IsAffineOpen (A i) := fun _ ↦ (hU.basicOpen _).inf (hU.basicOpen _)
  have hcov : ⨆ i, A i = W ⊓ U := by
    unfold A
    rw [iSup_prod]
    simp_rw [← inf_iSup_eq, hu, ← iSup_inf_eq, ht, inf_idem]
  let ha : ∀ i, A i ≤ U := fun i ↦ inf_le_left.trans (piece_le sX t i.1)
  let w : ∀ i, deRhamSec sX (A i) 3 := fun i ↦ derivative sX T
    (a := i.1) (b := i.2) inf_le_left inf_le_right
  obtain ⟨x, hx, huniq⟩ := extend_finite sX I W hW hU hle hD A hA hcov ha 3 w
    (by
      intro i j O hi hj
      unfold w
      rw [derivative_res, derivative_res]
      exact derivative_independent _ _ _ _ _ _)
  refine ⟨x, ?_, fun y hy ↦ huniq y (fun i ↦ hy i.1 i.2 _ inf_le_left inf_le_right)⟩
  intro a b O ha hb
  have h := congrArg (deRhamSecRes sX (le_inf ha hb) 3) (hx (a, b))
  unfold w at h
  rw [deRhamSecRes_comp_apply, derivative_res] at h
  exact h

include hW hU hle hD ht hu hv in
/-- The alternating Čech sum of the mixed edges extends to one regular
two-form on the entire triple intersection. -/
theorem defect_extends :
    ∃! x : deRhamSec sX U 2, ∀ (a b c : Fin 2) (O : X.Opens)
      (ha : O ≤ piece sX t a) (hb : O ≤ piece sX u b) (hc : O ≤ piece sX v c),
      deRhamSecRes sX (ha.trans (piece_le sX t a)) 2 x = defect sX T R S ha hb hc := by
  let A (i : Fin 2 × Fin 2 × Fin 2) :=
    piece sX t i.1 ⊓ (piece sX u i.2.1 ⊓ piece sX v i.2.2)
  have hA : ∀ i, IsAffineOpen (A i) :=
    fun _ ↦ (hU.basicOpen _).inf ((hU.basicOpen _).inf (hU.basicOpen _))
  have hcov : ⨆ i, A i = W ⊓ U := by
    unfold A
    simp_rw [iSup_prod, ← inf_iSup_eq, hv, ← iSup_inf_eq, hu, ht, inf_idem]
  let ha : ∀ i, A i ≤ U := fun i ↦ inf_le_left.trans (piece_le sX t i.1)
  let w : ∀ i, deRhamSec sX (A i) 2 := fun i ↦ defect sX T R S
    (a := i.1) (b := i.2.1) (c := i.2.2)
    inf_le_left (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
  obtain ⟨x, hx, huniq⟩ := extend_finite sX I W hW hU hle hD A hA hcov ha 2 w
    (by
      intro i j O hi hj
      unfold w
      rw [defect_res, defect_res]
      exact defect_independent _ _ _ _ _ _ _ _ _ _)
  refine ⟨x, ?_, fun y hy ↦ huniq y (fun i ↦ hy i.1 i.2.1 i.2.2 _ inf_le_left
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))⟩
  intro a b c O ha hb hc
  have h := congrArg (deRhamSecRes sX (le_inf ha (le_inf hb hc)) 2) (hx (a, b, c))
  unfold w at h
  rw [deRhamSecRes_comp_apply, defect_res] at h
  exact h

end Extension
end CycleQ2IncidenceSupported
end

#print axioms CycleQ2IncidenceSupported.derivative_extends
#print axioms CycleQ2IncidenceSupported.defect_extends

/-!
## The ambient two-form and three-form cochains of a surface atlas

Use one transition per ordered pair of charts, with identity on the
diagonal, and restrict those same transitions on triple intersections.
The unique extensions give two cochains on the original ambient atlas.
-/

noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}

structure Atlas (sX : X ⟶ Spec (CommRingCat.of K)) where
  I : X.IdealSheafData
  W : X.Opens
  V : FinAffineCover X
  chart : ∀ i : Fin V.m, V.open_ i ≤ W ∨ Nonempty (DifferentialChart sX I 0 (V.open_ i))
  complement : ∀ x : X, x ∈ W ↔ x ∉ I.support

namespace Atlas

variable (F : Atlas sX) {U : X.Opens} {i j : Fin F.V.m}
    (hi : U ≤ F.V.open_ i) (hj : U ≤ F.V.open_ j)

/-- The actual chosen atlas equations in the ring of the intersection. -/
def tuple : Fin 2 → Sec sX U := secRes sX hi ∘ atlasGenerators sX F.I F.V F.W F.chart i

theorem tuple_ideal (hU : IsAffineOpen U) :
    F.I.ideal ⟨U, hU⟩ = Ideal.span (Set.range (F.tuple hi)) := by
  rw [← F.I.map_ideal (U := ⟨U, hU⟩) (V := ⟨F.V.open_ i, F.V.isAffine i⟩) hi,
    atlas_ideal sX F.I F.V F.W F.chart F.complement i]
  erw [Ideal.map_span]
  exact congrArg Ideal.span (Set.range_comp (secRes sX hi)
    (atlasGenerators sX F.I F.V F.W F.chart i)).symm

theorem tuple_cover (hU : IsAffineOpen U) :
    ⨆ a, piece sX (F.tuple hi) a = F.W ⊓ U :=
  (inf_eq_iSup_basicOpen_of_ideal_eq_span sX F.I F.complement hU
    (F.tuple hi) (F.tuple_ideal hi hU)).symm

theorem tuple_res {O : X.Opens} (h : O ≤ U) :
    secRes sX h ∘ F.tuple hi = F.tuple (h.trans hi) := by
  funext a
  exact AlgHom.congr_fun (secRes_comp sX _ _) _

variable [X.IsSeparated]

def transition (i j : Fin F.V.m) :
    Transition K (F.tuple (inf_le_left : F.V.open_ i ⊓ F.V.open_ j ≤ F.V.open_ i))
      (F.tuple inf_le_right) := by
  by_cases h : i = j
  · subst j
    exact ⟨1, 0, 0, by simp, by simp⟩
  · have ha := (F.V.isAffine i).inf (F.V.isAffine j)
    exact Classical.choice (Transition.nonempty_of_span_eq
      ((F.tuple_ideal inf_le_left ha).symm.trans (F.tuple_ideal inf_le_right ha)))

/-- Pull the fixed pair transition to any smaller intersection. -/
def restricted : Transition K (F.tuple hi) (F.tuple hj) :=
  let T := (F.transition i j).map (secRes sX (le_inf hi hj))
  { M := T.M
    P := T.P
    Q := T.Q
    equations := by
      have h := T.equations
      simpa only [tuple_res] using h
    forms := by
      have h := T.forms
      simpa only [tuple_res] using h }

theorem restricted_edge {O : X.Opens} (h : O ≤ U) (a b : Fin 2) (x y : (Sec sX O)ˣ) :
    ((F.restricted hi hj).map (secRes sX h)).edge a b x y =
      (F.restricted (h.trans hi) (h.trans hj)).edge a b x y := by
  unfold Transition.edge
  simp only [Transition.map, restricted, tuple_res, ← deRhamMap_comp_apply, secRes_comp]
  congr 1
  ext a b
  exact AlgHom.congr_fun (secRes_comp sX h (le_inf hi hj)) _

variable [CharZero K] [IsLocallyNoetherian X]

/-- The three-form row of the ambient representative. -/
def threeForms : cechObj sX F.V.open_ 3 1 := fun α ↦
  let hi := opensInter_le F.V.open_ α 0
  let hj := opensInter_le F.V.open_ α 1
  let hU := F.V.inter_isAffine α
  (derivative_extends sX F.I F.W F.complement hU hi (F.chart _) (F.restricted hi hj)
    (F.tuple_cover hi hU) (F.tuple_cover hj hU)).exists.choose

/-- The two-form row, using the same transitions as the three-form row. -/
def twoForms : cechObj sX F.V.open_ 2 2 := fun α ↦
  let hi := opensInter_le F.V.open_ α 0
  let hj := opensInter_le F.V.open_ α 1
  let hk := opensInter_le F.V.open_ α 2
  let hU := F.V.inter_isAffine α
  (defect_extends sX F.I F.W F.complement hU hi (F.chart _) (F.restricted hi hj)
    (F.restricted hj hk) (F.restricted hi hk)
    (F.tuple_cover hi hU) (F.tuple_cover hj hU) (F.tuple_cover hk hU)).exists.choose

theorem threeForms_res (α : Fin 2 → Fin F.V.m) (a b : Fin 2) (O : X.Opens)
    (ha : O ≤ piece sX (F.tuple (opensInter_le F.V.open_ α 0)) a)
    (hb : O ≤ piece sX (F.tuple (opensInter_le F.V.open_ α 1)) b) :
    deRhamSecRes sX (ha.trans (piece_le _ _ _)) 3 (F.threeForms α) =
      derivative sX (F.restricted (opensInter_le F.V.open_ α 0)
        (opensInter_le F.V.open_ α 1)) ha hb :=
  (derivative_extends sX F.I F.W F.complement (F.V.inter_isAffine α)
    (opensInter_le F.V.open_ α 0) (F.chart _) (F.restricted (opensInter_le F.V.open_ α 0)
      (opensInter_le F.V.open_ α 1)) (F.tuple_cover _ (F.V.inter_isAffine α))
      (F.tuple_cover _ (F.V.inter_isAffine α))).exists.choose_spec a b O ha hb

theorem twoForms_res (α : Fin 3 → Fin F.V.m) (a b c : Fin 2) (O : X.Opens)
    (ha : O ≤ piece sX (F.tuple (opensInter_le F.V.open_ α 0)) a)
    (hb : O ≤ piece sX (F.tuple (opensInter_le F.V.open_ α 1)) b)
    (hc : O ≤ piece sX (F.tuple (opensInter_le F.V.open_ α 2)) c) :
    deRhamSecRes sX (ha.trans (piece_le _ _ _)) 2 (F.twoForms α) =
      defect sX (F.restricted (opensInter_le F.V.open_ α 0) (opensInter_le F.V.open_ α 1))
        (F.restricted (opensInter_le F.V.open_ α 1) (opensInter_le F.V.open_ α 2))
        (F.restricted (opensInter_le F.V.open_ α 0) (opensInter_le F.V.open_ α 2)) ha hb hc :=
  (defect_extends sX F.I F.W F.complement (F.V.inter_isAffine α)
    (opensInter_le F.V.open_ α 0) (F.chart _)
    (F.restricted (opensInter_le F.V.open_ α 0) (opensInter_le F.V.open_ α 1))
    (F.restricted (opensInter_le F.V.open_ α 1) (opensInter_le F.V.open_ α 2))
    (F.restricted (opensInter_le F.V.open_ α 0) (opensInter_le F.V.open_ α 2))
    (F.tuple_cover _ (F.V.inter_isAffine α)) (F.tuple_cover _ (F.V.inter_isAffine α))
    (F.tuple_cover _ (F.V.inter_isAffine α))).exists.choose_spec a b c O ha hb hc

end Atlas
end CycleQ2IncidenceSupported
end

#print axioms CycleQ2IncidenceSupported.Atlas.threeForms_res
#print axioms CycleQ2IncidenceSupported.Atlas.twoForms_res

/-!
## The ambient degree-four cocycle

Check the cocycle equations on simultaneous subdivisions of the punctured
atlas intersections, where the rows are the two differentials of one edge.
-/

noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (F : Atlas sX) {i j : Fin F.V.m} {a b : Fin 2} {O U : X.Opens}

def domain (i : Fin F.V.m) (a : Fin 2) : X.Opens :=
  piece sX (atlasGenerators sX F.I F.V F.W F.chart i) a

theorem domain_le (i : Fin F.V.m) (a : Fin 2) : F.domain i a ≤ F.V.open_ i :=
  piece_le _ _ _

theorem tuple_piece (hi : U ≤ F.V.open_ i) (a : Fin 2) :
    piece sX (F.tuple hi) a = U ⊓ F.domain i a :=
  Scheme.basicOpen_res X (secToΓ sX _ (atlasGenerators sX F.I F.V F.W F.chart i a))
    (homOfLE hi).op

variable (hi : U ≤ F.V.open_ i) (hj : U ≤ F.V.open_ j)
    (h : O ≤ U) (ha : O ≤ F.domain i a) (hb : O ≤ F.domain j b)

include h ha in
theorem local_choice : O ≤ piece sX (F.tuple hi) a := by
  rw [tuple_piece]
  exact le_inf h ha

theorem inverse_local :
    inverseChoice sX (F.local_choice hi h ha) =
      inverseChoice sX (t := atlasGenerators sX F.I F.V F.W F.chart i) ha := by
  apply Units.ext
  erw [inverseChoice_val sX _ h, inverseChoice_val sX _ (h.trans hi)]
  exact AlgHom.congr_fun (secRes_comp sX _ _) _

variable [X.IsSeparated]

def edge : deRhamSec sX O 2 :=
  (F.restricted (ha.trans (F.domain_le i a)) (hb.trans (F.domain_le j b))).edge a b
    (inverseChoice sX (t := atlasGenerators sX F.I F.V F.W F.chart i) ha)
    (inverseChoice sX (t := atlasGenerators sX F.I F.V F.W F.chart j) hb)

theorem edge_res {P : X.Opens} (hp : P ≤ O) :
    deRhamSecRes sX hp 2 (F.edge ha hb) = F.edge (hp.trans ha) (hp.trans hb) := by
  unfold edge deRhamSecRes
  erw [Transition.map_edge, restricted_edge, inverseChoice_res, inverseChoice_res]

theorem mixed_local :
    mixedEdge sX (F.restricted hi hj) (F.local_choice hi h ha) (F.local_choice hj h hb) =
      F.edge ha hb := by
  unfold mixedEdge
  rw [restricted_edge, inverse_local F hi h ha, inverse_local F hj h hb]
  rfl

variable [CharZero K] [IsLocallyNoetherian X]

theorem check_local {q : ℕ} (α : Fin (q + 1) → Fin F.V.m) (p : ℕ)
    {x y : deRhamSec sX (F.V.inter α) p}
    (he : ∀ (P : X.Opens) (hP : P ≤ F.V.inter α) (β : Fin (q + 1) → Fin 2),
      (∀ n, P ≤ F.domain (α n) (β n)) → deRhamSecRes sX hP p x = deRhamSecRes sX hP p y) :
    x = y := by
  let e := (Fintype.equivFin (Fin (q + 1) → Fin 2)).symm
  let A := fun k ↦ ⨅ n, F.domain (α n) (e k n)
  have ha : ∀ k, IsAffineOpen (A k) := fun _ ↦
    IsAffineOpen.iInf fun n ↦ (F.V.isAffine (α n)).basicOpen _
  have hb : ∀ k n, A k ≤ F.domain (α n) (e k n) := fun k n ↦ iInf_le _ n
  have hU : ∀ k, A k ≤ F.V.inter α := fun k ↦
    le_iInf fun n ↦ (hb k n).trans (F.domain_le _ _)
  have hc : ⨆ k, A k = F.W ⊓ F.V.inter α := by
    have cov (i) : F.W ⊓ F.V.open_ i = ⨆ a, F.domain i a :=
      atlasGenerators_complement sX F.I F.V F.W F.chart F.complement i
    refine le_antisymm (iSup_le fun k ↦ le_inf ?_ (hU k)) ?_
    · exact (hb k 0).trans ((le_iSup (F.domain (α 0)) _).trans ((cov _).ge.trans inf_le_left))
    intro z hz
    have h' : ∀ n, ∃ a, z ∈ F.domain (α n) a := by
      intro n
      apply Opens.mem_iSup.mp
      rw [← cov]
      exact ⟨hz.1, opensInter_le _ α n hz.2⟩
    choose f hf using h'
    obtain ⟨k, rfl⟩ := e.surjective f
    exact Opens.mem_iSup.mpr ⟨k, (mem_opensInter (fun n ↦ F.domain (α n) (e k n)) id z).mpr hf⟩
  have H := atlas_extends sX (F.V.inter_isAffine α) A ha p F.I F.W F.complement
    (opensInter_le _ α 0) (F.chart _) hc hU
  have H' := H (fun k ↦ deRhamSecRes sX (hU k) p x)
    (by intro i j P hi hj; rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply])
  exact H'.unique (fun _ ↦ rfl) (fun k ↦ (he (A k) (hU k) (e k) (hb k)).symm)

theorem resThree (α : Fin 2 → Fin F.V.m) (h : O ≤ F.V.inter α)
    (x : O ≤ F.domain (α 0) a) (y : O ≤ F.domain (α 1) b) :
    deRhamSecRes sX h 3 (F.threeForms α) = deRhamDiff K _ 2 (F.edge x y) := by
  have e := F.threeForms_res α a b O (F.local_choice _ h x) (F.local_choice _ h y)
  rw [derivative, mixed_local F _ _ h x y] at e
  exact e

theorem resTwo {c : Fin 2} (α : Fin 3 → Fin F.V.m) (h : O ≤ F.V.inter α)
    (x : O ≤ F.domain (α 0) a) (y : O ≤ F.domain (α 1) b) (z : O ≤ F.domain (α 2) c) :
    deRhamSecRes sX h 2 (F.twoForms α) = F.edge y z - F.edge x z + F.edge x y := by
  have e := F.twoForms_res α a b c O (F.local_choice _ h x) (F.local_choice _ h y)
    (F.local_choice _ h z)
  rw [defect, mixed_local F _ _ h y z, mixed_local F _ _ h x z, mixed_local F _ _ h x y] at e
  exact e

theorem threeForms_closed : cechDeRhamDH sX F.V 3 1 F.threeForms = 0 := by
  funext α
  apply F.check_local α 4
  intro P hp β hβ
  change deRhamMap (secRes sX hp) 4 (deRhamDiff K _ 3 (F.threeForms α)) =
    deRhamSecRes sX hp 4 0
  rw [deRhamMap_diff, map_zero]
  change deRhamDiff K _ 3 (deRhamSecRes sX hp 3 (F.threeForms α)) = _
  rw [F.resThree α hp (hβ 0) (hβ 1)]
  exact LinearMap.congr_fun (deRhamDiff_comp_eq_zero K _ 2) _

theorem mixed_closed :
    cechDeRhamDH sX F.V 2 2 F.twoForms = cechDiff sX F.V.open_ 3 1 F.threeForms := by
  funext α
  apply F.check_local α 3
  intro P hp β hβ
  change deRhamMap (secRes sX hp) 3 (deRhamDiff K _ 2 (F.twoForms α)) =
    deRhamSecRes sX hp 3 (∑ i : Fin 3, (-1 : ℤ)^i.val • deRhamSecRes sX
      (opensInter_le_face F.V.open_ α i) 3 (F.threeForms (α ∘ i.succAbove)))
  rw [deRhamMap_diff]
  change deRhamDiff K _ 2 (deRhamSecRes sX hp 2 (F.twoForms α)) = _
  rw [F.resTwo α hp (hβ 0) (hβ 1) (hβ 2), map_sum, Fin.sum_univ_three]
  simp only [map_zsmul, deRhamSecRes_comp_apply]
  rw [F.resThree (α ∘ (0 : Fin 3).succAbove) _ (hβ 1) (hβ 2),
    F.resThree (α ∘ (1 : Fin 3).succAbove) _ (hβ 0) (hβ 2),
    F.resThree (α ∘ (2 : Fin 3).succAbove) _ (hβ 0) (hβ 1), map_add, map_sub]
  change _ = (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _
  rw [one_zsmul, neg_one_zsmul, one_zsmul, ← sub_eq_add_neg]
  rfl

theorem twoForms_closed : cechDiff sX F.V.open_ 2 2 F.twoForms = 0 := by
  funext α
  apply F.check_local α 2
  intro P hp β hβ
  change deRhamSecRes sX hp 2 (∑ i : Fin 4, (-1 : ℤ)^i.val • deRhamSecRes sX
    (opensInter_le_face F.V.open_ α i) 2 (F.twoForms (α ∘ i.succAbove))) =
    deRhamSecRes sX hp 2 0
  rw [map_sum, Fin.sum_univ_four, map_zero]
  simp only [map_zsmul, deRhamSecRes_comp_apply]
  rw [F.resTwo (α ∘ (0 : Fin 4).succAbove) _ (hβ 1) (hβ 2) (hβ 3),
    F.resTwo (α ∘ (1 : Fin 4).succAbove) _ (hβ 0) (hβ 2) (hβ 3),
    F.resTwo (α ∘ (2 : Fin 4).succAbove) _ (hβ 0) (hβ 1) (hβ 3),
    F.resTwo (α ∘ (3 : Fin 4).succAbove) _ (hβ 0) (hβ 1) (hβ 2)]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ = _
  rw [one_zsmul, neg_one_zsmul, one_zsmul, neg_one_zsmul]
  change (F.edge (hβ 2) (hβ 3) - F.edge (hβ 1) (hβ 3) + F.edge (hβ 1) (hβ 2)) +
    -(F.edge (hβ 2) (hβ 3) - F.edge (hβ 0) (hβ 3) + F.edge (hβ 0) (hβ 2)) +
    (F.edge (hβ 1) (hβ 3) - F.edge (hβ 0) (hβ 3) + F.edge (hβ 0) (hβ 1)) +
    -(F.edge (hβ 1) (hβ 2) - F.edge (hβ 0) (hβ 2) + F.edge (hβ 0) (hβ 1)) = 0
  abel

end CycleQ2IncidenceSupported.Atlas
end

#print axioms CycleQ2IncidenceSupported.Atlas.threeForms_closed
#print axioms CycleQ2IncidenceSupported.Atlas.mixed_closed
#print axioms CycleQ2IncidenceSupported.Atlas.twoForms_closed

/-!
## A filtered degree-four cocycle on the surface atlas

The two regular rows of the ambient representative enter the total
complex with the same sign. In bidegree (3,2) the Čech sign cancels
the exterior differential of the two-form row.
-/

noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2FilteredCup (FiltrationTwo)

variable {K : Type} [Field K]

private def rows (B : KBicomplex.{0, 0} K) (x : B.obj 2 2) (y : B.obj 3 1) :
    ∀ p q, PLift (p + q = 4) → B.obj p q
  | 2, 2, _ => x
  | 3, 1, _ => y
  | _, _, _ => 0

private theorem rows_closed (B : KBicomplex.{0, 0} K) (x : B.obj 2 2) (y : B.obj 3 1)
    (hx : B.dV 2 2 x = 0) (hy : B.dH 3 1 y = 0) (hxy : B.dH 2 2 x = B.dV 3 1 y) :
    B.totD 4 (rows B x y) = 0 := by
  funext p q h
  have hd := h.down
  have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : q = 5 := by omega
    rw [KBicomplex.totD_zero_succ B 4 4]
    exact map_zero (B.dV 0 4)
  · obtain rfl : q = 4 := by omega
    change B.dH 0 4 0 + (-1 : ℤ) • B.dV 1 3 0 = 0
    rw [map_zero, map_zero, smul_zero, add_zero]
  · obtain rfl : q = 3 := by omega
    change B.dH 1 3 0 + (1 : ℤ) • B.dV 2 2 x = 0
    rw [map_zero, hx, smul_zero, add_zero]
  · obtain rfl : q = 2 := by omega
    change B.dH 2 2 x + (-1 : ℤ) • B.dV 3 1 y = 0
    rw [hxy, neg_one_zsmul, add_neg_cancel]
  · obtain rfl : q = 1 := by omega
    change B.dH 3 1 y + (1 : ℤ) • B.dV 4 0 0 = 0
    rw [hy, map_zero, smul_zero, add_zero]
  · obtain rfl : q = 0 := by omega
    rw [KBicomplex.totD_succ_zero B 4 4]
    exact map_zero (B.dH 4 0)

variable {X : Scheme.{0}} [X.IsSeparated] [CharZero K] [IsLocallyNoetherian X]
    {sX : X ⟶ Spec (CommRingCat.of K)} (F : Atlas sX)

/-- The regular degree-four cochain on the original ambient cover. -/
def total : (cechDeRhamBicomplex sX F.V).totObj 4 :=
  rows _ F.twoForms F.threeForms

theorem total_two : F.total 2 2 ⟨rfl⟩ = F.twoForms := rfl
theorem total_three : F.total 3 1 ⟨rfl⟩ = F.threeForms := rfl

theorem total_other (p q : ℕ) (h : PLift (p + q = 4)) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    F.total p q h = 0 := by
  have hd := h.down
  have hp : p = 0 ∨ p = 1 ∨ p = 4 := by omega
  rcases hp with rfl | rfl | rfl <;> rfl

theorem total_filtered : FiltrationTwo sX F.V F.total :=
  fun p q h hp ↦ F.total_other p q h (by omega) (by omega)

theorem total_closed : (cechDeRhamBicomplex sX F.V).totD 4 F.total = 0 :=
  rows_closed _ _ _ F.twoForms_closed F.threeForms_closed F.mixed_closed

end CycleQ2IncidenceSupported.Atlas
end

#print axioms CycleQ2IncidenceSupported.Atlas.total_filtered
#print axioms CycleQ2IncidenceSupported.Atlas.total_closed

/-!
## Diagonal normalization of the mixed edge

Above a single chart the chosen transition is the identity. Its mixed
edge is the prescribed logarithmic symbol and both ambient rows vanish
when all the chart indices are equal.
-/

noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (F : Atlas sX) {i : Fin F.V.m} {a b c : Fin 2} {O : X.Opens}
    (ha : O ≤ F.domain i a) (hb : O ≤ F.domain i b) (hc : O ≤ F.domain i c)

local notation "G" => atlasGenerators sX F.I F.V F.W F.chart i

private theorem inverse_val (h : O ≤ F.V.open_ i) :
    (inverseChoice sX (t := G) ha : Sec sX O) = F.tuple h a :=
  inverseChoice_val sX (t := G) ha h

variable [X.IsSeparated]

private theorem edge_area (h : O ≤ F.V.open_ i) :
    F.edge ha hb =
      area (principal a (inverseChoice sX (t := G) ha))
        (principal b (inverseChoice sX (t := G) hb)) • numerator K (F.tuple h) := by
  have ht : F.transition i i = ⟨1, 0, 0, by simp, by simp⟩ := by
    simp [transition]
  unfold edge Transition.edge bridge
  simp [restricted, Transition.map, ht, correction, area, transport]

/-- On a single chart the mixed edge is exactly the ordered dlog symbol. -/
theorem edge_same :
    F.edge ha hb = regularImmersionTheta (K := K)
      ![inverseChoice sX (t := G) ha, inverseChoice sX (t := G) hb] := by
  let h := ha.trans (F.domain_le i a)
  exact (F.edge_area ha hb h).trans (principal_log (F.tuple h) ![a, b]
    ![inverseChoice sX (t := G) ha, inverseChoice sX (t := G) hb]
    (by intro j; fin_cases j
        · exact F.inverse_val ha h
        · exact F.inverse_val hb h)).symm

theorem edge_add : F.edge ha hb + F.edge hb hc = F.edge ha hc := by
  let h := ha.trans (F.domain_le i a)
  rw [F.edge_area ha hb h, F.edge_area hb hc h, F.edge_area ha hc h, ← add_smul]
  exact congrArg (fun r ↦ r • numerator K (F.tuple h))
    (area_add (principal_splits (F.inverse_val ha h)) (principal_splits (F.inverse_val hb h))
      (principal_splits (F.inverse_val hc h)))

variable [CharZero K] [IsLocallyNoetherian X]

theorem threeForms_const (i : Fin F.V.m) : F.threeForms (fun _ ↦ i) = 0 := by
  apply F.check_local (fun _ : Fin 2 ↦ i) 3
  intro P hp β hβ
  rw [F.resThree (fun _ ↦ i) hp (hβ 0) (hβ 1), map_zero, F.edge_same,
    regularImmersionTheta_closed]

theorem twoForms_const (i : Fin F.V.m) : F.twoForms (fun _ ↦ i) = 0 := by
  apply F.check_local (fun _ : Fin 3 ↦ i) 2
  intro P hp β hβ
  rw [F.resTwo (fun _ ↦ i) hp (hβ 0) (hβ 1) (hβ 2), map_zero,
    ← F.edge_add (hβ 0) (hβ 1) (hβ 2)]
  abel

end CycleQ2IncidenceSupported.Atlas
end

#print axioms CycleQ2IncidenceSupported.Atlas.edge_same
#print axioms CycleQ2IncidenceSupported.Atlas.threeForms_const
#print axioms CycleQ2IncidenceSupported.Atlas.twoForms_const
