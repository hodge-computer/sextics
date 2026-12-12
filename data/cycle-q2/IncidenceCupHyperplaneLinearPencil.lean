import Proposal.IncidenceCupHyperplaneSymbol
import Proposal.IncidenceAtlasRefinement
import Proposal.IncidenceLaurentSpecialization

section

/-!
# The hyperplane edge on the two charts of a finite pencil

The Laurent coordinate on the overlap pulls back to the actual ratio of
the two weight-one linear forms. We determine the ordered logarithmic
class with its time differential using that equality of sections.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported.Hyperplane

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeComputer.CechDeRham HodgeComputer.CechDeRham.IntegralTrace
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2HodgeBoundaryPencil CycleQ2RelativeHodgePencil
open CycleQ2IncidenceBoundaryProjection CycleQ2LaurentProjectiveLine
open CycleQ2ProjectiveLineStructure CycleQ2ReciprocalSectionPencil
open CycleQ2AffineResidueEvaluation (specBase sectionEquiv)
open scoped TensorProduct LaurentPolynomial Polynomial

variable {k D : Type} [Field k] [CommRing D] [Algebra k D]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}

private theorem evaluate_eq {A B R : CommRingCat.{0}} (l : A ⟶ B) (j : A ⟶ Γ(Spec R,⊤))
    (r : R ⟶ B) (h : l ≫ (Scheme.ΓSpecIso B).inv = j ≫ (Spec.map r).appTop)
    (x : A) (d : R) (hx : j.hom x = (Scheme.ΓSpecIso R).inv.hom d) :
    l.hom x = r.hom d := by
  apply (Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv.injective
  refine (ConcreteCategory.congr_hom h x).trans ?_
  refine (congrArg (Spec.map r).appTop.hom hx).trans ?_
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality r).symm d

private theorem pull_chart {Y : Scheme.{0}} {sY : Y ⟶ Spec (CommRingCat.of k)}
    (j : Spec (CommRingCat.of D) ⟶ Y) [IsOpenImmersion j] (hj : j ≫ sY = specBase k D)
    (V : Y.Opens) (hV : j.opensRange = V) (e : ⊤ ≤ j ⁻¹ᵁ V) (a : D) :
    (j.appLE V ⊤ e).hom (chartEquiv j hj V hV a) =
      (Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom a := by
  have hr : j ''ᵁ ⊤ = V := by rw [j.image_top_eq_opensRange, hV]
  let w := AlgEquiv.ofBijective (secPullback hj e)
    (KunnethPullbackAux.bijective_appLE_of_eq j hr e)
  exact w.apply_symm_apply (sectionEquiv k D a)

private theorem fromSpec_top {O : X.Opens} (hO : IsAffineOpen O) :
    hO.fromSpec.appLE O ⊤ hO.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso Γ(X,O)).inv := by
  have key : ∀ i : Opposite.op (⊤ : (Spec Γ(X,O)).Opens) ⟶ Opposite.op ⊤,
      (Spec Γ(X,O)).presheaf.map i = 𝟙 _ := by
    intro i
    rw [Subsingleton.elim i (𝟙 _), CategoryTheory.Functor.map_id]
  simp only [Scheme.Hom.appLE]
  rw [hO.fromSpec_app_self, Category.assoc, ← Functor.map_comp, key, Category.comp_id]

private theorem square {Y S T : Scheme.{0}} (l : X ⟶ Y) (j : S ⟶ Y) (u : T ⟶ X)
    (v : T ⟶ S) (e : u ≫ l = v ≫ j) {V : Y.Opens} {O : X.Opens}
    (ho : O ≤ l ⁻¹ᵁ V) (he : ⊤ ≤ j ⁻¹ᵁ V) (hu : ⊤ ≤ u ⁻¹ᵁ O) :
    l.appLE _ _ ho ≫ u.appLE _ _ hu = j.appLE _ _ he ≫ v.appTop := by
  have hs : v.appLE ⊤ ⊤ (le_preimage_top _ ⊤) = v.appTop := Scheme.Hom.appLE_eq_app _
  rw [← hs, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
    KunnethPullbackAux.appLE_eq_of_eq e]

private theorem evaluate_chart {Y : Scheme.{0}} {sY : Y ⟶ Spec (CommRingCat.of k)}
    (j : Spec (CommRingCat.of D) ⟶ Y) [IsOpenImmersion j] (hj : j ≫ sY = specBase k D)
    (l : X ⟶ Y) {O : X.Opens} (hO : IsAffineOpen O) (ho : O ≤ l ⁻¹ᵁ j.opensRange)
    (r : CommRingCat.of D ⟶ Γ(X,O)) (hr : hO.fromSpec ≫ l = Spec.map r ≫ j) (d : D) :
    (l.appLE _ _ ho).hom (chartEquiv j hj _ rfl d) = r.hom d := by
  have he : ⊤ ≤ j ⁻¹ᵁ j.opensRange := by
    rw [← j.image_top_eq_opensRange, j.preimage_image_eq]
  have hm := square l j hO.fromSpec (Spec.map r) hr ho he hO.fromSpec_preimage_self.ge
  rw [fromSpec_top] at hm
  exact evaluate_eq _ _ _ hm _ d (pull_chart j hj _ rfl he d)

variable (sD : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of k)) (hD : sD = specBase k D)
    (f : X ⟶ pullback sD (structureMap k))
    (hf : f ≫ pullback.fst sD (structureMap k) ≫ sD = sX)

private theorem zeroHom_X :
    zeroHom sD hD f hf Polynomial.X =
      ((f ≫ pullback.snd sD (structureMap k)).appLE (openZero k) (U₀ sD f) le_rfl).hom
        (chartEquiv (chartZero k) (chartZero_over k) _ rfl Polynomial.X) := by
  let j := chartZero k
  let z := chartEquiv j (chartZero_over k) _ rfl Polynomial.X
  have ht := polynomialHom_tensor sD hD f hf j (chartZero_over k)
    ((1 : D) ⊗ₜ[k] (Polynomial.X : k[X]))
  rw [LaurentTensor.poly_one_tmul_X, rectangle_tmul, map_one, map_one, one_mul] at ht
  exact ht.trans (KunnethPullbackAux.appLE_appLE_apply f (pullback.snd sD (structureMap k))
    j.opensRange _ _ le_rfl le_rfl z)

variable [Infinite k] {φ : CoeffRing →+* k} (q : X ⟶ threefold φ)
    (a b : Fin 4 → k) (h : ∀ x, q x ∈ linearOpen φ a ⊔ linearOpen φ b)
    (hL : f ≫ pullback.snd sD (structureMap k) = lineMap φ q a b h)

omit [Algebra k D] in
include hL in
theorem pencil_zero : U₀ sD f = q ⁻¹ᵁ linearOpen φ a := by
  let O := linearOpen φ a ⊔ linearOpen φ b
  have hq : Set.range q ⊆ Set.range O.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨q x, h x⟩, rfl⟩
  unfold U₀
  rw [← Scheme.Hom.comp_preimage, hL, lineMap, Scheme.Hom.comp_preimage, pencil_preimage_zero,
    ← Scheme.Hom.comp_preimage]
  exact congrArg (fun g => g ⁻¹ᵁ linearOpen φ a) (IsOpenImmersion.lift_fac O.ι q hq)

omit [Algebra k D] in
include hL in
theorem pencil_inf : Uinf sD f = q ⁻¹ᵁ linearOpen φ b := by
  let O := linearOpen φ a ⊔ linearOpen φ b
  have hq : Set.range q ⊆ Set.range O.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨q x, h x⟩, rfl⟩
  unfold Uinf
  rw [← Scheme.Hom.comp_preimage, hL, lineMap, Scheme.Hom.comp_preimage, pencil_preimage_infinity,
    ← Scheme.Hom.comp_preimage]
  exact congrArg (fun g => g ⁻¹ᵁ linearOpen φ b) (IsOpenImmersion.lift_fac O.ι q hq)

include hL in
private theorem pencil_evaluate [IsFinite f] :
    zeroHom sD hD f hf Polynomial.X =
      equation sX q (pencil_zero sD f q a b h hL).le b := by
  let V := linearOpen φ a
  let W := linearOpen φ b
  let O := U₀ sD f
  let g := f ≫ pullback.snd sD (structureMap k)
  let u := ratio φ a b V le_rfl
  have hO : IsAffineOpen O := affine_zero sD f
  have ha : O ≤ q ⁻¹ᵁ V := (pencil_zero sD f q a b h hL).le
  have hq : Set.range q ⊆ Set.range (V ⊔ W : (threefold φ).Opens).ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨q x, h x⟩, rfl⟩
  let l := IsOpenImmersion.lift (V ⊔ W : (threefold φ).Opens).ι q hq
  have he : O.ι ≫ l =
      q.resLE V O ha ≫ (threefold φ).homOfLE (show V ≤ V ⊔ W from le_sup_left) := by
    apply (cancel_mono (V ⊔ W : (threefold φ).Opens).ι).mp
    rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι]
    exact congrArg (O.ι ≫ ·) (IsOpenImmersion.lift_fac _ _ _)
  have hm : O.ι ≫ g = q.resLE V O ha ≫ affineMap k (toBase φ) V u ≫ chartZero k := by
    rw [show g = l ≫ pencil φ a b from hL, ← Category.assoc, he, Category.assoc]
    rw [pencil, zero_chart]
  let r := CommRingCat.ofHom
    (Polynomial.eval₂RingHom (CycleQ2SmoothRelativeFrames.sectionCoefficients (toBase φ) V) u)
  have hr : hO.fromSpec ≫ g = Spec.map (r ≫ q.appLE V O ha) ≫ chartZero k := by
    rw [← hO.isoSpec_inv_ι, Category.assoc, hm, affineMap, Category.assoc V.toSpecΓ,
      ← Category.assoc (q.resLE V O ha), ← Scheme.Opens.toSpecΓ_SpecMap_appLE,
      Category.assoc O.toSpecΓ, ← Category.assoc, hO.isoSpec_inv_toSpecΓ,
      Category.id_comp, Spec.map_comp, Category.assoc]
  rw [zeroHom_X]
  refine (evaluate_chart (chartZero k) (chartZero_over k) g hO le_rfl
    (r ≫ q.appLE V O ha) hr Polynomial.X).trans ?_
  change q.appLE V O ha (Polynomial.eval₂ _ u Polynomial.X) = q.appLE V O ha u
  rw [Polynomial.eval₂_X]

include hL in
/-- The Laurent variable is the ordered ratio of the pencil coordinates. -/
theorem pencil_T [IsFinite f] :
    overlapHom sD hD f hf (LaurentPolynomial.T 1) =
      equation sX q (inf_le_left (b := Uinf sD f) |>.trans
        (pencil_zero sD f q a b h hL).le) b := by
  rw [← Polynomial.toLaurent_X]
  change overlapHom sD hD f hf (toLaurentAlgHom k D Polynomial.X) = _
  rw [← zero_res, pencil_evaluate sD hD f hf q a b h hL, equation_res]

open CycleQ2IncidenceTimeTrace
open CycleQ2MarkedTimeCohomology (timeScalar timeComplex forgetTime)
open scoped KaehlerDifferential

section Time

variable {sD} {p : X ⟶ Spec (CommRingCat.of D)} (hp : p ≫ sD = sX)
    (e : Module.Basis (Fin 1) D Ω[D⁄k])

private def timeHom (O : X.Opens) : D →ₐ[k] Sec sX O :=
  (secPullback hp (le_preimage_top p O)).comp (baseEquiv sD hD).toAlgHom

/-- The minus sign puts the pencil logarithm before the time form. -/
def negativeTime : deRhamSec sX ⊤ 1 :=
  -deRhamMap (timeHom hD hp ⊤) 1 (⟨ExteriorAlgebra.ι D (e 0), by simp⟩ : deRhamModule k D 1)

omit [Infinite k] in
private theorem time_res (O : X.Opens) :
    deRhamSecRes sX (show O ≤ ⊤ from le_top) 1 (negativeTime hD hp e) =
      -deRhamMap (timeHom hD hp O) 1
        (⟨ExteriorAlgebra.ι D (e 0), by simp⟩ : deRhamModule k D 1) := by
  have he : (secRes sX (show O ≤ ⊤ from le_top)).comp (timeHom hD hp ⊤) = timeHom hD hp O := by
    apply AlgHom.ext
    intro d
    exact ConcreteCategory.congr_hom (p.appLE_map (le_preimage_top p ⊤)
      (homOfLE (show O ≤ ⊤ from le_top)).op) (baseEquiv sD hD d)
  unfold negativeTime
  rw [map_neg, ← he, deRhamMap_comp]
  rfl

end Time

variable [IsFinite f] (e : Module.Basis (Fin 1) D Ω[D⁄k])

local notation "hp" => Eq.trans (Category.assoc f (pullback.fst sD (structureMap k)) sD) hf
local notation "τ" => negativeTime hD hp e
local notation "P" => affineCover sD f
local notation "Z" => U₀ sD f
local notation "I" => Uinf sD f

include hL in
theorem logForm_eq :
    logForm sD hD f hf e =
      weighted q ((inf_le_left (b := I)).trans (pencil_zero sD f q a b h hL).le)
        ((inf_le_right (a := Z)).trans (pencil_inf sD f q a b h hL).le) τ := by
  unfold weighted
  rw [time_res]
  apply logForm_wedge
  · intro d
    subst sD
    rfl
  · exact (pencil_T sD hD f hf q a b h hL).symm

omit [Algebra k D] in
include hL in
theorem frame_le (i : Fin 2) : (P).open_ i ≤ q ⁻¹ᵁ linearOpen φ (![a,b] i) := by
  fin_cases i
  · exact (pencil_zero sD f q a b h hL).le
  · exact (pencil_inf sD f q a b h hL).le

private theorem weighted_self {O : X.Opens} {a : Fin 4 → k} (ha : O ≤ q ⁻¹ᵁ linearOpen φ a)
    (ω : deRhamSec sX ⊤ 1) : weighted q ha ha ω = 0 :=
  add_left_cancel ((weighted_add q ha ha ha ω).trans (add_zero _).symm)

private theorem weighted_swap {O : X.Opens} {a b : Fin 4 → k} (ha : O ≤ q ⁻¹ᵁ linearOpen φ a)
    (hb : O ≤ q ⁻¹ᵁ linearOpen φ b) (ω : deRhamSec sX ⊤ 1) :
    weighted q hb ha ω = -weighted q ha hb ω :=
  eq_neg_of_add_eq_zero_left ((weighted_add q hb ha hb ω).trans (weighted_self q hb ω))

theorem logRow_eq :
    logRow sD hD f hf e =
      linearEdge q τ (P) ![a,b] (frame_le sD f q a b h hL) := by
  funext α
  have hα : α = ![α 0, α 1] := by funext j; fin_cases j <;> rfl
  obtain ⟨i,j,rfl⟩ : ∃ i j : Fin 2, α = ![i,j] := ⟨_, _, hα⟩
  fin_cases i <;> fin_cases j
  · rw [logRow_same _ _ _ _ _ _ rfl]
    exact (weighted_self q _ _).symm
  · have he : (P).inter (![0,1] : Fin 2 → Fin 2) ≤ Z ⊓ I :=
      le_inf (opensInter_le (P).open_ (![0,1] : Fin 2 → Fin 2) 0)
        (opensInter_le (P).open_ (![0,1] : Fin 2 → Fin 2) 1)
    refine (logRow_pos sD hD f hf e ![0,1] rfl rfl he).trans ?_
    rw [logForm_eq sD hD f hf q a b h hL]
    exact weighted_res q _ _ τ he
  · have he : (P).inter (![1,0] : Fin 2 → Fin 2) ≤ Z ⊓ I :=
      le_inf (opensInter_le (P).open_ (![1,0] : Fin 2 → Fin 2) 1)
        (opensInter_le (P).open_ (![1,0] : Fin 2 → Fin 2) 0)
    refine (logRow_neg sD hD f hf e ![1,0] rfl rfl he).trans ?_
    rw [logForm_eq sD hD f hf q a b h hL, weighted_res]
    exact (weighted_swap q _ _ _).symm
  · rw [logRow_same _ _ _ _ _ _ rfl]
    exact (weighted_self q _ _).symm

section Pullback

variable {Y : Scheme.{0}} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {g : Y ⟶ X} (hg : g ≫ sX = sY) {O : X.Opens} {W : Y.Opens} (hw : W ≤ g ⁻¹ᵁ O)
    {a b : Fin 4 → k} (ha : O ≤ q ⁻¹ᵁ linearOpen φ a) (hb : O ≤ q ⁻¹ᵁ linearOpen φ b)

theorem transition_pull :
    Units.map (secPullback hg hw).toMonoidHom (transition sX q ha hb) =
      transition sY (g ≫ q) (hw.trans (g.preimage_mono ha)) (hw.trans (g.preimage_mono hb)) :=
  Units.ext (KunnethPullbackAux.appLE_appLE_apply g q (linearOpen φ a) O W ha hw
    (ratio φ a b _ le_rfl))

theorem weighted_pull (ω : deRhamSec sX ⊤ 1) :
    deRhamMap (secPullback hg hw) 2 (weighted q ha hb ω) =
      weighted (g ≫ q) (hw.trans (g.preimage_mono ha)) (hw.trans (g.preimage_mono hb))
        (deRhamMap (secPullback hg (le_preimage_top g ⊤)) 1 ω) := by
  have ht := regularImmersionTheta_map (secPullback hg hw) (fun _ : Fin 1 ↦ transition sX q ha hb)
  simp only [transition_pull] at ht
  refine (deRhamMap_wedge (secPullback hg hw) 1 1 _ _).trans ?_
  exact congrArg₂ (fun x y ↦ deRhamWedge k (Sec sY W) 1 1 x y)
    (deRhamSecRes_secPullback hg le_top le_top hw (le_preimage_top _ _) 1 ω).symm ht

theorem linearEdge_pull (ω : deRhamSec sX ⊤ 1) (U : FinAffineCover X)
    (A : Fin U.m → Fin 4 → k) (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen φ (A i))
    (hU : ∀ i, IsAffineOpen (g ⁻¹ᵁ U.open_ i)) :
    cechPullback hg (V := inverseOpens g U) (W := U.open_) (fun _ ↦ le_rfl) 2 1
        (linearEdge q ω U A hA) =
      linearEdge (g ≫ q) (deRhamMap (secPullback hg (le_preimage_top g ⊤)) 1 ω)
        (U.pullbackOfAffine g hU) A (fun i ↦ g.preimage_mono (hA i)) := by
  funext α
  exact weighted_pull q hg (opensInter_preimage_le g (V := inverseOpens g U) (W := U.open_)
    (fun _ ↦ le_rfl) α) ((opensInter_le U.open_ α 0).trans (hA _))
    ((opensInter_le U.open_ α 1).trans (hA _)) ω

end Pullback
variable [X.IsSeparated] (A : FinAffineCover X) (C : Fin A.m → Fin 4 → k)
    (hC : ∀ i, A.open_ i ≤ q ⁻¹ᵁ linearOpen φ (C i))

include hL in
/-- On an auxiliary linear cover the logarithmic generator is the actual
hyperplane edge. The auxiliary denominators may differ from the pencil. -/
theorem logClass_eq :
    logClass sD hD f hf e A =
      (timeComplex sX (f ≫ pullback.fst sD (structureMap k)) A.open_ 2).mkH 1
        (linearEdge q τ A C hC) (linearEdge_closed q τ A C hC) := by
  let V := A.interCover (P)
  let r : Refinement A V := ⟨A.interCoverLeft (P), A.interCoverLeft_le (P)⟩
  let u : Refinement (P) V := ⟨A.interCoverRight (P), A.interCoverRight_le (P)⟩
  let z := (cechFormComplex sX (P) 2).mkH 1 _ (logRow_closed sD hD f hf e)
  let w := (cechFormComplex sX A 2).mkH 1 _ (linearEdge_closed q τ A C hC)
  apply (forgetTime sX (f ≫ pullback.fst sD (structureMap k)) A.open_ 2).injective
  change (r.formEquiv sX 2 1).symm (u.formEquiv sX 2 1 z) = w
  apply (r.formEquiv sX 2 1).injective
  rw [LinearEquiv.apply_symm_apply]
  let D' := cechFormComplex sX V 2
  have he : cechDiff sX V.open_ 2 1 (u.cochainMap 2 1 (logRow sD hD f hf e)) = 0 := by
    rw [u.cochainMap_diff, logRow_closed, map_zero]
  have hw : cechDiff sX V.open_ 2 1 (r.cochainMap 2 1 (linearEdge q τ A C hC)) = 0 := by
    rw [r.cochainMap_diff, linearEdge_closed, map_zero]
  change D'.mkH 1 _ he = D'.mkH 1 _ hw
  apply (D'.mkH_eq_mkH_iff _ _ _ _ _).mpr
  apply (D'.mem_boundaries_succ_iff 0 _).mpr
  change ∃ y, cechDiff sX V.open_ 2 0 y = u.cochainMap 2 1 (logRow sD hD f hf e) -
    r.cochainMap 2 1 (linearEdge q τ A C hC)
  rw [logRow_eq sD hD f hf q a b h hL, linearEdge_refine q τ A C hC r,
    linearEdge_refine q τ (P) ![a,b] (frame_le sD f q a b h hL) u]
  obtain ⟨y, hy⟩ := linearEdge_change q τ V (C ∘ r.index)
    (fun i ↦ (r.le_open i).trans (hC _)) (![a,b] ∘ u.index)
    (fun i ↦ (u.le_open i).trans (frame_le sD f q a b h hL _))
  exact ⟨y, hy.symm⟩

section Ambient

variable {Y : Scheme.{0}} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {g : X ⟶ Y} (hg : g ≫ sY = sX)
    {π : Y ⟶ Spec (CommRingCat.of D)} (hπ : π ≫ sD = sY)
    (h₁ : f ≫ pullback.fst sD (structureMap k) = g ≫ π)

omit [IsFinite f] [X.IsSeparated] [Infinite k] in
include h₁ in
theorem negativeTime_pull :
    deRhamMap (secPullback hg (le_preimage_top g ⊤)) 1 (negativeTime hD hπ e) = τ := by
  have htime : (secPullback hg (le_preimage_top g ⊤)).comp (timeHom hD hπ ⊤) =
      timeHom hD hp ⊤ := by
    apply AlgHom.ext
    intro d
    refine (KunnethPullbackAux.appLE_appLE_apply g π ⊤ ⊤ ⊤ (le_preimage_top π ⊤)
      (le_preimage_top g ⊤) (baseEquiv sD hD d)).trans ?_
    rw [KunnethPullbackAux.appLE_eq_of_eq h₁.symm]
    rfl
  unfold negativeTime
  rw [map_neg, ← htime, deRhamMap_comp]
  rfl

variable [IsClosedImmersion g] (qY : Y ⟶ threefold φ)
    (hY : ∀ x, (g ≫ qY) x ∈ linearOpen φ a ⊔ linearOpen φ b)
    (h₂ : f ≫ pullback.snd sD (structureMap k) = lineMap φ (g ≫ qY) a b hY)
    (U : FinAffineCover Y) (B : Fin U.m → Fin 4 → k)
    (hB : ∀ i, U.open_ i ≤ qY ⁻¹ᵁ linearOpen φ (B i))

local notation "G" => FinAffineCover.pullbackOfAffine U g
  (fun i ↦ IsAffineOpen.preimage (FinAffineCover.isAffine U i) g)

include h₁ h₂ in
/-- The pencil generator on the closed surface is exactly the restriction
of an explicit ambient edge on the chosen cover. -/
theorem logClass_restriction :
    forgetTime sX (f ≫ pullback.fst sD (structureMap k)) (G).open_ 2
        (logClass sD hD f hf e (G)) =
      restrictedClass hg U (linearEdge qY (negativeTime hD hπ e) U B hB)
        (linearEdge_closed qY (negativeTime hD hπ e) U B hB) := by
  rw [logClass_eq sD hD f hf (g ≫ qY) a b hY h₂ e (G) B
    (fun i ↦ g.preimage_mono (hB i))]
  have he := linearEdge_pull qY hg (negativeTime hD hπ e) U B hB
    (fun i ↦ (U.isAffine i).preimage g)
  rw [negativeTime_pull sD hD f hf e hg hπ h₁] at he
  let T := cechFormComplex sX (G) 2
  have hmk (x y : T.obj 1) (hx : T.d 1 x = 0) (hy : T.d 1 y = 0) (hxy : x = y) :
      T.mkH 1 x hx = T.mkH 1 y hy := by subst y; rfl
  exact hmk _ _ _ _ he.symm

end Ambient

end CycleQ2IncidenceSupported.Hyperplane
end

#print axioms CycleQ2IncidenceSupported.Hyperplane.pencil_T
#print axioms CycleQ2IncidenceSupported.Hyperplane.logClass_eq
#print axioms CycleQ2IncidenceSupported.Hyperplane.logClass_restriction

end
