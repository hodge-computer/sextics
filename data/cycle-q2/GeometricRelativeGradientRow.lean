import Proposal.GeometricMarkedRelativeResidue
import Mathlib.RingTheory.Unramified.Basic
import Proposal.GeometricRelativeColumnCharts
import Proposal.GeometricRelativeHodgePullback
import Proposal.GeometricWeightedChartSectionAlgebra

/-!
# The relative gradient class under a change of coefficients

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

/-! Changing the coefficient ring by a quotient on the actual Čech complex of relative forms. -/

noncomputable section
namespace CycleQ2RelativeCoefficientQuotient
open CycleQ2MarkedRelativeResidue.OverRing (relative)
open HodgeComputer.CechDeRham
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
  [Algebra A B] [Algebra R B] [IsScalarTower R A B]

theorem relative_bijective_of_formallyUnramified [Algebra.FormallyUnramified R A] (n : ℕ) :
    Function.Bijective (relative (A := B) R A n) := by
  have hi : Function.Injective (KaehlerDifferential.map R A B B) := by
    apply LinearMap.ker_eq_bot.mp
    rw [← KaehlerDifferential.range_mapBaseChange]
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  let f := LinearEquiv.ofBijective (KaehlerDifferential.map R A B B)
    ⟨hi, KaehlerDifferential.map_surjective R A B⟩
  exact ⟨exteriorPower.map_injective (n := n) f.symm.toLinearMap (by apply LinearMap.ext; intro a; exact f.symm_apply_apply a),
    exteriorPower.map_surjective (n := n) f.surjective⟩

theorem relative_bijective_of_surjective (h : Function.Surjective (algebraMap R A)) (n : ℕ) :
    Function.Bijective (relative (A := B) R A n) := by
  let : Algebra.FormallyUnramified R A :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId R A) h
  exact relative_bijective_of_formallyUnramified n

private theorem underlying (n : ℕ) (v : deRhamModule R B n) :
    (relative R A n v).val = ExteriorAlgebra.map (KaehlerDifferential.map R A B B) v.val := by
  let f := KaehlerDifferential.map R A B B
  have h : (Submodule.subtype _) ∘ₗ (exteriorPower.map n f) =
      (ExteriorAlgebra.map f).toLinearMap ∘ₗ (Submodule.subtype _) := by
    apply exteriorPower.linearMap_ext
    ext t
    simp [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def]
  exact LinearMap.congr_fun h v

variable {C : Type} [CommRing C] [Algebra R C] [Algebra A C] [IsScalarTower R A C]

/-- Naturality in the algebra of sections when the constants change. -/
theorem relative_map (g : B →ₐ[A] C) (n : ℕ) (v : deRhamModule R B n) :
    relative R A n (deRhamMap (g.restrictScalars R) n v) =
      deRhamMap g n (relative R A n v) := by
  let b := KaehlerDifferential.map R A B B
  let c := KaehlerDifferential.map R A C C
  have h (ω : Ω[B⁄R]) : c (kaehlerMap (g.restrictScalars R) ω) = kaehlerMap g (b ω) := by
    have hm : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨x, rfl⟩
      simp only [b, c, kaehlerMap_D, KaehlerDifferential.map_D]
      rfl
    · simp
    · intro x y _ _ hx hy; simp only [map_add, hx, hy]
    · intro x w _ hw; simp only [kaehlerMap_smul, map_smul, hw]; rfl
  have e (x : DeRhamAlg R B) :
      ExteriorAlgebra.map c (deRhamAlgMap (g.restrictScalars R) x) =
        deRhamAlgMap g (ExteriorAlgebra.map b x) := by
    induction x using ExteriorAlgebra.induction with
    | algebraMap z => simp
    | ι w => simp only [deRhamAlgMap_ι, ExteriorAlgebra.map_apply_ι, h]
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x y hx hy => simp only [map_mul, hx, hy]
  apply Subtype.ext
  rw [underlying]
  change ExteriorAlgebra.map c (deRhamAlgMap (g.restrictScalars R) v.val) =
    deRhamAlgMap g (relative R A n v).val
  rw [underlying]
  exact e v.val

section Sections
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
variable {R A : Type} [CommRing R] [CommRing A] (a : R →+* A)
  {X : Scheme} (s : X ⟶ Spec (CommRingCat.of A)) (W : X.Opens)

theorem section_scalars :
    secStrHom (s ≫ Spec.map (CommRingCat.ofHom a)) W = (secStrHom s W).comp a := by
  apply congrArg CommRingCat.Hom.hom
  change (Scheme.ΓSpecIso _).inv ≫ _ = CommRingCat.ofHom a ≫ (Scheme.ΓSpecIso _).inv ≫ _
  rw [Scheme.ΓSpecIso_inv_naturality_assoc]
  congr 1

/-- Relative forms on each scheme open are unchanged on replacing the
coefficient ring by a quotient through which the structure morphism factors. -/
def quotientForms (ha : Function.Surjective a) (n : ℕ) :
    deRhamSec (s ≫ Spec.map (CommRingCat.ofHom a)) W n ≃+ deRhamSec s W n := by
  letI : Algebra R A := a.toAlgebra
  letI : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let : IsScalarTower R A (Sec s W) := IsScalarTower.of_algebraMap_eq' (section_scalars a s W)
  exact (LinearEquiv.ofBijective _ (relative_bijective_of_surjective (B := Sec s W) (A := A) (R := R) ha n)).toAddEquiv

variable {U V : X.Opens} (h : U ≤ V)
theorem quotientForms_res (ha : Function.Surjective a) (n : ℕ)
    (v : deRhamSec (s ≫ Spec.map (CommRingCat.ofHom a)) V n) :
    quotientForms a s U ha n (deRhamSecRes _ h n v) =
      deRhamSecRes s h n (quotientForms a s V ha n v) := by
  let : Algebra R A := a.toAlgebra
  let : Algebra R (Sec s V) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) V
  let : Algebra R (Sec s U) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) U
  let : IsScalarTower R A (Sec s V) := IsScalarTower.of_algebraMap_eq' (section_scalars a s V)
  let : IsScalarTower R A (Sec s U) := IsScalarTower.of_algebraMap_eq' (section_scalars a s U)
  exact relative_map (R := R) (secRes s h) n v

variable {m : ℕ} (opens : Fin m → X.Opens) (ha : Function.Surjective a)

def quotientRow (p q : ℕ) (v : cechObj (s ≫ Spec.map (CommRingCat.ofHom a)) opens p q) :
    cechObj s opens p q :=
  fun α => quotientForms a s (opensInter opens α) ha p (v α)

theorem quotientRow_differential (p q : ℕ) (v : cechObj (s ≫ Spec.map (CommRingCat.ofHom a)) opens p q) :
    cechDiff s opens p q (quotientRow a s opens ha p q v) =
      quotientRow a s opens ha p (q+1) (cechDiff _ opens p q v) := by
  funext α
  change (∑ k : Fin (q+2), (-1 : ℤ)^k.val • deRhamSecRes s (opensInter_le_face opens α k) p
      (quotientForms a s _ ha p (v (α ∘ k.succAbove)))) =
    quotientForms a s _ ha p (∑ k : Fin (q+2), (-1 : ℤ)^k.val •
      deRhamSecRes _ (opensInter_le_face opens α k) p (v (α ∘ k.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, quotientForms_res]

theorem quotientRow_bijective (p q : ℕ) :
    Function.Bijective (quotientRow a s opens ha p q) := by
  constructor
  · intro x y h
    funext α
    exact (quotientForms a s _ ha p).injective (congrFun h α)
  · intro y
    refine ⟨fun α => (quotientForms a s _ ha p).symm (y α), ?_⟩
    exact funext fun α => (quotientForms a s _ ha p).apply_symm_apply (y α)

/-- Changing to a quotient ring of constants preserves and reflects Čech boundaries. -/
theorem quotientRow_boundary_iff (p q : ℕ)
    (v : cechObj (s ≫ Spec.map (CommRingCat.ofHom a)) opens p (q+1)) :
    (∃ x, cechDiff s opens p q x = quotientRow a s opens ha p (q+1) v) ↔
      ∃ y, cechDiff _ opens p q y = v := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := (quotientRow_bijective a s opens ha p q).surjective x
    rw [quotientRow_differential] at hx
    exact ⟨y, (quotientRow_bijective a s opens ha p (q+1)).injective hx⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, quotientRow_differential a s opens ha p q y⟩

end Sections

end CycleQ2RelativeCoefficientQuotient

end

/-! The coefficient-relative Čech class on the normalized gradient charts of the projective sextic. -/

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase equation coordinateOpen equation_homogeneous)
open CycleQ2GenericDoublePoleAtlas (indices chartIndex normalIndex)
open CycleQ2WeightedChartTransition (gradientOpen gradientOpen_le evaluateAlg)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2MarkedColumnSpread (upperNumerator)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)

abbrev patch (i : Fin 16) := gradientOpen φ (chartIndex i) (indices i).2
abbrev coords (a : Fin 4) (W : (threefold φ).Opens) (ha : W ≤ coordinateOpen φ a) :=
  fun j : Fin 5 => evaluateAlg φ a W ha (X j)
abbrev invs (a : Fin 4) (W : (threefold φ).Opens) (ha : W ≤ coordinateOpen φ a) :=
  fun j : Fin 5 => Ring.inverse (evaluateAlg φ a W ha (pderiv j (equation φ)))

private theorem eval_eq (a : Fin 4) (W : (threefold φ).Opens) (ha : W ≤ coordinateOpen φ a) :
    aeval (coords φ a W ha) = evaluateAlg φ a W ha :=
  (aeval_unique (evaluateAlg φ a W ha)).symm

private theorem unit_eq (a : Fin 4) (W : (threefold φ).Opens) (ha : W ≤ coordinateOpen φ a)
    (i : Fin 16) (hi : W ≤ patch φ i) :
    invs φ a W ha (normalIndex i) * aeval (coords φ a W ha) (pderiv (normalIndex i) (equation φ)) = 1 := by
  rw [eval_eq]
  exact Ring.inverse_mul_cancel _ (CycleQ2WeightedChartTransition.normal_unit_in_frame φ (chartIndex i) a (indices i).2 W ha hi)

private theorem numerator_weight (n : Fin 33) : (numerator φ n).IsWeightedHomogeneous geometricWeight 6 := by
  intro m hm
  apply (weightedHomogeneousComponent_isWeightedHomogeneous (w := geometricWeight) 6 _ : (upperNumerator n).IsWeightedHomogeneous geometricWeight 6)
  intro h
  apply hm
  simpa only [numerator, coeff_map, upperNumerator] using (congrArg φ h).trans (map_zero φ)

def edge (n : Fin 33) (a : Fin 4) (W : (threefold φ).Opens) (ha : W ≤ coordinateOpen φ a)
    (i j : Fin 16) : deRhamSec (toBase φ) W 2 :=
  CycleQ2WeightedCechEdges.OverRing.edgeForm R geometricWeight (coords φ a W ha) (invs φ a W ha)
    (aeval (coords φ a W ha) (numerator φ n)) (normalIndex i) (normalIndex j)

/-- The normalized projective-chart expression uses the same relative edge
that specializes at both the marked point and the generic point. -/
theorem edge_eq_chart (n : Fin 33) (a : Fin 4) (W : (threefold φ).Opens)
    (ha : W ≤ coordinateOpen φ a) (i j : Fin 16) :
    edge φ n a W ha i j = chartEdge φ (coords φ a W ha) n (normalIndex i) (normalIndex j) := by
  have h : invs φ a W ha = inverseNormal φ (coords φ a W ha) := by
    funext l
    unfold invs inverseNormal
    rw [← pderiv_map, eval_eq]
    rfl
  rw [edge, h]
  rfl

private theorem change_frame (n : Fin 33) (a b : Fin 4) (W U : (threefold φ).Opens)
    (ha : W ≤ coordinateOpen φ a) (hb : U ≤ coordinateOpen φ b) (h : U ≤ W)
    (i j : Fin 16) (hi : W ≤ patch φ i) (hj : W ≤ patch φ j) :
    deRhamSecRes (toBase φ) h 2 (edge φ n a W ha i j) = edge φ n b U hb i j := by
  let z : (Sec (toBase φ) U)ˣ := CycleQ2HodgeTwistRatios.transition φ a b U (h.trans ha) hb
  refine CycleQ2WeightedCechEdges.OverRing.edgeForm_changeFrame R (secRes (toBase φ) h) z
    (coords φ a W ha) (invs φ a W ha) (coords φ b U hb) (invs φ b U hb) ?_ (equation φ) (numerator φ n) (equation_homogeneous φ) (numerator_weight φ n) (normalIndex i) (normalIndex j)
    (unit_eq φ a W ha i hi) (unit_eq φ a W ha j hj) (unit_eq φ b U hb i (h.trans hi)) (unit_eq φ b U hb j (h.trans hj))
  · funext l
    exact (CycleQ2WeightedChartTransition.evaluate_restrict φ a W ha U h (X l)).trans
      (CycleQ2WeightedChartTransition.coordinates_change φ a b U (h.trans ha) hb l)

private theorem frame_le (i : Fin 16) {W : (threefold φ).Opens} (hi : W ≤ patch φ i) :
    W ≤ coordinateOpen φ (chartIndex i) := hi.trans (gradientOpen_le φ _ _)

def ordered (n : Fin 33) (i j : Fin 16) (W : (threefold φ).Opens) (hi : W ≤ patch φ i) (_hj : W ≤ patch φ j) :=
  edge φ n (chartIndex i) W (frame_le φ i hi) i j

theorem restrict_ordered (n : Fin 33) (i j : Fin 16) (W U : (threefold φ).Opens)
    (hi : W ≤ patch φ i) (hj : W ≤ patch φ j) (h : U ≤ W) :
    deRhamSecRes (toBase φ) h 2 (ordered φ n i j W hi hj) = ordered φ n i j U (h.trans hi) (h.trans hj) :=
  change_frame φ n _ _ W U _ _ h _ _ hi hj

theorem triangle (n : Fin 33) (i j k : Fin 16) (W : (threefold φ).Opens)
    (hi : W ≤ patch φ i) (hj : W ≤ patch φ j) (hk : W ≤ patch φ k) :
    ordered φ n j k W hj hk - ordered φ n i k W hi hk + ordered φ n i j W hi hj = 0 := by
  let a := chartIndex i
  let ha := frame_le φ i hi
  have e := change_frame φ n (chartIndex j) a W W (frame_le φ j hj) ha le_rfl j k hj hk
  rw [deRhamSecRes_id, LinearMap.id_apply] at e
  change edge φ n (chartIndex j) W _ j k - edge φ n a W ha i k + edge φ n a W ha i j = 0
  rw [e]
  let hF : aeval (coords φ a W ha) (equation φ) = 0 := by
    rw [eval_eq]; exact CycleQ2WeightedChartTransition.evaluate_equation φ a W ha
  have hu (l : Fin 16) (hl : W ≤ patch φ l) :
      IsUnit (aeval (coords φ a W ha) (MvPolynomial.map φ (pderiv (normalIndex l) CycleQ2GenericSexticGradient.universalF))) := by
    rw [← pderiv_map, eval_eq]
    exact CycleQ2WeightedChartTransition.normal_unit_in_frame φ (chartIndex l) a (indices l).2 W ha hl
  simp only [edge_eq_chart]
  exact chart_triangle φ (coords φ a W ha) n _ _ _ hF (hu i hi) (hu j hj) (hu k hk)

def row (n : Fin 33) : cechObj (toBase φ) (patch φ) 2 1 :=
  fun α => ordered φ n (α 0) (α 1) _ (opensInter_le _ α 0) (opensInter_le _ α 1)

/-- On a double overlap the specialized row can be evaluated in any
coordinate frame containing the overlap. -/
theorem row_change_base_in_frame (n : Fin 33) (α : Fin 2 → Fin 16)
    (a : Fin 4) (ha : opensInter (patch φ) α ≤ coordinateOpen φ a)
    {L S : Type} [CommRing L] [CommRing S] [Algebra R L] [Algebra L S] [Algebra R S]
    [IsScalarTower R L S] (g : Sec (toBase φ) (opensInter (patch φ) α) →ₐ[R] S) :
    CycleQ2MarkedRelativeResidue.OverRing.relative R L 2 (deRhamMap g 2 (row φ n α)) =
      chartEdge ((algebraMap R L).comp φ)
        (g ∘ coords φ a _ ha)
        n (normalIndex (α 0)) (normalIndex (α 1)) := by
  let W := opensInter (patch φ) α
  have unit_normal (j : Fin 2) :
      IsUnit (aeval (coords φ a W ha) (MvPolynomial.map φ (pderiv (normalIndex (α j))
        CycleQ2GenericSexticGradient.universalF))) := by
    rw [← pderiv_map, eval_eq]
    exact CycleQ2WeightedChartTransition.normal_unit_in_frame φ _ a _ W ha (opensInter_le _ α j)
  have h := change_frame φ n (chartIndex (α 0)) a W W
    (frame_le φ (α 0) (opensInter_le _ α 0)) ha le_rfl _ _
    (opensInter_le _ α 0) (opensInter_le _ α 1)
  rw [deRhamSecRes_id, LinearMap.id_apply] at h
  change CycleQ2MarkedRelativeResidue.OverRing.relative R L 2
    (deRhamMap g 2 (edge φ n (chartIndex (α 0)) W _ (α 0) (α 1))) = _
  rw [h, edge_eq_chart]
  exact change_base φ _ g n _ _ (unit_normal 0) (unit_normal 1)

/-- Pulling the projective row to another coefficient algebra evaluates its two
normalized coordinates on the very same overlap. -/
theorem row_change_base (n : Fin 33) (α : Fin 2 → Fin 16)
    {L S : Type} [CommRing L] [CommRing S] [Algebra R L] [Algebra L S] [Algebra R S]
    [IsScalarTower R L S] (g : Sec (toBase φ) (opensInter (patch φ) α) →ₐ[R] S) :
    CycleQ2MarkedRelativeResidue.OverRing.relative R L 2 (deRhamMap g 2 (row φ n α)) =
      chartEdge ((algebraMap R L).comp φ)
        (g ∘ coords φ (chartIndex (α 0)) _ (frame_le φ (α 0) (opensInter_le _ α 0)))
        n (normalIndex (α 0)) (normalIndex (α 1)) :=
  row_change_base_in_frame φ n α (chartIndex (α 0))
    (frame_le φ (α 0) (opensInter_le _ α 0)) g

/-- Evaluate the row in the relative differentials of a scheme over a
quotient of the original coefficient ring. -/
theorem row_over_quotient (n : Fin 33) (α : Fin 2 → Fin 16)
    {L : Type} [CommRing L] (a : R →+* L) (ha : Function.Surjective a)
    {X : Scheme} (s : X ⟶ Spec (CommRingCat.of L)) (W : X.Opens)
    (g : Sec (toBase φ) (opensInter (patch φ) α) →ₐ[R] Sec (s ≫ Spec.map (CommRingCat.ofHom a)) W) :
    CycleQ2RelativeCoefficientQuotient.quotientForms a s W ha 2 (deRhamMap g 2 (row φ n α)) =
      chartEdge (B := Sec s W) (a.comp φ) (g ∘ coords φ (chartIndex (α 0)) _ (frame_le φ (α 0) (opensInter_le _ α 0)))
        n (normalIndex (α 0)) (normalIndex (α 1)) := by
  let : Algebra R L := a.toAlgebra
  let : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let : IsScalarTower R L (Sec s W) :=
    IsScalarTower.of_algebraMap_eq' (CycleQ2RelativeCoefficientQuotient.section_scalars a s W)
  exact row_change_base (L := L) (S := Sec s W) φ n α g

/-- The formula persists on the full preimage of each overlap under a scheme
morphism whose structure map factors through the quotient of coefficients. -/
theorem pull_row_over_quotient (n : Fin 33) (α : Fin 2 → Fin 16)
    {L : Type} [CommRing L] (a : R →+* L) (ha : Function.Surjective a)
    {X : Scheme} (s : X ⟶ Spec (CommRingCat.of L)) (f : X ⟶ threefold φ)
    (hf : f ≫ toBase φ = s ≫ Spec.map (CommRingCat.ofHom a)) :
    let U := fun i => f ⁻¹ᵁ patch φ i
    let g := CycleQ2RelativeHodgePullback.preimageSections hf (patch φ) α
    CycleQ2RelativeCoefficientQuotient.quotientRow a s U ha 2 1
      (CycleQ2RelativeHodgePullback.pull hf U (patch φ) id (fun _ => le_rfl) 2 1 (row φ n)) α =
      chartEdge (B := Sec s (opensInter U α)) (a.comp φ)
        (g ∘ coords φ (chartIndex (α 0)) _ (frame_le φ (α 0) (opensInter_le _ α 0)))
        n (normalIndex (α 0)) (normalIndex (α 1)) := by
  exact row_over_quotient φ n α a ha s _
    (CycleQ2RelativeHodgePullback.preimageSections hf (patch φ) α)

theorem closed (n : Fin 33) : cechDiff (toBase φ) (patch φ) 2 1 (row φ n) = 0 := by
  funext α
  change (∑ k : Fin 3, (-1 : ℤ)^k.val • deRhamSecRes (toBase φ)
    (opensInter_le_face (patch φ) α k) 2 ((row φ n) (α ∘ k.succAbove))) = 0
  rw [Fin.sum_univ_three]
  simp only [row, restrict_ordered]
  change (1 : ℤ) • ordered φ n (α 1) (α 2) _ _ _ + (-1 : ℤ) • ordered φ n (α 0) (α 2) _ _ _ +
    (1 : ℤ) • ordered φ n (α 0) (α 1) _ _ _ = 0
  simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using
    triangle φ n (α 0) (α 1) (α 2) (opensInter (patch φ) α) (opensInter_le _ α 0)
      (opensInter_le _ α 1) (opensInter_le _ α 2)

/-- The coherent Čech class on the union of the sixteen gradient patches. -/
def hodgeClass (n : Fin 33) :=
  (cechCohomComplex (toBase φ) (patch φ) 2).mkH 1 (row φ n) (closed φ n)

end CycleQ2RelativeColumn

end
