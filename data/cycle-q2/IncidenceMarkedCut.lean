import Proposal.IncidenceFiberTrace

/-!
# Splitting the Laurent overlap of the marked incidence pencil

Use the sections on the actual generic curve with the scalar action
from its projection to the time field. The pencil gives a compatible
Laurent algebra. Smoothness supplies reducedness, and the dimension
of the generic curve gives faithfulness over the Laurent ring.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePencilSplit

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceBoundaryProjection (U₀ Uinf overlapAlgebra overlap_finite
  overlap_injective affine_overlap)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2ProjectiveLineStructure (structureMap)
open CycleQ2IncidenceTimeTrace (overlap_timeScalar)
open CycleQ2LiteralIncidenceRelativeNormalization (reduced_of_smooth_over_domain)
open scoped LaurentPolynomial
open TopologicalSpace Topology

private theorem generic_of_minimal {X : Scheme.{0}} {V : X.Opens} (h : IsAffineOpen V)
    (x : PrimeSpectrum Γ(X,V)) (hx : x.asIdeal ∈ minimalPrimes Γ(X,V)) :
    h.fromSpec x ∈ genericPoints X := by
  let C : irreducibleComponents X :=
    ⟨irreducibleComponent (h.fromSpec x), irreducibleComponent_mem_irreducibleComponents _⟩
  let y := genericPoints.ofComponent C
  have hy : y.val ⤳ h.fromSpec x :=
    (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
  obtain ⟨z, hz⟩ : ∃ z : PrimeSpectrum Γ(X,V), h.fromSpec z = y.val :=
    hy.mem_open h.fromSpec.isOpenEmbedding.isOpen_range (Set.mem_range_self x)
  have hzx : z ≤ x := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mpr
    apply h.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
    rw [hz]
    exact hy
  have he : z = x := by
    rw [minimalPrimes_eq_minimals] at hx
    exact le_antisymm hzx (hx.2 z.isPrime hzx)
  subst z
  rw [hz]
  exact y.property

section Pencil

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  (sL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) (hL : sL = specBase k L)
  {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of L))
  (f : X ⟶ pullback sL (structureMap k)) (hf : f ≫ pullback.fst sL (structureMap k) = p)

local notation "A" => L[T;T⁻¹]
local notation "O" => U₀ sL f ⊓ Uinf sL f
local notation "B" => Sec p (O)

omit [Algebra k L] in
include hf in
private theorem pencil_over : f ≫ pullback.fst sL (structureMap k) ≫ sL = p ≫ sL := by
  rw [← Category.assoc, hf]

/-- The Laurent algebra on the sections with their time-field scalars. -/
@[instance_reducible] def pencilAlgebra : Algebra (A) (B) :=
  overlapAlgebra sL hL f (pencil_over sL p f hf)

local notation "alg" => pencilAlgebra sL hL p f hf

theorem pencil_tower :
    letI := (alg)
    IsScalarTower L (A) (B) := by
  let := (alg)
  apply IsScalarTower.of_algebraMap_eq
  intro d
  have h := overlap_timeScalar sL hL f (pencil_over sL p f hf) d
  rw [hf] at h
  exact h.symm

variable [IsFinite f]

/-- The prescribed open pulled back to the spectrum of the affine overlap. -/
def pencilPrimes (U : X.Opens) : Set (PrimeSpectrum (B)) :=
  ((affine_overlap sL f).fromSpec ⁻¹ᵁ U : (Spec Γ(X, (O))).Opens).1

/-- Choose a constant cut in the prescribed open using
the same Laurent algebra as in the two-chart integration. -/
theorem split_pencil [Infinite k] [CharZero L] [SmoothOfRelativeDimension 1 p]
    (hd : 1 ≤ topologicalKrullDim X)
    (E : Type) [Field E] [Algebra L E] [IsAlgClosed E] (U : X.Opens)
    (hg : letI := (alg)
          ∀ x : PrimeSpectrum (B), x.asIdeal.under (A) = ⊥ → x ∈ pencilPrimes sL p f U) :
    letI := (alg)
    ∃ u : kˣ, SplitCut L (B) E (algebraMap L E (algebraMap k L u)) (pencilPrimes sL p f U) := by
  let := (alg)
  let := pencil_tower sL hL p f hf
  let : Module.Finite (A) (B) := overlap_finite sL hL f (pencil_over sL p f hf)
  let : AlgebraicGeometry.IsReduced X := reduced_of_smooth_over_domain 1 p
  let : _root_.IsReduced (B) := inferInstanceAs (_root_.IsReduced Γ(X, (O)))
  have hi : Function.Injective (algebraMap (A) (B)) :=
    overlap_injective sL hL f (pencil_over sL p f hf) hd
  exact exists_split_cut k (F := E) hi (pencilPrimes sL p f U)
    ((affine_overlap sL f).fromSpec ⁻¹ᵁ U).isOpen hg

/-- It suffices to check the prescribed open at the generic points of
the curve. A prime over zero is minimal in the finite Laurent algebra. -/
theorem split_at_generics [Infinite k] [CharZero L] [SmoothOfRelativeDimension 1 p]
    (hd : 1 ≤ topologicalKrullDim X)
    (E : Type) [Field E] [Algebra L E] [IsAlgClosed E] (U : X.Opens)
    (hg : ∀ x ∈ genericPoints X, x ∈ U) :
    letI := (alg)
    ∃ u : kˣ, SplitCut L (B) E (algebraMap L E (algebraMap k L u)) (pencilPrimes sL p f U) := by
  let := (alg)
  let : Algebra.IsIntegral (A) (B) :=
    CycleQ2IncidenceBoundaryProjection.overlap_integral sL hL f (pencil_over sL p f hf)
  apply split_pencil sL hL p f hf hd E U
  intro x hx
  have hm := Ideal.IsIntegral.mem_minimalPrimes_map_under (R := A) x.asIdeal
  rw [hx, Ideal.map_bot] at hm
  exact hg _ (generic_of_minimal (affine_overlap sL f) x hm)

end Pencil

open scoped TensorProduct

/-- The quotient by a single equation on the affine overlap, including
the condition on the images of all its prime ideals. -/
def SplitEquation (L E R : Type) [Field L] [Field E] [CommRing R]
    [Algebra L E] [Algebra L R] (w : R) (U : Set (PrimeSpectrum R)) : Prop :=
  let I := Ideal.span ({(1 : E) ⊗ₜ[L] w} : Set (E ⊗[L] R))
  let π := Ideal.Quotient.mkₐ E I
  (∃ ι : Type, Finite ι ∧ Nonempty ι ∧ Nonempty (((E ⊗[L] R) ⧸ I) ≃ₐ[E] (ι → E))) ∧
    ∀ x : PrimeSpectrum ((E ⊗[L] R) ⧸ I), PrimeSpectrum.comap (π.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := L) (A := E) (B := R)).toRingHom) x ∈ U

private theorem split_equation_of_cut {L E R : Type} [Field L] [Field E] [CommRing R]
    [Algebra L E] [Algebra L R] [Algebra L[T;T⁻¹] R] {t : E} {U : Set (PrimeSpectrum R)}
    (hc : SplitCut L R E t U) {w : R} (heq : cut L R t = (1 : E) ⊗ₜ[L] w) :
    SplitEquation L E R w U := by
  let I := Ideal.span ({(1 : E) ⊗ₜ[L] w} : Set (E ⊗[L] R))
  exact sections_of_split hc (Ideal.Quotient.mkₐ E I) (Ideal.Quotient.mkₐ_surjective E I)
    (by rw [heq]; exact Ideal.Quotient.mkₐ_ker E I)

section Equations

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold grade toBase cone coefficient)
open CycleQ2HodgeBoundaryPencil (linearOpen linearOpen_affine linearCombination
  linearCombination_homogeneous ratio)
open CycleQ2WeightedChartTransition (secStrHom_of_specFactor)
open CycleQ2IncidenceSupported.Hyperplane (equation pencil_zero pencil_T)
open CycleQ2RelativeHodgePencil (lineMap)
open HomogeneousLocalization

variable {k : Type} [Field k] [Infinite k] (φ : CoeffRing →+* k) (a b : Fin 4 → k)

local notation "z" => linearCombination φ a
local notation "V" => linearOpen φ a
local notation "G" => grade φ

private def chartScalar : k →+* Away (G) (z) :=
  (fromZeroRingHom (G) (Submonoid.powers (z))).comp (coefficient φ)

private theorem chartScalar_section :
    (Proj.awayToSection (G) (z)).hom.comp (chartScalar φ a) = secStrHom (toBase φ) (V) := by
  apply secStrHom_of_specFactor _ _ (linearOpen_affine φ a)
  let e := Proj.basicOpenIsoSpec (G) (z) (linearCombination_homogeneous φ a) (by decide)
  change (V).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (chartScalar φ a) ≫
    Proj.awayToSection (G) (z)) = _
  erw [Spec.map_comp, ← Category.assoc]
  change e.hom ≫ Spec.map (CommRingCat.ofHom (chartScalar φ a)) = _
  have he : e.inv ≫ (V).ι ≫ toBase φ = Spec.map (CommRingCat.ofHom (chartScalar φ a)) := by
    change e.inv ≫ (Proj.basicOpen (G) (z)).ι ≫
      Proj.toSpecZero (G) ≫ Spec.map (CommRingCat.ofHom (coefficient φ)) = _
    rw [Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  rw [← he, Iso.hom_inv_id_assoc]
  rfl

private def linearFraction (b : Fin 4 → k) : Away (G) (z) :=
  Away.mk (G) (linearCombination_homogeneous φ a) 1 (linearCombination φ b)
    (by simpa using linearCombination_homogeneous φ b)

private theorem linearFraction_cut (u : k) :
    linearFraction φ a (b - u • a) = linearFraction φ a b - chartScalar φ a u := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_sub]
  let d : Submonoid.powers (z) := ⟨(z) ^ 1, by use 1⟩
  change Localization.mk (linearCombination φ (b - u • a)) d =
    Localization.mk (linearCombination φ b) d - Localization.mk (algebraMap k (cone φ) u) 1
  rw [Localization.sub_mk, Submonoid.coe_one, mul_one, one_mul, map_sub, map_smul]
  congr 2
  change u • (z) = (z) ^ 1 * algebraMap k (cone φ) u
  rw [pow_one, mul_comm]
  exact Algebra.smul_def u (linearCombination φ a)

theorem ratio_cut (u : k) :
    ratio φ a (b - u • a) (V) le_rfl =
      ratio φ a b (V) le_rfl - secToΓ (toBase φ) (V) (secStrHom (toBase φ) (V) u) := by
  rw [← chartScalar_section]
  simp only [ratio]
  exact (congrArg (Proj.awayToSection (G) (z)).hom (linearFraction_cut φ a b u)).trans
    (map_sub (Proj.awayToSection (G) (z)).hom _ _)

variable {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)} {φ}
    (q : X ⟶ threefold φ) (hq : q ≫ toBase φ = sX)

include hq in
theorem equation_cut {W : X.Opens} (ha : W ≤ q ⁻¹ᵁ linearOpen φ a) (u : k) :
    equation sX q ha (b - u • a) = equation sX q ha b - algebraMap k (Sec sX W) u := by
  let g := secPullback hq ha
  let θ := (secToΓ (toBase φ) (linearOpen φ a)).symm
  have e := congrArg θ (ratio_cut φ a b u)
  rw [map_sub, RingEquiv.symm_apply_apply] at e
  change g (θ (ratio φ a (b - u • a) (linearOpen φ a) le_rfl)) =
    g (θ (ratio φ a b (linearOpen φ a) le_rfl)) - algebraMap k _ u
  rw [e, map_sub]
  exact congrArg (fun r : Sec sX W => equation sX q ha b - r) (g.commutes u)

variable {L : Type} [Field L] [Algebra k L]
  (sL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) (hL : sL = specBase k L)
  (p : X ⟶ Spec (CommRingCat.of L)) (f : X ⟶ pullback sL (structureMap k)) [IsFinite f]
  (hf : f ≫ pullback.fst sL (structureMap k) = p)
  (h : ∀ x, q x ∈ linearOpen φ a ⊔ linearOpen φ b)
  (he : f ≫ pullback.snd sL (structureMap k) = lineMap φ q a b h)

local notation "O" => U₀ sL f ⊓ Uinf sL f
local notation "B" => Sec p (O)
local notation "A" => L[T;T⁻¹]
local notation "alg" => pencilAlgebra sL hL p f hf
local notation "ha" =>
  le_trans (inf_le_left (b := Uinf sL f)) (le_of_eq (pencil_zero sL f q a b h he))

include he in
/-- The pencil parameter equals the ratio of the two defining linear
forms on the overlap, with the time scalar coming from the curve. -/
theorem pencil_difference (hp : q ≫ toBase φ = p ≫ sL) (u : k) :
    letI := (alg)
    algebraMap (A) (B) (LaurentPolynomial.T 1) - algebraMap L (B) (algebraMap k L u) =
      equation (p ≫ sL) q (ha) (b - u • a) := by
  let := (alg)
  let := pencil_tower sL hL p f hf
  have ht : algebraMap (A) (B) (LaurentPolynomial.T 1) = equation (p ≫ sL) q (ha) b :=
    pencil_T sL hL f (pencil_over sL p f hf) q a b h he
  have hc : algebraMap L (B) (algebraMap k L u) = algebraMap k (Sec (p ≫ sL) (O)) u := by
    rw [IsScalarTower.algebraMap_apply L (A) (B),
      ← IsScalarTower.algebraMap_apply k L (A)]
    exact (CycleQ2IncidenceBoundaryProjection.overlapHom sL hL f (pencil_over sL p f hf)).commutes u
  rw [equation_cut a b q hp]
  exact congrArg₂ (fun x y : B => x - y) ht hc

include he in
/-- The geometric cut generator is the base change of the equation of
the hyperplane with coefficients in the original ground field. -/
theorem cut_equation (hp : q ≫ toBase φ = p ≫ sL) (u : k) (E : Type) [Field E] [Algebra L E] :
    letI := (alg)
    cut L (B) (algebraMap L E (algebraMap k L u)) =
      (1 : E) ⊗ₜ[L] (show B from equation (p ≫ sL) q (ha) (b - u • a)) := by
  let := (alg)
  let g : (B) →ₐ[L] E ⊗[L] B := Algebra.TensorProduct.includeRight
  let i : E →ₐ[L] E ⊗[L] B := Algebra.TensorProduct.includeLeft
  change g (algebraMap (A) (B) (LaurentPolynomial.T 1)) - i (algebraMap L E (algebraMap k L u)) =
    g (equation (p ≫ sL) q (ha) (b - u • a))
  rw [← pencil_difference a b q sL hL p f hf h he hp u, map_sub, g.commutes, i.commutes]

include he in
omit [Algebra k L] [IsFinite f] in
/-- A nonzero finite parameter excludes both ends of the pencil. -/
theorem cut_in_overlap (u : kˣ) (x : X)
    (hx : q x ∉ linearOpen φ (b - (u : k) • a)) :
    x ∈ U₀ sL f ⊓ Uinf sL f := by
  rw [pencil_zero sL f q a b h he,
    CycleQ2IncidenceSupported.Hyperplane.pencil_inf sL f q a b h he]
  let J := (q x).asHomogeneousIdeal.toIdeal.restrictScalars k
  have hc : linearCombination φ b - (u : k) • linearCombination φ a ∈ J := by
    rw [← map_smul, ← map_sub]
    exact not_not.mp hx
  have hor : linearCombination φ a ∉ J ∨ linearCombination φ b ∉ J := h x
  have h₀ : linearCombination φ a ∉ J := by
    intro ha'
    exact (hor.resolve_left (not_not.mpr ha')) (by
      simpa only [sub_add_cancel] using J.add_mem hc (J.smul_mem (u : k) ha'))
  refine ⟨h₀, ?_⟩
  intro hb
  apply h₀
  have hm : (u : k) • linearCombination φ a ∈ J := by
    simpa only [sub_sub_cancel] using J.sub_mem hb hc
  simpa only [smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul] using
    J.smul_mem (u : k)⁻¹ hm

include he in
theorem split_linear_cut (hp : q ≫ toBase φ = p ≫ sL)
    (E : Type) [Field E] [Algebra L E] (U : X.Opens) (u : kˣ)
    (hc : letI := (alg)
          SplitCut L (B) E (algebraMap L E (algebraMap k L u)) (pencilPrimes sL p f U)) :
    SplitEquation L E (B) (equation (p ≫ sL) q (ha) (b - (u : k) • a)) (pencilPrimes sL p f U) := by
  let := (alg)
  exact split_equation_of_cut hc (cut_equation a b q sL hL p f hf h he hp u E)

end Equations

section Marked

open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField)
open CycleQ2GenericSmoothCurveGraph (fromTest toCurve TestSurface)
open CycleQ2IncidenceBoundaryGenericFiber (XL fromGeneric fromGeneric_base)
open CycleQ2IncidenceBoundaryDimension (generic_dimension generic_smooth)
open CycleQ2CurveGenericSections (GenericField)

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}} [IsIntegral C]
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [Nonempty (TestSurface V t a)]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))

local notation "m" => fromTest V t r j a ha
local notation "p" => 𝟙 (Scheme.Hom.image (m)) ≫ Scheme.Hom.imageι (m) ≫ toCurve V t r
local notation "L" => GenericField c
local notation "sL" => fromGeneric c ≫ c
local notation "x₂" => pullback.snd (p) (fromGeneric c)
local notation "line" => structureMap genericField

include hs in
/-- The actual marked pencil admits a split nonempty cut in any open
containing the generic points of its source. The parameter belongs to
the original coefficient field. -/
theorem split_marked (π : XL c (p) ⟶ pullback (sL) (line)) [IsFinite π]
    (hπ : π ≫ pullback.fst (sL) (line) = (x₂))
    (E : Type) [Field E] [Algebra (GenericField c) E] [IsAlgClosed E]
    (U : (XL c (p)).Opens) (hg : ∀ x ∈ genericPoints (XL c (p)), x ∈ U) :
    letI := pencilAlgebra (sL) (fromGeneric_base c) (x₂) π hπ
    ∃ u : genericFieldˣ, SplitCut L (Sec (x₂) (U₀ (sL) π ⊓ Uinf (sL) π)) E
      (algebraMap L E (algebraMap genericField L u)) (pencilPrimes (sL) (x₂) π U) := by
  let : Nonempty D :=
    ⟨pullback.fst a (curveMap toRaw V t) (Classical.arbitrary (TestSurface V t a))⟩
  have he : (p) = (m).imageι ≫ toCurve V t r := Category.id_comp _
  have : SmoothOfRelativeDimension 1 (x₂) := by
    rw [he]
    exact generic_smooth V t r c j a ha hs
  have hd : 1 ≤ topologicalKrullDim (XL c (p)) := by
    rw [he]
    exact generic_dimension V t r c j a ha hs
  exact split_at_generics (sL) (fromGeneric_base c) (x₂) π hπ hd E U hg

open CycleQ2IncidenceBoundaryProjection (spatialMap spatialMap_over)
open CycleQ2IncidenceSupported.Hyperplane (equation pencil_zero)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2RelativeHodgePencil (lineMap)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericPoint)

variable (hc : r ≫ CycleQ2LiteralIncidenceRelativeCompletion.structureMap V = c ≫ genericPoint)

local notation "q" => spatialMap V t r c hc j a ha (𝟙 (Scheme.Hom.image (m)))
local notation "x₁" => pullback.fst (p) (fromGeneric c)
local notation "πₓ" => (x₁) ≫ (q)

include hs in
/-- A hyperplane of the marked pencil cuts out a split algebra on the
actual time-field overlap. There are no further points at either end
of the pencil, and every prime of the quotient lies over the chosen open. -/
theorem marked_hyperplane_cut (π : XL c (p) ⟶ pullback (sL) (line)) [IsFinite π]
    (hπ : π ≫ pullback.fst (sL) (line) = (x₂))
    (a₀ a₁ : Fin 4 → genericField)
    (h : ∀ x, (πₓ) x ∈ linearOpen coeff a₀ ⊔ linearOpen coeff a₁)
    (he : π ≫ pullback.snd (sL) (line) = lineMap coeff (πₓ) a₀ a₁ h)
    (E : Type) [Field E] [Algebra (GenericField c) E] [IsAlgClosed E]
    (U : (XL c (p)).Opens) (hg : ∀ x ∈ genericPoints (XL c (p)), x ∈ U) :
    let O := U₀ (sL) π ⊓ Uinf (sL) π
    let h₀ : O ≤ (πₓ) ⁻¹ᵁ linearOpen coeff a₀ :=
      inf_le_left.trans (pencil_zero (sL) π (πₓ) a₀ a₁ h he).le
    ∃ u : genericFieldˣ, let b := a₁ - (u : genericField) • a₀
      (∀ x, (πₓ) x ∉ linearOpen coeff b → x ∈ O) ∧
      SplitEquation L E (Sec (x₂) O) (equation ((x₂) ≫ (sL)) (πₓ) h₀ b)
        (pencilPrimes (sL) (x₂) π U) := by
  obtain ⟨u, hu⟩ := split_marked V t r c j a ha hs π hπ E U hg
  have hp := CycleQ2IncidenceBoundaryTrace.spatial_over c (p) (q)
    (spatialMap_over V t r c hc j a ha (𝟙 (m).image)) (fromGeneric c)
  exact ⟨u, cut_in_overlap a₀ a₁ (πₓ) (sL) π h he u,
    split_linear_cut a₀ a₁ (πₓ) (sL) (fromGeneric_base c) (x₂) π hπ h he hp E U u hu⟩

end Marked

end CycleQ2IncidencePencilSplit
end

#print axioms CycleQ2IncidencePencilSplit.pencil_tower
#print axioms CycleQ2IncidencePencilSplit.split_pencil
#print axioms CycleQ2IncidencePencilSplit.pencil_difference
#print axioms CycleQ2IncidencePencilSplit.cut_equation
#print axioms CycleQ2IncidencePencilSplit.split_at_generics
#print axioms CycleQ2IncidencePencilSplit.split_marked
#print axioms CycleQ2IncidencePencilSplit.cut_in_overlap
#print axioms CycleQ2IncidencePencilSplit.split_linear_cut
#print axioms CycleQ2IncidencePencilSplit.marked_hyperplane_cut
