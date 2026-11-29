import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Localization.Ideal
import Proposal.GeometricSmoothAffineIntegralNeighborhood
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import Proposal.GeometricLocalGysinProjection
import Proposal.GeometricIncidenceLogarithmicSpecialization
import Proposal.GeometricMarkedFundamentalClass
import Proposal.GeometricLiteralThreefoldDeformedCocycle

/-! The regular numerator of the marked logarithmic cochain on the actual
dual-number chart specializes to the moving adjunction numerator on the seed curve.
On a projective overlap the common incidence symbol can also be multiplied by the
native ambient test edge. Contraction of the regular four-form along the actual
marked tangent retains both conormals. The remaining covectors on the curve
represent the signed moving cubic class on its twelve vertex opens.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceLogSpread
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2NativeDoubleLocalization (T cochain)
open CycleQ2LocalGysinProjection (cup22 exteriorMap_cup22)
variable {k l A B : Type} [CommRing k] [CommRing l] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k l] [Algebra l B] [Algebra k B] [IsScalarTower k l B]

/-- On the original double localization, the entire ordered test product
commutes with base change of ring and differential coefficient ring. -/
theorem native_product_baseChange (φ : A →ₐ[k] B) (f g : A) (β : Form k (T f g) 2) :
    relativeFour (l := l) (onOverlap φ f g) (cup22 (cochain (K := k) f g) β) =
      cup22 (cochain (K := l) (φ f) (φ g)) (relativeTwo (l := l) (onOverlap φ f g) β) := by
  rw [← native_baseChange (l := l) φ f g]
  exact exteriorMap_cup22 _ _ _ _

open CycleQ2NativeDoubleLocalization (localizedF localizedG localizedF_val localizedG_val)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2LocalGysinProjection (equationNumerator clears_poles)

/-- Dividing the regular numerator by the product of the two chart equations
in the double localization gives their ordered logarithmic product. -/
theorem equationNumerator_fraction (f g : A) (ω : Form k A 2) :
    let j := IsScalarTower.toAlgHom k A (T f g)
    let u := localizedF (K := k) f g * localizedG (K := k) f g
    (↑u⁻¹ : T f g) • exteriorPullback j 4 (equationNumerator f g ω) =
      cup22 (cochain (K := k) f g) (exteriorPullback j 2 ω) := by
  let F := localizedF (K := k) f g
  let G := localizedG (K := k) f g
  let j := IsScalarTower.toAlgHom k A (T f g)
  have h := clears_poles f g F G (localizedF_val _ _) (localizedG_val _ _) ω
  change (↑(F * G)⁻¹ : T f g) • exteriorPullback j 4 (equationNumerator f g ω) = _
  change ((↑(F * G) : T f g) • cup22 (cochain (K := k) f g) (exteriorPullback j 2 ω)) =
    exteriorPullback j 4 (equationNumerator f g ω) at h
  rw [← h, smul_smul, Units.inv_mul, one_smul]

end CycleQ2IncidenceLogSpread

namespace CycleQ2IncidenceLogSpread
section QuotientPullback
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (onePullback onePullback_d exteriorPullback)
open CycleQ2GeometricExteriorSheaf (exteriorMap exteriorMap_wedge)
open CycleQ2LiteralThreefoldChartVolume.Relative (baseChangeWithD)
open Module KaehlerDifferential

variable {K L A B : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
  (σ : K →ₐ[ℂ] L) (φ : A →+* B) (hφ : ∀ r, φ (algebraMap K A r) = algebraMap L B (σ r))
  (I : Ideal A) (hI : I ≤ RingHom.ker φ)

/-- Evaluation through the defining ideal of a closed subscheme. -/
abbrev quotientPoint : (A ⧸ I) →+* B := Ideal.Quotient.lift I φ (fun _ hx => hI hx)

include hφ in
private theorem quotientPoint_scalar (r : K) :
    quotientPoint φ I hI (algebraMap K (A ⧸ I) r) = algebraMap L B (σ r) :=
  hφ r

def quotientForms (n : ℕ) := exteriorMap (quotientPoint φ I hI)
  (baseChangeWithD σ _ (quotientPoint_scalar σ φ hφ I hI)).val n

/-- Pulling a regular form from the equation quotient to the point gives
the same result as evaluating the ambient form directly. -/
theorem quotientForms_restrict (n : ℕ) (ω : Form K A n) :
    quotientForms σ φ hφ I hI n (exteriorPullback (Ideal.Quotient.mkₐ K I) n ω) =
      exteriorMap φ (baseChangeWithD σ φ hφ).val n ω := by
  let q := Ideal.Quotient.mkₐ K I
  let ψ := quotientPoint φ I hI
  let d := baseChangeWithD σ φ hφ
  let e := baseChangeWithD σ ψ (quotientPoint_scalar σ φ hφ I hI)
  apply (CycleQ2GeometricExteriorSheaf.exteriorMap_composition q.toRingHom ψ φ
    (onePullback q) e.val d.val (fun _ => rfl) ?_ n ω).symm
  intro α
  have h : α ∈ Submodule.span A (Set.range (D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [d.property, onePullback_d, e.property]
    rfl
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, hx]; rfl

variable {E : Type} [CommRing E] [Algebra L E] (j : B →ₐ[L] E)
  (hJ : I ≤ RingHom.ker (j.toRingHom.comp φ))

include hφ in
private theorem composite_scalar (r : K) :
    (j.toRingHom.comp φ) (algebraMap K A r) = algebraMap L E (σ r) :=
  (congrArg j (hφ r)).trans (j.commutes _)

def quotientAfter (n : ℕ) :=
  quotientForms σ (j.toRingHom.comp φ) (composite_scalar σ φ hφ j) I hJ n

/-- The quotient can also be evaluated after a second point is imposed on
the specialized chart, provided the composite kills the defining ideal. -/
theorem quotientAfter_restrict (n : ℕ) (ω : Form K A n) :
    quotientAfter σ φ hφ I j hJ n (exteriorPullback (Ideal.Quotient.mkₐ K I) n ω) =
      exteriorPullback j n (exteriorMap φ (baseChangeWithD σ φ hφ).val n ω) := by
  unfold quotientAfter
  rw [quotientForms_restrict]
  let d := baseChangeWithD σ φ hφ
  let e := baseChangeWithD σ (j.toRingHom.comp φ) (composite_scalar σ φ hφ j)
  apply CycleQ2GeometricExteriorSheaf.exteriorMap_composition φ j.toRingHom _ d.val
    (onePullback j) e.val (fun _ => rfl) ?_
  intro α
  have h : α ∈ Submodule.span A (Set.range (D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [e.property, d.property, onePullback_d]
    rfl
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, hx]; rfl

end QuotientPullback

/-- A semilinear image detects nonvanishing after localizing at scalars
whose images are units. -/
theorem localized_ne_zero_of_image {A B M N : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    (S : Submonoid A) (φ : A →+* B) (u : M →ₛₗ[φ] N)
    (hS : ∀ s : S, IsUnit (φ s)) {m : M} (hm : u m ≠ 0) :
    LocalizedModule.mkLinearMap S M m ≠ 0 := by
  intro h
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff S (LocalizedModule.mkLinearMap S M)).mp h
  change (s : A) • m = 0 at hs
  apply hm
  apply (hS s).smul_eq_zero.mp
  rw [← u.map_smulₛₗ, hs, map_zero]

section FirstOrderGerm
open Module
open scoped DualNumber
open CycleQ2WeightedCoordinateExterior (Form)

variable {P K A B E : Type} [CommRing P] [CommRing K] [Algebra ℂ K] [CommRing A]
  [Algebra K A] [Algebra P A] [CommRing B] [Algebra ℂ B] [CommRing E] [Algebra ℂ E]
  (σ : K →ₐ[ℂ] ℂ) (φ : A →+* B) (hφ : ∀ r, φ (algebraMap K A r) = algebraMap ℂ B (σ r))
  (I : Ideal A) (j : B →ₐ[ℂ] E) (hI : I ≤ RingHom.ker (j.toRingHom.comp φ))
  (seed : P →+* ℂ) (jet : P →+* ℂ[ε]) (b : ℂ[ε] →+* B)
  (hseed : ∀ r, (jet r).fst = seed r) (hpoint : ∀ r, φ (algebraMap P A r) = b (jet r))

include hseed hpoint in
/-- A nonzero first-order evaluation on the graph survives localization at
every parameter denominator nonzero at the marked point. -/
theorem quotientAfter_germ_ne_zero {n : ℕ} (α : Form K (A ⧸ I) n)
    (h : quotientAfter σ φ hφ I j hI n α ≠ 0) :
    LocalizedModule.mkLinearMap (((IsUnit.submonoid ℂ).comap seed).map (algebraMap P (A ⧸ I)))
      (Form K (A ⧸ I) n) α ≠ 0 := by
  refine localized_ne_zero_of_image _ _ (quotientAfter σ φ hφ I j hI n) ?_ h
  rintro ⟨x,hx⟩
  obtain ⟨r,hr,rfl⟩ := hx
  have hu : IsUnit (jet r) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    (by rw [hseed]; exact hr)
  change IsUnit (j (φ (algebraMap P A r)))
  rw [hpoint]
  exact (hu.map b).map j

end FirstOrderGerm

section TwoEquations
open CycleQ2DoubleGysinCotangent (intersectionRing)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2GeometricExteriorSheaf (exteriorMap)
open CycleQ2LiteralThreefoldChartVolume.Relative (baseChangeWithD)
variable {K L A B : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
  (σ : K →ₐ[ℂ] L) (φ : A →+* B) (hφ : ∀ r, φ (algebraMap K A r) = algebraMap L B (σ r))
  (f g : A) (hf : φ f = 0) (hg : φ g = 0)

include hf hg in
private theorem killsPair : CycleQ2DoubleGysinCotangent.ideal f g ≤ RingHom.ker φ := by
  rw [CycleQ2DoubleGysinCotangent.ideal, Ideal.span_le, Set.pair_subset_iff]
  exact ⟨hf,hg⟩

abbrev intersectionPoint := quotientPoint φ _ (killsPair φ f g hf hg)
abbrev intersectionForms (n : ℕ) := quotientForms σ φ hφ _ (killsPair φ f g hf hg) n

theorem intersectionForms_restrict (n : ℕ) (ω : Form K A n) :
    intersectionForms σ φ hφ f g hf hg n (exteriorPullback (Ideal.Quotient.mkₐ K (CycleQ2DoubleGysinCotangent.ideal f g)) n ω) =
      exteriorMap φ (baseChangeWithD σ φ hφ).val n ω :=
  quotientForms_restrict _ _ _ _ _ _ _

variable {E : Type} [CommRing E] [Algebra L E] (j : B →ₐ[L] E) (hf' : j (φ f) = 0) (hg' : j (φ g) = 0)
abbrev intersectionAfter (n : ℕ) := quotientAfter σ φ hφ _ j (killsPair (j.toRingHom.comp φ) f g hf' hg') n

theorem intersectionAfter_restrict (n : ℕ) (ω : Form K A n) :
    intersectionAfter σ φ hφ f g j hf' hg' n (exteriorPullback (Ideal.Quotient.mkₐ K (CycleQ2DoubleGysinCotangent.ideal f g)) n ω) =
      exteriorPullback j n (exteriorMap φ (baseChangeWithD σ φ hφ).val n ω) :=
  quotientAfter_restrict _ _ _ _ _ _ _ _

end TwoEquations

section
open scoped DualNumber
open CycleQ2DoubleGysinCotangent (intersectionRing)
open CycleQ2WeightedCoordinateExterior (Form)
variable {P K A B E : Type} [CommRing P] [CommRing K] [Algebra ℂ K] [CommRing A]
  [Algebra K A] [Algebra P A] [CommRing B] [Algebra ℂ B] [CommRing E] [Algebra ℂ E]
  (σ : K →ₐ[ℂ] ℂ) (φ : A →+* B) (hφ : ∀ r, φ (algebraMap K A r) = algebraMap ℂ B (σ r))
  (f g : A) (j : B →ₐ[ℂ] E) (hf : j (φ f) = 0) (hg : j (φ g) = 0)
  (seed : P →+* ℂ) (jet : P →+* ℂ[ε]) (b : ℂ[ε] →+* B)
  (hseed : ∀ r, (jet r).fst = seed r) (hpoint : ∀ r, φ (algebraMap P A r) = b (jet r))
include hseed hpoint in
theorem intersectionAfter_germ_ne_zero {n : ℕ} (α : Form K (intersectionRing f g) n)
    (h : intersectionAfter σ φ hφ f g j hf hg n α ≠ 0) :
    LocalizedModule.mkLinearMap (((IsUnit.submonoid ℂ).comap seed).map (algebraMap P (intersectionRing f g)))
      (Form K (intersectionRing f g) n) α ≠ 0 :=
  quotientAfter_germ_ne_zero σ φ hφ _ j (killsPair (j.toRingHom.comp φ) f g hf hg)
    seed jet b hseed hpoint α h
end

/-- Compatible evaluations of every polynomial kill the extended defining
ideal of the original closed chart. -/
theorem mappedKernel_le_of_evaluation {P A C B : Type} [CommRing P] [CommRing A]
    [CommRing C] [CommRing B] (a : P →+* A) (q : P →+* C) (φ : A →+* B) (v : C →+* B)
    (hw : ∀ w, φ (a w) = v (q w)) : (RingHom.ker q).map a ≤ RingHom.ker φ := by
  rw [Ideal.map_le_iff_le_comap]
  intro w h
  exact (hw w).trans ((congrArg v (show q w = 0 from h)).trans (map_zero v))

section
open scoped TensorProduct
variable {P D C : Type} [CommRing P] [CommRing D] [CommRing C] [Algebra P D] [Algebra P C]
  (hq : Function.Surjective (algebraMap P C))

/-- The closed chart defined by the extended polynomial ideal is the
base change of the original affine closed subscheme. -/
def closedChartTensorEquiv :
    (D ⧸ (RingHom.ker (algebraMap P C)).map (algebraMap P D)) ≃ₐ[D] D ⊗[P] C :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot D (RingHom.ker (algebraMap P C))).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := D) (A₁ := D))
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId P C) hq))

theorem closedChartTensorEquiv_mk (d : D) :
    closedChartTensorEquiv hq (Ideal.Quotient.mk _ d) = d ⊗ₜ[P] (1 : C) := by
  simp [closedChartTensorEquiv, Algebra.TensorProduct.congr]
end

namespace CurveChartOpen
section Pullback
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

private theorem pullback_cancel_mono {A B C D E : Scheme} (f : A ⟶ B) (g : A ⟶ C)
    (i : B ⟶ D) (j : C ⟶ D) (m : D ⟶ E) [Mono m]
    (h : IsPullback f g (i ≫ m) (j ≫ m)) : IsPullback f g i j where
  w := (cancel_mono m).mp (by simpa only [Category.assoc] using h.w)
  isLimit' := ⟨PullbackCone.isLimitAux' _ (fun s => by
    have hs : s.fst ≫ (i ≫ m) = s.snd ≫ (j ≫ m) := by
      simpa only [Category.assoc] using congrArg (· ≫ m) s.condition
    refine ⟨h.lift s.fst s.snd hs, h.lift_fst _ _ _, h.lift_snd _ _ _, ?_⟩
    intro t ht₁ ht₂
    exact h.hom_ext (ht₁.trans (h.lift_fst _ _ _).symm) (ht₂.trans (h.lift_snd _ _ _).symm))⟩

variable {P Q D C : Type} [CommRing P] [CommRing Q] [CommRing D] [CommRing C]
  [Algebra P D] [Algebra P C]
variable (p : P →+* Q) (hp : Function.Surjective p) (d : Q →+* D) (c : Q →+* C)
  (hd : d.comp p = algebraMap P D) (hc : c.comp p = algebraMap P C)

abbrev specMap {R S : Type} [CommRing R] [CommRing S] (u : R →+* S) :=
  Spec.map (CommRingCat.ofHom u)

include hp hd hc in
/-- An open of a closed chart pulls back to an open of any affine scheme
mapping to that chart, even when the tensor product is formed over its ambient ring. -/
private theorem tensorCurve_open (ho : IsOpenImmersion (specMap d)) :
    IsOpenImmersion (specMap (Algebra.TensorProduct.includeRight (R := P) (A := D) (B := C)).toRingHom) := by
  have hmono := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom p) hp
  let : IsClosedImmersion (specMap p) := hmono
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct P D C)
  have e₁ : specMap (algebraMap P D) = specMap d ≫ specMap p := by
    rw [← hd, specMap, CommRingCat.ofHom_comp, Spec.map_comp]
  have e₂ : specMap (algebraMap P C) = specMap c ≫ specMap p := by
    rw [← hc, specMap, CommRingCat.ofHom_comp, Spec.map_comp]
  change IsPullback _ _ (specMap (algebraMap P D)) (specMap (algebraMap P C)) at sq
  rw [e₁,e₂] at sq
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion)
    (pullback_cancel_mono _ _ _ _ _ sq) ho
end Pullback

section Quotient
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
variable {P D C : Type} [CommRing P] [CommRing D] [CommRing C] [Algebra P D] [Algebra P C]
private abbrev J := (RingHom.ker (algebraMap P C)).map (algebraMap P D)
private theorem quotient_open (hq : Function.Surjective (algebraMap P C))
    (ho : IsOpenImmersion (specMap (Algebra.TensorProduct.includeRight (R := P) (A := D) (B := C)).toRingHom)) :
    ∃ h : C →+* (D ⧸ J (P := P) (C := C) (D := D)),
      IsOpenImmersion (specMap (R := C) (S := D ⧸ J (P := P) (C := C) (D := D)) h) ∧
      h.comp (algebraMap P C) = (Ideal.Quotient.mk _).comp (algebraMap P D) := by
  let j := Algebra.TensorProduct.includeRight (R := P) (A := D) (B := C)
  let e := CycleQ2IncidenceLogSpread.closedChartTensorEquiv (D := D) hq
  refine ⟨e.symm.toRingEquiv.toRingHom.comp j.toRingHom, ?_, ?_⟩
  · let : IsOpenImmersion (specMap j.toRingHom) := ho
    let : IsIso (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) :=
      inferInstanceAs (IsIso e.toRingEquiv.toCommRingCatIso.inv)
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom j.toRingHom ≫ CommRingCat.ofHom e.symm.toRingEquiv.toRingHom))
    rw [Spec.map_comp]
    infer_instance
  · apply RingHom.ext
    intro x
    apply e.injective
    change e (e.symm (j (algebraMap P C x))) = e (algebraMap D _ (algebraMap P D x))
    rw [e.apply_symm_apply, e.commutes, j.commutes, IsScalarTower.algebraMap_apply P D (D ⊗[P] C)]
end Quotient

open AlgebraicGeometry CategoryTheory
section Hypersurface
variable {P : Type} [CommRing P] (F s : P)
abbrev S := Localization.Away s
abbrev Q := P ⧸ (Ideal.span {F} : Ideal P)
abbrev A := S s ⧸ (Ideal.span {algebraMap P (S s) F} : Ideal (S s))
abbrev base : P →+* A F s := (Ideal.Quotient.mk _).comp (algebraMap P (S s))

/-- The localized hypersurface presentation is the principal open of the
original hypersurface, with the same map on each polynomial. -/
theorem exists_open_chart :
    ∃ d : Q F →+* A F s, IsOpenImmersion (Spec.map (CommRingCat.ofHom d)) ∧
      d.comp (Ideal.Quotient.mk _) = base F s := by
  let I : Ideal P := Ideal.span {F}
  have he : I.map (algebraMap P (S s)) = Ideal.span {algebraMap P (S s) F} := by
    rw [show I = Ideal.span {F} from rfl, Ideal.map_span, Set.image_singleton]
  let T := fun J : Ideal (S s) => ∃ d : Q F →+* (S s ⧸ J),
    IsOpenImmersion (Spec.map (CommRingCat.ofHom d)) ∧
      d.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk J).comp (algebraMap P (S s))
  change T (Ideal.span {algebraMap P (S s) F})
  rw [← he]
  let B := S s ⧸ I.map (algebraMap P (S s))
  have : IsLocalization.Away (Ideal.Quotient.mk I s) B := by
    change IsLocalization (Submonoid.powers (Ideal.Quotient.mk I s)) B
    rw [← Submonoid.map_powers]
    exact inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid (P ⧸ I) (Submonoid.powers s)) B)
  exact ⟨algebraMap (P ⧸ I) B, IsOpenImmersion.of_isLocalization (Ideal.Quotient.mk I s), rfl⟩

variable (u : A F s) (v : Localization.Away u)
abbrev overlap : P →+* Localization.Away v :=
  (algebraMap (Localization.Away u) (Localization.Away v)).comp
    ((algebraMap (A F s) (Localization.Away u)).comp (base F s))

theorem exists_open_overlap :
    ∃ d : Q F →+* Localization.Away v, IsOpenImmersion (Spec.map (CommRingCat.ofHom d)) ∧
      d.comp (Ideal.Quotient.mk _) = overlap F s u v := by
  obtain ⟨a,ha,he⟩ := exists_open_chart F s
  let b := algebraMap (A F s) (Localization.Away u)
  let c := algebraMap (Localization.Away u) (Localization.Away v)
  refine ⟨c.comp (b.comp a), ?_, ?_⟩
  · let : IsOpenImmersion (Spec.map (CommRingCat.ofHom a)) := ha
    let : IsOpenImmersion (Spec.map (CommRingCat.ofHom b)) := IsOpenImmersion.of_isLocalization u
    let : IsOpenImmersion (Spec.map (CommRingCat.ofHom c)) := IsOpenImmersion.of_isLocalization v
    change IsOpenImmersion (Spec.map ((CommRingCat.ofHom a ≫ CommRingCat.ofHom b) ≫ CommRingCat.ofHom c))
    rw [Spec.map_comp, Spec.map_comp]
    infer_instance
  · ext w
    exact congrArg (c.comp b) (DFunLike.congr_fun he w)
end Hypersurface

variable {P C : Type} [CommRing P] [CommRing C] (q : P →+* C) (hq : Function.Surjective q)
    (F s : P) (u : A F s) (v : Localization.Away u)
include hq in
/-- Quotienting the moving overlap by the full pulled-back curve ideal gives
an open immersion into the original curve, over the ambient polynomial ring. -/
theorem exists_curve_open (hF : q F = 0) :
    ∃ h : C →+* (Localization.Away v ⧸ (RingHom.ker q).map (overlap F s u v)),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := C) (S := Localization.Away v ⧸ (RingHom.ker q).map (overlap F s u v)) h)) ∧
      h.comp q = (Ideal.Quotient.mk _).comp (overlap F s u v) := by
  let D := Localization.Away v
  let : Algebra P D := (overlap F s u v).toAlgebra
  let : Algebra P C := q.toAlgebra
  let I : Ideal P := Ideal.span {F}
  have hI : I ≤ RingHom.ker q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hF)
  let c : Q F →+* C := Ideal.Quotient.lift I q (fun x hx => hI hx)
  obtain ⟨d, ho, hd⟩ := exists_open_overlap F s u v
  apply quotient_open (D := D) (show Function.Surjective (algebraMap P C) from hq)
  exact tensorCurve_open (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective d c hd rfl ho
end CurveChartOpen

section PrincipalOpenEvaluation
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (onePullback onePullback_d exteriorPullback)
open CycleQ2GeometricExteriorSheaf (exteriorMap exteriorMap_composition)
open CycleQ2LiteralThreefoldChartVolume.Relative (baseChangeWithD)
open Module KaehlerDifferential
variable {K L A B : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
    (σ : K →ₐ[ℂ] L) (φ : A →+* B) (hφ : ∀ r, φ (algebraMap K A r) = algebraMap L B (σ r))
include hφ in
/-- A first-order evaluation that sees the form still sees it after restricting
to a principal open containing the evaluation. -/
theorem exists_away_evaluation (s : A) (hs : IsUnit (φ s)) (n : ℕ) (ω : Form K A n)
    (h : exteriorMap φ (baseChangeWithD σ φ hφ).val n ω ≠ 0) :
    ∃ (ψ : Localization.Away s →+* B) (hψ : ∀ r, ψ (algebraMap K (Localization.Away s) r) = algebraMap L B (σ r)),
      exteriorMap ψ (baseChangeWithD σ ψ hψ).val n
        (exteriorPullback (IsScalarTower.toAlgHom K A (Localization.Away s)) n ω) ≠ 0 := by
  let S := Localization.Away s
  let j := IsScalarTower.toAlgHom K A S
  let ψ : S →+* B := IsLocalization.Away.lift s hs
  have hψ (x : A) : ψ (j x) = φ x := IsLocalization.Away.lift_eq s hs x
  have hσ (r : K) : ψ (algebraMap K S r) = algebraMap L B (σ r) := by
    rw [← j.commutes]; exact (hψ _).trans (hφ r)
  let e := baseChangeWithD σ ψ hσ
  let d := baseChangeWithD σ φ hφ
  have he : ∀ α, e.val (onePullback j α) = d.val α := by
    intro α
    have hm : α ∈ Submodule.span A (Set.range (D K A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [onePullback_d, e.property, d.property, hψ]
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add,hx,hy]
    | smul a x _ hx => rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, hx]; exact congrArg (· • d.val x) (hψ a)
  refine ⟨ψ,hσ,?_⟩
  intro hz
  apply h
  rw [exteriorMap_composition j.toRingHom ψ φ (onePullback j) e.val d.val (fun x => (hψ x).symm) (fun x => (he x).symm) n ω]
  exact hz
end PrincipalOpenEvaluation

namespace GenericFiberForms
section
open Module KaehlerDifferential
open scoped TensorProduct
open CycleQ2GeometricExteriorSheaf (exteriorMap exteriorMap_wedge)
variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
variable (e : B ⊗[A] M ≃ₗ[B] N)
def oneForm : M →ₛₗ[algebraMap A B] N where
  toFun x := e (1 ⊗ₜ[A] x)
  map_add' x y := by rw [TensorProduct.tmul_add, map_add]
  map_smul' a x := by
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul B]; exact e.map_smul _ _
private def allForms : ExteriorAlgebra A M →+* ExteriorAlgebra B N :=
  (ExteriorAlgebra.map e.toLinearMap).toRingHom.comp
    ((ExteriorAlgebra.baseChangeEquiv A M B).toAlgHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := ExteriorAlgebra A M)).toRingHom)
private theorem allForms_iota (x : M) :
    allForms e (ExteriorAlgebra.ι A x) = ExteriorAlgebra.ι B (oneForm e x) := by
  change ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.baseChangeEquiv A M B
    (1 ⊗ₜ[A] ExteriorAlgebra.ι A x)) = _
  rw [ExteriorAlgebra.baseChangeEquiv_apply, ExteriorAlgebra.map_apply_ι]
  rfl
private theorem allForms_smul (a : A) (x : ExteriorAlgebra A M) :
    allForms e (a • x) = algebraMap A B a • allForms e x := by
  change (ExteriorAlgebra.map e.toLinearMap) (ExteriorAlgebra.baseChangeEquiv A M B (1 ⊗ₜ[A] (a • x))) = _
  rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul B, map_smul, map_smul]
  rfl
private theorem graded_image (n : ℕ) (ω : ⋀[A]^n M) :
    (exteriorMap (algebraMap A B) (oneForm e) n ω : ExteriorAlgebra B N) = allForms e ω := by
  have h : ω ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n)) := by rw [exteriorPower.ιMulti_span]; trivial
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v,rfl⟩ := hz
    rw [exteriorMap_wedge]
    change ExteriorAlgebra.ιMulti B n _ = allForms e (ExteriorAlgebra.ιMulti A n v)
    simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, allForms_iota, Function.comp_def]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,Submodule.coe_add,hx,hy]
  | smul a x _ hx => simp only [map_smulₛₗ,Submodule.coe_smul_of_tower,allForms_smul,hx]

private theorem fiber_image_ne_zero [Flat A B] [FaithfulSMul A B] (n : ℕ) [Flat A (⋀[A]^n M)]
    (ω : ⋀[A]^n M) (hw : ω ≠ 0) : exteriorMap (algebraMap A B) (oneForm e) n ω ≠ 0 := by
  intro hz
  have h₁ := (graded_image e n ω).symm.trans (congrArg Subtype.val hz)
  change allForms e ω = 0 at h₁
  let g := ExteriorAlgebra.map e.toLinearMap
  have hg : Function.Injective g := by
    have hgf : (ExteriorAlgebra.map e.symm.toLinearMap).comp g = AlgHom.id B _ := by
      rw [show g = ExteriorAlgebra.map e.toLinearMap from rfl, ExteriorAlgebra.map_comp_map, show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from LinearMap.ext e.symm_apply_apply, ExteriorAlgebra.map_id]
    exact Function.LeftInverse.injective (fun x => DFunLike.congr_fun hgf x)
  have hz' : (1 : B) ⊗ₜ[A] (ω : ExteriorAlgebra A M) = 0 :=
    (ExteriorAlgebra.baseChangeEquiv A M B).injective ((hg (h₁.trans (map_zero g).symm)).trans (map_zero _).symm)
  let i := (⋀[A]^n M).subtype
  have hz'' : (1 : B) ⊗ₜ[A] ω = 0 :=
    Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective (hz'.trans (map_zero (i.lTensor B)).symm)
  exact hw (Flat.tensorProduct_mk_injective A (⋀[A]^n M) B (hz''.trans (TensorProduct.tmul_zero _ _).symm))
end

section
open Module KaehlerDifferential
open scoped TensorProduct
open CycleQ2GeometricExteriorSheaf (exteriorMap exteriorMap_composition)
open CycleQ2LiteralThreefoldChartVolume.Relative (baseChangeWithD)
open CycleQ2WeightedCoordinateExterior (Form)
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (R S A : Type) [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
abbrev Slice := A ⊗[R] S
local instance : Algebra.IsPushout R S A (Slice R S A) := Algebra.IsPushout.symm inferInstance
abbrev sliceOne := oneForm (tensorKaehlerEquiv R S A (Slice R S A))
theorem sliceOne_d (a : A) : sliceOne R S A (D R A a) = D S (Slice R S A) (algebraMap A _ a) := by
  change tensorKaehlerEquiv R S A (Slice R S A) (1 ⊗ₜ[A] D R A a) = _
  rw [tensorKaehlerEquiv_tmul_D]
  exact one_smul (Slice R S A) (D S (Slice R S A) (algebraMap A (Slice R S A) a))

/-- Ordinary differential forms pulled back along a change of coefficient rings. -/
def slicePullback (n : ℕ) := exteriorMap (algebraMap A (Slice R S A)) (sliceOne R S A) n
variable {R S A} {L E : Type} [CommRing L] [CommRing E] [Algebra L E]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ L]
    (σ : R →ₐ[ℂ] L) (τ : S →ₐ[ℂ] L) (hτ : ∀ r, τ (algebraMap R S r) = σ r)
    (φ : A →+* E) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap L E (σ r))
include hτ in
theorem slicePullback_ne_zero_of_evaluation (n : ℕ) (ω : Form R A n)
    (h : exteriorMap φ (baseChangeWithD σ φ hφ).val n ω ≠ 0) : slicePullback R S A n ω ≠ 0 := by
  let θ := (algebraMap L E).comp τ.toRingHom
  letI : Algebra R E := ((algebraMap L E).comp σ.toRingHom).toAlgebra
  let f : A →ₐ[R] E := { __ := φ, commutes' := hφ }
  let g : S →ₐ[R] E := { __ := θ, commutes' := fun r => congrArg (algebraMap L E) (hτ r) }
  let b := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hb (a : A) : b (algebraMap A (Slice R S A) a) = φ a := by
    change b (a ⊗ₜ[R] 1) = _
    simp [b, f]
  have hs (s : S) : b (algebraMap S (Slice R S A) s) = algebraMap L E (τ s) := by
    change b (1 ⊗ₜ[R] s) = _
    simp [b, g, θ]
  let e := baseChangeWithD τ b.toRingHom hs
  let d := baseChangeWithD σ φ hφ
  have he : ∀ x, d.val x = e.val (sliceOne R S A x) := by
    intro x
    have hx : x ∈ Submodule.span A (Set.range (D R A)) := by rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,rfl⟩ := hz
      rw [d.property, sliceOne_d, e.property]
      exact congrArg (D L E) (hb a).symm
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add,hx,hy]
    | smul a x _ hx =>
      rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, hx]
      exact congrArg (· • e.val (sliceOne R S A x)) (hb a).symm
  intro hz
  apply h
  rw [exteriorMap_composition (algebraMap A (Slice R S A)) b.toRingHom φ
    (sliceOne R S A) e.val d.val (fun r => (hb r).symm) he n ω]
  exact (congrArg (exteriorMap b.toRingHom e.val n) hz).trans (map_zero _)

end

section
open Module
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (R A : Type) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
abbrev Fiber := Slice R (FractionRing R) A
abbrev fiberPullback (n : ℕ) := slicePullback R (FractionRing R) A n

/-- Flatness protects the actual differential form under passage to the generic fiber. -/
theorem fiberPullback_ne_zero [Algebra.Smooth R A] (n : ℕ) (ω : ⋀[A]^n (KaehlerDifferential R A)) (h : ω ≠ 0) :
    fiberPullback R A n ω ≠ 0 := by
  let B := Fiber R A
  let : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr (by
    intro a b he
    apply Flat.tensorProduct_mk_injective R A (FractionRing R)
    exact congrArg (TensorProduct.comm R A (FractionRing R)) he)
  let : Projective A (⋀[A]^n (KaehlerDifferential R A)) :=
    CycleQ2SmoothAffineIntegralNeighborhood.projective_exterior A (KaehlerDifferential R A) n
  exact fiber_image_ne_zero _ n ω h
end

open Module
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (R S A : Type) [CommRing R] [CommRing S] [IsDomain S] [CommRing A] [Algebra R S] [Algebra R A]
def genericSlicePullback (n : ℕ) (ω : ⋀[A]^n (KaehlerDifferential R A)) :=
  fiberPullback S (Slice R S A) n (slicePullback R S A n ω)
theorem genericSlicePullback_ne_zero [Algebra.Smooth R A] {n : ℕ} {ω : ⋀[A]^n (KaehlerDifferential R A)}
    (h : slicePullback R S A n ω ≠ 0) : genericSlicePullback R S A n ω ≠ 0 := by
  letI : Algebra.Smooth S (Slice R S A) := Algebra.Smooth.of_equiv (Algebra.TensorProduct.commRight R S A)
  exact fiberPullback_ne_zero S _ n _ h
end GenericFiberForms

section GenericChartEvaluation
open CategoryTheory AlgebraicGeometry
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2GeometricExteriorSheaf (exteriorMap)
open CycleQ2LiteralThreefoldChartVolume.Relative (baseChangeWithD)
variable {K P A L B S : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    [CommRing P] [CommRing A] [CommRing B] [Algebra L B] [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra K S]
    [Algebra K P] [Algebra K A] [Algebra P A] [IsScalarTower K P A]
    {X : Scheme} (f : X ⟶ Spec (CommRingCat.of P)) (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap P A)))
    (π : Spec (CommRingCat.of P) ⟶ Spec (CommRingCat.of K))
    (hπ : π = Spec.map (CommRingCat.ofHom (algebraMap K P))) [Smooth π]
    (x : PrimeSpectrum P) (V : (Spec (CommRingCat.of P)).Opens) (hx : x ∈ V) [Smooth (f ∣_ V)]
    (W : (Spec (CommRingCat.of P)).Opens) (hw : x ∈ W)
    (σ : K →ₐ[ℂ] L) (τ : S →ₐ[ℂ] L) (hτ : ∀ r, τ (algebraMap K S r) = σ r)
    (φ : A →+* B) (hφ : ∀ r, φ (algebraMap K A r) = algebraMap L B (σ r))
    (hu : ∀ s : P, s ∉ x.asIdeal → IsUnit (φ (algebraMap P A s)))
include hj hπ hx hw hτ hu in
theorem exists_slice_generic_chart_form (n : ℕ) (ω : Form K A n)
    (h : exteriorMap φ (baseChangeWithD σ φ hφ).val n ω ≠ 0) :
    ∃ s : P, PrimeSpectrum.basicOpen s ≤ W ∧ s ∉ x.asIdeal ∧ Algebra.Smooth K (Localization.Away (algebraMap P A s)) ∧
      GenericFiberForms.genericSlicePullback K S (Localization.Away (algebraMap P A s)) n
        (exteriorPullback (IsScalarTower.toAlgHom K A (Localization.Away (algebraMap P A s))) n ω) ≠ 0 := by
  obtain ⟨s,hsW,hs,hL⟩ := CycleQ2SmoothAffineIntegralNeighborhood.exists_smooth_away f j hj π hπ x V hx W hw
  letI := hL
  obtain ⟨ψ,hψ,hd⟩ := exists_away_evaluation σ φ hφ _ (hu s hs) n ω h
  exact ⟨s,hsW,hs,hL,GenericFiberForms.genericSlicePullback_ne_zero K S _
    (GenericFiberForms.slicePullback_ne_zero_of_evaluation σ τ hτ ψ hψ n _ hd)⟩
end GenericChartEvaluation

section MarkedSlice
open CategoryTheory AlgebraicGeometry
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open scoped DualNumber TensorProduct
variable {K P S A B E : Type} [CommRing K] [Algebra ℂ K] [CommRing P] [CommRing S] [Algebra ℂ S] [IsDomain S]
    [Algebra K S] [CommRing A] [CommRing B] [CommRing E] [Algebra ℂ E] [Algebra ℂ B]
    [Algebra K P] [Algebra K A] [Algebra P A] [IsScalarTower K P A]
    (I : Ideal A) {X : Scheme} (f : X ⟶ Spec (CommRingCat.of P))
    (j : Spec (CommRingCat.of (A ⧸ I)) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap P (A ⧸ I))))
    (π : Spec (CommRingCat.of P) ⟶ Spec (CommRingCat.of K))
    (hπ : π = Spec.map (CommRingCat.ofHom (algebraMap K P))) [SmoothOfRelativeDimension 1 π]
    (seed : P →+* ℂ) (jet : P →+* ℂ[ε]) (b : ℂ[ε] →+* B) (hseed : ∀ r, (jet r).fst = seed r)
    (V : (Spec (CommRingCat.of P)).Opens)
    (hx : PrimeSpectrum.comap seed (default : PrimeSpectrum ℂ) ∈ V) [SmoothOfRelativeDimension 1 (f ∣_ V)]
    (W : (Spec (CommRingCat.of P)).Opens) (hw : PrimeSpectrum.comap seed (default : PrimeSpectrum ℂ) ∈ W)
    (σ : K →ₐ[ℂ] ℂ) (τ : S →ₐ[ℂ] ℂ) (hτ : ∀ r, τ (algebraMap K S r) = σ r)
    (p : A →+* B) (hp : ∀ r, p (algebraMap K A r) = algebraMap ℂ B (σ r))
    (l : B →ₐ[ℂ] E) (hi : I ≤ RingHom.ker (l.toRingHom.comp p))
    (hpoint : ∀ r, p (algebraMap P A r) = b (jet r))
include hj hπ hseed hx hw hτ hpoint in
/-- The marked evaluation on the full equation quotient detects an ordinary
form on the generic fiber of a coefficient slice through the marked point. -/
theorem quotientAfter_generic_slice (ω : Form K (A ⧸ I) 2) (h : quotientAfter σ p hp I l hi 2 ω ≠ 0) :
    ∃ s : P, PrimeSpectrum.basicOpen s ≤ W ∧ s ∉ (PrimeSpectrum.comap seed (default : PrimeSpectrum ℂ)).asIdeal ∧
      Algebra.Smooth K (Localization.Away (algebraMap P (A ⧸ I) s)) ∧
      GenericFiberForms.genericSlicePullback K S (Localization.Away (algebraMap P (A ⧸ I) s)) 2
        (exteriorPullback (IsScalarTower.toAlgHom K (A ⧸ I) _) 2 ω) ≠ 0 := by
  let φ := quotientPoint (l.toRingHom.comp p) I hi
  have hφ (r : K) : φ (algebraMap K (A ⧸ I) r) = algebraMap ℂ E (σ r) :=
    (congrArg l (hp r)).trans (l.commutes _)
  have hu (s : P) (hs : s ∉ (PrimeSpectrum.comap seed (default : PrimeSpectrum ℂ)).asIdeal) :
      IsUnit (φ (algebraMap P (A ⧸ I) s)) := by
    have hn : seed s ≠ 0 := fun hz => hs (show seed s ∈ (default : PrimeSpectrum ℂ).asIdeal from hz ▸ Ideal.zero_mem _)
    have hj : IsUnit (jet s) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by rw [hseed]; exact isUnit_iff_ne_zero.mpr hn)
    change IsUnit (l (p (algebraMap P A s)))
    rw [hpoint]
    exact (hj.map b).map l
  letI : Smooth (f ∣_ V) := SmoothOfRelativeDimension.smooth 1 _
  letI : Smooth π := SmoothOfRelativeDimension.smooth 1 _
  apply exists_slice_generic_chart_form f j hj π hπ _ V hx W hw σ τ hτ φ hφ hu 2 ω
  exact h
end MarkedSlice

namespace MarkedParameterOpen
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
private theorem ambient_open {X Y : Scheme} (p : Y ⟶ X) [IsPreimmersion p]
    (y : Y) (U : Y.Opens) (hy : y ∈ U) :
    ∃ W : X.Opens, p y ∈ W ∧ p ⁻¹ᵁ W = U := by
  obtain ⟨w,hw,he⟩ := p.isEmbedding.isInducing.isOpen_iff.mp U.isOpen
  exact ⟨⟨w,hw⟩, show y ∈ p ⁻¹' w from he.symm ▸ hy, SetLike.ext' he⟩
variable {P R T : Scheme} (i : T ⟶ R) [IsClosedImmersion i] (f : P ⟶ R) (V : P.Opens)
abbrev parameterProjection := pullback.snd i (V.ι ≫ f) ≫ V.ι
theorem marked_neighborhood {C D : Scheme} (g : C ⟶ P) (a : D ⟶ C) (x : D)
    (l : D ⟶ (g ⁻¹ᵁ V).toScheme) (hl : l ≫ (g ⁻¹ᵁ V).ι = a)
    (b : (g ⁻¹ᵁ V).toScheme ⟶ pullback i (V.ι ≫ f))
    (hb : b ≫ pullback.snd i (V.ι ≫ f) = g ∣_ V)
    (U : (pullback i (V.ι ≫ f)).Opens) (hU : (l ≫ b) x ∈ U) :
    ∃ W : P.Opens, (a ≫ g) x ∈ W ∧ (parameterProjection i f V) ⁻¹ᵁ W = U := by
  obtain ⟨W,hw,he⟩ := ambient_open (parameterProjection i f V) ((l ≫ b) x) U hU
  have h : (l ≫ b) ≫ parameterProjection i f V = a ≫ g := by
    dsimp only [parameterProjection]
    rw [Category.assoc, ← Category.assoc b, hb, morphismRestrict_ι, ← Category.assoc, hl]
  change ((l ≫ b) ≫ parameterProjection i f V) x ∈ W at hw
  exact ⟨W, h ▸ hw, he⟩
end MarkedParameterOpen

end CycleQ2IncidenceLogSpread

namespace CycleQ2IncidenceSymbolDomain
open CategoryTheory AlgebraicGeometry CycleQ2IncidenceEtaleParameter
open CycleQ2LiteralIncidenceRelativeSpread (Time)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField genericPoint)
open CycleQ2GenericTimeCoefficients (ground)
open CycleQ2IncidenceSymbolFiber (H G)
open CycleQ2IncidenceLogSpread (relativeTwo relativeFour onOverlap native_product_baseChange)
open CycleQ2NativeDoubleLocalization (cochain)
open CycleQ2MarkedLogarithmicVelocity (cubicJet rowJet)
open CycleQ2LocalGysinProjection (cup22)
open CycleQ2WeightedCoordinateExterior (Form)
attribute [local instance] CycleQ2IncidenceTimeCurve.timeParameterCommRing

variable (V : parameterScheme.Opens) {D C : Scheme.{0}} {R : Type} [CommRing R]
  [Algebra genericField R] [Algebra ℂ R] [IsScalarTower ℂ genericField R]
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  (u : Spec (CommRingCat.of R) ⟶ D) (hu : ground c j u = algebraMap genericField R)

/-- The same four-form on the incidence pole chart restricts at the marked
and generic times to the products with their original ordered cubic and row. -/
theorem common_test_product (t : Fin 3 → ℂ) (i : Fin 4) (e : CycleQ2SegreCech.Chart)
    (β : Form ℂ (CycleQ2NativeDoubleLocalization.T (eqn i (H i)) (eqn i (G t i e))) 2) :
    let f := eqn i (H i)
    let g := eqn i (G t i e)
    let τ := toGeneric V r c hc j a ha u hu i
    let ω := cup22 (universalSymbol t i e) β
    relativeFour (l := ℂ) (onOverlap (toMarked i) f g) ω =
        cup22 (cochain (K := ℂ) (cubicJet i) (rowJet t i e))
          (relativeTwo (l := ℂ) (onOverlap (toMarked i) f g) β) ∧
      relativeFour (l := genericField) (onOverlap τ f g) ω =
        cup22 (cochain (K := genericField) (τ f) (τ g))
          (relativeTwo (l := genericField) (onOverlap τ f g) β) :=
  ⟨native_product_baseChange (l := ℂ) (toMarked i) _ _ β,
    native_product_baseChange (l := genericField) (toGeneric V r c hc j a ha u hu i) _ _ β⟩
end CycleQ2IncidenceSymbolDomain

namespace CycleQ2MarkedGysinNumerator

open Module KaehlerDifferential
open CycleQ2MarkedLogarithmicVelocity
open CycleQ2LiteralAbelJacobiContraction (T toCurve cubicOnT fixedIdeal)
open CycleQ2LiteralAbelJacobiMovingNormal (A B)
open CycleQ2LiteralCylinderEvaluation (toFamily)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2GeometricExteriorSheaf (exteriorMap exteriorMap_wedge)
open CycleQ2LocalGysinProjection (cup22 clears_poles)
open CycleQ2ArbitraryFrameDifferential (front front_wedge)
open CycleQ2WeightedCoordinateExterior (Form)
open scoped DualNumber

attribute [local instance] TrivSqZeroExt.algebraBase CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2LiteralAbelJacobiContraction.fixedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  CycleQ2LiteralCylinderEvaluation.familyRing CycleQ2LiteralCylinderEvaluation.reductionAlgebra
  CycleQ2CurveParameterTangent.chartComplexAlgebra
local instance fixedRing (i : Fin 4) : CommRing (T i) := inferInstance
local instance seedRing (t : Fin 3 → ℂ) (i : Fin 4) : CommRing (A t i) := inferInstance

local instance dualTower (A : Type) [CommRing A] [Algebra ℂ A] : IsScalarTower ℂ (DualNumber A) A :=
  ⟨fun c z x => smul_mul_assoc c z.fst x⟩

local instance dualComm (A : Type) [CommRing A] [Algebra ℂ A] : SMulCommClass ℂ (DualNumber A) A :=
  ⟨fun c z x => smul_comm c z.fst x⟩

variable (t : Fin 3 → ℂ) (i : Fin 4) (p : CycleQ2SegreCech.Chart)
abbrev P := DualNumber (T i)
abbrev ρ : P i →+* A t i := (toCurve t i).toRingHom.comp (TrivSqZeroExt.fstHom (T i) (T i) (T i)).toRingHom

open scoped TensorProduct
abbrev SeedMixed := A t i ⊗[T i] (T i × Ω[T i⁄ℂ])
def restrictMixed : (T i × Ω[T i⁄ℂ]) →ₗ[T i] SeedMixed t i :=
  TensorProduct.mk (T i) (A t i) (T i × Ω[T i⁄ℂ]) 1

/-- Read the time derivative and the vertical differential on the closed curve. -/
def mixedRestriction : Ω[P i⁄ℂ] →ₛₗ[ρ t i] SeedMixed t i where
  toFun x := restrictMixed t i ((dualVelocity (A := T i)).liftKaehlerDifferential x,
    KaehlerDifferential.map ℂ ℂ (P i) (T i) x)
  map_add' x y := by
    rw [← (restrictMixed t i).map_add]
    exact congrArg (restrictMixed t i) (Prod.ext (map_add _ x y) (map_add _ x y))
  map_smul' a x := by
    simp only [map_smul]
    change restrictMixed t i (a.fst • (_, _)) = _
    rw [map_smul]
    exact (IsScalarTower.algebraMap_smul (A t i) a.fst _).symm

private theorem mixed_D (a : P i) :
    mixedRestriction t i (D ℂ (P i) a) = restrictMixed t i (a.snd, D ℂ (T i) a.fst) := by
  change restrictMixed t i (_, _) = _
  rw [Derivation.liftKaehlerDifferential_comp_D, KaehlerDifferential.map_D]
  rfl

private abbrev F := cubicJet i
private abbrev G := rowJet t i p
abbrev overlap := CycleQ2NativeDoubleLocalization.T (F i) (G t i p)

private abbrev fixedH := algebraMap (T i) (P i) (cubicOnT i)
abbrev cubicConormalTest (β : Ω[P i⁄ℂ]) : Form ℂ (P i) 2 :=
  exteriorPower.ιMulti (P i) 2 ![D ℂ (P i) (fixedH i),β]

open CycleQ2IncidenceSymbolDomain (eqn toMarked universalSymbol)
open CycleQ2IncidenceSymbolFiber (H G) in
def markedSymbol : Form ℂ (overlap t i p) 2 :=
  CycleQ2IncidenceLogSpread.relativeTwo (l := ℂ)
    (CycleQ2IncidenceLogSpread.onOverlap (toMarked i) (eqn i (H i)) (eqn i (CycleQ2IncidenceSymbolFiber.G t i p)))
    (universalSymbol t i p)

open CycleQ2NativeDoubleLocalization (localizedF localizedG localizedF_val localizedG_val)

private theorem conormal_wedge {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (f g h b : M) :
    front 3 f (front 2 g (exteriorPower.ιMulti R 2 ![h,b])) =
      exteriorPower.ιMulti R 4 ![f,g,h,b] := by
  rw [front_wedge,front_wedge]

def dt := restrictMixed t i (1,0)
def vertical (a : T i) := restrictMixed t i (0,D ℂ (T i) a)

private theorem split_D (a : P i) : mixedRestriction t i (D ℂ (P i) a) =
    vertical t i a.fst + toCurve t i a.snd • dt t i := by
  have e : restrictMixed t i (a.snd • ((1,0) : T i × Ω[T i⁄ℂ])) =
      toCurve t i a.snd • dt t i := by
    rw [map_smul]
    exact (IsScalarTower.algebraMap_smul (A t i) a.snd _).symm
  rw [mixed_D, vertical, ← e, ← (restrictMixed t i).map_add]
  apply congrArg (restrictMixed t i)
  ext <;> simp

private theorem evaluate_wedge {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]
    (dt h g b : E) (L M : R) :
    exteriorPower.ιMulti R 4 ![h + L • dt,g + M • dt,h,b] =
      (-L) • exteriorPower.ιMulti R 4 ![dt,h,g,b] := by
  let w := exteriorPower.ιMulti (M := E) R 4
  rw [AlternatingMap.map_vecCons_add, AlternatingMap.map_vecCons_smul]
  have hh : w ![h,g + M • dt,h,b] = 0 :=
    w.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have htt : w ![dt,dt,h,b] = 0 :=
    w.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hsum : w ![dt,g + M • dt,h,b] = w ![dt,g,h,b] + w ![dt,M • dt,h,b] :=
    (w.curryLeft dt).map_vecCons_add ![h,b] g (M • dt)
  have hmul : w ![dt,M • dt,h,b] = M • w ![dt,dt,h,b] :=
    (w.curryLeft dt).map_vecCons_smul ![h,b] M dt
  have sw : ![dt,g,h,b] = ![dt,h,g,b] ∘ Equiv.swap (1 : Fin 4) 2 := by
    funext j; fin_cases j <;> rfl
  change w _ + L • w _ = _
  rw [hh,zero_add,hsum,hmul,htt,smul_zero,add_zero,sw,AlternatingMap.map_swap _ _ (by decide),
    smul_neg]
  exact (neg_smul L _).symm

set_option maxHeartbeats 500000 in
/-- The same regular four-form clears the poles of the marked incidence symbol
and gives the velocity of the fixed cubic on the actual special curve. -/
theorem marked_seed_pairing (v : Derivation ℂ (B t i) (A t i))
    (hv : v (algebraMap ℂ[ε] (B t i) ε) = 1) (β : Ω[P i⁄ℂ]) :
    let l := IsScalarTower.toAlgHom ℂ (P i) (overlap t i p)
    ∃ ν : Form ℂ (P i) 4,
      exteriorPullback l 4 ν = l (cubicJet i * rowJet t i p) •
        cup22 (markedSymbol t i p) (exteriorPullback l 2 (cubicConormalTest i β)) ∧
      exteriorMap (ρ t i) (mixedRestriction t i) 4 ν =
        v (toFamily t i (cubicOnT i)) • exteriorPower.ιMulti (A t i) 4
          ![dt t i,vertical t i (cubicJet i).fst,vertical t i (rowJet t i p).fst,mixedRestriction t i β] := by
  dsimp only
  let l := IsScalarTower.toAlgHom ℂ (P i) (overlap t i p)
  let m := mixedRestriction t i
  let d := D ℂ (P i)
  let ν := front 3 (d (F i)) (front 2 (d (G t i p)) (cubicConormalTest i β))
  refine ⟨ν, ?_, ?_⟩
  · have hMarked : markedSymbol t i p =
        CycleQ2NativeDoubleLocalization.cochain (K := ℂ) (F i) (G t i p) :=
      CycleQ2IncidenceSymbolDomain.marked t i p
    have clear := clears_poles (F i) (G t i p) (localizedF (K := ℂ) (F i) (G t i p))
      (localizedG (K := ℂ) (F i) (G t i p)) (localizedF_val _ _) (localizedG_val _ _) (cubicConormalTest i β)
    have e : (localizedF (K := ℂ) (F i) (G t i p) : overlap t i p) *
        localizedG (K := ℂ) (F i) (G t i p) = l (F i * G t i p) := by
      rw [localizedF_val, localizedG_val, map_mul]; rfl
    exact clear.symm.trans (((congrArg (fun r : overlap t i p => r • cup22
      (CycleQ2NativeDoubleLocalization.cochain (K := ℂ) (F i) (G t i p))
      (exteriorPullback l 2 (cubicConormalTest i β))) e)).trans
      (congrArg (fun α : Form ℂ (overlap t i p) 2 => l (F i * G t i p) •
        cup22 α (exteriorPullback l 2 (cubicConormalTest i β))) hMarked.symm))
  · have hH : m (d (fixedH i)) = vertical t i (F i).fst := by
      rw [show m (d (fixedH i)) = _ from mixed_D t i _, F, cubicJet_parts]
      rfl
    have h := evaluate_wedge (dt t i) (vertical t i (F i).fst) (vertical t i (G t i p).fst)
      (m β) (toCurve t i (F i).snd) (toCurve t i (G t i p).snd)
    rw [← map_neg, marked_curve_velocity t i v hv] at h
    rw [show ν = exteriorPower.ιMulti (P i) 4 ![d (F i),d (G t i p),d (fixedH i),β] from
      conormal_wedge (d (F i)) (d (G t i p)) (d (fixedH i)) β]
    rw [exteriorMap_wedge]
    refine Eq.trans (congrArg (exteriorPower.ιMulti (A t i) 4) ?_) h
    funext j
    fin_cases j
    · exact split_D t i _
    · exact split_D t i _
    · exact hH
    · rfl

end CycleQ2MarkedGysinNumerator
#print axioms CycleQ2MarkedGysinNumerator.marked_seed_pairing

namespace CycleQ2MarkedGysinNumerator
namespace ProjectiveEdge
open Module KaehlerDifferential CycleQ2MarkedLogarithmicVelocity
open CycleQ2LocalGysinProjection (exteriorMap_front interior_front)
open CycleQ2ArbitraryFrameDifferential (front)
open CycleQ2LiteralThreefoldResidueContraction (interior interior_wedge)
open CycleQ2GeometricExteriorSheaf (exteriorMap exteriorMap_wedge)
open CycleQ2LiteralAbelJacobiContraction (contractRestrict contractRestrict_wedge T toCurve cubicOnT)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback onePullback)
open scoped TensorProduct DualNumber

section Normal
variable {R C : Type} [CommRing R] [CommRing C] [Algebra ℂ R] [Algebra ℂ C]
    [Algebra R C] [IsScalarTower ℂ R C]

abbrev Ambient (R C : Type) [CommRing R] [CommRing C] [Algebra ℂ R] [Algebra R C] :=
  C ⊗[R] Ω[R⁄ℂ]

/-- Keep ambient covectors after restricting scalars to the curve. -/
def alongCurve : Ω[R⁄ℂ] →ₛₗ[algebraMap R C] Ambient R C where
  toFun x := 1 ⊗ₜ[R] x
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' r x := by
    change 1 ⊗ₜ[R] (r • x) = (algebraMap R C r) • (1 ⊗ₜ[R] x)
    rw [TensorProduct.tmul_smul]
    exact (IsScalarTower.algebraMap_smul C r _).symm

def ambientVelocity (v : Derivation ℂ R C) : Ambient R C →ₗ[C] C :=
  v.liftKaehlerDifferential.liftBaseChange C

def toCurveForm : Ambient R C →ₗ[C] Ω[C⁄ℂ] :=
  (KaehlerDifferential.map ℂ ℂ R C).liftBaseChange C

private theorem velocity_d (v : Derivation ℂ R C) (f : R) :
    ambientVelocity v (alongCurve (C := C) (D ℂ R f)) = v f := by
  change v.liftKaehlerDifferential.liftBaseChange C (1 ⊗ₜ[R] D ℂ R f) = _
  rw [LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D]

def curveCoefficient (v : Derivation ℂ R C) (ω : Form ℂ R 2) : Ambient R C :=
  exteriorPower.oneEquiv C _ (interior 1 (ambientVelocity v)
    (exteriorMap (algebraMap R C) alongCurve 2 ω))

private theorem coefficient_projects (v : Derivation ℂ R C) (ω : Form ℂ R 2) :
    toCurveForm (curveCoefficient v ω) = contractRestrict v ω := by
  have h : ω ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R 2)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [curveCoefficient,exteriorMap_wedge,interior_wedge,Fin.sum_univ_two]
    rw [show a = ![a 0, a 1] from (List.ofFn_inj.mp (by simp [List.ofFn_succ]))]
    rw [contractRestrict_wedge]
    simp [ambientVelocity,alongCurve,toCurveForm,exteriorPower.oneEquiv_ιMulti,
      Fin.removeNth_apply,Fin.tail,sub_eq_add_neg]
  | zero => simp [curveCoefficient]
  | add x y _ _ hx hy =>
    change toCurveForm _ = _ at hx hy ⊢
    simpa [curveCoefficient, map_add] using congrArg₂ (· + ·) hx hy
  | smul a x _ hx =>
    unfold curveCoefficient
    rw [map_smulₛₗ,map_smul,map_smul,map_smul,map_smul,IsScalarTower.algebraMap_smul]
    exact congrArg (a • ·) hx

private theorem factor_contraction (v : Derivation ℂ R C) (f g : R)
    (hf : v f = 0) (hg : v g = 0) (ω : Form ℂ R 2) :
    let A := alongCurve (R := R) (C := C)
    interior 3 (ambientVelocity v)
      (exteriorMap (algebraMap R C) A 4 (front 3 (D ℂ R f) (front 2 (D ℂ R g) ω))) =
      front 2 (A (D ℂ R f)) (front 1 (A (D ℂ R g))
        ((exteriorPower.oneEquiv C _).symm (curveCoefficient v ω))) := by
  dsimp only
  rw [exteriorMap_front,exteriorMap_front,interior_front,interior_front,velocity_d,velocity_d,hf,hg]
  simp [curveCoefficient]
end Normal

open CycleQ2LiteralAbelJacobiMovingNormal (A B)
open CycleQ2LiteralAbelJacobiQPairCharts (BPair APair pairMap movingMap pairMap_source)
open CycleQ2LiteralThreefoldLiftTransition (jetMap sourceMap)
open CycleQ2LiteralThreefoldChartLift
open CycleQ2LiteralThreefoldResidueChartMaps
open CycleQ2LiteralThreefoldResidueCoordinates
open CycleQ2LiteralThreefoldPairMotion
open CycleQ2LiteralCylinderEvaluation
open CycleQ2LiteralAbelJacobiEquations (relativeEval dualEval chartMap dualEval_parameter)
open CycleQ2IncidenceSymbolFiber (H G)
open MvPolynomial

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower CycleQ2LiteralAbelJacobiContraction.fixedAlgebra
  CycleQ2LiteralAbelJacobiContraction.fixedTower reductionAlgebra fixedCurveTower familyReductionTower
  reductionPairAlgebra reductionPairTower baseAlgebra baseTower baseATower baseBTower
  ambientThickAlgebra ambientThickTower ambientClosedAlgebra ambientClosedTower ambientPairTower
attribute [local instance 2000] Algebra.toSMul Algebra.toModule

private def specializeDual {U E : Type} [CommRing U] [CommRing E] [Algebra ℂ U] [Algebra ℂ E]
    (f : U →ₐ[ℂ] E) (e : E) (he : e * e = 0) : DualNumber U →ₐ[ℂ] E :=
  DualNumber.lift ⟨(f,e),he,fun _ => Commute.all _ _⟩

variable (t : Fin 3 → ℂ) (i : Fin 4) (k : Fin 3) (p : CycleQ2SegreCech.Chart)

private abbrev eB := algebraMap ℂ[ε] (B t i) ε
private theorem eB_square : eB t i * eB t i = 0 := by
  rw [eB,← map_mul,DualNumber.eps_mul_eps,map_zero]
private abbrev seedEval := specializeDual (movingMap t i) (eB t i) (eB_square t i)

open CycleQ2IncidenceDehomogenizedChart (ChartPolynomial)
private theorem evaluates_jet (w : ChartPolynomial ℂ[ε]) :
    seedEval t i (jet (fixedChartMap i) w) = dualEval t i w := by
  apply RingHom.congr_fun (f := (seedEval t i).toRingHom.comp (jet (fixedChartMap i)))
  apply MvPolynomial.ringHom_ext
  · intro z
    simp only [RingHom.comp_apply,jet,dualEval,eval₂Hom_C]
    change seedEval t i ((fixedChartMap i (C z.fst),fixedChartMap i (C z.snd)) : DualNumber (T i)) =
      algebraMap ℂ[ε] (B t i) z
    change algebraMap ℂ (B t i) z.fst + algebraMap ℂ (B t i) z.snd * eB t i = _
    rw [chartMap_constant,chartMap_constant,eB,←map_mul,←map_add]
    apply congrArg (algebraMap ℂ[ε] (B t i))
    apply TrivSqZeroExt.ext
    · change z.fst + z.snd * 0 = z.fst
      ring
    · change 0 + (z.snd * 1 + 0 * 0) = z.snd
      ring
  · intro x
    simp only [RingHom.comp_apply,jet,dualEval,eval₂Hom_X']
    change seedEval t i (algebraMap (T i) (DualNumber (T i)) (fixedChartMap i (X x))) = relativeEval t i (X x)
    rw [seedEval,specializeDual,TrivSqZeroExt.algebraMap_eq_inl,DualNumber.lift_apply_inl]
    change chartMap t i (X x) = relativeEval t i (X x)
    simp [CycleQ2LiteralAbelJacobiEquations.chartMap]

private theorem moving_equations :
    seedEval t i (cubicJet i) = 0 ∧ seedEval t i (rowJet t i p) = 0 := by
  constructor
  · rw [cubicJet,evaluates_jet,dualEval_parameter]
    simp only [relativeEval,RingHom.comp_apply,CycleQ2IncidenceDehomogenizedChart.dehomogenizedMap_equation,map_zero]
  · rw [rowJet,evaluates_jet,dualEval_parameter]
    have h : Ideal.Quotient.mk (CycleQ2RelativeCurveChart.affineSectionIdeal
        CycleQ2IncidenceEtaleParameter.incidencePoint t i)
        (CycleQ2RelativeCurveChart.affineSectionEquation CycleQ2IncidenceEtaleParameter.incidencePoint t i p.1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨p.1, rfl⟩)
    change Algebra.TensorProduct.includeRight (R := CycleQ2IncidenceEtaleParameter.ParameterAlgebra) (A := ℂ[ε])
      (B := CycleQ2RelativeCurveChart.AffineCurveChart CycleQ2IncidenceEtaleParameter.incidencePoint t i)
      (Ideal.Quotient.mk _ (CycleQ2RelativeCurveChart.affineSectionEquation
        CycleQ2IncidenceEtaleParameter.incidencePoint t i p.1)) = 0
    rw [h,map_zero]

abbrev Pair := FixedOverlap i k
abbrev DualPair := DualNumber (Pair i k)
def toDualPair := jetMap (sourceMap i k)
private abbrev thickPoint := pairMap i k (movingMap t i)
private abbrev epsPair := algebraMap (B t i) (BPair t i k) (eB t i)
private theorem epsPair_square : epsPair t i k * epsPair t i k = 0 := by
  rw [epsPair,←map_mul,eB_square,map_zero]
def thickEvaluation := specializeDual (thickPoint t i k) (epsPair t i k) (epsPair_square t i k)

private theorem thickEvaluation_source (x : CycleQ2MarkedGysinNumerator.P i) :
    thickEvaluation t i k (toDualPair i k x) = algebraMap (B t i) (BPair t i k) (seedEval t i x) := by
  change thickPoint t i k (sourceMap i k x.fst) + thickPoint t i k (sourceMap i k x.snd) * _ =
    algebraMap (B t i) (BPair t i k) (movingMap t i x.fst + movingMap t i x.snd * _)
  simp only [thickPoint,pairMap_source,map_add,map_mul]
  rfl

abbrev cubic := toDualPair i k (cubicJet i)
abbrev row := toDualPair i k (rowJet t i p)
private theorem thick_pair_equations :
    thickEvaluation t i k (cubic i k) = 0 ∧ thickEvaluation t i k (row t i k p) = 0 := by
  rw [cubic,row,thickEvaluation_source,thickEvaluation_source,(moving_equations t i p).1,
    (moving_equations t i p).2,map_zero]
  exact ⟨rfl,rfl⟩

open CycleQ2LiteralAbelJacobiQPairReduction (reduce)
local instance thickAlgebra : Algebra (DualPair i k) (BPair t i k) :=
  (thickEvaluation t i k).toRingHom.toAlgebra
local instance thickTower : IsScalarTower ℂ (DualPair i k) (BPair t i k) :=
  IsScalarTower.of_algHom (thickEvaluation t i k)
local instance curveAlgebra : Algebra (DualPair i k) (APair t i k) :=
  ((reduce t i k).comp (thickEvaluation t i k)).toRingHom.toAlgebra
local instance curveTower : IsScalarTower ℂ (DualPair i k) (APair t i k) :=
  IsScalarTower.of_algHom ((reduce t i k).comp (thickEvaluation t i k))
local instance reductionTower : IsScalarTower (DualPair i k) (BPair t i k) (APair t i k) :=
  IsScalarTower.of_algebraMap_eq' rfl
local instance fixedThick : IsScalarTower (Pair i k) (DualPair i k) (BPair t i k) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change thickPoint t i k x = thickEvaluation t i k (TrivSqZeroExt.inl x)
    rw [thickEvaluation,specializeDual,DualNumber.lift_apply_inl]
local instance fixedCurve : IsScalarTower (Pair i k) (DualPair i k) (APair t i k) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply (Pair i k) (BPair t i k) (APair t i k),
      IsScalarTower.algebraMap_apply (DualPair i k) (BPair t i k) (APair t i k),
      ← IsScalarTower.algebraMap_apply (Pair i k) (DualPair i k) (BPair t i k)]

open CycleQ2LiteralThreefoldTestEdges (nativeEdge edgeAt)
open CycleQ2LiteralAbelJacobiQNativeSeedEvaluation (pairVelocity)
open CycleQ2CurveCylinderPullback (pullTwo contract_pullTwo)
open CycleQ2NativeDoubleLocalization (cochain localizedF localizedG localizedF_val localizedG_val)
open CycleQ2IncidenceLogSpread (relativeTwo onOverlap native_baseChange)
open CycleQ2LocalGysinProjection (cup22 clears_poles)

abbrev PoleRing := CycleQ2NativeDoubleLocalization.T (cubic i k) (row t i k p)
def poleSymbol : Form ℂ (PoleRing t i k p) 2 :=
  relativeTwo (l := ℂ) (onOverlap (toDualPair i k) (cubicJet i) (rowJet t i p))
    (markedSymbol t i p)
set_option maxRecDepth 4096 in
private theorem poleSymbol_eq : poleSymbol t i k p = cochain (K := ℂ) (cubic i k) (row t i k p) := by
  let φ := onOverlap (toDualPair i k) (cubicJet i) (rowJet t i p)
  have h : markedSymbol t i p = cochain (K := ℂ) (cubicJet i) (rowJet t i p) :=
    CycleQ2IncidenceSymbolDomain.marked t i p
  exact (congrArg (relativeTwo (l := ℂ) φ) h).trans
    (native_baseChange (l := ℂ) (toDualPair i k) (cubicJet i) (rowJet t i p))

abbrev testEdge := pullTwo (Pair i k) (DualPair i k) (nativeEdge i k)
abbrev velocity (ht : AlgebraicIndependent ℚ t) :=
  (pairVelocity t ht i k).compAlgebraMap (DualPair i k)

def nativeCoefficient (ht : AlgebraicIndependent ℚ t) := curveCoefficient (velocity t i k ht) (testEdge i k)

set_option maxRecDepth 4096 in
private theorem edge_coefficient (ht : AlgebraicIndependent ℚ t) :
    toCurveForm (nativeCoefficient t i k ht) =
      contractRestrict ((pairVelocity t ht i k).compAlgebraMap (FixedOverlap i k)) (nativeEdge i k) := by
  refine (coefficient_projects _ _).trans ((contract_pullTwo _ _).trans ?_)
  apply congrArg (fun v => contractRestrict v (nativeEdge i k))
  ext x
  change pairVelocity t ht i k (algebraMap (DualPair i k) (BPair t i k) (algebraMap (Pair i k) (DualPair i k) x)) =
    pairVelocity t ht i k (algebraMap (Pair i k) (BPair t i k) x)
  rw [← IsScalarTower.algebraMap_apply]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
/-- On the projective overlap the time contraction of the common incidence numerator
factors through both conormals. Its remaining covector restricts on the closed seed
pair to the actual moving-family evaluation of the native test edge. -/
theorem native_edge_projection (ht : AlgebraicIndependent ℚ t) :
    let C := APair t i k
    let l := IsScalarTower.toAlgHom ℂ (DualPair i k) (PoleRing t i k p)
    let F := cubic i k
    let G := row t i k p
    let ω := testEdge i k
    let j := alongCurve (R := DualPair i k) (C := C)
    let w := velocity t i k ht
    let β := nativeCoefficient t i k ht
    ∃ ν : Form ℂ (DualPair i k) 4,
      exteriorPullback l 4 ν = l (F*G) • cup22 (poleSymbol t i k p) (exteriorPullback l 2 ω) ∧
      interior 3 (ambientVelocity w) (exteriorMap (algebraMap (DualPair i k) C) j 4 ν) =
        front 2 (j (D ℂ (DualPair i k) F)) (front 1 (j (D ℂ (DualPair i k) G))
          ((exteriorPower.oneEquiv C _).symm β)) ∧
      toCurveForm β = contractRestrict ((pairVelocity t ht i k).compAlgebraMap (FixedOverlap i k)) (nativeEdge i k) := by
  dsimp only
  let F := cubic i k
  let G := row t i k p
  let ω := testEdge i k
  let w := velocity t i k ht
  let l := IsScalarTower.toAlgHom ℂ (DualPair i k) (PoleRing t i k p)
  refine ⟨front 3 (D ℂ _ F) (front 2 (D ℂ _ G) ω),?_,?_,edge_coefficient t i k ht⟩
  · have clear := clears_poles F G (localizedF (K := ℂ) F G) (localizedG (K := ℂ) F G)
      (localizedF_val _ _) (localizedG_val _ _) ω
    have h : (localizedF (K := ℂ) F G : PoleRing t i k p) * localizedG (K := ℂ) F G = l (F*G) := by
      rw [localizedF_val,localizedG_val,map_mul]; rfl
    exact clear.symm.trans ((congrArg (fun r : PoleRing t i k p =>
      r • cup22 (cochain (K := ℂ) F G) (exteriorPullback l 2 ω)) h).trans
      (congrArg (fun a : Form ℂ (PoleRing t i k p) 2 => l (F*G) • cup22 a (exteriorPullback l 2 ω))
        (poleSymbol_eq t i k p).symm))
  · have hf : w F = 0 := by
      change pairVelocity t ht i k (thickEvaluation t i k (cubic i k)) = 0
      rw [(thick_pair_equations t i k p).1,map_zero]
    have hg : w G = 0 := by
      change pairVelocity t ht i k (thickEvaluation t i k (row t i k p)) = 0
      rw [(thick_pair_equations t i k p).2,map_zero]
    exact factor_contraction w F G hf hg ω

/-- The ordinary two-equation quotient on this same marked projective
overlap. No identification with a different surface presentation is used. -/
abbrev graphQuotient :=
  CycleQ2DoubleGysinCotangent.intersectionRing (cubic i k) (row t i k p)

private abbrev graphQuotientMap : DualPair i k →ₐ[ℂ] graphQuotient t i k p :=
  Ideal.Quotient.mkₐ ℂ (CycleQ2DoubleGysinCotangent.ideal (cubic i k) (row t i k p))

/-- The actual moving-family evaluation factors through both original
equations. This is a specified map, rather than a replacement isomorphism. -/
def graphToThickening : graphQuotient t i k p →ₐ[ℂ] BPair t i k :=
  Ideal.Quotient.liftₐ _ (thickEvaluation t i k) (by
    have hker : CycleQ2DoubleGysinCotangent.ideal (cubic i k) (row t i k p) ≤
        RingHom.ker (thickEvaluation t i k).toRingHom := by
      rw [CycleQ2DoubleGysinCotangent.ideal,Ideal.span_le,Set.pair_subset_iff]
      exact ⟨(thick_pair_equations t i k p).1,(thick_pair_equations t i k p).2⟩
    exact fun _ hx => hker hx)

theorem graphToThickening_comp :
    (graphToThickening t i k p).comp (graphQuotientMap t i k p) = thickEvaluation t i k := by
  ext a
  rfl

/-- Restrict the native ambient test edge to the literal equation quotient. -/
def intrinsicTestEdge : Form ℂ (graphQuotient t i k p) 2 :=
  exteriorPullback (graphQuotientMap t i k p) 2 (testEdge i k)

theorem intrinsicTestEdge_toThickening :
    exteriorPullback (graphToThickening t i k p) 2 (intrinsicTestEdge t i k p) =
      exteriorPullback (thickEvaluation t i k) 2 (testEdge i k) := by
  rw [intrinsicTestEdge,← CycleQ2AffineDeRhamFunctorial.exteriorPullback_comp,graphToThickening_comp]

/-- The intrinsic edge gives a class in the same original pole quotient
used by the marked incidence logarithm. -/
def intrinsicGysinEdge :
    CycleQ2DoubleGysinOneForms.poleForms (K := ℂ) (cubic i k) (row t i k p) 4 :=
  CycleQ2DoubleGysinTwoForms.gysinTwo (cubic i k) (row t i k p) (intrinsicTestEdge t i k p)

theorem intrinsicGysinEdge_eq :
    intrinsicGysinEdge t i k p =
      (CycleQ2DoubleGysinOneForms.singleImages (K := ℂ) (cubic i k) (row t i k p) 4).mkQ
        (cup22 (poleSymbol t i k p)
          (exteriorPullback (IsScalarTower.toAlgHom ℂ (DualPair i k) (PoleRing t i k p)) 2 (testEdge i k))) := by
  rw [intrinsicGysinEdge,intrinsicTestEdge,CycleQ2DoubleGysinTwoForms.gysinTwo_projection,poleSymbol_eq]

/-- Changing an ambient lift by a form vanishing on the literal
equation quotient preserves its actual pole class. -/
theorem intrinsicGysinEdge_of_lift (ω : Form ℂ (DualPair i k) 2)
    (hω : exteriorPullback (graphQuotientMap t i k p) 2 ω = intrinsicTestEdge t i k p) :
    (CycleQ2DoubleGysinOneForms.singleImages (K := ℂ) (cubic i k) (row t i k p) 4).mkQ
      (cup22 (poleSymbol t i k p)
        (exteriorPullback (IsScalarTower.toAlgHom ℂ (DualPair i k) (PoleRing t i k p)) 2 ω)) =
      intrinsicGysinEdge t i k p := by
  rw [poleSymbol_eq,← CycleQ2DoubleGysinTwoForms.gysinTwo_projection,hω]
  rfl

set_option maxRecDepth 4096 in
/-- The intrinsic quotient Gysin class is represented by precisely the
regular four-form numerator whose marked contraction gives the native
moving edge. Both poles are divided out in their original localization;
the order of the two conormals and coefficient +1 are unchanged. -/
theorem intrinsic_edge_projection (ht : AlgebraicIndependent ℚ t) :
    let C := APair t i k
    let l := IsScalarTower.toAlgHom ℂ (DualPair i k) (PoleRing t i k p)
    let F := cubic i k
    let G := row t i k p
    let denominator := localizedF (K := ℂ) F G * localizedG (K := ℂ) F G
    let j := alongCurve (R := DualPair i k) (C := C)
    let w := velocity t i k ht
    let β := nativeCoefficient t i k ht
    ∃ ν : Form ℂ (DualPair i k) 4,
      intrinsicGysinEdge t i k p =
        (CycleQ2DoubleGysinOneForms.singleImages (K := ℂ) F G 4).mkQ
          ((↑denominator⁻¹ : PoleRing t i k p) • exteriorPullback l 4 ν) ∧
      interior 3 (ambientVelocity w) (exteriorMap (algebraMap (DualPair i k) C) j 4 ν) =
        front 2 (j (D ℂ (DualPair i k) F)) (front 1 (j (D ℂ (DualPair i k) G))
          ((exteriorPower.oneEquiv C _).symm β)) ∧
      toCurveForm β = contractRestrict ((pairVelocity t ht i k).compAlgebraMap (FixedOverlap i k))
        (nativeEdge i k) := by
  dsimp only
  obtain ⟨ν,hν,hcontract,hcurve⟩ := native_edge_projection t i k p ht
  refine ⟨ν,?_,hcontract,hcurve⟩
  let l := IsScalarTower.toAlgHom ℂ (DualPair i k) (PoleRing t i k p)
  let d := localizedF (K := ℂ) (cubic i k) (row t i k p) *
    localizedG (K := ℂ) (cubic i k) (row t i k p)
  have hd : (d : PoleRing t i k p) = l (cubic i k * row t i k p) := by
    change (localizedF (K := ℂ) (cubic i k) (row t i k p) : PoleRing t i k p) *
      localizedG (K := ℂ) (cubic i k) (row t i k p) = _
    rw [localizedF_val,localizedG_val,map_mul]
    rfl
  have hcancel : (↑d⁻¹ : PoleRing t i k p) * l (cubic i k * row t i k p) = 1 := by
    rw [← hd]
    simp
  change intrinsicGysinEdge t i k p =
    (CycleQ2DoubleGysinOneForms.singleImages (K := ℂ) (cubic i k) (row t i k p) 4).mkQ
      ((↑d⁻¹ : PoleRing t i k p) • exteriorPullback l 4 ν)
  rw [hν,smul_smul,hcancel,one_smul]
  exact intrinsicGysinEdge_eq t i k p

section FixedSexticTime
open CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
open CycleQ2GeometricSurfaceFirstOrder (dualMap)

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- Extend the original scalar map on both coordinates of a dual number. -/
private def timeScalar : ℂ[ε] →ₐ[ℂ] DualNumber A where
  toRingHom := dualMap (algebraMap ℂ A)
  commutes' r := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact map_zero (algebraMap ℂ A)

private theorem timeScalar_eps : timeScalar A ε = (ε : DualNumber A) := by
  apply TrivSqZeroExt.ext
  · exact map_zero (algebraMap ℂ A)
  · exact map_one (algebraMap ℂ A)

variable {K U : Type} [CommRing K] [Algebra ℂ K] [CommRing U] [Algebra ℂ U]
variable (s : K →ₐ[ℂ] ℂ[ε]) (f : RelativeLift.P) (h : RelativeLift.T f →ₐ[ℂ] U)

private theorem pointEvaluation_jet (p : MvPolynomial RelativeLift.Index K) :
    RelativeTaylor.pointEvaluation ((timeScalar U).comp s) f ((IsScalarTower.toAlgHom ℂ U (DualNumber U)).comp h) p =
      dualMap h.toRingHom (eval₂Hom (dualMap ((RelativeLift.q f).toRingHom.comp C))
        (fun a => algebraMap (RelativeLift.T f) (DualNumber (RelativeLift.T f)) ((RelativeLift.q f) (X a)))
          (map s.toRingHom p)) := by
  let j := eval₂Hom (dualMap ((RelativeLift.q f).toRingHom.comp C))
    (fun a => algebraMap (RelativeLift.T f) (DualNumber (RelativeLift.T f)) ((RelativeLift.q f) (X a)))
  have e : RelativeTaylor.pointEvaluation ((timeScalar U).comp s) f ((IsScalarTower.toAlgHom ℂ U (DualNumber U)).comp h) =
      (dualMap h.toRingHom).comp (j.comp (map s.toRingHom)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RelativeTaylor.pointEvaluation_constant]
      simp only [RingHom.comp_apply, map_C, j, eval₂Hom_C]
      apply TrivSqZeroExt.ext
      · exact (h.commutes (s r).fst).symm
      · exact (h.commutes (s r).snd).symm
    · intro a
      rw [RelativeTaylor.pointEvaluation_coordinate]
      simp only [RingHom.comp_apply, map_X, j, eval₂Hom_X']
      apply TrivSqZeroExt.ext
      · rfl
      · exact (map_zero h).symm
  exact DFunLike.congr_fun e p

abbrev overlapTimeScalar := timeScalar (Pair i k)

private abbrev fixedToDual := IsScalarTower.toAlgHom ℂ (Pair i k) (DualPair i k)

theorem movingOverlap_time :
    timePoint (overlapTimeScalar i k) i k (fixedToDual i k)
      (algebraMap CycleQ2IncidenceEtaleParameter.ParameterAlgebra (CycleQ2LiteralThreefoldLiftDifference.MarkedDifference.Ring i k)
        (algebraMap CycleQ2IncidenceTraceFamily.TraceRing _ CycleQ2IncidenceTraceFamily.traceParameter)) = ε := by
  exact (timePoint_time (overlapTimeScalar i k) i k (fixedToDual i k)).trans (timeScalar_eps _)

/-- The incidence polynomials on the moving overlap evaluate with their
actual coefficient jets and the stationary ambient coordinates. -/
theorem movingOverlap_polynomial (w : CycleQ2IncidenceSymbolFiber.P) :
    timePoint (overlapTimeScalar i k) i k (fixedToDual i k)
      (CycleQ2LiteralThreefoldLiftDifference.MarkedDifference.sourceRestrictionAlg i k
        (MarkedSpread.familyBasePoint i w)) =
      toDualPair i k (CycleQ2IncidenceSymbolFiber.markedMap i w) := by
  let s := (overlapTimeScalar i k).comp CycleQ2IncidenceFirstOrder.firstOrderMap
  let hs := MarkedSpread.firstOrder_fixesSextic (overlapTimeScalar i k)
  refine (CycleQ2LiteralThreefoldLiftDifference.MarkedDifference.timeMap_source s hs i k (fixedToDual i k) _).trans ?_
  refine (RelativeTaylor.movingPoint_base s _ _ _ _ _ _ w).trans ?_
  exact pointEvaluation_jet CycleQ2IncidenceFirstOrder.firstOrderMap
    (CycleQ2LiteralAbelJacobiEquations.seedF i) (sourceMap i k) w

theorem movingOverlap_graphEquations :
    let e := fun w => timePoint (overlapTimeScalar i k) i k (fixedToDual i k)
      (CycleQ2LiteralThreefoldLiftDifference.MarkedDifference.sourceRestrictionAlg i k (MarkedSpread.familyBasePoint i w))
    e (H i) = cubic i k ∧ e (G t i p) = row t i k p :=
  ⟨movingOverlap_polynomial i k (H i), movingOverlap_polynomial i k (G t i p)⟩

/-- The edge on the incidence base relative to sextic coefficients pulls
directly to the two-form used on the first-order ambient overlap. -/
theorem sexticEdge_dualPair :
    timeForms (overlapTimeScalar i k) i k (fixedToDual i k) 2 (sexticEdge i k) = testEdge i k := by
  rw [sexticEdge_time, ← nativeEdge_restrict i k (fixedToDual i k)]
  exact DFunLike.congr_fun (CycleQ2LiteralThreefoldPairMotion.exterior_pullTwo
    (R := Pair i k) (S := DualPair i k)) (nativeEdge i k)

open CycleQ2IncidenceTimeCurve (SexticRing)
open CycleQ2LiteralThreefoldLiftDifference
open CycleQ2LocalGysinProjection (equationNumerator equationNumerator_map)
attribute [local instance] sexticOverlapAlgebra

/-- The original incidence equation on the common open of the two chart lifts. -/
abbrev overlapEquation (w : CycleQ2IncidenceSymbolFiber.P) : MarkedDifference.Ring i k :=
  MarkedDifference.sourceRestrictionAlg i k (MarkedSpread.familyBasePoint i w)

/-- The four-form before specialization, relative to the varying sextic. -/
def familyNumerator : Form SexticRing (MarkedDifference.Ring i k) 4 :=
  equationNumerator (overlapEquation i k (H i)) (overlapEquation i k (G t i p)) (sexticEdge i k)

theorem familyNumerator_fraction :
    let f := overlapEquation i k (H i)
    let g := overlapEquation i k (G t i p)
    let j := IsScalarTower.toAlgHom SexticRing (MarkedDifference.Ring i k) (CycleQ2NativeDoubleLocalization.T f g)
    let u := localizedF (K := SexticRing) f g * localizedG (K := SexticRing) f g
    (↑u⁻¹ : CycleQ2NativeDoubleLocalization.T f g) • exteriorPullback j 4 (familyNumerator t i k p) =
      cup22 (cochain (K := SexticRing) f g) (exteriorPullback j 2 (sexticEdge i k)) :=
  CycleQ2IncidenceLogSpread.equationNumerator_fraction _ _ _

/-- Specialize the four-form as a single section, including both normal factors. -/
theorem familyNumerator_time :
    timeForms (overlapTimeScalar i k) i k (fixedToDual i k) 4 (familyNumerator t i k p) =
      equationNumerator (cubic i k) (row t i k p) (testEdge i k) := by
  let b := overlapTimeScalar i k
  let g := fixedToDual i k
  let d := timeDifferential b i k g
  refine (equationNumerator_map (timePoint b i k g) d.val d.property _ _ (sexticEdge i k)).trans ?_
  change equationNumerator
    (timePoint b i k g (overlapEquation i k (H i)))
    (timePoint b i k g (overlapEquation i k (G t i p)))
    (timeForms b i k g 2 (sexticEdge i k)) = _
  rw [(movingOverlap_graphEquations t i k p).1, (movingOverlap_graphEquations t i k p).2,
    sexticEdge_dualPair]

/-- The class of the specialized family numerator, with its original two poles,
is the intrinsic Gysin class of the marked graph on this overlap. -/
theorem familyNumerator_markedClass :
    let f := cubic i k
    let g := row t i k p
    let j := IsScalarTower.toAlgHom ℂ (DualPair i k) (PoleRing t i k p)
    let u := localizedF (K := ℂ) f g * localizedG (K := ℂ) f g
    (CycleQ2DoubleGysinOneForms.singleImages (K := ℂ) f g 4).mkQ
      ((↑u⁻¹ : PoleRing t i k p) • exteriorPullback j 4
        (timeForms (overlapTimeScalar i k) i k (fixedToDual i k) 4 (familyNumerator t i k p))) =
      intrinsicGysinEdge t i k p := by
  dsimp only
  rw [familyNumerator_time, CycleQ2IncidenceLogSpread.equationNumerator_fraction,
    ← poleSymbol_eq, ← intrinsicGysinEdge_eq]

/-- Restrict the varying two-form to the common graph where the original
incidence cubic and row both vanish. -/
abbrev familyGraphRing := CycleQ2DoubleGysinCotangent.intersectionRing
  (overlapEquation i k (H i)) (overlapEquation i k (G t i p))

def familyGraphEdge : Form SexticRing (familyGraphRing t i k p) 2 :=
  exteriorPullback (Ideal.Quotient.mkₐ SexticRing
    (CycleQ2DoubleGysinCotangent.ideal (overlapEquation i k (H i)) (overlapEquation i k (G t i p)))) 2
    (sexticEdge i k)

private abbrev markedTime := timePoint (overlapTimeScalar i k) i k (fixedToDual i k)

private theorem markedThick_zero :
    thickEvaluation t i k (markedTime i k (overlapEquation i k (H i))) = 0 ∧
    thickEvaluation t i k (markedTime i k (overlapEquation i k (G t i p))) = 0 := by
  rw [(movingOverlap_graphEquations t i k p).1, (movingOverlap_graphEquations t i k p).2]
  exact thick_pair_equations t i k p

/-- The actual first-order thickening evaluates ordinary forms on the
two-equation quotient over the sextic coefficient ring. -/
abbrev familyGraphToThickForms (n : ℕ) :=
  CycleQ2IncidenceLogSpread.intersectionAfter sexticSeed (markedTime i k)
    (timePoint_sextic (overlapTimeScalar i k) i k (fixedToDual i k))
    (overlapEquation i k (H i)) (overlapEquation i k (G t i p)) (thickEvaluation t i k)
    (markedThick_zero t i k p).1 (markedThick_zero t i k p).2 n

theorem familyGraphEdge_thick :
    familyGraphToThickForms t i k p 2 (familyGraphEdge t i k p) =
      exteriorPullback (thickEvaluation t i k) 2 (testEdge i k) := by
  refine (CycleQ2IncidenceLogSpread.intersectionAfter_restrict sexticSeed (markedTime i k)
    (timePoint_sextic (overlapTimeScalar i k) i k (fixedToDual i k))
    _ _ (thickEvaluation t i k) (markedThick_zero t i k p).1 (markedThick_zero t i k p).2 2 (sexticEdge i k)).trans ?_
  exact congrArg (exteriorPullback (thickEvaluation t i k) 2) (sexticEdge_dualPair i k)

abbrev movingEdgeOnGraph := (exteriorPullback (graphQuotientMap t i k p) 2).toAddMonoidHom.comp
  (timeForms (overlapTimeScalar i k) i k (fixedToDual i k) 2).toAddMonoidHom

/-- The graph's cubic and row are imposed after the first-order
specialization of the varying edge. -/
theorem movingEdgeOnGraph_test :
    movingEdgeOnGraph t i k p (sexticEdge i k) = intrinsicTestEdge t i k p :=
  congrArg (exteriorPullback (graphQuotientMap t i k p) 2) (sexticEdge_dualPair i k)

theorem movingEdgeOnGraph_gysin :
    CycleQ2DoubleGysinTwoForms.gysinTwo (k := ℂ) (cubic i k) (row t i k p)
      (movingEdgeOnGraph t i k p (sexticEdge i k)) = intrinsicGysinEdge t i k p :=
  congrArg _ (movingEdgeOnGraph_test t i k p)

/-- Mixed curve coefficient obtained directly on the moving time overlap. -/
def movingCoefficient (ht : AlgebraicIndependent ℚ t) :=
  curveCoefficient (velocity t i k ht)
    (timeForms (overlapTimeScalar i k) i k (fixedToDual i k) 2 (sexticEdge i k))

theorem movingCoefficient_eq (ht : AlgebraicIndependent ℚ t) :
    movingCoefficient t i k ht = nativeCoefficient t i k ht :=
  congrArg (curveCoefficient (velocity t i k ht)) (sexticEdge_dualPair i k)

/-- Contracting the specialized regular four-form leaves both ordered
conormals and the coefficient measured on the marked curve. -/
theorem familyNumerator_contraction (ht : AlgebraicIndependent ℚ t) :
    let C := APair t i k
    let j := alongCurve (R := DualPair i k) (C := C)
    let w := velocity t i k ht
    interior 3 (ambientVelocity w) (exteriorMap (algebraMap (DualPair i k) C) j 4
      (timeForms (overlapTimeScalar i k) i k (fixedToDual i k) 4 (familyNumerator t i k p))) =
        front 2 (j (D ℂ (DualPair i k) (cubic i k))) (front 1 (j (D ℂ (DualPair i k) (row t i k p)))
          ((exteriorPower.oneEquiv C _).symm (movingCoefficient t i k ht))) := by
  dsimp only
  rw [familyNumerator_time, movingCoefficient_eq]
  apply factor_contraction
  · change pairVelocity t ht i k (thickEvaluation t i k (cubic i k)) = 0
    rw [(thick_pair_equations t i k p).1, map_zero]
  · change pairVelocity t ht i k (thickEvaluation t i k (row t i k p)) = 0
    rw [(thick_pair_equations t i k p).2, map_zero]

private theorem thickTest_coefficient (ht : AlgebraicIndependent ℚ t) :
    contractRestrict (pairVelocity t ht i k) (exteriorPullback (thickEvaluation t i k) 2 (testEdge i k)) =
      toCurveForm (movingCoefficient t i k ht) := by
  rw [movingCoefficient_eq]
  change contractRestrict (pairVelocity t ht i k)
    (CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap
      (IsScalarTower.toAlgHom ℂ (DualPair i k) (BPair t i k)) 2 (testEdge i k)) = _
  rw [CycleQ2LiteralThreefoldPairMotion.exterior_pullTwo, contract_pullTwo]
  exact (coefficient_projects (velocity t i k ht) (testEdge i k)).symm

/-- The signed Čech coefficient can be read on the actual varying graph.
First evaluate its regular edge on the thickening, then contract there. -/
theorem familyGraphEdge_coefficient (ht : AlgebraicIndependent ℚ t) :
    contractRestrict (pairVelocity t ht i k) (familyGraphToThickForms t i k p 2 (familyGraphEdge t i k p)) =
      toCurveForm (movingCoefficient t i k ht) := by
  rw [familyGraphEdge_thick, thickTest_coefficient]

open CycleQ2IncidenceEtaleParameter (ParameterAlgebra seedMap)
open CycleQ2IncidenceFirstOrder (firstOrderMap firstOrderMap_fst)

/-- Denominators from coefficient opens containing the marked incidence point. -/
abbrev markedGraphDenominators : Submonoid (familyGraphRing t i k p) :=
  ((IsUnit.submonoid ℂ).comap seedMap).map (algebraMap ParameterAlgebra (familyGraphRing t i k p))

def familyGraphEdgeAtSeed :=
  LocalizedModule.mkLinearMap (markedGraphDenominators t i k p)
    (Form SexticRing (familyGraphRing t i k p) 2) (familyGraphEdge t i k p)

theorem familyGraphEdgeAtSeed_ne_zero (ht : AlgebraicIndependent ℚ t)
    (h : toCurveForm (movingCoefficient t i k ht) ≠ 0) : familyGraphEdgeAtSeed t i k p ≠ 0 := by
  refine CycleQ2IncidenceLogSpread.intersectionAfter_germ_ne_zero sexticSeed (markedTime i k)
    (timePoint_sextic (overlapTimeScalar i k) i k (fixedToDual i k)) _ _ (thickEvaluation t i k)
    (markedThick_zero t i k p).1 (markedThick_zero t i k p).2 seedMap firstOrderMap.toRingHom
    (overlapTimeScalar i k).toRingHom firstOrderMap_fst
    (MarkedDifference.timeMap_scalar ((overlapTimeScalar i k).comp firstOrderMap)
      (MarkedSpread.firstOrder_fixesSextic (overlapTimeScalar i k)) i k (fixedToDual i k)) _ ?_
  intro hz
  apply h
  rw [← familyGraphEdge_coefficient t i k p ht]
  exact (congrArg (contractRestrict (pairVelocity t ht i k)) hz).trans (map_zero _)

section IncidenceCurve
open CycleQ2IncidenceEtaleParameter (incidencePoint)
open CycleQ2RelativeCurveChart (AffineCurveChart affineSectionIdeal)
open CycleQ2IncidenceDehomogenizedChart (dehomogenizedMap)
open scoped TensorProduct

abbrev overlapPolynomial := (MarkedDifference.sourceRestrictionAlg i k).toRingHom.comp
  (MarkedSpread.familyBasePoint i)

abbrev curvePolynomial : CycleQ2IncidenceSymbolFiber.P →+* AffineCurveChart incidencePoint t i :=
  (Ideal.Quotient.mk (affineSectionIdeal incidencePoint t i)).comp (dehomogenizedMap incidencePoint i)

abbrev curveOverlapIdeal := (RingHom.ker (curvePolynomial t i)).map (overlapPolynomial i k)
abbrev curveOverlapRing := MarkedDifference.Ring i k ⧸ curveOverlapIdeal t i k

section TensorPresentation
local instance : Algebra CycleQ2IncidenceSymbolFiber.P (MarkedDifference.Ring i k) :=
  (overlapPolynomial i k).toAlgebra
local instance : Algebra CycleQ2IncidenceSymbolFiber.P (AffineCurveChart incidencePoint t i) :=
  (curvePolynomial t i).toAlgebra

/-- The overlap cut out by all curve equations is the base change of the
original affine incidence curve chart to the moving ambient overlap. -/
def curveOverlapTensor : curveOverlapRing t i k ≃ₐ[MarkedDifference.Ring i k]
    MarkedDifference.Ring i k ⊗[CycleQ2IncidenceSymbolFiber.P] AffineCurveChart incidencePoint t i :=
  CycleQ2IncidenceLogSpread.closedChartTensorEquiv
    (show Function.Surjective (curvePolynomial t i) from
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
end TensorPresentation

section CurveOpen
open CategoryTheory AlgebraicGeometry
open CycleQ2FirstOrderCurveCharts (originalCurveChart originalCurveChart_overBase)
open CycleQ2RelativeConstantCurve (relativeCurve relativeCurveToBase)

/-- The chart on which the edge is evaluated is an open of the original
projective incidence curve, with its original parameter morphism. -/
theorem exists_curveOverlapOpen :
    ∃ j : Spec (CommRingCat.of (curveOverlapRing t i k)) ⟶ relativeCurve incidencePoint t,
      IsOpenImmersion j ∧ j ≫ relativeCurveToBase incidencePoint t =
        Spec.map (CommRingCat.ofHom (algebraMap ParameterAlgebra (curveOverlapRing t i k))) := by
  let F := MarkedSpread.familyEquation i
  let s := MarkedSpread.denominator i
  let u := (MarkedSpread.familyTaylor i (MvPolynomial.X (some k))).fst
  let v := CommonChart.base (MarkedDifference.sourceTaylor i k)
    (MarkedSpread.denominator (MarkedDifference.targetIndex i k))
  have hF : curvePolynomial t i F = 0 := by
    simp only [F, curvePolynomial, MarkedSpread.familyEquation, RingHom.comp_apply,
      CycleQ2IncidenceDehomogenizedChart.dehomogenizedMap_equation, map_zero]
  obtain ⟨h,ho,he⟩ := CycleQ2IncidenceLogSpread.CurveChartOpen.exists_curve_open
    (P := CycleQ2IncidenceSymbolFiber.P) (C := AffineCurveChart incidencePoint t i) (curvePolynomial t i)
    (show Function.Surjective (curvePolynomial t i) from Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective) F s u v hF
  change (h.comp (curvePolynomial t i)) = (Ideal.Quotient.mk _).comp (overlapPolynomial i k) at he
  let j := Spec.map (CommRingCat.ofHom (R := AffineCurveChart incidencePoint t i)
    (S := curveOverlapRing t i k) h)
  letI : IsOpenImmersion j := ho
  refine ⟨j ≫ originalCurveChart t i, inferInstance, ?_⟩
  rw [Category.assoc, originalCurveChart_overBase]
  change Spec.map (CommRingCat.ofHom (R := AffineCurveChart incidencePoint t i) (S := curveOverlapRing t i k) h) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  have hscalar := DFunLike.congr_fun he (MvPolynomial.C a)
  have ha : overlapPolynomial i k (MvPolynomial.C a) = algebraMap ParameterAlgebra (MarkedDifference.Ring i k) a :=
    ((MarkedDifference.sourceRestrictionAlg i k).comp (MarkedSpread.familyBasePointAlg i)).commutes a
  exact hscalar.trans (congrArg (Ideal.Quotient.mk (curveOverlapIdeal t i k)) ha)

end CurveOpen


private theorem curvePolynomial_time (w : CycleQ2IncidenceSymbolFiber.P) :
    thickEvaluation t i k (markedTime i k (overlapPolynomial i k w)) =
      algebraMap (B t i) (BPair t i k) (relativeEval t i w) := by
  refine ((congrArg (thickEvaluation t i k) (movingOverlap_polynomial i k w)).trans
    (thickEvaluation_source t i k _)).trans ?_
  exact congrArg (algebraMap (B t i) (BPair t i k))
    ((evaluates_jet t i (MvPolynomial.map firstOrderMap.toRingHom w)).trans (dualEval_parameter t i w))

private theorem curveOverlapIdeal_time :
    curveOverlapIdeal t i k ≤ RingHom.ker ((thickEvaluation t i k).toRingHom.comp (markedTime i k)) := by
  let v := (algebraMap (B t i) (BPair t i k)).comp
    (Algebra.TensorProduct.includeRight (R := ParameterAlgebra) (A := ℂ[ε])
      (B := AffineCurveChart incidencePoint t i)).toRingHom
  exact CycleQ2IncidenceLogSpread.mappedKernel_le_of_evaluation
    (overlapPolynomial i k) (curvePolynomial t i) _ v (curvePolynomial_time t i k)

def curveOverlapEdge : Form SexticRing (curveOverlapRing t i k) 2 :=
  exteriorPullback (Ideal.Quotient.mkₐ SexticRing (curveOverlapIdeal t i k)) 2 (sexticEdge i k)

abbrev curveOverlapToThickForms (n : ℕ) := CycleQ2IncidenceLogSpread.quotientAfter
  sexticSeed (markedTime i k) (timePoint_sextic (overlapTimeScalar i k) i k (fixedToDual i k))
  (curveOverlapIdeal t i k) (thickEvaluation t i k) (curveOverlapIdeal_time t i k) n

theorem curveOverlapEdge_thick :
    curveOverlapToThickForms t i k 2 (curveOverlapEdge t i k) =
      exteriorPullback (thickEvaluation t i k) 2 (testEdge i k) := by
  refine (CycleQ2IncidenceLogSpread.quotientAfter_restrict sexticSeed (markedTime i k)
    (timePoint_sextic (overlapTimeScalar i k) i k (fixedToDual i k))
    _ (thickEvaluation t i k) (curveOverlapIdeal_time t i k) 2 (sexticEdge i k)).trans ?_
  exact congrArg (exteriorPullback (thickEvaluation t i k) 2) (sexticEdge_dualPair i k)

def curveOverlapEdgeAtSeed := LocalizedModule.mkLinearMap
  (((IsUnit.submonoid ℂ).comap seedMap).map (algebraMap ParameterAlgebra (curveOverlapRing t i k)))
  (Form SexticRing (curveOverlapRing t i k) 2) (curveOverlapEdge t i k)

theorem curveOverlapEdgeAtSeed_ne_zero (ht : AlgebraicIndependent ℚ t)
    (h : toCurveForm (movingCoefficient t i k ht) ≠ 0) : curveOverlapEdgeAtSeed t i k ≠ 0 := by
  refine CycleQ2IncidenceLogSpread.quotientAfter_germ_ne_zero sexticSeed (markedTime i k)
    (timePoint_sextic (overlapTimeScalar i k) i k (fixedToDual i k))
    _ (thickEvaluation t i k) (curveOverlapIdeal_time t i k) seedMap firstOrderMap.toRingHom
    (overlapTimeScalar i k).toRingHom firstOrderMap_fst
    (MarkedDifference.timeMap_scalar ((overlapTimeScalar i k).comp firstOrderMap)
      (MarkedSpread.firstOrder_fixesSextic (overlapTimeScalar i k)) i k (fixedToDual i k)) _ ?_
  intro hz
  have he : exteriorPullback (thickEvaluation t i k) 2 (testEdge i k) = 0 :=
    (curveOverlapEdge_thick t i k).symm.trans hz
  apply h
  rw [← thickTest_coefficient t i k ht, he, map_zero]


section GenericChart
open CategoryTheory AlgebraicGeometry
open CycleQ2IncidenceTimeCurve (parameterToSextics parameterToSextics_smooth_relative_one)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2RelativeConstantCurve (relativeCurveToBase)

open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing rawToMonic monicSeedEval monicSeedEval_comp)
local instance : Algebra SexticRing MonicRing := rawToMonic.toAlgebra

/-- The edge on a smooth affine open of the family, pulled back as an
ordinary two-form on its fiber over the generic monic sextic field. -/
def GenericCurveOverlapEdge (s : ParameterAlgebra) : Prop :=
  let A := curveOverlapRing t i k
  let L := Localization.Away (algebraMap ParameterAlgebra A s)
  s ∉ seedBasePoint.asIdeal ∧ Algebra.Smooth SexticRing L ∧
    CycleQ2IncidenceLogSpread.GenericFiberForms.genericSlicePullback SexticRing MonicRing L 2
      (exteriorPullback (IsScalarTower.toAlgHom SexticRing A L) 2 (curveOverlapEdge t i k)) ≠ 0

theorem exists_genericCurveOverlapEdge (W : (AlgebraicGeometry.Spec (CommRingCat.of ParameterAlgebra)).Opens)
    (hW : seedBasePoint ∈ W) (ht : AlgebraicIndependent ℚ t)
    (h : toCurveForm (movingCoefficient t i k ht) ≠ 0) :
    ∃ s : ParameterAlgebra, PrimeSpectrum.basicOpen s ≤ W ∧ GenericCurveOverlapEdge t i k s := by
  obtain ⟨j,hj,he⟩ := exists_curveOverlapOpen t i k
  letI := hj
  obtain ⟨V,hV,hsm,_,_⟩ := CycleQ2LiteralAbelJacobiSeedLiftDimension.dimension_one_neighborhood_of_seedMinorCover t
    (CycleQ2LiteralAbelJacobiBertiniMinor.prime_minor_of_independent t ht)
  letI := hsm
  letI := parameterToSextics_smooth_relative_one
  letI : IsScalarTower SexticRing ParameterAlgebra (MarkedDifference.Ring i k) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let τ : MonicRing →ₐ[ℂ] ℂ := { __ := monicSeedEval, commutes' := fun a => MvPolynomial.eval_C a }
  have hτ (r : SexticRing) : τ (algebraMap SexticRing MonicRing r) = sexticSeed r :=
    DFunLike.congr_fun monicSeedEval_comp r
  apply CycleQ2IncidenceLogSpread.quotientAfter_generic_slice
    (curveOverlapIdeal t i k) (relativeCurveToBase incidencePoint t) j he parameterToSextics rfl seedMap
    firstOrderMap.toRingHom (overlapTimeScalar i k).toRingHom firstOrderMap_fst V hV W hW sexticSeed τ hτ
    (markedTime i k) (timePoint_sextic (overlapTimeScalar i k) i k (fixedToDual i k))
    (thickEvaluation t i k) (curveOverlapIdeal_time t i k)
    (MarkedDifference.timeMap_scalar ((overlapTimeScalar i k).comp firstOrderMap)
      (MarkedSpread.firstOrder_fixesSextic (overlapTimeScalar i k)) i k (fixedToDual i k)) (curveOverlapEdge t i k)
  change curveOverlapToThickForms t i k 2 (curveOverlapEdge t i k) ≠ 0
  intro hz
  apply h
  rw [← thickTest_coefficient t i k ht, ← curveOverlapEdge_thick t i k, hz, map_zero]
end GenericChart

end IncidenceCurve

end FixedSexticTime

section RelativeTest
open CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge (familyEdge specializeForms familyEdge_seed)

/-- Restrict a relative edge two-form to the closed marked fiber, pull it to
the first-order overlap and then to the original cubic-and-row graph. -/
def relativeEdgeOnGraph :=
  (exteriorPullback (graphQuotientMap t i k p) 2).toAddMonoidHom.comp
    ((pullTwo (Pair i k) (DualPair i k)).toAddMonoidHom.comp
      (specializeForms i k (AlgHom.id ℂ (Pair i k)) 2).toAddMonoidHom)

/-- The actual varying edge gives the intrinsic marked test on this graph. -/
theorem relativeEdgeOnGraph_test :
    relativeEdgeOnGraph t i k p (familyEdge i k) = intrinsicTestEdge t i k p := by
  exact congrArg (fun ω => exteriorPullback (graphQuotientMap t i k p) 2 (pullTwo (Pair i k) (DualPair i k) ω))
    (familyEdge_seed i k (AlgHom.id ℂ (Pair i k)))

/-- The ordered Gysin product of a specialized relative edge uses the native
pole quotient of these same two marked equations. -/
def relativeEdgeGysin :=
  (CycleQ2DoubleGysinTwoForms.gysinTwo (k := ℂ) (cubic i k) (row t i k p)).toAddMonoidHom.comp
    (relativeEdgeOnGraph t i k p)

theorem relativeEdgeGysin_test :
    relativeEdgeGysin t i k p (familyEdge i k) = intrinsicGysinEdge t i k p :=
  congrArg (CycleQ2DoubleGysinTwoForms.gysinTwo (k := ℂ) (cubic i k) (row t i k p))
    (relativeEdgeOnGraph_test t i k p)

/-- Contraction of the cleared numerator of the relative test product keeps
both ordered conormals. Its curve coefficient is the contraction of the
specialized relative edge used by the signed twelve-open detector. -/
theorem relativeEdgeGysin_contraction (ht : AlgebraicIndependent ℚ t) :
    let C := APair t i k
    let l := IsScalarTower.toAlgHom ℂ (DualPair i k) (PoleRing t i k p)
    let F := cubic i k
    let G := row t i k p
    let denominator := localizedF (K := ℂ) F G * localizedG (K := ℂ) F G
    let j := alongCurve (R := DualPair i k) (C := C)
    let w := velocity t i k ht
    let β := nativeCoefficient t i k ht
    ∃ ν : Form ℂ (DualPair i k) 4,
      relativeEdgeGysin t i k p (familyEdge i k) =
        (CycleQ2DoubleGysinOneForms.singleImages (K := ℂ) F G 4).mkQ
          ((↑denominator⁻¹ : PoleRing t i k p) • exteriorPullback l 4 ν) ∧
      interior 3 (ambientVelocity w) (exteriorMap (algebraMap (DualPair i k) C) j 4 ν) =
        front 2 (j (D ℂ (DualPair i k) F)) (front 1 (j (D ℂ (DualPair i k) G))
          ((exteriorPower.oneEquiv C _).symm β)) ∧
      toCurveForm β = contractRestrict ((pairVelocity t ht i k).compAlgebraMap (FixedOverlap i k))
        (specializeForms i k (AlgHom.id ℂ (Pair i k)) 2 (familyEdge i k)) := by
  simpa only [relativeEdgeGysin_test, familyEdge_seed, nativeEdge] using intrinsic_edge_projection t i k p ht

end RelativeTest

section Cech
open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralThreefoldVertexMotion
open CycleQ2LiteralThreefoldCurveEvaluationRefinement CycleQ2LiteralThreefoldSurfaceTestLifts
open CycleQ2LiteralAbelJacobiQNativeSeedEvaluation CycleQ2LiteralAbelJacobiQPairSeedSections
open CycleQ2LiteralAbelJacobiEvaluationChart CycleQ2LiteralAbelJacobiEvaluationFiber
open CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
open CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralAbelJacobiQPullback
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2LiteralMovingResidueCurve CycleQ2LiteralMovingResidueAdjunction.AffineFrame
open CycleQ2LiteralProjectiveIntersections CycleQ2LiteralNativeGaugeSections
open CycleQ2FiniteInjectiveCech CycleQ2FiniteCechHOne CycleQ2InjectiveCech
open CycleQ2LiteralMovingCurveDifferentialNonzero CycleQ2GeometricSheafLocalIso

local instance (Z : Scheme.{0}) : HasExt.{1} (AbSheaf Z) := HasExt.standard _
variable (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

private theorem over_chart (u v : Vertex) (W : (Curve t).Opens) (hu : W ≤ vertexOpen t u)
    (hv : W ≤ vertexOpen t v) :
    W ≤ (seedToTime t V hV ≫ toThreefold V t) ⁻¹ᵁ (fixedOpen (chartIndex u) ⊓ fixedOpen (chartIndex v)) := by
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (hu.trans (vertex_le_test t V hV u)) (hv.trans (vertex_le_test t V hV v))

private theorem on_chart (u : Vertex) (W : (Curve t).Opens) (hu : W ≤ vertexOpen t u) :
    W ≤ (seedChart t (chartIndex u)).opensRange :=
  hu.trans ((vertexWithin t u).trans (seedChart_opensRange t (chartIndex u)).ge)

variable (ht : AlgebraicIndependent ℚ t)
def coefficientOn (u v : Vertex) (h : chartIndex u < chartIndex v) (W : (Curve t).Opens)
    (hu : W ≤ vertexOpen t u) (hv : W ≤ vertexOpen t v) :=
  let i := chartIndex u
  let j := chartIndex v
  let U := fixedOpen i ⊓ fixedOpen j
  let k := slot i j h
  seedOne t i k W (withinNativePair t i V hV j h U inf_le_right W
    (over_chart t V hV u v W hu hv) (on_chart t u W hu))
    (toCurveForm (movingCoefficient t i k ht))

set_option maxRecDepth 4096 in
private theorem on_increasing_edge (u v : Vertex) (h : chartIndex u < chartIndex v) (W : (Curve t).Opens)
    (hu : W ≤ vertexOpen t u) (hv : W ≤ vertexOpen t v) :
    edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) u v W hu hv =
      coefficientOn t V hV ht u v h W hu hv := by
  let i := chartIndex u
  let j := chartIndex v
  let k := slot i j h
  let U := fixedOpen i ⊓ fixedOpen j
  let hW := over_chart t V hV u v W hu hv
  let hY := on_chart t u W hu
  simp only [coefficientOn, movingCoefficient_eq]
  exact (nativeTest_edge t V hV ht u v W hu hv).trans
    ((evaluatedTest_native t ht i V hV j h U inf_le_left inf_le_right W hW hY).trans
      (congrArg (seedOne t i k W (withinNativePair t i V hV j h U inf_le_right W hW hY))
        (edge_coefficient t i k ht).symm))

/-- The ordinary curve coefficient of the marked numerators, with signs on
reversed pairs of the twelve projective vertex opens. -/
def numeratorCochain : One (curveForms t) (vertexOpen t) := fun u v =>
  let W := vertexOpen t u ⊓ vertexOpen t v
  if h : chartIndex u < chartIndex v then coefficientOn t V hV ht u v h W inf_le_left inf_le_right
  else if h : chartIndex v < chartIndex u then -coefficientOn t V hV ht v u h W inf_le_right inf_le_left
  else 0

set_option maxRecDepth 4096 in
theorem numerator_cochain_eq : numeratorCochain t V hV ht = nativeTest t V hV ht := by
  funext u v
  let W := vertexOpen t u ⊓ vertexOpen t v
  let F := curveForms t
  let U := vertexOpen t
  let c := nativeTest t V hV ht
  have hu : W ≤ U u := inf_le_left
  have hv : W ≤ U v := inf_le_right
  have he : edgeValue F U c u v W hu hv = c u v := res_self F W _
  change _ = c u v
  rw [← he]
  dsimp only [numeratorCochain]
  by_cases h : chartIndex u < chartIndex v
  · exact (dif_pos h).trans (on_increasing_edge t V hV ht u v h W hu hv).symm
  · refine (dif_neg h).trans ?_
    by_cases h' : chartIndex v < chartIndex u
    · refine (dif_pos h').trans ?_
      have hz := oneCocycle_diagonal c (nativeTest_closed t V hV ht) u W hu
      have hs := nativeTest_closed t V hV ht u v u W hu hv hu
      change edgeValue F U c u u W hu hu = edgeValue F U c u v W hu hv + edgeValue F U c v u W hv hu at hs
      change edgeValue F U c u u W hu hu = 0 at hz
      exact (congrArg Neg.neg (on_increasing_edge t V hV ht v u h' W hv hu).symm).trans
        (eq_neg_of_add_eq_zero_left (hs.symm.trans hz)).symm
    · refine (dif_neg h').trans (Eq.trans ?_ (nativeTest_edge t V hV ht u v W hu hv).symm)
      have diagonal (a b : Fin 4) (e : a = b) (ha : W ≤ testCover t V hV a) (hb : W ≤ testCover t V hV b) :
          0 = edgeValue F (testCover t V hV) (evaluatedTest t ht V hV) a b W ha hb := by
        subst b
        exact (oneCocycle_diagonal (evaluatedTest t ht V hV) (evaluatedTest_closed t ht V hV) a W ha).symm
      exact diagonal _ _ (le_antisymm (le_of_not_gt h') (le_of_not_gt h)) _ _

theorem numerator_closed : IsOneCocycle (curveForms t) (vertexOpen t) (numeratorCochain t V hV ht) :=
  (numerator_cochain_eq t V hV ht).symm ▸ nativeTest_closed t V hV ht

/-- The curve cohomology class of the actual marked numerator coefficients. -/
theorem numerator_class :
    cechOneClass (vertexOpen t) (vertexOpen_cover t) (numeratorCochain t V hV ht)
      (numerator_closed t V hV ht) = -curveClass t := by
  simpa only [numerator_cochain_eq] using (evaluated_class_native t V hV ht).symm.trans
    (CycleQ2LiteralThreefoldCurvePairing.signed_class t ht V hV)
/-- The signed class has nonzero scalar trace on every regular marked seed curve. -/
theorem numerator_trace_ne_zero (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    differentialTrace t hreg (cechOneClass (vertexOpen t) (vertexOpen_cover t) (numeratorCochain t V hV ht)
      (numerator_closed t V hV ht)) ≠ 0 := by
  rw [numerator_class,map_neg]
  exact neg_ne_zero.mpr (differentialTrace_curveClass_ne_zero t hreg)

include V hV in
private theorem exists_nonzero_markedCoefficient (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    ∃ (i : Fin 4) (k : Fin 3), toCurveForm (movingCoefficient t i k ht) ≠ 0 := by
  classical
  by_contra! h
  have hz : numeratorCochain t V hV ht = 0 := by
    funext u v
    dsimp only [numeratorCochain]
    split_ifs <;> simp [coefficientOn, h]
  let Z := CycleQ2FiniteCechOneAdditivity.oneCocycles (F := curveForms t) (vertexOpen t)
  have hcycle : (⟨numeratorCochain t V hV ht, numerator_closed t V hV ht⟩ : Z) = 0 :=
    Subtype.ext hz
  let c := CycleQ2FiniteCechOneAdditivity.cechOneClassHom (F := curveForms t)
    (vertexOpen t) (vertexOpen_cover t)
  apply numerator_trace_ne_zero t V hV ht hreg
  change differentialTrace t hreg (c ⟨numeratorCochain t V hV ht, numerator_closed t V hV ht⟩) = 0
  rw [hcycle, map_zero, map_zero]

include V hV ht in
/-- The marked trace detects one chart pair on which every choice of
equation row has nonzero graph edge after localization at the marked
parameter point. -/
theorem exists_nonzero_familyGraphEdgeAtSeed (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    ∃ (i : Fin 4) (k : Fin 3), ∀ p : CycleQ2SegreCech.Chart, familyGraphEdgeAtSeed t i k p ≠ 0 := by
  obtain ⟨i,k,h⟩ := exists_nonzero_markedCoefficient t V hV ht hreg
  exact ⟨i,k,fun p => familyGraphEdgeAtSeed_ne_zero t i k p ht h⟩

include V hV ht in
/-- The marked trace detects the two-form on the affine incidence curve itself
after base change to one moving overlap and localization at the marked parameter. -/
theorem exists_nonzero_curveOverlapEdgeAtSeed (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    ∃ (i : Fin 4) (k : Fin 3), curveOverlapEdgeAtSeed t i k ≠ 0 := by
  obtain ⟨i,k,h⟩ := exists_nonzero_markedCoefficient t V hV ht hreg
  exact ⟨i,k,curveOverlapEdgeAtSeed_ne_zero t i k ht h⟩

open CategoryTheory.Limits CycleQ2LiteralIncidenceRelativeSpread
  CycleQ2LiteralIncidenceNormalizedSlice CycleQ2LiteralIncidenceRelativeCompletion
  CycleQ2LiteralIncidenceRelativeCorrespondence CycleQ2LiteralIncidenceGenericCorrespondence
  CycleQ2GenericSmoothCurveGraph CycleQ2SurvivingProductGysin
open CycleQ2NativeWeightedCover (ambientToField)

/-- The class on the literal generic graph and the nonzero trace of the marked
numerator use the same parameter curve and the same section. -/
theorem exists_literal_graph_with_seed_trace :
    ∃ (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (V : parameterScheme.Opens)
      (hV : seedBasePoint ∈ V) (C : Scheme) (c : C ⟶ Spec (CommRingCat.of genericField))
      (r : C ⟶ Completion V) (hc : r ≫ structureMap V = c ≫ genericPoint)
      (D : Scheme) (j : D ⟶ C) (a : D ⟶ Time toRaw V)
      (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V),
      let m := fromTest V t r j a ha
      let b := m.imageι ≫ embeddingGeneric V t r c hc
      IsIntegral C ∧ IsProper c ∧ SmoothOfRelativeDimension 1 c ∧
      CycleQ2MarkedGenericSurvives.SeedCompatible t V hV c r j a ∧
      ∃ (U : genericAmbient.Opens) (S : Scheme) (I : S ⟶ pullback c (U.ι ≫ ambientToField))
        (v : S ⟶ TestSurface V t a),
        IsOpenImmersion v ∧ IsPullback I (v ≫ m.toImage) (literalOpen c U) b ∧ LiteralClass c U I ∧
        ∃ hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i,
          let τ := differentialTrace t hreg (cechOneClass (vertexOpen t) (vertexOpen_cover t)
            (numeratorCochain t V hV ht) (numerator_closed t V hV ht))
          τ = -differentialTrace t hreg (curveClass t) ∧ τ ≠ 0 := by
  obtain ⟨t,ht,V,hV,C,c,r,hc,D,j,a,ha,hC,hp,hs,_,_,_,U,_,_,S,i,v,_,hvo,_,_,
    ⟨_,hseed⟩,_,⟨hpb,hLit⟩,_⟩ := exists_seed_compatible_literal_product
  obtain ⟨hreg,htrace⟩ := hseed.1
  refine ⟨t,ht,V,hV,C,c,r,hc,D,j,a,ha,hC,hp,hs,hseed,U,S,_,v,hvo,hpb,hLit,hreg,?_⟩
  dsimp only
  rw [numerator_class,map_neg]
  exact ⟨rfl,neg_ne_zero.mpr htrace⟩

/-- The seed-compatible family supplies the marked parameters and regularity
needed for a nonzero germ on an actual affine incidence curve overlap. -/
theorem exists_incidenceCurve_germ :
    ∃ t : Fin 3 → ℂ, AlgebraicIndependent ℚ t ∧
      ∃ (i : Fin 4) (k : Fin 3), curveOverlapEdgeAtSeed t i k ≠ 0 := by
  obtain ⟨t,ht,V,hV,C,c,r,hc,D,j,a,ha,_,_,_,hseed,_⟩ := exists_literal_graph_with_seed_trace
  obtain ⟨hreg,_⟩ := hseed.1
  exact ⟨t,ht,exists_nonzero_curveOverlapEdgeAtSeed t V hV ht hreg⟩

open CycleQ2LiteralIncidenceGenericSmoothCurve (testMap)
open CycleQ2IncidenceLogSpread.MarkedParameterOpen (parameterProjection)
open CycleQ2IncidenceTimeCurve (parameterToSextics)
open CycleQ2LiteralIncidenceTimeCurve (toIncidence seed seed_to_incidence)
open CycleQ2LiteralAbelJacobiTimeFamily (seedLift seedLift_fac)

/-- The generic overlap can be selected inside the same integral time
neighborhood used to normalize the proper parameter curve. -/
theorem exists_generic_form_on_marked_parameter_open :
    ∃ (t : Fin 3 → ℂ) (_ : AlgebraicIndependent ℚ t) (V : parameterScheme.Opens)
      (hV : seedBasePoint ∈ V) (C : Scheme) (c : C ⟶ Spec (CommRingCat.of genericField))
      (D : Scheme) (a : D ⟶ Time toRaw V) (U : (Time toRaw V).Opens),
      IsIntegral C ∧ IsProper c ∧ SmoothOfRelativeDimension 1 c ∧
      CycleQ2MarkedParameterSpread.marked V hV ∈ U ∧ IsIntegral U.toScheme ∧
      IsIntegral ((testMap V) ⁻¹ᵁ U).toScheme ∧
      (∃ k : D ⟶ ((testMap V) ⁻¹ᵁ U).toScheme, IsOpenImmersion k ∧ IsDominant k ∧
        k ≫ ((testMap V) ⁻¹ᵁ U).ι ≫ testMap V = a) ∧
      ∃ (i : Fin 4) (k : Fin 3) (s : ParameterAlgebra),
        (parameterProjection toRaw parameterToSextics V) ⁻¹ᵁ (PrimeSpectrum.basicOpen s) ≤ U ∧
        GenericCurveOverlapEdge t i k s := by
  obtain ⟨t,ht,V,hV,C,c,r,hc,D,j,a,ha,hC,hp,hd,hseed,_⟩ := exists_literal_graph_with_seed_trace
  obtain ⟨hreg,_⟩ := hseed.1
  obtain ⟨U,_,hm,hI,hK,_,rK,k,hk,hdom,he,_⟩ := hseed.2
  obtain ⟨W,hw,hW⟩ := CycleQ2IncidenceLogSpread.MarkedParameterOpen.marked_neighborhood
    toRaw parameterToSextics V toIncidence seed (default : Spec (CommRingCat.of ℂ))
    (seedLift V hV) (seedLift_fac V hV) (fixedToTime toRaw V seedPoint seedPoint_toRaw)
    (fixedToTime_snd toRaw V seedPoint seedPoint_toRaw) U hm
  rw [seed_to_incidence] at hw
  obtain ⟨i,l,h⟩ := exists_nonzero_markedCoefficient t V hV ht hreg
  obtain ⟨s,hs,hform⟩ := exists_genericCurveOverlapEdge t i l W hw ht h
  refine ⟨t,ht,V,hV,C,c,D,a,U,hC,hp,hd,hm,hI,hK,⟨k,hk,hdom,he⟩,i,l,s,?_,hform⟩
  rw [← hW]
  exact fun _ hx => hs hx

/-- The marked trace detects a nonzero ordinary two-form on a smooth affine
chart over the function field of the normalized monic sextics. -/
theorem exists_incidenceCurve_generic_form :
    ∃ (t : Fin 3 → ℂ) (_ : AlgebraicIndependent ℚ t) (i : Fin 4) (k : Fin 3)
      (s : CycleQ2IncidenceEtaleParameter.ParameterAlgebra), GenericCurveOverlapEdge t i k s := by
  obtain ⟨t,ht,_,_,_,_,_,_,_,_,_,_,_,_,_,_,i,k,s,_,h⟩ := exists_generic_form_on_marked_parameter_open
  exact ⟨t,ht,i,k,s,h⟩

end Cech

end ProjectiveEdge
end CycleQ2MarkedGysinNumerator
#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.native_edge_projection
#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.intrinsic_edge_projection
#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.numerator_class
#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.numerator_trace_ne_zero

#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.exists_literal_graph_with_seed_trace

#print axioms CycleQ2IncidenceSymbolDomain.common_test_product
#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.relativeEdgeGysin_contraction

#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.familyNumerator_markedClass
#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.movingEdgeOnGraph_gysin

#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.exists_nonzero_familyGraphEdgeAtSeed

#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.exists_nonzero_curveOverlapEdgeAtSeed

#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.exists_incidenceCurve_germ

#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.exists_incidenceCurve_generic_form

#print axioms CycleQ2IncidenceLogSpread.GenericFiberForms.sliceOne_d
#print axioms CycleQ2IncidenceLogSpread.exists_slice_generic_chart_form

#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.exists_generic_form_on_marked_parameter_open
