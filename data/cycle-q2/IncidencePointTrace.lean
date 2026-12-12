import Proposal.GeometricHodgeTwistTorus
import HodgeComputer.Constructions.CechDeRham.RegularImmersionClass
import Proposal.MonicTraceSection
import Proposal.NativeActualVolumeAction
import Proposal.GeometricMarkedProjectionSurvives
import Proposal.TopTraceInjective
import HodgeComputer.Constructions.CechDeRham.CechRefinement
import Proposal.IncidenceCupHyperplaneSymbol
import Proposal.NativeCanonicalContractionFaces

section

/-!
# The simple Laurent residue at the origin of the base chart

For the localized cubic chart, dividing a polynomial by the product
of the three base coordinates puts precisely its constant term in
Laurent degree (-1, -1, -1).

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointTrace

open CycleQ2SeedQuotientFiniteFree (Base)
open CycleQ2SeedCechLocalization
open CycleQ2TorusCubicTrace (Coefficients)

variable (k : Type) [Field k] (S : Finset (Fin 3))

/-- Inverse of the product of the inverted coordinates. -/
def reciprocal : Coefficients (R := k) S :=
  IsLocalization.Away.invSelf (baseProduct k S)

theorem reciprocal_mul :
    reciprocal k S * algebraMap (Base k) (Coefficients (R := k) S) (baseProduct k S) = 1 := by
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf (baseProduct k S)

theorem laurent_reciprocal :
    localizationToLaurent k S (reciprocal k S) = T k (-openExponent S) := by
  have hr := congrArg (localizationToLaurent k S) (reciprocal_mul k S)
  let r : coordinateLocalization k S := reciprocal k S
  change localizationToLaurent k S
    (r * algebraMap (Base k) (coordinateLocalization k S) (baseProduct k S)) =
      localizationToLaurent k S 1 at hr
  rw [map_mul, localizationToLaurent_algebraMap, baseToLaurent_baseProduct, map_one] at hr
  have e := congrArg (fun z => z * T k (-openExponent S)) hr
  simpa only [mul_assoc, T_mul, add_neg_cancel, T_zero, mul_one, one_mul] using e

variable {k}

/-- The three simple poles recover evaluation at the origin. -/
theorem constant_residue (hS : S = Finset.univ) (p : Base k) :
    (localizationToLaurent k S
      (reciprocal k S * algebraMap (Base k) (Coefficients (R := k) S) p)).coeff (fun _ => -1) =
      MvPolynomial.constantCoeff p := by
  have he : (fun _ : Fin 3 => (-1 : ℤ)) = -openExponent S := by
    ext i
    simp [openExponent, hS]
  let r : coordinateLocalization k S := reciprocal k S
  have hr : localizationToLaurent k S r = T k (-openExponent S) := laurent_reciprocal k S
  change (localizationToLaurent k S
    (r * algebraMap (Base k) (coordinateLocalization k S) p)).coeff (fun _ => -1) = _
  rw [map_mul, localizationToLaurent_algebraMap, hr, mul_comm, coeff_mul_T,
    he, sub_self, ← map_zero castExponent, MvPolynomial.constantCoeff_eq]
  exact Finsupp.mapDomain_apply_of_injective castExponent_injective _ _

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.constant_residue

end

section

/-!
## The ordinary torus trace in the localized cubic chart

We use the original normal-first coordinates and the original sheaf
trace. Transport along the canonical map of section rings identifies
the pullback of a cubic form with its intrinsic realization.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham Opposite
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial monicUnit localizedMap)
open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeCubicIntrinsicForms (sectionEquiv realize)
open CycleQ2HodgeTwistLocalization (inverted)
open CycleQ2TorusCubicTrace (Cubic)
open CycleQ2SharedNativeTraceLinear (Torus torusTrace torusTrace_native)
open CycleQ2NativeCarrierTransport (canonicalRingEquiv)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2NativeActualVolumeAction (sectionMapSec)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2IntrinsicOrdinaryExterior (toSheaf)

private theorem pull_cubic {k A B C : Type} [Field k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] (a : A ≃ₐ[k] C) (b : B ≃ₐ[k] C)
    (n : ℕ) (ω : deRhamModule k A n) :
    deRhamMap b.toAlgHom n (deRhamMap (a.trans b.symm).toAlgHom n ω) =
      exteriorPullback a.toAlgHom n ω := by
  rw [CycleQ2SharedIntrinsic.exteriorPullback_eq]
  have h : b.toAlgHom.comp (a.trans b.symm).toAlgHom = a.toAlgHom :=
    AlgHom.ext fun x => b.apply_symm_apply (a x)
  exact (LinearMap.congr_fun (deRhamMap_comp b.toAlgHom (a.trans b.symm).toAlgHom n) ω).symm.trans
    (congrArg (fun f : A →ₐ[k] C => deRhamMap f n ω) h)

variable {k : Type} [Field k] [CharZero k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)

local instance : Algebra k Γ(threefold φ,Torus φ) :=
  (sectionCoefficients (toBase φ) (Torus φ)).toAlgebra

local notation "U" => monicUnit φ hm
local notation "S" => inverted 0 Finset.univ
local notation "E" => sectionEquiv φ (U) 0 Finset.univ (Finset.mem_univ 0)

/-- Identify the localized cubic with the section algebra of the ordinary torus. -/
def toTorus : Cubic φ 0 (U) (S) ≃ₐ[k] Sec (toBase φ) (Torus φ) :=
  (E).symm.trans (canonicalRingEquiv (toBase φ) (Torus φ)).symm

theorem toTorus_localizedMap (x : Hyp (polynomial φ 0)) :
    toTorus φ hm (localizedMap φ hm 0 (S) x) =
      sectionMapSec φ (Torus φ) (Finset.inf_le (Finset.mem_univ 0)) x := by
  rw [← CycleQ2HodgeMonicFaceTrace.sectionEquiv_chart φ hm 0 Finset.univ (Finset.mem_univ 0)]
  exact congrArg (canonicalRingEquiv (toBase φ) (Torus φ)).symm
    ((E).symm_apply_apply (CycleQ2HodgeCanonicalChartVolumes.sectionMap φ 0 (Torus φ)
      (Finset.inf_le (Finset.mem_univ 0)) x))

variable (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]

/-- Transporting an ordinary form across the cubic chart preserves the actual trace. -/
theorem torusTrace_toTorus (ω : deRhamModule k (Cubic φ 0 (U) (S)) 3) :
    torusTrace φ hg hm (deRhamMap (toTorus φ hm).toAlgHom 3 ω) =
      CycleQ2HodgeMonicFaceTrace.sectionTrace φ hm 0 Finset.univ (Finset.mem_univ 0) (hg 0)
        (realize φ (U) 0 Finset.univ (Finset.mem_univ 0) 3 ω) := by
  rw [torusTrace_native, CycleQ2HodgeMonicCanonicalTrace.sectionTrace_eq]
  apply congrArg (CycleQ2HodgeMonicFaceTrace.sectionTrace φ hm 0 Finset.univ (Finset.mem_univ 0) (hg 0))
  exact congrArg ((toSheaf (toBase φ) 3 3).app (op (Torus φ)))
    (pull_cubic (E).symm (canonicalRingEquiv (toBase φ) (Torus φ)) 3 ω)

/-- The ordered logarithmic symbol can be read with arbitrary lifts to units
of the ordinary torus coordinates. Only their values matter. -/
theorem torusTrace_symbol (χ : Cubic φ 0 (U) (S)) (t : Fin 3 → (Cubic φ 0 (U) (S))ˣ)
    (u : Fin 3 → (Sec (toBase φ) (Torus φ))ˣ)
    (hu : ∀ i, (u i).val = toTorus φ hm (t i).val) :
    torusTrace φ hg hm (toTorus φ hm χ • regularImmersionTheta (K := k) u) =
      CycleQ2HodgeMonicFaceTrace.sectionTrace φ hm 0 Finset.univ (Finset.mem_univ 0) (hg 0)
        (realize φ (U) 0 Finset.univ (Finset.mem_univ 0) 3
          (χ • regularImmersionTheta (K := k) t)) := by
  have e : (fun i => Units.map (toTorus φ hm).toAlgHom.toMonoidHom (t i)) = u :=
    funext fun i => Units.ext (hu i).symm
  rw [← torusTrace_toTorus, deRhamMap_smul, regularImmersionTheta_map, e]
  rfl

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.toTorus_localizedMap
#print axioms CycleQ2IncidencePointTrace.torusTrace_toTorus
#print axioms CycleQ2IncidencePointTrace.torusTrace_symbol

end

section

/-!
## Extending a quadratic numerator across the missing projective face

Write the weighted coordinate as two fractions, one for each pair of
linear denominators. Each pair has degree two, so the resulting sections
exist even at the hyperplane where the original affine coordinates cease
to be defined. The product calculation is in the ordinary section ring.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

open CategoryTheory AlgebraicGeometry HomogeneousLocalization HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase grade cone coord coord_mem_grade coordinateOpen)
open CycleQ2GeometricProjectiveCurve.Twisted (res res_comp)
open CycleQ2HodgeBoundaryPencil (linearCombination linearCombination_homogeneous
  linearCombination_single linearOpen ratio ratio_comp ratio_self ratio_restrict)
open CycleQ2HodgeTwistRatios (normalized)
open CycleQ2HodgeEulerChartDerivations (mk)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2NativeActualVolumeAction (sectionMapSec sectionMapSec_coordinate)
open CycleQ2WeightedChartTransition (evaluate_eq_normalized)
open CycleQ2GeometricIncidenceProj (geometricWeight)

variable {k : Type} [Field k] (φ : CoeffRing →+* k)

local notation "z" => Pi.single (0 : Fin 4) (1 : k)
local notation "w" => coord φ (Fin.last 4)
local notation "x" => coord φ (Fin.castSucc (0 : Fin 4))

private theorem w_mem : (w) ∈ grade φ 2 := coord_mem_grade φ (Fin.last 4)

variable {V W : (threefold φ).Opens} (a b : Fin 4 → k)

private theorem product_le (ha : V ≤ linearOpen φ a) (hb : V ≤ linearOpen φ b) :
    V ≤ Proj.basicOpen (grade φ) (linearCombination φ a * linearCombination φ b) := by
  rw [Proj.basicOpen_mul]
  exact le_inf ha hb

variable [CharZero k]

private def pairSection (ha : V ≤ linearOpen φ a) (hb : V ≤ linearOpen φ b) : Γ(threefold φ,V) :=
  res (threefold φ).sheaf (product_le φ a b ha hb)
    (Proj.awayToSection (grade φ) _
      (Away.mk (grade φ) (SetLike.mul_mem_graded (linearCombination_homogeneous φ a)
        (linearCombination_homogeneous φ b)) 1 (w) (by simpa using w_mem φ)))

private abbrev denominator (ha : V ≤ linearOpen φ a) (q : V) :
    letI : q.val.asHomogeneousIdeal.toIdeal.IsPrime := q.val.isPrime
    q.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨linearCombination φ a, ha q.property⟩

private abbrev baseDen (h₀ : V ≤ coordinateOpen φ 0) (q : V) :
    letI : q.val.asHomogeneousIdeal.toIdeal.IsPrime := q.val.isPrime
    q.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨x, h₀ q.property⟩

private theorem pair_value (ha : V ≤ linearOpen φ a) (hb : V ≤ linearOpen φ b) (q : V) :
    ((pairSection φ a b ha hb).val q).val =
      Localization.mk (w) ((denominator φ a ha q * denominator φ b hb q) ^ 1) := rfl

private theorem factor_value (ha : V ≤ linearOpen φ a) (q : V) :
    ((ratio φ a (z) V ha).val q).val = Localization.mk (x) (denominator φ a ha q) := by
  change Localization.mk (linearCombination φ (z)) (denominator φ a ha q ^ 1) = _
  rw [linearCombination_single, pow_one]

omit [CharZero k] in
private theorem weight_value (h₀ : V ≤ coordinateOpen φ 0) (q : V) :
    ((normalized φ 0 (w) (w_mem φ) V h₀).val q).val =
      Localization.mk (w) (baseDen φ h₀ q ^ 2) := rfl

private theorem fraction_identity {A : Type} [CommRing A] {M : Submonoid A}
    (p : A) (u v t : M) :
    Localization.mk p ((u * v) ^ 1) = Localization.mk p (t ^ 2) *
      (Localization.mk (t : A) u * Localization.mk (t : A) v) := by
  rw [pow_one, Localization.mk_mul, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, SubmonoidClass.coe_pow, one_mul]
  ring

private theorem pair_eq (ha : V ≤ linearOpen φ a) (hb : V ≤ linearOpen φ b)
    (h₀ : V ≤ coordinateOpen φ 0) :
    pairSection φ a b ha hb = normalized φ 0 (w) (w_mem φ) V h₀ *
      (ratio φ a (z) V ha * ratio φ b (z) V hb) := by
  apply Subtype.ext
  funext q
  apply HomogeneousLocalization.val_injective
  change ((pairSection φ a b ha hb).val q).val =
    ((normalized φ 0 (w) (w_mem φ) V h₀).val q *
      ((ratio φ a (z) V ha).val q * (ratio φ b (z) V hb).val q)).val
  erw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul,
    pair_value φ a b ha hb q, weight_value φ h₀ q, factor_value φ a ha q, factor_value φ b hb q]
  exact fraction_identity (w) _ _ (baseDen φ h₀ q)

/-- The vertical affine coordinate in the normal-first chart. -/
def vertical (h₀ : W ≤ coordinateOpen φ 0) : Sec (toBase φ) W :=
  sectionMapSec φ W h₀ (mk (polynomial φ 0) (MvPolynomial.X 0))

private theorem vertical_eq (h₀ : W ≤ coordinateOpen φ 0) :
    vertical φ h₀ = (normalized φ 0 (w) (w_mem φ) W h₀ : Sec (toBase φ) W) := by
  rw [vertical, sectionMapSec_coordinate]
  exact evaluate_eq_normalized φ 0 W h₀ (MvPolynomial.X (Fin.last 4))
    (MvPolynomial.isWeightedHomogeneous_X k geometricWeight (Fin.last 4))

private def pair (ha : V ≤ linearOpen φ a) (hb : V ≤ linearOpen φ b) : Sec (toBase φ) V :=
  pairSection φ a b ha hb

def inverseFactor (ha : V ≤ linearOpen φ a) : Sec (toBase φ) V :=
  ratio φ a (z) V ha

private theorem pair_res (ha : V ≤ linearOpen φ a) (hb : V ≤ linearOpen φ b)
    (h : W ≤ V) (h₀ : W ≤ coordinateOpen φ 0) :
    secRes (toBase φ) h (pair φ a b ha hb) = vertical φ h₀ *
      (inverseFactor φ a (h.trans ha) * inverseFactor φ b (h.trans hb)) := by
  rw [vertical_eq]
  have he : secRes (toBase φ) h (pair φ a b ha hb) =
      pair φ a b (h.trans ha) (h.trans hb) :=
    res_comp (threefold φ).sheaf (product_le φ a b ha hb) h _
  exact he.trans (pair_eq φ a b (h.trans ha) (h.trans hb) h₀)

private theorem inverseFactor_res (ha : V ≤ linearOpen φ a) (h : W ≤ V) :
    secRes (toBase φ) h (inverseFactor φ a ha) = inverseFactor φ a (h.trans ha) :=
  ratio_restrict φ a (z) ha h

private theorem combine_pairs {A : Type} [CommRing A] (u : Fin 4 → A) (p l m : A) :
    p * (u 0 * u 1) * (p * (u 2 * u 3)) +
      l * (p * (u 0 * u 1)) * (u 2 * u 3) + m * ∏ i, u i =
    (p ^ 2 + l * p + m) * ∏ i, u i := by
  rw [Fin.prod_univ_four]
  ring

variable (L : Fin 4 → Fin 4 → k) (hV : ∀ i, V ≤ linearOpen φ (L i))
    (h : W ≤ V) (h₀ : W ≤ coordinateOpen φ 0)

/-- The section with four linear denominators extends across the face
at infinity, independently of the choice of the subopen. -/
theorem extend_quadratic (l m : k) :
    ∃ s : Sec (toBase φ) V, secRes (toBase φ) h s =
      (vertical φ h₀ ^ 2 + algebraMap k _ l * vertical φ h₀ + algebraMap k _ m) *
        ∏ i, inverseFactor φ (L i) (h.trans (hV i)) := by
  let t := pair φ (L 0) (L 1) (hV 0) (hV 1)
  let u := pair φ (L 2) (L 3) (hV 2) (hV 3)
  let d := fun i => inverseFactor φ (L i) (hV i)
  refine ⟨t * u + algebraMap k _ l * t * (d 2 * d 3) + algebraMap k _ m * ∏ i, d i, ?_⟩
  simp only [t, u, d, map_add, map_mul, map_prod, AlgHom.commutes, pair_res φ _ _ _ _ h h₀,
    inverseFactor_res]
  exact combine_pairs (fun i => inverseFactor φ (L i) (h.trans (hV i))) _ _ _

private theorem inverse_unit (ha : W ≤ linearOpen φ a) (h₀' : W ≤ linearOpen φ (z))
    (u : (Sec (toBase φ) W)ˣ) (hu : (u : Sec (toBase φ) W) = ratio φ (z) a W h₀') :
    inverseFactor φ a ha = (↑u⁻¹ : Sec (toBase φ) W) := by
  apply left_inv_eq_right_inv _ u.val_inv
  rw [hu]
  exact (ratio_comp φ a (z) a W ha h₀').trans (ratio_self φ a W ha)

include hV in
/-- The same extension with the inverses of the actual logarithmic units. -/
theorem extend_quadratic_units (l m : k) (u : Fin 4 → (Sec (toBase φ) W)ˣ)
    (h₀' : W ≤ linearOpen φ (z))
    (hu : ∀ i, (u i : Sec (toBase φ) W) = ratio φ (z) (L i) W h₀') :
    ∃ s : Sec (toBase φ) V, secRes (toBase φ) h s =
      (vertical φ h₀ ^ 2 + algebraMap k _ l * vertical φ h₀ + algebraMap k _ m) *
        ∏ i, (↑(u i)⁻¹ : Sec (toBase φ) W) := by
  obtain ⟨s, hs⟩ := extend_quadratic φ L hV h h₀ l m
  refine ⟨s, hs.trans ?_⟩
  apply congrArg (fun d : Sec (toBase φ) W =>
    (vertical φ h₀ ^ 2 + algebraMap k _ l * vertical φ h₀ + algebraMap k _ m) * d)
  exact Finset.prod_congr rfl fun i _ => inverse_unit φ (L i) (h.trans (hV i)) h₀' (u i) (hu i)

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.extend_quadratic_units

end

section

/-!
## Changing a single open in a four-chart residue calculation

Suppose two ordered covers have one different denominator, leaving the
initial chart fixed. If the difference of the ordered three-cochains
extends across the initial chart on the combined cover, the two
cocycles represent the same coherent class. Insert the replacement
next to the original chart. The given extension supplies the missing
face of a cocycle on these five opens.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2TopTraceInjective (extend_faces)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of k)) {p : ℕ}

section Ordered

variable [X.IsSeparated] (V : FinAffineCover X) (β : Fin 4 → Fin V.m)
    (hβ : Function.Bijective β)

include hβ in
private theorem boundary_of_ordered_zero
    (x : cechObj s V.open_ p 3) (h : cechDiff s V.open_ p 3 x = 0) (hx : x β = 0) :
    ∃ b : cechObj s V.open_ p 2, cechDiff s V.open_ p 2 b = x := by
  let C := cechFormComplex s V p
  obtain ⟨a, ha⟩ := (cechAltPureIncl_isQuasiIso s V.open_ V.isAffine p 3).surjective
    (C.mkH 3 x h)
  induction a using Submodule.Quotient.induction_on with | H a => ?_
  obtain ⟨a, ha'⟩ := a
  change cechAltSubmodule s V.open_ p 3 at a
  have he : cechDiff s V.open_ p 3 a.val = 0 := congrArg Subtype.val ha'
  change C.mkH 3 a.val he = C.mkH 3 x h at ha
  obtain ⟨b, hb⟩ := (C.mem_boundaries_succ_iff 2 _).mp ((C.mkH_eq_mkH_iff _ _ _ _ _).mp ha)
  change cechObj s V.open_ p 2 at b
  change cechDiff s V.open_ p 2 b = a.val - x at hb
  obtain ⟨b', hb', hbβ⟩ := extend_faces V (q := 2) β hβ.1 (fun i => b (β ∘ i.succAbove))
  have eq : cechDiff s V.open_ p 2 b' = a.val := by
    apply IsAltCech.ext_of_equiv s V.open_ (Equiv.ofBijective β hβ) (hb'.cechDiff s V) a.prop
    have e := congrFun hb β
    change cechDiff s V.open_ p 2 b β = a.val β - x β at e
    rw [hx, sub_zero] at e
    refine Eq.trans ?_ e
    change (∑ j : Fin 4, (-1 : ℤ) ^ j.val •
      deRhamSecRes s (opensInter_le_face V.open_ β j) p (b' (β ∘ j.succAbove))) = _
    simp only [hbβ]
    rfl
  exact ⟨b' - b, by rw [map_sub, eq, hb, sub_sub_cancel]⟩

include hβ in
/-- The value on an enumeration determines the coherent class, including
for cocycles that have not been alternated. -/
theorem class_eq_of_ordered
    (x y : cechObj s V.open_ p 3)
    (hx : cechDiff s V.open_ p 3 x = 0) (hy : cechDiff s V.open_ p 3 y = 0)
    (hxy : x β = y β) :
    (cechFormComplex s V p).mkH 3 x hx = (cechFormComplex s V p).mkH 3 y hy := by
  refine ((cechFormComplex s V p).mkH_eq_mkH_iff 3 x y hx hy).mpr ?_
  refine ((cechFormComplex s V p).mem_boundaries_succ_iff 2 (x - y)).mpr ?_
  exact boundary_of_ordered_zero s V β hβ (x - y) (by rw [map_sub, hx, hy, sub_zero])
    (sub_eq_zero.mpr hxy)

end Ordered

section Faces

variable (M : FinAffineCover X) (α : Fin 5 → Fin M.m)
    (hα : Function.Bijective α)

local notation "face" => (fun j : Fin 5 => M.inter (α ∘ Fin.succAbove j))

include hα in
private theorem three_faces {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : deRhamSec s (face a) p) (y : deRhamSec s (face b) p) (z : deRhamSec s (face c) p)
    (hsum : (-1 : ℤ) ^ a.val • deRhamSecRes s (opensInter_le_face M.open_ α a) p x +
        ((-1 : ℤ) ^ b.val • deRhamSecRes s (opensInter_le_face M.open_ α b) p y +
        (-1 : ℤ) ^ c.val • deRhamSecRes s (opensInter_le_face M.open_ α c) p z) = 0) :
    ∃ w : cechObj s M.open_ p 3, cechDiff s M.open_ p 3 w = 0 ∧
      w (α ∘ a.succAbove) = x ∧ w (α ∘ b.succAbove) = y := by
  classical
  let t : ∀ j : Fin 5, deRhamSec s (face j) p :=
    Pi.single a x + Pi.single b y + Pi.single c z
  have ha : t a = x := by simp [t, hab, hac]
  have hb : t b = y := by simp [t, hab.symm, hbc]
  have hc : t c = z := by simp [t, hac.symm, hbc.symm]
  obtain ⟨w, hw, he⟩ := extend_faces M (q := 3) α hα.1 t
  refine ⟨w, ?_, (he a).trans ha, (he b).trans hb⟩
  apply IsAltCech.ext_of_equiv s M.open_ (Equiv.ofBijective α hα) (hw.cechDiff s M)
    (cechAltSubmodule s M.open_ p 4).zero_mem
  change (∑ j : Fin 5, (-1 : ℤ) ^ j.val •
    deRhamSecRes s (opensInter_le_face M.open_ α j) p (w (α ∘ j.succAbove))) = 0
  simp only [he]
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset (Fin 5))) ?_]
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, ha, hb, hc]
    exact hsum
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [t, hj.1, hj.2.1, hj.2.2]

end Faces

variable (V : FinAffineCover X) (β : Fin 4 → Fin V.m) (hβ : Function.Bijective β)
    (W : FinAffineCover X) (γ : Fin 4 → Fin W.m) (hγ : Function.Bijective γ)

include hβ in
private theorem merge (i : Fin 4) (heq : ∀ j, j ≠ i → V.open_ (β j) = W.open_ (γ j)) :
    ∃ (M : FinAffineCover X) (α : Fin 5 → Fin M.m), Function.Bijective α ∧
      (∀ j, M.open_ (α (i.succ.succAbove j)) = V.open_ (β j)) ∧
      (∀ j, M.open_ (α (i.castSucc.succAbove j)) = W.open_ (γ j)) := by
  let F : Fin 5 → X.Opens := Fin.insertNth i.succ (W.open_ (γ i)) (V.open_ ∘ β)
  have hV (j : Fin 4) : F (i.succ.succAbove j) = V.open_ (β j) :=
    Fin.insertNth_apply_succAbove _ _ _ _
  have hW (j : Fin 4) : F (i.castSucc.succAbove j) = W.open_ (γ j) := by
    by_cases h : j = i
    · subst j
      have he : ∀ a : Fin 4, a.castSucc.succAbove a = a.succ := by decide
      rw [he]
      exact Fin.insertNth_apply_same _ _ _
    · have he : ∀ a b : Fin 4, b ≠ a → a.castSucc.succAbove b = a.succ.succAbove b := by
        decide
      rw [he i j h, hV, heq j h]
  have ha (j : Fin 5) : IsAffineOpen (F j) := by
    by_cases h : j = i.succ
    · rw [h, show F i.succ = W.open_ (γ i) from Fin.insertNth_apply_same _ _ _]
      exact W.isAffine _
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
    rw [hV]
    exact V.isAffine _
  have hc : ⨆ j, F j = ⊤ := by
    refine top_unique (V.covers.ge.trans (iSup_le fun l => ?_))
    obtain ⟨j, rfl⟩ := hβ.2 l
    rw [← hV]
    exact le_iSup _ _
  exact ⟨⟨5, F, ha, hc⟩, id, Function.bijective_id, hV, hW⟩

section Subcover

variable (M : FinAffineCover X) (δ : Fin 4 → Fin M.m)
    (h : ∀ j, M.open_ (δ j) = V.open_ (β j))

include h in
private theorem face_le : M.inter δ ≤ V.inter β :=
  le_iInf fun j => (opensInter_le M.open_ δ j).trans (h j).le

include h in
private theorem tail_le (α : Fin 5 → Fin M.m)
    (ha : ∀ j : Fin 3, ∃ l : Fin 4, α ((0 : Fin 5).succAbove l) = δ ((0 : Fin 4).succAbove j)) :
    M.inter (α ∘ (0 : Fin 5).succAbove) ≤ V.inter (β ∘ (0 : Fin 4).succAbove) := by
  refine le_iInf fun j => ?_
  obtain ⟨l, hl⟩ := ha j
  exact (opensInter_le M.open_ (α ∘ (0 : Fin 5).succAbove) l).trans
    ((congrArg M.open_ hl).trans (h _)).le

include hβ h in
private theorem subcover [X.IsSeparated]
    (x : cechObj s V.open_ p 3) (hx : cechDiff s V.open_ p 3 x = 0)
    (w : cechObj s M.open_ p 3) (hw : cechDiff s M.open_ p 3 w = 0)
    (he : w δ = deRhamSecRes s (face_le V β M δ h) p (x β)) :
    ∃ r : Refinement M V, r.mapH (sX := s) p 3 ((cechFormComplex s M p).mkH 3 w hw) =
      (cechFormComplex s V p).mkH 3 x hx := by
  let e := Equiv.ofBijective β hβ
  let r : Refinement M V := ⟨δ ∘ e.symm, fun j => by
    change V.open_ j ≤ M.open_ (δ (e.symm j))
    rw [h]
    exact (congrArg V.open_ (e.apply_symm_apply j).symm).le⟩
  have hr : r.index ∘ β = δ := funext fun j => congrArg δ (e.symm_apply_apply j)
  have h' : V.inter β ≤ M.inter δ := le_iInf fun j => (opensInter_le V.open_ β j).trans (h j).ge
  have hd : cechDiff s V.open_ p 3 (r.cochainMap p 3 w) = 0 := by
    rw [Refinement.cochainMap_diff, hw, map_zero]
  refine ⟨r, class_eq_of_ordered s V β hβ (r.cochainMap p 3 w) x hd hx ?_⟩
  change deRhamSecRes s (r.inter_le β) p (w (r.index ∘ β)) = _
  rw [deRhamSecRes_cech_congr s M.open_ w hr _ h', he, deRhamSecRes_comp_apply,
    deRhamSecRes_id]
  rfl

end Subcover

private theorem tails {M : FinAffineCover X} (α : Fin 5 → Fin M.m) (a : Fin 5)
    (ha : a ≠ 0) (j : Fin 3) :
    ∃ l : Fin 4, α ((0 : Fin 5).succAbove l) = (α ∘ a.succAbove) ((0 : Fin 4).succAbove j) := by
  have h : ∀ (a : Fin 5) (_ : a ≠ 0) (j : Fin 3), a.succAbove ((0 : Fin 4).succAbove j) ≠ 0 := by
    decide
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (h a ha j)
  exact ⟨l, congrArg α hl⟩

private theorem signed_cancel {A : Type} [AddCommGroup A]
    (i : Fin 4) (x y : A) :
    (-1 : ℤ) ^ i.succ.val • x +
      ((-1 : ℤ) ^ i.castSucc.val • y + (-1 : ℤ) ^ (0 : Fin 5).val • ((-1 : ℤ) ^ i.val • (x - y))) = 0 := by
  rw [Fin.val_succ, Fin.val_castSucc, Fin.val_zero, pow_zero, one_zsmul, pow_succ, mul_neg_one,
    neg_smul, smul_sub]
  abel

include hβ hγ in
/-- Changing an ordered denominator preserves the class if the difference
on the common intersection extends over the face omitting the initial chart. -/
theorem change_denominator [X.IsSeparated] (i : Fin 4) (hi : i ≠ 0)
    (heq : ∀ j, j ≠ i → V.open_ (β j) = W.open_ (γ j))
    (x : cechObj s V.open_ p 3) (y : cechObj s W.open_ p 3)
    (hx : cechDiff s V.open_ p 3 x = 0) (hy : cechDiff s W.open_ p 3 y = 0)
    (z : deRhamSec s (V.inter (β ∘ (0 : Fin 4).succAbove) ⊓ W.inter (γ ∘ (0 : Fin 4).succAbove)) p)
    (hz : deRhamSecRes s (inf_le_left (b := W.inter γ)) p (x β) -
      deRhamSecRes s (inf_le_right (a := V.inter β)) p (y γ) =
        deRhamSecRes s (inf_le_inf (opensInter_le_face V.open_ β 0) (opensInter_le_face W.open_ γ 0)) p z)
    {U : FinAffineCover X} (ρ : Refinement V U) (σ : Refinement W U) :
    ρ.mapH (sX := s) p 3 ((cechFormComplex s V p).mkH 3 x hx) =
      σ.mapH (sX := s) p 3 ((cechFormComplex s W p).mkH 3 y hy) := by
  obtain ⟨M, α, hα, hV, hW⟩ := merge V β hβ W γ i heq
  have ha : i.succ ≠ 0 := Fin.succ_ne_zero _
  have hb : i.castSucc ≠ 0 := by simpa using hi
  have hab : i.succ ≠ i.castSucc := (by decide : ∀ j : Fin 4, j.succ ≠ j.castSucc) i
  have h₁ := face_le V β M (α ∘ i.succ.succAbove) hV
  have h₂ := face_le W γ M (α ∘ i.castSucc.succAbove) hW
  have h₃ := le_inf (tail_le V β M (α ∘ i.succ.succAbove) hV α (tails α i.succ ha))
    (tail_le W γ M (α ∘ i.castSucc.succAbove) hW α (tails α i.castSucc hb))
  have h₄ := le_inf ((opensInter_le_face M.open_ α i.succ).trans h₁)
    ((opensInter_le_face M.open_ α i.castSucc).trans h₂)
  obtain ⟨w, hw, h₅, h₆⟩ := three_faces s M α hα hab ha hb
    (deRhamSecRes s h₁ p (x β)) (deRhamSecRes s h₂ p (y γ))
    ((-1 : ℤ) ^ i.val • deRhamSecRes s h₃ p z) (by
      have e := congrArg (deRhamSecRes s h₄ p) hz
      rw [map_sub, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply,
        deRhamSecRes_comp_apply] at e
      rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply,
        deRhamSecRes_comp_apply, ← e]
      exact signed_cancel i _ _)
  obtain ⟨r, hr⟩ := subcover s V β hβ M (α ∘ i.succ.succAbove) hV x hx w hw h₅
  obtain ⟨t, ht⟩ := subcover s W γ hγ M (α ∘ i.castSucc.succAbove) hW y hy w hw h₆
  have eq := ((Refinement.mapH_comp (sX := s) ρ r p 3).symm.trans
    (Refinement.mapH_eq s (ρ.comp r) p (σ.comp t) 3)).trans (Refinement.mapH_comp σ t p 3)
  exact (congrArg (ρ.mapH p 3) hr.symm).trans
    ((LinearMap.congr_fun eq ((cechFormComplex s M p).mkH 3 w hw)).trans (congrArg (σ.mapH p 3) ht))

/-- Agreement of coherent classes after any common refinement. -/
def SameClass (V : FinAffineCover X) (x : H_cech s V p 3)
    (W : FinAffineCover X) (y : H_cech s W p 3) : Prop :=
  ∀ {U : FinAffineCover X} (ρ : Refinement V U) (σ : Refinement W U),
    ρ.mapH (sX := s) p 3 x = σ.mapH (sX := s) p 3 y

section Compare

variable {s V W} {Z : FinAffineCover X}
    {x : H_cech s V p 3} {y : H_cech s W p 3} {z : H_cech s Z p 3}

omit [CharZero k] in
theorem SameClass.symm (h : SameClass s V x W y) : SameClass s W y V x :=
  fun ρ σ => (h σ ρ).symm

omit [CharZero k] in
theorem SameClass.trans [X.IsSeparated] (h : SameClass s V x W y) (h' : SameClass s W y Z z) :
    SameClass s V x Z z := by
  intro U ρ σ
  let r : Refinement U (U.interCover W) := ⟨U.interCoverLeft W, U.interCoverLeft_le W⟩
  let t : Refinement W (U.interCover W) := ⟨U.interCoverRight W, U.interCoverRight_le W⟩
  apply (r.formEquiv s p 3).injective
  have he := (h (r.comp ρ) t).trans (h' t (r.comp σ))
  rw [Refinement.mapH_comp, Refinement.mapH_comp] at he
  exact he

end Compare

include hγ in
/-- Relabeling the charts with the same ordered representative preserves the class. -/
theorem SameClass.of_open_eq [X.IsSeparated] (heq : ∀ j, V.open_ (β j) = W.open_ (γ j))
    (x : cechObj s V.open_ p 3) (y : cechObj s W.open_ p 3)
    (hx : cechDiff s V.open_ p 3 x = 0) (hy : cechDiff s W.open_ p 3 y = 0)
    {h : V.inter β ≤ W.inter γ} (hxy : x β = deRhamSecRes s h p (y γ)) :
    SameClass s V ((cechFormComplex s V p).mkH 3 x hx)
      W ((cechFormComplex s W p).mkH 3 y hy) := by
  obtain ⟨t, ht⟩ := subcover s W γ hγ V β heq y hy x hx hxy
  intro U ρ σ
  have he := (Refinement.mapH_eq s ρ p (σ.comp t) 3).trans (Refinement.mapH_comp σ t p 3)
  exact (LinearMap.congr_fun he ((cechFormComplex s V p).mkH 3 x hx)).trans (congrArg (σ.mapH p 3) ht)

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.change_denominator
#print axioms CycleQ2IncidencePointTrace.SameClass.trans
#print axioms CycleQ2IncidencePointTrace.SameClass.of_open_eq

end

section

/-!
## Translated linear covers of the monic threefold

The four weight-one forms obtained by subtracting a multiple of the
first coordinate from each of the other three give an affine cover.
Their ratios to the first coordinate are the translated normal chart
coordinates in the ordinary relative section algebra.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

open AlgebraicGeometry TopologicalSpace MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient coordinateOpen toBase quotient
  coord grade exists_weightOne_not_mem quotient_mem_grade)
open CycleQ2HodgeBoundaryPencil (linearOpen linearCombination linearCombination_single linearOpen_affine
  ratio ratio_comp ratio_self)
open CycleQ2IncidenceSupported.Hyperplane (coordinate_eq)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2SeedFermatProj (geometricWeight_castSucc)
open CycleQ2HodgeTwistRatios (normalized)
open CycleQ2HodgeEulerChartDerivations (mk)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2NativeActualVolumeAction (sectionMapSec sectionMapSec_coordinate)
open CycleQ2WeightedChartTransition (evaluate evaluate_eq_normalized evaluate_C_sec evaluate_frame)

variable {k : Type} [Field k] [CharZero k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)
    (a : Fin 3 → k)

local notation "e₀" => Pi.single (0 : Fin 4) (1 : k)

def translated (r : k) (j : Fin 3) : Fin 4 → k :=
  Pi.single j.succ 1 - r • (e₀)

def translatedForm (a : Fin 3 → k) : Fin 4 → Fin 4 → k :=
  Fin.cases (e₀) (fun i => translated (a i) i)

theorem translated_combination (r : k) (j : Fin 3) :
    linearCombination φ (translated r j) =
      coord φ j.succ.castSucc - r • coord φ (0 : Fin 4).castSucc := by
  rw [translated, map_sub, map_smul, linearCombination_single, linearCombination_single]

include hm in
theorem translated_cover :
    (⨆ i : Fin 4, linearOpen φ (translatedForm a i)) = ⊤ := by
  apply top_le_iff.mp
  intro q _
  obtain ⟨i, hi⟩ := exists_weightOne_not_mem φ (by rw [hm]; exact isUnit_one) q
  by_cases h : coord φ (0 : Fin 4).castSucc ∈ q.asHomogeneousIdeal.toIdeal
  · refine Opens.mem_iSup.mpr ⟨i, ?_⟩
    induction i using Fin.cases with
    | zero => exact (hi h).elim
    | succ j =>
      change linearCombination φ (translated (a j) j) ∉ q.asHomogeneousIdeal.toIdeal
      rw [translated_combination]
      intro hs
      have ht := (q.asHomogeneousIdeal.toIdeal.restrictScalars k).smul_mem (a j) h
      exact hi (by simpa only [sub_add_cancel] using q.asHomogeneousIdeal.toIdeal.add_mem hs ht)
  · refine Opens.mem_iSup.mpr ⟨0, ?_⟩
    change linearCombination φ (e₀) ∉ q.asHomogeneousIdeal.toIdeal
    rw [linearCombination_single]
    exact h

def translatedCover : FinAffineCover (threefold φ) where
  m := 4
  open_ i := linearOpen φ (translatedForm a i)
  isAffine i := linearOpen_affine φ (translatedForm a i)
  covers := translated_cover φ hm a

@[simp] theorem translatedCover_zero :
    (translatedCover φ hm a).open_ (0 : Fin 4) = coordinateOpen φ 0 :=
  coordinate_eq (φ := φ) 0

@[simp] theorem translatedCover_succ (j : Fin 3) :
    (translatedCover φ hm a).open_ j.succ = linearOpen φ (translated (a j) j) := rfl

@[simp] theorem translated_open_zero (j : Fin 3) :
    linearOpen φ (translated 0 j) = coordinateOpen φ j.succ := by
  rw [translated, zero_smul, sub_zero, coordinate_eq]

theorem translatedCover_origin :
    (translatedCover φ hm 0).open_ = coordinateOpen φ := by
  funext i
  induction i using Fin.cases with
  | zero => exact translatedCover_zero φ hm 0
  | succ j =>
    rw [translatedCover_succ, Pi.zero_apply, translated_open_zero]

variable (j : Fin 3) {W : (threefold φ).Opens} (h₀ : W ≤ coordinateOpen φ 0)
    (hj : W ≤ linearOpen φ (translated (a j) j))

include h₀ in
theorem base_le : W ≤ linearOpen φ (e₀) := by
  rw [coordinate_eq]
  exact h₀

def translated_unit (h₀ : W ≤ coordinateOpen φ 0)
    (hj : W ≤ linearOpen φ (translated (a j) j)) : (Sec (toBase φ) W)ˣ where
  val := ratio φ (e₀) (translated (a j) j) W (base_le φ h₀)
  inv := ratio φ (translated (a j) j) (e₀) W hj
  val_inv := (ratio_comp φ _ _ _ W (base_le φ h₀) hj).trans (ratio_self φ _ W _)
  inv_val := (ratio_comp φ _ _ _ W hj (base_le φ h₀)).trans (ratio_self φ _ W _)

theorem translated_unit_ratio :
    (translated_unit φ a j h₀ hj).val =
      (ratio φ (e₀) (translated (a j) j) W (base_le φ h₀) : Sec (toBase φ) W) := rfl

private theorem ratio_normalized (b : Fin 4 → k) (p : MvPolynomial (Fin 5) k)
    (hp : p.IsWeightedHomogeneous geometricWeight 1) (hb : linearCombination φ b = quotient φ p) :
    ratio φ (e₀) b W (base_le φ h₀) = evaluate φ 0 W h₀ p := by
  rw [evaluate_eq_normalized φ 0 W h₀ p hp]
  apply Subtype.ext
  funext q
  apply HomogeneousLocalization.val_injective
  let u : q.val.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨linearCombination φ (e₀), base_le φ h₀ q.property⟩
  let v : q.val.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨coord φ (0 : Fin 4).castSucc, h₀ q.property⟩
  change Localization.mk (linearCombination φ b) (u ^ 1) = Localization.mk (quotient φ p) (v ^ 1)
  have huv : u = v := Subtype.ext (linearCombination_single φ 0)
  rw [hb, huv]

theorem translated_unit_val :
    (translated_unit φ a j h₀ hj).val =
      sectionMapSec φ W h₀ (mk (polynomial φ 0) (X j.succ)) -
        algebraMap k (Sec (toBase φ) W) (a j) := by
  let p := (X j.succ.castSucc - C (a j) * X (0 : Fin 4).castSucc : MvPolynomial (Fin 5) k)
  have hp : p.IsWeightedHomogeneous geometricWeight 1 := by
    apply IsWeightedHomogeneous.sub
    · simpa only [geometricWeight_castSucc] using
        isWeightedHomogeneous_X k geometricWeight j.succ.castSucc
    · simpa only [zero_add, geometricWeight_castSucc] using
        (isWeightedHomogeneous_C geometricWeight (a j)).mul
          (isWeightedHomogeneous_X k geometricWeight (0 : Fin 4).castSucc)
  have hb : linearCombination φ (translated (a j) j) = quotient φ p := by
    rw [translated_combination]
    unfold p
    rw [map_sub, ← smul_eq_C_mul]
    rfl
  rw [translated_unit_ratio, sectionMapSec_coordinate]
  have he : ratio φ (e₀) (translated (a j) j) W (base_le φ h₀) =
      evaluate φ 0 W h₀ (X j.succ.castSucc) - evaluate φ 0 W h₀ (C (a j)) := by
    rw [ratio_normalized φ h₀ _ p hp hb]
    unfold p
    rw [map_sub, map_mul, evaluate_frame, mul_one]
  exact he.trans (congrArg (fun z : Γ(threefold φ,W) => evaluate φ 0 W h₀ (X j.succ.castSucc) - z)
    (evaluate_C_sec φ 0 W h₀ (a j)))

abbrev translatedIntersection : (threefold φ).Opens :=
  (translatedCover φ hm a).inter (id : Fin 4 → Fin 4)

theorem translated_le_zero : translatedIntersection φ hm a ≤ coordinateOpen φ 0 :=
  (opensInter_le (translatedCover φ hm a).open_ (id : Fin 4 → Fin 4) (0 : Fin 4)).trans
    (translatedCover_zero φ hm a).le

theorem translated_le_succ : translatedIntersection φ hm a ≤ linearOpen φ (translated (a j) j) :=
  opensInter_le (translatedCover φ hm a).open_ (id : Fin 4 → Fin 4) j.succ

/-- Invertible translated coordinates in the normal chart on the full intersection. -/
def translatedUnits (j : Fin 3) : (Sec (toBase φ) (translatedIntersection φ hm a))ˣ :=
  translated_unit φ a j (translated_le_zero φ hm a) (translated_le_succ φ hm a j)

theorem translated_units_val :
    (translatedUnits φ hm a j).val =
      sectionMapSec φ _ (translated_le_zero φ hm a) (mk (polynomial φ 0) (X j.succ)) -
        algebraMap k _ (a j) :=
  translated_unit_val φ a j (translated_le_zero φ hm a) (translated_le_succ φ hm a j)

theorem translated_units_res (h : W ≤ translatedIntersection φ hm a) :
    Units.map (secRes (toBase φ) h).toMonoidHom (translatedUnits φ hm a j) =
      translated_unit φ a j (h.trans (translated_le_zero φ hm a))
        (h.trans (translated_le_succ φ hm a j)) :=
  Units.ext (CycleQ2HodgeBoundaryPencil.ratio_restrict φ (e₀) (translated (a j) j)
    (base_le φ (translated_le_zero φ hm a)) h)

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.translatedCover
#print axioms CycleQ2IncidencePointTrace.translated_units_val
#print axioms CycleQ2IncidencePointTrace.translated_units_res

end

section

/-!
## Extension of the ordinary residue volume across a coordinate face

The four projectively oriented residues agree on overlaps. Transport
their existing compatibility to ordinary forms, so an intersection
inside a second coordinate chart can drop the chart-zero condition.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

section Reciprocals

variable {A : Type} [CommRing A]

theorem inverse_prod_mul (u : Fin 3 → Aˣ) :
    (∏ j, (↑(u j)⁻¹ : A)) * ∏ j, (u j : A) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => Units.inv_mul _

/-- Changing one denominator adds a fourth simple pole to the difference. -/
theorem inverse_delta (u w : Fin 3 → Aˣ) (i : Fin 3) (r : A)
    (h : ∀ j, j ≠ i → u j = w j) (hd : (w i : A) = (u i : A) - r) :
    (∏ j, (↑(u j)⁻¹ : A)) - (∏ j, (↑(w j)⁻¹ : A)) =
      -r * ∏ j : Fin 4, (↑(Fin.cons (α := fun _ : Fin 4 => Aˣ) (w i) u j)⁻¹ : A) := by
  have h₁ : (∏ j ∈ Finset.univ.erase i, (↑(w j)⁻¹ : A)) =
      ∏ j ∈ Finset.univ.erase i, (↑(u j)⁻¹ : A) := by
    exact Finset.prod_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]
  have h₂ : (↑(u i)⁻¹ : A) - ↑(w i)⁻¹ = -r * ((↑(w i)⁻¹ : A) * ↑(u i)⁻¹) := by
    have he : -r = (w i : A) - (u i : A) := by rw [hd, sub_right_comm, sub_self, zero_sub]
    rw [he, sub_mul, ← mul_assoc, Units.mul_inv, one_mul,
      mul_comm (↑(w i)⁻¹ : A), ← mul_assoc, Units.mul_inv, one_mul]
  rw [Fin.prod_univ_succ (n := 3)]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← Finset.mul_prod_erase _ (fun j => (↑(u j)⁻¹ : A)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (↑(w j)⁻¹ : A)) (Finset.mem_univ i), h₁,
    ← sub_mul, h₂, mul_assoc, mul_assoc]

end Reciprocals

open AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeHypersurfaceVolume (volume)
open CycleQ2NativeActualVolumeAction (sectionMapSec sharedVolume_native)
open CycleQ2NativeCanonicalContractionFaces
  (orientedVolume orientedVolume_change orientedVolume_restrict)
open CycleQ2NativeRelativeCarrier (lift liftEquiv lift_bijective lift_restrict)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra

variable {k : Type} [Field k] [CharZero k] (φ : CoeffRing →+* k)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  {V W : (threefold φ).Opens}

theorem sectionMapSec_restrict (h₀ : V ≤ coordinateOpen φ 0) (h : W ≤ V)
    (x : CycleQ2HodgeEulerChartDerivations.Hyp (polynomial φ 0)) :
    secRes (toBase φ) h (sectionMapSec φ V h₀ x) =
      sectionMapSec φ W (h.trans h₀) x :=
  CycleQ2NativeCanonicalContractionFaces.sectionMap_restrict φ 0 h₀ h x

/-- The canonical residue volume in the ordinary carrier, using any anchor. -/
def volumeOn (i : Fin 4) (hi : V ≤ coordinateOpen φ i) : deRhamSec (toBase φ) V 3 :=
  (liftEquiv (toBase φ) 3 V).symm (orientedVolume φ hg i V hi)

omit [CharZero k] in
theorem volumeOn_lift (i : Fin 4) (hi : V ≤ coordinateOpen φ i) :
    lift (toBase φ) 3 V (volumeOn φ hg i hi) = orientedVolume φ hg i V hi :=
  (liftEquiv (toBase φ) 3 V).apply_symm_apply _

theorem volumeOn_restrict (i j : Fin 4) (hi : V ≤ coordinateOpen φ i)
    (hj : W ≤ coordinateOpen φ j) (h : W ≤ V) :
    deRhamSecRes (toBase φ) h 3 (volumeOn φ hg i hi) = volumeOn φ hg j hj := by
  apply (lift_bijective (toBase φ) 3 W).injective
  rw [← lift_restrict, volumeOn_lift, volumeOn_lift, orientedVolume_restrict]
  exact orientedVolume_change φ hg i j W (h.trans hi) hj

theorem volumeOn_zero (h₀ : V ≤ coordinateOpen φ 0) :
    volumeOn φ hg 0 h₀ = deRhamMap (sectionMapSec φ V h₀) 3 (volume (polynomial φ 0) (hg 0)) := by
  apply (lift_bijective (toBase φ) 3 V).injective
  rw [volumeOn_lift, orientedVolume, Fin.val_zero, pow_zero, one_smul]
  exact (sharedVolume_native φ (hg 0) V h₀).symm

theorem chart_volume_restrict (h₀ : V ≤ coordinateOpen φ 0) (h : W ≤ V) :
    deRhamSecRes (toBase φ) h 3
      (deRhamMap (sectionMapSec φ V h₀) 3 (volume (polynomial φ 0) (hg 0))) =
      deRhamMap (sectionMapSec φ W (h.trans h₀)) 3 (volume (polynomial φ 0) (hg 0)) := by
  rw [← volumeOn_zero φ hg, ← volumeOn_zero φ hg]
  exact volumeOn_restrict φ hg 0 0 h₀ (h.trans h₀) h

/-- The volume on chart zero is the restriction of the ordinary
volume on any larger open inside another coordinate chart. -/
theorem volume_extension (i : Fin 4) (hi : V ≤ coordinateOpen φ i)
    (h₀ : W ≤ coordinateOpen φ 0) (h : W ≤ V) :
    ∃ ν : deRhamSec (toBase φ) V 3, deRhamSecRes (toBase φ) h 3 ν =
      deRhamMap (sectionMapSec φ W h₀) 3 (volume (polynomial φ 0) (hg 0)) :=
  ⟨volumeOn φ hg i hi, (volumeOn_restrict φ hg i 0 hi h₀ h).trans (volumeOn_zero φ hg h₀)⟩

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.chart_volume_restrict
#print axioms CycleQ2IncidencePointTrace.volume_extension
#print axioms CycleQ2IncidencePointTrace.inverse_delta

end

section

/-!
## The logarithmic point class on the cubic torus

Separate a simple point in the fiber of the cubic projection by a divided
difference of the cubic equation. The product of the divided difference
with the normal derivative has a particularly simple third coordinate
in the power basis. This gives the residue without inverting a discriminant
on the torus.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

open Module CycleQ2CubicCoefficientTrace

section Cubic

variable {A : Type*} [CommRing A] (c : Fin 3 → A) (y r : A)

/-- The monic cubic in the vertical coordinate. -/
def equation : A := c 0 + c 1 * y + c 2 * y ^ 2 + y ^ 3

def slope : A := c 1 + 2 * c 2 * r + 3 * r ^ 2

def difference : A := c 1 + c 2 * r + r ^ 2 + (c 2 + r) * y + y ^ 2

theorem factor :
    (y - r) * difference c y r = equation c y - equation c r := by
  unfold difference equation
  ring

theorem difference_diag :
    difference c y r - slope c r = (y - r) * (c 2 + y + 2 * r) := by
  unfold difference slope
  ring

/-- On the chart cutting out all the other sheets, the selector is one
modulo the three horizontal parameters. -/
theorem selector_one (I : Ideal A) (hy : equation c y = 0) (hr : equation c r ∈ I)
    (d : Aˣ) (hd : slope c r - (d : A) ∈ I) (h : IsUnit (difference c y r)) :
    (↑d⁻¹ : A) * difference c y r - 1 ∈ I := by
  have hm : (y - r) * difference c y r ∈ I := by
    rw [factor, hy, zero_sub]
    exact I.neg_mem hr
  have hl : y - r ∈ I := by
    obtain ⟨u, hu⟩ := h
    rw [← hu] at hm
    simpa only [mul_assoc, Units.mul_inv, mul_one] using I.mul_mem_right (↑u⁻¹ : A) hm
  have he : difference c y r - slope c r ∈ I := by
    rw [difference_diag]
    exact I.mul_mem_right _ hl
  have hs : difference c y r - (d : A) ∈ I := by
    simpa only [sub_add_sub_cancel] using I.add_mem he hd
  simpa only [mul_sub, Units.inv_mul] using I.mul_mem_left (↑d⁻¹ : A) hs

/-- On the complementary chart the same selector vanishes modulo the parameters. -/
theorem selector_zero (I : Ideal A) (hy : equation c y = 0) (hr : equation c r ∈ I)
    (d : Aˣ) (h : IsUnit (y - r)) :
    (↑d⁻¹ : A) * difference c y r ∈ I := by
  have hm : (y - r) * difference c y r ∈ I := by
    rw [factor, hy, zero_sub]
    exact I.neg_mem hr
  obtain ⟨u, hu⟩ := h
  rw [← hu] at hm
  apply I.mul_mem_left
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using I.mul_mem_left (↑u⁻¹ : A) hm

theorem simple_value (hr : slope c r ≠ 0) :
    difference c r r = slope c r ∧ difference c r r ≠ 0 := by
  have he : difference c r r = slope c r :=
    sub_eq_zero.mp (by rw [difference_diag, sub_self, zero_mul])
  exact ⟨he, he.trans_ne hr⟩

variable {B : Type*} [CommRing B] [Algebra A B]
    (b : Basis (Fin 3) A B) (w : B) (hw : ∀ j, b j = w ^ j.val)
    (hc : w ^ 3 = -normal w c)

include hw hc in
/-- The third power-basis coefficient equals the normal derivative at the
selected value, even away from the locus on which it is a root. -/
theorem top_difference :
    top b (difference (algebraMap A B ∘ c) w (algebraMap A B r) *
      normal w ![c 1, 2 * c 2, 3]) = slope c r := by
  have he : difference (algebraMap A B ∘ c) w (algebraMap A B r) =
      normal w ![c 1 + c 2 * r + r ^ 2, c 2 + r, 1] := by
    simp [difference, normal]
  rw [he, top_mul_normal b w hw c hc]
  simp [slope]
  ring

end Cubic

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (toBase threefold vertexCoefficient coordinateOpen)
open CycleQ2SeedQuotientFiniteFree (Base)
open CycleQ2SeedCechLocalization (baseProduct localizationToLaurent)
open CycleQ2HodgeNormalFirstChart (polynomial monicUnit baseCoefficients localizedMap
  localizedMap_coordinate localizedMap_gradient_normal)
open CycleQ2TorusCubicTrace (Cubic Coefficients coefficients powerBasis root root_relation
  powerBasis_apply topCoefficient residueTrace)
open CycleQ2HodgeEulerContractionCharts (gradientEntry dx)
open CycleQ2HodgeEulerChartDerivations (mk)
open CycleQ2HodgeHypersurfaceVolume (coordinate_triple)
open CycleQ2HodgeMonicFaceTrace (nativeVolume)
open CycleQ2HodgeTwistLocalization (inverted)
open HodgeComputer.CechDeRham

variable {k : Type} [Field k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)

def projectionSlope (r : k) : k :=
  slope (MvPolynomial.constantCoeff ∘ baseCoefficients φ hm 0) r

local notation "h" => monicUnit φ hm
local notation "p" => polynomial φ 0

section Localized

variable (S : Finset (Fin 3)) (hS : S = Finset.univ)
local notation "A" => Coefficients (R := k) S
local notation "B" => Cubic φ 0 (h) S
local notation "C" => coefficients φ 0 (h) S
local notation "y" => root φ 0 (h) S
local notation "f" => localizedMap φ hm 0 S
local notation "α" => algebraMap (Base k) (A)
local notation "β" => algebraMap (A) (B)

/-- A polynomial representative of the selector in the localized cubic ring. -/
def selector (r : k) : (B) :=
  (β) ((α) (MvPolynomial.C (projectionSlope φ hm r)⁻¹)) *
    difference ((β) ∘ (C)) (y) ((β) ((α) (MvPolynomial.C r)))

def baseCoordinate (j : Fin 3) : (B) := (f) (mk (p) (MvPolynomial.X j.succ))

include hS in
theorem inverse_product :
    (β) (reciprocal k S) * ∏ j, baseCoordinate φ hm S j = 1 := by
  have he : ∏ j, baseCoordinate φ hm S j = (β) ((α) (baseProduct k S)) := by
    have hp : baseProduct k S = ∏ j : Fin 3, (MvPolynomial.X j : Base k) := by rw [hS]; rfl
    let g := (β).comp (α)
    calc
      _ = ∏ j : Fin 3, g (MvPolynomial.X j) :=
        Finset.prod_congr rfl fun j _ => localizedMap_coordinate φ hm 0 S j
      _ = g (∏ j : Fin 3, MvPolynomial.X j) := (map_prod g _ _).symm
      _ = g (baseProduct k S) := congrArg g hp.symm
  rw [he, ← map_mul, reciprocal_mul, map_one]

include hS in
theorem coordinate_unit (j : Fin 3) : IsUnit (baseCoordinate φ hm S j) :=
  IsUnit.prod_iff.mp
    (IsUnit.of_mul_eq_one_right _ (inverse_product φ hm S hS)) j (Finset.mem_univ j)

def units (hS : S = Finset.univ) (j : Fin 3) : (B)ˣ :=
  (coordinate_unit φ hm S hS j).unit

@[simp] theorem units_val (j : Fin 3) : (units φ hm S hS j : (B)) = baseCoordinate φ hm S j :=
  (coordinate_unit φ hm S hS j).unit_spec

theorem inverse_units : ∏ j, (↑(units φ hm S hS j)⁻¹ : (B)) = (β) (reciprocal k S) := by
  have h₁ : (∏ j, (↑(units φ hm S hS j)⁻¹ : (B))) * ∏ j, baseCoordinate φ hm S j = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => by rw [← units_val φ hm S hS j, Units.inv_mul]
  exact left_inv_eq_right_inv h₁ ((mul_comm _ _).trans (inverse_product φ hm S hS))

private theorem top_selector (r : k) :
    topCoefficient φ 0 (h) S
        ((selector φ hm S r * (β) (reciprocal k S)) * (f) (gradientEntry (p) 0)) =
      reciprocal k S * (α) (MvPolynomial.C (projectionSlope φ hm r)⁻¹ *
        slope (baseCoefficients φ hm 0) (MvPolynomial.C r)) := by
  let r' := (α) (MvPolynomial.C r)
  let d := (α) (MvPolynomial.C (projectionSlope φ hm r)⁻¹)
  let T := difference ((β) ∘ (C)) (y) ((β) r')
  rw [localizedMap_gradient_normal]
  let N := normal (y) ![(C) 1, 2 * (C) 2, 3]
  have he := top_difference (C) r' (powerBasis φ 0 (h) S) (y)
    (powerBasis_apply φ 0 (h) S) (root_relation φ 0 (h) S)
  have he' : topCoefficient φ 0 (h) S (T * N) = slope (C) r' := he
  have hs : (α) (slope (baseCoefficients φ hm 0) (MvPolynomial.C r)) = slope (C) r' := by
    simp only [slope, map_add, map_mul, map_ofNat, map_pow]
    rfl
  have hm' : ((β) d * T * (β) (reciprocal k S)) * N = reciprocal k S • d • (T * N) := by
    rw [Algebra.smul_def, Algebra.smul_def]
    ac_rfl
  change topCoefficient φ 0 (h) S (((β) d * T * (β) (reciprocal k S)) * N) = _
  rw [hm', map_smul, map_smul, he', map_mul, hs]
  rfl

include hS in
/-- The residue of the selected logarithmic triple on the cubic torus. -/
theorem residue_selector (r : k) (hr : projectionSlope φ hm r ≠ 0) :
    residueTrace φ 0 (h) S
      ((selector φ hm S r * (β) (reciprocal k S)) * (f) (gradientEntry (p) 0)) = 1 := by
  change (localizationToLaurent k S (topCoefficient φ 0 (h) S
    ((selector φ hm S r * (β) (reciprocal k S)) * (f) (gradientEntry (p) 0)))).coeff
        (fun _ => -1) = 1
  rw [top_selector, constant_residue S hS, map_mul, MvPolynomial.constantCoeff_C]
  have he : MvPolynomial.constantCoeff (slope (baseCoefficients φ hm 0) (MvPolynomial.C r)) =
      projectionSlope φ hm r := by
    simp only [slope, projectionSlope, map_add, map_mul, map_pow, map_ofNat,
      MvPolynomial.constantCoeff_C, Function.comp_apply]
  rw [he, inv_mul_cancel₀ hr]

end Localized

open AlgebraicGeometry
open CycleQ2HodgeMonicFaceTrace (sectionTrace sectionTrace_realize_volume)
open CycleQ2HodgeCubicIntrinsicForms (realize)

variable [CharZero k]
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]

local notation "S" => inverted 0 Finset.univ
local notation "B" => Cubic φ 0 (h) (S)
local notation "A" => Coefficients (R := k) (S)
local notation "β" => algebraMap (A) (B)
local notation "f" => localizedMap φ hm 0 (S)

theorem all_inverted : inverted 0 Finset.univ = Finset.univ := by
  ext i
  simp

private theorem scale_volume {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a b c : R) (x y : M) (e : x = c • y) : a • b • x = (a * b * c) • y := by
  rw [e, smul_smul, smul_smul, mul_assoc]

omit [CharZero k] [SmoothOfRelativeDimension 3 (toBase φ)] in
theorem symbol_volume (r : k) :
    selector φ hm (S) r • regularImmersionTheta (K := k) (units φ hm (S) all_inverted) =
      ((selector φ hm (S) r * (β) (reciprocal k (S))) * (f) (gradientEntry (p) 0)) •
        nativeVolume φ hm 0 Finset.univ (hg 0) := by
  have hc := coordinate_triple (p) (hg 0) (f) 0
  rw [Fin.val_zero, pow_zero, one_mul] at hc
  rw [regularImmersionTheta_eq, inverse_units]
  simp only [units_val]
  exact scale_volume (M := deRhamModule k (B) 3) (selector φ hm (S) r)
    ((β) (reciprocal k (S))) ((f) (gradientEntry (p) 0))
    (exteriorPower.ιMulti (B) 3 (dx (p) (f) ∘ (0 : Fin 4).succAbove))
    (nativeVolume φ hm 0 Finset.univ (hg 0)) hc

theorem cubic_trace (r : k) (hr : projectionSlope φ hm r ≠ 0) :
    sectionTrace φ hm 0 Finset.univ (Finset.mem_univ 0) (hg 0)
      (realize φ (h) 0 Finset.univ (Finset.mem_univ 0) 3
        (selector φ hm (S) r • regularImmersionTheta (K := k) (units φ hm (S) all_inverted))) = 1 := by
  rw [symbol_volume φ hm hg, sectionTrace_realize_volume]
  exact residue_selector φ hm (S) all_inverted r hr

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.selector_one
#print axioms CycleQ2IncidencePointTrace.selector_zero
#print axioms CycleQ2IncidencePointTrace.cubic_trace

end
