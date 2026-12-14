import Proposal.IncidencePointSupport
import Proposal.IncidencePointTrace
import Proposal.IncidenceCupHyperplaneSymbol
import Proposal.IncidencePointSupportTransport

section

/-!
# Extending a local symbol across a four-open coordinate cover

The last three opens cover the complement of a projection fiber. Extend
a local two-cocycle on their intersections with the first chart by zero
on tuples involving the first label, and take its Čech differential
wherever the first chart is available. This differential vanishes away
from the first chart and gives a global class, with its sign on the
ordered fourfold intersection determined explicitly.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointSupport

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {p : ℕ} (W : Fin 4 → X.Opens)

/-- Ambient cover and the last three opens, with their ambient labels. -/
abbrev coordinateCharts (ha : ∀ i, IsAffineOpen (W i)) (hc : ⨆ i, W i = ⊤) : Charts X where
  U := ⟨4, W, ha, hc⟩
  n := 3
  V := W ∘ Fin.succ
  affine i := ha i.succ
  r := Fin.succ
  le _ := le_rfl

/-- Three principal opens inside the first chart. -/
abbrev coordinatePieces : Fin 3 → X.Opens := fun j ↦ W 0 ⊓ W j.succ

namespace Coordinate

variable {W} {P Q : X.Opens} (z : cechObj sX (coordinatePieces W) p 2)

def localLabel (h : P ≤ W 0) (i : Label W P) (hi : i.val ≠ 0) : Label (coordinatePieces W) P :=
  ⟨i.val.pred hi, le_inf h (by rw [Fin.succ_pred]; exact i.property)⟩

def placed (h : P ≤ W 0) (i j k : Label W P) : deRhamSec sX P p :=
  if a : i.val ≠ 0 ∧ j.val ≠ 0 ∧ k.val ≠ 0 then
    value z ![localLabel h i a.1, localLabel h j a.2.1, localLabel h k a.2.2]
  else 0

theorem placed_res (h : P ≤ W 0) (i j k : Label W P) (e : Q ≤ P) :
    deRhamSecRes sX e p (placed z h i j k) =
      placed z (e.trans h) (smaller e i) (smaller e j) (smaller e k) := by
  unfold placed
  by_cases a : i.val ≠ 0 ∧ j.val ≠ 0 ∧ k.val ≠ 0
  · erw [dite_eq_left a, dite_eq_left a]
    exact value_res_eq z (by intro n; fin_cases n <;> rfl)
  · erw [dite_eq_right a, dite_eq_right a, map_zero]

def boundary (h : P ≤ W 0) (i j k l : Label W P) : deRhamSec sX P p :=
  placed z h j k l - placed z h i k l + placed z h i j l - placed z h i j k

theorem boundary_res (h : P ≤ W 0) (i j k l : Label W P) (e : Q ≤ P) :
    deRhamSecRes sX e p (boundary z h i j k l) =
      boundary z (e.trans h) (smaller e i) (smaller e j) (smaller e k) (smaller e l) := by
  simp only [boundary, map_sub, map_add, placed_res]

variable (hz : cechDiff sX (coordinatePieces W) p 2 z = 0)

include hz in
theorem boundary_zero (h : P ≤ W 0) (i j k l : Label W P)
    (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hk : k.val ≠ 0) (hl : l.val ≠ 0) :
    boundary z h i j k l = 0 := by
  unfold boundary placed
  rw [dite_eq_left ⟨hj,hk,hl⟩, dite_eq_left ⟨hi,hk,hl⟩, dite_eq_left ⟨hi,hj,hl⟩,
    dite_eq_left ⟨hi,hj,hk⟩, ← value_diff2, hz, value_zero]

/-- A cocycle extending the symbol, with positive ordered value. -/
def ambient : cechObj sX W p 3 := by
  classical
  exact fun α ↦ if h : opensInter W α ≤ W 0 then
    boundary z h (labels W α 0) (labels W α 1) (labels W α 2) (labels W α 3) else 0

private theorem label_ne (h : ¬ P ≤ W 0) (i : Label W P) : i.val ≠ 0 :=
  fun e ↦ h (e ▸ i.property)

include hz in
theorem ambient_value (h : P ≤ W 0) (i j k l : Label W P) :
    value (ambient z) ![i,j,k,l] = boundary z h i j k l := by
  let α := Subtype.val ∘ ![i,j,k,l]
  have e : P ≤ opensInter W α := le_iInf fun n ↦ (![i,j,k,l] n).property
  change deRhamSecRes sX e p (ambient z α) = _
  by_cases f : opensInter W α ≤ W 0
  · rw [ambient, dite_eq_left f, boundary_res]
    rfl
  · rw [ambient, dite_eq_right f, map_zero]
    exact (boundary_zero z hz h i j k l (label_ne f (labels W α 0))
      (label_ne f (labels W α 1)) (label_ne f (labels W α 2))
      (label_ne f (labels W α 3))).symm

theorem ambient_off (h : ¬ P ≤ W 0) (i j k l : Label W P) :
    value (ambient z) ![i,j,k,l] = 0 := by
  let α := Subtype.val ∘ ![i,j,k,l]
  have e : P ≤ opensInter W α := le_iInf fun n ↦ (![i,j,k,l] n).property
  change deRhamSecRes sX e p (ambient z α) = _
  rw [ambient, dite_eq_right (show ¬ opensInter W α ≤ W 0 from fun a ↦ h (e.trans a)), map_zero]

include hz in
theorem ambient_closed : cechDiff sX W p 3 (ambient z) = 0 := by
  apply value_ext
  intro P α
  have e : α = ![α 0,α 1,α 2,α 3,α 4] := by funext j; fin_cases j <;> rfl
  rw [e, value_diff3, value_zero]
  by_cases h : P ≤ W 0
  · simp only [ambient_value z hz h, boundary]
    abel
  · simp only [ambient_off z h, sub_zero, add_zero]

theorem ordered_le (W : Fin 4 → X.Opens) :
    opensInter W id ≤ opensInter (coordinatePieces W) id :=
  le_iInf fun j ↦ le_inf (opensInter_le W id 0) (opensInter_le W id j.succ)

include hz in
theorem ordered : ambient z id = deRhamSecRes sX (ordered_le W) p (z id) := by
  let a := labels W (id : Fin 4 → Fin 4)
  have h : opensInter W id ≤ W 0 := opensInter_le W id 0
  have e : labels W (id : Fin 4 → Fin 4) = ![a 0,a 1,a 2,a 3] := by
    funext j
    fin_cases j <;> rfl
  rw [← value_labels (ambient z) id, e, ambient_value z hz h]
  have h0 : (a 0).val = 0 := rfl
  have h1 : (a 1).val ≠ 0 := by change (1 : Fin 4) ≠ 0; decide
  have h2 : (a 2).val ≠ 0 := by change (2 : Fin 4) ≠ 0; decide
  have h3 : (a 3).val ≠ 0 := by change (3 : Fin 4) ≠ 0; decide
  unfold boundary placed
  rw [dite_eq_left ⟨h1,h2,h3⟩, dite_eq_right (fun h ↦ h.1 h0),
    dite_eq_right (fun h ↦ h.1 h0), dite_eq_right (fun h ↦ h.1 h0), sub_zero, add_zero, sub_zero]
  unfold value
  exact deRhamSecRes_cech_congr sX _ z (by funext j; fin_cases j <;> rfl) _ _

variable (ha : ∀ i, IsAffineOpen (W i)) (hc : ⨆ i, W i = ⊤)

local notation "A" => coordinateCharts W ha hc

include hz in
theorem restrict_zero : (A).restrict (ambient z) = 0 := by
  apply value_ext3
  intro P i j k l
  erw [(A).restrict_value (ambient z), value_zero]
  have he : (A).up ∘ ![i,j,k,l] = ![(A).up i,(A).up j,(A).up k,(A).up l] := by
    funext a
    fin_cases a <;> rfl
  rw [he]
  by_cases h : P ≤ W 0
  · rw [ambient_value z hz h]
    exact boundary_zero z hz h _ _ _ _ (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
      (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
  exact ambient_off z h _ _ _ _

include hz in
theorem residue_zero : (A).residue (ambient z) 0 (0 : Fin 4) = -z := by
  apply value_ext2
  intro P i j k
  have h : P ≤ W 0 := i.property.trans inf_le_left
  let a : Label W P := ⟨0,h⟩
  let b (v : Label (coordinatePieces W) P) : Label (W ∘ Fin.succ) P :=
    ⟨v.val, v.property.trans inf_le_right⟩
  have e := (A).residue_value (ambient z) 0 a (b i) (b j) (b k)
  change value ((A).residue (ambient z) 0 (0 : Fin 4)) ![i,j,k] =
    value (0 : cechObj sX (A).V p 2) ![b i,b j,b k] -
      value (ambient z) ![a,(A).up (b i),(A).up (b j),(A).up (b k)] at e
  rw [e, value_zero, ambient_value z hz h, zero_sub]
  have h0 : a.val = 0 := rfl
  have hb (v : Label (coordinatePieces W) P) : ((A).up (b v)).val ≠ 0 := Fin.succ_ne_zero _
  unfold boundary placed
  rw [dite_eq_left ⟨hb i,hb j,hb k⟩, dite_eq_right (fun h ↦ h.1 h0),
    dite_eq_right (fun h ↦ h.1 h0), dite_eq_right (fun h ↦ h.1 h0), sub_zero, add_zero, sub_zero]
  have hval (v : Label (coordinatePieces W) P) :
      localLabel h ((A).up (b v)) (hb v) = v :=
    Subtype.ext (Fin.pred_succ v.val (h := Fin.succ_ne_zero v.val))
  rw [hval, hval, hval]
  unfold value
  exact (map_neg (deRhamSecRes sX _ p) (z (Subtype.val ∘ ![i,j,k]))).symm

end Coordinate
end CycleQ2IncidencePointSupport
end

#print axioms CycleQ2IncidencePointSupport.Coordinate.ambient_closed
#print axioms CycleQ2IncidencePointSupport.Coordinate.ordered
#print axioms CycleQ2IncidencePointSupport.Coordinate.restrict_zero
#print axioms CycleQ2IncidencePointSupport.Coordinate.residue_zero

end

section

/-!
## Removing numerators vanishing on a translated coordinate fiber

Each translated coordinate in the numerator cancels the pole in
that coordinate. The remaining denominator and the residue volume
then extend across the corresponding face of the ordered cover.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

open AlgebraicGeometry MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient coordinateOpen toBase)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2HodgeEulerChartDerivations (Hyp mk)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeHypersurfaceVolume (volume)
open CycleQ2NativeActualVolumeAction (sectionMapSec)

variable {k : Type} [Field k] [CharZero k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  (a : Fin 3 → k)

local notation "U" => translatedCover φ hm a
local notation "T" => translatedIntersection φ hm a
local notation "S" => toBase φ
local notation "R" => Hyp (polynomial φ 0)
local notation "g" => sectionMapSec φ _ (translated_le_zero φ hm a)
local notation "β" => (id : Fin 4 → Fin 4)

private abbrev face (i : Fin 3) := (U).inter (β ∘ i.succ.succAbove)

private theorem face_le (i : Fin 3) {j : Fin 4} (hj : j ≠ i.succ) :
    face φ hm a i ≤ (U).open_ j := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
  exact opensInter_le (U).open_ (β ∘ i.succ.succAbove) l

private theorem face_le_zero (i : Fin 3) : face φ hm a i ≤ coordinateOpen φ 0 :=
  (face_le φ hm a i (Fin.succ_ne_zero i).symm).trans (translatedCover_zero φ hm a).le

private theorem face_le_succ (i j : Fin 3) (h : j ≠ i) :
    face φ hm a i ≤ linearOpen φ (translated (a j) j) :=
  face_le φ hm a i (j := j.succ) (fun e ↦ h (Fin.succ_injective _ e))

/-- The product of the two reciprocal coordinates still required on the face. -/
private def faceDenominator (i : Fin 3) : Sec (S) (face φ hm a i) :=
  ∏ j ∈ (Finset.univ.erase i).attach,
    (↑(translated_unit φ a j.val (face_le_zero φ hm a i)
      (face_le_succ φ hm a i j.val (Finset.mem_erase.mp j.property).1))⁻¹ : Sec (S) _)

private theorem faceDenominator_res (i : Fin 3) :
    secRes (S) (opensInter_le_face (U).open_ β i.succ) (faceDenominator φ hm a i) =
      ∏ j ∈ Finset.univ.erase i, (↑(translatedUnits φ hm a j)⁻¹ : Sec (S) (T)) := by
  let h := opensInter_le_face (U).open_ β i.succ
  rw [faceDenominator, map_prod, ← Finset.prod_attach (Finset.univ.erase i)
    (fun j ↦ (↑(translatedUnits φ hm a j)⁻¹ : Sec (S) (T)))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let k := (Finset.mem_erase.mp j.property).1
  let u := translated_unit φ a j.val (face_le_zero φ hm a i) (face_le_succ φ hm a i j.val k)
  have hu : Units.map (secRes (S) h).toMonoidHom u = translatedUnits φ hm a j.val := by
    apply Units.ext
    change secRes (S) h u.val = _
    unfold u
    rw [translated_unit_val, map_sub, sectionMapSec_restrict, AlgHom.commutes, translated_units_val]
  exact congrArg (fun v : (Sec (S) (T))ˣ ↦ (↑v⁻¹ : Sec (S) (T))) hu

private def faceDifference (i : Fin 3) : R :=
  mk (polynomial φ 0) (X i.succ) - algebraMap k _ (a i)

private theorem cancel_mul {A : Type} [CommRing A] (u : Fin 3 → Aˣ) (i : Fin 3) (x : A) :
    (∏ j ∈ Finset.univ.erase i, (↑(u j)⁻¹ : A)) * x =
      (∏ j, (↑(u j)⁻¹ : A)) * (x * (u i : A)) := by
  rw [mul_comm x, ← mul_assoc, ← Finset.mul_prod_erase _ (fun j ↦ (↑(u j)⁻¹ : A))
    (Finset.mem_univ i), mul_right_comm (↑(u i)⁻¹ : A) _ (↑(u i) : A), Units.inv_mul, one_mul]

private theorem cancel_factor (i : Fin 3) (c : R) :
    (∏ j ∈ Finset.univ.erase i, (↑(translatedUnits φ hm a j)⁻¹ : Sec (S) (T))) * (g) c =
      (∏ j, (↑(translatedUnits φ hm a j)⁻¹ : Sec (S) (T))) * (g) (c * faceDifference φ a i) := by
  have hu : (g) (faceDifference φ a i) = (translatedUnits φ hm a i).val := by
    rw [faceDifference, map_sub, AlgHom.commutes, translated_units_val]
  rw [map_mul, hu]
  exact cancel_mul (translatedUnits φ hm a) i ((g) c)

private def faceForm (i : Fin 3) (c : R) : deRhamSec (S) (face φ hm a i) 3 :=
  let f := sectionMapSec φ _ (face_le_zero φ hm a i)
  (faceDenominator φ hm a i * f c) • deRhamMap f 3 (volume (polynomial φ 0) (hg 0))

private theorem faceForm_res (i : Fin 3) (c : R) :
    deRhamSecRes (S) (opensInter_le_face (U).open_ β i.succ) 3 (faceForm φ hm hg a i c) =
      ((∏ j, (↑(translatedUnits φ hm a j)⁻¹ : Sec (S) (T))) * (g) (c * faceDifference φ a i)) •
        deRhamMap (g) 3 (volume (polynomial φ 0) (hg 0)) := by
  unfold faceForm
  rw [deRhamSecRes_smul, map_mul, faceDenominator_res, sectionMapSec_restrict,
    chart_volume_restrict φ hg, cancel_factor]

/-- A numerator in the ideal of a translated fiber gives a sum of signed
face restrictions on the four-chart cover. -/
theorem ordered_faces (z : R) (hz : z ∈ Ideal.span (Set.range (fun i : Fin 3 ↦
    mk (polynomial φ 0) (X i.succ) - algebraMap k _ (a i)))) :
    ∃ t : ∀ j : Fin 4, deRhamSec (S) ((U).inter (β ∘ j.succAbove)) 3,
      (∑ j : Fin 4, (-1 : ℤ) ^ j.val •
        deRhamSecRes (S) (opensInter_le_face (U).open_ β j) 3 (t j)) =
        ((∏ j, (↑(translatedUnits φ hm a j)⁻¹ : Sec (S) (T))) * (g) z) •
          deRhamMap (g) 3 (volume (polynomial φ 0) (hg 0)) := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → R, ∑ i, c i * faceDifference φ a i = z :=
    Ideal.mem_span_range_iff_exists_fun.mp hz
  refine ⟨Fin.cases 0 (fun i ↦ (-1 : ℤ)^i.succ.val • faceForm φ hm hg a i (c i)), ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, map_zero, smul_zero, zero_add, map_zsmul]
  rw [← hc, map_sum, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_smul, ← pow_add, Even.neg_one_pow (show Even (i.succ.val + i.succ.val) from
    ⟨i.succ.val, rfl⟩), one_smul, faceForm_res]

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.ordered_faces

end

section

/-!
## The actual supported class in a chart meeting the hyperplane section

The two incidence equations and the linear ratio give the three chart
coordinates. The supported class on their complement agrees with the
ordered logarithmic class on all tuples, up to a Čech boundary. We may
therefore replace it by the weighted symbol of a second triple on a
common refinement.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported.Hyperplane

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2IncidencePointRefinement (cochainMap cochainMap_diff)
open CycleQ2IncidencePointSupport (exact_of_ordered)
open Triple (Labels)
open Triple.Labels (prefixForm)

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {φ : CoeffRing →+* K}
  (q : X ⟶ threefold φ) (ω : deRhamSec sX ⊤ 1)
  {U : FinAffineCover X} (A : Fin U.m → Fin 4 → K)
  (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen φ (A i)) (b : Fin 4 → K)
  (F : Atlas sX) (ν : Refinement F.V U) (i : Fin U.m)

local notation "H" => ofLinear q ω U A hA b
local notation "V" => opens (H) F ν
local notation "W" => (V) ∘ idx i
local notation "O" => U.open_ i
local notation "L" => deRhamSecRes sX (le_top : O ≤ ⊤) 1 ω

/-- The two chart equations followed by the hyperplane equation. -/
def cutTuple : Fin 3 → Sec sX O :=
  ![F.tuple (ν.le_open i) 0, F.tuple (ν.le_open i) 1, equation sX q (hA i) b]

local notation "TUP" => cutTuple q A hA b F ν i

theorem cut_open (j : Fin 3) : X.basicOpen (secToΓ sX O (TUP j)) = (W) j := by
  fin_cases j
  · exact (F.tuple_piece (ν.le_open i) 0).trans ((H).opens_first F ν i 0).symm
  · exact (F.tuple_piece (ν.le_open i) 1).trans ((H).opens_first F ν i 1).symm
  · exact (equation_open sX q (hA i) b).trans ((H).opens_last F ν i).symm

theorem cut_le (j : Fin 3) : (W) j ≤ O := by
  rw [← cut_open q ω A hA b F ν i j]
  exact X.basicOpen_le _

local notation "hW" => cut_le q ω A hA b F ν i

def cutLabels : Labels (hW) (TUP) :=
  Labels.ofBasic (hW) (TUP) id (fun j ↦ (cut_open q ω A hA b F ν i j).ge)

local notation "ρ" => cutLabels q ω A hA b F ν i

variable [X.IsSeparated] [IsLocallyNoetherian X]

local notation "R" => cochainMap sX (V) (W) (idx i) (fun _ ↦ le_rfl) 4 2 (primitive (H) F ν)

theorem cut_closed : cechDiff sX (W) 4 2 (R) = 0 := by
  erw [← (H).residue_refine F ν i, cochainMap_diff,
    ((H).charts F ν).residue_closed _ _ ((H).cup_closed F ν) ((H).primitive_diff F ν), map_zero]

private theorem cut_ordered : (R) id = prefixForm (L) (hW) ((ρ).symbol 1) id := by
  let P := opensInter (W) (id : Fin 3 → Fin 3)
  let hp : P ≤ O := (opensInter_le (W) id 0).trans ((hW) 0)
  have ha (j : Fin 2) : P ≤ F.domain (ν.index i) j :=
    (opensInter_le (W) id j.castSucc).trans (((H).opens_first F ν i j).le.trans inf_le_right)
  have hd : P ≤ O ⊓ q ⁻¹ᵁ linearOpen φ b :=
    (opensInter_le (W) id 2).trans ((H).opens_last F ν i).le
  let G := atlasGenerators sX F.I F.V F.W F.chart (ν.index i)
  let x := ![inverseChoice sX (t := G) (ha 0), inverseChoice sX (t := G) (ha 1),
    transition sX q (hp.trans (hA i)) (hd.trans inf_le_right)]
  have hx (j : Fin 3) : (x j : Sec sX P) = secRes sX hp (TUP ((ρ).index (id j))) := by
    have hx' (k : Fin 2) : (inverseChoice sX (t := G) (ha k) : Sec sX P) =
        secRes sX hp (F.tuple (ν.le_open i) k) :=
      (inverseChoice_val sX (t := G) (ha k) (hp.trans (ν.le_open i))).trans
        (AlgHom.congr_fun (secRes_comp sX hp (ν.le_open i)) (G k)).symm
    fin_cases j
    · exact hx' 0
    · exact hx' 1
    · exact (equation_res sX q (hA i) b hp).symm
  have h := (ρ).one_res (L) id le_rfl hp x hx
  rw [deRhamSecRes_id, deRhamSecRes_comp_apply] at h
  exact (linear_symbol q ω U A hA b F ν i (le_refl P) (ha 0) (ha 1) hd).trans h.symm

/-- The actual local representative is the normalized symbol on all tuples
modulo a boundary. -/
theorem cut_compare :
    ∃ d, cechDiff sX (W) 4 1 d = (R) - prefixForm (L) (hW) ((ρ).symbol 1) := by
  apply exact_of_ordered
  · rw [map_sub, cut_closed, (ρ).one_closed, sub_zero]
  · exact sub_eq_zero.mpr (cut_ordered q ω A hA b F ν i)

/-- On any finer family with a second set of local equations for the point,
the residue can be computed with a weight equal to one at that point. -/
theorem cut_weighted {m : ℕ} {B : Fin m → X.Opens}
    (r : Fin m → Fin 3) (hr : ∀ j, B j ≤ (W) (r j))
    (hB : ∀ j, B j ≤ O) {u : Fin 3 → Sec sX O} (σ : Labels hB u)
    (hs : Ideal.span (Set.range (TUP)) = Ideal.span (Set.range u))
    (w : Sec sX O) (hw : w - 1 ∈ Ideal.span (Set.range u)) :
    ∃ d, cechDiff sX B 4 1 d = cochainMap sX (W) B r hr 4 2 (R) -
      prefixForm (L) hB (σ.symbol w) := by
  let τ := Labels.ofBasic hB (TUP) r
    (fun j ↦ (hr j).trans (cut_open q ω A hA b F ν i (r j)).ge)
  obtain ⟨a, ha⟩ := cut_compare q ω A hA b F ν i
  obtain ⟨c, hc⟩ := τ.weighted_compare σ (L) hs hw
  refine ⟨cochainMap sX (W) B r hr 4 1 a - c, ?_⟩
  rw [map_sub, cochainMap_diff, ha, map_sub, hc, (ρ).one_refine (L) τ r hr (fun _ ↦ rfl)]
  abel

/-- The comparison is also valid after shrinking the chart, so equality
of the equation ideals need only be proved near the selected point. -/
theorem cut_weighted_near {P : X.Opens} (hP : P ≤ O) {m : ℕ} {B : Fin m → X.Opens}
    (r : Fin m → Fin 3) (hr : ∀ j, B j ≤ (W) (r j))
    (hB : ∀ j, B j ≤ P) {u : Fin 3 → Sec sX P} (σ : Labels hB u)
    (hs : Ideal.span (Set.range (secRes sX hP ∘ (TUP))) = Ideal.span (Set.range u))
    (w : Sec sX P) (hw : w - 1 ∈ Ideal.span (Set.range u)) :
    ∃ d, cechDiff sX B 4 1 d = cochainMap sX (W) B r hr 4 2 (R) -
      prefixForm (deRhamSecRes sX (le_top : P ≤ ⊤) 1 ω) hB (σ.symbol w) := by
  let L' := deRhamSecRes sX (le_top : P ≤ ⊤) 1 ω
  have ht (j : Fin m) : B j ≤ X.basicOpen (secToΓ sX P (secRes sX hP (TUP (r j)))) := by
    refine le_trans (le_inf (hB j) (hr j)) ?_
    rw [← cut_open q ω A hA b F ν i (r j)]
    exact (Scheme.basicOpen_res X (secToΓ sX O (TUP (r j))) (homOfLE hP).op).ge
  let τ := Labels.ofBasic hB (secRes sX hP ∘ (TUP)) r ht
  have he : cochainMap sX (W) B r hr 4 2 (prefixForm (L) (hW) ((ρ).symbol 1)) =
      prefixForm L' hB (τ.symbol 1) := by
    funext α
    let h := Labels.inter_le hB α
    change deRhamSecRes sX (CycleQ2IncidencePointRefinement.inter_le (W) B r hr α) 4
      (prefixForm (L) (hW) ((ρ).symbol 1) (r ∘ α)) = _
    have hv (j : Fin 3) : (τ.units α j : Sec sX _) =
        secRes sX (h.trans hP) (TUP ((ρ).index ((r ∘ α) j))) := by
      rw [τ.units_val]
      exact AlgHom.congr_fun (secRes_comp sX h hP) _
    rw [(ρ).one_res (L) (r ∘ α) _ (h.trans hP) (τ.units α) hv]
    unfold prefixForm Triple.Labels.symbol L'
    rw [map_one, one_smul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  obtain ⟨a, ha⟩ := cut_compare q ω A hA b F ν i
  obtain ⟨c, hc⟩ := τ.weighted_compare σ L' hs hw
  refine ⟨cochainMap sX (W) B r hr 4 1 a - c, ?_⟩
  rw [map_sub, cochainMap_diff, ha, map_sub, hc, he]
  abel

end CycleQ2IncidenceSupported.Hyperplane
end

#print axioms CycleQ2IncidenceSupported.Hyperplane.cut_compare
#print axioms CycleQ2IncidenceSupported.Hyperplane.cut_weighted
#print axioms CycleQ2IncidenceSupported.Hyperplane.cut_weighted_near

end
