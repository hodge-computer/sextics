import Proposal.IncidenceAtlasCocycle
import HodgeComputer.Constructions.CechDeRham.CechRefinement
import Proposal.IncidencePointSupport
import Proposal.GeometricMarkedProjectionSurvives
import Proposal.IncidenceCupHyperplaneComparison

section

/-!
# Localizing the incidence cup on a hyperplane section

The logarithm of a local equation for the hyperplane, wedged with the
parameter differential, trivializes its Čech edge away from the
hyperplane. We combine it with the complementary primitive of the
incidence atlas. The resulting primitive is defined off the intersection
of the two supports and restricts to the ordered local symbol there.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- A local logarithm on the complement and the resulting regular two-form
edge. The convention is `log i - log j` for the edge from `i` to `j`. -/
structure Hyperplane (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X) where
  Hc : X.Opens
  affine : ∀ i, IsAffineOpen (U.open_ i ⊓ Hc)
  z : cechObj sX U.open_ 2 1
  hz : cechDiff sX U.open_ 2 1 z = 0
  log : ∀ i, deRhamSec sX (U.open_ i ⊓ Hc) 2
  compat : ∀ i j {O : X.Opens} (hi : O ≤ U.open_ i ⊓ Hc) (hj : O ≤ U.open_ j ⊓ Hc)
    (h : O ≤ U.inter ![i,j]), deRhamSecRes sX h 2 (z ![i,j]) =
      deRhamSecRes sX hi 2 (log i) - deRhamSecRes sX hj 2 (log j)

end CycleQ2IncidenceSupported
end

end

section

/-!
## Recovering a coherent two-cocycle from its ordered value

On a family of three opens the single ordered triple determines a
degree-two Čech class. We construct the correction on the repeated
tuples, so the result applies to ordinary cochains without an
alternation assumption.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointSupport

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

private theorem ordered_zero {ι M : Type} [LinearOrder ι] [AddCommGroup M]
    (x : ι → ι → ι → M)
    (hx : ∀ i j k l, x j k l - x i k l + x i j l - x i j k = 0)
    (he : ∀ i j, i ≤ j → x i j i = 0)
    (ho : ∀ i j k, i < j → j < k → x i j k = 0) (i j k : ι) : x i j k = 0 := by
  have left (a b : ι) : x a a b = 0 := by
    simpa only [he a a le_rfl, sub_self, zero_add, sub_zero] using hx a a a b
  have right (a b : ι) : x a b b = 0 := by
    simpa only [left, zero_sub, neg_add_cancel, neg_eq_zero] using hx a b b b
  have ends (a b : ι) : x a b a = 0 := by
    rcases le_total a b with h | h
    · exact he a b h
    · simpa only [left, right, he b a h, sub_zero, add_zero] using hx b a b a
  have first (a b c : ι) : x a b c = -x b a c := by
    have h := hx b a b c
    rw [left, ends, sub_zero, sub_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have last (a b c : ι) : x a b c = -x a c b := by
    have h := hx a b c b
    rw [ends, right, zero_sub, add_zero, sub_eq_zero] at h
    exact h.symm
  have weak (a b c : ι) (hab : a ≤ b) (hbc : b ≤ c) : x a b c = 0 := by
    obtain hab | rfl := hab.lt_or_eq
    · obtain hbc | rfl := hbc.lt_or_eq
      · exact ho a b c hab hbc
      · exact right a b
    · exact left a c
  have insert (a b c : ι) (hbc : b ≤ c) : x a b c = 0 := by
    rcases le_total a b with h | h
    · exact weak a b c h hbc
    rw [first]
    rcases le_total a c with g | g
    · rw [weak b a c h g, neg_zero]
    rw [last, weak b c a hbc g, neg_zero, neg_zero]
  rcases le_total j k with h | h
  · exact insert i j k h
  rw [last, insert i k j h, neg_zero]

variable {K : Type} [CommRing K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {p m : ℕ} {V : Fin m → X.Opens} {O : X.Opens} (w : cechObj sX V p 2)

private def correction (i j : Label V O) : deRhamSec sX O p :=
  if i < j then 0 else if j < i then value w ![j,i,j] + value w ![j,j,j]
  else value w ![i,i,i]

private def correct : cechObj sX V p 1 :=
  fun α ↦ correction w (labels V α 0) (labels V α 1)

private theorem correct_value (i j : Label V O) : value (correct w) ![i,j] = correction w i j := by
  let α := Subtype.val ∘ ![i,j]
  have h : O ≤ opensInter V α := le_iInf fun k ↦ (![i,j] k).property
  let a := labels V α 0
  let b := labels V α 1
  have ha : smaller h a = i := rfl
  have hb : smaller h b = j := rfl
  change deRhamSecRes sX h p (correction w a b) = _
  have e (x y z : Label V (opensInter V α)) :
      deRhamSecRes sX h p (value w ![x,y,z]) = value w ![smaller h x, smaller h y, smaller h z] := by
    rw [value_res]
    apply congrArg (value w)
    funext k
    fin_cases k <;> rfl
  unfold correction
  by_cases h1 : a < b
  · rw [ite_eq_left h1, ite_eq_left (show i < j from h1), map_zero]
  rw [ite_eq_right h1, ite_eq_right (show ¬ i < j from h1)]
  by_cases h2 : b < a
  · rw [ite_eq_left h2, ite_eq_left (show j < i from h2), map_add, e, e, ha, hb]
  rw [ite_eq_right h2, ite_eq_right (show ¬ j < i from h2), e, ha]

/-- An elementary formula for a primitive when all strictly increasing
values vanish. -/
theorem exact_of_strict (hw : cechDiff sX V p 2 w = 0)
    (ho : ∀ {P : X.Opens} (i j k : Label V P), i < j → j < k → value w ![i,j,k] = 0) :
    ∃ b, cechDiff sX V p 1 b = w := by
  let y := correct w
  let d := w - cechDiff sX V p 1 y
  have hd : cechDiff sX V p 2 d = 0 := by
    unfold d
    rw [map_sub, hw]
    exact sub_eq_zero.mpr (LinearMap.congr_fun (cechDiff_comp_cechDiff sX V p 1) y).symm
  refine ⟨y, (sub_eq_zero.mp (show d = 0 from ?_)).symm⟩
  apply value_ext2
  intro P i j k
  rw [value_zero]
  refine ordered_zero (fun a b c : Label V P ↦ value d ![a,b,c]) ?_ ?_ ?_ i j k
  · intro a b c e
    rw [← value_diff2, hd, value_zero]
  · intro a b h
    unfold d
    rw [value_sub, value_diff1]
    obtain h | rfl := h.lt_or_eq
    · simp only [y, correct_value, correction, h, not_lt_of_ge h.le, lt_self_iff_false,
        ite_true, ite_false]
      abel
    · simp [y, correct_value, correction]
  · intro a b c h g
    unfold d
    rw [value_sub, value_diff1, ho a b c h g]
    simp [y, correct_value, correction, h, g, h.trans g]

/-- On three opens only the identity tuple needs to be tested. -/
theorem exact_of_ordered {V : Fin 3 → X.Opens} (x : cechObj sX V p 2)
    (hx : cechDiff sX V p 2 x = 0) (h : x id = 0) :
    ∃ b, cechDiff sX V p 1 b = x := by
  apply exact_of_strict x hx
  intro P i j k hij hjk
  have h1 : i.val < j.val := hij
  have h2 : j.val < k.val := hjk
  have he : Subtype.val ∘ ![i,j,k] = id := by
    funext n
    fin_cases n
    · exact show i.val = 0 by omega
    · exact show j.val = 1 by omega
    · exact show k.val = 2 by omega
  have he' : P ≤ opensInter V id := by
    rw [← he]
    exact le_iInf fun a ↦ (![i,j,k] a).property
  unfold value
  rw [deRhamSecRes_cech_congr sX V x he _ he', h, map_zero]

end CycleQ2IncidencePointSupport
end

#print axioms CycleQ2IncidencePointSupport.exact_of_ordered

end

section

/-!
## Logarithmic hyperplane classes on the monic threefold

Pull back ratios of arbitrary weight-one linear forms to the covering
opens. Multiplying the ratios corresponds to addition of logarithmic
differentials. This gives the two-form edge and its primitive on the
complement of any chosen hyperplane, with the sign fixed by the order of
the pencil coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported.Hyperplane

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen)
open CycleQ2HodgeBoundaryPencil

variable {K : Type} [Field K] [Infinite K] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {φ : CoeffRing →+* K} (q : X ⟶ threefold φ)
    {O P : X.Opens} {a b c : Fin 4 → K}

/-- The ratio of the numerator `b` to a linear denominator `a` on its chart. -/
def equation (ha : O ≤ q ⁻¹ᵁ linearOpen φ a) (b : Fin 4 → K) : Sec sX O :=
  q.appLE _ _ ha (ratio φ a b _ le_rfl)

theorem equation_open (ha : O ≤ q ⁻¹ᵁ linearOpen φ a) (b : Fin 4 → K) :
    X.basicOpen (secToΓ sX O (equation sX q ha b)) = O ⊓ q ⁻¹ᵁ linearOpen φ b := by
  change X.basicOpen (q.appLE _ _ ha (ratio φ a b _ le_rfl)) = _
  rw [Scheme.basicOpen_appLE, ratio_basicOpen, Scheme.Hom.preimage_inf,
    ← inf_assoc, inf_eq_left.mpr ha]

theorem equation_res (ha : O ≤ q ⁻¹ᵁ linearOpen φ a) (b : Fin 4 → K) (h : P ≤ O) :
    secRes sX h (equation sX q ha b) = equation sX q (h.trans ha) b :=
  ConcreteCategory.congr_hom (q.appLE_map ha (homOfLE h).op) _

private theorem equation_on {V : (threefold φ).Opens} (ha : V ≤ linearOpen φ a)
    (h : O ≤ q ⁻¹ᵁ V) (b : Fin 4 → K) :
    equation sX q (h.trans (q.preimage_mono ha)) b = q.appLE V O h (ratio φ a b V ha) := by
  rw [← ratio_restrict φ a b le_rfl ha]
  exact (ConcreteCategory.congr_hom (q.map_appLE h (homOfLE ha).op) _).symm

theorem equation_mul (ha : O ≤ q ⁻¹ᵁ linearOpen φ a)
    (hb : O ≤ q ⁻¹ᵁ linearOpen φ b) (c : Fin 4 → K) :
    equation sX q ha b * equation sX q hb c = equation sX q ha c := by
  let V := linearOpen φ a ⊓ linearOpen φ b
  have h : O ≤ q ⁻¹ᵁ V := by rw [Scheme.Hom.preimage_inf]; exact le_inf ha hb
  rw [equation_on sX q inf_le_left h b, equation_on sX q inf_le_right h c,
    equation_on sX q inf_le_left h c]
  change q.appLE V O h (ratio φ a b _ _) * q.appLE V O h (ratio φ b c _ _) =
    q.appLE V O h (ratio φ a c _ _)
  rw [← map_mul, ratio_comp]

theorem equation_self (ha : O ≤ q ⁻¹ᵁ linearOpen φ a) : equation sX q ha a = 1 := by
  change q.appLE _ _ ha (ratio φ a a _ le_rfl) = (1 : Γ(X,O))
  rw [ratio_self, map_one]

variable (ha : O ≤ q ⁻¹ᵁ linearOpen φ a) (hb : O ≤ q ⁻¹ᵁ linearOpen φ b)
    (hc : O ≤ q ⁻¹ᵁ linearOpen φ c)

/-- The unit giving the change of denominator on the overlap. -/
def transition : (Sec sX O)ˣ where
  val := equation sX q ha b
  inv := equation sX q hb a
  val_inv := (equation_mul sX q ha hb a).trans (equation_self sX q ha)
  inv_val := (equation_mul sX q hb ha b).trans (equation_self sX q hb)

theorem transition_mul :
    transition sX q ha hb * transition sX q hb hc = transition sX q ha hc :=
  Units.ext (equation_mul sX q ha hb c)

theorem transition_res (h : P ≤ O) :
    Units.map (secRes sX h).toMonoidHom (transition sX q ha hb) =
      transition sX q (h.trans ha) (h.trans hb) :=
  Units.ext (equation_res sX q ha b h)

omit [Infinite K] in
private theorem theta_mul {A : Type} [CommRing A] [Algebra K A] (x y : Aˣ) :
    regularImmersionTheta (K := K) (fun _ : Fin 1 ↦ x * y) =
      regularImmersionTheta (K := K) (fun _ : Fin 1 ↦ x) +
        regularImmersionTheta (K := K) (fun _ : Fin 1 ↦ y) := by
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti A 1 (fun _ ↦ regularImmersionDLog (K := K) (x * y)) =
    ExteriorAlgebra.ιMulti A 1 (fun _ ↦ regularImmersionDLog (K := K) x) +
      ExteriorAlgebra.ιMulti A 1 (fun _ ↦ regularImmersionDLog (K := K) y)
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    regularImmersionDLog_mul, map_add, add_mul]

variable {sX} (ω : deRhamSec sX ⊤ 1)

/-- The parameter form times the logarithmic differential of the ratio. -/
def weighted : deRhamSec sX O 2 :=
  deRhamWedge K _ 1 1 (deRhamSecRes sX (show O ≤ ⊤ from le_top) 1 ω)
    (regularImmersionTheta (K := K) (fun _ : Fin 1 ↦ transition sX q ha hb))

theorem weighted_add :
    weighted q ha hb ω + weighted q hb hc ω = weighted q ha hc ω := by
  unfold weighted
  rw [← transition_mul sX q ha hb hc, theta_mul, map_add]

theorem weighted_res (h : P ≤ O) :
    deRhamSecRes sX h 2 (weighted q ha hb ω) = weighted q (h.trans ha) (h.trans hb) ω := by
  unfold weighted
  have ht := regularImmersionTheta_map (secRes sX h) (fun _ : Fin 1 ↦ transition sX q ha hb)
  simp only [transition_res] at ht
  refine (deRhamMap_wedge (secRes sX h) 1 1 _ _).trans ?_
  exact congrArg₂ (fun a b ↦ deRhamWedge K (Sec sX P) 1 1 a b)
    (deRhamSecRes_comp_apply sX h le_top 1 ω) ht

variable (U : FinAffineCover X) (A : Fin U.m → Fin 4 → K)
  (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen φ (A i))

/-- In frame `i` the local equation of the hyperplane `b` is `b / A i`.
The edge is independent of `b`. -/
def linearEdge : cechObj sX U.open_ 2 1 := fun α ↦
  weighted q ((opensInter_le _ α 0).trans (hA _)) ((opensInter_le _ α 1).trans (hA _)) ω

theorem linearEdge_res (α : Fin 2 → Fin U.m) (h : O ≤ U.inter α) :
    deRhamSecRes sX h 2 (linearEdge q ω U A hA α) =
      weighted q (h.trans ((opensInter_le _ α 0).trans (hA _)))
        (h.trans ((opensInter_le _ α 1).trans (hA _))) ω :=
  weighted_res q _ _ ω h

theorem linearEdge_closed : cechDiff sX U.open_ 2 1 (linearEdge q ω U A hA) = 0 := by
  funext α
  change (∑ i : Fin 3, (-1 : ℤ)^i.val • deRhamSecRes sX
    (opensInter_le_face U.open_ α i) 2 (linearEdge q ω U A hA (α ∘ i.succAbove))) = 0
  rw [Fin.sum_univ_three, linearEdge_res, linearEdge_res, linearEdge_res]
  let h (i : Fin 3) := (opensInter_le U.open_ α i).trans (hA _)
  change (1 : ℤ) • weighted q (h 1) (h 2) ω + (-1 : ℤ) • weighted q (h 0) (h 2) ω +
    (1 : ℤ) • weighted q (h 0) (h 1) ω = 0
  rw [one_zsmul, neg_one_zsmul, one_zsmul, ← weighted_add q (h 0) (h 1) (h 2)]
  abel

/-- A chosen hyperplane with its homogeneous edge on a linear cover. -/
def ofLinear (b : Fin 4 → K) : Hyperplane sX U where
  Hc := q ⁻¹ᵁ linearOpen φ b
  affine i := by
    rw [← equation_open sX q (hA i) b]
    exact (U.isAffine i).basicOpen _
  z := linearEdge q ω U A hA
  hz := linearEdge_closed q ω U A hA
  log i := weighted q (inf_le_left.trans (hA i)) inf_le_right ω
  compat i j O hi hj h := by
    rw [linearEdge_res, weighted_res, weighted_res]
    exact eq_sub_of_add_eq (weighted_add q ((hi.trans inf_le_left).trans (hA i))
      ((hj.trans inf_le_left).trans (hA j)) (hj.trans inf_le_right) ω)

theorem coordinate_eq (i : Fin 4) :
    linearOpen φ (Pi.single i (1 : K)) = coordinateOpen φ i := by
  unfold linearOpen
  rw [linearCombination_single]
  rfl

/-- Specialization to any cover refining the four weight-one coordinates. -/
def ofCoordinates (ρ : Fin U.m → Fin 4)
    (hρ : ∀ i, U.open_ i ≤ q ⁻¹ᵁ coordinateOpen φ (ρ i)) (b : Fin 4 → K) : Hyperplane sX U :=
  ofLinear q ω U (fun i ↦ Pi.single (ρ i) 1)
    (fun i ↦ by rw [coordinate_eq]; exact hρ i) b

theorem linearEdge_refine {U' : FinAffineCover X} (ρ : Refinement U U') :
    ρ.cochainMap 2 1 (linearEdge q ω U A hA) =
      linearEdge q ω U' (A ∘ ρ.index) (fun i ↦ (ρ.le_open i).trans (hA _)) := by
  funext α
  exact linearEdge_res q ω U A hA (ρ.index ∘ α) (ρ.inter_le α)

theorem linearEdge_change (C : Fin U.m → Fin 4 → K)
    (hC : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen φ (C i)) :
    ∃ b : cechObj sX U.open_ 2 0,
      linearEdge q ω U C hC - linearEdge q ω U A hA = cechDiff sX U.open_ 2 0 b := by
  let b : cechObj sX U.open_ 2 0 := fun α ↦
    weighted q ((opensInter_le _ α 0).trans (hA _)) ((opensInter_le _ α 0).trans (hC _)) ω
  refine ⟨b, ?_⟩
  funext α
  change linearEdge q ω U C hC α - linearEdge q ω U A hA α =
    ∑ i : Fin 2, (-1 : ℤ)^i.val • deRhamSecRes sX (opensInter_le_face U.open_ α i) 2
      (b (α ∘ i.succAbove))
  unfold b linearEdge
  rw [Fin.sum_univ_two, weighted_res, weighted_res]
  let u (i : Fin 2) := (opensInter_le U.open_ α i).trans (hA _)
  let v (i : Fin 2) := (opensInter_le U.open_ α i).trans (hC _)
  change weighted q (v 0) (v 1) ω - weighted q (u 0) (u 1) ω =
    (1 : ℤ) • weighted q (u 1) (v 1) ω + (-1 : ℤ) • weighted q (u 0) (v 0) ω
  rw [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg]
  have e := (weighted_add q (u 0) (v 0) (v 1) ω).trans (weighted_add q (u 0) (u 1) (v 1) ω).symm
  exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans (e.trans (add_comm _ _)))

end CycleQ2IncidenceSupported.Hyperplane
end

#print axioms CycleQ2IncidenceSupported.Hyperplane.linearEdge_closed
#print axioms CycleQ2IncidenceSupported.Hyperplane.ofLinear
#print axioms CycleQ2IncidenceSupported.Hyperplane.ofCoordinates

end

section

/-!
## The complementary primitive after cutting the surface by a hyperplane

Work on an arbitrary refinement of the incidence atlas. In each chart
use the two principal opens for the surface and the complement of the
hyperplane. Extend the surface primitive by zero on edges involving the
third open. Its Čech differential now differs from the surface row only
on triples contained in the hyperplane complement, where we can use
the logarithm to correct the product.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported.Hyperplane

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {U : FinAffineCover X} (H : Hyperplane sX U) (F : Atlas sX) (ν : Refinement F.V U)

abbrev Index (U : FinAffineCover X) := Fin (U.m * 3)

def chart (l : Index U) : Fin U.m := (finProdFinEquiv.symm l).1
def choice (l : Index U) : Fin 3 := (finProdFinEquiv.symm l).2
def idx (i : Fin U.m) (a : Fin 3) : Index U := finProdFinEquiv (i, a)

@[simp] theorem chart_idx (i : Fin U.m) (a : Fin 3) : chart (idx (U := U) i a) = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, a))

@[simp] theorem choice_idx (i : Fin U.m) (a : Fin 3) : choice (idx (U := U) i a) = a :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, a))

/-- The three opens are the loci where one of the three equations is a unit. -/
def opens (l : Index U) : X.Opens :=
  U.open_ (chart l) ⊓ if h : (choice l).val < 2 then
    F.domain (ν.index (chart l)) ⟨_, h⟩ else H.Hc

theorem opens_le (l : Index U) : H.opens F ν l ≤ U.open_ (chart l) := inf_le_left

theorem opens_first (i : Fin U.m) (a : Fin 2) :
    H.opens F ν (idx i a.castSucc) = U.open_ i ⊓ F.domain (ν.index i) a := by
  simp [opens, a.isLt]

theorem opens_last (i : Fin U.m) : H.opens F ν (idx i 2) = U.open_ i ⊓ H.Hc := by
  simp [opens]

theorem opens_domain {l : Index U} (h : (choice l).val < 2) :
    H.opens F ν l ≤ F.domain (ν.index (chart l)) ⟨_, h⟩ := by
  rw [opens, dite_eq_left h]
  exact inf_le_right

theorem opens_Hc {l : Index U} (h : ¬ (choice l).val < 2) : H.opens F ν l ≤ H.Hc := by
  rw [opens, dite_eq_right h]
  exact inf_le_right

theorem opens_affine [X.IsSeparated] (l : Index U) : IsAffineOpen (H.opens F ν l) := by
  unfold opens
  split
  · exact (U.isAffine _).inf ((F.V.isAffine _).basicOpen _)
  · exact H.affine _

theorem opens_iSup : ⨆ l, H.opens F ν l = F.W ⊔ H.Hc := by
  refine le_antisymm (iSup_le fun l ↦ ?_) ?_
  · by_cases h : (choice l).val < 2
    · exact (H.opens_domain F ν h).trans ((F.domain_le_W _ _).trans le_sup_left)
    · exact (H.opens_Hc F ν h).trans le_sup_right
  intro x hx
  have hc : x ∈ ⨆ i, U.open_ i := by rw [U.covers]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hc
  apply Opens.mem_iSup.mpr
  rcases hx with hx | hx
  · have hw : x ∈ ⨆ a, F.domain (ν.index i) a := by
      rw [F.domain_iSup]
      exact ⟨hx, ν.le_open i hi⟩
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hw
    exact ⟨idx i a.castSucc, by rw [opens_first]; exact ⟨hi, ha⟩⟩
  · exact ⟨idx i 2, by rw [opens_last]; exact ⟨hi, hx⟩⟩

local notation "V" => H.opens F ν

theorem inter_le {q : ℕ} (α : Fin (q + 1) → Index U) :
    opensInter V α ≤ U.inter (chart ∘ α) :=
  le_iInf fun i ↦ (opensInter_le V α i).trans (H.opens_le F ν _)

/-- Restriction of ambient cochains to the three opens of each chart. -/
def restrict {p q : ℕ} (x : cechObj sX U.open_ p q) : cechObj sX V p q :=
  fun α ↦ deRhamSecRes sX (H.inter_le F ν α) p (x (chart ∘ α))

theorem restrict_closed {p q : ℕ} (x : cechObj sX U.open_ p q)
    (hx : cechDiff sX U.open_ p q x = 0) :
    cechDiff sX V p q (H.restrict F ν x) = 0 := by
  funext α
  have e := congrArg (deRhamSecRes sX (H.inter_le F ν α) p) (congrFun hx (chart ∘ α))
  change deRhamSecRes sX _ p (∑ i : Fin (q + 2), (-1 : ℤ)^i.val • deRhamSecRes sX
    (opensInter_le_face U.open_ (chart ∘ α) i) p (x ((chart ∘ α) ∘ i.succAbove))) =
    deRhamSecRes sX _ p 0 at e
  rw [map_zero, map_sum] at e
  change (∑ i : Fin (q + 2), (-1 : ℤ)^i.val • deRhamSecRes sX
    (opensInter_le_face V α i) p (H.restrict F ν x (α ∘ i.succAbove))) = 0
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) e
  rw [restrict, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  rfl

variable [X.IsSeparated]

/-- Extend the mixed edge by zero on edges meeting the third type of open. -/
def edge : cechObj sX V 2 1 := fun α ↦
  if a : (choice (α 0)).val < 2 then
    if b : (choice (α 1)).val < 2 then
      F.edge ((opensInter_le V α 0).trans (H.opens_domain F ν a))
        ((opensInter_le V α 1).trans (H.opens_domain F ν b))
    else 0
  else 0

theorem edge_res {O : X.Opens} (α : Fin 2 → Index U) (h : O ≤ opensInter V α)
    (a : (choice (α 0)).val < 2) (b : (choice (α 1)).val < 2) :
    deRhamSecRes sX h 2 (H.edge F ν α) =
      F.edge (h.trans ((opensInter_le V α 0).trans (H.opens_domain F ν a)))
        (h.trans ((opensInter_le V α 1).trans (H.opens_domain F ν b))) := by
  rw [edge, dite_eq_left a, dite_eq_left b, F.edge_res]

variable [CharZero K] [IsLocallyNoetherian X]

local notation "A" => ν.cochainMap 2 2 F.twoForms
local notation "B" => H.edge F ν

/-- The error made by extending the mixed edge by zero. -/
def error : cechObj sX V 2 2 := H.restrict F ν A - cechDiff sX V 2 1 B

theorem error_closed : cechDiff sX V 2 2 (H.error F ν) = 0 := by
  have ha : cechDiff sX U.open_ 2 2 A = 0 := by
    rw [ν.cochainMap_diff, F.twoForms_closed, map_zero]
  rw [error, map_sub, H.restrict_closed F ν A ha]
  exact sub_eq_zero.mpr (LinearMap.congr_fun (cechDiff_comp_cechDiff sX V 2 1) B).symm

theorem error_zero (α : Fin 3 → Index U) (h : ¬ opensInter V α ≤ H.Hc) :
    H.error F ν α = 0 := by
  have ha (i : Fin 3) : (choice (α i)).val < 2 :=
    by_contra fun hi ↦ h ((opensInter_le V α i).trans (H.opens_Hc F ν hi))
  let d (i : Fin 3) := (opensInter_le V α i).trans (H.opens_domain F ν (ha i))
  apply sub_eq_zero.mpr
  change deRhamSecRes sX (H.inter_le F ν α) 2
    (deRhamSecRes sX (ν.inter_le (chart ∘ α)) 2 (F.twoForms (ν.index ∘ chart ∘ α))) =
    ∑ i : Fin 3, (-1 : ℤ)^i.val • deRhamSecRes sX (opensInter_le_face V α i) 2
      (B (α ∘ i.succAbove))
  rw [deRhamSecRes_comp_apply, F.resTwo (ν.index ∘ chart ∘ α) _ (d 0) (d 1) (d 2),
    Fin.sum_univ_three, H.edge_res F ν _ _ (ha 1) (ha 2),
    H.edge_res F ν _ _ (ha 0) (ha 2), H.edge_res F ν _ _ (ha 0) (ha 1)]
  change _ = (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _
  rw [one_zsmul, neg_one_zsmul, one_zsmul, ← sub_eq_add_neg]
  rfl

section Faces

omit [X.IsSeparated] [CharZero K] [IsLocallyNoetherian X]

variable {m : ℕ} {W : Fin m → X.Opens} {P : X.Opens}
  {i j : Fin m} (x : cechObj sX W 2 1)

private def pair (hi : P ≤ W i) (hj : P ≤ W j) : deRhamSec sX P 2 :=
  deRhamSecRes sX (show P ≤ opensInter W ![i,j] from le_iInf fun a ↦ by
    fin_cases a; exact hi; exact hj) 2 (x ![i,j])

private theorem pair_res (α : Fin 2 → Fin m) (h : P ≤ opensInter W α) :
    deRhamSecRes sX h 2 (x α) =
      pair x (h.trans (opensInter_le W α 0)) (h.trans (opensInter_le W α 1)) :=
  deRhamSecRes_cech_congr sX W x (by funext a; fin_cases a <;> rfl) h _

private theorem pair_diff (α : Fin 3 → Fin m) (h : P ≤ opensInter W α) :
    let e (a : Fin 3) := h.trans (opensInter_le W α a)
    deRhamSecRes sX h 2 (cechDiff sX W 2 1 x α) =
      pair x (e 1) (e 2) - pair x (e 0) (e 2) + pair x (e 0) (e 1) := by
  change deRhamSecRes sX h 2 (∑ n : Fin 3, (-1 : ℤ)^n.val •
    deRhamSecRes sX (opensInter_le_face W α n) 2 (x (α ∘ n.succAbove))) = _
  rw [map_sum, Fin.sum_univ_three]
  simp only [map_zsmul, deRhamSecRes_comp_apply]
  simp only [pair_res]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ = _
  rw [one_zsmul, neg_one_zsmul, one_zsmul, ← sub_eq_add_neg]
  rfl

private theorem triple_diff {p : ℕ} (c : cechObj sX W p 2) (α : Fin 4 → Fin m) :
    let d (i : Fin 4) := deRhamSecRes sX (opensInter_le_face W α i) p (c (α ∘ i.succAbove))
    cechDiff sX W p 2 c α = d 0 - d 1 + d 2 - d 3 := by
  change (∑ n : Fin 4, (-1 : ℤ)^n.val • deRhamSecRes sX
    (opensInter_le_face W α n) p (c (α ∘ n.succAbove))) = _
  rw [Fin.sum_univ_four]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ = _
  simp only [one_zsmul, neg_one_zsmul, sub_eq_add_neg]

private theorem boundary {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (w : M →ₗ[R] M →ₗ[R] N)
    (b₀₁ b₀₂ b₁₂ z₁₂ z₁₃ z₂₃ c₀ c₁ c₂ c₃ t : M)
    (hz : z₂₃ - z₁₃ + z₁₂ = 0) (hc : c₀ - c₁ + c₂ - c₃ = 0) :
    (w b₁₂ z₂₃ - w c₀ t) - (w b₀₂ z₂₃ - w c₁ t) +
      (w b₀₁ z₁₃ - w c₂ t) - (w b₀₁ z₁₂ - w c₃ (z₂₃ + t)) =
      w (c₃ + (b₁₂ - b₀₂ + b₀₁)) z₂₃ := by
  have hz' : z₁₃ = z₁₂ + z₂₃ := by
    rw [add_comm, ← add_sub_assoc] at hz
    exact (sub_eq_zero.mp hz).symm
  rw [hz', ← sub_eq_zero.mp hc]
  simp only [map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply]
  abel

end Faces

local notation "C" => H.error F ν
local notation "Z" => H.restrict F ν H.z

omit [X.IsSeparated] [CharZero K] [IsLocallyNoetherian X] in
private theorem pair_log {P : X.Opens} {i j : Index U} (hi : P ≤ V i) (hj : P ≤ V j)
    (h : P ≤ H.Hc) :
    pair Z hi hj = deRhamSecRes sX (le_inf (hi.trans (H.opens_le F ν i)) h) 2 (H.log (chart i)) -
      deRhamSecRes sX (le_inf (hj.trans (H.opens_le F ν j)) h) 2 (H.log (chart j)) := by
  unfold pair restrict
  rw [deRhamSecRes_comp_apply]
  refine Eq.trans ?_ (H.compat (chart i) (chart j) _ _
    (le_iInf fun a ↦ by
      fin_cases a
      · exact hi.trans (H.opens_le F ν i)
      · exact hj.trans (H.opens_le F ν j)))
  exact deRhamSecRes_cech_congr sX U.open_ H.z (by funext a; fin_cases a <;> rfl) _ _

private def lastLog {P : X.Opens} {i : Index U} (hi : P ≤ V i) : deRhamSec sX P 2 := by
  classical
  exact if h : P ≤ H.Hc then
    deRhamSecRes sX (le_inf (hi.trans (H.opens_le F ν i)) h) 2 (H.log (chart i))
  else 0

/-- Multiply the error by the last logarithm and subtract it from the cup
of the mixed edge and the given hyperplane cocycle. -/
def primitive : cechObj sX V 4 2 := fun α ↦
  deRhamWedge K _ 2 2 (pair B (opensInter_le V α 0) (opensInter_le V α 1))
    (pair Z (opensInter_le V α 1) (opensInter_le V α 2)) -
  deRhamWedge K _ 2 2 (C α) (H.lastLog F ν (opensInter_le V α 2))

omit [X.IsSeparated] [CharZero K] [IsLocallyNoetherian X] in
private theorem pair_res_sub {m : ℕ} {W : Fin m → X.Opens} (x : cechObj sX W 2 1)
    {P Q : X.Opens} {i j : Fin m} (hi : P ≤ W i) (hj : P ≤ W j) (h : Q ≤ P) :
    deRhamSecRes sX h 2 (pair x hi hj) = pair x (h.trans hi) (h.trans hj) :=
  deRhamSecRes_comp_apply sX h _ 2 _

omit [X.IsSeparated] [CharZero K] [IsLocallyNoetherian X] in
private theorem wedge_res {P Q : X.Opens} (h : Q ≤ P) (x y : deRhamSec sX P 2) :
    deRhamSecRes sX h 4 (deRhamWedge K _ 2 2 x y) =
      deRhamWedge K _ 2 2 (deRhamSecRes sX h 2 x) (deRhamSecRes sX h 2 y) :=
  deRhamMap_wedge (secRes sX h) 2 2 x y

private theorem primitive_res (α : Fin 3 → Index U) {P : X.Opens}
    (h : P ≤ opensInter V α) (t : deRhamSec sX P 2)
    (ht : ∀ h' : P ≤ H.Hc, t = deRhamSecRes sX
      (le_inf (h.trans ((opensInter_le V α 2).trans (H.opens_le F ν _))) h') 2
        (H.log (chart (α 2)))) :
    let e (i : Fin 3) := h.trans (opensInter_le V α i)
    deRhamSecRes sX h 4 (H.primitive F ν α) =
      deRhamWedge K _ 2 2 (pair B (e 0) (e 1)) (pair Z (e 1) (e 2)) -
        deRhamWedge K _ 2 2 (deRhamSecRes sX h 2 (C α)) t := by
  dsimp only
  rw [primitive, map_sub, wedge_res, wedge_res, pair_res_sub, pair_res_sub]
  by_cases h' : opensInter V α ≤ H.Hc
  · rw [lastLog, dite_eq_left h', deRhamSecRes_comp_apply, ht (h.trans h')]
  · rw [H.error_zero F ν α h', map_zero, map_zero]
    rfl

/-- The primitive on the complement has the prescribed ambient Čech differential. -/
theorem primitive_diff :
    cechDiff sX V 4 2 (H.primitive F ν) =
      H.restrict F ν (cechCupTerm sX U 2 2 2 1 A H.z) := by
  funext α
  let P := opensInter V α
  let e (i : Fin 4) := opensInter_le V α i
  let t := H.lastLog F ν (e 3)
  let c (i : Fin 4) := deRhamSecRes sX (opensInter_le_face V α i) 2 (C (α ∘ i.succAbove))
  have hc : c 0 - c 1 + c 2 - c 3 = 0 :=
    (triple_diff C α).symm.trans (congrFun (H.error_closed F ν) α)
  have hz : pair Z (e 2) (e 3) - pair Z (e 1) (e 3) + pair Z (e 1) (e 2) = 0 := by
    refine (pair_diff Z (α ∘ awBack 1 2)
      (opensInter_le_awBack V (q₁ := 1) (q₂ := 2) α)).symm.trans ?_
    rw [H.restrict_closed F ν H.z H.hz]
    exact map_zero _
  have ht (h : P ≤ H.Hc) :
      t = deRhamSecRes sX (le_inf ((e 3).trans (H.opens_le F ν _)) h) 2
        (H.log (chart (α 3))) := by
    unfold t lastLog
    rw [dite_eq_left h]
  have ht' (h : P ≤ H.Hc) :
      pair Z (e 2) (e 3) + t =
        deRhamSecRes sX (le_inf ((e 2).trans (H.opens_le F ν _)) h) 2
          (H.log (chart (α 2))) := by
    rw [H.pair_log F ν _ _ h, ht h, sub_add_cancel]
  have h0 := H.primitive_res F ν _ (opensInter_le_face V α 0) t ht
  have h1 := H.primitive_res F ν _ (opensInter_le_face V α 1) t ht
  have h2 := H.primitive_res F ν _ (opensInter_le_face V α 2) t ht
  have h3 := H.primitive_res F ν _ (opensInter_le_face V α 3) _ ht'
  refine (triple_diff (H.primitive F ν) α).trans ?_
  dsimp only
  refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) h0 h1) h2) h3).trans ?_
  refine (boundary (deRhamWedge K (Sec sX P) 2 2)
    (pair B (e 0) (e 1)) (pair B (e 0) (e 2)) (pair B (e 1) (e 2))
    (pair Z (e 1) (e 2)) (pair Z (e 1) (e 3)) (pair Z (e 2) (e 3))
    (c 0) (c 1) (c 2) (c 3) t hz hc).trans ?_
  let g := α ∘ (3 : Fin 4).succAbove
  let h := opensInter_le_face V α (3 : Fin 4)
  have hA : c 3 + (pair B (e 1) (e 2) - pair B (e 0) (e 2) + pair B (e 0) (e 1)) =
      deRhamSecRes sX h 2 (H.restrict F ν A g) := by
    change deRhamSecRes sX h 2 (H.restrict F ν A g - cechDiff sX V 2 1 B g) + _ = _
    rw [map_sub, pair_diff]
    exact sub_add_cancel _ _
  have hA' : c 3 + (pair B (e 1) (e 2) - pair B (e 0) (e 2) + pair B (e 0) (e 1)) =
      deRhamSecRes sX (opensInter_le_awFront V (q₁ := 2) (q₂ := 1) α) 2
        (H.restrict F ν A (α ∘ awFront 2 1)) :=
    hA.trans (deRhamSecRes_cech_congr sX V (H.restrict F ν A)
      (by funext i; fin_cases i <;> rfl) h _)
  refine (congrArg (fun x ↦ deRhamWedge K (Sec sX P) 2 2 x (pair Z (e 2) (e 3))) hA').trans ?_
  unfold restrict cechCupTerm
  rw [show (-1 : ℤ)^(2 * 2) = 1 by decide, one_zsmul, wedge_res,
    deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  refine congrArg (deRhamWedge K (Sec sX P) 2 2 _) ?_
  unfold pair
  rw [deRhamSecRes_comp_apply]
  exact deRhamSecRes_cech_congr sX U.open_ H.z (by funext i; fin_cases i <;> rfl) _ _

/-- On the ordered three opens within one chart the primitive is the
two-equation symbol wedged with the hyperplane logarithm. -/
theorem primitive_symbol (i : Fin U.m) {P : X.Opens} (h : P ≤ opensInter V (idx i))
    (a : P ≤ F.domain (ν.index i) 0) (b : P ≤ F.domain (ν.index i) 1)
    (d : P ≤ U.open_ i ⊓ H.Hc) :
    deRhamSecRes sX h 4 (H.primitive F ν (idx i)) =
      deRhamWedge K _ 2 2 (F.edge a b) (deRhamSecRes sX d 2 (H.log i)) := by
  let e (j : Fin 3) := h.trans (opensInter_le V (idx i) j)
  have hlog {j : Fin U.m} (hji : j = i) (hd : P ≤ U.open_ j ⊓ H.Hc) :
      deRhamSecRes sX hd 2 (H.log j) = deRhamSecRes sX d 2 (H.log i) := by
    subst j
    rfl
  have ht (h' : P ≤ H.Hc) :
      deRhamSecRes sX d 2 (H.log i) = deRhamSecRes sX
        (le_inf ((e 2).trans (H.opens_le F ν _)) h') 2 (H.log (chart (idx i 2))) := by
    exact (hlog (chart_idx _ _) _).symm
  have hm : pair Z (e 1) (e 2) = 0 := by
    rw [H.pair_log F ν _ _ (d.trans inf_le_right), hlog (chart_idx _ _), hlog (chart_idx _ _),
      sub_self]
  have a0 : (choice (idx (U := U) i 0)).val < 2 := by simp
  have a1 : (choice (idx (U := U) i 1)).val < 2 := by simp
  have a2 : ¬ (choice (idx (U := U) i 2)).val < 2 := by simp
  have h01 : pair B (e 0) (e 1) = F.edge a b := by
    unfold pair
    rw [H.edge_res F ν _ _ a0 a1]
    simp
  have he (j : Fin 3) (hj : (choice (idx (U := U) i j)).val < 2) :
      pair B (e j) (e 2) = 0 := by
    unfold pair edge
    erw [dite_eq_left hj, dite_eq_right a2, map_zero]
  have hA : H.restrict F ν A (idx i) = 0 := by
    change deRhamSecRes sX _ 2 (deRhamSecRes sX _ 2
      (F.twoForms (ν.index ∘ chart ∘ idx i))) = 0
    have hc : ν.index ∘ chart ∘ idx i = (fun _ ↦ ν.index i) := by
      funext j
      simp
    rw [deRhamSecRes_cech_congr sX F.V.open_ F.twoForms hc _
      (show U.inter (chart ∘ idx i) ≤ F.V.inter (fun _ ↦ ν.index i) from by
        rw [← hc]; exact ν.inter_le _), F.twoForms_const, map_zero, map_zero]
  have hc : deRhamSecRes sX h 2 (C (idx i)) = -F.edge a b := by
    change deRhamSecRes sX h 2 (H.restrict F ν A (idx i) - cechDiff sX V 2 1 B (idx i)) = _
    rw [hA, map_sub, map_zero, pair_diff, h01, he 0 a0, he 1 a1, sub_zero, zero_add, zero_sub]
  rw [H.primitive_res F ν _ h _ ht, hm, hc, map_zero, map_neg, LinearMap.neg_apply,
    zero_sub, neg_neg]

omit [X.IsSeparated] [CharZero K] [IsLocallyNoetherian X] in
/-- Restriction on four-forms from the refinement to the three opens of each chart. -/
def restrictMap (q : ℕ) : cechObj sX U.open_ 4 q →ₗ[K] cechObj sX V 4 q where
  toFun := H.restrict F ν
  map_add' _ _ := by funext α; exact map_add _ _ _
  map_smul' c x := by funext α; exact map_smul _ c (x (chart ∘ α))

omit [X.IsSeparated] [CharZero K] [IsLocallyNoetherian X] in
theorem restrictMap_diff (q : ℕ) (x : cechObj sX U.open_ 4 q) :
    cechDiff sX V 4 q (H.restrictMap F ν q x) =
      H.restrictMap F ν (q + 1) (cechDiff sX U.open_ 4 q x) := by
  funext α
  change (∑ i : Fin (q + 2), (-1 : ℤ)^i.val • deRhamSecRes sX _ 4 (deRhamSecRes sX _ 4
    (x _))) = deRhamSecRes sX _ 4 (∑ i : Fin (q + 2), (-1 : ℤ)^i.val • deRhamSecRes sX _ 4 (x _))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  rfl

def restriction : KChainMap (cechFormComplex sX U 4) (cechCohomComplex sX V 4) where
  f n := match n with
    | Int.ofNat q => H.restrictMap F ν q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext (H.restrictMap_diff F ν q)
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
      change 0 = H.restrictMap F ν 0 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

local notation "S" => KComplex.fib (H.restriction F ν)
local notation "w" => cechCupTerm sX U 2 2 2 1 A H.z

theorem cup_closed : cechDiff sX U.open_ 4 3 w = 0 := by
  have ha : cechDiff sX U.open_ 2 2 A = 0 := by
    rw [ν.cochainMap_diff, F.twoForms_closed, map_zero]
  rw [cechDiff_cechCupTerm_of_closed_left sX U _ ha H.z, H.hz]
  funext α
  change (-1 : ℤ)^2 • (cechCupTerm sX U 2 2 2 2 A 0 α) = 0
  have hz (β : Fin 3 → Fin U.m) : (0 : cechObj sX U.open_ 2 2) β = 0 := rfl
  simp [cechCupTerm, hz]

/-- The coherent cochain with support on the intersection. -/
def supported : (S).obj 3 := (w, H.primitive F ν)

theorem supported_closed : (S).d 3 (H.supported F ν) = 0 :=
  Prod.ext (H.cup_closed F ν) (sub_eq_zero.mpr (H.primitive_diff F ν).symm)

/-- The normalized supported class on this compatible pair of affine covers. -/
def supportedClass : (S).H 3 := (S).mkH 3 (H.supported F ν) (H.supported_closed F ν)

theorem forget_supportedClass :
    (KComplex.fibProj (H.restriction F ν)).mapH 3 (H.supportedClass F ν) =
      (cechFormComplex sX U 4).mkH 3 w (H.cup_closed F ν) := rfl

end CycleQ2IncidenceSupported.Hyperplane
end

#print axioms CycleQ2IncidenceSupported.Hyperplane.primitive_diff
#print axioms CycleQ2IncidenceSupported.Hyperplane.primitive_symbol
#print axioms CycleQ2IncidenceSupported.Hyperplane.forget_supportedClass

end

section

/-!
## Normalization of the hyperplane cut in local coordinates

In the ordered charts where the first equation, the second equation
and the hyperplane equation are invertible, the complementary primitive
is the parameter form times the ordered threefold logarithmic symbol.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported.Hyperplane

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold)
open CycleQ2HodgeBoundaryPencil (linearOpen)

variable {K : Type} [Field K]

private theorem wedge_symbol {R : Type} [CommRing R] [Algebra K R]
    (f g h : Rˣ) (t : deRhamModule K R 1) :
    deRhamWedge K R 2 2 (regularImmersionTheta (K := K) ![f,g])
      (deRhamWedge K R 1 1 t (regularImmersionTheta (K := K) (fun _ : Fin 1 ↦ h))) =
    deRhamWedge K R 1 3 t (regularImmersionTheta (K := K) ![f,g,h]) := by
  let e := exteriorPower.oneEquiv R (KaehlerDifferential K R)
  obtain ⟨w, rfl⟩ : ∃ w : KaehlerDifferential K R,
      exteriorPower.ιMulti R 1 (fun _ ↦ w) = t :=
    ⟨e t, e.injective (exteriorPower.oneEquiv_ιMulti _)⟩
  apply Subtype.ext
  let L := regularImmersionDLog (K := K) (A := R)
  change ExteriorAlgebra.ιMulti R 2 (fun i ↦ L (![f,g] i)) *
    (ExteriorAlgebra.ιMulti R 1 (fun _ ↦ w) * ExteriorAlgebra.ιMulti R 1 (fun _ ↦ L h)) =
    ExteriorAlgebra.ιMulti R 1 (fun _ ↦ w) *
      ExteriorAlgebra.ιMulti R 3 (fun i ↦ L (![f,g,h] i))
  rw [← mul_assoc, ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm,
    show (-1 : ℤˣ)^(1 * 2) = 1 by decide, one_smul]
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    mul_one, mul_assoc]
  rfl

variable [CharZero K] {X : Scheme.{0}} [X.IsSeparated] [IsLocallyNoetherian X]
  {sX : X ⟶ Spec (CommRingCat.of K)} {φ : CoeffRing →+* K}
  (q : X ⟶ threefold φ) (ω : deRhamSec sX ⊤ 1)
  (U : FinAffineCover X) (A : Fin U.m → Fin 4 → K)
  (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen φ (A i)) (b : Fin 4 → K)
  (F : Atlas sX) (ν : Refinement F.V U)

local notation "H" => ofLinear q ω U A hA b
local notation "G" => atlasGenerators sX F.I F.V F.W F.chart

/-- There is no change of sign when the parameter form passes the two
surface logarithms. The linear ratio is `b / A i`. -/
theorem linear_symbol (i : Fin U.m) {P : X.Opens} (h : P ≤ opensInter ((H).opens F ν) (idx i))
    (a : P ≤ F.domain (ν.index i) 0) (c : P ≤ F.domain (ν.index i) 1)
    (d : P ≤ U.open_ i ⊓ q ⁻¹ᵁ linearOpen φ b) :
    deRhamSecRes sX h 4 ((H).primitive F ν (idx i)) =
      deRhamWedge K _ 1 3 (deRhamSecRes sX (show P ≤ ⊤ from le_top) 1 ω)
        (regularImmersionTheta (K := K)
          ![inverseChoice sX (t := G (ν.index i)) a, inverseChoice sX (t := G (ν.index i)) c,
            transition sX q ((d.trans inf_le_left).trans (hA i)) (d.trans inf_le_right)]) := by
  rw [(H).primitive_symbol F ν i h a c d, F.edge_same]
  exact (congrArg (deRhamWedge K (Sec sX P) 2 2 _)
    (weighted_res q (inf_le_left.trans (hA i)) inf_le_right ω d)).trans
      (wedge_symbol _ _ _ _)

end CycleQ2IncidenceSupported.Hyperplane
end

#print axioms CycleQ2IncidenceSupported.Hyperplane.linear_symbol

end

section

/-!
## The hyperplane cup near an isolated point

Restrict the complement primitive to the three principal opens of
one chart. The ordered tuple determines its coherent class, and the
comparison of triples then gives a weighted representative on any
common affine subdivision.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported.Triple.Labels

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidencePointRefinement (cochainMap cochainMap_diff)

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {m n : ℕ} {O : X.Opens} {W : Fin m → X.Opens} {hW : ∀ i, W i ≤ O}
    {t : Fin 3 → Sec sX O} (ρ : Labels hW t) (ω : deRhamSec sX O 1)

theorem one_res {P : X.Opens} (α : Fin 3 → Fin m) (h : P ≤ opensInter W α)
    (hP : P ≤ O) (x : Fin 3 → (Sec sX P)ˣ)
    (hx : ∀ j, (x j : Sec sX P) = secRes sX hP (t (ρ.index (α j)))) :
    deRhamSecRes sX h 4 (prefixForm ω hW (ρ.symbol 1) α) =
      deRhamWedge K _ 1 3 (deRhamSecRes sX hP 1 ω) (regularImmersionTheta (K := K) x) := by
  have he : (fun j ↦ Units.map (secRes sX h).toMonoidHom (ρ.units α j)) = x := by
    funext j
    apply Units.ext
    change secRes sX h (ρ.units α j : Sec sX _) = _
    rw [units_val, hx]
    exact AlgHom.congr_fun (secRes_comp sX _ _) _
  unfold prefixForm symbol
  rw [map_one, one_smul]
  refine (deRhamMap_wedge (secRes sX h) 1 3 _ _).trans ?_
  rw [deRhamSecRes_comp_apply, regularImmersionTheta_map, he]

theorem one_closed : cechDiff sX W 4 2 (prefixForm ω hW (ρ.symbol 1)) = 0 := by
  funext α
  let P := opensInter W α
  let h := inter_le hW α
  let a := secRes sX h ∘ t
  let x (j : Fin 4) := row (ρ.index (α j)) (ρ.units α j)
  have hx (j : Fin 4) : splits a (x j) := row_splits (ρ.units_val α j)
  let e := deRhamWedge K (Sec sX P) 1 3 (deRhamSecRes sX h 1 ω)
  let v := numerator K a
  have face (i : Fin 4) :
      deRhamSecRes sX (opensInter_le_face W α i) 4
        (prefixForm ω hW (ρ.symbol 1) (α ∘ i.succAbove)) =
        e (vol (x (i.succAbove 0)) (x (i.succAbove 1)) (x (i.succAbove 2)) • v) := by
    refine (ρ.one_res ω (α ∘ i.succAbove) (opensInter_le_face W α i) h
      (ρ.units α ∘ i.succAbove) (fun j ↦ ρ.units_val α _)).trans ?_
    refine congrArg e ?_
    have hm : ![x (i.succAbove 0), x (i.succAbove 1), x (i.succAbove 2)] =
        x ∘ i.succAbove := by funext j; fin_cases j <;> rfl
    rw [vol, hm]
    exact (principal_log K a ((ρ.index ∘ α) ∘ i.succAbove) (ρ.units α ∘ i.succAbove)
      (fun j ↦ ρ.units_val α _)).symm
  change (∑ i : Fin 4, (-1 : ℤ)^i.val • deRhamSecRes sX (opensInter_le_face W α i) 4
    (prefixForm ω hW (ρ.symbol 1) (α ∘ i.succAbove))) = 0
  rw [Fin.sum_univ_four, face 0, face 1, face 2, face 3]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ = 0
  rw [one_zsmul, neg_one_zsmul, one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, ← sub_eq_add_neg,
    ← map_sub, ← map_add, ← map_sub]
  erw [← sub_smul, ← add_smul, ← sub_smul]
  exact (congrArg (fun d : Sec sX P ↦ e (d • v)) (sub_eq_zero.mpr
    (vol_closed (hx 0) (hx 1) (hx 2) (hx 3)))).trans (by rw [zero_smul, map_zero])

theorem one_refine {V : Fin n → X.Opens} {hV : ∀ i, V i ≤ O} (σ : Labels hV t)
    (r : Fin n → Fin m) (hr : ∀ i, V i ≤ W (r i)) (e : ∀ i, ρ.index (r i) = σ.index i) :
    cochainMap sX W V r hr 4 2 (prefixForm ω hW (ρ.symbol 1)) = prefixForm ω hV (σ.symbol 1) := by
  funext α
  change deRhamSecRes sX (CycleQ2IncidencePointRefinement.inter_le W V r hr α) 4
    (prefixForm ω hW (ρ.symbol 1) (r ∘ α)) = _
  rw [ρ.one_res ω _ _ (inter_le hV α) (σ.units α)
    (by intro j; rw [units_val, Function.comp_apply, e])]
  unfold prefixForm symbol
  rw [map_one, one_smul]

end CycleQ2IncidenceSupported.Triple.Labels
end

end
