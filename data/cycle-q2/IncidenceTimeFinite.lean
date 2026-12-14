import Proposal.IncidenceLaurentSpecialization
import Proposal.IncidenceTimePencil

section

/-!
# Clearing poles on the two charts of a time pencil

The intersection of the two affine opens is the principal open of
the polynomial coordinate on either chart. Clearing denominators on
differential forms therefore uses powers of `T` on one chart and powers
of `T⁻¹` on the other, independently of the ring of coefficients.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTimeFinite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open HodgeComputer.CechDeRham.IntegralTrace
open CycleQ2IncidenceBoundaryProjection CycleQ2LaurentProjectiveLine CycleQ2ProjectiveLineStructure
open CycleQ2AffineResidueEvaluation (specBase sectionEquiv)
open scoped TensorProduct Polynomial LaurentPolynomial

variable {k B K : Type} [Field k] [CommRing B] [Algebra k B] [CommRing K]

private theorem zero_range :
    (zeroMap k).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : k[X]) := by
  apply SetLike.ext'
  exact PrimeSpectrum.localization_away_comap_range k[T;T⁻¹] (Polynomial.X : k[X])

private theorem infty_range :
    (infinityMap k).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : k[X]) := by
  exact (Scheme.Hom.opensRange_comp_of_isIso (inversion k) (zeroMap k)).trans zero_range

private theorem coordinate_open
    (j : affineLine k ⟶ line k) [IsOpenImmersion j] (hj : j ≫ structureMap k = affineStructure k)
    (g : torus k ⟶ affineLine k) [IsOpenImmersion g] (hg : g ≫ j = chartTorus k)
    (hr : g.opensRange = PrimeSpectrum.basicOpen (Polynomial.X : k[X])) :
    (line k).basicOpen (secToΓ (structureMap k) j.opensRange
      (chartEquiv j hj _ rfl Polynomial.X)) = openZero k ⊓ openInfinity k := by
  let a := secToΓ (structureMap k) j.opensRange (chartEquiv j hj _ rfl Polynomial.X)
  have he : ⊤ ≤ j ⁻¹ᵁ j.opensRange := fun x _ ↦ ⟨x, rfl⟩
  have hp : j.appLE j.opensRange ⊤ he a =
      (Scheme.ΓSpecIso (CommRingCat.of k[X])).inv (Polynomial.X : k[X]) := by
    have h := j.image_top_eq_opensRange
    let q := AlgEquiv.ofBijective (secPullback hj he)
      (KunnethPullbackAux.bijective_appLE_of_eq j h he)
    exact q.apply_symm_apply (sectionEquiv k k[X] Polynomial.X)
  have heq : j ⁻¹ᵁ (line k).basicOpen a = g.opensRange := by
    rw [hr, ← basicOpen_eq_of_affine (R := CommRingCat.of k[X]), ← hp,
      Scheme.basicOpen_appLE, top_inf_eq]
  have hc : (g ≫ j).opensRange = (chartTorus k).opensRange := by congr 1
  rw [overlap, ← hc, Scheme.Hom.opensRange_comp, ← heq, Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact (inf_eq_right.mpr ((line k).basicOpen_le a)).symm

private theorem basic_pull {X Y : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
    {sY : Y ⟶ Spec (CommRingCat.of k)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {V : Y.Opens} (t : Sec sY V) :
    X.basicOpen (secToΓ sX _ (secPullback hf (le_refl (f ⁻¹ᵁ V)) t)) =
      f ⁻¹ᵁ Y.basicOpen (secToΓ sY V t) :=
  (Scheme.basicOpen_appLE f _ _ _ t).trans
    (inf_eq_right.mpr (f.preimage_mono (Y.basicOpen_le _)))

variable (sB : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of k)) (hB : sB = specBase k B)
    {X : Scheme.{0}} (π : X ⟶ pullback sB (structureMap k))

local notation "sπ" => π ≫ pullback.fst sB (structureMap k) ≫ sB

private theorem pencil_open
    (j : affineLine k ⟶ line k) [IsOpenImmersion j] (hj : j ≫ structureMap k = affineStructure k)
    (g : torus k ⟶ affineLine k) [IsOpenImmersion g] (hg : g ≫ j = chartTorus k)
    (hr : g.opensRange = PrimeSpectrum.basicOpen (Polynomial.X : k[X])) :
    X.basicOpen (secToΓ (sπ) _ (polynomialHom sB hB π (sX := sπ) rfl j hj Polynomial.X)) =
      U₀ sB π ⊓ Uinf sB π := by
  rw [← LaurentTensor.poly_one_tmul_X k B, polynomialHom_tensor, rectangle_tmul,
    map_one, map_one, one_mul, basic_pull, basic_pull, coordinate_open j hj g hg hr]
  rfl

variable (sK : X ⟶ Spec (CommRingCat.of K)) {n : ℕ}

omit [Algebra k B] in
private theorem clear_basic {U V : X.Opens} (hU : IsAffineOpen U) (h : V ≤ U)
    (a : Sec (sπ) U) (ha : X.basicOpen (secToΓ (sπ) U a) = V)
    (θ : deRhamSec sK V n) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ η : deRhamSec sK U n,
      (show Sec sK V from (secRes (sπ) h a) ^ m) • θ = deRhamSecRes sK h n η := by
  let b : Sec sK U := a
  obtain ⟨m₀, η, hη⟩ := deRhamSec_eq_basicOpen_surj sK hU b ha.symm h n θ
  refine ⟨m₀, ?_⟩
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨b ^ d • η, ?_⟩
  change (secRes sK h b) ^ (m₀ + d) • θ = deRhamMap (secRes sK h) n (b ^ d • η)
  rw [add_comm, pow_add, mul_smul, hη, deRhamMap_smul, map_pow]

variable [IsFinite π]

/-- Clearing the pole at zero by a power of the Laurent parameter. -/
theorem zero_clear_all (θ : deRhamSec sK (U₀ sB π ⊓ Uinf sB π) n) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ η : deRhamSec sK (U₀ sB π) n,
      (show Sec sK (U₀ sB π ⊓ Uinf sB π) from
        overlapHom sB hB π (sX := sπ) rfl (LaurentPolynomial.T m)) • θ =
        deRhamSecRes sK inf_le_left n η := by
  obtain ⟨m₀, h⟩ := clear_basic sB π sK (affine_zero sB π) inf_le_left
    (zeroHom sB hB π (sX := sπ) rfl Polynomial.X)
    (pencil_open sB hB π (chartZero k) (chartZero_over k) (zeroMap k) (torus_zero k) zero_range) θ
  refine ⟨m₀, ?_⟩
  intro m hm
  obtain ⟨η, hη⟩ := h m hm
  refine ⟨η, ?_⟩
  have hX : toLaurentAlgHom k B Polynomial.X = LaurentPolynomial.T 1 := Polynomial.toLaurent_X
  rw [zero_res, hX, ← map_pow, LaurentPolynomial.T_pow, mul_one] at hη
  exact hη

/-- Clearing the pole at infinity by a power of the inverse parameter. -/
theorem infty_clear_all (θ : deRhamSec sK (U₀ sB π ⊓ Uinf sB π) n) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ η : deRhamSec sK (Uinf sB π) n,
      (show Sec sK (U₀ sB π ⊓ Uinf sB π) from
        overlapHom sB hB π (sX := sπ) rfl (LaurentPolynomial.T (-(m : ℤ)))) • θ =
        deRhamSecRes sK inf_le_right n η := by
  obtain ⟨m₀, h⟩ := clear_basic sB π sK (affine_infty sB π) inf_le_right
    (inftyHom sB hB π (sX := sπ) rfl Polynomial.X)
    (pencil_open sB hB π (chartInfinity k) (chartInfinity_over k) (infinityMap k)
      (torus_infinity k) infty_range) θ
  refine ⟨m₀, ?_⟩
  intro m hm
  obtain ⟨η, hη⟩ := h m hm
  refine ⟨η, ?_⟩
  rw [infty_res, toLaurentInvAlgHom_X, ← map_pow, LaurentPolynomial.T_pow, mul_neg_one] at hη
  exact hη

theorem zero_clear (θ : deRhamSec sK (U₀ sB π ⊓ Uinf sB π) n) :
    ∃ (m : ℕ) (η : deRhamSec sK (U₀ sB π) n),
      (show Sec sK (U₀ sB π ⊓ Uinf sB π) from
        overlapHom sB hB π (sX := sπ) rfl (LaurentPolynomial.T m)) • θ =
        deRhamSecRes sK inf_le_left n η := by
  obtain ⟨m, h⟩ := zero_clear_all sB hB π sK θ
  exact ⟨m, h m le_rfl⟩

theorem infty_clear (θ : deRhamSec sK (U₀ sB π ⊓ Uinf sB π) n) :
    ∃ (m : ℕ) (η : deRhamSec sK (Uinf sB π) n),
      (show Sec sK (U₀ sB π ⊓ Uinf sB π) from
        overlapHom sB hB π (sX := sπ) rfl (LaurentPolynomial.T (-(m : ℤ)))) • θ =
        deRhamSecRes sK inf_le_right n η := by
  obtain ⟨m, h⟩ := infty_clear_all sB hB π sK θ
  exact ⟨m, h m le_rfl⟩

end CycleQ2IncidenceTimeFinite
end

#print axioms CycleQ2IncidenceTimeFinite.zero_clear
#print axioms CycleQ2IncidenceTimeFinite.infty_clear

end

section

/-!
## Coherent cohomology from the two pencil charts

On the two-open cover a one-cocycle is determined by its ordered
overlap component. The resulting surjection onto the time-linear
cohomology kills sections from either chart. Refinements transport
these statements to the given affine cover of the incidence family.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceTimeFinite

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedTimeCohomology (timeScalar timeComplex forgetTime)
open CycleQ2IncidenceTimeTrace (overlapRow overlapRow_closed)

variable {K B : Type} [CommRing K] [CommRing B] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) (p : X ⟶ Spec (CommRingCat.of B))
    (U : Fin 2 → X.Opens) (n : ℕ)

private theorem pair_le {W : X.Opens} {i j : Fin 2} (hi : W ≤ U i) (hj : W ≤ U j) :
    W ≤ opensInter U ![i, j] := le_iInf fun k ↦ by fin_cases k; exact hi; exact hj

private def atPair (z : cechObj s U n 1) {W : X.Opens} {i j : Fin 2}
    (hi : W ≤ U i) (hj : W ≤ U j) : deRhamSec s W n :=
  deRhamSecRes s (pair_le U hi hj) n (z ![i, j])

private theorem atPair_res (z : cechObj s U n 1) {W : X.Opens} (α : Fin 2 → Fin 2)
    (h : W ≤ opensInter U α) :
    deRhamSecRes s h n (z α) =
      atPair s U n z (h.trans (opensInter_le U α 0)) (h.trans (opensInter_le U α 1)) := by
  obtain ⟨i, j, rfl⟩ : ∃ i j, α = ![i, j] := ⟨α 0, α 1, by funext k; fin_cases k <;> rfl⟩
  rfl

private theorem atPair_add (z : cechObj s U n 1) (hz : cechDiff s U n 1 z = 0)
    {W : X.Opens} {i j k : Fin 2} (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    atPair s U n z hi hj + atPair s U n z hj hk = atPair s U n z hi hk := by
  let α : Fin 3 → Fin 2 := ![i, j, k]
  have h : W ≤ opensInter U α := le_iInf fun a ↦ by
    fin_cases a
    · exact hi
    · exact hj
    · exact hk
  have e := congrArg (deRhamSecRes s h n) (congrFun hz α)
  change deRhamSecRes s h n (∑ a : Fin 3, (-1 : ℤ)^a.val • deRhamSecRes s
    (opensInter_le_face U α a) n (z (α ∘ a.succAbove))) = deRhamSecRes s h n 0 at e
  rw [map_sum, Fin.sum_univ_three, map_zero] at e
  simp only [map_zsmul, deRhamSecRes_comp_apply] at e
  simp only [atPair_res] at e
  change (1 : ℤ) • atPair s U n z hj hk + (-1 : ℤ) • atPair s U n z hi hk +
    (1 : ℤ) • atPair s U n z hi hj = 0 at e
  rw [one_zsmul, neg_one_zsmul, one_zsmul, add_comm, ← add_assoc,
    ← sub_eq_add_neg, sub_eq_zero] at e
  exact e

private def eval : (timeComplex s p U n).cycles 1 →+ deRhamSec s (U 0 ⊓ U 1) n where
  toFun z := atPair s U n z.val inf_le_left inf_le_right
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

private theorem eval_injective : Function.Injective (eval s p U n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  let c : cechObj s U n 1 := z.val
  have hc : cechDiff s U n 1 c = 0 := z.property
  have diag {W : X.Opens} {i : Fin 2} (hi : W ≤ U i) : atPair s U n c hi hi = 0 :=
    add_left_cancel ((atPair_add s U n c hc hi hi hi).trans (add_zero _).symm)
  have edge {W : X.Opens} (h : W ≤ U 0) (h' : W ≤ U 1) : atPair s U n c h h' = 0 := by
    have e := congrArg (deRhamSecRes s (le_inf h h') n) hz
    change deRhamSecRes s _ n (deRhamSecRes s _ n (c ![0, 1])) = _ at e
    rw [deRhamSecRes_comp_apply, map_zero] at e
    exact e
  have all {W : X.Opens} {i j : Fin 2} (hi : W ≤ U i) (hj : W ≤ U j) :
      atPair s U n c hi hj = 0 := by
    fin_cases i <;> fin_cases j
    · exact diag hi
    · exact edge hi hj
    · have e := atPair_add s U n c hc hi hj hi
      rw [edge hj hi, add_zero, diag] at e
      exact e
    · exact diag hi
  apply Subtype.ext
  change c = 0
  funext α
  have e := atPair_res s U n c α le_rfl
  rw [deRhamSecRes_id, LinearMap.id_apply, all] at e
  exact e

private theorem eval_surjective : Function.Surjective (eval s p U n) := by
  intro θ
  let V : Bool → X.Opens := fun i ↦ if i then U 1 else U 0
  let σ : Fin 2 → Bool := ![false, true]
  have h : ∀ i, U i ≤ V (σ i) := by intro i; fin_cases i <;> exact le_rfl
  let z := overlapRow (s := s) (n := n) V θ U σ h
  refine ⟨⟨z, overlapRow_closed V θ U σ h⟩, ?_⟩
  have h₀ : U 0 ⊓ U 1 ≤ opensInter U ![0, 1] := pair_le U inf_le_left inf_le_right
  have h₁ : opensInter U ![0, 1] ≤ U 0 ⊓ U 1 :=
    le_inf (opensInter_le U ![0, 1] 0) (opensInter_le U ![0, 1] 1)
  change deRhamSecRes s h₀ n (deRhamSecRes s h₁ n θ) = θ
  rw [deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply]

private def edgeEquiv : (timeComplex s p U n).cycles 1 ≃+ deRhamSec s (U 0 ⊓ U 1) n :=
  AddEquiv.ofBijective (eval s p U n) ⟨eval_injective s p U n, eval_surjective s p U n⟩

private theorem edgeEquiv_smul (b : B) (z : (timeComplex s p U n).cycles 1) :
    edgeEquiv s p U n (b • z) = timeScalar s p (U 0 ⊓ U 1) b • edgeEquiv s p U n z := by
  let h := pair_le U (i := 0) (j := 1) inf_le_left inf_le_right
  let c : cechObj s U n 1 := z.val
  change deRhamSecRes s h n (timeScalar s p (opensInter U ![0, 1]) b • c ![0, 1]) =
    timeScalar s p (U 0 ⊓ U 1) b • deRhamSecRes s h n (c ![0, 1])
  rw [deRhamSecRes_smul, show secRes s h (timeScalar s p _ b) = timeScalar s p _ b
    from (secRes p h).commutes b]

private def edgeMap : deRhamSec s (U 0 ⊓ U 1) n →+ (timeComplex s p U n).H 1 :=
  ((timeComplex s p U n).boundariesInCycles 1).mkQ.toAddMonoidHom.comp
    (edgeEquiv s p U n).symm.toAddMonoidHom

private theorem edgeMap_surjective : Function.Surjective (edgeMap s p U n) :=
  ((timeComplex s p U n).boundariesInCycles 1).mkQ_surjective.comp
    (edgeEquiv s p U n).symm.surjective

private theorem edgeMap_smul (b : B) (x : deRhamSec s (U 0 ⊓ U 1) n) :
    edgeMap s p U n (timeScalar s p (U 0 ⊓ U 1) b • x) = b • edgeMap s p U n x := by
  obtain ⟨z, rfl⟩ := (edgeEquiv s p U n).surjective x
  let q := ((timeComplex s p U n).boundariesInCycles 1).mkQ
  rw [← edgeEquiv_smul]
  change q ((edgeEquiv s p U n).symm _) = b • q ((edgeEquiv s p U n).symm _)
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, map_smul]

private theorem edgeMap_boundary (v : ∀ i, deRhamSec s (U i) n) :
    edgeMap s p U n (deRhamSecRes s inf_le_right n (v 1) -
      deRhamSecRes s inf_le_left n (v 0)) = 0 := by
  let c : cechObj s U n 0 := fun α ↦ deRhamSecRes s (opensInter_le U α 0) n (v (α 0))
  let z : (timeComplex s p U n).cycles 1 :=
    ⟨cechDiff s U n 0 c, LinearMap.congr_fun (cechDiff_comp_cechDiff s U n 0) c⟩
  have he : edgeEquiv s p U n z = deRhamSecRes s inf_le_right n (v 1) -
      deRhamSecRes s inf_le_left n (v 0) := by
    let h := pair_le U (i := 0) (j := 1) inf_le_left inf_le_right
    let α : Fin 2 → Fin 2 := ![0, 1]
    change deRhamSecRes s h n (∑ i : Fin 2, (-1 : ℤ)^i.val • deRhamSecRes s
      (opensInter_le_face U α i) n (c (α ∘ i.succAbove))) = _
    simp only [c, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, map_sub, deRhamSecRes_comp_apply]
    rfl
  rw [← he]
  change ((timeComplex s p U n).boundariesInCycles 1).mkQ ((edgeEquiv s p U n).symm _) = 0
  rw [AddEquiv.symm_apply_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ((timeComplex s p U n).mem_boundaries_succ_iff 0 z.val).mpr ⟨c, rfl⟩

private theorem edgeMap_left (x : deRhamSec s (U 0) n) :
    edgeMap s p U n (deRhamSecRes s inf_le_left n x) = 0 := by
  let v : ∀ i, deRhamSec s (U i) n
    | 0 => x
    | 1 => 0
  have h := edgeMap_boundary s p U n v
  change edgeMap s p U n (deRhamSecRes s inf_le_right n 0 - deRhamSecRes s inf_le_left n x) = 0 at h
  rwa [map_zero, zero_sub, map_neg, neg_eq_zero] at h

private theorem edgeMap_right (x : deRhamSec s (U 1) n) :
    edgeMap s p U n (deRhamSecRes s inf_le_right n x) = 0 := by
  let v : ∀ i, deRhamSec s (U i) n
    | 0 => 0
    | 1 => x
  have h := edgeMap_boundary s p U n v
  change edgeMap s p U n (deRhamSecRes s inf_le_right n x - deRhamSecRes s inf_le_left n 0) = 0 at h
  rwa [map_zero, sub_zero] at h

variable [X.IsSeparated] {A D : FinAffineCover X}

private def refineCycle (r : Refinement A D) :
    (timeComplex s p A.open_ n).cycles 1 →ₗ[B] (timeComplex s p D.open_ n).cycles 1 where
  toFun z :=
    let c : cechObj s A.open_ n 1 := z.val
    ⟨r.cochainMap n 1 c, by
      change cechDiff s D.open_ n 1 (r.cochainMap n 1 c) = 0
      rw [r.cochainMap_diff, show cechDiff s A.open_ n 1 c = 0 from z.property, map_zero]⟩
  map_add' z y := Subtype.ext (map_add (r.cochainMap (sX := s) n 1) z.val y.val)
  map_smul' b z := by
    apply Subtype.ext
    funext α
    let h := r.inter_le α
    let c : cechObj s A.open_ n 1 := z.val
    change deRhamSecRes s h n (timeScalar s p (A.inter (r.index ∘ α)) b • c (r.index ∘ α)) =
      timeScalar s p (D.inter α) b • deRhamSecRes s h n (c (r.index ∘ α))
    rw [deRhamSecRes_smul, show secRes s h (timeScalar s p _ b) = timeScalar s p _ b
      from (secRes p h).commutes b]

private def refineAdd (r : Refinement A D) :
    (timeComplex s p A.open_ n).H 1 ≃+ (timeComplex s p D.open_ n).H 1 :=
  ((forgetTime s p A.open_ n).trans (r.formEquiv s n 1).toAddEquiv).trans
    (forgetTime s p D.open_ n).symm

private theorem refineAdd_mk (r : Refinement A D) (z : (timeComplex s p A.open_ n).cycles 1) :
    refineAdd s p n r (((timeComplex s p A.open_ n).boundariesInCycles 1).mkQ z) =
      ((timeComplex s p D.open_ n).boundariesInCycles 1).mkQ (refineCycle s p n r z) := by
  exact (r.formComplexMap (sX := s) n).mapH_mkH 1 z.val z.property

/-- The coherent comparison is linear in the functions of time. -/
def timeRefinement (r : Refinement A D) :
    (timeComplex s p A.open_ n).H 1 ≃ₗ[B] (timeComplex s p D.open_ n).H 1 where
  __ := refineAdd s p n r
  map_smul' := by
    intro b x
    obtain ⟨z, rfl⟩ := ((timeComplex s p A.open_ n).boundariesInCycles 1).mkQ_surjective x
    let q := ((timeComplex s p A.open_ n).boundariesInCycles 1).mkQ
    change refineAdd s p n r (b • q z) = b • refineAdd s p n r (q z)
    rw [← map_smul, refineAdd_mk, refineAdd_mk, map_smul, map_smul]

/-- Every one-class is represented by an overlap form, and forms from
either pencil chart represent zero. -/
theorem edge_surjection (U₀ Uinf : X.Opens) (h₀ : IsAffineOpen U₀)
    (hi : IsAffineOpen Uinf) (hcov : U₀ ⊔ Uinf = ⊤) (A : FinAffineCover X) (n : ℕ) :
    ∃ f : deRhamSec s (U₀ ⊓ Uinf) n →+ (timeComplex s p A.open_ n).H 1,
      Function.Surjective f ∧
      (∀ b x, f (timeScalar s p (U₀ ⊓ Uinf) b • x) = b • f x) ∧
      (∀ x, f (deRhamSecRes s inf_le_left n x) = 0) ∧
      (∀ x, f (deRhamSecRes s inf_le_right n x) = 0) := by
  let V : Fin 2 → X.Opens := ![U₀, Uinf]
  let P : FinAffineCover X := {
    m := 2
    open_ := V
    isAffine := fun i ↦ by fin_cases i; exact h₀; exact hi
    covers := by
      apply top_unique
      rw [← hcov]
      exact sup_le (le_iSup V 0) (le_iSup V 1) }
  let r : Refinement A (A.interCover P) := ⟨A.interCoverLeft P, A.interCoverLeft_le P⟩
  let r' : Refinement P (A.interCover P) := ⟨A.interCoverRight P, A.interCoverRight_le P⟩
  let e := (timeRefinement s p n r').trans (timeRefinement s p n r).symm
  refine ⟨e.toAddEquiv.toAddMonoidHom.comp (edgeMap s p V n),
    e.surjective.comp (edgeMap_surjective s p V n), ?_, ?_, ?_⟩
  · intro b x
    exact (congrArg e (edgeMap_smul s p V n b x)).trans (map_smul e b _)
  · intro x
    exact (congrArg e (edgeMap_left s p V n x)).trans (map_zero e)
  · intro x
    exact (congrArg e (edgeMap_right s p V n x)).trans (map_zero e)

end CycleQ2IncidenceTimeFinite
end

#print axioms CycleQ2IncidenceTimeFinite.edge_surjection

end

section

/-!
## Finite generation of differential forms over the local time chart

The transitivity sequence for differentials splits the finiteness
argument into the time direction and the affine charts of the family.
Taking exterior powers gives finite generation in all degrees.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTimeFinite

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open scoped KaehlerDifferential

variable {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
  [Module.Finite B Ω[B⁄K]] {X : Scheme.{0}}

private theorem finite_tower (R : Type) [CommRing R] [Algebra K R] [Algebra B R]
    [IsScalarTower K B R] [Algebra.FiniteType B R] :
    Module.Finite R Ω[R⁄K] :=
  Module.Finite.of_exact (KaehlerDifferential.exact_mapBaseChange_map K B R)
    (KaehlerDifferential.map_surjective K B R)

/-- The coefficient-relative forms on an affine open of the time family are finite
over the ring of functions on this open. For an essentially finite type time ring,
`KaehlerDifferential.finite` supplies the differential finiteness assumption. -/
theorem forms_finite (p : X ⟶ Spec (CommRingCat.of B)) [LocallyOfFiniteType p]
    (s : X ⟶ Spec (CommRingCat.of K))
    (hp : p ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = s)
    (U : X.Opens) (hU : IsAffineOpen U) (n : ℕ) :
    Module.Finite (Sec s U) (deRhamSec s U n) := by
  subst s
  let : Algebra K (Sec p U) := Sec.algebra (p ≫ Spec.map (CommRingCat.ofHom (algebraMap K B))) U
  let : IsScalarTower K B (Sec p U) := IsScalarTower.of_algebraMap_eq'
    (CycleQ2RelativeCoefficientQuotient.section_scalars (algebraMap K B) p U)
  let : Algebra.FiniteType B (Sec p U) := by
    change (secStrHom p U).FiniteType
    exact (p.finiteType_appLE (isAffineOpen_top _) hU (le_preimage_top p U)).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of B)).symm.commRingCatIsoToRingEquiv.surjective)
  let : Module.Finite (Sec p U) Ω[Sec p U⁄K] := finite_tower (B := B) (Sec p U)
  exact inferInstanceAs (Module.Finite (Sec p U) (deRhamModule K (Sec p U) n))

end CycleQ2IncidenceTimeFinite
end

#print axioms CycleQ2IncidenceTimeFinite.forms_finite

end

section

/-!
## Finite generation over the time ring by a finite pencil

The two affine charts of the pencil present first cohomology as a quotient
of the forms on their overlap. The latter module is finite over the Laurent
polynomial ring. For each generator, sufficiently positive powers extend to
the zero chart and sufficiently negative powers to the infinity chart.
The finitely many remaining translates span over the time ring.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTimeFinite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open HodgeComputer.CechDeRham.IntegralTrace
open CycleQ2IncidenceBoundaryProjection
open CycleQ2IncidenceTimeTrace (overlap_timeScalar)
open CycleQ2MarkedTimeCohomology (timeScalar timeComplex)
open CycleQ2ProjectiveLineStructure (structureMap)
open CycleQ2AffineResidueEvaluation (specBase)
open scoped LaurentPolynomial Polynomial KaehlerDifferential

variable {B : Type} [CommRing B]

section Algebra
open LaurentPolynomial

local notation "Tm" => LaurentPolynomial.T (R := B)
variable {M H : Type} [AddCommGroup M] [AddCommGroup H] [Module B H]

/-- A quotient of a finite Laurent module is finite over the coefficient ring
if the images of translates of each element vanish at both ends. -/
theorem finite_of_laurent_bounds [Module B[T;T⁻¹] M] [Module.Finite B[T;T⁻¹] M]
    (f : M →+ H) (hs : Function.Surjective f) (hc : ∀ b : B, ∀ x, f (C b • x) = b • f x)
    (hp : ∀ x, ∃ a : ℕ, ∀ n : ℕ, f (Tm ((n : ℤ) + a) • x) = 0)
    (hn : ∀ x, ∃ b : ℕ, ∀ n : ℕ, f (Tm (-(n : ℤ) + -b) • x) = 0) :
    Module.Finite B H := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := B[T;T⁻¹]) (M := M)
  choose a ha using hp
  choose b hb using hn
  let window (x : M) := Finset.Icc (-(b x : ℤ)) (a x : ℤ)
  let W := S.biUnion fun x ↦ (window x).image fun i ↦ f (Tm i • x)
  let N := Submodule.span B (W : Set H)
  have hm (x : M) (hx : x ∈ S) (i : ℤ) : f (Tm i • x) ∈ N := by
    by_cases hu : (a x : ℤ) ≤ i
    · rw [show i = ((i - a x).toNat : ℤ) + a x by omega, ha]
      exact N.zero_mem
    by_cases hl : i ≤ -(b x : ℤ)
    · rw [show i = -((-(b x : ℤ) - i).toNat : ℤ) + -(b x : ℤ) by omega, hb]
      exact N.zero_mem
    apply Submodule.subset_span
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr
      ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩
  have hall (x : M) (hx : x ∈ Submodule.span B[T;T⁻¹] (S : Set M)) :
      ∀ p : B[T;T⁻¹], f (p • x) ∈ N := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro p
      induction p using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
        rw [add_smul, map_add]
        exact N.add_mem hp hq
      | C_mul_T i c =>
        rw [mul_smul, hc]
        exact N.smul_mem c (hm y hy i)
    | zero =>
      intro p
      rw [smul_zero, map_zero]
      exact N.zero_mem
    | add x y _ _ hx hy =>
      intro p
      rw [smul_add, map_add]
      exact N.add_mem (hx p) (hy p)
    | smul r x _ hx =>
      intro p
      rw [← mul_smul]
      exact hx _
  refine ⟨W, top_unique ?_⟩
  intro y _
  obtain ⟨x, rfl⟩ := hs y
  simpa only [one_smul] using hall x (by rw [hS]; trivial) 1

end Algebra

variable {k K : Type} [Field k] [CommRing K] [Algebra k B] [Algebra K B]
    [Module.Finite B Ω[B⁄K]] {X : Scheme.{0}} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K)) (p : X ⟶ Spec (CommRingCat.of B))
    [LocallyOfFiniteType p] (hp : p ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = s)
    (A : FinAffineCover X) (n : ℕ)

local notation "sB" => specBase k B

variable (π : X ⟶ pullback (specBase k B) (structureMap k)) [IsFinite π]
    (hπ : π ≫ pullback.fst (specBase k B) (structureMap k) = p)

local notation "U" => U₀ (sB) π ⊓ Uinf (sB) π
local notation "sπ" => π ≫ pullback.fst (sB) (structureMap k) ≫ (sB)
local notation "φ" => overlapHom (sB) rfl π (sX := sπ) rfl

include hp hπ in
/-- A finite pencil makes the coherent first cohomology of every differential
row finite over the time ring, on any finite affine cover. -/
theorem time_finite : Module.Finite B ((timeComplex s p A.open_ n).H 1) := by
  obtain ⟨f, hs, hc, h₀, hi⟩ := edge_surjection s p _ _ (affine_zero (sB) π)
    (affine_infty (sB) π) (cover_eq (sB) π) A n
  let : Algebra B[T;T⁻¹] (Sec s (U)) := overlapAlgebra (sB) rfl π (sX := sπ) rfl
  let : Module B[T;T⁻¹] (deRhamSec s (U) n) :=
    Module.compHom _ (algebraMap B[T;T⁻¹] (Sec s (U)))
  have ht : IsScalarTower B[T;T⁻¹] (Sec s (U)) (deRhamSec s (U) n) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hR : Module.Finite B[T;T⁻¹] (Sec s (U)) := overlap_finite (sB) rfl π (sX := sπ) rfl
  have hM := forms_finite p s hp (U) (affine_overlap (sB) π) n
  have : Module.Finite B[T;T⁻¹] (deRhamSec s (U) n) :=
    @Module.Finite.trans _ _ _ _ _ _ _ _ _ ht hR hM
  refine finite_of_laurent_bounds f hs ?_ ?_ ?_
  · intro b θ
    have e : (show Sec s (U) from (φ) (LaurentPolynomial.C b)) = timeScalar s p (U) b := by
      rw [← hπ]
      exact overlap_timeScalar (sB) rfl π (sX := sπ) rfl b
    exact (congrArg (fun c : Sec s (U) ↦ f (c • θ)) e).trans (hc b θ)
  · intro θ
    obtain ⟨a, ha⟩ := zero_clear_all (sB) rfl π s θ
    refine ⟨a, fun m ↦ ?_⟩
    obtain ⟨η, hη⟩ := ha (m + a) (Nat.le_add_left _ _)
    rw [Nat.cast_add] at hη
    exact (congrArg f hη).trans (h₀ η)
  · intro θ
    obtain ⟨a, ha⟩ := infty_clear_all (sB) rfl π s θ
    refine ⟨a, fun m ↦ ?_⟩
    obtain ⟨η, hη⟩ := ha (m + a) (Nat.le_add_left _ _)
    rw [Nat.cast_add, neg_add] at hη
    exact (congrArg f hη).trans (hi η)

end CycleQ2IncidenceTimeFinite
end

#print axioms CycleQ2IncidenceTimeFinite.time_finite

end

section

/-!
## The coherent row over the marked local time ring

The gradient cover computes the row for the actual family, while a
finite pencil gives the bound on the number of time generators. The
time direction of relative differentials is cyclic on the stalk.
-/

set_option autoImplicit false

namespace CycleQ2IncidenceTimeTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceTimeCurve (SexticRing)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceRelativeSpread (Time)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2ProjectiveLineStructure (structureMap)
open CycleQ2IncidenceTimeFinite (time_finite)
open scoped KaehlerDifferential

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

theorem coherentRow_finite {B : Type} [CommRing B] [IsLocalRing B] [Algebra ℂ B]
    (a : Spec (CommRingCat.of B) ⟶ Time toRaw V) (v : B →+* DualNumber ℂ)
    (hv : Spec.map (CommRingCat.ofHom v) ≫ a = tangent V hV)
    (hΩ : letI := (rawTime V a).toAlgebra; Module.Finite B Ω[B⁄SexticRing])
    (π : family t V a ⟶ pullback (specBase ℂ B) (structureMap ℂ)) [hfin : IsFinite π]
    (hπ : π ≫ pullback.fst _ _ = overTime t V a) :
    Module.Finite B ((coherentRow t V a).H 1) := by
  let : Algebra SexticRing B := (rawTime V a).toAlgebra
  have : Module.Finite B Ω[B⁄SexticRing] := hΩ
  have := family_separated t V a
  have := overTime_proper t V a
  let A : FinAffineCover (family t V a) :=
    ⟨16, grad t V a, grad_affine t V a, grad_cover t V hV a v hv⟩
  exact time_finite (overCoefficients t V a) (overTime t V a) (rawTime_over t V a) A 2 π hπ

/-- Finite generation on a chart with its given ring of functions. -/
abbrev FiniteCoherentRow {B : Type} [CommRing B] (a : Spec (CommRingCat.of B) ⟶ Time toRaw V) :=
  Module.Finite B ((coherentRow t V a).H 1)

variable (x : Time toRaw V)
private abbrev stalkRing : Type := (Time toRaw V).presheaf.stalk x
local notation "Rₓ" => stalkRing V x
local notation "aₓ" => Scheme.fromSpecStalk (Time toRaw V) x

theorem coherentRow_stalk_finite [alg : Algebra ℂ (Rₓ)] (v : (Rₓ) →+* DualNumber ℂ)
    (hv : Spec.map (CommRingCat.ofHom v) ≫ (aₓ) = tangent V hV)
    (π : family (B := Rₓ) t V (aₓ) ⟶ pullback (specBase ℂ (Rₓ)) (structureMap ℂ)) [hfin : IsFinite π]
    (hπ : π ≫ pullback.fst _ _ = overTime (B := Rₓ) t V (aₓ)) :
    FiniteCoherentRow (B := Rₓ) t V (aₓ) := by
  have hr : IsLocalRing (Rₓ) := inferInstanceAs (IsLocalRing ((Time toRaw V).presheaf.stalk x))
  exact @coherentRow_finite t V hV (Rₓ) _ hr alg (aₓ) v hv (rawTime_finite V x) π hfin hπ

end CycleQ2IncidenceTimeTrace

#print axioms CycleQ2IncidenceTimeTrace.coherentRow_stalk_finite

end
