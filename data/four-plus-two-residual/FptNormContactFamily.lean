import Proposal.FptNormContactSeed
import HodgeComputer.Constructions.DoubleOctic.Slice
import HodgeComputer.Constructions.DoubleOctic.Differential
import HodgeComputer.Constructions.DoubleOctic.Seed
import HodgeComputer.Constructions.DoubleOctic.Bezout
import HodgeComputer.Constructions.KoszulTrace.GradedNonexact

/-!
# One-dimensional norm-contact fiber and separated determinant

Slices 6 of the 7 vertical directions of the 51-parameter norm-contact
presentation `H = Q₁³ + Q₂ g₂ + A² - B²` over the 44-parameter space of
`σ`-even sextics, producing a transcendence-degree-one extension `L / K`
over the 50-parameter base `NCBase = Sextic ⊕ Fin 6` together with:
- a `K`-derivation `d : Derivation K L L`,
- a `Bezout K (A + B) Q₂` denominator relation, and
- a `K`-linear functional `m : L →ₗ[K] K` killing `d` whose projection
  `P₀ = evalU0 (project m (jac₆ Y₆).det)` is `(12, 1)`-homogeneous and
  lies outside the spatial Jacobian ideal `gradient H`.
-/

set_option autoImplicit false

namespace FptNormContactFamily

open MvPolynomial Module LinearMap
  DoubleOctic.Grading DoubleOctic.Labels DoubleOctic.Rank DoubleOctic.Directions
  DoubleOctic.Euler DoubleOctic.Separation DoubleOctic.Projection DoubleOctic.Homotopy
  DoubleOctic.Specializes DoubleOctic.Slice DoubleOctic.Differential DoubleOctic.Seed
  DoubleOctic.SeedRelation DoubleOctic.Bezout DoubleOctic.Parameters
  KoszulTrace.KoszulMatrix KoszulTrace.GradedChart KoszulTrace.GradedNonexact
  FptSexticNormal FptNormContactData FptNormContactSeed

noncomputable section

/-- The 50-coordinate base `Sextic ⊕ Fin 6`. -/
abbrev NCBase := Sextic ⊕ Fin 6

theorem count_ncBase : Fintype.card NCBase = 50 := by
  rw [Fintype.card_sum, count_sextic, Fintype.card_fin]

section Slice

variable {L : Type*} [Field L]

def ncTotal (P : Fin 5 → Poly L) (j : Fin 6 → NCAxis) (v : NCAxis → L) : NCBase → L :=
  Sum.elim (ncTangent P v) (fun i => v (j i))

theorem ncSlice (P : Fin 5 → Poly L) (hP : Function.Surjective (ncTangent P))
    (hmot : ∃ z ∈ LinearMap.ker (ncTangent P), z ∉ boundarySubspace P) :
    ∃ (j : Fin 6 → NCAxis) (z : NCAxis → L),
      Function.Surjective (ncTotal P j) ∧ ncTotal P j z = 0 ∧
      ¬ Boundary5 P (forms ncCol z) := by
  have hs : finrank L (LinearMap.ker (ncTangent P)) = 7 := by
    have hd := finrank_range_add_finrank_ker (ncTangent P)
    rw [range_eq_top.mpr hP, finrank_top, finrank_pi, count_sextic, finrank_pi, count_ncAxis] at hd
    omega
  obtain ⟨j, e, he⟩ := coordinates _ hs
  obtain ⟨i, hi⟩ := choose_axis e hmot
  refine ⟨j ∘ i.succAbove, (e (Pi.single i 1)).val, ?_, ?_,
    fun h => hi (mem_boundarySubspace _ h)⟩
  · intro w
    obtain ⟨v, hv⟩ := hP (fun k => w (.inl k))
    let p := fun k => w (.inr k) - v (j (i.succAbove k))
    let u : Fin 7 → L := i.insertNth (α := fun _ => L) 0 p
    refine ⟨v + (e u).val, funext fun k => ?_⟩
    cases k with
    | inl k =>
      change ncTangent P (v + (e u).val) k = _
      rw [map_add, mem_ker.mp (e u).property, add_zero, hv]
    | inr k =>
      change v (j (i.succAbove k)) + (e u).val (j (i.succAbove k)) = _
      rw [he, show u (i.succAbove k) = p k from Fin.insertNth_apply_succAbove ..]
      exact add_sub_cancel _ _
  · funext k
    cases k with
    | inl k => exact congrFun (mem_ker.mp (e (Pi.single i 1)).property) k
    | inr k =>
      change (e (Pi.single i 1)).val (j (i.succAbove k)) = 0
      rw [he, Pi.single_eq_of_ne (i.succAbove_ne k)]

end Slice

section Family

variable {K L : Type*} [Field K] [Field L]

/-- Universal `σ`-even sextic centered at `fermat6`, parameterized by `NCBase`. -/
def ncFamily (x : NCBase → K) : Poly K :=
  fermat6 K + assemble sextic (fun i => x (.inl i))

theorem pure_ncFamily (x : NCBase → K) : Pure sextic (ncFamily x) :=
  pure_fermat6.add (pure_assemble _)

theorem ncFamily_map (i : K →+* L) (x : NCBase → K) :
    MvPolynomial.map i (ncFamily x) = ncFamily (i ∘ x) := by
  simp [ncFamily, fermat6_map, assemble, map_monomial]

theorem ncFamily_at_zero [CharZero K] {x : NCBase → K} (hx : AlgebraicIndependent ℚ x) :
    (Test.atPoint hx 0).Poly (ncFamily x) (fermat6 ℚ) := by
  let t := Test.atPoint hx 0
  have hf := t.poly_fixed (fermat6 ℚ)
  rw [fermat6_map] at hf
  have ha : t.Poly (assemble sextic (fun a => x (.inl a))) (assemble sextic (0 : Sextic → ℚ)) :=
    t.poly_sum (Finset.univ : Finset Sextic) fun a =>
      t.poly_monomial a.val (Test.variable_at hx 0 (.inl a))
  rw [map_zero] at ha
  simpa only [ncFamily, add_zero] using t.poly_add hf ha

/-- Map from 51 presentation parameters to the 50-coordinate sliced base. -/
def ncBaseOf (x : NCAxis → L) (j : Fin 6 → NCAxis) : NCBase → L :=
  Sum.elim (coefficients sextic (ncH (forms ncCol x) - fermat6 L)) (x ∘ j)

theorem ncEquation (x : NCAxis → L) (j : Fin 6 → NCAxis) :
    ncFamily (ncBaseOf x j) = ncH (forms ncCol x) := by
  change fermat6 L + assemble sextic (coefficients sextic (ncH (forms ncCol x) - fermat6 L)) = _
  have h := assemble_coeff (((ncForms_shape x).ncH_pure).sub pure_fermat6)
  exact (congrArg (fermat6 L + ·) h).trans (add_sub_cancel _ _)

private theorem vertical_coeff (d : Derivation ℤ L L) (p : Poly L) (a : Exp) :
    d (p.coeff a) = (vertical d p).coeff a := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [vertical_monomial]
    by_cases h : m = a <;> simp [coeff_monomial, h]
  | add p q hp hq =>
    rw [map_add]
    change d (p.coeff a + q.coeff a) = (vertical d p).coeff a + (vertical d q).coeff a
    rw [map_add, hp, hq]

private theorem vertical_ncForms (d : Derivation ℤ L L) (x : NCAxis → L) :
    (fun i => vertical d (forms ncCol x i)) = forms ncCol (d ∘ x) := by
  funext i
  simp [forms, assemble, map_sum, vertical_monomial]

theorem ncBase_deriv [CharZero L] (x : NCAxis → L) (j : Fin 6 → NCAxis)
    (d : Derivation ℤ L L) (k : NCBase) :
    d (ncBaseOf x j k) = ncTotal (forms ncCol x) j (d ∘ x) k := by
  cases k with
  | inr i => rfl
  | inl a =>
    have hf : vertical d (fermat6 L) = 0 := by
      rw [← fermat6_map (algebraMap ℚ L)]
      exact vertical_map_zero d (rat_zero d) _
    change d ((ncH (forms ncCol x) - fermat6 L).coeff a.val) =
      (ncLinearization (forms ncCol x) (forms ncCol (d ∘ x))).coeff a.val
    rw [vertical_coeff, map_sub, hf, sub_zero, ← ncLinearization_deriv, vertical_ncForms]

/-- A point of the 1-dimensional norm-contact fiber with its vertical derivation. -/
structure NCFiber (L : Type*) [Field L] [CharZero L] where
  x : NCAxis → L
  hx : AlgebraicIndependent ℚ x
  j : Fin 6 → NCAxis
  base : AlgebraicIndependent ℚ (ncBaseOf x j)
  d : Derivation ℤ L L
  fixed : ∀ i, d (ncBaseOf x j i) = 0
  motion : ¬ Boundary5 (forms ncCol x) (fun i => vertical d (forms ncCol x i))

theorem ncFiber {L : Type*} [Field L] [CharZero L]
    [Algebra (MvPolynomial NCAxis ℚ) L] [IsFractionRing (MvPolynomial NCAxis ℚ) L] :
    Nonempty (NCFiber L) := by
  let x : NCAxis → L := variableAt L
  have hx : AlgebraicIndependent ℚ x := free
  obtain ⟨j, z, hs, hz, hb⟩ := ncSlice _ (generic_onto hx) (generic_motion hx)
  have he (v : NCAxis → L) : along v ∘ x = v := funext (along_X v)
  refine ⟨x, hx, j, ?_, along z, ?_, ?_⟩
  · apply DoubleOctic.Differential.independent
    intro w
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨along v, fun k => by rw [ncBase_deriv, he]⟩
  · intro i
    rw [ncBase_deriv, he, hz]; rfl
  · rw [vertical_ncForms, he]
    exact hb

end Family

section Separated

/-- The universal sextic over the 50-parameter rational function field `K`. -/
def univSextic (K : Type) [Field K] [Algebra (MvPolynomial NCBase ℚ) K] : Poly K :=
  ncFamily (variableAt K)

theorem pure_univSextic (K : Type) [Field K] [Algebra (MvPolynomial NCBase ℚ) K] :
    Pure sextic (univSextic K) :=
  pure_ncFamily _

private theorem over_base50 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L]
    (hk : Algebra.trdeg ℚ K = 50) (hl : Algebra.trdeg ℚ L = 51) :
    Algebra.trdeg K L ≤ 1 := by
  have h := trdeg_add_eq ℚ K (A := L)
  rw [hk, hl] at h
  by_contra! hn
  have he : (50 : Cardinal) + 2 ≤ 51 :=
    (add_le_add le_rfl (Cardinal.two_le_iff_one_lt.mpr hn)).trans_eq h
  have hn' : ¬ (50 : Cardinal) + 2 ≤ 51 := by
    exact_mod_cast (by decide : ¬ (50 : ℕ) + 2 ≤ 51)
  exact hn' he

private theorem evalU0_project {K L : Type*} [Field K] [Field L] [Algebra K L]
    (m : L →ₗ[K] K) (p : Poly5 L) :
    evalU0 K (project m p) = project m (evalU0 L p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial a c =>
    rw [project_monomial]
    by_cases h4 : a (Fin.last 4) = 0
    · have ha : (monomial a (1 : L) : Poly5 L) =
          embed4 L (monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 4 => a i.castSucc)) 1) := by
        rw [monomial_eq, monomial_eq, map_one, one_mul, map_one, one_mul, map_finsuppProd]
        rw [Finsupp.prod_fintype _ _ (fun _ => by simp),
            Finsupp.prod_fintype _ _ (fun _ => by simp)]
        rw [Fin.prod_univ_castSucc, h4, pow_zero, mul_one]
        apply Finset.prod_congr rfl
        intro i _
        simp [embed4_X]
      have haK : (monomial a (1 : K) : Poly5 K) =
          embed4 K (monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 4 => a i.castSucc)) 1) := by
        rw [monomial_eq, monomial_eq, map_one, one_mul, map_one, one_mul, map_finsuppProd]
        rw [Finsupp.prod_fintype _ _ (fun _ => by simp),
            Finsupp.prod_fintype _ _ (fun _ => by simp)]
        rw [Fin.prod_univ_castSucc, h4, pow_zero, mul_one]
        apply Finset.prod_congr rfl
        intro i _
        simp [embed4_X]
      have hmL : monomial a c = C c * monomial a 1 := by rw [C_mul_monomial, mul_one]
      have hmK : monomial a (m c) = C (m c) * monomial a 1 := by rw [C_mul_monomial, mul_one]
      rw [hmL, hmK, ha, haK, map_mul, map_mul, evalU0_embed4, evalU0_embed4,
        show evalU0 L (C c) = C c from by simp [evalU0],
        show evalU0 K (C (m c)) = C (m c) from by simp [evalU0],
        C_mul_monomial, mul_one, C_mul_monomial, mul_one, project_monomial]
    · have hpos : 0 < a (Fin.last 4) := Nat.pos_of_ne_zero h4
      have hzeroL : evalU0 L (monomial a c) = 0 := by
        rw [monomial_eq, map_mul, map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ => by simp),
          Fin.prod_univ_castSucc, map_pow, evalU0_X_last, zero_pow (Nat.ne_of_gt hpos), mul_zero,
          mul_zero]
      have hzeroK : evalU0 K (monomial a (m c)) = 0 := by
        rw [monomial_eq, map_mul, map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ => by simp),
          Fin.prod_univ_castSucc, map_pow, evalU0_X_last, zero_pow (Nat.ne_of_gt hpos), mul_zero,
          mul_zero]
      rw [hzeroL, hzeroK, map_zero]

/-- Complete separated norm-contact presentation over the 50-parameter rational field `K`. -/
structure SeparatedPresentation (K : Type) [Field K] [Algebra (MvPolynomial NCBase ℚ) K] where
  L : Type
  instField : Field L
  instCharZero : CharZero L
  instAlg : Algebra K L
  d : Derivation K L L
  P : Fin 5 → Poly L
  m : L →ₗ[K] K
  shape : NCShape P
  equation : ncH P = MvPolynomial.map (algebraMap K L) (univSextic K)
  bezout : DoubleOctic.SeedRelation.Bezout K (P 3 + P 4) (P 1)
  kills : ∀ x, m (d x) = 0
  pureP0 : Pure (12, 1) (evalU0 K (project m (jac (six (d.restrictScalars ℤ)) (ncY6 P)).det))
  nonIdeal : evalU0 K (project m (jac (six (d.restrictScalars ℤ)) (ncY6 P)).det) ∉
    gradient (univSextic K)

attribute [instance] SeparatedPresentation.instField SeparatedPresentation.instCharZero
  SeparatedPresentation.instAlg

private theorem separated_of_fiber
    (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra (MvPolynomial NCBase ℚ) K] [IsFractionRing (MvPolynomial NCBase ℚ) K]
    [Algebra K L] [Algebra.EssFiniteType K L]
    (htr : Algebra.trdeg K L ≤ 1) (u : NCFiber L)
    (he : ∀ p : MvPolynomial NCBase ℚ,
      algebraMap K L (algebraMap (MvPolynomial NCBase ℚ) K p) = aeval (ncBaseOf u.x u.j) p) :
    Nonempty (SeparatedPresentation K) := by
  have hvar : algebraMap K L ∘ (variableAt K : NCBase → K) = ncBaseOf u.x u.j :=
    funext fun k => (he (X k)).trans (aeval_X _ _)
  have hf : MvPolynomial.map (algebraMap K L) (univSextic K) = ncFamily (ncBaseOf u.x u.j) := by
    rw [univSextic, ncFamily_map, hvar]
  let P := forms ncCol u.x
  have hPeq : ncH P = MvPolynomial.map (algebraMap K L) (univSextic K) := by
    rw [hf, ncEquation]
  let dK : Derivation K L L := relative u.d (fixed u.d u.fixed he)
  have hv : vertical (dK.restrictScalars ℤ) (ncH P) = 0 := by
    rw [hPeq]
    exact vertical_map_zero _ (fun x => dK.map_algebraMap x) (univSextic K)
  have hregL : DoubleOctic.Presentation.RegularGradient (ncH P) := by
    rw [hPeq, hf]
    exact regular6 (Test.atPoint u.base 0) (ncFamily_at_zero u.base) (pure_ncFamily _)
  have hradK : (gradient (univSextic K)).radical =
      RingHom.ker (zeroEval K (Fin 4)).toRingHom :=
    radical6 (Test.atPoint free 0) (ncFamily_at_zero free) (pure_univSextic K)
  have hrad5 : (coverIdeal (univSextic K)).radical =
      RingHom.ker (zeroEval K (Fin 5)).toRingHom :=
    coverIdeal_radical (univSextic K) hradK
  have hsurvZ5 : (jac (five (dK.restrictScalars ℤ)) (Z5 P)).det ∉ gradient (ncH P) :=
    survives_Z5 (ncForms_shape u.x) (dK.restrictScalars ℤ) hv hregL u.motion
  have hsurv6 : (jac (six (dK.restrictScalars ℤ)) (ncY6 P)).det ∉
      Ideal.map (MvPolynomial.map (algebraMap K L)) (coverIdeal (univSextic K)) := by
    rw [map_coverIdeal, mem_coverIdeal_iff, ← hPeq, evalU0_jac6_det]
    intro hmem
    have hinv := (gradient (ncH P)).mul_mem_left (C ((-3 : L)⁻¹)) hmem
    rw [← smul_eq_C_mul, smul_smul, inv_mul_cancel₀ (by norm_num : (-3 : L) ≠ 0), one_smul] at hinv
    exact hsurvZ5 hinv
  have hq : qform (ncY6 P) = MvPolynomial.map (algebraMap K L) (cubicCover (univSextic K)) := by
    rw [qform_ncY6, hPeq, cubicCover, cubicCover, map_add, map_pow, map_X, map_embed4]
  obtain ⟨m, hm, hsep⟩ := separate6 htr dK (cubicCover (univSextic K)) (coverIdeal (univSextic K))
    hrad5 (partialD_cubicCover_mem (univSextic K)) (ncY6 P) hq hsurv6
  have hnonI : evalU0 K (project m (jac (six (dK.restrictScalars ℤ)) (ncY6 P)).det) ∉
      gradient (univSextic K) := by
    rwa [← mem_coverIdeal_iff]
  have hpure : Pure (12, 1) (evalU0 K (project m (jac (six (dK.restrictScalars ℤ)) (ncY6 P)).det)) := by
    rw [evalU0_project, evalU0_jac6_det]
    have hp : Pure (12, 1) ((jac (five (dK.restrictScalars ℤ)) (Z5 P)).det) :=
      (ncForms_shape u.x).z5_shape.det_pure (dK.restrictScalars ℤ)
    exact (hp.smul (-3 : L)).project m
  have hcop := generic_coprime u.hx
  exact ⟨{
    L := L
    instField := inferInstance
    instCharZero := inferInstance
    instAlg := inferInstance
    d := dK
    P := P
    m := m
    shape := ncForms_shape u.x
    equation := hPeq
    bezout := DoubleOctic.Bezout.bezout htr hcop.1 hcop.2
    kills := hm
    pureP0 := hpure
    nonIdeal := hnonI
  }⟩

/-- Existence of a separated norm-contact presentation over `K = Frac(ℚ[NCBase])`. -/
theorem exists_separated_presentation
    (K : Type) [Field K] [CharZero K]
    [Algebra (MvPolynomial NCBase ℚ) K] [IsFractionRing (MvPolynomial NCBase ℚ) K] :
    Nonempty (SeparatedPresentation K) := by
  let L := FractionRing (MvPolynomial NCAxis ℚ)
  obtain ⟨u⟩ := ncFiber (L := L)
  have ht := algebraicIndependent_iff_injective_aeval.mp u.base
  let i : K →ₐ[ℚ] L := IsFractionRing.liftAlgHom ht
  let : Algebra K L := i.toRingHom.toAlgebra
  have he (p : MvPolynomial NCBase ℚ) :
      algebraMap K L (algebraMap (MvPolynomial NCBase ℚ) K p) = aeval (ncBaseOf u.x u.j) p :=
    IsFractionRing.lift_algebraMap ht p
  have : Algebra.EssFiniteType ℚ L := finite_type NCAxis
  have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp ℚ K L
  have hk : Algebra.trdeg ℚ K = 50 := by rw [dimension NCBase, count_ncBase]; norm_num
  have hl : Algebra.trdeg ℚ L = 51 := by rw [dimension NCAxis, count_ncAxis]; norm_num
  exact separated_of_fiber K L (over_base50 hk hl) u he

end Separated

end

end FptNormContactFamily
