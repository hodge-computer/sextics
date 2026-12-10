import Proposal.QcrGysinBTStdData

/-!
# The standard projective torus and its Laurent residue
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrHypersurfaceResidue QcrGysinBTStdResidue QcrGysinBTStdData

namespace QcrGysinBTStdSeal

universe w

private theorem clear_coefficients {K : Type*} [CommRing K]
    {A B C : Type w} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (f : A →ₐ[K] B) (g : B →ₐ[K] C) (φ : A →ₐ[K] C) (hcomp : g.comp f = φ)
    (p : ℕ) (ell : deRhamModule K C p →ₗ[C] C) (t a : A) (n : ℕ)
    (ω : deRhamModule K B p) (v : deRhamModule K A p)
    (hv : f t ^ n • ω = deRhamMap f p (a • v)) :
    φ t ^ n * ell (deRhamMap g p ω) = φ a * ell (deRhamMap φ p v) := by
  have h := congrArg (fun ξ ↦ ell (deRhamMap g p ξ)) hv
  rw [deRhamMap_smul, map_smul, map_pow] at h
  have ht : g (f t) = φ t := AlgHom.congr_fun hcomp t
  rw [ht] at h
  have hm := LinearMap.congr_fun (deRhamMap_comp g f p) (a • v)
  rw [hcomp] at hm
  change deRhamMap φ p (a • v) = deRhamMap g p (deRhamMap f p (a • v)) at hm
  rw [← hm, deRhamMap_smul, map_smul] at h
  simpa only [smul_eq_mul] using h

private def exponentInclusion : (Fin 5 →₀ ℕ) →+ LaurentExponent where
  toFun d i := d i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- Inclusion of polynomial functions in the five-variable Laurent ring. -/
def polynomialToLaurent : MvPolynomial (Fin 5) GenericField →ₐ[GenericField] LaurentRing where
  toRingHom := AddMonoidAlgebra.mapDomainRingHom GenericField exponentInclusion
  commutes' c := by
    change AddMonoidAlgebra.mapDomain exponentInclusion (AddMonoidAlgebra.single 0 c) = _
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
    rfl

theorem polynomialToLaurent_monomial (d : Fin 5 →₀ ℕ) (c : GenericField) :
    polynomialToLaurent (MvPolynomial.monomial d c) =
      AddMonoidAlgebra.single (fun i ↦ (d i : ℤ)) c :=
  AddMonoidAlgebra.mapDomain_single

theorem polynomialToLaurent_injective : Function.Injective polynomialToLaurent := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro a b h
  ext i
  exact Int.ofNat_inj.mp (congrFun h i)

private def allOnes : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)

private def polynomialDenominator : MvPolynomial (Fin 5) GenericField :=
  MvPolynomial.monomial allOnes 1

private theorem polynomialToLaurent_denominator :
    polynomialToLaurent polynomialDenominator = AddMonoidAlgebra.single (fun _ ↦ 1) 1 :=
  polynomialToLaurent_monomial _ _

private theorem clear_monomial (m : LaurentExponent) :
    ∃ n a, polynomialToLaurent polynomialDenominator ^ n *
      AddMonoidAlgebra.single m (1 : GenericField) = polynomialToLaurent a := by
  let n := ∑ i : Fin 5, (m i).natAbs
  have hn (i : Fin 5) : 0 ≤ (n : ℤ) + m i := by
    have h := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 5))) ↦
      Nat.zero_le (m k).natAbs) (Finset.mem_univ i)
    have h' : -(m i) ≤ ((m i).natAbs : ℤ) := by
      simpa only [Int.natCast_natAbs] using neg_le_abs (m i)
    dsimp only [n]
    omega
  refine ⟨n, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm (fun i ↦ ((n : ℤ) + m i).toNat)) 1, ?_⟩
  rw [polynomialToLaurent_denominator, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, polynomialToLaurent_monomial, one_pow, one_mul]
  congr 1
  ext i
  simp [Int.toNat_of_nonneg (hn i)]

private theorem polynomialToLaurent_isAlgLocAway :
    IsAlgLocAway polynomialToLaurent polynomialDenominator := by
  refine ⟨?_, ?_, ?_⟩
  · rw [polynomialToLaurent_denominator]
    exact (monomialUnit (fun _ ↦ 1)).isUnit
  · intro f
    induction f using AddMonoidAlgebra.induction_on with
    | of m => exact clear_monomial m
    | add f g hf hg =>
      obtain ⟨n, a, ha⟩ := hf
      obtain ⟨k, b, hb⟩ := hg
      refine ⟨n + k, polynomialDenominator ^ k * a + polynomialDenominator ^ n * b, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add, mul_add]
      calc
        _ = polynomialToLaurent polynomialDenominator ^ k *
              (polynomialToLaurent polynomialDenominator ^ n * f) +
            polynomialToLaurent polynomialDenominator ^ n *
              (polynomialToLaurent polynomialDenominator ^ k * g) := by ring
        _ = _ := by rw [ha, hb]
    | smul c f hf =>
      obtain ⟨n, a, ha⟩ := hf
      exact ⟨n, c • a, by rw [mul_smul_comm, ha, map_smul]⟩
  · intro a b h
    exact ⟨0, by simpa using polynomialToLaurent_injective h⟩

private theorem isAlgLocAway_chart_mul {q : ℕ}
    {f a x : MvPolynomial (Fin 6) GenericField}
    (hf : f ∈ ProjGrad GenericField 5 1) (ha : a ∈ ProjGrad GenericField 5 (q • 1))
    (hx : x = f * a) :
    IsAlgLocAway (projAwayMapAlg (projZeroEquiv GenericField 5) ha hx)
      (ProjSecAway.mk (projZeroEquiv GenericField 5) hf q a ha) := by
  subst x
  exact isAlgLocAway_projAway_mul (projZeroEquiv GenericField 5) hf ha

private theorem tail_mem {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    simplexTailProd GenericField 5 α ∈ ProjGrad GenericField 5 (q • 1) := by
  simpa using simplexTailProd_mem GenericField 5 α

/-- The affine chart at the first vertex maps to its standard-cover intersection. -/
def chartToIntersection {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    MvPolynomial (Fin 5) GenericField →ₐ[GenericField] Sec sP5 (stdCover.inter α) :=
  (intersectionSectionEquiv α).toAlgHom.comp
    ((projAwayMapAlg (projZeroEquiv GenericField 5) (tail_mem α)
      (simplexProd_eq_head_mul_tail GenericField 5 α)).comp
      (projAwayEquivPoly GenericField 5 (α 0)).symm.toAlgHom)

theorem chartToIntersection_isAlgLocAway {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    IsAlgLocAway (chartToIntersection α)
      (dehomogPoly GenericField 5 (α 0) (simplexTailProd GenericField 5 α)) := by
  have h := isAlgLocAway_of_equiv (f₂ := chartToIntersection α)
    (projAwayEquivPoly GenericField 5 (α 0))
    (intersectionSectionEquiv α) (fun a ↦ by simp [chartToIntersection])
    (isAlgLocAway_chart_mul (mem_ProjGrad_X GenericField 5 (α 0)) (tail_mem α)
      (simplexProd_eq_head_mul_tail GenericField 5 α))
  simpa only [projAwayEquivPoly_mk] using h

theorem intersectionToLaurent_chart_X {q : ℕ} (α : Fin (q + 1) → Fin 6) (k : Fin 5) :
    intersectionToLaurent α (chartToIntersection α (MvPolynomial.X k)) =
      ((homogeneousCoordinate ((α 0).succAbove k) * (homogeneousCoordinate (α 0))⁻¹ :
        LaurentRingˣ) : LaurentRing) := by
  have hX : (projAwayEquivPoly GenericField 5 (α 0)).symm (MvPolynomial.X k) =
      ProjSecAway.mk (projZeroEquiv GenericField 5) (mem_ProjGrad_X GenericField 5 (α 0)) 1
        (MvPolynomial.X ((α 0).succAbove k))
        (by simpa using mem_ProjGrad_X GenericField 5 ((α 0).succAbove k)) := by
    apply (projAwayEquivPoly GenericField 5 (α 0)).injective
    rw [AlgEquiv.apply_symm_apply, projAwayEquivPoly_mk, dehomogPoly_X_succAbove]
  simp only [chartToIntersection, intersectionToLaurent, AlgHom.comp_apply,
    AlgEquiv.symm_apply_apply, AlgEquiv.coe_toAlgHom, hX]
  change localizedEvaluation α (HomogeneousLocalization.val
    (projAwayMapAlg (projZeroEquiv GenericField 5) (tail_mem α)
      (simplexProd_eq_head_mul_tail GenericField 5 α) _)) = _
  rw [val_projAwayMapAlg]
  change IsLocalization.Away.lift (simplexProd GenericField 5 α)
    (homogeneousEvaluation_simplexProd_isUnit α) _ = _
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pow_one]
  rw [simplexProd_eq_head_mul_tail, map_mul, map_mul]
  simp only [homogeneousEvaluation, MvPolynomial.aeval_X, Units.val_mul]
  have h := (homogeneousCoordinate (α 0)).val_inv
  linear_combination
    -(homogeneousCoordinate ((α 0).succAbove k) : LaurentRing) *
      (MvPolynomial.aeval (fun i ↦ (homogeneousCoordinate i : LaurentRing))
        (simplexTailProd GenericField 5 α)) * h

@[simp]
theorem polynomialToLaurent_X (i : Fin 5) :
    polynomialToLaurent (MvPolynomial.X i) = AddMonoidAlgebra.single (Pi.single i 1) 1 := by
  rw [MvPolynomial.X, polynomialToLaurent_monomial]
  congr 1
  ext j
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem intersectionToLaurent_chart_zero {q : ℕ} (α : Fin (q + 1) → Fin 6)
    (hα : α 0 = 0) :
    (intersectionToLaurent α).comp (chartToIntersection α) = polynomialToLaurent := by
  apply MvPolynomial.algHom_ext
  intro k
  simpa [hα, homogeneousCoordinate, monomialUnit] using intersectionToLaurent_chart_X α k

private theorem polynomialDenominator_eq_prod :
    polynomialDenominator = ∏ i : Fin 5, MvPolynomial.X i := by
  rw [polynomialDenominator, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [allOnes]

private theorem full_chart_denominator :
    dehomogPoly GenericField 5 (stdFullIndex 0)
      (simplexTailProd GenericField 5 stdFullIndex) = polynomialDenominator := by
  rw [polynomialDenominator_eq_prod]
  change dehomogPoly GenericField 5 0 (∏ i : Fin 5, MvPolynomial.X i.succ) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact dehomogPoly_X_succAbove GenericField 5 0 i

private theorem bijective_of_localizations
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra GenericField A] [Algebra GenericField B] [Algebra GenericField C]
    (f : A →ₐ[GenericField] B) (p : A →ₐ[GenericField] C)
    (g : B →ₐ[GenericField] C) (t : A)
    (hf : IsAlgLocAway f t) (hp : IsAlgLocAway p t)
    (hinj : Function.Injective p) (hcomm : ∀ a, g (f a) = p a) :
    Function.Bijective g := by
  constructor
  · apply (injective_iff_map_eq_zero g).mpr
    intro b hb
    obtain ⟨n, a, ha⟩ := hf.surj b
    have hpa : p a = 0 := by
      rw [← hcomm, ← ha, map_mul, hb, mul_zero]
    have ha0 : a = 0 := hinj (hpa.trans (map_zero p).symm)
    apply (hf.map_unit.pow n).mul_left_cancel
    rw [ha, ha0, map_zero, mul_zero]
  · intro c
    obtain ⟨n, a, ha⟩ := hp.surj c
    obtain ⟨u, hu⟩ := hf.map_unit
    refine ⟨(↑u⁻¹ : B) ^ n * f a, ?_⟩
    apply (hp.map_unit.pow n).mul_left_cancel
    calc
      p t ^ n * g ((↑u⁻¹ : B) ^ n * f a) =
          g ((u : B) ^ n * ((↑u⁻¹ : B) ^ n * f a)) := by
            simp only [map_mul, map_pow, hu, hcomm]
      _ = g (f a) := by simp [← mul_assoc, ← mul_pow]
      _ = p a := hcomm a
      _ = p t ^ n * c := ha.symm

/-- The six-fold intersection has exactly the frozen Laurent section ring. -/
def stdFullSectionEquiv : Sec sP5 (stdCover.inter stdFullIndex)
    ≃ₐ[GenericField] LaurentRing :=
  AlgEquiv.ofBijective (intersectionToLaurent stdFullIndex)
    (bijective_of_localizations (chartToIntersection stdFullIndex) polynomialToLaurent
      (intersectionToLaurent stdFullIndex) polynomialDenominator
      (full_chart_denominator ▸ chartToIntersection_isAlgLocAway stdFullIndex)
      polynomialToLaurent_isAlgLocAway polynomialToLaurent_injective
      (AlgHom.congr_fun (intersectionToLaurent_chart_zero stdFullIndex rfl)))

@[simp]
theorem stdFullSectionEquiv_toAlgHom :
    stdFullSectionEquiv.toAlgHom = intersectionToLaurent stdFullIndex := rfl

private def stdFullSectionInverse : LaurentRing →ₐ[GenericField] Sec sP5 (stdCover.inter stdFullIndex) :=
  stdFullSectionEquiv.symm.toAlgHom

private theorem stdFullSection_comp_inverse :
    (intersectionToLaurent stdFullIndex).comp stdFullSectionInverse = AlgHom.id GenericField LaurentRing :=
  stdFullSectionEquiv.comp_symm

section NormalizedCocycle

attribute [local irreducible] Sec.commRing Sec.algebra

/-- The actual top form corresponding to the residue-one Laurent form. -/
def normalizedStdForm : deRhamSec sP5 (stdCover.inter stdFullIndex) 5 :=
  deRhamMap stdFullSectionInverse 5 normalizedLaurentForm

theorem normalizedStdForm_residue :
    laurentResidue (K := GenericField) (stdExpansion normalizedStdForm) = 1 := by
  change laurentFormResidue (deRhamMap (intersectionToLaurent stdFullIndex) 5
    (deRhamMap stdFullSectionInverse 5 normalizedLaurentForm)) = 1
  have h := LinearMap.congr_fun
    (deRhamMap_comp (intersectionToLaurent stdFullIndex) stdFullSectionInverse 5)
    normalizedLaurentForm
  rw [stdFullSection_comp_inverse, deRhamMap_id] at h
  exact (congrArg laurentFormResidue h.symm).trans normalizedLaurentForm_residue

theorem normalizedStdForm_closed :
    deRhamDiff GenericField _ 5 normalizedStdForm = 0 := by
  have : Subsingleton (deRhamModule GenericField LaurentRing 6) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt coordinateDifferential
      coordinateDifferential_span 6 (by simp)
  exact (deRhamMap_diff stdFullSectionInverse 5 normalizedLaurentForm).symm.trans
    ((congrArg (deRhamMap stdFullSectionInverse 6)
      (Subsingleton.elim (deRhamDiff GenericField LaurentRing 5 normalizedLaurentForm) 0)).trans
      (map_zero _))

section AlternatingTop

universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
variable (sX : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (α₀ : Fin 6 → Fin m)
variable (ω : deRhamSec sX (opensInter V α₀) 5)

private def orderedTopCochain : cechObj sX V 5 5 :=
  fun α ↦ if h : α = α₀ then
    h.symm ▸ ((Nat.factorial 6 : K) • ω) else 0

private def alternatingTop : cechAltSubmodule sX V 5 5 :=
  ⟨cechAltProj sX V 5 5 (orderedTopCochain sX V α₀ ω),
    cechAltProj_isAlt sX V 5 5 (orderedTopCochain sX V α₀ ω)⟩

omit [CharZero K] in
private theorem orderedTopCochain_self :
    orderedTopCochain sX V α₀ ω α₀ = (Nat.factorial 6 : K) • ω :=
  dite_eq_left rfl

private theorem alternatingTop_eval (hinj : Function.Injective α₀) : (alternatingTop sX V α₀ ω).val α₀ = ω := by
  change ((Nat.factorial 6 : K)⁻¹) •
    (∑ σ : Equiv.Perm (Fin 6), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α₀ σ).symm) 5
        (orderedTopCochain sX V α₀ ω (α₀ ∘ σ))) = ω
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 6))]
  · simp only [map_one, Units.val_one, one_zsmul]
    have h := deRhamSecRes_cech_congr sX V (orderedTopCochain sX V α₀ ω)
      (show α₀ ∘ (1 : Equiv.Perm (Fin 6)) = α₀ from rfl)
      (le_of_eq (opensInter_comp_perm V α₀ 1).symm) (le_refl _)
    rw [h, deRhamSecRes_id, LinearMap.id_apply, orderedTopCochain_self,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 6)), one_smul]
  · intro σ _ hσ
    have hne : α₀ ∘ σ ≠ α₀ := by
      intro h
      apply hσ
      exact Equiv.ext (fun i ↦ hinj (congrFun h i))
    simp only [orderedTopCochain, dite_eq_right hne, map_zero, smul_zero]
  · simp

omit [CharZero K] in
private theorem orderedTopCochain_closed
    (hω : deRhamDiff K _ 5 ω = 0) (α : Fin 6 → Fin m) :
    deRhamDiff K _ 5 (orderedTopCochain sX V α₀ ω α) = 0 := by
  unfold orderedTopCochain
  split_ifs with h
  · subst α
    exact (map_smul (deRhamDiff K _ 5) _ ω).trans (by rw [hω, smul_zero])
  · exact map_zero _

private theorem alternatingTop_closed (hω : deRhamDiff K _ 5 ω = 0) (α : Fin 6 → Fin m) :
    deRhamDiff K _ 5 ((alternatingTop sX V α₀ ω).val α) = 0 := by
  change deRhamDiff K _ 5
    (cechAltProj sX V 5 5 (orderedTopCochain sX V α₀ ω) α) = 0
  rw [cechAltProj_comm_deRhamDiff]
  have hz : (fun γ ↦ deRhamDiff K _ 5 (orderedTopCochain sX V α₀ ω γ)) =
      (0 : cechObj sX V 6 5) := funext (orderedTopCochain_closed sX V α₀ ω hω)
  rw [hz]
  exact congrFun (map_zero (cechAltProj sX V 6 5)) α

private def alternatingTotal (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (η : deRhamSec sX (U.inter α) 5) : (cechAltComplex sX U).obj 10 :=
  (cechAltBicomplex sX U).totSingle rfl (alternatingTop sX U.open_ α η)

private theorem alternatingTotal_closed (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (η : deRhamSec sX (U.inter α) 5) (hη : deRhamDiff K _ 5 η = 0) (hU : U.m ≤ 6) :
    (cechAltComplex sX U).d 10 (alternatingTotal sX U α η) = 0 := by
  apply (cechAltBicomplex sX U).totSingle_closed rfl (alternatingTop sX U.open_ α η)
  · exact Subtype.ext (funext (alternatingTop_closed sX U.open_ α η hη))
  · exact (cechAltSubmodule_subsingleton_of_ge sX U.open_ 5 6 hU).elim _ _

private theorem alternatingTotal_eval (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (η : deRhamSec sX (U.inter α) 5) (hα : Function.Injective α) :
    altComponent sX U 5 5 α (alternatingTotal sX U α η) = η :=
  alternatingTop_eval sX U.open_ α η hα

end AlternatingTop

/-- Antisymmetrize the ordered residue-one volume form. -/
def normalizedAltTop : cechAltSubmodule sP5 stdCover.open_ 5 5 :=
  alternatingTop sP5 stdCover.open_ stdFullIndex normalizedStdForm

/-- The normalized alternating total cocycle, concentrated in bidegree `(5,5)`. -/
def normalizedStdCocycle : stdAltComplex.obj 10 :=
  alternatingTotal sP5 stdCover stdFullIndex normalizedStdForm

theorem normalizedStdCocycle_closed : stdAltComplex.d 10 normalizedStdCocycle = 0 :=
  alternatingTotal_closed sP5 stdCover stdFullIndex normalizedStdForm normalizedStdForm_closed le_rfl

theorem normalizedStdCocycle_residue :
    laurentResidue (K := GenericField)
      (stdExpansion (stdTopComponent normalizedStdCocycle)) = 1 :=
  (congrArg (fun η ↦ laurentResidue (K := GenericField) (stdExpansion η))
    (alternatingTotal_eval sP5 stdCover stdFullIndex normalizedStdForm (fun _ _ h ↦ h))).trans
      normalizedStdForm_residue

end NormalizedCocycle

@[simp]
private theorem localizedEvaluation_algebraMap {q : ℕ} (α : Fin (q + 1) → Fin 6)
    (a : MvPolynomial (Fin 6) GenericField) :
    localizedEvaluation α (algebraMap _ _ a) = homogeneousEvaluation a :=
  IsLocalization.Away.lift_eq (simplexProd GenericField 5 α)
    (homogeneousEvaluation_simplexProd_isUnit α) a

private theorem localizedEvaluation_fraction {q : ℕ} (α : Fin (q + 1) → Fin 6)
    (n : ℕ) (a : MvPolynomial (Fin 6) GenericField) :
    localizedEvaluation α
      (Localization.mk a ⟨simplexProd GenericField 5 α ^ n, ⟨n, rfl⟩⟩) *
      homogeneousEvaluation (simplexProd GenericField 5 α) ^ n = homogeneousEvaluation a := by
  have h : (Localization.mk a ⟨simplexProd GenericField 5 α ^ n, ⟨n, rfl⟩⟩ :
      Localization.Away (simplexProd GenericField 5 α)) *
      algebraMap _ _ (simplexProd GenericField 5 α ^ n) = algebraMap _ _ a := by
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  have h' := congrArg (localizedEvaluation α) h
  rw [map_mul, localizedEvaluation_algebraMap α _, localizedEvaluation_algebraMap α _,
    map_pow] at h'
  exact h'

private theorem homogeneousAwayEvaluation_awayMap {q r d : ℕ}
    (α : Fin (q + 1) → Fin 6) (β : Fin (r + 1) → Fin 6)
    {g : MvPolynomial (Fin 6) GenericField} (hg : g ∈ ProjGrad GenericField 5 d)
    (hx : simplexProd GenericField 5 α = simplexProd GenericField 5 β * g)
    (z : ProjSecAway (projZeroEquiv GenericField 5) (simplexProd GenericField 5 β)) :
    homogeneousAwayEvaluation α (projAwayMapAlg (projZeroEquiv GenericField 5) hg hx z) =
      homogeneousAwayEvaluation β z := by
  obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (ProjGrad GenericField 5)
    (simplexProd_mem GenericField 5 β)
  apply ((homogeneousEvaluation_simplexProd_isUnit α).pow n).mul_right_cancel
  change localizedEvaluation α (HomogeneousLocalization.val
    (projAwayMapAlg (projZeroEquiv GenericField 5) hg hx
      (ProjSecAway.mk (projZeroEquiv GenericField 5) (simplexProd_mem GenericField 5 β)
        n a ha))) * _ = _
  rw [val_projAwayMapAlg, localizedEvaluation_fraction]
  change homogeneousEvaluation (a * g ^ n) =
    localizedEvaluation β (HomogeneousLocalization.Away.mk (ProjGrad GenericField 5)
      (simplexProd_mem GenericField 5 β) n a ha).val *
        homogeneousEvaluation (simplexProd GenericField 5 α) ^ n
  rw [HomogeneousLocalization.Away.val_mk, hx, map_mul, map_mul, map_pow, mul_pow,
    ← mul_assoc, localizedEvaluation_fraction]

private theorem secEquivOfEq_secRes
    {Y : Scheme} (sY : Y ⟶ Spec (CommRingCat.of GenericField))
    {U₁ U₂ U₃ U₄ : Y.Opens} (h12 : U₂ ≤ U₁) (h24 : U₂ = U₄) (h13 : U₁ = U₃)
    (h34 : U₄ ≤ U₃) (x : Sec sY U₁) :
    secEquivOfEq sY h24 (secRes sY h12 x) = secRes sY h34 (secEquivOfEq sY h13 x) := by
  change (Y.presheaf.map (homOfLE h12).op ≫
    Y.presheaf.map (eqToIso h24.symm).op.hom).hom x =
      (Y.presheaf.map (eqToIso h13.symm).op.hom ≫
        Y.presheaf.map (homOfLE h34).op).hom x
  have h : Y.presheaf.map (homOfLE h12).op ≫
      Y.presheaf.map (eqToIso h24.symm).op.hom =
      Y.presheaf.map (eqToIso h13.symm).op.hom ≫
        Y.presheaf.map (homOfLE h34).op := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg Y.presheaf.map (Subsingleton.elim _ _)
  exact congrArg (fun φ ↦ φ.hom x) h

/-- Laurent evaluation commutes with restriction from every omitted-chart face. -/
theorem intersectionToLaurent_face (j : Fin 6)
    (x : Sec sP5 (stdCover.inter (stdFullIndex ∘ j.succAbove))) :
    intersectionToLaurent stdFullIndex
      (secRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j) x) =
        intersectionToLaurent (stdFullIndex ∘ j.succAbove) x := by
  let β := stdFullIndex ∘ j.succAbove
  have hx : simplexProd GenericField 5 stdFullIndex =
      simplexProd GenericField 5 β * MvPolynomial.X j :=
    (simplexProd_face_dvd GenericField 5 stdFullIndex j).trans (mul_comm _ _)
  have hle : projOpenH GenericField 5 (simplexProd GenericField 5 stdFullIndex) ≤
      projOpenH GenericField 5 (simplexProd GenericField 5 β) := by
    exact (projStdCover_inter_eq_basicOpen GenericField 5 stdFullIndex).symm.le.trans
      ((opensInter_le_face stdCover.open_ stdFullIndex j).trans
        (projStdCover_inter_eq_basicOpen GenericField 5 β).le)
  obtain ⟨z, rfl⟩ := (intersectionSectionEquiv β).surjective x
  have hres := projBasicOpenSecEquiv_res (projZeroEquiv GenericField 5)
    (simplexProd_mem GenericField 5 β) (Nat.succ_pos 4)
    (mem_ProjGrad_X GenericField 5 j) hx hle z
  have hc := secEquivOfEq_secRes sP5 hle
    (projStdCover_inter_eq_basicOpen GenericField 5 stdFullIndex).symm
    (projStdCover_inter_eq_basicOpen GenericField 5 β).symm
    (opensInter_le_face stdCover.open_ stdFullIndex j)
    (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
      (simplexProd_mem GenericField 5 β) (Nat.succ_pos 4) z)
  have heq : secRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j)
      (intersectionSectionEquiv β z) = intersectionSectionEquiv stdFullIndex
        (projAwayMapAlg (projZeroEquiv GenericField 5) (mem_ProjGrad_X GenericField 5 j) hx z) :=
    hc.symm.trans (congrArg
      (secEquivOfEq sP5 (projStdCover_inter_eq_basicOpen GenericField 5 stdFullIndex).symm) hres)
  change homogeneousAwayEvaluation stdFullIndex
      ((intersectionSectionEquiv stdFullIndex).symm
        (secRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j)
          (intersectionSectionEquiv β z))) =
    homogeneousAwayEvaluation β ((intersectionSectionEquiv β).symm (intersectionSectionEquiv β z))
  rw [heq, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  exact homogeneousAwayEvaluation_awayMap stdFullIndex β (mem_ProjGrad_X GenericField 5 j) hx z

attribute [local irreducible] Sec.commRing Sec.algebra

private theorem basis_singleton_span {R M I : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Fintype I]
    (b : Module.Basis I R M) (i₀ : I) (hi : ∀ i, i = i₀) (v : M) :
    ∃ a : R, v = a • b i₀ := by
  classical
  refine ⟨b.repr v i₀, ?_⟩
  conv_lhs => rw [← b.sum_repr v]
  rw [Finset.sum_eq_single i₀]
  · intro i _ h
    exact (h (hi i)).elim
  · simp

private def topIndex : Set.powersetCard (Fin 5) 5 :=
  Set.powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin 5)).toOrderEmbedding

private theorem topIndex_unique (s : Set.powersetCard (Fin 5) 5) : s = topIndex := by
  apply Subtype.ext
  have hs : s.val = Finset.univ := Finset.eq_univ_of_card _ (by simp)
  have ht : topIndex.val = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp)
  exact hs.trans ht.symm

/-- Ordered polynomial volume form on any affine chart. -/
def polynomialVolume : deRhamModule GenericField (MvPolynomial (Fin 5) GenericField) 5 :=
  exteriorPower.ιMulti (MvPolynomial (Fin 5) GenericField) 5
    (KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5))

private theorem polynomialVolume_basis :
    (KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5)).exteriorPower 5 topIndex =
      polynomialVolume := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, topIndex,
    Equiv.symm_apply_apply]
  rfl

theorem exists_polynomialVolume_smul
    (η : deRhamModule GenericField (MvPolynomial (Fin 5) GenericField) 5) :
    ∃ a : MvPolynomial (Fin 5) GenericField, η = a • polynomialVolume := by
  obtain ⟨a, ha⟩ := basis_singleton_span
    ((KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5)).exteriorPower 5)
    topIndex topIndex_unique η
  exact ⟨a, ha.trans (congrArg (fun v ↦ a • v) polynomialVolume_basis)⟩

theorem polynomialToLaurent_volume :
    deRhamMap polynomialToLaurent 5 polynomialVolume = laurentVolume := by
  apply Subtype.ext
  change deRhamAlgMap polynomialToLaurent
    (ExteriorAlgebra.ιMulti _ 5 (KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5))) =
      ExteriorAlgebra.ιMulti _ 5 coordinateDifferential
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  rw [Function.comp_apply, KaehlerDifferential.mvPolynomialBasis_apply, deRhamAlgMap_ι, kaehlerMap_D,
    polynomialToLaurent_X]
  rfl

theorem polynomialToLaurent_regular (a : MvPolynomial (Fin 5) GenericField) (i : Fin 5)
    (m : LaurentExponent) (hm : m i < 0) : (polynomialToLaurent a).coeff m = 0 := by
  change (Finsupp.mapDomain (fun d : Fin 5 →₀ ℕ ↦ fun i ↦ (d i : ℤ)) a.coeff) m = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨d, rfl⟩
  exact (not_lt_of_ge (Int.natCast_nonneg (d i))) hm

private def homogeneousExponent : Fin 6 → LaurentExponent :=
  Fin.cases 0 (fun i ↦ Pi.single i 1)

private theorem homogeneousCoordinate_val (j : Fin 6) :
    (homogeneousCoordinate j : LaurentRing) = AddMonoidAlgebra.single (homogeneousExponent j) 1 := by
  cases j using Fin.cases with
  | zero => rfl
  | succ i => rfl

private theorem product_monomials {ι : Type*} (s : Finset ι) (e : ι → LaurentExponent) :
    (∏ i ∈ s, (AddMonoidAlgebra.single (e i) 1 : LaurentRing)) =
      AddMonoidAlgebra.single (∑ i ∈ s, e i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      AddMonoidAlgebra.single_mul_single, one_mul]

private theorem polynomialToLaurent_dehomog :
    polynomialToLaurent.comp (dehomogPoly GenericField 5 0) = homogeneousEvaluation := by
  apply MvPolynomial.algHom_ext
  intro j
  cases j using Fin.cases with
  | zero => simp [dehomogPoly_X_self, homogeneousEvaluation, homogeneousCoordinate]
  | succ i =>
    change polynomialToLaurent (dehomogPoly GenericField 5 0 (MvPolynomial.X i.succ)) = _
    have h := dehomogPoly_X_succAbove GenericField 5 0 i
    simp only [Fin.succAbove_zero] at h
    rw [h]
    rw [homogeneousEvaluation, MvPolynomial.aeval_X]
    change polynomialToLaurent (MvPolynomial.X i) = AddMonoidAlgebra.single (Pi.single i 1) 1
    exact polynomialToLaurent_X i

private def chartDenominatorExponent {q : ℕ} (α : Fin (q + 1) → Fin 6) : LaurentExponent :=
  ∑ r : Fin q, homogeneousExponent (α r.succ)

private theorem chartDenominator_eval {q : ℕ} (α : Fin (q + 1) → Fin 6) (hα : α 0 = 0) :
    polynomialToLaurent (dehomogPoly GenericField 5 (α 0) (simplexTailProd GenericField 5 α)) =
      AddMonoidAlgebra.single (chartDenominatorExponent α) 1 := by
  rw [hα, ← AlgHom.comp_apply, polynomialToLaurent_dehomog]
  change homogeneousEvaluation (∏ r : Fin q, MvPolynomial.X (α r.succ)) = _
  simp only [map_prod, homogeneousEvaluation, MvPolynomial.aeval_X, homogeneousCoordinate_val]
  exact product_monomials Finset.univ _

private theorem clear_chart_form {q : ℕ} (α : Fin (q + 1) → Fin 6) (hα : α 0 = 0)
    (ω : deRhamSec sP5 (stdCover.inter α) 5) :
    ∃ (n : ℕ) (a : MvPolynomial (Fin 5) GenericField),
      (AddMonoidAlgebra.single (chartDenominatorExponent α) 1 : LaurentRing) ^ n *
        volumeCoefficient (deRhamMap (intersectionToLaurent α) 5 ω) = polynomialToLaurent a := by
  obtain ⟨n, η, hη⟩ := (chartToIntersection_isAlgLocAway α).deRham_surj 5 ω
  obtain ⟨a, rfl⟩ := exists_polynomialVolume_smul η
  refine ⟨n, a, ?_⟩
  have h := clear_coefficients (chartToIntersection α) (intersectionToLaurent α)
    polynomialToLaurent (intersectionToLaurent_chart_zero α hα) 5 volumeCoefficient
    (dehomogPoly GenericField 5 (α 0) (simplexTailProd GenericField 5 α)) a n ω polynomialVolume hη
  rw [chartDenominator_eval α hα, polynomialToLaurent_volume,
    volumeCoefficient_laurentVolume, mul_one] at h
  exact h

private theorem chart_zero_form_regular {q : ℕ} (α : Fin (q + 1) → Fin 6)
    (hα : α 0 = 0) (ω : deRhamSec sP5 (stdCover.inter α) 5)
    (i : Fin 5) (hi : chartDenominatorExponent α i = 0)
    (m : LaurentExponent) (hm : m i < 0) :
    (volumeCoefficient (deRhamMap (intersectionToLaurent α) 5 ω)).coeff m = 0 := by
  obtain ⟨n, a, ha⟩ := clear_chart_form α hα ω
  have hinv : (AddMonoidAlgebra.single (-(n • chartDenominatorExponent α)) 1 : LaurentRing) *
      AddMonoidAlgebra.single (chartDenominatorExponent α) 1 ^ n = 1 := by
    rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single,
      neg_add_cancel, one_mul]
    rfl
  have hc : volumeCoefficient (deRhamMap (intersectionToLaurent α) 5 ω) =
      (AddMonoidAlgebra.single (-(n • chartDenominatorExponent α)) 1 : LaurentRing) *
        polynomialToLaurent a := by
    rw [← ha, ← mul_assoc, hinv, one_mul]
  rw [hc, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  apply polynomialToLaurent_regular a i
  simpa [hi] using hm

universe v

private theorem deRhamMap_comp_eq_apply
    {K : Type*} [CommRing K] {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (f : A →ₐ[K] B) (g : B →ₐ[K] C) (h : A →ₐ[K] C) (hcomp : g.comp f = h)
    (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap g p (deRhamMap f p ω) = deRhamMap h p ω :=
  (LinearMap.congr_fun (deRhamMap_comp g f p) ω).symm.trans
    (congrArg (fun l ↦ deRhamMap l p ω) hcomp)

private theorem apply_map_comp_eq {K : Type*} [CommRing K]
    {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] {T : Type*}
    (f : A →ₐ[K] B) (g : B →ₐ[K] C) (h : A →ₐ[K] C) (hcomp : g.comp f = h)
    (p : ℕ) (ell : deRhamModule K C p → T) (ω : deRhamModule K A p) :
    ell (deRhamMap g p (deRhamMap f p ω)) = ell (deRhamMap h p ω) :=
  congrArg ell (deRhamMap_comp_eq_apply f g h hcomp p ω)

/-- Restricting a face form and then expanding agrees with expanding on the face. -/
theorem stdExpansion_face (j : Fin 6)
    (ω : deRhamSec sP5 (stdCover.inter (stdFullIndex ∘ j.succAbove)) 5) :
    stdExpansion (deRhamSecRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j) 5 ω) =
      (volumeCoefficient (deRhamMap (intersectionToLaurent (stdFullIndex ∘ j.succAbove)) 5 ω)).coeff := by
  have halg : (intersectionToLaurent stdFullIndex).comp
      (secRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j)) =
        intersectionToLaurent (stdFullIndex ∘ j.succAbove) :=
    AlgHom.ext (intersectionToLaurent_face j)
  exact apply_map_comp_eq
      (secRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j))
      (intersectionToLaurent stdFullIndex)
      (intersectionToLaurent (stdFullIndex ∘ j.succAbove)) halg 5
        (fun η ↦ (volumeCoefficient η).coeff) ω

private theorem homogeneousExponent_eq_zero (j : Fin 6) (i : Fin 5) (h : j ≠ i.succ) :
    homogeneousExponent j i = 0 := by
  cases j using Fin.cases with
  | zero => rfl
  | succ k =>
    have hk : i ≠ k := fun hi ↦ h (congrArg Fin.succ hi.symm)
    simp [homogeneousExponent, hk]

private theorem positive_face_head (i : Fin 5) :
    (stdFullIndex ∘ i.succ.succAbove) 0 = (0 : Fin 6) :=
  Fin.succ_succAbove_zero i

private theorem positive_face_denominator (i : Fin 5) :
    chartDenominatorExponent (stdFullIndex ∘ i.succ.succAbove) i = 0 := by
  change (∑ r : Fin 4, homogeneousExponent (i.succ.succAbove r.succ)) i = 0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  exact homogeneousExponent_eq_zero _ i (Fin.succAbove_ne _ _)

/-- The five faces retaining `X₀` are regular in the omitted affine coordinate. -/
theorem stdExpansion_positive_face_regular (i : Fin 5)
    (ω : deRhamSec sP5 (stdCover.inter (stdFullIndex ∘ i.succ.succAbove)) 5)
    (m : LaurentExponent) (hm : m i < 0) :
    stdExpansion
      (deRhamSecRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex i.succ) 5 ω) m = 0 := by
  exact (congrArg (fun f : LaurentCoefficients GenericField ↦ f m)
    (stdExpansion_face i.succ ω)).trans
      (chart_zero_form_regular _ (positive_face_head i) ω i (positive_face_denominator i) m hm)

theorem stdExpansion_positive_face_zero (i : Fin 5)
    (ω : deRhamSec sP5 (stdCover.inter (stdFullIndex ∘ i.succ.succAbove)) 5) :
    laurentResidue (K := GenericField) (stdExpansion
      (deRhamSecRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex i.succ) 5 ω)) = 0 :=
  laurentResidue_eq_zero_of_regular i _ (stdExpansion_positive_face_regular i ω)

private def chartOneExponent : (Fin 5 →₀ ℕ) →+ LaurentExponent where
  toFun d := Fin.cons (-∑ i : Fin 5, (d i : ℤ)) (fun i ↦ d i.succ)
  map_zero' := by ext i; cases i using Fin.cases <;> simp
  map_add' d e := by
    ext i
    cases i using Fin.cases <;> simp [Finset.sum_add_distrib, add_comm]

private def chartOneEvaluation : MvPolynomial (Fin 5) GenericField →ₐ[GenericField] LaurentRing where
  toRingHom := AddMonoidAlgebra.mapDomainRingHom GenericField chartOneExponent
  commutes' c := by
    change AddMonoidAlgebra.mapDomain chartOneExponent (AddMonoidAlgebra.single 0 c) = _
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
    rfl

private theorem chartOneEvaluation_monomial (d : Fin 5 →₀ ℕ) (c : GenericField) :
    chartOneEvaluation (MvPolynomial.monomial d c) =
      AddMonoidAlgebra.single (chartOneExponent d) c :=
  AddMonoidAlgebra.mapDomain_single

private theorem chartOneEvaluation_X_zero :
    chartOneEvaluation (MvPolynomial.X 0) = AddMonoidAlgebra.single (-Pi.single 0 1) 1 := by
  rw [MvPolynomial.X, chartOneEvaluation_monomial]
  congr 1
  ext i
  cases i using Fin.cases <;> simp [chartOneExponent, Finsupp.single_apply]

private theorem chartOneEvaluation_X_succ (i : Fin 4) :
    chartOneEvaluation (MvPolynomial.X i.succ) =
      AddMonoidAlgebra.single (Pi.single i.succ 1 - Pi.single 0 1) 1 := by
  rw [MvPolynomial.X, chartOneEvaluation_monomial]
  congr 1
  ext j
  cases j using Fin.cases <;>
    simp [chartOneExponent, Finsupp.single_apply, Pi.single_apply, eq_comm]

private abbrev zeroFaceIndex : Fin 5 → Fin stdCover.m := stdFullIndex ∘ (0 : Fin 6).succAbove

private theorem intersectionToLaurent_chart_one :
    (intersectionToLaurent zeroFaceIndex).comp (chartToIntersection zeroFaceIndex) =
      chartOneEvaluation := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, intersectionToLaurent_chart_X zeroFaceIndex i]
  cases i using Fin.cases with
  | zero =>
    rw [chartOneEvaluation_X_zero]
    change ((homogeneousCoordinate ((1 : Fin 6).succAbove 0) *
      (homogeneousCoordinate 1)⁻¹ : LaurentRingˣ) : LaurentRing) = _
    rw [Fin.one_succAbove_zero]
    change (1 : LaurentRing) * AddMonoidAlgebra.single (-Pi.single 0 1) 1 = _
    exact one_mul _
  | succ i =>
    rw [chartOneEvaluation_X_succ]
    change ((homogeneousCoordinate ((1 : Fin 6).succAbove i.succ) *
      (homogeneousCoordinate 1)⁻¹ : LaurentRingˣ) : LaurentRing) = _
    rw [Fin.one_succAbove_succ]
    change (AddMonoidAlgebra.single (Pi.single i.succ 1) 1 : LaurentRing) *
      AddMonoidAlgebra.single (-Pi.single 0 1) 1 = _
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rfl

private theorem volumeCoefficient_map_polynomialVolume
    (f : MvPolynomial (Fin 5) GenericField →ₐ[GenericField] LaurentRing) :
    volumeCoefficient (deRhamMap f 5 polynomialVolume) =
      (Matrix.of fun i j : Fin 5 ↦ partialLinear j (f (MvPolynomial.X i))).det := by
  have hw : deRhamMap f 5 polynomialVolume = exteriorPower.ιMulti LaurentRing 5
      (fun i ↦ KaehlerDifferential.D GenericField LaurentRing (f (MvPolynomial.X i))) := by
    apply Subtype.ext
    change deRhamAlgMap f (ExteriorAlgebra.ιMulti _ 5
      (KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5))) = _
    simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    congr 2
    funext i
    rw [Function.comp_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      deRhamAlgMap_ι, kaehlerMap_D]
  rw [hw, volumeCoefficient, exteriorPower.pairingDual_ιMulti_ιMulti]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, Derivation.liftKaehlerDifferential_comp_D]
  rfl

private theorem chartOneEvaluation_jacobian :
    volumeCoefficient (deRhamMap chartOneEvaluation 5 polynomialVolume) =
      AddMonoidAlgebra.single (Pi.single 0 (-6)) (-1) := by
  rw [volumeCoefficient_map_polynomialVolume]
  let J : Matrix (Fin 5) (Fin 5) LaurentRing :=
    Matrix.of fun i j ↦ partialLinear j (chartOneEvaluation (MvPolynomial.X i))
  change J.det = _
  have h0 (j : Fin 4) : J 0 j.succ = 0 := by
    simp [J, chartOneEvaluation_X_zero, partialLinear_single]
  have htail : J.submatrix Fin.succ Fin.succ =
      Matrix.diagonal (fun _ : Fin 4 ↦ (AddMonoidAlgebra.single (-Pi.single 0 1) 1 : LaurentRing)) := by
    ext i j
    simp only [J, Matrix.submatrix_apply, Matrix.of_apply, chartOneEvaluation_X_succ,
      partialLinear_single, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      have he : (Pi.single i.succ 1 - Pi.single 0 1 : LaurentExponent) -
          Pi.single i.succ 1 = -Pi.single 0 1 := by abel
      simp [he]
    · simp [h, eq_comm]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, h0, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [Fin.succAbove_zero, htail, Matrix.det_diagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, AddMonoidAlgebra.single_pow, one_pow]
  change partialLinear 0 (chartOneEvaluation (MvPolynomial.X 0)) *
    AddMonoidAlgebra.single (4 • (-Pi.single 0 1 : LaurentExponent)) 1 = _
  rw [chartOneEvaluation_X_zero, partialLinear_single]
  simp only [Pi.neg_apply, Pi.single_eq_same, Int.cast_neg, Int.cast_one]
  rw [AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  · ext i
    by_cases h : i = 0
    · subst i
      norm_num
    · simp [h]
  · exact mul_one _

private def chartOneDenominator : LaurentExponent :=
  Fin.cons (-4) (fun _ ↦ 1)

private theorem chartOneDenominator_eval :
    chartOneEvaluation (dehomogPoly GenericField 5 (zeroFaceIndex 0)
      (simplexTailProd GenericField 5 zeroFaceIndex)) =
        AddMonoidAlgebra.single chartOneDenominator 1 := by
  have ht : dehomogPoly GenericField 5 (zeroFaceIndex 0)
      (simplexTailProd GenericField 5 zeroFaceIndex) =
        ∏ i : Fin 4, MvPolynomial.X i.succ := by
    change dehomogPoly GenericField 5 1 (∏ i : Fin 4, MvPolynomial.X i.succ.succ) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    have h := dehomogPoly_X_succAbove GenericField 5 1 i.succ
    simpa only [Fin.one_succAbove_succ] using h
  rw [ht, map_prod]
  calc
    _ = ∏ i : Fin 4, (AddMonoidAlgebra.single
        (Pi.single i.succ 1 - Pi.single 0 1) 1 : LaurentRing) :=
      Finset.prod_congr rfl (fun i _ ↦ chartOneEvaluation_X_succ i)
    _ = AddMonoidAlgebra.single
        (∑ i : Fin 4, (Pi.single i.succ 1 - Pi.single 0 1 : LaurentExponent)) 1 :=
      product_monomials Finset.univ _
    _ = _ := by
      congr 1
      ext i
      cases i using Fin.cases with
      | zero => simp [chartOneDenominator]
      | succ i => simp [chartOneDenominator, Pi.single_apply]

private theorem chartOne_form_exponent (n : ℕ) (d : Fin 5 →₀ ℕ) :
    -(n • chartOneDenominator) + chartOneExponent d + Pi.single 0 (-6) =
      chartZeroExponent (d 0) (fun i ↦ (d i.succ : ℤ) - n) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    simp [chartOneDenominator, chartOneExponent, chartZeroExponent,
      Fin.sum_univ_succ, Finset.sum_sub_distrib]
    ring
  | succ i => simp [chartOneDenominator, chartOneExponent, chartZeroExponent, sub_eq_add_neg, add_comm]

private theorem chartOne_monomial_expansion (n : ℕ) (d : Fin 5 →₀ ℕ) (c : GenericField) :
    ((AddMonoidAlgebra.single (-(n • chartOneDenominator)) 1 : LaurentRing) *
      chartOneEvaluation (MvPolynomial.monomial d c) *
        AddMonoidAlgebra.single (Pi.single 0 (-6)) (-1)).coeff =
      chartZeroExpansion (K := GenericField)
        (Finsupp.single (d 0, fun i : Fin 4 ↦ (d i.succ : ℤ) - n) c) := by
  rw [chartOneEvaluation_monomial, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, chartOne_form_exponent]
  simp [chartZeroExpansion]

private theorem chartOne_polynomial_expansion (n : ℕ) (a : MvPolynomial (Fin 5) GenericField) :
    ∃ f : (ℕ × (Fin 4 → ℤ)) →₀ GenericField,
      ((AddMonoidAlgebra.single (-(n • chartOneDenominator)) 1 : LaurentRing) *
        chartOneEvaluation a * AddMonoidAlgebra.single (Pi.single 0 (-6)) (-1)).coeff =
          chartZeroExpansion (K := GenericField) f := by
  refine ⟨∑ d ∈ a.support,
    Finsupp.single (d 0, fun i : Fin 4 ↦ (d i.succ : ℤ) - n) (a.coeff d), ?_⟩
  conv_lhs =>
    rw [a.as_sum, map_sum, Finset.mul_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  exact chartOne_monomial_expansion n d (a.coeff d)

private theorem clear_chart_one_form
    (ω : deRhamSec sP5 (stdCover.inter zeroFaceIndex) 5) :
    ∃ (n : ℕ) (a : MvPolynomial (Fin 5) GenericField),
      (AddMonoidAlgebra.single chartOneDenominator 1 : LaurentRing) ^ n *
        volumeCoefficient (deRhamMap (intersectionToLaurent zeroFaceIndex) 5 ω) =
          chartOneEvaluation a * AddMonoidAlgebra.single (Pi.single 0 (-6)) (-1) := by
  obtain ⟨n, η, hη⟩ := (chartToIntersection_isAlgLocAway zeroFaceIndex).deRham_surj 5 ω
  obtain ⟨a, rfl⟩ := exists_polynomialVolume_smul η
  refine ⟨n, a, ?_⟩
  have h := clear_coefficients (chartToIntersection zeroFaceIndex)
    (intersectionToLaurent zeroFaceIndex) chartOneEvaluation intersectionToLaurent_chart_one
    5 volumeCoefficient
    (dehomogPoly GenericField 5 (zeroFaceIndex 0) (simplexTailProd GenericField 5 zeroFaceIndex))
    a n ω polynomialVolume hη
  rw [chartOneDenominator_eval, chartOneEvaluation_jacobian] at h
  exact h

private theorem chart_one_form_expansion
    (ω : deRhamSec sP5 (stdCover.inter zeroFaceIndex) 5) :
    ∃ f : (ℕ × (Fin 4 → ℤ)) →₀ GenericField,
      (volumeCoefficient (deRhamMap (intersectionToLaurent zeroFaceIndex) 5 ω)).coeff =
        chartZeroExpansion (K := GenericField) f := by
  obtain ⟨n, a, ha⟩ := clear_chart_one_form ω
  have hinv : (AddMonoidAlgebra.single (-(n • chartOneDenominator)) 1 : LaurentRing) *
      AddMonoidAlgebra.single chartOneDenominator 1 ^ n = 1 := by
    rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single,
      neg_add_cancel, one_mul]
    rfl
  have hc : volumeCoefficient (deRhamMap (intersectionToLaurent zeroFaceIndex) 5 ω) =
      (AddMonoidAlgebra.single (-(n • chartOneDenominator)) 1 : LaurentRing) *
        chartOneEvaluation a * AddMonoidAlgebra.single (Pi.single 0 (-6)) (-1) := by
    rw [mul_assoc, ← ha, ← mul_assoc, hinv, one_mul]
  obtain ⟨f, hf⟩ := chartOne_polynomial_expansion n a
  exact ⟨f, (congrArg AddMonoidAlgebra.coeff hc).trans hf⟩

/-- The omitted-`X₀` face has exactly the prescribed chart-change expansion. -/
theorem stdExpansion_zero_face_chartZero
    (ω : deRhamSec sP5 (stdCover.inter (stdFullIndex ∘ (0 : Fin 6).succAbove)) 5) :
    ∃ f : (ℕ × (Fin 4 → ℤ)) →₀ GenericField,
      stdExpansion (deRhamSecRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex 0) 5 ω) =
        chartZeroExpansion (K := GenericField) f := by
  obtain ⟨f, hf⟩ := chart_one_form_expansion ω
  exact ⟨f, (stdExpansion_face 0 ω).trans hf⟩

theorem stdExpansion_zero_face_zero
    (ω : deRhamSec sP5 (stdCover.inter (stdFullIndex ∘ (0 : Fin 6).succAbove)) 5) :
    laurentResidue (K := GenericField)
      (stdExpansion (deRhamSecRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex 0) 5 ω)) = 0 := by
  obtain ⟨f, hf⟩ := stdExpansion_zero_face_chartZero ω
  rw [hf]
  exact laurentResidue_chartZeroExpansion f

/-- The coefficient residue vanishes on restrictions from all six faces. -/
theorem stdExpansion_face_zero : ∀ (j : Fin 6)
    (ω : deRhamSec sP5 (stdCover.inter (stdFullIndex ∘ j.succAbove)) 5),
    laurentResidue (K := GenericField)
      (stdExpansion (deRhamSecRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j) 5 ω)) = 0 :=
  Fin.cases stdExpansion_zero_face_zero stdExpansion_positive_face_zero

private def sealLocalData {K : Type*} [Field K] [CharZero K] {X : Scheme}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (expand : deRhamSec sX (U.inter α) 5 →ₗ[K] LaurentCoefficients K)
    (hH : ∀ η : deRhamSec sX (U.inter α) 4,
      laurentResidue (K := K) (expand (deRhamDiff K _ 4 η)) = 0)
    (hV : ∀ (j : Fin 6) (η : deRhamSec sX (U.inter (α ∘ j.succAbove)) 5),
      laurentResidue (K := K)
        (expand (deRhamSecRes sX (opensInter_le_face U.open_ α j) 5 η)) = 0) :
    LocalResidueData sX U α :=
  ⟨expand, hH, hV⟩

/-- The frozen geometric expansion, with all seven boundary obligations discharged. -/
def stdResidueLocalData : QcrGysinBTStdResidue.StdResidueLocalData :=
  sealLocalData sP5 stdCover stdFullIndex stdExpansion stdExpansion_exact_zero stdExpansion_face_zero

open QcrGysinBT QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTTheorem
open QcrGysinClass hiding sX hX iX

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module traceP5
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] projectiveCurveSupportExcision projectiveExcisionTrace

/-- The concrete five-variable standard projective residue. -/
def projStdResidue : H_dR sP5 hP5 10 →ₗ[GenericField] GenericField :=
  projStdResidueOf stdResidueLocalData

theorem projStdResidue_flag_ne_zero : projStdResidue (traceP5.symm 1) ≠ 0 :=
  projStdResidueOf_flag_ne_zero stdResidueLocalData normalizedStdCocycle
    normalizedStdCocycle_closed normalizedStdCocycle_residue

theorem exists_unit_projectiveExcisionTrace_eq_projStdResidue :
    ∃ c : GenericFieldˣ, ∀ z : ExcisionSupport,
      projectiveExcisionTrace z = (c : GenericField) •
        kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
          (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
            (sX := sAmbientP5L) rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
            ((projectiveCurveSupportExcision 12).symm z)) :=
  exists_unit_projectiveExcisionTrace_eq_projStdResidueOf stdResidueLocalData
    normalizedStdCocycle normalizedStdCocycle_closed normalizedStdCocycle_residue

/-- Transport the concrete residue along the inverse coordinate-change pullback. -/
def projChangedStdResidue : H_dR sP5 hP5 10 →ₗ[GenericField] GenericField :=
  projChangedStdResidueOf stdResidueLocalData

theorem projStdResidue_normalized_class :
    projStdResidue (stdAltClass normalizedStdCocycle normalizedStdCocycle_closed) = 1 :=
  (projStdResidueOf_eval_alt stdResidueLocalData normalizedStdCocycle
    normalizedStdCocycle_closed).trans normalizedStdCocycle_residue

theorem projChangedStdResidue_flag_ne_zero :
    projChangedStdResidue (traceP5.symm 1) ≠ 0 := by
  intro hz
  let z := stdAltClass normalizedStdCocycle normalizedStdCocycle_closed
  have hval : projChangedStdResidue (QcrGysinBT.projChangeTopEquiv z) = 1 :=
    (congrArg projStdResidue (QcrGysinBT.projChangeTopEquiv.symm_apply_apply z)).trans
      projStdResidue_normalized_class
  have h := QcrGysinBTProjectiveResidue.scalarFunctional_eq_mul_traceP5 projChangedStdResidue
    (QcrGysinBT.projChangeTopEquiv z)
  rw [hval, hz, zero_mul] at h
  exact one_ne_zero h

theorem exists_unit_projectiveExcisionTrace_eq_projChangedStdResidue :
    ∃ c : GenericFieldˣ, ∀ z : ExcisionSupport,
      projectiveExcisionTrace z = (c : GenericField) •
        kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projChangedStdResidue
          (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
            (sX := sAmbientP5L) rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
            ((projectiveCurveSupportExcision 12).symm z)) :=
  QcrGysinBTProjectiveResidue.exists_unit_projectiveExcisionTrace_eq_scalarFunctional
    projChangedStdResidue projChangedStdResidue_flag_ne_zero

end QcrGysinBTStdSeal
