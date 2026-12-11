import Proposal.QcrCartierFinal
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Etale.Descent

/-!
# Differential trace and regularity under base change

This module develops characteristic-independent regularity inputs for the curve
trace comparison. The DVR argument requires separability of the closed-point
residue field and invertibility of the ramification index; these are distinct
from separability of the generic projection fiber.

The integral projection is finite étale away from one polynomial, and outside
finitely many characteristics both its generic degree and the degrees of the
branch polynomial's irreducible factors are below the characteristic. The
curve-chart residue vanishing and the ordinary and twisted Čech comparisons
remain to be constructed before the Cartier reductions can be exported.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierClosing

open QcrCartierFinal QcrCartierCurveModP QcrCartierNonexact QcrTraceFormInstance QcrTraceForm
open QcrPfaffianFamily QcrPfaffianSeed QcrCurveIncidence QcrSymbols
open HodgeComputer.CechDeRham
open scoped TensorProduct BigOperators AlgebraMonoidAlgebra

section SmallDegree

variable (L : Type) [Field L] (p : ℕ) [CharP L p]

/-- Irreducible polynomials of degree below the characteristic are separable. -/
private theorem separable_of_irreducible_of_natDegree_lt {f : Polynomial L}
    (hf : Irreducible f) (hdeg : f.natDegree < p) : f.Separable := by
  rcases Polynomial.separable_or p hf with hsep | ⟨_, g, hg, hgf⟩
  · exact hsep
  · rw [← hgf, Polynomial.natDegree_expand] at hdeg
    exact False.elim ((not_lt_of_ge (Nat.le_mul_of_pos_left p hg.natDegree_pos)) hdeg)

/-- A degree bound supplies the residue-field separability needed by the DVR proof. -/
private theorem isSeparable_of_finrank_lt (E : Type) [Field E] [Algebra L E]
    [Module.Finite L E] (hdeg : Module.finrank L E < p) : Algebra.IsSeparable L E :=
  ⟨fun x ↦ separable_of_irreducible_of_natDegree_lt L p
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))
    ((minpoly.natDegree_le x).trans_lt hdeg)⟩

end SmallDegree

section RamificationCoefficient

variable (L R : Type) [Field L] [CommRing R] [Algebra L R] [IsLocalRing R]
variable (p : ℕ) [CharP L p]

include L in
/-- This is the exact replacement for the characteristic-zero unit step in
the different-ideal argument. -/
private theorem ramificationCoefficient_isUnit {e : ℕ} (he : ¬ p ∣ e)
    {u s : R} (hu : IsUnit u) (hs : s ∈ IsLocalRing.maximalIdeal R) (a : R) :
    IsUnit ((e : R) * u + s * a) := by
  refine IsLocalRing.notMem_maximalIdeal.mp fun hm ↦
    IsLocalRing.notMem_maximalIdeal.mpr
      (((map_natCast (algebraMap L R) e ▸
        (isUnit_iff_ne_zero.mpr fun hz ↦
          he ((CharP.cast_eq_zero_iff L p e).mp hz)).map (algebraMap L R))).mul hu) ?_
  have hsub := (IsLocalRing.maximalIdeal R).sub_mem hm (Ideal.mul_mem_right a _ hs)
  rwa [add_sub_cancel_right] at hsub

end RamificationCoefficient

/-- The DVR generation argument works in any characteristic once separability
of its closed-point residue field is supplied explicitly. -/
private theorem kaehler_span_dvr_of_separable_residue (L : Type) [Field L]
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra L R] [Module.Finite R (KaehlerDifferential L R)]
    [Algebra.IsAlgebraic L (R ⧸ IsLocalRing.maximalIdeal R)]
    [Algebra.IsSeparable L (R ⧸ IsLocalRing.maximalIdeal R)]
    {s : R} (hs : Irreducible s) :
    Submodule.span R {KaehlerDifferential.D L R s} = ⊤ := by
  let M : Submodule R (KaehlerDifferential L R) :=
    Submodule.span R {KaehlerDifferential.D L R s}
  let 𝔪 := IsLocalRing.maximalIdeal R
  have hmax : 𝔪 = Ideal.span {s} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer s).mp hs
  have hbot : (⊤ : Submodule R (KaehlerDifferential L R ⧸ M)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪 ⊤ Module.Finite.fg_top
      (fun q _ ↦ by
        obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective M q
        change M.mkQ ω ∈ 𝔪 • (⊤ : Submodule R (KaehlerDifferential L R ⧸ M))
        have hω : ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D L R)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        refine Submodule.span_induction ?_
          (by rw [M.mkQ.map_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ hx hy ↦ by rw [M.mkQ.map_add]; exact Submodule.add_mem _ hx hy)
          (fun r _ _ hx ↦ by rw [M.mkQ.map_smul]; exact Submodule.smul_mem _ r hx) hω
        rintro _ ⟨b, rfl⟩
        let mk : R →ₐ[L] (R ⧸ 𝔪) := Ideal.Quotient.mkₐ L 𝔪
        let P : Polynomial L := minpoly L (mk b)
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
          (hmax ▸ Ideal.Quotient.eq_zero_iff_mem.mp
            ((Polynomial.aeval_algHom_apply mk b P).symm.trans (minpoly.aeval L (mk b))))
        have hu : IsUnit (Polynomial.aeval b P.derivative) :=
          IsLocalRing.notMem_maximalIdeal.mp fun hm ↦
            (Algebra.IsSeparable.isSeparable L (mk b)).aeval_derivative_ne_zero
              (minpoly.aeval L (mk b))
              ((Polynomial.aeval_algHom_apply mk b P.derivative).trans
                (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
        have h0 : M.mkQ (KaehlerDifferential.D L R s) = 0 :=
          (Submodule.Quotient.mk_eq_zero M).mpr (Submodule.subset_span (Set.mem_singleton _))
        have hQ : (hu.unit : R) • M.mkQ (KaehlerDifferential.D L R b) =
            s • M.mkQ (KaehlerDifferential.D L R c) := by
          have h := congrArg (KaehlerDifferential.D L R) hc
          rw [Derivation.map_aeval, Derivation.leibniz, ← hu.unit_spec] at h
          exact (M.mkQ.map_smul _ _).symm.trans <| (congrArg M.mkQ h).trans <|
            (M.mkQ.map_add _ _).trans <|
              (congrArg₂ (· + ·) (M.mkQ.map_smul _ _)
                ((M.mkQ.map_smul _ _).trans ((congrArg (c • ·) h0).trans (smul_zero c)))).trans
                  (add_zero _)
        exact ((smul_smul ((hu.unit⁻¹ : Rˣ) : R) (hu.unit : R) _).trans <|
          (congrArg (· • M.mkQ (KaehlerDifferential.D L R b)) hu.unit.inv_mul).trans
            (one_smul R _)).symm ▸
          (congrArg (((hu.unit⁻¹ : Rˣ) : R) • ·) hQ).symm ▸
            Submodule.smul_mem _ _
              (Submodule.smul_mem_smul (hmax ▸ Ideal.subset_span (Set.mem_singleton s)) trivial))
      (by rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  exact eq_top_iff.mpr fun ω _ ↦
    (Submodule.Quotient.mk_eq_zero M).mp ((Submodule.mem_bot R).mp (hbot ▸ trivial))

/-! A uniform degree bound is available from the frozen finite free spread. -/

/-- The degree of the actual reduced generic projection fiber is constant
outside one finite set of characteristics. -/
private theorem exists_curveFiber_rank_good_integer {P : Prop}
    (k : ∀ (n : ℕ) (N : ℤ), N ≠ 0 →
      (∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
        Module.finrank (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) = n) → P) : P := by
  classical
  obtain ⟨f, hf, hfree, hfinite⟩ := exists_free_curve_projection_spread 0
  let A := (Localization.Away f) ⊗[Polynomial CurveSpreadRing]
    Family.AffineRing curveSpreadParameters 0
  let b := Module.Free.chooseBasis (Localization.Away f) A
  obtain ⟨N, hN, hgood⟩ := spreadPolynomial_nonvanishing_mod_p projectionDiscriminantZ
    projectionDiscriminantZ_ne_zero f hf
  refine k (Fintype.card (Module.Free.ChooseBasisIndex (Localization.Away f) A))
    N hN fun p _ hp ↦ ?_
  obtain ⟨hdet, hP, hf'⟩ := hgood p hp
  have : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hdet⟩
  let : Algebra CurveSpreadRing (PfaffianFieldModP p) := (curveSpreadToModP p hP).toAlgebra
  let : Algebra (Localization.Away f) (RatFunc (PfaffianFieldModP p)) :=
    (curveFreeToModP f p hP hf').toAlgebra
  have : IsScalarTower (Polynomial CurveSpreadRing) (Localization.Away f)
      (RatFunc (PfaffianFieldModP p)) := IsScalarTower.of_algebraMap_eq
    (R := Polynomial CurveSpreadRing) (S := Localization.Away f)
    (A := RatFunc (PfaffianFieldModP p)) fun P ↦
      (curveProjectionToModP_eq_algebraMap p hP P).symm.trans
        (curveFreeToModP_algebraMap f p hP hf' P).symm
  have : IsScalarTower (Polynomial CurveSpreadRing) (Polynomial (PfaffianFieldModP p))
      (RatFunc (PfaffianFieldModP p)) :=
    IsScalarTower.of_algebraMap_eq (R := Polynomial CurveSpreadRing)
      (S := Polynomial (PfaffianFieldModP p)) (A := RatFunc (PfaffianFieldModP p)) fun _ ↦ rfl
  exact Module.finrank_eq_card_basis ((b.baseChange (RatFunc (PfaffianFieldModP p))).map
    ((Algebra.TensorProduct.cancelBaseChange (Polynomial CurveSpreadRing)
      (Localization.Away f) (RatFunc (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p))
      (Family.AffineRing curveSpreadParameters 0)).trans
        (Family.projectionBaseChangeEquivTo curveSpreadParameters 0 (parametersModP p)
          (curveSpreadToModP_parameter p hP) (RatFunc (PfaffianFieldModP p)))).toLinearEquiv)

/-- Excluding the prime divisors of a factorial makes a fixed degree bound
strictly smaller than the characteristic. -/
theorem lt_prime_of_not_dvd_factorial (n p : ℕ) [Fact p.Prime]
    (hp : ¬ (p : ℤ) ∣ (n.factorial : ℤ)) : n < p := by
  by_contra h
  exact hp (Int.ofNat_dvd.mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos (Nat.le_of_not_gt h)))

/-- For all sufficiently large good characteristics the projection is finite
étale and its degree is below the characteristic. -/
theorem exists_curveFiber_degree_lt_char_good_integer :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
      Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) ∧
        Module.finrank (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) < p := by
  refine exists_curveFiber_rank_good_integer fun n Nr hNr hr ↦ ?_
  obtain ⟨Ne, hNe, he⟩ := exists_curve_etale_good_integer
  refine ⟨Nr * (Ne * (n.factorial : ℤ)),
    mul_ne_zero hNr (mul_ne_zero hNe (Int.ofNat_ne_zero.mpr (Nat.factorial_ne_zero n))),
    fun p _ hp ↦ ⟨he p fun h ↦ hp (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _), ?_⟩⟩
  rw [hr p fun h ↦ hp (dvd_mul_of_dvd_left h _)]
  exact lt_prime_of_not_dvd_factorial n p
    fun h ↦ hp (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)

section RamificationBounds

variable (R B : Type) [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
variable [Module.Finite R B] [Module.Flat R B]

private theorem ramificationIdx_mul_inertiaDeg_le_finrank (Q : Ideal B) [Q.IsPrime] :
    Q.ramificationIdx R * Q.inertiaDeg R ≤ Module.finrank R B := by
  classical
  let P := Q.under R
  let : Fintype (P.primesOver B) := (Algebra.QuasiFinite.finite_primesOver (S := B) P).fintype
  have hle : Q.ramificationIdx R * Q.inertiaDeg R ≤
      ∑ q : P.primesOver B, q.1.ramificationIdx R * q.1.inertiaDeg R :=
    Finset.single_le_sum (f := fun q : P.primesOver B ↦
      q.1.ramificationIdx R * q.1.inertiaDeg R)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Ideal.primesOver.mk P Q))
  rwa [Ideal.sum_ramification_inertia_eq_finrank] at hle

/-- Each ramification index is bounded by the degree of a finite flat algebra. -/
private theorem ramificationIndex_le_finrank (Q : Ideal B) [Q.IsPrime] :
    Q.ramificationIdx R ≤ Module.finrank R B :=
  (Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos Q R)).trans
    (ramificationIdx_mul_inertiaDeg_le_finrank R B Q)

/-- The same degree bounds the residue-field extension at each prime. -/
private theorem inertiaDegree_le_finrank (Q : Ideal B) [Q.IsPrime] :
    Q.inertiaDeg R ≤ Module.finrank R B :=
  (Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos R Q)).trans
    (ramificationIdx_mul_inertiaDeg_le_finrank R B Q)

private theorem ramificationIndex_not_dvd_of_finrank_lt (p : ℕ)
    (hp : Module.finrank R B < p) (Q : Ideal B) [Q.IsPrime] :
    ¬ p ∣ Q.ramificationIdx R :=
  Nat.not_dvd_of_pos_of_lt (Ideal.ramificationIdx_pos R Q)
    ((ramificationIndex_le_finrank R B Q).trans_lt hp)

end RamificationBounds

section UnramifiedSpread

/-- A finite algebra whose generic fiber is unramified becomes unramified
after inverting one nonzero element of the base. -/
theorem exists_unramified_base_localization (R A K : Type)
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [Module.Finite R A]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra.FormallyUnramified K (K ⊗[R] A)] :
    ∃ g : R, g ≠ 0 ∧
      Algebra.FormallyUnramified (Localization.Away g)
        ((Localization.Away g) ⊗[R] A) := by
  let M := KaehlerDifferential R A
  have : Module.Finite R M := Module.Finite.trans A M
  obtain ⟨g, hg, hg0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (R := R) (M := M) fun m ↦ by
    let : Algebra A (K ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
    have : Subsingleton (K ⊗[R] M) :=
      (KaehlerDifferential.tensorKaehlerEquivBase R K A (K ⊗[R] A)).subsingleton
    obtain ⟨g, hg, hgm⟩ := (IsLocalizedModule.subsingleton_iff (nonZeroDivisors R)
      (TensorProduct.mk R K M 1)).mp inferInstance m
    exact ⟨⟨g, hg⟩, hgm⟩
  refine ⟨g, nonZeroDivisors.ne_zero hg0, ?_⟩
  let S := Localization.Away g
  let : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  have : Subsingleton (S ⊗[R] M) :=
    (IsLocalizedModule.subsingleton_iff (Submonoid.powers g)
      (TensorProduct.mk R S M 1)).mpr fun m ↦
        ⟨g, Submonoid.mem_powers g, Submodule.mem_annihilator.mp hg m trivial⟩
  exact ⟨(KaehlerDifferential.tensorKaehlerEquivBase R S A (S ⊗[R] A)).symm.subsingleton⟩

private theorem exists_unramified_of_etale_field_extension (R A C : Type)
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [Module.Finite R A]
    [Field C] [Algebra R C] (hinj : Function.Injective (algebraMap R C))
    [Algebra.Etale C (C ⊗[R] A)] :
    ∃ g : R, g ≠ 0 ∧
      Algebra.FormallyUnramified (Localization.Away g) ((Localization.Away g) ⊗[R] A) := by
  let K := FractionRing R
  let : Algebra K C := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower R K C := IsScalarTower.of_algebraMap_eq fun x ↦
    (IsFractionRing.lift_algebraMap hinj x).symm
  have : Algebra.FormallyUnramified C (C ⊗[K] (K ⊗[R] A)) :=
    Algebra.FormallyUnramified.of_equiv
      (Algebra.TensorProduct.cancelBaseChange R K C C A).symm
  have : Algebra.FormallyUnramified K (K ⊗[R] A) :=
    Algebra.FormallyUnramified.of_formallyUnramified_tensorProduct_of_faithfullyFlat C
  exact exists_unramified_base_localization R A K

/-- The integral incidence chart has an unramified projection after inverting
one polynomial in the projection coordinate, before reducing any coefficients. -/
private theorem exists_unramified_curve_projection_spread :
    ∃ g : Polynomial CurveSpreadRing, g ≠ 0 ∧
      Algebra.FormallyUnramified (Localization.Away g)
        ((Localization.Away g) ⊗[Polynomial CurveSpreadRing]
          Family.AffineRing curveSpreadParameters 0) := by
  let : Algebra CurveSpreadRing PfaffianField := curveSpreadToComplex.toAlgebra
  have : Algebra.Etale (RatFunc PfaffianField)
      ((RatFunc PfaffianField) ⊗[Polynomial CurveSpreadRing]
        Family.AffineRing curveSpreadParameters 0) := integralProjectionComplex_etale
  exact exists_unramified_of_etale_field_extension (Polynomial CurveSpreadRing)
    (Family.AffineRing curveSpreadParameters 0) (RatFunc PfaffianField) fun x y hxy ↦
      curveProjectionToComplex_injective
        ((curveProjectionToComplex_eq_algebraMap x).trans
          (hxy.trans (curveProjectionToComplex_eq_algebraMap y).symm))

end UnramifiedSpread

section ReducedBranchLocus

/-- An unramified localization stays unramified under every coefficient map
that sends its denominator to a unit. -/
theorem formallyUnramified_baseChange_of_isUnit (R A S : Type)
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    (g : R) (hg : Algebra.FormallyUnramified (Localization.Away g)
      ((Localization.Away g) ⊗[R] A)) (hu : IsUnit (algebraMap R S g)) :
    Algebra.FormallyUnramified S (S ⊗[R] A) := by
  let : Algebra (Localization.Away g) S := (IsLocalization.Away.lift g hu).toAlgebra
  have : IsScalarTower R (Localization.Away g) S :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := Localization.Away g) (A := S)
      fun r ↦ (IsLocalization.Away.lift_eq g hu r).symm
  let := hg
  exact Algebra.FormallyUnramified.of_equiv
    (Algebra.TensorProduct.cancelBaseChange R (Localization.Away g) S S A)

private theorem etale_and_free_away_mul (R A : Type)
    [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A] [Module.Finite R A]
    (f g : R) [Module.Free (Localization.Away f) ((Localization.Away f) ⊗[R] A)]
    (hU : Algebra.FormallyUnramified (Localization.Away g) ((Localization.Away g) ⊗[R] A)) :
    Algebra.Etale (Localization.Away (f * g)) ((Localization.Away (f * g)) ⊗[R] A) ∧
    Module.Free (Localization.Away (f * g)) ((Localization.Away (f * g)) ⊗[R] A) := by
  let S := Localization.Away (f * g)
  have hu : IsUnit (algebraMap R S f * algebraMap R S g) :=
    map_mul (algebraMap R S) f g ▸ IsLocalization.Away.algebraMap_isUnit (S := S) (f * g)
  let : Algebra (Localization.Away f) S :=
    (IsLocalization.Away.lift f (isUnit_of_mul_isUnit_left hu)).toAlgebra
  have : IsScalarTower R (Localization.Away f) S :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := Localization.Away f) (A := S)
      fun r ↦ (IsLocalization.Away.lift_eq f (isUnit_of_mul_isUnit_left hu) r).symm
  have hF : Module.Free S (S ⊗[R] A) := Module.Free.of_equiv
    (Algebra.TensorProduct.cancelBaseChange R (Localization.Away f) S S A).toLinearEquiv
  have : Module.Flat S (S ⊗[R] A) := Module.Flat.of_free
  have : Algebra.FormallyUnramified S (S ⊗[R] A) :=
    formallyUnramified_baseChange_of_isUnit R A S g hU (isUnit_of_mul_isUnit_right hu)
  have : Algebra.FinitePresentation S (S ⊗[R] A) :=
    (Algebra.FinitePresentation.of_finiteType (R := S) (A := S ⊗[R] A)).mp inferInstance
  exact ⟨Algebra.Etale.of_formallyUnramified_of_flat, hF⟩

/-- A finite free, finite étale presentation of the integral projection on
the complement of a single polynomial in its coordinate. -/
private theorem exists_etale_curve_projection_spread {P : Prop}
    (k : ∀ h : Polynomial CurveSpreadRing, h ≠ 0 →
      Algebra.Etale (Localization.Away h)
        ((Localization.Away h) ⊗[Polynomial CurveSpreadRing]
          Family.AffineRing curveSpreadParameters 0) →
      Module.Free (Localization.Away h)
        ((Localization.Away h) ⊗[Polynomial CurveSpreadRing]
          Family.AffineRing curveSpreadParameters 0) → P) : P := by
  obtain ⟨f, hf, hfree, _⟩ := exists_free_curve_projection_spread 0
  obtain ⟨g, hg, hU⟩ := exists_unramified_curve_projection_spread
  obtain ⟨hE, hF⟩ := etale_and_free_away_mul (Polynomial CurveSpreadRing)
    (Family.AffineRing curveSpreadParameters 0) f g hU
  exact k (f * g) (mul_ne_zero hf hg) hE hF

/-- Finite étaleness of the projection spreads by the same localization map. -/
theorem etale_baseChange_of_isUnit (R A S : Type)
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    (g : R) (hg : Algebra.Etale (Localization.Away g)
      ((Localization.Away g) ⊗[R] A)) (hu : IsUnit (algebraMap R S g)) :
    Algebra.Etale S (S ⊗[R] A) := by
  let : Algebra (Localization.Away g) S := (IsLocalization.Away.lift g hu).toAlgebra
  have : IsScalarTower R (Localization.Away g) S :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := Localization.Away g) (A := S)
      fun r ↦ (IsLocalization.Away.lift_eq g hu r).symm
  let := hg
  exact Algebra.Etale.of_equiv
    (Algebra.TensorProduct.cancelBaseChange R (Localization.Away g) S S A)

/-- The same integral presentation gives an actual finite étale projection
away from the reduced branch polynomial. -/
theorem curveProjectionModP_etale_away
    (g : Polynomial CurveSpreadRing)
    (hg : Algebra.Etale (Localization.Away g)
      ((Localization.Away g) ⊗[Polynomial CurveSpreadRing]
        Family.AffineRing curveSpreadParameters 0))
    (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0) :
    let S := Localization.Away (Polynomial.map (curveSpreadToModP p hP) g)
    Algebra.Etale S
      (S ⊗[Polynomial (PfaffianFieldModP p)] Family.AffineRing (parametersModP p) 0) := by
  let S := Localization.Away (Polynomial.map (curveSpreadToModP p hP) g)
  let : Algebra CurveSpreadRing (PfaffianFieldModP p) := (curveSpreadToModP p hP).toAlgebra
  have : IsScalarTower (Polynomial CurveSpreadRing) (Polynomial (PfaffianFieldModP p)) S :=
    inferInstance
  have : Algebra.Etale S
      (S ⊗[Polynomial CurveSpreadRing] Family.AffineRing curveSpreadParameters 0) :=
    etale_baseChange_of_isUnit (Polynomial CurveSpreadRing)
      (Family.AffineRing curveSpreadParameters 0) S g hg <| by
        rw [IsScalarTower.algebraMap_apply (Polynomial CurveSpreadRing)
          (Polynomial (PfaffianFieldModP p)) S, polynomial_algebraMap_apply]
        exact IsLocalization.Away.algebraMap_isUnit (S := S) _
  change Algebra.Etale S
    (S ⊗[Polynomial (PfaffianFieldModP p)] Family.AffineRing (parametersModP p) 0)
  exact Algebra.Etale.of_equiv
    (A := S ⊗[Polynomial CurveSpreadRing] Family.AffineRing curveSpreadParameters 0)
    (Family.projectionBaseChangeEquivTo curveSpreadParameters 0 (parametersModP p)
      (curveSpreadToModP_parameter p hP) S)

/-- A single polynomial controls the reduced branch locus. Its irreducible
factors have separable roots once the characteristic exceeds its degree. -/
theorem exists_curve_branch_polynomial_good_integer :
    ∃ g : Polynomial CurveSpreadRing, g ≠ 0 ∧
      Algebra.Etale (Localization.Away g)
        ((Localization.Away g) ⊗[Polynomial CurveSpreadRing]
          Family.AffineRing curveSpreadParameters 0) ∧
      ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
        ∃ (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
          (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0),
          letI : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hp⟩
          let gp := Polynomial.map (curveSpreadToModP p hP) g
          gp ≠ 0 ∧ gp.natDegree < p ∧
            ∀ f : Polynomial (PfaffianFieldModP p), Irreducible f → f ∣ gp → f.Separable := by
  refine exists_etale_curve_projection_spread fun g hg hU _ ↦ ?_
  obtain ⟨N, hN, hgood⟩ := spreadPolynomial_nonvanishing_mod_p projectionDiscriminantZ
    projectionDiscriminantZ_ne_zero g hg
  refine ⟨g, hg, hU, N * (g.natDegree.factorial : ℤ),
    mul_ne_zero hN (Int.ofNat_ne_zero.mpr (Nat.factorial_ne_zero g.natDegree)), fun p _ hp ↦ ?_⟩
  obtain ⟨hdet, hP, hgp⟩ := hgood p fun h ↦ hp (dvd_mul_of_dvd_left h _)
  refine ⟨hdet, hP, ?_⟩
  have : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hdet⟩
  have hdeg : (Polynomial.map (curveSpreadToModP p hP) g).natDegree < p :=
    Polynomial.natDegree_map_le.trans_lt
      (lt_prime_of_not_dvd_factorial g.natDegree p fun h ↦ hp (dvd_mul_of_dvd_right h _))
  exact ⟨hgp, hdeg, fun f hf hdvd ↦
    separable_of_irreducible_of_natDegree_lt (PfaffianFieldModP p) p hf
      ((Polynomial.natDegree_le_of_dvd hdvd hgp).trans_lt hdeg)⟩

end ReducedBranchLocus

namespace TameProjection

namespace Internal

variable (KField LField : Type) [CommRing KField] [Field LField] [Algebra KField LField]
variable (bParam : Module.Basis (Fin 2) LField (KaehlerDifferential KField LField))
variable (u : Fin 2 → LField)
variable (hbParam : ∀ i, bParam i = KaehlerDifferential.D KField LField (u i))
variable (ℓ : ℕ) [CharP LField ℓ]

private lemma polyTopIdx_emb :
    Set.powersetCard.ofFinEmbEquiv.symm polyTopIdx = OrderEmbedding.id (Fin 3) :=
  (Finset.orderEmbOfFin_unique' (by simp) (fun _ ↦ Finset.mem_univ _)).symm

private def polyBasis3 :=
  (projectionKaehlerBasis KField LField bParam).exteriorPower 3

private lemma polyBasis_apply (i : Fin 3) :
    projectionKaehlerBasis KField LField bParam i =
      ![KaehlerDifferential.map KField KField LField (Polynomial LField) (bParam 0),
        KaehlerDifferential.map KField KField LField (Polynomial LField) (bParam 1),
        KaehlerDifferential.D KField (Polynomial LField) Polynomial.X] i := by
  rw [projectionKaehlerBasis, Module.Basis.coe_mk]
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i))) i

private lemma deRhamMap_ιMulti {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (p : ℕ)
    (v : Fin p → KaehlerDifferential K A) :
    deRhamMap f p (exteriorPower.ιMulti A p v) =
      exteriorPower.ιMulti B p (fun i ↦ kaehlerMap f (v i)) := by
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ιMulti A p v) =
    ExteriorAlgebra.ιMulti B p (fun i ↦ kaehlerMap f (v i))
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  rfl

private lemma exteriorBasis3_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin 3) R M) :
    b.exteriorPower 3 polyTopIdx = exteriorPower.ιMulti R 3 b := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, polyTopIdx_emb]
  rfl

private lemma polyTop_map_of_eq {R : Type} [CommRing R] [Algebra KField R]
    (f : Polynomial LField →ₐ[KField] R) {v0 v1 : KaehlerDifferential KField R}
    (hv0 : kaehlerMap f (KaehlerDifferential.map KField KField LField (Polynomial LField) (bParam 0)) = v0)
    (hv1 : kaehlerMap f (KaehlerDifferential.map KField KField LField (Polynomial LField) (bParam 1)) = v1) :
    deRhamMap f 3 ((polyBasis3 KField LField bParam) polyTopIdx) =
      exteriorPower.ιMulti R 3 ![v0, v1, KaehlerDifferential.D KField R (f Polynomial.X)] :=
  (congrArg (deRhamMap f 3) (exteriorBasis3_top (projectionKaehlerBasis KField LField bParam))).trans <|
    (deRhamMap_ιMulti f 3 _).trans <|
      congrArg (exteriorPower.ιMulti R 3) <| funext fun i ↦
        (congrArg (kaehlerMap f) (polyBasis_apply KField LField bParam i)).trans <|
          Fin.cases hv0 (Fin.cases hv1 (Fin.cases (kaehlerMap_D f Polynomial.X)
            (fun i ↦ Fin.elim0 i))) i

/-- The `RatFunc LField`-basis of `deRhamModule KField (RatFunc LField) 3` induced by `polyBasis3`. -/
private def ratFuncBasis3 :
    Module.Basis (Set.powersetCard (Fin 3) 3) (RatFunc LField) (deRhamModule KField (RatFunc LField) 3) :=
  ((polyBasis3 KField LField bParam).baseChange (RatFunc LField)).map
    (projectionRatFuncFormEquiv KField LField 3)

/-- The `RatFunc LField`-basis element `D(u_40) ∧ D(u_41) ∧ D(t)`. -/
private def ratFuncTopForm : deRhamModule KField (RatFunc LField) 3 :=
  (ratFuncBasis3 KField LField bParam) polyTopIdx

private lemma ratFuncTopForm_eq_map :
    ratFuncTopForm KField LField bParam =
      deRhamMap (IsScalarTower.toAlgHom KField (Polynomial LField) (RatFunc LField)) 3
        ((polyBasis3 KField LField bParam) polyTopIdx) := by
  have _ : Algebra.FormallyEtale (Polynomial LField) (RatFunc LField) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial LField))
  exact (Module.Basis.map_apply _ _ _).trans <|
    (congrArg (projectionRatFuncFormEquiv KField LField 3)
      (Module.Basis.baseChange_apply _ _ _)).trans <|
      (deRhamModuleBaseChange_tmul KField (Polynomial LField) (RatFunc LField) 3 1
        ((polyBasis3 KField LField bParam) polyTopIdx)).trans (one_smul _ _)

private lemma ratFuncBasis3_coord_top (ω : deRhamModule KField (RatFunc LField) 3) :
    (ratFuncBasis3 KField LField bParam).coord polyTopIdx ω =
      projectionRatFuncTopCoord KField LField bParam ω := by
  refine LinearMap.congr_fun ((ratFuncBasis3 KField LField bParam).ext fun i ↦ ?_) ω
  rw [polyTopIdx_eq i]
  refine ((congrArg (fun f : _ →₀ _ ↦ f polyTopIdx)
    ((ratFuncBasis3 KField LField bParam).repr_self polyTopIdx)).trans
      Finsupp.single_eq_same).trans ?_
  symm
  refine (congrArg (projectionRatFuncTopCoord KField LField bParam)
    (ratFuncTopForm_eq_map KField LField bParam)).trans <|
      (projectionRatFuncTopCoord_map_poly KField LField bParam _).trans ?_
  change algebraMap (Polynomial LField) (RatFunc LField)
    (((polyBasis3 KField LField bParam).repr
      ((polyBasis3 KField LField bParam) polyTopIdx)) polyTopIdx) = 1
  rw [Module.Basis.repr_self, Finsupp.single_eq_same, map_one]

private lemma ratFuncTopForm_eq_iota_of_eq {u0 u1 : LField} {a0 a1 : RatFunc LField}
    (h0 : bParam 0 = KaehlerDifferential.D KField LField u0)
    (h1 : bParam 1 = KaehlerDifferential.D KField LField u1)
    (ha0 : algebraMap LField (RatFunc LField) u0 = a0)
    (ha1 : algebraMap LField (RatFunc LField) u1 = a1) :
    ratFuncTopForm KField LField bParam =
      exteriorPower.ιMulti (RatFunc LField) 3
        ![KaehlerDifferential.D KField (RatFunc LField) a0,
          KaehlerDifferential.D KField (RatFunc LField) a1,
          KaehlerDifferential.D KField (RatFunc LField)
            (algebraMap (Polynomial LField) (RatFunc LField) Polynomial.X)] := by
  let f := IsScalarTower.toAlgHom KField (Polynomial LField) (RatFunc LField)
  have hstep {j : Fin 2} {u : LField} {a : RatFunc LField}
      (hj : bParam j = KaehlerDifferential.D KField LField u)
      (ha : algebraMap LField (RatFunc LField) u = a) :
      kaehlerMap f (KaehlerDifferential.map KField KField LField (Polynomial LField) (bParam j)) =
        KaehlerDifferential.D KField (RatFunc LField) a :=
    (congrArg (kaehlerMap f ∘ KaehlerDifferential.map KField KField LField (Polynomial LField)) hj).trans <|
      (congrArg (kaehlerMap f) (KaehlerDifferential.map_D KField KField LField (Polynomial LField) u)).trans <|
        (kaehlerMap_D f _).trans <|
          congrArg (KaehlerDifferential.D KField (RatFunc LField))
            ((IsScalarTower.algebraMap_apply LField (Polynomial LField) (RatFunc LField) u).symm.trans ha)
  exact (ratFuncTopForm_eq_map KField LField bParam).trans <|
    polyTop_map_of_eq KField LField bParam f (hstep h0 ha0) (hstep h1 ha1)

private lemma projectionRatFuncExpand_coeff_eq_zero_of_exists
    (η : deRhamModule KField (RatFunc LField) 3)
    (hP : ∃ P : Polynomial LField,
      projectionRatFuncTopCoord KField LField bParam η =
        algebraMap (Polynomial LField) (RatFunc LField) P)
    (n : ℤ) (hn : n < 0) :
    (projectionRatFuncExpand KField LField bParam η).coeff n = 0 := by
  obtain ⟨P, hP⟩ := hP
  rw [projectionRatFuncExpand_coeff, hP,
    projectionLaurentCoefficient_polynomial KField LField P n hn, zero_smul]

/-- Any 3-form on a module generated by 3 vectors is a scalar multiple of their 3-fold wedge. -/
private lemma exteriorPower3_span_of_span3 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (v : Fin 3 → M) (hspan : Submodule.span R (Set.range v) = ⊤) (ω : ⋀[R]^3 M)
    {P : Prop} (k : ∀ r : R, ω = r • exteriorPower.ιMulti R 3 v → P) : P := by
  have hr : Set.range (exteriorPower.ιMulti_family R 3 v) = {exteriorPower.ιMulti R 3 v} := by
    ext η
    constructor
    · rintro ⟨i, rfl⟩
      rw [polyTopIdx_eq i, exteriorPower.ιMulti_family, polyTopIdx_emb]; rfl
    · rintro rfl
      exact ⟨polyTopIdx, by rw [exteriorPower.ιMulti_family, polyTopIdx_emb]; rfl⟩
  have hω : ω ∈ Submodule.span R {exteriorPower.ιMulti R 3 v} := by
    rw [← hr, exteriorPower.ιMulti_family_span_of_span R (n := 3) hspan]; trivial
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hω
  exact k r hr.symm

include hbParam in
/-- On the same DVR `R` over `KField → LField → R`, `Ω¹_{R/K}` is generated over `R` by
`{D(u 0), D(u 1), D(s)}`. -/
private lemma kaehler_K_span_dvr {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra KField R] [Algebra LField R] [IsScalarTower KField LField R]
    [Module.Finite R (KaehlerDifferential LField R)]
    [Algebra.IsAlgebraic LField (R ⧸ IsLocalRing.maximalIdeal R)]
    [Algebra.IsSeparable LField (R ⧸ IsLocalRing.maximalIdeal R)]
    {s : R} (hs : Irreducible s) :
    Submodule.span R (Set.range
      ![KaehlerDifferential.D KField R (algebraMap LField R (u 0)),
        KaehlerDifferential.D KField R (algebraMap LField R (u 1)),
        KaehlerDifferential.D KField R s]) = ⊤ := by
  let v : Fin 3 → KaehlerDifferential KField R :=
    ![KaehlerDifferential.D KField R (algebraMap LField R (u 0)),
      KaehlerDifferential.D KField R (algebraMap LField R (u 1)),
      KaehlerDifferential.D KField R s]
  let T := Submodule.span R (Set.range v)
  refine eq_top_iff.mpr fun ω _ ↦ ?_
  have hmem : KaehlerDifferential.map KField LField R R ω ∈
      Submodule.span R {KaehlerDifferential.D LField R s} := by
    rw [kaehler_span_dvr_of_separable_residue LField hs]; trivial
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  have hsub : ω - r • v 2 ∈ T := by
    obtain ⟨t, ht⟩ := (KaehlerDifferential.exact_mapBaseChange_map KField LField R (ω - r • v 2)).mp
      (by rw [map_sub, map_smul,
        show KaehlerDifferential.map KField LField R R (v 2) = KaehlerDifferential.D LField R s from
          KaehlerDifferential.map_D _ _ _ _ s, hr, sub_self])
    rw [← ht]
    clear ht hr hmem r
    induction t using TensorProduct.inductionOn with
    | tmul a η =>
      rw [KaehlerDifferential.mapBaseChange_tmul]
      refine T.smul_mem a ?_
      rw [← bParam.sum_repr η, map_sum]
      refine T.sum_mem fun j _ ↦ ?_
      rw [map_smul, hbParam j, KaehlerDifferential.map_D]
      exact (T.restrictScalars LField).smul_mem _
        (Fin.cases (Submodule.subset_span ⟨0, rfl⟩)
          (Fin.cases (Submodule.subset_span ⟨1, rfl⟩) (fun j ↦ Fin.elim0 j)) j)
    | add x y hx hy => rw [map_add]; exact T.add_mem hx hy
  exact sub_add_cancel ω (r • v 2) ▸ T.add_mem hsub (T.smul_mem r (Submodule.subset_span ⟨2, rfl⟩))

private lemma wedge_last {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y z : M) (a b c : R) :
    exteriorPower.ιMulti R 3 ![x, y, a • x + b • y + c • z] =
      c • exteriorPower.ιMulti R 3 ![x, y, z] := by
  let f := (exteriorPower.ιMulti R 3).toMultilinearMap.toLinearMap ![x, y, z] 2
  have hf (v : M) : f v = exteriorPower.ιMulti R 3 ![x, y, v] :=
    congrArg (exteriorPower.ιMulti R 3) <| funext fun i ↦
      Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i))) i
  have hx : f x = 0 := (hf x).trans
    ((exteriorPower.ιMulti R 3).map_eq_zero_of_eq ![x, y, x] (i := 0) (j := 2) rfl (by decide))
  have hy : f y = 0 := (hf y).trans
    ((exteriorPower.ιMulti R 3).map_eq_zero_of_eq ![x, y, y] (i := 1) (j := 2) rfl (by decide))
  rw [← hf, map_add, map_add, map_smul, map_smul, map_smul, hx, hy,
    smul_zero, smul_zero, zero_add, zero_add, hf]

private lemma coord_mul_mem {R E M : Type*} [CommRing R] [CommRing E]
    [AddCommGroup M] [Module R M] (f : R →+* E) (c : M →ₛₗ[f] E)
    (vs vt θ : M) (a u z rd rθ : R) (hu : IsUnit u)
    (hw : a • vt = (u * z) • vs) (ht : c vt = 1) (hθ : θ = rθ • vs)
    {P : Prop} (k : ∀ w : R, f (z * rd) * c θ = f w → P) : P := by
  let ui : R := (hu.unit⁻¹ : Rˣ)
  have hz : f z * c vs = f (ui * a) := by
    have heq := congrArg c hw
    rw [c.map_smulₛₗ, c.map_smulₛₗ, smul_eq_mul, smul_eq_mul, ht, mul_one, map_mul] at heq
    have hinv : f ui * f u = 1 := by
      rw [← map_mul, show ui * u = 1 from by rw [← hu.unit_spec]; exact hu.unit.inv_mul, map_one]
    calc
      f z * c vs = (f ui * f u) * (f z * c vs) := by rw [hinv, one_mul]
      _ = f ui * (f u * f z * c vs) := by rw [mul_assoc, mul_assoc]
      _ = f (ui * a) := (congrArg (f ui * ·) heq.symm).trans (map_mul f ui a).symm
  refine k (rd * rθ * (ui * a)) ?_
  rw [hθ, c.map_smulₛₗ, smul_eq_mul, map_mul, map_mul, map_mul]
  calc
    f z * f rd * (f rθ * c vs) = f rd * f rθ * (f z * c vs) := by
      rw [mul_comm (f z) (f rd), mul_assoc (f rd), ← mul_assoc (f z),
        mul_comm (f z) (f rθ), mul_assoc (f rθ), ← mul_assoc (f rd)]
    _ = f rd * f rθ * f (ui * a) := congrArg (f rd * f rθ * ·) hz

private lemma pow_le_pow_ideal {A : Type*} [CommRing A] {I J : Ideal A} (h : I ≤ J) (n : ℕ) :
    I ^ n ≤ J ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h

private lemma different_uniformizer_data (A F E B R : Type)
    [CommRing A] [IsPrincipalIdealRing A] [IsDedekindDomain A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Field E] [Algebra A E] [Algebra F E] [Algebra B E]
    [IsScalarTower A F E] [IsScalarTower A B E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [IsIntegralClosure B A E] [IsFractionRing B E]
    [Module.Finite A B] [Module.IsTorsionFree A B]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra A R] [Algebra B R] [IsScalarTower A B R]
    (v : IsDedekindDomain.HeightOneSpectrum B) [IsLocalization.AtPrime R v.asIdeal]
    (d : B) (hd : d ∈ differentIdeal A B)
    {PropGoal : Prop}
    (k : ∀ (s : R) (π : A) (u0 rd : R), Irreducible s → IsUnit u0 →
      1 ≤ v.asIdeal.ramificationIdx A →
      algebraMap A R π = s ^ v.asIdeal.ramificationIdx A * u0 →
      algebraMap B R d = s ^ (v.asIdeal.ramificationIdx A - 1) * rd → PropGoal) : PropGoal := by
  classical
  let P := v.asIdeal
  have : P.IsPrime := v.isPrime
  have : P.IsMaximal := v.isMaximal
  have hp_ne : P.under A ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot v.ne_bot
  have _ : (P.under A).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp_ne
  let p : Ideal A := P.under A
  obtain ⟨s, hs_irred⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmax_s : IsLocalRing.maximalIdeal R = Ideal.span {s} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer s).mp hs_irred
  let π : A := Submodule.IsPrincipal.generator p
  have hπ_span : p = Ideal.span {π} := (Submodule.IsPrincipal.span_singleton_generator p).symm
  let e : ℕ := P.ramificationIdx A
  have hp_map_ne : p.map (algebraMap A B) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr hp_ne
  have he_mult : e = multiplicity P (p.map (algebraMap A B)) :=
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P hp_map_ne
  have hfin_mult : FiniteMultiplicity P (p.map (algebraMap A B)) :=
    FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime v.ne_bot inferInstance) hp_map_ne
  have hPe_dvd : P ^ e ∣ p.map (algebraMap A B) :=
    he_mult.symm ▸ pow_multiplicity_dvd P (p.map (algebraMap A B))
  have hmap_pow (n : ℕ) (x : B) (hx : x ∈ P ^ n) : algebraMap B R x ∈ Ideal.span {s ^ n} := by
    have hm := ((Ideal.map_pow (algebraMap B R) P n).symm ▸
      pow_le_pow_ideal (IsLocalization.AtPrime.map_eq_maximalIdeal P R).le n)
        (Ideal.mem_map_of_mem _ hx)
    rwa [hmax_s, Ideal.span_singleton_pow] at hm
  obtain ⟨u0, hu0⟩ := Ideal.mem_span_singleton.mp
    (show algebraMap A R π ∈ Ideal.span {s ^ e} by
      rw [IsScalarTower.algebraMap_apply A B R]
      exact hmap_pow e _ (Ideal.le_of_dvd hPe_dvd
        (Ideal.mem_map_of_mem _ (hπ_span ▸ Ideal.subset_span (Set.mem_singleton _)))))
  obtain ⟨rd, hrd⟩ := Ideal.mem_span_singleton.mp
    (hmap_pow (e - 1) d (Ideal.le_of_dvd (pow_sub_one_dvd_differentIdeal_aux A F E P hp_ne hPe_dvd) hd))
  refine k s π u0 rd hs_irred ?_ ?_ hu0 hrd
  · refine IsLocalRing.notMem_maximalIdeal.mp fun hm ↦ ?_
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hmax_s ▸ hm)
    have hmem_m : algebraMap A R π ∈ (IsLocalRing.maximalIdeal R) ^ (e + 1) := by
      rw [hmax_s, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨w, by rw [hu0, hw, pow_succ, mul_assoc]⟩
    have h1 := IsLocalization.AtPrime.equivQuotMaximalIdealPow P R (e + 1)
    have hmem_B : algebraMap A B π ∈ P ^ (e + 1) :=
      Ideal.Quotient.eq_zero_iff_mem.mp <| h1.injective <| by
        have hcomm : h1 (Ideal.Quotient.mk (P ^ (e + 1)) (algebraMap A B π)) =
            Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ (e + 1))
              (algebraMap B R (algebraMap A B π)) := h1.commutes (algebraMap A B π)
        rw [map_zero, hcomm, ← IsScalarTower.algebraMap_apply A B R]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem_m
    exact (he_mult.symm ▸ hfin_mult.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)) <| by
      rw [Ideal.dvd_iff_le, hπ_span, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_le_iff_mem]
      exact hmem_B
  · exact he_mult.symm ▸ hfin_mult.le_multiplicity_of_pow_dvd <| by
      rw [pow_one, Ideal.dvd_iff_le]
      exact Ideal.map_le_iff_le_comap.mpr le_rfl

/-- Every element of a height-one local ring has valuation at most one. -/
private theorem valuation_localization_le_one
    {B E R : Type} [CommRing B] [IsDedekindDomain B] [Field E]
    [Algebra B E] [IsFractionRing B E] [CommRing R] [Algebra B R]
    (v : IsDedekindDomain.HeightOneSpectrum B) [IsLocalization.AtPrime R v.asIdeal]
    (f : R →+* E) (hf : ∀ b : B, f (algebraMap B R b) = algebraMap B E b) (r : R) :
    v.valuation E (f r) ≤ 1 := by
  obtain ⟨⟨num, den⟩, hnum⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl r
  have hmk : f r = IsLocalization.mk' E num
      ⟨den.1, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ den.2 (h0 ▸ v.asIdeal.zero_mem)⟩ := by
    rw [← hnum]
    refine (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm
    have hspec := congrArg f (IsLocalization.mk'_spec' R num den)
    rw [map_mul, hf, hf, mul_comm] at hspec
    exact hspec.symm
  rw [hmk, IsDedekindDomain.HeightOneSpectrum.valuation_of_mk',
    IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr den.2, div_one]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one v num

include hbParam in
/-- Pushing `D π` from `Polynomial LField` to `R` in the projection Kähler basis. -/
private lemma kaehler_D_poly_map_R {R : Type} [CommRing R]
    [Algebra KField R] [Algebra LField R] [Algebra (Polynomial LField) R]
    [IsScalarTower KField LField R] [IsScalarTower LField (Polynomial LField) R]
    [IsScalarTower KField (Polynomial LField) R] (π : Polynomial LField)
    {P : Prop}
    (k : ∀ c0 c1 : R,
      KaehlerDifferential.D KField R (algebraMap (Polynomial LField) R π) =
        c0 • KaehlerDifferential.D KField R (algebraMap LField R (u 0)) +
        c1 • KaehlerDifferential.D KField R (algebraMap LField R (u 1)) +
        algebraMap (Polynomial LField) R π.derivative •
          KaehlerDifferential.D KField R (algebraMap (Polynomial LField) R Polynomial.X) → P) : P := by
  let b := projectionKaehlerBasis KField LField bParam
  have hcoord2 : b.coord 2 =
      (projectionCoordinateDerivation KField LField bParam 2).liftKaehlerDifferential :=
    b.ext fun i ↦ by
      have hbi : b i = projectionKaehlerGens KField LField bParam i := by
        change projectionKaehlerBasis KField LField bParam i = _
        rw [projectionKaehlerBasis, Module.Basis.coe_mk]
      have hdual := (congrArg _ hbi).trans
        (projectionCoordinateDerivation_dual KField LField bParam 2 i)
      refine ((congrArg (fun f : _ →₀ _ ↦ f 2) (b.repr_self i)).trans
        (Finsupp.single_apply)).trans (hdual.trans ?_).symm
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i))) i
  have hrepr : KaehlerDifferential.D KField (Polynomial LField) π =
      b.repr (KaehlerDifferential.D KField (Polynomial LField) π) 0 • b 0 +
      b.repr (KaehlerDifferential.D KField (Polynomial LField) π) 1 • b 1 +
      π.derivative • b 2 := by
    have h2 : b.repr (KaehlerDifferential.D KField (Polynomial LField) π) 2 = π.derivative :=
      (LinearMap.congr_fun hcoord2 _).trans (Derivation.liftKaehlerDifferential_comp_D _ π)
    have hsum := (b.sum_repr (KaehlerDifferential.D KField (Polynomial LField) π)).symm
    rw [Fin.sum_univ_three, h2] at hsum
    exact hsum
  let m := KaehlerDifferential.map KField KField (Polynomial LField) R
  have hm01 (j : Fin 2) :
      m (KaehlerDifferential.map KField KField LField (Polynomial LField) (bParam j)) =
      KaehlerDifferential.D KField R (algebraMap LField R (u j)) :=
    (congrArg (m ∘ KaehlerDifferential.map KField KField LField (Polynomial LField)) (hbParam j)).trans <|
      (congrArg m (KaehlerDifferential.map_D KField KField LField (Polynomial LField) (u j))).trans <|
        (KaehlerDifferential.map_D KField KField (Polynomial LField) R _).trans <|
          congrArg (KaehlerDifferential.D KField R)
            (IsScalarTower.algebraMap_apply LField (Polynomial LField) R (u j)).symm
  have hm0 : m (b 0) = KaehlerDifferential.D KField R (algebraMap LField R (u 0)) :=
    (congrArg m (polyBasis_apply KField LField bParam 0)).trans (hm01 0)
  have hm1 : m (b 1) = KaehlerDifferential.D KField R (algebraMap LField R (u 1)) :=
    (congrArg m (polyBasis_apply KField LField bParam 1)).trans (hm01 1)
  have hm2 : m (b 2) =
      KaehlerDifferential.D KField R (algebraMap (Polynomial LField) R Polynomial.X) :=
    (congrArg m (polyBasis_apply KField LField bParam 2)).trans
      (KaehlerDifferential.map_D KField KField (Polynomial LField) R Polynomial.X)
  have hsm (c : Polynomial LField) (x : KaehlerDifferential KField (Polynomial LField)) :
      m (c • x) = algebraMap (Polynomial LField) R c • m x :=
    (m.map_smul c x).trans (algebraMap_smul R c (m x)).symm
  exact k (algebraMap (Polynomial LField) R (b.repr (KaehlerDifferential.D KField (Polynomial LField) π) 0))
    (algebraMap (Polynomial LField) R (b.repr (KaehlerDifferential.D KField (Polynomial LField) π) 1)) <|
    (KaehlerDifferential.map_D KField KField (Polynomial LField) R π).symm.trans <|
      (congrArg m hrepr).trans <|
        (m.map_add _ _).trans <| congrArg₂ (· + ·)
          ((m.map_add _ _).trans <| congrArg₂ (· + ·)
            ((hsm _ _).trans (congrArg (_ • ·) hm0))
            ((hsm _ _).trans (congrArg (_ • ·) hm1)))
          ((hsm _ _).trans (congrArg (_ • ·) hm2))

/-- Abstract tame DVR wedge estimate over an arbitrary module `M` and derivation `D`. -/
private lemma tame_dvr_wedge_coord_mem {K L R E M : Type}
    [CommRing K] [Field L] [CommRing R] [IsLocalRing R] [CommRing E]
    [Algebra K R] [Algebra L R] [AddCommGroup M] [Module K M] [Module R M]
    [IsScalarTower K R M]
    (p : ℕ) [CharP L p] (D : Derivation K R M)
    (du0 du1 dt : M) (s u0 rd πR dπR : R) (e : ℕ) (he : 1 ≤ e) (htame : ¬ p ∣ e)
    (hu0_unit : IsUnit u0) (hs_mem : s ∈ IsLocalRing.maximalIdeal R)
    (hspan : Submodule.span R (Set.range ![du0, du1, D s]) = ⊤)
    (hu0 : πR = s ^ e * u0) (c0 c1 : R)
    (hDπ_eq : D πR = c0 • du0 + c1 • du1 + dπR • dt)
    (toE : R →+* E) (coordR : ⋀[R]^3 M →ₛₗ[toE] E)
    (hcoord_t : coordR (exteriorPower.ιMulti R 3 ![du0, du1, dt]) = 1)
    (θ : ⋀[R]^3 M)
    {PropGoal : Prop} (k : ∀ wR : R, toE (s ^ (e - 1) * rd) * coordR θ = toE wR → PropGoal) :
    PropGoal := by
  have hDu0_mem : D u0 ∈ Submodule.span R (Set.range ![du0, du1, D s]) := by rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hDu0_mem
  obtain ⟨f, hf⟩ := hDu0_mem
  rw [Fin.sum_univ_three] at hf
  change f 0 • du0 + f 1 • du1 + f 2 • D s = D u0 at hf
  refine exteriorPower3_span_of_span3 ![du0, du1, D s] hspan θ fun rθ hrθ ↦
    coord_mul_mem toE coordR _ _ θ dπR ((e : R) * u0 + s * f 2) (s ^ (e - 1)) rd rθ
      (ramificationCoefficient_isUnit L R p htame hu0_unit hs_mem (f 2)) ?_ hcoord_t hrθ k
  have hD_rhs : D πR = (s ^ e * f 0) • du0 + (s ^ e * f 1) • du1 +
      (((e : R) * u0 + s * f 2) * s ^ (e - 1)) • D s := by
    have hse : s ^ e = s * s ^ (e - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
    have hcoeff : s ^ e * f 2 + u0 * (e : R) * s ^ (e - 1) =
        ((e : R) * u0 + s * f 2) * s ^ (e - 1) := by
      calc
        s ^ e * f 2 + u0 * (e : R) * s ^ (e - 1)
            = (s * s ^ (e - 1)) * f 2 + ((e : R) * u0) * s ^ (e - 1) := by
              rw [hse, mul_comm u0 (e : R)]
        _ = (s * f 2) * s ^ (e - 1) + ((e : R) * u0) * s ^ (e - 1) := by
              rw [mul_assoc s, mul_comm (s ^ (e - 1)) (f 2), ← mul_assoc s]
        _ = ((e : R) * u0 + s * f 2) * s ^ (e - 1) := by rw [add_comm, ← add_mul]
    rw [hu0, Derivation.leibniz, Derivation.leibniz_pow, ← hf,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, ← Nat.cast_smul_eq_nsmul R,
      smul_smul, smul_smul, add_assoc, ← add_smul, hcoeff]
  exact (wedge_last du0 du1 dt c0 c1 dπR).symm.trans <|
    (congrArg (fun v ↦ exteriorPower.ιMulti R 3 ![du0, du1, v]) (hDπ_eq.symm.trans hD_rhs)).trans
      (wedge_last du0 du1 (D s) (s ^ e * f 0) (s ^ e * f 1) (((e : R) * u0 + s * f 2) * s ^ (e - 1)))

include hbParam in
/-- Local different bound with explicit tame ramification and separable residue field. -/
private theorem valuation_different_mul_coord_le_one_of_tame
    {E B R : Type} [Field E] [Algebra KField E] [Algebra (RatFunc LField) E]
    [FiniteDimensional (RatFunc LField) E] [Algebra.IsSeparable (RatFunc LField) E]
    [Algebra (Polynomial LField) E] [IsScalarTower (Polynomial LField) (RatFunc LField) E]
    [IsScalarTower KField (Polynomial LField) E]
    [CommRing B] [IsDedekindDomain B]
    [Algebra KField B] [Algebra LField B] [Algebra (Polynomial LField) B] [Algebra B E]
    [IsScalarTower LField (Polynomial LField) B]
    [IsScalarTower KField B E] [IsScalarTower (Polynomial LField) B E]
    [IsIntegralClosure B (Polynomial LField) E] [IsFractionRing B E]
    [Module.Finite (Polynomial LField) B] [Module.IsTorsionFree (Polynomial LField) B]
    (coord : deRhamModule KField E 3 →ₗ[E] E)
    (hnorm : coord (deRhamMap (IsScalarTower.toAlgHom KField (Polynomial LField) E) 3
      ((polyBasis3 KField LField bParam) polyTopIdx)) = 1)
    (v : IsDedekindDomain.HeightOneSpectrum B)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra KField R] [Algebra LField R] [Algebra (Polynomial LField) R] [Algebra B R]
    [IsScalarTower KField LField R] [IsScalarTower LField (Polynomial LField) R]
    [IsScalarTower KField (Polynomial LField) R] [IsScalarTower KField B R]
    [IsScalarTower LField B R] [IsScalarTower (Polynomial LField) B R]
    [IsLocalization.AtPrime R v.asIdeal]
    [Algebra.IsSeparable LField (R ⧸ IsLocalRing.maximalIdeal R)]
    (htame : ¬ ℓ ∣ v.asIdeal.ramificationIdx (Polynomial LField))
    (ω : deRhamModule KField B 3) (d : B) (hd : d ∈ differentIdeal (Polynomial LField) B) :
    v.valuation E (algebraMap B E d *
      coord (deRhamMap (IsScalarTower.toAlgHom KField B E) 3 ω)) ≤ 1 := by
  have _ : IsPrincipalIdealRing (Polynomial LField) := EuclideanDomain.instIsPrincipalIdealRing
  have _ : IsDedekindDomain (Polynomial LField) :=
    IsPrincipalIdealRing.isDedekindDomain (Polynomial LField)
  let toE : R →ₐ[KField] E :=
    IsLocalization.liftAlgHom (M := v.asIdeal.primeCompl)
      (f := IsScalarTower.toAlgHom KField B E)
      (fun y ↦ IsUnit.mk0 _ fun h0 ↦
        y.2 ((IsFractionRing.injective B E (h0.trans (map_zero _).symm)) ▸ v.asIdeal.zero_mem))
  have htoE_B : ∀ b : B, toE (algebraMap B R b) = algebraMap B E b := fun b ↦
    IsLocalization.lift_eq _ b
  let coordR : deRhamModule KField R 3 →ₛₗ[toE.toRingHom] E :=
    { toFun := fun θ ↦ coord (deRhamMap toE 3 θ)
      map_add' := fun x y ↦ (congrArg coord (map_add _ x y)).trans (map_add coord _ _)
      map_smul' := fun r x ↦ (congrArg coord (deRhamMap_smul toE 3 r x)).trans
        (LinearMap.map_smul coord (toE r) _) }
  refine different_uniformizer_data (Polynomial LField) (RatFunc LField) E B R v d hd
    fun s π u0 rd hs_irred hu0_unit he_pos hu0 hrd ↦
    kaehler_D_poly_map_R KField LField bParam u hbParam π fun c0 c1 hDπ ↦
    tame_dvr_wedge_coord_mem (L := LField) ℓ (KaehlerDifferential.D KField R)
      (KaehlerDifferential.D KField R (algebraMap LField R (u 0)))
      (KaehlerDifferential.D KField R (algebraMap LField R (u 1)))
      (KaehlerDifferential.D KField R (algebraMap (Polynomial LField) R Polynomial.X))
      s u0 rd (algebraMap (Polynomial LField) R π) (algebraMap (Polynomial LField) R π.derivative)
      (v.asIdeal.ramificationIdx (Polynomial LField)) he_pos htame hu0_unit
      (((IsDiscreteValuationRing.irreducible_iff_uniformizer s).mp hs_irred).symm ▸
        Ideal.subset_span (Set.mem_singleton s))
      (by
        have _ : Algebra.FiniteType LField B :=
          Algebra.FiniteType.trans (R := LField) (S := Polynomial LField) (A := B) inferInstance inferInstance
        have _ : Module.Finite R (KaehlerDifferential LField R) := by
          have _ : Algebra.FormallyEtale B R :=
            Algebra.FormallyEtale.of_isLocalization v.asIdeal.primeCompl
          exact Module.Finite.equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale LField B R)
        exact kaehler_K_span_dvr KField LField bParam u hbParam hs_irred)
      hu0 c0 c1 hDπ toE.toRingHom coordR
      (by
        let fPR := IsScalarTower.toAlgHom KField (Polynomial LField) R
        have hstep (j : Fin 2) :
            kaehlerMap fPR (KaehlerDifferential.map KField KField LField (Polynomial LField) (bParam j)) =
              KaehlerDifferential.D KField R (algebraMap LField R (u j)) :=
          (congrArg (kaehlerMap fPR ∘ KaehlerDifferential.map KField KField LField (Polynomial LField))
            (hbParam j)).trans <|
            (congrArg (kaehlerMap fPR) (KaehlerDifferential.map_D KField KField LField (Polynomial LField) (u j))).trans <|
              (kaehlerMap_D fPR _).trans <|
                congrArg (KaehlerDifferential.D KField R)
                  (IsScalarTower.algebraMap_apply LField (Polynomial LField) R (u j)).symm
        have hωtR : exteriorPower.ιMulti R 3
            ![KaehlerDifferential.D KField R (algebraMap LField R (u 0)),
              KaehlerDifferential.D KField R (algebraMap LField R (u 1)),
              KaehlerDifferential.D KField R (algebraMap (Polynomial LField) R Polynomial.X)] =
            deRhamMap fPR 3 ((polyBasis3 KField LField bParam) polyTopIdx) :=
          (polyTop_map_of_eq KField LField bParam fPR (hstep 0) (hstep 1)).symm
        have hcomp : toE.comp fPR = IsScalarTower.toAlgHom KField (Polynomial LField) E :=
          AlgHom.ext fun f ↦
            (congrArg toE (IsScalarTower.algebraMap_apply (Polynomial LField) B R f)).trans <|
              (htoE_B _).trans (IsScalarTower.algebraMap_apply (Polynomial LField) B E f).symm
        exact (congrArg coord ((congrArg (deRhamMap toE 3) hωtR).trans <|
          (deRhamMap_comp_apply toE fPR 3 _).symm.trans
            (congrArg (fun g ↦ deRhamMap g 3 _) hcomp))).trans hnorm)
      (deRhamMap (IsScalarTower.toAlgHom KField B R) 3 ω)
      fun wR hwR ↦
        ((congrArg₂ (· * ·) ((htoE_B d).symm.trans (congrArg toE hrd))
          (congrArg coord <|
            (congrArg (fun g ↦ deRhamMap g 3 ω)
              (AlgHom.ext htoE_B : toE.comp (IsScalarTower.toAlgHom KField B R) =
                IsScalarTower.toAlgHom KField B E).symm).trans
              (deRhamMap_comp_apply toE (IsScalarTower.toAlgHom KField B R) 3 ω))).trans hwR).symm ▸
          valuation_localization_le_one v toE.toRingHom htoE_B wR

private lemma exists_preimage_of_surjective_tensor {A R E MA MR : Type*}
    [CommRing A] [CommRing R] [CommRing E] [Algebra A R] [Algebra A E]
    [AddCommGroup MA] [Module A MA] [AddCommGroup MR] [Module R MR]
    (f : R →+* E) (hf : ∀ a : A, f (algebraMap A R a) = algebraMap A E a)
    (g : (R ⊗[A] MA) →ₗ[R] MR) (hg : Function.Surjective g)
    (φ : MR →ₛₗ[f] E) (cA : MA → A)
    (ht : ∀ (r : R) (η : MA), φ (g (r ⊗ₜ[A] η)) = f r * algebraMap A E (cA η))
    (ω : MR) {P : Prop} (k : ∀ r : R, f r = φ ω → P) : P := by
  have hex : ∃ r : R, f r = φ ω := by
    clear k
    obtain ⟨t, rfl⟩ := hg ω
    induction t using TensorProduct.inductionOn with
    | tmul r η => exact ⟨r * algebraMap A R (cA η), by rw [map_mul, hf, ht]⟩
    | add x y hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      exact ⟨r + s, by rw [map_add, map_add, map_add, hr, hs]⟩
  obtain ⟨r, hr⟩ := hex
  exact k r hr

/-- The unramified alternative to the tame local different estimate. -/
private theorem valuation_different_mul_coord_le_one_of_formallyEtale
    {K A E B R : Type} [CommRing K] [CommRing A] [Field E]
    [Algebra K A] [Algebra K E] [Algebra A E] [IsScalarTower K A E]
    [CommRing B] [IsDedekindDomain B] [Algebra K B] [Algebra A B] [Algebra B E]
    [IsScalarTower K A B] [IsScalarTower K B E] [IsScalarTower A B E] [IsFractionRing B E]
    (cA : deRhamModule K A 3 → A)
    (coord : deRhamModule K E 3 →ₗ[E] E)
    (hcoord : ∀ η, coord (deRhamMap (IsScalarTower.toAlgHom K A E) 3 η) =
      algebraMap A E (cA η))
    (v : IsDedekindDomain.HeightOneSpectrum B)
    [CommRing R] [Algebra K R] [Algebra A R] [Algebra B R]
    [IsScalarTower K A R] [IsScalarTower K B R] [IsScalarTower A B R]
    [IsLocalization.AtPrime R v.asIdeal]
    [Algebra.FormallyEtale A R]
    (ω : deRhamModule K B 3) (d : B) :
    v.valuation E (algebraMap B E d *
      coord (deRhamMap (IsScalarTower.toAlgHom K B E) 3 ω)) ≤ 1 := by
  let f : R →ₐ[K] E :=
    IsLocalization.liftAlgHom (M := v.asIdeal.primeCompl)
      (f := IsScalarTower.toAlgHom K B E)
      (fun y ↦ IsUnit.mk0 _ fun h0 ↦
        y.2 ((IsFractionRing.injective B E (h0.trans (map_zero _).symm)) ▸ v.asIdeal.zero_mem))
  have hf (b : B) : f (algebraMap B R b) = algebraMap B E b := IsLocalization.lift_eq _ b
  have hA (P : A) : f (algebraMap A R P) = algebraMap A E P := by
    rw [IsScalarTower.algebraMap_apply A B R, hf, ← IsScalarTower.algebraMap_apply A B E]
  let coordR : deRhamModule K R 3 →ₛₗ[f.toRingHom] E :=
    { toFun := fun θ ↦ coord (deRhamMap f 3 θ)
      map_add' := fun x y ↦ (congrArg coord (map_add _ x y)).trans (map_add coord _ _)
      map_smul' := fun r x ↦ (congrArg coord (deRhamMap_smul f 3 r x)).trans
        (LinearMap.map_smul coord (f r) _) }
  refine exists_preimage_of_surjective_tensor f.toRingHom hA
    (deRhamModuleBaseChange K A R 3) (deRhamModuleBaseChange K A R 3).surjective
    coordR cA
    (fun r η ↦
      (congrArg (fun x ↦ coord (deRhamMap f 3 x)) (deRhamModuleBaseChange_tmul K A R 3 r η)).trans <|
        (congrArg coord (deRhamMap_smul f 3 r _)).trans <|
          (LinearMap.map_smul coord (f r) _).trans <|
            congrArg (f r * ·) <|
              (congrArg coord ((deRhamMap_comp_apply f (IsScalarTower.toAlgHom K A R) 3 η).symm.trans
                (congrArg (fun g ↦ deRhamMap g 3 η)
                  (AlgHom.ext hA : f.comp (IsScalarTower.toAlgHom K A R) =
                    IsScalarTower.toAlgHom K A E)))).trans (hcoord η))
    (deRhamMap (IsScalarTower.toAlgHom K B R) 3 ω)
    fun r hr ↦ ?_
  have heq : algebraMap B E d * coord (deRhamMap (IsScalarTower.toAlgHom K B E) 3 ω) =
      f (algebraMap B R d * r) :=
    (congrArg₂ (· * ·) (hf d).symm
      ((congrArg coord ((congrArg (fun g ↦ deRhamMap g 3 ω)
        (AlgHom.ext hf : f.comp (IsScalarTower.toAlgHom K B R) =
          IsScalarTower.toAlgHom K B E).symm).trans
        (deRhamMap_comp_apply f (IsScalarTower.toAlgHom K B R) 3 ω))).trans hr.symm)).trans
          (map_mul f _ _).symm
  exact heq.symm ▸ valuation_localization_le_one v f.toRingHom hf _

/-- At a point of small polynomial degree, the inertia bound gives the
separability needed for the local different argument. -/
private theorem closedResidue_isSeparable_of_degree_lt
    {B : Type} [CommRing B] [IsDedekindDomain B]
    [Algebra LField B] [Algebra (Polynomial LField) B] [IsScalarTower LField (Polynomial LField) B]
    [Module.Finite (Polynomial LField) B] [Module.Flat (Polynomial LField) B]
    [Module.IsTorsionFree (Polynomial LField) B]
    (v : IsDedekindDomain.HeightOneSpectrum B) (f : Polynomial LField)
    (hf : v.asIdeal.under (Polynomial LField) = Ideal.span {f}) (hdeg : f.natDegree < ℓ)
    (hB : Module.finrank (Polynomial LField) B < ℓ) :
    Algebra.IsSeparable LField
      (Localization.AtPrime v.asIdeal ⧸
        IsLocalRing.maximalIdeal (Localization.AtPrime v.asIdeal)) := by
  let P := v.asIdeal
  let Q := P.under (Polynomial LField)
  have : P.IsMaximal := v.isMaximal
  have hQ : Q ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot v.ne_bot
  have : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ
  let : Field (Polynomial LField ⧸ Q) := Ideal.Quotient.field Q
  let : Field (B ⧸ P) := Ideal.Quotient.field P
  have : Module.Finite LField (Polynomial LField ⧸ Ideal.span {f}) :=
    (AdjoinRoot.powerBasis fun hz ↦ hQ (by
      change v.asIdeal.under _ = ⊥; rw [hf, hz, Ideal.span_singleton_eq_bot])).finite
  have : Module.Finite LField (Polynomial LField ⧸ Q) :=
    Module.Finite.equiv (Ideal.quotientEquivAlgOfEq LField hf).symm.toLinearEquiv
  have : Algebra.IsSeparable LField (Polynomial LField ⧸ Q) :=
    isSeparable_of_finrank_lt LField ℓ (Polynomial LField ⧸ Q) <| by
      rw [(Ideal.quotientEquivAlgOfEq LField hf).toLinearEquiv.finrank_eq,
        finrank_quotient_span_eq_natDegree]
      exact hdeg
  have : IsScalarTower (Polynomial LField) (Polynomial LField ⧸ Q) (B ⧸ P) :=
    IsScalarTower.of_algebraMap_eq (R := Polynomial LField) (S := Polynomial LField ⧸ Q)
      (A := B ⧸ P) fun _ ↦ rfl
  have : IsScalarTower LField (Polynomial LField ⧸ Q) (B ⧸ P) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      congrArg (Ideal.Quotient.mk P) (IsScalarTower.algebraMap_apply LField (Polynomial LField) B x)
  have : Module.Finite (Polynomial LField ⧸ Q) (B ⧸ P) :=
    Module.Finite.of_restrictScalars_finite (Polynomial LField) (Polynomial LField ⧸ Q) (B ⧸ P)
  have : CharP (Polynomial LField ⧸ Q) ℓ :=
    (Algebra.charP_iff LField (Polynomial LField ⧸ Q) ℓ).mp inferInstance
  have : Algebra.IsSeparable (Polynomial LField ⧸ Q) (B ⧸ P) :=
    isSeparable_of_finrank_lt (Polynomial LField ⧸ Q) ℓ (B ⧸ P) <| by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal Q P]
      exact (inertiaDegree_le_finrank (Polynomial LField) B P).trans_lt hB
  have : Algebra.IsSeparable LField (B ⧸ P) :=
    Algebra.IsSeparable.trans LField (Polynomial LField ⧸ Q) (B ⧸ P)
  let e := (IsLocalization.AtPrime.equivQuotMaximalIdeal P
    (Localization.AtPrime P)).restrictScalars LField
  exact ⟨fun x ↦ (isSeparable_map_iff e.symm.toAlgHom e.symm.injective).mp
    (Algebra.IsSeparable.isSeparable LField (e.symm x))⟩

/-- The branch-polynomial degree bound applies to every closed point above
its zero locus, including after normalization. -/
private theorem closedResidue_isSeparable_at_branch
    {B : Type} [CommRing B] [IsDedekindDomain B]
    [Algebra LField B] [Algebra (Polynomial LField) B] [IsScalarTower LField (Polynomial LField) B]
    [Module.Finite (Polynomial LField) B] [Module.Flat (Polynomial LField) B]
    [Module.IsTorsionFree (Polynomial LField) B]
    (v : IsDedekindDomain.HeightOneSpectrum B) (g : Polynomial LField) (hg : g ≠ 0)
    (hdeg : g.natDegree < ℓ) (hB : Module.finrank (Polynomial LField) B < ℓ)
    (hv : g ∈ v.asIdeal.under (Polynomial LField)) :
    Algebra.IsSeparable LField
      (Localization.AtPrime v.asIdeal ⧸
        IsLocalRing.maximalIdeal (Localization.AtPrime v.asIdeal)) := by
  let f : Polynomial LField := Submodule.IsPrincipal.generator (v.asIdeal.under (Polynomial LField))
  have hf : v.asIdeal.under (Polynomial LField) = Ideal.span {f} :=
    (Submodule.IsPrincipal.span_singleton_generator _).symm
  exact closedResidue_isSeparable_of_degree_lt LField ℓ v f hf
    ((Polynomial.natDegree_le_of_dvd (by rwa [hf, Ideal.mem_span_singleton] at hv) hg).trans_lt hdeg) hB

private theorem trace_mem_of_different (A F B E : Type)
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field F] [CommRing B]
    [IsDedekindDomain B] [Field E] [Algebra A F] [IsFractionRing A F]
    [Algebra A B] [Algebra B E] [Algebra F E] [Algebra A E]
    [IsScalarTower A F E] [IsScalarTower A B E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [IsIntegralClosure B A E] [IsFractionRing B E] [Module.IsTorsionFree A B]
    (c : E) (hint : ∀ d ∈ differentIdeal A B,
      algebraMap B E d * c ∈ (algebraMap B E).range)
    {PropGoal : Prop} (k : ∀ P : A, Algebra.trace F E c = algebraMap A F P → PropGoal) :
    PropGoal := by
  let D := FractionalIdeal.dual A F (1 : FractionalIdeal (nonZeroDivisors B) E)
  have hdiff : (↑(differentIdeal A B) : FractionalIdeal (nonZeroDivisors B) E) = D⁻¹ :=
    coeIdeal_differentIdeal A F E B
  have hc : c ∈ D := by
    rw [← inv_inv D, ← hdiff]
    refine (FractionalIdeal.mem_inv_iff
      (hdiff.symm ▸ inv_ne_zero (FractionalIdeal.dual_ne_zero A F one_ne_zero))).mpr fun y hy ↦ ?_
    obtain ⟨d, hd, rfl⟩ := (FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp hy
    exact (FractionalIdeal.mem_one_iff (nonZeroDivisors B)).mpr
      (mul_comm c _ ▸ RingHom.mem_range.mp (hint d hd))
  have hmem := (FractionalIdeal.mem_dual (I := (1 : FractionalIdeal (nonZeroDivisors B) E))
    one_ne_zero).mp hc 1 (FractionalIdeal.one_mem_one (nonZeroDivisors B))
  rw [Algebra.traceForm_apply, mul_one] at hmem
  obtain ⟨P, hP⟩ := hmem
  exact k P hP.symm

include hbParam in
/-- Regularity of the differential trace for forms on any finite algebra mapping
into the extension, under the stated normalization and degree conditions. -/
private theorem topCoord_finiteDiffTrace_mem_polynomial_of_finite
    {E A₀ : Type} [Field E] [Algebra KField E] [Algebra (RatFunc LField) E]
    [IsScalarTower KField (RatFunc LField) E]
    [FiniteDimensional (RatFunc LField) E] [Algebra.IsSeparable (RatFunc LField) E]
    [Algebra LField E] [IsScalarTower KField LField E]
    [Algebra (Polynomial LField) E] [IsScalarTower LField (Polynomial LField) E]
    [IsScalarTower (Polynomial LField) (RatFunc LField) E]
    [IsScalarTower KField (Polynomial LField) E]
    [CommRing A₀] [Algebra KField A₀] [Algebra (Polynomial LField) A₀]
    [Module.Finite (Polynomial LField) A₀]
    (g : Polynomial LField) (hg : g ≠ 0) (hgdeg : g.natDegree < ℓ)
    (hdeg : Module.finrank (RatFunc LField) E < ℓ)
    (het : letI : CommRing (integralClosure (Polynomial LField) E) := inferInstance
      ∀ v : IsDedekindDomain.HeightOneSpectrum (integralClosure (Polynomial LField) E),
      g ∉ v.asIdeal.under (Polynomial LField) →
        Algebra.FormallyEtale (Polynomial LField) (Localization.AtPrime v.asIdeal))
    (φ : A₀ →ₐ[KField] E)
    (hφ : ∀ P : Polynomial LField,
      φ (algebraMap (Polynomial LField) A₀ P) = algebraMap (Polynomial LField) E P)
    (θ : deRhamModule KField A₀ 3) :
    ∃ P : Polynomial LField,
      projectionRatFuncTopCoord KField LField bParam
        (finiteDiffTrace KField (RatFunc LField) E 3 (deRhamMap φ 3 θ)) =
        algebraMap (Polynomial LField) (RatFunc LField) P := by
  classical
  let B := integralClosure (Polynomial LField) E
  let : CommRing B := inferInstance
  suffices hmain : ∀ ω : deRhamModule KField B 3,
      deRhamMap φ 3 θ = deRhamMap (IsScalarTower.toAlgHom KField B E) 3 ω →
      ∃ P : Polynomial LField,
        projectionRatFuncTopCoord KField LField bParam
          (finiteDiffTrace KField (RatFunc LField) E 3 (deRhamMap φ 3 θ)) =
          algebraMap (Polynomial LField) (RatFunc LField) P by
    let φR : A₀ →ₐ[Polynomial LField] E := { φ.toRingHom with commutes' := hφ }
    let φB : A₀ →ₐ[KField] B :=
      { toFun := fun a ↦ ⟨φ a, (Algebra.IsIntegral.isIntegral (R := Polynomial LField) a).map φR⟩
        map_one' := Subtype.ext (map_one φ)
        map_mul' := fun x y ↦ Subtype.ext (map_mul φ x y)
        map_zero' := Subtype.ext (map_zero φ)
        map_add' := fun x y ↦ Subtype.ext (map_add φ x y)
        commutes' := fun k ↦ Subtype.ext (φ.commutes k) }
    exact hmain (deRhamMap φB 3 θ) <|
      (congrArg (fun g ↦ deRhamMap g 3 θ) (AlgHom.ext fun _ ↦ rfl :
        (IsScalarTower.toAlgHom KField B E).comp φB = φ).symm).trans
        (deRhamMap_comp_apply (IsScalarTower.toAlgHom KField B E) φB 3 θ)
  intro ω hω
  have : FaithfulSMul (Polynomial LField) E :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial LField) E).mpr fun x y hxy ↦
      IsFractionRing.injective (Polynomial LField) (RatFunc LField) <|
        (algebraMap (RatFunc LField) E).injective <|
          (IsScalarTower.algebraMap_apply (Polynomial LField) (RatFunc LField) E x).symm.trans <|
            hxy.trans (IsScalarTower.algebraMap_apply (Polynomial LField) (RatFunc LField) E y)
  have _ : IsPrincipalIdealRing (Polynomial LField) := EuclideanDomain.instIsPrincipalIdealRing
  have _ : IsDedekindDomain (Polynomial LField) :=
    IsPrincipalIdealRing.isDedekindDomain (Polynomial LField)
  have _ : IsIntegralClosure B (Polynomial LField) E :=
    integralClosure.isIntegralClosure (Polynomial LField) E
  have _ : IsDedekindDomain B :=
    IsIntegralClosure.isDedekindDomain (Polynomial LField) (RatFunc LField) E B
  have _ : IsFractionRing B E :=
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial LField) (RatFunc LField) E B
  have _ : Module.Finite (Polynomial LField) B :=
    IsIntegralClosure.finite (Polynomial LField) (RatFunc LField) E B
  have _ : Module.IsTorsionFree (Polynomial LField) B :=
    IsIntegralClosure.isTorsionFree (Polynomial LField) E
  have _ : Algebra.FormallyEtale (RatFunc LField) E :=
    Algebra.FormallyEtale.of_isSeparable (RatFunc LField) E
  let coord : deRhamModule KField E 3 →ₗ[E] E :=
    finiteDiffTraceCoord KField (RatFunc LField) E 3 (ratFuncBasis3 KField LField bParam) polyTopIdx
  have hcoord_poly (η : deRhamModule KField (Polynomial LField) 3) :
      coord (deRhamMap (IsScalarTower.toAlgHom KField (Polynomial LField) E) 3 η) =
      algebraMap (Polynomial LField) E (projectionTopCoord KField LField bParam η) := by
    have hcomp : (IsScalarTower.toAlgHom KField (RatFunc LField) E).comp
        (IsScalarTower.toAlgHom KField (Polynomial LField) (RatFunc LField)) =
        IsScalarTower.toAlgHom KField (Polynomial LField) E :=
      AlgHom.ext fun P ↦ (IsScalarTower.algebraMap_apply (Polynomial LField) (RatFunc LField) E P).symm
    have h := finiteDiffTraceCoord_smul_map KField (RatFunc LField) E 3
      (ratFuncBasis3 KField LField bParam) polyTopIdx 1
      (deRhamMap (IsScalarTower.toAlgHom KField (Polynomial LField) (RatFunc LField)) 3 η)
    exact (congrArg coord ((congrArg (fun g ↦ deRhamMap g 3 η) hcomp.symm).trans <|
      (deRhamMap_comp_apply (IsScalarTower.toAlgHom KField (RatFunc LField) E)
        (IsScalarTower.toAlgHom KField (Polynomial LField) (RatFunc LField)) 3 η).trans
        (one_smul E _).symm)).trans <|
      h.trans <| (one_mul _).trans <|
        (congrArg (algebraMap (RatFunc LField) E)
          ((ratFuncBasis3_coord_top KField LField bParam _).trans
            (projectionRatFuncTopCoord_map_poly KField LField bParam η))).trans
          (IsScalarTower.algebraMap_apply (Polynomial LField) (RatFunc LField) E _).symm
  exact trace_mem_of_different (Polynomial LField) (RatFunc LField) B E
    (coord (deRhamMap (IsScalarTower.toAlgHom KField B E) 3 ω))
    (fun d hd ↦
      IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one E _ fun v ↦ by
        by_cases hv : g ∈ v.asIdeal.under (Polynomial LField)
        · have hB : Module.finrank (Polynomial LField) B < ℓ :=
            (IsFractionRing.finrank_eq (Polynomial LField) (RatFunc LField) B E).symm ▸ hdeg
          have : Algebra.IsSeparable LField
              (Localization.AtPrime v.asIdeal ⧸
                IsLocalRing.maximalIdeal (Localization.AtPrime v.asIdeal)) :=
            closedResidue_isSeparable_at_branch LField ℓ v g hg hgdeg hB hv
          have : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
            IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B v.ne_bot _
          exact valuation_different_mul_coord_le_one_of_tame KField LField bParam u hbParam ℓ
            (B := B) (R := Localization.AtPrime v.asIdeal) coord
            ((hcoord_poly _).trans <|
              (congrArg (algebraMap (Polynomial LField) E)
                ((congrArg (fun f : _ →₀ _ ↦ f polyTopIdx)
                  ((polyBasis3 KField LField bParam).repr_self polyTopIdx)).trans
                    Finsupp.single_eq_same)).trans (map_one _))
            v (ramificationIndex_not_dvd_of_finrank_lt (Polynomial LField) B ℓ hB v.asIdeal)
            ω d hd
        · have : Algebra.FormallyEtale (Polynomial LField) (Localization.AtPrime v.asIdeal) := het v hv
          exact valuation_different_mul_coord_le_one_of_formallyEtale
            (K := KField) (A := Polynomial LField) (B := B) (R := Localization.AtPrime v.asIdeal)
            (projectionTopCoord KField LField bParam) coord hcoord_poly v ω d)
    fun P hP ↦ ⟨P, (congrArg (fun x ↦ projectionRatFuncTopCoord KField LField bParam
      (finiteDiffTrace KField (RatFunc LField) E 3 x)) hω).trans <|
        (ratFuncBasis3_coord_top KField LField bParam _).symm.trans <|
          (coord_finiteDiffTrace_eq_trace_coord KField (RatFunc LField) E 3
            (ratFuncBasis3 KField LField bParam) polyTopIdx _).trans hP⟩

end Internal

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (¬ (ℓ : ℤ) ∣ dPhi_sub_Z.det)]

private def polyBasis3 :=
  Internal.polyBasis3 (GenericFieldModP ℓ) (PfaffianFieldModP ℓ) (pfaffianKaehlerBasisModP ℓ)

def ratFuncBasis3 :
    Module.Basis (Set.powersetCard (Fin 3) 3) (RatFunc (PfaffianFieldModP ℓ))
      (deRhamModule (GenericFieldModP ℓ) (RatFunc (PfaffianFieldModP ℓ)) 3) :=
  Internal.ratFuncBasis3 (GenericFieldModP ℓ) (PfaffianFieldModP ℓ) (pfaffianKaehlerBasisModP ℓ)

lemma ratFuncBasis3_coord_top
    (ω : deRhamModule (GenericFieldModP ℓ) (RatFunc (PfaffianFieldModP ℓ)) 3) :
    (ratFuncBasis3 ℓ).coord polyTopIdx ω =
      projectionRatFuncTopCoord (GenericFieldModP ℓ) (PfaffianFieldModP ℓ)
        (pfaffianKaehlerBasisModP ℓ) ω :=
  Internal.ratFuncBasis3_coord_top (GenericFieldModP ℓ) (PfaffianFieldModP ℓ)
    (pfaffianKaehlerBasisModP ℓ) ω

def ratFuncTopForm :
    deRhamModule (GenericFieldModP ℓ) (RatFunc (PfaffianFieldModP ℓ)) 3 :=
  (ratFuncBasis3 ℓ) polyTopIdx

lemma ratFuncTopForm_eq_map :
    ratFuncTopForm ℓ =
      deRhamMap (IsScalarTower.toAlgHom (GenericFieldModP ℓ)
        (Polynomial (PfaffianFieldModP ℓ)) (RatFunc (PfaffianFieldModP ℓ))) 3
        ((polyBasis3 ℓ) polyTopIdx) :=
  Internal.ratFuncTopForm_eq_map (GenericFieldModP ℓ) (PfaffianFieldModP ℓ)
    (pfaffianKaehlerBasisModP ℓ)

lemma ratFuncTopForm_eq_iota :
    ratFuncTopForm ℓ =
      exteriorPower.ιMulti (RatFunc (PfaffianFieldModP ℓ)) 3
        ![KaehlerDifferential.D (GenericFieldModP ℓ) (RatFunc (PfaffianFieldModP ℓ))
            (algebraMap (MvPolynomial (Fin 42) (ZMod ℓ)) (RatFunc (PfaffianFieldModP ℓ))
              (MvPolynomial.X (40 : Fin 42))),
          KaehlerDifferential.D (GenericFieldModP ℓ) (RatFunc (PfaffianFieldModP ℓ))
            (algebraMap (MvPolynomial (Fin 42) (ZMod ℓ)) (RatFunc (PfaffianFieldModP ℓ))
              (MvPolynomial.X (41 : Fin 42))),
          KaehlerDifferential.D (GenericFieldModP ℓ) (RatFunc (PfaffianFieldModP ℓ))
            (algebraMap (Polynomial (PfaffianFieldModP ℓ)) (RatFunc (PfaffianFieldModP ℓ))
              Polynomial.X)] :=
  Internal.ratFuncTopForm_eq_iota_of_eq (GenericFieldModP ℓ) (PfaffianFieldModP ℓ)
    (pfaffianKaehlerBasisModP ℓ)
    (pfaffianKaehlerBasisModP_apply ℓ 0) (pfaffianKaehlerBasisModP_apply ℓ 1)
    (IsScalarTower.algebraMap_apply (MvPolynomial (Fin 42) (ZMod ℓ)) (PfaffianFieldModP ℓ)
      (RatFunc (PfaffianFieldModP ℓ)) (MvPolynomial.X 40)).symm
    (IsScalarTower.algebraMap_apply (MvPolynomial (Fin 42) (ZMod ℓ)) (PfaffianFieldModP ℓ)
      (RatFunc (PfaffianFieldModP ℓ)) (MvPolynomial.X 41)).symm

theorem topCoord_finiteDiffTrace_mem_polynomial_of_finite
    {E A₀ : Type} [Field E] [Algebra (GenericFieldModP ℓ) E]
    [Algebra (RatFunc (PfaffianFieldModP ℓ)) E]
    [IsScalarTower (GenericFieldModP ℓ) (RatFunc (PfaffianFieldModP ℓ)) E]
    [FiniteDimensional (RatFunc (PfaffianFieldModP ℓ)) E]
    [Algebra.IsSeparable (RatFunc (PfaffianFieldModP ℓ)) E]
    [Algebra (PfaffianFieldModP ℓ) E]
    [IsScalarTower (GenericFieldModP ℓ) (PfaffianFieldModP ℓ) E]
    [IsScalarTower (PfaffianFieldModP ℓ) (RatFunc (PfaffianFieldModP ℓ)) E]
    [Algebra (Polynomial (PfaffianFieldModP ℓ)) E]
    [IsScalarTower (PfaffianFieldModP ℓ) (Polynomial (PfaffianFieldModP ℓ)) E]
    [IsScalarTower (Polynomial (PfaffianFieldModP ℓ)) (RatFunc (PfaffianFieldModP ℓ)) E]
    [IsScalarTower (GenericFieldModP ℓ) (Polynomial (PfaffianFieldModP ℓ)) E]
    [CommRing A₀] [Algebra (GenericFieldModP ℓ) A₀]
    [Algebra (Polynomial (PfaffianFieldModP ℓ)) A₀]
    [Module.Finite (Polynomial (PfaffianFieldModP ℓ)) A₀]
    (g : Polynomial (PfaffianFieldModP ℓ)) (hg : g ≠ 0) (hgdeg : g.natDegree < ℓ)
    (hdeg : Module.finrank (RatFunc (PfaffianFieldModP ℓ)) E < ℓ)
    (het : letI : CommRing (integralClosure (Polynomial (PfaffianFieldModP ℓ)) E) := inferInstance
      ∀ v : IsDedekindDomain.HeightOneSpectrum (integralClosure (Polynomial (PfaffianFieldModP ℓ)) E),
      g ∉ v.asIdeal.under (Polynomial (PfaffianFieldModP ℓ)) →
        Algebra.FormallyEtale (Polynomial (PfaffianFieldModP ℓ)) (Localization.AtPrime v.asIdeal))
    (φ : A₀ →ₐ[GenericFieldModP ℓ] E)
    (hφ : ∀ P : Polynomial (PfaffianFieldModP ℓ),
      φ (algebraMap (Polynomial (PfaffianFieldModP ℓ)) A₀ P) =
        algebraMap (Polynomial (PfaffianFieldModP ℓ)) E P)
    (θ : deRhamModule (GenericFieldModP ℓ) A₀ 3) :
    ∃ P : Polynomial (PfaffianFieldModP ℓ),
      projectionRatFuncTopCoord (GenericFieldModP ℓ) (PfaffianFieldModP ℓ)
        (pfaffianKaehlerBasisModP ℓ)
        (finiteDiffTrace (GenericFieldModP ℓ) (RatFunc (PfaffianFieldModP ℓ)) E 3
          (deRhamMap φ 3 θ)) =
        algebraMap (Polynomial (PfaffianFieldModP ℓ)) (RatFunc (PfaffianFieldModP ℓ)) P :=
  Internal.topCoord_finiteDiffTrace_mem_polynomial_of_finite
    (GenericFieldModP ℓ) (PfaffianFieldModP ℓ) (pfaffianKaehlerBasisModP ℓ)
    (fun i ↦ algebraMap (MvPolynomial (Fin 42) (ZMod ℓ)) (PfaffianFieldModP ℓ)
      (MvPolynomial.X (Fin.natAdd 40 i)))
    (pfaffianKaehlerBasisModP_apply ℓ) ℓ g hg hgdeg hdeg het φ hφ θ

theorem projectionExpand_finiteDiffTrace_regular_of_finite
    {E A₀ : Type} [Field E] [Algebra (GenericFieldModP ℓ) E]
    [Algebra (RatFunc (PfaffianFieldModP ℓ)) E]
    [IsScalarTower (GenericFieldModP ℓ) (RatFunc (PfaffianFieldModP ℓ)) E]
    [FiniteDimensional (RatFunc (PfaffianFieldModP ℓ)) E]
    [Algebra.IsSeparable (RatFunc (PfaffianFieldModP ℓ)) E]
    [Algebra (PfaffianFieldModP ℓ) E]
    [IsScalarTower (GenericFieldModP ℓ) (PfaffianFieldModP ℓ) E]
    [IsScalarTower (PfaffianFieldModP ℓ) (RatFunc (PfaffianFieldModP ℓ)) E]
    [Algebra (Polynomial (PfaffianFieldModP ℓ)) E]
    [IsScalarTower (PfaffianFieldModP ℓ) (Polynomial (PfaffianFieldModP ℓ)) E]
    [IsScalarTower (Polynomial (PfaffianFieldModP ℓ)) (RatFunc (PfaffianFieldModP ℓ)) E]
    [IsScalarTower (GenericFieldModP ℓ) (Polynomial (PfaffianFieldModP ℓ)) E]
    [CommRing A₀] [Algebra (GenericFieldModP ℓ) A₀]
    [Algebra (Polynomial (PfaffianFieldModP ℓ)) A₀]
    [Module.Finite (Polynomial (PfaffianFieldModP ℓ)) A₀]
    (g : Polynomial (PfaffianFieldModP ℓ)) (hg : g ≠ 0) (hgdeg : g.natDegree < ℓ)
    (hdeg : Module.finrank (RatFunc (PfaffianFieldModP ℓ)) E < ℓ)
    (het : letI : CommRing (integralClosure (Polynomial (PfaffianFieldModP ℓ)) E) := inferInstance
      ∀ v : IsDedekindDomain.HeightOneSpectrum (integralClosure (Polynomial (PfaffianFieldModP ℓ)) E),
      g ∉ v.asIdeal.under (Polynomial (PfaffianFieldModP ℓ)) →
        Algebra.FormallyEtale (Polynomial (PfaffianFieldModP ℓ)) (Localization.AtPrime v.asIdeal))
    (φ : A₀ →ₐ[GenericFieldModP ℓ] E)
    (hφ : ∀ P : Polynomial (PfaffianFieldModP ℓ),
      φ (algebraMap (Polynomial (PfaffianFieldModP ℓ)) A₀ P) =
        algebraMap (Polynomial (PfaffianFieldModP ℓ)) E P)
    (θ : deRhamModule (GenericFieldModP ℓ) A₀ 3) (n : ℤ) (hn : n < 0) :
    (projectionRatFuncExpand (GenericFieldModP ℓ) (PfaffianFieldModP ℓ)
      (pfaffianKaehlerBasisModP ℓ)
      (finiteDiffTrace (GenericFieldModP ℓ) (RatFunc (PfaffianFieldModP ℓ)) E 3
        (deRhamMap φ 3 θ))).coeff n = 0 :=
  Internal.projectionRatFuncExpand_coeff_eq_zero_of_exists
    (GenericFieldModP ℓ) (PfaffianFieldModP ℓ) (pfaffianKaehlerBasisModP ℓ) _
    (topCoord_finiteDiffTrace_mem_polynomial_of_finite ℓ g hg hgdeg hdeg het φ hφ θ) n hn

end TameProjection

end QcrCartierClosing
