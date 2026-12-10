import Proposal.QcrMonomials
import Proposal.QcrEtaleCharts
import Proposal.QcrHodgeFrame
import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.CechHodge
import HodgeComputer.Constructions.CechDeRham.CartierPolynomial
import HodgeComputer.Constructions.CechDeRham.CartierEtale
import HodgeComputer.Constructions.CechDeRham.CechCartier
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Field.ZMod

/-!
# Characteristic-`p` Cartier lifts and `33 × 33` Cartier matrices on `X_F`

Over any commutative ring `R` of prime characteristic `p`, this module establishes:
1. Relative Frobenius squares (`HasEtaleFrobSquare`) on all 30 Jacobian charts
   `etaleChartRing F ia`, all pairwise overlaps `overlapRing F ia jb`, and all
   triple overlaps `tripleOverlapRing F ia jb kc`, together with canonical
   `R`-algebra identifications of their relative Frobenius twists with the
   corresponding rings of `F⁽ᵖ⁾ = MvPolynomial.map (frobenius R p) F`.
2. Natural local Cartier operators `chartCartier`, `overlapCartier`, and
   `tripleCartier`, commuting with `resLeft`, `resRight`, `overlapToTriple*`,
   `tauEtaleChart`, `tauOverlap`, and arbitrary base-change ring homomorphisms
   `ψ : R →+* S` between characteristic-`p` rings.
3. Vanishing of `chartCartier` on every `phi F ia P` (`P ∈ NumeratorSector`) via
   `QcrEtaleCharts.top_char_vanishing_charts`, existence of local 3-form
   primitives `ξ ia` with `d ξ = φ`, and closed 3-form Čech 1-cocycle lifts
   `β = γ - δ ξ` (`ClosedCartierLift`) together with change-of-primitive,
   change-of-coboundary, and base-change theorems.
4. The ambient 30-open Čech cohomology module `H1Omega3 R F hF`, the
   primitive-independent Cartier operator `cartierOnH1`, the `33 × 33` Cartier
   matrix interface `HasCartierMatrix`, base-change compatibility, and openness
   of ordinarity (`det_ne_zero_of_specialization`, plus `IsDomain (Rloc (ZMod p))`
   and Fermat specialization).
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierLift

open MvPolynomial QcrMonomials QcrEtaleCharts QcrHodgeFrame
open HodgeComputer.CechDeRham
open scoped BigOperators

universe u

/-! ## Section 1: Frobenius-twisted hypersurface polynomials -/

section FrobPoly

variable {R : Type u} [CommRing R]

/-- The coefficient-wise `p`-th power twist `F⁽ᵖ⁾` of a homogeneous polynomial. -/
def frobPoly (p : ℕ) [CharP R p] [Fact p.Prime] (F : MvPolynomial (Fin 6) R) :
    MvPolynomial (Fin 6) R :=
  MvPolynomial.map (frobenius R p) F

theorem frobPoly_homogeneous (p : ℕ) [CharP R p] [Fact p.Prime]
    {F : MvPolynomial (Fin 6) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (frobPoly p F).IsHomogeneous d :=
  hF.map (frobenius R p)

theorem frobPoly_tau (p : ℕ) [CharP R p] [Fact p.Prime]
    {F : MvPolynomial (Fin 6) R} (hτ : tauPolynomial R F = F) :
    tauPolynomial R (frobPoly p F) = frobPoly p F := by
  rw [frobPoly, tauPolynomial_map, hτ]

/-- Smoothness witnesses transport along any base-ring homomorphism. -/
theorem smoothWitness_map {S : Type*} [CommRing S] (ψ : R →+* S)
    {F : MvPolynomial (Fin 6) R} (hs : SmoothWitness F) :
    SmoothWitness (MvPolynomial.map ψ F) := by
  obtain ⟨N, hN⟩ := hs
  refine ⟨N, fun k ↦ ?_⟩
  have hle : Ideal.map (MvPolynomial.map ψ) (jacobianIdeal F) ≤
      jacobianIdeal (MvPolynomial.map ψ F) := by
    rw [jacobianIdeal, Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [← pderiv_map]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hmem : MvPolynomial.map ψ (X k ^ N) ∈ Ideal.map (MvPolynomial.map ψ) (jacobianIdeal F) :=
    Ideal.mem_map_of_mem _ (hN k)
  simpa only [map_pow, map_X] using hle hmem

theorem frobPoly_smoothWitness (p : ℕ) [CharP R p] [Fact p.Prime]
    {F : MvPolynomial (Fin 6) R} (hs : SmoothWitness F) :
    SmoothWitness (frobPoly p F) :=
  smoothWitness_map (frobenius R p) hs

theorem frobPoly_frameMinorDet (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) :
    frameMinorDet (frobPoly p F) = (frameMinorDet F) ^ p := by
  rw [frobPoly, frameMinorDet_map, frobenius_def]

theorem frobPoly_frameMinorDet_isUnit (p : ℕ) [CharP R p] [Fact p.Prime]
    {F : MvPolynomial (Fin 6) R} (hu : IsUnit (frameMinorDet F)) :
    IsUnit (frameMinorDet (frobPoly p F)) := by
  rw [frobPoly_frameMinorDet]
  exact hu.pow p

theorem frobPoly_jacobianRelation_sector (p : ℕ) [CharP R p] [Fact p.Prime]
    {F : MvPolynomial (Fin 6) R}
    (hsec : ∀ r : Fin 4, NumeratorSector (jacobianRelation F r)) (r : Fin 4) :
    NumeratorSector (jacobianRelation (frobPoly p F) r) := by
  rw [frobPoly, jacobianRelation_map]
  exact (hsec r).map (frobenius R p)

theorem frobPoly_map {S : Type*} [CommRing S] (p : ℕ) [Fact p.Prime]
    [CharP R p] [CharP S p] (ψ : R →+* S) (F : MvPolynomial (Fin 6) R) :
    frobPoly p (MvPolynomial.map ψ F) = MvPolynomial.map ψ (frobPoly p F) := by
  rw [frobPoly, frobPoly, MvPolynomial.map_map, MvPolynomial.map_map]
  have h : (frobenius S p).comp ψ = ψ.comp (frobenius R p) := by
    ext r
    simp [frobenius_def]
  rw [h]

theorem frobPoly_fermat (p : ℕ) [CharP R p] [Fact p.Prime] :
    frobPoly p (fermatF R) = fermatF R := by
  simp [frobPoly, fermatF]

theorem map_orbitPoly {S : Type*} [CommRing S] (ψ : R →+* S) (a : Tuple) :
    MvPolynomial.map ψ (orbitPoly R a) = orbitPoly S a := by
  simp [orbitPoly]

theorem map_fermatF {S : Type*} [CommRing S] (ψ : R →+* S) :
    MvPolynomial.map ψ (fermatF R) = fermatF S := by
  simp [fermatF]

theorem map_dehomog {S : Type*} [CommRing S] (ψ : R →+* S) (a : Fin 6)
    (P : MvPolynomial (Fin 6) R) :
    MvPolynomial.map ψ (dehomog a P) = dehomog a (MvPolynomial.map ψ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [dehomog]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    by_cases hka : k = a
    · subst hka; simp [hP]
    · simp only [map_mul, hP, dehomog_X_ne a ⟨k, hka⟩, map_X]

end FrobPoly

/-! ## Section 2: General Frobenius-square transport and `FrobTwist` equivalences -/

section GeneralFrobSquare

variable {R : Type u} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]

/-- Transport `HasEtaleFrobSquare` across `R`-algebra equivalences on source and target. -/
theorem hasEtaleFrobSquare_of_equiv {P P' A A' : Type u}
    [CommRing P] [Algebra R P] [CommRing P'] [Algebra R P']
    [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
    (φ : P →ₐ[R] A) (hφ : HasEtaleFrobSquare R p φ)
    (eP : P' ≃ₐ[R] P) (eA : A ≃ₐ[R] A')
    (ψ : P' →ₐ[R] A') (hψ : ∀ x, ψ x = eA (φ (eP x))) :
    HasEtaleFrobSquare R p ψ := by
  have := hφ
  have hcomp : eA.toAlgHom.comp φ = ψ.comp eP.symm.toAlgHom := by
    ext x
    simp [hψ]
  let Tmap : EtaleFrobTensor R p φ →+* EtaleFrobTensor R p ψ :=
    EtaleFrobTensor.lift R p φ
      ((EtaleFrobTensor.includeLeft R p ψ).comp (FrobTwist.map eA.toAlgHom).toRingHom)
      ((EtaleFrobTensor.includeRight R p ψ).comp eP.symm.toRingHom)
      (fun c ↦ by
        change EtaleFrobTensor.includeLeft R p ψ
            (FrobTwist.map eA.toAlgHom (FrobTwist.map φ c)) =
          EtaleFrobTensor.includeRight R p ψ (eP.symm (relFrob R p P c))
        rw [← AlgHom.comp_apply, ← FrobTwist.map_comp, hcomp, FrobTwist.map_comp,
          AlgHom.comp_apply, EtaleFrobTensor.includeLeft_map]
        congr 1
        exact AlgHom.congr_fun (FrobTwist.relFrob_natural eP.symm.toAlgHom) c)
  have hTmap_nat (z : EtaleFrobTensor R p φ) :
      etaleFrobeniusMap R p ψ (Tmap z) = eA (etaleFrobeniusMap R p φ z) := by
    induction z using EtaleFrobTensor.induction_on with
    | pure a b =>
      change etaleFrobeniusMap R p ψ
          (EtaleFrobTensor.includeLeft R p ψ (FrobTwist.map eA.toAlgHom a) *
            EtaleFrobTensor.includeRight R p ψ (eP.symm b)) =
        eA (relFrob R p A a * φ b)
      rw [← EtaleFrobTensor.tmul_eq_mul, etaleFrobeniusMap_tmul, map_mul,
        hψ (eP.symm b), eP.apply_symm_apply]
      congr 1
      exact AlgHom.congr_fun (FrobTwist.relFrob_natural eA.toAlgHom) a
    | add x y hx hy => simp only [map_add, hx, hy]
  let e := etaleFrobeniusEquiv R p φ
  let s : A' →+* EtaleFrobTensor R p ψ := Tmap.comp (e.symm.toRingHom.comp eA.symm.toRingHom)
  apply hasEtaleFrobSquare_of_section R p ψ s
  · intro a'
    change etaleFrobeniusMap R p ψ (Tmap (e.symm (eA.symm a'))) = a'
    rw [hTmap_nat]
    change eA (e (e.symm (eA.symm a'))) = a'
    rw [e.apply_symm_apply, eA.apply_symm_apply]
  · intro b'
    have he : e.symm (φ (eP b')) = EtaleFrobTensor.includeRight R p φ (eP b') := by
      apply e.injective
      rw [e.apply_symm_apply]
      change φ (eP b') = relFrob R p A 1 * φ (eP b')
      rw [map_one, one_mul]
    change Tmap (e.symm (eA.symm (ψ b'))) = EtaleFrobTensor.includeRight R p ψ b'
    rw [hψ b', eA.symm_apply_apply, he]
    change Tmap (EtaleFrobTensor.tmul R p φ 1 (eP b')) = _
    simp only [Tmap, EtaleFrobTensor.lift_tmul, map_one, one_mul, RingHom.comp_apply]
    exact congrArg (EtaleFrobTensor.includeRight R p ψ) (eP.symm_apply_apply b')

/-- Localizing `Localization.Away d₁` further to `Localization.Away (d₁ * d₂)` preserves
`HasEtaleFrobSquare`. -/
theorem hasEtaleFrobSquare_away_mul {P A : Type u}
    [CommRing P] [Algebra R P] [CommRing A] [Algebra R A]
    (d₁ d₂ : A) (φ : P →ₐ[R] Localization.Away d₁) (hφ : HasEtaleFrobSquare R p φ)
    (f : Localization.Away d₁ →ₐ[R] Localization.Away (d₁ * d₂))
    (hf : ∀ x : A, f (algebraMap A (Localization.Away d₁) x) =
      algebraMap A (Localization.Away (d₁ * d₂)) x) :
    HasEtaleFrobSquare R p (f.comp φ) := by
  have := hφ
  let A₁ := Localization.Away d₁
  let A₁₂ := Localization.Away (d₁ * d₂)
  let d₂' : A₁ := algebraMap A A₁ d₂
  let L := Localization.Away d₂'
  have hd₁₂_unit : IsUnit (algebraMap A A₁₂ (d₁ * d₂)) :=
    IsLocalization.Away.algebraMap_isUnit (d₁ * d₂)
  rw [map_mul, IsUnit.mul_iff] at hd₁₂_unit
  have hd₂'_unit : IsUnit (f d₂') := by
    rw [show f d₂' = algebraMap A A₁₂ d₂ from hf d₂]
    exact hd₁₂_unit.2
  let fwd : L →ₐ[R] A₁₂ := IsLocalization.Away.liftAlgHom d₂' (f := f) hd₂'_unit
  have hL_d₁ : IsUnit (algebraMap A₁ L (algebraMap A A₁ d₁)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := A₁) d₁).map (algebraMap A₁ L)
  have hL_d₂ : IsUnit (algebraMap A₁ L (algebraMap A A₁ d₂)) :=
    IsLocalization.Away.algebraMap_isUnit (S := L) d₂'
  let baseL : A →ₐ[R] L :=
    (IsScalarTower.toAlgHom R A₁ L).comp (IsScalarTower.toAlgHom R A A₁)
  have hL_mul : IsUnit (baseL (d₁ * d₂)) := by
    change IsUnit (algebraMap A₁ L (algebraMap A A₁ (d₁ * d₂)))
    rw [map_mul, map_mul]
    exact hL_d₁.mul hL_d₂
  let bwd : A₁₂ →ₐ[R] L := IsLocalization.Away.liftAlgHom (d₁ * d₂) (f := baseL) hL_mul
  have hleft : bwd.comp fwd = AlgHom.id R L := by
    apply IsLocalization.algHom_ext (Submonoid.powers d₂')
    apply IsLocalization.algHom_ext (Submonoid.powers d₁)
    ext x
    change bwd (fwd (algebraMap A₁ L (algebraMap A A₁ x))) = algebraMap A₁ L (algebraMap A A₁ x)
    rw [show fwd (algebraMap A₁ L (algebraMap A A₁ x)) = f (algebraMap A A₁ x) from
      IsLocalization.Away.lift_eq d₂' hd₂'_unit _, hf x]
    exact IsLocalization.Away.lift_eq (d₁ * d₂) hL_mul x
  have hright : fwd.comp bwd = AlgHom.id R A₁₂ := by
    apply IsLocalization.algHom_ext (Submonoid.powers (d₁ * d₂))
    ext x
    change fwd (bwd (algebraMap A A₁₂ x)) = algebraMap A A₁₂ x
    rw [show bwd (algebraMap A A₁₂ x) = algebraMap A₁ L (algebraMap A A₁ x) from
      IsLocalization.Away.lift_eq (d₁ * d₂) hL_mul x]
    rw [show fwd (algebraMap A₁ L (algebraMap A A₁ x)) = f (algebraMap A A₁ x) from
      IsLocalization.Away.lift_eq d₂' hd₂'_unit _, hf x]
  let e : L ≃ₐ[R] A₁₂ := AlgEquiv.ofAlgHom fwd bwd hright hleft
  refine hasEtaleFrobSquare_of_equiv p ((Algebra.algHom R A₁ L).comp φ)
    (hasEtaleFrobSquare_away R p φ d₂')
    (AlgEquiv.refl : P ≃ₐ[R] P) e (f.comp φ) (fun x ↦ ?_)
  change f (φ x) = fwd (algebraMap A₁ L (φ x))
  exact (IsLocalization.Away.lift_eq d₂' hd₂'_unit (φ x)).symm

/-- Copy of an `R`-algebra with scalar action twisted by Frobenius, used to build `frobTwistLift`
without shadowing `Algebra R T`. -/
private def FrobTwistLiftTarget (_R : Type u) (_p : ℕ) (T : Type u) : Type u := T

private instance {T : Type u} [CommRing T] : CommRing (FrobTwistLiftTarget R p T) :=
  inferInstanceAs (CommRing T)

private def frobTwistLiftTargetEquiv {T : Type u} [CommRing T] :
    T ≃+* FrobTwistLiftTarget R p T := RingEquiv.refl T

private instance {T : Type u} [CommRing T] [Algebra R T] :
    Algebra R (FrobTwistLiftTarget R p T) :=
  ((frobTwistLiftTargetEquiv (R := R) p).toRingHom.comp
    ((algebraMap R T).comp (frobenius R p))).toAlgebra

/-- Universal property of `FrobTwist R p A`: a ring homomorphism `h : A →+* T` satisfying
`h (algebraMap R A r) = algebraMap R T (r ^ p)` extends uniquely to an `R`-algebra map
`FrobTwist R p A →ₐ[R] T`. -/
def frobTwistLift {A T : Type u} [CommRing A] [Algebra R A] [CommRing T] [Algebra R T]
    (h : A →+* T) (hh : ∀ r : R, h (algebraMap R A r) = algebraMap R T (r ^ p)) :
    FrobTwist R p A →ₐ[R] T := by
  let fA : A →ₐ[R] FrobTwistLiftTarget R p T :=
    { __ := (frobTwistLiftTargetEquiv (R := R) p).toRingHom.comp h
      commutes' := hh }
  let fS : FrobScalar R p →ₐ[R] FrobTwistLiftTarget R p T :=
    { __ := (frobTwistLiftTargetEquiv (R := R) p).toRingHom.comp
        ((algebraMap R T).comp (FrobScalar.of R p).symm.toRingHom)
      commutes' := fun _ ↦ rfl }
  let raw : TensorProduct R A (FrobScalar R p) →+* T :=
    (frobTwistLiftTargetEquiv (R := R) p).symm.toRingHom.comp
      (Algebra.TensorProduct.lift fA fS (fun _ _ ↦ Commute.all _ _)).toRingHom
  exact
    { __ := raw
      commutes' := fun r ↦ by
        change h 1 * algebraMap R T r = algebraMap R T r
        rw [map_one, one_mul] }

@[simp]
theorem frobTwistLift_tmul {A T : Type u} [CommRing A] [Algebra R A]
    [CommRing T] [Algebra R T]
    (h : A →+* T) (hh : ∀ r : R, h (algebraMap R A r) = algebraMap R T (r ^ p))
    (a : A) (r : R) :
    frobTwistLift p h hh (FrobTwist.tmul R p A a r) = h a * algebraMap R T r := rfl

theorem frobTwist_tmul_algebraMap {A : Type*} [CommRing A] [Algebra R A] (r : R) :
    FrobTwist.tmul R p A (algebraMap R A r) 1 =
      algebraMap R (FrobTwist R p A) (r ^ p) := by
  rw [Algebra.algebraMap_eq_smul_one]
  change TensorProduct.tmul R (r • (1 : A)) (FrobScalar.of R p 1) =
    TensorProduct.tmul R (1 : A) (FrobScalar.of R p (r ^ p))
  rw [TensorProduct.smul_tmul]
  congr 1
  change r ^ p * (1 : R) = r ^ p
  rw [mul_one]

private theorem algEquiv_toRingEquiv_toRingHom_apply {A B : Type*}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B) (x : A) :
    e.toRingEquiv.toRingHom x = e x := rfl

theorem frobTwist_algHom_ext {A T : Type u} [CommRing A] [Algebra R A]
    [CommRing T] [Algebra R T]
    {f g : FrobTwist R p A →ₐ[R] T}
    (h : ∀ a : A, f (FrobTwist.tmul R p A a 1) = g (FrobTwist.tmul R p A a 1)) :
    f = g := by
  apply AlgHom.ext
  intro x
  induction x using FrobTwist.induction_on with
  | pure a r =>
    rw [FrobTwist.tmul_eq_smul, map_smul, map_smul]
    exact congrArg (r • ·) (h a)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Relative Frobenius twist commutes with principal quotients. -/
def frobTwistQuotientEquiv {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B]
    (e : FrobTwist R p A ≃ₐ[R] B) (f : A) (g : B)
    (hfg : e (FrobTwist.tmul R p A f 1) = g) :
    FrobTwist R p (A ⧸ Ideal.span {f}) ≃ₐ[R] B ⧸ Ideal.span {g} := by
  let hA : A →+* B ⧸ Ideal.span {g} :=
    (Ideal.Quotient.mk (Ideal.span {g})).comp (e.toRingHom.comp (FrobTwist.includeLeft R p A))
  have hAf : f ∈ RingHom.ker hA := by
    change Ideal.Quotient.mk (Ideal.span {g}) (e (FrobTwist.tmul R p A f 1)) = 0
    rw [hfg]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
  let hQ : A ⧸ Ideal.span {f} →+* B ⧸ Ideal.span {g} :=
    Ideal.Quotient.lift (Ideal.span {f}) hA (fun _ hx ↦
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hAf)) hx)
  have hQr (r : R) : hQ (algebraMap R (A ⧸ Ideal.span {f}) r) =
      algebraMap R (B ⧸ Ideal.span {g}) (r ^ p) := by
    change Ideal.Quotient.mk (Ideal.span {g}) (e (FrobTwist.tmul R p A (algebraMap R A r) 1)) = _
    rw [frobTwist_tmul_algebraMap, e.commutes]
    rfl
  let fwd : FrobTwist R p (A ⧸ Ideal.span {f}) →ₐ[R] B ⧸ Ideal.span {g} :=
    frobTwistLift p hQ hQr
  let mkA : A →ₐ[R] A ⧸ Ideal.span {f} := Ideal.Quotient.mkₐ R (Ideal.span {f})
  let rawBwd : B →ₐ[R] FrobTwist R p (A ⧸ Ideal.span {f}) :=
    (FrobTwist.map (p := p) mkA).comp e.symm.toAlgHom
  have hBg : g ∈ RingHom.ker rawBwd.toRingHom := by
    change FrobTwist.map (p := p) mkA (e.symm g) = 0
    rw [← hfg, e.symm_apply_apply, FrobTwist.map_tmul]
    have hf0 : mkA f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
    rw [hf0]
    exact TensorProduct.zero_tmul _ _
  let bwd : B ⧸ Ideal.span {g} →ₐ[R] FrobTwist R p (A ⧸ Ideal.span {f}) :=
    Ideal.Quotient.liftₐ (Ideal.span {g}) rawBwd (fun _ hx ↦
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hBg)) hx)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro b
    obtain ⟨x, rfl⟩ := e.surjective b
    induction x using FrobTwist.induction_on with
    | pure a r =>
      change fwd (FrobTwist.map (p := p) mkA (e.symm (e (FrobTwist.tmul R p A a r)))) =
        Ideal.Quotient.mk (Ideal.span {g}) (e (FrobTwist.tmul R p A a r))
      rw [e.symm_apply_apply, FrobTwist.map_tmul, frobTwistLift_tmul]
      change Ideal.Quotient.mk (Ideal.span {g}) (e (FrobTwist.tmul R p A a 1)) *
          algebraMap R (B ⧸ Ideal.span {g}) r =
        Ideal.Quotient.mk (Ideal.span {g}) (e (FrobTwist.tmul R p A a r))
      rw [FrobTwist.tmul_eq_smul R p A a r, map_smul, Algebra.smul_def, map_mul, mul_comm]
      rfl
    | add x y hx hy =>
      change fwd (bwd (Ideal.Quotient.mk _ (e (x + y)))) = Ideal.Quotient.mk _ (e (x + y))
      rw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
  · apply frobTwist_algHom_ext p
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change bwd (fwd (FrobTwist.tmul R p (A ⧸ Ideal.span {f}) (mkA a) 1)) =
      FrobTwist.tmul R p (A ⧸ Ideal.span {f}) (mkA a) 1
    rw [frobTwistLift_tmul, map_one, mul_one]
    change FrobTwist.map (p := p) mkA (e.symm (e (FrobTwist.tmul R p A a 1))) = _
    rw [e.symm_apply_apply, FrobTwist.map_tmul]

@[simp]
theorem frobTwistQuotientEquiv_mk {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B]
    (e : FrobTwist R p A ≃ₐ[R] B) (f : A) (g : B)
    (hfg : e (FrobTwist.tmul R p A f 1) = g) (a : A) :
    frobTwistQuotientEquiv p e f g hfg
        (FrobTwist.tmul R p (A ⧸ Ideal.span {f}) (Ideal.Quotient.mk (Ideal.span {f}) a) 1) =
      Ideal.Quotient.mk (Ideal.span {g}) (e (FrobTwist.tmul R p A a 1)) := by
  unfold frobTwistQuotientEquiv
  change frobTwistLift p _ _
      (FrobTwist.tmul R p (A ⧸ Ideal.span {f}) (Ideal.Quotient.mk (Ideal.span {f}) a) 1) = _
  rw [frobTwistLift_tmul, map_one, mul_one]
  rfl

/-- Relative Frobenius twist commutes with principal localizations `Localization.Away`. -/
def frobTwistAwayEquiv {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B]
    (e : FrobTwist R p A ≃ₐ[R] B) (d : A) (d' : B)
    (hdd' : e (FrobTwist.tmul R p A d 1) = d') :
    FrobTwist R p (Localization.Away d) ≃ₐ[R] Localization.Away d' := by
  let hA : A →+* Localization.Away d' :=
    (algebraMap B (Localization.Away d')).comp (e.toRingHom.comp (FrobTwist.includeLeft R p A))
  have hAd : IsUnit (hA d) := by
    change IsUnit (algebraMap B (Localization.Away d') (e (FrobTwist.tmul R p A d 1)))
    rw [hdd']
    exact IsLocalization.Away.algebraMap_isUnit d'
  let hL : Localization.Away d →+* Localization.Away d' :=
    IsLocalization.Away.lift d (g := hA) hAd
  have hLr (r : R) : hL (algebraMap R (Localization.Away d) r) =
      algebraMap R (Localization.Away d') (r ^ p) := by
    rw [IsScalarTower.algebraMap_apply R A (Localization.Away d), IsLocalization.Away.lift_eq d hAd]
    change algebraMap B (Localization.Away d')
      (e (FrobTwist.tmul R p A (algebraMap R A r) 1)) = _
    rw [frobTwist_tmul_algebraMap, e.commutes,
      ← IsScalarTower.algebraMap_apply R B (Localization.Away d')]
  let fwd : FrobTwist R p (Localization.Away d) →ₐ[R] Localization.Away d' :=
    frobTwistLift p hL hLr
  let locA : A →ₐ[R] Localization.Away d := IsScalarTower.toAlgHom R A (Localization.Away d)
  let rawBwd : B →ₐ[R] FrobTwist R p (Localization.Away d) :=
    (FrobTwist.map (p := p) locA).comp e.symm.toAlgHom
  have hBd' : IsUnit (rawBwd d') := by
    change IsUnit (FrobTwist.map (p := p) locA (e.symm d'))
    rw [← hdd', e.symm_apply_apply, FrobTwist.map_tmul]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).map
      (FrobTwist.includeLeft R p (Localization.Away d))
  let bwd : Localization.Away d' →ₐ[R] FrobTwist R p (Localization.Away d) :=
    IsLocalization.Away.liftAlgHom d' (f := rawBwd) hBd'
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers d')
    apply AlgHom.ext
    intro b
    obtain ⟨x, rfl⟩ := e.surjective b
    induction x using FrobTwist.induction_on with
    | pure a r =>
      change fwd (bwd (algebraMap B (Localization.Away d') (e (FrobTwist.tmul R p A a r)))) =
        algebraMap B (Localization.Away d') (e (FrobTwist.tmul R p A a r))
      rw [show bwd (algebraMap B (Localization.Away d') (e (FrobTwist.tmul R p A a r))) =
        rawBwd (e (FrobTwist.tmul R p A a r)) from IsLocalization.Away.lift_eq d' hBd' _]
      change fwd (FrobTwist.map (p := p) locA (e.symm (e (FrobTwist.tmul R p A a r)))) = _
      rw [e.symm_apply_apply, FrobTwist.map_tmul, frobTwistLift_tmul]
      change hL (algebraMap A (Localization.Away d) a) *
          algebraMap R (Localization.Away d') r =
        algebraMap B (Localization.Away d') (e (FrobTwist.tmul R p A a r))
      rw [IsLocalization.Away.lift_eq d hAd a]
      change algebraMap B (Localization.Away d') (e (FrobTwist.tmul R p A a 1)) *
          algebraMap R (Localization.Away d') r =
        algebraMap B (Localization.Away d') (e (FrobTwist.tmul R p A a r))
      rw [FrobTwist.tmul_eq_smul R p A a r, map_smul, Algebra.smul_def, map_mul, mul_comm,
        ← IsScalarTower.algebraMap_apply R B (Localization.Away d')]
      rfl
    | add x y hx hy =>
      change fwd (bwd (algebraMap B (Localization.Away d') (e (x + y)))) =
        algebraMap B (Localization.Away d') (e (x + y))
      rw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
  · apply frobTwist_algHom_ext p
    have hcomp : (bwd.toRingHom.comp (fwd.toRingHom.comp
        (FrobTwist.includeLeft R p (Localization.Away d)))) =
        FrobTwist.includeLeft R p (Localization.Away d) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers d)
      apply RingHom.ext
      intro a
      change bwd (fwd (FrobTwist.tmul R p (Localization.Away d)
          (algebraMap A (Localization.Away d) a) 1)) =
        FrobTwist.tmul R p (Localization.Away d) (algebraMap A (Localization.Away d) a) 1
      rw [frobTwistLift_tmul, map_one, mul_one]
      change bwd (hL (algebraMap A (Localization.Away d) a)) = _
      rw [IsLocalization.Away.lift_eq d hAd a]
      change bwd (algebraMap B (Localization.Away d') (e (FrobTwist.tmul R p A a 1))) = _
      rw [show bwd (algebraMap B (Localization.Away d') (e (FrobTwist.tmul R p A a 1))) =
        rawBwd (e (FrobTwist.tmul R p A a 1)) from IsLocalization.Away.lift_eq d' hBd' _]
      change FrobTwist.map (p := p) locA (e.symm (e (FrobTwist.tmul R p A a 1))) = _
      rw [e.symm_apply_apply, FrobTwist.map_tmul]
      rfl
    intro x
    exact RingHom.congr_fun hcomp x

@[simp]
theorem frobTwistAwayEquiv_algebraMap {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B]
    (e : FrobTwist R p A ≃ₐ[R] B) (d : A) (d' : B)
    (hdd' : e (FrobTwist.tmul R p A d 1) = d') (a : A) :
    frobTwistAwayEquiv p e d d' hdd'
        (FrobTwist.tmul R p (Localization.Away d) (algebraMap A (Localization.Away d) a) 1) =
      algebraMap B (Localization.Away d') (e (FrobTwist.tmul R p A a 1)) := by
  unfold frobTwistAwayEquiv
  change frobTwistLift p _ _
      (FrobTwist.tmul R p (Localization.Away d) (algebraMap A (Localization.Away d) a) 1) = _
  rw [frobTwistLift_tmul, map_one, mul_one]
  exact IsLocalization.Away.lift_eq d _ a

theorem polynomialTwistEquiv_symm_tmul {σ : Type*} (P : MvPolynomial σ R) :
    (polynomialTwistEquiv R p σ).symm (FrobTwist.tmul R p (MvPolynomial σ R) P 1) =
      MvPolynomial.map (frobenius R p) P := by
  have hcomp : ((polynomialTwistEquiv R p σ).symm.toRingHom.comp
      (FrobTwist.includeLeft R p (MvPolynomial σ R))) = MvPolynomial.map (frobenius R p) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, map_C, frobenius_def]
      change (polynomialTwistEquiv R p σ).symm
          (FrobTwist.tmul R p (MvPolynomial σ R) (algebraMap R (MvPolynomial σ R) r) 1) =
        MvPolynomial.C (r ^ p)
      rw [frobTwist_tmul_algebraMap, AlgEquiv.commutes]
      rfl
    · intro k
      rw [RingHom.comp_apply, map_X]
      change (MvPolynomial.mapEquiv σ (FrobScalar.of R p).symm)
        (MvPolynomial.algebraTensorAlgEquiv R (FrobScalar R p)
          (TensorProduct.tmul R (FrobScalar.of R p 1) (MvPolynomial.X k))) = MvPolynomial.X k
      simp [MvPolynomial.algebraTensorAlgEquiv_tmul, MvPolynomial.mapEquiv_apply]
  exact RingHom.congr_fun hcomp P

end GeneralFrobSquare

/-! ## Section 3: Étale Frobenius squares and twist identifications on `X_F` -/

section ChartFrobSquares

variable {R : Type u} [CommRing R]

/-- Bijection between `Fin 4` and the four independent coordinates on chart `ia`. -/
def etaleCoordEquiv (ia : ChartIdx) : Fin 4 ≃ EtaleCoord ia :=
  Equiv.ofBijective (orderedEtaleCoord ia) (orderedEtaleCoord_bijective ia)

/-- The four-variable polynomial coordinate map into the Jacobian chart `etaleChartRing F ia`. -/
def chartCoordMap (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    MvPolynomial (Fin 4) R →ₐ[R] etaleChartRing F ia :=
  (etaleCoordinateMap F ia).comp (MvPolynomial.renameEquiv R (etaleCoordEquiv ia)).toAlgHom

/-- The four-variable polynomial coordinate map into the pairwise overlap `overlapRing F ia jb`. -/
def overlapCoordMap (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    MvPolynomial (Fin 4) R →ₐ[R] overlapRing F ia jb :=
  (resLeft F ia jb).comp (chartCoordMap F ia)

/-- The four-variable polynomial coordinate map into `tripleOverlapRing F ia jb kc`. -/
def tripleCoordMap (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    MvPolynomial (Fin 4) R →ₐ[R] tripleOverlapRing F ia jb kc :=
  (overlapToTripleLeft F ia jb kc).comp (overlapCoordMap F ia jb)

/-- Every Jacobian chart `etaleChartRing F ia` carries a relative Frobenius square. -/
instance chartCoordMap_hasEtaleFrobSquare (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    HasEtaleFrobSquare R p (chartCoordMap F ia) := by
  let P := MvPolynomial (EtaleCoord ia) R
  let f : Polynomial P := chartPolynomial F ia
  let g : Polynomial P := f.derivative
  let S := CartierSimpleAlgebra f g
  have hsq : HasEtaleFrobSquare R p (Algebra.algHom R P S) :=
    hasEtaleFrobSquare_localizedPolynomial R p f g (CartierSimpleAlgebra.coordinate_unit f g)
  -- Forward map `etaleChartRing F ia →ₐ[R] S`
  let mkS : Polynomial P →ₐ[R] S :=
    (IsScalarTower.toAlgHom R (AdjoinRoot f) S).comp ((AdjoinRoot.mkₐ f).restrictScalars R)
  let rawFwd : MvPolynomial (AffineCoord ia.1.2) R →ₐ[R] S :=
    mkS.comp (chartPolynomialEquiv ia).toAlgHom
  have hraw_eq : rawFwd (dehomog ia.1.2 F) = 0 := by
    change algebraMap (AdjoinRoot f) S (AdjoinRoot.mk f f) = 0
    rw [AdjoinRoot.mk_self, map_zero]
  let fwd0 : chartRing F ia.1.2 →ₐ[R] S :=
    Ideal.Quotient.liftₐ (Ideal.span {dehomog ia.1.2 F}) rawFwd (fun _ hx ↦
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (show dehomog ia.1.2 F ∈ RingHom.ker rawFwd.toRingHom from hraw_eq)) :
        Ideal.span {dehomog ia.1.2 F} ≤ RingHom.ker rawFwd.toRingHom) hx)
  have hfwd0_unit : IsUnit (fwd0 (dehomogPart ia.1.2 ia.1.1 F)) := by
    change IsUnit (algebraMap (AdjoinRoot f) S
      (AdjoinRoot.mk f (chartPolynomialEquiv ia (dehomog ia.1.2 (pderiv ia.1.1 F)))))
    rw [← chartPolynomial_derivative F ia]
    exact IsLocalization.Away.algebraMap_isUnit (S := S) (AdjoinRoot.mk f g)
  let fwd : etaleChartRing F ia →ₐ[R] S :=
    IsLocalization.Away.liftAlgHom (dehomogPart ia.1.2 ia.1.1 F) (f := fwd0) hfwd0_unit
  have hfwd_apply (Q : MvPolynomial (AffineCoord ia.1.2) R) :
      fwd (etaleChartMap F ia Q) = mkS (chartPolynomialEquiv ia Q) :=
    IsLocalization.Away.lift_eq (dehomogPart ia.1.2 ia.1.1 F) hfwd0_unit (chartMap F ia.1.2 Q)
  -- Backward map `S →ₐ[R] etaleChartRing F ia`
  let x : etaleChartRing F ia := etaleChartMap F ia (X ⟨ia.1.1, ia.2⟩)
  let ev : Polynomial P →+* etaleChartRing F ia :=
    Polynomial.eval₂RingHom (etaleCoordinateMap F ia).toRingHom x
  have hev_comp : ev.comp (chartPolynomialEquiv ia).toRingHom = (etaleChartMap F ia).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply]
      change Polynomial.eval₂ (etaleCoordinateMap F ia) x (chartPolynomialEquiv ia (C r)) =
        etaleChartMap F ia (C r)
      rw [show C r = algebraMap R (MvPolynomial (AffineCoord ia.1.2) R) r from rfl,
        AlgEquiv.commutes, AlgHom.commutes]
      change Polynomial.eval₂ (etaleCoordinateMap F ia : P →+* etaleChartRing F ia) x
          (Polynomial.C (algebraMap R P r)) = _
      rw [Polynomial.eval₂_C]
      exact (etaleCoordinateMap F ia).commutes r
    · intro k
      rw [RingHom.comp_apply]
      change Polynomial.eval₂ (etaleCoordinateMap F ia : P →+* etaleChartRing F ia) x
          (chartPolynomialEquiv ia (X k)) =
        etaleChartMap F ia (X k)
      by_cases hk : k.1 = ia.1.1
      · have hk' : k = ⟨ia.1.1, ia.2⟩ := Subtype.ext hk
        subst hk'
        rw [chartPolynomialEquiv_X_selected, Polynomial.eval₂_X]
      · have hk' : k = ⟨(⟨k.1, k.2, hk⟩ : EtaleCoord ia).1, (⟨k.1, k.2, hk⟩ : EtaleCoord ia).2.1⟩ :=
          rfl
        rw [hk', chartPolynomialEquiv_X_independent, Polynomial.eval₂_C]
        exact aeval_X (fun j : EtaleCoord ia ↦ etaleChartMap F ia (X ⟨j.1, j.2.1⟩)) ⟨k.1, k.2, hk⟩
  have hev_eq (Q : MvPolynomial (AffineCoord ia.1.2) R) :
      Polynomial.eval₂ (etaleCoordinateMap F ia) x (chartPolynomialEquiv ia Q) =
        etaleChartMap F ia Q :=
    RingHom.congr_fun hev_comp Q
  have hf_zero : Polynomial.eval₂ (etaleCoordinateMap F ia) x f = 0 :=
    (hev_eq (dehomog ia.1.2 F)).trans (etaleChart_equation F ia)
  let bwd0 : AdjoinRoot f →ₐ[R] etaleChartRing F ia :=
    AdjoinRoot.liftAlgHom f (etaleCoordinateMap F ia) x hf_zero
  have hbwd0_unit : IsUnit (bwd0 (AdjoinRoot.mk f g)) := by
    change IsUnit (AdjoinRoot.liftAlgHom f (etaleCoordinateMap F ia) x hf_zero (AdjoinRoot.mk f g))
    rw [AdjoinRoot.liftAlgHom_mk]
    change IsUnit (Polynomial.eval₂ (etaleCoordinateMap F ia) x (Polynomial.derivative f))
    rw [chartPolynomial_derivative F ia, hev_eq]
    exact etaleChart_partial_isUnit F ia
  let bwd : S →ₐ[R] etaleChartRing F ia :=
    IsLocalization.Away.liftAlgHom (AdjoinRoot.mk f g) (f := bwd0) hbwd0_unit
  have hbwd_of (q : P) : bwd (algebraMap (AdjoinRoot f) S (AdjoinRoot.of f q)) =
      etaleCoordinateMap F ia q := by
    rw [show bwd (algebraMap (AdjoinRoot f) S (AdjoinRoot.of f q)) = bwd0 (AdjoinRoot.of f q) from
      IsLocalization.Away.lift_eq (AdjoinRoot.mk f g) hbwd0_unit (AdjoinRoot.of f q)]
    exact AdjoinRoot.liftAlgHom_of f (etaleCoordinateMap F ia) x hf_zero q
  have hbwd_root : bwd (algebraMap (AdjoinRoot f) S (AdjoinRoot.root f)) = x := by
    rw [show bwd (algebraMap (AdjoinRoot f) S (AdjoinRoot.root f)) = bwd0 (AdjoinRoot.root f) from
      IsLocalization.Away.lift_eq (AdjoinRoot.mk f g) hbwd0_unit (AdjoinRoot.root f)]
    exact AdjoinRoot.liftAlgHom_root f (etaleCoordinateMap F ia) x hf_zero
  have hleft : bwd.comp fwd = AlgHom.id R (etaleChartRing F ia) := by
    apply etaleChart_hom_ext
    intro k
    rw [AlgHom.comp_apply, AlgHom.id_apply, hfwd_apply]
    by_cases hk : k.1 = ia.1.1
    · have hk' : k = ⟨ia.1.1, ia.2⟩ := Subtype.ext hk
      subst hk'
      rw [chartPolynomialEquiv_X_selected]
      exact hbwd_root
    · have hk' : k = ⟨(⟨k.1, k.2, hk⟩ : EtaleCoord ia).1, (⟨k.1, k.2, hk⟩ : EtaleCoord ia).2.1⟩ :=
        rfl
      rw [hk', chartPolynomialEquiv_X_independent]
      exact (hbwd_of (X ⟨k.1, k.2, hk⟩)).trans (by simp [etaleCoordinateMap])
  have hright : fwd.comp bwd = AlgHom.id R S := by
    apply IsLocalization.algHom_ext (Submonoid.powers (AdjoinRoot.mk f g))
    apply AlgHom.ext
    intro z
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    change fwd (bwd (algebraMap (AdjoinRoot f) S (AdjoinRoot.mk f q))) =
      algebraMap (AdjoinRoot f) S (AdjoinRoot.mk f q)
    obtain ⟨Q, rfl⟩ := (chartPolynomialEquiv ia).surjective q
    rw [show bwd (algebraMap (AdjoinRoot f) S (AdjoinRoot.mk f (chartPolynomialEquiv ia Q))) =
      bwd0 (AdjoinRoot.mk f (chartPolynomialEquiv ia Q)) from
        IsLocalization.Away.lift_eq (AdjoinRoot.mk f g) hbwd0_unit _]
    change fwd (AdjoinRoot.liftAlgHom f (etaleCoordinateMap F ia) x hf_zero
      (AdjoinRoot.mk f (chartPolynomialEquiv ia Q))) = _
    rw [AdjoinRoot.liftAlgHom_mk]
    change fwd (Polynomial.eval₂ (etaleCoordinateMap F ia) x (chartPolynomialEquiv ia Q)) = _
    rw [hev_eq, hfwd_apply]
    rfl
  let e : S ≃ₐ[R] etaleChartRing F ia := AlgEquiv.ofAlgHom bwd fwd hleft hright
  refine hasEtaleFrobSquare_of_equiv p (Algebra.algHom R P S) hsq
    (MvPolynomial.renameEquiv R (etaleCoordEquiv ia)) e (chartCoordMap F ia) (fun y ↦ ?_)
  have hcomp : bwd.comp (Algebra.algHom R P S) = etaleCoordinateMap F ia := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply]
    change bwd (algebraMap P S (X k)) = etaleCoordinateMap F ia (X k)
    rw [IsScalarTower.algebraMap_apply P (AdjoinRoot f) S]
    exact hbwd_of (X k)
  change etaleCoordinateMap F ia (MvPolynomial.renameEquiv R (etaleCoordEquiv ia) y) =
    bwd (Algebra.algHom R P S (MvPolynomial.renameEquiv R (etaleCoordEquiv ia) y))
  exact (AlgHom.congr_fun hcomp _).symm

/-- Every pairwise overlap `overlapRing F ia jb` carries a relative Frobenius square. -/
instance overlapCoordMap_hasEtaleFrobSquare (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    HasEtaleFrobSquare R p (overlapCoordMap F ia jb) :=
  hasEtaleFrobSquare_away_mul p
    (dehomogPart ia.1.2 ia.1.1 F)
    (chartCoord F ia.1.2 jb.1.2 * dehomogPart ia.1.2 jb.1.1 F)
    (chartCoordMap F ia)
    (chartCoordMap_hasEtaleFrobSquare p F ia)
    (resLeft F ia jb)
    (resLeft_base F ia jb)

/-- Every triple overlap `tripleOverlapRing F ia jb kc` carries a relative Frobenius square. -/
instance tripleCoordMap_hasEtaleFrobSquare (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    HasEtaleFrobSquare R p (tripleCoordMap F ia jb kc) :=
  hasEtaleFrobSquare_away_mul p
    (overlapDenominator F ia jb)
    (overlapDenominator F ia kc)
    (overlapCoordMap F ia jb)
    (overlapCoordMap_hasEtaleFrobSquare p F ia jb)
    (overlapToTripleLeft F ia jb kc)
    (overlapToTripleLeft_base F ia jb kc)

variable (p : ℕ) [CharP R p] [Fact p.Prime]

/-- Identification `FrobTwist R p (chartRing F a) ≃ₐ[R] chartRing (frobPoly p F) a`. -/
def frobTwistChartRingEquiv (F : MvPolynomial (Fin 6) R) (a : Fin 6) :
    FrobTwist R p (chartRing F a) ≃ₐ[R] chartRing (frobPoly p F) a :=
  frobTwistQuotientEquiv p (polynomialTwistEquiv R p (AffineCoord a)).symm
    (dehomog a F) (dehomog a (frobPoly p F))
    ((polynomialTwistEquiv_symm_tmul p (dehomog a F)).trans (map_dehomog (frobenius R p) a F))

@[simp]
theorem frobTwistChartRingEquiv_chartMap (F : MvPolynomial (Fin 6) R) (a : Fin 6)
    (P : MvPolynomial (AffineCoord a) R) :
    frobTwistChartRingEquiv p F a
        (FrobTwist.tmul R p (chartRing F a) (chartMap F a P) 1) =
      chartMap (frobPoly p F) a (MvPolynomial.map (frobenius R p) P) := by
  dsimp only [frobTwistChartRingEquiv]
  rw [show chartMap F a P = Ideal.Quotient.mk (Ideal.span {dehomog a F}) P from rfl,
    frobTwistQuotientEquiv_mk, polynomialTwistEquiv_symm_tmul]
  rfl

theorem frobTwistChartRingEquiv_dehomogPart (F : MvPolynomial (Fin 6) R) (a i : Fin 6) :
    frobTwistChartRingEquiv p F a
        (FrobTwist.tmul R p (chartRing F a) (dehomogPart a i F) 1) =
      dehomogPart a i (frobPoly p F) := by
  rw [dehomogPart, frobTwistChartRingEquiv_chartMap, map_dehomog, ← pderiv_map]
  rfl

theorem frobTwistChartRingEquiv_chartCoord (F : MvPolynomial (Fin 6) R) (a k : Fin 6) :
    frobTwistChartRingEquiv p F a
        (FrobTwist.tmul R p (chartRing F a) (chartCoord F a k) 1) =
      chartCoord (frobPoly p F) a k := by
  rw [chartCoord, frobTwistChartRingEquiv_chartMap, map_dehomog, map_X]
  rfl

theorem frobTwistChartRingEquiv_overlapDenominator (F : MvPolynomial (Fin 6) R)
    (ia jb : ChartIdx) :
    frobTwistChartRingEquiv p F ia.1.2
        (FrobTwist.tmul R p (chartRing F ia.1.2) (overlapDenominator F ia jb) 1) =
      overlapDenominator (frobPoly p F) ia jb := by
  change frobTwistChartRingEquiv p F ia.1.2
      (FrobTwist.includeLeft R p (chartRing F ia.1.2) (overlapDenominator F ia jb)) = _
  dsimp only [overlapDenominator]
  simp only [map_mul]
  rw [show FrobTwist.includeLeft R p _ (dehomogPart ia.1.2 ia.1.1 F) =
      FrobTwist.tmul R p _ (dehomogPart ia.1.2 ia.1.1 F) 1 from rfl,
    show FrobTwist.includeLeft R p _ (chartCoord F ia.1.2 jb.1.2) =
      FrobTwist.tmul R p _ (chartCoord F ia.1.2 jb.1.2) 1 from rfl,
    show FrobTwist.includeLeft R p _ (dehomogPart ia.1.2 jb.1.1 F) =
      FrobTwist.tmul R p _ (dehomogPart ia.1.2 jb.1.1 F) 1 from rfl,
    frobTwistChartRingEquiv_dehomogPart, frobTwistChartRingEquiv_chartCoord,
    frobTwistChartRingEquiv_dehomogPart]

/-- Identification `FrobTwist R p (etaleChartRing F ia) ≃ₐ[R] etaleChartRing (frobPoly p F) ia`. -/
def frobTwistEtaleChartEquiv (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    FrobTwist R p (etaleChartRing F ia) ≃ₐ[R] etaleChartRing (frobPoly p F) ia :=
  frobTwistAwayEquiv p (frobTwistChartRingEquiv p F ia.1.2)
    (dehomogPart ia.1.2 ia.1.1 F) (dehomogPart ia.1.2 ia.1.1 (frobPoly p F))
    (frobTwistChartRingEquiv_dehomogPart p F ia.1.2 ia.1.1)

@[simp]
theorem frobTwistEtaleChartEquiv_apply_chartMap (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (P : MvPolynomial (AffineCoord ia.1.2) R) :
    frobTwistEtaleChartEquiv p F ia
        (FrobTwist.tmul R p (etaleChartRing F ia) (etaleChartMap F ia P) 1) =
      etaleChartMap (frobPoly p F) ia (MvPolynomial.map (frobenius R p) P) := by
  dsimp only [frobTwistEtaleChartEquiv]
  rw [show etaleChartMap F ia P =
      algebraMap (chartRing F ia.1.2) (etaleChartRing F ia) (chartMap F ia.1.2 P) from rfl,
    frobTwistAwayEquiv_algebraMap, frobTwistChartRingEquiv_chartMap]
  rfl

/-- Identification `FrobTwist R p (overlapRing F ia jb) ≃ₐ[R] overlapRing (frobPoly p F) ia jb`. -/
def frobTwistOverlapEquiv (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    FrobTwist R p (overlapRing F ia jb) ≃ₐ[R] overlapRing (frobPoly p F) ia jb :=
  frobTwistAwayEquiv p (frobTwistChartRingEquiv p F ia.1.2)
    (overlapDenominator F ia jb) (overlapDenominator (frobPoly p F) ia jb)
    (frobTwistChartRingEquiv_overlapDenominator p F ia jb)

@[simp]
theorem frobTwistOverlapEquiv_base (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (x : chartRing F ia.1.2) :
    frobTwistOverlapEquiv p F ia jb
        (FrobTwist.tmul R p (overlapRing F ia jb) (overlapBase F ia jb x) 1) =
      overlapBase (frobPoly p F) ia jb
        (frobTwistChartRingEquiv p F ia.1.2 (FrobTwist.tmul R p (chartRing F ia.1.2) x 1)) := by
  dsimp only [frobTwistOverlapEquiv]
  exact frobTwistAwayEquiv_algebraMap p (frobTwistChartRingEquiv p F ia.1.2)
    (overlapDenominator F ia jb) (overlapDenominator (frobPoly p F) ia jb)
    (frobTwistChartRingEquiv_overlapDenominator p F ia jb) x

@[simp]
theorem frobTwistOverlapEquiv_coord (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (k : Fin 6) :
    frobTwistOverlapEquiv p F ia jb
        (FrobTwist.tmul R p (overlapRing F ia jb) (overlapCoord F ia jb k) 1) =
      overlapCoord (frobPoly p F) ia jb k := by
  rw [overlapCoord, frobTwistOverlapEquiv_base, frobTwistChartRingEquiv_chartCoord]
  rfl

/-- Identification `FrobTwist R p (tripleOverlapRing F ia jb kc) ≃ₐ[R] tripleOverlapRing (frobPoly p F) ia jb kc`. -/
def frobTwistTripleEquiv (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    FrobTwist R p (tripleOverlapRing F ia jb kc) ≃ₐ[R]
      tripleOverlapRing (frobPoly p F) ia jb kc :=
  frobTwistAwayEquiv p (frobTwistChartRingEquiv p F ia.1.2)
    (overlapDenominator F ia jb * overlapDenominator F ia kc)
    (overlapDenominator (frobPoly p F) ia jb * overlapDenominator (frobPoly p F) ia kc)
    (by
      change frobTwistChartRingEquiv p F ia.1.2
          (FrobTwist.includeLeft R p _ (overlapDenominator F ia jb * overlapDenominator F ia kc)) = _
      rw [map_mul, map_mul]
      exact congrArg₂ (· * ·)
        (frobTwistChartRingEquiv_overlapDenominator p F ia jb)
        (frobTwistChartRingEquiv_overlapDenominator p F ia kc))

@[simp]
theorem frobTwistTripleEquiv_base (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx)
    (x : chartRing F ia.1.2) :
    frobTwistTripleEquiv p F ia jb kc
        (FrobTwist.tmul R p (tripleOverlapRing F ia jb kc) (tripleBase F ia jb kc x) 1) =
      tripleBase (frobPoly p F) ia jb kc
        (frobTwistChartRingEquiv p F ia.1.2 (FrobTwist.tmul R p (chartRing F ia.1.2) x 1)) := by
  dsimp only [frobTwistTripleEquiv]
  exact frobTwistAwayEquiv_algebraMap p (frobTwistChartRingEquiv p F ia.1.2)
    (overlapDenominator F ia jb * overlapDenominator F ia kc)
    (overlapDenominator (frobPoly p F) ia jb * overlapDenominator (frobPoly p F) ia kc)
    _ x

/-- Naturality of the twist identifications with `resLeft`. -/
theorem frobTwistOverlapEquiv_resLeft (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    (frobTwistOverlapEquiv p F ia jb).toAlgHom.comp (FrobTwist.map (p := p) (resLeft F ia jb)) =
      (resLeft (frobPoly p F) ia jb).comp (frobTwistEtaleChartEquiv p F ia).toAlgHom := by
  apply frobTwist_algHom_ext p
  have hcomp : ((frobTwistOverlapEquiv p F ia jb).toRingHom.comp
      ((FrobTwist.map (p := p) (resLeft F ia jb)).toRingHom.comp
        (FrobTwist.includeLeft R p (etaleChartRing F ia)))) =
      ((resLeft (frobPoly p F) ia jb).toRingHom.comp
        ((frobTwistEtaleChartEquiv p F ia).toRingHom.comp
          (FrobTwist.includeLeft R p (etaleChartRing F ia)))) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (dehomogPart ia.1.2 ia.1.1 F))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, FrobTwist.includeLeft_apply, FrobTwist.map_tmul]
    rw [resLeft_base, frobTwistOverlapEquiv_base, frobTwistEtaleChartEquiv,
      frobTwistAwayEquiv_algebraMap, resLeft_base]
  intro a
  exact RingHom.congr_fun hcomp a

/-- Naturality of the twist identifications with `resRight`. -/
theorem frobTwistOverlapEquiv_resRight (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb : ChartIdx) :
    (frobTwistOverlapEquiv p F ia jb).toAlgHom.comp
        (FrobTwist.map (p := p) (resRight F hF ia jb)) =
      (resRight (frobPoly p F) (frobPoly_homogeneous p hF) ia jb).comp
        (frobTwistEtaleChartEquiv p F jb).toAlgHom := by
  apply frobTwist_algHom_ext p
  have hscale : frobTwistOverlapEquiv p F ia jb
      (FrobTwist.tmul R p (overlapRing F ia jb) (↑(overlapScale F ia jb)⁻¹) 1) =
      (↑(overlapScale (frobPoly p F) ia jb)⁻¹ : overlapRing (frobPoly p F) ia jb) := by
    have hs1 : (overlapScale F ia jb : overlapRing F ia jb) = overlapCoord F ia jb jb.1.2 :=
      (overlap_units F ia jb).2.1.unit_spec
    have hs2 : (overlapScale (frobPoly p F) ia jb : overlapRing (frobPoly p F) ia jb) =
        overlapCoord (frobPoly p F) ia jb jb.1.2 :=
      (overlap_units (frobPoly p F) ia jb).2.1.unit_spec
    apply (overlapScale (frobPoly p F) ia jb).isUnit.mul_right_inj.mp
    have hmul : (overlapScale (frobPoly p F) ia jb : overlapRing (frobPoly p F) ia jb) *
        frobTwistOverlapEquiv p F ia jb
          (FrobTwist.tmul R p (overlapRing F ia jb) (↑(overlapScale F ia jb)⁻¹) 1) =
        frobTwistOverlapEquiv p F ia jb
          (FrobTwist.includeLeft R p (overlapRing F ia jb)
            ((overlapScale F ia jb : overlapRing F ia jb) * ↑(overlapScale F ia jb)⁻¹)) := by
      rw [map_mul, map_mul]
      congr 1
      rw [hs1, hs2]
      exact (frobTwistOverlapEquiv_coord p F ia jb jb.1.2).symm
    rw [hmul, Units.mul_inv, map_one, map_one, Units.mul_inv]
  have hcomp : ((frobTwistOverlapEquiv p F ia jb).toRingHom.comp
      ((FrobTwist.map (p := p) (resRight F hF ia jb)).toRingHom.comp
        (FrobTwist.includeLeft R p (etaleChartRing F jb)))) =
      ((resRight (frobPoly p F) (frobPoly_homogeneous p hF) ia jb).toRingHom.comp
        ((frobTwistEtaleChartEquiv p F jb).toRingHom.comp
          (FrobTwist.includeLeft R p (etaleChartRing F jb)))) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (dehomogPart jb.1.2 jb.1.1 F))
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, FrobTwist.includeLeft_apply, FrobTwist.map_tmul]
      have h1 : algebraMap (chartRing F jb.1.2) (etaleChartRing F jb)
          (Ideal.Quotient.mk (Ideal.span {dehomog jb.1.2 F}) (C r)) =
          algebraMap R (etaleChartRing F jb) r := rfl
      rw [h1, AlgHom.commutes, frobTwist_tmul_algebraMap, AlgEquiv.commutes,
        frobTwist_tmul_algebraMap, AlgEquiv.commutes, AlgHom.commutes]
    · intro k
      simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, FrobTwist.includeLeft_apply, FrobTwist.map_tmul]
      have h1 : algebraMap (chartRing F jb.1.2) (etaleChartRing F jb)
          (Ideal.Quotient.mk (Ideal.span {dehomog jb.1.2 F}) (X k)) =
          etaleChartMap F jb (X k) := rfl
      rw [h1, resRight_apply, frobTwistEtaleChartEquiv_apply_chartMap, map_X, resRight_apply,
        overlapNormalizedEval, overlapNormalizedEval, normalizedEval, normalizedEval,
        aeval_X, aeval_X]
      rw [show FrobTwist.tmul R p (overlapRing F ia jb)
          ((↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) * overlapCoord F ia jb k.1) 1 =
          FrobTwist.includeLeft R p (overlapRing F ia jb)
            ((↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) * overlapCoord F ia jb k.1) from rfl,
        map_mul, map_mul]
      exact congrArg₂ (· * ·) hscale (frobTwistOverlapEquiv_coord p F ia jb k.1)
  intro a
  exact RingHom.congr_fun hcomp a

/-- Naturality of the twist identifications with `overlapToTripleLeft`. -/
theorem frobTwistTripleEquiv_left (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    (frobTwistTripleEquiv p F ia jb kc).toAlgHom.comp
        (FrobTwist.map (p := p) (overlapToTripleLeft F ia jb kc)) =
      (overlapToTripleLeft (frobPoly p F) ia jb kc).comp
        (frobTwistOverlapEquiv p F ia jb).toAlgHom := by
  apply frobTwist_algHom_ext p
  have hcomp : ((frobTwistTripleEquiv p F ia jb kc).toRingHom.comp
      ((FrobTwist.map (p := p) (overlapToTripleLeft F ia jb kc)).toRingHom.comp
        (FrobTwist.includeLeft R p (overlapRing F ia jb)))) =
      ((overlapToTripleLeft (frobPoly p F) ia jb kc).toRingHom.comp
        ((frobTwistOverlapEquiv p F ia jb).toRingHom.comp
          (FrobTwist.includeLeft R p (overlapRing F ia jb)))) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDenominator F ia jb))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, FrobTwist.includeLeft_apply, FrobTwist.map_tmul]
    change frobTwistTripleEquiv p F ia jb kc
        (FrobTwist.tmul R p _ (overlapToTripleLeft F ia jb kc (overlapBase F ia jb x)) 1) =
      overlapToTripleLeft (frobPoly p F) ia jb kc
        (frobTwistOverlapEquiv p F ia jb (FrobTwist.tmul R p _ (overlapBase F ia jb x) 1))
    rw [overlapToTripleLeft_base, frobTwistTripleEquiv_base, frobTwistOverlapEquiv_base,
      overlapToTripleLeft_base]
  intro a
  exact RingHom.congr_fun hcomp a

/-- Naturality of the twist identifications with `overlapToTripleOuter`. -/
theorem frobTwistTripleEquiv_outer (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    (frobTwistTripleEquiv p F ia jb kc).toAlgHom.comp
        (FrobTwist.map (p := p) (overlapToTripleOuter F ia jb kc)) =
      (overlapToTripleOuter (frobPoly p F) ia jb kc).comp
        (frobTwistOverlapEquiv p F ia kc).toAlgHom := by
  apply frobTwist_algHom_ext p
  have hcomp : ((frobTwistTripleEquiv p F ia jb kc).toRingHom.comp
      ((FrobTwist.map (p := p) (overlapToTripleOuter F ia jb kc)).toRingHom.comp
        (FrobTwist.includeLeft R p (overlapRing F ia kc)))) =
      ((overlapToTripleOuter (frobPoly p F) ia jb kc).toRingHom.comp
        ((frobTwistOverlapEquiv p F ia kc).toRingHom.comp
          (FrobTwist.includeLeft R p (overlapRing F ia kc)))) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDenominator F ia kc))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, FrobTwist.includeLeft_apply, FrobTwist.map_tmul]
    change frobTwistTripleEquiv p F ia jb kc
        (FrobTwist.tmul R p _ (overlapToTripleOuter F ia jb kc (overlapBase F ia kc x)) 1) =
      overlapToTripleOuter (frobPoly p F) ia jb kc
        (frobTwistOverlapEquiv p F ia kc (FrobTwist.tmul R p _ (overlapBase F ia kc x) 1))
    rw [overlapToTripleOuter_base, frobTwistTripleEquiv_base, frobTwistOverlapEquiv_base,
      overlapToTripleOuter_base]
  intro a
  exact RingHom.congr_fun hcomp a

/-- Naturality of the twist identifications with `overlapToTripleMiddle`. -/
theorem frobTwistTripleEquiv_middle (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb kc : ChartIdx) :
    (frobTwistTripleEquiv p F ia jb kc).toAlgHom.comp
        (FrobTwist.map (p := p) (overlapToTripleMiddle F hF ia jb kc)) =
      (overlapToTripleMiddle (frobPoly p F) (frobPoly_homogeneous p hF) ia jb kc).comp
        (frobTwistOverlapEquiv p F jb kc).toAlgHom := by
  apply frobTwist_algHom_ext p
  have hcomp : ((frobTwistTripleEquiv p F ia jb kc).toRingHom.comp
      ((FrobTwist.map (p := p) (overlapToTripleMiddle F hF ia jb kc)).toRingHom.comp
        (FrobTwist.includeLeft R p (overlapRing F jb kc)))) =
      ((overlapToTripleMiddle (frobPoly p F) (frobPoly_homogeneous p hF) ia jb kc).toRingHom.comp
        ((frobTwistOverlapEquiv p F jb kc).toRingHom.comp
          (FrobTwist.includeLeft R p (overlapRing F jb kc)))) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDenominator F jb kc))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, FrobTwist.includeLeft_apply, FrobTwist.map_tmul]
    have hL := AlgHom.congr_fun (frobTwistTripleEquiv_left p F ia jb kc)
      (FrobTwist.tmul R p (overlapRing F ia jb)
        (resRight F hF ia jb (algebraMap (chartRing F jb.1.2) (etaleChartRing F jb) x)) 1)
    have hR := AlgHom.congr_fun (frobTwistOverlapEquiv_resRight p F hF ia jb)
      (FrobTwist.tmul R p (etaleChartRing F jb)
        (algebraMap (chartRing F jb.1.2) (etaleChartRing F jb) x) 1)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      FrobTwist.map_tmul, resRight_base] at hL hR
    have hbase : algebraMap (chartRing F jb.1.2) (overlapRing F jb kc) x =
        overlapBase F jb kc x := rfl
    rw [hbase, overlapToTripleMiddle_base, frobTwistOverlapEquiv_base, overlapToTripleMiddle_base,
      hL, hR, frobTwistEtaleChartEquiv, frobTwistAwayEquiv_algebraMap, resRight_base]
  intro a
  exact RingHom.congr_fun hcomp a

private theorem map_tauAffine {S : Type*} [CommRing S] (ψ : R →+* S) (a : Fin 6)
    (P : MvPolynomial (AffineCoord a) R) :
    MvPolynomial.map ψ (tauAffine a P) = tauAffine a (MvPolynomial.map ψ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [tauAffine]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP, map_X, tauAffine_X]
    by_cases ha : a.val < 3 <;> by_cases hk : k.1.val < 3 <;>
      simp [tauSign, ha, hk]

/-- Naturality of the twist identifications with `tauEtaleChart`. -/
theorem frobTwistEtaleChartEquiv_tau (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hτ : tauPolynomial R F = F) (ia : ChartIdx) :
    (frobTwistEtaleChartEquiv p F ia).toAlgHom.comp
        (FrobTwist.map (p := p) (tauEtaleChart F hF hτ ia)) =
      (tauEtaleChart (frobPoly p F) (frobPoly_homogeneous p hF) (frobPoly_tau p hτ) ia).comp
        (frobTwistEtaleChartEquiv p F ia).toAlgHom := by
  apply frobTwist_algHom_ext p
  have hcomp : ((frobTwistEtaleChartEquiv p F ia).toRingHom.comp
      ((FrobTwist.map (p := p) (tauEtaleChart F hF hτ ia)).toRingHom.comp
        (FrobTwist.includeLeft R p (etaleChartRing F ia)))) =
      ((tauEtaleChart (frobPoly p F) (frobPoly_homogeneous p hF) (frobPoly_tau p hτ) ia).toRingHom.comp
        ((frobTwistEtaleChartEquiv p F ia).toRingHom.comp
          (FrobTwist.includeLeft R p (etaleChartRing F ia)))) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (dehomogPart ia.1.2 ia.1.1 F))
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, FrobTwist.includeLeft_apply, FrobTwist.map_tmul]
      have h1 : algebraMap (chartRing F ia.1.2) (etaleChartRing F ia)
          (Ideal.Quotient.mk (Ideal.span {dehomog ia.1.2 F}) (C r)) =
          etaleChartMap F ia (C r) := rfl
      rw [h1, tauEtaleChart_apply, frobTwistEtaleChartEquiv_apply_chartMap,
        frobTwistEtaleChartEquiv_apply_chartMap, tauEtaleChart_apply, map_tauAffine]
    · intro k
      simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, FrobTwist.includeLeft_apply, FrobTwist.map_tmul]
      have h1 : algebraMap (chartRing F ia.1.2) (etaleChartRing F ia)
          (Ideal.Quotient.mk (Ideal.span {dehomog ia.1.2 F}) (X k)) =
          etaleChartMap F ia (X k) := rfl
      rw [h1, tauEtaleChart_apply, frobTwistEtaleChartEquiv_apply_chartMap,
        frobTwistEtaleChartEquiv_apply_chartMap, tauEtaleChart_apply, map_tauAffine]
  intro a
  exact RingHom.congr_fun hcomp a

/-- Naturality of the twist identifications with `tauOverlap`. -/
theorem frobTwistOverlapEquiv_tau (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) :
    (frobTwistOverlapEquiv p F ia jb).toAlgHom.comp
        (FrobTwist.map (p := p) (tauOverlap F hF hτ ia jb)) =
      (tauOverlap (frobPoly p F) (frobPoly_homogeneous p hF) (frobPoly_tau p hτ) ia jb).comp
        (frobTwistOverlapEquiv p F ia jb).toAlgHom := by
  apply frobTwist_algHom_ext p
  have hcomp : ((frobTwistOverlapEquiv p F ia jb).toRingHom.comp
      ((FrobTwist.map (p := p) (tauOverlap F hF hτ ia jb)).toRingHom.comp
        (FrobTwist.includeLeft R p (overlapRing F ia jb)))) =
      ((tauOverlap (frobPoly p F) (frobPoly_homogeneous p hF) (frobPoly_tau p hτ) ia jb).toRingHom.comp
        ((frobTwistOverlapEquiv p F ia jb).toRingHom.comp
          (FrobTwist.includeLeft R p (overlapRing F ia jb)))) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDenominator F ia jb))
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, FrobTwist.includeLeft_apply, FrobTwist.map_tmul]
      have h1 : algebraMap (chartRing F ia.1.2) (overlapRing F ia jb)
          (Ideal.Quotient.mk (Ideal.span {dehomog ia.1.2 F}) (C r)) =
          overlapBase F ia jb (chartMap F ia.1.2 (C r)) := rfl
      rw [h1, tauOverlap_base, tauChart_apply, frobTwistOverlapEquiv_base,
        frobTwistChartRingEquiv_chartMap, frobTwistOverlapEquiv_base,
        frobTwistChartRingEquiv_chartMap, tauOverlap_base, tauChart_apply, map_tauAffine]
    · intro k
      simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, FrobTwist.includeLeft_apply, FrobTwist.map_tmul]
      have h1 : algebraMap (chartRing F ia.1.2) (overlapRing F ia jb)
          (Ideal.Quotient.mk (Ideal.span {dehomog ia.1.2 F}) (X k)) =
          overlapBase F ia jb (chartMap F ia.1.2 (X k)) := rfl
      rw [h1, tauOverlap_base, tauChart_apply, frobTwistOverlapEquiv_base,
        frobTwistChartRingEquiv_chartMap, frobTwistOverlapEquiv_base,
        frobTwistChartRingEquiv_chartMap, tauOverlap_base, tauChart_apply, map_tauAffine]
  intro a
  exact RingHom.congr_fun hcomp a

end ChartFrobSquares

/-! ## Section 4: Local Cartier operators on charts, overlaps, and triple overlaps -/

section LocalCartier

variable {R : Type u} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]

/-- Exact forms are killed by `etaleCartier`. -/
theorem etaleCartier_exact_eq_zero {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ]
    (r : ℕ) (η : deRhamModule R B r) :
    etaleCartier R p n φ (r + 1)
      ⟨deRhamDiff R B r η, by
        change deRhamDiff R B (r + 1) (deRhamDiff R B r η) = 0
        exact LinearMap.congr_fun (deRhamDiff_comp_eq_zero R B r) η⟩ = 0 := by
  let ω : (deRhamFrobComplex R p B).cycles (Int.ofNat (r + 1)) :=
    ⟨deRhamDiff R B r η, LinearMap.congr_fun (deRhamDiff_comp_eq_zero R B r) η⟩
  change etaleCartier R p n φ (r + 1) ω = 0
  rw [etaleCartier, LinearMap.comp_apply, Submodule.mkQ_apply]
  have hmem : ω ∈ (deRhamFrobComplex R p B).boundariesInCycles (Int.ofNat (r + 1)) := by
    apply ((deRhamFrobComplex R p B).mem_boundaries_succ_iff (Int.ofNat r) ω.1).mpr
    exact ⟨η, rfl⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]

/-- The local Cartier operator on Jacobian chart `ia`, landing directly in `Ωʳ(etaleChartRing F⁽ᵖ⁾ ia)`. -/
def chartCartier (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) (r : ℕ) :
    (deRhamFrobComplex R p (etaleChartRing F ia)).cycles (Int.ofNat r) →ₗ[R]
      deRhamModule R (etaleChartRing (frobPoly p F) ia) r :=
  (deRhamMap (frobTwistEtaleChartEquiv p F ia).toAlgHom r).comp
    ((etaleCartier R p 4 (chartCoordMap F ia) r).restrictScalars R)

/-- The local Cartier operator on pairwise overlap `(ia, jb)`, landing directly in `Ωʳ(overlapRing F⁽ᵖ⁾ ia jb)`. -/
def overlapCartier (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) (r : ℕ) :
    (deRhamFrobComplex R p (overlapRing F ia jb)).cycles (Int.ofNat r) →ₗ[R]
      deRhamModule R (overlapRing (frobPoly p F) ia jb) r :=
  (deRhamMap (frobTwistOverlapEquiv p F ia jb).toAlgHom r).comp
    ((etaleCartier R p 4 (overlapCoordMap F ia jb) r).restrictScalars R)

/-- The local Cartier operator on triple overlap `(ia, jb, kc)`, landing directly in `Ωʳ(tripleOverlapRing F⁽ᵖ⁾ ia jb kc)`. -/
def tripleCartier (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) (r : ℕ) :
    (deRhamFrobComplex R p (tripleOverlapRing F ia jb kc)).cycles (Int.ofNat r) →ₗ[R]
      deRhamModule R (tripleOverlapRing (frobPoly p F) ia jb kc) r :=
  (deRhamMap (frobTwistTripleEquiv p F ia jb kc).toAlgHom r).comp
    ((etaleCartier R p 4 (tripleCoordMap F ia jb kc) r).restrictScalars R)

/-- Push a closed form forward along an `R`-algebra map. -/
def mapClosedForm {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (r : ℕ)
    (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r)) :
    (deRhamFrobComplex R p B).cycles (Int.ofNat r) :=
  ⟨deRhamMap f r ω.1,
    (deRhamMap_diff f r ω.1).symm.trans ((congrArg (deRhamMap f (r + 1)) ω.2).trans (map_zero _))⟩

theorem chartCartier_exact_eq_zero (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) (r : ℕ)
    (η : deRhamModule R (etaleChartRing F ia) r) :
    chartCartier p F ia (r + 1)
      ⟨deRhamDiff R (etaleChartRing F ia) r η,
        LinearMap.congr_fun (deRhamDiff_comp_eq_zero R (etaleChartRing F ia) r) η⟩ = 0 := by
  simp only [chartCartier, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    etaleCartier_exact_eq_zero, map_zero]

theorem overlapCartier_exact_eq_zero (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) (r : ℕ)
    (η : deRhamModule R (overlapRing F ia jb) r) :
    overlapCartier p F ia jb (r + 1)
      ⟨deRhamDiff R (overlapRing F ia jb) r η,
        LinearMap.congr_fun (deRhamDiff_comp_eq_zero R (overlapRing F ia jb) r) η⟩ = 0 := by
  simp only [overlapCartier, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    etaleCartier_exact_eq_zero, map_zero]

/-- Abstract naturality of a transported `etaleCartier` operator along an algebra map. -/
theorem transportedCartier_natural {A B A' B' : Type u}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    [CommRing A'] [Algebra R A'] [CommRing B'] [Algebra R B']
    (n k : ℕ) (φA : MvPolynomial (Fin n) R →ₐ[R] A) [HasEtaleFrobSquare R p φA]
    (φB : MvPolynomial (Fin k) R →ₐ[R] B) [HasEtaleFrobSquare R p φB]
    (eA : FrobTwist R p A ≃ₐ[R] A') (eB : FrobTwist R p B ≃ₐ[R] B')
    (f : A →ₐ[R] B) (f' : A' →ₐ[R] B')
    (hcomm : eB.toAlgHom.comp (FrobTwist.map (p := p) f) = f'.comp eA.toAlgHom)
    (r : ℕ) (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r)) :
    deRhamMap eB.toAlgHom r (etaleCartier R p k φB r (mapClosedForm p f r ω)) =
      deRhamMap f' r (deRhamMap eA.toAlgHom r (etaleCartier R p n φA r ω)) := by
  dsimp only [mapClosedForm]
  rw [etaleCartier_natural R p n φA k φB f r ω]
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, hcomm]

theorem overlapCartier_resLeft (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) (r : ℕ)
    (ω : (deRhamFrobComplex R p (etaleChartRing F ia)).cycles (Int.ofNat r)) :
    overlapCartier p F ia jb r (mapClosedForm p (resLeft F ia jb) r ω) =
      deRhamMap (resLeft (frobPoly p F) ia jb) r (chartCartier p F ia r ω) :=
  transportedCartier_natural p 4 4 (chartCoordMap F ia) (overlapCoordMap F ia jb)
    (frobTwistEtaleChartEquiv p F ia) (frobTwistOverlapEquiv p F ia jb)
    (resLeft F ia jb) (resLeft (frobPoly p F) ia jb)
    (frobTwistOverlapEquiv_resLeft p F ia jb) r ω

theorem overlapCartier_resRight (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb : ChartIdx) (r : ℕ)
    (ω : (deRhamFrobComplex R p (etaleChartRing F jb)).cycles (Int.ofNat r)) :
    overlapCartier p F ia jb r (mapClosedForm p (resRight F hF ia jb) r ω) =
      deRhamMap (resRight (frobPoly p F) (frobPoly_homogeneous p hF) ia jb) r
        (chartCartier p F jb r ω) :=
  transportedCartier_natural p 4 4 (chartCoordMap F jb) (overlapCoordMap F ia jb)
    (frobTwistEtaleChartEquiv p F jb) (frobTwistOverlapEquiv p F ia jb)
    (resRight F hF ia jb) (resRight (frobPoly p F) (frobPoly_homogeneous p hF) ia jb)
    (frobTwistOverlapEquiv_resRight p F hF ia jb) r ω

theorem tripleCartier_left (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) (r : ℕ)
    (ω : (deRhamFrobComplex R p (overlapRing F ia jb)).cycles (Int.ofNat r)) :
    tripleCartier p F ia jb kc r (mapClosedForm p (overlapToTripleLeft F ia jb kc) r ω) =
      deRhamMap (overlapToTripleLeft (frobPoly p F) ia jb kc) r
        (overlapCartier p F ia jb r ω) :=
  transportedCartier_natural p 4 4 (overlapCoordMap F ia jb) (tripleCoordMap F ia jb kc)
    (frobTwistOverlapEquiv p F ia jb) (frobTwistTripleEquiv p F ia jb kc)
    (overlapToTripleLeft F ia jb kc) (overlapToTripleLeft (frobPoly p F) ia jb kc)
    (frobTwistTripleEquiv_left p F ia jb kc) r ω

theorem tripleCartier_outer (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) (r : ℕ)
    (ω : (deRhamFrobComplex R p (overlapRing F ia kc)).cycles (Int.ofNat r)) :
    tripleCartier p F ia jb kc r (mapClosedForm p (overlapToTripleOuter F ia jb kc) r ω) =
      deRhamMap (overlapToTripleOuter (frobPoly p F) ia jb kc) r
        (overlapCartier p F ia kc r ω) :=
  transportedCartier_natural p 4 4 (overlapCoordMap F ia kc) (tripleCoordMap F ia jb kc)
    (frobTwistOverlapEquiv p F ia kc) (frobTwistTripleEquiv p F ia jb kc)
    (overlapToTripleOuter F ia jb kc) (overlapToTripleOuter (frobPoly p F) ia jb kc)
    (frobTwistTripleEquiv_outer p F ia jb kc) r ω

theorem tripleCartier_middle (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb kc : ChartIdx) (r : ℕ)
    (ω : (deRhamFrobComplex R p (overlapRing F jb kc)).cycles (Int.ofNat r)) :
    tripleCartier p F ia jb kc r (mapClosedForm p (overlapToTripleMiddle F hF ia jb kc) r ω) =
      deRhamMap (overlapToTripleMiddle (frobPoly p F) (frobPoly_homogeneous p hF) ia jb kc) r
        (overlapCartier p F jb kc r ω) :=
  transportedCartier_natural p 4 4 (overlapCoordMap F jb kc) (tripleCoordMap F ia jb kc)
    (frobTwistOverlapEquiv p F jb kc) (frobTwistTripleEquiv p F ia jb kc)
    (overlapToTripleMiddle F hF ia jb kc)
    (overlapToTripleMiddle (frobPoly p F) (frobPoly_homogeneous p hF) ia jb kc)
    (frobTwistTripleEquiv_middle p F hF ia jb kc) r ω

theorem chartCartier_tau (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hτ : tauPolynomial R F = F) (ia : ChartIdx) (r : ℕ)
    (ω : (deRhamFrobComplex R p (etaleChartRing F ia)).cycles (Int.ofNat r)) :
    chartCartier p F ia r (mapClosedForm p (tauEtaleChart F hF hτ ia) r ω) =
      tauDeRhamMap (frobPoly p F) (frobPoly_homogeneous p hF) (frobPoly_tau p hτ) ia r
        (chartCartier p F ia r ω) :=
  transportedCartier_natural p 4 4 (chartCoordMap F ia) (chartCoordMap F ia)
    (frobTwistEtaleChartEquiv p F ia) (frobTwistEtaleChartEquiv p F ia)
    (tauEtaleChart F hF hτ ia)
    (tauEtaleChart (frobPoly p F) (frobPoly_homogeneous p hF) (frobPoly_tau p hτ) ia)
    (frobTwistEtaleChartEquiv_tau p F hF hτ ia) r ω

theorem overlapCartier_tau (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) (r : ℕ)
    (ω : (deRhamFrobComplex R p (overlapRing F ia jb)).cycles (Int.ofNat r)) :
    overlapCartier p F ia jb r (mapClosedForm p (tauOverlap F hF hτ ia jb) r ω) =
      deRhamMap (tauOverlap (frobPoly p F) (frobPoly_homogeneous p hF) (frobPoly_tau p hτ) ia jb) r
        (overlapCartier p F ia jb r ω) :=
  transportedCartier_natural p 4 4 (overlapCoordMap F ia jb) (overlapCoordMap F ia jb)
    (frobTwistOverlapEquiv p F ia jb) (frobTwistOverlapEquiv p F ia jb)
    (tauOverlap F hF hτ ia jb)
    (tauOverlap (frobPoly p F) (frobPoly_homogeneous p hF) (frobPoly_tau p hτ) ia jb)
    (frobTwistOverlapEquiv_tau p F hF hτ ia jb) r ω

end LocalCartier

/-! ## Section 5: Base-change functoriality for de Rham forms, Cartier, and `X_F` -/

section BaseChangeDeRham

variable {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S)

/-- Pushforward of Kähler differentials along a base-ring homomorphism `ψ : R →+* S`
and a compatible algebra map `g : A →+* B`. -/
def kaehlerBaseChange {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r)) :
    KaehlerDifferential R A →ₛₗ[g] KaehlerDifferential S B := by
  letI : Algebra R S := ψ.toAlgebra
  letI : Algebra A B := g.toAlgebra
  letI : Algebra R B := ((algebraMap S B).comp ψ).toAlgebra
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r ↦ (hg r).symm
  exact
    { toFun := KaehlerDifferential.map R S A B
      map_add' := map_add _
      map_smul' := fun a ω ↦ (KaehlerDifferential.map R S A B).map_smul a ω }

@[simp]
theorem kaehlerBaseChange_D {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r)) (a : A) :
    kaehlerBaseChange ψ g hg (KaehlerDifferential.D R A a) =
      KaehlerDifferential.D S B (g a) := by
  let _ : Algebra R S := ψ.toAlgebra
  let _ : Algebra A B := g.toAlgebra
  let _ : Algebra R B := ((algebraMap S B).comp ψ).toAlgebra
  let _ : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r ↦ (hg r).symm
  exact KaehlerDifferential.map_D R S A B a

theorem kaehlerBaseChange_smul {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (a : A) (ω : KaehlerDifferential R A) :
    kaehlerBaseChange ψ g hg (a • ω) = g a • kaehlerBaseChange ψ g hg ω :=
  (kaehlerBaseChange ψ g hg).map_smulₛₗ a ω

theorem kaehlerBaseChange_comp_kaehlerMap {A A' B B' : Type u}
    [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
    [CommRing B] [Algebra S B] [CommRing B'] [Algebra S B']
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (g' : A' →+* B') (hg' : ∀ r : R, g' (algebraMap R A' r) = algebraMap S B' (ψ r))
    (fA : A →ₐ[R] A') (fB : B →ₐ[S] B')
    (hcomm : ∀ a : A, g' (fA a) = fB (g a)) (ω : KaehlerDifferential R A) :
    kaehlerBaseChange ψ g' hg' (kaehlerMap fA ω) =
      kaehlerMap fB (kaehlerBaseChange ψ g hg ω) := by
  have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, rfl⟩
    rw [kaehlerMap_D, kaehlerBaseChange_D, kaehlerBaseChange_D, kaehlerMap_D, hcomm]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro a x _ hx
    rw [kaehlerMap_smul, kaehlerBaseChange_smul, kaehlerBaseChange_smul, kaehlerMap_smul,
      hcomm, hx]

/-- Pushforward of the full algebraic de Rham exterior algebra along base change `(ψ, g)`. -/
def deRhamAlgBaseChangeMap {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r)) :
    DeRhamAlg R A →+* DeRhamAlg S B := by
  letI : Algebra A (DeRhamAlg S B) :=
    ((algebraMap B (DeRhamAlg S B)).comp g).toAlgebra' fun a x ↦ Algebra.commutes (g a) x
  let ιMap : KaehlerDifferential R A →ₗ[A] DeRhamAlg S B :=
    { toFun := fun ω ↦ ExteriorAlgebra.ι B (kaehlerBaseChange ψ g hg ω)
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun a x ↦ by
        change ExteriorAlgebra.ι B (kaehlerBaseChange ψ g hg (a • x)) =
          algebraMap B (DeRhamAlg S B) (g a) * ExteriorAlgebra.ι B (kaehlerBaseChange ψ g hg x)
        rw [kaehlerBaseChange_smul, map_smul, Algebra.smul_def] }
  exact (ExteriorAlgebra.lift A ⟨ιMap, fun _ ↦ ExteriorAlgebra.ι_sq_zero _⟩).toRingHom

@[simp]
theorem deRhamAlgBaseChangeMap_algebraMap {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r)) (a : A) :
    deRhamAlgBaseChangeMap ψ g hg (algebraMap A (DeRhamAlg R A) a) =
      algebraMap B (DeRhamAlg S B) (g a) := by
  let _ : Algebra A (DeRhamAlg S B) :=
    ((algebraMap B (DeRhamAlg S B)).comp g).toAlgebra' fun a x ↦ Algebra.commutes (g a) x
  exact AlgHom.commutes (ExteriorAlgebra.lift A _) a

@[simp]
theorem deRhamAlgBaseChangeMap_ι {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (ω : KaehlerDifferential R A) :
    deRhamAlgBaseChangeMap ψ g hg (ExteriorAlgebra.ι A ω) =
      ExteriorAlgebra.ι B (kaehlerBaseChange ψ g hg ω) := by
  dsimp only [deRhamAlgBaseChangeMap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [ExteriorAlgebra.lift_ι_apply]
  rfl

theorem deRhamAlgBaseChangeMap_smul {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (a : A) (x : DeRhamAlg R A) :
    deRhamAlgBaseChangeMap ψ g hg (a • x) = g a • deRhamAlgBaseChangeMap ψ g hg x := by
  rw [Algebra.smul_def, map_mul, deRhamAlgBaseChangeMap_algebraMap, ← Algebra.smul_def]

theorem deRhamAlgBaseChangeMap_parity {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (x : DeRhamAlg R A) :
    deRhamAlgBaseChangeMap ψ g hg (deRhamParity R A x) =
      deRhamParity S B (deRhamAlgBaseChangeMap ψ g hg x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => simp [AlgHom.commutes]
  | ι ω => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | mul x y hx hy => simp [map_mul, hx, hy]

theorem deRhamAlgBaseChangeMap_totalDiff {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (x : DeRhamAlg R A) :
    deRhamAlgBaseChangeMap ψ g hg (deRhamTotalDiff R A x) =
      deRhamTotalDiff S B (deRhamAlgBaseChangeMap ψ g hg x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamTotalDiff_algebraMap, deRhamAlgBaseChangeMap_ι, kaehlerBaseChange_D,
      deRhamAlgBaseChangeMap_algebraMap, deRhamTotalDiff_algebraMap]
  | ι ω =>
    have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, rfl⟩
      rw [deRhamTotalDiff_ι_D, map_zero, deRhamAlgBaseChangeMap_ι, kaehlerBaseChange_D,
        deRhamTotalDiff_ι_D]
    · simp
    · intro u v _ _ hu hv
      simp [map_add, hu, hv]
    · intro a u _ hu
      rw [map_smul, Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap,
        AlgHom.commutes, map_add, map_mul, map_mul, map_mul, deRhamAlgBaseChangeMap_ι,
        kaehlerBaseChange_D, deRhamAlgBaseChangeMap_algebraMap, hu, deRhamAlgBaseChangeMap_ι,
        deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes]
  | add x y hx hy => simp [map_add, hx, hy]
  | mul x y hx hy =>
    rw [deRhamTotalDiff_mul, map_add, map_mul, map_mul, hx, hy,
      deRhamAlgBaseChangeMap_parity, map_mul, deRhamTotalDiff_mul]

theorem deRhamAlgBaseChangeMap_ιMulti {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (r : ℕ) (v : Fin r → KaehlerDifferential R A) :
    deRhamAlgBaseChangeMap ψ g hg (ExteriorAlgebra.ιMulti A r v) =
      ExteriorAlgebra.ιMulti B r (fun i ↦ kaehlerBaseChange ψ g hg (v i)) := by
  induction r with
  | zero => rw [ExteriorAlgebra.ιMulti_zero_apply, map_one, ExteriorAlgebra.ιMulti_zero_apply]
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, deRhamAlgBaseChangeMap_ι,
      ExteriorAlgebra.ιMulti_succ_apply, ih]
    rfl

theorem deRhamAlgBaseChangeMap_mem_exteriorPower {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    {r : ℕ} {x : DeRhamAlg R A} (hx : x ∈ ⋀[A]^r (KaehlerDifferential R A)) :
    deRhamAlgBaseChangeMap ψ g hg x ∈ ⋀[B]^r (KaehlerDifferential S B) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A r] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    rw [deRhamAlgBaseChangeMap_ιMulti]
    exact ExteriorAlgebra.ιMulti_range B r (Set.mem_range_self _)
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro a u _ hu
    rw [deRhamAlgBaseChangeMap_smul]
    exact Submodule.smul_mem _ (g a) hu

theorem deRhamAlgBaseChangeMap_comp_deRhamAlgMap {A A' B B' : Type u}
    [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
    [CommRing B] [Algebra S B] [CommRing B'] [Algebra S B']
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (g' : A' →+* B') (hg' : ∀ r : R, g' (algebraMap R A' r) = algebraMap S B' (ψ r))
    (fA : A →ₐ[R] A') (fB : B →ₐ[S] B')
    (hcomm : ∀ a : A, g' (fA a) = fB (g a)) (x : DeRhamAlg R A) :
    deRhamAlgBaseChangeMap ψ g' hg' (deRhamAlgMap fA x) =
      deRhamAlgMap fB (deRhamAlgBaseChangeMap ψ g hg x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    simp only [deRhamAlgMap_algebraMap, deRhamAlgBaseChangeMap_algebraMap, hcomm]
  | ι ω =>
    simp only [deRhamAlgMap_ι, deRhamAlgBaseChangeMap_ι,
      kaehlerBaseChange_comp_kaehlerMap ψ g hg g' hg' fA fB hcomm]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- Semilinear base change on differential `r`-forms `Ωʳ_{A/R} →ₛₗ[ψ] Ωʳ_{B/S}`. -/
def deRhamBaseChange {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r)) (r : ℕ) :
    deRhamModule R A r →ₛₗ[ψ] deRhamModule S B r where
  toFun ω := ⟨deRhamAlgBaseChangeMap ψ g hg ω.1,
    deRhamAlgBaseChangeMap_mem_exteriorPower ψ g hg ω.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c ω := by
    apply Subtype.ext
    change deRhamAlgBaseChangeMap ψ g hg (c • ω.1) = ψ c • deRhamAlgBaseChangeMap ψ g hg ω.1
    rw [← algebraMap_smul A c ω.1, deRhamAlgBaseChangeMap_smul, hg c, algebraMap_smul]

@[simp]
theorem deRhamBaseChange_coe {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (r : ℕ) (ω : deRhamModule R A r) :
    (deRhamBaseChange ψ g hg r ω).1 = deRhamAlgBaseChangeMap ψ g hg ω.1 := rfl

theorem deRhamBaseChange_smul {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (r : ℕ) (a : A) (ω : deRhamModule R A r) :
    deRhamBaseChange ψ g hg r (a • ω) = g a • deRhamBaseChange ψ g hg r ω :=
  Subtype.ext (deRhamAlgBaseChangeMap_smul ψ g hg a ω.1)

theorem deRhamBaseChange_diff {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (r : ℕ) (ω : deRhamModule R A r) :
    deRhamBaseChange ψ g hg (r + 1) (deRhamDiff R A r ω) =
      deRhamDiff S B r (deRhamBaseChange ψ g hg r ω) :=
  Subtype.ext (deRhamAlgBaseChangeMap_totalDiff ψ g hg ω.1)

theorem deRhamBaseChange_ιMulti {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (r : ℕ) (v : Fin r → KaehlerDifferential R A) :
    deRhamBaseChange ψ g hg r (exteriorPower.ιMulti A r v) =
      exteriorPower.ιMulti B r (fun i ↦ kaehlerBaseChange ψ g hg (v i)) :=
  Subtype.ext (deRhamAlgBaseChangeMap_ιMulti ψ g hg r v)

theorem deRhamBaseChange_comp_deRhamMap {A A' B B' : Type u}
    [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
    [CommRing B] [Algebra S B] [CommRing B'] [Algebra S B']
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (g' : A' →+* B') (hg' : ∀ r : R, g' (algebraMap R A' r) = algebraMap S B' (ψ r))
    (fA : A →ₐ[R] A') (fB : B →ₐ[S] B')
    (hcomm : ∀ a : A, g' (fA a) = fB (g a)) (r : ℕ) (ω : deRhamModule R A r) :
    deRhamBaseChange ψ g' hg' r (deRhamMap fA r ω) =
      deRhamMap fB r (deRhamBaseChange ψ g hg r ω) :=
  Subtype.ext (deRhamAlgBaseChangeMap_comp_deRhamAlgMap ψ g hg g' hg' fA fB hcomm ω.1)

theorem deRhamBaseChange_oneEquiv {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (ω : deRhamModule R A 1) :
    exteriorPower.oneEquiv B (KaehlerDifferential S B) (deRhamBaseChange ψ g hg 1 ω) =
      kaehlerBaseChange ψ g hg (exteriorPower.oneEquiv A (KaehlerDifferential R A) ω) := by
  apply (ExteriorAlgebra.ι_leftInverse (R := B)).injective
  rw [deRhamOneEquiv_coe, ← deRhamAlgBaseChangeMap_ι, deRhamOneEquiv_coe]
  rfl

private theorem deRhamBaseChange_cech0_comm {A₁ A₂ B B₁ B₂ B' : Type u}
    [CommRing A₁] [Algebra R A₁] [CommRing A₂] [Algebra R A₂] [CommRing B] [Algebra R B]
    [CommRing B₁] [Algebra S B₁] [CommRing B₂] [Algebra S B₂] [CommRing B'] [Algebra S B']
    (g₁ : A₁ →+* B₁) (hg₁ : ∀ r : R, g₁ (algebraMap R A₁ r) = algebraMap S B₁ (ψ r))
    (g₂ : A₂ →+* B₂) (hg₂ : ∀ r : R, g₂ (algebraMap R A₂ r) = algebraMap S B₂ (ψ r))
    (gB : B →+* B') (hgB : ∀ r : R, gB (algebraMap R B r) = algebraMap S B' (ψ r))
    (f₁ : A₁ →ₐ[R] B) (f₁' : B₁ →ₐ[S] B') (h₁ : ∀ a, gB (f₁ a) = f₁' (g₁ a))
    (f₂ : A₂ →ₐ[R] B) (f₂' : B₂ →ₐ[S] B') (h₂ : ∀ a, gB (f₂ a) = f₂' (g₂ a))
    (r : ℕ) (ω₁ : deRhamModule R A₁ r) (ω₂ : deRhamModule R A₂ r) :
    deRhamBaseChange ψ gB hgB r (deRhamMap f₁ r ω₁ - deRhamMap f₂ r ω₂) =
      deRhamMap f₁' r (deRhamBaseChange ψ g₁ hg₁ r ω₁) -
        deRhamMap f₂' r (deRhamBaseChange ψ g₂ hg₂ r ω₂) := by
  rw [map_sub, deRhamBaseChange_comp_deRhamMap ψ g₁ hg₁ gB hgB f₁ f₁' h₁ r ω₁,
    deRhamBaseChange_comp_deRhamMap ψ g₂ hg₂ gB hgB f₂ f₂' h₂ r ω₂]

private theorem deRhamBaseChange_cech1_zero {A₁ A₂ A₃ T B₁ B₂ B₃ T' : Type u}
    [CommRing A₁] [Algebra R A₁] [CommRing A₂] [Algebra R A₂]
    [CommRing A₃] [Algebra R A₃] [CommRing T] [Algebra R T]
    [CommRing B₁] [Algebra S B₁] [CommRing B₂] [Algebra S B₂]
    [CommRing B₃] [Algebra S B₃] [CommRing T'] [Algebra S T']
    (g₁ : A₁ →+* B₁) (hg₁ : ∀ r : R, g₁ (algebraMap R A₁ r) = algebraMap S B₁ (ψ r))
    (g₂ : A₂ →+* B₂) (hg₂ : ∀ r : R, g₂ (algebraMap R A₂ r) = algebraMap S B₂ (ψ r))
    (g₃ : A₃ →+* B₃) (hg₃ : ∀ r : R, g₃ (algebraMap R A₃ r) = algebraMap S B₃ (ψ r))
    (gT : T →+* T') (hgT : ∀ r : R, gT (algebraMap R T r) = algebraMap S T' (ψ r))
    (f₁ : A₁ →ₐ[R] T) (f₁' : B₁ →ₐ[S] T') (h₁ : ∀ a, gT (f₁ a) = f₁' (g₁ a))
    (f₂ : A₂ →ₐ[R] T) (f₂' : B₂ →ₐ[S] T') (h₂ : ∀ a, gT (f₂ a) = f₂' (g₂ a))
    (f₃ : A₃ →ₐ[R] T) (f₃' : B₃ →ₐ[S] T') (h₃ : ∀ a, gT (f₃ a) = f₃' (g₃ a))
    (r : ℕ) (ω₁ : deRhamModule R A₁ r) (ω₂ : deRhamModule R A₂ r) (ω₃ : deRhamModule R A₃ r)
    (hz : deRhamMap f₁ r ω₁ - deRhamMap f₂ r ω₂ + deRhamMap f₃ r ω₃ = 0) :
    deRhamMap f₁' r (deRhamBaseChange ψ g₁ hg₁ r ω₁) -
      deRhamMap f₂' r (deRhamBaseChange ψ g₂ hg₂ r ω₂) +
      deRhamMap f₃' r (deRhamBaseChange ψ g₃ hg₃ r ω₃) = 0 := by
  rw [← deRhamBaseChange_comp_deRhamMap ψ g₁ hg₁ gT hgT f₁ f₁' h₁ r ω₁,
    ← deRhamBaseChange_comp_deRhamMap ψ g₂ hg₂ gT hgT f₂ f₂' h₂ r ω₂,
    ← deRhamBaseChange_comp_deRhamMap ψ g₃ hg₃ gT hgT f₃ f₃' h₃ r ω₃,
    ← map_sub, ← map_add, hz, map_zero]

end BaseChangeDeRham

section BaseChangeCartier

variable {R S : Type u} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime] [CharP R p] [CharP S p]
variable (ψ : R →+* S)

/-- Auxiliary wrapper to build `frobTwistBaseChange` without shadowing `Algebra` instances. -/
private def FrobBCTarget {R S : Type u} [CommRing R] [CommRing S]
    (_ψ : R →+* S) (_p : ℕ) (T : Type u) : Type u := T

private instance {T : Type u} [CommRing T] : CommRing (FrobBCTarget ψ p T) :=
  inferInstanceAs (CommRing T)

private def frobBCTargetEquiv {T : Type u} [CommRing T] :
    T ≃+* FrobBCTarget ψ p T := RingEquiv.refl T

private instance {T : Type u} [CommRing T] [Algebra S T] :
    Algebra R (FrobBCTarget ψ p T) :=
  ((frobBCTargetEquiv (ψ := ψ) (p := p)).toRingHom.comp
    ((algebraMap S T).comp (ψ.comp (frobenius R p)))).toAlgebra

/-- Base change of relative Frobenius twists along `ψ : R →+* S` and compatible `g : A →+* B`. -/
def frobTwistBaseChange {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r)) :
    FrobTwist R p A →+* FrobTwist S p B := by
  let T := FrobTwist S p B
  let fA : A →ₐ[R] FrobBCTarget ψ p T :=
    { __ := (frobBCTargetEquiv (ψ := ψ) (p := p)).toRingHom.comp
        ((FrobTwist.includeLeft S p B).comp g)
      commutes' := fun r ↦ by
        change FrobTwist.tmul S p B (g (algebraMap R A r)) 1 =
          algebraMap S (FrobTwist S p B) (ψ (r ^ p))
        rw [hg r, map_pow, frobTwist_tmul_algebraMap] }
  let fS : FrobScalar R p →ₐ[R] FrobBCTarget ψ p T :=
    { __ := (frobBCTargetEquiv (ψ := ψ) (p := p)).toRingHom.comp
        ((algebraMap S T).comp (ψ.comp (FrobScalar.of R p).symm.toRingHom))
      commutes' := fun r ↦ rfl }
  exact (frobBCTargetEquiv (ψ := ψ) (p := p)).symm.toRingHom.comp
    (Algebra.TensorProduct.lift fA fS (fun _ _ ↦ Commute.all _ _)).toRingHom

@[simp]
theorem frobTwistBaseChange_tmul {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (a : A) (r : R) :
    frobTwistBaseChange p ψ g hg (FrobTwist.tmul R p A a r) =
      FrobTwist.tmul S p B (g a) (ψ r) := by
  change FrobTwist.tmul S p B (g a) 1 * algebraMap S (FrobTwist S p B) (ψ r) =
    FrobTwist.tmul S p B (g a) (ψ r)
  rw [FrobTwist.tmul_eq_smul, Algebra.smul_def, mul_comm, map_one, one_mul,
    ← Algebra.smul_def, ← FrobTwist.tmul_eq_smul]

theorem frobTwistBaseChange_algebraMap {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (r : R) :
    frobTwistBaseChange p ψ g hg (algebraMap R (FrobTwist R p A) r) =
      algebraMap S (FrobTwist S p B) (ψ r) := by
  change frobTwistBaseChange p ψ g hg (FrobTwist.tmul R p A 1 r) =
    FrobTwist.tmul S p B 1 (ψ r)
  rw [frobTwistBaseChange_tmul, map_one]

theorem frobTwistBaseChange_relFrob {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (x : FrobTwist R p A) :
    relFrob S p B (frobTwistBaseChange p ψ g hg x) = g (relFrob R p A x) := by
  induction x using FrobTwist.induction_on with
  | pure a r =>
    rw [frobTwistBaseChange_tmul, relFrob, FrobTwist.relFrob_tmul, relFrob,
      FrobTwist.relFrob_tmul, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, hg]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Base change on local de Rham cohomology `H_dR_local R A r →ₛₗ H_dR_local S B r`. -/
def H_dR_local_baseChange {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r)) (r : ℕ) :
    H_dR_local (p := p) R A r →ₛₗ[frobTwistBaseChange p ψ g hg] H_dR_local (p := p) S B r := by
  let fForm : deRhamModule R A r →ₛₗ[frobTwistBaseChange p ψ g hg] deRhamModule S B r :=
    { toFun := deRhamBaseChange ψ g hg r
      map_add' := map_add _
      map_smul' := fun c ω ↦ by
        change deRhamBaseChange ψ g hg r (relFrob R p A c • ω) =
          relFrob S p B (frobTwistBaseChange p ψ g hg c) • deRhamBaseChange ψ g hg r ω
        rw [deRhamBaseChange_smul, frobTwistBaseChange_relFrob] }
  let fCyc : (deRhamFrobComplex R p A).cycles (Int.ofNat r) →ₛₗ[frobTwistBaseChange p ψ g hg]
      (deRhamFrobComplex S p B).cycles (Int.ofNat r) :=
    fForm.restrict fun ω hω ↦ by
      change deRhamDiff S B r (deRhamBaseChange ψ g hg r ω) = 0
      change deRhamDiff R A r ω = 0 at hω
      rw [← deRhamBaseChange_diff, hω, map_zero]
  refine Submodule.mapQ ((deRhamFrobComplex R p A).boundariesInCycles (Int.ofNat r))
    ((deRhamFrobComplex S p B).boundariesInCycles (Int.ofNat r)) fCyc ?_
  rintro ⟨ω, hω⟩ hbd
  change deRhamBaseChange ψ g hg r ω ∈ (deRhamFrobComplex S p B).boundaries (Int.ofNat r)
  cases r with
  | zero =>
    obtain ⟨η, hη⟩ := hbd
    have h0 : η = 0 := Subsingleton.elim (α := PUnit) _ _
    rw [h0, map_zero] at hη
    change (0 : deRhamModule R A 0) = ω at hη
    rw [← hη, map_zero]
    exact Submodule.zero_mem _
  | succ r =>
    obtain ⟨η, hη⟩ := ((deRhamFrobComplex R p A).mem_boundaries_succ_iff (Int.ofNat r) ω).mp hbd
    let η' : deRhamModule R A r := η
    apply ((deRhamFrobComplex S p B).mem_boundaries_succ_iff (Int.ofNat r) _).mpr
    refine ⟨deRhamBaseChange ψ g hg r η', ?_⟩
    change deRhamDiff S B r (deRhamBaseChange ψ g hg r η') = deRhamBaseChange ψ g hg (r + 1) ω
    rw [← deRhamBaseChange_diff]
    exact congrArg (deRhamBaseChange ψ g hg (r + 1)) hη

@[simp]
theorem H_dR_local_baseChange_mkH {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (r : ℕ) (ω : deRhamModule R A r) (hω : deRhamDiff R A r ω = 0) :
    H_dR_local_baseChange p ψ g hg r ((deRhamFrobComplex R p A).mkH (Int.ofNat r) ω hω) =
      (deRhamFrobComplex S p B).mkH (Int.ofNat r) (deRhamBaseChange ψ g hg r ω)
        ((deRhamBaseChange_diff ψ g hg r ω).symm.trans ((congrArg _ hω).trans (map_zero _))) :=
  rfl

private theorem H_dR_local_baseChange_base_smul {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (r : ℕ) (c : R) (x : H_dR_local (p := p) R A r) :
    H_dR_local_baseChange p ψ g hg r (c • x) = ψ c • H_dR_local_baseChange p ψ g hg r x := by
  change H_dR_local_baseChange p ψ g hg r (algebraMap R (FrobTwist R p A) c • x) = _
  rw [map_smulₛₗ, frobTwistBaseChange_algebraMap]
  rfl

omit [Fact p.Prime] [CharP R p] [CharP S p] in
private theorem invCartierOneForm_baseChange {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r)) (a : A) :
    deRhamBaseChange ψ g hg 1 (invCartierOneForm R p A a) =
      invCartierOneForm S p B (g a) := by
  apply Subtype.ext
  change deRhamAlgBaseChangeMap ψ g hg (a ^ (p - 1) • ExteriorAlgebra.ι A (KaehlerDifferential.D R A a)) =
    g a ^ (p - 1) • ExteriorAlgebra.ι B (KaehlerDifferential.D S B (g a))
  rw [deRhamAlgBaseChangeMap_smul, map_pow, deRhamAlgBaseChangeMap_ι, kaehlerBaseChange_D]

private theorem invCartierOneClass_baseChange {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r)) (a : A) :
    H_dR_local_baseChange p ψ g hg 1 (invCartierOneClass R p A a) =
      invCartierOneClass S p B (g a) := by
  apply congrArg Submodule.Quotient.mk
  exact Subtype.ext (invCartierOneForm_baseChange p ψ g hg a)

private theorem invCartierOneTensorAdd_baseChange {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (x : FrobTwist R p A) :
    H_dR_local_baseChange p ψ g hg 1 (invCartierOneTensorAdd R p A x) =
      invCartierOneTensorAdd S p B (frobTwistBaseChange p ψ g hg x) := by
  induction x using FrobTwist.induction_on with
  | pure a r =>
    rw [frobTwistBaseChange_tmul, invCartierOneTensorAdd_tmul, invCartierOneTensorAdd_tmul,
      H_dR_local_baseChange_base_smul, invCartierOneClass_baseChange]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem invCartierOneKaehlerTwist_baseChange {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (η : KaehlerDifferential R (FrobTwist R p A)) :
    H_dR_local_baseChange p ψ g hg 1 ((invCartierOneTwistDerivation R p A).liftKaehlerDifferential η) =
      (invCartierOneTwistDerivation S p B).liftKaehlerDifferential
        (kaehlerBaseChange ψ (frobTwistBaseChange p ψ g hg)
          (frobTwistBaseChange_algebraMap p ψ g hg) η) := by
  have hη : η ∈ Submodule.span (FrobTwist R p A)
      (Set.range (KaehlerDifferential.D R (FrobTwist R p A))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hη using Submodule.span_induction with
  | mem η hη =>
    obtain ⟨x, rfl⟩ := hη
    rw [kaehlerBaseChange_D, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact invCartierOneTensorAdd_baseChange p ψ g hg x
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c η _ hη =>
    simp only [map_smul, map_smulₛₗ, hη]

private theorem H_dR_local_wedgeOne_baseChange {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (r : ℕ) (v : Fin r → H_dR_local (p := p) R A 1) :
    H_dR_local_baseChange p ψ g hg r (H_dR_local.wedgeOne R p A r v) =
      H_dR_local.wedgeOne S p B r (fun i ↦ H_dR_local_baseChange p ψ g hg 1 (v i)) := by
  let ω : Fin r → (deRhamFrobComplex R p A).cycles 1 := fun i ↦ (v i).out
  let η : Fin r → (deRhamFrobComplex S p B).cycles 1 := fun i ↦
    ⟨deRhamBaseChange ψ g hg 1 (ω i).val,
      (deRhamBaseChange_diff ψ g hg 1 (ω i).val).symm.trans
        ((congrArg _ (ω i).property).trans (map_zero _))⟩
  have hη : (fun i ↦ (deRhamFrobComplex S p B).mkH 1 (η i).val (η i).property) =
      (fun i ↦ H_dR_local_baseChange p ψ g hg 1 (v i)) := by
    funext i
    exact congrArg (H_dR_local_baseChange p ψ g hg 1) (Submodule.Quotient.mk_out (v i))
  refine (congrArg (H_dR_local_baseChange p ψ g hg r)
    (H_dR_local.wedgeOne_apply R p A r v)).trans ?_
  refine Eq.trans ?_ ((H_dR_local.wedgeOne_mkH S p B r η).symm.trans
    (congrArg (H_dR_local.wedgeOne S p B r) hη))
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  apply Subtype.ext
  change deRhamAlgBaseChangeMap ψ g hg (ExteriorAlgebra.ιMulti A r
    (fun i ↦ exteriorPower.oneEquiv A (KaehlerDifferential R A) (ω i).val)) =
      ExteriorAlgebra.ιMulti B r
        (fun i ↦ exteriorPower.oneEquiv B (KaehlerDifferential S B)
          (deRhamBaseChange ψ g hg 1 (ω i).val))
  rw [deRhamAlgBaseChangeMap_ιMulti]
  congr 1
  funext i
  exact (deRhamBaseChange_oneEquiv ψ g hg (ω i).val).symm

/-- Intrinsic inverse Cartier commutes with arbitrary base change `(ψ, g)`. -/
theorem invCartier_baseChange {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (r : ℕ) (ω : deRhamModule R (FrobTwist R p A) r) :
    H_dR_local_baseChange p ψ g hg r (invCartier R p A r ω) =
      invCartier S p B r
        (deRhamBaseChange ψ (frobTwistBaseChange p ψ g hg)
          (frobTwistBaseChange_algebraMap p ψ g hg) r ω) := by
  have hω : ω ∈ Submodule.span (FrobTwist R p A)
      (Set.range (exteriorPower.ιMulti (FrobTwist R p A) r)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hω using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨v, rfl⟩ := hω
    rw [deRhamBaseChange_ιMulti, invCartier_ιMulti, invCartier_ιMulti,
      H_dR_local_wedgeOne_baseChange]
    congr 1
    funext i
    exact invCartierOneKaehlerTwist_baseChange p ψ g hg (v i)
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c ω _ hω =>
    simp only [map_smul, deRhamBaseChange_smul, map_smulₛₗ, hω]

/-- Coordinate-free base-change naturality of `etaleCartier` along any ring homomorphism
`ψ : R →+* S` between characteristic-`p` rings and compatible `g : A →+* B`. -/
theorem etaleCartier_baseChange {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (n k : ℕ) (φA : MvPolynomial (Fin n) R →ₐ[R] A) [HasEtaleFrobSquare R p φA]
    (φB : MvPolynomial (Fin k) S →ₐ[S] B) [HasEtaleFrobSquare S p φB]
    (r : ℕ) (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r)) :
    etaleCartier S p k φB r
        ⟨deRhamBaseChange ψ g hg r ω.1,
          (deRhamBaseChange_diff ψ g hg r ω.1).symm.trans
            ((congrArg _ ω.2).trans (map_zero _))⟩ =
      deRhamBaseChange ψ (frobTwistBaseChange p ψ g hg)
        (frobTwistBaseChange_algebraMap p ψ g hg) r
        (etaleCartier R p n φA r ω) := by
  apply (invCartier_bijective_of_frobSquare S p k φB r).injective
  rw [invCartier_etaleCartier, ← invCartier_baseChange, invCartier_etaleCartier]
  rfl

end BaseChangeCartier

section BaseChangeHypersurface

variable {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S)

/-- Base change of `chartRing F a` along `ψ : R →+* S` when `MvPolynomial.map ψ F = F'`. -/
def chartRingBaseChange (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (a : Fin 6) :
    chartRing F a →+* chartRing F' a := by
  let raw : MvPolynomial (AffineCoord a) R →+* chartRing F' a :=
    (chartMap F' a).toRingHom.comp (MvPolynomial.map ψ)
  have hker : dehomog a F ∈ RingHom.ker raw := by
    change chartMap F' a (MvPolynomial.map ψ (dehomog a F)) = 0
    rw [map_dehomog, hF', chart_equation]
  exact Ideal.Quotient.lift (Ideal.span {dehomog a F}) raw (fun _ hx ↦
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hker)) hx)

@[simp]
theorem chartRingBaseChange_chartMap (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (a : Fin 6) (P : MvPolynomial (AffineCoord a) R) :
    chartRingBaseChange ψ F F' hF' a (chartMap F a P) =
      chartMap F' a (MvPolynomial.map ψ P) := rfl

theorem chartRingBaseChange_algebraMap (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (a : Fin 6) (r : R) :
    chartRingBaseChange ψ F F' hF' a (algebraMap R (chartRing F a) r) =
      algebraMap S (chartRing F' a) (ψ r) := by
  change chartMap F' a (MvPolynomial.map ψ (C r)) = chartMap F' a (C (ψ r))
  rw [map_C]

theorem chartRingBaseChange_dehomogPart (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (a i : Fin 6) :
    chartRingBaseChange ψ F F' hF' a (dehomogPart a i F) = dehomogPart a i F' := by
  rw [dehomogPart, chartRingBaseChange_chartMap, map_dehomog, ← pderiv_map, hF']
  rfl

theorem chartRingBaseChange_chartCoord (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (a k : Fin 6) :
    chartRingBaseChange ψ F F' hF' a (chartCoord F a k) = chartCoord F' a k := by
  rw [chartCoord, chartRingBaseChange_chartMap, map_dehomog, map_X]
  rfl

theorem chartRingBaseChange_overlapDenominator (F : MvPolynomial (Fin 6) R)
    (F' : MvPolynomial (Fin 6) S) (hF' : MvPolynomial.map ψ F = F') (ia jb : ChartIdx) :
    chartRingBaseChange ψ F F' hF' ia.1.2 (overlapDenominator F ia jb) =
      overlapDenominator F' ia jb := by
  dsimp only [overlapDenominator]
  rw [map_mul, map_mul, chartRingBaseChange_dehomogPart, chartRingBaseChange_chartCoord,
    chartRingBaseChange_dehomogPart]

/-- Base change of `etaleChartRing F ia` along `ψ : R →+* S`. -/
def etaleChartBaseChange (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia : ChartIdx) :
    etaleChartRing F ia →+* etaleChartRing F' ia :=
  IsLocalization.Away.lift (dehomogPart ia.1.2 ia.1.1 F)
    (g := (algebraMap (chartRing F' ia.1.2) (etaleChartRing F' ia)).comp
      (chartRingBaseChange ψ F F' hF' ia.1.2))
    (by
      rw [RingHom.comp_apply, chartRingBaseChange_dehomogPart]
      exact IsLocalization.Away.algebraMap_isUnit (dehomogPart ia.1.2 ia.1.1 F'))

@[simp]
theorem etaleChartBaseChange_base (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia : ChartIdx) (x : chartRing F ia.1.2) :
    etaleChartBaseChange ψ F F' hF' ia (algebraMap (chartRing F ia.1.2) (etaleChartRing F ia) x) =
      algebraMap (chartRing F' ia.1.2) (etaleChartRing F' ia)
        (chartRingBaseChange ψ F F' hF' ia.1.2 x) :=
  IsLocalization.Away.lift_eq (dehomogPart ia.1.2 ia.1.1 F) _ x

@[simp]
theorem etaleChartBaseChange_chartMap (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia : ChartIdx) (P : MvPolynomial (AffineCoord ia.1.2) R) :
    etaleChartBaseChange ψ F F' hF' ia (etaleChartMap F ia P) =
      etaleChartMap F' ia (MvPolynomial.map ψ P) :=
  etaleChartBaseChange_base ψ F F' hF' ia (chartMap F ia.1.2 P)

theorem etaleChartBaseChange_algebraMap (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia : ChartIdx) (r : R) :
    etaleChartBaseChange ψ F F' hF' ia (algebraMap R (etaleChartRing F ia) r) =
      algebraMap S (etaleChartRing F' ia) (ψ r) := by
  rw [IsScalarTower.algebraMap_apply R (chartRing F ia.1.2) (etaleChartRing F ia),
    etaleChartBaseChange_base, chartRingBaseChange_algebraMap,
    ← IsScalarTower.algebraMap_apply S (chartRing F' ia.1.2) (etaleChartRing F' ia)]

/-- Base change of `overlapRing F ia jb` along `ψ : R →+* S`. -/
def overlapBaseChange (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia jb : ChartIdx) :
    overlapRing F ia jb →+* overlapRing F' ia jb :=
  IsLocalization.Away.lift (overlapDenominator F ia jb)
    (g := (algebraMap (chartRing F' ia.1.2) (overlapRing F' ia jb)).comp
      (chartRingBaseChange ψ F F' hF' ia.1.2))
    (by
      rw [RingHom.comp_apply, chartRingBaseChange_overlapDenominator]
      exact IsLocalization.Away.algebraMap_isUnit (overlapDenominator F' ia jb))

@[simp]
theorem overlapBaseChange_base (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia jb : ChartIdx) (x : chartRing F ia.1.2) :
    overlapBaseChange ψ F F' hF' ia jb (overlapBase F ia jb x) =
      overlapBase F' ia jb (chartRingBaseChange ψ F F' hF' ia.1.2 x) :=
  IsLocalization.Away.lift_eq (overlapDenominator F ia jb) _ x

theorem overlapBaseChange_algebraMap (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia jb : ChartIdx) (r : R) :
    overlapBaseChange ψ F F' hF' ia jb (algebraMap R (overlapRing F ia jb) r) =
      algebraMap S (overlapRing F' ia jb) (ψ r) := by
  rw [IsScalarTower.algebraMap_apply R (chartRing F ia.1.2) (overlapRing F ia jb)]
  change overlapBaseChange ψ F F' hF' ia jb (overlapBase F ia jb (algebraMap R (chartRing F ia.1.2) r)) = _
  rw [overlapBaseChange_base, chartRingBaseChange_algebraMap]
  exact (IsScalarTower.algebraMap_apply S (chartRing F' ia.1.2) (overlapRing F' ia jb) (ψ r)).symm

@[simp]
theorem overlapBaseChange_coord (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia jb : ChartIdx) (k : Fin 6) :
    overlapBaseChange ψ F F' hF' ia jb (overlapCoord F ia jb k) =
      overlapCoord F' ia jb k := by
  rw [overlapCoord, overlapBaseChange_base, chartRingBaseChange_chartCoord]
  rfl

/-- Base change of `tripleOverlapRing F ia jb kc` along `ψ : R →+* S`. -/
def tripleBaseChange (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia jb kc : ChartIdx) :
    tripleOverlapRing F ia jb kc →+* tripleOverlapRing F' ia jb kc :=
  IsLocalization.Away.lift (overlapDenominator F ia jb * overlapDenominator F ia kc)
    (g := (algebraMap (chartRing F' ia.1.2) (tripleOverlapRing F' ia jb kc)).comp
      (chartRingBaseChange ψ F F' hF' ia.1.2))
    (by
      rw [RingHom.comp_apply, map_mul, chartRingBaseChange_overlapDenominator,
        chartRingBaseChange_overlapDenominator]
      exact IsLocalization.Away.algebraMap_isUnit
        (overlapDenominator F' ia jb * overlapDenominator F' ia kc))

@[simp]
theorem tripleBaseChange_base (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia jb kc : ChartIdx) (x : chartRing F ia.1.2) :
    tripleBaseChange ψ F F' hF' ia jb kc (tripleBase F ia jb kc x) =
      tripleBase F' ia jb kc (chartRingBaseChange ψ F F' hF' ia.1.2 x) :=
  IsLocalization.Away.lift_eq (overlapDenominator F ia jb * overlapDenominator F ia kc) _ x

theorem tripleBaseChange_algebraMap (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia jb kc : ChartIdx) (r : R) :
    tripleBaseChange ψ F F' hF' ia jb kc (algebraMap R (tripleOverlapRing F ia jb kc) r) =
      algebraMap S (tripleOverlapRing F' ia jb kc) (ψ r) := by
  rw [IsScalarTower.algebraMap_apply R (chartRing F ia.1.2) (tripleOverlapRing F ia jb kc)]
  change tripleBaseChange ψ F F' hF' ia jb kc
      (tripleBase F ia jb kc (algebraMap R (chartRing F ia.1.2) r)) = _
  rw [tripleBaseChange_base, chartRingBaseChange_algebraMap]
  exact (IsScalarTower.algebraMap_apply S (chartRing F' ia.1.2)
    (tripleOverlapRing F' ia jb kc) (ψ r)).symm

theorem overlapBaseChange_resLeft (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia jb : ChartIdx) (a : etaleChartRing F ia) :
    overlapBaseChange ψ F F' hF' ia jb (resLeft F ia jb a) =
      resLeft F' ia jb (etaleChartBaseChange ψ F F' hF' ia a) := by
  have hcomp : (overlapBaseChange ψ F F' hF' ia jb).comp (resLeft F ia jb).toRingHom =
      (resLeft F' ia jb).toRingHom.comp (etaleChartBaseChange ψ F F' hF' ia) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (dehomogPart ia.1.2 ia.1.1 F))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      resLeft_base, overlapBaseChange_base, etaleChartBaseChange_base]
  exact RingHom.congr_fun hcomp a

theorem overlapBaseChange_resRight (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF : F.IsHomogeneous 6) (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6) (ia jb : ChartIdx) (a : etaleChartRing F jb) :
    overlapBaseChange ψ F F' hF' ia jb (resRight F hF ia jb a) =
      resRight F' hF'_hom ia jb (etaleChartBaseChange ψ F F' hF' jb a) := by
  have hscale : overlapBaseChange ψ F F' hF' ia jb (↑(overlapScale F ia jb)⁻¹) =
      (↑(overlapScale F' ia jb)⁻¹ : overlapRing F' ia jb) := by
    have hs1 : (overlapScale F ia jb : overlapRing F ia jb) = overlapCoord F ia jb jb.1.2 :=
      (overlap_units F ia jb).2.1.unit_spec
    have hs2 : (overlapScale F' ia jb : overlapRing F' ia jb) = overlapCoord F' ia jb jb.1.2 :=
      (overlap_units F' ia jb).2.1.unit_spec
    apply (overlapScale F' ia jb).isUnit.mul_right_inj.mp
    have hmul : (overlapScale F' ia jb : overlapRing F' ia jb) *
        overlapBaseChange ψ F F' hF' ia jb (↑(overlapScale F ia jb)⁻¹) =
        overlapBaseChange ψ F F' hF' ia jb
          ((overlapScale F ia jb : overlapRing F ia jb) * ↑(overlapScale F ia jb)⁻¹) := by
      rw [map_mul, hs1, hs2, overlapBaseChange_coord]
    rw [hmul, Units.mul_inv, map_one, Units.mul_inv]
  have hcomp : (overlapBaseChange ψ F F' hF' ia jb).comp (resRight F hF ia jb).toRingHom =
      (resRight F' hF'_hom ia jb).toRingHom.comp (etaleChartBaseChange ψ F F' hF' jb) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (dehomogPart jb.1.2 jb.1.1 F))
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have h1 : algebraMap (chartRing F jb.1.2) (etaleChartRing F jb)
          (Ideal.Quotient.mk (Ideal.span {dehomog jb.1.2 F}) (C r)) =
          algebraMap R (etaleChartRing F jb) r := rfl
      rw [h1, AlgHom.commutes, overlapBaseChange_algebraMap, etaleChartBaseChange_algebraMap,
        AlgHom.commutes]
    · intro k
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have h1 : algebraMap (chartRing F jb.1.2) (etaleChartRing F jb)
          (Ideal.Quotient.mk (Ideal.span {dehomog jb.1.2 F}) (X k)) =
          etaleChartMap F jb (X k) := rfl
      rw [h1, resRight_apply, etaleChartBaseChange_chartMap, map_X, resRight_apply,
        overlapNormalizedEval, overlapNormalizedEval, normalizedEval, normalizedEval,
        aeval_X, aeval_X, map_mul, hscale, overlapBaseChange_coord]
  exact RingHom.congr_fun hcomp a

theorem tripleBaseChange_left (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia jb kc : ChartIdx) (a : overlapRing F ia jb) :
    tripleBaseChange ψ F F' hF' ia jb kc (overlapToTripleLeft F ia jb kc a) =
      overlapToTripleLeft F' ia jb kc (overlapBaseChange ψ F F' hF' ia jb a) := by
  have hcomp : (tripleBaseChange ψ F F' hF' ia jb kc).comp (overlapToTripleLeft F ia jb kc).toRingHom =
      (overlapToTripleLeft F' ia jb kc).toRingHom.comp (overlapBaseChange ψ F F' hF' ia jb) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDenominator F ia jb))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change tripleBaseChange ψ F F' hF' ia jb kc (overlapToTripleLeft F ia jb kc (overlapBase F ia jb x)) =
      overlapToTripleLeft F' ia jb kc (overlapBaseChange ψ F F' hF' ia jb (overlapBase F ia jb x))
    rw [overlapToTripleLeft_base, tripleBaseChange_base, overlapBaseChange_base,
      overlapToTripleLeft_base]
  exact RingHom.congr_fun hcomp a

theorem tripleBaseChange_outer (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (ia jb kc : ChartIdx) (a : overlapRing F ia kc) :
    tripleBaseChange ψ F F' hF' ia jb kc (overlapToTripleOuter F ia jb kc a) =
      overlapToTripleOuter F' ia jb kc (overlapBaseChange ψ F F' hF' ia kc a) := by
  have hcomp : (tripleBaseChange ψ F F' hF' ia jb kc).comp (overlapToTripleOuter F ia jb kc).toRingHom =
      (overlapToTripleOuter F' ia jb kc).toRingHom.comp (overlapBaseChange ψ F F' hF' ia kc) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDenominator F ia kc))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change tripleBaseChange ψ F F' hF' ia jb kc (overlapToTripleOuter F ia jb kc (overlapBase F ia kc x)) =
      overlapToTripleOuter F' ia jb kc (overlapBaseChange ψ F F' hF' ia kc (overlapBase F ia kc x))
    rw [overlapToTripleOuter_base, tripleBaseChange_base, overlapBaseChange_base,
      overlapToTripleOuter_base]
  exact RingHom.congr_fun hcomp a

theorem tripleBaseChange_middle (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF : F.IsHomogeneous 6) (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6) (ia jb kc : ChartIdx) (a : overlapRing F jb kc) :
    tripleBaseChange ψ F F' hF' ia jb kc (overlapToTripleMiddle F hF ia jb kc a) =
      overlapToTripleMiddle F' hF'_hom ia jb kc (overlapBaseChange ψ F F' hF' jb kc a) := by
  have hcomp : (tripleBaseChange ψ F F' hF' ia jb kc).comp (overlapToTripleMiddle F hF ia jb kc).toRingHom =
      (overlapToTripleMiddle F' hF'_hom ia jb kc).toRingHom.comp (overlapBaseChange ψ F F' hF' jb kc) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDenominator F jb kc))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change tripleBaseChange ψ F F' hF' ia jb kc (overlapToTripleMiddle F hF ia jb kc (overlapBase F jb kc x)) =
      overlapToTripleMiddle F' hF'_hom ia jb kc (overlapBaseChange ψ F F' hF' jb kc (overlapBase F jb kc x))
    rw [overlapToTripleMiddle_base, overlapBaseChange_base, overlapToTripleMiddle_base,
      tripleBaseChange_left, ← resRight_base F hF ia jb x,
      overlapBaseChange_resRight ψ F F' hF hF' hF'_hom ia jb, etaleChartBaseChange_base,
      resRight_base]
  exact RingHom.congr_fun hcomp a

/-- Integral coordinate evaluation commutes with base change `(ψ, g)`. -/
private theorem integralCoordinateEval_baseChange {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (z : Fin 6 → A) (x : ExteriorAlgebra ℤ (AmbientCotangent ℤ)) :
    deRhamAlgBaseChangeMap ψ g hg (integralCoordinateEval R z x) =
      integralCoordinateEval S (fun k ↦ g (z k)) x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap n =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact map_intCast (deRhamAlgBaseChangeMap ψ g hg) n
  | ι v =>
    have hv : v = ∑ k : Fin 6, v k • Pi.basisFun ℤ (Fin 6) k := by
      simpa using ((Pi.basisFun ℤ (Fin 6)).sum_repr v).symm
    rw [hv, map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      integralCoordinateEval_basis, integralCoordinateEval_basis,
      deRhamAlgBaseChangeMap_ι, kaehlerBaseChange_D]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

theorem evaluatedEulerTwo_baseChange {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (z : Fin 6 → A) (i j : Fin 6) :
    deRhamBaseChange ψ g hg 3 (evaluatedEulerTwo R z i j) =
      evaluatedEulerTwo S (fun k ↦ g (z k)) i j := by
  apply Subtype.ext
  rw [deRhamBaseChange_coe, evaluatedEulerTwo_coe_sum, evaluatedEulerTwo_coe_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [deRhamAlgBaseChangeMap_smul, integralCoordinateEval_baseChange]

private theorem gamma_baseChange_abstract {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (zA : Fin 6 → A) (zB : Fin 6 → B) (hz : ∀ k, g (zA k) = zB k)
    (i j : Fin 6) (dA : A) (dB : B) (hd : g dA = dB) (hdB : IsUnit dB)
    (pA : A) (pB : B) (hp : g pA = pB)
    (γA : deRhamModule R A 3) (γB : deRhamModule S B 3)
    (hγA : dA • γA = pA • evaluatedEulerTwo R zA i j)
    (hγB : dB • γB = pB • evaluatedEulerTwo S zB i j) :
    deRhamBaseChange ψ g hg 3 γA = γB := by
  apply unit_scalar_injective hdB
  dsimp only
  calc dB • deRhamBaseChange ψ g hg 3 γA
      = g dA • deRhamBaseChange ψ g hg 3 γA := by rw [hd]
    _ = deRhamBaseChange ψ g hg 3 (dA • γA) := (deRhamBaseChange_smul ψ g hg 3 dA γA).symm
    _ = deRhamBaseChange ψ g hg 3 (pA • evaluatedEulerTwo R zA i j) := by rw [hγA]
    _ = g pA • deRhamBaseChange ψ g hg 3 (evaluatedEulerTwo R zA i j) :=
        deRhamBaseChange_smul ψ g hg 3 pA _
    _ = pB • evaluatedEulerTwo S zB i j := by
        rw [hp, evaluatedEulerTwo_baseChange ψ g hg zA i j, funext hz]
    _ = dB • γB := hγB.symm

/-- Base change of `gamma F P ia jb` along `ψ : R →+* S`. -/
theorem gamma_baseChange (F P : MvPolynomial (Fin 6) R)
    (F' P' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (hP' : MvPolynomial.map ψ P = P')
    (ia jb : ChartIdx) :
    deRhamBaseChange ψ (overlapBaseChange ψ F F' hF' ia jb)
        (overlapBaseChange_algebraMap ψ F F' hF' ia jb) 3 (gamma F P ia jb) =
      gamma F' P' ia jb := by
  have haeval (Q : MvPolynomial (Fin 6) R) :
      overlapBaseChange ψ F F' hF' ia jb (aeval (overlapCoord F ia jb) Q) =
        aeval (overlapCoord F' ia jb) (MvPolynomial.map ψ Q) := by
    rw [overlapCoord_eval, overlapBaseChange_base, chartRingBaseChange_chartMap, map_dehomog,
      overlapCoord_eval]
  have hi : IsUnit (aeval (overlapCoord F' ia jb) (pderiv ia.1.1 F')) := by
    simpa only [overlapCoord_eval, dehomogPart] using (overlap_units F' ia jb).1
  have hj : IsUnit (aeval (overlapCoord F' ia jb) (pderiv jb.1.1 F')) := by
    simpa only [overlapCoord_eval, dehomogPart] using (overlap_units F' ia jb).2.2
  exact gamma_baseChange_abstract ψ
    (overlapBaseChange ψ F F' hF' ia jb) (overlapBaseChange_algebraMap ψ F F' hF' ia jb)
    (overlapCoord F ia jb) (overlapCoord F' ia jb) (overlapBaseChange_coord ψ F F' hF' ia jb)
    ia.1.1 jb.1.1
    (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) * aeval (overlapCoord F ia jb) (pderiv jb.1.1 F))
    (aeval (overlapCoord F' ia jb) (pderiv ia.1.1 F') * aeval (overlapCoord F' ia jb) (pderiv jb.1.1 F'))
    (by rw [map_mul, haeval, haeval, ← pderiv_map, ← pderiv_map, hF'])
    (hi.mul hj)
    (aeval (overlapCoord F ia jb) P) (aeval (overlapCoord F' ia jb) P')
    (by rw [haeval, hP'])
    (gamma F P ia jb) (gamma F' P' ia jb)
    (gamma_denominator_clears F P ia jb) (gamma_denominator_clears F' P' ia jb)

private theorem map_unit_inv_eq {A B : Type u} [CommRing A] [CommRing B]
    (g : A →+* B) (u : Aˣ) (v : Bˣ) (h : g (u : A) = (v : B)) :
    g (↑u⁻¹ : A) = (↑v⁻¹ : B) := by
  apply v.isUnit.mul_right_inj.mp
  calc (v : B) * g (↑u⁻¹ : A) = g (u : A) * g (↑u⁻¹ : A) := by rw [h]
    _ = g ((u : A) * ↑u⁻¹) := (map_mul g _ _).symm
    _ = 1 := by rw [Units.mul_inv, map_one]
    _ = (v : B) * ↑v⁻¹ := (Units.mul_inv v).symm

private theorem deRhamBaseChange_eq_of_smul {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (r : ℕ) (a : A) (b : B) (hab : g a = b)
    (ωA ηA : deRhamModule R A r) (ωB ηB : deRhamModule S B r)
    (hA : ηA = a • ωA) (hB : ηB = b • ωB)
    (hω : deRhamBaseChange ψ g hg r ωA = ωB) :
    deRhamBaseChange ψ g hg r ηA = ηB := by
  rw [hA, hB, deRhamBaseChange_smul, hab, hω]

private theorem deRhamBaseChange_ιMulti_coe_eq {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra S B]
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (r : ℕ) (ωA : deRhamModule R A r) (ωB : deRhamModule S B r)
    (vA : Fin r → KaehlerDifferential R A) (vB : Fin r → KaehlerDifferential S B)
    (hωA : ωA.1 = ExteriorAlgebra.ιMulti A r vA)
    (hωB : ωB.1 = ExteriorAlgebra.ιMulti B r vB)
    (hv : ∀ j, kaehlerBaseChange ψ g hg (vA j) = vB j) :
    deRhamBaseChange ψ g hg r ωA = ωB := by
  apply Subtype.ext
  rw [deRhamBaseChange_coe, hωA, hωB, deRhamAlgBaseChangeMap_ιMulti]
  congr 1
  exact funext hv

/-- Base change of `phi F ia P` along `ψ : R →+* S`. -/
theorem phi_baseChange (F P : MvPolynomial (Fin 6) R)
    (F' P' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (hP' : MvPolynomial.map ψ P = P')
    (ia : ChartIdx) :
    deRhamBaseChange ψ (etaleChartBaseChange ψ F F' hF' ia)
        (etaleChartBaseChange_algebraMap ψ F F' hF' ia) 4 (phi F ia P) =
      phi F' ia P' := by
  let g := etaleChartBaseChange ψ F F' hF' ia
  let hg := etaleChartBaseChange_algebraMap ψ F F' hF' ia
  have hvol : deRhamBaseChange ψ g hg 4 (chartVolume F ia) = chartVolume F' ia :=
    deRhamBaseChange_ιMulti_coe_eq ψ g hg 4 (chartVolume F ia) (chartVolume F' ia)
      (fun j ↦ chartKaehlerBasis F ia (orderedEtaleCoord ia j))
      (fun j ↦ chartKaehlerBasis F' ia (orderedEtaleCoord ia j))
      (chartVolume_coe F ia) (chartVolume_coe F' ia) fun j ↦ by
        rw [chartKaehlerBasis_apply, chartKaehlerBasis_apply, kaehlerBaseChange_D,
          etaleChartBaseChange_chartMap, map_X]
  have hpart : g ((etaleChart_partial_isUnit F ia).unit : etaleChartRing F ia) =
      ((etaleChart_partial_isUnit F' ia).unit : etaleChartRing F' ia) := by
    rw [(etaleChart_partial_isUnit F ia).unit_spec,
      (etaleChart_partial_isUnit F' ia).unit_spec,
      etaleChartBaseChange_chartMap, map_dehomog, ← pderiv_map, hF']
  have hpart_inv : g (↑(etaleChart_partial_isUnit F ia).unit⁻¹ : etaleChartRing F ia) =
      (↑(etaleChart_partial_isUnit F' ia).unit⁻¹ : etaleChartRing F' ia) :=
    map_unit_inv_eq g (etaleChart_partial_isUnit F ia).unit
      (etaleChart_partial_isUnit F' ia).unit hpart
  have hres : g (chartResidueUnit F ia : etaleChartRing F ia) =
      (chartResidueUnit F' ia : etaleChartRing F' ia) := by
    rw [chartResidueUnit, chartResidueUnit, Units.val_mul, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_neg,
      Units.val_one, Units.val_one, map_mul, map_pow, map_neg, map_one, hpart_inv]
  have homega : deRhamBaseChange ψ g hg 4 (omegaCYChart F ia) = omegaCYChart F' ia :=
    deRhamBaseChange_eq_of_smul ψ g hg 4 _ _ hres _ _ _ _
      (omegaCYChart_eq_scalar F ia) (omegaCYChart_eq_scalar F' ia) hvol
  have hcoef : g (phiCoefficientMap F ia P) = phiCoefficientMap F' ia P' := by
    rw [phiCoefficientMap_apply, phiCoefficientMap_apply, map_mul, map_pow, hpart_inv,
      etaleChartBaseChange_chartMap, map_dehomog, map_sub, map_mul, map_mul,
      ← pderiv_map, ← pderiv_map, ← pderiv_map, ← pderiv_map, hF', hP']
  exact deRhamBaseChange_eq_of_smul ψ g hg 4 _ _ hcoef _ _ _ _
    (phi_apply F P ia) (phi_apply F' P' ia) homega

section BaseChangeLocalCartier

variable (p : ℕ) [Fact p.Prime] [CharP R p] [CharP S p]

/-- Compatibility of `frobTwistBaseChange` with `frobTwistEtaleChartEquiv`. -/
theorem frobTwistEtaleChartEquiv_baseChange (F : MvPolynomial (Fin 6) R)
    (F' : MvPolynomial (Fin 6) S) (hF' : MvPolynomial.map ψ F = F') (ia : ChartIdx)
    (x : FrobTwist R p (etaleChartRing F ia)) :
    etaleChartBaseChange ψ (frobPoly p F) (frobPoly p F')
        ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')) ia
        (frobTwistEtaleChartEquiv p F ia x) =
      frobTwistEtaleChartEquiv p F' ia
        (frobTwistBaseChange p ψ (etaleChartBaseChange ψ F F' hF' ia)
          (etaleChartBaseChange_algebraMap ψ F F' hF' ia) x) := by
  let hFp : MvPolynomial.map ψ (frobPoly p F) = frobPoly p F' :=
    (frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')
  have h1 : ∀ a : etaleChartRing F ia,
      etaleChartBaseChange ψ (frobPoly p F) (frobPoly p F') hFp ia
          (frobTwistEtaleChartEquiv p F ia (FrobTwist.tmul R p (etaleChartRing F ia) a 1)) =
        frobTwistEtaleChartEquiv p F' ia
          (frobTwistBaseChange p ψ (etaleChartBaseChange ψ F F' hF' ia)
            (etaleChartBaseChange_algebraMap ψ F F' hF' ia)
            (FrobTwist.tmul R p (etaleChartRing F ia) a 1)) := by
    have hcomp : ((etaleChartBaseChange ψ (frobPoly p F) (frobPoly p F') hFp ia).comp
        ((frobTwistEtaleChartEquiv p F ia).toRingHom.comp
          (FrobTwist.includeLeft R p (etaleChartRing F ia)))) =
        ((frobTwistEtaleChartEquiv p F' ia).toRingHom.comp
          ((frobTwistBaseChange p ψ (etaleChartBaseChange ψ F F' hF' ia)
            (etaleChartBaseChange_algebraMap ψ F F' hF' ia)).comp
            (FrobTwist.includeLeft R p (etaleChartRing F ia)))) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (dehomogPart ia.1.2 ia.1.1 F))
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply,
          FrobTwist.includeLeft_apply, frobTwistBaseChange_tmul, map_one]
        have hC : algebraMap (chartRing F ia.1.2) (etaleChartRing F ia)
            (Ideal.Quotient.mk (Ideal.span {dehomog ia.1.2 F}) (C r)) =
            etaleChartMap F ia (C r) := rfl
        rw [hC, frobTwistEtaleChartEquiv_apply_chartMap, etaleChartBaseChange_chartMap,
          etaleChartBaseChange_chartMap, map_C, map_C, map_C, frobenius_def,
          frobTwistEtaleChartEquiv_apply_chartMap, map_C, frobenius_def, map_pow]
      · intro k
        simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply,
          FrobTwist.includeLeft_apply, frobTwistBaseChange_tmul, map_one]
        have hX : algebraMap (chartRing F ia.1.2) (etaleChartRing F ia)
            (Ideal.Quotient.mk (Ideal.span {dehomog ia.1.2 F}) (X k)) =
            etaleChartMap F ia (X k) := rfl
        rw [hX, frobTwistEtaleChartEquiv_apply_chartMap, map_X, etaleChartBaseChange_chartMap,
          etaleChartBaseChange_chartMap, map_X,
          frobTwistEtaleChartEquiv_apply_chartMap, map_X]
    exact RingHom.congr_fun hcomp
  induction x using FrobTwist.induction_on with
  | pure a r =>
    have hL : etaleChartBaseChange ψ (frobPoly p F) (frobPoly p F') hFp ia
        (frobTwistEtaleChartEquiv p F ia (FrobTwist.tmul R p (etaleChartRing F ia) a r)) =
        algebraMap S (etaleChartRing (frobPoly p F') ia) (ψ r) *
          frobTwistEtaleChartEquiv p F' ia
            (FrobTwist.tmul S p (etaleChartRing F' ia)
              (etaleChartBaseChange ψ F F' hF' ia a) 1) := by
      rw [FrobTwist.tmul_eq_smul, map_smul, Algebra.smul_def, map_mul,
        etaleChartBaseChange_algebraMap, FrobTwist.includeLeft_apply, h1 a,
        frobTwistBaseChange_tmul, map_one]
    have hR : frobTwistEtaleChartEquiv p F' ia
        (frobTwistBaseChange p ψ (etaleChartBaseChange ψ F F' hF' ia)
          (etaleChartBaseChange_algebraMap ψ F F' hF' ia)
          (FrobTwist.tmul R p (etaleChartRing F ia) a r)) =
        algebraMap S (etaleChartRing (frobPoly p F') ia) (ψ r) *
          frobTwistEtaleChartEquiv p F' ia
            (FrobTwist.tmul S p (etaleChartRing F' ia)
              (etaleChartBaseChange ψ F F' hF' ia a) 1) := by
      rw [frobTwistBaseChange_tmul, FrobTwist.tmul_eq_smul, map_smul, Algebra.smul_def,
        FrobTwist.includeLeft_apply]
    exact hL.trans hR.symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Compatibility of `frobTwistBaseChange` with `frobTwistOverlapEquiv`. -/
theorem frobTwistOverlapEquiv_baseChange (F : MvPolynomial (Fin 6) R)
    (F' : MvPolynomial (Fin 6) S) (hF' : MvPolynomial.map ψ F = F') (ia jb : ChartIdx)
    (x : FrobTwist R p (overlapRing F ia jb)) :
    overlapBaseChange ψ (frobPoly p F) (frobPoly p F')
        ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')) ia jb
        (frobTwistOverlapEquiv p F ia jb x) =
      frobTwistOverlapEquiv p F' ia jb
        (frobTwistBaseChange p ψ (overlapBaseChange ψ F F' hF' ia jb)
          (overlapBaseChange_algebraMap ψ F F' hF' ia jb) x) := by
  let hFp : MvPolynomial.map ψ (frobPoly p F) = frobPoly p F' :=
    (frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')
  have h1 : ∀ a : overlapRing F ia jb,
      overlapBaseChange ψ (frobPoly p F) (frobPoly p F') hFp ia jb
          (frobTwistOverlapEquiv p F ia jb (FrobTwist.tmul R p (overlapRing F ia jb) a 1)) =
        frobTwistOverlapEquiv p F' ia jb
          (frobTwistBaseChange p ψ (overlapBaseChange ψ F F' hF' ia jb)
            (overlapBaseChange_algebraMap ψ F F' hF' ia jb)
            (FrobTwist.tmul R p (overlapRing F ia jb) a 1)) := by
    have hcomp : ((overlapBaseChange ψ (frobPoly p F) (frobPoly p F') hFp ia jb).comp
        ((frobTwistOverlapEquiv p F ia jb).toRingHom.comp
          (FrobTwist.includeLeft R p (overlapRing F ia jb)))) =
        ((frobTwistOverlapEquiv p F' ia jb).toRingHom.comp
          ((frobTwistBaseChange p ψ (overlapBaseChange ψ F F' hF' ia jb)
            (overlapBaseChange_algebraMap ψ F F' hF' ia jb)).comp
            (FrobTwist.includeLeft R p (overlapRing F ia jb)))) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDenominator F ia jb))
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply,
          FrobTwist.includeLeft_apply, frobTwistBaseChange_tmul, map_one]
        have hC : algebraMap (chartRing F ia.1.2) (overlapRing F ia jb)
            (Ideal.Quotient.mk (Ideal.span {dehomog ia.1.2 F}) (C r)) =
            overlapBase F ia jb (chartMap F ia.1.2 (C r)) := rfl
        rw [hC, frobTwistOverlapEquiv_base, frobTwistChartRingEquiv_chartMap,
          overlapBaseChange_base, overlapBaseChange_base, chartRingBaseChange_chartMap,
          chartRingBaseChange_chartMap, map_C, map_C, map_C, frobenius_def,
          frobTwistOverlapEquiv_base, frobTwistChartRingEquiv_chartMap, map_C,
          frobenius_def, map_pow]
      · intro k
        simp only [RingHom.comp_apply, algEquiv_toRingEquiv_toRingHom_apply,
          FrobTwist.includeLeft_apply, frobTwistBaseChange_tmul, map_one]
        have hX : algebraMap (chartRing F ia.1.2) (overlapRing F ia jb)
            (Ideal.Quotient.mk (Ideal.span {dehomog ia.1.2 F}) (X k)) =
            overlapBase F ia jb (chartMap F ia.1.2 (X k)) := rfl
        rw [hX, frobTwistOverlapEquiv_base, frobTwistChartRingEquiv_chartMap, map_X,
          overlapBaseChange_base, overlapBaseChange_base, chartRingBaseChange_chartMap,
          chartRingBaseChange_chartMap, map_X, frobTwistOverlapEquiv_base,
          frobTwistChartRingEquiv_chartMap, map_X]
    exact RingHom.congr_fun hcomp
  induction x using FrobTwist.induction_on with
  | pure a r =>
    have hL : overlapBaseChange ψ (frobPoly p F) (frobPoly p F') hFp ia jb
        (frobTwistOverlapEquiv p F ia jb (FrobTwist.tmul R p (overlapRing F ia jb) a r)) =
        algebraMap S (overlapRing (frobPoly p F') ia jb) (ψ r) *
          frobTwistOverlapEquiv p F' ia jb
            (FrobTwist.tmul S p (overlapRing F' ia jb)
              (overlapBaseChange ψ F F' hF' ia jb a) 1) := by
      rw [FrobTwist.tmul_eq_smul, map_smul, Algebra.smul_def, map_mul,
        overlapBaseChange_algebraMap, FrobTwist.includeLeft_apply, h1 a,
        frobTwistBaseChange_tmul, map_one]
    have hR : frobTwistOverlapEquiv p F' ia jb
        (frobTwistBaseChange p ψ (overlapBaseChange ψ F F' hF' ia jb)
          (overlapBaseChange_algebraMap ψ F F' hF' ia jb)
          (FrobTwist.tmul R p (overlapRing F ia jb) a r)) =
        algebraMap S (overlapRing (frobPoly p F') ia jb) (ψ r) *
          frobTwistOverlapEquiv p F' ia jb
            (FrobTwist.tmul S p (overlapRing F' ia jb)
              (overlapBaseChange ψ F F' hF' ia jb a) 1) := by
      rw [frobTwistBaseChange_tmul, FrobTwist.tmul_eq_smul, map_smul, Algebra.smul_def,
        FrobTwist.includeLeft_apply]
    exact hL.trans hR.symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Abstract base-change naturality of a transported `etaleCartier` operator. -/
theorem transportedCartier_baseChange {A B A' B' : Type u}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra S B]
    [CommRing A'] [Algebra R A'] [CommRing B'] [Algebra S B']
    (g : A →+* B) (hg : ∀ r : R, g (algebraMap R A r) = algebraMap S B (ψ r))
    (g' : A' →+* B') (hg' : ∀ r : R, g' (algebraMap R A' r) = algebraMap S B' (ψ r))
    (n k : ℕ) (φA : MvPolynomial (Fin n) R →ₐ[R] A) [HasEtaleFrobSquare R p φA]
    (φB : MvPolynomial (Fin k) S →ₐ[S] B) [HasEtaleFrobSquare S p φB]
    (eA : FrobTwist R p A ≃ₐ[R] A') (eB : FrobTwist S p B ≃ₐ[S] B')
    (hcomm : ∀ x : FrobTwist R p A, g' (eA x) = eB (frobTwistBaseChange p ψ g hg x))
    (r : ℕ) (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r)) :
    deRhamBaseChange ψ g' hg' r (deRhamMap eA.toAlgHom r (etaleCartier R p n φA r ω)) =
      deRhamMap eB.toAlgHom r
        (etaleCartier S p k φB r
          ⟨deRhamBaseChange ψ g hg r ω.1,
            (deRhamBaseChange_diff ψ g hg r ω.1).symm.trans
              ((congrArg _ ω.2).trans (map_zero _))⟩) := by
  rw [deRhamBaseChange_comp_deRhamMap ψ (frobTwistBaseChange p ψ g hg)
      (frobTwistBaseChange_algebraMap p ψ g hg) g' hg' eA.toAlgHom eB.toAlgHom hcomm,
    ← etaleCartier_baseChange p ψ g hg n k φA φB r ω]

/-- `chartCartier` commutes with arbitrary base-ring homomorphisms `ψ : R →+* S`. -/
theorem chartCartier_baseChange (F : MvPolynomial (Fin 6) R)
    (F' : MvPolynomial (Fin 6) S) (hF' : MvPolynomial.map ψ F = F')
    (ia : ChartIdx) (r : ℕ)
    (ω : (deRhamFrobComplex R p (etaleChartRing F ia)).cycles (Int.ofNat r)) :
    deRhamBaseChange ψ
        (etaleChartBaseChange ψ (frobPoly p F) (frobPoly p F')
          ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')) ia)
        (etaleChartBaseChange_algebraMap ψ (frobPoly p F) (frobPoly p F')
          ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')) ia) r
        (chartCartier p F ia r ω) =
      chartCartier p F' ia r
        ⟨deRhamBaseChange ψ (etaleChartBaseChange ψ F F' hF' ia)
          (etaleChartBaseChange_algebraMap ψ F F' hF' ia) r ω.1,
          (deRhamBaseChange_diff ψ (etaleChartBaseChange ψ F F' hF' ia)
            (etaleChartBaseChange_algebraMap ψ F F' hF' ia) r ω.1).symm.trans
            ((congrArg _ ω.2).trans (map_zero _))⟩ :=
  transportedCartier_baseChange ψ p
    (etaleChartBaseChange ψ F F' hF' ia) (etaleChartBaseChange_algebraMap ψ F F' hF' ia)
    (etaleChartBaseChange ψ (frobPoly p F) (frobPoly p F')
      ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')) ia)
    (etaleChartBaseChange_algebraMap ψ (frobPoly p F) (frobPoly p F')
      ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')) ia)
    4 4 (chartCoordMap F ia) (chartCoordMap F' ia)
    (frobTwistEtaleChartEquiv p F ia) (frobTwistEtaleChartEquiv p F' ia)
    (frobTwistEtaleChartEquiv_baseChange ψ p F F' hF' ia) r ω

/-- `overlapCartier` commutes with arbitrary base-ring homomorphisms `ψ : R →+* S`. -/
theorem overlapCartier_baseChange (F : MvPolynomial (Fin 6) R)
    (F' : MvPolynomial (Fin 6) S) (hF' : MvPolynomial.map ψ F = F')
    (ia jb : ChartIdx) (r : ℕ)
    (ω : (deRhamFrobComplex R p (overlapRing F ia jb)).cycles (Int.ofNat r)) :
    deRhamBaseChange ψ
        (overlapBaseChange ψ (frobPoly p F) (frobPoly p F')
          ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')) ia jb)
        (overlapBaseChange_algebraMap ψ (frobPoly p F) (frobPoly p F')
          ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')) ia jb) r
        (overlapCartier p F ia jb r ω) =
      overlapCartier p F' ia jb r
        ⟨deRhamBaseChange ψ (overlapBaseChange ψ F F' hF' ia jb)
          (overlapBaseChange_algebraMap ψ F F' hF' ia jb) r ω.1,
          (deRhamBaseChange_diff ψ (overlapBaseChange ψ F F' hF' ia jb)
            (overlapBaseChange_algebraMap ψ F F' hF' ia jb) r ω.1).symm.trans
            ((congrArg _ ω.2).trans (map_zero _))⟩ :=
  transportedCartier_baseChange ψ p
    (overlapBaseChange ψ F F' hF' ia jb) (overlapBaseChange_algebraMap ψ F F' hF' ia jb)
    (overlapBaseChange ψ (frobPoly p F) (frobPoly p F')
      ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')) ia jb)
    (overlapBaseChange_algebraMap ψ (frobPoly p F) (frobPoly p F')
      ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')) ia jb)
    4 4 (overlapCoordMap F ia jb) (overlapCoordMap F' ia jb)
    (frobTwistOverlapEquiv p F ia jb) (frobTwistOverlapEquiv p F' ia jb)
    (frobTwistOverlapEquiv_baseChange ψ p F F' hF' ia jb) r ω

end BaseChangeLocalCartier

end BaseChangeHypersurface

/-! ## Section 6: Vanishing of `chartCartier` on `phi` and `ClosedCartierLift` -/

section ClosedLifts

variable {R : Type u} [CommRing R]

private def mkDeRhamCycle {A : Type u} [CommRing A] [Algebra R A]
    (p : ℕ) [CharP R p] [Fact p.Prime] (r : ℕ)
    (ω : deRhamModule R A r) (hω : deRhamDiff R A r ω = 0) :
    (deRhamFrobComplex R p A).cycles (Int.ofNat r) :=
  ⟨ω, hω⟩

private theorem cycles_eq {A : Type u} [CommRing A] [Algebra R A]
    (p : ℕ) [CharP R p] [Fact p.Prime] (r : ℕ)
    (x y : (deRhamFrobComplex R p A).cycles (Int.ofNat r))
    (h : (x.1 : deRhamModule R A r) = y.1) : x = y :=
  Subtype.ext h

private theorem cycles_sub_eq {A : Type u} [CommRing A] [Algebra R A]
    (p : ℕ) [CharP R p] [Fact p.Prime] (r : ℕ)
    (x y z : (deRhamFrobComplex R p A).cycles (Int.ofNat r))
    (h : (x.1 : deRhamModule R A r) - y.1 = z.1) : x - y = z :=
  Subtype.ext h

private theorem cycles_cech1_eq_zero {A : Type u} [CommRing A] [Algebra R A]
    (p : ℕ) [CharP R p] [Fact p.Prime] (r : ℕ)
    (x y z : (deRhamFrobComplex R p A).cycles (Int.ofNat r))
    (h : (x.1 : deRhamModule R A r) - y.1 + z.1 = 0) : x - y + z = 0 :=
  Subtype.ext h

private theorem cycles_sub_eq_neg_sub {A : Type u} [CommRing A] [Algebra R A]
    (p : ℕ) [CharP R p] [Fact p.Prime] (r : ℕ)
    (x₁ x₂ y₁ y₂ : (deRhamFrobComplex R p A).cycles (Int.ofNat r))
    (h : (x₁.1 : deRhamModule R A r) - x₂.1 = -(y₁.1 - y₂.1)) :
    x₁ - x₂ = -(y₁ - y₂) :=
  Subtype.ext h

private theorem cycles_eq_zero {A : Type u} [CommRing A] [Algebra R A]
    (p : ℕ) [CharP R p] [Fact p.Prime] (r : ℕ)
    (x : (deRhamFrobComplex R p A).cycles (Int.ofNat r))
    (h : (x.1 : deRhamModule R A r) = 0) : x = 0 :=
  Subtype.ext h

private theorem cycles_eq_add {A : Type u} [CommRing A] [Algebra R A]
    (p : ℕ) [CharP R p] [Fact p.Prime] (r : ℕ)
    (x y z : (deRhamFrobComplex R p A).cycles (Int.ofNat r))
    (h : (x.1 : deRhamModule R A r) = y.1 + z.1) : x = y + z :=
  Subtype.ext h

private theorem cycles_eq_smul {A : Type u} [CommRing A] [Algebra R A]
    (p : ℕ) [CharP R p] [Fact p.Prime] (r : ℕ) (c : R)
    (ω η : deRhamModule R A r) (hω : deRhamDiff R A r ω = 0) (hη : deRhamDiff R A r η = 0)
    (h : ω = c • η) :
    mkDeRhamCycle p r ω hω = c • mkDeRhamCycle p r η hη := by
  apply Subtype.ext
  change ω = relFrob R p A (algebraMap R (FrobTwist R p A) c) • η
  rw [h, AlgHom.commutes, algebraMap_smul]

private theorem deRhamDiff_lift_eq_zero {A B C : Type u}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    (fA : A →ₐ[R] C) (fB : B →ₐ[R] C) (r : ℕ)
    (γ : deRhamModule R C r) (ξA : deRhamModule R A r) (ξB : deRhamModule R B r)
    (φA : deRhamModule R A (r + 1)) (φB : deRhamModule R B (r + 1))
    (hγ : deRhamDiff R C r γ = deRhamMap fB (r + 1) φB - deRhamMap fA (r + 1) φA)
    (hA : deRhamDiff R A r ξA = φA) (hB : deRhamDiff R B r ξB = φB) :
    deRhamDiff R C r (γ - (deRhamMap fB r ξB - deRhamMap fA r ξA)) = 0 := by
  rw [map_sub, map_sub, hγ, ← deRhamMap_diff, ← deRhamMap_diff, hA, hB, sub_self]

private theorem deRham_cech_lift_zero {A B C AB AC BC ABC : Type u}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    [CommRing AB] [Algebra R AB] [CommRing AC] [Algebra R AC] [CommRing BC] [Algebra R BC]
    [CommRing ABC] [Algebra R ABC]
    (r : ℕ)
    (lAB : A →ₐ[R] AB) (rAB : B →ₐ[R] AB)
    (lAC : A →ₐ[R] AC) (rAC : C →ₐ[R] AC)
    (lBC : B →ₐ[R] BC) (rBC : C →ₐ[R] BC)
    (tM : BC →ₐ[R] ABC) (tO : AC →ₐ[R] ABC) (tL : AB →ₐ[R] ABC)
    (h1 : tL.comp lAB = tO.comp lAC)
    (h2 : tL.comp rAB = tM.comp lBC)
    (h3 : tO.comp rAC = tM.comp rBC)
    (gBC : deRhamModule R BC r) (gAC : deRhamModule R AC r) (gAB : deRhamModule R AB r)
    (ξA : deRhamModule R A r) (ξB : deRhamModule R B r) (ξC : deRhamModule R C r)
    (hg : deRhamMap tM r gBC - deRhamMap tO r gAC + deRhamMap tL r gAB = 0) :
    deRhamMap tM r (gBC - (deRhamMap rBC r ξC - deRhamMap lBC r ξB)) -
      deRhamMap tO r (gAC - (deRhamMap rAC r ξC - deRhamMap lAC r ξA)) +
      deRhamMap tL r (gAB - (deRhamMap rAB r ξB - deRhamMap lAB r ξA)) = 0 := by
  have e1 : deRhamMap tL r (deRhamMap lAB r ξA) = deRhamMap tO r (deRhamMap lAC r ξA) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, h1]
  have e2 : deRhamMap tL r (deRhamMap rAB r ξB) = deRhamMap tM r (deRhamMap lBC r ξB) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, h2]
  have e3 : deRhamMap tO r (deRhamMap rAC r ξC) = deRhamMap tM r (deRhamMap rBC r ξC) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, h3]
  simp only [map_sub]
  have hrearr : (deRhamMap tM r gBC - (deRhamMap tM r (deRhamMap rBC r ξC) - deRhamMap tM r (deRhamMap lBC r ξB))) -
      (deRhamMap tO r gAC - (deRhamMap tO r (deRhamMap rAC r ξC) - deRhamMap tO r (deRhamMap lAC r ξA))) +
      (deRhamMap tL r gAB - (deRhamMap tL r (deRhamMap rAB r ξB) - deRhamMap tL r (deRhamMap lAB r ξA))) =
      deRhamMap tM r gBC - deRhamMap tO r gAC + deRhamMap tL r gAB := by
    rw [e1, e2, e3]
    abel
  exact hrearr.trans hg

private theorem deRham_cech_coboundary_comp_zero {A B C AB AC BC ABC : Type u}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    [CommRing AB] [Algebra R AB] [CommRing AC] [Algebra R AC] [CommRing BC] [Algebra R BC]
    [CommRing ABC] [Algebra R ABC]
    (r : ℕ)
    (lAB : A →ₐ[R] AB) (rAB : B →ₐ[R] AB)
    (lAC : A →ₐ[R] AC) (rAC : C →ₐ[R] AC)
    (lBC : B →ₐ[R] BC) (rBC : C →ₐ[R] BC)
    (tM : BC →ₐ[R] ABC) (tO : AC →ₐ[R] ABC) (tL : AB →ₐ[R] ABC)
    (h1 : tL.comp lAB = tO.comp lAC)
    (h2 : tL.comp rAB = tM.comp lBC)
    (h3 : tO.comp rAC = tM.comp rBC)
    (ξA : deRhamModule R A r) (ξB : deRhamModule R B r) (ξC : deRhamModule R C r) :
    deRhamMap tM r (deRhamMap rBC r ξC - deRhamMap lBC r ξB) -
      deRhamMap tO r (deRhamMap rAC r ξC - deRhamMap lAC r ξA) +
      deRhamMap tL r (deRhamMap rAB r ξB - deRhamMap lAB r ξA) = 0 := by
  have e1 : deRhamMap tL r (deRhamMap lAB r ξA) = deRhamMap tO r (deRhamMap lAC r ξA) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, h1]
  have e2 : deRhamMap tL r (deRhamMap rAB r ξB) = deRhamMap tM r (deRhamMap lBC r ξB) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, h2]
  have e3 : deRhamMap tO r (deRhamMap rAC r ξC) = deRhamMap tM r (deRhamMap rBC r ξC) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, h3]
  simp only [map_sub]
  rw [e1, e2, e3]
  abel

private theorem linearMap_sub_eq_zero {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) {a b : N} {x y z : M}
    (ha : a = f x) (hb : b = f y) (hxy : x - y = z) (hz : f z = 0) :
    a - b = 0 := by
  rw [ha, hb, ← map_sub, hxy, hz]

private theorem linearMap_cech1_eq_zero {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) {a b c : N} {x y z : M}
    (ha : a = f x) (hb : b = f y) (hc : c = f z) (hxyz : x - y + z = 0) :
    a - b + c = 0 := by
  rw [ha, hb, hc, ← map_sub, ← map_add, hxyz, map_zero]

private theorem linearMap_sub_eq_neg_sub {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) {x₁ x₂ y₁ y₂ : M} {b₁ b₂ : N}
    (hb₁ : b₁ = f y₁) (hb₂ : b₂ = f y₂) (h : x₁ - x₂ = -(y₁ - y₂)) :
    f x₁ - f x₂ = -(b₁ - b₂) := by
  rw [hb₁, hb₂, ← map_sub, ← map_sub, ← map_neg, h]

private theorem deRhamMap_algEquiv_eq_zero {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B) (r : ℕ) (ω : deRhamModule R A r)
    (h : deRhamMap e.toAlgHom r ω = 0) : ω = 0 := by
  have h1 := congrArg (deRhamMap e.symm.toAlgHom r) h
  rw [map_zero, ← LinearMap.comp_apply, ← deRhamMap_comp, AlgEquiv.symm_comp, deRhamMap_id] at h1
  exact h1

private theorem deRham_cech_coboundary_zero {T : Type*} [AddCommGroup T]
    {a₁ a₂ b₁ b₂ c₁ c₂ : T} (h1 : c₂ = b₂) (h2 : c₁ = a₂) (h3 : b₁ = a₁) :
    (a₁ - a₂) - (b₁ - b₂) + (c₁ - c₂) = 0 := by
  rw [h1, h2, h3]
  abel

private theorem deRham_cech_sub_coboundary_zero {T : Type*} [AddCommGroup T]
    {g₁ g₂ g₃ a₁ a₂ b₁ b₂ c₁ c₂ : T}
    (hg : g₁ - g₂ + g₃ = 0) (h1 : c₂ = b₂) (h2 : c₁ = a₂) (h3 : b₁ = a₁) :
    (g₁ - (a₁ - a₂)) - (g₂ - (b₁ - b₂)) + (g₃ - (c₁ - c₂)) = 0 := by
  rw [h1, h2, h3]
  calc (g₁ - (a₁ - a₂)) - (g₂ - (a₁ - b₂)) + (g₃ - (a₂ - b₂))
      = g₁ - g₂ + g₃ := by abel
    _ = 0 := hg

/-- On every pairwise overlap, `chartCartier` of `phi` glues because `δ φ = d γ` is exact. -/
theorem chartCartier_phi_glue (p : ℕ) [CharP R p] [Fact p.Prime]
    (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6)
    (ia jb : ChartIdx) :
    deRhamMap (resLeft (frobPoly p F) ia jb) 4
        (chartCartier p F ia 4 ⟨phi F ia P, phi_closed F P ia⟩) =
      deRhamMap (resRight (frobPoly p F) (frobPoly_homogeneous p hF) ia jb) 4
        (chartCartier p F jb 4 ⟨phi F jb P, phi_closed F P jb⟩) := by
  have hdiff : mapClosedForm p (resRight F hF ia jb) 4 ⟨phi F jb P, phi_closed F P jb⟩ -
      mapClosedForm p (resLeft F ia jb) 4 ⟨phi F ia P, phi_closed F P ia⟩ =
      mkDeRhamCycle p 4 (deRhamDiff R (overlapRing F ia jb) 3 (gamma F P ia jb))
        (LinearMap.congr_fun (deRhamDiff_comp_eq_zero R (overlapRing F ia jb) 3) (gamma F P ia jb)) :=
    cycles_sub_eq p 4 _ _ _ (deRhamDiff_gamma F P hF hP ia jb).symm
  have hsub := linearMap_sub_eq_zero (overlapCartier p F ia jb 4)
    (overlapCartier_resRight p F hF ia jb 4 ⟨phi F jb P, phi_closed F P jb⟩).symm
    (overlapCartier_resLeft p F ia jb 4 ⟨phi F ia P, phi_closed F P ia⟩).symm
    hdiff
    (overlapCartier_exact_eq_zero p F ia jb 3 (gamma F P ia jb))
  exact (sub_eq_zero.mp hsub).symm

/-- `chartCartier` of `phi F ia P` is fixed by `τ` on `X_{F⁽ᵖ⁾}` for every `P ∈ NumeratorSector`. -/
theorem chartCartier_phi_tau (p : ℕ) [CharP R p] [Fact p.Prime]
    (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (hP : NumeratorSector P) (ia : ChartIdx) :
    tauDeRhamMap (frobPoly p F) (frobPoly_homogeneous p hF) (frobPoly_tau p hτ) ia 4
        (chartCartier p F ia 4 ⟨phi F ia P, phi_closed F P ia⟩) =
      chartCartier p F ia 4 ⟨phi F ia P, phi_closed F P ia⟩ :=
  (chartCartier_tau p F hF hτ ia 4 ⟨phi F ia P, phi_closed F P ia⟩).symm.trans
    (congrArg (chartCartier p F ia 4) (Subtype.ext (phi_tau F P hF hτ hP ia)))

/-- Top-character vanishing forces `chartCartier` to kill every local 4-form `phi F ia P`. -/
theorem chartCartier_phi_eq_zero (p : ℕ) [CharP R p] [Fact p.Prime]
    (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (hP : NumeratorSector P) (ia : ChartIdx) :
    chartCartier p F ia 4 ⟨phi F ia P, phi_closed F P ia⟩ = 0 :=
  top_char_vanishing_charts (frobPoly p F) (frobPoly_homogeneous p hF)
    (frobPoly_smoothWitness p hs) (frobPoly_tau p hτ) h2
    (fun ja ↦ chartCartier p F ja 4 ⟨phi F ja P, phi_closed F P ja⟩)
    (chartCartier_phi_glue p F P hF (numeratorSector_homogeneous P hP))
    (chartCartier_phi_tau p F P hF hτ hP) ia

/-- Every local 4-form `phi F ia P` admits a local 3-form primitive `ξ ia` with `d (ξ ia) = phi F ia P`. -/
theorem exists_phi_primitive (p : ℕ) [CharP R p] [Fact p.Prime]
    (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (hP : NumeratorSector P) (ia : ChartIdx) :
    ∃ ξ : deRhamModule R (etaleChartRing F ia) 3,
      deRhamDiff R (etaleChartRing F ia) 3 ξ = phi F ia P :=
  etaleCartier_top_exact R p 4 (chartCoordMap F ia) 3 rfl
    ⟨phi F ia P, phi_closed F P ia⟩
    (deRhamMap_algEquiv_eq_zero (frobTwistEtaleChartEquiv p F ia) 4 _
      (chartCartier_phi_eq_zero p F P hF hs hτ h2 hP ia))

/-- A closed 3-form Čech 1-cocycle lift `β = γ - δ ξ` of the Griffiths cocycle `γ(P)`,
specified by a family of local 3-form primitives `ξ ia` satisfying `d (ξ ia) = φ_ia(P)`. -/
structure ClosedCartierLift (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (P : MvPolynomial (Fin 6) R) where
  primitive : (ia : ChartIdx) → deRhamModule R (etaleChartRing F ia) 3
  primitive_spec : ∀ ia, deRhamDiff R (etaleChartRing F ia) 3 (primitive ia) = phi F ia P

namespace ClosedCartierLift

/-- The corrected 3-form 1-cochain `β_{ia,jb} = γ_{ia,jb}(P) - (resRight ξ_jb - resLeft ξ_ia)`. -/
def val {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6} {P : MvPolynomial (Fin 6) R}
    (L : ClosedCartierLift F hF P) (ia jb : ChartIdx) :
    deRhamModule R (overlapRing F ia jb) 3 :=
  gamma F P ia jb -
    (deRhamMap (resRight F hF ia jb) 3 (L.primitive jb) -
      deRhamMap (resLeft F ia jb) 3 (L.primitive ia))

/-- Every overlap component `β_{ia,jb}` of a `ClosedCartierLift` is de Rham closed. -/
theorem deRham_closed {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R} (hP : P.IsHomogeneous 6)
    (L : ClosedCartierLift F hF P) (ia jb : ChartIdx) :
    deRhamDiff R (overlapRing F ia jb) 3 (L.val ia jb) = 0 :=
  deRhamDiff_lift_eq_zero (resLeft F ia jb) (resRight F hF ia jb) 3
    (gamma F P ia jb) (L.primitive ia) (L.primitive jb) (phi F ia P) (phi F jb P)
    (deRhamDiff_gamma F P hF hP ia jb) (L.primitive_spec ia) (L.primitive_spec jb)

/-- Every `ClosedCartierLift` is Čech-closed on all triple overlaps. -/
theorem cech_closed {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R} (hP : P.IsHomogeneous 6)
    (L : ClosedCartierLift F hF P) (ia jb kc : ChartIdx) :
    deRhamMap (overlapToTripleMiddle F hF ia jb kc) 3 (L.val jb kc) -
      deRhamMap (overlapToTripleOuter F ia jb kc) 3 (L.val ia kc) +
      deRhamMap (overlapToTripleLeft F ia jb kc) 3 (L.val ia jb) = 0 :=
  deRham_cech_lift_zero 3
    (resLeft F ia jb) (resRight F hF ia jb)
    (resLeft F ia kc) (resRight F hF ia kc)
    (resLeft F jb kc) (resRight F hF jb kc)
    (overlapToTripleMiddle F hF ia jb kc) (overlapToTripleOuter F ia jb kc)
    (overlapToTripleLeft F ia jb kc)
    (triple_resLeft_cocycle F ia jb kc)
    (triple_resMiddle_cocycle F hF ia jb kc)
    (triple_resRight_cocycle F hF ia jb kc)
    (gamma F P jb kc) (gamma F P ia kc) (gamma F P ia jb)
    (L.primitive ia) (L.primitive jb) (L.primitive kc)
    (gamma_cech_closed F P hF hP ia jb kc)

/-- Componentwise Cartier image of a `ClosedCartierLift`, as a 3-form 1-cochain on `X_{F⁽ᵖ⁾}`. -/
def cartierCochain (p : ℕ) [CharP R p] [Fact p.Prime]
    {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R} (hP : P.IsHomogeneous 6)
    (L : ClosedCartierLift F hF P) (ia jb : ChartIdx) :
    deRhamModule R (overlapRing (frobPoly p F) ia jb) 3 :=
  overlapCartier p F ia jb 3 (mkDeRhamCycle p 3 (L.val ia jb) (L.deRham_closed hP ia jb))

/-- The Cartier image of a `ClosedCartierLift` is Čech-closed on every triple overlap of `X_{F⁽ᵖ⁾}`. -/
theorem cartierCochain_cech_closed (p : ℕ) [CharP R p] [Fact p.Prime]
    {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R} (hP : P.IsHomogeneous 6)
    (L : ClosedCartierLift F hF P) (ia jb kc : ChartIdx) :
    deRhamMap (overlapToTripleMiddle (frobPoly p F) (frobPoly_homogeneous p hF) ia jb kc) 3
        (L.cartierCochain p hP jb kc) -
      deRhamMap (overlapToTripleOuter (frobPoly p F) ia jb kc) 3
        (L.cartierCochain p hP ia kc) +
      deRhamMap (overlapToTripleLeft (frobPoly p F) ia jb kc) 3
        (L.cartierCochain p hP ia jb) = 0 :=
  linearMap_cech1_eq_zero (tripleCartier p F ia jb kc 3)
    (tripleCartier_middle p F hF ia jb kc 3
      (mkDeRhamCycle p 3 (L.val jb kc) (L.deRham_closed hP jb kc))).symm
    (tripleCartier_outer p F ia jb kc 3
      (mkDeRhamCycle p 3 (L.val ia kc) (L.deRham_closed hP ia kc))).symm
    (tripleCartier_left p F ia jb kc 3
      (mkDeRhamCycle p 3 (L.val ia jb) (L.deRham_closed hP ia jb))).symm
    (cycles_cech1_eq_zero p 3 _ _ _ (L.cech_closed hP ia jb kc))

/-- Base change of a `ClosedCartierLift` along any ring homomorphism `ψ : R →+* S`. -/
def baseChange {S : Type u} [CommRing S] (ψ : R →+* S)
    {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R}
    (F' P' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (hF'_hom : F'.IsHomogeneous 6)
    (hP' : MvPolynomial.map ψ P = P')
    (L : ClosedCartierLift F hF P) :
    ClosedCartierLift F' hF'_hom P' where
  primitive ia := deRhamBaseChange ψ (etaleChartBaseChange ψ F F' hF' ia)
    (etaleChartBaseChange_algebraMap ψ F F' hF' ia) 3 (L.primitive ia)
  primitive_spec ia :=
    (deRhamBaseChange_diff ψ (etaleChartBaseChange ψ F F' hF' ia)
      (etaleChartBaseChange_algebraMap ψ F F' hF' ia) 3 (L.primitive ia)).symm.trans
      ((congrArg (deRhamBaseChange ψ (etaleChartBaseChange ψ F F' hF' ia)
        (etaleChartBaseChange_algebraMap ψ F F' hF' ia) 4) (L.primitive_spec ia)).trans
        (phi_baseChange ψ F P F' P' hF' hP' ia))

theorem baseChange_val {S : Type u} [CommRing S] (ψ : R →+* S)
    {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R}
    (F' P' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (hF'_hom : F'.IsHomogeneous 6)
    (hP' : MvPolynomial.map ψ P = P')
    (L : ClosedCartierLift F hF P) (ia jb : ChartIdx) :
    deRhamBaseChange ψ (overlapBaseChange ψ F F' hF' ia jb)
        (overlapBaseChange_algebraMap ψ F F' hF' ia jb) 3 (L.val ia jb) =
      (L.baseChange ψ F' P' hF' hF'_hom hP').val ia jb :=
  (map_sub (deRhamBaseChange ψ (overlapBaseChange ψ F F' hF' ia jb)
      (overlapBaseChange_algebraMap ψ F F' hF' ia jb) 3) _ _).trans <|
    congrArg₂ (· - ·) (gamma_baseChange ψ F P F' P' hF' hP' ia jb)
      (deRhamBaseChange_cech0_comm ψ
        (etaleChartBaseChange ψ F F' hF' jb) (etaleChartBaseChange_algebraMap ψ F F' hF' jb)
        (etaleChartBaseChange ψ F F' hF' ia) (etaleChartBaseChange_algebraMap ψ F F' hF' ia)
        (overlapBaseChange ψ F F' hF' ia jb) (overlapBaseChange_algebraMap ψ F F' hF' ia jb)
        (resRight F hF ia jb) (resRight F' hF'_hom ia jb)
        (overlapBaseChange_resRight ψ F F' hF hF' hF'_hom ia jb)
        (resLeft F ia jb) (resLeft F' ia jb)
        (overlapBaseChange_resLeft ψ F F' hF' ia jb)
        3 (L.primitive jb) (L.primitive ia))

end ClosedCartierLift

/-- Existence of a closed 3-form Čech 1-cocycle lift for every numerator `P ∈ NumeratorSector`. -/
theorem exists_closedCartierLift (p : ℕ) [CharP R p] [Fact p.Prime]
    (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (hP : NumeratorSector P) :
    Nonempty (ClosedCartierLift F hF P) := by
  have hex := fun ia ↦ exists_phi_primitive p F P hF hs hτ h2 hP ia
  choose ξ hξ using hex
  exact ⟨⟨ξ, hξ⟩⟩

/-- Existence of closed 3-form lifts for all 33 frame numerators `orbitPoly R (B6 a)`. -/
theorem exists_closedCartierLift_frame (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (a : Fin 33) :
    Nonempty (ClosedCartierLift F hF (orbitPoly R (B6 a))) :=
  exists_closedCartierLift p F (orbitPoly R (B6 a)) hF hs hτ h2 (frameNumerator_sector a)

/-- The difference of local primitives of two `ClosedCartierLift`s for the same numerator `P`
is de Rham closed on every Jacobian chart. -/
theorem ClosedCartierLift.primitive_sub_closed {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R} (L L' : ClosedCartierLift F hF P) (ka : ChartIdx) :
    deRhamDiff R (etaleChartRing F ka) 3 (L'.primitive ka - L.primitive ka) = 0 :=
  ((deRhamDiff R (etaleChartRing F ka) 3).map_sub (L'.primitive ka) (L.primitive ka)).trans
    ((congrArg₂ (· - ·) (L'.primitive_spec ka) (L.primitive_spec ka)).trans (sub_self _))

/-- Shifting `(γ, φ)` by `(δ h, d h)` and a primitive `ξ'` with `d ξ' = φ + d h` produces
a `ClosedCartierLift` with primitive `ξ' - h`. -/
def ClosedCartierLift.shiftCoboundary {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R}
    (h : (ia : ChartIdx) → deRhamModule R (etaleChartRing F ia) 3)
    (ξ' : (ia : ChartIdx) → deRhamModule R (etaleChartRing F ia) 3)
    (hξ' : ∀ ia, deRhamDiff R (etaleChartRing F ia) 3 (ξ' ia) =
      phi F ia P + deRhamDiff R (etaleChartRing F ia) 3 (h ia)) :
    ClosedCartierLift F hF P where
  primitive ka := ξ' ka - h ka
  primitive_spec ka :=
    ((deRhamDiff R (etaleChartRing F ka) 3).map_sub (ξ' ka) (h ka)).trans
      ((congrArg (· - deRhamDiff R (etaleChartRing F ka) 3 (h ka)) (hξ' ka)).trans
        (add_sub_cancel_right _ _))

/-- Changing local primitives changes the Cartier image of a `ClosedCartierLift` by the
negative Čech coboundary of `chartCartier` applied to the closed difference `ξ' - ξ`. -/
theorem cartier_closedLift_change_of_primitive (p : ℕ) [CharP R p] [Fact p.Prime]
    {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R} (hP : P.IsHomogeneous 6)
    (L L' : ClosedCartierLift F hF P) (ia jb : ChartIdx) :
    L'.cartierCochain p hP ia jb - L.cartierCochain p hP ia jb =
      -(deRhamMap (resRight (frobPoly p F) (frobPoly_homogeneous p hF) ia jb) 3
          (chartCartier p F jb 3
            ⟨L'.primitive jb - L.primitive jb, L.primitive_sub_closed L' jb⟩) -
        deRhamMap (resLeft (frobPoly p F) ia jb) 3
          (chartCartier p F ia 3
            ⟨L'.primitive ia - L.primitive ia, L.primitive_sub_closed L' ia⟩)) := by
  let ζ : (ka : ChartIdx) → (deRhamFrobComplex R p (etaleChartRing F ka)).cycles (Int.ofNat 3) :=
    fun ka ↦ mkDeRhamCycle p 3 (L'.primitive ka - L.primitive ka) (L.primitive_sub_closed L' ka)
  have hdiff : mkDeRhamCycle p 3 (L'.val ia jb) (L'.deRham_closed hP ia jb) -
      mkDeRhamCycle p 3 (L.val ia jb) (L.deRham_closed hP ia jb) =
      -(mapClosedForm p (resRight F hF ia jb) 3 (ζ jb) -
        mapClosedForm p (resLeft F ia jb) 3 (ζ ia)) :=
    cycles_sub_eq_neg_sub p 3 _ _ _ _ <| by
      change L'.val ia jb - L.val ia jb =
        -(deRhamMap (resRight F hF ia jb) 3 (L'.primitive jb - L.primitive jb) -
          deRhamMap (resLeft F ia jb) 3 (L'.primitive ia - L.primitive ia))
      simp only [ClosedCartierLift.val, map_sub]
      abel
  exact linearMap_sub_eq_neg_sub (overlapCartier p F ia jb 3)
    (overlapCartier_resRight p F hF ia jb 3 (ζ jb)).symm
    (overlapCartier_resLeft p F ia jb 3 (ζ ia)).symm hdiff

/-- Shifting `(γ, φ)` by `(δ h, d h)` and shifting the primitive `ξ` to `ξ'` with `d ξ' = φ + d h`
changes the Cartier image by the negative Čech coboundary of `chartCartier` on `(ξ' - h) - ξ`. -/
theorem cartier_closedLift_change_of_coboundary (p : ℕ) [CharP R p] [Fact p.Prime]
    {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R} (hP : P.IsHomogeneous 6)
    (L : ClosedCartierLift F hF P)
    (h : (ia : ChartIdx) → deRhamModule R (etaleChartRing F ia) 3)
    (ξ' : (ia : ChartIdx) → deRhamModule R (etaleChartRing F ia) 3)
    (hξ' : ∀ ia, deRhamDiff R (etaleChartRing F ia) 3 (ξ' ia) =
      phi F ia P + deRhamDiff R (etaleChartRing F ia) 3 (h ia))
    (ia jb : ChartIdx)
    (hβ' : deRhamDiff R (overlapRing F ia jb) 3
      ((gamma F P ia jb + (deRhamMap (resRight F hF ia jb) 3 (h jb) -
        deRhamMap (resLeft F ia jb) 3 (h ia))) -
      (deRhamMap (resRight F hF ia jb) 3 (ξ' jb) -
        deRhamMap (resLeft F ia jb) 3 (ξ' ia))) = 0) :
    overlapCartier p F ia jb 3
        ⟨(gamma F P ia jb + (deRhamMap (resRight F hF ia jb) 3 (h jb) -
            deRhamMap (resLeft F ia jb) 3 (h ia))) -
          (deRhamMap (resRight F hF ia jb) 3 (ξ' jb) -
            deRhamMap (resLeft F ia jb) 3 (ξ' ia)), hβ'⟩ -
      L.cartierCochain p hP ia jb =
      -(deRhamMap (resRight (frobPoly p F) (frobPoly_homogeneous p hF) ia jb) 3
          (chartCartier p F jb 3
            ⟨(ξ' jb - h jb) - L.primitive jb,
              L.primitive_sub_closed (ClosedCartierLift.shiftCoboundary h ξ' hξ') jb⟩) -
        deRhamMap (resLeft (frobPoly p F) ia jb) 3
          (chartCartier p F ia 3
            ⟨(ξ' ia - h ia) - L.primitive ia,
              L.primitive_sub_closed (ClosedCartierLift.shiftCoboundary h ξ' hξ') ia⟩)) := by
  let L' : ClosedCartierLift F hF P := ClosedCartierLift.shiftCoboundary (hF := hF) h ξ' hξ'
  have hval : (gamma F P ia jb + (deRhamMap (resRight F hF ia jb) 3 (h jb) -
        deRhamMap (resLeft F ia jb) 3 (h ia))) -
      (deRhamMap (resRight F hF ia jb) 3 (ξ' jb) -
        deRhamMap (resLeft F ia jb) 3 (ξ' ia)) = L'.val ia jb := by
    dsimp only [L', ClosedCartierLift.shiftCoboundary, ClosedCartierLift.val]
    simp only [map_sub]
    abel
  have heq : overlapCartier p F ia jb 3 ⟨_, hβ'⟩ = L'.cartierCochain p hP ia jb :=
    congrArg (overlapCartier p F ia jb 3) (cycles_eq p 3 _ _ hval)
  exact (congrArg (· - L.cartierCochain p hP ia jb) heq).trans
    (cartier_closedLift_change_of_primitive p hP L L' ia jb)

/-- Base change commutes with the Cartier image of a `ClosedCartierLift`. -/
theorem cartier_closedLift_baseChange {S : Type u} [CommRing S] (p : ℕ)
    [Fact p.Prime] [CharP R p] [CharP S p] (ψ : R →+* S)
    {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R} (hP : P.IsHomogeneous 6)
    (F' P' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') (hF'_hom : F'.IsHomogeneous 6)
    (hP' : MvPolynomial.map ψ P = P') (hP'_hom : P'.IsHomogeneous 6)
    (L : ClosedCartierLift F hF P) (ia jb : ChartIdx) :
    deRhamBaseChange ψ
        (overlapBaseChange ψ (frobPoly p F) (frobPoly p F')
          ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')) ia jb)
        (overlapBaseChange_algebraMap ψ (frobPoly p F) (frobPoly p F')
          ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF')) ia jb) 3
        (L.cartierCochain p hP ia jb) =
      (L.baseChange ψ F' P' hF' hF'_hom hP').cartierCochain p hP'_hom ia jb :=
  (overlapCartier_baseChange ψ p F F' hF' ia jb 3
      (mkDeRhamCycle p 3 (L.val ia jb) (L.deRham_closed hP ia jb))).trans
    (congrArg (overlapCartier p F' ia jb 3)
      (cycles_eq p 3 _ _ (L.baseChange_val ψ F' P' hF' hF'_hom hP' ia jb)))

end ClosedLifts

/-! ## Section 7: Ambient 30-open Čech cohomology `H1Omega3` and `cartierOnH1` -/

section CechCohomology

variable (R : Type u) [CommRing R]

/-- 0-cochains of `r`-forms on the 30-open Jacobian cover of `X_F`. -/
abbrev Cech0 (F : MvPolynomial (Fin 6) R) (r : ℕ) :=
  (ia : ChartIdx) → deRhamModule R (etaleChartRing F ia) r

/-- 1-cochains of `r`-forms on the 30-open Jacobian cover of `X_F`. -/
abbrev Cech1 (F : MvPolynomial (Fin 6) R) (r : ℕ) :=
  (ia jb : ChartIdx) → deRhamModule R (overlapRing F ia jb) r

/-- 2-cochains of `r`-forms on the 30-open Jacobian cover of `X_F`. -/
abbrev Cech2 (F : MvPolynomial (Fin 6) R) (r : ℕ) :=
  (ia jb kc : ChartIdx) → deRhamModule R (tripleOverlapRing F ia jb kc) r

/-- The Čech differential `δ⁰ : C⁰(Ωʳ) → C¹(Ωʳ)`. -/
def cechDelta0 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) (r : ℕ) :
    Cech0 R F r →ₗ[R] Cech1 R F r where
  toFun h ia jb :=
    deRhamMap (resRight F hF ia jb) r (h jb) - deRhamMap (resLeft F ia jb) r (h ia)
  map_add' h₁ h₂ := by
    funext ia jb
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' c h := by
    funext ia jb
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub]

/-- The Čech differential `δ¹ : C¹(Ωʳ) → C²(Ωʳ)`. -/
def cechDelta1 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) (r : ℕ) :
    Cech1 R F r →ₗ[R] Cech2 R F r where
  toFun c ia jb kc :=
    deRhamMap (overlapToTripleMiddle F hF ia jb kc) r (c jb kc) -
      deRhamMap (overlapToTripleOuter F ia jb kc) r (c ia kc) +
      deRhamMap (overlapToTripleLeft F ia jb kc) r (c ia jb)
  map_add' c₁ c₂ := by
    funext ia jb kc
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' a c := by
    funext ia jb kc
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add, smul_sub]

theorem cechDelta1_comp_cechDelta0 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (r : ℕ) :
    (cechDelta1 R F hF r).comp (cechDelta0 R F hF r) = 0 := by
  apply LinearMap.ext
  intro h
  funext ia jb kc
  exact deRham_cech_coboundary_comp_zero r
    (resLeft F ia jb) (resRight F hF ia jb)
    (resLeft F ia kc) (resRight F hF ia kc)
    (resLeft F jb kc) (resRight F hF jb kc)
    (overlapToTripleMiddle F hF ia jb kc) (overlapToTripleOuter F ia jb kc)
    (overlapToTripleLeft F ia jb kc)
    (triple_resLeft_cocycle F ia jb kc)
    (triple_resMiddle_cocycle F hF ia jb kc)
    (triple_resRight_cocycle F hF ia jb kc)
    (h ia) (h jb) (h kc)

/-- Bundled 1-cochains of 3-forms on the 30-open Jacobian cover (opaque wrapper for fast
`AddCommGroup`/`Module`/`Quotient` typeclass synthesis). -/
def Cech1Omega3 (F : MvPolynomial (Fin 6) R) : Type u :=
  Cech1 R F 3

instance (F : MvPolynomial (Fin 6) R) : AddCommGroup (Cech1Omega3 R F) :=
  inferInstanceAs (AddCommGroup (Cech1 R F 3))

instance (F : MvPolynomial (Fin 6) R) : Module R (Cech1Omega3 R F) :=
  inferInstanceAs (Module R (Cech1 R F 3))

/-- The Čech differential `δ⁰ : C⁰(Ω³) → C¹(Ω³)` targeting `Cech1Omega3`. -/
def cechDelta0Omega3 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) :
    Cech0 R F 3 →ₗ[R] Cech1Omega3 R F :=
  cechDelta0 R F hF 3

/-- The Čech differential `δ¹ : C¹(Ω³) → C²(Ω³)` out of `Cech1Omega3`. -/
def cechDelta1Omega3 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) :
    Cech1Omega3 R F →ₗ[R] Cech2 R F 3 :=
  cechDelta1 R F hF 3

/-- Čech 1-cocycles `Z¹(U, Ω³)` on the 30-open Jacobian cover. -/
abbrev Z1Omega3 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) :
    Submodule R (Cech1Omega3 R F) :=
  LinearMap.ker (cechDelta1Omega3 R F hF)

/-- Čech 1-coboundaries `B¹(U, Ω³) ⊆ Z¹(U, Ω³)` on the 30-open Jacobian cover. -/
def B1Omega3 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) :
    Submodule R (Z1Omega3 R F hF) :=
  (LinearMap.range (cechDelta0Omega3 R F hF)).comap (Z1Omega3 R F hF).subtype

/-- Ambient 30-open Čech cohomology `H¹(U, Ω³) = Z¹(U, Ω³) / B¹(U, Ω³)`. -/
abbrev H1Omega3 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) :=
  Z1Omega3 R F hF ⧸ B1Omega3 R F hF

variable {R}

/-- Construct a cohomology class in `H1Omega3 R F hF` from a Čech 1-cocycle. -/
def mkH1Omega3 {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    (c : Cech1 R F 3) (hc : cechDelta1 R F hF 3 c = 0) : H1Omega3 R F hF :=
  Submodule.Quotient.mk ⟨(c : Cech1Omega3 R F), hc⟩

theorem mkH1Omega3_congr {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {c₁ c₂ : Cech1 R F 3} (h : c₁ = c₂)
    (hc₁ : cechDelta1 R F hF 3 c₁ = 0) (hc₂ : cechDelta1 R F hF 3 c₂ = 0) :
    mkH1Omega3 c₁ hc₁ = mkH1Omega3 c₂ hc₂ := by
  subst h; rfl

theorem mkH1Omega3_eq_iff {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    (c₁ c₂ : Cech1 R F 3) (hc₁ : cechDelta1 R F hF 3 c₁ = 0) (hc₂ : cechDelta1 R F hF 3 c₂ = 0) :
    mkH1Omega3 c₁ hc₁ = mkH1Omega3 c₂ hc₂ ↔
      ∃ h : Cech0 R F 3, cechDelta0 R F hF 3 h = c₁ - c₂ :=
  Submodule.Quotient.eq (p := B1Omega3 R F hF)

theorem mkH1Omega3_eq_zero_iff {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    (c : Cech1 R F 3) (hc : cechDelta1 R F hF 3 c = 0) :
    mkH1Omega3 c hc = 0 ↔ ∃ h : Cech0 R F 3, cechDelta0 R F hF 3 h = c :=
  Submodule.Quotient.mk_eq_zero (B1Omega3 R F hF)

theorem mkH1Omega3_zero {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6} :
    mkH1Omega3 (0 : Cech1 R F 3) ((cechDelta1 R F hF 3).map_zero) = (0 : H1Omega3 R F hF) := rfl

theorem mkH1Omega3_add {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    (c₁ c₂ : Cech1 R F 3) (hc₁ : cechDelta1 R F hF 3 c₁ = 0) (hc₂ : cechDelta1 R F hF 3 c₂ = 0) :
    mkH1Omega3 c₁ hc₁ + mkH1Omega3 c₂ hc₂ =
      mkH1Omega3 (c₁ + c₂)
        (((cechDelta1 R F hF 3).map_add c₁ c₂).trans ((congrArg₂ (· + ·) hc₁ hc₂).trans (add_zero 0))) :=
  rfl

theorem mkH1Omega3_smul {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    (a : R) (c : Cech1 R F 3) (hc : cechDelta1 R F hF 3 c = 0) :
    a • mkH1Omega3 c hc =
      mkH1Omega3 (a • c)
        (((cechDelta1 R F hF 3).map_smul a c).trans ((congrArg (a • ·) hc).trans (smul_zero a))) :=
  rfl

/-- The Čech cohomology class `[γ(P)] ∈ H1Omega3 R F hF` of a homogeneous degree-6 numerator `P`. -/
def gammaH1 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (P : MvPolynomial (Fin 6) R) (hP : P.IsHomogeneous 6) : H1Omega3 R F hF :=
  mkH1Omega3 (gamma F P) (by funext ia jb kc; exact gamma_cech_closed F P hF hP ia jb kc)

/-- The 33 Griffiths frame classes `[gammaFrame F a] ∈ H1Omega3 R F hF`. -/
def gammaFrameH1 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) (a : Fin 33) :
    H1Omega3 R F hF :=
  gammaH1 F hF (orbitPoly R (B6 a))
    (numeratorSector_homogeneous _ (frameNumerator_sector a))

theorem gammaH1_zero (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) :
    gammaH1 F hF 0 (isHomogeneous_zero (Fin 6) R 6) = 0 :=
  (mkH1Omega3_congr (by
      funext ia jb
      have h := gamma_smul F 0 (0 : R) ia jb
      rw [zero_smul, zero_smul] at h
      exact h) _ _).trans mkH1Omega3_zero

theorem gammaH1_add (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (P Q : MvPolynomial (Fin 6) R) (hP : P.IsHomogeneous 6) (hQ : Q.IsHomogeneous 6) :
    gammaH1 F hF (P + Q) (hP.add hQ) = gammaH1 F hF P hP + gammaH1 F hF Q hQ :=
  (mkH1Omega3_congr (by funext ia jb; exact gamma_add F P Q ia jb) _ _).trans
    (mkH1Omega3_add (gamma F P) (gamma F Q) _ _).symm

theorem gammaH1_smul (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (c : R) (P : MvPolynomial (Fin 6) R) (hP : P.IsHomogeneous 6) :
    gammaH1 F hF (c • P) (by simpa only [smul_eq_C_mul] using hP.C_mul c) =
      c • gammaH1 F hF P hP :=
  (mkH1Omega3_congr (by funext ia jb; exact gamma_smul F P c ia jb) _ _).trans
    (mkH1Omega3_smul c (gamma F P) _).symm

theorem gammaH1_congr (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    {P Q : MvPolynomial (Fin 6) R} (h : P = Q)
    (hP : P.IsHomogeneous 6) (hQ : Q.IsHomogeneous 6) :
    gammaH1 F hF P hP = gammaH1 F hF Q hQ := by
  subst h; rfl

theorem gammaH1_sum {ι : Type*} (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (s : Finset ι) (P : ι → MvPolynomial (Fin 6) R)
    (hP : ∀ i, (P i).IsHomogeneous 6) :
    gammaH1 F hF (∑ i ∈ s, P i) (IsHomogeneous.sum s P 6 fun i _ ↦ hP i) =
      ∑ i ∈ s, gammaH1 F hF (P i) (hP i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact (gammaH1_congr F hF Finset.sum_empty _ _).trans
      ((gammaH1_zero F hF).trans
        (Finset.sum_empty (f := fun i ↦ gammaH1 F hF (P i) (hP i))).symm)
  | insert a s ha ih =>
    exact (gammaH1_congr F hF (Finset.sum_insert ha) _ _).trans
      ((gammaH1_add F hF (P a) (∑ i ∈ s, P i) (hP a)
          (IsHomogeneous.sum s P 6 fun i _ ↦ hP i)).trans
        ((congrArg (gammaH1 F hF (P a) (hP a) + ·) ih).trans
          (Finset.sum_insert (f := fun i ↦ gammaH1 F hF (P i) (hP i)) ha).symm))

theorem gammaH1_jacobianRelation_eq_zero (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (r : Fin 4) (hr : (jacobianRelation F r).IsHomogeneous 6) :
    gammaH1 F hF (jacobianRelation F r) hr = 0 :=
  (mkH1Omega3_eq_zero_iff (gamma F (jacobianRelation F r))
    (funext fun ia ↦ funext fun jb ↦ funext fun kc ↦
      gamma_cech_closed F (jacobianRelation F r) hF hr ia jb kc)).mpr
    ⟨relationPrimitive F r, funext fun ia ↦ funext fun jb ↦
      (gamma_relation_coboundary F hF r ia jb).symm⟩

/-- Every numerator `P ∈ NumeratorSector` reduces modulo coboundaries to an explicit
`R`-linear combination of the 33 frame classes `gammaFrameH1` whenever `frameMinorDet F` is a unit. -/
theorem gammaH1_eq_sum_gammaFrameH1 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hsec : ∀ r : Fin 4, NumeratorSector (jacobianRelation F r))
    (hu : IsUnit (frameMinorDet F))
    (P : MvPolynomial (Fin 6) R) (hP : NumeratorSector P) :
    gammaH1 F hF P (numeratorSector_homogeneous P hP) =
      ∑ a : Fin 33, frameCoordinates F P a • gammaFrameH1 F hF a := by
  have hdec := frame_decomposition_explicit F P hsec hP hu
  have hfrHom : ∀ a : Fin 33, (frameCoordinates F P a • orbitPoly R (B6 a)).IsHomogeneous 6 :=
    fun a ↦ by
      simpa only [smul_eq_C_mul] using
        (numeratorSector_homogeneous _ (frameNumerator_sector a)).C_mul _
  have hrelHom : ∀ r : Fin 4, (frameRelationCoordinates F P r • jacobianRelation F r).IsHomogeneous 6 :=
    fun r ↦ by
      simpa only [smul_eq_C_mul] using
        (numeratorSector_homogeneous _ (hsec r)).C_mul _
  have hfrSumHom : (frameSynth (frameCoordinates F P)).IsHomogeneous 6 :=
    IsHomogeneous.sum Finset.univ _ 6 fun a _ ↦ hfrHom a
  have hrelSumHom : (relationSynth F (frameRelationCoordinates F P)).IsHomogeneous 6 :=
    IsHomogeneous.sum Finset.univ _ 6 fun r _ ↦ hrelHom r
  have hfr : gammaH1 F hF (frameSynth (frameCoordinates F P)) hfrSumHom =
      ∑ a : Fin 33, frameCoordinates F P a • gammaFrameH1 F hF a :=
    (gammaH1_sum F hF Finset.univ (fun a ↦ frameCoordinates F P a • orbitPoly R (B6 a)) hfrHom).trans
      (Finset.sum_congr rfl fun a _ ↦
        gammaH1_smul F hF (frameCoordinates F P a) (orbitPoly R (B6 a))
          (numeratorSector_homogeneous _ (frameNumerator_sector a)))
  have hrel : gammaH1 F hF (relationSynth F (frameRelationCoordinates F P)) hrelSumHom = 0 :=
    (gammaH1_sum F hF Finset.univ
        (fun r ↦ frameRelationCoordinates F P r • jacobianRelation F r) hrelHom).trans
      (Finset.sum_eq_zero fun r _ ↦
        (gammaH1_smul F hF (frameRelationCoordinates F P r) (jacobianRelation F r)
          (numeratorSector_homogeneous _ (hsec r))).trans
          ((congrArg (frameRelationCoordinates F P r • ·)
            (gammaH1_jacobianRelation_eq_zero F hF r (numeratorSector_homogeneous _ (hsec r)))).trans
            (smul_zero _)))
  exact (gammaH1_congr F hF hdec _ _).trans ((gammaH1_add F hF _ _ hfrSumHom hrelSumHom).trans
    ((congrArg₂ (· + ·) hfr hrel).trans (add_zero _)))

private def cech0BaseChange {S : Type u} [CommRing S] (ψ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') :
    Cech0 R F 3 →ₛₗ[ψ] Cech0 S F' 3 where
  toFun h ia := deRhamBaseChange ψ (etaleChartBaseChange ψ F F' hF' ia)
    (etaleChartBaseChange_algebraMap ψ F F' hF' ia) 3 (h ia)
  map_add' h₁ h₂ := funext fun ia ↦
    (deRhamBaseChange ψ (etaleChartBaseChange ψ F F' hF' ia)
      (etaleChartBaseChange_algebraMap ψ F F' hF' ia) 3).map_add (h₁ ia) (h₂ ia)
  map_smul' r h := funext fun ia ↦
    (deRhamBaseChange ψ (etaleChartBaseChange ψ F F' hF' ia)
      (etaleChartBaseChange_algebraMap ψ F F' hF' ia) 3).map_smulₛₗ r (h ia)

private def cech1BaseChange {S : Type u} [CommRing S] (ψ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF' : MvPolynomial.map ψ F = F') :
    Cech1Omega3 R F →ₛₗ[ψ] Cech1Omega3 S F' where
  toFun c ia jb := deRhamBaseChange ψ (overlapBaseChange ψ F F' hF' ia jb)
    (overlapBaseChange_algebraMap ψ F F' hF' ia jb) 3 (c ia jb)
  map_add' c₁ c₂ := funext fun ia ↦ funext fun jb ↦
    (deRhamBaseChange ψ (overlapBaseChange ψ F F' hF' ia jb)
      (overlapBaseChange_algebraMap ψ F F' hF' ia jb) 3).map_add (c₁ ia jb) (c₂ ia jb)
  map_smul' r c := funext fun ia ↦ funext fun jb ↦
    (deRhamBaseChange ψ (overlapBaseChange ψ F F' hF' ia jb)
      (overlapBaseChange_algebraMap ψ F F' hF' ia jb) 3).map_smulₛₗ r (c ia jb)

private theorem cech1BaseChange_cechDelta0 {S : Type u} [CommRing S] (ψ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF : F.IsHomogeneous 6) (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6) (h : Cech0 R F 3) :
    cech1BaseChange ψ F F' hF' (cechDelta0Omega3 R F hF h) =
      cechDelta0Omega3 S F' hF'_hom (cech0BaseChange ψ F F' hF' h) := by
  funext ia jb
  exact deRhamBaseChange_cech0_comm ψ
    (etaleChartBaseChange ψ F F' hF' jb) (etaleChartBaseChange_algebraMap ψ F F' hF' jb)
    (etaleChartBaseChange ψ F F' hF' ia) (etaleChartBaseChange_algebraMap ψ F F' hF' ia)
    (overlapBaseChange ψ F F' hF' ia jb) (overlapBaseChange_algebraMap ψ F F' hF' ia jb)
    (resRight F hF ia jb) (resRight F' hF'_hom ia jb)
    (overlapBaseChange_resRight ψ F F' hF hF' hF'_hom ia jb)
    (resLeft F ia jb) (resLeft F' ia jb)
    (overlapBaseChange_resLeft ψ F F' hF' ia jb)
    3 (h jb) (h ia)

private theorem cech1BaseChange_cechDelta1_zero {S : Type u} [CommRing S] (ψ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF : F.IsHomogeneous 6) (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6) (c : Cech1Omega3 R F)
    (hc : cechDelta1Omega3 R F hF c = 0) :
    cechDelta1Omega3 S F' hF'_hom (cech1BaseChange ψ F F' hF' c) = 0 := by
  funext ia jb kc
  exact deRhamBaseChange_cech1_zero ψ
    (overlapBaseChange ψ F F' hF' jb kc) (overlapBaseChange_algebraMap ψ F F' hF' jb kc)
    (overlapBaseChange ψ F F' hF' ia kc) (overlapBaseChange_algebraMap ψ F F' hF' ia kc)
    (overlapBaseChange ψ F F' hF' ia jb) (overlapBaseChange_algebraMap ψ F F' hF' ia jb)
    (tripleBaseChange ψ F F' hF' ia jb kc) (tripleBaseChange_algebraMap ψ F F' hF' ia jb kc)
    (overlapToTripleMiddle F hF ia jb kc) (overlapToTripleMiddle F' hF'_hom ia jb kc)
    (tripleBaseChange_middle ψ F F' hF hF' hF'_hom ia jb kc)
    (overlapToTripleOuter F ia jb kc) (overlapToTripleOuter F' ia jb kc)
    (tripleBaseChange_outer ψ F F' hF' ia jb kc)
    (overlapToTripleLeft F ia jb kc) (overlapToTripleLeft F' ia jb kc)
    (tripleBaseChange_left ψ F F' hF' ia jb kc)
    3 (c jb kc) (c ia kc) (c ia jb) (congrFun (congrFun (congrFun hc ia) jb) kc)

private theorem cech1BaseChange_maps_B1 {S : Type u} [CommRing S] (ψ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF : F.IsHomogeneous 6) (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6) :
    B1Omega3 R F hF ≤ (B1Omega3 S F' hF'_hom).comap
      ((cech1BaseChange ψ F F' hF').restrict
        (cech1BaseChange_cechDelta1_zero ψ F F' hF hF' hF'_hom)) := by
  rintro ⟨c, hc⟩ ⟨h, hh⟩
  exact ⟨cech0BaseChange ψ F F' hF' h,
    (cech1BaseChange_cechDelta0 ψ F F' hF hF' hF'_hom h).symm.trans
      (congrArg (cech1BaseChange ψ F F' hF') hh)⟩

/-- Semilinear base-change map `H1Omega3 R F hF →ₛₗ[ψ] H1Omega3 S F' hF'` for any ring
homomorphism `ψ : R →+* S` with `MvPolynomial.map ψ F = F'`. -/
def H1Omega3_baseChange {S : Type u} [CommRing S] (ψ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF : F.IsHomogeneous 6) (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6) :
    H1Omega3 R F hF →ₛₗ[ψ] H1Omega3 S F' hF'_hom :=
  Submodule.mapQ (B1Omega3 R F hF) (B1Omega3 S F' hF'_hom)
    ((cech1BaseChange ψ F F' hF').restrict
      (cech1BaseChange_cechDelta1_zero ψ F F' hF hF' hF'_hom))
    (cech1BaseChange_maps_B1 ψ F F' hF hF' hF'_hom)

theorem H1Omega3_baseChange_mkH1Omega3 {S : Type u} [CommRing S] (ψ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF : F.IsHomogeneous 6) (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6)
    (c : Cech1 R F 3) (hc : cechDelta1 R F hF 3 c = 0)
    (hc' : cechDelta1 S F' hF'_hom 3
      (fun ia jb ↦ deRhamBaseChange ψ (overlapBaseChange ψ F F' hF' ia jb)
        (overlapBaseChange_algebraMap ψ F F' hF' ia jb) 3 (c ia jb)) = 0) :
    H1Omega3_baseChange ψ F F' hF hF' hF'_hom (mkH1Omega3 c hc) =
      mkH1Omega3
        (fun ia jb ↦ deRhamBaseChange ψ (overlapBaseChange ψ F F' hF' ia jb)
          (overlapBaseChange_algebraMap ψ F F' hF' ia jb) 3 (c ia jb)) hc' :=
  Submodule.mapQ_apply (B1Omega3 R F hF) (B1Omega3 S F' hF'_hom)
    ((cech1BaseChange ψ F F' hF').restrict
      (cech1BaseChange_cechDelta1_zero ψ F F' hF hF' hF'_hom))
    ⟨(c : Cech1Omega3 R F), hc⟩

theorem H1Omega3_baseChange_mkH1Omega3_eq {S : Type u} [CommRing S] (ψ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF : F.IsHomogeneous 6) (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6)
    (c : Cech1 R F 3) (hc : cechDelta1 R F hF 3 c = 0)
    (c' : Cech1 S F' 3) (hc' : cechDelta1 S F' hF'_hom 3 c' = 0)
    (hcc' : ∀ ia jb, deRhamBaseChange ψ (overlapBaseChange ψ F F' hF' ia jb)
      (overlapBaseChange_algebraMap ψ F F' hF' ia jb) 3 (c ia jb) = c' ia jb) :
    H1Omega3_baseChange ψ F F' hF hF' hF'_hom (mkH1Omega3 c hc) = mkH1Omega3 c' hc' :=
  (H1Omega3_baseChange_mkH1Omega3 ψ F F' hF hF' hF'_hom c hc
      (cech1BaseChange_cechDelta1_zero ψ F F' hF hF' hF'_hom c hc)).trans
    (mkH1Omega3_congr (funext fun ia ↦ funext fun jb ↦ hcc' ia jb)
      (cech1BaseChange_cechDelta1_zero ψ F F' hF hF' hF'_hom c hc) hc')

theorem H1Omega3_baseChange_gammaH1 {S : Type u} [CommRing S] (ψ : R →+* S)
    (F P : MvPolynomial (Fin 6) R) (F' P' : MvPolynomial (Fin 6) S)
    (hF : F.IsHomogeneous 6) (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6)
    (hP : P.IsHomogeneous 6) (hP' : MvPolynomial.map ψ P = P')
    (hP'_hom : P'.IsHomogeneous 6) :
    H1Omega3_baseChange ψ F F' hF hF' hF'_hom (gammaH1 F hF P hP) =
      gammaH1 F' hF'_hom P' hP'_hom :=
  H1Omega3_baseChange_mkH1Omega3_eq ψ F F' hF hF' hF'_hom (gamma F P)
    (by funext ia jb kc; exact gamma_cech_closed F P hF hP ia jb kc)
    (gamma F' P')
    (by funext ia jb kc; exact gamma_cech_closed F' P' hF'_hom hP'_hom ia jb kc)
    (gamma_baseChange ψ F P F' P' hF' hP')

theorem H1Omega3_baseChange_gammaFrameH1 {S : Type u} [CommRing S] (ψ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF : F.IsHomogeneous 6) (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6) (a : Fin 33) :
    H1Omega3_baseChange ψ F F' hF hF' hF'_hom (gammaFrameH1 F hF a) =
      gammaFrameH1 F' hF'_hom a :=
  H1Omega3_baseChange_gammaH1 ψ F (orbitPoly R (B6 a)) F' (orbitPoly S (B6 a))
    hF hF' hF'_hom (numeratorSector_homogeneous _ (frameNumerator_sector a))
    (map_orbitPoly ψ (B6 a)) (numeratorSector_homogeneous _ (frameNumerator_sector a))

/-- The cohomology class in `H1Omega3 R F⁽ᵖ⁾` determined by a `ClosedCartierLift`. -/
def ClosedCartierLift.cartierClass (p : ℕ) [CharP R p] [Fact p.Prime]
    {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R} (hP : P.IsHomogeneous 6)
    (L : ClosedCartierLift F hF P) :
    H1Omega3 R (frobPoly p F) (frobPoly_homogeneous p hF) :=
  mkH1Omega3 (L.cartierCochain p hP)
    (by funext ia jb kc; exact L.cartierCochain_cech_closed p hP ia jb kc)

private theorem neg_sub_neg_eq {G : Type*} [AddCommGroup G] (a b : G) :
    -a - -b = -(a - b) := by
  abel

private theorem lift_add_eq {G : Type*} [AddCommGroup G] (g₁ g₂ r₁ r₂ l₁ l₂ : G) :
    (g₁ + g₂) - ((r₁ + r₂) - (l₁ + l₂)) = (g₁ - (r₁ - l₁)) + (g₂ - (r₂ - l₂)) := by
  abel

/-- Any two `ClosedCartierLift`s for the same numerator `P` define the exact same class
in `H1Omega3 R F⁽ᵖ⁾`. -/
theorem ClosedCartierLift.cartierClass_eq (p : ℕ) [CharP R p] [Fact p.Prime]
    {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {P : MvPolynomial (Fin 6) R} (hP : P.IsHomogeneous 6)
    (L L' : ClosedCartierLift F hF P) :
    L.cartierClass p hP = L'.cartierClass p hP := by
  symm
  apply (mkH1Omega3_eq_iff _ _ _ _).mpr
  refine ⟨fun ka ↦ -(chartCartier p F ka 3
    (mkDeRhamCycle p 3 (L'.primitive ka - L.primitive ka) (L.primitive_sub_closed L' ka))), ?_⟩
  funext ia jb
  have hneg : deRhamMap (resRight (frobPoly p F) (frobPoly_homogeneous p hF) ia jb) 3
        (-(chartCartier p F jb 3
          (mkDeRhamCycle p 3 (L'.primitive jb - L.primitive jb) (L.primitive_sub_closed L' jb)))) -
      deRhamMap (resLeft (frobPoly p F) ia jb) 3
        (-(chartCartier p F ia 3
          (mkDeRhamCycle p 3 (L'.primitive ia - L.primitive ia) (L.primitive_sub_closed L' ia)))) =
      -(deRhamMap (resRight (frobPoly p F) (frobPoly_homogeneous p hF) ia jb) 3
          (chartCartier p F jb 3
            (mkDeRhamCycle p 3 (L'.primitive jb - L.primitive jb) (L.primitive_sub_closed L' jb))) -
        deRhamMap (resLeft (frobPoly p F) ia jb) 3
          (chartCartier p F ia 3
            (mkDeRhamCycle p 3 (L'.primitive ia - L.primitive ia) (L.primitive_sub_closed L' ia)))) :=
    (congrArg₂ (· - ·)
      ((deRhamMap (resRight (frobPoly p F) (frobPoly_homogeneous p hF) ia jb) 3).map_neg _)
      ((deRhamMap (resLeft (frobPoly p F) ia jb) 3).map_neg _)).trans
      (neg_sub_neg_eq _ _)
  exact hneg.trans (cartier_closedLift_change_of_primitive p hP L L' ia jb).symm

/-- The primitive-independent Cartier operator on the numerator sector, landing in
`H1Omega3 R F⁽ᵖ⁾`. -/
def cartierOnH1 (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (P : MvPolynomial (Fin 6) R) (hP : NumeratorSector P) :
    H1Omega3 R (frobPoly p F) (frobPoly_homogeneous p hF) :=
  (exists_closedCartierLift p F P hF hs hτ h2 hP).some.cartierClass p
    (numeratorSector_homogeneous P hP)

/-- `cartierOnH1` equals `L.cartierClass` for EVERY `ClosedCartierLift` `L` of `P`
(complete independence of the choice of local primitive `ξ`). -/
theorem cartierOnH1_eq_of_lift (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (P : MvPolynomial (Fin 6) R) (hP : NumeratorSector P)
    (L : ClosedCartierLift F hF P) :
    cartierOnH1 p F hF hs hτ h2 P hP =
      L.cartierClass p (numeratorSector_homogeneous P hP) :=
  ClosedCartierLift.cartierClass_eq p (numeratorSector_homogeneous P hP) _ L

theorem cartierOnH1_zero (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R)) :
    cartierOnH1 p F hF hs hτ h2 0 (numeratorSector (R := R)).zero_mem = 0 := by
  let L0 : ClosedCartierLift F hF 0 :=
    { primitive := fun _ ↦ 0
      primitive_spec := fun ia ↦
        ((deRhamDiff R (etaleChartRing F ia) 3).map_zero).trans (phi F ia).map_zero.symm }
  refine (cartierOnH1_eq_of_lift p F hF hs hτ h2 0 _ L0).trans
    ((mkH1Omega3_congr ?_ _ _).trans mkH1Omega3_zero)
  funext ia jb
  dsimp only [ClosedCartierLift.cartierCochain, Pi.zero_apply]
  have hv : mkDeRhamCycle p 3 (L0.val ia jb) (L0.deRham_closed (numeratorSector_homogeneous 0
      (numeratorSector (R := R)).zero_mem) ia jb) = 0 :=
    cycles_eq_zero p 3 _ <| by
      change gamma F 0 ia jb -
        (deRhamMap (resRight F hF ia jb) 3 0 - deRhamMap (resLeft F ia jb) 3 0) = 0
      have hg0 : gamma F 0 ia jb = 0 := by
        have h := gamma_smul F 0 (0 : R) ia jb
        rw [zero_smul, zero_smul] at h
        exact h
      exact (congrArg₂ (· - ·) hg0
        ((congrArg₂ (· - ·) (deRhamMap (resRight F hF ia jb) 3).map_zero
          (deRhamMap (resLeft F ia jb) 3).map_zero).trans (sub_self 0))).trans (sub_self 0)
  exact (congrArg (overlapCartier p F ia jb 3) hv).trans (overlapCartier p F ia jb 3).map_zero

theorem cartierOnH1_add (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (P Q : MvPolynomial (Fin 6) R) (hP : NumeratorSector P) (hQ : NumeratorSector Q) :
    cartierOnH1 p F hF hs hτ h2 (P + Q) ((numeratorSector (R := R)).add_mem hP hQ) =
      cartierOnH1 p F hF hs hτ h2 P hP + cartierOnH1 p F hF hs hτ h2 Q hQ := by
  obtain ⟨LP⟩ := exists_closedCartierLift p F P hF hs hτ h2 hP
  obtain ⟨LQ⟩ := exists_closedCartierLift p F Q hF hs hτ h2 hQ
  let LPQ : ClosedCartierLift F hF (P + Q) :=
    { primitive := fun ia ↦ LP.primitive ia + LQ.primitive ia
      primitive_spec := fun ia ↦
        ((deRhamDiff R (etaleChartRing F ia) 3).map_add (LP.primitive ia) (LQ.primitive ia)).trans
          ((congrArg₂ (· + ·) (LP.primitive_spec ia) (LQ.primitive_spec ia)).trans
            ((phi F ia).map_add P Q).symm) }
  refine (cartierOnH1_eq_of_lift p F hF hs hτ h2 (P + Q) _ LPQ).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (cartierOnH1_eq_of_lift p F hF hs hτ h2 P hP LP).symm
    (cartierOnH1_eq_of_lift p F hF hs hτ h2 Q hQ LQ).symm)
  refine (mkH1Omega3_congr ?_ _ _).trans (mkH1Omega3_add _ _ _ _).symm
  funext ia jb
  dsimp only [ClosedCartierLift.cartierCochain, Pi.add_apply]
  let hPQ : (P + Q).IsHomogeneous 6 :=
    numeratorSector_homogeneous (P + Q) ((numeratorSector (R := R)).add_mem hP hQ)
  have hv : mkDeRhamCycle p 3 (LPQ.val ia jb) (LPQ.deRham_closed hPQ ia jb) =
      mkDeRhamCycle p 3 (LP.val ia jb) (LP.deRham_closed (numeratorSector_homogeneous P hP) ia jb) +
      mkDeRhamCycle p 3 (LQ.val ia jb) (LQ.deRham_closed (numeratorSector_homogeneous Q hQ) ia jb) :=
    cycles_eq_add p 3
      (mkDeRhamCycle p 3 (LPQ.val ia jb) (LPQ.deRham_closed hPQ ia jb))
      (mkDeRhamCycle p 3 (LP.val ia jb) (LP.deRham_closed (numeratorSector_homogeneous P hP) ia jb))
      (mkDeRhamCycle p 3 (LQ.val ia jb) (LQ.deRham_closed (numeratorSector_homogeneous Q hQ) ia jb)) <|
      (congrArg₂ (· - ·) (gamma_add F P Q ia jb)
        (congrArg₂ (· - ·)
          ((deRhamMap (resRight F hF ia jb) 3).map_add (LP.primitive jb) (LQ.primitive jb))
          ((deRhamMap (resLeft F ia jb) 3).map_add (LP.primitive ia) (LQ.primitive ia)))).trans
        (lift_add_eq _ _ _ _ _ _)
  exact (congrArg (overlapCartier p F ia jb 3) hv).trans ((overlapCartier p F ia jb 3).map_add _ _)

theorem cartierOnH1_smul (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (c : R) (P : MvPolynomial (Fin 6) R) (hP : NumeratorSector P) :
    cartierOnH1 p F hF hs hτ h2 (c • P) ((numeratorSector (R := R)).smul_mem c hP) =
      c • cartierOnH1 p F hF hs hτ h2 P hP := by
  obtain ⟨LP⟩ := exists_closedCartierLift p F P hF hs hτ h2 hP
  let Lc : ClosedCartierLift F hF (c • P) :=
    { primitive := fun ia ↦ c • LP.primitive ia
      primitive_spec := fun ia ↦
        ((deRhamDiff R (etaleChartRing F ia) 3).map_smul c (LP.primitive ia)).trans
          ((congrArg (c • ·) (LP.primitive_spec ia)).trans
            ((phi F ia).map_smul c P).symm) }
  refine (cartierOnH1_eq_of_lift p F hF hs hτ h2 (c • P) _ Lc).trans ?_
  refine Eq.trans ?_ (congrArg (c • ·)
    (cartierOnH1_eq_of_lift p F hF hs hτ h2 P hP LP).symm)
  refine (mkH1Omega3_congr ?_ _ _).trans (mkH1Omega3_smul c _ _).symm
  funext ia jb
  dsimp only [ClosedCartierLift.cartierCochain, Pi.smul_apply]
  let hcP : (c • P).IsHomogeneous 6 :=
    numeratorSector_homogeneous (c • P) ((numeratorSector (R := R)).smul_mem c hP)
  have hv : mkDeRhamCycle p 3 (Lc.val ia jb) (Lc.deRham_closed hcP ia jb) =
      c • mkDeRhamCycle p 3 (LP.val ia jb) (LP.deRham_closed (numeratorSector_homogeneous P hP) ia jb) :=
    cycles_eq_smul p 3 c (Lc.val ia jb) (LP.val ia jb)
      (Lc.deRham_closed hcP ia jb)
      (LP.deRham_closed (numeratorSector_homogeneous P hP) ia jb) <|
      (congrArg₂ (· - ·) (gamma_smul F P c ia jb)
        ((congrArg₂ (· - ·)
          ((deRhamMap (resRight F hF ia jb) 3).map_smul c (LP.primitive jb))
          ((deRhamMap (resLeft F ia jb) 3).map_smul c (LP.primitive ia))).trans
          (smul_sub c _ _).symm)).trans (smul_sub c _ _).symm
  exact (congrArg (overlapCartier p F ia jb 3) hv).trans ((overlapCartier p F ia jb 3).map_smul c _)

/-- `cartierOnH1` evaluated on the `a`-th basis numerator `orbitPoly R (B6 a)`. -/
def cartierOnH1_frame (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (a : Fin 33) :
    H1Omega3 R (frobPoly p F) (frobPoly_homogeneous p hF) :=
  cartierOnH1 p F hF hs hτ h2 (orbitPoly R (B6 a)) (frameNumerator_sector a)

/-- `cartierOnH1` commutes with arbitrary base-ring homomorphisms `ψ : R →+* S` between
characteristic-`p` rings. -/
theorem cartierOnH1_baseChange {S : Type u} [CommRing S] (p : ℕ)
    [Fact p.Prime] [CharP R p] [CharP S p] (ψ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6) (hs' : SmoothWitness F')
    (hτ' : tauPolynomial S F' = F') (h2' : IsUnit (2 : S))
    (P : MvPolynomial (Fin 6) R) (P' : MvPolynomial (Fin 6) S)
    (hP : NumeratorSector P) (hP' : MvPolynomial.map ψ P = P')
    (hP'_sec : NumeratorSector P') :
    H1Omega3_baseChange ψ (frobPoly p F) (frobPoly p F')
        (frobPoly_homogeneous p hF)
        ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF'))
        (frobPoly_homogeneous p hF'_hom)
        (cartierOnH1 p F hF hs hτ h2 P hP) =
      cartierOnH1 p F' hF'_hom hs' hτ' h2' P' hP'_sec := by
  obtain ⟨L⟩ := exists_closedCartierLift p F P hF hs hτ h2 hP
  let L' := L.baseChange ψ F' P' hF' hF'_hom hP'
  refine (congrArg _ (cartierOnH1_eq_of_lift p F hF hs hτ h2 P hP L)).trans ?_
  refine Eq.trans ?_ (cartierOnH1_eq_of_lift p F' hF'_hom hs' hτ' h2' P' hP'_sec L').symm
  exact H1Omega3_baseChange_mkH1Omega3_eq ψ (frobPoly p F) (frobPoly p F')
    (frobPoly_homogeneous p hF)
    ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF'))
    (frobPoly_homogeneous p hF'_hom)
    (L.cartierCochain p (numeratorSector_homogeneous P hP)) _
    (L'.cartierCochain p (numeratorSector_homogeneous P' hP'_sec)) _
    (cartier_closedLift_baseChange p ψ (numeratorSector_homogeneous P hP) F' P' hF' hF'_hom
      hP' (numeratorSector_homogeneous P' hP'_sec) L)

theorem cartierOnH1_frame_baseChange {S : Type u} [CommRing S] (p : ℕ)
    [Fact p.Prime] [CharP R p] [CharP S p] (ψ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (F' : MvPolynomial (Fin 6) S)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6) (hs' : SmoothWitness F')
    (hτ' : tauPolynomial S F' = F') (h2' : IsUnit (2 : S)) (a : Fin 33) :
    H1Omega3_baseChange ψ (frobPoly p F) (frobPoly p F')
        (frobPoly_homogeneous p hF)
        ((frobPoly_map p ψ F).symm.trans (congrArg (frobPoly p) hF'))
        (frobPoly_homogeneous p hF'_hom)
        (cartierOnH1_frame p F hF hs hτ h2 a) =
      cartierOnH1_frame p F' hF'_hom hs' hτ' h2' a :=
  cartierOnH1_baseChange p ψ F F' hF hs hτ h2 hF' hF'_hom hs' hτ' h2'
    (orbitPoly R (B6 a)) (orbitPoly S (B6 a)) (frameNumerator_sector a)
    (map_orbitPoly ψ (B6 a)) (frameNumerator_sector a)

end CechCohomology

/-! ## Section 8: The `33 × 33` Cartier matrix interface and openness of ordinarity -/

section CartierMatrix

variable {R : Type u} [CommRing R]

/-- A `33 × 33` matrix `M` over `R` represents `cartierOnH1` in the `gammaFrameH1` basis:
the `a`-th column of `M` gives the coordinates of `cartierOnH1 (B6 a)` in `gammaFrameH1 F⁽ᵖ⁾`. -/
def HasCartierMatrix (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (M : Matrix (Fin 33) (Fin 33) R) : Prop :=
  ∀ a : Fin 33,
    cartierOnH1_frame p F hF hs hτ h2 a =
      ∑ b : Fin 33, M b a • gammaFrameH1 (frobPoly p F) (frobPoly_homogeneous p hF) b

/-- Uniqueness of the `33 × 33` Cartier matrix when the 33 frame classes on `X_{F⁽ᵖ⁾}` are
linearly independent over `R`. -/
theorem HasCartierMatrix.unique {p : ℕ} [CharP R p] [Fact p.Prime]
    {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {hs : SmoothWitness F} {hτ : tauPolynomial R F = F} {h2 : IsUnit (2 : R)}
    {M₁ M₂ : Matrix (Fin 33) (Fin 33) R}
    (h1 : HasCartierMatrix p F hF hs hτ h2 M₁)
    (h2M : HasCartierMatrix p F hF hs hτ h2 M₂)
    (hind : LinearIndependent R (gammaFrameH1 (frobPoly p F) (frobPoly_homogeneous p hF))) :
    M₁ = M₂ := by
  ext b a
  have hdiff : ∑ j : Fin 33, (M₁ j a - M₂ j a) •
      gammaFrameH1 (frobPoly p F) (frobPoly_homogeneous p hF) j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← h1 a, ← h2M a, sub_self]
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hind) (fun j ↦ M₁ j a - M₂ j a) hdiff b)

/-- Existence of a `33 × 33` Cartier matrix whenever every `cartierOnH1_frame` class lies in
the `R`-span of `gammaFrameH1 F⁽ᵖ⁾`. -/
theorem exists_hasCartierMatrix_of_span (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (hspan : ∀ a : Fin 33,
      cartierOnH1_frame p F hF hs hτ h2 a ∈
        Submodule.span R (Set.range (gammaFrameH1 (frobPoly p F) (frobPoly_homogeneous p hF)))) :
    ∃ M : Matrix (Fin 33) (Fin 33) R, HasCartierMatrix p F hF hs hτ h2 M := by
  have hex : ∀ a : Fin 33, ∃ c : Fin 33 → R,
      ∑ b : Fin 33, c b • gammaFrameH1 (frobPoly p F) (frobPoly_homogeneous p hF) b =
        cartierOnH1_frame p F hF hs hτ h2 a :=
    fun a ↦ (Submodule.mem_span_range_iff_exists_fun R).mp (hspan a)
  choose c hc using hex
  exact ⟨fun b a ↦ c a b, fun a ↦ (hc a).symm⟩

/-- Explicit `33 × 33` Cartier matrix via `frameCoordinates` whenever each Cartier image lies
in the Griffiths polynomial image `gammaH1 F⁽ᵖ⁾ (Q a)` of a numerator `Q a ∈ NumeratorSector`. -/
theorem exists_hasCartierMatrix_of_polynomial_image (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (hsec : ∀ r : Fin 4, NumeratorSector (jacobianRelation F r))
    (hu : IsUnit (frameMinorDet F))
    (Q : Fin 33 → MvPolynomial (Fin 6) R) (hQ : ∀ a, NumeratorSector (Q a))
    (hC : ∀ a : Fin 33, cartierOnH1_frame p F hF hs hτ h2 a =
      gammaH1 (frobPoly p F) (frobPoly_homogeneous p hF) (Q a)
        (numeratorSector_homogeneous (Q a) (hQ a))) :
    HasCartierMatrix p F hF hs hτ h2
      (fun b a ↦ frameCoordinates (frobPoly p F) (Q a) b) := by
  intro a
  rw [hC a]
  exact gammaH1_eq_sum_gammaFrameH1 (frobPoly p F) (frobPoly_homogeneous p hF)
    (frobPoly_jacobianRelation_sector p hsec) (frobPoly_frameMinorDet_isUnit p hu)
    (Q a) (hQ a)

/-- Base change of `HasCartierMatrix`: if `M` represents `cartierOnH1` for `F` over `R`,
then `M.map ψ` represents `cartierOnH1` for `F' = map ψ F` over `S`. -/
theorem HasCartierMatrix.baseChange {S : Type u} [CommRing S] {p : ℕ}
    [Fact p.Prime] [CharP R p] [CharP S p] (ψ : R →+* S)
    {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {hs : SmoothWitness F} {hτ : tauPolynomial R F = F} {h2 : IsUnit (2 : R)}
    {M : Matrix (Fin 33) (Fin 33) R}
    (hM : HasCartierMatrix p F hF hs hτ h2 M)
    (F' : MvPolynomial (Fin 6) S) (hF' : MvPolynomial.map ψ F = F')
    (hF'_hom : F'.IsHomogeneous 6) (hs' : SmoothWitness F')
    (hτ' : tauPolynomial S F' = F') (h2' : IsUnit (2 : S)) :
    HasCartierMatrix p F' hF'_hom hs' hτ' h2' (M.map ψ) := by
  intro a
  rw [← cartierOnH1_frame_baseChange p ψ F F' hF hs hτ h2 hF' hF'_hom hs' hτ' h2' a, hM a,
    map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smulₛₗ, H1Omega3_baseChange_gammaFrameH1]
  rfl

/-- Openness of nonvanishing determinant: if a matrix specialization `M.map ψ` has nonzero
determinant, then `M.det ≠ 0` already in `R`. -/
theorem det_ne_zero_of_specialization {S n : Type*} [CommRing S] [Fintype n] [DecidableEq n]
    (ψ : R →+* S) (M : Matrix n n R) (hdet : (M.map ψ).det ≠ 0) :
    M.det ≠ 0 := by
  intro h0
  apply hdet
  change (ψ.mapMatrix M).det = 0
  rw [← ψ.map_det M, h0, map_zero]

/-- If `M` over `R` specializes to an invertible determinant along `ψ : R →+* S`, then for
any injective homomorphism `ι : R →+* K` into a field `K`, `(M.map ι).det` is a unit and
`M.map ι` is an invertible matrix over `K`. -/
theorem isUnit_det_of_specialization_in_field {S K n : Type*} [CommRing S] [Field K]
    [Fintype n] [DecidableEq n]
    (ψ : R →+* S) (ι : R →+* K) (hι : Function.Injective ι)
    (M : Matrix n n R) (hdet : (M.map ψ).det ≠ 0) :
    IsUnit (M.map ι).det ∧ IsUnit (M.map ι) := by
  have hne : M.det ≠ 0 := det_ne_zero_of_specialization ψ M hdet
  have hneK : (M.map ι).det ≠ 0 := by
    change (ι.mapMatrix M).det ≠ 0
    rw [← ι.map_det M]
    intro h0
    exact hne (hι (h0.trans (map_zero ι).symm))
  have hu : IsUnit (M.map ι).det := isUnit_iff_ne_zero.mpr hneK
  exact ⟨hu, (Matrix.isUnit_iff_isUnit_det _).mpr hu⟩

/-- Specialization of `isUnit_det_of_specialization_in_field` to `FractionRing R`. -/
theorem isUnit_det_fractionRing_of_specialization {S n : Type*} [CommRing S] [IsDomain R]
    [Fintype n] [DecidableEq n]
    (ψ : R →+* S) (M : Matrix n n R) (hdet : (M.map ψ).det ≠ 0) :
    IsUnit (M.map (algebraMap R (FractionRing R))).det ∧
      IsUnit (M.map (algebraMap R (FractionRing R))) :=
  isUnit_det_of_specialization_in_field ψ (algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R)) M hdet

/-- Over any integral domain `R` where `6` is a unit, the universal smooth-frame localization
`Rloc R` is an integral domain. -/
theorem isDomain_Rloc [IsDomain R] (h6 : IsUnit (6 : R)) : IsDomain (Rloc R) := by
  have hne : universalSmoothFrameFactor R ≠ 0 := by
    intro h0
    have hev := congrArg (eval (fermatPoint R)) h0
    rw [universalSmoothFrameFactor_fermat, map_zero] at hev
    exact ((h6.pow _).mul (h6.pow 4)).ne_zero hev
  have hle : Submonoid.powers (universalSmoothFrameFactor R) ≤
      nonZeroDivisors (MvPolynomial (Fin 40) R) := by
    rintro _ ⟨k, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero k hne
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (Rloc R) hle

/-- The Fermat specialization `smoothFrameFermatSpecialization h6 : Rloc R →+* R` maps
`localizedF R` to `fermatF R`. -/
theorem localizedF_fermat_specialization_eq (h6 : IsUnit (6 : R)) :
    MvPolynomial.map (smoothFrameFermatSpecialization h6) (localizedF R) = fermatF R := by
  rw [localizedF, MvPolynomial.map_map]
  have hcomp : (smoothFrameFermatSpecialization h6).comp
      (algebraMap (MvPolynomial (Fin 40) R) (Rloc R)) = eval (fermatPoint R) := by
    apply RingHom.ext
    intro P
    exact IsLocalization.Away.lift_eq (universalSmoothFrameFactor R)
      (by rw [universalSmoothFrameFactor_fermat]; exact (h6.pow _).mul (h6.pow 4)) P
  rw [hcomp, map_universalF_fermat]

/-- For any prime `p` with `6` invertible in `ZMod p`, `Rloc (ZMod p)` has characteristic `p`. -/
theorem charP_Rloc (p : ℕ) [Fact p.Prime] (h6 : IsUnit (6 : ZMod p)) :
    CharP (Rloc (ZMod p)) p := by
  refine ⟨fun n ↦ ⟨fun h0 ↦ ?_, fun hdiv ↦ ?_⟩⟩
  · have h1 : (n : ZMod p) = 0 := by
      have hmap := congrArg (smoothFrameFermatSpecialization h6) h0
      rwa [map_natCast, map_zero] at hmap
    exact (CharP.cast_eq_zero_iff (ZMod p) p n).mp h1
  · have h1 : (n : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p n).mpr hdiv
    have h2 := congrArg (algebraMap (ZMod p) (Rloc (ZMod p))) h1
    rwa [map_natCast, map_zero] at h2

/-- Combined openness theorem for the universal family `localizedF (ZMod p)`:
if `M` over `Rloc (ZMod p)` is the `33 × 33` Cartier matrix of `localizedF (ZMod p)` and its
Fermat specialization `M₀ = M.map (smoothFrameFermatSpecialization h6)` is invertible mod `p`,
then `M₀` is the Cartier matrix at Fermat, `M.det ≠ 0` in `Rloc (ZMod p)`, and `M` becomes
invertible over `FractionRing (Rloc (ZMod p))`. -/
theorem localizedF_cartierMatrix_det_ne_zero_of_fermat (p : ℕ) [Fact p.Prime]
    [CharP (Rloc (ZMod p)) p]
    (h6 : IsUnit (6 : ZMod p))
    (M : Matrix (Fin 33) (Fin 33) (Rloc (ZMod p)))
    (h2loc : IsUnit (2 : Rloc (ZMod p)))
    (hM : HasCartierMatrix p (localizedF (ZMod p)) localizedF_homogeneous
      localizedF_smooth tauPolynomial_localizedF h2loc M)
    (hdet0 : (M.map (smoothFrameFermatSpecialization h6)).det ≠ 0) :
    have h2p : IsUnit (2 : ZMod p) :=
      isUnit_of_mul_isUnit_left (show IsUnit ((2 : ZMod p) * 3) by norm_num; exact h6.ne_zero)
    HasCartierMatrix p (fermatF (ZMod p)) fermatF_homogeneous
      (smoothWitness_fermat h6) tauPolynomial_fermatF h2p
      (M.map (smoothFrameFermatSpecialization h6)) ∧
    M.det ≠ 0 ∧
    IsUnit (M.map (algebraMap (Rloc (ZMod p)) (FractionRing (Rloc (ZMod p))))).det := by
  have h2p : IsUnit (2 : ZMod p) :=
    isUnit_of_mul_isUnit_left (show IsUnit ((2 : ZMod p) * 3) by norm_num; exact h6.ne_zero)
  have : IsDomain (Rloc (ZMod p)) := isDomain_Rloc h6
  refine ⟨hM.baseChange (smoothFrameFermatSpecialization h6) (fermatF (ZMod p))
      (localizedF_fermat_specialization_eq h6) fermatF_homogeneous
      (smoothWitness_fermat h6) tauPolynomial_fermatF h2p,
    det_ne_zero_of_specialization (smoothFrameFermatSpecialization h6) M hdet0,
    (isUnit_det_fractionRing_of_specialization (smoothFrameFermatSpecialization h6) M hdet0).1⟩

end CartierMatrix

end QcrCartierLift
