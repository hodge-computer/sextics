import HodgeComputer.Constructions.CechDeRham.IntegralTrace
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Trace of two-forms on a finite cover of the Laurent chart

A rank-one basis on the base determines a volume form on the Laurent chart.
The residue of the finite differential trace is regular over the base,
kills forms from both polynomial charts and commutes with passage to the
fraction field.

Adapted for the shared library from `data/four-plus-two-residual/FptCurveDvrTrace.lean`
by `benediamond`. Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open scoped TensorProduct Polynomial LaurentPolynomial nonZeroDivisors DirectSum
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham.IntegralTrace

universe u

section LaurentTwoForms

variable {K D : Type u} [CommRing K] [CommRing D] [Algebra K D]

private lemma isScalarTower_poly_laurent : IsScalarTower K D[X] D[T;T⁻¹] :=
  IsScalarTower.of_algebraMap_eq fun k => by
    change algebraMap K D[T;T⁻¹] k = Polynomial.toLaurent (Polynomial.C (algebraMap K D k))
    rw [Polynomial.toLaurent_C, LaurentPolynomial.algebraMap_apply]

private def polyCoeffDerivFun (dS : Derivation K D D) (P : D[X]) : D[X] :=
  P.sum fun n d => Polynomial.monomial n (dS d)

private lemma polyCoeffDerivFun_coeff (dS : Derivation K D D) (P : D[X]) (m : ℕ) :
    (polyCoeffDerivFun dS P).coeff m = dS (P.coeff m) := by
  unfold polyCoeffDerivFun
  rw [Polynomial.sum_def]
  have hsum : ∀ s : Finset ℕ,
      (∑ n ∈ s, Polynomial.monomial n (dS (P.coeff n))).coeff m =
        if m ∈ s then dS (P.coeff m) else 0 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Polynomial.coeff_monomial]
      by_cases hma : m = a
      · subst hma; simp [ha]
      · simp [hma]
  rw [hsum]
  split_ifs with hm
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hm, map_zero]

/-- Coefficient-wise extension of a `K`-derivation `dS : D → D` to `D[X] → D[X]`. -/
def polyCoeffDeriv (dS : Derivation K D D) : Derivation K D[X] D[X] where
  toFun := polyCoeffDerivFun dS
  map_add' P Q := by
    ext n
    rw [polyCoeffDerivFun_coeff, Polynomial.coeff_add, Polynomial.coeff_add,
      polyCoeffDerivFun_coeff, polyCoeffDerivFun_coeff, map_add]
  map_smul' k P := by
    ext n
    rw [RingHom.id_apply, polyCoeffDerivFun_coeff, AddMonoidAlgebra.coeff_smul_apply,
      AddMonoidAlgebra.coeff_smul_apply, polyCoeffDerivFun_coeff, dS.map_smul]
  map_one_eq_zero' := by
    ext n
    change (polyCoeffDerivFun dS 1).coeff n = (0 : D[X]).coeff n
    rw [polyCoeffDerivFun_coeff, Polynomial.coeff_one, Polynomial.coeff_zero]
    split_ifs <;> simp
  leibniz' P Q := by
    ext n
    change (polyCoeffDerivFun dS (P * Q)).coeff n =
      (P * polyCoeffDerivFun dS Q + Q * polyCoeffDerivFun dS P).coeff n
    rw [polyCoeffDerivFun_coeff, Polynomial.coeff_add, mul_comm Q (polyCoeffDerivFun dS P),
      Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [polyCoeffDerivFun_coeff, polyCoeffDerivFun_coeff, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, mul_comm (Q.coeff ij.2)]

lemma polyCoeffDeriv_coeff (dS : Derivation K D D) (P : D[X]) (n : ℕ) :
    (polyCoeffDeriv dS P).coeff n = dS (P.coeff n) :=
  polyCoeffDerivFun_coeff dS P n

lemma polyCoeffDeriv_C (dS : Derivation K D D) (d : D) :
    polyCoeffDeriv dS (Polynomial.C d) = Polynomial.C (dS d) := by
  ext n
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma polyCoeffDeriv_X (dS : Derivation K D D) :
    polyCoeffDeriv dS (Polynomial.X : D[X]) = 0 := by
  ext n
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

/-- `z`-derivative `d/dX` on `D[X]` as a `K`-derivation. -/
def polyZDeriv : Derivation K D[X] D[X] where
  toFun := Polynomial.derivative
  map_add' P Q := Polynomial.derivative_add
  map_smul' k P := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    have hC : algebraMap K D[X] k = Polynomial.C (algebraMap K D k) := rfl
    rw [hC, Polynomial.derivative_C_mul]
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' P Q := by
    change Polynomial.derivative (P * Q) = P • Polynomial.derivative Q + Q • Polynomial.derivative P
    simp only [Polynomial.derivative_mul, smul_eq_mul]
    ring

/-- Explicit 2-element `D[X]`-basis `{ds, dX}` of `Ω^1_{D[X]/K}` from a rank-1 `D`-basis `bD` of
`Ω^1_{D/K}`. -/
def polyKaehlerEquiv (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    KaehlerDifferential K D[X] ≃ₗ[D[X]] (Fin 2 → D[X]) := by
  let derS : Derivation K D D := (bD.coord 0).compDer (KaehlerDifferential.D K D)
  let derPair : Derivation K D[X] (Fin 2 → D[X]) :=
    { toFun := fun P i => if i = 0 then polyCoeffDeriv derS P else polyZDeriv (K := K) (D := D) P
      map_add' := fun P Q => by
        funext i
        change (if i = 0 then polyCoeffDeriv derS (P + Q) else polyZDeriv (K := K) (D := D) (P + Q)) =
          (if i = 0 then polyCoeffDeriv derS P else polyZDeriv (K := K) (D := D) P) +
          (if i = 0 then polyCoeffDeriv derS Q else polyZDeriv (K := K) (D := D) Q)
        split_ifs
        · exact map_add (polyCoeffDeriv derS) P Q
        · exact map_add (polyZDeriv (K := K) (D := D)) P Q
      map_smul' := fun k P => by
        funext i
        change (if i = 0 then polyCoeffDeriv derS (k • P) else polyZDeriv (K := K) (D := D) (k • P)) =
          k • (if i = 0 then polyCoeffDeriv derS P else polyZDeriv (K := K) (D := D) P)
        split_ifs
        · exact (polyCoeffDeriv derS).map_smul k P
        · exact (polyZDeriv (K := K) (D := D)).map_smul k P
      map_one_eq_zero' := by
        funext i
        change (if i = 0 then polyCoeffDeriv derS 1 else polyZDeriv (K := K) (D := D) 1) = 0
        split_ifs
        · exact Derivation.map_one_eq_zero (polyCoeffDeriv derS)
        · exact Derivation.map_one_eq_zero (polyZDeriv (K := K) (D := D))
      leibniz' := fun P Q => by
        funext i
        change (if i = 0 then polyCoeffDeriv derS (P * Q) else polyZDeriv (K := K) (D := D) (P * Q)) =
          P • (if i = 0 then polyCoeffDeriv derS Q else polyZDeriv (K := K) (D := D) Q) +
          Q • (if i = 0 then polyCoeffDeriv derS P else polyZDeriv (K := K) (D := D) P)
        split_ifs
        · exact Derivation.leibniz (polyCoeffDeriv derS) P Q
        · exact Derivation.leibniz (polyZDeriv (K := K) (D := D)) P Q }
  let fwd : KaehlerDifferential K D[X] →ₗ[D[X]] (Fin 2 → D[X]) := derPair.liftKaehlerDifferential
  let ds : KaehlerDifferential K D[X] := KaehlerDifferential.map K K D D[X] (bD 0)
  let dz : KaehlerDifferential K D[X] := KaehlerDifferential.D K D[X] Polynomial.X
  let bwd : (Fin 2 → D[X]) →ₗ[D[X]] KaehlerDifferential K D[X] :=
    { toFun := fun v => v 0 • ds + v 1 • dz
      map_add' := fun u v => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun P v => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add] }
  have hD_C : ∀ d : D, KaehlerDifferential.D K D[X] (Polynomial.C d) =
      Polynomial.C (derS d) • ds := by
    intro d
    have hd : KaehlerDifferential.D K D d = derS d • bD 0 := by
      have hrep := bD.sum_repr (KaehlerDifferential.D K D d)
      rw [Fin.sum_univ_one] at hrep
      exact hrep.symm
    have h1 : KaehlerDifferential.D K D[X] (Polynomial.C d) =
        KaehlerDifferential.map K K D D[X] (KaehlerDifferential.D K D d) :=
      (KaehlerDifferential.map_D K K D D[X] d).symm
    rw [h1, hd, map_smul, ← algebraMap_smul D[X] (derS d)]
    rfl
  have hleft : ∀ ω : KaehlerDifferential K D[X], bwd (fwd ω) = ω := by
    intro ω
    have hmem : ω ∈ Submodule.span D[X] (Set.range (KaehlerDifferential.D K D[X])) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨P, rfl⟩
      dsimp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Derivation.liftKaehlerDifferential_comp_D]
      change polyCoeffDeriv derS P • ds + Polynomial.derivative P • dz = KaehlerDifferential.D K D[X] P
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ h₁ h₂ =>
        simp only [map_add, add_smul, ← h₁, ← h₂]
        abel
      | monomial n d =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Derivation.leibniz (KaehlerDifferential.D K D[X]),
          hD_C d, Derivation.leibniz_pow]
        have hpc : polyCoeffDeriv derS (Polynomial.C d * Polynomial.X ^ n) =
            Polynomial.C (derS d) * Polynomial.X ^ n := by
          ext m
          rw [polyCoeffDeriv_coeff, Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.C_mul_X_pow_eq_monomial]
          by_cases hnm : n = m <;> simp [hnm, Polynomial.coeff_monomial]
        rw [hpc]
        cases n with
        | zero =>
          simp only [pow_zero, mul_one, zero_smul, smul_zero, one_smul, Polynomial.derivative_C,
            add_zero, zero_add]
        | succ k =>
          have hder : Polynomial.derivative (Polynomial.C d * Polynomial.X ^ (k + 1)) =
              Polynomial.C d * ((k + 1 : ℕ) • Polynomial.X ^ k) := by
            rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, nsmul_eq_mul]
            simp
          rw [hder, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul D[X] (k + 1),
            ← Nat.cast_smul_eq_nsmul D[X] (k + 1)]
          change (Polynomial.C (derS d) * Polynomial.X ^ (k + 1)) • ds +
              (Polynomial.C d * (((k + 1 : ℕ) : D[X]) • Polynomial.X ^ k)) • dz =
            Polynomial.C d • ((k + 1 : ℕ) : D[X]) • Polynomial.X ^ k • dz +
              Polynomial.X ^ (k + 1) • Polynomial.C (derS d) • ds
          rw [smul_eq_mul, smul_smul, smul_smul, smul_smul, mul_comm (Polynomial.C (derS d)), add_comm]
          congr 2
          ring
    · simp
    · intro u v _ _ hu hv; simp [map_add, hu, hv]
    · intro P u _ hu; simp [map_smul, hu]
  have hright : ∀ v : Fin 2 → D[X], fwd (bwd v) = v := by
    intro v
    have hds : fwd ds = fun i => if i = 0 then 1 else 0 := by
      have hmap : ∀ η : KaehlerDifferential K D,
          fwd (KaehlerDifferential.map K K D D[X] η) =
            fun i => if i = 0 then Polynomial.C (bD.coord 0 η) else 0 := by
        intro η
        have hη : η ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hη
        · rintro _ ⟨d, rfl⟩
          rw [KaehlerDifferential.map_D]
          dsimp only [fwd]
          rw [Derivation.liftKaehlerDifferential_comp_D]
          funext i
          change (if i = 0 then polyCoeffDeriv derS (Polynomial.C d)
            else polyZDeriv (K := K) (D := D) (Polynomial.C d)) =
            if i = 0 then Polynomial.C (bD.coord 0 (KaehlerDifferential.D K D d)) else 0
          split_ifs
          · exact polyCoeffDeriv_C derS d
          · exact Polynomial.derivative_C
        · funext i; simp
        · intro u₁ u₂ _ _ h₁ h₂
          rw [map_add, map_add, h₁, h₂, map_add, map_add]
          funext i; dsimp only [Pi.add_apply]; split_ifs <;> simp
        · intro d u _ hu
          rw [map_smul, ← algebraMap_smul D[X] d, map_smul, hu, map_smul]
          funext i
          dsimp only [Pi.smul_apply, smul_eq_mul]
          split_ifs
          · simp
          · simp
      rw [hmap (bD 0)]
      funext i
      split_ifs
      · simp [Module.Basis.coord_apply, Module.Basis.repr_self]
      · rfl
    have hdz : fwd dz = fun i => if i = 0 then 0 else 1 := by
      dsimp only [fwd, dz]
      rw [Derivation.liftKaehlerDifferential_comp_D]
      funext i
      change (if i = 0 then polyCoeffDeriv derS Polynomial.X
        else polyZDeriv (K := K) (D := D) Polynomial.X) = if i = 0 then 0 else 1
      split_ifs
      · exact polyCoeffDeriv_X derS
      · exact Polynomial.derivative_X
    change fwd (v 0 • ds + v 1 • dz) = v
    rw [map_add, map_smul, map_smul, hds, hdz]
    funext i
    fin_cases i <;> simp
  exact LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)

/-- The 2-element `D[X]`-basis `{ds, dX}` of `Ω^1_{D[X]/K}`. -/
def polyKaehlerBasis (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    Module.Basis (Fin 2) D[X] (KaehlerDifferential K D[X]) :=
  Module.Basis.ofEquivFun (polyKaehlerEquiv bD)

lemma polyKaehlerBasis_zero (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    polyKaehlerBasis bD 0 = KaehlerDifferential.map K K D D[X] (bD 0) := by
  have hcoe := congrFun (Module.Basis.coe_ofEquivFun (polyKaehlerEquiv bD)) 0
  change polyKaehlerBasis bD 0 = (polyKaehlerEquiv bD).symm (Pi.single 0 1) at hcoe
  rw [hcoe]
  change (Pi.single (M := fun _ : Fin 2 => D[X]) 0 1 0) • KaehlerDifferential.map K K D D[X] (bD 0) +
    (Pi.single (M := fun _ : Fin 2 => D[X]) 0 1 1) • KaehlerDifferential.D K D[X] Polynomial.X = _
  simp

lemma polyKaehlerBasis_one (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    polyKaehlerBasis bD 1 = KaehlerDifferential.D K D[X] Polynomial.X := by
  have hcoe := congrFun (Module.Basis.coe_ofEquivFun (polyKaehlerEquiv bD)) 1
  change polyKaehlerBasis bD 1 = (polyKaehlerEquiv bD).symm (Pi.single 1 1) at hcoe
  rw [hcoe]
  change (Pi.single (M := fun _ : Fin 2 => D[X]) 1 1 0) • KaehlerDifferential.map K K D D[X] (bD 0) +
    (Pi.single (M := fun _ : Fin 2 => D[X]) 1 1 1) • KaehlerDifferential.D K D[X] Polynomial.X = _
  simp

/-- Canonical `K`-algebra embedding `D[X] →ₐ[K] D[T;T⁻¹]` sending `X ↦ T 1`. -/
def toLaurentAlgHom (K D : Type u) [CommRing K] [CommRing D] [Algebra K D] :
    D[X] →ₐ[K] D[T;T⁻¹] :=
  letI : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  IsScalarTower.toAlgHom K D[X] D[T;T⁻¹]

/-- Canonical `K`-algebra embedding `D[X] →ₐ[K] D[T;T⁻¹]` sending `X ↦ T (-1)` (the chart at `∞`!). -/
def toLaurentInvAlgHom (K D : Type u) [CommRing K] [CommRing D] [Algebra K D] :
    D[X] →ₐ[K] D[T;T⁻¹] :=
  (Polynomial.aeval (LaurentPolynomial.T (-1) : D[T;T⁻¹])).restrictScalars K

lemma toLaurentInvAlgHom_C (d : D) :
    toLaurentInvAlgHom K D (Polynomial.C d) = LaurentPolynomial.C d := by
  change Polynomial.aeval (LaurentPolynomial.T (-1) : D[T;T⁻¹]) (Polynomial.C d) = _
  rw [Polynomial.aeval_C, LaurentPolynomial.C_eq_algebraMap]

lemma toLaurentInvAlgHom_X :
    toLaurentInvAlgHom K D Polynomial.X = LaurentPolynomial.T (-1) := by
  simp [toLaurentInvAlgHom]

/-- The 2-element `D[T;T⁻¹]`-basis `{ds, dz}` of `Ω^1_{D[T;T⁻¹]/K}`. -/
def laurentKaehlerBasis (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    Module.Basis (Fin 2) D[T;T⁻¹] (KaehlerDifferential K D[T;T⁻¹]) := by
  haveI : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  have : Algebra.FormallyEtale D[X] D[T;T⁻¹] :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := D[T;T⁻¹]) (Submonoid.powers (Polynomial.X : D[X]))
  exact ((polyKaehlerBasis bD).baseChange D[T;T⁻¹]).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K D[X] D[T;T⁻¹])

lemma laurentKaehlerBasis_zero (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    laurentKaehlerBasis bD 0 = KaehlerDifferential.map K K D D[T;T⁻¹] (bD 0) := by
  have : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  have : Algebra.FormallyEtale D[X] D[T;T⁻¹] :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := D[T;T⁻¹]) (Submonoid.powers (Polynomial.X : D[X]))
  dsimp only [laurentKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, polyKaehlerBasis_zero]
  have hmap : ∀ η : KaehlerDifferential K D,
      KaehlerDifferential.map K K D[X] D[T;T⁻¹] (KaehlerDifferential.map K K D D[X] η) =
        KaehlerDifferential.map K K D D[T;T⁻¹] η := by
    intro η
    have hmem : η ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨d, rfl⟩
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D]
      change KaehlerDifferential.D K D[T;T⁻¹] (Polynomial.toLaurent (Polynomial.C d)) =
        KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.C d)
      rw [Polynomial.toLaurent_C]
    · simp
    · intro u v _ _ hu hv; simp [map_add, hu, hv]
    · intro d u _ hu
      rw [map_smul, ← algebraMap_smul D[X] d, map_smul, hu]
      have hC : algebraMap D[X] D[T;T⁻¹] (algebraMap D D[X] d) = algebraMap D D[T;T⁻¹] d := by
        change Polynomial.toLaurent (Polynomial.C d) = LaurentPolynomial.C d
        exact Polynomial.toLaurent_C d
      rw [map_smul, ← algebraMap_smul D[T;T⁻¹] (algebraMap D D[X] d), hC, algebraMap_smul]
  exact hmap (bD 0)

lemma laurentKaehlerBasis_one (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    laurentKaehlerBasis bD 1 = KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.T 1) := by
  have : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  have : Algebra.FormallyEtale D[X] D[T;T⁻¹] :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := D[T;T⁻¹]) (Submonoid.powers (Polynomial.X : D[X]))
  dsimp only [laurentKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, polyKaehlerBasis_one,
    KaehlerDifferential.map_D]
  exact congrArg (KaehlerDifferential.D K D[T;T⁻¹]) Polynomial.toLaurent_X

/-- Unique 2-element subset `{0, 1}` of `Fin 2`. -/
private def fin2Top : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ, Fintype.card_fin 2⟩

private lemma powersetCard_fin2_eq (s : Set.powersetCard (Fin 2) 2) : s = fin2Top := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card s.1 (by simp)

private lemma fin2_ofFinEmb_symm_eq (i : Fin 2) :
    Set.powersetCard.ofFinEmbEquiv.symm fin2Top i = i := by
  have h : ∀ g : Fin 2 ↪o Fin 2, ∀ j : Fin 2, g j = j := by
    intro g j
    have h01 : (g 0).val < (g 1).val := g.strictMono (by decide : (0 : Fin 2) < 1)
    have h0lt : (g 0).val < 2 := (g 0).isLt
    have h1lt : (g 1).val < 2 := (g 1).isLt
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · left; rfl
      · right; rfl
    rcases hj with rfl | rfl
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  exact h _ i

/-- The canonical 2-form generator `ds ∧ dz ∈ Ω^2_{D[T;T⁻¹]/K}`. -/
def laurentVolumeForm (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    deRhamModule K D[T;T⁻¹] 2 :=
  (laurentKaehlerBasis bD).exteriorPower 2 fin2Top

lemma laurentVolumeForm_coe (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    (laurentVolumeForm bD).1 =
      ExteriorAlgebra.ι D[T;T⁻¹] (laurentKaehlerBasis bD 0) *
      ExteriorAlgebra.ι D[T;T⁻¹] (laurentKaehlerBasis bD 1) := by
  unfold laurentVolumeForm
  rw [exteriorPower.basis_apply]
  change ExteriorAlgebra.ιMulti D[T;T⁻¹] 2
    (fun i => laurentKaehlerBasis bD (Set.powersetCard.ofFinEmbEquiv.symm fin2Top i)) = _
  simp only [fin2_ofFinEmb_symm_eq, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- Canonical `D[T;T⁻¹]`-linear isomorphism `Ω^2_{D[T;T⁻¹]/K} ≃ₗ[D[T;T⁻¹]] D[T;T⁻¹]` identifying
`P · (ds ∧ dz) ↔ P`. -/
def laurentTwoFormEquiv (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    deRhamModule K D[T;T⁻¹] 2 ≃ₗ[D[T;T⁻¹]] D[T;T⁻¹] :=
  let b2 := (laurentKaehlerBasis bD).exteriorPower 2
  { toFun := b2.coord fin2Top
    map_add' := map_add _
    map_smul' := map_smul _
    invFun := fun P => P • laurentVolumeForm bD
    left_inv := fun ω => by
      have hrep := b2.sum_repr ω
      have huniv : (Finset.univ : Finset (Set.powersetCard (Fin 2) 2)) = {fin2Top} := by
        ext s; simp [powersetCard_fin2_eq s]
      rw [huniv, Finset.sum_singleton] at hrep
      exact hrep
    right_inv := fun P => by
      change b2.coord fin2Top (P • b2 fin2Top) = P
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] }

@[simp]
lemma laurentTwoFormEquiv_symm_apply (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (P : D[T;T⁻¹]) :
    (laurentTwoFormEquiv bD).symm P = P • laurentVolumeForm bD := rfl

private lemma laurent_coeff_C_mul (d : D) (P : D[T;T⁻¹]) (n : ℤ) :
    (LaurentPolynomial.C d * P).coeff n = d * P.coeff n := by
  have h : LaurentPolynomial.C d * P = d • P := by
    rw [LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]
  rw [h, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The `D`-linear Laurent `z⁻¹`-residue map `Ω^2_{D[T;T⁻¹]/K} →ₗ[D] Ω^1_{D/K}`,
sending `P · (ds ∧ dz) ↦ -(coeff_{-1} P) · ds`. -/
def laurentRes (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    deRhamModule K D[T;T⁻¹] 2 →ₗ[D] deRhamModule K D 1 where
  toFun ω :=
    -(((laurentTwoFormEquiv bD ω).coeff (-1)) •
      (⟨ExteriorAlgebra.ι D (bD 0), by simp⟩ : deRhamModule K D 1))
  map_add' ω₁ ω₂ := by
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, neg_add]
  map_smul' d ω := by
    have hsm : laurentTwoFormEquiv bD (d • ω) = LaurentPolynomial.C d * laurentTwoFormEquiv bD ω := by
      have h1 : d • ω = LaurentPolynomial.C d • ω := by
        rw [LaurentPolynomial.C_eq_algebraMap, algebraMap_smul]
      rw [h1, map_smul, smul_eq_mul]
    simp only [RingHom.id_apply]
    rw [hsm, laurent_coeff_C_mul, mul_smul, smul_neg]

lemma laurentRes_apply (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (P : D[T;T⁻¹]) :
    laurentRes bD (P • laurentVolumeForm bD) =
      -(P.coeff (-1) • (⟨ExteriorAlgebra.ι D (bD 0), by simp⟩ : deRhamModule K D 1)) := by
  have h1 : laurentTwoFormEquiv bD (P • laurentVolumeForm bD) = P :=
    (laurentTwoFormEquiv bD).apply_symm_apply P
  simp only [laurentRes, LinearMap.coe_mk, AddHom.coe_mk, h1]

/-- Any 2-form regular on `D[z]` (`Polynomial D`) has zero Laurent `z⁻¹`-residue. -/
theorem laurentRes_map_poly (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ω : deRhamModule K D[X] 2) :
    laurentRes bD (deRhamMap (toLaurentAlgHom K D) 2 ω) = 0 := by
  let b2P := (polyKaehlerBasis bD).exteriorPower 2
  have hrep := b2P.sum_repr ω
  have huniv : (Finset.univ : Finset (Set.powersetCard (Fin 2) 2)) = {fin2Top} := by
    ext s; simp [powersetCard_fin2_eq s]
  rw [huniv, Finset.sum_singleton] at hrep
  rw [← hrep, deRhamMap_smul]
  have hvol : deRhamMap (toLaurentAlgHom K D) 2 (b2P fin2Top) = laurentVolumeForm bD := by
    apply Subtype.ext
    rw [laurentVolumeForm_coe]
    have hb2P_coe : (b2P fin2Top).1 =
        ExteriorAlgebra.ι D[X] (polyKaehlerBasis bD 0) *
        ExteriorAlgebra.ι D[X] (polyKaehlerBasis bD 1) := by
      dsimp only [b2P]
      rw [exteriorPower.basis_apply]
      change ExteriorAlgebra.ιMulti D[X] 2
        (fun i => polyKaehlerBasis bD (Set.powersetCard.ofFinEmbEquiv.symm fin2Top i)) = _
      simp only [fin2_ofFinEmb_symm_eq, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
        List.prod_cons, List.prod_nil, mul_one]
      rfl
    change deRhamAlgMap (toLaurentAlgHom K D) (b2P fin2Top).1 = _
    rw [hb2P_coe, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι]
    congr 2
    · rw [polyKaehlerBasis_zero, laurentKaehlerBasis_zero]
      have hmem : bD 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨d, rfl⟩
        rw [KaehlerDifferential.map_D, kaehlerMap_D, KaehlerDifferential.map_D]
        change KaehlerDifferential.D K D[T;T⁻¹] (Polynomial.toLaurent (Polynomial.C d)) =
          KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.C d)
        rw [Polynomial.toLaurent_C]
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro d u _ hu
        rw [map_smul, ← algebraMap_smul D[X] d, kaehlerMap_smul, hu, map_smul,
          ← algebraMap_smul D[T;T⁻¹] d]
        have hC : toLaurentAlgHom K D (algebraMap D D[X] d) = algebraMap D D[T;T⁻¹] d := by
          change Polynomial.toLaurent (Polynomial.C d) = LaurentPolynomial.C d
          exact Polynomial.toLaurent_C d
        rw [hC]
    · rw [polyKaehlerBasis_one, laurentKaehlerBasis_one, kaehlerMap_D]
      exact congrArg (KaehlerDifferential.D K D[T;T⁻¹]) Polynomial.toLaurent_X
  rw [hvol, laurentRes_apply]
  have hc0 : (toLaurentAlgHom K D (b2P.repr ω fin2Top)).coeff (-1) = 0 := by
    change (Polynomial.toLaurent (b2P.repr ω fin2Top)).coeff (-1) = 0
    rw [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    change (n : ℤ) = -1 at hn
    omega
  rw [hc0, zero_smul, neg_zero]

/-- Any 2-form regular on `D[z⁻¹]` (via `toLaurentInvAlgHom : X ↦ T (-1)`) has zero Laurent
`z⁻¹`-residue, because `d(z⁻¹) = -z⁻² dz` shifts all powers to `≤ -2`. -/
theorem laurentRes_map_polyInv (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ω : deRhamModule K D[X] 2) :
    laurentRes bD (deRhamMap (toLaurentInvAlgHom K D) 2 ω) = 0 := by
  let b2P := (polyKaehlerBasis bD).exteriorPower 2
  have hrep := b2P.sum_repr ω
  have huniv : (Finset.univ : Finset (Set.powersetCard (Fin 2) 2)) = {fin2Top} := by
    ext s; simp [powersetCard_fin2_eq s]
  rw [huniv, Finset.sum_singleton] at hrep
  rw [← hrep, deRhamMap_smul]
  -- Compute `D(T (-1)) = -(T (-2)) • D(T 1)` in `Ω^1_{D[T;T⁻¹]/K}`!
  have hDTneg : KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.T (-1)) =
      -(LaurentPolynomial.T (-2) : D[T;T⁻¹]) • KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.T 1) := by
    have hmul : (LaurentPolynomial.T (1 : ℤ) : D[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    have h0 := congrArg (KaehlerDifferential.D K D[T;T⁻¹]) hmul
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h0
    have h1 := congrArg (fun x => (LaurentPolynomial.T (-1) : D[T;T⁻¹]) • x) h0
    rw [smul_zero, smul_add, smul_smul, smul_smul, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add] at h1
    have h10 : (-1 : ℤ) + 1 = 0 := by omega
    have h11 : (-1 : ℤ) + -1 = -2 := by omega
    rw [h10, h11, LaurentPolynomial.T_zero, one_smul] at h1
    exact (eq_neg_of_add_eq_zero_left h1).trans (by rw [neg_smul])
  have hvol : deRhamMap (toLaurentInvAlgHom K D) 2 (b2P fin2Top) =
      -(LaurentPolynomial.T (-2) : D[T;T⁻¹]) • laurentVolumeForm bD := by
    apply Subtype.ext
    rw [SetLike.val_smul, laurentVolumeForm_coe]
    have hb2P_coe : (b2P fin2Top).1 =
        ExteriorAlgebra.ι D[X] (polyKaehlerBasis bD 0) *
        ExteriorAlgebra.ι D[X] (polyKaehlerBasis bD 1) := by
      dsimp only [b2P]
      rw [exteriorPower.basis_apply]
      change ExteriorAlgebra.ιMulti D[X] 2
        (fun i => polyKaehlerBasis bD (Set.powersetCard.ofFinEmbEquiv.symm fin2Top i)) = _
      simp only [fin2_ofFinEmb_symm_eq, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
        List.prod_cons, List.prod_nil, mul_one]
      rfl
    change deRhamAlgMap (toLaurentInvAlgHom K D) (b2P fin2Top).1 = _
    rw [hb2P_coe, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι]
    have h0 : kaehlerMap (toLaurentInvAlgHom K D) (polyKaehlerBasis bD 0) =
        laurentKaehlerBasis bD 0 := by
      rw [polyKaehlerBasis_zero, laurentKaehlerBasis_zero]
      have hmem : bD 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨d, rfl⟩
        rw [KaehlerDifferential.map_D, kaehlerMap_D, KaehlerDifferential.map_D]
        have hC : toLaurentInvAlgHom K D (algebraMap D D[X] d) = algebraMap D D[T;T⁻¹] d :=
          toLaurentInvAlgHom_C d
        rw [hC]
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro d u _ hu
        have hC : toLaurentInvAlgHom K D (algebraMap D D[X] d) = algebraMap D D[T;T⁻¹] d :=
          toLaurentInvAlgHom_C d
        rw [map_smul, ← algebraMap_smul D[X] d, kaehlerMap_smul, hC, hu, map_smul,
          ← algebraMap_smul D[T;T⁻¹] d]
    have h1 : kaehlerMap (toLaurentInvAlgHom K D) (polyKaehlerBasis bD 1) =
        -(LaurentPolynomial.T (-2) : D[T;T⁻¹]) • laurentKaehlerBasis bD 1 := by
      rw [polyKaehlerBasis_one, laurentKaehlerBasis_one, kaehlerMap_D, toLaurentInvAlgHom_X, hDTneg]
    rw [h0, h1, map_smul, mul_smul_comm]
  rw [hvol, smul_smul, laurentRes_apply]
  -- Show `(toLaurentInvAlgHom K D P * -(T (-2))).coeff (-1) = 0` for every `P : D[X]`!
  have hc0 : ∀ P : D[X],
      (toLaurentInvAlgHom K D P * -(LaurentPolynomial.T (-2) : D[T;T⁻¹])).coeff (-1) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      rw [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero]
    | monomial n d =>
      have hmon : toLaurentInvAlgHom K D (Polynomial.monomial n d) =
          LaurentPolynomial.C d * LaurentPolynomial.T (-(n : ℤ)) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, toLaurentInvAlgHom_C,
          toLaurentInvAlgHom_X, LaurentPolynomial.T_pow]
        simp
      rw [hmon, mul_neg, mul_assoc, ← LaurentPolynomial.T_add, AddMonoidAlgebra.coeff_neg,
        Finsupp.neg_apply, laurent_coeff_C_mul, LaurentPolynomial.T_apply]
      have hne : -(n : ℤ) + -2 ≠ -1 := by omega
      simp [hne]
  rw [hc0, zero_smul, neg_zero]

end LaurentTwoForms

section LaurentTraceRegularity

/-- **Laurent 2-Form Trace Regularity (`trace_twoForm_regular_laurent`):**
For a char-0 field `K`, any UFD `D` over `K` with rank-1 Kähler module `Ω^1_{D/K}` (in particular
any char-0 DVR `O_v` with uniformizer `s` or its fraction field `L = Frac(O_v)`), `A = D[T;T⁻¹]`,
fraction field `F = Frac(A)`, finite field extension `M / F`, and any integral `A`-algebra `B`
mapping into `M`, every `θ ∈ Ω^2_{B/K}` satisfies
`finiteDiffTrace K F M 2 (map θ) ∈ range (Ω^2_{A/K} → Ω^2_{F/K})`. -/
theorem trace_twoForm_regular_laurent
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ : deRhamModule K B 2) :
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have : Algebra.IsSeparable F M := inferInstance
    finiteDiffTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ) ∈
      LinearMap.range (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2) := by
  have : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  have : Module.Free D[X] (KaehlerDifferential K D[X]) :=
    Module.Free.of_basis (polyKaehlerBasis bD)
  exact ufd_away_trace_deRham_regular (K := K) (A₀ := D[X]) (A := D[T;T⁻¹]) (F := F) (M := M)
    (g := Polynomial.X) Polynomial.X_ne_zero B 2 θ

/-- Injectivity of `Ω^2_{D[T;T⁻¹]/K} → Ω^2_{F/K}` when `F = Frac(D[T;T⁻¹])`. -/
lemma deRhamMap_laurent_two_injective
    {K D F : Type u} [CommRing K] [CommRing D] [IsDomain D] [Field F]
    [Algebra K D] [Algebra K F] [Algebra D[T;T⁻¹] F]
    [IsScalarTower K D[T;T⁻¹] F] [IsFractionRing D[T;T⁻¹] F]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    Function.Injective (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2) := by
  let b2 := (laurentKaehlerBasis bD).exteriorPower 2
  intro ω₁ ω₂ hEq
  have hcoord : ∀ i, (deRhamBasisFraction (F := F) 2 b2).coord i
      (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 ω₁) =
      (deRhamBasisFraction (F := F) 2 b2).coord i
      (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 ω₂) := fun i => congrArg _ hEq
  apply b2.ext_elem
  intro i
  apply IsFractionRing.injective D[T;T⁻¹] F
  simpa [deRhamBasisFraction_coord_map (F := F) 2 b2] using hcoord i

/-- **Regular Laurent Trace Residue:** Extract the unique preimage of `Tr_{M/F}(map θ)` in
`Ω^2_{D[T;T⁻¹]/K}` and take its `z⁻¹`-residue `-coeff_{-1}(Tr(θ)) · ds ∈ Ω^1_{D/K}`. -/
def laurentTraceRes
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ : deRhamModule K B 2) : deRhamModule K D 1 :=
  laurentRes bD (Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F)
    (M := M) bD B θ))

lemma laurentTraceRes_spec
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ : deRhamModule K B 2) (η : deRhamModule K D[T;T⁻¹] 2)
    (hη : have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
          have : Algebra.IsSeparable F M := inferInstance
          deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 η =
            finiteDiffTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ)) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ = laurentRes bD η := by
  have hch := Classical.choose_spec (trace_twoForm_regular_laurent (K := K) (D := D) (F := F)
    (M := M) bD B θ)
  have heq : Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F)
      (M := M) bD B θ) = η :=
    deRhamMap_laurent_two_injective (K := K) (D := D) (F := F) bD (hch.trans hη.symm)
  exact congrArg (laurentRes bD) heq

lemma laurentTraceRes_add
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ₁ θ₂ : deRhamModule K B 2) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B (θ₁ + θ₂) =
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ₁ +
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ₂ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  let η₁ := Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ₁)
  let η₂ := Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ₂)
  have h₁ : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 η₁ =
      finiteDiffTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ₁) :=
    Classical.choose_spec (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ₁)
  have h₂ : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 η₂ =
      finiteDiffTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ₂) :=
    Classical.choose_spec (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ₂)
  have hadd : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 (η₁ + η₂) =
      finiteDiffTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 (θ₁ + θ₂)) := by
    rw [map_add, h₁, h₂, map_add, map_add]
  rw [laurentTraceRes_spec bD B (θ₁ + θ₂) (η₁ + η₂) hadd, map_add]
  rfl

lemma laurentTraceRes_sub
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ₁ θ₂ : deRhamModule K B 2) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B (θ₁ - θ₂) =
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ₁ -
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ₂ := by
  have h := laurentTraceRes_add (K := K) (D := D) (F := F) (M := M) bD B (θ₁ - θ₂) θ₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Vanishing of `laurentTraceRes` on 2-forms pulled back from an integral `D[z]`-algebra `B₀`. -/
theorem laurentTraceRes_vanish_of_poly
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B B₀ : Type u) [CommRing B] [CommRing B₀]
    [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    [Algebra K B₀] [Algebra D[X] B₀] [Algebra B₀ M]
    [IsScalarTower K D[X] B₀] [IsScalarTower K B₀ M] [IsScalarTower D[X] B₀ M]
    [Algebra.IsIntegral D[X] B₀]
    (res₀ : B₀ →ₐ[K] B)
    (hres₀ : (IsScalarTower.toAlgHom K B M).comp res₀ = IsScalarTower.toAlgHom K B₀ M)
    (θ₀ : deRhamModule K B₀ 2) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B (deRhamMap res₀ 2 θ₀) = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  have : Module.Free D[X] (KaehlerDifferential K D[X]) :=
    Module.Free.of_basis (polyKaehlerBasis bD)
  have h1 : IsLocalization.Away (1 : D[X]) D[X] :=
    IsLocalization.away_of_isUnit_of_bijective D[X] isUnit_one Function.bijective_id
  have hreg := ufd_away_trace_deRham_regular (K := K) (A₀ := D[X]) (A := D[X]) (F := F) (M := M)
    (g := 1) one_ne_zero B₀ 2 θ₀
  obtain ⟨η₀, hη₀⟩ := hreg
  have hcomp_map : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2
      (deRhamMap (toLaurentAlgHom K D) 2 η₀) =
      finiteDiffTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 (deRhamMap res₀ 2 θ₀)) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, hres₀]
    have halg : (IsScalarTower.toAlgHom K D[T;T⁻¹] F).comp (toLaurentAlgHom K D) =
        IsScalarTower.toAlgHom K D[X] F :=
      AlgHom.ext fun P => by
        change algebraMap D[T;T⁻¹] F (algebraMap D[X] D[T;T⁻¹] P) = algebraMap D[X] F P
        rw [← IsScalarTower.algebraMap_apply D[X] D[T;T⁻¹] F]
    rw [halg, hη₀]
  rw [laurentTraceRes_spec bD B _ _ hcomp_map]
  exact laurentRes_map_poly bD η₀

/-- Vanishing of `laurentTraceRes` on 2-forms pulled back from an integral `D[z⁻¹]`-algebra `Binf`
(embedded via `toLaurentInvAlgHom : X ↦ T (-1)`). -/
theorem laurentTraceRes_vanish_of_polyInv
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B Binf : Type u) [CommRing B] [CommRing Binf]
    [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    [Algebra K Binf] [Algebra Binf M] [IsScalarTower K Binf M]
    (φinf : D[X] →ₐ[K] Binf)
    (hintInf : ∀ b : Binf, @IsIntegral D[X] Binf _ _ φinf.toRingHom.toAlgebra b)
    (resInf : Binf →ₐ[K] B)
    (hresInf : (IsScalarTower.toAlgHom K B M).comp resInf = IsScalarTower.toAlgHom K Binf M)
    (hcompat : (IsScalarTower.toAlgHom K Binf M).comp φinf =
      (IsScalarTower.toAlgHom K D[T;T⁻¹] M).comp (toLaurentInvAlgHom K D))
    (θinf : deRhamModule K Binf 2) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B (deRhamMap resInf 2 θinf) = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  have : Module.Free D[X] (KaehlerDifferential K D[X]) :=
    Module.Free.of_basis (polyKaehlerBasis bD)
  -- Construct the inverted `D[X]`-algebra structure inside `hreg` so local instances never shadow `Algebra D[X] F`!
  let fInvF : D[X] →ₐ[K] F := (IsScalarTower.toAlgHom K D[T;T⁻¹] F).comp (toLaurentInvAlgHom K D)
  have hreg : finiteDiffTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K Binf M) 2 θinf) ∈
      LinearMap.range (deRhamMap fInvF 2) := by
    let algInvF : Algebra D[X] F := fInvF.toRingHom.toAlgebra
    let algInvM : Algebra D[X] M := ((algebraMap F M).comp fInvF.toRingHom).toAlgebra
    let algInvB : Algebra D[X] Binf := φinf.toRingHom.toAlgebra
    have hKInvF : @IsScalarTower K D[X] F _ algInvF.toSMul _ := by
      let := algInvF
      exact IsScalarTower.of_algebraMap_eq fun k => (fInvF.commutes k).symm
    have hKInvM : @IsScalarTower K D[X] M _ algInvM.toSMul _ := by
      let := algInvM
      exact IsScalarTower.of_algebraMap_eq fun k => by
        change algebraMap K M k = algebraMap F M (fInvF (algebraMap K D[X] k))
        rw [fInvF.commutes, ← IsScalarTower.algebraMap_apply K F M]
    have hInvFM : @IsScalarTower D[X] F M algInvF.toSMul _ algInvM.toSMul := by
      let := algInvF; let := algInvM
      exact IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hKInvB : @IsScalarTower K D[X] Binf _ algInvB.toSMul _ := by
      let := algInvB
      exact IsScalarTower.of_algebraMap_eq fun k => (φinf.commutes k).symm
    have hInvBM : @IsScalarTower D[X] Binf M algInvB.toSMul _ algInvM.toSMul := by
      let := algInvB; let := algInvM
      exact IsScalarTower.of_algebraMap_eq fun P => by
        have h := AlgHom.congr_fun hcompat P
        change algebraMap F M (algebraMap D[T;T⁻¹] F (toLaurentInvAlgHom K D P)) =
          algebraMap Binf M (φinf P)
        have h' : algebraMap Binf M (φinf P) =
            algebraMap D[T;T⁻¹] M (toLaurentInvAlgHom K D P) := h
        rw [h', IsScalarTower.algebraMap_apply D[T;T⁻¹] F M]
    let invEquiv : D[T;T⁻¹] ≃ₐ[K] D[T;T⁻¹] := (LaurentPolynomial.invert (R := D)).restrictScalars K
    have hinv_comp : ∀ P : D[X], toLaurentInvAlgHom K D P = invEquiv (toLaurentAlgHom K D P) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | monomial n d =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, toLaurentInvAlgHom_C, toLaurentInvAlgHom_X]
        change LaurentPolynomial.C d * LaurentPolynomial.T (-1) ^ n =
          LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C d * Polynomial.X ^ n))
        rw [Polynomial.toLaurent_C_mul_X_pow, map_mul, LaurentPolynomial.invert_C,
          LaurentPolynomial.invert_T, LaurentPolynomial.T_pow]
        simp
    have hFracInv : @IsFractionRing D[X] _ F _ algInvF := by
      let := algInvF
      have hinj : Function.Injective fInvF := by
        have h1 : ∀ P : D[X], fInvF P = algebraMap D[T;T⁻¹] F (invEquiv (Polynomial.toLaurent P)) := by
          intro P; exact congrArg (algebraMap D[T;T⁻¹] F) (hinv_comp P)
        intro P₁ P₂ hEq
        have hEq' : algebraMap D[T;T⁻¹] F (invEquiv (Polynomial.toLaurent P₁)) =
            algebraMap D[T;T⁻¹] F (invEquiv (Polynomial.toLaurent P₂)) := by
          rwa [← h1 P₁, ← h1 P₂]
        exact Polynomial.toLaurent_injective (invEquiv.injective (IsFractionRing.injective D[T;T⁻¹] F hEq'))
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨P, hP⟩
        exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff fInvF hinj).mpr (nonZeroDivisors.ne_zero hP))
      · intro x
        obtain ⟨⟨P, Q⟩, hQx⟩ := IsLocalization.surj D[T;T⁻¹]⁰ x
        let P' := invEquiv.symm P
        let Q' := invEquiv.symm Q.1
        obtain ⟨⟨p₀, ⟨_, m₁, rfl⟩⟩, hp₀⟩ :=
          IsLocalization.surj (Submonoid.powers (Polynomial.X : D[X])) P'
        obtain ⟨⟨q₀, ⟨_, m₂, rfl⟩⟩, hq₀⟩ :=
          IsLocalization.surj (Submonoid.powers (Polynomial.X : D[X])) Q'
        have hp₀' : P' * algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₁) = algebraMap D[X] D[T;T⁻¹] p₀ := hp₀
        have hq₀' : Q' * algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂) = algebraMap D[X] D[T;T⁻¹] q₀ := hq₀
        have hq₀_ne : q₀ ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hq₀'
          have hQ'_ne : Q' ≠ 0 := fun h => nonZeroDivisors.ne_zero Q.2 (by
            simpa [Q'] using congrArg invEquiv h)
          have hX_ne : algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂) ≠ 0 := by
            rw [LaurentPolynomial.algebraMap_X_pow]
            exact (LaurentPolynomial.isUnit_T _).ne_zero
          exact mul_ne_zero hQ'_ne hX_ne hq₀'
        refine ⟨⟨p₀ * Polynomial.X ^ m₂, ⟨q₀ * Polynomial.X ^ m₁,
          mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hq₀_ne (pow_ne_zero m₁ Polynomial.X_ne_zero))⟩⟩, ?_⟩
        have hcomp_eq : ∀ R : D[X], fInvF R = algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] R)) :=
          fun R => congrArg (algebraMap D[T;T⁻¹] F) (hinv_comp R)
        change x * fInvF (q₀ * Polynomial.X ^ m₁) = fInvF (p₀ * Polynomial.X ^ m₂)
        rw [hcomp_eq, hcomp_eq]
        simp only [map_mul, ← hq₀', ← hp₀', P', Q', AlgEquiv.apply_symm_apply]
        have hQx' : x * algebraMap D[T;T⁻¹] F Q.1 = algebraMap D[T;T⁻¹] F P := hQx
        calc x * (algebraMap D[T;T⁻¹] F Q.1 * algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂))) *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₁))))
            = (x * algebraMap D[T;T⁻¹] F Q.1) *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₁))) *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂))) := by ring
          _ = algebraMap D[T;T⁻¹] F P *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₁))) *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂))) := by rw [hQx']
      · intro x y hxy
        exact ⟨1, by simp [hinj hxy]⟩
    have h1 : IsLocalization.Away (1 : D[X]) D[X] :=
      IsLocalization.away_of_isUnit_of_bijective D[X] isUnit_one Function.bijective_id
    have hIntB : @Algebra.IsIntegral D[X] Binf _ _ algInvB := ⟨hintInf⟩
    let := algInvF
    let := algInvM
    let := algInvB
    have := hKInvF
    have := hKInvM
    have := hInvFM
    have := hKInvB
    have := hInvBM
    have := hFracInv
    have := hIntB
    exact ufd_away_trace_deRham_regular (K := K) (A₀ := D[X]) (A := D[X]) (F := F) (M := M)
      (g := 1) one_ne_zero Binf 2 θinf
  obtain ⟨ηinf, hηinf⟩ := hreg
  have hcomp_map : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2
      (deRhamMap (toLaurentInvAlgHom K D) 2 ηinf) =
      finiteDiffTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 (deRhamMap resInf 2 θinf)) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, hresInf]
    exact hηinf
  rw [laurentTraceRes_spec bD B _ _ hcomp_map]
  exact laurentRes_map_polyInv bD ηinf

end LaurentTraceRegularity

section LaurentBaseChange

/-- Base-change of a rank-1 `D`-basis `bD` of `Ω^1_{D/K}` along a formally étale extension
`D → L` (in particular `D → Frac(D)`). -/
def baseChangeKaehlerBasis {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [Algebra.FormallyEtale D L]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    Module.Basis (Fin 1) L (KaehlerDifferential K L) :=
  (bD.baseChange L).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K D L)

lemma baseChangeKaehlerBasis_zero {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [Algebra.FormallyEtale D L]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    baseChangeKaehlerBasis bD 0 = KaehlerDifferential.map K K D L (bD 0) := by
  dsimp only [baseChangeKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]

/-- Canonical `K`-algebra coefficient base-change `D[T;T⁻¹] →ₐ[K] L[T;T⁻¹]`. -/
def laurentBaseChangeAlgHom (K D L : Type u) [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] :
    D[T;T⁻¹] →ₐ[K] L[T;T⁻¹] :=
  AddMonoidAlgebra.mapAlgHom ℤ (IsScalarTower.toAlgHom K D L)

lemma laurentBaseChangeAlgHom_C {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] (d : D) :
    laurentBaseChangeAlgHom K D L (LaurentPolynomial.C d) =
      LaurentPolynomial.C (algebraMap D L d) := by
  change AddMonoidAlgebra.mapAlgHom ℤ (IsScalarTower.toAlgHom K D L) (AddMonoidAlgebra.single 0 d) =
    AddMonoidAlgebra.single 0 (algebraMap D L d)
  rw [AddMonoidAlgebra.mapAlgHom_single]
  rfl

lemma laurentBaseChangeAlgHom_T {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] (n : ℤ) :
    laurentBaseChangeAlgHom K D L (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  change AddMonoidAlgebra.mapAlgHom ℤ (IsScalarTower.toAlgHom K D L) (AddMonoidAlgebra.single n 1) =
    AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapAlgHom_single, map_one]

/-- Compatibility of `laurentRes` with formally étale base change `D → L` (e.g. `O_v → Frac(O_v)`). -/
theorem laurentRes_baseChange {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [Algebra.FormallyEtale D L]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ω : deRhamModule K D[T;T⁻¹] 2) :
    deRhamMap (IsScalarTower.toAlgHom K D L) 1 (laurentRes bD ω) =
      laurentRes (baseChangeKaehlerBasis bD) (deRhamMap (laurentBaseChangeAlgHom K D L) 2 ω) := by
  let bL := baseChangeKaehlerBasis (L := L) bD
  let φ := laurentBaseChangeAlgHom K D L
  let P : D[T;T⁻¹] := laurentTwoFormEquiv bD ω
  have hω : ω = P • laurentVolumeForm bD := ((laurentTwoFormEquiv bD).symm_apply_apply ω).symm
  rw [hω, laurentRes_apply, deRhamMap_smul]
  have hvol : deRhamMap φ 2 (laurentVolumeForm bD) = laurentVolumeForm bL := by
    apply Subtype.ext
    rw [laurentVolumeForm_coe bL]
    change deRhamAlgMap φ (laurentVolumeForm bD).1 = _
    rw [laurentVolumeForm_coe bD, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι]
    congr 2
    · rw [laurentKaehlerBasis_zero bD, laurentKaehlerBasis_zero bL, baseChangeKaehlerBasis_zero]
      have hmem : bD 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨d, rfl⟩
        rw [KaehlerDifferential.map_D, kaehlerMap_D, KaehlerDifferential.map_D,
          KaehlerDifferential.map_D]
        change KaehlerDifferential.D K L[T;T⁻¹] (φ (LaurentPolynomial.C d)) =
          KaehlerDifferential.D K L[T;T⁻¹] (LaurentPolynomial.C (algebraMap D L d))
        rw [laurentBaseChangeAlgHom_C]
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro d u _ hu
        rw [map_smul, ← algebraMap_smul D[T;T⁻¹] d, kaehlerMap_smul, hu, map_smul,
          ← algebraMap_smul L d, map_smul, ← algebraMap_smul L[T;T⁻¹] (algebraMap D L d)]
        have hC : φ (algebraMap D D[T;T⁻¹] d) = algebraMap L L[T;T⁻¹] (algebraMap D L d) :=
          laurentBaseChangeAlgHom_C d
        rw [hC]
    · rw [laurentKaehlerBasis_one bD, laurentKaehlerBasis_one bL, kaehlerMap_D]
      exact congrArg (KaehlerDifferential.D K L[T;T⁻¹]) (laurentBaseChangeAlgHom_T 1)
  rw [hvol, laurentRes_apply]
  rw [map_neg, deRhamMap_smul]
  congr 1
  have hcoeff : (φ P).coeff (-1) = algebraMap D L (P.coeff (-1)) :=
    AddMonoidAlgebra.coeff_mapAlgHom (IsScalarTower.toAlgHom K D L) P (-1)
  rw [hcoeff]
  congr 1
  apply Subtype.ext
  change deRhamAlgMap (IsScalarTower.toAlgHom K D L) (ExteriorAlgebra.ι D (bD 0)) =
    ExteriorAlgebra.ι L (bL 0)
  rw [deRhamAlgMap_ι, baseChangeKaehlerBasis_zero]
  congr 1
  have hmem : bD 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨d, rfl⟩
    rw [kaehlerMap_D, KaehlerDifferential.map_D]; rfl
  · simp
  · intro u v _ _ hu hv; simp [map_add, hu, hv]
  · intro d u _ hu
    rw [kaehlerMap_smul, map_smul, hu, ← algebraMap_smul L d]; rfl

/-- Compatibility of `laurentTraceRes` under localization to the generic fiber `D → L = Frac(D)`:
for a common rational function field `F = Frac(D[T;T⁻¹]) = Frac(L[T;T⁻¹])`, finite `M / F`, and
`j : B →ₐ[K] BL` compatible with `M`, the map `Ω^1_{D/K} → Ω^1_{L/K}` sends
`laurentTraceRes bD B θ` to `laurentTraceRes (baseChangeKaehlerBasis bD) BL (deRhamMap j 2 θ)`. -/
theorem laurentTraceRes_baseChange
    {K D L F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [IsFractionRing L[X] F] [IsFractionRing L[T;T⁻¹] F]
    [FiniteDimensional F M]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B BL : Type u) [CommRing B] [CommRing BL]
    [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    [Algebra K BL] [Algebra L[T;T⁻¹] BL] [Algebra BL M]
    [IsScalarTower K L[T;T⁻¹] BL] [IsScalarTower K BL M] [IsScalarTower L[T;T⁻¹] BL M]
    [Algebra.IsIntegral L[T;T⁻¹] BL]
    (j : B →ₐ[K] BL)
    (hjM : (IsScalarTower.toAlgHom K BL M).comp j = IsScalarTower.toAlgHom K B M)
    (θ : deRhamModule K B 2) :
    haveI : Algebra.FormallyEtale D L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
    deRhamMap (IsScalarTower.toAlgHom K D L) 1
        (laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ) =
      laurentTraceRes (K := K) (D := L) (F := F) (M := M)
        (baseChangeKaehlerBasis bD) BL (deRhamMap j 2 θ) := by
  have : Algebra.FormallyEtale D L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  let η : deRhamModule K D[T;T⁻¹] 2 :=
    Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ)
  have hη : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 η =
      finiteDiffTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ) :=
    Classical.choose_spec (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ)
  let ηL : deRhamModule K L[T;T⁻¹] 2 := deRhamMap (laurentBaseChangeAlgHom K D L) 2 η
  have hηL : deRhamMap (IsScalarTower.toAlgHom K L[T;T⁻¹] F) 2 ηL =
      finiteDiffTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K BL M) 2 (deRhamMap j 2 θ)) := by
    dsimp only [ηL]
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, hLF, hη,
      ← LinearMap.comp_apply, ← deRhamMap_comp, hjM]
  rw [laurentTraceRes_spec (baseChangeKaehlerBasis bD) BL (deRhamMap j 2 θ) ηL hηL]
  exact laurentRes_baseChange bD η

end LaurentBaseChange

end HodgeComputer.CechDeRham.IntegralTrace
