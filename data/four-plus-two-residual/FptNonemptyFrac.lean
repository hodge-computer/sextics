import Proposal.FptCyclicHomotopy
import Proposal.FptSymbols

/-!
# Twisted de Rham Exactness over Rational Functions and Divergence Vanishing

Given a field `L` of characteristic zero, a nonzero polynomial `H ∈ L[x₀, x₁, x₂, x₃]`, and a
primitive cube root of unity `ζ ∈ L` (`ζ² + ζ + 1 = 0`), this module shows that if a 3-form
`α ∈ Ω³(Frac(L[x₀, x₁, x₂, x₃]))` becomes exact upon pulling back to the cyclic cubic field
extension `CubicExt (ι_F H)` via `u • ofBase(α) = d η`, then:

1. Projecting `η` onto the `ζ`-eigenspace of the deck automorphism and inverting the étale
   twisted de Rham isomorphism produces a 2-form `β ∈ Ω²(Frac(L[x₀, x₁, x₂, x₃]))` with
   `α = ∇_{1/3} β = d β + (1/3) (H⁻¹ dH) ∧ β`.
2. Wedging with `κ_F = (1/6) (H⁻¹ dH)` gives `κ_F ∧ α = ∇_{1/3}(-κ_F ∧ β)`, so
   `H² · topCoeff(κ_F ∧ α)` lies in the twisted divergence range `FptSymbols.twistedDivRange H`.
-/

noncomputable section

set_option autoImplicit false

open HodgeComputer.CechDeRham FptCyclicHomotopy FptSymbols

namespace FptNonemptyFrac

universe u

section BasisAndForms

variable (L : Type u) [Field L]

/-- The rational function field `Frac(L[x₀, x₁, x₂, x₃])`. -/
abbrev Frac4 : Type u := FractionRing (MvPolynomial (Fin 4) L)

/-- The canonical embedding `L[x₀, x₁, x₂, x₃] →+* Frac(L[x₀, x₁, x₂, x₃])`. -/
abbrev ιFrac : MvPolynomial (Fin 4) L →+* Frac4 L :=
  algebraMap (MvPolynomial (Fin 4) L) (Frac4 L)

/-- Spatial partial derivative `∂_i` promoted to an `L`-linear derivation on `Frac4 L`. -/
def fracDeriv (i : Fin 4) : Derivation L (Frac4 L) (Frac4 L) where
  toFun := spatialPartial L i
  map_add' := map_add (spatialPartial L i)
  map_smul' a f := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
    exact spatialPartial_smul L i a f
  map_one_eq_zero' := (spatialPartial L i).map_one_eq_zero
  leibniz' f g := (spatialPartial L i).leibniz f g

@[simp] lemma fracDeriv_apply (i : Fin 4) (f : Frac4 L) :
    fracDeriv L i f = spatialPartial L i f := rfl

/-- Coordinate extraction `Ω¹_{Frac4 L / L} →ₗ[Frac4 L] Frac4 L` dual to `d(x_i)`. -/
def fracCoord (i : Fin 4) : KaehlerDifferential L (Frac4 L) →ₗ[Frac4 L] Frac4 L :=
  (fracDeriv L i).liftKaehlerDifferential

@[simp] lemma fracCoord_D (i : Fin 4) (f : Frac4 L) :
    fracCoord L i (KaehlerDifferential.D L (Frac4 L) f) = spatialPartial L i f :=
  Derivation.liftKaehlerDifferential_comp_D (fracDeriv L i) f

private lemma D_ιFrac_eq_sum (P : MvPolynomial (Fin 4) L) :
    KaehlerDifferential.D L (Frac4 L) (ιFrac L P) =
      ∑ i : Fin 4, ιFrac L (MvPolynomial.pderiv i P) •
        KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hC : ιFrac L (MvPolynomial.C a) = algebraMap L (Frac4 L) a := rfl
    rw [hC, Derivation.map_algebraMap]
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, ← Finset.sum_add_distrib, add_smul]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, Finset.smul_sum]
    have hsum : ∀ i : Fin 4,
        ιFrac L (MvPolynomial.pderiv i (p * MvPolynomial.X j)) •
          KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) =
        (ιFrac L (MvPolynomial.X j) * ιFrac L (MvPolynomial.pderiv i p)) •
          KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) +
        (if i = j then ιFrac L p • KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X j))
         else 0) := fun i => by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul]
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, map_one, mul_one, ↓reduceIte, add_smul,
          add_comm, mul_comm (ιFrac L (MvPolynomial.X i))]
      · simp only [Pi.single_eq_of_ne (Ne.symm hij), hij, map_zero, mul_zero, zero_add, ↓reduceIte,
          add_zero, mul_comm (ιFrac L (MvPolynomial.X j))]
    simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      smul_smul, add_comm]

private lemma D_frac_eq_sum (f : Frac4 L) :
    KaehlerDifferential.D L (Frac4 L) f =
      ∑ i : Fin 4, spatialPartial L i f •
        KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) := by
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 4) L) f
  have hQ0 : ιFrac L Q ≠ 0 := fun h0 =>
    (nonZeroDivisors.ne_zero hQ)
      (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L) (h0.trans (map_zero _).symm))
  have hmul : ιFrac L Q * (ιFrac L P / ιFrac L Q) = ιFrac L P := mul_div_cancel₀ _ hQ0
  have hD := congrArg (KaehlerDifferential.D L (Frac4 L)) hmul
  rw [Derivation.leibniz] at hD
  have hD_iso : ιFrac L Q • KaehlerDifferential.D L (Frac4 L) (ιFrac L P / ιFrac L Q) =
      KaehlerDifferential.D L (Frac4 L) (ιFrac L P) -
        (ιFrac L P / ιFrac L Q) • KaehlerDifferential.D L (Frac4 L) (ιFrac L Q) := by
    apply eq_sub_of_add_eq
    simpa only [add_comm] using hD
  have hpart : ∀ i : Fin 4,
      ιFrac L Q * spatialPartial L i (ιFrac L P / ιFrac L Q) =
        ιFrac L (MvPolynomial.pderiv i P) -
          (ιFrac L P / ιFrac L Q) * ιFrac L (MvPolynomial.pderiv i Q) := fun i => by
    have hp := congrArg (spatialPartial L i) hmul
    rw [(spatialPartial L i).leibniz, spatialPartial_algebraMap, spatialPartial_algebraMap] at hp
    apply eq_sub_of_add_eq
    simpa only [smul_eq_mul, add_comm] using hp
  have hscale : ιFrac L Q • KaehlerDifferential.D L (Frac4 L) (ιFrac L P / ιFrac L Q) =
      ιFrac L Q • ∑ i : Fin 4, spatialPartial L i (ιFrac L P / ιFrac L Q) •
        KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) := by
    rw [hD_iso, D_ιFrac_eq_sum, D_ιFrac_eq_sum, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, hpart i, sub_smul]
  have hinv := congrArg ((ιFrac L Q)⁻¹ • ·) hscale
  simpa only [smul_smul, inv_mul_cancel₀ hQ0, one_smul] using hinv

/-- Standard coordinate basis `dx₀, dx₁, dx₂, dx₃` of `Ω¹_{Frac4 L / L}`. -/
def fracBasis : Module.Basis (Fin 4) (Frac4 L) (KaehlerDifferential L (Frac4 L)) :=
  Module.Basis.ofRepr
    { toFun := fun ω => Finsupp.equivFunOnFinite.symm fun i => fracCoord L i ω
      map_add' := fun ω₁ ω₂ => by ext i; simp [map_add]
      map_smul' := fun a ω => by ext i; simp [map_smul]
      invFun := fun c => ∑ i : Fin 4, c i •
        KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i))
      left_inv := fun ω => by
        have hspan : ω ∈ Submodule.span (Frac4 L)
            (Set.range (KaehlerDifferential.D L (Frac4 L))) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
        · rintro _ ⟨f, rfl⟩
          change ∑ i : Fin 4, fracCoord L i (KaehlerDifferential.D L (Frac4 L) f) •
              KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) = _
          simp only [fracCoord_D]
          exact (D_frac_eq_sum L f).symm
        · simp
        · intro x y _ _ hx hy
          change ∑ i : Fin 4, fracCoord L i (x + y) •
              KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) = x + y
          simp only [map_add, add_smul, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) hx hy
        · intro a x _ hx
          change ∑ i : Fin 4, fracCoord L i (a • x) •
              KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) = a • x
          simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
          exact congrArg (a • ·) hx
      right_inv := fun c => by
        ext i
        change fracCoord L i (∑ j : Fin 4, c j •
            KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X j))) = c i
        rw [map_sum, Finset.sum_eq_single i]
        · rw [map_smul, fracCoord_D, spatialPartial_algebraMap, MvPolynomial.pderiv_X_self,
            map_one, smul_eq_mul, mul_one]
        · intro j _ hji
          rw [map_smul, fracCoord_D, spatialPartial_algebraMap, MvPolynomial.pderiv_X_of_ne hji,
            map_zero, smul_eq_mul, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot }

@[simp] lemma fracBasis_apply (i : Fin 4) :
    fracBasis L i = KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) := by
  change ∑ j : Fin 4, (Finsupp.single i (1 : Frac4 L) j) •
      KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X j)) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

@[simp] lemma fracBasis_coord (i : Fin 4) (ω : KaehlerDifferential L (Frac4 L)) :
    (fracBasis L).coord i ω = fracCoord L i ω := rfl

lemma fracBasis_coord_D (i : Fin 4) (f : Frac4 L) :
    (fracBasis L).coord i (KaehlerDifferential.D L (Frac4 L) f) = spatialPartial L i f :=
  fracCoord_D L i f

/-- Augmentation `DeRhamAlg L (Frac4 L) →ₐ[Frac4 L] Frac4 L`. -/
def deRhamAugF : DeRhamAlg L (Frac4 L) →ₐ[Frac4 L] Frac4 L :=
  ExteriorAlgebra.lift (Frac4 L) ⟨0, fun _ => by simp⟩

@[simp] lemma deRhamAugF_algebraMap (a : Frac4 L) :
    deRhamAugF L (algebraMap (Frac4 L) (DeRhamAlg L (Frac4 L)) a) = a :=
  AlgHom.commutes _ a

@[simp] lemma deRhamAugF_ι (ω : KaehlerDifferential L (Frac4 L)) :
    deRhamAugF L (ExteriorAlgebra.ι (Frac4 L) ω) = 0 := by
  simp [deRhamAugF]

/-- Extract the coefficient of `dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃` in `DeRhamAlg L (Frac4 L)`. -/
def topCoeffF : DeRhamAlg L (Frac4 L) →ₗ[Frac4 L] Frac4 L :=
  (deRhamAugF L).toLinearMap.comp
    ((interiorContraction ((fracBasis L).coord 3)).comp
      ((interiorContraction ((fracBasis L).coord 2)).comp
        ((interiorContraction ((fracBasis L).coord 1)).comp
          (interiorContraction ((fracBasis L).coord 0)))))

/-- Extract the signed coefficient of `(-1)^i dx_{\hat i}` from a 3-form in `DeRhamAlg L (Frac4 L)`. -/
def hatCoeffF : Fin 4 → DeRhamAlg L (Frac4 L) →ₗ[Frac4 L] Frac4 L
  | ⟨0, _⟩ => (deRhamAugF L).toLinearMap.comp
      ((interiorContraction ((fracBasis L).coord 3)).comp
        ((interiorContraction ((fracBasis L).coord 2)).comp
          (interiorContraction ((fracBasis L).coord 1))))
  | ⟨1, _⟩ => -((deRhamAugF L).toLinearMap.comp
      ((interiorContraction ((fracBasis L).coord 3)).comp
        ((interiorContraction ((fracBasis L).coord 2)).comp
          (interiorContraction ((fracBasis L).coord 0)))))
  | ⟨2, _⟩ => (deRhamAugF L).toLinearMap.comp
      ((interiorContraction ((fracBasis L).coord 3)).comp
        ((interiorContraction ((fracBasis L).coord 1)).comp
          (interiorContraction ((fracBasis L).coord 0))))
  | ⟨3, _⟩ => -((deRhamAugF L).toLinearMap.comp
      ((interiorContraction ((fracBasis L).coord 2)).comp
        ((interiorContraction ((fracBasis L).coord 1)).comp
          (interiorContraction ((fracBasis L).coord 0)))))

/-- Compatibility of `interiorContraction` with an algebra map sending a basis to `fracBasis L`. -/
lemma interiorContraction_deRhamAlgMap {A : Type u} [CommRing A] [Algebra L A]
    (φ : A →ₐ[L] Frac4 L) (b : Module.Basis (Fin 4) A (KaehlerDifferential L A))
    (hb : ∀ i : Fin 4, kaehlerMap φ (b i) = fracBasis L i)
    (i : Fin 4) (ω : DeRhamAlg L A) :
    interiorContraction ((fracBasis L).coord i) (deRhamAlgMap φ ω) =
      deRhamAlgMap φ (interiorContraction (b.coord i) ω) := by
  induction ω using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap,
      map_zero]
  | ι η =>
    rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι, deRhamAlgMap_algebraMap]
    congr 1
    conv_lhs => rw [← b.sum_repr η]
    conv_rhs => rw [← b.sum_repr η]
    simp only [map_sum, kaehlerMap_smul, map_smul, hb, Module.Basis.coord_apply,
      Module.Basis.repr_self, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
  | add u v hu hv =>
    simp only [map_add, hu, hv]
  | mul u v hu hv =>
    rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
      deRhamAlgMap_parity, hu, hv]

/-- Compatibility of `topCoeffF` with any `L`-algebra map `A →ₐ[L] Frac4 L` preserving the
4-element coordinate basis of Kähler differentials. -/
theorem topCoeffF_deRhamAlgMap {A : Type u} [CommRing A] [Algebra L A]
    (φ : A →ₐ[L] Frac4 L) (b : Module.Basis (Fin 4) A (KaehlerDifferential L A))
    (hb : ∀ i : Fin 4, kaehlerMap φ (b i) = fracBasis L i)
    (ω : DeRhamAlg L A) :
    topCoeffF L (deRhamAlgMap φ ω) =
      φ ((ExteriorAlgebra.lift A ⟨0, fun _ => by simp⟩).toLinearMap
        (interiorContraction (b.coord 3)
          (interiorContraction (b.coord 2)
            (interiorContraction (b.coord 1)
              (interiorContraction (b.coord 0) ω))))) := by
  have haug : ∀ x : DeRhamAlg L A,
      deRhamAugF L (deRhamAlgMap φ x) = φ (ExteriorAlgebra.lift A ⟨0, fun _ => by simp⟩ x) := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      rw [deRhamAlgMap_algebraMap, deRhamAugF_algebraMap, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply]
    | ι η =>
      rw [deRhamAlgMap_ι, deRhamAugF_ι, ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply,
        map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul u v hu hv => simp only [map_mul, hu, hv]
  dsimp only [topCoeffF]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [interiorContraction_deRhamAlgMap L φ b hb 0,
    interiorContraction_deRhamAlgMap L φ b hb 1,
    interiorContraction_deRhamAlgMap L φ b hb 2,
    interiorContraction_deRhamAlgMap L φ b hb 3,
    haug]

/-- Coordinate 4-form `dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃` in `DeRhamAlg L (Frac4 L)`. -/
def omega4F : DeRhamAlg L (Frac4 L) :=
  ExteriorAlgebra.ι (Frac4 L) (fracBasis L 0) *
    ExteriorAlgebra.ι (Frac4 L) (fracBasis L 1) *
    ExteriorAlgebra.ι (Frac4 L) (fracBasis L 2) *
    ExteriorAlgebra.ι (Frac4 L) (fracBasis L 3)

/-- The 4 standard omitted-coordinate 3-forms `dx_{\hat j}` in `DeRhamAlg L (Frac4 L)`. -/
def dxHatF : Fin 4 → DeRhamAlg L (Frac4 L)
  | ⟨0, _⟩ => ExteriorAlgebra.ι (Frac4 L) (fracBasis L 1) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 2) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 3)
  | ⟨1, _⟩ => ExteriorAlgebra.ι (Frac4 L) (fracBasis L 0) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 2) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 3)
  | ⟨2, _⟩ => ExteriorAlgebra.ι (Frac4 L) (fracBasis L 0) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 1) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 3)
  | ⟨3, _⟩ => ExteriorAlgebra.ι (Frac4 L) (fracBasis L 0) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 1) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 2)

private lemma ι_mul_ι_anticomm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : M) :
    ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y =
      -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := R) (x + y)
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma deRhamTotalDiff_dxHatF (j : Fin 4) :
    deRhamTotalDiff L (Frac4 L) (dxHatF L j) = 0 := by
  have hd : ∀ k : Fin 4,
      deRhamTotalDiff L (Frac4 L) (ExteriorAlgebra.ι (Frac4 L) (fracBasis L k)) = 0 := fun k => by
    rw [fracBasis_apply]; exact deRhamTotalDiff_ι_D L (Frac4 L) _
  fin_cases j <;>
    dsimp only [dxHatF] <;>
    simp only [deRhamTotalDiff_mul, hd, zero_mul, mul_zero, add_zero]

private lemma ι_fracBasis_mul_dxHatF (i j : Fin 4) :
    ExteriorAlgebra.ι (Frac4 L) (fracBasis L i) * ((-1 : ℤ) ^ j.1 • dxHatF L j) =
      if i = j then omega4F L else 0 := by
  let e : Fin 4 → DeRhamAlg L (Frac4 L) := fun k => ExteriorAlgebra.ι (Frac4 L) (fracBasis L k)
  have hsq : ∀ k, e k * e k = 0 := fun k => ExteriorAlgebra.ι_sq_zero _
  have hswap : ∀ a b, e a * e b = -(e b * e a) := fun a b => ι_mul_ι_anticomm _ _
  have h01 : e 1 * e 0 = -(e 0 * e 1) := hswap 1 0
  have h02 : e 2 * e 0 = -(e 0 * e 2) := hswap 2 0
  have h03 : e 3 * e 0 = -(e 0 * e 3) := hswap 3 0
  have h12 : e 2 * e 1 = -(e 1 * e 2) := hswap 2 1
  have h13 : e 3 * e 1 = -(e 1 * e 3) := hswap 3 1
  have h23 : e 3 * e 2 = -(e 2 * e 3) := hswap 3 2
  have hraw : ∀ (i j : Fin 4),
      e i * dxHatF L j = if i = j then (-1 : ℤ) ^ j.1 • omega4F L else 0 := fun i j => by
    have hf0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    fin_cases i <;> fin_cases j <;>
      dsimp only [dxHatF, omega4F] <;>
      simp only [Fin.mk.injEq, Nat.zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, ↓reduceIte, pow_zero, pow_one,
        show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
        one_zsmul, neg_one_zsmul] <;>
      change e _ * (e _ * e _ * e _) = _ <;>
      simp only [hf0, hf1, hf2, hf3, ← mul_assoc, hsq, zero_mul]
    · rfl
    · rw [h01, neg_mul, neg_mul]
    · rw [h01, neg_mul, neg_mul, mul_assoc (e 0) (e 1) (e 1), hsq, mul_zero, zero_mul, neg_zero]
    · rw [h01, neg_mul, neg_mul, mul_assoc (e 0) (e 1) (e 1), hsq, mul_zero, zero_mul, neg_zero]
    · rw [h12, neg_mul, neg_mul, mul_assoc (e 1) (e 2) (e 2), hsq, mul_zero, zero_mul, neg_zero]
    · rw [h02, neg_mul, neg_mul, mul_assoc (e 0) (e 2) (e 2), hsq, mul_zero, zero_mul, neg_zero]
    · rw [h02, neg_mul, neg_mul, mul_assoc (e 0) (e 2) (e 1), h12, mul_neg, neg_mul, neg_neg,
        ← mul_assoc]
    · rw [h02, neg_mul, neg_mul, mul_assoc (e 0) (e 2) (e 1), h12, mul_neg, neg_mul, neg_neg,
        ← mul_assoc, mul_assoc (e 0 * e 1) (e 2) (e 2), hsq, mul_zero]
    · rw [h13, neg_mul, neg_mul, mul_assoc (e 1) (e 3) (e 2), h23, mul_neg, neg_mul, neg_neg,
        ← mul_assoc, mul_assoc (e 1 * e 2) (e 3) (e 3), hsq, mul_zero]
    · rw [h03, neg_mul, neg_mul, mul_assoc (e 0) (e 3) (e 2), h23, mul_neg, neg_mul, neg_neg,
        ← mul_assoc, mul_assoc (e 0 * e 2) (e 3) (e 3), hsq, mul_zero]
    · rw [h03, neg_mul, neg_mul, mul_assoc (e 0) (e 3) (e 1), h13, mul_neg, neg_mul, neg_neg,
        ← mul_assoc, mul_assoc (e 0 * e 1) (e 3) (e 3), hsq, mul_zero]
    · rw [h03, neg_mul, neg_mul, mul_assoc (e 0) (e 3) (e 1), h13, mul_neg, neg_mul, neg_neg,
        ← mul_assoc, mul_assoc (e 0 * e 1) (e 3) (e 2), h23, mul_neg, ← mul_assoc]
  rw [mul_smul_comm]
  change (-1 : ℤ) ^ j.1 • (e i * dxHatF L j) = _
  rw [hraw i j]
  split_ifs with hij
  · rw [smul_smul, ← sq, show ((-1 : ℤ) ^ j.1) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      one_zsmul]
  · simp

private lemma topCoeffF_omega4F : topCoeffF L (omega4F L) = 1 := by
  have hcontr : ∀ (i j : Fin 4),
      interiorContraction ((fracBasis L).coord i) (ExteriorAlgebra.ι (Frac4 L) (fracBasis L j)) =
        if i = j then 1 else 0 := fun i j => by
    rw [interiorContraction_ι, Module.Basis.coord_apply, (fracBasis L).repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  dsimp only [topCoeffF, omega4F]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
    interiorContraction_mul, hcontr, deRhamParity_ι,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
    ↓reduceIte, mul_zero, one_mul, add_zero, map_one]

/-- Every triple wedge `e_{a} ∧ e_{b} ∧ e_{c}` of 4 basis vectors is a `Frac4 L`-linear
combination of `(-1)^j dx_{\hat j}`. -/
private lemma triple_in_span_dxHatF (a b c : Fin 4) :
    ∃ coeff : Fin 4 → Frac4 L,
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L a) *
        ExteriorAlgebra.ι (Frac4 L) (fracBasis L b) *
        ExteriorAlgebra.ι (Frac4 L) (fracBasis L c) =
      ∑ j : Fin 4, coeff j • ((-1 : ℤ) ^ j.1 • dxHatF L j) := by
  -- Helper: swapping adjacent factors negates the product; equal factors vanish.
  have hord : ∀ (x y z : Fin 4), x < y → y < z →
      ∃ coeff : Fin 4 → Frac4 L,
        ExteriorAlgebra.ι (Frac4 L) (fracBasis L x) *
          ExteriorAlgebra.ι (Frac4 L) (fracBasis L y) *
          ExteriorAlgebra.ι (Frac4 L) (fracBasis L z) =
        ∑ j : Fin 4, coeff j • ((-1 : ℤ) ^ j.1 • dxHatF L j) := by
    intro x y z hxy hyz
    have hcases : (x = 1 ∧ y = 2 ∧ z = 3) ∨ (x = 0 ∧ y = 2 ∧ z = 3) ∨
        (x = 0 ∧ y = 1 ∧ z = 3) ∨ (x = 0 ∧ y = 1 ∧ z = 2) := by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨![1, 0, 0, 0], ?_⟩
      rw [Fin.sum_univ_four]; simp [dxHatF]
    · refine ⟨![0, -1, 0, 0], ?_⟩
      rw [Fin.sum_univ_four]; simp [dxHatF]
    · refine ⟨![0, 0, 1, 0], ?_⟩
      rw [Fin.sum_univ_four]; simp [dxHatF, show (-1 : ℤ) ^ 2 = 1 by norm_num]
    · refine ⟨![0, 0, 0, -1], ?_⟩
      rw [Fin.sum_univ_four]; simp [dxHatF, show (-1 : ℤ) ^ 3 = -1 by norm_num]
  have hneg : ∀ {t : DeRhamAlg L (Frac4 L)},
      (∃ coeff : Fin 4 → Frac4 L, t = ∑ j : Fin 4, coeff j • ((-1 : ℤ) ^ j.1 • dxHatF L j)) →
      ∃ coeff : Fin 4 → Frac4 L, -t = ∑ j : Fin 4, coeff j • ((-1 : ℤ) ^ j.1 • dxHatF L j) := by
    rintro t ⟨coeff, ht⟩
    refine ⟨-coeff, ?_⟩
    rw [ht, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hsort2 : ∀ (x y z : Fin 4), x < y →
      ∃ coeff : Fin 4 → Frac4 L,
        ExteriorAlgebra.ι (Frac4 L) (fracBasis L x) *
          ExteriorAlgebra.ι (Frac4 L) (fracBasis L y) *
          ExteriorAlgebra.ι (Frac4 L) (fracBasis L z) =
        ∑ j : Fin 4, coeff j • ((-1 : ℤ) ^ j.1 • dxHatF L j) := by
    intro x y z hxy
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact hord x y z hxy hyz
    · refine ⟨0, ?_⟩
      rw [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero]; simp
    · rw [mul_assoc, ι_mul_ι_anticomm (fracBasis L y) (fracBasis L z), mul_neg, ← mul_assoc]
      apply hneg
      rcases lt_trichotomy x z with hxz | rfl | hzx
      · exact hord x z y hxz hzy
      · refine ⟨0, ?_⟩
        rw [ExteriorAlgebra.ι_sq_zero, zero_mul]; simp
      · rw [ι_mul_ι_anticomm (fracBasis L x) (fracBasis L z), neg_mul]
        apply hneg
        exact hord z x y hzx hxy
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hsort2 a b c hab
  · refine ⟨0, ?_⟩
    rw [ExteriorAlgebra.ι_sq_zero, zero_mul]; simp
  · rw [ι_mul_ι_anticomm (fracBasis L a) (fracBasis L b), neg_mul]
    apply hneg
    exact hsort2 b a c hba

end BasisAndForms

section TwistedDivergence

variable {L : Type u} [Field L] [CharZero L]

omit [CharZero L] in
/-- Key divergence identity in `DeRhamAlg L (Frac4 L)`: for every 3-form `η ∈ Ω³(Frac4 L)`,
`topCoeffF (∇_{1/3} η) = ∑ i, (∂_i V_i + (1/3) (H⁻¹ ∂_i H) V_i)` with `V_i = hatCoeffF i η`. -/
theorem topCoeffF_twistedDiff_three {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (η : deRhamModule L (Frac4 L) 3) :
    let hH0 : ιFrac L H ≠ 0 := fun h0 =>
      hH_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L) (h0.trans (map_zero _).symm))
    topCoeffF L (twistedDiff (hu := IsUnit.mk0 (ιFrac L H) hH0) 3 η).1 =
      ∑ i : Fin 4,
        (spatialPartial L i (hatCoeffF L i η.1) +
          (3 : L)⁻¹ • ((ιFrac L H)⁻¹ * ιFrac L (MvPolynomial.pderiv i H)) * hatCoeffF L i η.1) := by
  intro hH0
  have hcontr : ∀ (a b : Fin 4),
      interiorContraction ((fracBasis L).coord a) (ExteriorAlgebra.ι (Frac4 L) (fracBasis L b)) =
        if a = b then 1 else 0 := fun a b => by
    rw [interiorContraction_ι, Module.Basis.coord_apply, (fracBasis L).repr_self]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hhat_eval : ∀ (i j : Fin 4),
      hatCoeffF L i ((-1 : ℤ) ^ j.1 • dxHatF L j) = if i = j then 1 else 0 := fun i j => by
    fin_cases i <;> fin_cases j <;>
      dsimp only [hatCoeffF, dxHatF] <;>
      simp only [Fin.mk.injEq, Nat.zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, ↓reduceIte, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
        show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
        LinearMap.neg_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_neg, map_mul,
        interiorContraction_mul, hcontr, deRhamParity_ι,
        show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
        show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
        show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
        show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
        neg_zero, map_zero, map_one]
  have hdecomp : ∀ x ∈ ⋀[Frac4 L]^3 (KaehlerDifferential L (Frac4 L)),
      x = ∑ j : Fin 4, hatCoeffF L j x • ((-1 : ℤ) ^ j.1 • dxHatF L j) := by
    intro x hx
    have hspan_eq : ∀ y : DeRhamAlg L (Frac4 L),
        (∃ c : Fin 4 → Frac4 L, y = ∑ j : Fin 4, c j • ((-1 : ℤ) ^ j.1 • dxHatF L j)) →
        y = ∑ j : Fin 4, hatCoeffF L j y • ((-1 : ℤ) ^ j.1 • dxHatF L j) := by
      rintro y ⟨c, rfl⟩
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [map_sum, Finset.sum_eq_single j]
      · simp only [map_smul, hhat_eval j j, ↓reduceIte, smul_eq_mul, mul_one]
      · intro k _ hkj; simp only [map_smul, hhat_eval j k, Ne.symm hkj, ↓reduceIte, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    apply hspan_eq
    refine exteriorPower_basis_add_induction (fracBasis L) 3
      (fun t => ∃ c : Fin 4 → Frac4 L, t = ∑ j : Fin 4, c j • ((-1 : ℤ) ^ j.1 • dxHatF L j))
      ⟨0, by simp⟩
      (fun u v ⟨cu, hu⟩ ⟨cv, hv⟩ => ⟨cu + cv, by rw [hu, hv, ← Finset.sum_add_distrib]; simp [add_smul]⟩)
      (fun a idx => ?_) hx
    have hι3 : ExteriorAlgebra.ιMulti (Frac4 L) 3 (fracBasis L ∘ idx) =
        ExteriorAlgebra.ι (Frac4 L) (fracBasis L (idx 0)) *
          ExteriorAlgebra.ι (Frac4 L) (fracBasis L (idx 1)) *
          ExteriorAlgebra.ι (Frac4 L) (fracBasis L (idx 2)) := by
      simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        ← mul_assoc]
    obtain ⟨c, hc⟩ := triple_in_span_dxHatF L (idx 0) (idx 1) (idx 2)
    refine ⟨fun j => a * c j, ?_⟩
    rw [hι3, hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [mul_smul]
  have hD_frac : ∀ b : Frac4 L,
      KaehlerDifferential.D L (Frac4 L) b = ∑ i : Fin 4, spatialPartial L i b • fracBasis L i := fun b => by
    conv_lhs => rw [← (fracBasis L).sum_repr (KaehlerDifferential.D L (Frac4 L) b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((fracBasis L).coord i (KaehlerDifferential.D L (Frac4 L) b)) • fracBasis L i = _
    rw [fracBasis_coord_D]
  have hterm : ∀ j : Fin 4,
      let V := hatCoeffF L j η.1
      let dz := (-1 : ℤ) ^ j.1 • dxHatF L j
      topCoeffF L (deRhamTotalDiff L (Frac4 L) (V • dz) +
        (3 : L)⁻¹ • (((ιFrac L H)⁻¹ • ExteriorAlgebra.ι (Frac4 L)
          (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * (V • dz))) =
      spatialPartial L j V +
        (3 : L)⁻¹ • ((ιFrac L H)⁻¹ * ιFrac L (MvPolynomial.pderiv j H)) * V := fun j => by
    dsimp only
    have hdz0 : deRhamTotalDiff L (Frac4 L) ((-1 : ℤ) ^ j.1 • dxHatF L j) = 0 := by
      rw [map_zsmul, deRhamTotalDiff_dxHatF, smul_zero]
    have hd_part : deRhamTotalDiff L (Frac4 L) (hatCoeffF L j η.1 • ((-1 : ℤ) ^ j.1 • dxHatF L j)) =
        spatialPartial L j (hatCoeffF L j η.1) • omega4F L := by
      rw [Algebra.smul_def, deRhamTotalDiff_mul, hdz0, mul_zero, add_zero,
        deRhamTotalDiff_algebraMap, hD_frac, map_sum, Finset.sum_mul, Finset.sum_eq_single j]
      · simp only [map_smul, smul_mul_assoc, ι_fracBasis_mul_dxHatF, ↓reduceIte]
      · intro i _ hij
        simp only [map_smul, smul_mul_assoc, ι_fracBasis_mul_dxHatF, hij, ↓reduceIte, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hw_part : ((ιFrac L H)⁻¹ • ExteriorAlgebra.ι (Frac4 L)
          (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) *
          (hatCoeffF L j η.1 • ((-1 : ℤ) ^ j.1 • dxHatF L j)) =
        (((ιFrac L H)⁻¹ * ιFrac L (MvPolynomial.pderiv j H)) * hatCoeffF L j η.1) • omega4F L := by
      rw [hD_frac, map_sum, Finset.smul_sum, Finset.sum_mul, Finset.sum_eq_single j]
      · rw [map_smul, spatialPartial_algebraMap, smul_smul, smul_mul_assoc,
          mul_smul_comm (hatCoeffF L j η.1), ι_fracBasis_mul_dxHatF]
        simp only [↓reduceIte, smul_smul]
      · intro i _ hij
        rw [map_smul, smul_smul, smul_mul_assoc, mul_smul_comm (hatCoeffF L j η.1),
          ι_fracBasis_mul_dxHatF]
        simp only [hij, ↓reduceIte, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    rw [hd_part, hw_part, map_add, ← algebraMap_smul (Frac4 L) (3 : L)⁻¹, map_smul, map_smul,
      map_smul, topCoeffF_omega4F]
    simp only [smul_eq_mul, mul_one, smul_mul_assoc, ← Algebra.smul_def]
  have hη_eq := hdecomp η.1 η.2
  change topCoeffF L (deRhamTotalDiff L (Frac4 L) η.1 +
      (3 : L)⁻¹ • (((↑(IsUnit.mk0 (ιFrac L H) hH0).unit⁻¹ : Frac4 L) •
        ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * η.1)) = _
  have hinv_eq : (↑(IsUnit.mk0 (ιFrac L H) hH0).unit⁻¹ : Frac4 L) = (ιFrac L H)⁻¹ :=
    inv_eq_of_mul_eq_one_right (IsUnit.mk0 (ιFrac L H) hH0).unit.mul_inv |> Eq.symm
  rw [hinv_eq]
  conv_lhs => rw [hη_eq]
  rw [map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
  exact Finset.sum_congr rfl fun j _ => hterm j

/-- Wedge multiplication by `κ_F = (1/6) (H⁻¹ dH)` on `DeRhamAlg L (Frac4 L)`. -/
def kappaF (H : MvPolynomial (Fin 4) L) (α : DeRhamAlg L (Frac4 L)) : DeRhamAlg L (Frac4 L) :=
  (6 : L)⁻¹ • ((ιFrac L H)⁻¹ •
    ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * α

omit [CharZero L] in
lemma kappaF_mem_exteriorPower (H : MvPolynomial (Fin 4) L) {p : ℕ}
    (α : deRhamModule L (Frac4 L) p) :
    kappaF H α.1 ∈ ⋀[Frac4 L]^(p + 1) (KaehlerDifferential L (Frac4 L)) := by
  have h1 : (6 : L)⁻¹ • ((ιFrac L H)⁻¹ •
      ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) ∈
      ⋀[Frac4 L]^1 (KaehlerDifferential L (Frac4 L)) := by
    rw [← algebraMap_smul (Frac4 L) (6 : L)⁻¹]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (by simp))
  have hmul := (deRhamWedge L (Frac4 L) 1 p ⟨_, h1⟩ α).2
  rw [deRhamWedge_coe, Nat.add_comm 1 p] at hmul
  exact hmul

omit [CharZero L] in
/-- Anticommutation of `κ_F` with the twisted differential `∇_{1/3}` on `DeRhamAlg L (Frac4 L)`. -/
lemma twistedDiff_kappaF_total {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (α : DeRhamAlg L (Frac4 L)) :
    (deRhamTotalDiff L (Frac4 L) (kappaF H α) +
      (3 : L)⁻¹ • (((ιFrac L H)⁻¹ •
        ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * kappaF H α)) =
    -(kappaF H (deRhamTotalDiff L (Frac4 L) α +
      (3 : L)⁻¹ • (((ιFrac L H)⁻¹ •
        ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * α))) := by
  have hH0 : ιFrac L H ≠ 0 := fun h0 =>
    hH_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L) (h0.trans (map_zero _).symm))
  let dH := ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))
  have hdH_sq : dH * dH = 0 := ExteriorAlgebra.ι_sq_zero _
  have hd_invH : deRhamTotalDiff L (Frac4 L) (algebraMap (Frac4 L) (DeRhamAlg L (Frac4 L)) (ιFrac L H)⁻¹) =
      -((ιFrac L H)⁻¹ ^ 2) • dH := by
    rw [deRhamTotalDiff_algebraMap]
    have hD1 := congrArg (KaehlerDifferential.D L (Frac4 L)) (mul_inv_cancel₀ hH0)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at hD1
    have hD2 : ιFrac L H • KaehlerDifferential.D L (Frac4 L) (ιFrac L H)⁻¹ =
        -((ιFrac L H)⁻¹ • KaehlerDifferential.D L (Frac4 L) (ιFrac L H)) := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [add_comm] using hD1
    have hD3 := congrArg ((ιFrac L H)⁻¹ • ·) hD2
    simp only [smul_smul, inv_mul_cancel₀ hH0, one_smul, smul_neg, ← sq] at hD3
    rw [hD3, map_neg, map_smul, ← neg_smul]
  have hd_invHdH : deRhamTotalDiff L (Frac4 L) ((ιFrac L H)⁻¹ • dH) = 0 := by
    rw [Algebra.smul_def, deRhamTotalDiff_mul, hd_invH,
      show deRhamTotalDiff L (Frac4 L) dH = 0 from deRhamTotalDiff_ι_D L (Frac4 L) (ιFrac L H),
      mul_zero, add_zero, smul_mul_assoc, hdH_sq, smul_zero]
  have hp_invHdH : deRhamParity L (Frac4 L) ((ιFrac L H)⁻¹ • dH) = -((ιFrac L H)⁻¹ • dH) := by
    rw [map_smul, deRhamParity_ι, smul_neg]
  change deRhamTotalDiff L (Frac4 L) ((6 : L)⁻¹ • ((ιFrac L H)⁻¹ • dH) * α) +
      (3 : L)⁻¹ • (((ιFrac L H)⁻¹ • dH) * ((6 : L)⁻¹ • ((ιFrac L H)⁻¹ • dH) * α)) =
    -((6 : L)⁻¹ • ((ιFrac L H)⁻¹ • dH) *
      (deRhamTotalDiff L (Frac4 L) α + (3 : L)⁻¹ • (((ιFrac L H)⁻¹ • dH) * α)))
  have hsq1 : ((ιFrac L H)⁻¹ • dH) * (((ιFrac L H)⁻¹ • dH) * α) = 0 := by
    rw [← mul_assoc, smul_mul_assoc, mul_smul_comm, hdH_sq, smul_zero, smul_zero, zero_mul]
  rw [smul_mul_assoc, map_smul, deRhamTotalDiff_mul, hd_invHdH, zero_mul, zero_add,
    hp_invHdH, neg_mul, smul_neg,
    smul_mul_assoc, mul_smul_comm, hsq1, smul_zero, smul_zero, add_zero,
    mul_add, mul_smul_comm, smul_mul_assoc (6 : L)⁻¹, smul_mul_assoc (6 : L)⁻¹, hsq1,
    smul_zero, smul_zero, add_zero, smul_mul_assoc]

/-- If a 3-form `α ∈ Ω³(Frac4 L)` is twisted-exact (`α = ∇_{1/3} β`), then
`H² · topCoeffF (κ_F ∧ α)` lies in `FptSymbols.twistedDivRange H`. -/
theorem topCoeffF_kappaF_mem_twistedDivRange_of_twistedExact
    {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (α : deRhamModule L (Frac4 L) 3) (β : deRhamModule L (Frac4 L) 2)
    (hα : α = twistedDiff (hu := IsUnit.mk0 (ιFrac L H) (fun h0 =>
      hH_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L)
        (h0.trans (map_zero _).symm)))) 2 β) :
    (ιFrac L H) ^ 2 * topCoeffF L (kappaF H α.1) ∈ twistedDivRange H := by
  have hH0 : ιFrac L H ≠ 0 := fun h0 =>
    hH_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L) (h0.trans (map_zero _).symm))
  have hinv_eq : (↑(IsUnit.mk0 (ιFrac L H) hH0).unit⁻¹ : Frac4 L) = (ιFrac L H)⁻¹ :=
    inv_eq_of_mul_eq_one_right (IsUnit.mk0 (ιFrac L H) hH0).unit.mul_inv |> Eq.symm
  let η : deRhamModule L (Frac4 L) 3 :=
    ⟨-(kappaF H β.1), Submodule.neg_mem _ (kappaF_mem_exteriorPower H β)⟩
  have hκα : kappaF H α.1 = (twistedDiff (hu := IsUnit.mk0 (ιFrac L H) hH0) 3 η).1 := by
    have hanti := twistedDiff_kappaF_total hH_ne β.1
    rw [hα]
    change kappaF H (deRhamTotalDiff L (Frac4 L) β.1 +
        (3 : L)⁻¹ • (((↑(IsUnit.mk0 (ιFrac L H) hH0).unit⁻¹ : Frac4 L) •
          ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * β.1)) =
      deRhamTotalDiff L (Frac4 L) (-(kappaF H β.1)) +
        (3 : L)⁻¹ • (((↑(IsUnit.mk0 (ιFrac L H) hH0).unit⁻¹ : Frac4 L) •
          ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * (-(kappaF H β.1)))
    rw [hinv_eq, map_neg, mul_neg, smul_neg, ← neg_add, hanti, neg_neg]
  let W : Fin 4 → Frac4 L := fun i => (ιFrac L H) ^ 2 * hatCoeffF L i η.1
  refine ⟨W, ?_⟩
  change twistedDiv H W = (ιFrac L H) ^ 2 * topCoeffF L (kappaF H α.1)
  rw [hκα, topCoeffF_twistedDiff_three hH_ne η, Finset.mul_sum]
  unfold twistedDiv
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [W]
  rw [(spatialPartial L i).leibniz, Derivation.leibniz_pow, spatialPartial_algebraMap]
  simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def]
  have h3 : (3 : Frac4 L) ≠ 0 := by norm_num
  have hcast3 : (algebraMap L (Frac4 L)) (3 : L)⁻¹ = (3 : Frac4 L)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  rw [hcast3]
  field_simp [hH0, h3]
  ring

/-- Deck-projection descent on `CubicExt h` for any unit `h` in any `L`-algebra `A`:
if `u • ofBase(α) = d η` in `Ω^{p+1}(CubicExt h)`, then `α` is twisted-exact over `A`. -/
theorem exists_twisted_primitive_of_cubicExt_exact_gen
    {A : Type u} [CommRing A] [Algebra L A] {h : A} (hu : IsUnit h)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ)
    (α : deRhamModule L A (p + 1))
    (η : deRhamModule L (CubicExt h) p)
    (hη : CubicExt.uElem (h := h) •
        deRhamMap (CubicExt.ofBase (K := L) (h := h)) (p + 1) α =
      deRhamDiff L (CubicExt h) p η) :
    ∃ β : deRhamModule L A p, α = twistedDiff (K := L) hu p β := by
  let B := CubicExt h
  let deckAlg : B →ₐ[L] B := (CubicExt.deckAut (K := L) (h := h) ζ (zeta_cube hζ)).toAlgHom
  let dp : deRhamModule L B p →ₗ[L] deRhamModule L B p := deRhamMap deckAlg p
  let dp1 : deRhamModule L B (p + 1) →ₗ[L] deRhamModule L B (p + 1) := deRhamMap deckAlg (p + 1)
  have hd_cube : ∀ x : deRhamModule L B p, dp (dp (dp x)) = x := fun x =>
    Subtype.ext (deckDeRhamAlg_cube (K := L) (h := h) ζ hζ x.1)
  have hd_comm : ∀ x : deRhamModule L B p,
      deRhamDiff L B p (dp x) = dp1 (deRhamDiff L B p x) := fun x =>
    (deRhamMap_diff deckAlg p x).symm
  let ηζ : deRhamModule L B p :=
    (3 : L)⁻¹ • (η + (ζ ^ 2) • dp η + ζ • dp (dp η))
  have hηζ_eq : dp ηζ = ζ • ηζ := by
    dsimp only [ηζ]
    rw [LinearMap.map_smul, LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul,
      LinearMap.map_smul, hd_cube, smul_comm ζ (3 : L)⁻¹]
    congr 1
    rw [smul_add, smul_add, smul_smul, smul_smul,
      show ζ * ζ ^ 2 = 1 by rw [← pow_succ', zeta_cube hζ], one_smul, ← sq]
    abel
  have hηζ_eig : (ηζ : (deRhamComplex L B).obj (Int.ofNat p)) ∈
      eigenSubmodule (deRhamComplex L B) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) :=
    (mem_eigenSubmodule_iff (deRhamComplex L B) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) ηζ).mpr
      hηζ_eq
  let z : deRhamModule L B (p + 1) :=
    CubicExt.uElem (h := h) •
      deRhamMap (CubicExt.ofBase (K := L) (h := h)) (p + 1) α
  have hz_eig : dp1 z = ζ • z := by
    apply Subtype.ext
    have hfix : deRhamAlgMap deckAlg
        (deRhamMap (CubicExt.ofBase (K := L) (h := h)) (p + 1) α).1 =
        (deRhamMap (CubicExt.ofBase (K := L) (h := h)) (p + 1) α).1 := by
      change ((deRhamAlgMap deckAlg).comp
        (deRhamAlgMap (CubicExt.ofBase (K := L) (h := h)))) α.1 = _
      rw [← deRhamAlgMap_comp, CubicExt.deckAut_comp_ofBase]
      rfl
    change deRhamAlgMap deckAlg (CubicExt.uElem (h := h) •
        (deRhamMap (CubicExt.ofBase (K := L) (h := h)) (p + 1) α).1) =
      ζ • (CubicExt.uElem (h := h) •
        (deRhamMap (CubicExt.ofBase (K := L) (h := h)) (p + 1) α).1)
    rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def,
      show deckAlg (CubicExt.uElem (h := h)) = ζ • CubicExt.uElem (h := h) from
        CubicExt.deckAut_uElem _ _,
      hfix, smul_assoc, ← Algebra.smul_def]
  have hdη : deRhamDiff L B p η = z := hη.symm
  have hdηζ : deRhamDiff L B p ηζ = z := by
    dsimp only [ηζ]
    rw [LinearMap.map_smul, LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul,
      LinearMap.map_smul, hd_comm, hd_comm, hd_comm, hdη, hz_eig, LinearMap.map_smul, hz_eig,
      smul_smul, smul_smul, smul_smul,
      show ζ ^ 2 * ζ = 1 by rw [← pow_succ, zeta_cube hζ],
      show ζ * ζ * ζ = 1 by rw [← sq, ← pow_succ, zeta_cube hζ], one_smul]
    have h3 : (3 : L) ≠ 0 := by norm_num
    have hsum : z + z + z = (3 : L) • z := by
      have h31 : (3 : L) = 1 + 1 + 1 := by norm_num
      rw [h31, add_smul, add_smul, one_smul]
    rw [hsum, smul_smul, inv_mul_cancel₀ h3, one_smul]
  let β : deRhamModule L A p := (etale_twisted_equiv (K := L) hu ζ hζ p).symm ⟨ηζ, hηζ_eig⟩
  refine ⟨β, ?_⟩
  apply (etale_twisted_equiv (K := L) hu ζ hζ (p + 1)).injective
  have hcomm := LinearMap.congr_fun ((etaleTwistedChainMap (K := L) hu ζ hζ).comm (Int.ofNat p)) β
  have hβ_apply : (etale_twisted_equiv (K := L) hu ζ hζ p) β = ⟨ηζ, hηζ_eig⟩ :=
    (etale_twisted_equiv (K := L) hu ζ hζ p).apply_symm_apply ⟨ηζ, hηζ_eig⟩
  apply Subtype.ext
  have hcomm_val : deRhamDiff L B p ((etale_twisted_equiv (K := L) hu ζ hζ p) β).1 =
      ((etale_twisted_equiv (K := L) hu ζ hζ (p + 1)) (twistedDiff (K := L) hu p β)).1 :=
    congrArg Subtype.val hcomm
  rw [hβ_apply] at hcomm_val
  exact hdηζ.symm.trans hcomm_val

/-- Deck-projection descent on `CubicExt (ι_F H)`: if `u • ofBase(α) = d η` for a 2-form `η`
over `CubicExt (ι_F H)`, then `α` is twisted-exact over `Frac4 L`. -/
theorem exists_twisted_primitive_of_cubicExt_exact
    {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (α : deRhamModule L (Frac4 L) 3)
    (η : deRhamModule L (CubicExt (ιFrac L H)) 2)
    (hη : CubicExt.uElem (h := ιFrac L H) •
        deRhamMap (CubicExt.ofBase (K := L) (h := ιFrac L H)) 3 α =
      deRhamDiff L (CubicExt (ιFrac L H)) 2 η) :
    ∃ β : deRhamModule L (Frac4 L) 2,
      α = twistedDiff (hu := IsUnit.mk0 (ιFrac L H) (fun h0 =>
        hH_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L)
          (h0.trans (map_zero _).symm)))) 2 β :=
  exists_twisted_primitive_of_cubicExt_exact_gen
    (IsUnit.mk0 (ιFrac L H) (fun h0 =>
      hH_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L)
        (h0.trans (map_zero _).symm))))
    ζ hζ 2 α η hη

/-- **Main Vanishing Theorem over `Frac(L[x₀, x₁, x₂, x₃])`:**
If `u • ofBase(α) = d η` in `Ω³(CubicExt (ι_F H))`, then
`H² · topCoeffF (κ_F ∧ α) ∈ FptSymbols.twistedDivRange H`. -/
theorem topCoeffF_kappaF_mem_twistedDivRange_of_cubicExt_exact
    {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (α : deRhamModule L (Frac4 L) 3)
    (η : deRhamModule L (CubicExt (ιFrac L H)) 2)
    (hη : CubicExt.uElem (h := ιFrac L H) •
        deRhamMap (CubicExt.ofBase (K := L) (h := ιFrac L H)) 3 α =
      deRhamDiff L (CubicExt (ιFrac L H)) 2 η) :
    (ιFrac L H) ^ 2 * topCoeffF L (kappaF H α.1) ∈ twistedDivRange H := by
  obtain ⟨β, hβ⟩ := exists_twisted_primitive_of_cubicExt_exact hH_ne ζ hζ α η hη
  exact topCoeffF_kappaF_mem_twistedDivRange_of_twistedExact hH_ne α β hβ

end TwistedDivergence

end FptNonemptyFrac

end
