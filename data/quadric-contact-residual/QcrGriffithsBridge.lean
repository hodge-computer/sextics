import Proposal.QcrMonomials
import Proposal.QcrSymbols
import Proposal.QcrJacobianFrame
import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex
import HodgeComputer.Constructions.CechDeRham.Support
import HodgeComputer.Constructions.CechDeRham.CechHodge

/-!
# Ordinary Griffiths symbols in the paired-exchange sector

The polynomial reduction applies at every pole order over the generic coefficient field.
The finite frame is equivalent to the span of all homogeneous paired-exchange symbols.
The localization support lemmas use actual rational divergence and principal localizations.

The `Euler` namespace constructs contraction on the exterior algebra of Kähler differentials,
the horizontal invariant subcomplex of the localized six-variable cone, its Euler volume,
and factorial-normalized homogeneous pole forms with the exact rational coefficient map.
The contraction construction is adapted from `FptCyclicHomotopy`; the polynomial Euler
calculation follows the pattern in `FptGriffithsSurj`.

The canonical Griffiths map descends through every defining pole relation by an explicit
basic four-form primitive. The canonical coefficient map descends to actual fifth Euler
cohomology because every basic four-form decomposes into six coordinate primitives.
The resulting comparison triangle agrees exactly with `QcrSymbols.rationalRealize` on the
168-dimensional orbit frame, with factorial normalization occurring exactly once.

The basic complex is functorial under compatible algebra maps. Its canonical localization
maps factor the rational comparison, which kills the regular contribution. Thus an actual
support condition on a nonzero homogeneous pole class forces the rational frame kernel
to be nonzero. A residue interface specializes directly to canonical Čech-de Rham groups,
pullback, and the forget-support map.

`Symmetry` constructs the noncommutative order-64 group, its six involutions, its character,
and its signed coordinate action preserving the generic equation. The action lifts to the
localization, the actual Euler complex, and its cohomology. The character projector is
idempotent, its range `eulerH5Chi` is proved to coincide with `homogeneousPoleSector`, and the
168-dimensional frame `griffithsFrame` surjects onto `eulerH5Chi`. Combining this with the
localized support factorization yields `genericFrameKernel_ne_bot_of_supported_H5` and the
`H^4_{dR}(X_K)[χ]` residue bridge `genericFrameKernel_ne_bot_of_H4_supported`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open MvPolynomial QcrMonomials QcrSymbols QcrJacobianFrame
open QcrJacobianFrame.Sector

namespace QcrGriffithsBridge

/-- Integral parameters mapped to the generic complex coefficient field. -/
def integralToGeneric : MvPolynomial (Fin 40) ℤ →+* GenericField :=
  (algebraMap ParamPoly GenericField).comp (map (Int.castRingHom ℂ))

/-- The integral universal equation becomes the fixed generic equation. -/
theorem integral_equation_eq_genericF : equation integralToGeneric = genericF := by
  rw [equation, integralToGeneric, ← map_map, universal_map]
  rfl

/-- Every character-sector frame determinant is nonzero over the generic field. -/
theorem generic_frame_unit (n : ℕ) : IsUnit (integralToGeneric (frameDet ℤ n)) := by
  apply isUnit_iff_ne_zero.mpr
  have hd : frameDet ℂ n ≠ 0 := by
    intro h
    exact fermat_frameDet_ne_zero n (by rw [h, map_zero])
  change algebraMap ParamPoly GenericField (map (Int.castRingHom ℂ) (frameDet ℤ n)) ≠ 0
  rw [frameDet_map]
  exact fun h ↦ hd (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))

/-- In degree at least 24 there is no standard monomial in the odd sector. -/
theorem no_standard_of_ge_twentyfour {n : ℕ} (hn : 24 ≤ n) (e : Index n) :
    ¬ Standard e := by
  intro h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have hd := e.property.1
  have hp := e.property.2.1
  change totalDeg (tuple e) = n at hd
  change yParity (tuple e) = 1 at hp
  unfold totalDeg at hd
  unfold yParity at hp
  omega

/-- The finite frame spans every homogeneous paired-exchange symbol, at every pole order.
The induction uses the arbitrary-degree frame determinant, rather than a socle bound
assumed for the generic Jacobian ring. -/
theorem generic_reductions (k : ℕ) : Reduces integralToGeneric k (6 * k) := by
  have hlow := reductions integralToGeneric (generic_frame_unit 6) (generic_frame_unit 12)
    (generic_frame_unit 18) (generic_frame_unit 24)
  induction k with
  | zero =>
    intro P hP _ _
    rw [degree_zero_vanish P hP, symbol_zero]
    exact (LinearMap.range (vectorRealize (equation integralToGeneric))).zero_mem
  | succ k ih =>
    by_cases hk : k < 3
    · interval_cases k
      · exact hlow.1
      · exact hlow.2.1
      · exact hlow.2.2.1
    · have hn : 24 ≤ 6 * k + 6 := by omega
      have hstep := reduce_step integralToGeneric k (6 * k)
        (generic_frame_unit (6 * k + 6)) (fun e hs ↦
          (no_standard_of_ge_twentyfour hn e hs).elim) ih
      simpa only [Nat.mul_succ] using hstep

/-- Explicit frame coordinates for every homogeneous character-sector polynomial. -/
theorem exists_generic_symbol_coordinates (k : ℕ) (P : GenericSpatialPoly)
    (hP : HG P (grade (6 * k) 1))
    (hP0 : rename perm0 P = P) (hP1 : rename perm1 P = P) :
    ∃ v : Label → GenericField, vectorRealize genericF v = symbol GenericField genericF k P := by
  have h := generic_reductions k P hP hP0 hP1
  rwa [integral_equation_eq_genericF] at h

/-- The span of all homogeneous paired-exchange symbols, with no pole-order bound. -/
def chiSymbols : Submodule GenericField (Symbols GenericField genericF) :=
  Submodule.span GenericField {x | ∃ (k : ℕ) (P : GenericSpatialPoly),
    HG P (grade (6 * k) 1) ∧ rename perm0 P = P ∧ rename perm1 P = P ∧
      symbol GenericField genericF k P = x}

/-- Every homogeneous character-sector symbol belongs to `chiSymbols`. -/
theorem symbol_mem_chiSymbols (k : ℕ) (P : GenericSpatialPoly)
    (hP : HG P (grade (6 * k) 1))
    (hP0 : rename perm0 P = P) (hP1 : rename perm1 P = P) :
    symbol GenericField genericF k P ∈ chiSymbols :=
  Submodule.subset_span ⟨k, P, hP, hP0, hP1, rfl⟩

/-- Each of the 168 frame symbols lies in the unrestricted homogeneous sector. -/
theorem basisSymbol_mem_chiSymbols (s : Label) : basisSymbol genericF s ∈ chiSymbols := by
  apply symbol_mem_chiSymbols
  · have h := orbit_homogeneous GenericField (labelTuple s) (labelTuple_pairedEven s)
    rw [weight_character _ 1 (labelTuple_odd s) (labelTuple_pairedEven s),
      labelTuple_deg s] at h
    exact h
  · exact rename_orbitPoly perm0 _ (orbit_image_perm0 _)
  · exact rename_orbitPoly perm1 _ (orbit_image_perm1 _)

/-- The finite frame spans precisely the unrestricted homogeneous symbol sector. -/
theorem range_vectorRealize_eq_chiSymbols : LinearMap.range (vectorRealize genericF) =
    chiSymbols := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [vectorRealize_apply]
    exact chiSymbols.sum_mem fun s _ ↦ chiSymbols.smul_mem _ (basisSymbol_mem_chiSymbols s)
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, P, hP, hP0, hP1, rfl⟩
    exact exists_generic_symbol_coordinates k P hP hP0 hP1

/-- The canonical frame map onto the entire homogeneous symbol sector. -/
def vectorRealizeChi : (Label → GenericField) →ₗ[GenericField] chiSymbols :=
  (vectorRealize genericF).codRestrict chiSymbols fun v ↦ by
    rw [← range_vectorRealize_eq_chiSymbols]
    exact ⟨v, rfl⟩

theorem vectorRealizeChi_surjective : Function.Surjective vectorRealizeChi := by
  rintro ⟨x, hx⟩
  rw [← range_vectorRealize_eq_chiSymbols] at hx
  obtain ⟨v, hv⟩ := hx
  exact ⟨v, Subtype.ext hv⟩

/-- Coordinates in the homogeneous symbol sector are unique. -/
def frameSymbolEquiv : (Label → GenericField) ≃ₗ[GenericField] chiSymbols :=
  LinearEquiv.ofBijective vectorRealizeChi
    ⟨fun _ _ h ↦ generic_vectorRealize_injective (congrArg Subtype.val h),
      vectorRealizeChi_surjective⟩

/-- Canonical inclusion of the principal localization into the rational function field. -/
def awayToRat (G : GenericSpatialPoly) (hG : G ≠ 0) :
    Localization.Away G →ₐ[GenericField] GenericSpatialRat :=
  IsLocalization.Away.liftAlgHom G
    (f := IsScalarTower.toAlgHom GenericField GenericSpatialPoly GenericSpatialRat)
    (isUnit_iff_ne_zero.mpr fun h ↦
      hG (IsFractionRing.injective _ _ (h.trans (map_zero _).symm)))

@[simp] theorem awayToRat_algebraMap (G : GenericSpatialPoly) (hG : G ≠ 0)
    (P : GenericSpatialPoly) :
    awayToRat G hG (algebraMap GenericSpatialPoly (Localization.Away G) P) =
      algebraMap GenericSpatialPoly GenericSpatialRat P :=
  by simp [awayToRat]

/-- Fractions with denominators a power of an admissible `G` are regular along `F`. -/
theorem fraction_mem_regular (G : GenericSpatialPoly) (hG : G ≠ 0)
    (hFG : ¬ genericF ∣ G) (P : GenericSpatialPoly) (n : ℕ) :
    algebraMap GenericSpatialPoly GenericSpatialRat P /
      algebraMap GenericSpatialPoly GenericSpatialRat G ^ n ∈ regularSubmodule genericF := by
  apply (mem_regularSubmodule_iff _ _).mpr
  exact ⟨P, G ^ n, pow_ne_zero n hG,
    (genericF_irreducible.isRelPrime_iff_not_dvd.mpr hFG).pow_right, by rw [map_pow]⟩

/-- Every element of `S[1/G]` is regular along the generic hypersurface when `F ∤ G`. -/
theorem awayToRat_mem_regular (G : GenericSpatialPoly) (hG : G ≠ 0)
    (hFG : ¬ genericF ∣ G) (r : Localization.Away G) :
    awayToRat G hG r ∈ regularSubmodule genericF := by
  obtain ⟨⟨P, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers G) r
  obtain ⟨n, hn⟩ := t.property
  have he := congrArg (awayToRat G hG) ht
  simp only [map_mul, awayToRat_algebraMap] at he
  have ht0 : algebraMap GenericSpatialPoly GenericSpatialRat (t : GenericSpatialPoly) ≠ 0 := by
    rw [← hn, map_pow]
    exact pow_ne_zero n (fun h ↦ hG (IsFractionRing.injective _ _
      (h.trans (map_zero _).symm)))
  rw [← eq_div_iff ht0] at he
  rw [he, ← hn, map_pow]
  exact fraction_mem_regular G hG hFG P n

/-- A nonzero homogeneous-sector symbol with zero rational realization produces a
nonzero vector in the actual generic frame kernel. -/
theorem genericFrameKernel_ne_bot_of_symbol (x : chiSymbols) (hx : x ≠ 0)
    (hzero : rationalRealize genericF genericF_ne_zero x = 0) : genericFrameKernel ≠ ⊥ := by
  obtain ⟨v, hv⟩ := vectorRealizeChi_surjective x
  have hv0 : v ≠ 0 := by
    intro h
    apply hx
    rw [← hv, h, map_zero]
  have hvK : v ∈ genericFrameKernel := by
    change rationalRealize genericF genericF_ne_zero (vectorRealize genericF v) = 0
    rw [show vectorRealize genericF v = x.val from congrArg Subtype.val hv]
    exact hzero
  intro hK
  have hvbot : v ∈ (⊥ : Submodule GenericField (Label → GenericField)) := hK ▸ hvK
  exact hv0 (by simpa only [Submodule.mem_bot] using hvbot)

/-- The localization-to-rational step for a supported homogeneous-sector symbol.
The primitive is an actual vector of elements of `S[1/(FG)]`, and the regular remainder
is an actual element of `S[1/G]`. -/
theorem genericFrameKernel_ne_bot_of_localized_symbol
    (x : chiSymbols) (hx : x ≠ 0) (a : Poles GenericField)
    (ha : (relations GenericField genericF).mkQ a = x.val)
    (G : GenericSpatialPoly) (hG : G ≠ 0) (hFG : ¬ genericF ∣ G)
    (W : Fin 6 → Localization.Away (genericF * G)) (r : Localization.Away G)
    (hlocal : rawRationalRealize genericF a =
      QcrSymbols.div (fun i ↦ awayToRat (genericF * G)
        (mul_ne_zero genericF_ne_zero hG) (W i)) + awayToRat G hG r) :
    genericFrameKernel ≠ ⊥ := by
  have hmem : rawRationalRealize genericF a ∈
      divRange GenericField ⊔ regularSubmodule genericF := by
    have hd : QcrSymbols.div (fun i ↦ awayToRat (genericF * G)
        (mul_ne_zero genericF_ne_zero hG) (W i)) ∈ divRange GenericField :=
      ⟨fun i ↦ awayToRat (genericF * G) (mul_ne_zero genericF_ne_zero hG) (W i), rfl⟩
    have hr := awayToRat_mem_regular G hG hFG r
    exact hlocal.symm ▸ (divRange GenericField ⊔ regularSubmodule genericF).add_mem
      ((show divRange GenericField ≤ divRange GenericField ⊔ regularSubmodule genericF from
        le_sup_left) hd)
      ((show regularSubmodule genericF ≤ divRange GenericField ⊔ regularSubmodule genericF from
        le_sup_right) hr)
  have hz : rationalRealize genericF genericF_ne_zero
      ((relations GenericField genericF).mkQ a) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem
  apply genericFrameKernel_ne_bot_of_symbol x hx
  exact (congrArg (rationalRealize genericF genericF_ne_zero) ha).symm.trans hz

/-! The exterior-algebra contraction construction is adapted from the independent
`InteriorContraction` section of `FptCyclicHomotopy`. It uses only the stable super-dual
algebra in `CechDeRham.Core`. No cyclic-cover construction enters here. -/

namespace Euler

universe u v

open HodgeComputer.CechDeRham

section InteriorContraction

variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]

/-- Ring hom `a ↦ (a, 0)` from `A` into `DeRhamSuperDual K A`. -/
private def superDualMap0 : A →+* DeRhamSuperDual K A where
  toFun a := ⟨algebraMap A (DeRhamAlg K A) a, 0⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

@[simp] private lemma superDualMap0_fst (a : A) :
    (superDualMap0 (K := K) a).fst = algebraMap A (DeRhamAlg K A) a := rfl

@[simp] private lemma superDualMap0_snd (a : A) :
    (superDualMap0 (K := K) a).snd = 0 := rfl

/-- `A`-algebra structure via `a ↦ (a, 0)`, used for interior contraction. -/
@[instance_reducible]
private def superDualAlgA0 : Algebra A (DeRhamSuperDual K A) :=
  (superDualMap0 (K := K)).toAlgebra' fun a u => by
    ext
    · exact Algebra.commutes a u.fst
    · simp only [DeRhamSuperDual.mul_snd, superDualMap0_fst, superDualMap0_snd,
        zero_mul, zero_add, mul_zero, add_zero, AlgHom.commutes]
      exact Algebra.commutes a u.snd

section SuperDualContraction

attribute [local instance] superDualAlgA0

/-- Lift a cotangent functional to the super-dual exterior algebra. -/
private def contractionLift (φ : KaehlerDifferential K A →ₗ[A] A) :
    DeRhamAlg K A →ₐ[A] DeRhamSuperDual K A := by
  let ψ : KaehlerDifferential K A →ₗ[A] DeRhamSuperDual K A :=
    { toFun := fun ω => ⟨ExteriorAlgebra.ι A ω, algebraMap A (DeRhamAlg K A) (φ ω)⟩
      map_add' := fun x y => by ext <;> simp [map_add]
      map_smul' := fun a x => by
        ext
        · change ExteriorAlgebra.ι A (a • x) =
            (superDualMap0 (K := K) a).fst * ExteriorAlgebra.ι A x
          rw [superDualMap0_fst, map_smul, Algebra.smul_def]
        · change algebraMap A (DeRhamAlg K A) (φ (a • x)) =
            (superDualMap0 (K := K) a).snd * ExteriorAlgebra.ι A x +
              deRhamParity K A (superDualMap0 (K := K) a).fst *
                algebraMap A (DeRhamAlg K A) (φ x)
          rw [superDualMap0_snd, superDualMap0_fst, map_smul, smul_eq_mul, map_mul,
              zero_mul, zero_add, AlgHom.commutes] }
  refine ExteriorAlgebra.lift A ⟨ψ, fun ω => ?_⟩
  ext
  · simp [ψ]
  · change algebraMap A (DeRhamAlg K A) (φ ω) * ExteriorAlgebra.ι A ω +
        deRhamParity K A (ExteriorAlgebra.ι A ω) * algebraMap A (DeRhamAlg K A) (φ ω) = 0
    rw [deRhamParity_ι, neg_mul, Algebra.commutes (φ ω), add_neg_cancel]

private lemma contractionLift_fst (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    (contractionLift φ x).fst = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes]
    exact superDualMap0_fst a
  | ι ω =>
    dsimp only [contractionLift]
    rw [ExteriorAlgebra.lift_ι_apply]; rfl
  | add x y hx hy => rw [map_add, DeRhamSuperDual.add_fst, hx, hy]
  | mul x y hx hy => rw [map_mul, DeRhamSuperDual.mul_fst, hx, hy]

/-- Interior contraction `ι_φ : ⋀• Ω[A⁄K] →ₗ[A] ⋀• Ω[A⁄K]` associated to an `A`-linear functional
`φ : Ω[A⁄K] →ₗ[A] A`. -/
def interiorContraction (φ : KaehlerDifferential K A →ₗ[A] A) :
    DeRhamAlg K A →ₗ[A] DeRhamAlg K A where
  toFun x := (contractionLift φ x).snd
  map_add' x y := by rw [map_add, DeRhamSuperDual.add_snd]
  map_smul' a x := by
    change (contractionLift φ (a • x)).snd = a • (contractionLift φ x).snd
    rw [map_smul, Algebra.smul_def]
    change (superDualMap0 (K := K) a * contractionLift φ x).snd = a • (contractionLift φ x).snd
    rw [DeRhamSuperDual.mul_snd, superDualMap0_snd, superDualMap0_fst,
        zero_mul, zero_add, AlgHom.commutes, Algebra.smul_def]

@[simp] lemma interiorContraction_algebraMap (φ : KaehlerDifferential K A →ₗ[A] A) (a : A) :
    interiorContraction φ (algebraMap A (DeRhamAlg K A) a) = 0 := by
  change (contractionLift φ (algebraMap A (DeRhamAlg K A) a)).snd = 0
  rw [AlgHom.commutes]
  exact superDualMap0_snd a

@[simp] lemma interiorContraction_ι (φ : KaehlerDifferential K A →ₗ[A] A)
    (ω : KaehlerDifferential K A) :
    interiorContraction φ (ExteriorAlgebra.ι A ω) = algebraMap A (DeRhamAlg K A) (φ ω) := by
  change (contractionLift φ (ExteriorAlgebra.ι A ω)).snd = _
  dsimp only [contractionLift]
  rw [ExteriorAlgebra.lift_ι_apply]; rfl

end SuperDualContraction

lemma interiorContraction_mul (φ : KaehlerDifferential K A →ₗ[A] A) (x y : DeRhamAlg K A) :
    interiorContraction φ (x * y) =
      interiorContraction φ x * y + deRhamParity K A x * interiorContraction φ y := by
  change (contractionLift φ (x * y)).snd = _
  rw [map_mul, DeRhamSuperDual.mul_snd, contractionLift_fst, contractionLift_fst]
  rfl

lemma interiorContraction_parity (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    interiorContraction φ (deRhamParity K A x) = -deRhamParity K A (interiorContraction φ x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes, interiorContraction_algebraMap, map_zero, neg_zero]
  | ι ω =>
    rw [deRhamParity_ι, map_neg, interiorContraction_ι, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | mul x y hx hy =>
    rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
        deRhamParity_apply_self, hx, hy]
    simp only [neg_mul, mul_neg]; abel

lemma interiorContraction_comp_self (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    interiorContraction φ (interiorContraction φ x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [interiorContraction_algebraMap, map_zero]
  | ι ω => rw [interiorContraction_ι, interiorContraction_algebraMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y hx hy =>
    rw [interiorContraction_mul, map_add, interiorContraction_mul, interiorContraction_mul,
        hx, hy, zero_mul, mul_zero, zero_add, add_zero, interiorContraction_parity,
        neg_mul, add_neg_cancel]

lemma interiorContraction_mem_exteriorPower_zero (φ : KaehlerDifferential K A →ₗ[A] A)
    {x : DeRhamAlg K A} (hx : x ∈ ⋀[A]^0 (KaehlerDifferential K A)) :
    interiorContraction φ x = 0 := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A 0] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil]
    have h1 : (1 : DeRhamAlg K A) = algebraMap A (DeRhamAlg K A) 1 := by simp
    rw [h1, interiorContraction_algebraMap]
  · simp
  · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
  · intro a u _ hu; rw [map_smul, hu, smul_zero]

private lemma interiorContraction_ιMulti_mem (φ : KaehlerDifferential K A →ₗ[A] A)
    (p : ℕ) (v : Fin (p + 1) → KaehlerDifferential K A) :
    interiorContraction φ (ExteriorAlgebra.ιMulti A (p + 1) v) ∈
      ⋀[A]^p (KaehlerDifferential K A) := by
  induction p with
  | zero =>
    have hv : ExteriorAlgebra.ιMulti A 1 v = ExteriorAlgebra.ι A (v 0) := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [hv, interiorContraction_ι, Algebra.algebraMap_eq_smul_one]
    have h1 : (1 : DeRhamAlg K A) ∈ ⋀[A]^0 (KaehlerDifferential K A) := by
      have : (1 : DeRhamAlg K A) = ExteriorAlgebra.ιMulti A 0 Fin.elim0 := by
        simp [ExteriorAlgebra.ιMulti_apply]
      rw [this]; exact ExteriorAlgebra.ιMulti_range A 0 (Set.mem_range_self _)
    exact Submodule.smul_mem _ (φ (v 0)) h1
  | succ k ih =>
    have hsucc : ExteriorAlgebra.ιMulti A (k + 2) v =
        ExteriorAlgebra.ι A (v 0) * ExteriorAlgebra.ιMulti A (k + 1) (Fin.tail v) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    rw [hsucc, interiorContraction_mul, interiorContraction_ι, deRhamParity_ι]
    refine Submodule.add_mem _ ?_ ?_
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ (φ (v 0))
        (ExteriorAlgebra.ιMulti_range A (k + 1) (Set.mem_range_self _))
    · have h1 : -ExteriorAlgebra.ι A (v 0) ∈ ⋀[A]^1 (KaehlerDifferential K A) :=
        Submodule.neg_mem _ (by simp)
      have hmul := SetLike.GradedMul.mul_mem h1 (ih (Fin.tail v))
      rwa [show 1 + k = k + 1 by omega] at hmul

lemma interiorContraction_mem_exteriorPower (φ : KaehlerDifferential K A →ₗ[A] A)
    {p : ℕ} {x : DeRhamAlg K A} (hx : x ∈ ⋀[A]^(p + 1) (KaehlerDifferential K A)) :
    interiorContraction φ x ∈ ⋀[A]^p (KaehlerDifferential K A) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A (p + 1)] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    exact interiorContraction_ιMulti_mem φ p v
  · simp
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro a u _ hu; rw [map_smul]; exact Submodule.smul_mem _ a hu

/-- Cartan Lie derivative `L_φ = ι_φ ∘ d + d ∘ ι_φ` on `DeRhamAlg K A`. -/
def lieDeriv (φ : KaehlerDifferential K A →ₗ[A] A) : DeRhamAlg K A →ₗ[K] DeRhamAlg K A :=
  (interiorContraction φ).restrictScalars K ∘ₗ deRhamTotalDiff K A +
    deRhamTotalDiff K A ∘ₗ (interiorContraction φ).restrictScalars K

lemma lieDeriv_apply (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    lieDeriv φ x =
      interiorContraction φ (deRhamTotalDiff K A x) +
        deRhamTotalDiff K A (interiorContraction φ x) := rfl

lemma lieDeriv_algebraMap (φ : KaehlerDifferential K A →ₗ[A] A) (a : A) :
    lieDeriv φ (algebraMap A (DeRhamAlg K A) a) =
      algebraMap A (DeRhamAlg K A) (φ (KaehlerDifferential.D K A a)) := by
  rw [lieDeriv_apply, deRhamTotalDiff_algebraMap, interiorContraction_ι,
      interiorContraction_algebraMap, map_zero, add_zero]

lemma lieDeriv_ι_D (φ : KaehlerDifferential K A →ₗ[A] A) (a : A) :
    lieDeriv φ (ExteriorAlgebra.ι A (KaehlerDifferential.D K A a)) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (φ (KaehlerDifferential.D K A a))) := by
  rw [lieDeriv_apply, deRhamTotalDiff_ι_D, map_zero, zero_add, interiorContraction_ι,
      deRhamTotalDiff_algebraMap]

/-- Cartan's magic formula: `L_φ` is a degree-0 derivation of `DeRhamAlg K A`. -/
lemma lieDeriv_mul (φ : KaehlerDifferential K A →ₗ[A] A) (x y : DeRhamAlg K A) :
    lieDeriv φ (x * y) = lieDeriv φ x * y + x * lieDeriv φ y := by
  simp only [lieDeriv_apply, deRhamTotalDiff_mul, map_add, interiorContraction_mul,
    deRhamTotalDiff_parity, interiorContraction_parity, deRhamParity_apply_self,
    neg_mul, add_mul, mul_add]
  abel

end InteriorContraction

section BasicComplex

variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]

/-- Forms horizontal and invariant under a vector field. -/
def basicForms (φ : KaehlerDifferential K A →ₗ[A] A) (p : ℕ) :
    Submodule K (deRhamModule K A p) where
  carrier := {ω | interiorContraction φ ω.val = 0 ∧ lieDeriv φ ω.val = 0}
  zero_mem' := ⟨map_zero _, map_zero _⟩
  add_mem' hω hη := ⟨by rw [Submodule.coe_add, map_add, hω.1, hη.1, add_zero],
    by rw [Submodule.coe_add, map_add, hω.2, hη.2, add_zero]⟩
  smul_mem' c ω hω :=
    ⟨by
      change ((interiorContraction φ).restrictScalars K) (c • ω.val) = 0
      rw [map_smul]
      change c • interiorContraction φ ω.val = 0
      rw [hω.1, smul_zero],
      by rw [Submodule.coe_smul_of_tower, map_smul, hω.2, smul_zero]⟩

/-- Cartan's formula shows that the exterior derivative preserves basic forms. -/
theorem diff_mem_basicForms (φ : KaehlerDifferential K A →ₗ[A] A) (p : ℕ)
    (ω : basicForms φ p) : deRhamDiff K A p ω.val ∈ basicForms φ (p + 1) := by
  have hi : interiorContraction φ (deRhamTotalDiff K A ω.val.val) = 0 := by
    have h := ω.property.2
    rw [lieDeriv_apply, ω.property.1, map_zero, add_zero] at h
    exact h
  exact ⟨hi, by rw [deRhamDiff_coe, lieDeriv_apply,
    deRhamTotalDiff_comp_self, map_zero, hi, map_zero, add_zero]⟩

/-- Exterior derivative restricted to horizontal invariant forms. -/
def basicDiff (φ : KaehlerDifferential K A →ₗ[A] A) (p : ℕ) :
    basicForms φ p →ₗ[K] basicForms φ (p + 1) where
  toFun ω := ⟨deRhamDiff K A p ω.val, diff_mem_basicForms φ p ω⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- The horizontal invariant de Rham subcomplex. -/
def basicComplex (φ : KaehlerDifferential K A →ₗ[A] A) : KComplex.{u, v} K :=
  KComplex.ofNat (fun p ↦ basicForms φ p) (basicDiff φ) fun p ↦ by
    apply LinearMap.ext
    intro ω
    apply Subtype.ext
    exact LinearMap.congr_fun (deRhamDiff_comp_eq_zero K A p) ω.val

end BasicComplex

/-- The affine cone with the generic sextic inverted. -/
abbrev LocalizedRing := Localization.Away genericF

/-- Spatial partials on the principal localization. -/
def localizedPartialInt (i : Fin 6) : Derivation ℤ LocalizedRing LocalizedRing :=
  localizedDerivation (Submonoid.powers genericF) (pderivInt i)

/-- The Euler vector field on the principal localization, as a ring derivation. -/
def eulerInt : Derivation ℤ LocalizedRing LocalizedRing :=
  ∑ i : Fin 6, algebraMap GenericSpatialPoly LocalizedRing (X i) • localizedPartialInt i

/-- The Euler derivation kills the coefficient field. -/
theorem eulerInt_coeff (a : GenericField) :
    eulerInt (algebraMap GenericField LocalizedRing a) = 0 := by
  change eulerInt (algebraMap GenericSpatialPoly LocalizedRing (C a)) = 0
  simp [eulerInt, localizedPartialInt, localizedDerivation_algebraMap, pderivInt_apply]

/-- The localized Euler vector field is a derivation over the coefficient field. -/
def eulerDerivation : Derivation GenericField LocalizedRing LocalizedRing where
  toFun := eulerInt
  map_add' := map_add eulerInt
  map_smul' a x := by
    rw [Algebra.smul_def, eulerInt.leibniz, eulerInt_coeff, smul_zero, add_zero]
    simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
  map_one_eq_zero' := eulerInt.map_one_eq_zero
  leibniz' := eulerInt.leibniz

/-- The cotangent functional associated to the localized Euler vector field. -/
def eulerCoord : KaehlerDifferential GenericField LocalizedRing →ₗ[LocalizedRing] LocalizedRing :=
  eulerDerivation.liftKaehlerDifferential

/-- Euler evaluates a coordinate differential as its coordinate. -/
theorem eulerCoord_D_X (i : Fin 6) :
    eulerCoord (KaehlerDifferential.D GenericField LocalizedRing
      (algebraMap GenericSpatialPoly LocalizedRing (X i))) =
        algebraMap GenericSpatialPoly LocalizedRing (X i) := by
  rw [eulerCoord, Derivation.liftKaehlerDifferential_comp_D]
  change eulerInt (algebraMap GenericSpatialPoly LocalizedRing (X i)) = _
  simp [eulerInt, localizedPartialInt, localizedDerivation_algebraMap, pderivInt_apply,
    pderiv_X, Pi.single_apply, Algebra.smul_def]

/-- Euler contraction on `Ω^(p+1)` of the localized cone. -/
def eulerContraction (p : ℕ) :
    deRhamModule GenericField LocalizedRing (p + 1) →ₗ[LocalizedRing]
      deRhamModule GenericField LocalizedRing p where
  toFun ω := ⟨interiorContraction eulerCoord ω.val,
    interiorContraction_mem_exteriorPower eulerCoord ω.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Horizontal forms annihilated by the Euler Lie derivative. In characteristic zero,
Euler-invariance is the infinitesimal description of weight zero. -/
abbrev eulerForms (p : ℕ) := basicForms eulerCoord p

/-- The Euler-horizontal, Euler-invariant de Rham complex of the localized cone. -/
def eulerComplex : KComplex GenericField := basicComplex eulerCoord

/-- Actual fifth cohomology of the Euler-horizontal complex. -/
abbrev EulerH5 := eulerComplex.H 5

/-- Cartan Lie differentiation obeys the usual scalar product rule. -/
theorem lieDeriv_smul {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (a : A) (ω : DeRhamAlg K A) :
    lieDeriv φ (a • ω) = φ (KaehlerDifferential.D K A a) • ω + a • lieDeriv φ ω := by
  simp only [Algebra.smul_def, lieDeriv_mul, lieDeriv_algebraMap]

/-- A vector field's Lie derivative commutes with its own contraction. -/
theorem lieDeriv_contraction {K : Type u} [CommRing K] {A : Type v} [CommRing A]
    [Algebra K A] (φ : KaehlerDifferential K A →ₗ[A] A) (ω : DeRhamAlg K A) :
    lieDeriv φ (interiorContraction φ ω) = interiorContraction φ (lieDeriv φ ω) := by
  rw [lieDeriv_apply, lieDeriv_apply, map_add, interiorContraction_comp_self,
    interiorContraction_comp_self, map_zero, add_zero, zero_add]

/-- The cone volume `dz₀ ∧ ⋯ ∧ dz₅`, as an actual Kähler six-form. -/
def coneVolume : deRhamModule GenericField LocalizedRing 6 :=
  ⟨ExteriorAlgebra.ιMulti LocalizedRing 6 (fun i ↦
    KaehlerDifferential.D GenericField LocalizedRing
      (algebraMap GenericSpatialPoly LocalizedRing (X i))),
    ExteriorAlgebra.ιMulti_range LocalizedRing 6 (Set.mem_range_self _)⟩

/-- The projective Euler volume `ι_E(dz₀ ∧ ⋯ ∧ dz₅)`. -/
def eulerVolume : deRhamModule GenericField LocalizedRing 5 :=
  eulerContraction 5 coneVolume

/-- The projective volume is horizontal. -/
theorem eulerVolume_horizontal : interiorContraction eulerCoord eulerVolume.val = 0 :=
  interiorContraction_comp_self eulerCoord coneVolume.val

/-- The Euler Lie derivative counts coordinate differentials in a wedge. -/
theorem eulerLie_coordinate_wedge (p : ℕ) (idx : Fin p → Fin 6) :
    lieDeriv eulerCoord (ExteriorAlgebra.ιMulti LocalizedRing p (fun j ↦
      KaehlerDifferential.D GenericField LocalizedRing
        (algebraMap GenericSpatialPoly LocalizedRing (X (idx j))))) =
      (p : GenericField) • ExteriorAlgebra.ιMulti LocalizedRing p (fun j ↦
        KaehlerDifferential.D GenericField LocalizedRing
          (algebraMap GenericSpatialPoly LocalizedRing (X (idx j)))) := by
  induction p with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil, Nat.cast_zero,
      zero_smul]
    simpa only [map_one, Derivation.map_one_eq_zero, map_zero] using
      lieDeriv_algebraMap eulerCoord (1 : LocalizedRing)
  | succ p ih =>
    have hs (v : Fin (p + 1) → KaehlerDifferential GenericField LocalizedRing) :
        ExteriorAlgebra.ιMulti LocalizedRing (p + 1) v =
          ExteriorAlgebra.ι LocalizedRing (v 0) *
            ExteriorAlgebra.ιMulti LocalizedRing p (Fin.tail v) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    rw [hs, lieDeriv_mul, lieDeriv_ι_D, eulerCoord_D_X]
    rw [show Fin.tail (fun j ↦ KaehlerDifferential.D GenericField LocalizedRing
        (algebraMap GenericSpatialPoly LocalizedRing (X (idx j)))) =
      (fun j ↦ KaehlerDifferential.D GenericField LocalizedRing
        (algebraMap GenericSpatialPoly LocalizedRing (X ((Fin.tail idx) j)))) from rfl,
      ih (Fin.tail idx), mul_smul_comm]
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    exact add_comm _ _

/-- The Euler volume has weight six. -/
theorem eulerVolume_weight : lieDeriv eulerCoord eulerVolume.val =
    (6 : GenericField) • eulerVolume.val := by
  change lieDeriv eulerCoord (interiorContraction eulerCoord coneVolume.val) = _
  rw [lieDeriv_contraction]
  have h := eulerLie_coordinate_wedge 6 (fun i ↦ i)
  change lieDeriv eulerCoord coneVolume.val = (6 : GenericField) • coneVolume.val at h
  rw [h]
  exact ((interiorContraction eulerCoord).restrictScalars GenericField).map_smul _ _

/-- A coefficient of Euler degree `-6` gives a horizontal invariant top form. -/
def basicTopForm (f : LocalizedRing) (hf : eulerDerivation f = -(6 : LocalizedRing) * f) :
    eulerForms 5 :=
  ⟨f • eulerVolume, by
    constructor
    · change interiorContraction eulerCoord (f • eulerVolume.val) = 0
      rw [map_smul, eulerVolume_horizontal, smul_zero]
    · change lieDeriv eulerCoord (f • eulerVolume.val) = 0
      rw [lieDeriv_smul, eulerVolume_weight]
      rw [eulerCoord, Derivation.liftKaehlerDifferential_comp_D, hf]
      simp only [Algebra.smul_def, map_mul, map_neg, map_ofNat]
      noncomm_ring⟩

/-- Weight-zero functions on the localized cone, expressed as the kernel of the Euler
vector field. -/
def degreeZeroRing : Subalgebra GenericField LocalizedRing where
  carrier := {f | eulerDerivation f = 0}
  algebraMap_mem' a := by change eulerInt _ = 0; exact eulerInt_coeff a
  zero_mem' := map_zero _
  one_mem' := eulerDerivation.map_one_eq_zero
  add_mem' hf hg := by
    change eulerDerivation (_ + _) = 0
    rw [map_add, hf, hg, add_zero]
  mul_mem' hf hg := by
    change eulerDerivation (_ * _) = 0
    rw [eulerDerivation.leibniz, hf, hg, smul_zero, smul_zero, add_zero]

/-- Forget the character grading, retaining ordinary polynomial homogeneity. -/
theorem homogeneous_of_hg {P : GenericSpatialPoly} {n : ℕ} {χ : ZMod 2}
    (hP : HG P (grade n χ)) : P.IsHomogeneous n := by
  intro d hd
  let t : Tuple := fun i ↦ d i
  have ht : toExp t = d := by ext i; rfl
  have hw := hP hd
  rw [← ht, weight_toExp] at hw
  have hn : totalDeg t = n := by
    have hi := congrArg Prod.fst hw
    change (totalDeg t : ℤ) = (n : ℤ) at hi
    exact_mod_cast hi
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simpa [Fin.sum_univ_succ, totalDeg, t, add_assoc] using hn

/-- The generic sextic has ordinary degree six. -/
theorem genericF_homogeneous : genericF.IsHomogeneous 6 :=
  homogeneous_of_hg (map_hg (algebraMap ParamPoly GenericField) (universal_hg ℂ))

/-- Polynomial Euler identity in six variables. -/
theorem polynomial_euler {P : GenericSpatialPoly} {n : ℕ} (hP : P.IsHomogeneous n) :
    ∑ i : Fin 6, X i * pderiv i P = n • P := by
  rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg := hP (MvPolynomial.mem_support_iff.mp hm)
  have hsum : (∑ i : Fin 6, m i) = n := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
    simpa using hdeg
  simp_rw [X_mul_pderiv_monomial]
  rw [← Finset.sum_smul, hsum]

/-- The localized Euler field evaluates a homogeneous polynomial by its degree. -/
theorem eulerDerivation_polynomial {P : GenericSpatialPoly} {n : ℕ}
    (hP : P.IsHomogeneous n) :
    eulerDerivation (algebraMap GenericSpatialPoly LocalizedRing P) =
      (n : LocalizedRing) * algebraMap GenericSpatialPoly LocalizedRing P := by
  calc
    _ = algebraMap GenericSpatialPoly LocalizedRing (∑ i : Fin 6, X i * pderiv i P) := by
      change eulerInt _ = _
      simp [eulerInt, localizedPartialInt, localizedDerivation_algebraMap, pderivInt_apply,
        map_sum, map_mul, Algebra.smul_def]
    _ = _ := by rw [polynomial_euler hP, map_nsmul, nsmul_eq_mul]

/-- The distinguished inverse of the generic sextic. -/
def inverseF : LocalizedRing := IsLocalization.Away.invSelf genericF

/-- Euler differentiates `F⁻¹` with degree `-6`. -/
theorem eulerDerivation_inverseF : eulerDerivation inverseF = -(6 : LocalizedRing) * inverseF := by
  have hunit : inverseF * algebraMap GenericSpatialPoly LocalizedRing genericF = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf genericF
  rw [eulerDerivation.leibniz_of_mul_eq_one hunit,
    eulerDerivation_polynomial genericF_homogeneous]
  simp only [smul_eq_mul]
  calc
    _ = -(6 : LocalizedRing) * inverseF *
        (inverseF * algebraMap GenericSpatialPoly LocalizedRing genericF) := by ring
    _ = _ := by rw [hunit, mul_one]

/-- The ordinary factorial-normalized coefficient of a pole form. -/
def poleCoefficient (k : ℕ) (P : GenericSpatialPoly) : LocalizedRing :=
  (k.factorial : LocalizedRing) * algebraMap GenericSpatialPoly LocalizedRing P *
    inverseF ^ (k + 1)

/-- Precisely the degree condition `deg P = 6k` makes a normalized pole coefficient
have Euler degree `-6`. -/
theorem poleCoefficient_weight (k : ℕ) (P : GenericSpatialPoly)
    (hP : P.IsHomogeneous (6 * k)) :
    eulerDerivation (poleCoefficient k P) = -(6 : LocalizedRing) * poleCoefficient k P := by
  simp only [poleCoefficient, eulerDerivation.leibniz, Derivation.map_natCast,
    smul_eq_mul, mul_zero, add_zero, eulerDerivation.leibniz_pow, nsmul_eq_mul,
    Nat.add_sub_cancel, eulerDerivation_inverseF, eulerDerivation_polynomial hP]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- An actual horizontal invariant five-form for every homogeneous Griffiths numerator. -/
def poleTopForm (k : ℕ) (P : GenericSpatialPoly) (hP : P.IsHomogeneous (6 * k)) :
    eulerForms 5 := basicTopForm (poleCoefficient k P) (poleCoefficient_weight k P hP)

end Euler

/-- The spatial Leibniz rule with all scalar actions written as multiplication.
Keeping the coefficient field abstract avoids integer-algebra instance diamonds. -/
theorem spatialPartial_mul {K : Type*} [Field K] (i : Fin 6)
    (x y : FractionRing (MvPolynomial (Fin 6) K)) :
    spatialPartial K i (x * y) = x * spatialPartial K i y + y * spatialPartial K i x := by
  simpa only [smul_eq_mul] using (spatialPartial K i).leibniz x y

/-- Spatial rational coordinate. -/
def rationalCoordinate (i : Fin 6) : GenericSpatialRat :=
  algebraMap GenericSpatialPoly GenericSpatialRat (X i)

/-- The Euler vector field on rational functions. -/
def rationalEuler (f : GenericSpatialRat) : GenericSpatialRat :=
  ∑ i : Fin 6, rationalCoordinate i * spatialPartial GenericField i f

/-- The radial divergence in six variables is `E(f) + 6f`. -/
theorem div_radial (f : GenericSpatialRat) :
    QcrSymbols.div (fun j ↦ f * rationalCoordinate j) = rationalEuler f + 6 * f := by
  simp only [QcrSymbols.div, rationalCoordinate, Derivation.leibniz,
    spatialPartial_algebraMap, pderiv_X_self, map_one, smul_eq_mul, mul_one,
    Finset.sum_add_distrib, rationalEuler]
  simp [Finset.sum_const, mul_comm, add_comm]

/-- Coordinate skew potential for the Euler-divergence identity. -/
def eulerPotential (f : GenericSpatialRat) (i j l : Fin 6) : GenericSpatialRat :=
  (if l = i then f * rationalCoordinate j else 0) -
    (if j = i then f * rationalCoordinate l else 0)

theorem eulerPotential_skew (f : GenericSpatialRat) (i j l : Fin 6) :
    eulerPotential f i j l = -eulerPotential f i l j := by
  simp only [eulerPotential, neg_sub]

/-- The six-coordinate Euler-divergence calculation underlying Griffiths pole lowering.
For a coefficient of degree `-5`, the extra radial term cancels. -/
theorem euler_divergence_identity (f : GenericSpatialRat) (i : Fin 6)
    (hf : rationalEuler f = -(5 : GenericSpatialRat) * f) (j : Fin 6) :
    curl (eulerPotential f i) j = rationalCoordinate j * spatialPartial GenericField i f := by
  have hc : spatialPartial GenericField i (rationalCoordinate j) =
      if j = i then 1 else 0 := by
    simp [rationalCoordinate, spatialPartial_algebraMap, pderiv_X, Pi.single_apply]
  have hd : curl (eulerPotential f i) j =
      spatialPartial GenericField i (f * rationalCoordinate j) -
        if j = i then QcrSymbols.div (fun l ↦ f * rationalCoordinate l) else 0 := by
    simp only [curl, eulerPotential, map_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · rw [ite_eq_left (rfl : i = i)]
      · intro l _ hli
        rw [ite_eq_right hli, map_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    · by_cases hji : j = i
      · simp only [hji, ite_true]
        rfl
      · simp only [hji, ite_false, map_zero, Finset.sum_const_zero]
  have hterm := spatialPartial_mul i f (rationalCoordinate j)
  simp only [hc] at hterm
  rw [hd, hterm, div_radial, hf]
  generalize rationalCoordinate j = z
  generalize spatialPartial GenericField i f = df
  by_cases hji : j = i <;> simp only [hji, ite_true, ite_false] <;> ring

namespace Euler

open HodgeComputer.CechDeRham

/-- The principal-localization inverse agrees with the rational inverse. -/
theorem awayToRat_inverseF : awayToRat genericF genericF_ne_zero inverseF =
    (algebraMap GenericSpatialPoly GenericSpatialRat genericF)⁻¹ := by
  have hF : algebraMap GenericSpatialPoly GenericSpatialRat genericF ≠ 0 :=
    fun h ↦ genericF_ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  rw [← one_div]
  apply (eq_div_iff hF).mpr
  have he := congrArg (awayToRat genericF genericF_ne_zero)
    (IsLocalization.Away.mul_invSelf genericF (S := LocalizedRing))
  simpa only [inverseF, map_mul, awayToRat_algebraMap, map_one, mul_comm] using he

/-- On normalized pole coefficients the localization-to-function-field map is exactly
`rawRationalRealize`, including its factorial normalization. -/
theorem poleCoefficient_toRational (k : ℕ) (P : GenericSpatialPoly) :
    awayToRat genericF genericF_ne_zero (poleCoefficient k P) =
      rawRationalRealize genericF (Finsupp.single k P) := by
  rw [rawRationalRealize_single]
  simp only [poleCoefficient, map_mul, map_pow, map_natCast, awayToRat_algebraMap,
    awayToRat_inverseF, div_eq_mul_inv, inv_pow]

/-- The six localized coordinate differentials. -/
def coordinateDifferential (i : Fin 6) : KaehlerDifferential GenericField LocalizedRing :=
  KaehlerDifferential.D GenericField LocalizedRing
    (algebraMap GenericSpatialPoly LocalizedRing (X i))

/-- Coordinate differentials span the cotangent module after inverting `F`. -/
theorem coordinateDifferential_span : Submodule.span LocalizedRing
    (Set.range coordinateDifferential) = ⊤ := by
  let V := Submodule.span LocalizedRing (Set.range coordinateDifferential)
  have hpoly (P : GenericSpatialPoly) :
      KaehlerDifferential.D GenericField LocalizedRing
        (algebraMap GenericSpatialPoly LocalizedRing P) ∈ V := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      change KaehlerDifferential.D GenericField LocalizedRing
        (algebraMap GenericField LocalizedRing c) ∈ V
      rw [Derivation.map_algebraMap]
      exact V.zero_mem
    | add P Q hP hQ =>
      rw [map_add, map_add]
      exact V.add_mem hP hQ
    | mul_X P i hP =>
      rw [map_mul, Derivation.leibniz]
      exact V.add_mem (V.smul_mem _ (Submodule.subset_span (Set.mem_range_self i)))
        (V.smul_mem _ hP)
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation]
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  obtain ⟨⟨P, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers genericF) r
  apply (V.smul_mem_iff_of_isUnit (IsLocalization.map_units LocalizedRing t)).mp
  have he := congrArg (KaehlerDifferential.D GenericField LocalizedRing) ht
  rw [Derivation.leibniz] at he
  rw [eq_sub_of_add_eq' he]
  exact V.sub_mem (hpoly P) (V.smul_mem r (hpoly t.val))

/-- The localized cone has no Kähler forms above degree six. -/
theorem deRhamModule_subsingleton_of_gt_six (p : ℕ) (hp : 6 < p) :
    Subsingleton (HodgeComputer.CechDeRham.deRhamModule GenericField LocalizedRing p) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt coordinateDifferential
    coordinateDifferential_span p (by simpa using hp)

/-- A one-form whose contraction with the Euler field is one. -/
def eulerDualOne : KaehlerDifferential GenericField LocalizedRing :=
  (algebraMap GenericField LocalizedRing ((6 : GenericField)⁻¹) * inverseF) •
    KaehlerDifferential.D GenericField LocalizedRing
      (algebraMap GenericSpatialPoly LocalizedRing genericF)

/-- Euler's identity and invertibility of `6F` give the dual one-form. -/
theorem eulerCoord_dualOne : eulerCoord eulerDualOne = 1 := by
  rw [eulerDualOne, map_smul]
  rw [eulerCoord, Derivation.liftKaehlerDifferential_comp_D,
    eulerDerivation_polynomial genericF_homogeneous, smul_eq_mul]
  have hsix : algebraMap GenericField LocalizedRing ((6 : GenericField)⁻¹) * 6 = 1 := by
    have h := congrArg (algebraMap GenericField LocalizedRing)
      (inv_mul_cancel₀ (by norm_num : (6 : GenericField) ≠ 0))
    simpa only [map_mul, map_ofNat, map_one] using h
  have hF : inverseF * algebraMap GenericSpatialPoly LocalizedRing genericF = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf genericF
  calc
    _ = (algebraMap GenericField LocalizedRing ((6 : GenericField)⁻¹) * 6) *
        (inverseF * algebraMap GenericSpatialPoly LocalizedRing genericF) := by ring
    _ = 1 := by rw [hsix, hF, one_mul]

/-- Horizontality kills every six-form, so the projective complex stops in degree five. -/
theorem horizontal_six_eq_zero
    (ω : HodgeComputer.CechDeRham.deRhamModule GenericField LocalizedRing 6)
    (hω : interiorContraction eulerCoord ω.val = 0) : ω = 0 := by
  have hseven := deRhamModule_subsingleton_of_gt_six 7 (by decide)
  have hmul : ExteriorAlgebra.ι LocalizedRing eulerDualOne * ω.val = 0 := by
    have hmem : ExteriorAlgebra.ι LocalizedRing eulerDualOne * ω.val ∈
        ⋀[LocalizedRing]^7 (KaehlerDifferential GenericField LocalizedRing) :=
      SetLike.GradedMul.mul_mem (show ExteriorAlgebra.ι LocalizedRing eulerDualOne ∈
        ⋀[LocalizedRing]^1 (KaehlerDifferential GenericField LocalizedRing) by simp) ω.property
    exact congrArg Subtype.val (hseven.elim ⟨_, hmem⟩ 0)
  have he := congrArg (interiorContraction eulerCoord) hmul
  rw [interiorContraction_mul, interiorContraction_ι, eulerCoord_dualOne, map_one,
    one_mul, hω, mul_zero, add_zero, map_zero] at he
  exact Subtype.ext he

/-- The degree-six term of the Euler-horizontal complex is zero. -/
instance eulerForms_six_subsingleton : Subsingleton (eulerForms 6) := by
  refine ⟨fun ω η ↦ ?_⟩
  apply Subtype.ext
  exact (horizontal_six_eq_zero ω.val ω.property.1).trans
    (horizontal_six_eq_zero η.val η.property.1).symm

/-- Every horizontal invariant five-form is closed. -/
theorem basicDiff_five_eq_zero (ω : eulerForms 5) : basicDiff eulerCoord 5 ω = 0 :=
  eulerForms_six_subsingleton.elim _ _

/-- Quotient class of an actual horizontal invariant five-form. -/
def eulerTopClass : eulerForms 5 →ₗ[GenericField] eulerComplex.H 5 :=
  let toCycles : eulerForms 5 →ₗ[GenericField] eulerComplex.cycles 5 :=
    { toFun := fun ω ↦ ⟨ω, basicDiff_five_eq_zero ω⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  (eulerComplex.boundariesInCycles 5).mkQ.comp toCycles

/-- The normalized Griffiths pole form, now as an actual fifth cohomology class. -/
def poleClass (k : ℕ) (P : GenericSpatialPoly) (hP : P.IsHomogeneous (6 * k)) :
    eulerComplex.H 5 := eulerTopClass (poleTopForm k P hP)

/-- Factorial-normalized pole coefficients depend additively on the numerator. -/
theorem poleCoefficient_add (k : ℕ) (P Q : GenericSpatialPoly) :
    poleCoefficient k (P + Q) = poleCoefficient k P + poleCoefficient k Q := by
  simp only [poleCoefficient, map_add]
  ring

/-- The normalized coefficient is linear over the generic coefficient field. -/
theorem poleCoefficient_smul (k : ℕ) (a : GenericField) (P : GenericSpatialPoly) :
    poleCoefficient k (a • P) = a • poleCoefficient k P := by
  simp only [poleCoefficient, Algebra.smul_def, map_mul]
  change (k.factorial : LocalizedRing) *
      (algebraMap GenericField LocalizedRing a * algebraMap GenericSpatialPoly LocalizedRing P) *
        inverseF ^ (k + 1) = algebraMap GenericField LocalizedRing a * _
  ring

/-- A linear pole form map, projecting the numerator to the required homogeneous degree.
The factorial is already included by `poleTopForm`. -/
def poleFormMap (k : ℕ) : GenericSpatialPoly →ₗ[GenericField] eulerForms 5 where
  toFun P := poleTopForm k (homogeneousComponent (6 * k) P)
    (homogeneousComponent_isHomogeneous _ _)
  map_add' P Q := by
    apply Subtype.ext
    apply Subtype.ext
    change poleCoefficient k (homogeneousComponent (6 * k) (P + Q)) • eulerVolume.val = _
    rw [map_add, poleCoefficient_add, add_smul]
    rfl
  map_smul' a P := by
    apply Subtype.ext
    apply Subtype.ext
    change poleCoefficient k (homogeneousComponent (6 * k) (a • P)) • eulerVolume.val = _
    rw [map_smul, poleCoefficient_smul, smul_assoc]
    rfl

/-- The linear map from the free pole module to actual fifth cohomology.
Descent to `Symbols` additionally requires exactness of the pole relations. -/
def rawGriffithsSymbolMap : Poles GenericField →ₗ[GenericField] eulerComplex.H 5 :=
  Finsupp.lsum GenericField fun k ↦ eulerTopClass.comp (poleFormMap k)

@[simp] theorem rawGriffithsSymbolMap_single (k : ℕ) (P : GenericSpatialPoly) :
    rawGriffithsSymbolMap (Finsupp.single k P) =
      poleClass k (homogeneousComponent (6 * k) P)
        (homogeneousComponent_isHomogeneous _ _) := by
  rw [rawGriffithsSymbolMap, Finsupp.lsum_single]
  rfl

/-- A homogeneous numerator needs no projection in the actual cohomology class. -/
theorem rawGriffithsSymbolMap_single_homogeneous (k : ℕ) (P : GenericSpatialPoly)
    (hP : P.IsHomogeneous (6 * k)) :
    rawGriffithsSymbolMap (Finsupp.single k P) = poleClass k P hP := by
  rw [rawGriffithsSymbolMap_single]
  apply congrArg eulerTopClass
  apply Subtype.ext
  apply Subtype.ext
  change poleCoefficient k (homogeneousComponent (6 * k) P) • eulerVolume.val =
    poleCoefficient k P • eulerVolume.val
  rw [homogeneousComponent_eq_self hP]

/-- Wedges of exact one-forms are closed in the full de Rham algebra. -/
theorem exact_wedge_closed {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (p : ℕ) (v : Fin p → A) : deRhamTotalDiff K A
      (ExteriorAlgebra.ιMulti A p (fun i ↦ KaehlerDifferential.D K A (v i))) = 0 := by
  induction p with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    have h := deRhamTotalDiff_algebraMap K A 1
    simpa only [map_one, Derivation.map_one_eq_zero, map_zero] using h
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, deRhamTotalDiff_mul, deRhamTotalDiff_ι_D,
      zero_mul, zero_add]
    have ht := ih (Matrix.vecTail v)
    change deRhamTotalDiff K A (ExteriorAlgebra.ιMulti A p
      (Matrix.vecTail (fun i ↦ KaehlerDifferential.D K A (v i)))) = 0 at ht
    rw [ht, mul_zero]

/-- The cone volume is closed. -/
theorem coneVolume_closed : deRhamTotalDiff GenericField LocalizedRing coneVolume.val = 0 :=
  exact_wedge_closed 6 (fun i ↦ algebraMap GenericSpatialPoly LocalizedRing (X i))

/-- The differential of the Euler volume is six times the cone volume. -/
theorem eulerVolume_diff : deRhamTotalDiff GenericField LocalizedRing eulerVolume.val =
    (6 : GenericField) • coneVolume.val := by
  have h := eulerLie_coordinate_wedge 6 (fun i ↦ i)
  change lieDeriv eulerCoord coneVolume.val = (6 : GenericField) • coneVolume.val at h
  rw [lieDeriv_apply, coneVolume_closed, map_zero, zero_add] at h
  exact h

/-- Wedging a scalar differential with the Euler volume evaluates the Euler derivation. -/
theorem scalar_differential_wedge_eulerVolume (f : LocalizedRing) :
    ExteriorAlgebra.ι LocalizedRing (KaehlerDifferential.D GenericField LocalizedRing f) *
      eulerVolume.val = eulerDerivation f • coneVolume.val := by
  have hseven := deRhamModule_subsingleton_of_gt_six 7 (by decide)
  have hmem : ExteriorAlgebra.ι LocalizedRing
      (KaehlerDifferential.D GenericField LocalizedRing f) * coneVolume.val ∈
        ⋀[LocalizedRing]^7 (KaehlerDifferential GenericField LocalizedRing) :=
    SetLike.GradedMul.mul_mem (show ExteriorAlgebra.ι LocalizedRing
      (KaehlerDifferential.D GenericField LocalizedRing f) ∈
        ⋀[LocalizedRing]^1 (KaehlerDifferential GenericField LocalizedRing) by simp)
      coneVolume.property
  have hmul : ExteriorAlgebra.ι LocalizedRing
      (KaehlerDifferential.D GenericField LocalizedRing f) * coneVolume.val = 0 :=
    congrArg Subtype.val (hseven.elim ⟨_, hmem⟩ 0)
  have h := congrArg (interiorContraction eulerCoord) hmul
  rw [interiorContraction_mul, interiorContraction_ι, deRhamParity_ι, neg_mul,
    map_zero] at h
  change algebraMap LocalizedRing (DeRhamAlg GenericField LocalizedRing)
      (eulerCoord (KaehlerDifferential.D GenericField LocalizedRing f)) * coneVolume.val -
        ExteriorAlgebra.ι LocalizedRing
          (KaehlerDifferential.D GenericField LocalizedRing f) * eulerVolume.val = 0 at h
  rw [eulerCoord, Derivation.liftKaehlerDifferential_comp_D] at h
  exact (sub_eq_zero.mp h).symm

/-- The exterior derivative obeys the scalar product rule. -/
theorem totalDiff_smul {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (a : A) (ω : DeRhamAlg K A) : deRhamTotalDiff K A (a • ω) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) * ω +
        a • deRhamTotalDiff K A ω := by
  simp only [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap,
    AlgHom.commutes]

/-- The full de Rham Euler-divergence identity for every localized scalar coefficient. -/
theorem diff_smul_eulerVolume (f : LocalizedRing) :
    deRhamTotalDiff GenericField LocalizedRing (f • eulerVolume.val) =
      (eulerDerivation f + 6 * f) • coneVolume.val := by
  rw [totalDiff_smul, scalar_differential_wedge_eulerVolume, eulerVolume_diff]
  simp only [Algebra.smul_def, map_add, map_mul, map_ofNat]
  noncomm_ring

/-- Coefficients of Euler degree `-5` leave precisely one cone volume after differentiation. -/
theorem diff_smul_eulerVolume_weight_neg_five (f : LocalizedRing)
    (hf : eulerDerivation f = -(5 : LocalizedRing) * f) :
    deRhamTotalDiff GenericField LocalizedRing (f • eulerVolume.val) = f • coneVolume.val := by
  rw [diff_smul_eulerVolume, hf]
  congr 1
  ring

/-- The actual de Rham contraction identity used for Griffiths pole relations.
The Lie compatibility is an identity of exterior-algebra forms, not rational coefficients. -/
theorem griffiths_contraction_diff
    (ψ : KaehlerDifferential GenericField LocalizedRing →ₗ[LocalizedRing] LocalizedRing)
    (f : LocalizedRing) (hf : eulerDerivation f = -(5 : LocalizedRing) * f)
    (hψ : lieDeriv ψ eulerVolume.val = interiorContraction ψ coneVolume.val) :
    deRhamTotalDiff GenericField LocalizedRing
        (f • interiorContraction ψ eulerVolume.val) =
      ψ (KaehlerDifferential.D GenericField LocalizedRing f) • eulerVolume.val := by
  have h := lieDeriv_apply ψ (f • eulerVolume.val)
  rw [lieDeriv_smul, hψ, diff_smul_eulerVolume_weight_neg_five f hf, map_smul,
    map_smul] at h
  exact (add_left_cancel ((add_comm (f • interiorContraction ψ coneVolume.val)
    (ψ (KaehlerDifferential.D GenericField LocalizedRing f) • eulerVolume.val)).trans h)).symm

/-- Localized spatial partials kill the coefficient field. -/
theorem localizedPartialInt_coeff (i : Fin 6) (a : GenericField) :
    localizedPartialInt i (algebraMap GenericField LocalizedRing a) = 0 := by
  change localizedPartialInt i (algebraMap GenericSpatialPoly LocalizedRing (C a)) = 0
  simp [localizedPartialInt, localizedDerivation_algebraMap, pderivInt_apply]

/-- Spatial partial derivative on the localized cone over its actual coefficient field. -/
def localizedPartial (i : Fin 6) : Derivation GenericField LocalizedRing LocalizedRing where
  toFun := localizedPartialInt i
  map_add' := map_add (localizedPartialInt i)
  map_smul' a x := by
    rw [Algebra.smul_def, (localizedPartialInt i).leibniz, localizedPartialInt_coeff,
      smul_zero, add_zero]
    simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
  map_one_eq_zero' := (localizedPartialInt i).map_one_eq_zero
  leibniz' := (localizedPartialInt i).leibniz

/-- The cotangent functional of a coordinate vector field. -/
def partialCoord (i : Fin 6) :
    KaehlerDifferential GenericField LocalizedRing →ₗ[LocalizedRing] LocalizedRing :=
  (localizedPartial i).liftKaehlerDifferential

@[simp] theorem partialCoord_coordinate (i j : Fin 6) :
    partialCoord i (coordinateDifferential j) = if j = i then 1 else 0 := by
  rw [partialCoord, coordinateDifferential, Derivation.liftKaehlerDifferential_comp_D]
  change localizedPartialInt i (algebraMap GenericSpatialPoly LocalizedRing (X j)) = _
  simp [localizedPartialInt, localizedDerivation_algebraMap, pderivInt_apply, pderiv_X,
    Pi.single_apply]

/-- Coordinate vector fields differentiate constant coordinate one-forms to zero. -/
theorem partialLie_coordinate (i j : Fin 6) :
    lieDeriv (partialCoord i) (ExteriorAlgebra.ι LocalizedRing (coordinateDifferential j)) = 0 := by
  rw [coordinateDifferential, lieDeriv_ι_D]
  change ExteriorAlgebra.ι LocalizedRing (KaehlerDifferential.D GenericField LocalizedRing
    (partialCoord i (coordinateDifferential j))) = 0
  rw [partialCoord_coordinate]
  split_ifs <;> simp

/-- A coordinate vector field fixes every wedge of coordinate differentials. -/
theorem partialLie_coordinate_wedge (i : Fin 6) (p : ℕ) (idx : Fin p → Fin 6) :
    lieDeriv (partialCoord i)
      (ExteriorAlgebra.ιMulti LocalizedRing p (fun j ↦ coordinateDifferential (idx j))) = 0 := by
  induction p with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    simpa only [map_one, Derivation.map_one_eq_zero, map_zero] using
      lieDeriv_algebraMap (partialCoord i) (1 : LocalizedRing)
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, lieDeriv_mul, partialLie_coordinate,
      zero_mul, zero_add]
    have ht := ih (Matrix.vecTail idx)
    change lieDeriv (partialCoord i) (ExteriorAlgebra.ιMulti LocalizedRing p
      (Matrix.vecTail (fun j ↦ coordinateDifferential (idx j)))) = 0 at ht
    rw [ht, mul_zero]

/-- Differentiating the Euler contraction of a constant coordinate wedge gives its
coordinate contraction. -/
theorem partialLie_eulerContraction_wedge (i : Fin 6) (p : ℕ) (idx : Fin p → Fin 6) :
    lieDeriv (partialCoord i) (interiorContraction eulerCoord
      (ExteriorAlgebra.ιMulti LocalizedRing p (fun j ↦ coordinateDifferential (idx j)))) =
    interiorContraction (partialCoord i)
      (ExteriorAlgebra.ιMulti LocalizedRing p (fun j ↦ coordinateDifferential (idx j))) := by
  induction p with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    have h1 : (1 : DeRhamAlg GenericField LocalizedRing) =
        algebraMap LocalizedRing (DeRhamAlg GenericField LocalizedRing) 1 := by simp
    rw [h1, interiorContraction_algebraMap, map_zero, interiorContraction_algebraMap]
  | succ p ih =>
    have ht := partialLie_coordinate_wedge i p (Matrix.vecTail idx)
    have hi := ih (Matrix.vecTail idx)
    change lieDeriv (partialCoord i) (ExteriorAlgebra.ιMulti LocalizedRing p
      (Matrix.vecTail (fun j ↦ coordinateDifferential (idx j)))) = 0 at ht
    change lieDeriv (partialCoord i) (interiorContraction eulerCoord
      (ExteriorAlgebra.ιMulti LocalizedRing p
        (Matrix.vecTail (fun j ↦ coordinateDifferential (idx j))))) =
      interiorContraction (partialCoord i) (ExteriorAlgebra.ιMulti LocalizedRing p
        (Matrix.vecTail (fun j ↦ coordinateDifferential (idx j)))) at hi
    simp only [ExteriorAlgebra.ιMulti_succ_apply]
    rw [interiorContraction_mul, interiorContraction_ι, deRhamParity_ι, neg_mul,
      show eulerCoord (coordinateDifferential (idx 0)) =
        algebraMap GenericSpatialPoly LocalizedRing (X (idx 0)) from eulerCoord_D_X _,
      map_add, map_neg, lieDeriv_mul, lieDeriv_algebraMap, ht, mul_zero, add_zero,
      lieDeriv_mul, partialLie_coordinate, zero_mul, zero_add, hi,
      interiorContraction_mul, interiorContraction_ι, deRhamParity_ι, neg_mul]
    rfl

/-- The coordinate Lie derivative of the Euler volume is its coordinate cone contraction. -/
theorem partialLie_eulerVolume (i : Fin 6) :
    lieDeriv (partialCoord i) eulerVolume.val =
      interiorContraction (partialCoord i) coneVolume.val :=
  partialLie_eulerContraction_wedge i 6 (fun j ↦ j)

/-- The Euler-divergence identity as an equality of actual differential forms. -/
theorem coordinate_griffiths_diff (i : Fin 6) (f : LocalizedRing)
    (hf : eulerDerivation f = -(5 : LocalizedRing) * f) :
    deRhamTotalDiff GenericField LocalizedRing
      (f • interiorContraction (partialCoord i) eulerVolume.val) =
        localizedPartial i f • eulerVolume.val := by
  have h := griffiths_contraction_diff (partialCoord i) f hf (partialLie_eulerVolume i)
  simpa only [partialCoord, Derivation.liftKaehlerDifferential_comp_D] using h

/-- Interior contractions by any two vector fields anticommute. -/
theorem interiorContraction_anticommute {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (φ ψ : KaehlerDifferential K A →ₗ[A] A) (ω : DeRhamAlg K A) :
    interiorContraction φ (interiorContraction ψ ω) =
      -interiorContraction ψ (interiorContraction φ ω) := by
  induction ω using ExteriorAlgebra.induction with
  | algebraMap a => simp
  | ι ω => simp
  | add ω η hω hη =>
    simp only [map_add, hω, hη]
    abel
  | mul ω η hω hη =>
    simp only [interiorContraction_mul, map_add, interiorContraction_parity,
      deRhamParity_apply_self, hω, hη, neg_mul, mul_neg]
    abel

/-- The coordinate contraction of the Euler volume is still horizontal. -/
theorem partialContraction_eulerVolume_horizontal (i : Fin 6) :
    interiorContraction eulerCoord (interiorContraction (partialCoord i) eulerVolume.val) = 0 := by
  rw [interiorContraction_anticommute, eulerVolume_horizontal, map_zero, neg_zero]

/-- Differentiating a coordinate contraction of the Euler volume. -/
theorem partialContraction_eulerVolume_diff (i : Fin 6) :
    deRhamTotalDiff GenericField LocalizedRing
      (interiorContraction (partialCoord i) eulerVolume.val) =
        -(5 : GenericField) • interiorContraction (partialCoord i) coneVolume.val := by
  have h := lieDeriv_apply (partialCoord i) eulerVolume.val
  rw [partialLie_eulerVolume, eulerVolume_diff] at h
  have hs : interiorContraction (partialCoord i) ((6 : GenericField) • coneVolume.val) =
      (6 : GenericField) • interiorContraction (partialCoord i) coneVolume.val :=
    ((interiorContraction (partialCoord i)).restrictScalars GenericField).map_smul _ _
  rw [hs] at h
  calc
    _ = interiorContraction (partialCoord i) coneVolume.val -
        (6 : GenericField) • interiorContraction (partialCoord i) coneVolume.val :=
      eq_sub_of_add_eq' h.symm
    _ = _ := by
      conv_lhs => lhs; rw [← one_smul GenericField
        (interiorContraction (partialCoord i) coneVolume.val)]
      rw [← sub_smul]
      norm_num

/-- The coordinate contraction has Euler weight five. -/
theorem partialContraction_eulerVolume_weight (i : Fin 6) :
    lieDeriv eulerCoord (interiorContraction (partialCoord i) eulerVolume.val) =
      (5 : GenericField) • interiorContraction (partialCoord i) eulerVolume.val := by
  rw [lieDeriv_apply, partialContraction_eulerVolume_horizontal, map_zero, add_zero,
    partialContraction_eulerVolume_diff]
  have hs : interiorContraction eulerCoord
      (-(5 : GenericField) • interiorContraction (partialCoord i) coneVolume.val) =
        -(5 : GenericField) • interiorContraction eulerCoord
          (interiorContraction (partialCoord i) coneVolume.val) :=
    ((interiorContraction eulerCoord).restrictScalars GenericField).map_smul _ _
  rw [hs, interiorContraction_anticommute, smul_neg, neg_smul, neg_neg]
  rfl

/-- The actual horizontal invariant four-form used as a Griffiths primitive. -/
def coordinateBasicPrimitive (i : Fin 6) (f : LocalizedRing)
    (hf : eulerDerivation f = -(5 : LocalizedRing) * f) : eulerForms 4 :=
  ⟨⟨f • interiorContraction (partialCoord i) eulerVolume.val,
      Submodule.smul_mem _ f (interiorContraction_mem_exteriorPower (partialCoord i)
        eulerVolume.property)⟩, by
    constructor
    · change interiorContraction eulerCoord
        (f • interiorContraction (partialCoord i) eulerVolume.val) = 0
      rw [map_smul, partialContraction_eulerVolume_horizontal, smul_zero]
    · change lieDeriv eulerCoord
        (f • interiorContraction (partialCoord i) eulerVolume.val) = 0
      rw [lieDeriv_smul, partialContraction_eulerVolume_weight, eulerCoord,
        Derivation.liftKaehlerDifferential_comp_D, hf]
      simp only [Algebra.smul_def, map_mul, map_neg, map_ofNat]
      noncomm_ring⟩

/-- Coefficient of Euler degree minus five for the normalized primitive. -/
theorem poleCoefficient_weight_neg_five (k : ℕ) (Q : GenericSpatialPoly)
    (hQ : Q.IsHomogeneous (6 * k + 1)) :
    eulerDerivation (poleCoefficient k Q) = -(5 : LocalizedRing) * poleCoefficient k Q := by
  simp only [poleCoefficient, eulerDerivation.leibniz, Derivation.map_natCast,
    smul_eq_mul, mul_zero, add_zero, eulerDerivation.leibniz_pow, nsmul_eq_mul,
    Nat.add_sub_cancel, eulerDerivation_inverseF, eulerDerivation_polynomial hQ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- The normalized four-form primitive for a homogeneous numerator. -/
def polePrimitive (k : ℕ) (i : Fin 6) (Q : GenericSpatialPoly)
    (hQ : Q.IsHomogeneous (6 * k + 1)) : eulerForms 4 :=
  coordinateBasicPrimitive i (poleCoefficient k Q) (poleCoefficient_weight_neg_five k Q hQ)

/-- Localized partials on polynomials agree with polynomial differentiation. -/
theorem localizedPartial_polynomial (i : Fin 6) (P : GenericSpatialPoly) :
    localizedPartial i (algebraMap GenericSpatialPoly LocalizedRing P) =
      algebraMap GenericSpatialPoly LocalizedRing (pderiv i P) := by
  change localizedPartialInt i _ = _
  simp only [localizedPartialInt, localizedDerivation_algebraMap, pderivInt_apply]

/-- The derivative of the distinguished inverse in the localized cone. -/
theorem localizedPartial_inverseF (i : Fin 6) :
    localizedPartial i inverseF = -inverseF ^ 2 *
      algebraMap GenericSpatialPoly LocalizedRing (pderiv i genericF) := by
  have hunit : inverseF * algebraMap GenericSpatialPoly LocalizedRing genericF = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf genericF
  rw [(localizedPartial i).leibniz_of_mul_eq_one hunit, localizedPartial_polynomial]
  rfl

/-- Differentiating a factorial-normalized pole coefficient gives precisely the ordinary
Griffiths relation, with no extra factorial. -/
theorem localizedPartial_poleCoefficient (i : Fin 6) (k : ℕ) (Q : GenericSpatialPoly) :
    localizedPartial i (poleCoefficient k Q) = poleCoefficient k (pderiv i Q) -
      poleCoefficient (k + 1) (Q * pderiv i genericF) := by
  simp only [poleCoefficient, (localizedPartial i).leibniz, Derivation.map_natCast,
    smul_eq_mul, mul_zero, add_zero, (localizedPartial i).leibniz_pow, nsmul_eq_mul,
    Nat.add_sub_cancel, localizedPartial_inverseF, localizedPartial_polynomial,
    map_mul]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- Differentiation lowers ordinary homogeneous degree by one. -/
theorem homogeneous_pderiv {P : GenericSpatialPoly} {n : ℕ}
    (hP : P.IsHomogeneous (n + 1)) (i : Fin 6) : (pderiv i P).IsHomogeneous n := by
  intro e he
  rw [coeff_pderiv] at he
  have hcoeff : P.coeff (e + Finsupp.single i 1) ≠ 0 := fun h ↦ he (by simp [h])
  have hd := hP hcoeff
  rw [map_add, Finsupp.weight_single] at hd
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hd
  omega

/-- Homogeneous degree of the higher-pole numerator in a Griffiths relation. -/
theorem poleProduct_homogeneous (k : ℕ) (i : Fin 6) (Q : GenericSpatialPoly)
    (hQ : Q.IsHomogeneous (6 * k + 1)) :
    (Q * pderiv i genericF).IsHomogeneous (6 * (k + 1)) := by
  have hF : (pderiv i genericF).IsHomogeneous 5 := homogeneous_pderiv genericF_homogeneous i
  simpa only [show 6 * k + 1 + 5 = 6 * (k + 1) by omega] using hQ.mul hF

/-- The normalized Griffiths relation is the differential of the actual basic four-form. -/
theorem polePrimitive_diff (k : ℕ) (i : Fin 6) (Q : GenericSpatialPoly)
    (hQ : Q.IsHomogeneous (6 * k + 1)) :
    basicDiff eulerCoord 4 (polePrimitive k i Q hQ) =
      poleTopForm k (pderiv i Q) (homogeneous_pderiv hQ i) -
        poleTopForm (k + 1) (Q * pderiv i genericF) (poleProduct_homogeneous k i Q hQ) := by
  apply Subtype.ext
  apply Subtype.ext
  change deRhamTotalDiff GenericField LocalizedRing
      (poleCoefficient k Q • interiorContraction (partialCoord i) eulerVolume.val) =
        poleCoefficient k (pderiv i Q) • eulerVolume.val -
          poleCoefficient (k + 1) (Q * pderiv i genericF) • eulerVolume.val
  rw [coordinate_griffiths_diff i _ (poleCoefficient_weight_neg_five k Q hQ),
    localizedPartial_poleCoefficient, sub_smul]

/-- Actual four-form differentials vanish in fifth cohomology. -/
theorem eulerTopClass_basicDiff (η : eulerForms 4) :
    eulerTopClass (basicDiff eulerCoord 4 η) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change basicDiff eulerCoord 4 η ∈ eulerComplex.boundaries 5
  exact (eulerComplex.mem_boundaries_succ_iff 4 _).mpr ⟨η, rfl⟩

/-- Homogeneous Griffiths relations hold in actual fifth Euler cohomology. -/
theorem poleClass_relation (k : ℕ) (i : Fin 6) (Q : GenericSpatialPoly)
    (hQ : Q.IsHomogeneous (6 * k + 1)) :
    poleClass (k + 1) (Q * pderiv i genericF) (poleProduct_homogeneous k i Q hQ) =
      poleClass k (pderiv i Q) (homogeneous_pderiv hQ i) := by
  have h := eulerTopClass_basicDiff (polePrimitive k i Q hQ)
  rw [polePrimitive_diff] at h
  have hz : poleClass k (pderiv i Q) (homogeneous_pderiv hQ i) -
      poleClass (k + 1) (Q * pderiv i genericF) (poleProduct_homogeneous k i Q hQ) = 0 :=
    (LinearMap.map_sub eulerTopClass
      (poleTopForm k (pderiv i Q) (homogeneous_pderiv hQ i))
      (poleTopForm (k + 1) (Q * pderiv i genericF) (poleProduct_homogeneous k i Q hQ))).symm.trans h
  exact (sub_eq_zero.mp hz).symm

/-- Homogeneous projection commutes with a spatial derivative with the required shift. -/
theorem homogeneousComponent_pderiv (n : ℕ) (i : Fin 6) (P : GenericSpatialPoly) :
    homogeneousComponent n (pderiv i P) = pderiv i (homogeneousComponent (n + 1) P) := by
  ext e
  rw [coeff_homogeneousComponent, coeff_pderiv, coeff_pderiv, coeff_homogeneousComponent]
  have hdegree : (e + Finsupp.single i 1).degree = e.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  rw [hdegree]
  by_cases h : e.degree = n
  · simp only [h, ite_true]
  · have h' : e.degree + 1 ≠ n + 1 := by omega
    simp only [h, h', ite_false, zero_mul]

/-- Homogeneous projection of the higher-pole numerator selects degree `6k+1` in `Q`. -/
theorem homogeneousComponent_mul_pderivF (k : ℕ) (i : Fin 6) (Q : GenericSpatialPoly) :
    homogeneousComponent (6 * (k + 1)) (Q * pderiv i genericF) =
      homogeneousComponent (6 * k + 1) Q * pderiv i genericF := by
  have hF : (pderiv i genericF).IsHomogeneous 5 := homogeneous_pderiv genericF_homogeneous i
  have h := weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hF
    (by omega : 5 ≤ 6 * (k + 1)) (f := Q)
  simpa only [homogeneousComponent, show 6 * (k + 1) - 5 = 6 * k + 1 by omega] using h

/-- Every defining pole relation maps to zero in actual fifth Euler cohomology. -/
theorem rawGriffithsSymbolMap_relGen (k : ℕ) (i : Fin 6) (Q : GenericSpatialPoly) :
    rawGriffithsSymbolMap (relGen GenericField genericF k i Q) = 0 := by
  let Q' := homogeneousComponent (6 * k + 1) Q
  have hQ' : Q'.IsHomogeneous (6 * k + 1) := homogeneousComponent_isHomogeneous _ _
  have hhigh : poleFormMap (k + 1) (Q * pderiv i genericF) =
      poleTopForm (k + 1) (Q' * pderiv i genericF) (poleProduct_homogeneous k i Q' hQ') := by
    apply Subtype.ext
    apply Subtype.ext
    change poleCoefficient (k + 1)
        (homogeneousComponent (6 * (k + 1)) (Q * pderiv i genericF)) • eulerVolume.val = _
    rw [homogeneousComponent_mul_pderivF]
    rfl
  have hlow : poleFormMap k (pderiv i Q) =
      poleTopForm k (pderiv i Q') (homogeneous_pderiv hQ' i) := by
    apply Subtype.ext
    apply Subtype.ext
    change poleCoefficient k (homogeneousComponent (6 * k) (pderiv i Q)) • eulerVolume.val = _
    rw [homogeneousComponent_pderiv]
    rfl
  rw [relGen, map_sub, rawGriffithsSymbolMap_single, rawGriffithsSymbolMap_single]
  change eulerTopClass (poleFormMap (k + 1) (Q * pderiv i genericF)) -
    eulerTopClass (poleFormMap k (pderiv i Q)) = 0
  rw [hhigh, hlow]
  exact sub_eq_zero.mpr (poleClass_relation k i Q' hQ')

/-- The canonical Griffiths symbol map into actual fifth Euler cohomology.
Factorial normalization occurs once, inside `poleTopForm`. -/
def griffithsSymbolMap : Symbols GenericField genericF →ₗ[GenericField] eulerComplex.H 5 :=
  (relations GenericField genericF).liftQ rawGriffithsSymbolMap (by
    rw [relations, Submodule.span_le]
    rintro _ ⟨k, i, Q, rfl⟩
    exact rawGriffithsSymbolMap_relGen k i Q)

@[simp] theorem griffithsSymbolMap_symbol (k : ℕ) (P : GenericSpatialPoly) :
    griffithsSymbolMap (symbol GenericField genericF k P) =
      poleClass k (homogeneousComponent (6 * k) P)
        (homogeneousComponent_isHomogeneous _ _) :=
  rawGriffithsSymbolMap_single k P

/-- On homogeneous numerators the canonical map is precisely the normalized pole class. -/
theorem griffithsSymbolMap_symbol_homogeneous (k : ℕ) (P : GenericSpatialPoly)
    (hP : P.IsHomogeneous (6 * k)) :
    griffithsSymbolMap (symbol GenericField genericF k P) = poleClass k P hP :=
  rawGriffithsSymbolMap_single_homogeneous k P hP

/-- Extract the scalar coordinate of a six-form by its six successive coordinate contractions. -/
def scalarVolumeCoefficient : DeRhamAlg GenericField LocalizedRing →ₗ[LocalizedRing]
    LocalizedRing where
  toFun ω := (ExteriorAlgebra.algebraMapInv : DeRhamAlg GenericField LocalizedRing →ₐ[LocalizedRing]
    LocalizedRing) (interiorContraction (partialCoord 5)
      (interiorContraction (partialCoord 4) (interiorContraction (partialCoord 3)
        (interiorContraction (partialCoord 2) (interiorContraction (partialCoord 1)
          (interiorContraction (partialCoord 0) ω))))))
  map_add' ω η := by simp only [map_add]
  map_smul' a ω := by simp only [map_smul, RingHom.id_apply]

@[simp] theorem scalarVolumeCoefficient_apply (ω : DeRhamAlg GenericField LocalizedRing) :
    scalarVolumeCoefficient ω = (ExteriorAlgebra.algebraMapInv :
      DeRhamAlg GenericField LocalizedRing →ₐ[LocalizedRing] LocalizedRing)
        (interiorContraction (partialCoord 5)
          (interiorContraction (partialCoord 4) (interiorContraction (partialCoord 3)
            (interiorContraction (partialCoord 2) (interiorContraction (partialCoord 1)
              (interiorContraction (partialCoord 0) ω)))))) := rfl

/-- Scalar extraction restricted to actual six-forms. -/
def coneVolumeCoefficient : deRhamModule GenericField LocalizedRing 6 →ₗ[LocalizedRing]
    LocalizedRing := scalarVolumeCoefficient.comp
      (⋀[LocalizedRing]^6 (KaehlerDifferential GenericField LocalizedRing)).subtype

theorem coneVolumeCoefficient_apply (ω : deRhamModule GenericField LocalizedRing 6) :
    coneVolumeCoefficient ω = scalarVolumeCoefficient ω.val := rfl

/-- A coordinate contraction vanishes on wedges avoiding that coordinate. -/
theorem coordinateContraction_avoiding (i : Fin 6) (p : ℕ) (idx : Fin p → Fin 6)
    (hidx : ∀ j, idx j ≠ i) : interiorContraction (partialCoord i)
      (ExteriorAlgebra.ιMulti LocalizedRing p (fun j ↦ coordinateDifferential (idx j))) = 0 := by
  induction p with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    have h1 : (1 : DeRhamAlg GenericField LocalizedRing) =
        algebraMap LocalizedRing (DeRhamAlg GenericField LocalizedRing) 1 := by simp
    rw [h1, interiorContraction_algebraMap]
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, interiorContraction_mul,
      interiorContraction_ι, partialCoord_coordinate, ite_eq_right (hidx 0), map_zero,
      zero_mul, zero_add]
    have ht := ih (Matrix.vecTail idx) (fun j ↦ hidx j.succ)
    change interiorContraction (partialCoord i) (ExteriorAlgebra.ιMulti LocalizedRing p
      (Matrix.vecTail (fun j ↦ coordinateDifferential (idx j)))) = 0 at ht
    rw [ht, mul_zero]

/-- Contracting the first differential removes it when all remaining coordinates differ. -/
theorem coordinateContraction_head (i : Fin 6) (p : ℕ) (idx : Fin (p + 1) → Fin 6)
    (hfirst : idx 0 = i) (htail : ∀ j : Fin p, idx j.succ ≠ i) :
    interiorContraction (partialCoord i)
      (ExteriorAlgebra.ιMulti LocalizedRing (p + 1)
        (fun j ↦ coordinateDifferential (idx j))) =
    ExteriorAlgebra.ιMulti LocalizedRing p
      (fun j ↦ coordinateDifferential (idx j.succ)) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, interiorContraction_mul, interiorContraction_ι,
    partialCoord_coordinate, ite_eq_left hfirst, map_one, one_mul]
  have ht := coordinateContraction_avoiding i p (Matrix.vecTail idx) htail
  change interiorContraction (partialCoord i) (ExteriorAlgebra.ιMulti LocalizedRing p
    (Matrix.vecTail (fun j ↦ coordinateDifferential (idx j)))) = 0 at ht
  rw [ht, mul_zero, add_zero]
  rfl

/-- The cone volume has scalar coefficient one, with the specified contraction order. -/
theorem coneVolumeCoefficient_volume : coneVolumeCoefficient coneVolume = 1 := by
  have h0 := coordinateContraction_head 0 5 (fun j ↦ j) rfl
    (by intro j; fin_cases j <;> decide)
  have h1 := coordinateContraction_head 1 4 (fun j ↦ j.succ) rfl
    (by intro j; fin_cases j <;> decide)
  have h2 := coordinateContraction_head 2 3 (fun j ↦ j.succ.succ) rfl
    (by intro j; fin_cases j <;> decide)
  have h3 := coordinateContraction_head 3 2 (fun j ↦ j.succ.succ.succ) rfl
    (by intro j; fin_cases j <;> decide)
  have h4 := coordinateContraction_head 4 1 (fun j ↦ j.succ.succ.succ.succ) rfl
    (by intro j; fin_cases j; decide)
  have h5 := coordinateContraction_head 5 0 (fun j ↦ j.succ.succ.succ.succ.succ) rfl
    (by intro j; exact Fin.elim0 j)
  have h01 := (congrArg (interiorContraction (partialCoord 1)) h0).trans h1
  have h012 := (congrArg (interiorContraction (partialCoord 2)) h01).trans h2
  have h0123 := (congrArg (interiorContraction (partialCoord 3)) h012).trans h3
  have h01234 := (congrArg (interiorContraction (partialCoord 4)) h0123).trans h4
  have h012345 := (congrArg (interiorContraction (partialCoord 5)) h01234).trans h5
  have hnorm := h012345.trans (ExteriorAlgebra.ιMulti_zero_apply (R := LocalizedRing) _)
  have heval := (congrArg (ExteriorAlgebra.algebraMapInv :
      DeRhamAlg GenericField LocalizedRing →ₐ[LocalizedRing] LocalizedRing) hnorm).trans
        (map_one (ExteriorAlgebra.algebraMapInv :
          DeRhamAlg GenericField LocalizedRing →ₐ[LocalizedRing] LocalizedRing))
  have hscalar := (scalarVolumeCoefficient_apply
    (ExteriorAlgebra.ιMulti LocalizedRing 6 coordinateDifferential)).trans heval
  have hvolume : coneVolume.val =
      ExteriorAlgebra.ιMulti LocalizedRing 6 coordinateDifferential := rfl
  exact (coneVolumeCoefficient_apply coneVolume).trans
    ((congrArg scalarVolumeCoefficient hvolume).trans hscalar)

private theorem six_orderEmbedding_eq_id (e : Fin 6 ↪o Fin 6) : (e : Fin 6 → Fin 6) = id :=
  e.strictMono.eq_id

/-- Every ordered top wedge of the six coordinate differentials is the cone volume. -/
theorem top_coordinate_family_eq_volume (s : Set.powersetCard (Fin 6) 6) :
    exteriorPower.ιMulti_family LocalizedRing 6 coordinateDifferential s = coneVolume := by
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti LocalizedRing 6
      (coordinateDifferential ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
        ExteriorAlgebra.ιMulti LocalizedRing 6 coordinateDifferential
  rw [six_orderEmbedding_eq_id]
  rfl

/-- The cone volume spans the module of six-forms. -/
theorem coneVolume_span : Submodule.span LocalizedRing ({coneVolume} :
    Set (deRhamModule GenericField LocalizedRing 6)) = ⊤ := by
  apply top_unique
  rw [← exteriorPower.ιMulti_family_span_of_span LocalizedRing
    (n := 6) coordinateDifferential_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  rw [top_coordinate_family_eq_volume]
  exact Submodule.subset_span (Set.mem_singleton coneVolume)

/-- Scalar extraction reconstructs every actual cone six-form. -/
theorem coneVolumeCoefficient_reconstruct (ω : deRhamModule GenericField LocalizedRing 6) :
    coneVolumeCoefficient ω • coneVolume = ω := by
  have hω : ω ∈ Submodule.span LocalizedRing ({coneVolume} :
      Set (deRhamModule GenericField LocalizedRing 6)) := by rw [coneVolume_span]; trivial
  induction hω using Submodule.span_induction with
  | mem ω hω =>
    rw [Set.mem_singleton_iff] at hω
    rw [hω, coneVolumeCoefficient_volume, one_smul]
  | zero => rw [map_zero, zero_smul]
  | add ω η _ _ hω hη => rw [map_add, add_smul, hω, hη]
  | smul a ω _ hω => rw [map_smul, smul_assoc, hω]

/-- Wedge with the Euler-dual one-form, then extract the cone-volume coordinate. -/
def eulerVolumeCoefficient : deRhamModule GenericField LocalizedRing 5 →ₗ[LocalizedRing]
    LocalizedRing :=
  coneVolumeCoefficient.comp ((deRhamWedge GenericField LocalizedRing 1 5)
    ⟨ExteriorAlgebra.ι LocalizedRing eulerDualOne, by simp⟩)

/-- The Euler-dual one-form wedges the Euler volume back to the cone volume. -/
theorem dualOne_wedge_eulerVolume :
    ExteriorAlgebra.ι LocalizedRing eulerDualOne * eulerVolume.val = coneVolume.val := by
  have hseven := deRhamModule_subsingleton_of_gt_six 7 (by decide)
  have hmem : ExteriorAlgebra.ι LocalizedRing eulerDualOne * coneVolume.val ∈
      ⋀[LocalizedRing]^7 (KaehlerDifferential GenericField LocalizedRing) :=
    SetLike.GradedMul.mul_mem (show ExteriorAlgebra.ι LocalizedRing eulerDualOne ∈
      ⋀[LocalizedRing]^1 (KaehlerDifferential GenericField LocalizedRing) by simp)
      coneVolume.property
  have hmul : ExteriorAlgebra.ι LocalizedRing eulerDualOne * coneVolume.val = 0 :=
    congrArg Subtype.val (hseven.elim ⟨_, hmem⟩ 0)
  have h := congrArg (interiorContraction eulerCoord) hmul
  rw [interiorContraction_mul, interiorContraction_ι, eulerCoord_dualOne, map_one,
    one_mul, deRhamParity_ι, neg_mul, map_zero] at h
  exact (sub_eq_zero.mp h).symm

/-- The Euler volume has scalar coefficient one. -/
theorem eulerVolumeCoefficient_volume : eulerVolumeCoefficient eulerVolume = 1 := by
  have h : deRhamWedge GenericField LocalizedRing 1 5
      ⟨ExteriorAlgebra.ι LocalizedRing eulerDualOne, by simp⟩ eulerVolume = coneVolume :=
    Subtype.ext dualOne_wedge_eulerVolume
  change coneVolumeCoefficient (deRhamWedge GenericField LocalizedRing 1 5
    ⟨ExteriorAlgebra.ι LocalizedRing eulerDualOne, by simp⟩ eulerVolume) = 1
  exact (congrArg coneVolumeCoefficient h).trans coneVolumeCoefficient_volume

/-- Scalar extraction from an Euler-volume multiple is exact. -/
theorem eulerVolumeCoefficient_smul (f : LocalizedRing) :
    eulerVolumeCoefficient (f • eulerVolume) = f := by
  rw [map_smul, eulerVolumeCoefficient_volume, smul_eq_mul, mul_one]

/-- Every horizontal five-form has a unique scalar coefficient in the Euler volume. -/
theorem eulerVolumeCoefficient_reconstruct (ω : deRhamModule GenericField LocalizedRing 5)
    (hω : interiorContraction eulerCoord ω.val = 0) :
    eulerVolumeCoefficient ω • eulerVolume = ω := by
  let η := deRhamWedge GenericField LocalizedRing 1 5
    ⟨ExteriorAlgebra.ι LocalizedRing eulerDualOne, by simp⟩ ω
  have hη := congrArg (fun γ : deRhamModule GenericField LocalizedRing 6 ↦
    interiorContraction eulerCoord γ.val) (coneVolumeCoefficient_reconstruct η)
  change interiorContraction eulerCoord
      (eulerVolumeCoefficient ω • coneVolume.val) =
        interiorContraction eulerCoord (ExteriorAlgebra.ι LocalizedRing eulerDualOne * ω.val) at hη
  rw [map_smul, interiorContraction_mul, interiorContraction_ι, eulerCoord_dualOne,
    map_one, one_mul, hω, mul_zero, add_zero] at hη
  exact Subtype.ext hη

/-- The canonical scalar coefficient of a basic top form, before quotienting by exact forms. -/
def basicTopCoefficient : eulerForms 5 →ₗ[GenericField] LocalizedRing :=
  (eulerVolumeCoefficient.restrictScalars GenericField).comp (basicForms eulerCoord 5).subtype

/-- The scalar map to the rational quotient on actual basic five-forms. Descending this
map to cohomology requires proving that it kills basic four-form differentials. -/
def basicTopToRationalQuot : eulerForms 5 →ₗ[GenericField] RationalQuotient genericF :=
  (divRange GenericField ⊔ regularSubmodule genericF).mkQ.comp
    ((awayToRat genericF genericF_ne_zero).toLinearMap.comp basicTopCoefficient)

/-- On normalized homogeneous poles the form-level comparison has the exact factorial. -/
theorem basicTopToRationalQuot_poleTopForm (k : ℕ) (P : GenericSpatialPoly)
    (hP : P.IsHomogeneous (6 * k)) :
    basicTopToRationalQuot (poleTopForm k P hP) =
      rationalRealize genericF genericF_ne_zero (symbol GenericField genericF k P) := by
  change (divRange GenericField ⊔ regularSubmodule genericF).mkQ
      (awayToRat genericF genericF_ne_zero
        (eulerVolumeCoefficient (poleCoefficient k P • eulerVolume))) = _
  rw [eulerVolumeCoefficient_smul, poleCoefficient_toRational, rawRationalRealize_single,
    rationalRealize_symbol]
  rfl

/-- Coordinate cotangent functionals reconstruct every localized one-form. -/
theorem coordinateDifferential_expansion
    (ω : KaehlerDifferential GenericField LocalizedRing) :
    ∑ i : Fin 6, partialCoord i ω • coordinateDifferential i = ω := by
  have hω : ω ∈ Submodule.span LocalizedRing (Set.range coordinateDifferential) := by
    rw [coordinateDifferential_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨j, rfl⟩ := hω
    simp [partialCoord_coordinate]
  | zero => simp
  | add ω η _ _ hω hη =>
    simp only [map_add, add_smul, Finset.sum_add_distrib, hω, hη]
  | smul a ω _ hω =>
    simp only [map_smul, smul_assoc, ← Finset.smul_sum, hω]

/-- The coordinate exterior degree operator `∑ dzᵢ ∧ ιᵢ`. -/
def contractionTrace : DeRhamAlg GenericField LocalizedRing →ₗ[LocalizedRing]
    DeRhamAlg GenericField LocalizedRing where
  toFun ω := ∑ i : Fin 6, ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i) *
    interiorContraction (partialCoord i) ω
  map_add' ω η := by simp [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a ω := by
    simp only [map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

/-- The degree operator acts as the identity on one-forms. -/
theorem contractionTrace_ι (ω : KaehlerDifferential GenericField LocalizedRing) :
    contractionTrace (ExteriorAlgebra.ι LocalizedRing ω) = ExteriorAlgebra.ι LocalizedRing ω := by
  have h := congrArg (ExteriorAlgebra.ι LocalizedRing) (coordinateDifferential_expansion ω)
  rw [map_sum] at h
  simp only [map_smul, Algebra.smul_def] at h
  change (∑ i : Fin 6, ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i) *
    interiorContraction (partialCoord i) (ExteriorAlgebra.ι LocalizedRing ω)) = _
  simp only [interiorContraction_ι]
  calc
    _ = ∑ i : Fin 6, algebraMap LocalizedRing (DeRhamAlg GenericField LocalizedRing)
        (partialCoord i ω) * ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Algebra.commutes _ _).symm
    _ = _ := h

/-- The degree operator kills scalar zero-forms. -/
theorem contractionTrace_algebraMap (a : LocalizedRing) :
    contractionTrace (algebraMap LocalizedRing (DeRhamAlg GenericField LocalizedRing) a) = 0 := by
  simp [contractionTrace]

/-- The coordinate exterior degree operator is an ordinary degree-zero derivation. -/
theorem contractionTrace_mul (ω η : DeRhamAlg GenericField LocalizedRing) :
    contractionTrace (ω * η) = contractionTrace ω * η + ω * contractionTrace η := by
  change (∑ i : Fin 6, ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i) *
      interiorContraction (partialCoord i) (ω * η)) =
    (∑ i : Fin 6, ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i) *
      interiorContraction (partialCoord i) ω) * η +
    ω * ∑ i : Fin 6, ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i) *
      interiorContraction (partialCoord i) η
  simp only [interiorContraction_mul, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact (mul_assoc _ _ _).symm
  · apply Finset.sum_congr rfl
    intro i _
    have h := deRhamParity_mul_ι_comm GenericField LocalizedRing
      (deRhamParity GenericField LocalizedRing ω) (coordinateDifferential i)
    rw [deRhamParity_apply_self] at h
    calc
      _ = (ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i) *
          deRhamParity GenericField LocalizedRing ω) *
            interiorContraction (partialCoord i) η := (mul_assoc _ _ _).symm
      _ = (ω * ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i)) *
          interiorContraction (partialCoord i) η := congrArg (fun z ↦ z * _) h.symm
      _ = _ := mul_assoc _ _ _

/-- The degree operator counts factors in an arbitrary wedge. -/
theorem contractionTrace_wedge (p : ℕ)
    (v : Fin p → KaehlerDifferential GenericField LocalizedRing) :
    contractionTrace (ExteriorAlgebra.ιMulti LocalizedRing p v) =
      p • ExteriorAlgebra.ιMulti LocalizedRing p v := by
  induction p with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, zero_smul]
    simpa only [map_one] using contractionTrace_algebraMap 1
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, contractionTrace_mul, contractionTrace_ι,
      ih (Matrix.vecTail v), mul_smul_comm, add_nsmul, one_nsmul]
    exact add_comm _ _

/-- The degree operator acts by `p` on the actual module of `p`-forms. -/
theorem contractionTrace_degree {p : ℕ} {ω : DeRhamAlg GenericField LocalizedRing}
    (hω : ω ∈ ⋀[LocalizedRing]^p (KaehlerDifferential GenericField LocalizedRing)) :
    contractionTrace ω = p • ω := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree LocalizedRing p] at hω
  induction hω using Submodule.span_induction with
  | mem ω hω => obtain ⟨v, rfl⟩ := hω; exact contractionTrace_wedge p v
  | zero => simp
  | add ω η _ _ hω hη => rw [map_add, hω, hη, nsmul_add]
  | smul a ω _ hω => rw [map_smul, hω, smul_comm]

/-- Constant coordinate contraction of the cone volume as a five-form. -/
def coneFiveContraction (i : Fin 6) : deRhamModule GenericField LocalizedRing 5 :=
  ⟨interiorContraction (partialCoord i) coneVolume.val,
    interiorContraction_mem_exteriorPower (partialCoord i) coneVolume.property⟩

/-- The coefficient of a five-form against the `i`-th coordinate contraction. -/
def coneFiveCoefficient (i : Fin 6) : deRhamModule GenericField LocalizedRing 5 →ₗ[LocalizedRing]
    LocalizedRing :=
  coneVolumeCoefficient.comp ((deRhamWedge GenericField LocalizedRing 1 5)
    ⟨ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i), by simp⟩)

/-- Actual five-forms decompose into the six constant coordinate contractions of the cone volume. -/
theorem coneFiveCoefficient_reconstruct (ω : deRhamModule GenericField LocalizedRing 5) :
    ∑ i : Fin 6, coneFiveCoefficient i ω • coneFiveContraction i = ω := by
  apply Subtype.ext
  change (∑ i : Fin 6, coneFiveCoefficient i ω •
    interiorContraction (partialCoord i) coneVolume.val) = ω.val
  have hi (i : Fin 6) : coneFiveCoefficient i ω •
      interiorContraction (partialCoord i) coneVolume.val =
        interiorContraction (partialCoord i)
          (ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i) * ω.val) := by
    have h := congrArg (fun γ : deRhamModule GenericField LocalizedRing 6 ↦
      interiorContraction (partialCoord i) γ.val) (coneVolumeCoefficient_reconstruct
        (deRhamWedge GenericField LocalizedRing 1 5
          ⟨ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i), by simp⟩ ω))
    change interiorContraction (partialCoord i) (coneFiveCoefficient i ω • coneVolume.val) = _ at h
    rw [map_smul] at h
    exact h
  calc
    _ = ∑ i : Fin 6, interiorContraction (partialCoord i)
        (ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i) * ω.val) :=
      Finset.sum_congr rfl (fun i _ ↦ hi i)
    _ = ∑ i : Fin 6, (ω.val - ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i) *
        interiorContraction (partialCoord i) ω.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [interiorContraction_mul, interiorContraction_ι, partialCoord_coordinate,
        ite_eq_left rfl, map_one, one_mul, deRhamParity_ι, neg_mul]
      rw [sub_eq_add_neg]
    _ = 6 • ω.val - contractionTrace ω.val := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rfl
    _ = ω.val := by rw [contractionTrace_degree ω.property]; abel

/-- The one-form dual to Euler is itself Euler-invariant. -/
theorem eulerDualOne_invariant : lieDeriv eulerCoord
    (ExteriorAlgebra.ι LocalizedRing eulerDualOne) = 0 := by
  let a := algebraMap GenericField LocalizedRing ((6 : GenericField)⁻¹) * inverseF
  have ha : eulerDerivation a = -(6 : LocalizedRing) * a := by
    simp only [a, eulerDerivation.leibniz, Derivation.map_algebraMap,
      eulerDerivation_inverseF, smul_eq_mul]
    ring
  have hD : lieDeriv eulerCoord (ExteriorAlgebra.ι LocalizedRing
      (KaehlerDifferential.D GenericField LocalizedRing
        (algebraMap GenericSpatialPoly LocalizedRing genericF))) =
      (6 : GenericField) • ExteriorAlgebra.ι LocalizedRing
        (KaehlerDifferential.D GenericField LocalizedRing
          (algebraMap GenericSpatialPoly LocalizedRing genericF)) := by
    rw [lieDeriv_ι_D, eulerCoord, Derivation.liftKaehlerDifferential_comp_D,
      eulerDerivation_polynomial genericF_homogeneous, Derivation.leibniz,
      Derivation.map_natCast, smul_zero, add_zero, map_smul]
    simp only [Algebra.smul_def, map_ofNat, Nat.cast_ofNat]
  change lieDeriv eulerCoord (ExteriorAlgebra.ι LocalizedRing
    (a • KaehlerDifferential.D GenericField LocalizedRing
      (algebraMap GenericSpatialPoly LocalizedRing genericF))) = 0
  rw [map_smul, lieDeriv_smul, hD, eulerCoord,
    Derivation.liftKaehlerDifferential_comp_D, ha]
  simp only [Algebra.smul_def, map_mul, map_neg, map_ofNat]
  noncomm_ring

/-- The coefficients of an invariant five-form in the constant cone basis have weight `-5`. -/
theorem coneFiveCoefficient_weight (α : deRhamModule GenericField LocalizedRing 5)
    (hα : lieDeriv eulerCoord α.val = 0) (i : Fin 6) :
    eulerDerivation (coneFiveCoefficient i α) = -(5 : LocalizedRing) * coneFiveCoefficient i α := by
  let f := coneFiveCoefficient i α
  let γ := deRhamWedge GenericField LocalizedRing 1 5
    ⟨ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i), by simp⟩ α
  have hcoordinate : lieDeriv eulerCoord
      (ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i)) =
        ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i) := by
    rw [coordinateDifferential, lieDeriv_ι_D, eulerCoord_D_X]
  have hγ : lieDeriv eulerCoord γ.val = γ.val := by
    change lieDeriv eulerCoord (ExteriorAlgebra.ι LocalizedRing
      (coordinateDifferential i) * α.val) = _
    rw [lieDeriv_mul, hcoordinate, hα, mul_zero, add_zero]
    rfl
  have hrep : f • coneVolume.val = γ.val :=
    congrArg Subtype.val (coneVolumeCoefficient_reconstruct γ)
  have h := congrArg (lieDeriv eulerCoord) hrep
  have hvolume := eulerLie_coordinate_wedge 6 (fun j ↦ j)
  change lieDeriv eulerCoord coneVolume.val = (6 : GenericField) • coneVolume.val at hvolume
  rw [lieDeriv_smul, hvolume, hγ] at h
  rw [eulerCoord, Derivation.liftKaehlerDifferential_comp_D] at h
  have heq : (eulerDerivation f + 6 * f) • coneVolume = f • coneVolume := by
    apply Subtype.ext
    calc
      _ = eulerDerivation f • coneVolume.val + f • ((6 : GenericField) • coneVolume.val) := by
        change (eulerDerivation f + 6 * f) • coneVolume.val = _
        simp only [Algebra.smul_def, map_add, map_mul, map_ofNat]
        noncomm_ring
      _ = γ.val := h
      _ = _ := hrep.symm
  have hc := congrArg coneVolumeCoefficient heq
  simp only [map_smul, coneVolumeCoefficient_volume, smul_eq_mul, mul_one] at hc
  calc
    _ = f - 6 * f := eq_sub_of_add_eq hc
    _ = _ := by ring

/-- Wedge a basic four-form with the Euler-dual one-form. -/
def primitiveFiveForm (η : eulerForms 4) : deRhamModule GenericField LocalizedRing 5 :=
  deRhamWedge GenericField LocalizedRing 1 4
    ⟨ExteriorAlgebra.ι LocalizedRing eulerDualOne, by simp⟩ η.val

/-- The five-form used to recover a basic primitive is invariant. -/
theorem primitiveFiveForm_invariant (η : eulerForms 4) :
    lieDeriv eulerCoord (primitiveFiveForm η).val = 0 := by
  change lieDeriv eulerCoord (ExteriorAlgebra.ι LocalizedRing eulerDualOne * η.val.val) = 0
  rw [lieDeriv_mul, eulerDualOne_invariant, η.property.2, zero_mul, mul_zero, add_zero]

/-- Coefficients expressing a basic four-form in coordinate Griffiths primitives. -/
def primitiveCoefficient (η : eulerForms 4) (i : Fin 6) : LocalizedRing :=
  -coneFiveCoefficient i (primitiveFiveForm η)

/-- The recovered primitive coefficients have exactly the required Euler degree. -/
theorem primitiveCoefficient_weight (η : eulerForms 4) (i : Fin 6) :
    eulerDerivation (primitiveCoefficient η i) =
      -(5 : LocalizedRing) * primitiveCoefficient η i := by
  rw [primitiveCoefficient, map_neg,
    coneFiveCoefficient_weight _ (primitiveFiveForm_invariant η) i]
  ring

/-- Every actual basic four-form is a sum of the six coordinate Griffiths primitives. -/
theorem basicPrimitive_decomposition (η : eulerForms 4) : η =
    ∑ i : Fin 6, coordinateBasicPrimitive i (primitiveCoefficient η i)
      (primitiveCoefficient_weight η i) := by
  have h := congrArg (fun α : deRhamModule GenericField LocalizedRing 5 ↦
    interiorContraction eulerCoord α.val) (coneFiveCoefficient_reconstruct (primitiveFiveForm η))
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h
  have hright : interiorContraction eulerCoord (primitiveFiveForm η).val = η.val.val := by
    change interiorContraction eulerCoord
      (ExteriorAlgebra.ι LocalizedRing eulerDualOne * η.val.val) = _
    rw [interiorContraction_mul, interiorContraction_ι, eulerCoord_dualOne, map_one,
      one_mul, η.property.1, mul_zero, add_zero]
  have hsum := h.trans hright
  apply Subtype.ext
  apply Subtype.ext
  change η.val.val = ∑ i : Fin 6, primitiveCoefficient η i •
    interiorContraction (partialCoord i) eulerVolume.val
  apply hsum.symm.trans
  apply Finset.sum_congr rfl
  intro i _
  change coneFiveCoefficient i (primitiveFiveForm η) •
      interiorContraction eulerCoord (interiorContraction (partialCoord i) coneVolume.val) = _
  rw [interiorContraction_anticommute, smul_neg]
  exact (neg_smul (coneFiveCoefficient i (primitiveFiveForm η))
    (interiorContraction (partialCoord i) eulerVolume.val)).symm

/-- Spatial differentiation commutes with the principal-localization map to rational functions. -/
theorem localizedPartial_awayToRat (i : Fin 6) (z : LocalizedRing) :
    awayToRat genericF genericF_ne_zero (localizedPartial i z) =
      spatialPartial GenericField i (awayToRat genericF genericF_ne_zero z) := by
  obtain ⟨⟨P, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers genericF) z
  have h1 := congrArg (fun x ↦ spatialPartial GenericField i
    (awayToRat genericF genericF_ne_zero x)) ht
  simp only [map_mul, awayToRat_algebraMap, spatialPartial_mul,
    spatialPartial_algebraMap] at h1
  have h2 := congrArg (fun x ↦ awayToRat genericF genericF_ne_zero (localizedPartial i x)) ht
  simp only [(localizedPartial i).leibniz, smul_eq_mul, map_add, map_mul,
    localizedPartial_polynomial, awayToRat_algebraMap] at h2
  have hu := (IsLocalization.map_units LocalizedRing t).map
    (awayToRat genericF genericF_ne_zero).toRingHom
  have hs : algebraMap GenericSpatialPoly GenericSpatialRat t.val ≠ 0 := by
    have hs' : awayToRat genericF genericF_ne_zero
        (algebraMap GenericSpatialPoly LocalizedRing t.val) ≠ 0 := hu.ne_zero
    rw [awayToRat_algebraMap] at hs'
    exact hs'
  exact (mul_left_cancel₀ hs (add_left_cancel (h1.trans h2.symm))).symm

theorem basicTopCoefficient_apply (ω : eulerForms 5) :
    basicTopCoefficient ω = eulerVolumeCoefficient ω.val := rfl

theorem basicTopToRationalQuot_apply (ω : eulerForms 5) :
    basicTopToRationalQuot ω = (divRange GenericField ⊔ regularSubmodule genericF).mkQ
      (awayToRat genericF genericF_ne_zero (basicTopCoefficient ω)) := rfl

/-- The scalar coefficient of the differential of a basic coordinate primitive. -/
theorem basicTopCoefficient_coordinate_diff (i : Fin 6) (f : LocalizedRing)
    (hf : eulerDerivation f = -(5 : LocalizedRing) * f) :
    basicTopCoefficient (basicDiff eulerCoord 4 (coordinateBasicPrimitive i f hf)) =
      localizedPartial i f := by
  have hform : (basicDiff eulerCoord 4 (coordinateBasicPrimitive i f hf)).val =
      localizedPartial i f • eulerVolume := by
    apply Subtype.ext
    change deRhamTotalDiff GenericField LocalizedRing
      (f • interiorContraction (partialCoord i) eulerVolume.val) =
        localizedPartial i f • eulerVolume.val
    exact coordinate_griffiths_diff i f hf
  exact (basicTopCoefficient_apply _).trans
    ((congrArg eulerVolumeCoefficient hform).trans (eulerVolumeCoefficient_smul _))

/-- The rational comparison kills the differential of each coordinate Griffiths primitive. -/
theorem basicTopToRationalQuot_coordinate_diff (i : Fin 6) (f : LocalizedRing)
    (hf : eulerDerivation f = -(5 : LocalizedRing) * f) :
    basicTopToRationalQuot (basicDiff eulerCoord 4 (coordinateBasicPrimitive i f hf)) = 0 := by
  have hdiv : awayToRat genericF genericF_ne_zero (localizedPartial i f) ∈
      divRange GenericField := by
    refine ⟨Pi.single i (awayToRat genericF genericF_ne_zero f), ?_⟩
    change QcrSymbols.div (Pi.single i (awayToRat genericF genericF_ne_zero f)) = _
    rw [QcrSymbols.div, Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same]
      exact (localizedPartial_awayToRat i f).symm
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  have hz : (divRange GenericField ⊔ regularSubmodule genericF).mkQ
      (awayToRat genericF genericF_ne_zero (localizedPartial i f)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      ((show divRange GenericField ≤ divRange GenericField ⊔ regularSubmodule genericF from
        le_sup_left) hdiv)
  exact (basicTopToRationalQuot_apply _).trans
    ((congrArg (fun a ↦ (divRange GenericField ⊔ regularSubmodule genericF).mkQ
      (awayToRat genericF genericF_ne_zero a))
        (basicTopCoefficient_coordinate_diff i f hf)).trans hz)

/-- Every exact basic five-form maps to an actual rational divergence. -/
theorem basicTopToRationalQuot_basicDiff (η : eulerForms 4) :
    basicTopToRationalQuot (basicDiff eulerCoord 4 η) = 0 := by
  calc
    _ = basicTopToRationalQuot (basicDiff eulerCoord 4
        (∑ i : Fin 6, coordinateBasicPrimitive i (primitiveCoefficient η i)
          (primitiveCoefficient_weight η i))) :=
      congrArg (fun ξ ↦ basicTopToRationalQuot (basicDiff eulerCoord 4 ξ))
        (basicPrimitive_decomposition η)
    _ = ∑ i : Fin 6, basicTopToRationalQuot (basicDiff eulerCoord 4
        (coordinateBasicPrimitive i (primitiveCoefficient η i)
          (primitiveCoefficient_weight η i))) := by simp only [map_sum]
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ basicTopToRationalQuot_coordinate_diff i _ _

/-- Canonical comparison from actual fifth Euler cohomology to the rational quotient.
Well-definedness is proved by decomposing every basic primitive into coordinate primitives. -/
def eulerH5ToRationalQuot : eulerComplex.H 5 →ₗ[GenericField] RationalQuotient genericF :=
  (eulerComplex.boundariesInCycles 5).liftQ
    (basicTopToRationalQuot.comp (eulerComplex.cycles 5).subtype) (by
      rintro ⟨ω, hω⟩ hbound
      change basicTopToRationalQuot ω = 0
      have hb : ω ∈ eulerComplex.boundaries 5 := hbound
      obtain ⟨η, hη⟩ : ∃ η : eulerForms 4, basicDiff eulerCoord 4 η = ω :=
        (eulerComplex.mem_boundaries_succ_iff 4 ω).mp hb
      exact (congrArg basicTopToRationalQuot hη).symm.trans (basicTopToRationalQuot_basicDiff η))

@[simp] theorem eulerH5ToRationalQuot_eulerTopClass (ω : eulerForms 5) :
    eulerH5ToRationalQuot (eulerTopClass ω) = basicTopToRationalQuot ω := rfl

/-- The exact comparison triangle on homogeneous pole symbols. -/
theorem eulerH5ToRationalQuot_symbol (k : ℕ) (P : GenericSpatialPoly)
    (hP : P.IsHomogeneous (6 * k)) :
    eulerH5ToRationalQuot (griffithsSymbolMap (symbol GenericField genericF k P)) =
      rationalRealize genericF genericF_ne_zero (symbol GenericField genericF k P) := by
  rw [griffithsSymbolMap_symbol_homogeneous k P hP]
  change eulerH5ToRationalQuot (eulerTopClass (poleTopForm k P hP)) = _
  rw [eulerH5ToRationalQuot_eulerTopClass]
  exact basicTopToRationalQuot_poleTopForm k P hP

/-- The exact rational-realization triangle on the 168-dimensional orbit frame. -/
theorem eulerH5ToRationalQuot_vectorRealize (v : Label → GenericField) :
    eulerH5ToRationalQuot (griffithsSymbolMap (vectorRealize genericF v)) =
      rationalRealize genericF genericF_ne_zero (vectorRealize genericF v) := by
  simp only [vectorRealize_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg (fun x ↦ v s • x)
  apply eulerH5ToRationalQuot_symbol
  have h := orbit_homogeneous GenericField (labelTuple s) (labelTuple_pairedEven s)
  rw [weight_character _ 1 (labelTuple_odd s) (labelTuple_pairedEven s), labelTuple_deg s] at h
  exact homogeneous_of_hg h

end Euler

/-- Canonical normalized Griffiths symbol map, exposed at the bridge namespace. -/
abbrev griffithsSymbolMap : Symbols GenericField genericF →ₗ[GenericField]
    Euler.eulerComplex.H 5 := Euler.griffithsSymbolMap

/-- Canonical comparison to the rational realization quotient. -/
abbrev eulerH5ToRationalQuot : Euler.eulerComplex.H 5 →ₗ[GenericField]
    RationalQuotient genericF := Euler.eulerH5ToRationalQuot

/-- The 168-dimensional orbit frame map into actual fifth Euler cohomology. -/
abbrev griffithsFrame : (Label → GenericField) →ₗ[GenericField] Euler.eulerComplex.H 5 :=
  griffithsSymbolMap.comp (vectorRealize genericF)

/-- The finite frame represents all homogeneous paired-exchange pole classes. Identifying
this image with a character eigenspace requires the geometric symmetry action. -/
theorem range_griffithsFrame_eq_homogeneousPoleSector :
    LinearMap.range (griffithsSymbolMap.comp (vectorRealize genericF)) =
      chiSymbols.map griffithsSymbolMap := by
  rw [LinearMap.range_comp, range_vectorRealize_eq_chiSymbols]

/-- Exact compatibility of the two canonical maps on the orbit frame. -/
theorem rational_triangle (v : Label → GenericField) :
    eulerH5ToRationalQuot (griffithsSymbolMap (vectorRealize genericF v)) =
      rationalRealize genericF genericF_ne_zero (vectorRealize genericF v) :=
  Euler.eulerH5ToRationalQuot_vectorRealize v

/-- Every vector representing zero Euler cohomology belongs to the actual rational frame kernel. -/
theorem griffithsFrame_kernel_le_genericFrameKernel :
    LinearMap.ker (griffithsSymbolMap.comp (vectorRealize genericF)) ≤ genericFrameKernel := by
  intro v hv
  have hcoh : griffithsSymbolMap (vectorRealize genericF v) = 0 := hv
  change rationalRealize genericF genericF_ne_zero (vectorRealize genericF v) = 0
  calc
    _ = eulerH5ToRationalQuot (griffithsSymbolMap (vectorRealize genericF v)) :=
      (rational_triangle v).symm
    _ = 0 := by rw [hcoh, map_zero]

namespace Euler

open HodgeComputer.CechDeRham

universe u v

section BasicFunctoriality

variable {K : Type u} {A B : Type v} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]

/-- Contraction is natural under a map intertwining the cotangent functionals. -/
theorem interiorContraction_natural (f : A →ₐ[K] B)
    (φ : KaehlerDifferential K A →ₗ[A] A) (ψ : KaehlerDifferential K B →ₗ[B] B)
    (hf : ∀ ω, ψ (kaehlerMap f ω) = f (φ ω)) (x : DeRhamAlg K A) :
    interiorContraction ψ (deRhamAlgMap f x) =
      deRhamAlgMap f (interiorContraction φ x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => simp
  | ι ω => simp [hf]
  | add x y hx hy => simp [map_add, hx, hy]
  | mul x y hx hy =>
    simp only [map_mul, interiorContraction_mul, map_add, hx, hy,
      deRhamAlgMap_parity]

/-- Cartan's Lie derivative is natural under the same compatibility. -/
theorem lieDeriv_natural (f : A →ₐ[K] B)
    (φ : KaehlerDifferential K A →ₗ[A] A) (ψ : KaehlerDifferential K B →ₗ[B] B)
    (hf : ∀ ω, ψ (kaehlerMap f ω) = f (φ ω)) (x : DeRhamAlg K A) :
    lieDeriv ψ (deRhamAlgMap f x) = deRhamAlgMap f (lieDeriv φ x) := by
  simp only [lieDeriv_apply, map_add, ← deRhamAlgMap_totalDiff,
    interiorContraction_natural f φ ψ hf]

/-- A one-form dual to the vector field recovers every horizontal form by contraction. -/
theorem interiorContraction_dual_mul (φ : KaehlerDifferential K A →ₗ[A] A)
    (θ : KaehlerDifferential K A) (hθ : φ θ = 1) (η : DeRhamAlg K A)
    (hη : interiorContraction φ η = 0) :
    interiorContraction φ (ExteriorAlgebra.ι A θ * η) = η := by
  rw [interiorContraction_mul, interiorContraction_ι, hθ, map_one, one_mul,
    hη, mul_zero, add_zero]

/-- Products of invariant forms are invariant. -/
theorem lieDeriv_mul_zero (φ : KaehlerDifferential K A →ₗ[A] A)
    (x y : DeRhamAlg K A) (hx : lieDeriv φ x = 0) (hy : lieDeriv φ y = 0) :
    lieDeriv φ (x * y) = 0 := by
  rw [lieDeriv_mul, hx, hy, zero_mul, mul_zero, add_zero]

/-- A compatible algebra homomorphism sends basic forms to basic forms. -/
def basicFormsMap (f : A →ₐ[K] B)
    (φ : KaehlerDifferential K A →ₗ[A] A) (ψ : KaehlerDifferential K B →ₗ[B] B)
    (hf : ∀ ω, ψ (kaehlerMap f ω) = f (φ ω)) (p : ℕ) :
    basicForms φ p →ₗ[K] basicForms ψ p where
  toFun ω := ⟨deRhamMap f p ω.val, by
    change interiorContraction ψ (deRhamAlgMap f ω.val.val) = 0 ∧
      lieDeriv ψ (deRhamAlgMap f ω.val.val) = 0
    rw [interiorContraction_natural f φ ψ hf, lieDeriv_natural f φ ψ hf,
      ω.property.1, ω.property.2, map_zero]
    exact ⟨rfl, rfl⟩⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Functoriality of the actual horizontal invariant de Rham complex. -/
def basicComplexMap (f : A →ₐ[K] B)
    (φ : KaehlerDifferential K A →ₗ[A] A) (ψ : KaehlerDifferential K B →ₗ[B] B)
    (hf : ∀ ω, ψ (kaehlerMap f ω) = f (φ ω)) :
    KChainMap (basicComplex φ) (basicComplex ψ) where
  f := fun n ↦ match n with
    | Int.ofNat p => basicFormsMap f φ ψ hf p
    | Int.negSucc _ => 0
  comm := fun n ↦ match n with
    | Int.ofNat p => by
      apply LinearMap.ext
      intro ω
      apply Subtype.ext
      exact (deRhamMap_diff f p ω.val).symm
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
      change (0 : basicForms ψ 0) = basicFormsMap f φ ψ hf 0 0
      rw [map_zero]
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

end BasicFunctoriality

/-- Spatial differentiation on an arbitrary principal localization of the cone. -/
def awayPartialInt (G : GenericSpatialPoly) (i : Fin 6) :
    Derivation ℤ (Localization.Away G) (Localization.Away G) :=
  localizedDerivation (Submonoid.powers G) (pderivInt i)

theorem awayPartialInt_coeff (G : GenericSpatialPoly) (i : Fin 6) (a : GenericField) :
    awayPartialInt G i (algebraMap GenericField (Localization.Away G) a) = 0 := by
  change awayPartialInt G i (algebraMap GenericSpatialPoly (Localization.Away G) (C a)) = 0
  simp [awayPartialInt, localizedDerivation_algebraMap, pderivInt_apply]

/-- The localized partial derivative is linear over the generic coefficient field. -/
def awayPartial (G : GenericSpatialPoly) (i : Fin 6) :
    Derivation GenericField (Localization.Away G) (Localization.Away G) where
  toFun := awayPartialInt G i
  map_add' := map_add (awayPartialInt G i)
  map_smul' a x := by
    rw [Algebra.smul_def, (awayPartialInt G i).leibniz, awayPartialInt_coeff,
      smul_zero, add_zero]
    simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
  map_one_eq_zero' := (awayPartialInt G i).map_one_eq_zero
  leibniz' := (awayPartialInt G i).leibniz

@[simp] theorem awayPartial_polynomial (G : GenericSpatialPoly) (i : Fin 6)
    (P : GenericSpatialPoly) :
    awayPartial G i (algebraMap GenericSpatialPoly (Localization.Away G) P) =
      algebraMap GenericSpatialPoly (Localization.Away G) (pderiv i P) :=
  localizedDerivation_algebraMap (Submonoid.powers G) (pderivInt i) P

/-- The Euler vector field on any principal localization. -/
def awayEuler (G : GenericSpatialPoly) :
    Derivation GenericField (Localization.Away G) (Localization.Away G) :=
  ∑ i : Fin 6, algebraMap GenericSpatialPoly (Localization.Away G) (X i) • awayPartial G i

/-- Its cotangent functional defines the ordinary projective basic complex. -/
def awayEulerCoord (G : GenericSpatialPoly) :
    KaehlerDifferential GenericField (Localization.Away G) →ₗ[Localization.Away G]
      Localization.Away G := (awayEuler G).liftKaehlerDifferential

theorem awayEuler_genericF : awayEuler genericF = eulerDerivation := by
  ext z
  rfl

theorem awayEulerCoord_genericF : awayEulerCoord genericF = eulerCoord := by
  rw [awayEulerCoord, awayEuler_genericF]
  rfl

section LocalizationNaturality

variable {K : Type u} {R A B : Type v} [CommRing K] [CommRing R]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Algebra R A]

/-- Equality of derivations on the polynomial ring determines it on a localization. -/
theorem derivation_localization_natural (M : Submonoid R) [IsLocalization M A]
    (f : A →ₐ[K] B) (D : Derivation K A A) (E : Derivation K B B)
    (hD : ∀ a : R, E (f (algebraMap R A a)) = f (D (algebraMap R A a))) (z : A) :
    E (f z) = f (D z) := by
  obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj M z
  have h1 := congrArg (fun x ↦ E (f x)) ht
  simp only [map_mul, E.leibniz, smul_eq_mul] at h1
  have h2 := congrArg (fun x ↦ f (D x)) ht
  simp only [D.leibniz, smul_eq_mul, map_add, map_mul] at h2
  rw [hD a, hD t] at h1
  have hu := (IsLocalization.map_units A t).map f.toRingHom
  exact hu.mul_right_inj.mp (by linear_combination h1 - h2)

end LocalizationNaturality

section CotangentNaturality

variable {K : Type u} {A B : Type v} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]

/-- Compatibility on derivations gives exactly the compatibility used by basic forms. -/
theorem cotangent_natural (f : A →ₐ[K] B) (D : Derivation K A A) (E : Derivation K B B)
    (hf : ∀ a, E (f a) = f (D a)) (ω : KaehlerDifferential K A) :
    E.liftKaehlerDifferential (kaehlerMap f ω) = f (D.liftKaehlerDifferential ω) := by
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hω using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨a, rfl⟩ := hω
    simpa only [kaehlerMap_D, Derivation.liftKaehlerDifferential_comp_D] using hf a
  | zero => simp
  | add ω η _ _ hω hη => simp only [map_add, hω, hη]
  | smul a ω _ hω => simp only [kaehlerMap_smul, map_smul, hω, smul_eq_mul, map_mul]

end CotangentNaturality

/-- Euler commutes with every canonical map between principal localizations. -/
theorem awayEuler_natural (G T : GenericSpatialPoly)
    (f : Localization.Away G →ₐ[GenericField] Localization.Away T)
    (hf : ∀ P : GenericSpatialPoly,
      f (algebraMap GenericSpatialPoly (Localization.Away G) P) =
        algebraMap GenericSpatialPoly (Localization.Away T) P)
    (z : Localization.Away G) : awayEuler T (f z) = f (awayEuler G z) := by
  apply derivation_localization_natural (Submonoid.powers G) f
  intro P
  simp [awayEuler, awayPartial, awayPartialInt, localizedDerivation_algebraMap,
    pderivInt_apply, hf, Algebra.smul_def]

/-- The cotangent compatibility for canonical principal-localization maps. -/
theorem awayEulerCoord_natural (G T : GenericSpatialPoly)
    (f : Localization.Away G →ₐ[GenericField] Localization.Away T)
    (hf : ∀ P : GenericSpatialPoly,
      f (algebraMap GenericSpatialPoly (Localization.Away G) P) =
        algebraMap GenericSpatialPoly (Localization.Away T) P)
    (ω : KaehlerDifferential GenericField (Localization.Away G)) :
    awayEulerCoord T (kaehlerMap f ω) = f (awayEulerCoord G ω) :=
  cotangent_natural f (awayEuler G) (awayEuler T) (awayEuler_natural G T f hf) ω

/-- Inverting the equation and an additional divisor. -/
abbrev LocalizedAwayRing (G : GenericSpatialPoly) := Localization.Away (genericF * G)

/-- The ring of cone functions regular away from the additional divisor. -/
abbrev RegularAwayRing (G : GenericSpatialPoly) := Localization.Away G

/-- Euler basic forms on the complement of both divisors. -/
def eulerComplexAway (G : GenericSpatialPoly) : KComplex GenericField :=
  basicComplex (awayEulerCoord (genericF * G))

/-- Euler basic forms on the complement of the additional divisor alone. -/
def eulerComplexRegular (G : GenericSpatialPoly) : KComplex GenericField :=
  basicComplex (awayEulerCoord G)

/-- The canonical homomorphism from the hypersurface complement to the smaller open. -/
def resAwayAlg (G : GenericSpatialPoly) : LocalizedRing →ₐ[GenericField] LocalizedAwayRing G :=
  IsLocalization.Away.liftAlgHom genericF
    (f := IsScalarTower.toAlgHom GenericField GenericSpatialPoly (LocalizedAwayRing G))
    (IsLocalization.Away.isUnit_of_dvd (genericF * G) (dvd_mul_right genericF G))

@[simp] theorem resAwayAlg_polynomial (G P : GenericSpatialPoly) :
    resAwayAlg G (algebraMap GenericSpatialPoly LocalizedRing P) =
      algebraMap GenericSpatialPoly (LocalizedAwayRing G) P := by
  exact IsLocalization.Away.lift_eq genericF
    (IsLocalization.Away.isUnit_of_dvd (genericF * G) (dvd_mul_right genericF G)) P

/-- The canonical homomorphism from functions regular away from the additional divisor. -/
def regToAwayAlg (G : GenericSpatialPoly) :
    RegularAwayRing G →ₐ[GenericField] LocalizedAwayRing G :=
  IsLocalization.Away.liftAlgHom G
    (f := IsScalarTower.toAlgHom GenericField GenericSpatialPoly (LocalizedAwayRing G))
    (IsLocalization.Away.isUnit_of_dvd (genericF * G) (dvd_mul_left G genericF))

@[simp] theorem regToAwayAlg_polynomial (G P : GenericSpatialPoly) :
    regToAwayAlg G (algebraMap GenericSpatialPoly (RegularAwayRing G) P) =
      algebraMap GenericSpatialPoly (LocalizedAwayRing G) P := by
  exact IsLocalization.Away.lift_eq G
    (IsLocalization.Away.isUnit_of_dvd (genericF * G) (dvd_mul_left G genericF)) P

/-- Restriction is a cochain map on the actual Euler basic complexes. -/
def resAwayChain (G : GenericSpatialPoly) : KChainMap eulerComplex (eulerComplexAway G) :=
  basicComplexMap (resAwayAlg G) eulerCoord (awayEulerCoord (genericF * G)) (by
    rw [← awayEulerCoord_genericF]
    exact awayEulerCoord_natural genericF (genericF * G) (resAwayAlg G)
      (resAwayAlg_polynomial G))

/-- Inclusion of regular forms is a cochain map on the actual basic complexes. -/
def regToAwayChain (G : GenericSpatialPoly) :
    KChainMap (eulerComplexRegular G) (eulerComplexAway G) :=
  basicComplexMap (regToAwayAlg G) (awayEulerCoord G) (awayEulerCoord (genericF * G))
    (awayEulerCoord_natural G (genericF * G) (regToAwayAlg G) (regToAwayAlg_polynomial G))

/-- Canonical restriction on fifth cohomology. -/
def resAway (G : GenericSpatialPoly) : eulerComplex.H 5 →ₗ[GenericField]
    (eulerComplexAway G).H 5 := (resAwayChain G).mapH 5

/-- Canonical inclusion of regular fifth cohomology. -/
def regToAway (G : GenericSpatialPoly) : (eulerComplexRegular G).H 5 →ₗ[GenericField]
    (eulerComplexAway G).H 5 := (regToAwayChain G).mapH 5

/-- Coefficient-linear spatial differentiation on a rational function field. -/
def rationalPartialOver {K : Type*} [Field K] (i : Fin 6) :
    Derivation K (FractionRing (MvPolynomial (Fin 6) K))
      (FractionRing (MvPolynomial (Fin 6) K)) where
  toFun := spatialPartial K i
  map_add' := map_add (spatialPartial K i)
  map_smul' a x := by
    simpa only [Algebra.smul_def, RingHom.id_apply] using spatialPartial_smul K i a x
  map_one_eq_zero' := (spatialPartial K i).map_one_eq_zero
  leibniz' := (spatialPartial K i).leibniz

/-- The spatial rational derivations over the generic coefficient field. -/
abbrev rationalPartial (i : Fin 6) := rationalPartialOver (K := GenericField) i

/-- The rational Euler vector field. -/
def rationalEulerDerivation : Derivation GenericField GenericSpatialRat GenericSpatialRat :=
  ∑ i : Fin 6, rationalCoordinate i • rationalPartial i

def rationalEulerCoord : KaehlerDifferential GenericField GenericSpatialRat →ₗ[GenericSpatialRat]
    GenericSpatialRat := rationalEulerDerivation.liftKaehlerDifferential

/-- Localized spatial differentiation commutes with passage to the spatial function field. -/
theorem awayPartial_toRat (G : GenericSpatialPoly) (hG : G ≠ 0) (i : Fin 6)
    (z : Localization.Away G) :
    awayToRat G hG (awayPartial G i z) = rationalPartial i (awayToRat G hG z) := by
  obtain ⟨⟨P, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers G) z
  have h1 := congrArg (fun x ↦ rationalPartial i (awayToRat G hG x)) ht
  simp only [map_mul, (rationalPartial i).leibniz, smul_eq_mul] at h1
  have h2 := congrArg (fun x ↦ awayToRat G hG (awayPartial G i x)) ht
  simp only [(awayPartial G i).leibniz, smul_eq_mul, map_add, map_mul,
    awayPartial_polynomial, awayToRat_algebraMap] at h2
  have hpoly (P : GenericSpatialPoly) : rationalPartial i
      (awayToRat G hG (algebraMap GenericSpatialPoly (Localization.Away G) P)) =
        algebraMap GenericSpatialPoly GenericSpatialRat (pderiv i P) := by
    rw [awayToRat_algebraMap]
    exact spatialPartial_algebraMap GenericField i P
  rw [hpoly P, hpoly t] at h1
  simp only [awayToRat_algebraMap] at h1
  have hu := (IsLocalization.map_units (Localization.Away G) t).map (awayToRat G hG).toRingHom
  have hs : algebraMap GenericSpatialPoly GenericSpatialRat t.val ≠ 0 := by
    have hs' : awayToRat G hG
        (algebraMap GenericSpatialPoly (Localization.Away G) t.val) ≠ 0 := hu.ne_zero
    rw [awayToRat_algebraMap] at hs'
    exact hs'
  exact (mul_left_cancel₀ hs (add_left_cancel (h1.trans h2.symm))).symm

/-- Euler commutes with passage from any principal localization to rational functions. -/
theorem awayEuler_toRat (G : GenericSpatialPoly) (hG : G ≠ 0) (z : Localization.Away G) :
    rationalEulerDerivation (awayToRat G hG z) = awayToRat G hG (awayEuler G z) := by
  simp [rationalEulerDerivation, awayEuler, rationalCoordinate, Algebra.smul_def,
    awayPartial_toRat G hG]

/-- The rational Euler basic complex is a common target for every principal open. -/
def rationalEulerComplex : KComplex GenericField := basicComplex rationalEulerCoord

def awayToRationalChain (G : GenericSpatialPoly) (hG : G ≠ 0) :
    KChainMap (basicComplex (awayEulerCoord G)) rationalEulerComplex :=
  basicComplexMap (awayToRat G hG) (awayEulerCoord G) rationalEulerCoord
    (cotangent_natural (awayToRat G hG) (awayEuler G) rationalEulerDerivation
      (awayEuler_toRat G hG))

section CoefficientNaturality

variable {K : Type u} {A B : Type v} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]

/-- Six coordinate contractions followed by the exterior-algebra augmentation. -/
def coordinateCoefficient (φ : Fin 6 → KaehlerDifferential K A →ₗ[A] A) :
    DeRhamAlg K A →ₗ[A] A where
  toFun ω := (ExteriorAlgebra.algebraMapInv : DeRhamAlg K A →ₐ[A] A)
    (interiorContraction (φ 5) (interiorContraction (φ 4) (interiorContraction (φ 3)
      (interiorContraction (φ 2) (interiorContraction (φ 1) (interiorContraction (φ 0) ω))))))
  map_add' ω η := by simp only [map_add]
  map_smul' a ω := by simp only [map_smul, RingHom.id_apply]

/-- Exterior augmentation commutes with change of the coefficient algebra. -/
theorem augmentation_natural (f : A →ₐ[K] B) (x : DeRhamAlg K A) :
    (ExteriorAlgebra.algebraMapInv : DeRhamAlg K B →ₐ[B] B) (deRhamAlgMap f x) =
      f ((ExteriorAlgebra.algebraMapInv : DeRhamAlg K A →ₐ[A] A) x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => simp
  | ι ω => simp [ExteriorAlgebra.algebraMapInv]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- Coefficient extraction commutes with maps preserving the coordinate derivations. -/
theorem coordinateCoefficient_natural (f : A →ₐ[K] B)
    (φ : Fin 6 → KaehlerDifferential K A →ₗ[A] A)
    (ψ : Fin 6 → KaehlerDifferential K B →ₗ[B] B)
    (hf : ∀ i ω, ψ i (kaehlerMap f ω) = f (φ i ω)) (x : DeRhamAlg K A) :
    coordinateCoefficient ψ (deRhamAlgMap f x) = f (coordinateCoefficient φ x) := by
  simp only [coordinateCoefficient, LinearMap.coe_mk, AddHom.coe_mk,
    interiorContraction_natural f _ _ (hf _), augmentation_natural]

end CoefficientNaturality

def rationalPartialCoord (i : Fin 6) :
    KaehlerDifferential GenericField GenericSpatialRat →ₗ[GenericSpatialRat] GenericSpatialRat :=
  (rationalPartial i).liftKaehlerDifferential

def rationalCoordinateDifferential (i : Fin 6) :
    KaehlerDifferential GenericField GenericSpatialRat :=
  KaehlerDifferential.D GenericField GenericSpatialRat (rationalCoordinate i)

def rationalConeVolume : deRhamModule GenericField GenericSpatialRat 6 :=
  deRhamMap (awayToRat genericF genericF_ne_zero) 6 coneVolume

def rationalEulerVolume : deRhamModule GenericField GenericSpatialRat 5 :=
  deRhamMap (awayToRat genericF genericF_ne_zero) 5 eulerVolume

def rationalDualOne : KaehlerDifferential GenericField GenericSpatialRat :=
  kaehlerMap (awayToRat genericF genericF_ne_zero) eulerDualOne

def rationalConeCoefficient : deRhamModule GenericField GenericSpatialRat 6 →ₗ[GenericSpatialRat]
    GenericSpatialRat := (coordinateCoefficient rationalPartialCoord).comp
      (⋀[GenericSpatialRat]^6 (KaehlerDifferential GenericField GenericSpatialRat)).subtype

theorem rationalPartialCoord_natural (i : Fin 6)
    (ω : KaehlerDifferential GenericField LocalizedRing) :
    rationalPartialCoord i (kaehlerMap (awayToRat genericF genericF_ne_zero) ω) =
      awayToRat genericF genericF_ne_zero (partialCoord i ω) :=
  cotangent_natural (awayToRat genericF genericF_ne_zero) (localizedPartial i)
    (rationalPartial i) (fun z ↦ (localizedPartial_awayToRat i z).symm) ω

theorem rationalConeCoefficient_map (ω : deRhamModule GenericField LocalizedRing 6) :
    rationalConeCoefficient (deRhamMap (awayToRat genericF genericF_ne_zero) 6 ω) =
      awayToRat genericF genericF_ne_zero (coneVolumeCoefficient ω) :=
  coordinateCoefficient_natural _ partialCoord rationalPartialCoord
    rationalPartialCoord_natural ω.val

/-- The rational volume has the same normalization as the polynomial cone volume. -/
theorem rationalConeCoefficient_volume : rationalConeCoefficient rationalConeVolume = 1 := by
  have h := rationalConeCoefficient_map coneVolume
  exact h.trans (by rw [coneVolumeCoefficient_volume, map_one])

section LocalizedCoordinates

variable (A : Type) [CommRing A] [Algebra GenericField A] [Algebra GenericSpatialPoly A]
    [IsScalarTower GenericField GenericSpatialPoly A]

def coordinateDifferentialOver (i : Fin 6) : KaehlerDifferential GenericField A :=
  KaehlerDifferential.D GenericField A (algebraMap GenericSpatialPoly A (X i))

/-- Principal localization and passage to the function field preserve coordinate spanning. -/
theorem localized_coordinate_span (M : Submonoid GenericSpatialPoly) [IsLocalization M A] :
    Submodule.span A (Set.range (coordinateDifferentialOver A)) = ⊤ := by
  let V := Submodule.span A (Set.range (coordinateDifferentialOver A))
  have hpoly (P : GenericSpatialPoly) :
      KaehlerDifferential.D GenericField A (algebraMap GenericSpatialPoly A P) ∈ V := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap GenericSpatialPoly A (C c) = algebraMap GenericField A c :=
        (IsScalarTower.algebraMap_apply GenericField GenericSpatialPoly A c).symm
      rw [hc, Derivation.map_algebraMap]
      exact V.zero_mem
    | add P Q hP hQ =>
      rw [map_add, map_add]
      exact V.add_mem hP hQ
    | mul_X P i hP =>
      rw [map_mul, Derivation.leibniz]
      exact V.add_mem (V.smul_mem _ (Submodule.subset_span (Set.mem_range_self i)))
        (V.smul_mem _ hP)
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation]
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  obtain ⟨⟨P, t⟩, ht⟩ := IsLocalization.surj M r
  apply (V.smul_mem_iff_of_isUnit (IsLocalization.map_units A t)).mp
  have he := congrArg (KaehlerDifferential.D GenericField A) ht
  rw [Derivation.leibniz] at he
  rw [eq_sub_of_add_eq' he]
  exact V.sub_mem (hpoly P) (V.smul_mem r (hpoly t.val))

end LocalizedCoordinates

section ExteriorMapIdentities

variable {K : Type u} {A B : Type v} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]

theorem deRhamAlgMap_iMulti (f : A →ₐ[K] B) (p : ℕ)
    (ω : Fin p → KaehlerDifferential K A) :
    deRhamAlgMap f (ExteriorAlgebra.ιMulti A p ω) =
      ExteriorAlgebra.ιMulti B p (fun i ↦ kaehlerMap f (ω i)) := by
  induction p with
  | zero => simp only [ExteriorAlgebra.ιMulti_zero_apply, map_one]
  | succ p ih =>
    simp only [ExteriorAlgebra.ιMulti_succ_apply, map_mul, deRhamAlgMap_ι, ih]
    rfl

theorem deRhamMap_smul_algebra (f : A →ₐ[K] B) (p : ℕ) (a : A)
    (ω : deRhamModule K A p) : deRhamMap f p (a • ω) = f a • deRhamMap f p ω := by
  apply Subtype.ext
  simp only [deRhamMap_coe, Submodule.coe_smul, Algebra.smul_def, map_mul,
    deRhamAlgMap_algebraMap]

end ExteriorMapIdentities

theorem rational_coordinate_span : Submodule.span GenericSpatialRat
    (Set.range rationalCoordinateDifferential) = ⊤ :=
  localized_coordinate_span GenericSpatialRat (nonZeroDivisors GenericSpatialPoly)

theorem rational_deRhamModule_subsingleton (p : ℕ) (hp : 6 < p) :
    Subsingleton (deRhamModule GenericField GenericSpatialRat p) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt rationalCoordinateDifferential
    rational_coordinate_span p (by simpa using hp)

@[simp] theorem rational_coordinate_map (i : Fin 6) :
    kaehlerMap (awayToRat genericF genericF_ne_zero) (coordinateDifferential i) =
      rationalCoordinateDifferential i := by
  simp only [coordinateDifferential, kaehlerMap_D, awayToRat_algebraMap,
    rationalCoordinateDifferential, rationalCoordinate]

theorem rationalConeVolume_eq : rationalConeVolume.val =
    ExteriorAlgebra.ιMulti GenericSpatialRat 6 rationalCoordinateDifferential := by
  change deRhamAlgMap (awayToRat genericF genericF_ne_zero)
    (ExteriorAlgebra.ιMulti LocalizedRing 6 coordinateDifferential) = _
  rw [deRhamAlgMap_iMulti]
  simp only [rational_coordinate_map]

theorem rationalConeVolume_span : Submodule.span GenericSpatialRat ({rationalConeVolume} :
    Set (deRhamModule GenericField GenericSpatialRat 6)) = ⊤ := by
  apply top_unique
  rw [← exteriorPower.ιMulti_family_span_of_span GenericSpatialRat
    (n := 6) rational_coordinate_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  have hs : exteriorPower.ιMulti_family GenericSpatialRat 6
      rationalCoordinateDifferential s = rationalConeVolume := by
    apply Subtype.ext
    change ExteriorAlgebra.ιMulti GenericSpatialRat 6
      (rationalCoordinateDifferential ∘ Set.powersetCard.ofFinEmbEquiv.symm s) = _
    rw [six_orderEmbedding_eq_id, rationalConeVolume_eq]
    rfl
  rw [hs]
  exact Submodule.subset_span (Set.mem_singleton _)

theorem rationalConeCoefficient_reconstruct (ω : deRhamModule GenericField GenericSpatialRat 6) :
    rationalConeCoefficient ω • rationalConeVolume = ω := by
  have hω : ω ∈ Submodule.span GenericSpatialRat ({rationalConeVolume} :
      Set (deRhamModule GenericField GenericSpatialRat 6)) := by
    rw [rationalConeVolume_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem ω hω =>
    rw [Set.mem_singleton_iff] at hω
    rw [hω, rationalConeCoefficient_volume, one_smul]
  | zero => rw [map_zero, zero_smul]
  | add ω η _ _ hω hη => rw [map_add, add_smul, hω, hη]
  | smul a ω _ hω => rw [map_smul, smul_assoc, hω]

theorem rationalEulerCoord_natural (ω : KaehlerDifferential GenericField LocalizedRing) :
    rationalEulerCoord (kaehlerMap (awayToRat genericF genericF_ne_zero) ω) =
      awayToRat genericF genericF_ne_zero (eulerCoord ω) := by
  rw [← awayEulerCoord_genericF]
  exact cotangent_natural (awayToRat genericF genericF_ne_zero) (awayEuler genericF)
    rationalEulerDerivation (awayEuler_toRat genericF genericF_ne_zero) ω

theorem rationalEulerCoord_dualOne : rationalEulerCoord rationalDualOne = 1 := by
  rw [rationalDualOne, rationalEulerCoord_natural, eulerCoord_dualOne, map_one]

theorem rationalEulerVolume_contraction : rationalEulerVolume.val =
    interiorContraction rationalEulerCoord rationalConeVolume.val := by
  change deRhamAlgMap (awayToRat genericF genericF_ne_zero)
    (interiorContraction eulerCoord coneVolume.val) = _
  exact (interiorContraction_natural _ _ _ rationalEulerCoord_natural _).symm

def rationalEulerCoefficient : deRhamModule GenericField GenericSpatialRat 5 →ₗ[GenericSpatialRat]
    GenericSpatialRat := rationalConeCoefficient.comp
      ((deRhamWedge GenericField GenericSpatialRat 1 5)
        ⟨ExteriorAlgebra.ι GenericSpatialRat rationalDualOne, by simp⟩)

theorem rationalEulerCoefficient_map (ω : deRhamModule GenericField LocalizedRing 5) :
    rationalEulerCoefficient (deRhamMap (awayToRat genericF genericF_ne_zero) 5 ω) =
      awayToRat genericF genericF_ne_zero (eulerVolumeCoefficient ω) := by
  have h := rationalConeCoefficient_map (deRhamWedge GenericField LocalizedRing 1 5
    ⟨ExteriorAlgebra.ι LocalizedRing eulerDualOne, by simp⟩ ω)
  rw [deRhamMap_wedge (awayToRat genericF genericF_ne_zero) 1 5] at h
  exact h

theorem rationalEulerCoefficient_volume : rationalEulerCoefficient rationalEulerVolume = 1 := by
  have h := rationalEulerCoefficient_map eulerVolume
  exact h.trans (by rw [eulerVolumeCoefficient_volume, map_one])

theorem rationalEulerCoefficient_reconstruct (ω : deRhamModule GenericField GenericSpatialRat 5)
    (hω : interiorContraction rationalEulerCoord ω.val = 0) :
    rationalEulerCoefficient ω • rationalEulerVolume = ω := by
  let η := deRhamWedge GenericField GenericSpatialRat 1 5
    ⟨ExteriorAlgebra.ι GenericSpatialRat rationalDualOne, by simp⟩ ω
  have hη := congrArg (fun γ : deRhamModule GenericField GenericSpatialRat 6 ↦
    interiorContraction rationalEulerCoord γ.val) (rationalConeCoefficient_reconstruct η)
  change interiorContraction rationalEulerCoord
      (rationalEulerCoefficient ω • rationalConeVolume.val) =
        interiorContraction rationalEulerCoord (ExteriorAlgebra.ι GenericSpatialRat
          rationalDualOne * ω.val) at hη
  rw [map_smul, ← rationalEulerVolume_contraction, interiorContraction_mul,
    interiorContraction_ι, rationalEulerCoord_dualOne, map_one, one_mul,
    hω, mul_zero, add_zero] at hη
  exact Subtype.ext hη

def rationalConeFive (i : Fin 6) : deRhamModule GenericField GenericSpatialRat 5 :=
  deRhamMap (awayToRat genericF genericF_ne_zero) 5 (coneFiveContraction i)

def rationalConeFiveCoefficient (i : Fin 6) :
    deRhamModule GenericField GenericSpatialRat 5 →ₗ[GenericSpatialRat] GenericSpatialRat :=
  rationalConeCoefficient.comp ((deRhamWedge GenericField GenericSpatialRat 1 5)
    ⟨ExteriorAlgebra.ι GenericSpatialRat (rationalCoordinateDifferential i), by simp⟩)

theorem rationalConeFiveCoefficient_map (i : Fin 6)
    (ω : deRhamModule GenericField LocalizedRing 5) :
    rationalConeFiveCoefficient i (deRhamMap (awayToRat genericF genericF_ne_zero) 5 ω) =
      awayToRat genericF genericF_ne_zero (coneFiveCoefficient i ω) := by
  have h := rationalConeCoefficient_map (deRhamWedge GenericField LocalizedRing 1 5
    ⟨ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i), by simp⟩ ω)
  rw [deRhamMap_wedge (awayToRat genericF genericF_ne_zero) 1 5] at h
  have hcoord : deRhamMap (awayToRat genericF genericF_ne_zero) 1
      ⟨ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i), by simp⟩ =
        ⟨ExteriorAlgebra.ι GenericSpatialRat (rationalCoordinateDifferential i), by simp⟩ := by
    apply Subtype.ext
    exact (deRhamAlgMap_ι (awayToRat genericF genericF_ne_zero)
      (coordinateDifferential i)).trans
        (congrArg (ExteriorAlgebra.ι GenericSpatialRat) (rational_coordinate_map i))
  rw [hcoord] at h
  exact h

theorem rationalConeFive_reconstruct_map (ω : deRhamModule GenericField LocalizedRing 5) :
    ∑ i : Fin 6, rationalConeFiveCoefficient i
      (deRhamMap (awayToRat genericF genericF_ne_zero) 5 ω) • rationalConeFive i =
        deRhamMap (awayToRat genericF genericF_ne_zero) 5 ω := by
  simp only [rationalConeFiveCoefficient_map, rationalConeFive]
  simpa only [map_sum, deRhamMap_smul_algebra] using
    congrArg (deRhamMap (awayToRat genericF genericF_ne_zero) 5)
      (coneFiveCoefficient_reconstruct ω)

theorem rational_coordinate_family_map (s : Set.powersetCard (Fin 6) 5) :
    deRhamMap (awayToRat genericF genericF_ne_zero) 5
      (exteriorPower.ιMulti_family LocalizedRing 5 coordinateDifferential s) =
        exteriorPower.ιMulti_family GenericSpatialRat 5 rationalCoordinateDifferential s := by
  apply Subtype.ext
  change deRhamAlgMap (awayToRat genericF genericF_ne_zero)
    (ExteriorAlgebra.ιMulti LocalizedRing 5
      (coordinateDifferential ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) = _
  rw [deRhamAlgMap_iMulti]
  simp only [Function.comp_apply, rational_coordinate_map]
  rfl

/-- Every rational five-form has the six expected coordinate coefficients. -/
theorem rationalConeFive_reconstruct (ω : deRhamModule GenericField GenericSpatialRat 5) :
    ∑ i : Fin 6, rationalConeFiveCoefficient i ω • rationalConeFive i = ω := by
  have hω : ω ∈ Submodule.span GenericSpatialRat
      (Set.range (exteriorPower.ιMulti_family GenericSpatialRat 5
        rationalCoordinateDifferential)) := by
    rw [exteriorPower.ιMulti_family_span_of_span GenericSpatialRat rational_coordinate_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨s, rfl⟩ := hω
    rw [← rational_coordinate_family_map]
    exact rationalConeFive_reconstruct_map _
  | zero => simp only [map_zero, zero_smul, Finset.sum_const_zero]
  | add ω η _ _ hω hη =>
    simp only [map_add, add_smul, Finset.sum_add_distrib, hω, hη]
  | smul a ω _ hω =>
    simp only [map_smul, smul_assoc, ← Finset.smul_sum, hω]

theorem rationalConeFive_contraction (i : Fin 6) : (rationalConeFive i).val =
    interiorContraction (rationalPartialCoord i) rationalConeVolume.val := by
  change deRhamAlgMap (awayToRat genericF genericF_ne_zero)
    (interiorContraction (partialCoord i) coneVolume.val) = _
  exact (interiorContraction_natural _ _ _ (rationalPartialCoord_natural i) _).symm

theorem rationalPartialLie_volume (i : Fin 6) :
    lieDeriv (rationalPartialCoord i) rationalConeVolume.val = 0 := by
  change lieDeriv (rationalPartialCoord i)
    (deRhamAlgMap (awayToRat genericF genericF_ne_zero) coneVolume.val) = 0
  rw [lieDeriv_natural _ _ _ (rationalPartialCoord_natural i)]
  have h : lieDeriv (partialCoord i) coneVolume.val = 0 :=
    partialLie_coordinate_wedge i 6 (fun j ↦ j)
  rw [h, map_zero]

/-- Differentiating a coefficient of a constant five-form gives its spatial derivative. -/
theorem rationalConeFive_diff (i : Fin 6) (f : GenericSpatialRat) :
    deRhamTotalDiff GenericField GenericSpatialRat (f • (rationalConeFive i).val) =
      rationalPartial i f • rationalConeVolume.val := by
  have hseven := rational_deRhamModule_subsingleton 7 (by decide)
  have hclosed : deRhamTotalDiff GenericField GenericSpatialRat
      (f • rationalConeVolume.val) = 0 := by
    have hd : deRhamDiff GenericField GenericSpatialRat 6 (f • rationalConeVolume) = 0 :=
      hseven.elim _ _
    exact congrArg Subtype.val hd
  have h := lieDeriv_apply (rationalPartialCoord i) (f • rationalConeVolume.val)
  have hf : rationalPartialCoord i (KaehlerDifferential.D GenericField GenericSpatialRat f) =
      rationalPartial i f := Derivation.liftKaehlerDifferential_comp_D _ _
  rw [lieDeriv_smul, rationalPartialLie_volume, smul_zero, add_zero,
    hf,
    hclosed, map_zero, zero_add, map_smul, ← rationalConeFive_contraction] at h
  exact h.symm

theorem rationalDualOne_invariant :
    lieDeriv rationalEulerCoord (ExteriorAlgebra.ι GenericSpatialRat rationalDualOne) = 0 := by
  change lieDeriv rationalEulerCoord
    (ExteriorAlgebra.ι GenericSpatialRat
      (kaehlerMap (awayToRat genericF genericF_ne_zero) eulerDualOne)) = 0
  rw [← deRhamAlgMap_ι, lieDeriv_natural _ _ _ rationalEulerCoord_natural,
    eulerDualOne_invariant, map_zero]

/-- The rational coefficient of the differential of a basic four-form is a divergence. -/
theorem rationalEulerCoefficient_basicDiff
    (η : basicForms rationalEulerCoord 4) :
    rationalEulerCoefficient (deRhamDiff GenericField GenericSpatialRat 4 η.val) ∈
      divRange GenericField := by
  let α := deRhamWedge GenericField GenericSpatialRat 1 4
    ⟨ExteriorAlgebra.ι GenericSpatialRat rationalDualOne, by simp⟩ η.val
  have hi : interiorContraction rationalEulerCoord α.val = η.val.val := by
    exact interiorContraction_dual_mul rationalEulerCoord rationalDualOne
      rationalEulerCoord_dualOne η.val.val η.property.1
  have hl : lieDeriv rationalEulerCoord α.val = 0 := by
    exact lieDeriv_mul_zero rationalEulerCoord _ _ rationalDualOne_invariant η.property.2
  have hdα : deRhamTotalDiff GenericField GenericSpatialRat α.val =
      (∑ i : Fin 6, rationalPartial i (rationalConeFiveCoefficient i α)) •
        rationalConeVolume.val := by
    have h := congrArg (fun ω : deRhamModule GenericField GenericSpatialRat 5 ↦
      deRhamTotalDiff GenericField GenericSpatialRat ω.val) (rationalConeFive_reconstruct α)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, rationalConeFive_diff,
      ← Finset.sum_smul] at h
    exact h.symm
  have hcartan := hl
  rw [lieDeriv_apply, hi, hdα, map_smul, ← rationalEulerVolume_contraction] at hcartan
  have hdη : deRhamDiff GenericField GenericSpatialRat 4 η.val =
      (-(∑ i : Fin 6, rationalPartial i (rationalConeFiveCoefficient i α))) •
        rationalEulerVolume := by
    apply Subtype.ext
    exact (eq_neg_of_add_eq_zero_right hcartan).trans (neg_smul _ _).symm
  rw [hdη, map_smul, rationalEulerCoefficient_volume, smul_eq_mul, mul_one]
  refine ⟨fun i ↦ -rationalConeFiveCoefficient i α, ?_⟩
  change div (fun i ↦ -rationalConeFiveCoefficient i α) = _
  simp only [div, map_neg, Finset.sum_neg_distrib]
  rfl

/-- Rational coefficients of actual basic top forms, modulo divergences and regular forms. -/
def rationalBasicTopToQuot : basicForms rationalEulerCoord 5 →ₗ[GenericField]
    RationalQuotient genericF :=
  (divRange GenericField ⊔ regularSubmodule genericF).mkQ.comp
    ((rationalEulerCoefficient.restrictScalars GenericField).comp
      (basicForms rationalEulerCoord 5).subtype)

theorem rationalBasicTopToQuot_basicDiff (η : basicForms rationalEulerCoord 4) :
    rationalBasicTopToQuot (basicDiff rationalEulerCoord 4 η) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact (show divRange GenericField ≤ divRange GenericField ⊔ regularSubmodule genericF from
    le_sup_left) (rationalEulerCoefficient_basicDiff η)

/-- The coefficient comparison on rational Euler cohomology is well-defined on all boundaries. -/
def rationalH5ToRationalQuot : rationalEulerComplex.H 5 →ₗ[GenericField]
    RationalQuotient genericF :=
  (rationalEulerComplex.boundariesInCycles 5).liftQ
    (rationalBasicTopToQuot.comp (rationalEulerComplex.cycles 5).subtype) (by
      rintro ⟨ω, hω⟩ hbound
      change rationalBasicTopToQuot ω = 0
      have hb : ω ∈ rationalEulerComplex.boundaries 5 := hbound
      obtain ⟨η, hη⟩ : ∃ η : basicForms rationalEulerCoord 4,
          basicDiff rationalEulerCoord 4 η = ω :=
        (rationalEulerComplex.mem_boundaries_succ_iff 4 ω).mp hb
      exact (congrArg rationalBasicTopToQuot hη).symm.trans
        (rationalBasicTopToQuot_basicDiff η))

/-- The canonical coefficient comparison after inverting an additional polynomial. -/
def awayH5ToRationalQuot (G : GenericSpatialPoly) (hG : G ≠ 0) :
    (eulerComplexAway G).H 5 →ₗ[GenericField] RationalQuotient genericF :=
  rationalH5ToRationalQuot.comp
    ((awayToRationalChain (genericF * G) (mul_ne_zero genericF_ne_zero hG)).mapH 5)

theorem awayToRat_resAwayAlg (G : GenericSpatialPoly) (hG : G ≠ 0) :
    (awayToRat (genericF * G) (mul_ne_zero genericF_ne_zero hG)).comp (resAwayAlg G) =
      awayToRat genericF genericF_ne_zero := by
  apply IsLocalization.algHom_ext (Submonoid.powers genericF)
  apply AlgHom.ext
  intro P
  change awayToRat (genericF * G) (mul_ne_zero genericF_ne_zero hG)
    (resAwayAlg G (algebraMap GenericSpatialPoly LocalizedRing P)) = _
  rw [resAwayAlg_polynomial, awayToRat_algebraMap]
  exact (awayToRat_algebraMap genericF genericF_ne_zero P).symm

/-- The localized coefficient map factors the original canonical comparison. -/
theorem awayH5ToRationalQuot_resAway (G : GenericSpatialPoly) (hG : G ≠ 0)
    (α : eulerComplex.H 5) :
    awayH5ToRationalQuot G hG (resAway G α) = eulerH5ToRationalQuot α := by
  refine Submodule.Quotient.induction_on _ α ?_
  intro ω
  let ξ : eulerForms 5 := ω.val
  change (divRange GenericField ⊔ regularSubmodule genericF).mkQ
      (rationalEulerCoefficient (deRhamMap
        (awayToRat (genericF * G) (mul_ne_zero genericF_ne_zero hG)) 5
          (deRhamMap (resAwayAlg G) 5 ξ.val))) =
    (divRange GenericField ⊔ regularSubmodule genericF).mkQ
      (awayToRat genericF genericF_ne_zero (eulerVolumeCoefficient ξ.val))
  have hmap := LinearMap.congr_fun (deRhamMap_comp
    (awayToRat (genericF * G) (mul_ne_zero genericF_ne_zero hG)) (resAwayAlg G) 5) ξ.val
  simp only [LinearMap.comp_apply] at hmap
  rw [← hmap, awayToRat_resAwayAlg G hG, rationalEulerCoefficient_map]

theorem genericF_not_dvd_coordinate (i : Fin 6) : ¬ genericF ∣ (X i : GenericSpatialPoly) := by
  intro h
  have hd := totalDegree_le_of_dvd_of_isDomain h (X_ne_zero i)
  rw [genericF_homogeneous.totalDegree genericF_ne_zero, totalDegree_X] at hd
  omega

/-- Dividing by a coordinate preserves regularity along the generic sextic. -/
theorem regular_div_coordinate (i : Fin 6) {f : GenericSpatialRat}
    (hf : f ∈ regularSubmodule genericF) :
    f / rationalCoordinate i ∈ regularSubmodule genericF := by
  obtain ⟨P, D, hD, hFD, hf⟩ := (mem_genericRegular_iff f).mp hf
  apply (mem_genericRegular_iff _).mpr
  refine ⟨P, D * X i, mul_ne_zero hD (X_ne_zero i), ?_, ?_⟩
  · exact fun h ↦ (genericF_prime.dvd_or_dvd h).elim hFD (genericF_not_dvd_coordinate i)
  · rw [hf, rationalCoordinate, map_mul, div_div]

def awayPartialCoord (G : GenericSpatialPoly) (i : Fin 6) :
    KaehlerDifferential GenericField (Localization.Away G) →ₗ[Localization.Away G]
      Localization.Away G := (awayPartial G i).liftKaehlerDifferential

theorem awayPartialCoord_toRat (G : GenericSpatialPoly) (hG : G ≠ 0) (i : Fin 6)
    (ω : KaehlerDifferential GenericField (Localization.Away G)) :
    rationalPartialCoord i (kaehlerMap (awayToRat G hG) ω) =
      awayToRat G hG (awayPartialCoord G i ω) :=
  cotangent_natural (awayToRat G hG) (awayPartial G i) (rationalPartial i)
    (fun z ↦ (awayPartial_toRat G hG i z).symm) ω

theorem rationalConeFiveCoefficient_volume (i : Fin 6) :
    rationalConeFiveCoefficient i rationalEulerVolume = rationalCoordinate i := by
  rw [rationalEulerVolume, rationalConeFiveCoefficient_map]
  have he : eulerDerivation (algebraMap GenericSpatialPoly LocalizedRing (X i)) =
      algebraMap GenericSpatialPoly LocalizedRing (X i) := by
    simpa only [eulerCoord, Derivation.liftKaehlerDifferential_comp_D] using eulerCoord_D_X i
  have h := scalar_differential_wedge_eulerVolume
    (algebraMap GenericSpatialPoly LocalizedRing (X i))
  rw [he] at h
  have hform : deRhamWedge GenericField LocalizedRing 1 5
      ⟨ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i), by simp⟩ eulerVolume =
        algebraMap GenericSpatialPoly LocalizedRing (X i) • coneVolume := Subtype.ext h
  have happly (ω : deRhamModule GenericField LocalizedRing 5) :
      coneFiveCoefficient i ω = coneVolumeCoefficient (deRhamWedge GenericField LocalizedRing 1 5
        ⟨ExteriorAlgebra.ι LocalizedRing (coordinateDifferential i), by simp⟩ ω) := rfl
  have hsource : coneFiveCoefficient i eulerVolume =
      algebraMap GenericSpatialPoly LocalizedRing (X i) := by
    rw [happly, hform, map_smul, coneVolumeCoefficient_volume, smul_eq_mul, mul_one]
  exact (congrArg (awayToRat genericF genericF_ne_zero) hsource).trans
    (awayToRat_algebraMap genericF genericF_ne_zero (X i))

theorem rationalConeFiveCoefficient_away (G : GenericSpatialPoly) (hG : G ≠ 0)
    (i : Fin 6) (ω : deRhamModule GenericField (Localization.Away G) 5) :
    rationalConeFiveCoefficient i (deRhamMap (awayToRat G hG) 5 ω) =
      awayToRat G hG (coordinateCoefficient (awayPartialCoord G)
        (ExteriorAlgebra.ι (Localization.Away G)
          (coordinateDifferentialOver (Localization.Away G) i) * ω.val)) := by
  have h := coordinateCoefficient_natural (awayToRat G hG) (awayPartialCoord G)
    rationalPartialCoord (awayPartialCoord_toRat G hG)
    (ExteriorAlgebra.ι (Localization.Away G)
      (coordinateDifferentialOver (Localization.Away G) i) * ω.val)
  rw [map_mul, deRhamAlgMap_ι] at h
  have hcoord : kaehlerMap (awayToRat G hG)
      (coordinateDifferentialOver (Localization.Away G) i) =
        rationalCoordinateDifferential i := by
    simp only [coordinateDifferentialOver, kaehlerMap_D, awayToRat_algebraMap,
      rationalCoordinateDifferential, rationalCoordinate]
  rw [hcoord] at h
  exact h

/-- A basic top form regular away from `G` has a coefficient regular along `F`. -/
theorem rationalEulerCoefficient_regular (G : GenericSpatialPoly) (hG : G ≠ 0)
    (hFG : ¬ genericF ∣ G) (ω : basicForms (awayEulerCoord G) 5) :
    rationalEulerCoefficient (deRhamMap (awayToRat G hG) 5 ω.val) ∈
      regularSubmodule genericF := by
  let ξ := basicFormsMap (awayToRat G hG) (awayEulerCoord G) rationalEulerCoord
    (cotangent_natural (awayToRat G hG) (awayEuler G) rationalEulerDerivation
      (awayEuler_toRat G hG)) 5 ω
  have hrec := rationalEulerCoefficient_reconstruct ξ.val ξ.property.1
  have hcoef := congrArg (rationalConeFiveCoefficient 0) hrec
  rw [map_smul, rationalConeFiveCoefficient_volume, smul_eq_mul] at hcoef
  have hx : rationalCoordinate 0 ≠ 0 := by
    exact fun h ↦ (X_ne_zero (R := GenericField) 0)
      (IsFractionRing.injective GenericSpatialPoly GenericSpatialRat (h.trans (map_zero _).symm))
  have heq : rationalEulerCoefficient ξ.val =
      rationalConeFiveCoefficient 0 ξ.val / rationalCoordinate 0 :=
    (eq_div_iff hx).mpr hcoef
  rw [show deRhamMap (awayToRat G hG) 5 ω.val = ξ.val from rfl, heq]
  apply regular_div_coordinate
  rw [show ξ.val = deRhamMap (awayToRat G hG) 5 ω.val from rfl,
    rationalConeFiveCoefficient_away G hG]
  exact awayToRat_mem_regular G hG hFG _

theorem awayToRat_regToAwayAlg (G : GenericSpatialPoly) (hG : G ≠ 0) :
    (awayToRat (genericF * G) (mul_ne_zero genericF_ne_zero hG)).comp (regToAwayAlg G) =
      awayToRat G hG := by
  apply IsLocalization.algHom_ext (Submonoid.powers G)
  apply AlgHom.ext
  intro P
  change awayToRat (genericF * G) (mul_ne_zero genericF_ne_zero hG)
    (regToAwayAlg G (algebraMap GenericSpatialPoly (RegularAwayRing G) P)) = _
  rw [regToAwayAlg_polynomial, awayToRat_algebraMap]
  exact (awayToRat_algebraMap G hG P).symm

/-- The localized comparison kills precisely the regular contribution needed for support. -/
theorem awayH5ToRationalQuot_regToAway (G : GenericSpatialPoly) (hG : G ≠ 0)
    (hFG : ¬ genericF ∣ G) (β : (eulerComplexRegular G).H 5) :
    awayH5ToRationalQuot G hG (regToAway G β) = 0 := by
  refine Submodule.Quotient.induction_on _ β ?_
  intro ω
  let ξ : basicForms (awayEulerCoord G) 5 := ω.val
  change (divRange GenericField ⊔ regularSubmodule genericF).mkQ
    (rationalEulerCoefficient (deRhamMap
      (awayToRat (genericF * G) (mul_ne_zero genericF_ne_zero hG)) 5
        (deRhamMap (regToAwayAlg G) 5 ξ.val))) = 0
  have hmap := LinearMap.congr_fun (deRhamMap_comp
    (awayToRat (genericF * G) (mul_ne_zero genericF_ne_zero hG)) (regToAwayAlg G) 5) ξ.val
  simp only [LinearMap.comp_apply] at hmap
  rw [← hmap, awayToRat_regToAwayAlg G hG]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact (show regularSubmodule genericF ≤ divRange GenericField ⊔ regularSubmodule genericF from
    le_sup_right) (rationalEulerCoefficient_regular G hG hFG ξ)

end Euler

/-- The localized cone rings, exposed at the bridge namespace. -/
abbrev LocalizedAwayRing := Euler.LocalizedAwayRing

abbrev RegularAwayRing := Euler.RegularAwayRing

/-- The actual Euler complex after removing an additional divisor. -/
abbrev eulerComplexAway := Euler.eulerComplexAway

/-- The Euler complex of forms regular away from the additional divisor. -/
abbrev eulerComplexRegular := Euler.eulerComplexRegular

/-- Canonical restriction and regular inclusion on fifth Euler cohomology. -/
abbrev resAway := Euler.resAway

abbrev regToAway := Euler.regToAway

/-- The localized rational comparison extending the original coefficient map. -/
abbrev awayH5ToRationalQuot := Euler.awayH5ToRationalQuot

/-- Cohomology classes represented by homogeneous paired-exchange pole numerators. -/
def homogeneousPoleSector : Submodule GenericField (Euler.eulerComplex.H 5) :=
  chiSymbols.map griffithsSymbolMap

/-- The polynomial frame is onto the explicitly constructed homogeneous pole sector. -/
theorem griffithsSymbol_surjective_homogeneousPoleSector (α : Euler.eulerComplex.H 5)
    (hα : α ∈ homogeneousPoleSector) :
    ∃ v : Label → GenericField, griffithsSymbolMap (vectorRealize genericF v) = α := by
  have hrange : α ∈ LinearMap.range (griffithsSymbolMap.comp (vectorRealize genericF)) := by
    rw [range_griffithsFrame_eq_homogeneousPoleSector]
    exact hα
  obtain ⟨v, hv⟩ := hrange
  exact ⟨v, hv⟩

/-- An actual cohomological support condition on a nonzero represented pole class forces
a nonzero vector in the rational frame kernel. No divergence witness is assumed. -/
theorem genericFrameKernel_ne_bot_of_supported_poleClass
    (G : GenericSpatialPoly) (hG : G ≠ 0) (hFG : ¬ genericF ∣ G)
    (α : Euler.eulerComplex.H 5) (hα : α ∈ homogeneousPoleSector) (hne : α ≠ 0)
    (hsupport : Euler.resAway G α ∈ LinearMap.range (Euler.regToAway G)) :
    genericFrameKernel ≠ ⊥ := by
  obtain ⟨v, hv⟩ := griffithsSymbol_surjective_homogeneousPoleSector α hα
  obtain ⟨β, hβ⟩ := hsupport
  have hzero : eulerH5ToRationalQuot α = 0 := by
    rw [← Euler.awayH5ToRationalQuot_resAway G hG α, ← hβ]
    exact Euler.awayH5ToRationalQuot_regToAway G hG hFG β
  have hxmem : vectorRealize genericF v ∈ chiSymbols := by
    rw [← range_vectorRealize_eq_chiSymbols]
    exact ⟨v, rfl⟩
  let x : chiSymbols := ⟨vectorRealize genericF v, hxmem⟩
  apply genericFrameKernel_ne_bot_of_symbol x
  · intro hx
    apply hne
    have hxval : vectorRealize genericF v = 0 := congrArg Subtype.val hx
    rw [← hv, hxval, map_zero]
  · change rationalRealize genericF genericF_ne_zero (vectorRealize genericF v) = 0
    rw [← rational_triangle, hv]
    exact hzero

namespace Symmetry

/-- Normal forms for the linear symmetry group. Three paired signs and the simultaneous
`Y` sign form the normal subgroup; the two exchanges act on it by conjugation. -/
@[ext] structure H where
  swaps : Fin 2 → ZMod 2
  signs : Fin 4 → ZMod 2
  deriving Fintype, DecidableEq

def groupMul (g h : H) : H :=
  ⟨g.swaps + h.swaps,
    ![g.signs 0 + h.signs 0 + g.swaps 0 * h.signs 3,
      g.signs 1 + h.signs 1 + g.swaps 1 * h.signs 3,
      g.signs 2 + h.signs 2, g.signs 3 + h.signs 3]⟩

def groupInv (g : H) : H :=
  ⟨g.swaps,
    ![g.signs 0 + g.swaps 0 * g.signs 3,
      g.signs 1 + g.swaps 1 * g.signs 3, g.signs 2, g.signs 3]⟩

theorem bit_two : (2 : ZMod 2) = 0 := by decide +kernel

theorem bit_three : (3 : ZMod 2) = 1 := by decide +kernel

theorem bit_four : (4 : ZMod 2) = 0 := by decide +kernel

instance : Group H where
  mul := groupMul
  one := ⟨0, 0⟩
  inv := groupInv
  mul_assoc g h k := by
    change groupMul (groupMul g h) k = groupMul g (groupMul h k)
    ext i <;> fin_cases i <;> simp [groupMul] <;> ring
  one_mul g := by
    change groupMul ⟨0, 0⟩ g = g
    ext i <;> fin_cases i <;> simp [groupMul]
  mul_one g := by
    change groupMul g ⟨0, 0⟩ = g
    ext i <;> fin_cases i <;> simp [groupMul]
  inv_mul_cancel g := by
    change groupMul (groupInv g) g = ⟨0, 0⟩
    ext i <;> fin_cases i <;> simp [groupMul, groupInv] <;>
      ring_nf <;> simp only [bit_two, mul_zero, add_zero]

theorem card_H : Fintype.card H = 64 := by
  have he : H ≃ (Fin 2 → ZMod 2) × (Fin 4 → ZMod 2) :=
    ⟨fun g ↦ (g.swaps, g.signs), fun g ↦ ⟨g.1, g.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr he]
  norm_num [Fintype.card_prod, Fintype.card_fun]

/-- Paired sign changes `(X_i,Y_i) ↦ (-X_i,-Y_i)`. -/
def pairedSign (i : Fin 3) : H := ⟨0, Pi.single i.castSucc 1⟩

/-- Simultaneous sign change of the three `Y` coordinates. -/
def ySign : H := ⟨0, ![0, 0, 0, 1]⟩

/-- The two exchanges `X_i ↔ Y_i`, for `i = 0,1`. -/
def exchange (i : Fin 2) : H := ⟨Pi.single i 1, 0⟩

/-- Coordinate permutations depend only on the two exchange bits. -/
def indexOf (b : Fin 2 → ZMod 2) : Fin 6 → Fin 6 :=
  ![if b 0 = 0 then 0 else 3, if b 1 = 0 then 1 else 4, 2,
    if b 0 = 0 then 3 else 0, if b 1 = 0 then 4 else 1, 5]

def coordinateIndex (g : H) : Fin 6 → Fin 6 := indexOf g.swaps

/-- Exponents of the coordinate signs, after applying the exchanges. -/
def coordinateSign (g : H) : Fin 6 → ZMod 2 :=
  ![g.signs 0 + g.signs 3 * g.swaps 0,
    g.signs 1 + g.signs 3 * g.swaps 1, g.signs 2,
    g.signs 0 + g.signs 3 * (1 + g.swaps 0),
    g.signs 1 + g.signs 3 * (1 + g.swaps 1), g.signs 2 + g.signs 3]

theorem coordinateIndex_one : coordinateIndex 1 = id := by
  decide +kernel

theorem coordinateSign_one : coordinateSign 1 = 0 := by
  decide +kernel

theorem indexOf_add : ∀ (b c : Fin 2 → ZMod 2) (j : Fin 6),
    indexOf (b + c) j = indexOf b (indexOf c j) := by
  decide +kernel

theorem coordinateIndex_mul (g h : H) (j : Fin 6) :
    coordinateIndex (g * h) j = coordinateIndex g (coordinateIndex h j) :=
  indexOf_add g.swaps h.swaps j

theorem bit_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have hb : b.val = 0 ∨ b.val = 1 := by
    have hlt := ZMod.val_lt b
    omega
  rcases hb with hb | hb
  · exact Or.inl (ZMod.val_injective 2 hb)
  · exact Or.inr (ZMod.val_injective 2 hb)

theorem coordinateSign_mul : ∀ (g h : H) (j : Fin 6),
    coordinateSign (g * h) j = coordinateSign h j + coordinateSign g (coordinateIndex h j) := by
  intro g h j
  change coordinateSign (groupMul g h) j = _
  rcases bit_eq_zero_or_one (g.swaps 0) with hg0 | hg0 <;>
    rcases bit_eq_zero_or_one (g.swaps 1) with hg1 | hg1 <;>
    rcases bit_eq_zero_or_one (h.swaps 0) with hh0 | hh0 <;>
    rcases bit_eq_zero_or_one (h.swaps 1) with hh1 | hh1 <;>
    fin_cases j <;>
    simp [coordinateSign, coordinateIndex, indexOf, groupMul, hg0, hg1, hh0, hh1] <;>
    ring_nf <;> simp only [bit_two, bit_three, bit_four, mul_zero, mul_one, add_zero]

/-- The two units corresponding to a binary sign. -/
def signUnit (b : ZMod 2) : GenericFieldˣ := if b = 0 then 1 else -1

@[simp] theorem signUnit_zero : signUnit 0 = 1 := by simp [signUnit]

theorem signUnit_add (a b : ZMod 2) : signUnit (a + b) = signUnit a * signUnit b := by
  rcases bit_eq_zero_or_one a with ha | ha <;>
    rcases bit_eq_zero_or_one b with hb | hb <;>
    norm_num [ha, hb, signUnit, bit_two]; exact bit_two

/-- The character of the Euler-volume sector: exchanges are odd; paired signs and the
simultaneous `Y` sign are even on differential forms. -/
def chi : H →* GenericFieldˣ where
  toFun g := signUnit (g.swaps 0 + g.swaps 1)
  map_one' := by
    change signUnit (0 + 0) = 1
    simp
  map_mul' g h := by
    change signUnit ((g.swaps 0 + h.swaps 0) + (g.swaps 1 + h.swaps 1)) = _
    rw [show (g.swaps 0 + h.swaps 0) + (g.swaps 1 + h.swaps 1) =
      (g.swaps 0 + g.swaps 1) + (h.swaps 0 + h.swaps 1) by abel, signUnit_add]

/-- The exact signed coordinate action on polynomials. -/
def polynomialAction (g : H) : GenericSpatialPoly →ₐ[GenericField] GenericSpatialPoly :=
  aeval (fun j ↦ C (signUnit (coordinateSign g j) : GenericField) * X (coordinateIndex g j))

@[simp] theorem polynomialAction_C (g : H) (a : GenericField) :
    polynomialAction g (C a) = C a := (polynomialAction g).commutes a

@[simp] theorem polynomialAction_X (g : H) (j : Fin 6) :
    polynomialAction g (X j) =
      C (signUnit (coordinateSign g j) : GenericField) * X (coordinateIndex g j) :=
  aeval_X _ _

theorem polynomialAction_one : polynomialAction 1 = AlgHom.id GenericField GenericSpatialPoly := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [coordinateIndex_one, coordinateSign_one]

theorem polynomialAction_mul (g h : H) : polynomialAction (g * h) =
    (polynomialAction g).comp (polynomialAction h) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [polynomialAction_X, AlgHom.comp_apply, map_mul, polynomialAction_C,
    coordinateIndex_mul, coordinateSign_mul, signUnit_add, Units.val_mul]
  ring

/-- Each coordinate substitution is an algebra automorphism. -/
def polynomialEquiv (g : H) : GenericSpatialPoly ≃ₐ[GenericField] GenericSpatialPoly :=
  AlgEquiv.ofAlgHom (polynomialAction g) (polynomialAction g⁻¹)
    (by rw [← polynomialAction_mul, mul_inv_cancel, polynomialAction_one])
    (by rw [← polynomialAction_mul, inv_mul_cancel, polynomialAction_one])

/-- The coordinate automorphisms form a genuine representation of the order-64 group. -/
def polynomialRepresentation : H →* (GenericSpatialPoly ≃ₐ[GenericField] GenericSpatialPoly) where
  toFun := polynomialEquiv
  map_one' := by
    apply AlgEquiv.ext
    intro P
    exact AlgHom.congr_fun polynomialAction_one P
  map_mul' g h := by
    apply AlgEquiv.ext
    intro P
    exact AlgHom.congr_fun (polynomialAction_mul g h) P

instance polynomialMulSemiringAction : MulSemiringAction H GenericSpatialPoly :=
  MulSemiringAction.compHom GenericSpatialPoly polynomialRepresentation

@[simp] theorem polynomial_smul (g : H) (P : GenericSpatialPoly) :
    g • P = polynomialAction g P := rfl

theorem pairedSign_sq : ∀ i : Fin 3, pairedSign i * pairedSign i = 1 := by
  intro i
  change groupMul (pairedSign i) (pairedSign i) = ⟨0, 0⟩
  ext j <;> fin_cases i <;> fin_cases j <;>
    norm_num [groupMul, pairedSign, Pi.single_apply] <;> exact bit_two

theorem ySign_sq : ySign * ySign = 1 := by
  change groupMul ySign ySign = ⟨0, 0⟩
  ext j <;> fin_cases j <;> norm_num [groupMul, ySign]; exact bit_two

theorem exchange_sq : ∀ i : Fin 2, exchange i * exchange i = 1 := by
  intro i
  change groupMul (exchange i) (exchange i) = ⟨0, 0⟩
  ext j <;> fin_cases i <;> fin_cases j <;>
    norm_num [groupMul, exchange, Pi.single_apply] <;> exact bit_two

theorem coordinateIndex_pairedSign : ∀ i : Fin 3, coordinateIndex (pairedSign i) = id := by
  decide +kernel

theorem coordinateSign_pairedSign : ∀ (i : Fin 3) (j : Fin 6),
    coordinateSign (pairedSign i) j = if j.val % 3 = i.val then 1 else 0 := by
  decide +kernel

theorem coordinateIndex_ySign : coordinateIndex ySign = id := by
  decide +kernel

theorem coordinateSign_ySign : ∀ j : Fin 6,
    coordinateSign ySign j = if 3 ≤ j.val then 1 else 0 := by
  decide +kernel

theorem coordinateIndex_exchange_zero : coordinateIndex (exchange 0) = perm0 := by
  decide +kernel

theorem coordinateIndex_exchange_one : coordinateIndex (exchange 1) = perm1 := by
  decide +kernel

theorem coordinateSign_exchange : ∀ i : Fin 2, coordinateSign (exchange i) = 0 := by
  decide +kernel

@[simp] theorem chi_pairedSign (i : Fin 3) : chi (pairedSign i) = 1 := by
  fin_cases i <;> norm_num [chi, pairedSign, signUnit]

@[simp] theorem chi_ySign : chi ySign = 1 := by norm_num [chi, ySign, signUnit]

@[simp] theorem chi_exchange (i : Fin 2) : chi (exchange i) = -1 := by
  fin_cases i <;> norm_num [chi, exchange, signUnit]

/-- The six-generator normal form of a linear symmetry. -/
def generatorWord (g : H) : H :=
  pairedSign 0 ^ (g.signs 0).val * pairedSign 1 ^ (g.signs 1).val *
    pairedSign 2 ^ (g.signs 2).val * ySign ^ (g.signs 3).val *
      exchange 0 ^ (g.swaps 0).val * exchange 1 ^ (g.swaps 1).val

theorem generatorWord_eq (g : H) : generatorWord g = g := by
  have hb : ∀ (h : H) (j : Fin 2), (generatorWord h).swaps j = h.swaps j := by decide +kernel
  have ha : ∀ (h : H) (j : Fin 4), (generatorWord h).signs j = h.signs j := by decide +kernel
  ext j
  · exact hb g j
  · exact ha g j

private theorem signUnit_one_val : (signUnit 1 : GenericField) = -1 := by
  simp [signUnit]

theorem polynomialAction_monomial_of_id (g : H) (hid : coordinateIndex g = id)
    (e : Fin 6 →₀ ℕ) (c : GenericField) :
    polynomialAction g (monomial e c) =
      (∏ j : Fin 6, (signUnit (coordinateSign g j) : GenericField) ^ (e j)) • monomial e c := by
  rw [monomial_eq, map_mul, polynomialAction_C, map_finsuppProd]
  simp_rw [map_pow]
  have hprod : (e.prod fun j k ↦ polynomialAction g (X j) ^ k) =
      C (∏ j : Fin 6, (signUnit (coordinateSign g j) : GenericField) ^ (e j)) *
        e.prod fun j k ↦ (X j : GenericSpatialPoly) ^ k := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp only [polynomialAction_X, hid, id_eq, mul_pow, ← map_pow, Finset.prod_mul_distrib,
      ← map_prod]
  rw [hprod, smul_eq_C_mul]
  ring

theorem coeff_polynomialAction_of_id (g : H) (hid : coordinateIndex g = id)
    (P : GenericSpatialPoly) (d : Fin 6 →₀ ℕ) :
    (polynomialAction g P).coeff d =
      (∏ j : Fin 6, (signUnit (coordinateSign g j) : GenericField) ^ (d j)) * P.coeff d := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  simp_rw [polynomialAction_monomial_of_id g hid, coeff_smul, coeff_monomial, smul_eq_mul]
  by_cases hd : d ∈ P.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hbd; simp [hbd]
    · intro h; exact (h hd).elim
  · have h0 : P.coeff d = 0 := by
      by_contra hne
      exact hd (MvPolynomial.mem_support_iff.mpr hne)
    rw [h0, mul_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hbd : b ≠ d := fun h ↦ hd (h ▸ hb)
    simp [hbd]

private theorem neg_one_pow_eq_one_iff (m : ℕ) :
    (-1 : GenericField) ^ m = 1 ↔ m % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hev : Even m := Nat.even_iff.mpr hm
    simp [hm, hev.neg_one_pow]
  · have hodd : Odd m := Nat.odd_iff.mpr hm
    rw [hodd.neg_one_pow, hm]
    constructor
    · intro h; exfalso; norm_num at h
    · intro h; omega

private theorem neg_one_pow_eq_neg_one_iff (m : ℕ) :
    (-1 : GenericField) ^ m = -1 ↔ m % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hev : Even m := Nat.even_iff.mpr hm
    rw [hev.neg_one_pow, hm]
    constructor
    · intro h; exfalso; norm_num at h
    · intro h; omega
  · have hodd : Odd m := Nat.odd_iff.mpr hm
    simp [hm, hodd.neg_one_pow]

private theorem pairedSign_prod_factor (i : Fin 3) (d : Fin 6 →₀ ℕ) :
    (∏ j : Fin 6, (signUnit (coordinateSign (pairedSign i) j) : GenericField) ^ (d j)) =
      match i with
      | 0 => (-1 : GenericField) ^ (d 0 + d 3)
      | 1 => (-1 : GenericField) ^ (d 1 + d 4)
      | 2 => (-1 : GenericField) ^ (d 2 + d 5) := by
  match i with
  | 0 =>
    have hs : coordinateSign (pairedSign 0) 0 = 1 ∧ coordinateSign (pairedSign 0) 1 = 0 ∧
        coordinateSign (pairedSign 0) 2 = 0 ∧ coordinateSign (pairedSign 0) 3 = 1 ∧
        coordinateSign (pairedSign 0) 4 = 0 ∧ coordinateSign (pairedSign 0) 5 = 0 := by decide
    rcases hs with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [Fin.prod_univ_six, h0, h1, h2, h3, h4, h5, signUnit_zero, Units.val_one,
      signUnit_one_val, one_pow, mul_one, pow_add]
  | 1 =>
    have hs : coordinateSign (pairedSign 1) 0 = 0 ∧ coordinateSign (pairedSign 1) 1 = 1 ∧
        coordinateSign (pairedSign 1) 2 = 0 ∧ coordinateSign (pairedSign 1) 3 = 0 ∧
        coordinateSign (pairedSign 1) 4 = 1 ∧ coordinateSign (pairedSign 1) 5 = 0 := by decide
    rcases hs with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [Fin.prod_univ_six, h0, h1, h2, h3, h4, h5, signUnit_zero, Units.val_one,
      signUnit_one_val, one_pow, one_mul, mul_one, pow_add]
  | 2 =>
    have hs : coordinateSign (pairedSign 2) 0 = 0 ∧ coordinateSign (pairedSign 2) 1 = 0 ∧
        coordinateSign (pairedSign 2) 2 = 1 ∧ coordinateSign (pairedSign 2) 3 = 0 ∧
        coordinateSign (pairedSign 2) 4 = 0 ∧ coordinateSign (pairedSign 2) 5 = 1 := by decide
    rcases hs with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [Fin.prod_univ_six, h0, h1, h2, h3, h4, h5, signUnit_zero, Units.val_one,
      signUnit_one_val, one_pow, one_mul, mul_one, pow_add]

private theorem ySign_prod_factor (d : Fin 6 →₀ ℕ) :
    (∏ j : Fin 6, (signUnit (coordinateSign ySign j) : GenericField) ^ (d j)) =
      (-1 : GenericField) ^ (d 3 + d 4 + d 5) := by
  have hs : coordinateSign ySign 0 = 0 ∧ coordinateSign ySign 1 = 0 ∧
      coordinateSign ySign 2 = 0 ∧ coordinateSign ySign 3 = 1 ∧
      coordinateSign ySign 4 = 1 ∧ coordinateSign ySign 5 = 1 := by decide
  rcases hs with ⟨h0, h1, h2, h3, h4, h5⟩
  simp only [Fin.prod_univ_six, h0, h1, h2, h3, h4, h5, signUnit_zero, Units.val_one,
    signUnit_one_val, one_pow, one_mul, pow_add]

theorem polynomialAction_exchange_zero :
    polynomialAction (exchange 0) = rename perm0 := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [polynomialAction_X, coordinateIndex_exchange_zero, coordinateSign_exchange,
    Pi.zero_apply, signUnit_zero, Units.val_one, map_one, one_mul, rename_X]

theorem polynomialAction_exchange_one :
    polynomialAction (exchange 1) = rename perm1 := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [polynomialAction_X, coordinateIndex_exchange_one, coordinateSign_exchange,
    Pi.zero_apply, signUnit_zero, Units.val_one, map_one, one_mul, rename_X]

theorem orbit_ySign_fixed (e : Fin 40) :
    polynomialAction ySign (orbitPoly GenericField (E40 e)) = orbitPoly GenericField (E40 e) := by
  ext d
  rw [coeff_polynomialAction_of_id ySign coordinateIndex_ySign, ySign_prod_factor]
  by_cases hd : (orbitPoly GenericField (E40 e)).coeff d = 0
  · rw [hd, mul_zero]
  · have hw := (orbit_homogeneous GenericField (E40 e) (E40_pairedEven e)) hd
    rw [weight_character _ 0 (E40_even e) (E40_pairedEven e), E40_deg] at hw
    have ht : toExp (fun j ↦ d j) = d := by ext j; rfl
    rw [← ht, weight_toExp] at hw
    simp only [grade, Prod.mk.injEq, Nat.cast_zero] at hw
    rw [(neg_one_pow_eq_one_iff _).mpr
      (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp hw.2.1)), one_mul]

theorem orbit_pairedSign_fixed (i : Fin 3) (e : Fin 40) :
    polynomialAction (pairedSign i) (orbitPoly GenericField (E40 e)) =
      orbitPoly GenericField (E40 e) := by
  ext d
  rw [coeff_polynomialAction_of_id (pairedSign i) (coordinateIndex_pairedSign i),
    pairedSign_prod_factor i]
  by_cases hd : (orbitPoly GenericField (E40 e)).coeff d = 0
  · rw [hd, mul_zero]
  · have hw := (orbit_homogeneous GenericField (E40 e) (E40_pairedEven e)) hd
    rw [weight_character _ 0 (E40_even e) (E40_pairedEven e), E40_deg] at hw
    have ht : toExp (fun j ↦ d j) = d := by ext j; rfl
    rw [← ht, weight_toExp] at hw
    simp only [grade, Prod.mk.injEq, Nat.cast_zero] at hw
    rcases hw with ⟨_, _, h0, h1, h2⟩
    match i with
    | 0 => rw [(neg_one_pow_eq_one_iff _).mpr
        (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp h0)), one_mul]
    | 1 => rw [(neg_one_pow_eq_one_iff _).mpr
        (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp h1)), one_mul]
    | 2 => rw [(neg_one_pow_eq_one_iff _).mpr
        (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp h2)), one_mul]

theorem orbit_exchange_fixed (i : Fin 2) (e : Fin 40) :
    polynomialAction (exchange i) (orbitPoly GenericField (E40 e)) =
      orbitPoly GenericField (E40 e) := by
  fin_cases i
  · change polynomialAction (exchange 0) (orbitPoly GenericField (E40 e)) = _
    simpa only [polynomialAction_exchange_zero] using
      (rename_orbitPoly (R := GenericField) perm0 (E40 e) (orbit_image_perm0 (E40 e)))
  · change polynomialAction (exchange 1) (orbitPoly GenericField (E40 e)) = _
    simpa only [polynomialAction_exchange_one] using
      (rename_orbitPoly (R := GenericField) perm1 (E40 e) (orbit_image_perm1 (E40 e)))

theorem polynomialAction_genericF_of_orbits (g : H)
    (hg : ∀ e : Fin 40, polynomialAction g (orbitPoly GenericField (E40 e)) =
      orbitPoly GenericField (E40 e)) : polynomialAction g genericF = genericF := by
  simp only [genericF, universalF, map_sum, map_mul, map_C, orbitPoly_map,
    polynomialAction_C, hg]

theorem polynomialAction_pairedSign_genericF (i : Fin 3) :
    polynomialAction (pairedSign i) genericF = genericF :=
  polynomialAction_genericF_of_orbits _ (orbit_pairedSign_fixed i)

theorem polynomialAction_ySign_genericF : polynomialAction ySign genericF = genericF :=
  polynomialAction_genericF_of_orbits _ orbit_ySign_fixed

theorem polynomialAction_exchange_genericF (i : Fin 2) :
    polynomialAction (exchange i) genericF = genericF :=
  polynomialAction_genericF_of_orbits _ (orbit_exchange_fixed i)

theorem polynomialAction_pow_fixed {g : H}
    (hg : polynomialAction g genericF = genericF) (n : ℕ) :
    polynomialAction (g ^ n) genericF = genericF := by
  induction n with
  | zero => rw [pow_zero, polynomialAction_one]; rfl
  | succ n ih =>
    rw [pow_succ, polynomialAction_mul, AlgHom.comp_apply, hg, ih]

/-- Every linear symmetry preserves the fixed generic sextic equation. -/
theorem polynomialAction_genericF (g : H) : polynomialAction g genericF = genericF := by
  rw [← generatorWord_eq g]
  simp only [generatorWord, polynomialAction_mul, AlgHom.comp_apply,
    polynomialAction_pow_fixed (polynomialAction_pairedSign_genericF 0),
    polynomialAction_pow_fixed (polynomialAction_pairedSign_genericF 1),
    polynomialAction_pow_fixed (polynomialAction_pairedSign_genericF 2),
    polynomialAction_pow_fixed polynomialAction_ySign_genericF,
    polynomialAction_pow_fixed (polynomialAction_exchange_genericF 0),
    polynomialAction_pow_fixed (polynomialAction_exchange_genericF 1)]

/-- Equation preservation makes the image of the inverted equation a unit. -/
theorem localizedMapOf_unit (φ : GenericSpatialPoly →ₐ[GenericField] GenericSpatialPoly)
    (hφ : φ genericF = genericF) :
    IsUnit (((IsScalarTower.toAlgHom GenericField GenericSpatialPoly Euler.LocalizedRing).comp φ)
      genericF) := by
  change IsUnit (algebraMap GenericSpatialPoly Euler.LocalizedRing (φ genericF))
  rw [hφ]
  exact IsLocalization.Away.algebraMap_isUnit genericF

def localizedMapOf (φ : GenericSpatialPoly →ₐ[GenericField] GenericSpatialPoly)
    (hφ : φ genericF = genericF) : Euler.LocalizedRing →ₐ[GenericField] Euler.LocalizedRing :=
  IsLocalization.Away.liftAlgHom genericF (localizedMapOf_unit φ hφ)

@[simp] theorem localizedMapOf_polynomial
    (φ : GenericSpatialPoly →ₐ[GenericField] GenericSpatialPoly) (hφ : φ genericF = genericF)
    (P : GenericSpatialPoly) :
    localizedMapOf φ hφ (algebraMap GenericSpatialPoly Euler.LocalizedRing P) =
      algebraMap GenericSpatialPoly Euler.LocalizedRing (φ P) :=
  IsLocalization.Away.lift_eq genericF (localizedMapOf_unit φ hφ) P

/-- A linear substitution preserving the equation commutes with the localized Euler field. -/
theorem localizedMapOf_euler (φ : GenericSpatialPoly →ₐ[GenericField] GenericSpatialPoly)
    (hφ : φ genericF = genericF) (hlin : ∀ i : Fin 6, (φ (X i)).IsHomogeneous 1)
    (z : Euler.LocalizedRing) :
    Euler.eulerDerivation (localizedMapOf φ hφ z) =
      localizedMapOf φ hφ (Euler.eulerDerivation z) := by
  have hXi (i : Fin 6) :
      Euler.eulerDerivation (localizedMapOf φ hφ
        (algebraMap GenericSpatialPoly Euler.LocalizedRing (X i))) =
      localizedMapOf φ hφ (Euler.eulerDerivation
        (algebraMap GenericSpatialPoly Euler.LocalizedRing (X i))) := by
    rw [localizedMapOf_polynomial, Euler.eulerDerivation_polynomial (hlin i),
      Euler.eulerDerivation_polynomial (isHomogeneous_X GenericField i)]
    simp only [Nat.cast_one, one_mul, localizedMapOf_polynomial]
  apply Euler.derivation_localization_natural (Submonoid.powers genericF)
    (localizedMapOf φ hφ) Euler.eulerDerivation Euler.eulerDerivation
  intro P
  induction P using MvPolynomial.induction_on with
  | C c =>
    change Euler.eulerDerivation
      (localizedMapOf φ hφ (algebraMap GenericField Euler.LocalizedRing c)) =
      localizedMapOf φ hφ (Euler.eulerDerivation (algebraMap GenericField Euler.LocalizedRing c))
    rw [(localizedMapOf φ hφ).commutes, Derivation.map_algebraMap, map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Euler.eulerDerivation.leibniz, smul_eq_mul, map_add, hP, hXi]

theorem polynomialAction_linear (g : H) (i : Fin 6) :
    (polynomialAction g (X i)).IsHomogeneous 1 := by
  rw [polynomialAction_X]
  exact (isHomogeneous_C (Fin 6) _).mul (isHomogeneous_X GenericField _)

def localizedAction (g : H) : Euler.LocalizedRing →ₐ[GenericField] Euler.LocalizedRing :=
  localizedMapOf (polynomialAction g) (polynomialAction_genericF g)

@[simp] theorem localizedAction_polynomial (g : H) (P : GenericSpatialPoly) :
    localizedAction g (algebraMap GenericSpatialPoly Euler.LocalizedRing P) =
      algebraMap GenericSpatialPoly Euler.LocalizedRing (polynomialAction g P) :=
  localizedMapOf_polynomial _ _ P

theorem localizedAction_one :
    localizedAction 1 = AlgHom.id GenericField Euler.LocalizedRing := by
  apply IsLocalization.algHom_ext (Submonoid.powers genericF)
  apply AlgHom.ext
  intro P
  change localizedAction 1 (algebraMap GenericSpatialPoly Euler.LocalizedRing P) = _
  rw [localizedAction_polynomial, polynomialAction_one]
  rfl

theorem localizedAction_mul (g h : H) :
    localizedAction (g * h) = (localizedAction g).comp (localizedAction h) := by
  apply IsLocalization.algHom_ext (Submonoid.powers genericF)
  apply AlgHom.ext
  intro P
  change localizedAction (g * h) (algebraMap GenericSpatialPoly Euler.LocalizedRing P) =
    localizedAction g (localizedAction h (algebraMap GenericSpatialPoly Euler.LocalizedRing P))
  simp only [localizedAction_polynomial, polynomialAction_mul, AlgHom.comp_apply]

theorem localizedAction_euler (g : H) (z : Euler.LocalizedRing) :
    Euler.eulerDerivation (localizedAction g z) =
      localizedAction g (Euler.eulerDerivation z) :=
  localizedMapOf_euler _ _ (polynomialAction_linear g) z
open HodgeComputer.CechDeRham

theorem localizedAction_cotangent (g : H)
    (ω : KaehlerDifferential GenericField Euler.LocalizedRing) :
    Euler.eulerCoord (kaehlerMap (localizedAction g) ω) = localizedAction g (Euler.eulerCoord ω) :=
  Euler.cotangent_natural _ Euler.eulerDerivation Euler.eulerDerivation
    (localizedAction_euler g) ω

/-- The symmetry action by actual cochain maps on the Euler basic complex. -/
def actionChain (g : H) : KChainMap Euler.eulerComplex Euler.eulerComplex :=
  Euler.basicComplexMap (localizedAction g) Euler.eulerCoord Euler.eulerCoord
    (localizedAction_cotangent g)

theorem actionChain_one : actionChain 1 = KChainMap.id Euler.eulerComplex := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat p =>
    apply LinearMap.ext
    intro ω
    apply Subtype.ext
    have hmap : deRhamMap (localizedAction 1) p = LinearMap.id := by
      rw [localizedAction_one, deRhamMap_id]
    exact LinearMap.congr_fun hmap ω.val
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl

theorem actionChain_mul (g h : H) : actionChain (g * h) = (actionChain g).comp (actionChain h) := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat p =>
    apply LinearMap.ext
    intro ω
    apply Subtype.ext
    have hmap : deRhamMap (localizedAction (g * h)) p =
        (deRhamMap (localizedAction g) p).comp (deRhamMap (localizedAction h) p) := by
      rw [localizedAction_mul, deRhamMap_comp]
    exact LinearMap.congr_fun hmap ω.val
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl

/-- The induced representation on actual fifth Euler cohomology. -/
def eulerH5Action : H →* Module.End GenericField (Euler.eulerComplex.H 5) where
  toFun g := (actionChain g).mapH 5
  map_one' := by rw [actionChain_one, KChainMap.mapH_id]; rfl
  map_mul' g h := by
    rw [actionChain_mul, KChainMap.mapH_comp]
    rfl

section CharacterAverage
variable {V : Type*} [AddCommGroup V] [Module GenericField V]

def twistedRepresentation (ρ : H →* Module.End GenericField V) :
    H →* Module.End GenericField V where
  toFun g := (chi g : GenericField) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply,
      mul_apply_eq_comp, map_smul, smul_smul]
    rw [mul_comm]

/-- Averaging the representation twisted by the differential-form character. -/
def characterAverage (ρ : H →* Module.End GenericField V) : Module.End GenericField V :=
  (1 / 64 : GenericField) • ∑ g : H, twistedRepresentation ρ g

theorem average_mul_left (ρ : H →* Module.End GenericField V) (g : H) :
    ρ g * ((1 / 64 : GenericField) • ∑ h : H, ρ h) =
      (1 / 64 : GenericField) • ∑ h : H, ρ h := by
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  simp_rw [← ρ.map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ ↦ rfl)

theorem twistedRepresentation_average (ρ : H →* Module.End GenericField V) (g : H) :
    twistedRepresentation ρ g * characterAverage ρ = characterAverage ρ :=
  average_mul_left (twistedRepresentation ρ) g

theorem characterAverage_idempotent (ρ : H →* Module.End GenericField V) :
    (characterAverage ρ).comp (characterAverage ρ) = characterAverage ρ := by
  change characterAverage ρ * characterAverage ρ = characterAverage ρ
  calc
    _ = (1 / 64 : GenericField) • ∑ g : H,
        twistedRepresentation ρ g * characterAverage ρ := by
      change ((1 / 64 : GenericField) • ∑ g : H, twistedRepresentation ρ g) *
        characterAverage ρ = _
      rw [smul_mul_assoc, Finset.sum_mul]
    _ = (1 / 64 : GenericField) • ∑ _g : H, characterAverage ρ := by
      simp only [twistedRepresentation_average]
    _ = characterAverage ρ := by
      rw [Finset.sum_const, Finset.card_univ, card_H,
        ← Nat.cast_smul_eq_nsmul GenericField, smul_smul]
      norm_num

end CharacterAverage

def localizedEquiv (g : H) : Euler.LocalizedRing ≃ₐ[GenericField] Euler.LocalizedRing :=
  AlgEquiv.ofAlgHom (localizedAction g) (localizedAction g⁻¹)
    (by rw [← localizedAction_mul, mul_inv_cancel, localizedAction_one])
    (by rw [← localizedAction_mul, inv_mul_cancel, localizedAction_one])

def localizedRepresentation :
    H →* (Euler.LocalizedRing ≃ₐ[GenericField] Euler.LocalizedRing) where
  toFun := localizedEquiv
  map_one' := by
    apply AlgEquiv.ext
    intro z
    exact AlgHom.congr_fun localizedAction_one z
  map_mul' g h := by
    apply AlgEquiv.ext
    intro z
    exact AlgHom.congr_fun (localizedAction_mul g h) z

instance localizedMulSemiringAction : MulSemiringAction H Euler.LocalizedRing :=
  MulSemiringAction.compHom Euler.LocalizedRing localizedRepresentation

instance eulerH5DistribMulAction : DistribMulAction H (Euler.eulerComplex.H 5) :=
  DistribMulAction.compHom (Euler.eulerComplex.H 5) eulerH5Action

@[simp] theorem eulerH5_smul (g : H) (α : Euler.eulerComplex.H 5) :
    g • α = eulerH5Action g α := rfl

instance eulerH5SMulCommClass : SMulCommClass H GenericField (Euler.eulerComplex.H 5) where
  smul_comm g a α := (eulerH5Action g).map_smul a α

theorem chi_mul_self (g : H) : (chi g : GenericField) * (chi g : GenericField) = 1 := by
  rcases bit_eq_zero_or_one (g.swaps 0 + g.swaps 1) with hb | hb <;> simp [chi, signUnit, hb]

/-- The canonical character projector on actual fifth Euler cohomology. -/
def projChi : Euler.eulerComplex.H 5 →ₗ[GenericField] Euler.eulerComplex.H 5 :=
  characterAverage eulerH5Action

theorem projChi_idempotent : projChi.comp projChi = projChi :=
  characterAverage_idempotent eulerH5Action

theorem projChi_apply (α : Euler.eulerComplex.H 5) :
    projChi α = (1 / 64 : GenericField) • ∑ g : H, (chi g : GenericField) • (g • α) := by
  rw [projChi, characterAverage, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1

/-- The character eigenspace, constructed as the range of the canonical projector. -/
def eulerH5Chi : Submodule GenericField (Euler.eulerComplex.H 5) := LinearMap.range projChi

theorem projChi_character (α : Euler.eulerComplex.H 5) (g : H) :
    g • projChi α = (chi g : GenericField) • projChi α := by
  have h := LinearMap.congr_fun (twistedRepresentation_average eulerH5Action g) α
  change (chi g : GenericField) • (g • projChi α) = projChi α at h
  have h' := congrArg (fun β : Euler.eulerComplex.H 5 ↦ (chi g : GenericField) • β) h
  rw [smul_smul, chi_mul_self, one_smul] at h'
  exact h'

theorem mem_eulerH5Chi_iff (α : Euler.eulerComplex.H 5) :
    α ∈ eulerH5Chi ↔ ∀ g : H, g • α = (chi g : GenericField) • α := by
  constructor
  · rintro ⟨β, hβ⟩ g
    rw [← hβ]
    exact projChi_character β g
  · intro hα
    refine ⟨α, ?_⟩
    rw [projChi_apply]
    simp_rw [hα, smul_smul, chi_mul_self, one_smul]
    rw [Finset.sum_const, Finset.card_univ, card_H,
      ← Nat.cast_smul_eq_nsmul GenericField, smul_smul]
    norm_num

/-! ### Exact identification of `eulerH5Chi` with `homogeneousPoleSector` -/

/-- Every basic five-form has scalar coefficient of Euler degree `-6`. -/
theorem eulerTopForm_weight (ω : Euler.eulerForms 5) :
    Euler.eulerDerivation (Euler.basicTopCoefficient ω) =
      -(6 : Euler.LocalizedRing) * Euler.basicTopCoefficient ω := by
  let f := Euler.basicTopCoefficient ω
  have hrep : f • Euler.eulerVolume = ω.val :=
    Euler.eulerVolumeCoefficient_reconstruct ω.val ω.property.1
  have hlie := congrArg (fun γ : deRhamModule GenericField Euler.LocalizedRing 5 ↦
    Euler.lieDeriv Euler.eulerCoord γ.val) hrep
  rw [ω.property.2] at hlie
  change Euler.lieDeriv Euler.eulerCoord (f • Euler.eulerVolume.val) = 0 at hlie
  rw [Euler.lieDeriv_smul, Euler.eulerVolume_weight, Euler.eulerCoord,
    Derivation.liftKaehlerDifferential_comp_D] at hlie
  have hzero : (Euler.eulerDerivation f + 6 * f) • Euler.eulerVolume = 0 := by
    apply Subtype.ext
    change (Euler.eulerDerivation f + 6 * f) • Euler.eulerVolume.val = 0
    calc
      _ = Euler.eulerDerivation f • Euler.eulerVolume.val +
          f • ((6 : GenericField) • Euler.eulerVolume.val) := by
        simp only [Algebra.smul_def, map_add, map_mul, map_ofNat]
        noncomm_ring
      _ = 0 := hlie
  have hc := congrArg Euler.eulerVolumeCoefficient hzero
  rw [Euler.eulerVolumeCoefficient_smul, map_zero] at hc
  calc
    Euler.eulerDerivation f = -(6 * f) := eq_neg_of_add_eq_zero_left hc
    _ = -(6 : Euler.LocalizedRing) * f := by ring

/-- In characteristic zero, the Euler identity characterizes homogeneous polynomials. -/
theorem polynomial_isHomogeneous_of_euler (P : GenericSpatialPoly) (n : ℕ)
    (hP : ∑ i : Fin 6, X i * pderiv i P = n • P) : P.IsHomogeneous n := by
  intro e he
  have hmem : e ∈ P.support := MvPolynomial.mem_support_iff.mpr he
  have hcoeff (i : Fin 6) :
      (X i * pderiv i P).coeff e = (e i : GenericField) * P.coeff e := by
    rw [P.as_sum, map_sum, Finset.mul_sum, coeff_sum]
    simp_rw [X_mul_pderiv_monomial, ← Nat.cast_smul_eq_nsmul GenericField,
      coeff_smul, coeff_monomial, smul_eq_mul]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hbe
      simp [hbe]
    · intro he'
      exact (he' hmem).elim
  have hc := congrArg (fun Q : GenericSpatialPoly ↦ Q.coeff e) hP
  rw [coeff_sum, ← Nat.cast_smul_eq_nsmul GenericField, coeff_smul, smul_eq_mul] at hc
  simp_rw [hcoeff, ← Finset.sum_mul] at hc
  have hsum : (∑ i : Fin 6, (e i : GenericField)) = (n : GenericField) :=
    mul_right_cancel₀ he hc
  have hnat : (∑ i : Fin 6, e i) = n :=
    Nat.cast_injective (R := GenericField) (by rw [Nat.cast_sum]; exact hsum)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hnat

theorem algebraMap_localizedRing_injective :
    Function.Injective (algebraMap GenericSpatialPoly Euler.LocalizedRing) :=
  IsLocalization.injective (M := Submonoid.powers genericF) Euler.LocalizedRing (by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n genericF_ne_zero))

/-- Every horizontal Euler-invariant five-form is a normalized homogeneous pole form. -/
theorem exists_poleTopForm (ω : Euler.eulerForms 5) :
    ∃ (k : ℕ) (P : GenericSpatialPoly) (hP : P.IsHomogeneous (6 * k)),
      ω = Euler.poleTopForm k P hP := by
  let f := Euler.basicTopCoefficient ω
  have hf : Euler.eulerDerivation f = -(6 : Euler.LocalizedRing) * f :=
    eulerTopForm_weight ω
  obtain ⟨⟨Q, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers genericF) f
  obtain ⟨k, hk⟩ := t.property
  let Q' : GenericSpatialPoly := Q * genericF
  have hunit : algebraMap GenericSpatialPoly Euler.LocalizedRing genericF * Euler.inverseF = 1 :=
    IsLocalization.Away.mul_invSelf genericF
  have hpow_unit (m : ℕ) :
      algebraMap GenericSpatialPoly Euler.LocalizedRing (genericF ^ m) *
        Euler.inverseF ^ m = 1 := by
    rw [map_pow, ← mul_pow, hunit, one_pow]
  have hft : f * algebraMap GenericSpatialPoly Euler.LocalizedRing (genericF ^ (k + 1)) =
      algebraMap GenericSpatialPoly Euler.LocalizedRing Q' := by
    simp only [Q', pow_succ, map_mul, ← mul_assoc, hk, ht]
  have hf_eq : f = algebraMap GenericSpatialPoly Euler.LocalizedRing Q' *
      Euler.inverseF ^ (k + 1) := by
    calc
      f = f * (algebraMap GenericSpatialPoly Euler.LocalizedRing (genericF ^ (k + 1)) *
          Euler.inverseF ^ (k + 1)) := by rw [hpow_unit, mul_one]
      _ = (f * algebraMap GenericSpatialPoly Euler.LocalizedRing (genericF ^ (k + 1))) *
          Euler.inverseF ^ (k + 1) := by ring
      _ = _ := by rw [hft]
  have hd : Euler.eulerDerivation (algebraMap GenericSpatialPoly Euler.LocalizedRing Q') *
      Euler.inverseF ^ (k + 1) =
      ((6 * k : ℕ) : Euler.LocalizedRing) *
        algebraMap GenericSpatialPoly Euler.LocalizedRing Q' *
          Euler.inverseF ^ (k + 1) := by
    have h1 := hf
    rw [hf_eq] at h1
    simp only [Euler.eulerDerivation.leibniz, Euler.eulerDerivation.leibniz_pow,
      Euler.eulerDerivation_inverseF, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at h1
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, pow_succ] at h1 ⊢
    linear_combination h1
  have hd_poly : Euler.eulerDerivation (algebraMap GenericSpatialPoly Euler.LocalizedRing Q') =
      algebraMap GenericSpatialPoly Euler.LocalizedRing ((6 * k) • Q') := by
    have hmul := congrArg
      (· * algebraMap GenericSpatialPoly Euler.LocalizedRing (genericF ^ (k + 1))) hd
    have hcomm : Euler.inverseF ^ (k + 1) *
        algebraMap GenericSpatialPoly Euler.LocalizedRing (genericF ^ (k + 1)) = 1 := by
      rw [mul_comm]; exact hpow_unit (k + 1)
    have hcancel : Euler.eulerDerivation
        (algebraMap GenericSpatialPoly Euler.LocalizedRing Q') =
        ((6 * k : ℕ) : Euler.LocalizedRing) *
          algebraMap GenericSpatialPoly Euler.LocalizedRing Q' := by
      calc
        _ = Euler.eulerDerivation (algebraMap GenericSpatialPoly Euler.LocalizedRing Q') *
            (Euler.inverseF ^ (k + 1) *
              algebraMap GenericSpatialPoly Euler.LocalizedRing (genericF ^ (k + 1))) := by
          rw [hcomm, mul_one]
        _ = (Euler.eulerDerivation (algebraMap GenericSpatialPoly Euler.LocalizedRing Q') *
            Euler.inverseF ^ (k + 1)) *
              algebraMap GenericSpatialPoly Euler.LocalizedRing (genericF ^ (k + 1)) := by ring
        _ = (((6 * k : ℕ) : Euler.LocalizedRing) *
            algebraMap GenericSpatialPoly Euler.LocalizedRing Q' *
              Euler.inverseF ^ (k + 1)) *
                algebraMap GenericSpatialPoly Euler.LocalizedRing (genericF ^ (k + 1)) := hmul
        _ = ((6 * k : ℕ) : Euler.LocalizedRing) *
            algebraMap GenericSpatialPoly Euler.LocalizedRing Q' *
              (Euler.inverseF ^ (k + 1) *
                algebraMap GenericSpatialPoly Euler.LocalizedRing (genericF ^ (k + 1))) := by ring
        _ = _ := by rw [hcomm, mul_one]
    rw [hcancel, map_nsmul, nsmul_eq_mul]
  have heuler : ∑ i : Fin 6, X i * pderiv i Q' = (6 * k) • Q' := by
    apply algebraMap_localizedRing_injective
    rw [← hd_poly]
    change _ = Euler.eulerInt (algebraMap GenericSpatialPoly Euler.LocalizedRing Q')
    simp [Euler.eulerInt, Euler.localizedPartialInt, localizedDerivation_algebraMap,
      pderivInt_apply, map_sum, map_mul, Algebra.smul_def]
  have hQ' : Q'.IsHomogeneous (6 * k) :=
    polynomial_isHomogeneous_of_euler Q' (6 * k) heuler
  let P : GenericSpatialPoly := ((k.factorial : GenericField)⁻¹) • Q'
  have hP : P.IsHomogeneous (6 * k) := by
    intro e he
    apply hQ'
    intro h0
    apply he
    simp [P, h0]
  refine ⟨k, P, hP, ?_⟩
  have hfac : (k.factorial : Euler.LocalizedRing) *
      algebraMap GenericField Euler.LocalizedRing ((k.factorial : GenericField)⁻¹) = 1 := by
    have hne : (k.factorial : GenericField) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h := congrArg (algebraMap GenericField Euler.LocalizedRing) (mul_inv_cancel₀ hne)
    simpa only [map_mul, map_natCast, map_one] using h
  have hcoef : Euler.poleCoefficient k P = f := by
    rw [hf_eq, Euler.poleCoefficient]
    simp only [P, Algebra.smul_def, map_mul]
    change (k.factorial : Euler.LocalizedRing) *
      (algebraMap GenericField Euler.LocalizedRing ((k.factorial : GenericField)⁻¹) *
        algebraMap GenericSpatialPoly Euler.LocalizedRing Q') *
        Euler.inverseF ^ (k + 1) = _
    calc
      _ = ((k.factorial : Euler.LocalizedRing) *
          algebraMap GenericField Euler.LocalizedRing ((k.factorial : GenericField)⁻¹)) *
          algebraMap GenericSpatialPoly Euler.LocalizedRing Q' *
          Euler.inverseF ^ (k + 1) := by ring
      _ = _ := by rw [hfac, one_mul]
  apply Subtype.ext
  have hrec := Euler.eulerVolumeCoefficient_reconstruct ω.val ω.property.1
  exact hrec.symm.trans (congrArg (· • Euler.eulerVolume) hcoef.symm)

/-- Every fifth Euler cohomology class is represented by a normalized homogeneous pole form. -/
theorem exists_poleClass (α : Euler.eulerComplex.H 5) :
    ∃ (k : ℕ) (P : GenericSpatialPoly) (hP : P.IsHomogeneous (6 * k)),
      α = Euler.poleClass k P hP := by
  refine Submodule.Quotient.induction_on _ α ?_
  intro ω
  obtain ⟨k, P, hP, hω⟩ := exists_poleTopForm ω.val
  refine ⟨k, P, hP, ?_⟩
  change Euler.eulerTopClass ω.val = Euler.eulerTopClass (Euler.poleTopForm k P hP)
  rw [hω]

/-- The simultaneous `Y`-sign character `g ↦ (-1)^{g.signs 3}`. -/
def ySignChar : H →* GenericFieldˣ where
  toFun g := signUnit (g.signs 3)
  map_one' := by change signUnit 0 = 1; simp
  map_mul' g h := by
    change signUnit (g.signs 3 + h.signs 3) = signUnit (g.signs 3) * signUnit (h.signs 3)
    exact signUnit_add _ _

@[simp] theorem ySignChar_pairedSign (i : Fin 3) : ySignChar (pairedSign i) = 1 := by
  fin_cases i <;> norm_num [ySignChar, pairedSign, signUnit]

@[simp] theorem ySignChar_ySign : ySignChar ySign = -1 := by
  norm_num [ySignChar, ySign, signUnit]

@[simp] theorem ySignChar_exchange (i : Fin 2) : ySignChar (exchange i) = 1 := by
  fin_cases i <;> norm_num [ySignChar, exchange, signUnit]

theorem ySignChar_mul_self (g : H) :
    (ySignChar g : GenericField) * (ySignChar g : GenericField) = 1 := by
  rcases bit_eq_zero_or_one (g.signs 3) with hb | hb <;> simp [ySignChar, signUnit, hb]

/-- The determinant character by which `H` scales the cone and Euler volume forms. -/
def volumeChar : H →* GenericFieldˣ where
  toFun g := chi g * ySignChar g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

@[simp] theorem volumeChar_pairedSign (i : Fin 3) : volumeChar (pairedSign i) = 1 := by
  simp [volumeChar]

@[simp] theorem volumeChar_ySign : volumeChar ySign = -1 := by
  simp [volumeChar]

@[simp] theorem volumeChar_exchange (i : Fin 2) : volumeChar (exchange i) = -1 := by
  simp [volumeChar]

theorem chi_mul_volumeChar (g : H) :
    (chi g : GenericField) * (volumeChar g : GenericField) = (ySignChar g : GenericField) := by
  change (chi g : GenericField) * ((chi g : GenericField) * (ySignChar g : GenericField)) = _
  rw [← mul_assoc, chi_mul_self, one_mul]

theorem kaehlerMap_localizedAction_coordinate (g : H) (j : Fin 6) :
    kaehlerMap (localizedAction g) (Euler.coordinateDifferential j) =
      (signUnit (coordinateSign g j) : GenericField) •
        Euler.coordinateDifferential (coordinateIndex g j) := by
  rw [Euler.coordinateDifferential, kaehlerMap_D, localizedAction_polynomial,
    polynomialAction_X, map_mul, Derivation.leibniz]
  have hC : KaehlerDifferential.D GenericField Euler.LocalizedRing
      (algebraMap GenericSpatialPoly Euler.LocalizedRing
        (C (signUnit (coordinateSign g j) : GenericField))) = 0 := by
    change KaehlerDifferential.D GenericField Euler.LocalizedRing
      (algebraMap GenericField Euler.LocalizedRing _) = 0
    exact Derivation.map_algebraMap _ _
  rw [hC, smul_zero, add_zero]
  change algebraMap GenericField Euler.LocalizedRing (signUnit (coordinateSign g j) : GenericField) •
    Euler.coordinateDifferential (coordinateIndex g j) = _
  exact algebraMap_smul Euler.LocalizedRing _ _

private theorem ι_anticomm (a b : KaehlerDifferential GenericField Euler.LocalizedRing) :
    ExteriorAlgebra.ι Euler.LocalizedRing a * ExteriorAlgebra.ι Euler.LocalizedRing b =
      -(ExteriorAlgebra.ι Euler.LocalizedRing b * ExteriorAlgebra.ι Euler.LocalizedRing a) := by
  have h : ExteriorAlgebra.ι Euler.LocalizedRing (a + b) *
      ExteriorAlgebra.ι Euler.LocalizedRing (a + b) = 0 :=
    ExteriorAlgebra.ι_sq_zero _
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero,
    ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem ι_swap4 (a b c d : KaehlerDifferential GenericField Euler.LocalizedRing) :
    ExteriorAlgebra.ι Euler.LocalizedRing d *
      (ExteriorAlgebra.ι Euler.LocalizedRing b *
        (ExteriorAlgebra.ι Euler.LocalizedRing c *
          ExteriorAlgebra.ι Euler.LocalizedRing a)) =
    -(ExteriorAlgebra.ι Euler.LocalizedRing a *
      (ExteriorAlgebra.ι Euler.LocalizedRing b *
        (ExteriorAlgebra.ι Euler.LocalizedRing c *
          ExteriorAlgebra.ι Euler.LocalizedRing d))) := by
  let ea := ExteriorAlgebra.ι Euler.LocalizedRing a
  let eb := ExteriorAlgebra.ι Euler.LocalizedRing b
  let ec := ExteriorAlgebra.ι Euler.LocalizedRing c
  let ed := ExteriorAlgebra.ι Euler.LocalizedRing d
  calc
    ed * (eb * (ec * ea)) = (ed * eb) * (ec * ea) := by noncomm_ring
    _ = -(eb * ed) * (ec * ea) := by rw [ι_anticomm d b]
    _ = -((eb * (ed * ec)) * ea) := by noncomm_ring
    _ = -((eb * -(ec * ed)) * ea) := by rw [ι_anticomm d c]
    _ = (eb * ec) * (ed * ea) := by noncomm_ring
    _ = (eb * ec) * -(ea * ed) := by rw [ι_anticomm d a]
    _ = -(eb * (ec * ea) * ed) := by noncomm_ring
    _ = -(eb * -(ea * ec) * ed) := by rw [ι_anticomm c a]
    _ = (eb * ea) * (ec * ed) := by noncomm_ring
    _ = -(ea * eb) * (ec * ed) := by rw [ι_anticomm b a]
    _ = -(ea * (eb * (ec * ed))) := by noncomm_ring

private theorem ιMulti_six (v : Fin 6 → KaehlerDifferential GenericField Euler.LocalizedRing) :
    ExteriorAlgebra.ιMulti Euler.LocalizedRing 6 v =
      ExteriorAlgebra.ι Euler.LocalizedRing (v 0) *
      (ExteriorAlgebra.ι Euler.LocalizedRing (v 1) *
      (ExteriorAlgebra.ι Euler.LocalizedRing (v 2) *
      (ExteriorAlgebra.ι Euler.LocalizedRing (v 3) *
      (ExteriorAlgebra.ι Euler.LocalizedRing (v 4) *
      ExteriorAlgebra.ι Euler.LocalizedRing (v 5))))) := by
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    mul_one, Matrix.vecTail]
  rfl

private theorem deRhamMap_localizedAction_coneVolume_expand (g : H) :
    (deRhamMap (localizedAction g) 6 Euler.coneVolume).val =
      ExteriorAlgebra.ιMulti Euler.LocalizedRing 6 (fun j ↦
        (signUnit (coordinateSign g j) : GenericField) •
          Euler.coordinateDifferential (coordinateIndex g j)) := by
  change deRhamAlgMap (localizedAction g)
    (ExteriorAlgebra.ιMulti Euler.LocalizedRing 6 Euler.coordinateDifferential) = _
  rw [Euler.deRhamAlgMap_iMulti]
  simp only [kaehlerMap_localizedAction_coordinate]

private theorem deRhamMap_localizedAction_coneVolume_pairedSign (i : Fin 3) :
    deRhamMap (localizedAction (pairedSign i)) 6 Euler.coneVolume =
      (volumeChar (pairedSign i) : GenericField) • Euler.coneVolume := by
  apply Subtype.ext
  rw [deRhamMap_localizedAction_coneVolume_expand, volumeChar_pairedSign, Units.val_one, one_smul]
  change ExteriorAlgebra.ιMulti Euler.LocalizedRing 6 _ =
    ExteriorAlgebra.ιMulti Euler.LocalizedRing 6 Euler.coordinateDifferential
  rw [ιMulti_six, ιMulti_six]
  match i with
  | 0 =>
    have hs : coordinateSign (pairedSign 0) 0 = 1 ∧ coordinateSign (pairedSign 0) 1 = 0 ∧
        coordinateSign (pairedSign 0) 2 = 0 ∧ coordinateSign (pairedSign 0) 3 = 1 ∧
        coordinateSign (pairedSign 0) 4 = 0 ∧ coordinateSign (pairedSign 0) 5 = 0 := by decide
    rcases hs with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [coordinateIndex_pairedSign, id_eq, h0, h1, h2, h3, h4, h5, signUnit_zero,
      Units.val_one, signUnit_one_val, one_smul, neg_one_smul, map_neg, mul_neg, neg_mul, neg_neg]
  | 1 =>
    have hs : coordinateSign (pairedSign 1) 0 = 0 ∧ coordinateSign (pairedSign 1) 1 = 1 ∧
        coordinateSign (pairedSign 1) 2 = 0 ∧ coordinateSign (pairedSign 1) 3 = 0 ∧
        coordinateSign (pairedSign 1) 4 = 1 ∧ coordinateSign (pairedSign 1) 5 = 0 := by decide
    rcases hs with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [coordinateIndex_pairedSign, id_eq, h0, h1, h2, h3, h4, h5, signUnit_zero,
      Units.val_one, signUnit_one_val, one_smul, neg_one_smul, map_neg, mul_neg, neg_mul, neg_neg]
  | 2 =>
    have hs : coordinateSign (pairedSign 2) 0 = 0 ∧ coordinateSign (pairedSign 2) 1 = 0 ∧
        coordinateSign (pairedSign 2) 2 = 1 ∧ coordinateSign (pairedSign 2) 3 = 0 ∧
        coordinateSign (pairedSign 2) 4 = 0 ∧ coordinateSign (pairedSign 2) 5 = 1 := by decide
    rcases hs with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [coordinateIndex_pairedSign, id_eq, h0, h1, h2, h3, h4, h5, signUnit_zero,
      Units.val_one, signUnit_one_val, one_smul, neg_one_smul, map_neg, mul_neg, neg_mul, neg_neg]

private theorem deRhamMap_localizedAction_coneVolume_ySign :
    deRhamMap (localizedAction ySign) 6 Euler.coneVolume =
      (volumeChar ySign : GenericField) • Euler.coneVolume := by
  apply Subtype.ext
  rw [deRhamMap_localizedAction_coneVolume_expand, volumeChar_ySign, Units.val_neg, Units.val_one,
    Submodule.coe_smul_of_tower, neg_one_smul]
  change ExteriorAlgebra.ιMulti Euler.LocalizedRing 6 _ =
    -ExteriorAlgebra.ιMulti Euler.LocalizedRing 6 Euler.coordinateDifferential
  rw [ιMulti_six, ιMulti_six]
  have hs : coordinateSign ySign 0 = 0 ∧ coordinateSign ySign 1 = 0 ∧
      coordinateSign ySign 2 = 0 ∧ coordinateSign ySign 3 = 1 ∧
      coordinateSign ySign 4 = 1 ∧ coordinateSign ySign 5 = 1 := by decide
  rcases hs with ⟨h0, h1, h2, h3, h4, h5⟩
  simp only [coordinateIndex_ySign, id_eq, h0, h1, h2, h3, h4, h5, signUnit_zero,
    Units.val_one, signUnit_one_val, one_smul, neg_one_smul, map_neg, mul_neg, neg_mul, neg_neg]

private theorem deRhamMap_localizedAction_coneVolume_exchange (i : Fin 2) :
    deRhamMap (localizedAction (exchange i)) 6 Euler.coneVolume =
      (volumeChar (exchange i) : GenericField) • Euler.coneVolume := by
  apply Subtype.ext
  rw [deRhamMap_localizedAction_coneVolume_expand, volumeChar_exchange, Units.val_neg,
    Units.val_one, Submodule.coe_smul_of_tower, neg_one_smul]
  change ExteriorAlgebra.ιMulti Euler.LocalizedRing 6 _ =
    -ExteriorAlgebra.ιMulti Euler.LocalizedRing 6 Euler.coordinateDifferential
  rw [ιMulti_six, ιMulti_six]
  match i with
  | 0 =>
    have hci : coordinateIndex (exchange 0) 0 = 3 ∧ coordinateIndex (exchange 0) 1 = 1 ∧
        coordinateIndex (exchange 0) 2 = 2 ∧ coordinateIndex (exchange 0) 3 = 0 ∧
        coordinateIndex (exchange 0) 4 = 4 ∧ coordinateIndex (exchange 0) 5 = 5 := by decide
    rcases hci with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [coordinateSign_exchange, Pi.zero_apply, signUnit_zero, Units.val_one, one_smul,
      h0, h1, h2, h3, h4, h5]
    have hsw := ι_swap4 (Euler.coordinateDifferential 0) (Euler.coordinateDifferential 1)
      (Euler.coordinateDifferential 2) (Euler.coordinateDifferential 3)
    calc
      _ = (ExteriorAlgebra.ι Euler.LocalizedRing (Euler.coordinateDifferential 3) *
          (ExteriorAlgebra.ι Euler.LocalizedRing (Euler.coordinateDifferential 1) *
          (ExteriorAlgebra.ι Euler.LocalizedRing (Euler.coordinateDifferential 2) *
          ExteriorAlgebra.ι Euler.LocalizedRing (Euler.coordinateDifferential 0)))) *
          (ExteriorAlgebra.ι Euler.LocalizedRing (Euler.coordinateDifferential 4) *
          ExteriorAlgebra.ι Euler.LocalizedRing (Euler.coordinateDifferential 5)) := by
        noncomm_ring
      _ = _ := by rw [hsw]; noncomm_ring
  | 1 =>
    have hci : coordinateIndex (exchange 1) 0 = 0 ∧ coordinateIndex (exchange 1) 1 = 4 ∧
        coordinateIndex (exchange 1) 2 = 2 ∧ coordinateIndex (exchange 1) 3 = 3 ∧
        coordinateIndex (exchange 1) 4 = 1 ∧ coordinateIndex (exchange 1) 5 = 5 := by decide
    rcases hci with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [coordinateSign_exchange, Pi.zero_apply, signUnit_zero, Units.val_one, one_smul,
      h0, h1, h2, h3, h4, h5]
    have hsw := ι_swap4 (Euler.coordinateDifferential 1) (Euler.coordinateDifferential 2)
      (Euler.coordinateDifferential 3) (Euler.coordinateDifferential 4)
    calc
      _ = ExteriorAlgebra.ι Euler.LocalizedRing (Euler.coordinateDifferential 0) *
          ((ExteriorAlgebra.ι Euler.LocalizedRing (Euler.coordinateDifferential 4) *
          (ExteriorAlgebra.ι Euler.LocalizedRing (Euler.coordinateDifferential 2) *
          (ExteriorAlgebra.ι Euler.LocalizedRing (Euler.coordinateDifferential 3) *
          ExteriorAlgebra.ι Euler.LocalizedRing (Euler.coordinateDifferential 1)))) *
          ExteriorAlgebra.ι Euler.LocalizedRing (Euler.coordinateDifferential 5)) := by
        noncomm_ring
      _ = _ := by rw [hsw]; noncomm_ring

private theorem deRhamMap_localizedAction_coneVolume_mul {g h : H}
    (hg : deRhamMap (localizedAction g) 6 Euler.coneVolume =
      (volumeChar g : GenericField) • Euler.coneVolume)
    (hh : deRhamMap (localizedAction h) 6 Euler.coneVolume =
      (volumeChar h : GenericField) • Euler.coneVolume) :
    deRhamMap (localizedAction (g * h)) 6 Euler.coneVolume =
      (volumeChar (g * h) : GenericField) • Euler.coneVolume := by
  rw [localizedAction_mul, deRhamMap_comp_apply, hh, map_smul, hg, smul_smul, map_mul,
    Units.val_mul, mul_comm]

private theorem deRhamMap_localizedAction_coneVolume_pow {g : H}
    (hg : deRhamMap (localizedAction g) 6 Euler.coneVolume =
      (volumeChar g : GenericField) • Euler.coneVolume) (n : ℕ) :
    deRhamMap (localizedAction (g ^ n)) 6 Euler.coneVolume =
      (volumeChar (g ^ n) : GenericField) • Euler.coneVolume := by
  induction n with
  | zero =>
    rw [pow_zero, localizedAction_one, deRhamMap_id, map_one, Units.val_one, one_smul]
    rfl
  | succ n ih =>
    rw [pow_succ]
    exact deRhamMap_localizedAction_coneVolume_mul ih hg

/-- Every symmetry scales the cone volume by the determinant character `volumeChar`. -/
theorem deRhamMap_localizedAction_coneVolume (g : H) :
    deRhamMap (localizedAction g) 6 Euler.coneVolume =
      (volumeChar g : GenericField) • Euler.coneVolume := by
  rw [← generatorWord_eq g]
  unfold generatorWord
  exact deRhamMap_localizedAction_coneVolume_mul
    (deRhamMap_localizedAction_coneVolume_mul
      (deRhamMap_localizedAction_coneVolume_mul
        (deRhamMap_localizedAction_coneVolume_mul
          (deRhamMap_localizedAction_coneVolume_mul
            (deRhamMap_localizedAction_coneVolume_pow
              (deRhamMap_localizedAction_coneVolume_pairedSign 0) _)
            (deRhamMap_localizedAction_coneVolume_pow
              (deRhamMap_localizedAction_coneVolume_pairedSign 1) _))
          (deRhamMap_localizedAction_coneVolume_pow
            (deRhamMap_localizedAction_coneVolume_pairedSign 2) _))
        (deRhamMap_localizedAction_coneVolume_pow
          deRhamMap_localizedAction_coneVolume_ySign _))
      (deRhamMap_localizedAction_coneVolume_pow
        (deRhamMap_localizedAction_coneVolume_exchange 0) _))
    (deRhamMap_localizedAction_coneVolume_pow
      (deRhamMap_localizedAction_coneVolume_exchange 1) _)

/-- Every symmetry scales the projective Euler volume by `volumeChar`. -/
theorem deRhamMap_localizedAction_eulerVolume (g : H) :
    deRhamMap (localizedAction g) 5 Euler.eulerVolume =
      (volumeChar g : GenericField) • Euler.eulerVolume := by
  apply Subtype.ext
  change deRhamAlgMap (localizedAction g)
      (Euler.interiorContraction Euler.eulerCoord Euler.coneVolume.val) =
    (volumeChar g : GenericField) •
      Euler.interiorContraction Euler.eulerCoord Euler.coneVolume.val
  rw [← Euler.interiorContraction_natural (localizedAction g) Euler.eulerCoord Euler.eulerCoord
      (localizedAction_cotangent g) Euler.coneVolume.val]
  have hcone : deRhamAlgMap (localizedAction g) Euler.coneVolume.val =
      (volumeChar g : GenericField) • Euler.coneVolume.val :=
    congrArg Subtype.val (deRhamMap_localizedAction_coneVolume g)
  rw [hcone]
  exact ((Euler.interiorContraction Euler.eulerCoord).restrictScalars GenericField).map_smul _ _

theorem localizedAction_inverseF (g : H) :
    localizedAction g Euler.inverseF = Euler.inverseF := by
  have hu : IsUnit (algebraMap GenericSpatialPoly Euler.LocalizedRing genericF) :=
    IsLocalization.Away.algebraMap_isUnit genericF
  have hinv : Euler.inverseF * algebraMap GenericSpatialPoly Euler.LocalizedRing genericF = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf genericF
  apply hu.mul_right_cancel
  calc
    localizedAction g Euler.inverseF *
        algebraMap GenericSpatialPoly Euler.LocalizedRing genericF
      = localizedAction g Euler.inverseF *
          localizedAction g (algebraMap GenericSpatialPoly Euler.LocalizedRing genericF) := by
        rw [localizedAction_polynomial, polynomialAction_genericF]
    _ = localizedAction g (Euler.inverseF *
          algebraMap GenericSpatialPoly Euler.LocalizedRing genericF) := (map_mul _ _ _).symm
    _ = 1 := by rw [hinv, map_one]
    _ = Euler.inverseF * algebraMap GenericSpatialPoly Euler.LocalizedRing genericF := hinv.symm

theorem localizedAction_poleCoefficient (g : H) (k : ℕ) (P : GenericSpatialPoly) :
    localizedAction g (Euler.poleCoefficient k P) =
      Euler.poleCoefficient k (polynomialAction g P) := by
  simp only [Euler.poleCoefficient, map_mul, map_natCast, map_pow, localizedAction_polynomial,
    localizedAction_inverseF]

theorem polynomialAction_isHomogeneous (g : H) {n : ℕ} {P : GenericSpatialPoly}
    (hP : P.IsHomogeneous n) : (polynomialAction g P).IsHomogeneous n := by
  rw [← MvPolynomial.mem_homogeneousSubmodule, P.as_sum, map_sum]
  apply (MvPolynomial.homogeneousSubmodule (Fin 6) GenericField n).sum_mem
  intro d hd
  have hdeg : (∑ i : Fin 6, d i) = n := by
    have hw := hP (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw
  rw [monomial_eq, map_mul, polynomialAction_C, map_finsuppProd]
  simp_rw [map_pow]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hprod : (∏ i : Fin 6, polynomialAction g (X i) ^ d i).IsHomogeneous (∑ i : Fin 6, d i) := by
    have h1 : ∀ i : Fin 6, (polynomialAction g (X i) ^ d i).IsHomogeneous (1 * d i) := fun i ↦
      (polynomialAction_linear g i).pow (d i)
    simpa only [one_mul] using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i ↦ polynomialAction g (X i) ^ d i) (fun i ↦ d i) (fun i _ ↦ by
        simpa only [one_mul] using h1 i)
  rw [hdeg] at hprod
  exact (MvPolynomial.mem_homogeneousSubmodule n _).mpr
    (by simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 6) (P.coeff d)).mul hprod)

/-- The symmetry action on normalized homogeneous pole classes. -/
theorem action_poleClass (g : H) (k : ℕ) (P : GenericSpatialPoly)
    (hP : P.IsHomogeneous (6 * k)) :
    g • Euler.poleClass k P hP =
      (volumeChar g : GenericField) •
        Euler.poleClass k (polynomialAction g P) (polynomialAction_isHomogeneous g hP) := by
  have hform : Euler.basicFormsMap (localizedAction g) Euler.eulerCoord Euler.eulerCoord
      (localizedAction_cotangent g) 5 (Euler.poleTopForm k P hP) =
      (volumeChar g : GenericField) •
        Euler.poleTopForm k (polynomialAction g P) (polynomialAction_isHomogeneous g hP) := by
    apply Subtype.ext
    change deRhamMap (localizedAction g) 5 (Euler.poleCoefficient k P • Euler.eulerVolume) =
      (volumeChar g : GenericField) •
        (Euler.poleCoefficient k (polynomialAction g P) • Euler.eulerVolume)
    rw [Euler.deRhamMap_smul_algebra, localizedAction_poleCoefficient,
      deRhamMap_localizedAction_eulerVolume, smul_comm]
  change Euler.eulerTopClass (Euler.basicFormsMap (localizedAction g) Euler.eulerCoord
      Euler.eulerCoord (localizedAction_cotangent g) 5 (Euler.poleTopForm k P hP)) = _
  rw [hform, map_smul]
  rfl

/-- Polynomial action twisted by the simultaneous `Y`-sign character. -/
def polyTwist : H →* Module.End GenericField GenericSpatialPoly where
  toFun g := (ySignChar g : GenericField) • (polynomialAction g).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro P
    simp [polynomialAction_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro P
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, mul_apply_eq_comp,
      map_smul, smul_smul, AlgHom.toLinearMap_apply, polynomialAction_mul, AlgHom.comp_apply]
    rw [mul_comm]

/-- Averaging projector on polynomials onto the paired-exchange character sector. -/
def polyProjChi : Module.End GenericField GenericSpatialPoly :=
  (1 / 64 : GenericField) • ∑ g : H, polyTwist g

theorem polyProjChi_apply (P : GenericSpatialPoly) :
    polyProjChi P =
      (1 / 64 : GenericField) • ∑ g : H, (ySignChar g : GenericField) • polynomialAction g P := by
  rw [polyProjChi, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1

theorem polyTwist_polyProjChi (g : H) :
    polyTwist g * polyProjChi = polyProjChi :=
  average_mul_left polyTwist g

theorem polynomialAction_polyProjChi (g : H) (P : GenericSpatialPoly) :
    polynomialAction g (polyProjChi P) = (ySignChar g : GenericField) • polyProjChi P := by
  have h := LinearMap.congr_fun (polyTwist_polyProjChi g) P
  change (ySignChar g : GenericField) • polynomialAction g (polyProjChi P) = polyProjChi P at h
  have h' := congrArg (fun Q : GenericSpatialPoly ↦ (ySignChar g : GenericField) • Q) h
  rw [smul_smul, ySignChar_mul_self, one_smul] at h'
  exact h'

theorem polyProjChi_isHomogeneous {n : ℕ} {P : GenericSpatialPoly} (hP : P.IsHomogeneous n) :
    (polyProjChi P).IsHomogeneous n := by
  rw [← MvPolynomial.mem_homogeneousSubmodule, polyProjChi_apply]
  apply (MvPolynomial.homogeneousSubmodule (Fin 6) GenericField n).smul_mem
  apply (MvPolynomial.homogeneousSubmodule (Fin 6) GenericField n).sum_mem
  intro g _
  exact (MvPolynomial.homogeneousSubmodule (Fin 6) GenericField n).smul_mem _
    ((MvPolynomial.mem_homogeneousSubmodule n _).mpr
      (polynomialAction_isHomogeneous g hP))

/-- On homogeneous pole classes, `projChi` acts by applying `polyProjChi` to the numerator. -/
theorem projChi_poleClass (k : ℕ) (P : GenericSpatialPoly) (hP : P.IsHomogeneous (6 * k)) :
    projChi (Euler.poleClass k P hP) =
      Euler.poleClass k (polyProjChi P) (polyProjChi_isHomogeneous hP) := by
  let L := Euler.eulerTopClass.comp (Euler.poleFormMap k)
  have hlin (Q : GenericSpatialPoly) (hQ : Q.IsHomogeneous (6 * k)) :
      Euler.poleClass k Q hQ = L Q :=
    (Euler.rawGriffithsSymbolMap_single_homogeneous k Q hQ).symm.trans (by
      rw [Euler.rawGriffithsSymbolMap_single]
      rfl)
  rw [projChi_apply]
  simp_rw [action_poleClass, smul_smul, chi_mul_volumeChar, hlin, ← L.map_smul]
  rw [← map_sum L, ← map_smul L, ← polyProjChi_apply P]

/-- The polynomial projector lands in the exact paired-exchange character sector. -/
theorem polyProjChi_sector (k : ℕ) (P : GenericSpatialPoly) (hP : P.IsHomogeneous (6 * k)) :
    HG (polyProjChi P) (grade (6 * k) 1) ∧
      rename perm0 (polyProjChi P) = polyProjChi P ∧
      rename perm1 (polyProjChi P) = polyProjChi P := by
  let Q := polyProjChi P
  have hQ_hom : Q.IsHomogeneous (6 * k) := polyProjChi_isHomogeneous hP
  have hQ_perm0 : rename perm0 Q = Q := by
    rw [← polynomialAction_exchange_zero, polynomialAction_polyProjChi, ySignChar_exchange,
      Units.val_one, one_smul]
  have hQ_perm1 : rename perm1 Q = Q := by
    rw [← polynomialAction_exchange_one, polynomialAction_polyProjChi, ySignChar_exchange,
      Units.val_one, one_smul]
  have hQ_hg : HG Q (grade (6 * k) 1) := by
    intro d hd
    let t : Tuple := fun j ↦ d j
    have ht : toExp t = d := by ext j; rfl
    rw [← ht, show (6 * (k : ℤ)) = ((6 * k : ℕ) : ℤ) by push_cast; rfl, weight_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hw := hQ_hom hd
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw
      simpa [Fin.sum_univ_succ, totalDeg, t, add_assoc] using hw
    · have hy := congrArg (fun R : GenericSpatialPoly ↦ R.coeff d) (polynomialAction_polyProjChi ySign P)
      rw [coeff_polynomialAction_of_id ySign coordinateIndex_ySign, ySign_prod_factor,
        ySignChar_ySign, Units.val_neg, Units.val_one, coeff_smul, smul_eq_mul] at hy
      have hfactor : (-1 : GenericField) ^ (d 3 + d 4 + d 5) = -1 :=
        mul_right_cancel₀ hd hy
      exact (neg_one_pow_eq_neg_one_iff _).mp hfactor
    · have hp := congrArg (fun R : GenericSpatialPoly ↦ R.coeff d) (polynomialAction_polyProjChi (pairedSign 0) P)
      rw [coeff_polynomialAction_of_id (pairedSign 0) (coordinateIndex_pairedSign 0),
        pairedSign_prod_factor 0, ySignChar_pairedSign 0, Units.val_one, one_smul] at hp
      have hfactor : (-1 : GenericField) ^ (d 0 + d 3) = 1 := by
        apply mul_right_cancel₀ hd
        simpa only [one_mul] using hp
      exact (neg_one_pow_eq_one_iff _).mp hfactor
    · have hp := congrArg (fun R : GenericSpatialPoly ↦ R.coeff d) (polynomialAction_polyProjChi (pairedSign 1) P)
      rw [coeff_polynomialAction_of_id (pairedSign 1) (coordinateIndex_pairedSign 1),
        pairedSign_prod_factor 1, ySignChar_pairedSign 1, Units.val_one, one_smul] at hp
      have hfactor : (-1 : GenericField) ^ (d 1 + d 4) = 1 := by
        apply mul_right_cancel₀ hd
        simpa only [one_mul] using hp
      exact (neg_one_pow_eq_one_iff _).mp hfactor
    · have hp := congrArg (fun R : GenericSpatialPoly ↦ R.coeff d) (polynomialAction_polyProjChi (pairedSign 2) P)
      rw [coeff_polynomialAction_of_id (pairedSign 2) (coordinateIndex_pairedSign 2),
        pairedSign_prod_factor 2, ySignChar_pairedSign 2, Units.val_one, one_smul] at hp
      have hfactor : (-1 : GenericField) ^ (d 2 + d 5) = 1 := by
        apply mul_right_cancel₀ hd
        simpa only [one_mul] using hp
      exact (neg_one_pow_eq_one_iff _).mp hfactor
  exact ⟨hQ_hg, hQ_perm0, hQ_perm1⟩

/-- Every projected fifth Euler cohomology class lies in `homogeneousPoleSector`. -/
theorem projChi_mem_homogeneousPoleSector (α : Euler.eulerComplex.H 5) :
    projChi α ∈ homogeneousPoleSector := by
  obtain ⟨k, P, hP, rfl⟩ := exists_poleClass α
  rw [projChi_poleClass k P hP]
  obtain ⟨hQ_hg, hQ_perm0, hQ_perm1⟩ := polyProjChi_sector k P hP
  refine ⟨symbol GenericField genericF k (polyProjChi P),
    symbol_mem_chiSymbols k (polyProjChi P) hQ_hg hQ_perm0 hQ_perm1, ?_⟩
  exact Euler.griffithsSymbolMap_symbol_homogeneous k (polyProjChi P) (polyProjChi_isHomogeneous hP)

/-- Conversely, every polynomial in the character sector is fixed by `polyTwist`. -/
theorem polyTwist_eq_self_of_sector (k : ℕ) (P : GenericSpatialPoly)
    (hP : HG P (grade (6 * k) 1)) (hP0 : rename perm0 P = P) (hP1 : rename perm1 P = P)
    (g : H) : polyTwist g P = P := by
  have hmul {a b : H} (ha : polyTwist a P = P) (hb : polyTwist b P = P) :
      polyTwist (a * b) P = P := by
    rw [map_mul, mul_apply_eq_comp, hb, ha]
  have hpow {a : H} (ha : polyTwist a P = P) (n : ℕ) : polyTwist (a ^ n) P = P := by
    induction n with
    | zero => rw [pow_zero, map_one]; rfl
    | succ n ih => rw [pow_succ]; exact hmul ih ha
  have hpaired (i : Fin 3) : polyTwist (pairedSign i) P = P := by
    change (ySignChar (pairedSign i) : GenericField) • polynomialAction (pairedSign i) P = P
    rw [ySignChar_pairedSign, Units.val_one, one_smul]
    ext d
    rw [coeff_polynomialAction_of_id (pairedSign i) (coordinateIndex_pairedSign i),
      pairedSign_prod_factor i]
    by_cases hd : P.coeff d = 0
    · rw [hd, mul_zero]
    · let t : Tuple := fun j ↦ d j
      have ht : toExp t = d := by ext j; rfl
      have hw := hP hd
      rw [← ht, show (6 * (k : ℤ)) = ((6 * k : ℕ) : ℤ) by push_cast; rfl, weight_iff] at hw
      rcases hw with ⟨_, _, h0, h1, h2⟩
      match i with
      | 0 => rw [(neg_one_pow_eq_one_iff _).mpr h0, one_mul]
      | 1 => rw [(neg_one_pow_eq_one_iff _).mpr h1, one_mul]
      | 2 => rw [(neg_one_pow_eq_one_iff _).mpr h2, one_mul]
  have hy : polyTwist ySign P = P := by
    change (ySignChar ySign : GenericField) • polynomialAction ySign P = P
    rw [ySignChar_ySign, Units.val_neg, Units.val_one, neg_one_smul]
    ext d
    rw [coeff_neg, coeff_polynomialAction_of_id ySign coordinateIndex_ySign, ySign_prod_factor]
    by_cases hd : P.coeff d = 0
    · rw [hd, mul_zero, neg_zero]
    · let t : Tuple := fun j ↦ d j
      have ht : toExp t = d := by ext j; rfl
      have hw := hP hd
      rw [← ht, show (6 * (k : ℤ)) = ((6 * k : ℕ) : ℤ) by push_cast; rfl, weight_iff] at hw
      rw [(neg_one_pow_eq_neg_one_iff _).mpr hw.2.1, neg_one_mul, neg_neg]
  have hex (i : Fin 2) : polyTwist (exchange i) P = P := by
    change (ySignChar (exchange i) : GenericField) • polynomialAction (exchange i) P = P
    rw [ySignChar_exchange, Units.val_one, one_smul]
    match i with
    | 0 => rw [polynomialAction_exchange_zero]; exact hP0
    | 1 => rw [polynomialAction_exchange_one]; exact hP1
  rw [← generatorWord_eq g]
  unfold generatorWord
  exact hmul (hmul (hmul (hmul (hmul (hpow (hpaired 0) _) (hpow (hpaired 1) _))
    (hpow (hpaired 2) _)) (hpow hy _)) (hpow (hex 0) _)) (hpow (hex 1) _)

theorem polyProjChi_eq_self_of_sector (k : ℕ) (P : GenericSpatialPoly)
    (hP : HG P (grade (6 * k) 1)) (hP0 : rename perm0 P = P) (hP1 : rename perm1 P = P) :
    polyProjChi P = P := by
  rw [polyProjChi, LinearMap.smul_apply, LinearMap.sum_apply]
  simp_rw [polyTwist_eq_self_of_sector k P hP hP0 hP1]
  rw [Finset.sum_const, Finset.card_univ, card_H,
    ← Nat.cast_smul_eq_nsmul GenericField, smul_smul]
  norm_num

/-- The `χ`-eigenspace of fifth Euler cohomology coincides exactly with `homogeneousPoleSector`. -/
theorem eulerH5Chi_eq_homogeneousPoleSector :
    eulerH5Chi = homogeneousPoleSector := by
  apply le_antisymm
  · rintro _ ⟨α, rfl⟩
    exact projChi_mem_homogeneousPoleSector α
  · rw [homogeneousPoleSector, Submodule.map_le_iff_le_comap, chiSymbols, Submodule.span_le]
    rintro _ ⟨k, P, hP, hP0, hP1, rfl⟩
    change griffithsSymbolMap (symbol GenericField genericF k P) ∈ eulerH5Chi
    have hPh : P.IsHomogeneous (6 * k) := Euler.homogeneous_of_hg hP
    rw [Euler.griffithsSymbolMap_symbol_homogeneous k P hPh]
    refine ⟨Euler.poleClass k P hPh, ?_⟩
    rw [projChi_poleClass k P hPh]
    have hself := polyProjChi_eq_self_of_sector k P hP hP0 hP1
    apply congrArg Euler.eulerTopClass
    apply Subtype.ext
    apply Subtype.ext
    change Euler.poleCoefficient k (polyProjChi P) • Euler.eulerVolume.val =
      Euler.poleCoefficient k P • Euler.eulerVolume.val
    rw [hself]

end Symmetry

/-- The order-64 linear symmetry group. -/
abbrev H := Symmetry.H

/-- Its differential-form character. -/
abbrev chi := Symmetry.chi

/-- The canonical character projector on fifth Euler cohomology. -/
abbrev projChi := Symmetry.projChi

/-- The character eigenspace defined by the canonical projector. -/
abbrev eulerH5Chi := Symmetry.eulerH5Chi

/-- Character-averaging projector for any `H`-representation over `GenericField`. -/
abbrev characterAverage := @Symmetry.characterAverage

theorem projChi_idempotent : projChi.comp projChi = projChi := Symmetry.projChi_idempotent

theorem projChi_apply (α : Euler.eulerComplex.H 5) :
    projChi α = (1 / 64 : GenericField) • ∑ g : H, (chi g : GenericField) • (g • α) :=
  Symmetry.projChi_apply α

theorem mem_eulerH5Chi_iff (α : Euler.eulerComplex.H 5) :
    α ∈ eulerH5Chi ↔ ∀ g : H, g • α = (chi g : GenericField) • α :=
  Symmetry.mem_eulerH5Chi_iff α

/-- The projector `projChi` lands inside `homogeneousPoleSector`. -/
theorem projChi_mem_homogeneousPoleSector (α : Euler.eulerComplex.H 5) :
    projChi α ∈ homogeneousPoleSector :=
  Symmetry.projChi_mem_homogeneousPoleSector α

/-- Exact equality between the `χ`-eigenspace of fifth Euler cohomology and the homogeneous
paired-exchange pole sector. -/
theorem eulerH5Chi_eq_homogeneousPoleSector :
    eulerH5Chi = homogeneousPoleSector :=
  Symmetry.eulerH5Chi_eq_homogeneousPoleSector

/-- The 168-dimensional frame has range precisely `eulerH5Chi`. -/
theorem range_griffithsFrame_eq_eulerH5Chi :
    LinearMap.range griffithsFrame = eulerH5Chi := by
  rw [eulerH5Chi_eq_homogeneousPoleSector]
  exact range_griffithsFrame_eq_homogeneousPoleSector

/-- Exact surjectivity of the 168-dimensional Griffiths frame onto `eulerH5Chi`. -/
theorem griffithsSymbol_surjective_chi (α : Euler.eulerComplex.H 5) (hα : α ∈ eulerH5Chi) :
    ∃ v : Label → GenericField, griffithsFrame v = α := by
  rw [eulerH5Chi_eq_homogeneousPoleSector] at hα
  exact griffithsSymbol_surjective_homogeneousPoleSector α hα

/-- The localized rational comparison factors `eulerH5ToRationalQuot`. -/
theorem awayH5ToRationalQuot_resAway (G : GenericSpatialPoly) (hG : G ≠ 0)
    (α : Euler.eulerComplex.H 5) :
    awayH5ToRationalQuot G hG (resAway G α) = eulerH5ToRationalQuot α :=
  Euler.awayH5ToRationalQuot_resAway G hG α

/-- The localized rational comparison vanishes on the image of regular forms when `F ∤ G`. -/
theorem awayH5ToRationalQuot_regToAway (G : GenericSpatialPoly) (hG : G ≠ 0)
    (hFG : ¬ genericF ∣ G) (β : (eulerComplexRegular G).H 5) :
    awayH5ToRationalQuot G hG (regToAway G β) = 0 :=
  Euler.awayH5ToRationalQuot_regToAway G hG hFG β

/-- Localization / divisor-support extraction on `eulerH5Chi`: a nonzero class in `eulerH5Chi`
whose restriction away from `V(G)` extends to a regular class away from `V(G)` (with `F ∤ G`)
forces `genericFrameKernel ≠ ⊥`. -/
theorem genericFrameKernel_ne_bot_of_supported_H5
    (G : GenericSpatialPoly) (hG : G ≠ 0) (hFG : ¬ genericF ∣ G)
    (α : Euler.eulerComplex.H 5) (hα : α ∈ eulerH5Chi) (hne : α ≠ 0)
    (hsupport : resAway G α ∈ LinearMap.range (regToAway G)) :
    genericFrameKernel ≠ ⊥ := by
  rw [eulerH5Chi_eq_homogeneousPoleSector] at hα
  exact genericFrameKernel_ne_bot_of_supported_poleClass G hG hFG α hα hne hsupport

/-- Clean `H^4_{dR}(X_K)[χ]` residue/Gysin interface for extracting a nonzero rational frame
kernel from a supported hypersurface cohomology class. -/
structure HypersurfaceResidueBridge (G : GenericSpatialPoly) (H4X H4XOpen : Type*)
    [AddCommGroup H4X] [Module GenericField H4X]
    [AddCommGroup H4XOpen] [Module GenericField H4XOpen] where
  /-- Residue from fifth Euler cohomology of the hypersurface complement. -/
  resX : Euler.eulerComplex.H 5 →ₗ[GenericField] H4X
  /-- Residue after removing the additional divisor `V(G)`. -/
  resXOpen : (eulerComplexAway G).H 5 →ₗ[GenericField] H4XOpen
  /-- Restriction map from hypersurface cohomology to the open complement `X \ V(G)`. -/
  restrictOpen : H4X →ₗ[GenericField] H4XOpen
  /-- The geometric `χ`-sector inside `H4X` (e.g. `LinearMap.range (characterAverage ρ)`). -/
  H4XChi : Submodule GenericField H4X
  /-- Residue commutes with restriction to the open complement. -/
  comm : restrictOpen.comp resX = resXOpen.comp (resAway G)
  /-- Gysin exactness: `H^5(ℙ⁵ \ V(G)) → H^5(ℙ⁵ \ (X ∪ V(G))) → H^4(X \ V(G))`. -/
  ker_resXOpen : LinearMap.ker resXOpen ≤ LinearMap.range (regToAway G)
  /-- Surjectivity of the residue from `eulerH5Chi` onto `H4XChi`. -/
  surj_chi : ∀ β ∈ H4XChi, ∃ α ∈ eulerH5Chi, resX α = β

/-- Helper for instantiating `surj_chi`: if `resX` is `H`-equivariant for an action `ρ` on `H4X`
and every `β ∈ LinearMap.range (characterAverage ρ)` lies in the range of `resX`, then `resX`
surjects from `eulerH5Chi` onto `LinearMap.range (characterAverage ρ)`. -/
theorem surj_chi_of_equivariant {H4X : Type*} [AddCommGroup H4X] [Module GenericField H4X]
    (ρ : H →* Module.End GenericField H4X)
    (resX : Euler.eulerComplex.H 5 →ₗ[GenericField] H4X)
    (hequiv : ∀ (g : H) (α : Euler.eulerComplex.H 5), resX (g • α) = ρ g (resX α))
    (hsurj : ∀ β ∈ LinearMap.range (characterAverage ρ), ∃ α, resX α = β) :
    ∀ β ∈ LinearMap.range (characterAverage ρ), ∃ α ∈ eulerH5Chi, resX α = β := by
  intro β hβ
  obtain ⟨α₀, hα₀⟩ := hsurj β hβ
  refine ⟨projChi α₀, ⟨α₀, rfl⟩, ?_⟩
  rw [projChi_apply, map_smul, map_sum]
  simp_rw [map_smul, hequiv, hα₀]
  have happly (x : H4X) :
      characterAverage ρ x =
        (1 / 64 : GenericField) • ∑ g : H, (chi g : GenericField) • ρ g x := by
    rw [characterAverage, Symmetry.characterAverage, LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
  rw [← happly]
  obtain ⟨γ, rfl⟩ := hβ
  exact LinearMap.congr_fun (Symmetry.characterAverage_idempotent ρ) γ

/-- A nonzero class `β ∈ H4XChi` vanishing on `X_K \ V(G)` (for nonzero `G` with `F ∤ G`)
forces `QcrSymbols.genericFrameKernel ≠ ⊥`. -/
theorem genericFrameKernel_ne_bot_of_H4_supported
    (G : GenericSpatialPoly) (hG : G ≠ 0) (hFG : ¬ genericF ∣ G)
    {H4X H4XOpen : Type*} [AddCommGroup H4X] [Module GenericField H4X]
    [AddCommGroup H4XOpen] [Module GenericField H4XOpen]
    (bridge : HypersurfaceResidueBridge G H4X H4XOpen)
    (β : H4X) (hβ : β ∈ bridge.H4XChi) (hne : β ≠ 0) (hres : bridge.restrictOpen β = 0) :
    genericFrameKernel ≠ ⊥ := by
  obtain ⟨α, hα, hαβ⟩ := bridge.surj_chi β hβ
  apply genericFrameKernel_ne_bot_of_supported_H5 G hG hFG α hα
  · intro hzero
    apply hne
    rw [← hαβ, hzero, map_zero]
  · apply bridge.ker_resXOpen
    change bridge.resXOpen (resAway G α) = 0
    have hcomm := LinearMap.congr_fun bridge.comm α
    change bridge.restrictOpen (bridge.resX α) = bridge.resXOpen (resAway G α) at hcomm
    rw [hαβ, hres] at hcomm
    exact hcomm.symm

section DeRhamResidueInterface

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

variable {X U : Scheme} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of GenericField)}
    {sU : U ⟶ Spec (CommRingCat.of GenericField)} {j : U ⟶ X}

/-- Specialization of `HypersurfaceResidueBridge` to canonical Čech–de Rham cohomology `H_dR`. -/
abbrev HypersurfaceDeRhamResidueBridge (G : GenericSpatialPoly)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) :=
  HypersurfaceResidueBridge G (H_dR sX hX 4) (H_dR sU hU 4)

/-- A supported Čech–de Rham class whose image in `H^4_{dR}(X)` is nonzero and lies in
`bridge.H4XChi` forces `genericFrameKernel ≠ ⊥` via pair exactness. -/
theorem genericFrameKernel_ne_bot_of_H4_support_image
    (G : GenericSpatialPoly) (hG : G ≠ 0) (hFG : ¬ genericF ∣ G)
    (hj : j ≫ sX = sU) (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (bridge : HypersurfaceResidueBridge G (H_dR sX hX 4) (H_dR sU hU 4))
    (hrestrict : bridge.restrictOpen = H_dR_pullback hj hU hX 4)
    (z : H_dR_support hj hX hU 4)
    (hsector : H_dR_support_to_H_dR hj hX hU 4 z ∈ bridge.H4XChi)
    (hne : H_dR_support_to_H_dR hj hX hU 4 z ≠ 0) : genericFrameKernel ≠ ⊥ := by
  apply genericFrameKernel_ne_bot_of_H4_supported G hG hFG bridge _ hsector hne
  rw [hrestrict]
  exact H_dR_pullback_support_to_H_dR hj hX hU 4 z

end DeRhamResidueInterface

end QcrGriffithsBridge
