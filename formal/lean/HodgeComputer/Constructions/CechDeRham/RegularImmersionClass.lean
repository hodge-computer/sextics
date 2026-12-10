import HodgeComputer.Constructions.CechDeRham.PurityLocal
import HodgeComputer.Constructions.CechDeRham.CechHodge
import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Order.UpperLower.Principal

/-!
# Logarithmic representatives for supported regular-immersion classes

The normalization uses the ordered wedge `d log t₀ ∧ ⋯ ∧ d log t_{c-1}`.
The mapping fiber in `Support` has differential `(a,b) ↦ (d a, j*a - d b)`;
its connecting morphism sends `[b]` to `[(0,b)]`, with positive sign.

`localRegularImmersionClass` constructs the class for a chosen tuple of generators
in every positive codimension; `localRegularImmersionClass_pullback` proves its
compatibility with affine pullback, including principal-open restriction.

`closedLogarithmicCech_support_reindex` proves invariance under simultaneous
reindexing of generators and cover charts, using canonical support-cover transport.
`SupportExcisionCoverMap.existsUnique_mayerVietorisSupportClass` proves unique
two-open gluing from ordinary excision and vanishing of the preceding overlap
group. Its chosen class has restriction and forget-support formulas.

`localRegularImmersionClass_eq_of_diagonal` proves invariance under unit diagonal
changes in every codimension at least two, including three. The primitive is an
explicit closed logarithmic cochain, with the totalization sign accounted for.
`closedLogarithmicCech_support_eq_of_rowAdd` compares the two subcovers of an
enlarged cover carrying the generators `x`, `x+y`, and `y`.

`KComplexRestrictionSystem.Map.existsUnique_finset_fiber_class` proves finite
gluing for coherent systems of mapping fibers from ambient and complement
excision, purity in the preceding degree, and pairwise compatibility.

`localRegularImmersionClass_eq_of_matrix` proves invariance under arbitrary
invertible matrices in codimension at least two, including three. It uses
Zariski-local Gaussian elimination and purity on open subpairs; no global
elementary factorization is assumed.

`gluedFundamentalClass_of_transitionMatrices` constructs the global class in
`H_dR_support` from local equations, invertible transition matrices, and purity.
Its chart restrictions are the normalized local classes, and its ambient
de Rham image vanishes on the complement.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped BigOperators

namespace HodgeComputer.CechDeRham

universe u v

section LogarithmicForms

variable {K : Type u} [CommRing K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- The logarithmic Kähler differential of a unit. -/
def regularImmersionDLog (t : Aˣ) : KaehlerDifferential K A :=
  (↑t⁻¹ : A) • KaehlerDifferential.D K A (t : A)

private lemma differential_inv_unit (t : Aˣ) :
    KaehlerDifferential.D K A (↑t⁻¹ : A) =
      -((↑t⁻¹ : A) ^ 2) • KaehlerDifferential.D K A (t : A) := by
  have h := (KaehlerDifferential.D K A).leibniz (t : A) (↑t⁻¹ : A)
  simp only [Units.mul_inv, Derivation.map_one_eq_zero] at h
  have h' := congrArg ((↑t⁻¹ : A) • ·) h
  simp only [smul_zero, smul_add, smul_smul, Units.inv_mul, one_smul] at h'
  simpa [pow_two, neg_smul] using eq_neg_of_add_eq_zero_left h'.symm

/-- Logarithmic differentials are closed, over any commutative base ring. -/
theorem regularImmersionDLog_closed (t : Aˣ) :
    deRhamTotalDiff K A (ExteriorAlgebra.ι A (regularImmersionDLog (K := K) t)) = 0 := by
  rw [regularImmersionDLog, map_smul, Algebra.smul_def, deRhamTotalDiff_mul,
    deRhamTotalDiff_algebraMap, deRhamTotalDiff_ι_D, mul_zero, add_zero,
    differential_inv_unit, map_smul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]

/-- The ordered logarithmic `c`-form. The order is part of its normalization. -/
def regularImmersionTheta {c : ℕ} (t : Fin c → Aˣ) : deRhamModule K A c :=
  exteriorPower.ιMulti A c (fun i ↦ regularImmersionDLog (K := K) (t i))

private lemma logarithmic_product_closed {c : ℕ} (t : Fin c → Aˣ) :
    deRhamTotalDiff K A
      (ExteriorAlgebra.ιMulti A c (fun i ↦ regularImmersionDLog (K := K) (t i))) = 0 := by
  induction c with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply,
      ← map_one (algebraMap A (DeRhamAlg K A)), deRhamTotalDiff_algebraMap,
      Derivation.map_one_eq_zero, map_zero]
  | succ c ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, deRhamTotalDiff_mul,
      regularImmersionDLog_closed, zero_mul]
    have ht := ih (fun i ↦ t i.succ)
    change 0 + deRhamParity K A _ * deRhamTotalDiff K A
      (ExteriorAlgebra.ιMulti A c (fun i ↦ regularImmersionDLog (K := K) (t i.succ))) = 0
    rw [ht, mul_zero, add_zero]

/-- The ordered logarithmic form is de Rham closed in every codimension. -/
theorem regularImmersionTheta_closed {c : ℕ} (t : Fin c → Aˣ) :
    deRhamDiff K A c (regularImmersionTheta (K := K) t) = 0 :=
  Subtype.ext (logarithmic_product_closed t)

variable {B : Type v} [CommRing B] [Algebra K B]

/-- Logarithmic differentials commute with algebra homomorphisms. -/
theorem regularImmersionDLog_map (f : A →ₐ[K] B) (t : Aˣ) :
    kaehlerMap f (regularImmersionDLog (K := K) t) =
      regularImmersionDLog (K := K) (Units.map f.toMonoidHom t) := by
  simp [regularImmersionDLog, kaehlerMap_smul, kaehlerMap_D]

private lemma logarithmic_product_map (f : A →ₐ[K] B) {c : ℕ} (t : Fin c → Aˣ) :
    deRhamAlgMap f
      (ExteriorAlgebra.ιMulti A c (fun i ↦ regularImmersionDLog (K := K) (t i))) =
      ExteriorAlgebra.ιMulti B c
        (fun i ↦ regularImmersionDLog (K := K) (Units.map f.toMonoidHom (t i))) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      map_mul, deRhamAlgMap_ι, regularImmersionDLog_map]
    exact congrArg (ExteriorAlgebra.ι B _ * ·) (ih (fun i ↦ t i.succ))

/-- Pullback of the normalized logarithmic form, including localization and base change. -/
theorem regularImmersionTheta_map (f : A →ₐ[K] B) {c : ℕ} (t : Fin c → Aˣ) :
    deRhamMap f c (regularImmersionTheta (K := K) t) =
      regularImmersionTheta (K := K) (fun i ↦ Units.map f.toMonoidHom (t i)) :=
  Subtype.ext (logarithmic_product_map f t)

/-- Permuting the generators changes the ordered form by the permutation sign. -/
theorem regularImmersionTheta_perm {c : ℕ} (t : Fin c → Aˣ) (σ : Equiv.Perm (Fin c)) :
    regularImmersionTheta (K := K) (t ∘ σ) =
      (Equiv.Perm.sign σ : ℤ) • regularImmersionTheta (K := K) t := by
  apply Subtype.ext
  exact (ExteriorAlgebra.ιMulti A c).map_perm
    (fun i ↦ regularImmersionDLog (K := K) (t i)) σ

/-- Repeated generators give zero in the alternating logarithmic form. -/
theorem regularImmersionTheta_eq_zero_of_eq {c : ℕ} (t : Fin c → Aˣ)
    {i j : Fin c} (h : t i = t j) (hij : i ≠ j) :
    regularImmersionTheta (K := K) t = 0 :=
  (exteriorPower.ιMulti A c).map_eq_zero_of_eq _ (congrArg regularImmersionDLog h) hij

/-- The normalization is exactly the product of inverse generators times their ordered wedge. -/
theorem regularImmersionTheta_eq {c : ℕ} (t : Fin c → Aˣ) :
    regularImmersionTheta (K := K) t =
      (∏ i, (↑(t i)⁻¹ : A)) •
        exteriorPower.ιMulti A c (fun i ↦ KaehlerDifferential.D K A (t i : A)) :=
  (exteriorPower.ιMulti A c).map_smul_univ _ _

end LogarithmicForms

section LogarithmicCech

variable {K : Type u} [Field K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X)
variable (t : Fin V.m → Sec sX ⊤)
variable (ht : ∀ i, IsUnit (secRes sX (show V.open_ i ≤ ⊤ from le_top) (t i)))

/-- A generator is a unit on a Čech intersection whose tuple includes its index. -/
def logarithmicCechUnit {q : ℕ} (α : Fin (q + 1) → Fin V.m) (i : Fin (q + 1)) :
    (Sec sX (V.inter α))ˣ :=
  Units.map (secRes sX (opensInter_le V.open_ α i)).toMonoidHom (ht (α i)).unit

@[simp]
lemma logarithmicCechUnit_val {q : ℕ} (α : Fin (q + 1) → Fin V.m) (i : Fin (q + 1)) :
    (logarithmicCechUnit sX V t ht α i : Sec sX (V.inter α)) =
      secRes sX (show V.inter α ≤ ⊤ from le_top) (t (α i)) := by
  change secRes sX _ ((ht (α i)).unit : Sec sX (V.open_ (α i))) = _
  rw [IsUnit.unit_spec]
  exact AlgHom.congr_fun (secRes_comp sX _ _) _

/-- The logarithmic Čech cochain, with the sign of each tuple encoded by the exterior product. -/
def logarithmicCech (q : ℕ) : cechObj sX V.open_ (q + 1) q :=
  fun α ↦ regularImmersionTheta (K := K) (logarithmicCechUnit sX V t ht α)

private lemma logarithmicCechUnit_res {q : ℕ}
    (α β : Fin (q + 1) → Fin V.m) (h : V.inter β ≤ V.inter α)
    (i j : Fin (q + 1)) (hij : α i = β j) :
    Units.map (secRes sX h).toMonoidHom (logarithmicCechUnit sX V t ht α i) =
      logarithmicCechUnit sX V t ht β j := by
  apply Units.ext
  change secRes sX h (logarithmicCechUnit sX V t ht α i : Sec sX (V.inter α)) = _
  rw [logarithmicCechUnit_val, logarithmicCechUnit_val]
  exact (AlgHom.congr_fun (secRes_comp sX h le_top) _).trans (congrArg _ (congrArg t hij))

/-- Repeated indices vanish and permutations act by their signs. -/
theorem logarithmicCech_isAlt (q : ℕ) : IsAltCech sX V.open_ (logarithmicCech sX V t ht q) := by
  constructor
  · intro α hα
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hα
    apply regularImmersionTheta_eq_zero_of_eq _ (i := i) (j := j) _ hne
    apply Units.ext
    simp only [logarithmicCechUnit_val, hij]
  · intro α σ
    change regularImmersionTheta (logarithmicCechUnit sX V t ht (α ∘ σ)) =
      (Equiv.Perm.sign σ : ℤ) • deRhamMap (secRes sX _) (q + 1)
        (regularImmersionTheta (logarithmicCechUnit sX V t ht α))
    rw [regularImmersionTheta_map]
    have hu : logarithmicCechUnit sX V t ht (α ∘ σ) =
        (fun i ↦ Units.map (secRes sX
          (le_of_eq (opensInter_comp_perm V.open_ α σ))).toMonoidHom
            (logarithmicCechUnit sX V t ht α i)) ∘ σ := by
      funext i
      exact (logarithmicCechUnit_res sX V t ht α (α ∘ σ) _ (σ i) i rfl).symm
    rw [hu, regularImmersionTheta_perm]

/-- All components of the logarithmic Čech cochain are closed differential forms. -/
theorem logarithmicCech_deRham_closed (q : ℕ) :
    cechDeRhamDH sX V (q + 1) q (logarithmicCech sX V t ht q) = 0 :=
  funext fun α ↦ regularImmersionTheta_closed (logarithmicCechUnit sX V t ht α)

variable [CharZero K]

/-- The top logarithmic cochain on a `(q+1)`-open cover is Čech closed. -/
theorem logarithmicCech_cech_closed (q : ℕ) (hq : V.m ≤ q + 1) :
    cechDiff sX V.open_ (q + 1) q (logarithmicCech sX V t ht q) = 0 := by
  let θ : cechAltSubmodule sX V.open_ (q + 1) q :=
    ⟨logarithmicCech sX V t ht q, logarithmicCech_isAlt sX V t ht q⟩
  exact congrArg Subtype.val
    (@Subsingleton.elim _ (cechAltSubmodule_subsingleton_of_ge sX V.open_ (q + 1) (q + 1) hq)
      ((cechAltBicomplex sX V).dV (q + 1) q θ) 0)

/-- A top-degree logarithmic cochain closed for both Čech and de Rham differentials. -/
def closedLogarithmicCech (q : ℕ) (hq : V.m ≤ q + 1) : ClosedCech sX V (q + 1) q where
  val := logarithmicCech sX V t ht q
  cech_closed := logarithmicCech_cech_closed sX V t ht q hq
  deRham_closed := logarithmicCech_deRham_closed sX V t ht q

end LogarithmicCech

section Totalization

variable {K : Type u} [CommRing K]

/-- Degree transport preserves the cocycle condition. -/
theorem KComplex.objEq_closed (B : KComplex.{u, v} K) {i j : ℤ} (h : i = j)
    (b : B.obj i) (hb : B.d i b = 0) : B.d j (B.objEq h b) = 0 := by
  subst j
  exact hb

/-- The positive complement representative is closed in the mapping fiber. -/
theorem KComplex.fib_zero_closed {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (n : ℤ) (b : B.obj (n - 1)) (hb : B.d (n - 1) b = 0) :
    (KComplex.fib φ).d n (0, b) = 0 := by
  refine Prod.ext (map_zero _) ?_
  change B.objEq (add_sub_cancel_right n 1).symm
    (φ.f n 0 - B.dEq (sub_add_cancel n 1) b) = 0
  rw [← B.objEq_d, hb, map_zero, map_zero, sub_zero, map_zero]

/-- The connecting morphism has positive, rather than negative, complement coordinate. -/
theorem KComplex.fibConnecting_mkH {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (n : ℤ) (b : B.obj (n - 1)) (hb : B.d (n - 1) b = 0) :
    KComplex.fibConnecting φ n (B.mkH (n - 1) b hb) =
      (KComplex.fib φ).mkH n (0, b) (KComplex.fib_zero_closed φ n b hb) := rfl

/-- Degree transport on a represented cohomology class is represented by degree transport. -/
theorem KComplex.H_equiv_mkH (B : KComplex.{u, v} K) {i j : ℤ} (h : i = j)
    (b : B.obj i) (hb : B.d i b = 0) :
    B.H_equiv h (B.mkH i b hb) =
      B.mkH j (B.objEq h b) (B.objEq_closed h b hb) := by
  subst j
  rfl

/-- A cochain closed for both differentials defines a single-slot total cocycle. -/
theorem KBicomplex.totSingle_closed (B : KBicomplex.{u, v} K) {n p₀ q₀ : ℕ}
    (h₀ : p₀ + q₀ = n) (v : B.obj p₀ q₀)
    (hH : B.dH p₀ q₀ v = 0) (hV : B.dV p₀ q₀ v = 0) :
    B.totD n (B.totSingle h₀ v) = 0 := by
  have hH' (p q : ℕ) (h : PLift (p + q = n)) :
      B.dH p q (B.totSingle h₀ v p q h) = 0 := by
    by_cases hp : p = p₀
    · subst p
      by_cases hq : q = q₀
      · subst q; simpa [KBicomplex.totSingle] using hH
      · simp [KBicomplex.totSingle, hq]
    · simp [KBicomplex.totSingle, hp]
  have hV' (p q : ℕ) (h : PLift (p + q = n)) :
      B.dV p q (B.totSingle h₀ v p q h) = 0 := by
    by_cases hp : p = p₀
    · subst p
      by_cases hq : q = q₀
      · subst q; simpa [KBicomplex.totSingle] using hV
      · simp [KBicomplex.totSingle, hq]
    · simp [KBicomplex.totSingle, hp]
  funext p q h
  cases p <;> cases q
  · have := h.down; omega
  · simp only [KBicomplex.totD_zero_succ, hV', Pi.zero_apply]
  · simp only [KBicomplex.totD_succ_zero, hH', Pi.zero_apply]
  · simp only [KBicomplex.totD_succ_succ, hH', hV', smul_zero, add_zero, Pi.zero_apply]

variable {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)} {V : FinAffineCover X}

/-- Insert a closed Čech cocycle into its single bidegree in the total complex. -/
def ClosedCech.toTotal {p q : ℕ} (θ : ClosedCech sX V p q) :
    (cechDeRhamComplex sX V).obj (Int.ofNat (p + q)) :=
  (cechDeRhamBicomplex sX V).totSingle rfl θ.val

theorem ClosedCech.toTotal_closed {p q : ℕ} (θ : ClosedCech sX V p q) :
    (cechDeRhamComplex sX V).d (Int.ofNat (p + q)) θ.toTotal = 0 :=
  (cechDeRhamBicomplex sX V).totSingle_closed rfl θ.val θ.deRham_closed θ.cech_closed

/-- The total de Rham cohomology class of a closed Čech cocycle. -/
def ClosedCech.toTotalClass {p q : ℕ} (θ : ClosedCech sX V p q) :
    (cechDeRhamComplex sX V).H (Int.ofNat (p + q)) :=
  (cechDeRhamComplex sX V).mkH _ θ.toTotal θ.toTotal_closed

variable {Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sY : Y ⟶ Spec (CommRingCat.of K)} {j : Y ⟶ X} (hj : j ≫ sX = sY)
variable (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
variable (CovX : FinAffineCover X) (CovY : FinAffineCover Y)
variable (ρ : Fin CovY.m → Fin CovX.m)
variable (hρ : ∀ i, CovY.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i))

/-- Positive connecting class of a closed Čech cocycle on the complement.
Its representative is `(0,θ.toTotal)`, with no additional sign. -/
def ClosedCech.toSupportClass {p q : ℕ} (θ : ClosedCech sY CovY p q)
    {n : ℤ} (hn : Int.ofNat (p + q) = n - 1) : H_dR_support hj hX hY n :=
  H_dR_support_equiv hj hX hY CovX CovY ρ hρ _
    (KComplex.fibConnecting (pullbackChainMap hj CovY CovX ρ hρ) _
      ((cechDeRhamComplex sY CovY).H_equiv hn θ.toTotalClass))

/-- The actual cochain `(0,θ)` in the supported complex, with its degree transport explicit. -/
def ClosedCech.supportRepresentative {p q : ℕ} (θ : ClosedCech sY CovY p q)
    {n : ℤ} (hn : Int.ofNat (p + q) = n - 1) :
    (supportComplex hj CovX CovY ρ hρ).obj n :=
  (0, (cechDeRhamComplex sY CovY).objEq hn θ.toTotal)

omit [X.IsSeparated] [Y.IsSeparated] in
theorem ClosedCech.supportRepresentative_closed {p q : ℕ} (θ : ClosedCech sY CovY p q)
    {n : ℤ} (hn : Int.ofNat (p + q) = n - 1) :
    (supportComplex hj CovX CovY ρ hρ).d n
      (θ.supportRepresentative hj CovX CovY ρ hρ hn) = 0 :=
  KComplex.fib_zero_closed _ n _
    ((cechDeRhamComplex sY CovY).objEq_closed hn _ θ.toTotal_closed)

/-- Exact normalization of the supported class by its positive `(0,θ)` representative. -/
theorem ClosedCech.toSupportClass_eq {p q : ℕ} (θ : ClosedCech sY CovY p q)
    {n : ℤ} (hn : Int.ofNat (p + q) = n - 1) :
    θ.toSupportClass hj hX hY CovX CovY ρ hρ hn =
      H_dR_support_equiv hj hX hY CovX CovY ρ hρ n
        ((supportComplex hj CovX CovY ρ hρ).mkH n
          (θ.supportRepresentative hj CovX CovY ρ hρ hn)
          (θ.supportRepresentative_closed hj CovX CovY ρ hρ hn)) := by
  unfold ClosedCech.toSupportClass ClosedCech.toTotalClass
  rw [KComplex.H_equiv_mkH, KComplex.fibConnecting_mkH]
  rfl

/-- A connecting class has zero image in ordinary cohomology of the ambient chart. -/
theorem ClosedCech.toSupportClass_to_H_dR {p q : ℕ} (θ : ClosedCech sY CovY p q)
    {n : ℤ} (hn : Int.ofNat (p + q) = n - 1) :
    H_dR_support_to_H_dR hj hX hY n (θ.toSupportClass hj hX hY CovX CovY ρ hρ hn) = 0 := by
  refine (H_dR_support_to_H_dR_equiv hj hX hY CovX CovY ρ hρ n _).trans ?_
  have hz := (KComplex.fib_exact_at_fib (pullbackChainMap hj CovY CovX ρ hρ)
    n (KComplex.fibConnecting (pullbackChainMap hj CovY CovX ρ hρ) n
      ((cechDeRhamComplex sY CovY).H_equiv hn θ.toTotalClass))).mpr ⟨_, rfl⟩
  rw [hz, map_zero]

end Totalization

section PrincipalComplement

variable {K : Type u} [Field K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
variable (hTop : IsAffineOpen (⊤ : X.Opens)) {c : ℕ} (t : Fin c → Sec sX ⊤)

/-- The regular generators pulled back to their open complement. -/
def principalComplementGenerators :
    Fin c → Sec ((basicOpenSup sX t).ι ≫ sX) ⊤ :=
  fun i ↦ secPullback (f := (basicOpenSup sX t).ι) rfl
    (le_preimage_top (basicOpenSup sX t).ι ⊤) (t i)

/-- Each generator is invertible on its own open in the principal complement cover. -/
theorem principalComplementGenerators_isUnit (i : Fin c) :
    IsUnit (secRes ((basicOpenSup sX t).ι ≫ sX)
      (show (basicOpenCover sX hTop t).open_ i ≤ ⊤ from le_top)
        (principalComplementGenerators sX t i)) := by
  let W := basicOpenSup sX t
  let O := X.basicOpen (secToΓ sX ⊤ (t i))
  have hu : IsUnit (secRes sX (X.basicOpen_le (secToΓ sX ⊤ (t i))) (t i)) :=
    X.toRingedSpace.isUnit_res_basicOpen (secToΓ sX ⊤ (t i))
  have hv := hu.map (secPullback (f := W.ι) (sY := sX) rfl
    (show (basicOpenCover sX hTop t).open_ i ≤ W.ι ⁻¹ᵁ O from le_rfl)).toRingHom
  have heq : secRes (W.ι ≫ sX) (show (basicOpenCover sX hTop t).open_ i ≤ ⊤ from le_top)
        (principalComplementGenerators sX t i) =
      secPullback (f := W.ι) (sY := sX) rfl
        (show (basicOpenCover sX hTop t).open_ i ≤ W.ι ⁻¹ᵁ O from le_rfl)
          (secRes sX (X.basicOpen_le (secToΓ sX ⊤ (t i))) (t i)) := by
    change (W.ι.appLE ⊤ ⊤ _ ≫ W.toScheme.presheaf.map (homOfLE _).op).hom (t i) =
      (X.presheaf.map (homOfLE _).op ≫ W.ι.appLE O _ _).hom (t i)
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  exact heq ▸ hv

variable [CharZero K]

/-- The normalized logarithmic Čech cocycle on the complement of `c+1` generators.
It has form degree `c+1`, Čech degree `c`, and total degree `2c+1`. -/
def localRegularImmersionCech (t : Fin (c + 1) → Sec sX ⊤) :
    ClosedCech ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t) (c + 1) c :=
  closedLogarithmicCech _ _ (principalComplementGenerators sX t)
    (principalComplementGenerators_isUnit sX hTop t) c le_rfl

variable [X.IsSeparated]

/-- The principal-cover model of the supported complex for a tuple of generators. -/
abbrev localRegularImmersionSupportComplex (t : Fin (c + 1) → Sec sX ⊤) :
    KComplex.{u, u} K :=
  supportComplex (j := (basicOpenSup sX t).ι) (sX := sX) rfl
    (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _)

/-- The actual supported degree-`2(c+1)` cochain `(0,θ)` on the principal cover. -/
def localRegularImmersionCocycle (t : Fin (c + 1) → Sec sX ⊤) :
    (localRegularImmersionSupportComplex sX hTop t).obj (2 * (c + 1 : ℤ)) :=
  (localRegularImmersionCech sX hTop t).supportRepresentative rfl
    (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _)
    (by change ((c + 1 + c : ℕ) : ℤ) = _; push_cast; omega)

omit [X.IsSeparated] in
/-- Closedness of the normalized supported representative. -/
theorem localRegularImmersionCocycle_closed (t : Fin (c + 1) → Sec sX ⊤) :
    (localRegularImmersionSupportComplex sX hTop t).d (2 * (c + 1 : ℤ))
      (localRegularImmersionCocycle sX hTop t) = 0 :=
  (localRegularImmersionCech sX hTop t).supportRepresentative_closed rfl
    (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _)
    (by change ((c + 1 + c : ℕ) : ℤ) = _; push_cast; omega)

/-- The positive normalized local supported class in codimension `c+1`.

The constructor works for every tuple; regularity is needed for purity and gluing,
not for the closed logarithmic representative itself. In codimension three take `c = 2`.
-/
def localRegularImmersionClass (t : Fin (c + 1) → Sec sX ⊤)
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme)) :
    H_dR_support (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff (2 * (c + 1 : ℤ)) :=
  (localRegularImmersionCech sX hTop t).toSupportClass rfl hX hOff
    (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _)
    (by change ((c + 1 + c : ℕ) : ℤ) = _; push_cast; omega)

/-- The defining class is represented by the explicit positive supported cocycle. -/
theorem localRegularImmersionClass_eq (t : Fin (c + 1) → Sec sX ⊤)
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme)) :
    localRegularImmersionClass sX hTop t hX hOff =
      H_dR_support_equiv (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff
        (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
        (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _) _
        ((localRegularImmersionSupportComplex sX hTop t).mkH _
          (localRegularImmersionCocycle sX hTop t)
          (localRegularImmersionCocycle_closed sX hTop t)) :=
  (localRegularImmersionCech sX hTop t).toSupportClass_eq rfl hX hOff
    (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _)
    (by change ((c + 1 + c : ℕ) : ℤ) = _; push_cast; omega)

/-- On an affine chart the local connecting class has zero ordinary de Rham image. -/
theorem localRegularImmersionClass_to_H_dR (t : Fin (c + 1) → Sec sX ⊤)
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme)) :
    H_dR_support_to_H_dR (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff _
      (localRegularImmersionClass sX hTop t hX hOff) = 0 :=
  (localRegularImmersionCech sX hTop t).toSupportClass_to_H_dR rfl hX hOff
    (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _)
    (by change ((c + 1 + c : ℕ) : ℤ) = _; push_cast; omega)

end PrincipalComplement

section LogarithmicPullback

variable {K : Type u} [Field K]
variable {X Y : Scheme.{u}}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : X ⟶ Y} (hf : f ≫ sY = sX)
variable (U : FinAffineCover X) (V : FinAffineCover Y)
variable (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
variable (tU : Fin U.m → Sec sX ⊤) (tV : Fin V.m → Sec sY ⊤)
variable (htU : ∀ i, IsUnit (secRes sX (show U.open_ i ≤ ⊤ from le_top) (tU i)))
variable (htV : ∀ i, IsUnit (secRes sY (show V.open_ i ≤ ⊤ from le_top) (tV i)))
variable (ht : ∀ i, tU i = secPullback hf (le_preimage_top f ⊤) (tV (ρ i)))

include hρ in
/-- Pullback containment for a Čech intersection. -/
lemma logarithmicPullback_inter_le {q : ℕ} (α : Fin (q + 1) → Fin U.m) :
    U.inter α ≤ f ⁻¹ᵁ V.inter (ρ ∘ α) := by
  intro x hx
  change f x ∈ V.inter (ρ ∘ α)
  rw [mem_opensInter]
  exact fun i ↦ hρ (α i) ((mem_opensInter U.open_ α x).mp hx i)

include ht in
/-- Strict pullback of the logarithmic Čech representative when generators pull back.
This applies in particular to restrictions and to localization maps. -/
theorem logarithmicCech_pullback (q : ℕ) (α : Fin (q + 1) → Fin U.m) :
    deRhamMap (secPullback hf (logarithmicPullback_inter_le U V ρ hρ α)) (q + 1)
      (logarithmicCech sY V tV htV q (ρ ∘ α)) =
      logarithmicCech sX U tU htU q α := by
  change deRhamMap _ _ (regularImmersionTheta _) = regularImmersionTheta _
  rw [regularImmersionTheta_map]
  congr 1
  funext i
  apply Units.ext
  change secPullback hf _ (logarithmicCechUnit sY V tV htV (ρ ∘ α) i :
    Sec sY (V.inter (ρ ∘ α))) = _
  rw [logarithmicCechUnit_val, logarithmicCechUnit_val, ht (α i)]
  change (Y.presheaf.map (homOfLE _).op ≫ f.appLE _ _ _).hom (tV (ρ (α i))) =
    (f.appLE _ _ _ ≫ X.presheaf.map (homOfLE _).op).hom (tV (ρ (α i)))
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

variable [CharZero K]

include ht in
/-- Pullback compatibility of the normalized single-slot total cocycle. -/
theorem closedLogarithmicCech_toTotal_pullback (q : ℕ)
    (hU : U.m ≤ q + 1) (hV : V.m ≤ q + 1) :
    (pullbackChainMap hf U V ρ hρ).f (Int.ofNat (q + 1 + q))
      (closedLogarithmicCech sY V tV htV q hV).toTotal =
      (closedLogarithmicCech sX U tU htU q hU).toTotal := by
  funext p r h α
  change deRhamMap (secPullback hf _) p
      ((cechDeRhamBicomplex sY V).totSingle rfl
        (logarithmicCech sY V tV htV q) p r h (ρ ∘ α)) =
    (cechDeRhamBicomplex sX U).totSingle rfl
      (logarithmicCech sX U tU htU q) p r h α
  by_cases hp : p = q + 1
  · subst p
    by_cases hr : r = q
    · subst r
      simpa [KBicomplex.totSingle] using
        logarithmicCech_pullback hf U V ρ hρ tU tV htU htV ht q α
    · have := h.down; omega
  · simp only [KBicomplex.totSingle, dite_eq_right_iff.mpr (fun h ↦ (hp h).elim)]
    exact map_zero _

include ht in
/-- Pullback compatibility of the total cohomology class on the complement. -/
theorem closedLogarithmicCech_toTotalClass_pullback (q : ℕ)
    (hU : U.m ≤ q + 1) (hV : V.m ≤ q + 1) :
    (pullbackChainMap hf U V ρ hρ).mapH (Int.ofNat (q + 1 + q))
      (closedLogarithmicCech sY V tV htV q hV).toTotalClass =
      (closedLogarithmicCech sX U tU htU q hU).toTotalClass := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  exact Subtype.ext
    (closedLogarithmicCech_toTotal_pullback hf U V ρ hρ tU tV htU htV ht q hU hV)

end LogarithmicPullback

section SupportedNaturality

variable {K : Type u} [CommRing K]

/-- Chain maps commute with transport of the cohomological degree. -/
theorem KChainMap.mapH_H_equiv {A B : KComplex.{u, v} K} (f : KChainMap A B)
    {i j : ℤ} (h : i = j) (x : A.H i) :
    f.mapH j (A.H_equiv h x) = B.H_equiv h (f.mapH i x) := by
  subst j
  rfl

variable {X₁ U₁ X₂ U₂ : Scheme.{u}}
variable [X₁.IsSeparated] [U₁.IsSeparated] [X₂.IsSeparated] [U₂.IsSeparated]
variable {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
variable {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
variable {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂}
variable (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
variable (hX₁ : Nonempty (FinAffineCover X₁)) (hU₁ : Nonempty (FinAffineCover U₁))
variable (hX₂ : Nonempty (FinAffineCover X₂)) (hU₂ : Nonempty (FinAffineCover U₂))
variable (CX₁ : FinAffineCover X₁) (CU₁ : FinAffineCover U₁)
variable (CX₂ : FinAffineCover X₂) (CU₂ : FinAffineCover U₂)
variable (ρ₁ : Fin CU₁.m → Fin CX₁.m) (hρ₁ : ∀ i, CU₁.open_ i ≤ j₁ ⁻¹ᵁ CX₁.open_ (ρ₁ i))
variable (ρ₂ : Fin CU₂.m → Fin CX₂.m) (hρ₂ : ∀ i, CU₂.open_ i ≤ j₂ ⁻¹ᵁ CX₂.open_ (ρ₂ i))
variable (fX : KChainMap (cechDeRhamComplex sX₁ CX₁) (cechDeRhamComplex sX₂ CX₂))
variable (fU : KChainMap (cechDeRhamComplex sU₁ CU₁) (cechDeRhamComplex sU₂ CU₂))
variable (hsq : (pullbackChainMap hj₂ CU₂ CX₂ ρ₂ hρ₂).comp fX =
  fU.comp (pullbackChainMap hj₁ CU₁ CX₁ ρ₁ hρ₁))

/-- Supported cohomology map induced by a commuting square on specified cover complexes. -/
def supportMapOfCovers (n : ℤ) :
    H_dR_support hj₁ hX₁ hU₁ n →ₗ[K] H_dR_support hj₂ hX₂ hU₂ n :=
  (H_dR_support_equiv hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ n).toLinearMap ∘ₗ
    (KComplex.fibMap fX fU hsq).mapH n ∘ₗ
    (H_dR_support_equiv hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ n).symm.toLinearMap

/-- The positive supported connecting construction is natural for commuting cover maps. -/
theorem ClosedCech.toSupportClass_map {p q : ℕ}
    (θ₁ : ClosedCech sU₁ CU₁ p q) (θ₂ : ClosedCech sU₂ CU₂ p q)
    (hθ : fU.mapH (Int.ofNat (p + q)) θ₁.toTotalClass = θ₂.toTotalClass)
    {n : ℤ} (hn : Int.ofNat (p + q) = n - 1) :
    supportMapOfCovers hj₁ hj₂ hX₁ hU₁ hX₂ hU₂ CX₁ CU₁ CX₂ CU₂ ρ₁ hρ₁ ρ₂ hρ₂
        fX fU hsq n (θ₁.toSupportClass hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ hn) =
      θ₂.toSupportClass hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ hn := by
  change H_dR_support_equiv hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ n
    ((KComplex.fibMap fX fU hsq).mapH n
      ((H_dR_support_equiv hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ n).symm
        (H_dR_support_equiv hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ n _))) = _
  erw [LinearEquiv.symm_apply_apply]
  apply congrArg (H_dR_support_equiv hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ n)
  have hconn := LinearMap.congr_fun (KComplex.fibMap_connecting fX fU hsq n)
    ((cechDeRhamComplex sU₁ CU₁).H_equiv hn θ₁.toTotalClass)
  exact hconn.trans (congrArg (KComplex.fibConnecting _ n)
    ((fU.mapH_H_equiv hn θ₁.toTotalClass).trans
      (congrArg ((cechDeRhamComplex sU₂ CU₂).H_equiv hn) hθ)))

end SupportedNaturality

section LocalPullback

private lemma appLE_eq_of_hom_eq {S T : Scheme.{u}} {g₁ g₂ : S ⟶ T} (h : g₁ = g₂)
    (V : T.Opens) (U : S.Opens) (h₁ : U ≤ g₁ ⁻¹ᵁ V) (h₂ : U ≤ g₂ ⁻¹ᵁ V)
    (a : Γ(T, V)) : (g₁.appLE V U h₁).hom a = (g₂.appLE V U h₂).hom a := by
  subst g₂
  rfl

variable {K : Type u} [Field K]
variable {X Y : Scheme.{u}}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : X ⟶ Y} (hf : f ≫ sY = sX)
variable {c : ℕ} (t : Fin (c + 1) → Sec sY ⊤)

/-- Pull the generators back along a morphism of affine charts. -/
def regularImmersionPulledGenerators : Fin (c + 1) → Sec sX ⊤ :=
  fun i ↦ secPullback hf (le_preimage_top f ⊤) (t i)

/-- Principal opens of the pulled generators are the inverse images of the original opens. -/
theorem regularImmersionPulledGenerators_basicOpen (i : Fin (c + 1)) :
    X.basicOpen (secToΓ sX ⊤ (regularImmersionPulledGenerators hf t i)) =
      f ⁻¹ᵁ Y.basicOpen (secToΓ sY ⊤ (t i)) := by
  change X.basicOpen ((f.appLE ⊤ ⊤ _).hom (secToΓ sY ⊤ (t i))) = _
  rw [Scheme.basicOpen_appLE, top_inf_eq]

/-- Pullback takes the principal complement into the original complement. -/
theorem regularImmersionPulledComplement_le :
    basicOpenSup sX (regularImmersionPulledGenerators hf t) ≤ f ⁻¹ᵁ basicOpenSup sY t := by
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  rw [regularImmersionPulledGenerators_basicOpen] at hi
  exact Opens.mem_iSup.mpr ⟨i, hi⟩

/-- The canonical morphism between the open complements of a tuple and its pullback. -/
def regularImmersionComplementMap :
    (basicOpenSup sX (regularImmersionPulledGenerators hf t)).toScheme ⟶
      (basicOpenSup sY t).toScheme :=
  f.resLE _ _ (regularImmersionPulledComplement_le hf t)

theorem regularImmersionComplementMap_comp :
    regularImmersionComplementMap hf t ≫ (basicOpenSup sY t).ι =
      (basicOpenSup sX (regularImmersionPulledGenerators hf t)).ι ≫ f :=
  f.resLE_comp_ι (regularImmersionPulledComplement_le hf t)

theorem regularImmersionComplementMap_over :
    regularImmersionComplementMap hf t ≫ ((basicOpenSup sY t).ι ≫ sY) =
      (basicOpenSup sX (regularImmersionPulledGenerators hf t)).ι ≫ sX := by
  rw [← Category.assoc, regularImmersionComplementMap_comp, Category.assoc, hf]

variable (hTopX : IsAffineOpen (⊤ : X.Opens)) (hTopY : IsAffineOpen (⊤ : Y.Opens))

/-- The canonical complement morphism respects the principal-open cover index by index. -/
theorem regularImmersionComplementMap_cover (i : Fin (c + 1)) :
    (basicOpenCover sX hTopX (regularImmersionPulledGenerators hf t)).open_ i ≤
      regularImmersionComplementMap hf t ⁻¹ᵁ (basicOpenCover sY hTopY t).open_ i := by
  intro x hx
  change (basicOpenSup sY t).ι (regularImmersionComplementMap hf t x) ∈
    Y.basicOpen (secToΓ sY ⊤ (t i))
  have heq := congrArg (fun g ↦ g x) (regularImmersionComplementMap_comp hf t)
  change (basicOpenSup sY t).ι (regularImmersionComplementMap hf t x) =
    f ((basicOpenSup sX (regularImmersionPulledGenerators hf t)).ι x) at heq
  rw [heq]
  change x.1 ∈ X.basicOpen (secToΓ sX ⊤ (regularImmersionPulledGenerators hf t i)) at hx
  rw [regularImmersionPulledGenerators_basicOpen] at hx
  exact hx

/-- The generators on the complements pull back strictly along the canonical morphism. -/
theorem regularImmersionComplementMap_generators (i : Fin (c + 1)) :
    principalComplementGenerators sX (regularImmersionPulledGenerators hf t) i =
      secPullback (regularImmersionComplementMap_over hf t)
        (le_preimage_top (regularImmersionComplementMap hf t) ⊤)
          (principalComplementGenerators sY t i) := by
  change (f.appLE ⊤ ⊤ _ ≫
      (basicOpenSup sX (regularImmersionPulledGenerators hf t)).ι.appLE ⊤ ⊤ _).hom (t i) =
    ((basicOpenSup sY t).ι.appLE ⊤ ⊤ _ ≫
      (regularImmersionComplementMap hf t).appLE ⊤ ⊤ _).hom (t i)
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
    regularImmersionComplementMap_comp]

/-- Pullback between the one-chart ambient de Rham complexes. -/
def regularImmersionAmbientChainMap :
    KChainMap (cechDeRhamComplex sY (singleOpenCover hTopY))
      (cechDeRhamComplex sX (singleOpenCover hTopX)) :=
  pullbackChainMap hf _ _ (fun _ ↦ 0) (fun _ ↦ le_preimage_top f ⊤)

/-- Pullback between the principal-open complement complexes. -/
def regularImmersionComplementChainMap :
    KChainMap (cechDeRhamComplex ((basicOpenSup sY t).ι ≫ sY) (basicOpenCover sY hTopY t))
      (cechDeRhamComplex
        ((basicOpenSup sX (regularImmersionPulledGenerators hf t)).ι ≫ sX)
        (basicOpenCover sX hTopX (regularImmersionPulledGenerators hf t))) :=
  pullbackChainMap (regularImmersionComplementMap_over hf t) _ _ id
    (regularImmersionComplementMap_cover hf t hTopX hTopY)

/-- The ambient and complement pullbacks form a strictly commuting square. -/
theorem regularImmersionPullback_square :
    (pullbackChainMap
      (f := (basicOpenSup sX (regularImmersionPulledGenerators hf t)).ι) (sY := sX) rfl
      (basicOpenCover sX hTopX (regularImmersionPulledGenerators hf t)) (singleOpenCover hTopX)
      (fun _ ↦ 0) (fun _ ↦ le_preimage_top _ _)).comp
        (regularImmersionAmbientChainMap hf hTopX hTopY) =
      (regularImmersionComplementChainMap hf t hTopX hTopY).comp
        (pullbackChainMap (f := (basicOpenSup sY t).ι) (sY := sY) rfl
          (basicOpenCover sY hTopY t) (singleOpenCover hTopY)
          (fun _ ↦ 0) (fun _ ↦ le_preimage_top _ _)) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat m =>
    apply LinearMap.ext
    intro z
    funext p q h α
    change deRhamMap (secPullback (f := (basicOpenSup sX
        (regularImmersionPulledGenerators hf t)).ι) (sY := sX) rfl _) p
        (deRhamMap (secPullback hf _) p _) =
      deRhamMap (secPullback (regularImmersionComplementMap_over hf t) _) p
        (deRhamMap (secPullback (f := (basicOpenSup sY t).ι) (sY := sY) rfl _) p _)
    rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
    apply congrArg (fun φ ↦ deRhamMap φ p (z p q h (fun _ ↦ 0)))
    ext a
    change (f.appLE _ _ _ ≫
        (basicOpenSup sX (regularImmersionPulledGenerators hf t)).ι.appLE _ _ _).hom a =
      ((basicOpenSup sY t).ι.appLE _ _ _ ≫
        (regularImmersionComplementMap hf t).appLE _ _ _).hom a
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_eq_of_hom_eq (regularImmersionComplementMap_comp hf t).symm _ _ _ _ a

variable [X.IsSeparated] [Y.IsSeparated]
variable (hX : Nonempty (FinAffineCover X))
variable (hOffX : Nonempty
  (FinAffineCover (basicOpenSup sX (regularImmersionPulledGenerators hf t)).toScheme))
variable (hY : Nonempty (FinAffineCover Y))
variable (hOffY : Nonempty (FinAffineCover (basicOpenSup sY t).toScheme))

/-- Supported pullback computed using the canonical principal covers and complement morphism.
No flatness hypothesis is needed for the pullback of these logarithmic classes. -/
def localRegularImmersionPullback (n : ℤ) :
    H_dR_support (j := (basicOpenSup sY t).ι) (sX := sY) rfl hY hOffY n →ₗ[K]
      H_dR_support (j := (basicOpenSup sX (regularImmersionPulledGenerators hf t)).ι)
        (sX := sX) rfl hX hOffX n :=
  supportMapOfCovers rfl rfl hY hOffY hX hOffX
    (singleOpenCover hTopY) (basicOpenCover sY hTopY t)
    (singleOpenCover hTopX) (basicOpenCover sX hTopX (regularImmersionPulledGenerators hf t))
    (fun _ ↦ 0) (fun _ ↦ le_preimage_top _ _)
    (fun _ ↦ 0) (fun _ ↦ le_preimage_top _ _)
    (regularImmersionAmbientChainMap hf hTopX hTopY)
    (regularImmersionComplementChainMap hf t hTopX hTopY)
    (regularImmersionPullback_square hf t hTopX hTopY) n

variable [CharZero K]

/-- The normalized local supported class pulls back to that of the pulled generators.

This includes restriction to every principal affine open and arbitrary affine base change
over `K`; the classes have the same positive mapping-fiber normalization on both sides.
-/
theorem localRegularImmersionClass_pullback :
    localRegularImmersionPullback hf t hTopX hTopY hX hOffX hY hOffY (2 * (c + 1 : ℤ))
        (localRegularImmersionClass sY hTopY t hY hOffY) =
      localRegularImmersionClass sX hTopX (regularImmersionPulledGenerators hf t) hX hOffX := by
  exact ClosedCech.toSupportClass_map rfl rfl hY hOffY hX hOffX
    (singleOpenCover hTopY) (basicOpenCover sY hTopY t)
    (singleOpenCover hTopX) (basicOpenCover sX hTopX (regularImmersionPulledGenerators hf t))
    (fun _ ↦ 0) (fun _ ↦ le_preimage_top _ _)
    (fun _ ↦ 0) (fun _ ↦ le_preimage_top _ _)
    (regularImmersionAmbientChainMap hf hTopX hTopY)
    (regularImmersionComplementChainMap hf t hTopX hTopY)
    (regularImmersionPullback_square hf t hTopX hTopY)
    (localRegularImmersionCech sY hTopY t)
    (localRegularImmersionCech sX hTopX (regularImmersionPulledGenerators hf t))
    (closedLogarithmicCech_toTotalClass_pullback (regularImmersionComplementMap_over hf t)
      (basicOpenCover sX hTopX (regularImmersionPulledGenerators hf t)) (basicOpenCover sY hTopY t)
      id (regularImmersionComplementMap_cover hf t hTopX hTopY)
      (principalComplementGenerators sX (regularImmersionPulledGenerators hf t))
      (principalComplementGenerators sY t)
      (principalComplementGenerators_isUnit sX hTopX (regularImmersionPulledGenerators hf t))
      (principalComplementGenerators_isUnit sY hTopY t)
      (regularImmersionComplementMap_generators hf t) c le_rfl le_rfl)
    (by change ((c + 1 + c : ℕ) : ℤ) = _; push_cast; omega)

end LocalPullback

namespace KComplex

variable {K : Type u} [CommRing K]
variable {A B C D : KComplex.{u, v} K}

/-- The connecting homomorphism with its source indexed by `n`, rather than `n-1`. -/
def fibBoundary (f : KChainMap A B) (n : ℤ) : B.H n →ₗ[K] (fib f).H (n + 1) :=
  (fibConnecting f (n + 1)).comp
    (B.H_equiv (add_sub_cancel_right n 1).symm).toLinearMap

/-- Exactness at the source of the connecting homomorphism, with unshifted indices. -/
theorem fibBoundary_eq_zero_iff (f : KChainMap A B) (n : ℤ) (b : B.H n) :
    fibBoundary f n b = 0 ↔ ∃ a : A.H n, f.mapH n a = b := by
  let eA := A.H_equiv (add_sub_cancel_right n 1).symm
  let eB := B.H_equiv (add_sub_cancel_right n 1).symm
  constructor
  · intro hb
    obtain ⟨a, ha⟩ := (fib_exact_at_B f (n + 1) (eB b)).mp hb
    refine ⟨eA.symm a, eB.injective ?_⟩
    rw [← f.mapH_H_equiv, eA.apply_symm_apply]
    exact ha
  · rintro ⟨a, rfl⟩
    exact (fib_exact_at_B f (n + 1) _).mpr
      ⟨eA a, f.mapH_H_equiv (add_sub_cancel_right n 1).symm a⟩

/-- Naturality of the connecting homomorphism with unshifted indices. -/
theorem fibBoundary_natural (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f)
    (n : ℤ) (b : B.H n) :
    (fibMap g h hsq).mapH (n + 1) (fibBoundary f n b) =
      fibBoundary k n (h.mapH n b) := by
  have hc := LinearMap.congr_fun (fibMap_connecting g h hsq (n + 1))
    (B.H_equiv (add_sub_cancel_right n 1).symm b)
  exact hc.trans (congrArg (fibConnecting k (n + 1))
    (h.mapH_H_equiv (add_sub_cancel_right n 1).symm b))

/-- Injectivity of the two restriction maps in a homotopy-cartesian square, using only
vanishing of the preceding overlap cohomology group. -/
theorem eq_zero_of_fibMap_injective (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f)
    (n : ℤ) (hinj : Function.Injective ((fibMap g h hsq).mapH n))
    (hD : Subsingleton (D.H (n - 1))) (a : A.H n)
    (hf : f.mapH n a = 0) (hg : g.mapH n a = 0) : a = 0 := by
  obtain ⟨z, hz⟩ := (fib_exact_at_A f n a).mp hf
  have hp : (fibProj k).mapH n ((fibMap g h hsq).mapH n z) = 0 := by
    rw [fibMap_proj_mapH, hz, hg]
  obtain ⟨d, hd⟩ := (fib_exact_at_fib k n _).mp hp
  have hd0 : d = 0 := hD.elim _ _
  have hz0 : (fibMap g h hsq).mapH n z = 0 := by
    rw [← hd, hd0, map_zero]
  have hz' : z = 0 := hinj (hz0.trans (map_zero _).symm)
  rw [← hz, hz', map_zero]

/-- Mayer–Vietoris gluing for a homotopy-cartesian square of complexes.

The quasi-isomorphism on horizontal fibers supplies existence. Vanishing of
`H^(n-1)` on the overlap supplies uniqueness; no vanishing in degree `n` is assumed.
-/
theorem existsUnique_of_fibMap_isQuasiIso (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f)
    (hq : (fibMap g h hsq).IsQuasiIso) (n : ℤ)
    (hD : Subsingleton (D.H (n - 1))) (b : B.H n) (c : C.H n)
    (hbc : h.mapH n b = k.mapH n c) :
    ∃! a : A.H n, f.mapH n a = b ∧ g.mapH n a = c := by
  have hcomm (a : A.H n) : k.mapH n (g.mapH n a) = h.mapH n (f.mapH n a) := by
    simpa only [KChainMap.mapH_comp, LinearMap.comp_apply] using
      congrArg (fun φ ↦ φ.mapH n a) hsq
  have hob : fibBoundary f n b = 0 := by
    apply (hq (n + 1)).1
    rw [map_zero, fibBoundary_natural, hbc]
    exact (fibBoundary_eq_zero_iff k n _).mpr ⟨c, rfl⟩
  obtain ⟨a₀, ha₀⟩ := (fibBoundary_eq_zero_iff f n b).mp hob
  have hdiff : k.mapH n (c - g.mapH n a₀) = 0 := by
    rw [map_sub, hcomm, ha₀, hbc, sub_self]
  obtain ⟨z, hz⟩ := (fib_exact_at_A k n _).mp hdiff
  obtain ⟨w, hw⟩ := (hq n).2 z
  have hfw : f.mapH n ((fibProj f).mapH n w) = 0 :=
    (fib_exact_at_A f n _).mpr ⟨w, rfl⟩
  have hgw : g.mapH n ((fibProj f).mapH n w) = c - g.mapH n a₀ := by
    rw [← fibMap_proj_mapH g h hsq n w, hw, hz]
  let a := a₀ + (fibProj f).mapH n w
  have hfa : f.mapH n a = b := by simp only [a, map_add, ha₀, hfw, add_zero]
  have hga : g.mapH n a = c := by
    simp only [a, map_add, hgw]
    abel
  refine ⟨a, ⟨hfa, hga⟩, fun a' ha' ↦ ?_⟩
  apply sub_eq_zero.mp
  exact eq_zero_of_fibMap_injective f k g h hsq n (hq n).1 hD (a' - a)
    (by rw [map_sub, ha'.1, hfa, sub_self]) (by rw [map_sub, ha'.2, hga, sub_self])

lemma fib_objEq (f : KChainMap A B) {i j : ℤ} (hij : i = j)
    (x : (fib f).obj i) :
    (fib f).objEq hij x =
      (A.objEq hij x.1, B.objEq (congrArg (· - 1) hij) x.2) := by
  subst j
  rfl

lemma fib_dEq (f : KChainMap A B) {i j : ℤ} (hij : i + 1 = j)
    (x : (fib f).obj i) :
    (fib f).dEq hij x =
      (A.dEq hij x.1, B.objEq (show i = j - 1 by omega)
        (f.f i x.1 - B.dEq (sub_add_cancel i 1) x.2)) := by
  subst j
  rfl

lemma fib_fibMap_d (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f)
    (n : ℤ) (x : (fib (fibMap g h hsq)).obj n) :
    (fib (fibMap g h hsq)).d n x =
      ((A.d n x.1.1, B.objEq (add_sub_cancel_right n 1).symm
        (f.f n x.1.1 - B.dEq (sub_add_cancel n 1) x.1.2)),
       (C.objEq (add_sub_cancel_right n 1).symm
        (g.f n x.1.1 - C.dEq (sub_add_cancel n 1) x.2.1),
        D.objEq (congrArg (· - 1) (add_sub_cancel_right n 1).symm)
          (h.f (n - 1) x.1.2 -
            (k.f (n - 1) x.2.1 - D.dEq (sub_add_cancel (n - 1) 1) x.2.2)))) := by
  change ((fib f).d n x.1,
    (fib k).objEq (add_sub_cancel_right n 1).symm
      ((fibMap g h hsq).f n x.1 -
        (fib k).dEq (sub_add_cancel n 1) x.2)) = _
  rw [fib_objEq, fib_dEq]
  rfl

/-- Interchanging the two mapping-fiber directions negates the doubly shifted
coordinate. This is the sign required by the differential `d(a,b)=(da,f(a)-db)`. -/
def fibSwap (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f) :
    KChainMap (fib (fibMap g h hsq)) (fib (fibMap f k hsq.symm)) where
  f n :=
    { toFun := fun x ↦ ((x.1.1, x.2.1), (x.1.2, -x.2.2))
      map_add' := fun x y ↦
        Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl (neg_add _ _))
      map_smul' := fun a x ↦
        Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl (smul_neg a x.2.2).symm) }
  comm n := by
    refine LinearMap.ext fun x ↦ ?_
    change (fib (fibMap f k hsq.symm)).d n ((x.1.1, x.2.1), (x.1.2, -x.2.2)) =
      ((((fib (fibMap g h hsq)).d n x).1.1, ((fib (fibMap g h hsq)).d n x).2.1),
        (((fib (fibMap g h hsq)).d n x).1.2, -((fib (fibMap g h hsq)).d n x).2.2))
    erw [fib_fibMap_d, fib_fibMap_d]
    refine Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ?_)
    change D.objEq _ (k.f (n - 1) x.2.1 -
        (h.f (n - 1) x.1.2 - D.dEq (sub_add_cancel (n - 1) 1) (-x.2.2))) =
      -(D.objEq _ (h.f (n - 1) x.1.2 -
        (k.f (n - 1) x.2.1 - D.dEq (sub_add_cancel (n - 1) 1) x.2.2)))
    rw [map_neg (D.dEq (sub_add_cancel (n - 1) 1)),
      ← map_neg (D.objEq (congrArg (· - 1) (add_sub_cancel_right n 1).symm))]
    apply congrArg (D.objEq _)
    abel

/-- Interchanging the two fiber directions twice is the identity. -/
theorem fibSwap_fibSwap (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f)
    (n : ℤ) (x : (fib (fibMap g h hsq)).obj n) :
    (fibSwap g h f k hsq.symm).f n ((fibSwap f k g h hsq).f n x) = x := by
  change ((x.1.1, x.1.2), (x.2.1, - -x.2.2)) = x
  exact Prod.ext rfl (Prod.ext rfl (neg_neg _))

/-- Double-fiber interchange is a quasi-isomorphism, in fact a chain isomorphism. -/
theorem fibSwap_isQuasiIso (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f) :
    (fibSwap f k g h hsq).IsQuasiIso := by
  apply KChainMap.isQuasiIso_of_bijective
  intro n
  constructor
  · intro x y hxy
    simpa only [fibSwap_fibSwap] using
      congrArg ((fibSwap g h f k hsq.symm).f n) hxy
  · intro x
    exact ⟨(fibSwap g h f k hsq.symm).f n x, fibSwap_fibSwap g h f k hsq.symm n x⟩

end KComplex

/-! Commutative squares and passage from ordinary to supported descent. -/

/-- A strictly commuting square of cochain complexes, with horizontal maps `f,k`
and vertical maps `g,h`. -/
structure KChainSquare (K : Type u) [CommRing K] where
  A : KComplex.{u, v} K
  B : KComplex.{u, v} K
  C : KComplex.{u, v} K
  D : KComplex.{u, v} K
  f : KChainMap A B
  k : KChainMap C D
  g : KChainMap A C
  h : KChainMap B D
  comm : k.comp g = h.comp f

namespace KChainSquare

variable {K : Type u} [CommRing K]

/-- The comparison between the horizontal mapping fibers of a square. -/
def comparison (S : KChainSquare.{u, v} K) :
    KChainMap (KComplex.fib S.f) (KComplex.fib S.k) :=
  KComplex.fibMap S.g S.h S.comm

/-- A morphism between strictly commuting squares. -/
structure Map (S T : KChainSquare.{u, v} K) where
  a : KChainMap S.A T.A
  b : KChainMap S.B T.B
  c : KChainMap S.C T.C
  d : KChainMap S.D T.D
  comm_f : b.comp S.f = T.f.comp a
  comm_k : d.comp S.k = T.k.comp c
  comm_g : c.comp S.g = T.g.comp a
  comm_h : d.comp S.h = T.h.comp b

namespace Map

open KComplex

variable {S T : KChainSquare.{u, v} K}

/-- The square obtained by taking the fiber at each vertex. -/
def fiber (j : Map S T) : KChainSquare.{u, v} K where
  A := fib j.a
  B := fib j.b
  C := fib j.c
  D := fib j.d
  f := fibMap S.f T.f j.comm_f
  k := fibMap S.k T.k j.comm_k
  g := fibMap S.g T.g j.comm_g
  h := fibMap S.h T.h j.comm_h
  comm := by
    apply KChainMap.ext
    intro n
    refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_
    · exact LinearMap.congr_fun (congrArg (fun e ↦ e.f n) S.comm) x.1
    · exact LinearMap.congr_fun (congrArg (fun e ↦ e.f (n - 1)) T.comm) x.2

/-- The map on the top horizontal fibers. -/
def topFiberMap (j : Map S T) : KChainMap (fib S.f) (fib T.f) :=
  fibMap j.a j.b j.comm_f.symm

/-- The map on the bottom horizontal fibers. -/
def bottomFiberMap (j : Map S T) : KChainMap (fib S.k) (fib T.k) :=
  fibMap j.c j.d j.comm_k.symm

theorem comparison_comm (j : Map S T) :
    j.bottomFiberMap.comp S.comparison = T.comparison.comp j.topFiberMap := by
  apply KChainMap.ext
  intro n
  refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_
  · exact LinearMap.congr_fun (congrArg (fun e ↦ e.f n) j.comm_g) x.1
  · exact LinearMap.congr_fun (congrArg (fun e ↦ e.f (n - 1)) j.comm_h) x.2

/-- Interchange identifies the comparison for the square of fibers with the
fiber of the two comparison maps. -/
theorem fiber_comparison_swap (j : Map S T) :
    (fibSwap j.c j.d S.k T.k j.comm_k).comp j.fiber.comparison =
      (fibMap S.comparison T.comparison j.comparison_comm).comp
        (fibSwap j.a j.b S.f T.f j.comm_f) := by
  apply KChainMap.ext
  intro n
  refine LinearMap.ext fun x ↦ ?_
  exact Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl (map_neg (T.h.f (n - 1 - 1)) _).symm)

/-- Taking vertexwise fibers preserves a homotopy-cartesian square.

For supported cohomology the two inputs are ordinary Mayer–Vietoris for the
ambient space and its open complement. Thus supported descent follows from
ordinary excision without an additional exactness hypothesis.
-/
theorem fiber_comparison_isQuasiIso (j : Map S T)
    (hS : S.comparison.IsQuasiIso) (hT : T.comparison.IsQuasiIso) :
    j.fiber.comparison.IsQuasiIso := by
  have hq := (fibMap_isQuasiIso S.comparison T.comparison j.comparison_comm hS hT).comp
    (fibSwap_isQuasiIso j.a j.b S.f T.f j.comm_f)
  rw [← j.fiber_comparison_swap] at hq
  intro n
  have he := fibSwap_isQuasiIso j.c j.d S.k T.k j.comm_k n
  constructor
  · intro x y hxy
    apply (hq n).1
    erw [KChainMap.mapH_comp]
    exact congrArg ((fibSwap j.c j.d S.k T.k j.comm_k).mapH n) hxy
  · intro y
    obtain ⟨x, hx⟩ := (hq n).2 ((fibSwap j.c j.d S.k T.k j.comm_k).mapH n y)
    erw [KChainMap.mapH_comp] at hx
    exact ⟨x, he.1 hx⟩

/-- Two compatible supported classes have a unique lift when the preceding
overlap supported cohomology vanishes. -/
theorem existsUnique_fiber_class (j : Map S T)
    (hS : S.comparison.IsQuasiIso) (hT : T.comparison.IsQuasiIso)
    (n : ℤ) (hD : Subsingleton ((fib j.d).H (n - 1)))
    (b : (fib j.b).H n) (c : (fib j.c).H n)
    (hbc : j.fiber.h.mapH n b = j.fiber.k.mapH n c) :
    ∃! a : (fib j.a).H n, j.fiber.f.mapH n a = b ∧ j.fiber.g.mapH n a = c :=
  existsUnique_of_fibMap_isQuasiIso j.fiber.f j.fiber.k j.fiber.g j.fiber.h
    j.fiber.comm (j.fiber_comparison_isQuasiIso hS hT) n hD b c hbc

end Map

end KChainSquare

section ExcisionSquares

variable {K : Type u} [CommRing K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
variable {U V : X.Opens}

/-- The ordinary Čech–de Rham restriction square of a compatible cover quadruple. -/
def ExcisionCoverQuad.toChainSquare (Q : ExcisionCoverQuad U V) : KChainSquare.{u, u} K where
  A := cechDeRhamComplex sX Q.CovX
  B := cechDeRhamComplex (U.ι ≫ sX) Q.CovU
  C := cechDeRhamComplex (V.ι ≫ sX) Q.CovV
  D := cechDeRhamComplex ((U ⊓ V).ι ≫ sX) Q.CovUV
  f := pullbackChainMap (f := U.ι) (sY := sX) rfl Q.CovU Q.CovX Q.ρX Q.hρX
  k := pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovV Q.ρV Q.hρV
  g := pullbackChainMap (f := V.ι) (sY := sX) rfl Q.CovV Q.CovX Q.πV Q.hπV
  h := pullbackChainMap (f := X.homOfLE (inf_le_left : U ⊓ V ≤ U)) (sY := U.ι ≫ sX)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovU Q.πUV Q.hπUV
  comm := Q.comm_sq sX

/-- Ordinary excision supplies the homotopy-cartesian property of the restriction
square whenever the two opens cover the scheme. -/
theorem ExcisionCoverQuad.comparison_isQuasiIso [X.IsSeparated]
    (hUV : U ⊔ V = ⊤) (Q : ExcisionCoverQuad U V) :
    (Q.toChainSquare sX).comparison.IsQuasiIso :=
  Q.isQuasiIso_of_sup_eq_top sX hUV

end ExcisionSquares

section GeometricSquares

variable {K : Type u} [CommRing K]

/-- A commuting square of scheme morphisms induces a strictly commuting square
of Čech pullbacks when its cover-index maps commute. -/
theorem pullbackChainMap_square {A B C D : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    {sC : C ⟶ Spec (CommRingCat.of K)} {sD : D ⟶ Spec (CommRingCat.of K)}
    {f₁ : B ⟶ A} {f₂ : C ⟶ A} {g₁ : D ⟶ B} {g₂ : D ⟶ C}
    (hf₁ : f₁ ≫ sA = sB) (hf₂ : f₂ ≫ sA = sC)
    (hg₁ : g₁ ≫ sB = sD) (hg₂ : g₂ ≫ sC = sD)
    (hsq : g₁ ≫ f₁ = g₂ ≫ f₂)
    (CA : FinAffineCover A) (CB : FinAffineCover B)
    (CC : FinAffineCover C) (CD : FinAffineCover D)
    (r₁ : Fin CB.m → Fin CA.m) (hr₁ : ∀ i, CB.open_ i ≤ f₁ ⁻¹ᵁ CA.open_ (r₁ i))
    (r₂ : Fin CC.m → Fin CA.m) (hr₂ : ∀ i, CC.open_ i ≤ f₂ ⁻¹ᵁ CA.open_ (r₂ i))
    (q₁ : Fin CD.m → Fin CB.m) (hq₁ : ∀ i, CD.open_ i ≤ g₁ ⁻¹ᵁ CB.open_ (q₁ i))
    (q₂ : Fin CD.m → Fin CC.m) (hq₂ : ∀ i, CD.open_ i ≤ g₂ ⁻¹ᵁ CC.open_ (q₂ i))
    (hidx : r₁ ∘ q₁ = r₂ ∘ q₂) :
    (pullbackChainMap hg₁ CD CB q₁ hq₁).comp (pullbackChainMap hf₁ CB CA r₁ hr₁) =
      (pullbackChainMap hg₂ CD CC q₂ hq₂).comp (pullbackChainMap hf₂ CC CA r₂ hr₂) := by
  apply KChainMap.ext
  intro d
  cases d with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat deg =>
    refine LinearMap.ext fun c ↦ ?_
    funext p q h α
    change deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _) =
      deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _)
    rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
    have hα : (r₁ ∘ q₁) ∘ α = (r₂ ∘ q₂) ∘ α := congrArg (· ∘ α) hidx
    have haux : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin CA.m) (hγ : γ₁ = γ₂)
        (k₁ : CD.inter α ≤ g₁ ⁻¹ᵁ CB.inter (q₁ ∘ α))
        (k₂ : CB.inter (q₁ ∘ α) ≤ f₁ ⁻¹ᵁ CA.inter γ₁)
        (k₃ : CD.inter α ≤ g₂ ⁻¹ᵁ CC.inter (q₂ ∘ α))
        (k₄ : CC.inter (q₂ ∘ α) ≤ f₂ ⁻¹ᵁ CA.inter γ₂),
        deRhamMap ((secPullback hg₁ k₁).comp (secPullback hf₁ k₂)) p (c p q h γ₁) =
          deRhamMap ((secPullback hg₂ k₃).comp (secPullback hf₂ k₄)) p (c p q h γ₂) := by
      intro γ₁ γ₂ hγ k₁ k₂ k₃ k₄
      subst γ₂
      refine congrArg (fun φ ↦ deRhamMap φ p (c p q h γ₁)) ?_
      ext a
      change (f₁.appLE _ _ k₂ ≫ g₁.appLE _ _ k₁).hom a =
        (f₂.appLE _ _ k₄ ≫ g₂.appLE _ _ k₃).hom a
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact appLE_eq_of_hom_eq hsq _ _ _ _ a
    exact haux _ _ hα _ _ _ _

end GeometricSquares

section SupportedExcisionSquares

variable {K : Type u} [CommRing K]
variable {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
variable {U V : X.Opens} {U' V' : Y.Opens}

/-- Compatible geometric cover data for Mayer–Vietoris of a pair `Y → X`.

The fields describe scheme maps and cover indices only. The exactness and gluing
properties of the resulting supported cohomology are proved below. For a closed
support one takes `Y` to be the open complement, and `U',V'` to be the inverse
images of `U,V`.
-/
structure SupportExcisionCoverMap (QX : ExcisionCoverQuad U V) (QY : ExcisionCoverQuad U' V') where
  jX : Y ⟶ X
  jU : U'.toScheme ⟶ U.toScheme
  jV : V'.toScheme ⟶ V.toScheme
  jUV : (U' ⊓ V').toScheme ⟶ (U ⊓ V).toScheme
  overX : jX ≫ sX = sY
  overU : jU ≫ U.ι ≫ sX = U'.ι ≫ sY
  overV : jV ≫ V.ι ≫ sX = V'.ι ≫ sY
  overUV : jUV ≫ (U ⊓ V).ι ≫ sX = (U' ⊓ V').ι ≫ sY
  squareU : jU ≫ U.ι = U'.ι ≫ jX
  squareV : jV ≫ V.ι = V'.ι ≫ jX
  squareLeft : jUV ≫ X.homOfLE (inf_le_left : U ⊓ V ≤ U) =
    Y.homOfLE (inf_le_left : U' ⊓ V' ≤ U') ≫ jU
  squareRight : jUV ≫ X.homOfLE (inf_le_right : U ⊓ V ≤ V) =
    Y.homOfLE (inf_le_right : U' ⊓ V' ≤ V') ≫ jV
  rX : Fin QY.CovX.m → Fin QX.CovX.m
  rU : Fin QY.CovU.m → Fin QX.CovU.m
  rV : Fin QY.CovV.m → Fin QX.CovV.m
  rUV : Fin QY.CovUV.m → Fin QX.CovUV.m
  hrX : ∀ i, QY.CovX.open_ i ≤ jX ⁻¹ᵁ QX.CovX.open_ (rX i)
  hrU : ∀ i, QY.CovU.open_ i ≤ jU ⁻¹ᵁ QX.CovU.open_ (rU i)
  hrV : ∀ i, QY.CovV.open_ i ≤ jV ⁻¹ᵁ QX.CovV.open_ (rV i)
  hrUV : ∀ i, QY.CovUV.open_ i ≤ jUV ⁻¹ᵁ QX.CovUV.open_ (rUV i)
  indicesU : QX.ρX ∘ rU = rX ∘ QY.ρX
  indicesV : QX.πV ∘ rV = rX ∘ QY.πV
  indicesLeft : QX.πUV ∘ rUV = rU ∘ QY.πUV
  indicesRight : QX.ρV ∘ rUV = rV ∘ QY.ρV

namespace SupportExcisionCoverMap

variable {sX sY}
variable {QX : ExcisionCoverQuad U V} {QY : ExcisionCoverQuad U' V'}

/-- The morphism between the ambient and complement Čech restriction squares. -/
def chainMap (E : SupportExcisionCoverMap sX sY QX QY) :
    KChainSquare.Map (QX.toChainSquare sX) (QY.toChainSquare sY) where
  a := pullbackChainMap E.overX QY.CovX QX.CovX E.rX E.hrX
  b := pullbackChainMap E.overU QY.CovU QX.CovU E.rU E.hrU
  c := pullbackChainMap E.overV QY.CovV QX.CovV E.rV E.hrV
  d := pullbackChainMap E.overUV QY.CovUV QX.CovUV E.rUV E.hrUV
  comm_f := pullbackChainMap_square rfl E.overX E.overU rfl E.squareU
    QX.CovX QX.CovU QY.CovX QY.CovU QX.ρX QX.hρX E.rX E.hrX
    E.rU E.hrU QY.ρX QY.hρX E.indicesU
  comm_k := pullbackChainMap_square
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) E.overV E.overUV
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) E.squareRight
    QX.CovV QX.CovUV QY.CovV QY.CovUV QX.ρV QX.hρV E.rV E.hrV
    E.rUV E.hrUV QY.ρV QY.hρV E.indicesRight
  comm_g := pullbackChainMap_square rfl E.overX E.overV rfl E.squareV
    QX.CovX QX.CovV QY.CovX QY.CovV QX.πV QX.hπV E.rX E.hrX
    E.rV E.hrV QY.πV QY.hπV E.indicesV
  comm_h := pullbackChainMap_square
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) E.overU E.overUV
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) E.squareLeft
    QX.CovU QX.CovUV QY.CovU QY.CovUV QX.πUV QX.hπUV E.rU E.hrU
    E.rUV E.hrUV QY.πUV QY.hπUV E.indicesLeft

variable [X.IsSeparated] [Y.IsSeparated]

/-- The global supported cohomology of the pair in the cover diagram. -/
abbrev GlobalClass (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ) :=
  H_dR_support E.overX ⟨QX.CovX⟩ ⟨QY.CovX⟩ n

/-- Supported cohomology on the first open. -/
abbrev UClass (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ) :=
  H_dR_support E.overU ⟨QX.CovU⟩ ⟨QY.CovU⟩ n

/-- Supported cohomology on the second open. -/
abbrev VClass (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ) :=
  H_dR_support E.overV ⟨QX.CovV⟩ ⟨QY.CovV⟩ n

/-- Supported cohomology on the overlap. -/
abbrev OverlapClass (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ) :=
  H_dR_support E.overUV ⟨QX.CovUV⟩ ⟨QY.CovUV⟩ n

/-- Comparison of the global fiber presentation with cover-independent cohomology. -/
def globalEquiv (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ) :
    E.chainMap.fiber.A.H n ≃ₗ[K] E.GlobalClass n :=
  H_dR_support_equiv E.overX ⟨QX.CovX⟩ ⟨QY.CovX⟩ QX.CovX QY.CovX E.rX E.hrX n

/-- Comparison on the first open. -/
def uEquiv (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ) :
    E.chainMap.fiber.B.H n ≃ₗ[K] E.UClass n :=
  H_dR_support_equiv E.overU ⟨QX.CovU⟩ ⟨QY.CovU⟩ QX.CovU QY.CovU E.rU E.hrU n

/-- Comparison on the second open. -/
def vEquiv (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ) :
    E.chainMap.fiber.C.H n ≃ₗ[K] E.VClass n :=
  H_dR_support_equiv E.overV ⟨QX.CovV⟩ ⟨QY.CovV⟩ QX.CovV QY.CovV E.rV E.hrV n

/-- Comparison on the overlap. -/
def overlapEquiv (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ) :
    E.chainMap.fiber.D.H n ≃ₗ[K] E.OverlapClass n :=
  H_dR_support_equiv E.overUV ⟨QX.CovUV⟩ ⟨QY.CovUV⟩
    QX.CovUV QY.CovUV E.rUV E.hrUV n

/-- Supported restriction to the first open, using the specified compatible covers. -/
def restrictU (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ) :
    E.GlobalClass n →ₗ[K] E.UClass n :=
  (E.uEquiv n).toLinearMap.comp
    ((E.chainMap.fiber.f.mapH n).comp (E.globalEquiv n).symm.toLinearMap)

/-- Supported restriction to the second open. -/
def restrictV (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ) :
    E.GlobalClass n →ₗ[K] E.VClass n :=
  (E.vEquiv n).toLinearMap.comp
    ((E.chainMap.fiber.g.mapH n).comp (E.globalEquiv n).symm.toLinearMap)

/-- Supported restriction from the first open to the overlap. -/
def restrictUOverlap (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ) :
    E.UClass n →ₗ[K] E.OverlapClass n :=
  (E.overlapEquiv n).toLinearMap.comp
    ((E.chainMap.fiber.h.mapH n).comp (E.uEquiv n).symm.toLinearMap)

/-- Supported restriction from the second open to the overlap. -/
def restrictVOverlap (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ) :
    E.VClass n →ₗ[K] E.OverlapClass n :=
  (E.overlapEquiv n).toLinearMap.comp
    ((E.chainMap.fiber.k.mapH n).comp (E.vEquiv n).symm.toLinearMap)

/-- Mayer–Vietoris gluing in actual cover-independent supported cohomology.

The two covering hypotheses imply exactness by ordinary excision on both schemes.
Only the preceding supported cohomology of the overlap must vanish.
-/
theorem existsUnique_mayerVietorisSupportClass (E : SupportExcisionCoverMap sX sY QX QY)
    (hX : U ⊔ V = ⊤) (hY : U' ⊔ V' = ⊤)
    (n : ℤ) (hvan : Subsingleton (E.OverlapClass (n - 1)))
    (b : E.UClass n) (c : E.VClass n)
    (hbc : E.restrictUOverlap n b = E.restrictVOverlap n c) :
    ∃! a : E.GlobalClass n, E.restrictU n a = b ∧ E.restrictV n a = c := by
  have hD : Subsingleton (E.chainMap.fiber.D.H (n - 1)) :=
    ⟨fun x y ↦ (E.overlapEquiv (n - 1)).injective (hvan.elim _ _)⟩
  have hbc' : E.chainMap.fiber.h.mapH n ((E.uEquiv n).symm b) =
      E.chainMap.fiber.k.mapH n ((E.vEquiv n).symm c) :=
    (E.overlapEquiv n).injective hbc
  obtain ⟨a, ha, huniq⟩ := E.chainMap.existsUnique_fiber_class
    (QX.comparison_isQuasiIso sX hX) (QY.comparison_isQuasiIso sY hY)
    n hD ((E.uEquiv n).symm b) ((E.vEquiv n).symm c) hbc'
  refine ⟨E.globalEquiv n a, ?_, ?_⟩
  · constructor
    · change E.uEquiv n (E.chainMap.fiber.f.mapH n
        ((E.globalEquiv n).symm (E.globalEquiv n a))) = b
      erw [LinearEquiv.symm_apply_apply, ha.1, LinearEquiv.apply_symm_apply]
    · change E.vEquiv n (E.chainMap.fiber.g.mapH n
        ((E.globalEquiv n).symm (E.globalEquiv n a))) = c
      erw [LinearEquiv.symm_apply_apply, ha.2, LinearEquiv.apply_symm_apply]
  · intro a' ha'
    apply (E.globalEquiv n).symm.injective
    erw [LinearEquiv.symm_apply_apply]
    apply huniq
    constructor
    · apply (E.uEquiv n).injective
      rw [LinearEquiv.apply_symm_apply]
      exact ha'.1
    · apply (E.vEquiv n).injective
      rw [LinearEquiv.apply_symm_apply]
      exact ha'.2

/-- Supported restrictions agree after restricting further to the overlap. -/
theorem restrict_overlap (E : SupportExcisionCoverMap sX sY QX QY) (n : ℤ)
    (a : E.GlobalClass n) :
    E.restrictUOverlap n (E.restrictU n a) =
      E.restrictVOverlap n (E.restrictV n a) := by
  change E.overlapEquiv n (E.chainMap.fiber.h.mapH n
      ((E.uEquiv n).symm (E.uEquiv n
        (E.chainMap.fiber.f.mapH n ((E.globalEquiv n).symm a))))) =
    E.overlapEquiv n (E.chainMap.fiber.k.mapH n
      ((E.vEquiv n).symm (E.vEquiv n
        (E.chainMap.fiber.g.mapH n ((E.globalEquiv n).symm a)))))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  apply congrArg (E.overlapEquiv n)
  have h := congrArg (fun f ↦ f.mapH n) E.chainMap.fiber.comm
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at h
  exact (LinearMap.congr_fun h ((E.globalEquiv n).symm a)).symm

/-- Equality of supported classes can be checked on the two opens, provided
the preceding overlap group vanishes. -/
theorem eq_of_restrict_eq (E : SupportExcisionCoverMap sX sY QX QY)
    (hX : U ⊔ V = ⊤) (hY : U' ⊔ V' = ⊤)
    (n : ℤ) (hvan : Subsingleton (E.OverlapClass (n - 1)))
    {a b : E.GlobalClass n}
    (hU : E.restrictU n a = E.restrictU n b)
    (hV : E.restrictV n a = E.restrictV n b) : a = b := by
  obtain ⟨z, _, hz⟩ := E.existsUnique_mayerVietorisSupportClass hX hY n hvan
    (E.restrictU n b) (E.restrictV n b) (E.restrict_overlap n b)
  exact (hz a ⟨hU, hV⟩).trans (hz b ⟨rfl, rfl⟩).symm

section ChosenPairClass

variable (E : SupportExcisionCoverMap sX sY QX QY)
variable (hX : U ⊔ V = ⊤) (hY : U' ⊔ V' = ⊤)
variable (n : ℤ) (hvan : Subsingleton (E.OverlapClass (n - 1)))
variable (b : E.UClass n) (c : E.VClass n)
variable (hbc : E.restrictUOverlap n b = E.restrictVOverlap n c)

/-- The unique supported class glued from a compatible pair. -/
def gluedPairClass : E.GlobalClass n :=
  (E.existsUnique_mayerVietorisSupportClass hX hY n hvan b c hbc).choose

theorem gluedPairClass_restrictU :
    E.restrictU n (E.gluedPairClass hX hY n hvan b c hbc) = b :=
  (E.existsUnique_mayerVietorisSupportClass hX hY n hvan b c hbc).choose_spec.1.1

theorem gluedPairClass_restrictV :
    E.restrictV n (E.gluedPairClass hX hY n hvan b c hbc) = c :=
  (E.existsUnique_mayerVietorisSupportClass hX hY n hvan b c hbc).choose_spec.1.2

/-- The ambient de Rham class of the class glued from two supported classes. -/
def gluedPairClass_to_H_dR : H_dR sX ⟨QX.CovX⟩ n :=
  H_dR_support_to_H_dR E.overX ⟨QX.CovX⟩ ⟨QY.CovX⟩ n
    (E.gluedPairClass hX hY n hvan b c hbc)

/-- The glued ambient class vanishes on the complement. -/
theorem pullback_gluedPairClass_to_H_dR :
    H_dR_pullback E.overX ⟨QY.CovX⟩ ⟨QX.CovX⟩ n
      (E.gluedPairClass_to_H_dR hX hY n hvan b c hbc) = 0 :=
  H_dR_pullback_support_to_H_dR E.overX ⟨QX.CovX⟩ ⟨QY.CovX⟩ n
    (E.gluedPairClass hX hY n hvan b c hbc)

end ChosenPairClass

end SupportExcisionCoverMap

end SupportedExcisionSquares

section ConnectingCoverTransport

variable {K : Type u} [CommRing K]

/-- Naturality of connecting classes through a common refinement of two fibers. -/
theorem KComplex.fibCommonRefinement_connecting
    {A₁ B₁ A₂ B₂ A₃ B₃ : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {f₂ : KChainMap A₂ B₂} {f₃ : KChainMap A₃ B₃}
    (g₁ : KChainMap A₁ A₃) (h₁ : KChainMap B₁ B₃)
    (g₂ : KChainMap A₂ A₃) (h₂ : KChainMap B₂ B₃)
    (hs₁ : f₃.comp g₁ = h₁.comp f₁) (hs₂ : f₃.comp g₂ = h₂.comp f₂)
    (q₁ : (KComplex.fibMap g₁ h₁ hs₁).IsQuasiIso)
    (q₂ : (KComplex.fibMap g₂ h₂ hs₂).IsQuasiIso)
    (n : ℤ) (b₁ : B₁.H (n - 1)) (b₂ : B₂.H (n - 1))
    (hb : h₁.mapH (n - 1) b₁ = h₂.mapH (n - 1) b₂) :
    ((q₁.equiv n).trans (q₂.equiv n).symm) (KComplex.fibConnecting f₁ n b₁) =
      KComplex.fibConnecting f₂ n b₂ := by
  apply (q₂.equiv n).injective
  change q₂.equiv n ((q₂.equiv n).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  change (KComplex.fibMap g₁ h₁ hs₁).mapH n (KComplex.fibConnecting f₁ n b₁) =
    (KComplex.fibMap g₂ h₂ hs₂).mapH n (KComplex.fibConnecting f₂ n b₂)
  exact (LinearMap.congr_fun (KComplex.fibMap_connecting g₁ h₁ hs₁ n) b₁).trans
    ((congrArg (KComplex.fibConnecting f₃ n) hb).trans
      (LinearMap.congr_fun (KComplex.fibMap_connecting g₂ h₂ hs₂ n) b₂).symm)

/-- The canonical support-cover isomorphism preserves the positive connecting
class and uses the ordinary canonical cover transport on its source. -/
theorem supportCoverIso_connecting {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CX₁ CX₂ : FinAffineCover X) (CU₁ CU₂ : FinAffineCover U)
    (ρ₁ : Fin CU₁.m → Fin CX₁.m) (hρ₁ : ∀ i, CU₁.open_ i ≤ j ⁻¹ᵁ CX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CU₂.m → Fin CX₂.m) (hρ₂ : ∀ i, CU₂.open_ i ≤ j ⁻¹ᵁ CX₂.open_ (ρ₂ i))
    (n : ℤ) (b : (cechDeRhamComplex sU CU₁).H (n - 1)) :
    supportCoverIso hj CX₁ CX₂ CU₁ CU₂ ρ₁ hρ₁ ρ₂ hρ₂ n
        (KComplex.fibConnecting (pullbackChainMap hj CU₁ CX₁ ρ₁ hρ₁) n b) =
      KComplex.fibConnecting (pullbackChainMap hj CU₂ CX₂ ρ₂ hρ₂) n
        (coverIso sU CU₁ CU₂ (n - 1) b) := by
  unfold supportCoverIso
  apply KComplex.fibCommonRefinement_connecting
  rw [refinementMap_mapH_eq_coverIso, refinementMap_mapH_eq_coverIso]
  exact (LinearEquiv.congr_fun
    (coverIso_trans sU CU₁ CU₂ (CU₁.interCover CU₂) (n - 1)) b).symm

/-- The positive connecting homomorphism on cover-independent de Rham cohomology. -/
def H_dR_support_connecting {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) :
    H_dR sU hU (n - 1) →ₗ[K] H_dR_support hj hX hU n :=
  let CX := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CX
  (KComplex.fibConnecting
    (pullbackChainMap hj hex.choose CX hex.choose_spec.choose hex.choose_spec.choose_spec) n).comp
      (coverIso sU (Classical.choice hU) hex.choose (n - 1)).toLinearMap

/-- A connecting class computed on any compatible cover pair represents the
canonical connecting class, without an additional sign. -/
theorem H_dR_support_connecting_equiv {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (CX : FinAffineCover X) (CU : FinAffineCover U)
    (ρ : Fin CU.m → Fin CX.m) (hρ : ∀ i, CU.open_ i ≤ j ⁻¹ᵁ CX.open_ (ρ i))
    (n : ℤ) (b : (cechDeRhamComplex sU CU).H (n - 1)) :
    H_dR_support_equiv hj hX hU CX CU ρ hρ n
        (KComplex.fibConnecting (pullbackChainMap hj CU CX ρ hρ) n b) =
      H_dR_support_connecting hj hX hU n (H_dR_equiv sU hU CU (n - 1) b) := by
  let CX₀ := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CX₀
  change supportCoverIso hj CX CX₀ CU hex.choose ρ hρ
    hex.choose_spec.choose hex.choose_spec.choose_spec n _ = _
  rw [supportCoverIso_connecting]
  change KComplex.fibConnecting _ n (coverIso sU CU hex.choose (n - 1) b) =
    KComplex.fibConnecting _ n
      (coverIso sU (Classical.choice hU) hex.choose (n - 1)
        (coverIso sU CU (Classical.choice hU) (n - 1) b))
  exact congrArg (KComplex.fibConnecting _ n)
    (LinearEquiv.congr_fun
      (coverIso_trans sU CU (Classical.choice hU) hex.choose (n - 1)) b).symm

end ConnectingCoverTransport

section LogarithmicReindexing

variable {K : Type u} [Field K] [CharZero K]
variable {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}

omit [CharZero K] in
lemma coverIso_H_equiv (s : Y ⟶ Spec (CommRingCat.of K)) (U V : FinAffineCover Y)
    {m n : ℤ} (hmn : m = n) (b : (cechDeRhamComplex s U).H m) :
    coverIso s U V n ((cechDeRhamComplex s U).H_equiv hmn b) =
      (cechDeRhamComplex s V).H_equiv hmn (coverIso s U V m b) := by
  subst n
  rfl

/-- Reindexing the logarithmic cochain induces the canonical cover transport.
In particular a permutation of the generators and of the cover indices has no
residual sign: both orders are already recorded in the alternating cochain.
-/
theorem closedLogarithmicCech_coverIso (U V : FinAffineCover Y)
    (r : Fin U.m → Fin V.m) (hr : ∀ i, U.open_ i ≤ V.open_ (r i))
    (t : Fin V.m → Sec sY ⊤)
    (htV : ∀ i, IsUnit (secRes sY (show V.open_ i ≤ ⊤ from le_top) (t i)))
    (htU : ∀ i, IsUnit (secRes sY (show U.open_ i ≤ ⊤ from le_top) (t (r i))))
    (q : ℕ) (hU : U.m ≤ q + 1) (hV : V.m ≤ q + 1) :
    coverIso sY V U (Int.ofNat (q + 1 + q))
        (closedLogarithmicCech sY V t htV q hV).toTotalClass =
      (closedLogarithmicCech sY U (t ∘ r) htU q hU).toTotalClass := by
  have ht : ∀ i, (t ∘ r) i =
      secPullback (f := 𝟙 Y) (Category.id_comp sY) (le_preimage_top (𝟙 Y) ⊤) (t (r i)) := by
    intro i
    change t (r i) = (Scheme.Hom.appLE (𝟙 Y) ⊤ ⊤ _).hom (t (r i))
    simp only [Scheme.Hom.appLE]
    change t (r i) = (𝟙 _ ≫ Y.presheaf.map (𝟙 _)).hom (t (r i))
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have hp := closedLogarithmicCech_toTotalClass_pullback (Category.id_comp sY)
    U V r (fun i ↦ hr i) (t ∘ r) t htU htV ht q hU hV
  change (refinementMap sY V U r hr).mapH _ _ = _ at hp
  rw [refinementMap_mapH_eq_coverIso] at hp
  exact hp

/-- Reindexing invariance in cover-independent supported cohomology, including
permutations of a principal-open cover. -/
theorem closedLogarithmicCech_support_reindex {j : Y ⟶ X} (hj : j ≫ sX = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (CX₁ CX₂ : FinAffineCover X) (U V : FinAffineCover Y)
    (ρ₁ : Fin V.m → Fin CX₁.m) (hρ₁ : ∀ i, V.open_ i ≤ j ⁻¹ᵁ CX₁.open_ (ρ₁ i))
    (ρ₂ : Fin U.m → Fin CX₂.m) (hρ₂ : ∀ i, U.open_ i ≤ j ⁻¹ᵁ CX₂.open_ (ρ₂ i))
    (r : Fin U.m → Fin V.m) (hr : ∀ i, U.open_ i ≤ V.open_ (r i))
    (t : Fin V.m → Sec sY ⊤)
    (htV : ∀ i, IsUnit (secRes sY (show V.open_ i ≤ ⊤ from le_top) (t i)))
    (htU : ∀ i, IsUnit (secRes sY (show U.open_ i ≤ ⊤ from le_top) (t (r i))))
    (q : ℕ) (hU : U.m ≤ q + 1) (hV : V.m ≤ q + 1)
    {n : ℤ} (hn : Int.ofNat (q + 1 + q) = n - 1) :
    (closedLogarithmicCech sY V t htV q hV).toSupportClass
        hj hX hY CX₁ V ρ₁ hρ₁ hn =
      (closedLogarithmicCech sY U (t ∘ r) htU q hU).toSupportClass
        hj hX hY CX₂ U ρ₂ hρ₂ hn := by
  unfold ClosedCech.toSupportClass
  rw [H_dR_support_connecting_equiv, H_dR_support_connecting_equiv]
  apply congrArg (H_dR_support_connecting hj hX hY n)
  have hθ := closedLogarithmicCech_coverIso U V r hr t htV htU q hU hV
  have hc := LinearEquiv.congr_fun (coverIso_trans sY V U (Classical.choice hY) (n - 1))
    ((cechDeRhamComplex sY V).H_equiv hn
      (closedLogarithmicCech sY V t htV q hV).toTotalClass)
  change coverIso sY V (Classical.choice hY) (n - 1) _ =
    coverIso sY U (Classical.choice hY) (n - 1) _
  rw [← hc]
  apply congrArg (coverIso sY U (Classical.choice hY) (n - 1))
  exact (coverIso_H_equiv sY V U hn _).trans
    (congrArg ((cechDeRhamComplex sY U).H_equiv hn) hθ)

end LogarithmicReindexing

/-! Explicit logarithmic coboundaries for changes of generators. -/

section DiagonalLogarithms

variable {K : Type u} [CommRing K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- The logarithmic differential of a product of units is the sum of their
logarithmic differentials. -/
theorem regularImmersionDLog_mul (a b : Aˣ) :
    regularImmersionDLog (K := K) (a * b) =
      regularImmersionDLog (K := K) a + regularImmersionDLog (K := K) b := by
  simp only [regularImmersionDLog, Units.val_mul, Derivation.leibniz,
    mul_inv_rev, smul_add, smul_smul]
  have ha : (↑b⁻¹ : A) * ↑a⁻¹ * ↑a = (↑b⁻¹ : A) := by
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hb : (↑b⁻¹ : A) * ↑a⁻¹ * ↑b = (↑a⁻¹ : A) := by
    rw [mul_right_comm, Units.inv_mul, one_mul]
  rw [ha, hb, add_comm]

/-- A logarithmic form with a distinguished first factor. -/
def regularImmersionMixedTheta {q : ℕ} (a : Aˣ) (t : Fin q → Aˣ) :
    deRhamModule K A (q + 1) :=
  regularImmersionTheta (K := K) (Fin.cons a t)

theorem regularImmersionMixedTheta_val {q : ℕ} (a : Aˣ) (t : Fin q → Aˣ) :
    (regularImmersionMixedTheta (K := K) a t).val =
      ExteriorAlgebra.ι A (regularImmersionDLog (K := K) a) *
        ExteriorAlgebra.ιMulti A q (fun i ↦ regularImmersionDLog (K := K) (t i)) :=
  ExteriorAlgebra.ιMulti_succ_apply _

theorem regularImmersionMixedTheta_closed {q : ℕ} (a : Aˣ) (t : Fin q → Aˣ) :
    deRhamDiff K A (q + 1) (regularImmersionMixedTheta (K := K) a t) = 0 :=
  regularImmersionTheta_closed (Fin.cons a t)

theorem regularImmersionMixedTheta_perm {q : ℕ} (a : Aˣ) (t : Fin q → Aˣ)
    (σ : Equiv.Perm (Fin q)) :
    regularImmersionMixedTheta (K := K) a (t ∘ σ) =
      (Equiv.Perm.sign σ : ℤ) • regularImmersionMixedTheta (K := K) a t := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower, regularImmersionMixedTheta_val, regularImmersionMixedTheta_val]
  have h := (ExteriorAlgebra.ιMulti A q).map_perm
    (fun i ↦ regularImmersionDLog (K := K) (t i)) σ
  exact (congrArg (ExteriorAlgebra.ι A (regularImmersionDLog (K := K) a) * ·) h).trans
    (mul_smul_comm _ _ _)

theorem regularImmersionMixedTheta_map {B : Type v} [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) {q : ℕ} (a : Aˣ) (t : Fin q → Aˣ) :
    deRhamMap f (q + 1) (regularImmersionMixedTheta (K := K) a t) =
      regularImmersionMixedTheta (K := K) (Units.map f.toMonoidHom a)
        (fun i ↦ Units.map f.toMonoidHom (t i)) := by
  unfold regularImmersionMixedTheta
  rw [regularImmersionTheta_map]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

theorem regularImmersionMixedTheta_eq_zero_of_eq {q : ℕ} (a : Aˣ) (t : Fin q → Aˣ)
    {i j : Fin q} (ht : t i = t j) (hij : i ≠ j) :
    regularImmersionMixedTheta (K := K) a t = 0 :=
  regularImmersionTheta_eq_zero_of_eq (Fin.cons a t) (i := i.succ) (j := j.succ)
    ht (fun h ↦ hij (Fin.succ_injective _ h))

/-- Scaling the first generator adds the mixed wedge with the scaling unit. -/
theorem regularImmersionMixedTheta_mul {q : ℕ} (a b : Aˣ) (t : Fin q → Aˣ) :
    regularImmersionMixedTheta (K := K) (a * b) t =
      regularImmersionMixedTheta (K := K) a t + regularImmersionMixedTheta (K := K) b t := by
  apply Subtype.ext
  change (regularImmersionMixedTheta (K := K) (a * b) t).val =
    (regularImmersionMixedTheta (K := K) a t).val + (regularImmersionMixedTheta (K := K) b t).val
  rw [regularImmersionMixedTheta_val, regularImmersionMixedTheta_val,
    regularImmersionMixedTheta_val, regularImmersionDLog_mul, map_add, add_mul]

end DiagonalLogarithms

section AlternatingTopCech

variable {K : Type u} [Field K] [CharZero K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

omit [CharZero K] in
/-- On a cover with exactly `q+1` charts an alternating degree-`q` cochain is
determined by its value on the full ordered overlap. -/
theorem IsAltCech.ext_top {p q : ℕ} (V : Fin (q + 1) → X.Opens)
    {a b : cechObj sX V p q} (ha : IsAltCech sX V a) (hb : IsAltCech sX V b)
    (hab : a id = b id) : a = b := by
  funext α
  by_cases hα : Function.Injective α
  · let σ : Equiv.Perm (Fin (q + 1)) := Equiv.ofBijective α
      ⟨hα, Finite.surjective_of_injective hα⟩
    change a (id ∘ σ) = b (id ∘ σ)
    rw [ha.2 id σ, hb.2 id σ, hab]
  · rw [ha.1 α hα, hb.1 α hα]

theorem IsAltCech.cechDiff (V : FinAffineCover X) {p q : ℕ}
    {a : cechObj sX V.open_ p q} (ha : IsAltCech sX V.open_ a) :
    IsAltCech sX V.open_ (cechDiff sX V.open_ p q a) :=
  ((cechAltBicomplex sX V).dV p q ⟨a, ha⟩).2

omit [CharZero K] in
/-- The full-overlap criterion with an arbitrary enumeration of the charts. -/
theorem IsAltCech.ext_of_equiv {m p q : ℕ} (V : Fin m → X.Opens)
    (e : Fin (q + 1) ≃ Fin m) {a b : cechObj sX V p q}
    (ha : IsAltCech sX V a) (hb : IsAltCech sX V b) (hab : a e = b e) : a = b := by
  funext α
  by_cases hα : Function.Injective α
  · have hi : Function.Injective (e.symm ∘ α) := e.symm.injective.comp hα
    let σ : Equiv.Perm (Fin (q + 1)) := Equiv.ofBijective (e.symm ∘ α)
      ⟨hi, Finite.surjective_of_injective hi⟩
    have he : e ∘ σ = α := funext fun i ↦ e.apply_symm_apply (α i)
    rw [← he, ha.2 e σ, hb.2 e σ, hab]
  · rw [ha.1 α hα, hb.1 α hα]

end AlternatingTopCech

section ScalingPrimitive

variable {K : Type u} [Field K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
variable (V : FinAffineCover X) (t : Fin V.m → Sec sX ⊤)
variable (ht : ∀ i, IsUnit (secRes sX (show V.open_ i ≤ ⊤ from le_top) (t i)))

/-- Restriction of a global unit to a Čech intersection (or any other open). -/
def logarithmicGlobalUnit (u : (Sec sX ⊤)ˣ) (W : X.Opens) : (Sec sX W)ˣ :=
  Units.map (secRes sX (show W ≤ ⊤ from le_top)).toMonoidHom u

theorem logarithmicGlobalUnit_restrict (u : (Sec sX ⊤)ˣ) {W W' : X.Opens} (h : W' ≤ W) :
    Units.map (secRes sX h).toMonoidHom (logarithmicGlobalUnit sX u W) =
      logarithmicGlobalUnit sX u W' := by
  apply Units.ext
  exact AlgHom.congr_fun (secRes_comp sX h le_top) u.val

theorem logarithmicCechUnit_restrict {q r : ℕ}
    (α : Fin (q + 1) → Fin V.m) (β : Fin (r + 1) → Fin V.m) (h : V.inter β ≤ V.inter α)
    (i : Fin (q + 1)) (j : Fin (r + 1)) (hij : α i = β j) :
    Units.map (secRes sX h).toMonoidHom (logarithmicCechUnit sX V t ht α i) =
      logarithmicCechUnit sX V t ht β j := by
  apply Units.ext
  change secRes sX h (logarithmicCechUnit sX V t ht α i : Sec sX (V.inter α)) = _
  rw [logarithmicCechUnit_val, logarithmicCechUnit_val]
  exact (AlgHom.congr_fun (secRes_comp sX h le_top) _).trans (congrArg _ (congrArg t hij))

/-- A mixed logarithmic cochain with a global unit in its first wedge factor. -/
def logarithmicMixedCech (u : (Sec sX ⊤)ˣ) (q : ℕ) : cechObj sX V.open_ (q + 2) q :=
  fun α ↦ regularImmersionMixedTheta (logarithmicGlobalUnit sX u (V.inter α))
    (logarithmicCechUnit sX V t ht α)

theorem logarithmicMixedCech_isAlt (u : (Sec sX ⊤)ˣ) (q : ℕ) :
    IsAltCech sX V.open_ (logarithmicMixedCech sX V t ht u q) := by
  constructor
  · intro α hα
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hα
    apply regularImmersionMixedTheta_eq_zero_of_eq _ _ (i := i) (j := j) _ hne
    apply Units.ext
    simp only [logarithmicCechUnit_val, hij]
  · intro α σ
    change regularImmersionMixedTheta _ _ =
      (Equiv.Perm.sign σ : ℤ) • deRhamMap (secRes sX _) (q + 2)
        (regularImmersionMixedTheta _ _)
    rw [regularImmersionMixedTheta_map, logarithmicGlobalUnit_restrict]
    have hu : logarithmicCechUnit sX V t ht (α ∘ σ) =
        (fun i ↦ Units.map (secRes sX
          (le_of_eq (opensInter_comp_perm V.open_ α σ))).toMonoidHom
            (logarithmicCechUnit sX V t ht α i)) ∘ σ := by
      funext i
      exact (logarithmicCechUnit_restrict sX V t ht α (α ∘ σ) _ (σ i) i rfl).symm
    rw [hu, regularImmersionMixedTheta_perm]

theorem logarithmicMixedCech_closed (u : (Sec sX ⊤)ˣ) (q : ℕ) :
    cechDeRhamDH sX V (q + 2) q (logarithmicMixedCech sX V t ht u q) = 0 :=
  funext fun _α ↦ regularImmersionMixedTheta_closed _ _

/-- The face primitive for scaling generator `i`: it is zero on tuples containing
`i`, and otherwise is `d log u` wedged with the remaining logarithmic factors. -/
def logarithmicScalingPrimitive (u : (Sec sX ⊤)ˣ) (i : Fin V.m) (q : ℕ) :
    cechObj sX V.open_ (q + 2) q := by
  classical
  exact fun α ↦ if ∀ k, α k ≠ i then logarithmicMixedCech sX V t ht u q α else 0

theorem logarithmicScalingPrimitive_isAlt (u : (Sec sX ⊤)ˣ) (i : Fin V.m) (q : ℕ) :
    IsAltCech sX V.open_ (logarithmicScalingPrimitive sX V t ht u i q) := by
  classical
  have hm := logarithmicMixedCech_isAlt sX V t ht u q
  constructor
  · intro α hα
    change (if ∀ k, α k ≠ i then logarithmicMixedCech sX V t ht u q α else 0) = 0
    split_ifs
    · exact hm.1 α hα
    · rfl
  · intro α σ
    have hiff : (∀ k, (α ∘ σ) k ≠ i) ↔ ∀ k, α k ≠ i := by
      constructor
      · intro h k
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm k)
      · intro h k
        exact h (σ k)
    change (if ∀ k, (α ∘ σ) k ≠ i then logarithmicMixedCech sX V t ht u q (α ∘ σ) else 0) =
      (Equiv.Perm.sign σ : ℤ) • deRhamSecRes sX _ (q + 2)
        (if ∀ k, α k ≠ i then logarithmicMixedCech sX V t ht u q α else 0)
    by_cases h : ∀ k, α k ≠ i
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
      exact hm.2 α σ
    · rw [ite_eq_right h, ite_eq_right (hiff.not.mpr h), map_zero, smul_zero]

theorem logarithmicScalingPrimitive_closed (u : (Sec sX ⊤)ˣ) (i : Fin V.m) (q : ℕ) :
    cechDeRhamDH sX V (q + 2) q (logarithmicScalingPrimitive sX V t ht u i q) = 0 := by
  classical
  funext α
  change deRhamDiff K (Sec sX (V.inter α)) (q + 2)
    (if ∀ k, α k ≠ i then logarithmicMixedCech sX V t ht u q α else 0) = 0
  split_ifs
  · exact regularImmersionMixedTheta_closed _ _
  · exact map_zero _

/-- On the full ordered overlap only the face omitting the scaled generator
contributes to the Čech boundary. -/
theorem logarithmicScalingPrimitive_boundary_full (u : (Sec sX ⊤)ˣ) (q : ℕ)
    (e : Fin (q + 2) ≃ Fin V.m) :
    cechDiff sX V.open_ (q + 2) q
        (logarithmicScalingPrimitive sX V t ht u (e 0) q) e =
      regularImmersionMixedTheta (logarithmicGlobalUnit sX u (V.inter e))
        (fun i ↦ logarithmicCechUnit sX V t ht e i.succ) := by
  classical
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    deRhamSecRes sX (opensInter_le_face V.open_ e k) (q + 2)
      (logarithmicScalingPrimitive sX V t ht u (e 0) q (e ∘ k.succAbove))) = _
  rw [Finset.sum_eq_single (0 : Fin (q + 2))]
  · simp only [Fin.val_zero, pow_zero, one_smul]
    have hf : ∀ k, (e ∘ (0 : Fin (q + 2)).succAbove) k ≠ e 0 :=
      fun k h ↦ Fin.succ_ne_zero k (e.injective h)
    rw [logarithmicScalingPrimitive, ite_eq_left hf]
    change deRhamMap (secRes sX _) (q + 2)
      (regularImmersionMixedTheta _ _) = _
    rw [regularImmersionMixedTheta_map, logarithmicGlobalUnit_restrict]
    congr 1
    funext i
    exact logarithmicCechUnit_restrict sX V t ht (e ∘ (0 : Fin (q + 2)).succAbove)
      e _ i i.succ rfl
  · intro k _ hk
    have hf : ¬ ∀ l, (e ∘ k.succAbove) l ≠ e 0 := by
      intro h
      exact h 0 (congrArg e (Fin.succAbove_ne_zero_zero hk))
    rw [logarithmicScalingPrimitive, ite_eq_right hf, map_zero, smul_zero]
  · intro h
    exact (h (Finset.mem_univ 0)).elim

/-- Multiply one regular generator by a global unit. -/
def logarithmicScaledGenerators (u : (Sec sX ⊤)ˣ) (i : Fin V.m) : Fin V.m → Sec sX ⊤ :=
  Function.update t i ((u : Sec sX ⊤) * t i)

include ht in
theorem logarithmicScaledGenerators_isUnit (u : (Sec sX ⊤)ˣ) (i : Fin V.m) :
    ∀ k, IsUnit (secRes sX (show V.open_ k ≤ ⊤ from le_top)
      (logarithmicScaledGenerators sX V t u i k)) := by
  intro k
  by_cases hk : k = i
  · subst k
    change IsUnit (secRes sX _ (Function.update t i ((u : Sec sX ⊤) * t i) i))
    rw [Function.update_self, map_mul]
    exact ((logarithmicGlobalUnit sX u (V.open_ i)).isUnit).mul (ht i)
  · simpa only [logarithmicScaledGenerators, Function.update_of_ne hk] using ht k

/-- The difference of the scaled and unscaled top components is the mixed wedge. -/
theorem logarithmicScaledGenerators_difference_full (u : (Sec sX ⊤)ˣ) (q : ℕ)
    (e : Fin (q + 2) ≃ Fin V.m) :
    logarithmicCech sX V (logarithmicScaledGenerators sX V t u (e 0))
        (logarithmicScaledGenerators_isUnit sX V t ht u (e 0)) (q + 1) e -
      logarithmicCech sX V t ht (q + 1) e =
      regularImmersionMixedTheta (logarithmicGlobalUnit sX u (V.inter e))
        (fun i ↦ logarithmicCechUnit sX V t ht e i.succ) := by
  let v := logarithmicCechUnit sX V t ht e
  have hv : v = Fin.cons (v 0) (fun i ↦ v i.succ) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hw : logarithmicCechUnit sX V (logarithmicScaledGenerators sX V t u (e 0))
      (logarithmicScaledGenerators_isUnit sX V t ht u (e 0)) e =
      Fin.cons (logarithmicGlobalUnit sX u (V.inter e) * v 0) (fun i ↦ v i.succ) := by
    funext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · apply Units.ext
      change (logarithmicCechUnit sX V _ _ e 0 : Sec sX (V.inter e)) =
        (logarithmicGlobalUnit sX u (V.inter e)).val *
          (logarithmicCechUnit sX V t ht e 0).val
      rw [logarithmicCechUnit_val]
      change secRes sX _ (Function.update t (e 0) _ (e 0)) = _
      rw [Function.update_self, map_mul, logarithmicCechUnit_val]
      rfl
    · apply Units.ext
      have hk : e k.succ ≠ e 0 := fun h ↦ Fin.succ_ne_zero k (e.injective h)
      change (logarithmicCechUnit sX V _ _ e k.succ : Sec sX (V.inter e)) = (v k.succ).val
      rw [logarithmicCechUnit_val]
      change secRes sX _ (Function.update t (e 0) _ (e k.succ)) = _
      rw [Function.update_of_ne hk]
      exact (logarithmicCechUnit_val sX V t ht e k.succ).symm
  change regularImmersionTheta _ - regularImmersionTheta v = _
  have hold : regularImmersionTheta (K := K) v =
      regularImmersionMixedTheta (K := K) (v 0) (fun i ↦ v i.succ) :=
    congrArg regularImmersionTheta hv
  rw [hw, hold]
  change regularImmersionMixedTheta _ _ - regularImmersionMixedTheta _ _ = _
  rw [regularImmersionMixedTheta_mul]
  exact add_sub_cancel_right _ _

variable [CharZero K]

/-- An explicit closed Čech primitive for scaling one generator, in every
codimension at least two. -/
theorem logarithmicScaledGenerators_cech_boundary (u : (Sec sX ⊤)ˣ) (q : ℕ)
    (e : Fin (q + 2) ≃ Fin V.m) :
    cechDiff sX V.open_ (q + 2) q
        (logarithmicScalingPrimitive sX V t ht u (e 0) q) =
      logarithmicCech sX V (logarithmicScaledGenerators sX V t u (e 0))
        (logarithmicScaledGenerators_isUnit sX V t ht u (e 0)) (q + 1) -
      logarithmicCech sX V t ht (q + 1) := by
  apply IsAltCech.ext_of_equiv sX V.open_ e
    ((logarithmicScalingPrimitive_isAlt sX V t ht u (e 0) q).cechDiff sX V)
    ((cechAltSubmodule sX V.open_ (q + 2) (q + 1)).sub_mem
      (logarithmicCech_isAlt sX V _ _ (q + 1)) (logarithmicCech_isAlt sX V t ht (q + 1)))
  exact (logarithmicScalingPrimitive_boundary_full sX V t ht u q e).trans
    (logarithmicScaledGenerators_difference_full sX V t ht u q e).symm

end ScalingPrimitive

section ClosedCechBoundaries

variable {K : Type u} [CommRing K]

/-- The total differential of a single component closed for the horizontal
differential consists of its signed vertical differential. -/
theorem KBicomplex.totD_totSingle_of_dH_eq_zero (B : KBicomplex.{u, v} K)
    {n p q : ℕ} (hpq : p + q = n) (a : B.obj p q) (ha : B.dH p q a = 0) :
    B.totD n (B.totSingle hpq a) =
      B.totSingle (show p + (q + 1) = n + 1 by omega) ((-1 : ℤ) ^ p • B.dV p q a) := by
  have hH (i j : ℕ) (h : PLift (i + j = n)) :
      B.dH i j (B.totSingle hpq a i j h) = 0 := by
    by_cases hi : i = p
    · subst i
      have hj : j = q := by have := h.down; omega
      subst j
      simpa [KBicomplex.totSingle] using ha
    · rw [KBicomplex.totSingle_ne_p _ _ _ _ hi, map_zero]
  funext i j h
  by_cases hi : i = p
  · subst i
    have hj : j = q + 1 := by have := h.down; omega
    subst j
    rw [KBicomplex.totD_totSingle_self, KBicomplex.totSingle_self]
  · rw [KBicomplex.totSingle_ne_p _ _ _ _ hi]
    cases i with
    | zero =>
      cases j with
      | zero => have := h.down; omega
      | succ j =>
        rw [KBicomplex.totD_zero_succ, KBicomplex.totSingle_ne_p _ _ _ _ hi, map_zero]
    | succ i =>
      cases j with
      | zero => rw [KBicomplex.totD_succ_zero, hH]
      | succ j =>
        rw [KBicomplex.totD_succ_succ, hH, KBicomplex.totSingle_ne_p _ _ _ _ hi,
          map_zero, smul_zero, add_zero]

theorem KBicomplex.totSingle_sub (B : KBicomplex.{u, v} K)
    {n p q : ℕ} (hpq : p + q = n) (a b : B.obj p q) :
    B.totSingle hpq (a - b) = B.totSingle hpq a - B.totSingle hpq b := by
  funext i j h
  by_cases hi : i = p
  · subst i
    have hj : j = q := by have := h.down; omega
    subst j
    simp [KBicomplex.totSingle]
  · simp [KBicomplex.totSingle, hi]

variable {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)} {V : FinAffineCover X}

/-- Closed Čech cocycles differing by a de Rham closed Čech coboundary represent
the same total de Rham class. The primitive has the totalization sign `(-1)^p`. -/
theorem ClosedCech.toTotalClass_eq_of_closed_boundary {p q : ℕ}
    (θ θ' : ClosedCech sX V p (q + 1)) (η : cechObj sX V.open_ p q)
    (hη : cechDeRhamDH sX V p q η = 0)
    (hδ : cechDiff sX V.open_ p q η = θ.val - θ'.val) :
    θ.toTotalClass = θ'.toTotalClass := by
  apply ((cechDeRhamComplex sX V).mkH_eq_mkH_iff _ _ _ _ _).mpr
  apply ((cechDeRhamComplex sX V).mem_boundaries_succ_iff (Int.ofNat (p + q)) _).mpr
  refine ⟨(cechDeRhamBicomplex sX V).totSingle rfl ((-1 : ℤ) ^ p • η), ?_⟩
  change (cechDeRhamBicomplex sX V).totD (p + q)
    ((cechDeRhamBicomplex sX V).totSingle rfl ((-1 : ℤ) ^ p • η)) = θ.toTotal - θ'.toTotal
  erw [KBicomplex.totD_totSingle_of_dH_eq_zero _ rfl _
    (by change cechDeRhamDH sX V p q ((-1 : ℤ) ^ p • η) = 0
        rw [map_zsmul, hη, smul_zero])]
  change (cechDeRhamBicomplex sX V).totSingle _
    ((-1 : ℤ) ^ p • cechDiff sX V.open_ p q ((-1 : ℤ) ^ p • η)) = _
  rw [map_zsmul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_smul, hδ]
  exact (cechDeRhamBicomplex sX V).totSingle_sub rfl θ.val θ'.val

end ClosedCechBoundaries

section DiagonalClassInvariance

variable {K : Type u} [Field K] [CharZero K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
variable (V : FinAffineCover X) (t : Fin V.m → Sec sX ⊤)
variable (ht : ∀ i, IsUnit (secRes sX (show V.open_ i ≤ ⊤ from le_top) (t i)))

/-- The logarithmic total class is unchanged by scaling the first generator in
any enumeration of a cover with at least two charts. -/
theorem closedLogarithmicCech_scale_toTotalClass (u : (Sec sX ⊤)ˣ) (q : ℕ)
    (e : Fin (q + 2) ≃ Fin V.m) (hq : V.m ≤ q + 2) :
    (closedLogarithmicCech sX V (logarithmicScaledGenerators sX V t u (e 0))
      (logarithmicScaledGenerators_isUnit sX V t ht u (e 0)) (q + 1) hq).toTotalClass =
      (closedLogarithmicCech sX V t ht (q + 1) hq).toTotalClass :=
  ClosedCech.toTotalClass_eq_of_closed_boundary _ _
    (logarithmicScalingPrimitive sX V t ht u (e 0) q)
    (logarithmicScalingPrimitive_closed sX V t ht u (e 0) q)
    (logarithmicScaledGenerators_cech_boundary sX V t ht u q e)

/-- The same invariance for any chosen generator, by changing the enumeration
used to define the explicit primitive. -/
theorem closedLogarithmicCech_scale_toTotalClass_at (u : (Sec sX ⊤)ˣ) (i : Fin V.m)
    (q : ℕ) (e : Fin (q + 2) ≃ Fin V.m) (hq : V.m ≤ q + 2) :
    (closedLogarithmicCech sX V (logarithmicScaledGenerators sX V t u i)
      (logarithmicScaledGenerators_isUnit sX V t ht u i) (q + 1) hq).toTotalClass =
      (closedLogarithmicCech sX V t ht (q + 1) hq).toTotalClass := by
  let e' : Fin (q + 2) ≃ Fin V.m := (Equiv.swap 0 (e.symm i)).trans e
  have he : e' 0 = i := by simp [e']
  simpa only [he] using closedLogarithmicCech_scale_toTotalClass sX V t ht u q e' hq

theorem closedLogarithmicCech_toTotalClass_congr (t' : Fin V.m → Sec sX ⊤)
    (ht' : ∀ i, IsUnit (secRes sX (show V.open_ i ≤ ⊤ from le_top) (t' i)))
    (h : t = t') (q : ℕ) (hq : V.m ≤ q + 1) :
    (closedLogarithmicCech sX V t ht q hq).toTotalClass =
      (closedLogarithmicCech sX V t' ht' q hq).toTotalClass := by
  subst t'
  rfl

/-- Simultaneous diagonal scaling of all generators. -/
def logarithmicDiagonalGenerators (u : Fin V.m → (Sec sX ⊤)ˣ) : Fin V.m → Sec sX ⊤ :=
  fun i ↦ (u i).val * t i

include ht in
omit [CharZero K] in
theorem logarithmicDiagonalGenerators_isUnit (u : Fin V.m → (Sec sX ⊤)ˣ) :
    ∀ i, IsUnit (secRes sX (show V.open_ i ≤ ⊤ from le_top)
      (logarithmicDiagonalGenerators sX V t u i)) := by
  intro i
  change IsUnit (secRes sX _ ((u i).val * t i))
  rw [map_mul]
  exact ((logarithmicGlobalUnit sX (u i) (V.open_ i)).isUnit).mul (ht i)

/-- All unit diagonal changes preserve the logarithmic total class, in every
codimension at least two. -/
theorem closedLogarithmicCech_diagonal_toTotalClass (u : Fin V.m → (Sec sX ⊤)ˣ)
    (q : ℕ) (e : Fin (q + 2) ≃ Fin V.m) (hq : V.m ≤ q + 2) :
    (closedLogarithmicCech sX V (logarithmicDiagonalGenerators sX V t u)
      (logarithmicDiagonalGenerators_isUnit sX V t ht u) (q + 1) hq).toTotalClass =
      (closedLogarithmicCech sX V t ht (q + 1) hq).toTotalClass := by
  classical
  let f (S : Finset (Fin V.m)) : Fin V.m → Sec sX ⊤ :=
    fun i ↦ if i ∈ S then (u i).val * t i else t i
  have hf (S : Finset (Fin V.m)) :
      ∀ i, IsUnit (secRes sX (show V.open_ i ≤ ⊤ from le_top) (f S i)) := by
    intro i
    by_cases hi : i ∈ S
    · change IsUnit (secRes sX _ (if i ∈ S then (u i).val * t i else t i))
      rw [ite_eq_left hi, map_mul]
      exact ((logarithmicGlobalUnit sX (u i) (V.open_ i)).isUnit).mul (ht i)
    · simpa only [f, ite_eq_right hi] using ht i
  have hS (S : Finset (Fin V.m)) :
      (closedLogarithmicCech sX V (f S) (hf S) (q + 1) hq).toTotalClass =
        (closedLogarithmicCech sX V t ht (q + 1) hq).toTotalClass := by
    induction S using Finset.induction with
    | empty =>
      apply closedLogarithmicCech_toTotalClass_congr
      funext i
      simp [f]
    | @insert i S hi ih =>
      have hfi : f (insert i S) = logarithmicScaledGenerators sX V (f S) (u i) i := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [f, logarithmicScaledGenerators, hi]
        · simp [f, logarithmicScaledGenerators, hj]
      exact (closedLogarithmicCech_toTotalClass_congr sX V _ _ _ _ hfi (q + 1) hq).trans
        ((closedLogarithmicCech_scale_toTotalClass_at sX V (f S) (hf S) (u i) i q e hq).trans ih)
  have hall : logarithmicDiagonalGenerators sX V t u = f Finset.univ := by
    funext i
    simp [logarithmicDiagonalGenerators, f]
  exact (closedLogarithmicCech_toTotalClass_congr sX V _ _ _ _ hall (q + 1) hq).trans (hS _)

variable {M : Scheme.{u}} [M.IsSeparated] [X.IsSeparated]
variable {sM : M ⟶ Spec (CommRingCat.of K)} {j : X ⟶ M}

/-- Diagonal invariance of the normalized supported class on a fixed compatible
cover presentation. This includes codimension three by taking `q = 1`. -/
theorem closedLogarithmicCech_diagonal_supportClass (hj : j ≫ sM = sX)
    (hM : Nonempty (FinAffineCover M)) (hX : Nonempty (FinAffineCover X))
    (CM : FinAffineCover M) (ρ : Fin V.m → Fin CM.m)
    (hρ : ∀ i, V.open_ i ≤ j ⁻¹ᵁ CM.open_ (ρ i))
    (u : Fin V.m → (Sec sX ⊤)ˣ) (q : ℕ) (e : Fin (q + 2) ≃ Fin V.m) (hq : V.m ≤ q + 2)
    {n : ℤ} (hn : Int.ofNat (q + 2 + (q + 1)) = n - 1) :
    (closedLogarithmicCech sX V (logarithmicDiagonalGenerators sX V t u)
        (logarithmicDiagonalGenerators_isUnit sX V t ht u) (q + 1) hq).toSupportClass
      hj hM hX CM V ρ hρ hn =
      (closedLogarithmicCech sX V t ht (q + 1) hq).toSupportClass hj hM hX CM V ρ hρ hn := by
  unfold ClosedCech.toSupportClass
  rw [closedLogarithmicCech_diagonal_toTotalClass sX V t ht u q e hq]

end DiagonalClassInvariance

section FixedPrincipalFamily

variable {K : Type u} [Field K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
variable (hTop : IsAffineOpen (⊤ : X.Opens))

/-- A fixed ambient family determines a cover of its union. Keeping this family
fixed separates a change of equations from the associated equality of opens. -/
abbrev regularImmersionFamilyCover {c : ℕ} (F : Fin c → X.Opens)
    (hF : ∀ i, IsAffineOpen (F i)) : FinAffineCover (⨆ i, F i).toScheme :=
  FinAffineCover.ofOpensFamily F (fun i ↦ le_iSup F i) hF rfl

def regularImmersionFamilyGenerators {c : ℕ} (F : Fin c → X.Opens)
    (t : Fin c → Sec sX ⊤) : Fin c → Sec ((⨆ i, F i).ι ≫ sX) ⊤ :=
  fun i ↦ secPullback (f := (⨆ i, F i).ι) rfl (le_preimage_top (⨆ i, F i).ι ⊤) (t i)

include hTop in
theorem regularImmersionFamilyGenerators_isUnit {c : ℕ} (F : Fin c → X.Opens)
    (hF : ∀ i, IsAffineOpen (F i)) (t : Fin c → Sec sX ⊤)
    (hbasic : ∀ i, X.basicOpen (secToΓ sX ⊤ (t i)) = F i) (i : Fin c) :
    IsUnit (secRes ((⨆ i, F i).ι ≫ sX)
      (show (regularImmersionFamilyCover F hF).open_ i ≤ ⊤ from le_top)
        (regularImmersionFamilyGenerators sX F t i)) := by
  have h : (fun i ↦ X.basicOpen (secToΓ sX ⊤ (t i))) = F := funext hbasic
  subst F
  exact principalComplementGenerators_isUnit sX hTop t i

variable [CharZero K] [X.IsSeparated]

/-- The normalized local class computed using a fixed family of principal opens. -/
def regularImmersionFamilyClass {c : ℕ} (F : Fin (c + 1) → X.Opens)
    (hF : ∀ i, IsAffineOpen (F i)) (t : Fin (c + 1) → Sec sX ⊤)
    (hbasic : ∀ i, X.basicOpen (secToΓ sX ⊤ (t i)) = F i)
    (hX : Nonempty (FinAffineCover X)) (hOff : Nonempty (FinAffineCover (⨆ i, F i).toScheme)) :
    H_dR_support (j := (⨆ i, F i).ι) (sX := sX) rfl hX hOff (2 * (c + 1 : ℤ)) :=
  (closedLogarithmicCech _ (regularImmersionFamilyCover F hF)
    (regularImmersionFamilyGenerators sX F t)
    (regularImmersionFamilyGenerators_isUnit sX hTop F hF t hbasic) c le_rfl).toSupportClass
      rfl hX hOff (singleOpenCover hTop) (regularImmersionFamilyCover F hF)
      (fun _ ↦ 0) (fun _ ↦ le_preimage_top (⨆ i, F i).ι _)
      (by change ((c + 1 + c : ℕ) : ℤ) = _; push_cast; omega)

/-- Identifying the fixed-family presentation with the original principal-cover
constructor uses only equality of the underlying opens. -/
theorem localRegularImmersionClass_heq_family {c : ℕ} (F : Fin (c + 1) → X.Opens)
    (hF : ∀ i, IsAffineOpen (F i)) (t : Fin (c + 1) → Sec sX ⊤)
    (hbasic : ∀ i, X.basicOpen (secToΓ sX ⊤ (t i)) = F i)
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme))
    (hFOff : Nonempty (FinAffineCover (⨆ i, F i).toScheme)) :
    HEq (localRegularImmersionClass sX hTop t hX hOff)
      (regularImmersionFamilyClass sX hTop F hF t hbasic hX hFOff) := by
  have h : (fun i ↦ X.basicOpen (secToΓ sX ⊤ (t i))) = F := funext hbasic
  subst F
  rfl

omit [CharZero K] [X.IsSeparated] in
theorem basicOpen_unit_mul {c : ℕ} (t : Fin c → Sec sX ⊤)
    (u : Fin c → (Sec sX ⊤)ˣ) (i : Fin c) :
    X.basicOpen (secToΓ sX ⊤ ((u i).val * t i)) = X.basicOpen (secToΓ sX ⊤ (t i)) := by
  rw [map_mul, X.basicOpen_mul, X.basicOpen_of_isUnit ((u i).isUnit.map (secToΓ sX ⊤)), top_inf_eq]

omit [CharZero K] [X.IsSeparated] in
theorem basicOpenSup_unit_mul {c : ℕ} (t : Fin c → Sec sX ⊤)
    (u : Fin c → (Sec sX ⊤)ˣ) :
    basicOpenSup sX (fun i ↦ (u i).val * t i) = basicOpenSup sX t :=
  iSup_congr (basicOpen_unit_mul sX t u)

/-- Equality of complementary opens induces the canonical equality transport on
supported cohomology; no cover or sign choice is involved. -/
def H_dR_support_openEq {W W' : X.Opens} (h : W = W')
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hW' : Nonempty (FinAffineCover W'.toScheme)) (n : ℤ) :
    H_dR_support (j := W.ι) (sX := sX) rfl hX hW n ≃ₗ[K]
      H_dR_support (j := W'.ι) (sX := sX) rfl hX hW' n := by
  subst W'
  exact LinearEquiv.refl K _

omit [CharZero K] in
theorem H_dR_support_openEq_heq {W W' : X.Opens} (h : W = W')
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hW' : Nonempty (FinAffineCover W'.toScheme)) (n : ℤ)
    (a : H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) :
    HEq (H_dR_support_openEq sX h hX hW hW' n a) a := by
  subst W'
  rfl

/-- Unit diagonal invariance on the fixed principal-family presentation. -/
theorem regularImmersionFamilyClass_diagonal {q : ℕ} (F : Fin (q + 2) → X.Opens)
    (hF : ∀ i, IsAffineOpen (F i)) (t : Fin (q + 2) → Sec sX ⊤)
    (u : Fin (q + 2) → (Sec sX ⊤)ˣ)
    (hbasic : ∀ i, X.basicOpen (secToΓ sX ⊤ (t i)) = F i)
    (hX : Nonempty (FinAffineCover X)) (hOff : Nonempty (FinAffineCover (⨆ i, F i).toScheme)) :
    regularImmersionFamilyClass sX hTop F hF (fun i ↦ (u i).val * t i)
        (fun i ↦ (basicOpen_unit_mul sX t u i).trans (hbasic i)) hX hOff =
      regularImmersionFamilyClass sX hTop F hF t hbasic hX hOff := by
  let W := ⨆ i, F i
  let C := regularImmersionFamilyCover F hF
  let tW := regularImmersionFamilyGenerators sX F t
  let uW : Fin (q + 2) → (Sec (W.ι ≫ sX) ⊤)ˣ :=
    fun i ↦ Units.map (secPullback (f := W.ι) rfl (le_preimage_top W.ι ⊤)).toMonoidHom (u i)
  have htu : regularImmersionFamilyGenerators sX F (fun i ↦ (u i).val * t i) =
      logarithmicDiagonalGenerators (W.ι ≫ sX) C tW uW := by
    funext i
    exact map_mul (secPullback (f := W.ι) rfl (le_preimage_top W.ι ⊤)) _ _
  have heq := (closedLogarithmicCech_toTotalClass_congr (W.ι ≫ sX) C _
      (regularImmersionFamilyGenerators_isUnit sX hTop F hF
        (fun i ↦ (u i).val * t i)
        (fun i ↦ (basicOpen_unit_mul sX t u i).trans (hbasic i))) _ _ htu
      (q + 1) le_rfl).trans
    (closedLogarithmicCech_diagonal_toTotalClass (W.ι ≫ sX) C tW
      (regularImmersionFamilyGenerators_isUnit sX hTop F hF t hbasic) uW q (Equiv.refl _) le_rfl)
  unfold regularImmersionFamilyClass ClosedCech.toSupportClass
  rw [heq]

/-- Diagonal generator independence for the actual local constructor in every
codimension at least two, in particular in codimension three.

The equality of complements is transported by `H_dR_support_openEq`; the cover
comparison inside the class is the library's canonical support-cover comparison.
-/
theorem localRegularImmersionClass_eq_of_diagonal {q : ℕ} (t : Fin (q + 2) → Sec sX ⊤)
    (u : Fin (q + 2) → (Sec sX ⊤)ˣ)
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme))
    (hOff' : Nonempty (FinAffineCover (basicOpenSup sX (fun i ↦ (u i).val * t i)).toScheme)) :
    H_dR_support_openEq sX (basicOpenSup_unit_mul sX t u) hX hOff' hOff (2 * (q + 2 : ℤ))
        (localRegularImmersionClass sX hTop (fun i ↦ (u i).val * t i) hX hOff') =
      localRegularImmersionClass sX hTop t hX hOff := by
  let F : Fin (q + 2) → X.Opens := fun i ↦ X.basicOpen (secToΓ sX ⊤ (t i))
  let hF : ∀ i, IsAffineOpen (F i) := fun i ↦ hTop.basicOpen _
  have hnew := localRegularImmersionClass_heq_family sX hTop F hF
    (fun i ↦ (u i).val * t i) (basicOpen_unit_mul sX t u) hX hOff' hOff
  have hold := localRegularImmersionClass_heq_family sX hTop F hF t (fun _ ↦ rfl) hX hOff hOff
  have heq := regularImmersionFamilyClass_diagonal sX hTop F hF t u (fun _ ↦ rfl) hX hOff
  exact eq_of_heq ((H_dR_support_openEq_heq sX (basicOpenSup_unit_mul sX t u)
    hX hOff' hOff _ _).trans (hnew.trans ((heq_of_eq heq).trans hold.symm)))

end FixedPrincipalFamily

section ElementaryLogarithms

variable {K : Type u} [CommRing K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- The alternating face sum of ordered exterior products. -/
def exteriorFaceSum {M : Type v} [AddCommGroup M] [Module A M] {n : ℕ}
    (w : Fin (n + 1) → M) : ExteriorAlgebra A M :=
  ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val • ExteriorAlgebra.ιMulti A n (w ∘ k.succAbove)

/-- Prepending a vector separates the zeroth face from all remaining faces. -/
theorem exteriorFaceSum_cons {M : Type v} [AddCommGroup M] [Module A M] {n : ℕ}
    (x : M) (w : Fin (n + 1) → M) :
    exteriorFaceSum (Fin.cons x w) = ExteriorAlgebra.ιMulti A (n + 1) w -
      ExteriorAlgebra.ι A x * exteriorFaceSum w := by
  have hz : Fin.cons x w ∘ (0 : Fin (n + 2)).succAbove = w := by
    funext i
    simp
  rw [exteriorFaceSum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, hz]
  rw [sub_eq_add_neg]
  congr 1
  rw [exteriorFaceSum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_succ, pow_succ, Fin.cons_comp_succ_succAbove,
    ExteriorAlgebra.ιMulti_succ_apply]
  simp only [Fin.cons_zero, mul_neg_one, neg_smul, mul_smul_comm]
  rfl

/-- The logarithmic differential of a sum, expressed as an affine combination
of the two logarithmic differentials. -/
theorem regularImmersionDLog_add (x y z : Aˣ) (hz : (z : A) = (x : A) + (y : A)) :
    regularImmersionDLog (K := K) z =
      ((↑z⁻¹ : A) * ↑x) • regularImmersionDLog (K := K) x +
      ((↑z⁻¹ : A) * ↑y) • regularImmersionDLog (K := K) y := by
  simp only [regularImmersionDLog, hz, map_add, smul_add, smul_smul,
    mul_assoc, Units.mul_inv, mul_one]

/-- The two coefficients in the logarithmic sum formula add to one. -/
theorem regularImmersionDLog_add_coefficients (x y z : Aˣ)
    (hz : (z : A) = (x : A) + (y : A)) :
    (↑z⁻¹ : A) * ↑x + (↑z⁻¹ : A) * ↑y = 1 := by
  rw [← mul_add, ← hz, Units.inv_mul]

/-- Three affinely dependent vectors have zero alternating face sum. -/
theorem exteriorFaceSum_triangle {M : Type v} [AddCommGroup M] [Module A M]
    (a b : M) (r s : A) (hrs : r + s = 1) :
    exteriorFaceSum (A := A) ![a, r • a + s • b, b] = 0 := by
  rw [exteriorFaceSum, Fin.sum_univ_three]
  simp only [ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  change (-1 : ℤ) ^ 0 • (ExteriorAlgebra.ι A (r • a + s • b) * ExteriorAlgebra.ι A b) +
    (-1 : ℤ) ^ 1 • (ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b) +
      (-1 : ℤ) ^ 2 • (ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A (r • a + s • b)) = 0
  rw [pow_zero, pow_one, neg_one_sq, one_smul, neg_one_smul, one_smul, ← sub_eq_add_neg]
  rw [map_add, map_smul, map_smul, add_mul, mul_add, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
    ExteriorAlgebra.ι_sq_zero, smul_zero, smul_zero, add_zero, zero_add]
  calc
    _ = (r + s) • (ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b) -
        ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b := by rw [add_smul]; abel
    _ = 0 := by rw [hrs, one_smul, sub_self]

/-- The exterior product of the same three vectors vanishes as well. -/
theorem exteriorProduct_triangle {M : Type v} [AddCommGroup M] [Module A M]
    (a b : M) (r s : A) :
    ExteriorAlgebra.ιMulti A 3 ![a, r • a + s • b, b] = 0 := by
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    mul_one]
  change ExteriorAlgebra.ι A a *
    (ExteriorAlgebra.ι A (r • a + s • b) * ExteriorAlgebra.ι A b) = 0
  rw [map_add, map_smul, map_smul, add_mul, smul_mul_assoc, smul_mul_assoc,
    ExteriorAlgebra.ι_sq_zero, smul_zero, add_zero, mul_smul_comm, ← mul_assoc,
    ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]

/-- A dependent final triangle kills both the ordered product and its face sum,
even after any number of additional vectors has been prepended. -/
theorem exterior_triangle_tail {M : Type v} [AddCommGroup M] [Module A M]
    {n : ℕ} (w : Fin (n + 3) → M) (r s : A) (hrs : r + s = 1)
    (hw : w ⟨n + 1, by omega⟩ =
      r • w ⟨n, by omega⟩ + s • w ⟨n + 2, by omega⟩) :
    ExteriorAlgebra.ιMulti A (n + 3) w = 0 ∧ exteriorFaceSum (A := A) w = 0 := by
  induction n with
  | zero =>
    have he : w = ![w 0, r • w 0 + s • w 2, w 2] := by
      funext i
      fin_cases i
      · rfl
      · exact hw
      · rfl
    rw [he]
    exact ⟨exteriorProduct_triangle _ _ r s, exteriorFaceSum_triangle _ _ r s hrs⟩
  | succ n ih =>
    have htail := ih (fun i ↦ w i.succ) hw
    have he : w = Fin.cons (w 0) (fun i ↦ w i.succ) := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    constructor
    · rw [ExteriorAlgebra.ιMulti_succ_apply]
      exact (congrArg (ExteriorAlgebra.ι A (w 0) * ·) htail.1).trans (mul_zero _)
    · rw [he, exteriorFaceSum_cons, htail.1, htail.2, mul_zero, sub_zero]

/-- The face sum of logarithmic forms vanishes when the final three units are
`x`, `x+y`, and `y`. -/
theorem logarithmicFaceSum_add {n : ℕ} (t : Fin (n + 3) → Aˣ)
    (ht : (t ⟨n + 1, by omega⟩ : A) =
      (t ⟨n, by omega⟩ : A) + (t ⟨n + 2, by omega⟩ : A)) :
    exteriorFaceSum (A := A) (fun i ↦ regularImmersionDLog (K := K) (t i)) = 0 := by
  let i : Fin (n + 3) := ⟨n, by omega⟩
  let j : Fin (n + 3) := ⟨n + 1, by omega⟩
  let k : Fin (n + 3) := ⟨n + 2, by omega⟩
  have hcoeff := regularImmersionDLog_add_coefficients (t i) (t k) (t j) ht
  have hlog := regularImmersionDLog_add (K := K) (t i) (t k) (t j) ht
  exact (exterior_triangle_tail (A := A) (M := KaehlerDifferential K A) (n := n)
    (fun i ↦ regularImmersionDLog (K := K) (t i))
    ((↑(t j)⁻¹ : A) * ↑(t i)) ((↑(t j)⁻¹ : A) * ↑(t k))
    hcoeff (by exact hlog)).2

end ElementaryLogarithms

section ElementaryCech

variable {K : Type u} [Field K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
variable (V : FinAffineCover X) (t : Fin V.m → Sec sX ⊤)
variable (ht : ∀ i, IsUnit (secRes sX (show V.open_ i ≤ ⊤ from le_top) (t i)))

/-- On a fixed overlap the Čech differential is the exterior face sum of the
restricted logarithmic differentials. -/
theorem logarithmicCech_cechDiff_val (q : ℕ) (α : Fin (q + 2) → Fin V.m) :
    (cechDiff sX V.open_ (q + 1) q (logarithmicCech sX V t ht q) α).val =
      exteriorFaceSum (A := Sec sX (V.inter α))
        (fun i ↦ regularImmersionDLog (K := K) (logarithmicCechUnit sX V t ht α i)) := by
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    deRhamMap (secRes sX (opensInter_le_face V.open_ α k)) (q + 1)
      (regularImmersionTheta (logarithmicCechUnit sX V t ht (α ∘ k.succAbove)))).val = _
  rw [Submodule.coe_sum]
  unfold exteriorFaceSum
  apply Finset.sum_congr rfl
  intro k _
  rw [Submodule.coe_smul_of_tower, regularImmersionTheta_map]
  change (-1 : ℤ) ^ k.val • ExteriorAlgebra.ιMulti (Sec sX (V.inter α)) (q + 1)
    (fun i ↦ regularImmersionDLog (K := K)
      (Units.map (secRes sX (opensInter_le_face V.open_ α k)).toMonoidHom
        (logarithmicCechUnit sX V t ht (α ∘ k.succAbove) i))) = _
  congr 2
  funext i
  exact congrArg (regularImmersionDLog (K := K))
    (logarithmicCechUnit_restrict sX V t ht (α ∘ k.succAbove) α _ i (k.succAbove i) rfl)

variable [CharZero K]

/-- Adding the open of the sum of two generators produces a closed logarithmic
cochain on the enlarged cover. The final three charts carry `x`, `x+y`, `y`;
all preceding charts are arbitrary. -/
theorem logarithmicCech_cech_closed_of_add (q : ℕ) (e : Fin (q + 3) ≃ Fin V.m)
    (he : t (e ⟨q + 1, by omega⟩) = t (e ⟨q, by omega⟩) + t (e ⟨q + 2, by omega⟩)) :
    cechDiff sX V.open_ (q + 2) (q + 1) (logarithmicCech sX V t ht (q + 1)) = 0 := by
  apply IsAltCech.ext_of_equiv sX V.open_ e
    ((logarithmicCech_isAlt sX V t ht (q + 1)).cechDiff sX V)
    (cechAltSubmodule sX V.open_ (q + 2) (q + 2)).zero_mem
  apply Subtype.ext
  rw [logarithmicCech_cechDiff_val]
  apply logarithmicFaceSum_add
  simp only [logarithmicCechUnit_val, he, map_add]

/-- The closed logarithmic cochain on a cover enlarged for one elementary row
addition. Its restrictions to the two original subcovers give their normalized
representatives. -/
def closedLogarithmicCechOfAdd (q : ℕ) (e : Fin (q + 3) ≃ Fin V.m)
    (he : t (e ⟨q + 1, by omega⟩) = t (e ⟨q, by omega⟩) + t (e ⟨q + 2, by omega⟩)) :
    ClosedCech sX V (q + 2) (q + 1) where
  val := logarithmicCech sX V t ht (q + 1)
  cech_closed := logarithmicCech_cech_closed_of_add sX V t ht q e he
  deRham_closed := logarithmicCech_deRham_closed sX V t ht (q + 1)

end ElementaryCech

section ClosedCechRefinement

variable {K : Type u} [Field K]
variable {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
variable {U V : FinAffineCover X}

/-- Refinement preserves a closed single-bidegree representative whenever its
components agree after restriction. -/
theorem ClosedCech.toTotal_refinement {p q : ℕ}
    (θ : ClosedCech sX V p q) (η : ClosedCech sX U p q)
    (r : Fin U.m → Fin V.m) (hr : ∀ i, U.open_ i ≤ V.open_ (r i))
    (hθη : ∀ α : Fin (q + 1) → Fin U.m,
      deRhamSecRes sX (le_iInf fun k ↦ (opensInter_le U.open_ α k).trans (hr (α k))) p
        (θ.val (r ∘ α)) = η.val α) :
    (refinementMap sX V U r hr).f (Int.ofNat (p + q)) θ.toTotal = η.toTotal := by
  funext i j h α
  erw [refinementMap_apply]
  change deRhamSecRes sX _ i
    ((cechDeRhamBicomplex sX V).totSingle rfl θ.val i j h (r ∘ α)) =
      (cechDeRhamBicomplex sX U).totSingle rfl η.val i j h α
  by_cases hi : i = p
  · subst i
    have hj : j = q := by have := h.down; omega
    subst j
    erw [KBicomplex.totSingle_self, KBicomplex.totSingle_self]
    exact hθη α
  · simp only [KBicomplex.totSingle, dite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    exact map_zero _

variable [X.IsSeparated]

/-- Canonical cover transport of arbitrary closed Čech representatives. -/
theorem ClosedCech.toTotalClass_coverIso {p q : ℕ}
    (θ : ClosedCech sX V p q) (η : ClosedCech sX U p q)
    (r : Fin U.m → Fin V.m) (hr : ∀ i, U.open_ i ≤ V.open_ (r i))
    (hθη : ∀ α : Fin (q + 1) → Fin U.m,
      deRhamSecRes sX (le_iInf fun k ↦ (opensInter_le U.open_ α k).trans (hr (α k))) p
        (θ.val (r ∘ α)) = η.val α) :
    coverIso sX V U (Int.ofNat (p + q)) θ.toTotalClass = η.toTotalClass := by
  have hp : (refinementMap sX V U r hr).mapH (Int.ofNat (p + q)) θ.toTotalClass =
      η.toTotalClass := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    exact Subtype.ext (θ.toTotal_refinement η r hr hθη)
  rw [refinementMap_mapH_eq_coverIso] at hp
  exact hp

variable {M : Scheme.{u}} [M.IsSeparated]
variable {sM : M ⟶ Spec (CommRingCat.of K)} {j : X ⟶ M}

/-- Equality of complement classes under canonical cover transport gives equality
of their positive connecting classes in supported cohomology. -/
theorem ClosedCech.toSupportClass_eq_of_coverIso (hj : j ≫ sM = sX)
    (hM : Nonempty (FinAffineCover M)) (hX : Nonempty (FinAffineCover X))
    (CM CV : FinAffineCover M)
    (ρ : Fin V.m → Fin CM.m) (hρ : ∀ i, V.open_ i ≤ j ⁻¹ᵁ CM.open_ (ρ i))
    (τ : Fin U.m → Fin CV.m) (hτ : ∀ i, U.open_ i ≤ j ⁻¹ᵁ CV.open_ (τ i))
    {p q : ℕ} (θ : ClosedCech sX V p q) (η : ClosedCech sX U p q)
    (hθη : coverIso sX V U (Int.ofNat (p + q)) θ.toTotalClass = η.toTotalClass)
    {n : ℤ} (hn : Int.ofNat (p + q) = n - 1) :
    θ.toSupportClass hj hM hX CM V ρ hρ hn = η.toSupportClass hj hM hX CV U τ hτ hn := by
  unfold ClosedCech.toSupportClass
  rw [H_dR_support_connecting_equiv, H_dR_support_connecting_equiv]
  apply congrArg (H_dR_support_connecting hj hM hX n)
  have hc := LinearEquiv.congr_fun (coverIso_trans sX V U (Classical.choice hX) (n - 1))
    ((cechDeRhamComplex sX V).H_equiv hn θ.toTotalClass)
  change coverIso sX V (Classical.choice hX) (n - 1) _ =
    coverIso sX U (Classical.choice hX) (n - 1) _
  rw [← hc]
  apply congrArg (coverIso sX U (Classical.choice hX) (n - 1))
  exact (coverIso_H_equiv sX V U hn _).trans
    (congrArg ((cechDeRhamComplex sX U).H_equiv hn) hθη)

end ClosedCechRefinement

section ElementarySupportComparison

variable {K : Type u} [Field K]
variable {X : Scheme.{u}} [X.IsSeparated]
variable (sX : X ⟶ Spec (CommRingCat.of K))
variable (U V : FinAffineCover X)
variable (r : Fin U.m → Fin V.m) (hr : ∀ i, U.open_ i ≤ V.open_ (r i))
variable (t : Fin V.m → Sec sX ⊤)
variable (htV : ∀ i, IsUnit (secRes sX (show V.open_ i ≤ ⊤ from le_top) (t i)))
variable (htU : ∀ i, IsUnit (secRes sX (show U.open_ i ≤ ⊤ from le_top) (t (r i))))

include hr in
/-- Canonical transport for logarithmic representatives whose Čech closedness
may come from a relation among generators rather than the number of charts. -/
theorem logarithmicClosedCech_coverIso (q : ℕ)
    (θ : ClosedCech sX V (q + 1) q) (η : ClosedCech sX U (q + 1) q)
    (hθ : θ.val = logarithmicCech sX V t htV q)
    (hη : η.val = logarithmicCech sX U (t ∘ r) htU q) :
    coverIso sX V U (Int.ofNat (q + 1 + q)) θ.toTotalClass = η.toTotalClass := by
  apply θ.toTotalClass_coverIso η r hr
  intro α
  rw [hθ, hη]
  change deRhamMap (secRes sX _) (q + 1) (regularImmersionTheta _) = regularImmersionTheta _
  erw [regularImmersionTheta_map]
  congr 1
  funext i
  apply Units.ext
  change secRes sX _ (logarithmicCechUnit sX V t htV (r ∘ α) i).val = _
  rw [logarithmicCechUnit_val, logarithmicCechUnit_val]
  exact AlgHom.congr_fun (secRes_comp sX _ le_top) _

variable [CharZero K]
variable {M : Scheme.{u}} [M.IsSeparated]
variable {sM : M ⟶ Spec (CommRingCat.of K)} {j : X ⟶ M}

include htV in
/-- Elementary row-addition comparison on a common enlarged cover. Both
subcovers inherit the normalized class from the same explicitly closed cochain.
The maps to supported cohomology use canonical cover comparison throughout. -/
theorem closedLogarithmicCech_support_eq_of_rowAdd
    (hj : j ≫ sM = sX) (hM : Nonempty (FinAffineCover M)) (hX : Nonempty (FinAffineCover X))
    (CM : FinAffineCover M)
    (ρ : Fin V.m → Fin CM.m) (hρ : ∀ i, V.open_ i ≤ j ⁻¹ᵁ CM.open_ (ρ i))
    (U' : FinAffineCover X) (r' : Fin U'.m → Fin V.m)
    (hr' : ∀ i, U'.open_ i ≤ V.open_ (r' i))
    (htU' : ∀ i, IsUnit (secRes sX (show U'.open_ i ≤ ⊤ from le_top) (t (r' i))))
    (q : ℕ) (e : Fin (q + 3) ≃ Fin V.m)
    (he : t (e ⟨q + 1, by omega⟩) = t (e ⟨q, by omega⟩) + t (e ⟨q + 2, by omega⟩))
    (hU : U.m ≤ q + 2) (hU' : U'.m ≤ q + 2)
    {n : ℤ} (hn : Int.ofNat (q + 2 + (q + 1)) = n - 1) :
    (closedLogarithmicCech sX U (t ∘ r) htU (q + 1) hU).toSupportClass
      hj hM hX CM U (ρ ∘ r) (fun i ↦ (hr i).trans (hρ (r i))) hn =
    (closedLogarithmicCech sX U' (t ∘ r') htU' (q + 1) hU').toSupportClass
      hj hM hX CM U' (ρ ∘ r') (fun i ↦ (hr' i).trans (hρ (r' i))) hn := by
  let θ := closedLogarithmicCechOfAdd sX V t htV q e he
  have hleft := θ.toSupportClass_eq_of_coverIso hj hM hX CM CM ρ hρ (ρ ∘ r)
    (fun i ↦ (hr i).trans (hρ (r i))) _
    (logarithmicClosedCech_coverIso sX U V r hr t htV htU (q + 1) θ
      (closedLogarithmicCech sX U (t ∘ r) htU (q + 1) hU) rfl rfl) hn
  have hright := θ.toSupportClass_eq_of_coverIso hj hM hX CM CM ρ hρ (ρ ∘ r')
    (fun i ↦ (hr' i).trans (hρ (r' i))) _
    (logarithmicClosedCech_coverIso sX U' V r' hr' t htV htU' (q + 1) θ
      (closedLogarithmicCech sX U' (t ∘ r') htU' (q + 1) hU') rfl rfl) hn
  exact hleft.symm.trans hright

end ElementarySupportComparison

section FiniteDescent

variable (K : Type u) [CommRing K] (L : Type v) [DistribLattice L]

/-- A coherent system of complexes and restriction maps. Strict coherence is
recorded before passing to cohomology so that iterated restrictions agree. -/
structure KComplexRestrictionSystem where
  obj : L → KComplex.{u, v} K
  res : ∀ {U V : L}, V ≤ U → KChainMap (obj U) (obj V)
  res_id : ∀ U, res (le_refl U) = KChainMap.id (obj U)
  res_comp : ∀ {U V W : L} (hVU : V ≤ U) (hWV : W ≤ V),
    (res hWV).comp (res hVU) = res (hWV.trans hVU)

namespace KComplexRestrictionSystem

variable {K L} (D : KComplexRestrictionSystem K L)

/-- Restriction on cohomology. -/
def resH {U V : L} (h : V ≤ U) (n : ℤ) : (D.obj U).H n →ₗ[K] (D.obj V).H n :=
  (D.res h).mapH n

theorem resH_id (U : L) (n : ℤ) (a : (D.obj U).H n) : D.resH le_rfl n a = a := by
  unfold resH
  rw [D.res_id, KChainMap.mapH_id]
  rfl

theorem resH_comp {U V W : L} (hVU : V ≤ U) (hWV : W ≤ V) (n : ℤ)
    (a : (D.obj U).H n) :
    D.resH hWV n (D.resH hVU n a) = D.resH (hWV.trans hVU) n a := by
  exact LinearMap.congr_fun
    ((KChainMap.mapH_comp (D.res hWV) (D.res hVU) n).symm.trans
      (congrArg (fun f ↦ f.mapH n) (D.res_comp hVU hWV))) a

/-- A morphism of coherent restriction systems, such as restriction from an
ambient space to its open complement. -/
structure Map (E : KComplexRestrictionSystem K L) where
  app : ∀ U : L, KChainMap (D.obj U) (E.obj U)
  comm : ∀ {U V : L} (h : V ≤ U),
    (app V).comp (D.res h) = (E.res h).comp (app U)

namespace Map

variable {D} {E : KComplexRestrictionSystem K L} (j : D.Map E)

/-- Taking the mapping fiber produces a coherent restriction system for
supported cohomology. -/
def fiber : KComplexRestrictionSystem K L where
  obj U := KComplex.fib (j.app U)
  res h := KComplex.fibMap (D.res h) (E.res h) (j.comm h)
  res_id U := by
    apply KChainMap.ext
    intro n
    refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_
    · exact LinearMap.congr_fun (congrArg (fun f ↦ f.f n) (D.res_id U)) x.1
    · exact LinearMap.congr_fun (congrArg (fun f ↦ f.f (n - 1)) (E.res_id U)) x.2
  res_comp hVU hWV := by
    apply KChainMap.ext
    intro n
    refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_
    · exact LinearMap.congr_fun (congrArg (fun f ↦ f.f n) (D.res_comp hVU hWV)) x.1
    · exact LinearMap.congr_fun (congrArg (fun f ↦ f.f (n - 1)) (E.res_comp hVU hWV)) x.2

end Map

/-- The restriction square for a union and its intersection. -/
def square (U V : L) : KChainSquare K where
  A := D.obj (U ⊔ V)
  B := D.obj U
  C := D.obj V
  D := D.obj (U ⊓ V)
  f := D.res le_sup_left
  g := D.res le_sup_right
  h := D.res inf_le_left
  k := D.res inf_le_right
  comm := (D.res_comp le_sup_right inf_le_right).trans
    (D.res_comp le_sup_left inf_le_left).symm

/-- Binary gluing follows from the quasi-isomorphism of the Mayer–Vietoris
comparison and vanishing in the preceding degree on the intersection. -/
theorem existsUnique_binary (U V : L)
    (hex : (D.square U V).comparison.IsQuasiIso) (n : ℤ)
    (hvan : Subsingleton ((D.obj (U ⊓ V)).H (n - 1)))
    (a : (D.obj U).H n) (b : (D.obj V).H n)
    (hab : D.resH inf_le_left n a = D.resH inf_le_right n b) :
    ∃! z : (D.obj (U ⊔ V)).H n,
      D.resH le_sup_left n z = a ∧ D.resH le_sup_right n z = b :=
  KComplex.existsUnique_of_fibMap_isQuasiIso
    (D.square U V).f (D.square U V).k (D.square U V).g (D.square U V).h
    (D.square U V).comm hex n hvan a b hab

/-- The same Mayer–Vietoris step detects equality on the two opens. -/
theorem eq_of_binary_restrict_eq (U V : L)
    (hex : (D.square U V).comparison.IsQuasiIso) (n : ℤ)
    (hvan : Subsingleton ((D.obj (U ⊓ V)).H (n - 1)))
    {a b : (D.obj (U ⊔ V)).H n}
    (hU : D.resH le_sup_left n a = D.resH le_sup_left n b)
    (hV : D.resH le_sup_right n a = D.resH le_sup_right n b) : a = b := by
  have hcompat : D.resH inf_le_left n (D.resH le_sup_left n b) =
      D.resH inf_le_right n (D.resH le_sup_right n b) := by
    rw [D.resH_comp, D.resH_comp]
  obtain ⟨z, _, hz⟩ := D.existsUnique_binary U V hex n hvan
    (D.resH le_sup_left n b) (D.resH le_sup_right n b) hcompat
  exact (hz a ⟨hU, hV⟩).trans (hz b ⟨rfl, rfl⟩).symm

variable [OrderBot L]

/-- Under purity in the preceding degree, equality is detected on any finite
cover. This is the uniqueness induction used in finite Mayer–Vietoris gluing. -/
theorem eq_of_finset_restrict_eq
    (hex : ∀ U V : L, (D.square U V).comparison.IsQuasiIso) (n : ℤ)
    (hvan : ∀ U : L, Subsingleton ((D.obj U).H (n - 1)))
    (hbot : Subsingleton ((D.obj ⊥).H n))
    {ι : Type v} (S : Finset ι) (V : ι → L) (U : L) (hU : S.sup V = U)
    (hV : ∀ i, i ∈ S → V i ≤ U)
    {a b : (D.obj U).H n}
    (hab : ∀ i (hi : i ∈ S),
      D.resH (hV i hi) n a = D.resH (hV i hi) n b) : a = b := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
    have h : U = ⊥ := hU.symm
    subst U
    exact hbot.elim a b
  | @insert i S hi ih =>
    have h : V i ⊔ S.sup V = U := (Finset.sup_insert (f := V)).symm.trans hU
    clear hU
    subst U
    apply D.eq_of_binary_restrict_eq (V i) (S.sup V) (hex _ _) n (hvan _)
    · exact hab i (Finset.mem_insert_self i S)
    · apply ih (S.sup V) rfl (fun _ hj ↦ Finset.le_sup hj)
      intro j hj
      rw [D.resH_comp, D.resH_comp]
      exact hab j (Finset.mem_insert_of_mem hj)

/-- Finite-cover gluing from Mayer–Vietoris and purity. Pairwise agreement is
enough: finite-cover uniqueness first compares the two classes on the overlap
of the last chart with the union of the preceding charts. -/
theorem existsUnique_finset_class
    (hex : ∀ U V : L, (D.square U V).comparison.IsQuasiIso) (n : ℤ)
    (hvan : ∀ U : L, Subsingleton ((D.obj U).H (n - 1)))
    (hbot : Subsingleton ((D.obj ⊥).H n))
    {ι : Type v} (S : Finset ι) (V : ι → L) (U : L) (hU : S.sup V = U)
    (hV : ∀ i, i ∈ S → V i ≤ U) (a : ∀ i, (D.obj (V i)).H n)
    (hcompat : ∀ i, i ∈ S → ∀ j, j ∈ S →
      D.resH inf_le_left n (a i) = D.resH inf_le_right n (a j)) :
    ∃! z : (D.obj U).H n, ∀ i (hi : i ∈ S), D.resH (hV i hi) n z = a i := by
  classical
  have hexists : ∃ z : (D.obj U).H n, ∀ i (hi : i ∈ S), D.resH (hV i hi) n z = a i := by
    induction S using Finset.induction_on generalizing U with
    | empty =>
      refine ⟨0, ?_⟩
      intro i hi
      simp at hi
    | @insert i S hi ih =>
      have h : V i ⊔ S.sup V = U := (Finset.sup_insert (f := V)).symm.trans hU
      clear hU
      subst U
      obtain ⟨z, hz⟩ := ih (S.sup V) rfl (fun _ hj ↦ Finset.le_sup hj)
        (fun j hj k hk ↦ hcompat j (Finset.mem_insert_of_mem hj)
          k (Finset.mem_insert_of_mem hk))
      have hpair : D.resH inf_le_left n (a i) = D.resH inf_le_right n z := by
        apply D.eq_of_finset_restrict_eq hex n hvan hbot S
          (fun j ↦ V i ⊓ V j) (V i ⊓ S.sup V)
          (Finset.sup_inf_distrib_left S V (V i)).symm
          (fun _ hj ↦ inf_le_inf_left (V i) (Finset.le_sup hj))
        intro j hj
        rw [D.resH_comp, D.resH_comp,
          ← D.resH_comp (Finset.le_sup hj) inf_le_right n z, hz j hj]
        exact hcompat i (Finset.mem_insert_self i S) j (Finset.mem_insert_of_mem hj)
      obtain ⟨w, hw, _⟩ := D.existsUnique_binary (V i) (S.sup V) (hex _ _) n (hvan _) (a i) z hpair
      refine ⟨w, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hw.1
      · rw [← D.resH_comp le_sup_right (Finset.le_sup hj) n w, hw.2]
        exact hz j hj
  obtain ⟨z, hz⟩ := hexists
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  exact D.eq_of_finset_restrict_eq hex n hvan hbot S V U hU hV
    (fun i hi ↦ (hz' i hi).trans (hz i hi).symm)

namespace Map

variable {D} {E : KComplexRestrictionSystem K L} (j : D.Map E)

/-- The morphism of Mayer–Vietoris squares induced by the complement map. -/
def squareMap (U V : L) : (D.square U V).Map (E.square U V) where
  a := j.app (U ⊔ V)
  b := j.app U
  c := j.app V
  d := j.app (U ⊓ V)
  comm_f := j.comm le_sup_left
  comm_k := j.comm inf_le_right
  comm_g := j.comm le_sup_right
  comm_h := j.comm inf_le_left

omit [OrderBot L] in
/-- Ambient and complement excision imply excision for the whole supported
restriction system. -/
theorem fiber_excision
    (hD : ∀ U V : L, (D.square U V).comparison.IsQuasiIso)
    (hE : ∀ U V : L, (E.square U V).comparison.IsQuasiIso) (U V : L) :
    (j.fiber.square U V).comparison.IsQuasiIso :=
  (j.squareMap U V).fiber_comparison_isQuasiIso (hD U V) (hE U V)

/-- Finite-cover gluing for mapping-fiber cohomology. Its excision hypothesis is
proved from the two ordinary restriction systems, rather than assumed for the
supported groups. -/
theorem existsUnique_finset_fiber_class
    (hD : ∀ U V : L, (D.square U V).comparison.IsQuasiIso)
    (hE : ∀ U V : L, (E.square U V).comparison.IsQuasiIso) (n : ℤ)
    (hvan : ∀ U : L, Subsingleton ((KComplex.fib (j.app U)).H (n - 1)))
    (hbot : Subsingleton ((KComplex.fib (j.app ⊥)).H n))
    {ι : Type v} (S : Finset ι) (V : ι → L) (U : L) (hU : S.sup V = U)
    (hV : ∀ i, i ∈ S → V i ≤ U) (a : ∀ i, (KComplex.fib (j.app (V i))).H n)
    (hcompat : ∀ i, i ∈ S → ∀ k, k ∈ S →
      j.fiber.resH inf_le_left n (a i) = j.fiber.resH inf_le_right n (a k)) :
    ∃! z : (KComplex.fib (j.app U)).H n,
      ∀ i (hi : i ∈ S), j.fiber.resH (hV i hi) n z = a i :=
  j.fiber.existsUnique_finset_class (j.fiber_excision hD hE) n hvan hbot S V U hU hV a hcompat

end Map

end KComplexRestrictionSystem

end FiniteDescent

/-! Geometric restriction systems on lattices of opens. -/

section GeometricRestrictionSystems

variable (X : Scheme.{u}) (L : Type u) [DistribLattice L]

/-- Affine covers with fixed chart indices over a lattice of ambient opens.
Monotonicity of the individual charts makes every restriction use the identity
index map, which gives strict composition at the level of complexes. -/
structure AffineOpenCoverSystem where
  open_ : LatticeHom L X.Opens
  m : ℕ
  chart : L → Fin m → X.Opens
  chart_le : ∀ U i, chart U i ≤ open_ U
  chart_affine : ∀ U i, IsAffineOpen (chart U i)
  chart_cover : ∀ U, ⨆ i, chart U i = open_ U
  chart_mono : ∀ {U V : L}, U ≤ V → ∀ i, chart U i ≤ chart V i

namespace AffineOpenCoverSystem

variable {X L} (D : AffineOpenCoverSystem X L)

/-- The finite affine cover at an open of the lattice. -/
def cover (U : L) : FinAffineCover (D.open_ U).toScheme :=
  FinAffineCover.ofOpensFamily (D.chart U) (D.chart_le U) (D.chart_affine U) (D.chart_cover U)

/-- An inclusion of lattice opens respects every fixed chart index. -/
theorem cover_restrict_le {U V : L} (h : V ≤ U) (i : Fin D.m) :
    (D.cover V).open_ i ≤ X.homOfLE (OrderHomClass.mono D.open_ h) ⁻¹ᵁ (D.cover U).open_ i := by
  intro x hx
  change (D.open_ U).ι (X.homOfLE (OrderHomClass.mono D.open_ h) x) ∈ D.chart U i
  rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  exact D.chart_mono h i hx

variable {K : Type u} [CommRing K] (sX : X ⟶ Spec (CommRingCat.of K))

private theorem pullback_eq_of_hom_eq {A B : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    {f g : A ⟶ B} (hfg : f = g) (hf : f ≫ sB = sA) (hg : g ≫ sB = sA)
    (CA : FinAffineCover A) (CB : FinAffineCover B)
    {r r' : Fin CA.m → Fin CB.m} (hrr' : r = r')
    (hr : ∀ i, CA.open_ i ≤ f ⁻¹ᵁ CB.open_ (r i))
    (hr' : ∀ i, CA.open_ i ≤ g ⁻¹ᵁ CB.open_ (r' i)) :
    pullbackChainMap hf CA CB r hr = pullbackChainMap hg CA CB r' hr' := by
  subst g
  subst r'
  rfl

/-- The actual Čech–de Rham pullback for an inclusion of lattice opens. -/
def restrictionChainMap {U V : L} (h : V ≤ U) :
    KChainMap (cechDeRhamComplex ((D.open_ U).ι ≫ sX) (D.cover U))
      (cechDeRhamComplex ((D.open_ V).ι ≫ sX) (D.cover V)) :=
  pullbackChainMap (f := X.homOfLE (OrderHomClass.mono D.open_ h))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (D.cover V) (D.cover U) id
    (D.cover_restrict_le h)

theorem restrictionChainMap_id (U : L) :
    D.restrictionChainMap sX (le_refl U) =
      KChainMap.id (cechDeRhamComplex ((D.open_ U).ι ≫ sX) (D.cover U)) := by
  exact (pullback_eq_of_hom_eq (Scheme.homOfLE_rfl X (D.open_ U)) _
    (Category.id_comp _) (D.cover U) (D.cover U) rfl _ (fun _ ↦ le_rfl)).trans
      (refinementMap_id _ _)

theorem restrictionChainMap_comp {U V W : L} (hVU : V ≤ U) (hWV : W ≤ V) :
    (D.restrictionChainMap sX hWV).comp (D.restrictionChainMap sX hVU) =
      D.restrictionChainMap sX (hWV.trans hVU) := by
  unfold restrictionChainMap
  refine (pullbackChainMap_comp _ _ (D.cover W) (D.cover V) (D.cover U)
    id (D.cover_restrict_le hWV) id (D.cover_restrict_le hVU)).trans ?_
  exact pullback_eq_of_hom_eq (Scheme.homOfLE_homOfLE X _ _) _ _
    (D.cover W) (D.cover U) rfl _ _

/-- A geometric instance of the coherent complex restriction system. -/
def restrictionSystem : KComplexRestrictionSystem K L where
  obj U := cechDeRhamComplex ((D.open_ U).ι ≫ sX) (D.cover U)
  res h := D.restrictionChainMap sX h
  res_id := D.restrictionChainMap_id sX
  res_comp := D.restrictionChainMap_comp sX

/-- An inclusion of two systems of opens, with one compatible map of chart
indices on every open. -/
structure Inclusion (E : AffineOpenCoverSystem X L) where
  open_le : ∀ U, E.open_ U ≤ D.open_ U
  index : Fin E.m → Fin D.m
  chart_le : ∀ U i, E.chart U i ≤ D.chart U (index i)

namespace Inclusion

variable {D sX} {E : AffineOpenCoverSystem X L} (j : D.Inclusion E)

theorem cover_le (U : L) (i : Fin E.m) :
    (E.cover U).open_ i ≤ X.homOfLE (j.open_le U) ⁻¹ᵁ (D.cover U).open_ (j.index i) := by
  intro x hx
  change (D.open_ U).ι (X.homOfLE (j.open_le U) x) ∈ D.chart U (j.index i)
  rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  exact j.chart_le U i hx

/-- The complement pullbacks form a morphism of the actual geometric complex
systems; naturality follows from equality of the scheme inclusions. -/
def chainMap (sX : X ⟶ Spec (CommRingCat.of K)) :
    (D.restrictionSystem sX).Map (E.restrictionSystem sX) where
  app U := pullbackChainMap (f := X.homOfLE (j.open_le U))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (E.cover U) (D.cover U) j.index (j.cover_le U)
  comm {U V} h := pullbackChainMap_square
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE])
    (D.cover U) (D.cover V) (E.cover U) (E.cover V)
    id (D.cover_restrict_le h) j.index (j.cover_le U)
    j.index (j.cover_le V) id (E.cover_restrict_le h) rfl

end Inclusion

variable [X.IsSeparated]

/-- A finite affine cover of the complement produces compatible complement
covers at every lattice open by intersecting its charts with the ambient charts. -/
def complementSystem (W : X.Opens) (CW : FinAffineCover W.toScheme) : AffineOpenCoverSystem X L := by
  refine {
    open_ := {
      toFun := fun U ↦ W ⊓ D.open_ U
      map_sup' := fun U V ↦ by rw [map_sup, inf_sup_left]
      map_inf' := fun U V ↦ by
        rw [map_inf]
        exact inf_inf_distrib_left W (D.open_ U) (D.open_ V) }
    m := D.m * CW.m
    chart := fun U i ↦ D.chart U (finProdFinEquiv.symm i).1 ⊓ CW.toAmbient (finProdFinEquiv.symm i).2
    chart_le := fun U i ↦ le_inf
      (inf_le_right.trans (CW.toAmbient_le _)) (inf_le_left.trans (D.chart_le U _))
    chart_affine := fun U i ↦ (D.chart_affine U _).inf (CW.toAmbient_isAffine _)
    chart_cover := ?_
    chart_mono := fun h i ↦ inf_le_inf_right _ (D.chart_mono h _) }
  intro U
  apply le_antisymm
  · exact iSup_le fun i ↦ le_inf
      (inf_le_right.trans (CW.toAmbient_le _)) (inf_le_left.trans (D.chart_le U _))
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, D.chart U i by rw [D.chart_cover]; exact hx.2)
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp
      (show x ∈ ⨆ k, CW.toAmbient k by rw [CW.toAmbient_iSup]; exact hx.1)
    apply Opens.mem_iSup.mpr
    refine ⟨finProdFinEquiv (i, k), ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨hi, hk⟩

/-- The chart-index projection realizes the open-complement inclusion. -/
def complementInclusion (W : X.Opens) (CW : FinAffineCover W.toScheme) :
    D.Inclusion (D.complementSystem W CW) where
  open_le _ := inf_le_right
  index i := (finProdFinEquiv.symm i).1
  chart_le _ _ := inf_le_left

end AffineOpenCoverSystem

variable {X} {β : Type u} [SemilatticeInf β]

/-- The ambient open represented by a lower set of affine basis elements. -/
def finiteBasisOpen (B : InfHom β X.Opens) (S : LowerSet β) : X.Opens :=
  ⨆ b ∈ S, B b

theorem finiteBasisOpen_sup (B : InfHom β X.Opens) (S T : LowerSet β) :
    finiteBasisOpen B (S ⊔ T) = finiteBasisOpen B S ⊔ finiteBasisOpen B T := by
  apply Opens.ext
  ext x
  change x ∈ finiteBasisOpen B (S ⊔ T) ↔ x ∈ finiteBasisOpen B S ∨ x ∈ finiteBasisOpen B T
  simp only [finiteBasisOpen, Opens.mem_iSup]
  constructor
  · rintro ⟨b, hb, hx⟩
    rcases hb with hb | hb
    · exact Or.inl ⟨b, hb, hx⟩
    · exact Or.inr ⟨b, hb, hx⟩
  · rintro (⟨b, hb, hx⟩ | ⟨b, hb, hx⟩)
    · exact ⟨b, Or.inl hb, hx⟩
    · exact ⟨b, Or.inr hb, hx⟩

theorem finiteBasisOpen_inf (B : InfHom β X.Opens) (S T : LowerSet β) :
    finiteBasisOpen B (S ⊓ T) = finiteBasisOpen B S ⊓ finiteBasisOpen B T := by
  apply Opens.ext
  ext x
  change x ∈ finiteBasisOpen B (S ⊓ T) ↔ x ∈ finiteBasisOpen B S ∧ x ∈ finiteBasisOpen B T
  simp only [finiteBasisOpen, Opens.mem_iSup]
  constructor
  · rintro ⟨b, hb, hx⟩
    exact ⟨⟨b, hb.1, hx⟩, ⟨b, hb.2, hx⟩⟩
  · rintro ⟨⟨b, hb, hxb⟩, ⟨c, hc, hxc⟩⟩
    refine ⟨b ⊓ c, ⟨S.lower inf_le_left hb, T.lower inf_le_right hc⟩, ?_⟩
    rw [map_inf]
    exact ⟨hxb, hxc⟩

/-- Finite unions of basis elements, with intersection represented on the same
finite index set. -/
def finiteBasisOpenHom (B : InfHom β X.Opens) : LatticeHom (LowerSet β) X.Opens where
  toFun := finiteBasisOpen B
  map_sup' := finiteBasisOpen_sup B
  map_inf' := finiteBasisOpen_inf B

/-- A principal lower set represents exactly its generating basis open. -/
theorem finiteBasisOpen_principal (B : InfHom β X.Opens) (b : β) :
    finiteBasisOpen B (LowerSet.Iic b) = B b := by
  apply le_antisymm
  · exact iSup_le fun a ↦ iSup_le fun ha ↦ OrderHomClass.mono B ha
  · exact le_iSup_of_le b (le_iSup_of_le le_rfl le_rfl)

theorem finiteBasisOpen_bot (B : InfHom β X.Opens) : finiteBasisOpen B ⊥ = ⊥ := by
  simp [finiteBasisOpen]

variable [Fintype β]

/-- A finite affine intersection basis gives compatible covers on every finite
union of its elements. Inactive indices are represented by the empty affine
open, so restriction maps always keep the same indices. -/
def finiteBasisCoverSystem (B : InfHom β X.Opens) (hB : ∀ b, IsAffineOpen (B b)) :
    AffineOpenCoverSystem X (LowerSet β) := by
  classical
  let e := Fintype.equivFin β
  refine {
    open_ := finiteBasisOpenHom B
    m := Fintype.card β
    chart := fun S i ↦ if e.symm i ∈ S then B (e.symm i) else ⊥
    chart_le := ?_
    chart_affine := ?_
    chart_cover := ?_
    chart_mono := ?_ }
  · intro S i
    split_ifs with hi
    · exact le_iSup_of_le (e.symm i) (le_iSup_of_le hi le_rfl)
    · exact bot_le
  · intro S i
    split_ifs
    · exact hB _
    · exact isAffineOpen_bot X
  · intro S
    apply le_antisymm
    · apply iSup_le
      intro i
      split_ifs with hi
      · exact le_iSup_of_le (e.symm i) (le_iSup_of_le hi le_rfl)
      · exact bot_le
    · change (⨆ b ∈ S, B b) ≤ _
      apply iSup_le
      intro b
      apply iSup_le
      intro hb
      exact le_iSup_of_le (e b) (by simp only [e.symm_apply_apply, ite_eq_left hb]; exact le_rfl)
  · intro S T hST i
    by_cases hi : e.symm i ∈ S
    · rw [ite_eq_left hi, ite_eq_left (show e.symm i ∈ T from hST hi)]
    · rw [ite_eq_right hi]
      exact bot_le

end GeometricRestrictionSystems

section FiniteAffineIntersectionBasis

/-- Nonempty collections of chart indices. Union corresponds to intersection
of the associated affine opens. -/
abbrev AffineChartFace (m : ℕ) := {s : Finset (Fin m) // s.Nonempty}

instance affineChartFaceSemilatticeSup (m : ℕ) : SemilatticeSup (AffineChartFace m) where
  toPartialOrder := inferInstance
  sup s t := ⟨s.val ∪ t.val, s.property.mono Finset.subset_union_left⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ hs ht := Finset.union_subset hs ht

/-- The finite indexing semilattice of affine intersections, in the universe
of the ambient scheme. -/
abbrev AffineIntersectionIndex (m : ℕ) := ULift.{u} (OrderDual (AffineChartFace m))

variable {X : Scheme.{u}} (V : FinAffineCover X)

/-- Taking intersections is a meet homomorphism on chart faces. -/
def affineIntersectionHom : InfHom (AffineIntersectionIndex.{u} V.m) X.Opens where
  toFun s := s.down.val.inf V.open_
  map_inf' _ _ := Finset.inf_union

/-- The lattice label of one of the original affine charts. -/
def affineChartLabel (i : Fin V.m) : LowerSet (AffineIntersectionIndex.{u} V.m) :=
  LowerSet.Iic ⟨⟨{i}, Finset.singleton_nonempty i⟩⟩

theorem affineIntersection_open_chart (i : Fin V.m) :
    finiteBasisOpen (affineIntersectionHom V) (affineChartLabel V i) = V.open_ i := by
  rw [affineChartLabel, finiteBasisOpen_principal]
  exact Finset.inf_singleton

theorem affineIntersection_open_top : finiteBasisOpen (affineIntersectionHom V) ⊤ = ⊤ := by
  apply le_antisymm le_top
  rw [← V.covers]
  apply iSup_le
  intro i
  rw [← affineIntersection_open_chart V i]
  exact OrderHomClass.mono (finiteBasisOpenHom (affineIntersectionHom V)) le_top

variable [X.IsSeparated]

theorem affineIntersectionHom_isAffine (s : AffineIntersectionIndex.{u} V.m) :
    IsAffineOpen (affineIntersectionHom V s) := by
  change IsAffineOpen (s.down.val.inf V.open_)
  rw [Finset.inf_eq_iInf]
  exact IsAffineOpen.biInf (s.down.val : Set (Fin V.m)) s.down.val.finite_toSet
    s.down.property (fun i _ ↦ V.isAffine i)

/-- The geometric cover system constructed from an arbitrary finite affine cover. -/
def affineIntersectionCoverSystem :
    AffineOpenCoverSystem X (LowerSet (AffineIntersectionIndex.{u} V.m)) :=
  finiteBasisCoverSystem (affineIntersectionHom V) (affineIntersectionHom_isAffine V)

end FiniteAffineIntersectionBasis

section GeometricExcisionTransport

variable {K : Type u} [CommRing K]

/-- A vertexwise quasi-isomorphism transports the homotopy-cartesian property
of a commuting square. -/
theorem KChainSquare.Map.comparison_isQuasiIso_of_target
    {S T : KChainSquare.{u, v} K} (j : S.Map T)
    (ha : j.a.IsQuasiIso) (hb : j.b.IsQuasiIso)
    (hc : j.c.IsQuasiIso) (hd : j.d.IsQuasiIso)
    (hT : T.comparison.IsQuasiIso) : S.comparison.IsQuasiIso := by
  have htop := KComplex.fibMap_isQuasiIso j.a j.b j.comm_f.symm ha hb
  have hbot := KComplex.fibMap_isQuasiIso j.c j.d j.comm_k.symm hc hd
  intro n
  have hcomp := congrArg (fun f ↦ f.mapH n) j.comparison_comm
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at hcomp
  have hbij : Function.Bijective
      ((j.bottomFiberMap.mapH n).comp (S.comparison.mapH n)) := by
    rw [hcomp]
    exact (hT n).comp (htop n)
  exact (Function.Bijective.of_comp_iff' (hbot n) _).mp hbij

/-- Pulling back a finite affine cover along a scheme isomorphism. -/
def regularImmersionCoverPullbackIso {A B : Scheme.{u}} (e : A ≅ B) (C : FinAffineCover B) :
    FinAffineCover A where
  m := C.m
  open_ i := e.hom ⁻¹ᵁ C.open_ i
  isAffine i := by
    rw [← e.hom.isAffineOpen_iff_of_isOpenImmersion,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_of_isIso, top_inf_eq]
    exact C.isAffine i
  covers := by
    apply Opens.ext
    ext x
    change x ∈ ⨆ i, e.hom ⁻¹ᵁ C.open_ i ↔ True
    simp only [Opens.mem_iSup, iff_true]
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
      (show e.hom x ∈ ⨆ i, C.open_ i by rw [C.covers]; trivial)
    exact ⟨i, hi⟩

/-- The corresponding pullback of Čech complexes is a quasi-isomorphism. -/
theorem regularImmersionCoverPullbackIso_isQuasiIso {A B : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    (e : A ≅ B) (he : e.hom ≫ sB = sA) (C : FinAffineCover B) :
    (pullbackChainMap he (regularImmersionCoverPullbackIso e C) C id (fun _ ↦ le_rfl)).IsQuasiIso := by
  let C' := regularImmersionCoverPullbackIso e C
  have he' : e.inv ≫ sA = sB := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hinv : ∀ i, C.open_ i ≤ e.inv ⁻¹ᵁ C'.open_ i := by
    intro i x hx
    change e.hom (e.inv x) ∈ C.open_ i
    rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
    exact hx
  let φ := pullbackChainMap he C' C id (fun _ ↦ le_rfl)
  let ψ := pullbackChainMap he' C C' id hinv
  have hψφ : ψ.comp φ = KChainMap.id (cechDeRhamComplex sB C) := by
    refine (pullbackChainMap_comp he' he C C' C id hinv id (fun _ ↦ le_rfl)).trans ?_
    exact (AffineOpenCoverSystem.pullback_eq_of_hom_eq e.inv_hom_id _
      (Category.id_comp sB) C C rfl _ (fun _ ↦ le_rfl)).trans (refinementMap_id sB C)
  have hφψ : φ.comp ψ = KChainMap.id (cechDeRhamComplex sA C') := by
    refine (pullbackChainMap_comp he he' C' C C' id (fun _ ↦ le_rfl) id hinv).trans ?_
    exact (AffineOpenCoverSystem.pullback_eq_of_hom_eq e.hom_inv_id _
      (Category.id_comp sA) C' C' rfl _ (fun _ ↦ le_rfl)).trans (refinementMap_id sA C')
  intro n
  constructor
  · apply Function.LeftInverse.injective (g := ψ.mapH n)
    intro x
    have h := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ n).symm x
    rw [hψφ, KChainMap.mapH_id] at h
    exact h
  · apply Function.RightInverse.surjective (g := ψ.mapH n)
    intro y
    have h := LinearMap.congr_fun (KChainMap.mapH_comp φ ψ n).symm y
    rw [hφψ, KChainMap.mapH_id] at h
    exact h

/-- Identifying an open of an open subscheme with its image in the ambient scheme. -/
def regularImmersionNestedOpenIso {X : Scheme.{u}} (W P : X.Opens)
    (O : W.toScheme.Opens) (hO : W.ι ''ᵁ O = P) : O.toScheme ≅ P.toScheme :=
  IsOpenImmersion.isoOfRangeEq (O.ι ≫ W.ι) P.ι (by
    have hr : (O.ι ≫ W.ι).opensRange = P.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
        Scheme.Opens.opensRange_ι, hO]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun V : X.Opens ↦ (V : Set X)) hr).trans (Scheme.Hom.coe_opensRange _)))

theorem regularImmersionNestedOpenIso_fac {X : Scheme.{u}} (W P : X.Opens)
    (O : W.toScheme.Opens) (hO : W.ι ''ᵁ O = P) :
    (regularImmersionNestedOpenIso W P O hO).hom ≫ P.ι = O.ι ≫ W.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

end GeometricExcisionTransport

section GeometricExcision

variable {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
variable {L : Type u} [DistribLattice L]

/-- The concrete restriction system satisfies Mayer–Vietoris for every pair
of lattice labels. No excision data are required from the caller. -/
theorem AffineOpenCoverSystem.restrictionSystem_excision
    (D : AffineOpenCoverSystem X L) (sX : X ⟶ Spec (CommRingCat.of K)) (U V : L) :
    ((D.restrictionSystem sX).square U V).comparison.IsQuasiIso := by
  let W := D.open_ (U ⊔ V)
  let Ua := W.ι ⁻¹ᵁ D.open_ U
  let Va := W.ι ⁻¹ᵁ D.open_ V
  have hU : D.open_ U ≤ W := OrderHomClass.mono D.open_ le_sup_left
  have hV : D.open_ V ≤ W := OrderHomClass.mono D.open_ le_sup_right
  have hUV : Ua ⊔ Va = ⊤ := by
    apply Opens.ext
    ext x
    change (x.val ∈ D.open_ U ∨ x.val ∈ D.open_ V) ↔ True
    constructor
    · intro _; trivial
    · intro _
      have hx := x.property
      change x.val ∈ D.open_ (U ⊔ V) at hx
      rwa [map_sup] at hx
  have hUa : W.ι ''ᵁ Ua = D.open_ U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr hU]
  have hVa : W.ι ''ᵁ Va = D.open_ V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr hV]
  have hUVa : W.ι ''ᵁ (Ua ⊓ Va) = D.open_ (U ⊓ V) := by
    change W.ι ''ᵁ (W.ι ⁻¹ᵁ (D.open_ U ⊓ D.open_ V)) = _
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (inf_le_left.trans hU), map_inf]
  let eU := regularImmersionNestedOpenIso W (D.open_ U) Ua hUa
  let eV := regularImmersionNestedOpenIso W (D.open_ V) Va hVa
  let eI := regularImmersionNestedOpenIso W (D.open_ (U ⊓ V)) (Ua ⊓ Va) hUVa
  have heU : eU.hom ≫ (D.open_ U).ι = Ua.ι ≫ W.ι :=
    regularImmersionNestedOpenIso_fac _ _ _ _
  have heV : eV.hom ≫ (D.open_ V).ι = Va.ι ≫ W.ι :=
    regularImmersionNestedOpenIso_fac _ _ _ _
  have heI : eI.hom ≫ (D.open_ (U ⊓ V)).ι = (Ua ⊓ Va).ι ≫ W.ι :=
    regularImmersionNestedOpenIso_fac _ _ _ _
  have heUW : eU.hom ≫ X.homOfLE hU = Ua.ι := by
    rw [← cancel_mono W.ι, Category.assoc, Scheme.homOfLE_ι, heU]
  have heVW : eV.hom ≫ X.homOfLE hV = Va.ι := by
    rw [← cancel_mono W.ι, Category.assoc, Scheme.homOfLE_ι, heV]
  have heIU : eI.hom ≫ X.homOfLE (OrderHomClass.mono D.open_ inf_le_left) =
      W.toScheme.homOfLE (inf_le_left : Ua ⊓ Va ≤ Ua) ≫ eU.hom := by
    rw [← cancel_mono (D.open_ U).ι, Category.assoc, Category.assoc,
      Scheme.homOfLE_ι, heI, heU, ← Category.assoc, Scheme.homOfLE_ι]
  have heIV : eI.hom ≫ X.homOfLE (OrderHomClass.mono D.open_ inf_le_right) =
      W.toScheme.homOfLE (inf_le_right : Ua ⊓ Va ≤ Va) ≫ eV.hom := by
    rw [← cancel_mono (D.open_ V).ι, Category.assoc, Category.assoc,
      Scheme.homOfLE_ι, heI, heV, ← Category.assoc, Scheme.homOfLE_ι]
  let CU := regularImmersionCoverPullbackIso eU (D.cover U)
  let CV := regularImmersionCoverPullbackIso eV (D.cover V)
  let CI := regularImmersionCoverPullbackIso eI (D.cover (U ⊓ V))
  let Q : ExcisionCoverQuad Ua Va := {
    CovX := D.cover (U ⊔ V)
    CovU := CU
    CovV := CV
    CovUV := CI
    ρX := id
    hρX := fun i x hx ↦ by
      have h := D.cover_restrict_le (le_sup_left : U ≤ U ⊔ V) i hx
      change Ua.ι x ∈ (D.cover (U ⊔ V)).open_ i
      rw [← heUW]
      exact h
    πV := id
    hπV := fun i x hx ↦ by
      have h := D.cover_restrict_le (le_sup_right : V ≤ U ⊔ V) i hx
      change Va.ι x ∈ (D.cover (U ⊔ V)).open_ i
      rw [← heVW]
      exact h
    ρV := id
    hρV := fun i x hx ↦ by
      have h := D.cover_restrict_le (inf_le_right : U ⊓ V ≤ V) i hx
      change eV.hom (W.toScheme.homOfLE (inf_le_right : Ua ⊓ Va ≤ Va) x) ∈
        (D.cover V).open_ i
      rw [← Scheme.Hom.comp_apply, ← heIV, Scheme.Hom.comp_apply]
      exact h
    πUV := id
    hπUV := fun i x hx ↦ by
      have h := D.cover_restrict_le (inf_le_left : U ⊓ V ≤ U) i hx
      change eU.hom (W.toScheme.homOfLE (inf_le_left : Ua ⊓ Va ≤ Ua) x) ∈
        (D.cover U).open_ i
      rw [← Scheme.Hom.comp_apply, ← heIU, Scheme.Hom.comp_apply]
      exact h
    hidx := rfl }
  have hsU : eU.hom ≫ (D.open_ U).ι ≫ sX = Ua.ι ≫ W.ι ≫ sX := by
    rw [← Category.assoc, heU, Category.assoc]
  have hsV : eV.hom ≫ (D.open_ V).ι ≫ sX = Va.ι ≫ W.ι ≫ sX := by
    rw [← Category.assoc, heV, Category.assoc]
  have hsI : eI.hom ≫ (D.open_ (U ⊓ V)).ι ≫ sX = (Ua ⊓ Va).ι ≫ W.ι ≫ sX := by
    rw [← Category.assoc, heI, Category.assoc]
  let φU := pullbackChainMap hsU CU (D.cover U) id (fun _ ↦ le_rfl)
  let φV := pullbackChainMap hsV CV (D.cover V) id (fun _ ↦ le_rfl)
  let φI := pullbackChainMap hsI CI (D.cover (U ⊓ V)) id (fun _ ↦ le_rfl)
  let j : ((D.restrictionSystem sX).square U V).Map (Q.toChainSquare (W.ι ≫ sX)) := {
    a := KChainMap.id _
    b := φU
    c := φV
    d := φI
    comm_f := by
      change φU.comp (D.restrictionChainMap sX le_sup_left) =
        (pullbackChainMap rfl CU (D.cover (U ⊔ V)) id Q.hρX).comp (KChainMap.id _)
      rw [KChainMap.comp_id]
      refine (pullbackChainMap_comp hsU
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        CU (D.cover U) (D.cover (U ⊔ V)) id (fun _ ↦ le_rfl)
        id (D.cover_restrict_le le_sup_left)).trans ?_
      exact AffineOpenCoverSystem.pullback_eq_of_hom_eq heUW _ rfl
        CU (D.cover (U ⊔ V)) rfl _ Q.hρX
    comm_g := by
      change φV.comp (D.restrictionChainMap sX le_sup_right) =
        (pullbackChainMap rfl CV (D.cover (U ⊔ V)) id Q.hπV).comp (KChainMap.id _)
      rw [KChainMap.comp_id]
      refine (pullbackChainMap_comp hsV
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        CV (D.cover V) (D.cover (U ⊔ V)) id (fun _ ↦ le_rfl)
        id (D.cover_restrict_le le_sup_right)).trans ?_
      exact AffineOpenCoverSystem.pullback_eq_of_hom_eq heVW _ rfl
        CV (D.cover (U ⊔ V)) rfl _ Q.hπV
    comm_h := by
      exact pullbackChainMap_square
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hsU hsI
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) heIU
        (D.cover U) (D.cover (U ⊓ V)) CU CI id (D.cover_restrict_le inf_le_left)
        id (fun _ ↦ le_rfl) id (fun _ ↦ le_rfl) id Q.hπUV rfl
    comm_k := by
      exact pullbackChainMap_square
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hsV hsI
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) heIV
        (D.cover V) (D.cover (U ⊓ V)) CV CI id (D.cover_restrict_le inf_le_right)
        id (fun _ ↦ le_rfl) id (fun _ ↦ le_rfl) id Q.hρV rfl }
  exact j.comparison_isQuasiIso_of_target
    (fun n ↦ by
      change Function.Bijective
        ((KChainMap.id (cechDeRhamComplex (W.ι ≫ sX) (D.cover (U ⊔ V)))).mapH n)
      rw [KChainMap.mapH_id]
      exact Function.bijective_id)
    (regularImmersionCoverPullbackIso_isQuasiIso eU hsU (D.cover U))
    (regularImmersionCoverPullbackIso_isQuasiIso eV hsV (D.cover V))
    (regularImmersionCoverPullbackIso_isQuasiIso eI hsI (D.cover (U ⊓ V)))
    (Q.comparison_isQuasiIso (W.ι ≫ sX) hUV)

end GeometricExcision

section FiniteUnionPurity

variable {K : Type u} [CommRing K] {β : Type u} [SemilatticeInf β]
variable (D : KComplexRestrictionSystem K (LowerSet β))

/-- Purity on a meet-stable basis propagates to its finite unions. The overlap
with the last basis open is a union with fewer members, also in degree `n - 1`. -/
theorem KComplexRestrictionSystem.vanish_iSup_principal
    (hex : ∀ U V, (D.square U V).comparison.IsQuasiIso) (N : ℤ)
    (hbot : ∀ n, n < N → Subsingleton ((D.obj ⊥).H n))
    (hbase : ∀ b : β, ∀ n, n < N → Subsingleton ((D.obj (LowerSet.Iic b)).H n))
    (m : ℕ) (b : Fin m → β) (n : ℤ) (hn : n < N) :
    Subsingleton ((D.obj (⨆ i, LowerSet.Iic (b i))).H n) := by
  induction m generalizing n with
  | zero =>
    simpa only [iSup_of_empty] using hbot n hn
  | succ m ih =>
    have hcov : (⨆ i : Fin (m + 1), LowerSet.Iic (b i)) =
        LowerSet.Iic (b 0) ⊔ ⨆ i : Fin m, LowerSet.Iic (b i.succ) := by
      apply le_antisymm
      · refine iSup_le fun i ↦ ?_
        refine Fin.cases le_sup_left (fun k ↦ ?_) i
        exact (le_iSup (fun j : Fin m ↦ LowerSet.Iic (b j.succ)) k).trans le_sup_right
      · exact sup_le (le_iSup (fun j : Fin (m + 1) ↦ LowerSet.Iic (b j)) 0)
          (iSup_le fun i ↦ le_iSup (fun j : Fin (m + 1) ↦ LowerSet.Iic (b j)) i.succ)
    rw [hcov]
    have hmeet : LowerSet.Iic (b 0) ⊓ (⨆ i : Fin m, LowerSet.Iic (b i.succ)) =
        ⨆ i : Fin m, LowerSet.Iic (b 0 ⊓ b i.succ) := by
      rw [inf_iSup_eq]
      simp only [← LowerSet.Iic_inf]
    have hi : Subsingleton
        ((D.obj (LowerSet.Iic (b 0) ⊓ ⨆ i : Fin m, LowerSet.Iic (b i.succ))).H (n - 1)) := by
      rw [hmeet]
      exact ih (fun i ↦ b 0 ⊓ b i.succ) (n - 1) (by omega)
    refine ⟨fun a a' ↦ D.eq_of_binary_restrict_eq _ _ (hex _ _) n hi ?_ ?_⟩
    · exact (hbase (b 0) n hn).elim _ _
    · exact (ih (fun i ↦ b i.succ) n hn).elim _ _

/-- For a finite intersection basis, local purity implies purity on every
union represented by a lower set. -/
theorem KComplexRestrictionSystem.vanish_lowerSet [Fintype β]
    (hex : ∀ U V, (D.square U V).comparison.IsQuasiIso) (N : ℤ)
    (hbot : ∀ n, n < N → Subsingleton ((D.obj ⊥).H n))
    (hbase : ∀ b : β, ∀ n, n < N → Subsingleton ((D.obj (LowerSet.Iic b)).H n))
    (S : LowerSet β) (n : ℤ) (hn : n < N) : Subsingleton ((D.obj S).H n) := by
  classical
  let e := Fintype.equivFin S
  let b : Fin (Fintype.card S) → β := fun i ↦ (e.symm i).val
  have hS : (⨆ i, LowerSet.Iic (b i)) = S := by
    apply le_antisymm
    · refine iSup_le fun i x hx ↦ ?_
      exact S.lower hx (e.symm i).property
    · intro x hx
      apply LowerSet.mem_iSup_iff.mpr
      refine ⟨e ⟨x, hx⟩, ?_⟩
      change x ≤ (e.symm (e ⟨x, hx⟩)).val
      simp only [e.symm_apply_apply, le_refl]
  rw [← hS]
  exact D.vanish_iSup_principal hex N hbot hbase _ b n hn

end FiniteUnionPurity

section GeometricSupportedGluing

variable {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
variable {L : Type u} [DistribLattice L]
variable {D E : AffineOpenCoverSystem X L}

namespace AffineOpenCoverSystem.Inclusion

variable (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K))

/-- Supported cohomology of the actual pair of open subschemes at a lattice label. -/
abbrev Support (U : L) (n : ℤ) :=
  H_dR_support (j := X.homOfLE (j.open_le U))
    (sX := (D.open_ U).ι ≫ sX) (sU := (E.open_ U).ι ≫ sX)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) ⟨D.cover U⟩ ⟨E.cover U⟩ n

/-- Canonical cover transport from the coherent mapping-fiber model. -/
def supportEquiv (U : L) (n : ℤ) :
    (((j.chainMap sX).fiber.obj U).H n) ≃ₗ[K] j.Support sX U n :=
  H_dR_support_equiv (j := X.homOfLE (j.open_le U))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) ⟨D.cover U⟩ ⟨E.cover U⟩
    (D.cover U) (E.cover U) j.index (j.cover_le U) n

/-- Geometric restriction on supported cohomology, using the coherent covers. -/
def supportRestrict {U V : L} (h : V ≤ U) (n : ℤ) :
    j.Support sX U n →ₗ[K] j.Support sX V n :=
  (j.supportEquiv sX V n).toLinearMap.comp
    (((j.chainMap sX).fiber.resH h n).comp (j.supportEquiv sX U n).symm.toLinearMap)

theorem supportRestrict_equiv {U V : L} (h : V ≤ U) (n : ℤ)
    (a : ((j.chainMap sX).fiber.obj U).H n) :
    j.supportRestrict sX h n (j.supportEquiv sX U n a) =
      j.supportEquiv sX V n ((j.chainMap sX).fiber.resH h n a) := by
  simp only [supportRestrict, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

theorem supportRestrict_comp {U V W : L} (hVU : V ≤ U) (hWV : W ≤ V) (n : ℤ)
    (a : j.Support sX U n) :
    j.supportRestrict sX hWV n (j.supportRestrict sX hVU n a) =
      j.supportRestrict sX (hWV.trans hVU) n a := by
  simp only [supportRestrict, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, KComplexRestrictionSystem.resH_comp]

/-- A pair with empty support has zero supported cohomology in every degree. -/
theorem support_subsingleton_of_open_eq (U : L) (h : E.open_ U = D.open_ U) (n : ℤ) :
    Subsingleton (j.Support sX U n) := by
  have : IsIso (X.homOfLE (j.open_le U)) :=
    ⟨X.homOfLE h.ge,
      by rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl],
      by rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl]⟩
  exact H_dR_support_vanish_of_isIso _ _ _ n

variable [OrderBot L]

/-- Geometric finite-cover gluing in `H_dR_support`. The Mayer–Vietoris maps
come from the ambient and complement Čech complexes. -/
theorem existsUnique_gluedSupportClass (n : ℤ)
    (hvan : ∀ U : L, Subsingleton (j.Support sX U (n - 1)))
    (hbot : Subsingleton (j.Support sX ⊥ n))
    {ι : Type u} (S : Finset ι) (V : ι → L) (U : L) (hU : S.sup V = U)
    (hV : ∀ i, i ∈ S → V i ≤ U) (a : ∀ i, j.Support sX (V i) n)
    (hcompat : ∀ i, i ∈ S → ∀ k, k ∈ S →
      j.supportRestrict sX inf_le_left n (a i) =
        j.supportRestrict sX inf_le_right n (a k)) :
    ∃! z : j.Support sX U n,
      ∀ i (hi : i ∈ S), j.supportRestrict sX (hV i hi) n z = a i := by
  have hvan' : ∀ U : L, Subsingleton (((j.chainMap sX).fiber.obj U).H (n - 1)) :=
    fun U ↦ @Equiv.subsingleton _ _ (j.supportEquiv sX U (n - 1)).toEquiv (hvan U)
  have hbot' : Subsingleton (((j.chainMap sX).fiber.obj ⊥).H n) :=
    @Equiv.subsingleton _ _ (j.supportEquiv sX ⊥ n).toEquiv hbot
  let a' := fun i ↦ (j.supportEquiv sX (V i) n).symm (a i)
  have hcompat' : ∀ i, i ∈ S → ∀ k, k ∈ S →
      (j.chainMap sX).fiber.resH inf_le_left n (a' i) =
        (j.chainMap sX).fiber.resH inf_le_right n (a' k) := by
    intro i hi k hk
    apply (j.supportEquiv sX (V i ⊓ V k) n).injective
    rw [← j.supportRestrict_equiv, ← j.supportRestrict_equiv]
    simpa only [a', LinearEquiv.apply_symm_apply] using hcompat i hi k hk
  obtain ⟨z, hz, hunique⟩ := (j.chainMap sX).fiber.existsUnique_finset_class
    ((j.chainMap sX).fiber_excision
      (D.restrictionSystem_excision sX) (E.restrictionSystem_excision sX))
    n hvan' hbot' S V U hU hV a' hcompat'
  refine ⟨j.supportEquiv sX U n z, ?_, ?_⟩
  · intro i hi
    rw [j.supportRestrict_equiv, hz i hi]
    exact (j.supportEquiv sX (V i) n).apply_symm_apply (a i)
  · intro z' hz'
    apply (j.supportEquiv sX U n).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply hunique
    intro i hi
    apply (j.supportEquiv sX (V i) n).injective
    rw [← j.supportRestrict_equiv, LinearEquiv.apply_symm_apply]
    exact (hz' i hi).trans ((j.supportEquiv sX (V i) n).apply_symm_apply (a i)).symm

variable (n : ℤ) (hvan : ∀ U : L, Subsingleton (j.Support sX U (n - 1)))
variable (hbot : Subsingleton (j.Support sX ⊥ n))
variable {ι : Type u} (S : Finset ι) (V : ι → L) (U : L) (hU : S.sup V = U)
variable (hV : ∀ i, i ∈ S → V i ≤ U) (a : ∀ i, j.Support sX (V i) n)
variable (hcompat : ∀ i, i ∈ S → ∀ k, k ∈ S →
  j.supportRestrict sX inf_le_left n (a i) = j.supportRestrict sX inf_le_right n (a k))

/-- The uniquely glued supported class. For a regular immersion, take
`n = 2 * (c + 1)` and `a` to be the normalized local fundamental classes. -/
def gluedFundamentalClass : j.Support sX U n :=
  (j.existsUnique_gluedSupportClass sX n hvan hbot S V U hU hV a hcompat).exists.choose

theorem gluedFundamentalClass_restrict (i : ι) (hi : i ∈ S) :
    j.supportRestrict sX (hV i hi) n
      (j.gluedFundamentalClass sX n hvan hbot S V U hU hV a hcompat) = a i :=
  (j.existsUnique_gluedSupportClass sX n hvan hbot S V U hU hV a hcompat).exists.choose_spec i hi

/-- The ambient de Rham image of the glued supported class. -/
def gluedFundamentalClass_to_H_dR : H_dR ((D.open_ U).ι ≫ sX) ⟨D.cover U⟩ n :=
  H_dR_support_to_H_dR (j := X.homOfLE (j.open_le U))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) ⟨D.cover U⟩ ⟨E.cover U⟩ n
    (j.gluedFundamentalClass sX n hvan hbot S V U hU hV a hcompat)

/-- The ambient image of the glued class vanishes on the complement. -/
theorem pullback_gluedFundamentalClass_to_H_dR :
    H_dR_pullback (f := X.homOfLE (j.open_le U))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) ⟨E.cover U⟩ ⟨D.cover U⟩ n
      (j.gluedFundamentalClass_to_H_dR sX n hvan hbot S V U hU hV a hcompat) = 0 :=
  H_dR_pullback_support_to_H_dR _ _ _ _ _

end AffineOpenCoverSystem.Inclusion

end GeometricSupportedGluing

section GeometricBasisPurity

variable {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
variable {β : Type u} [SemilatticeInf β] [Fintype β]
variable {D E : AffineOpenCoverSystem X (LowerSet β)}

/-- In a geometric restriction system on a finite intersection basis, purity
on the basis implies purity on all finite unions. -/
theorem AffineOpenCoverSystem.Inclusion.support_vanish_lowerSet
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K))
    (hbot : E.open_ ⊥ = D.open_ ⊥) (N : ℤ)
    (hbase : ∀ b : β, ∀ n, n < N → Subsingleton (j.Support sX (LowerSet.Iic b) n))
    (S : LowerSet β) (n : ℤ) (hn : n < N) : Subsingleton (j.Support sX S n) := by
  have hraw := (j.chainMap sX).fiber.vanish_lowerSet
    ((j.chainMap sX).fiber_excision
      (D.restrictionSystem_excision sX) (E.restrictionSystem_excision sX)) N
    (fun d _ ↦ @Equiv.subsingleton _ _ (j.supportEquiv sX ⊥ d).toEquiv
      (j.support_subsingleton_of_open_eq sX ⊥ hbot d))
    (fun b d hd ↦ @Equiv.subsingleton _ _ (j.supportEquiv sX (LowerSet.Iic b) d).toEquiv
      (hbase b d hd)) S n hn
  exact @Equiv.subsingleton _ _ (j.supportEquiv sX S n).symm.toEquiv hraw

/-- Finite geometric gluing with purity assumed only on affine intersections,
and proved for the intermediate unions by Mayer–Vietoris induction. -/
theorem AffineOpenCoverSystem.Inclusion.existsUnique_gluedSupportClass_of_basis
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K))
    (hbot : E.open_ ⊥ = D.open_ ⊥) (n : ℤ)
    (hbase : ∀ b : β, ∀ d, d < n → Subsingleton (j.Support sX (LowerSet.Iic b) d))
    {ι : Type u} (S : Finset ι) (V : ι → LowerSet β) (U : LowerSet β) (hU : S.sup V = U)
    (hV : ∀ i, i ∈ S → V i ≤ U) (a : ∀ i, j.Support sX (V i) n)
    (hcompat : ∀ i, i ∈ S → ∀ k, k ∈ S →
      j.supportRestrict sX inf_le_left n (a i) =
        j.supportRestrict sX inf_le_right n (a k)) :
    ∃! z : j.Support sX U n,
      ∀ i (hi : i ∈ S), j.supportRestrict sX (hV i hi) n z = a i :=
  j.existsUnique_gluedSupportClass sX n
    (fun T ↦ j.support_vanish_lowerSet sX hbot n hbase T (n - 1) (by omega))
    (j.support_subsingleton_of_open_eq sX ⊥ hbot n) S V U hU hV a hcompat

end GeometricBasisPurity

section GeometricGlobalSupport

variable {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
variable {L : Type u} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

/-- Transport from the top-open model to the requested ambient scheme and
its open complement, allowing any finite affine cover witnesses. -/
def AffineOpenCoverSystem.Inclusion.globalSupportEquiv
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K))
    (U : L) (W : X.Opens) (hD : D.open_ U = ⊤) (hE : E.open_ U = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme)) (n : ℤ) :
    j.Support sX U n ≃ₗ[K] H_dR_support (j := W.ι) (sX := sX) rfl hX hW n := by
  let eX : (D.open_ U).toScheme ≅ X :=
    IsOpenImmersion.isoOfRangeEq (D.open_ U).ι (𝟙 X) (by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι, hD,
        ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_of_isIso])
  let eW : (E.open_ U).toScheme ≅ W.toScheme :=
    IsOpenImmersion.isoOfRangeEq (E.open_ U).ι W.ι (by rw [hE])
  have heX : eX.hom = (D.open_ U).ι := by
    simpa only [Category.comp_id] using IsOpenImmersion.isoOfRangeEq_hom_fac
      (D.open_ U).ι (𝟙 X) _
  have heW : eW.hom ≫ W.ι = (E.open_ U).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  exact (H_dR_support_iso
    (sX₁ := (D.open_ U).ι ≫ sX) (sX₂ := sX)
    (sU₁ := (E.open_ U).ι ≫ sX) (sU₂ := W.ι ≫ sX)
    (j₁ := X.homOfLE (j.open_le U)) (j₂ := W.ι)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl eX eW
    (by rw [heX]) (by rw [← Category.assoc, heW])
    (by rw [heX, heW, Scheme.homOfLE_ι]) ⟨D.cover U⟩ hX ⟨E.cover U⟩ hW n).symm

end GeometricGlobalSupport

section FiniteAffineSupport

variable {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
variable (V : FinAffineCover X) (W : X.Opens) (CW : FinAffineCover W.toScheme)

/-- The supported restriction system constructed from finite affine covers of
the ambient scheme and its complement. -/
abbrev finiteAffineSupportInclusion :=
  (affineIntersectionCoverSystem V).complementInclusion W CW

theorem finiteAffineSupportInclusion_bot :
    ((affineIntersectionCoverSystem V).complementSystem W CW).open_ ⊥ =
      (affineIntersectionCoverSystem V).open_ ⊥ := by
  change W ⊓ finiteBasisOpen (affineIntersectionHom V) ⊥ =
    finiteBasisOpen (affineIntersectionHom V) ⊥
  rw [finiteBasisOpen_bot, inf_bot_eq]

omit [X.IsSeparated] in
/-- The original charts cover the whole finite lattice of intersections. -/
theorem affineChartLabel_cover :
    Finset.univ.sup (fun i : ULift.{u} (Fin V.m) ↦ affineChartLabel V i.down) = ⊤ := by
  classical
  apply le_antisymm le_top
  intro b _
  obtain ⟨i, hi⟩ := b.down.property
  have hb : b ∈ affineChartLabel V i := Finset.singleton_subset_iff.mpr hi
  exact (Finset.le_sup (f := fun i : ULift.{u} (Fin V.m) ↦ affineChartLabel V i.down)
    (Finset.mem_univ (ULift.up i))) hb

/-- Canonical identification of the global supported fiber with the requested
`H_dR_support` group on the ambient scheme. -/
def finiteAffineGlobalSupportEquiv (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme)) (n : ℤ) :
    (finiteAffineSupportInclusion V W CW).Support sX ⊤ n ≃ₗ[K]
      H_dR_support (j := W.ι) (sX := sX) rfl hX hW n :=
  (finiteAffineSupportInclusion V W CW).globalSupportEquiv sX ⊤ W
    (affineIntersection_open_top V)
    (by change W ⊓ finiteBasisOpen (affineIntersectionHom V) ⊤ = W
        rw [affineIntersection_open_top, inf_top_eq]) hX hW n

/-- Restriction from the ambient supported group to one original chart, with
canonical cover and open-subscheme transport included. -/
def finiteAffineSupportRestrict (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (n : ℤ) (i : Fin V.m) :
    H_dR_support (j := W.ι) (sX := sX) rfl hX hW n →ₗ[K]
      (finiteAffineSupportInclusion V W CW).Support sX (affineChartLabel V i) n :=
  ((finiteAffineSupportInclusion V W CW).supportRestrict sX le_top n).comp
    (finiteAffineGlobalSupportEquiv V W CW sX hX hW n).symm.toLinearMap

end FiniteAffineSupport

section FiniteAffineRegularPurity

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
variable (sX : X ⟶ Spec (CommRingCat.of K))
variable (V : FinAffineCover X) (W : X.Opens) (CW : FinAffineCover W.toScheme)

/-- Local regular-sequence charts supply the purity hypotheses on every
affine intersection used by the finite gluing construction. -/
theorem finiteAffineSupport_purity {c : ℕ}
    (hchart : ∀ i : Fin V.m, ∃ t : Fin c → Sec sX (V.open_ i),
      IsPermRegular (Sec sX (V.open_ i)) t ∧
      (W ⊓ V.open_ i = ⨆ j : Fin c, X.basicOpen (secToΓ sX (V.open_ i) (t j))) ∧
      ∃ (r : ℕ) (b : Module.Basis (Fin c ⊕ Fin r) (Sec sX (V.open_ i))
        (KaehlerDifferential K (Sec sX (V.open_ i)))),
        ∀ j : Fin c, b (Sum.inl j) = KaehlerDifferential.D K (Sec sX (V.open_ i)) (t j))
    (a : AffineIntersectionIndex.{u} V.m) (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton ((finiteAffineSupportInclusion V W CW).Support sX (LowerSet.Iic a) n) := by
  obtain ⟨i, hi⟩ := a.down.property
  obtain ⟨t, hreg, hWV, r, b, hb⟩ := hchart i
  let _ : LinearOrder (Fin c ⊕ Fin r) :=
    LinearOrder.lift' (finSumFinEquiv (m := c) (n := r)) finSumFinEquiv.injective
  have hO : (affineIntersectionCoverSystem V).open_ (LowerSet.Iic a) =
      affineIntersectionHom V a := finiteBasisOpen_principal _ _
  have hOaff : IsAffineOpen ((affineIntersectionCoverSystem V).open_ (LowerSet.Iic a)) := by
    rw [hO]
    exact affineIntersectionHom_isAffine V a
  have hOV : (affineIntersectionCoverSystem V).open_ (LowerSet.Iic a) ≤ V.open_ i := by
    rw [hO]
    exact Finset.inf_le hi
  exact H_dR_support_vanish_of_permRegular_open sX (V.isAffine i) t hreg b hb hWV hOaff hOV
    ⟨(affineIntersectionCoverSystem V).cover (LowerSet.Iic a)⟩
    ⟨((affineIntersectionCoverSystem V).complementSystem W CW).cover (LowerSet.Iic a)⟩ n hn

end FiniteAffineRegularPurity

/-! Finite affine-cover exports in the ambient supported cohomology group. -/

section FiniteIndexGluing

variable {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
variable {β : Type u} [SemilatticeInf β] [Fintype β]
variable {D E : AffineOpenCoverSystem X (LowerSet β)}

/-- The finite-cover gluing theorem with ordinary `Fin m` chart indices. -/
theorem AffineOpenCoverSystem.Inclusion.existsUnique_fin_gluedSupportClass_of_basis
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K))
    (hbot : E.open_ ⊥ = D.open_ ⊥) (n : ℤ)
    (hbase : ∀ b : β, ∀ d, d < n → Subsingleton (j.Support sX (LowerSet.Iic b) d))
    {m : ℕ} (V : Fin m → LowerSet β) (U : LowerSet β)
    (hU : Finset.univ.sup (fun i : ULift.{u} (Fin m) ↦ V i.down) = U)
    (hV : ∀ i, V i ≤ U) (a : ∀ i, j.Support sX (V i) n)
    (hcompat : ∀ i k, j.supportRestrict sX inf_le_left n (a i) =
      j.supportRestrict sX inf_le_right n (a k)) :
    ∃! z : j.Support sX U n, ∀ i, j.supportRestrict sX (hV i) n z = a i := by
  obtain ⟨z, hz, hu⟩ := j.existsUnique_gluedSupportClass_of_basis sX hbot n hbase
    Finset.univ (fun i : ULift.{u} (Fin m) ↦ V i.down) U hU
    (fun i _ ↦ hV i.down) (fun i ↦ a i.down)
    (fun i _ k _ ↦ hcompat i.down k.down)
  exact ⟨z, fun i ↦ hz (ULift.up i) (Finset.mem_univ _),
    fun z' hz' ↦ hu z' (fun i _ ↦ hz' i.down)⟩

end FiniteIndexGluing

section FundamentalClassGluing

variable {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
variable (sX : X ⟶ Spec (CommRingCat.of K))
variable (V : FinAffineCover X) (W : X.Opens) (CW : FinAffineCover W.toScheme)
variable (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
variable (n : ℤ)
variable (hbase : ∀ b : AffineIntersectionIndex.{u} V.m, ∀ d, d < n →
  Subsingleton ((finiteAffineSupportInclusion V W CW).Support sX (LowerSet.Iic b) d))
variable (a : ∀ i : Fin V.m,
  (finiteAffineSupportInclusion V W CW).Support sX (affineChartLabel V i) n)
variable (hcompat : ∀ i k : Fin V.m,
  (finiteAffineSupportInclusion V W CW).supportRestrict sX inf_le_left n (a i) =
    (finiteAffineSupportInclusion V W CW).supportRestrict sX inf_le_right n (a k))

include hbase hcompat in
/-- Compatible local supported classes glue uniquely in the ambient scheme.
Only affine-intersection purity is assumed; purity on finite unions and all
Mayer–Vietoris comparisons are constructed internally. -/
theorem existsUnique_gluedSupportClass :
    ∃! z : H_dR_support (j := W.ι) (sX := sX) rfl hX hW n,
      ∀ i : Fin V.m, finiteAffineSupportRestrict V W CW sX hX hW n i z = a i := by
  classical
  let j := finiteAffineSupportInclusion V W CW
  let e := finiteAffineGlobalSupportEquiv V W CW sX hX hW n
  have hex := j.existsUnique_fin_gluedSupportClass_of_basis sX
    (finiteAffineSupportInclusion_bot V W CW) n hbase
    (affineChartLabel V) ⊤ (affineChartLabel_cover V) (fun _ ↦ le_top) a hcompat
  exact (e.toEquiv.existsUnique_congr_left
    (p := fun z ↦ ∀ i : Fin V.m, j.supportRestrict sX le_top n z = a i)).mp hex

/-- The global supported fundamental class for specified compatible local
classes. In codimension `c + 1`, use degree `2 * (c + 1)`; the purity hypothesis
is supplied by `finiteAffineSupport_purity`. -/
def gluedFundamentalClass : H_dR_support (j := W.ι) (sX := sX) rfl hX hW n :=
  (existsUnique_gluedSupportClass sX V W CW hX hW n hbase a hcompat).exists.choose

/-- Restriction recovers the specified normalized class on every chart. -/
theorem gluedFundamentalClass_restrict (i : Fin V.m) :
    finiteAffineSupportRestrict V W CW sX hX hW n i
      (gluedFundamentalClass sX V W CW hX hW n hbase a hcompat) = a i :=
  (existsUnique_gluedSupportClass sX V W CW hX hW n hbase a hcompat).exists.choose_spec i

/-- Forgetting support gives the global ambient de Rham class. -/
def gluedFundamentalClass_to_H_dR : H_dR sX hX n :=
  H_dR_support_to_H_dR (j := W.ι) (sX := sX) rfl hX hW n
    (gluedFundamentalClass sX V W CW hX hW n hbase a hcompat)

/-- The ambient image of the glued class restricts to zero off the support. -/
theorem pullback_gluedFundamentalClass_to_H_dR :
    H_dR_pullback (f := W.ι) (sY := sX) rfl hW hX n
      (gluedFundamentalClass_to_H_dR sX V W CW hX hW n hbase a hcompat) = 0 :=
  H_dR_pullback_support_to_H_dR rfl hX hW n _

end FundamentalClassGluing

section UnitElementarySupportComparison

variable {K : Type u} [Field K] [CharZero K]
variable {X M : Scheme.{u}} [X.IsSeparated] [M.IsSeparated]
variable (sX : X ⟶ Spec (CommRingCat.of K))
variable {sM : M ⟶ Spec (CommRingCat.of K)} {j : X ⟶ M}

/-- A unit-coefficient row addition follows by scaling the source generator,
using the coefficient-one comparison, and undoing the scaling on both subcovers. -/
theorem closedLogarithmicCech_support_eq_of_unit_rowAdd
    (U V U' : FinAffineCover X)
    (r : Fin U.m → Fin V.m) (hr : ∀ i, U.open_ i ≤ V.open_ (r i))
    (r' : Fin U'.m → Fin V.m) (hr' : ∀ i, U'.open_ i ≤ V.open_ (r' i))
    (t : Fin V.m → Sec sX ⊤)
    (htV : ∀ i, IsUnit (secRes sX (show V.open_ i ≤ ⊤ from le_top) (t i)))
    (htU : ∀ i, IsUnit (secRes sX (show U.open_ i ≤ ⊤ from le_top) (t (r i))))
    (htU' : ∀ i, IsUnit (secRes sX (show U'.open_ i ≤ ⊤ from le_top) (t (r' i))))
    (hj : j ≫ sM = sX) (hM : Nonempty (FinAffineCover M)) (hX : Nonempty (FinAffineCover X))
    (CM : FinAffineCover M) (ρ : Fin V.m → Fin CM.m)
    (hρ : ∀ i, V.open_ i ≤ j ⁻¹ᵁ CM.open_ (ρ i))
    (q : ℕ) (e : Fin (q + 3) ≃ Fin V.m) (a : (Sec sX ⊤)ˣ)
    (he : t (e ⟨q + 1, by omega⟩) =
      t (e ⟨q, by omega⟩) + a.val * t (e ⟨q + 2, by omega⟩))
    (eU : Fin (q + 2) ≃ Fin U.m) (eU' : Fin (q + 2) ≃ Fin U'.m)
    (hU : U.m ≤ q + 2) (hU' : U'.m ≤ q + 2)
    {n : ℤ} (hn : Int.ofNat (q + 2 + (q + 1)) = n - 1) :
    (closedLogarithmicCech sX U (t ∘ r) htU (q + 1) hU).toSupportClass
      hj hM hX CM U (ρ ∘ r) (fun i ↦ (hr i).trans (hρ (r i))) hn =
    (closedLogarithmicCech sX U' (t ∘ r') htU' (q + 1) hU').toSupportClass
      hj hM hX CM U' (ρ ∘ r') (fun i ↦ (hr' i).trans (hρ (r' i))) hn := by
  classical
  let i₀ : Fin (q + 3) := ⟨q, by omega⟩
  let i₁ : Fin (q + 3) := ⟨q + 1, by omega⟩
  let i₂ : Fin (q + 3) := ⟨q + 2, by omega⟩
  let u : Fin V.m → (Sec sX ⊤)ˣ := Function.update (fun _ ↦ 1) (e i₂) a
  have h₀ : e i₀ ≠ e i₂ := by
    intro h
    have hval := congrArg Fin.val (e.injective h)
    change q = q + 2 at hval
    omega
  have h₁ : e i₁ ≠ e i₂ := by
    intro h
    have hval := congrArg Fin.val (e.injective h)
    change q + 1 = q + 2 at hval
    omega
  have he' : logarithmicDiagonalGenerators sX V t u (e i₁) =
      logarithmicDiagonalGenerators sX V t u (e i₀) +
        logarithmicDiagonalGenerators sX V t u (e i₂) := by
    simpa only [logarithmicDiagonalGenerators, u, Function.update_of_ne h₀,
      Function.update_of_ne h₁, Function.update_self, Units.val_one, one_mul] using he
  have hrow := closedLogarithmicCech_support_eq_of_rowAdd sX U V r hr
    (logarithmicDiagonalGenerators sX V t u)
    (logarithmicDiagonalGenerators_isUnit sX V t htV u)
    (logarithmicDiagonalGenerators_isUnit sX U (t ∘ r) htU (u ∘ r))
    hj hM hX CM ρ hρ U' r' hr'
    (logarithmicDiagonalGenerators_isUnit sX U' (t ∘ r') htU' (u ∘ r'))
    q e (by exact he') hU hU' hn
  have hleft := closedLogarithmicCech_diagonal_supportClass sX U (t ∘ r) htU
    hj hM hX CM (ρ ∘ r) (fun i ↦ (hr i).trans (hρ (r i))) (u ∘ r) q eU hU hn
  have hright := closedLogarithmicCech_diagonal_supportClass sX U' (t ∘ r') htU'
    hj hM hX CM (ρ ∘ r') (fun i ↦ (hr' i).trans (hρ (r' i))) (u ∘ r') q eU' hU' hn
  exact hleft.symm.trans (hrow.trans hright)

end UnitElementarySupportComparison

/-! Naturality and elementary changes on a fixed complement. -/

section ConnectingNaturality

variable {K : Type u} [CommRing K]
variable {X₁ U₁ X₂ U₂ : Scheme.{u}}
variable [X₁.IsSeparated] [U₁.IsSeparated] [X₂.IsSeparated] [U₂.IsSeparated]
variable {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
variable {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
variable {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂}
variable (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
variable (hX₁ : Nonempty (FinAffineCover X₁)) (hU₁ : Nonempty (FinAffineCover U₁))
variable (hX₂ : Nonempty (FinAffineCover X₂)) (hU₂ : Nonempty (FinAffineCover U₂))
variable (CX₁ : FinAffineCover X₁) (CU₁ : FinAffineCover U₁)
variable (CX₂ : FinAffineCover X₂) (CU₂ : FinAffineCover U₂)
variable (ρ₁ : Fin CU₁.m → Fin CX₁.m) (hρ₁ : ∀ i, CU₁.open_ i ≤ j₁ ⁻¹ᵁ CX₁.open_ (ρ₁ i))
variable (ρ₂ : Fin CU₂.m → Fin CX₂.m) (hρ₂ : ∀ i, CU₂.open_ i ≤ j₂ ⁻¹ᵁ CX₂.open_ (ρ₂ i))

/-- Inverse canonical cover transport sends a connecting class to its usual
mapping-fiber representative, with the same positive sign. -/
theorem H_dR_support_equiv_symm_connecting (n : ℤ) (b : H_dR sU₁ hU₁ (n - 1)) :
    (H_dR_support_equiv hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ n).symm
      (H_dR_support_connecting hj₁ hX₁ hU₁ n b) =
    KComplex.fibConnecting (pullbackChainMap hj₁ CU₁ CX₁ ρ₁ hρ₁) n
      ((H_dR_equiv sU₁ hU₁ CU₁ (n - 1)).symm b) := by
  apply (H_dR_support_equiv hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ n).injective
  rw [LinearEquiv.apply_symm_apply, H_dR_support_connecting_equiv,
    LinearEquiv.apply_symm_apply]

variable (fX : KChainMap (cechDeRhamComplex sX₁ CX₁) (cechDeRhamComplex sX₂ CX₂))
variable (fU : KChainMap (cechDeRhamComplex sU₁ CU₁) (cechDeRhamComplex sU₂ CU₂))
variable (hsq : (pullbackChainMap hj₂ CU₂ CX₂ ρ₂ hρ₂).comp fX =
  fU.comp (pullbackChainMap hj₁ CU₁ CX₁ ρ₁ hρ₁))

/-- Supported cover maps commute with the canonical connecting homomorphism.
This identifies restrictions of logarithmic classes without assuming general
coherence of support-cover transports. -/
theorem supportMapOfCovers_connecting (n : ℤ) (b : H_dR sU₁ hU₁ (n - 1)) :
    supportMapOfCovers hj₁ hj₂ hX₁ hU₁ hX₂ hU₂ CX₁ CU₁ CX₂ CU₂ ρ₁ hρ₁ ρ₂ hρ₂
      fX fU hsq n (H_dR_support_connecting hj₁ hX₁ hU₁ n b) =
    H_dR_support_connecting hj₂ hX₂ hU₂ n
      (H_dR_equiv sU₂ hU₂ CU₂ (n - 1)
        (fU.mapH (n - 1) ((H_dR_equiv sU₁ hU₁ CU₁ (n - 1)).symm b))) := by
  change H_dR_support_equiv hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ n
    ((KComplex.fibMap fX fU hsq).mapH n
      ((H_dR_support_equiv hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ n).symm
        (H_dR_support_connecting hj₁ hX₁ hU₁ n b))) = _
  rw [H_dR_support_equiv_symm_connecting]
  exact (congrArg (H_dR_support_equiv hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ n)
    (LinearMap.congr_fun (KComplex.fibMap_connecting fX fU hsq n)
      ((H_dR_equiv sU₁ hU₁ CU₁ (n - 1)).symm b))).trans
    (H_dR_support_connecting_equiv hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ n _)

end ConnectingNaturality

section FixedComplementGenerators

variable {K : Type u} [Field K]
variable {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
variable {sY : Y ⟶ Spec (CommRingCat.of K)} {j : Y ⟶ X} [IsOpenImmersion j]
variable (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))
variable {c : ℕ} (t : Fin c → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)

/-- The principal generator cover on a fixed presentation of the complement.
The complement scheme is independent of the chosen generators. -/
def regularImmersionPairCover : FinAffineCover Y where
  m := c
  open_ i := j ⁻¹ᵁ X.basicOpen (secToΓ sX ⊤ (t i))
  isAffine i := by
    rw [← j.isAffineOpen_iff_of_isOpenImmersion,
      Scheme.Hom.image_preimage_eq_opensRange_inf,
      inf_eq_right.mpr ((le_iSup (fun k ↦ X.basicOpen (secToΓ sX ⊤ (t k))) i).trans ht.le)]
    exact hTop.basicOpen _
  covers := by
    apply Opens.ext
    ext x
    change x ∈ ⨆ i, j ⁻¹ᵁ X.basicOpen (secToΓ sX ⊤ (t i)) ↔ True
    simp only [Opens.mem_iSup, iff_true]
    have hx : j x ∈ basicOpenSup sX t := by
      rw [ht]
      exact ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨i, hi⟩

/-- Generators as functions on the fixed complement. -/
def regularImmersionPairGenerators : Fin c → Sec sY ⊤ :=
  fun i ↦ secPullback hj (le_preimage_top j ⊤) (t i)

theorem regularImmersionPairGenerators_isUnit (i : Fin c) :
    IsUnit (secRes sY
      (show (regularImmersionPairCover hTop t ht).open_ i ≤ ⊤ from le_top)
      (regularImmersionPairGenerators hj t i)) := by
  let O := X.basicOpen (secToΓ sX ⊤ (t i))
  have hu : IsUnit (secRes sX (X.basicOpen_le (secToΓ sX ⊤ (t i))) (t i)) :=
    X.toRingedSpace.isUnit_res_basicOpen (secToΓ sX ⊤ (t i))
  have hv := hu.map (secPullback hj
    (show (regularImmersionPairCover hTop t ht).open_ i ≤ j ⁻¹ᵁ O from le_rfl)).toRingHom
  have heq : secRes sY
      (show (regularImmersionPairCover hTop t ht).open_ i ≤ ⊤ from le_top)
      (regularImmersionPairGenerators hj t i) =
      secPullback hj
        (show (regularImmersionPairCover hTop t ht).open_ i ≤ j ⁻¹ᵁ O from le_rfl)
        (secRes sX (X.basicOpen_le (secToΓ sX ⊤ (t i))) (t i)) := by
    change (j.appLE ⊤ ⊤ _ ≫ Y.presheaf.map (homOfLE _).op).hom (t i) =
      (X.presheaf.map (homOfLE _).op ≫ j.appLE O _ _).hom (t i)
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  exact heq ▸ hv

variable [CharZero K] [X.IsSeparated] [Y.IsSeparated]

/-- The normalized class on a fixed complementary open immersion. -/
def localRegularImmersionClassOn {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤)
    (ht : basicOpenSup sX t = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) :
    H_dR_support hj hX hY (2 * (q + 1 : ℤ)) :=
  (closedLogarithmicCech sY (regularImmersionPairCover hTop t ht)
    (regularImmersionPairGenerators hj t) (regularImmersionPairGenerators_isUnit hj hTop t ht)
    q le_rfl).toSupportClass hj hX hY (singleOpenCover hTop)
      (regularImmersionPairCover hTop t ht) (fun _ ↦ 0) (fun _ ↦ le_preimage_top j _)
      (by change ((q + 1 + q : ℕ) : ℤ) = _; push_cast; omega)

/-- The fixed-complement constructor specializes to the original positive
principal-cover constructor without a sign or cover correction. -/
theorem localRegularImmersionClassOn_canonical {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤)
    (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme)) :
    localRegularImmersionClassOn (j := (basicOpenSup sX t).ι) rfl hTop t
      (Scheme.Opens.opensRange_ι _).symm hX hY =
    localRegularImmersionClass sX hTop t hX hY := rfl

end FixedComplementGenerators

section GeneratorIdeals

variable {K : Type u} [CommRing K] {X : Scheme.{u}}
variable (sX : X ⟶ Spec (CommRingCat.of K))

/-- An element of the generator ideal has its principal open inside the
complement cut out by those generators. -/
theorem basicOpen_le_basicOpenSup_of_mem_span {c : ℕ} (t : Fin c → Sec sX ⊤)
    {a : Sec sX ⊤} (ha : a ∈ Ideal.span (Set.range t)) :
    X.basicOpen (secToΓ sX ⊤ a) ≤ basicOpenSup sX t := by
  let I : Ideal (Sec sX ⊤) := {
    carrier := {a | X.basicOpen (secToΓ sX ⊤ a) ≤ basicOpenSup sX t}
    zero_mem' := by simp only [map_zero, X.basicOpen_zero, Set.mem_ofPred_eq]; exact bot_le
    add_mem' := fun ha hb ↦ by
      change X.basicOpen (secToΓ sX ⊤ (_ + _)) ≤ _
      rw [map_add]
      exact (X.basicOpen_add_le _ _).trans (sup_le ha hb)
    smul_mem' := fun r a ha ↦ by
      change X.basicOpen (secToΓ sX ⊤ (r * a)) ≤ _
      rw [map_mul, X.basicOpen_mul]
      exact inf_le_right.trans ha }
  have hI : Ideal.span (Set.range t) ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact le_iSup (fun k ↦ X.basicOpen (secToΓ sX ⊤ (t k))) i
  exact hI ha

/-- Inclusion of generator ideals gives inclusion of their open complements. -/
theorem basicOpenSup_le_of_span_le {c d : ℕ}
    (t : Fin c → Sec sX ⊤) (t' : Fin d → Sec sX ⊤)
    (h : Ideal.span (Set.range t) ≤ Ideal.span (Set.range t')) :
    basicOpenSup sX t ≤ basicOpenSup sX t' := by
  apply iSup_le
  intro i
  exact basicOpen_le_basicOpenSup_of_mem_span sX t'
    (h (Ideal.subset_span (Set.mem_range_self i)))

/-- Equal generator ideals define the same complementary open. -/
theorem basicOpenSup_eq_of_ideal_eq {c d : ℕ}
    (t : Fin c → Sec sX ⊤) (t' : Fin d → Sec sX ⊤)
    (h : Ideal.span (Set.range t) = Ideal.span (Set.range t')) :
    basicOpenSup sX t = basicOpenSup sX t' :=
  le_antisymm (basicOpenSup_le_of_span_le sX t t' h.le)
    (basicOpenSup_le_of_span_le sX t' t h.ge)

end GeneratorIdeals

section MatrixGeneratorIdeals

variable {A : Type u} [CommRing A]
variable {m n : Type v} [Fintype n]

/-- Every matrix combination belongs to the ideal of the original generators. -/
theorem span_range_mulVec_le (M : Matrix m n A) (t : n → A) :
    Ideal.span (Set.range (M.mulVec t)) ≤ Ideal.span (Set.range t) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change (∑ k, M i k * t k) ∈ Ideal.span (Set.range t)
  exact Ideal.sum_mem _ (fun k _ ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self k)))

variable [DecidableEq n]

/-- An invertible matrix preserves the generator ideal over any commutative ring. -/
theorem span_range_mulVec_eq_of_isUnit_det (M : Matrix n n A) (hM : IsUnit M.det) (t : n → A) :
    Ideal.span (Set.range (M.mulVec t)) = Ideal.span (Set.range t) := by
  apply le_antisymm (span_range_mulVec_le M t)
  have h := span_range_mulVec_le M⁻¹ (M.mulVec t)
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec] using h

end MatrixGeneratorIdeals

section FixedComplementUnitComparison

variable {K : Type u} [Field K] [CharZero K]
variable {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {j : Y ⟶ X} [IsOpenImmersion j]
variable (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))

/-- The unit row relation compares the actual normalized generator classes on
a fixed complement, rather than just formal cochains on unspecified covers. -/
theorem localRegularImmersionClassOn_eq_of_unit_relation {q : ℕ}
    (t : Fin (q + 3) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (e : Equiv.Perm (Fin (q + 3)))
    (r r' : Fin (q + 2) → Fin (q + 3))
    (hr : basicOpenSup sX (t ∘ r) = j.opensRange)
    (hr' : basicOpenSup sX (t ∘ r') = j.opensRange)
    (a : (Sec sX ⊤)ˣ)
    (he : t (e ⟨q + 1, by omega⟩) = t (e ⟨q, by omega⟩) + a.val * t (e ⟨q + 2, by omega⟩))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) :
    localRegularImmersionClassOn hj hTop (t ∘ r) hr hX hY =
      localRegularImmersionClassOn hj hTop (t ∘ r') hr' hX hY := by
  let a' := Units.map (secPullback hj (le_preimage_top j ⊤)).toMonoidHom a
  have he' : regularImmersionPairGenerators hj t (e ⟨q + 1, by omega⟩) =
      regularImmersionPairGenerators hj t (e ⟨q, by omega⟩) +
        a'.val * regularImmersionPairGenerators hj t (e ⟨q + 2, by omega⟩) := by
    change secPullback hj (le_preimage_top j ⊤) (t (e ⟨q + 1, by omega⟩)) = _
    rw [he, map_add, map_mul]
    rfl
  exact closedLogarithmicCech_support_eq_of_unit_rowAdd sY
    (regularImmersionPairCover hTop (t ∘ r) hr) (regularImmersionPairCover hTop t ht)
    (regularImmersionPairCover hTop (t ∘ r') hr') r (fun _ ↦ le_rfl) r' (fun _ ↦ le_rfl)
    (regularImmersionPairGenerators hj t) (regularImmersionPairGenerators_isUnit hj hTop t ht)
    (regularImmersionPairGenerators_isUnit hj hTop (t ∘ r) hr)
    (regularImmersionPairGenerators_isUnit hj hTop (t ∘ r') hr')
    hj hX hY (singleOpenCover hTop) (fun _ ↦ 0) (fun _ ↦ le_preimage_top j _)
    q e a' (by exact he') (Equiv.refl _) (Equiv.refl _) le_rfl le_rfl
    (by change ((q + 2 + (q + 1) : ℕ) : ℤ) = _; push_cast; omega)

end FixedComplementUnitComparison

section ElementaryGeneratorIdeals

variable {A : Type u} [CommRing A] {n : ℕ}

/-- Adding an arbitrary multiple of one generator to another. -/
def regularImmersionRowAdd (t : Fin n → A) (i k : Fin n) (a : A) : Fin n → A :=
  Function.update t i (t i + a * t k)

theorem span_range_rowAdd_le (t : Fin n → A) (i k : Fin n) (a : A) :
    Ideal.span (Set.range (regularImmersionRowAdd t i k a)) ≤ Ideal.span (Set.range t) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨b, rfl⟩
  by_cases hb : b = i
  · subst b
    simp only [regularImmersionRowAdd, Function.update_self]
    exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_range_self i))
      (Ideal.mul_mem_left _ a (Ideal.subset_span (Set.mem_range_self k)))
  · simp only [regularImmersionRowAdd, Function.update_of_ne hb]
    exact Ideal.subset_span (Set.mem_range_self b)

theorem regularImmersionRowAdd_neg (t : Fin n → A) {i k : Fin n} (hik : i ≠ k) (a : A) :
    regularImmersionRowAdd (regularImmersionRowAdd t i k a) i k (-a) = t := by
  funext b
  by_cases hb : b = i
  · subst b
    simp only [regularImmersionRowAdd, Function.update_self, Function.update_of_ne hik.symm]
    ring
  · simp only [regularImmersionRowAdd, Function.update_of_ne hb]

/-- Elementary row addition preserves the ideal for an arbitrary coefficient. -/
theorem span_range_rowAdd_eq (t : Fin n → A) {i k : Fin n} (hik : i ≠ k) (a : A) :
    Ideal.span (Set.range (regularImmersionRowAdd t i k a)) = Ideal.span (Set.range t) := by
  apply le_antisymm (span_range_rowAdd_le t i k a)
  have h := span_range_rowAdd_le (regularImmersionRowAdd t i k a) i k (-a)
  rwa [regularImmersionRowAdd_neg t hik a] at h

/-- Appending a redundant equation leaves the generator ideal unchanged. -/
theorem span_range_snoc_eq_of_mem (t : Fin n → A) (z : A)
    (hz : z ∈ Ideal.span (Set.range t)) :
    Ideal.span (Set.range (Fin.snoc t z)) = Ideal.span (Set.range t) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨b, rfl⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) b
    · rw [Fin.snoc_last]
      exact hz
    · rw [Fin.snoc_castSucc]
      exact Ideal.subset_span (Set.mem_range_self i)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i.castSucc, by simp only [Fin.snoc_castSucc]⟩

end ElementaryGeneratorIdeals

section ThreeGeneratorIndices

/-- Three distinct indices can be placed in the final three positions of a
finite cover. This records the cover permutation together with the generators. -/
theorem regularImmersion_three_indices {q : ℕ} (i k : Fin (q + 2)) (hik : i ≠ k) :
    ∃ e : Equiv.Perm (Fin (q + 3)),
      e ⟨q, by omega⟩ = i.castSucc ∧
      e ⟨q + 1, by omega⟩ = Fin.last (q + 2) ∧
      e ⟨q + 2, by omega⟩ = k.castSucc := by
  let f : Fin 3 → Fin (q + 3) := fun a ↦ ⟨q + a.val, by omega⟩
  let g : Fin 3 → Fin (q + 3) := ![i.castSucc, Fin.last (q + 2), k.castSucc]
  have hf : Function.Injective f := by
    intro a b h
    apply Fin.ext
    have hval := congrArg Fin.val h
    change q + a.val = q + b.val at hval
    omega
  have hg : Function.Injective g := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [g, Fin.ext_iff] <;> omega
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨e, by simpa [f, g] using he 0,
    by simpa [f, g] using he 1, by simpa [f, g] using he 2⟩

end ThreeGeneratorIndices

section UnitRowGenerators

variable {K : Type u} [Field K] [CharZero K]
variable {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {j : Y ⟶ X} [IsOpenImmersion j]
variable (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))

/-- Unit-coefficient elementary invariance for the normalized generator class,
at arbitrary distinct row positions, on a fixed complement. -/
theorem localRegularImmersionClassOn_eq_of_unit_rowAdd {q : ℕ}
    (t : Fin (q + 2) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (i k : Fin (q + 2)) (hik : i ≠ k) (a : (Sec sX ⊤)ˣ)
    (ht' : basicOpenSup sX (regularImmersionRowAdd t i k a.val) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) :
    localRegularImmersionClassOn hj hTop (regularImmersionRowAdd t i k a.val) ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  classical
  let z := t i + a.val * t k
  let T : Fin (q + 3) → Sec sX ⊤ := Fin.snoc t z
  have hz : z ∈ Ideal.span (Set.range t) :=
    Ideal.add_mem _ (Ideal.subset_span (Set.mem_range_self i))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self k)))
  have hT : basicOpenSup sX T = j.opensRange :=
    (basicOpenSup_eq_of_ideal_eq sX T t (span_range_snoc_eq_of_mem t z hz)).trans ht
  let r : Fin (q + 2) → Fin (q + 3) := Function.update Fin.castSucc i (Fin.last (q + 2))
  have hold : T ∘ Fin.castSucc = t := Fin.snoc_comp_castSucc
  have hnew : T ∘ r = regularImmersionRowAdd t i k a.val := by
    funext b
    by_cases hb : b = i
    · subst b
      simp only [Function.comp_apply, r, Function.update_self, T, Fin.snoc_last,
        regularImmersionRowAdd, z]
    · simp only [Function.comp_apply, r, Function.update_of_ne hb, T, Fin.snoc_castSucc,
        regularImmersionRowAdd]
  have hOld : basicOpenSup sX (T ∘ Fin.castSucc) = j.opensRange := by rw [hold]; exact ht
  have hNew : basicOpenSup sX (T ∘ r) = j.opensRange := by rw [hnew]; exact ht'
  obtain ⟨e, he₀, he₁, he₂⟩ := regularImmersion_three_indices i k hik
  have hrel : T (e ⟨q + 1, by omega⟩) =
      T (e ⟨q, by omega⟩) + a.val * T (e ⟨q + 2, by omega⟩) := by
    rw [he₀, he₁, he₂]
    simp only [T, Fin.snoc_castSucc, Fin.snoc_last, z]
  have h := localRegularImmersionClassOn_eq_of_unit_relation hj hTop T hT e
    Fin.castSucc r hOld hNew a (by exact hrel) hX hY
  simpa only [hold, hnew] using h.symm

end UnitRowGenerators

section PairLogarithmicNaturality

variable {K : Type u} [Field K] [CharZero K]
variable {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {j : Y ⟶ X} [IsOpenImmersion j]

/-- The complement class whose positive connecting image is the fundamental class. -/
def localRegularImmersionLogClassOn (hj : j ≫ sX = sY)
    (hTop : IsAffineOpen (⊤ : X.Opens)) {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤)
    (ht : basicOpenSup sX t = j.opensRange) (hY : Nonempty (FinAffineCover Y)) :
    H_dR sY hY (2 * (q + 1 : ℤ) - 1) :=
  H_dR_equiv sY hY (regularImmersionPairCover hTop t ht) _
    ((cechDeRhamComplex sY (regularImmersionPairCover hTop t ht)).H_equiv
      (by change ((q + 1 + q : ℕ) : ℤ) = _; push_cast; omega)
      (closedLogarithmicCech sY (regularImmersionPairCover hTop t ht)
        (regularImmersionPairGenerators hj t)
        (regularImmersionPairGenerators_isUnit hj hTop t ht) q le_rfl).toTotalClass)

theorem localRegularImmersionClassOn_eq_connecting (hj : j ≫ sX = sY)
    (hTop : IsAffineOpen (⊤ : X.Opens)) {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤)
    (ht : basicOpenSup sX t = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) :
    localRegularImmersionClassOn hj hTop t ht hX hY =
      H_dR_support_connecting hj hX hY (2 * (q + 1 : ℤ))
        (localRegularImmersionLogClassOn hj hTop t ht hY) := by
  unfold localRegularImmersionClassOn ClosedCech.toSupportClass
  exact H_dR_support_connecting_equiv hj hX hY _ _ _ _ _ _

variable {X' Y' : Scheme.{u}} [X'.IsSeparated] [Y'.IsSeparated]
variable {sX' : X' ⟶ Spec (CommRingCat.of K)} {sY' : Y' ⟶ Spec (CommRingCat.of K)}
variable {j' : Y' ⟶ X'} [IsOpenImmersion j'] {f : X' ⟶ X} {g : Y' ⟶ Y}
variable (hj : j ≫ sX = sY) (hj' : j' ≫ sX' = sY')
variable (hf : f ≫ sX = sX') (hg : g ≫ sY = sY') (hsq : g ≫ j = j' ≫ f)
variable (hTop : IsAffineOpen (⊤ : X.Opens)) (hTop' : IsAffineOpen (⊤ : X'.Opens))
variable {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤)
variable (ht : basicOpenSup sX t = j.opensRange)
variable (ht' : basicOpenSup sX' (regularImmersionPulledGenerators hf t) = j'.opensRange)

include hsq in
omit [CharZero K] [X.IsSeparated] [Y.IsSeparated] [X'.IsSeparated] [Y'.IsSeparated] in
theorem regularImmersionPairCover_pullback_le (i : Fin (q + 1)) :
    (regularImmersionPairCover hTop' (regularImmersionPulledGenerators hf t) ht').open_ i ≤
      g ⁻¹ᵁ (regularImmersionPairCover hTop t ht).open_ i := by
  intro x hx
  change j' x ∈ X'.basicOpen (secToΓ sX' ⊤ (regularImmersionPulledGenerators hf t i)) at hx
  rw [regularImmersionPulledGenerators_basicOpen] at hx
  change j (g x) ∈ X.basicOpen (secToΓ sX ⊤ (t i))
  rwa [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply]

include hsq in
omit [CharZero K] [X.IsSeparated] [Y.IsSeparated] [X'.IsSeparated] [Y'.IsSeparated]
  [IsOpenImmersion j] [IsOpenImmersion j'] in
theorem regularImmersionPairGenerators_pullback (i : Fin (q + 1)) :
    regularImmersionPairGenerators hj' (regularImmersionPulledGenerators hf t) i =
      secPullback hg (le_preimage_top g ⊤) (regularImmersionPairGenerators hj t i) := by
  change (f.appLE ⊤ ⊤ _ ≫ j'.appLE ⊤ ⊤ _).hom (t i) =
    (j.appLE ⊤ ⊤ _ ≫ g.appLE ⊤ ⊤ _).hom (t i)
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE, hsq]

include hsq in
omit [X.IsSeparated] [X'.IsSeparated] in
/-- Naturality on canonical de Rham cohomology, independently of the chosen
affine covers of the two complements. -/
theorem localRegularImmersionLogClassOn_pullback
    (hY : Nonempty (FinAffineCover Y)) (hY' : Nonempty (FinAffineCover Y')) :
    H_dR_pullback hg hY' hY (2 * (q + 1 : ℤ) - 1)
      (localRegularImmersionLogClassOn hj hTop t ht hY) =
    localRegularImmersionLogClassOn hj' hTop' (regularImmersionPulledGenerators hf t) ht' hY' := by
  let C := regularImmersionPairCover hTop t ht
  let C' := regularImmersionPairCover hTop' (regularImmersionPulledGenerators hf t) ht'
  have hr := regularImmersionPairCover_pullback_le hf hsq hTop hTop' t ht ht'
  rw [H_dR_pullback_eq_pullbackChainMap hg hY' hY C' C id hr]
  simp only [localRegularImmersionLogClassOn, C, C', LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rw [KChainMap.mapH_H_equiv]
  apply congrArg (H_dR_equiv sY' hY' C' _)
  apply congrArg ((cechDeRhamComplex sY' C').H_equiv _)
  exact closedLogarithmicCech_toTotalClass_pullback hg C' C id hr
    (regularImmersionPairGenerators hj' (regularImmersionPulledGenerators hf t))
    (regularImmersionPairGenerators hj t)
    (regularImmersionPairGenerators_isUnit hj' hTop' (regularImmersionPulledGenerators hf t) ht')
    (regularImmersionPairGenerators_isUnit hj hTop t ht)
    (regularImmersionPairGenerators_pullback hj hj' hf hg hsq t) q le_rfl le_rfl

end PairLogarithmicNaturality

section GeometricConnectingNaturality

variable {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
variable {L : Type u} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

namespace AffineOpenCoverSystem.Inclusion

variable (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K))

/-- Geometric restriction commutes with the positive connecting map. -/
theorem supportRestrict_connecting {U V : L} (h : V ≤ U) (n : ℤ)
    (b : H_dR ((E.open_ U).ι ≫ sX) ⟨E.cover U⟩ (n - 1)) :
    j.supportRestrict sX h n
      (H_dR_support_connecting (j := X.homOfLE (j.open_le U))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) ⟨D.cover U⟩ ⟨E.cover U⟩ n b) =
    H_dR_support_connecting (j := X.homOfLE (j.open_le V))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) ⟨D.cover V⟩ ⟨E.cover V⟩ n
      (H_dR_pullback (f := X.homOfLE (OrderHomClass.mono E.open_ h))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) ⟨E.cover V⟩ ⟨E.cover U⟩ (n - 1) b) := by
  rw [H_dR_pullback_eq_pullbackChainMap _ _ _ (E.cover V) (E.cover U)
    id (E.cover_restrict_le h)]
  exact supportMapOfCovers_connecting
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    ⟨D.cover U⟩ ⟨E.cover U⟩ ⟨D.cover V⟩ ⟨E.cover V⟩
    (D.cover U) (E.cover U) (D.cover V) (E.cover V)
    j.index (j.cover_le U) j.index (j.cover_le V)
    (D.restrictionChainMap sX h) (E.restrictionChainMap sX h)
    ((j.chainMap sX).comm h) n b

/-- Purity on the overlap makes the two geometric restrictions jointly injective. -/
theorem support_eq_of_binary_restrict_eq (U V : L) (n : ℤ)
    (hvan : Subsingleton (j.Support sX (U ⊓ V) (n - 1)))
    {a b : j.Support sX (U ⊔ V) n}
    (hU : j.supportRestrict sX le_sup_left n a = j.supportRestrict sX le_sup_left n b)
    (hV : j.supportRestrict sX le_sup_right n a = j.supportRestrict sX le_sup_right n b) :
    a = b := by
  apply (j.supportEquiv sX (U ⊔ V) n).symm.injective
  apply (j.chainMap sX).fiber.eq_of_binary_restrict_eq U V
    ((j.chainMap sX).fiber_excision
      (D.restrictionSystem_excision sX) (E.restrictionSystem_excision sX) U V) n
    (@Equiv.subsingleton _ _ (j.supportEquiv sX (U ⊓ V) (n - 1)).toEquiv hvan)
  · exact (j.supportEquiv sX U n).injective hU
  · exact (j.supportEquiv sX V n).injective hV

end AffineOpenCoverSystem.Inclusion

end GeometricConnectingNaturality

section GeometricGeneratorRestriction

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
variable {L : Type u} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

namespace AffineOpenCoverSystem

/-- Restriction of regular functions between the ambient opens. -/
def sectionsRestrict (D : AffineOpenCoverSystem X L)
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : L} (h : V ≤ U) :
    Sec ((D.open_ U).ι ≫ sX) ⊤ →ₐ[K] Sec ((D.open_ V).ι ≫ sX) ⊤ :=
  secPullback (f := X.homOfLE (OrderHomClass.mono D.open_ h))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (le_preimage_top _ ⊤)

/-- Restrict a tuple of equations to an open in the coherent geometric system. -/
def generatorsRestrict (D : AffineOpenCoverSystem X L)
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : L} (h : V ≤ U) {q : ℕ}
    (t : Fin (q + 1) → Sec ((D.open_ U).ι ≫ sX) ⊤) :
    Fin (q + 1) → Sec ((D.open_ V).ι ≫ sX) ⊤ :=
  regularImmersionPulledGenerators (f := X.homOfLE (OrderHomClass.mono D.open_ h))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) t

end AffineOpenCoverSystem

namespace AffineOpenCoverSystem.Inclusion

variable (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K))

/-- The normalized local class in the actual supported group of a lattice open. -/
def generatorClass (U : L) (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    {q : ℕ} (t : Fin (q + 1) → Sec ((D.open_ U).ι ≫ sX) ⊤)
    (ht : basicOpenSup ((D.open_ U).ι ≫ sX) t = (X.homOfLE (j.open_le U)).opensRange) :
    j.Support sX U (2 * (q + 1 : ℤ)) :=
  localRegularImmersionClassOn (j := X.homOfLE (j.open_le U))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) hU t ht ⟨D.cover U⟩ ⟨E.cover U⟩

/-- Geometric restriction recovers the normalized local class of the restricted
equations, even though the two supported groups use different affine covers. -/
theorem generatorClass_restrict {U V : L} (h : V ≤ U)
    (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (hV : IsAffineOpen (⊤ : (D.open_ V).toScheme.Opens))
    {q : ℕ} (t : Fin (q + 1) → Sec ((D.open_ U).ι ≫ sX) ⊤)
    (ht : basicOpenSup ((D.open_ U).ι ≫ sX) t = (X.homOfLE (j.open_le U)).opensRange)
    (htV : basicOpenSup ((D.open_ V).ι ≫ sX) (D.generatorsRestrict sX h t) =
      (X.homOfLE (j.open_le V)).opensRange) :
    j.supportRestrict sX h (2 * (q + 1 : ℤ)) (j.generatorClass sX U hU t ht) =
      j.generatorClass sX V hV (D.generatorsRestrict sX h t) htV := by
  unfold generatorClass
  rw [localRegularImmersionClassOn_eq_connecting, j.supportRestrict_connecting,
    localRegularImmersionClassOn_eq_connecting]
  apply congrArg (H_dR_support_connecting _ _ _ _)
  exact localRegularImmersionLogClassOn_pullback
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE])
    hU hV t ht htV ⟨E.cover U⟩ ⟨E.cover V⟩

omit [CharZero K] [X.IsSeparated] in
/-- A cartesian inclusion of complementary opens preserves the equation-cover
condition under restriction. -/
theorem generatorsRestrict_complement {U V : L} (h : V ≤ U)
    (hcart : E.open_ V = E.open_ U ⊓ D.open_ V)
    {q : ℕ} (t : Fin (q + 1) → Sec ((D.open_ U).ι ≫ sX) ⊤)
    (ht : basicOpenSup ((D.open_ U).ι ≫ sX) t = (X.homOfLE (j.open_le U)).opensRange) :
    basicOpenSup ((D.open_ V).ι ≫ sX) (D.generatorsRestrict sX h t) =
      (X.homOfLE (j.open_le V)).opensRange := by
  have hp : basicOpenSup ((D.open_ V).ι ≫ sX) (D.generatorsRestrict sX h t) =
      X.homOfLE (OrderHomClass.mono D.open_ h) ⁻¹ᵁ
        basicOpenSup ((D.open_ U).ι ≫ sX) t := by
    apply le_antisymm (regularImmersionPulledComplement_le _ t)
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    apply Opens.mem_iSup.mpr
    refine ⟨i, ?_⟩
    change x ∈ (D.open_ V).toScheme.basicOpen
      (secToΓ ((D.open_ V).ι ≫ sX) ⊤ (regularImmersionPulledGenerators _ t i))
    rwa [regularImmersionPulledGenerators_basicOpen]
  rw [hp, ht, Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
  apply Opens.ext
  ext x
  change (D.open_ U).ι (X.homOfLE (OrderHomClass.mono D.open_ h) x) ∈ E.open_ U ↔
    x.val ∈ E.open_ V
  rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, hcart]
  exact ⟨fun hx ↦ ⟨hx, x.property⟩, fun hx ↦ hx.1⟩

end AffineOpenCoverSystem.Inclusion

end GeometricGeneratorRestriction

section SumsOfUnitRows

variable {A B : Type u} [CommRing A] [CommRing B] {n : ℕ}

/-- Successive additions in the same row add their coefficients. -/
theorem regularImmersionRowAdd_add (t : Fin n → A) {i k : Fin n}
    (hik : i ≠ k) (a b : A) :
    regularImmersionRowAdd (regularImmersionRowAdd t i k a) i k b =
      regularImmersionRowAdd t i k (a + b) := by
  funext l
  by_cases hl : l = i
  · subst l
    simp only [regularImmersionRowAdd, Function.update_self, Function.update_of_ne hik.symm]
    ring
  · simp only [regularImmersionRowAdd, Function.update_of_ne hl]

/-- Row addition commutes with any ring map, including restriction and localization. -/
theorem regularImmersionRowAdd_map (f : A →+* B) (t : Fin n → A) (i k : Fin n) (a : A) :
    f ∘ regularImmersionRowAdd t i k a = regularImmersionRowAdd (f ∘ t) i k (f a) := by
  funext l
  by_cases hl : l = i
  · subst l
    simp only [Function.comp_apply, regularImmersionRowAdd, Function.update_self, map_add, map_mul]
  · simp only [Function.comp_apply, regularImmersionRowAdd, Function.update_of_ne hl]

end SumsOfUnitRows

section UnitSumGeneratorComparison

variable {K : Type u} [Field K] [CharZero K]
variable {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {j : Y ⟶ X} [IsOpenImmersion j]
variable (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))

/-- The unit-row comparison without a choice of unit witness in its statement. -/
theorem localRegularImmersionClassOn_eq_of_isUnit_rowAdd {q : ℕ}
    (t : Fin (q + 2) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (i k : Fin (q + 2)) (hik : i ≠ k) (a : Sec sX ⊤) (ha : IsUnit a)
    (ht' : basicOpenSup sX (regularImmersionRowAdd t i k a) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) :
    localRegularImmersionClassOn hj hTop (regularImmersionRowAdd t i k a) ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  obtain ⟨u, rfl⟩ := ha
  exact localRegularImmersionClassOn_eq_of_unit_rowAdd hj hTop t ht i k hik u ht' hX hY

/-- If `1 + a` is invertible, adding `a` times a row is the composite of
the two unit-coefficient additions `1 + a` and `-1`. -/
theorem localRegularImmersionClassOn_eq_of_one_add_isUnit_rowAdd {q : ℕ}
    (t : Fin (q + 2) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (i k : Fin (q + 2)) (hik : i ≠ k) (a : Sec sX ⊤) (ha : IsUnit (1 + a))
    (ht' : basicOpenSup sX (regularImmersionRowAdd t i k a) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) :
    localRegularImmersionClassOn hj hTop (regularImmersionRowAdd t i k a) ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  let t₁ := regularImmersionRowAdd t i k (1 + a)
  have ht₁ : basicOpenSup sX t₁ = j.opensRange :=
    (basicOpenSup_eq_of_ideal_eq sX t₁ t (span_range_rowAdd_eq t hik (1 + a))).trans ht
  have heq : regularImmersionRowAdd t₁ i k (-1) = regularImmersionRowAdd t i k a := by
    dsimp only [t₁]
    rw [regularImmersionRowAdd_add t hik]
    congr 1
    ring
  have ht₂ : basicOpenSup sX (regularImmersionRowAdd t₁ i k (-1)) = j.opensRange := by
    rw [heq]; exact ht'
  have h₁ := localRegularImmersionClassOn_eq_of_isUnit_rowAdd
    hj hTop t ht i k hik (1 + a) ha ht₁ hX hY
  have h₂ := localRegularImmersionClassOn_eq_of_isUnit_rowAdd
    hj hTop t₁ ht₁ i k hik (-1) (isUnit_one.neg) ht₂ hX hY
  simpa only [heq] using h₂.trans h₁

end UnitSumGeneratorComparison

section GeometricRowAddition

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
variable {L : Type u} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

namespace AffineOpenCoverSystem.Inclusion

variable (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K))

/-- The two-open descent step for an arbitrary coefficient. On the first open
`a` is a unit; on the second `1 + a` is a unit. Only the overlap group in the
preceding degree is required to vanish. -/
theorem generatorClass_eq_of_rowAdd_of_binary_units (U V : L)
    (hUV : IsAffineOpen (⊤ : (D.open_ (U ⊔ V)).toScheme.Opens))
    (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (hV : IsAffineOpen (⊤ : (D.open_ V).toScheme.Opens))
    (hcartU : E.open_ U = E.open_ (U ⊔ V) ⊓ D.open_ U)
    (hcartV : E.open_ V = E.open_ (U ⊔ V) ⊓ D.open_ V)
    {q : ℕ} (t : Fin (q + 2) → Sec ((D.open_ (U ⊔ V)).ι ≫ sX) ⊤)
    (ht : basicOpenSup ((D.open_ (U ⊔ V)).ι ≫ sX) t =
      (X.homOfLE (j.open_le (U ⊔ V))).opensRange)
    (i k : Fin (q + 2)) (hik : i ≠ k)
    (a : Sec ((D.open_ (U ⊔ V)).ι ≫ sX) ⊤)
    (haU : IsUnit (D.sectionsRestrict sX (show U ≤ U ⊔ V from le_sup_left) a))
    (haV : IsUnit (1 + D.sectionsRestrict sX (show V ≤ U ⊔ V from le_sup_right) a))
    (ht' : basicOpenSup ((D.open_ (U ⊔ V)).ι ≫ sX) (regularImmersionRowAdd t i k a) =
      (X.homOfLE (j.open_le (U ⊔ V))).opensRange)
    (hvan : Subsingleton (j.Support sX (U ⊓ V) (2 * (q + 2 : ℤ) - 1))) :
    j.generatorClass sX (U ⊔ V) hUV (regularImmersionRowAdd t i k a) ht' =
      j.generatorClass sX (U ⊔ V) hUV t ht := by
  apply j.support_eq_of_binary_restrict_eq sX U V (2 * (q + 2 : ℤ)) hvan
  · have htU := j.generatorsRestrict_complement sX le_sup_left hcartU t ht
    have htU' := j.generatorsRestrict_complement sX le_sup_left hcartU
      (regularImmersionRowAdd t i k a) ht'
    have hres := j.generatorClass_restrict sX le_sup_left hUV hU t ht htU
    have hres' := j.generatorClass_restrict sX le_sup_left hUV hU _ ht' htU'
    erw [hres', hres]
    have hr : D.generatorsRestrict sX (show U ≤ U ⊔ V from le_sup_left)
        (regularImmersionRowAdd t i k a) =
      regularImmersionRowAdd (D.generatorsRestrict sX le_sup_left t) i k
        (D.sectionsRestrict sX le_sup_left a) :=
      regularImmersionRowAdd_map (D.sectionsRestrict sX le_sup_left).toRingHom t i k a
    have htR : basicOpenSup ((D.open_ U).ι ≫ sX)
        (regularImmersionRowAdd (D.generatorsRestrict sX le_sup_left t) i k
          (D.sectionsRestrict sX le_sup_left a)) = (X.homOfLE (j.open_le U)).opensRange := by
      rw [← hr]; exact htU'
    have hc := localRegularImmersionClassOn_eq_of_isUnit_rowAdd
      (j := X.homOfLE (j.open_le U)) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      hU (D.generatorsRestrict sX le_sup_left t) htU i k hik
      (D.sectionsRestrict sX le_sup_left a) haU htR ⟨D.cover U⟩ ⟨E.cover U⟩
    simpa only [generatorClass, hr] using hc
  · have htV := j.generatorsRestrict_complement sX le_sup_right hcartV t ht
    have htV' := j.generatorsRestrict_complement sX le_sup_right hcartV
      (regularImmersionRowAdd t i k a) ht'
    have hres := j.generatorClass_restrict sX le_sup_right hUV hV t ht htV
    have hres' := j.generatorClass_restrict sX le_sup_right hUV hV _ ht' htV'
    erw [hres', hres]
    have hr : D.generatorsRestrict sX (show V ≤ U ⊔ V from le_sup_right)
        (regularImmersionRowAdd t i k a) =
      regularImmersionRowAdd (D.generatorsRestrict sX le_sup_right t) i k
        (D.sectionsRestrict sX le_sup_right a) :=
      regularImmersionRowAdd_map (D.sectionsRestrict sX le_sup_right).toRingHom t i k a
    have htR : basicOpenSup ((D.open_ V).ι ≫ sX)
        (regularImmersionRowAdd (D.generatorsRestrict sX le_sup_right t) i k
          (D.sectionsRestrict sX le_sup_right a)) = (X.homOfLE (j.open_le V)).opensRange := by
      rw [← hr]; exact htV'
    have hc := localRegularImmersionClassOn_eq_of_one_add_isUnit_rowAdd
      (j := X.homOfLE (j.open_le V)) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      hV (D.generatorsRestrict sX le_sup_right t) htV i k hik
      (D.sectionsRestrict sX le_sup_right a) haV htR ⟨D.cover V⟩ ⟨E.cover V⟩
    simpa only [generatorClass, hr] using hc

end AffineOpenCoverSystem.Inclusion

end GeometricRowAddition

section CoefficientPrincipalCover

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}

/-- The two coefficient opens cover the entire ambient scheme. -/
theorem basicOpen_sup_one_add_eq_top (a : Sec sX ⊤) :
    X.basicOpen (secToΓ sX ⊤ a) ⊔ X.basicOpen (secToΓ sX ⊤ (1 + a)) = ⊤ := by
  let t : Fin 2 → Sec sX ⊤ := ![a, 1 + a]
  have ha : a ∈ Ideal.span (Set.range t) := Ideal.subset_span ⟨0, rfl⟩
  have hb : 1 + a ∈ Ideal.span (Set.range t) := Ideal.subset_span ⟨1, rfl⟩
  have hone : (1 : Sec sX ⊤) ∈ Ideal.span (Set.range t) := by
    simpa only [add_sub_cancel_right] using Ideal.sub_mem _ hb ha
  have h := basicOpen_le_basicOpenSup_of_mem_span sX t hone
  rw [map_one, X.basicOpen_one] at h
  apply top_unique
  refine h.trans (iSup_le fun i ↦ ?_)
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

/-- A function becomes a unit on any scheme mapping into its principal open. -/
theorem isUnit_secPullback_of_range_le_basicOpen {f : Y ⟶ X} [IsOpenImmersion f]
    (hf : f ≫ sX = sY)
    (a : Sec sX ⊤) (ha : f.opensRange ≤ X.basicOpen (secToΓ sX ⊤ a)) :
    IsUnit (secPullback hf (le_preimage_top f ⊤) a) := by
  let O := X.basicOpen (secToΓ sX ⊤ a)
  have hO : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ O := fun y _ ↦ ha ⟨y, rfl⟩
  have hu : IsUnit (secRes sX (X.basicOpen_le (secToΓ sX ⊤ a)) a) :=
    X.toRingedSpace.isUnit_res_basicOpen (secToΓ sX ⊤ a)
  have h := hu.map (secPullback hf hO).toRingHom
  have heq : secPullback hf hO (secRes sX (X.basicOpen_le (secToΓ sX ⊤ a)) a) =
      secPullback hf (le_preimage_top f ⊤) a := by
    change (X.presheaf.map (homOfLE _).op ≫ f.appLE O ⊤ _).hom a =
      (f.appLE ⊤ ⊤ _).hom a
    rw [Scheme.Hom.map_appLE]
  exact heq ▸ h

end CoefficientPrincipalCover

section PrincipalRowAdditionDescent

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
variable {L : Type u} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

/-- Arbitrary-coefficient row invariance on a geometric restriction system.
The two labels realize `D(a)` and `D(1+a)` inside the affine union. Their
restricted coefficients are proved invertible, and Mayer–Vietoris descends
the unit-row comparisons using purity on their intersection. -/
theorem localRegularImmersionClass_eq_of_rowAdd_general
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) (U V : L)
    (hUV : IsAffineOpen (⊤ : (D.open_ (U ⊔ V)).toScheme.Opens))
    (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (hV : IsAffineOpen (⊤ : (D.open_ V).toScheme.Opens))
    (hcartU : E.open_ U = E.open_ (U ⊔ V) ⊓ D.open_ U)
    (hcartV : E.open_ V = E.open_ (U ⊔ V) ⊓ D.open_ V)
    {q : ℕ} (t : Fin (q + 2) → Sec ((D.open_ (U ⊔ V)).ι ≫ sX) ⊤)
    (ht : basicOpenSup ((D.open_ (U ⊔ V)).ι ≫ sX) t =
      (X.homOfLE (j.open_le (U ⊔ V))).opensRange)
    (i k : Fin (q + 2)) (hik : i ≠ k)
    (a : Sec ((D.open_ (U ⊔ V)).ι ≫ sX) ⊤)
    (haU : (X.homOfLE (OrderHomClass.mono D.open_
      (show U ≤ U ⊔ V from le_sup_left))).opensRange =
      (D.open_ (U ⊔ V)).toScheme.basicOpen (secToΓ ((D.open_ (U ⊔ V)).ι ≫ sX) ⊤ a))
    (haV : (X.homOfLE (OrderHomClass.mono D.open_
      (show V ≤ U ⊔ V from le_sup_right))).opensRange =
      (D.open_ (U ⊔ V)).toScheme.basicOpen (secToΓ ((D.open_ (U ⊔ V)).ι ≫ sX) ⊤ (1 + a)))
    (ht' : basicOpenSup ((D.open_ (U ⊔ V)).ι ≫ sX) (regularImmersionRowAdd t i k a) =
      (X.homOfLE (j.open_le (U ⊔ V))).opensRange)
    (hvan : Subsingleton (j.Support sX (U ⊓ V) (2 * (q + 2 : ℤ) - 1))) :
    j.generatorClass sX (U ⊔ V) hUV (regularImmersionRowAdd t i k a) ht' =
      j.generatorClass sX (U ⊔ V) hUV t ht := by
  have hu : IsUnit (D.sectionsRestrict sX (show U ≤ U ⊔ V from le_sup_left) a) :=
    isUnit_secPullback_of_range_le_basicOpen
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) a haU.le
  have hv : IsUnit (1 + D.sectionsRestrict sX (show V ≤ U ⊔ V from le_sup_right) a) := by
    have h := isUnit_secPullback_of_range_le_basicOpen
      (sY := (D.open_ V).ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (1 + a) haV.le
    change IsUnit (D.sectionsRestrict sX (show V ≤ U ⊔ V from le_sup_right) (1 + a)) at h
    simpa only [map_add, map_one] using h
  exact j.generatorClass_eq_of_rowAdd_of_binary_units sX U V hUV hU hV hcartU hcartV
    t ht i k hik a hu hv ht' hvan

end PrincipalRowAdditionDescent

section MatrixPivotIdeals

variable {A : Type u} [CommRing A] {n : ℕ}

/-- A standard column of an invertible matrix is also a standard column of
its inverse. This avoids cofactor signs in the pivot-cover argument. -/
theorem matrix_inverse_column_of_standard (M : Matrix (Fin n) (Fin n) A)
    (hM : IsUnit M.det) (k : Fin n)
    (hk : ∀ i, M i k = (1 : Matrix (Fin n) (Fin n) A) i k) (i : Fin n) :
    M⁻¹ i k = (1 : Matrix (Fin n) (Fin n) A) i k := by
  calc
    M⁻¹ i k = (M⁻¹ * (1 : Matrix (Fin n) (Fin n) A)) i k := by rw [Matrix.mul_one]
    _ = (M⁻¹ * M) i k := by simp only [Matrix.mul_apply, hk]
    _ = (1 : Matrix (Fin n) (Fin n) A) i k := by rw [Matrix.nonsing_inv_mul M hM]

/-- At every Gaussian-elimination stage the remaining pivot entries generate
the unit ideal. The proof uses the inverse matrix and works over every
commutative ring, without a global elementary-factorization hypothesis. -/
theorem matrix_remaining_column_span_eq_top (M : Matrix (Fin n) (Fin n) A)
    (hM : IsUnit M.det) (k : Fin n)
    (hprev : ∀ l : Fin n, l < k → ∀ i, M i l = (1 : Matrix (Fin n) (Fin n) A) i l) :
    Ideal.span (Set.range (fun i : {i : Fin n // k ≤ i} ↦ M i.val k)) = ⊤ := by
  let I := Ideal.span (Set.range (fun i : {i : Fin n // k ≤ i} ↦ M i.val k))
  have hterm : ∀ i : Fin n, M⁻¹ k i * M i k ∈ I := by
    intro i
    by_cases hki : k ≤ i
    · exact Ideal.mul_mem_left I _ (Ideal.subset_span ⟨⟨i, hki⟩, rfl⟩)
    · have hik : i < k := lt_of_not_ge hki
      have hi := matrix_inverse_column_of_standard M hM i (hprev i hik) k
      rw [hi, Matrix.one_apply_ne (ne_of_gt hik), zero_mul]
      exact I.zero_mem
  have hs : (∑ i : Fin n, M⁻¹ k i * M i k) ∈ I := Ideal.sum_mem I (fun i _ ↦ hterm i)
  have hone : (∑ i : Fin n, M⁻¹ k i * M i k) = 1 := by
    change (M⁻¹ * M) k k = 1
    rw [Matrix.nonsing_inv_mul M hM, Matrix.one_apply_eq]
  exact (Ideal.eq_top_iff_one I).mpr (hone ▸ hs)

end MatrixPivotIdeals

/-! Local Gaussian elimination and transition gluing. -/

section MatrixRowOperations

variable (A : Type u) [CommRing A] (n : ℕ)

/-- Invertible row operations, with their unit and distinctness witnesses. -/
inductive RegularImmersionMatrixRowOp where
  | add (i k : Fin n) (hik : i ≠ k) (a : A)
  | scale (i : Fin n) (a : Aˣ)
  | swap (i k : Fin n)

namespace RegularImmersionMatrixRowOp

variable {A n}

/-- Apply an elementary operation to the rows of a matrix. -/
def apply (op : RegularImmersionMatrixRowOp A n) (M : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin n) (Fin n) A :=
  match op with
  | .add i k _ a => M.updateRow i (M i + a • M k)
  | .scale i a => M.updateRow i (a.val • M i)
  | .swap i k => M.submatrix (Equiv.swap i k) id

theorem det_isUnit (op : RegularImmersionMatrixRowOp A n)
    (M : Matrix (Fin n) (Fin n) A) (hM : IsUnit M.det) :
    IsUnit (op.apply M).det := by
  cases op with
  | add i k hik a =>
    simpa only [apply, Matrix.det_updateRow_add_smul_self M hik] using hM
  | scale i a =>
    simp only [apply, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    exact a.isUnit.mul hM
  | swap i k =>
    rw [apply, Matrix.det_permute]
    exact (((Equiv.swap i k).sign.isUnit).map (Int.castRingHom A)).mul hM

/-- The same operation on the equations defining the support. -/
def applyGenerators (op : RegularImmersionMatrixRowOp A n) (t : Fin n → A) : Fin n → A :=
  match op with
  | .add i k _ a => regularImmersionRowAdd t i k a
  | .scale i a => Function.update t i (a.val * t i)
  | .swap i k => t ∘ Equiv.swap i k

theorem apply_mulVec (op : RegularImmersionMatrixRowOp A n)
    (M : Matrix (Fin n) (Fin n) A) (t : Fin n → A) :
    (op.apply M).mulVec t = op.applyGenerators (M.mulVec t) := by
  cases op with
  | add i k hik a =>
    simp only [apply, applyGenerators, Matrix.updateRow_mulVec, add_dotProduct,
      smul_dotProduct, smul_eq_mul, regularImmersionRowAdd]
    rfl
  | scale i a =>
    simp only [apply, applyGenerators, Matrix.updateRow_mulVec, smul_dotProduct, smul_eq_mul]
    rfl
  | swap i k => rfl

/-- Every elementary operation preserves the equation ideal. -/
theorem span_applyGenerators (op : RegularImmersionMatrixRowOp A n) (t : Fin n → A) :
    Ideal.span (Set.range (op.applyGenerators t)) = Ideal.span (Set.range t) := by
  have hdet : IsUnit (op.apply 1).det := op.det_isUnit 1 (by rw [Matrix.det_one]; exact isUnit_one)
  have h := span_range_mulVec_eq_of_isUnit_det (op.apply 1) hdet t
  rwa [op.apply_mulVec, Matrix.one_mulVec] at h

/-- Change the coefficient ring of an elementary operation. -/
def map {B : Type u} [CommRing B] (f : A →+* B) (op : RegularImmersionMatrixRowOp A n) :
    RegularImmersionMatrixRowOp B n :=
  match op with
  | .add i k hik a => .add i k hik (f a)
  | .scale i a => .scale i (Units.map f.toMonoidHom a)
  | .swap i k => .swap i k

theorem apply_map {B : Type u} [CommRing B] (f : A →+* B)
    (op : RegularImmersionMatrixRowOp A n) (M : Matrix (Fin n) (Fin n) A) :
    (op.apply M).map f = (op.map f).apply (M.map f) := by
  cases op with
  | add i k hik a =>
    apply Matrix.ext
    intro b l
    by_cases hb : b = i
    · subst b
      simp only [apply, map, Matrix.map_apply, Matrix.updateRow_self,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    · simp only [apply, map, Matrix.map_apply, Matrix.updateRow_ne hb]
  | scale i a =>
    apply Matrix.ext
    intro b l
    by_cases hb : b = i
    · subst b
      simp only [apply, map, Matrix.map_apply, Matrix.updateRow_self,
        Pi.smul_apply, smul_eq_mul, Units.coe_map, map_mul]
      rfl
    · simp only [apply, map, Matrix.map_apply, Matrix.updateRow_ne hb]
  | swap i k => rfl

end RegularImmersionMatrixRowOp

variable {A n}

/-- Equivalence generated by invertible elementary row operations. -/
def RegularImmersionMatrixReduction (M N : Matrix (Fin n) (Fin n) A) : Prop :=
  Relation.EqvGen (fun P Q ↦ ∃ op : RegularImmersionMatrixRowOp A n, Q = op.apply P) M N

theorem regularImmersionMatrixReduction_step (op : RegularImmersionMatrixRowOp A n)
    (M : Matrix (Fin n) (Fin n) A) : RegularImmersionMatrixReduction M (op.apply M) :=
  Relation.EqvGen.rel _ _ ⟨op, rfl⟩

/-- The first `r` columns have already been reduced to standard basis vectors. -/
def MatrixStandardColumns (M : Matrix (Fin n) (Fin n) A) (r : ℕ) : Prop :=
  ∀ l : Fin n, l.val < r → ∀ i, M i l = (1 : Matrix (Fin n) (Fin n) A) i l

theorem matrixStandardColumns_eq_one (M : Matrix (Fin n) (Fin n) A)
    (hM : MatrixStandardColumns M n) : M = 1 :=
  Matrix.ext fun i l ↦ hM l l.isLt i

/-- Adding a row whose entries in the completed columns vanish preserves them. -/
theorem matrixStandardColumns_rowAdd (M : Matrix (Fin n) (Fin n) A) (r : ℕ)
    (hM : MatrixStandardColumns M r) (i k : Fin n) (hik : i ≠ k) (a : A)
    (hk : r ≤ k.val) :
    MatrixStandardColumns ((RegularImmersionMatrixRowOp.add i k hik a).apply M) r := by
  intro l hl b
  by_cases hbi : b = i
  · subst b
    simp only [RegularImmersionMatrixRowOp.apply, Matrix.updateRow_self, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hM l hl]
    rw [Matrix.one_apply_ne (show k ≠ l by intro h; subst l; omega), mul_zero, add_zero]
  · simpa only [RegularImmersionMatrixRowOp.apply, Matrix.updateRow_ne hbi] using hM l hl b

/-- Clear any finite set of entries in a column with normalized pivot. Every
step preserves invertibility and all the previously completed columns. -/
theorem matrix_clear_pivot_column (M : Matrix (Fin n) (Fin n) A)
    (hM : IsUnit M.det) (k : Fin n) (hprev : MatrixStandardColumns M k.val)
    (hkk : M k k = 1) (S : Finset (Fin n)) :
    ∃ N : Matrix (Fin n) (Fin n) A,
      RegularImmersionMatrixReduction M N ∧ IsUnit N.det ∧
      MatrixStandardColumns N k.val ∧ N k k = 1 ∧
      ∀ i ∈ S, i ≠ k → N i k = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨M, Relation.EqvGen.refl _, hM, hprev, hkk, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨N, hred, hN, hcols, hpivot, hzero⟩ := ih
    by_cases hik : i = k
    · refine ⟨N, hred, hN, hcols, hpivot, ?_⟩
      intro b hb hbk
      rcases Finset.mem_insert.mp hb with hbi | hb
      · exact (hbk (hbi.trans hik)).elim
      · exact hzero b hb hbk
    · let op : RegularImmersionMatrixRowOp A n := .add i k hik (-N i k)
      refine ⟨op.apply N, Relation.EqvGen.trans _ _ _ hred
        (regularImmersionMatrixReduction_step op N), op.det_isUnit N hN,
        matrixStandardColumns_rowAdd N k.val hcols i k hik (-N i k) le_rfl, ?_, ?_⟩
      · simpa only [op, RegularImmersionMatrixRowOp.apply, Matrix.updateRow_ne (Ne.symm hik)]
          using hpivot
      · intro b hb hbk
        rcases Finset.mem_insert.mp hb with rfl | hb
        · simp only [op, RegularImmersionMatrixRowOp.apply, Matrix.updateRow_self,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpivot, mul_one, add_neg_cancel]
        · have hbi : b ≠ i := by intro h; subst b; exact hi hb
          simpa only [op, RegularImmersionMatrixRowOp.apply, Matrix.updateRow_ne hbi]
            using hzero b hb hbk

theorem matrixStandardColumns_rowScale (M : Matrix (Fin n) (Fin n) A) (r : ℕ)
    (hM : MatrixStandardColumns M r) (k : Fin n) (a : Aˣ) (hk : r ≤ k.val) :
    MatrixStandardColumns ((RegularImmersionMatrixRowOp.scale k a).apply M) r := by
  intro l hl b
  by_cases hbk : b = k
  · subst b
    simp only [RegularImmersionMatrixRowOp.apply, Matrix.updateRow_self,
      Pi.smul_apply, smul_eq_mul, hM l hl,
      Matrix.one_apply_ne (show k ≠ l by intro h; subst l; omega), mul_zero]
  · simpa only [RegularImmersionMatrixRowOp.apply, Matrix.updateRow_ne hbk] using hM l hl b

theorem matrixStandardColumns_rowPerm (M : Matrix (Fin n) (Fin n) A) (r : ℕ)
    (hM : MatrixStandardColumns M r) (e : Equiv.Perm (Fin n))
    (he : ∀ l : Fin n, l.val < r → e l = l) :
    MatrixStandardColumns (M.submatrix e id) r := by
  intro l hl b
  change M (e b) l = (1 : Matrix (Fin n) (Fin n) A) b l
  rw [hM l hl]
  have heq : e b = l ↔ b = l :=
    ⟨fun h ↦ e.injective (h.trans (he l hl).symm), fun h ↦ h ▸ he l hl⟩
  simp only [Matrix.one_apply, heq]

/-- One unit pivot completes the next column by row operations alone. -/
theorem matrix_reduce_unit_pivot (M : Matrix (Fin n) (Fin n) A)
    (hM : IsUnit M.det) (k i : Fin n) (hki : k ≤ i)
    (hprev : MatrixStandardColumns M k.val) (hp : IsUnit (M i k)) :
    ∃ N : Matrix (Fin n) (Fin n) A,
      RegularImmersionMatrixReduction M N ∧ IsUnit N.det ∧
      MatrixStandardColumns N (k.val + 1) := by
  obtain ⟨a, ha⟩ := hp
  let op₁ : RegularImmersionMatrixRowOp A n := .swap k i
  let M₁ := op₁.apply M
  have h₁ : MatrixStandardColumns M₁ k.val :=
    matrixStandardColumns_rowPerm M k.val hprev (Equiv.swap k i) (fun l hl ↦
      Equiv.swap_apply_of_ne_of_ne (by intro h; subst l; omega)
        (by intro h; subst l; exact (not_le_of_gt hl) hki))
  have hp₁ : M₁ k k = a.val := by
    change M (Equiv.swap k i k) k = a.val
    rw [Equiv.swap_apply_left]
    exact ha.symm
  let op₂ : RegularImmersionMatrixRowOp A n := .scale k a⁻¹
  let M₂ := op₂.apply M₁
  have h₂ : MatrixStandardColumns M₂ k.val :=
    matrixStandardColumns_rowScale M₁ k.val h₁ k a⁻¹ le_rfl
  have hp₂ : M₂ k k = 1 := by
    simp only [M₂, op₂, RegularImmersionMatrixRowOp.apply, Matrix.updateRow_self,
      Pi.smul_apply, smul_eq_mul, hp₁, Units.inv_mul]
  obtain ⟨N, hred, hN, hcols, hpivot, hzero⟩ := matrix_clear_pivot_column M₂
    (op₂.det_isUnit M₁ (op₁.det_isUnit M hM)) k h₂ hp₂ Finset.univ
  refine ⟨N, Relation.EqvGen.trans _ _ _ (regularImmersionMatrixReduction_step op₁ M)
    (Relation.EqvGen.trans _ _ _ (regularImmersionMatrixReduction_step op₂ M₁) hred), hN, ?_⟩
  intro l hl b
  by_cases hlk : l = k
  · subst l
    by_cases hbk : b = k
    · subst b
      simpa only [Matrix.one_apply_eq] using hpivot
    · rw [hzero b (Finset.mem_univ b) hbk, Matrix.one_apply_ne hbk]
  · exact hcols l (by have := Fin.val_ne_of_ne hlk; omega) b

/-- Standard columns remain standard after any base change of coefficient rings. -/
theorem matrixStandardColumns_map {B : Type u} [CommRing B] (f : A →+* B)
    (M : Matrix (Fin n) (Fin n) A) (r : ℕ) (hM : MatrixStandardColumns M r) :
    MatrixStandardColumns (M.map f) r := by
  intro l hl i
  simp only [Matrix.map_apply, hM l hl, Matrix.one_apply]
  split_ifs <;> simp only [map_one, map_zero]

/-- Zariski-local Gaussian elimination over arbitrary commutative rings.
A property of matrices that is invariant under elementary row operations and
can be checked on finite principal covers holds for every invertible matrix
as soon as it holds for the identity matrix. -/
theorem matrix_local_elementary_induction
    (P : (R : Type u) → [CommRing R] → Matrix (Fin n) (Fin n) R → Prop)
    (hone : ∀ (R : Type u) [CommRing R], P R 1)
    (hrow : ∀ (R : Type u) [CommRing R] (M N : Matrix (Fin n) (Fin n) R),
      RegularImmersionMatrixReduction M N → (P R M ↔ P R N))
    (hlocal : ∀ (R : Type u) [CommRing R] (M : Matrix (Fin n) (Fin n) R)
      {ι : Type} [Fintype ι] (s : ι → R), Ideal.span (Set.range s) = ⊤ →
      (∀ i, P (Localization.Away (s i)) (M.map (algebraMap R (Localization.Away (s i))))) →
      P R M)
    (M : Matrix (Fin n) (Fin n) A) (hM : IsUnit M.det) : P A M := by
  suffices ∀ r (R : Type u) [CommRing R] (k : ℕ), k + r = n →
      ∀ N : Matrix (Fin n) (Fin n) R, IsUnit N.det → MatrixStandardColumns N k → P R N by
    exact this n A 0 (zero_add n) M hM (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
  intro r
  induction r with
  | zero =>
    intro R _ k hk N _ hcols
    have hkn : k = n := by omega
    rw [hkn] at hcols
    rw [matrixStandardColumns_eq_one N hcols]
    exact hone R
  | succ r ih =>
    intro R _ k hk N hN hcols
    let p : Fin n := ⟨k, by omega⟩
    let s : {i : Fin n // p ≤ i} → R := fun i ↦ N i.val p
    have hspan : Ideal.span (Set.range s) = ⊤ :=
      matrix_remaining_column_span_eq_top N hN p (fun l hl ↦ hcols l hl)
    apply hlocal R N s hspan
    intro i
    let B := Localization.Away (s i)
    let f : R →+* B := algebraMap R B
    have hNB : IsUnit (N.map f).det := by
      change IsUnit (f.mapMatrix N).det
      rw [← RingHom.map_det]
      exact hN.map f
    have hp : IsUnit ((N.map f) i.val p) :=
      IsLocalization.Away.algebraMap_isUnit (s i)
    obtain ⟨T, hred, hT, hcolsT⟩ := matrix_reduce_unit_pivot (N.map f) hNB p i.val i.property
      (matrixStandardColumns_map f N k hcols) hp
    exact (hrow B (N.map f) T hred).mpr (ih B (k + 1) (by omega) T hT hcolsT)

end MatrixRowOperations

section IsomorphismConnectingNaturality

variable {K : Type u} [CommRing K]
variable {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
variable [X₁.IsSeparated] [X₂.IsSeparated] [Y₁.IsSeparated] [Y₂.IsSeparated]
variable {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
variable {sY₁ : Y₁ ⟶ Spec (CommRingCat.of K)} {sY₂ : Y₂ ⟶ Spec (CommRingCat.of K)}
variable {j₁ : Y₁ ⟶ X₁} {j₂ : Y₂ ⟶ X₂}

/-- Scheme-isomorphism transport preserves the positive connecting map.
This identifies the affine-open model with the original ambient scheme. -/
theorem H_dR_support_iso_connecting (hj₁ : j₁ ≫ sX₁ = sY₁) (hj₂ : j₂ ≫ sX₂ = sY₂)
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂)
    (heX : eX.hom ≫ sX₂ = sX₁) (heY : eY.hom ≫ sY₂ = sY₁)
    (hsq : eY.hom ≫ j₂ = j₁ ≫ eX.hom)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hY₁ : Nonempty (FinAffineCover Y₁)) (hY₂ : Nonempty (FinAffineCover Y₂))
    (n : ℤ) (b : H_dR sY₂ hY₂ (n - 1)) :
    H_dR_support_iso hj₁ hj₂ eX eY heX heY hsq hX₁ hX₂ hY₁ hY₂ n
      (H_dR_support_connecting hj₂ hX₂ hY₂ n b) =
    H_dR_support_connecting hj₁ hX₁ hY₁ n (H_dR_pullback heY hY₁ hY₂ (n - 1) b) := by
  classical
  let CX₂ := Classical.choice hX₂
  let ex := FinAffineCover.exists_refining_preimage hY₂ j₂ CX₂
  let CY₂ := ex.choose
  let ρ := ex.choose_spec.choose
  let hρ := ex.choose_spec.choose_spec
  let CX₁ := regularImmersionCoverPullbackIso eX CX₂
  let CY₁ := regularImmersionCoverPullbackIso eY CY₂
  have hρ₁ : ∀ i, CY₁.open_ i ≤ j₁ ⁻¹ᵁ CX₁.open_ (ρ i) := by
    intro i x hx
    change eX.hom (j₁ x) ∈ CX₂.open_ (ρ i)
    rw [← Scheme.Hom.comp_apply, ← hsq, Scheme.Hom.comp_apply]
    exact hρ i hx
  let pX := pullbackChainMap heX CX₁ CX₂ id (fun _ ↦ le_rfl)
  let pY := pullbackChainMap heY CY₁ CY₂ id (fun _ ↦ le_rfl)
  have hchain : (pullbackChainMap hj₁ CY₁ CX₁ ρ hρ₁).comp pX =
      pY.comp (pullbackChainMap hj₂ CY₂ CX₂ ρ hρ) :=
    pullbackChainMap_square heX hj₂ hj₁ heY hsq.symm CX₂ CX₁ CY₂ CY₁
      id (fun _ ↦ le_rfl) ρ hρ ρ hρ₁ id (fun _ ↦ le_rfl) rfl
  have h := supportMapOfCovers_connecting hj₂ hj₁ hX₂ hY₂ hX₁ hY₁
    CX₂ CY₂ CX₁ CY₁ ρ hρ ρ hρ₁ pX pY hchain n b
  rw [H_dR_pullback_eq_pullbackChainMap heY hY₁ hY₂ CY₁ CY₂ id (fun _ ↦ le_rfl)]
  exact h

end IsomorphismConnectingNaturality

section FixedComplementMatrixOperations

variable {K : Type u} [Field K] [CharZero K]
variable {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {j : Y ⟶ X} [IsOpenImmersion j]
variable (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))

/-- Simultaneously permuting the generators and their principal cover preserves
the normalized class, with the Čech and exterior signs already matched. -/
theorem localRegularImmersionClassOn_eq_of_permutation {q : ℕ}
    (t : Fin (q + 1) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (e : Equiv.Perm (Fin (q + 1))) (ht' : basicOpenSup sX (t ∘ e) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) :
    localRegularImmersionClassOn hj hTop (t ∘ e) ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  exact (closedLogarithmicCech_support_reindex hj hX hY
    (singleOpenCover hTop) (singleOpenCover hTop)
    (regularImmersionPairCover hTop (t ∘ e) ht') (regularImmersionPairCover hTop t ht)
    (fun _ ↦ 0) (fun _ ↦ le_preimage_top j _) (fun _ ↦ 0) (fun _ ↦ le_preimage_top j _)
    e (fun _ ↦ le_rfl) (regularImmersionPairGenerators hj t)
    (regularImmersionPairGenerators_isUnit hj hTop t ht)
    (regularImmersionPairGenerators_isUnit hj hTop (t ∘ e) ht') q le_rfl le_rfl
    (by change ((q + 1 + q : ℕ) : ℤ) = _; push_cast; omega)).symm

/-- Unit diagonal invariance on an arbitrary fixed complementary immersion. -/
theorem localRegularImmersionClassOn_eq_of_diagonal {q : ℕ}
    (t : Fin (q + 2) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (a : Fin (q + 2) → (Sec sX ⊤)ˣ)
    (ht' : basicOpenSup sX (fun i ↦ (a i).val * t i) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) :
    localRegularImmersionClassOn hj hTop (fun i ↦ (a i).val * t i) ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  let C := regularImmersionPairCover hTop t ht
  let aY : Fin (q + 2) → (Sec sY ⊤)ˣ :=
    fun i ↦ Units.map (secPullback hj (le_preimage_top j ⊤)).toMonoidHom (a i)
  have hgen : regularImmersionPairGenerators hj (fun i ↦ (a i).val * t i) =
      logarithmicDiagonalGenerators sY C (regularImmersionPairGenerators hj t) aY := by
    funext i
    exact map_mul (secPullback hj (le_preimage_top j ⊤)) _ _
  have htnew : ∀ i, IsUnit (secRes sY (show C.open_ i ≤ ⊤ from le_top)
      (regularImmersionPairGenerators hj (fun i ↦ (a i).val * t i) i)) := by
    rw [hgen]
    exact logarithmicDiagonalGenerators_isUnit sY C (regularImmersionPairGenerators hj t)
      (regularImmersionPairGenerators_isUnit hj hTop t ht) aY
  have hr : ∀ i, C.open_ i ≤
      (regularImmersionPairCover hTop (fun i ↦ (a i).val * t i) ht').open_ i := by
    intro i
    change j ⁻¹ᵁ X.basicOpen (secToΓ sX ⊤ (t i)) ≤
      j ⁻¹ᵁ X.basicOpen (secToΓ sX ⊤ ((a i).val * t i))
    exact (congrArg (fun O : X.Opens ↦ j ⁻¹ᵁ O) (basicOpen_unit_mul sX t a i)).ge
  have hreindex := closedLogarithmicCech_support_reindex hj hX hY
    (singleOpenCover hTop) (singleOpenCover hTop) C
    (regularImmersionPairCover hTop (fun i ↦ (a i).val * t i) ht')
    (fun _ ↦ 0) (fun _ ↦ le_preimage_top j _) (fun _ ↦ 0) (fun _ ↦ le_preimage_top j _)
    id hr (regularImmersionPairGenerators hj (fun i ↦ (a i).val * t i))
    (regularImmersionPairGenerators_isUnit hj hTop _ ht') htnew (q + 1) le_rfl le_rfl
    (n := 2 * (((q + 1 : ℕ) : ℤ) + 1))
    (by change ((q + 1 + 1 + (q + 1) : ℕ) : ℤ) = _; push_cast; omega)
  have hθ := (closedLogarithmicCech_toTotalClass_congr sY C _ htnew _ _ hgen
      (q + 1) le_rfl).trans
    (closedLogarithmicCech_diagonal_toTotalClass sY C (regularImmersionPairGenerators hj t)
      (regularImmersionPairGenerators_isUnit hj hTop t ht) aY q (Equiv.refl _) le_rfl)
  refine hreindex.trans ?_
  unfold localRegularImmersionClassOn ClosedCech.toSupportClass
  change H_dR_support_equiv hj hX hY (singleOpenCover hTop) C _ _ _
    (KComplex.fibConnecting _ _ ((cechDeRhamComplex sY C).H_equiv _
      (closedLogarithmicCech sY C _ htnew (q + 1) le_rfl).toTotalClass)) = _
  rw [hθ]

end FixedComplementMatrixOperations

section IsomorphismGeneratorNaturality

variable {K : Type u} [Field K] [CharZero K]
variable {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
variable [X₁.IsSeparated] [X₂.IsSeparated] [Y₁.IsSeparated] [Y₂.IsSeparated]
variable {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
variable {sY₁ : Y₁ ⟶ Spec (CommRingCat.of K)} {sY₂ : Y₂ ⟶ Spec (CommRingCat.of K)}
variable {j₁ : Y₁ ⟶ X₁} {j₂ : Y₂ ⟶ X₂} [IsOpenImmersion j₁] [IsOpenImmersion j₂]

/-- The normalized local fundamental class is invariant under isomorphisms
of the ambient scheme and its fixed complement. -/
theorem localRegularImmersionClassOn_iso (hj₁ : j₁ ≫ sX₁ = sY₁) (hj₂ : j₂ ≫ sX₂ = sY₂)
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂)
    (heX : eX.hom ≫ sX₂ = sX₁) (heY : eY.hom ≫ sY₂ = sY₁)
    (hsq : eY.hom ≫ j₂ = j₁ ≫ eX.hom)
    (hTop₁ : IsAffineOpen (⊤ : X₁.Opens)) (hTop₂ : IsAffineOpen (⊤ : X₂.Opens))
    {q : ℕ} (t : Fin (q + 1) → Sec sX₂ ⊤)
    (ht : basicOpenSup sX₂ t = j₂.opensRange)
    (ht' : basicOpenSup sX₁ (regularImmersionPulledGenerators heX t) = j₁.opensRange)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hY₁ : Nonempty (FinAffineCover Y₁)) (hY₂ : Nonempty (FinAffineCover Y₂)) :
    H_dR_support_iso hj₁ hj₂ eX eY heX heY hsq hX₁ hX₂ hY₁ hY₂ (2 * (q + 1 : ℤ))
      (localRegularImmersionClassOn hj₂ hTop₂ t ht hX₂ hY₂) =
    localRegularImmersionClassOn hj₁ hTop₁ (regularImmersionPulledGenerators heX t) ht' hX₁ hY₁ := by
  rw [localRegularImmersionClassOn_eq_connecting, H_dR_support_iso_connecting,
    localRegularImmersionClassOn_eq_connecting]
  exact congrArg (H_dR_support_connecting hj₁ hX₁ hY₁ _)
    (localRegularImmersionLogClassOn_pullback hj₂ hj₁ heX heY hsq hTop₂ hTop₁ t ht ht' hY₂ hY₁)

end IsomorphismGeneratorNaturality

section GlobalGeneratorTransport

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
variable {L : Type u} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

/-- The global support equivalence identifies the normalized generator class
on the top-open model with the normalized class on the original scheme. -/
theorem AffineOpenCoverSystem.Inclusion.globalSupportEquiv_symm_generatorClass
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K))
    (U : L) (W : X.Opens) (hD : D.open_ U = ⊤) (hE : E.open_ U = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (hTopU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤) (ht : basicOpenSup sX t = W)
    (htU : basicOpenSup ((D.open_ U).ι ≫ sX)
      (regularImmersionPulledGenerators (f := (D.open_ U).ι) rfl t) =
      (X.homOfLE (j.open_le U)).opensRange) :
    (j.globalSupportEquiv sX U W hD hE hX hW (2 * (q + 1 : ℤ))).symm
      (localRegularImmersionClassOn (j := W.ι) rfl hTop t
        (ht.trans (Scheme.Opens.opensRange_ι W).symm) hX hW) =
    j.generatorClass sX U hTopU (regularImmersionPulledGenerators (f := (D.open_ U).ι) rfl t)
      htU := by
  let eX : (D.open_ U).toScheme ≅ X :=
    IsOpenImmersion.isoOfRangeEq (D.open_ U).ι (𝟙 X) (by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι, hD,
        ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_of_isIso])
  let eW : (E.open_ U).toScheme ≅ W.toScheme :=
    IsOpenImmersion.isoOfRangeEq (E.open_ U).ι W.ι (by rw [hE])
  have heX : eX.hom = (D.open_ U).ι := by
    simpa only [Category.comp_id] using IsOpenImmersion.isoOfRangeEq_hom_fac
      (D.open_ U).ι (𝟙 X) _
  have heW : eW.hom ≫ W.ι = (E.open_ U).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have heXs : eX.hom ≫ sX = (D.open_ U).ι ≫ sX := by rw [heX]
  have hgen : regularImmersionPulledGenerators heXs t =
      regularImmersionPulledGenerators (f := (D.open_ U).ι) rfl t := by
    suffices ∀ (f : (D.open_ U).toScheme ⟶ X) (hf : f = (D.open_ U).ι)
        (hs : f ≫ sX = (D.open_ U).ι ≫ sX),
        regularImmersionPulledGenerators hs t =
          regularImmersionPulledGenerators (f := (D.open_ U).ι) rfl t from this _ heX heXs
    intro f hf hs
    subst f
    rfl
  have ht' : basicOpenSup ((D.open_ U).ι ≫ sX)
      (regularImmersionPulledGenerators heXs t) = (X.homOfLE (j.open_le U)).opensRange := by
    rw [hgen]; exact htU
  have h := localRegularImmersionClassOn_iso
    (j₁ := X.homOfLE (j.open_le U)) (j₂ := W.ι)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl eX eW heXs
    (by rw [← Category.assoc, heW]) (by rw [heX, heW, Scheme.homOfLE_ι])
    hTopU hTop t (ht.trans (Scheme.Opens.opensRange_ι W).symm) ht'
    ⟨D.cover U⟩ hX ⟨E.cover U⟩ hW
  simpa only [AffineOpenCoverSystem.Inclusion.globalSupportEquiv,
    AffineOpenCoverSystem.Inclusion.generatorClass, LinearEquiv.symm_symm, hgen] using h

end GlobalGeneratorTransport

section GeometricFiniteEquality

variable {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
variable {L : Type u} [DistribLattice L] [OrderBot L]
variable {D E : AffineOpenCoverSystem X L}

/-- Finite principal-cover descent detects equality in the actual supported
groups, with all fiber-to-cohomology comparisons included. -/
theorem AffineOpenCoverSystem.Inclusion.support_eq_of_finset_restrict_eq
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) (n : ℤ)
    (hvan : ∀ U : L, Subsingleton (j.Support sX U (n - 1)))
    (hbot : Subsingleton (j.Support sX ⊥ n))
    {ι : Type u} (S : Finset ι) (V : ι → L) (U : L) (hU : S.sup V = U)
    (hV : ∀ i, i ∈ S → V i ≤ U) {a b : j.Support sX U n}
    (hab : ∀ i (hi : i ∈ S),
      j.supportRestrict sX (hV i hi) n a = j.supportRestrict sX (hV i hi) n b) : a = b := by
  apply (j.supportEquiv sX U n).symm.injective
  apply (j.chainMap sX).fiber.eq_of_finset_restrict_eq
    ((j.chainMap sX).fiber_excision
      (D.restrictionSystem_excision sX) (E.restrictionSystem_excision sX)) n
    (fun V ↦ @Equiv.subsingleton _ _ (j.supportEquiv sX V (n - 1)).toEquiv (hvan V))
    (@Equiv.subsingleton _ _ (j.supportEquiv sX ⊥ n).toEquiv hbot) S V U hU hV
  intro i hi
  exact (j.supportEquiv sX (V i) n).injective (hab i hi)

end GeometricFiniteEquality

section AmbientGeneratorRestrictions

variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (sX : X ⟶ Spec (CommRingCat.of K))

/-- Equations viewed as global functions on an ambient open subscheme. -/
def ambientRegularImmersionGenerators {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤) (O : X.Opens) :
    Fin (q + 1) → Sec (O.ι ≫ sX) ⊤ :=
  regularImmersionPulledGenerators (f := O.ι) rfl t

theorem ambientRegularImmersionGenerators_complement {q : ℕ}
    (t : Fin (q + 1) → Sec sX ⊤) (W O : X.Opens) (ht : basicOpenSup sX t = W) :
    basicOpenSup (O.ι ≫ sX) (ambientRegularImmersionGenerators sX t O) = O.ι ⁻¹ᵁ W := by
  apply le_antisymm
  · simpa only [ht, ambientRegularImmersionGenerators] using
      regularImmersionPulledComplement_le (f := O.ι) rfl t
  · intro x hx
    have hx' : x.val ∈ basicOpenSup sX t := by rw [ht]; exact hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
    apply Opens.mem_iSup.mpr
    refine ⟨i, ?_⟩
    change x ∈ O.toScheme.basicOpen
      (secToΓ (O.ι ≫ sX) ⊤ (regularImmersionPulledGenerators (f := O.ι) rfl t i))
    rwa [regularImmersionPulledGenerators_basicOpen]

variable {L : Type u} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

theorem ambientRegularImmersionGenerators_model_complement (j : D.Inclusion E)
    {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤) (W : X.Opens) (ht : basicOpenSup sX t = W)
    (U : L) (hE : E.open_ U = W ⊓ D.open_ U) :
    basicOpenSup ((D.open_ U).ι ≫ sX)
      (ambientRegularImmersionGenerators sX t (D.open_ U)) =
      (X.homOfLE (j.open_le U)).opensRange := by
  rw [ambientRegularImmersionGenerators_complement sX t W _ ht,
    Scheme.opensRange_homOfLE, hE]
  apply Opens.ext
  ext x
  change x.val ∈ W ↔ x.val ∈ W ∧ x.val ∈ D.open_ U
  exact ⟨fun h ↦ ⟨h, x.property⟩, fun h ↦ h.1⟩

theorem ambientRegularImmersionGenerators_restrict (D : AffineOpenCoverSystem X L)
    {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤) {U V : L} (h : V ≤ U) :
    D.generatorsRestrict sX h (ambientRegularImmersionGenerators sX t (D.open_ U)) =
      ambientRegularImmersionGenerators sX t (D.open_ V) := by
  funext i
  change ((D.open_ U).ι.appLE ⊤ ⊤ _ ≫
      (X.homOfLE (OrderHomClass.mono D.open_ h)).appLE ⊤ ⊤ _).hom (t i) =
    ((D.open_ V).ι.appLE ⊤ ⊤ _).hom (t i)
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.homOfLE_ι]

/-- An affine-open witness supplies the one-chart ambient cover used by the
normalized constructor on that open. -/
theorem regularImmersion_isAffineOpen_top {O : X.Opens} (hO : IsAffineOpen O) :
    IsAffineOpen (⊤ : O.toScheme.Opens) := by
  let : IsAffine O.toScheme := hO
  exact isAffineOpen_top _

end AmbientGeneratorRestrictions

section AbstractNormalizedRestriction

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
variable {L : Type u} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

/-- Extensionality in the equations, with their dependent complement witnesses. -/
theorem localRegularImmersionClassOn_congr
    {Y : Scheme.{u}} [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} [IsOpenImmersion j] (hj : j ≫ sX = sY)
    (hTop : IsAffineOpen (⊤ : X.Opens)) {q : ℕ}
    (t t' : Fin (q + 1) → Sec sX ⊤)
    (ht : basicOpenSup sX t = j.opensRange) (ht' : basicOpenSup sX t' = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (h : t = t') :
    localRegularImmersionClassOn hj hTop t ht hX hY =
      localRegularImmersionClassOn hj hTop t' ht' hX hY := by
  cases h
  rfl

/-- Normalized restriction through the ambient-model equivalence, proved
before specializing the lattice and its finite affine covers. -/
theorem AffineOpenCoverSystem.Inclusion.globalSupportRestrict_generatorClass
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K))
    (U I : L) (hIU : I ≤ U) (W : X.Opens) (hD : D.open_ U = ⊤) (hE : E.open_ U = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (hTopU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (hTopI : IsAffineOpen (⊤ : (D.open_ I).toScheme.Opens))
    {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤) (ht : basicOpenSup sX t = W)
    (htU : basicOpenSup ((D.open_ U).ι ≫ sX)
      (ambientRegularImmersionGenerators sX t (D.open_ U)) =
      (X.homOfLE (j.open_le U)).opensRange)
    (htI : basicOpenSup ((D.open_ I).ι ≫ sX)
      (ambientRegularImmersionGenerators sX t (D.open_ I)) =
      (X.homOfLE (j.open_le I)).opensRange) :
    j.supportRestrict sX hIU (2 * (q + 1 : ℤ))
      ((j.globalSupportEquiv sX U W hD hE hX hW (2 * (q + 1 : ℤ))).symm
        (localRegularImmersionClassOn (j := W.ι) rfl hTop t
          (ht.trans (Scheme.Opens.opensRange_ι W).symm) hX hW)) =
      j.generatorClass sX I hTopI (ambientRegularImmersionGenerators sX t (D.open_ I)) htI := by
  rw [j.globalSupportEquiv_symm_generatorClass sX U W hD hE hX hW hTop hTopU t ht htU]
  have hgen := ambientRegularImmersionGenerators_restrict sX D t hIU
  have htR : basicOpenSup ((D.open_ I).ι ≫ sX)
      (D.generatorsRestrict sX hIU (ambientRegularImmersionGenerators sX t (D.open_ U))) =
      (X.homOfLE (j.open_le I)).opensRange := by
    rw [hgen]; exact htI
  have hr := j.generatorClass_restrict sX hIU hTopU hTopI
    (ambientRegularImmersionGenerators sX t (D.open_ U)) htU htR
  exact hr.trans (localRegularImmersionClassOn_congr _ hTopI _ _ htR htI _ _ hgen)

end AbstractNormalizedRestriction

section NormalizedFiniteRestrictions

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
variable (sX : X ⟶ Spec (CommRingCat.of K))
variable (V : FinAffineCover X) (W : X.Opens) (CW : FinAffineCover W.toScheme)

/-- The normalized class on one chart, in the geometric model used by finite
supported gluing. -/
def finiteAffineGeneratorClass {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤)
    (ht : basicOpenSup sX t = W) (i : Fin V.m) :
    (finiteAffineSupportInclusion V W CW).Support sX (affineChartLabel V i)
      (2 * (q + 1 : ℤ)) :=
  (finiteAffineSupportInclusion V W CW).generatorClass sX (affineChartLabel V i)
    (regularImmersion_isAffineOpen_top (by
      change IsAffineOpen (finiteBasisOpen (affineIntersectionHom V) (affineChartLabel V i))
      rw [affineIntersection_open_chart]
      exact V.isAffine i))
    (ambientRegularImmersionGenerators sX t
      ((affineIntersectionCoverSystem V).open_ (affineChartLabel V i)))
    (ambientRegularImmersionGenerators_model_complement sX
      (finiteAffineSupportInclusion V W CW) t W ht (affineChartLabel V i) rfl)

/-- Restriction of the normalized global affine class is its normalized
chart class under the actual finite-cover supported restriction map. -/
theorem finiteAffineSupportRestrict_generatorClass
    (hTop : IsAffineOpen (⊤ : X.Opens)) {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤)
    (ht : basicOpenSup sX t = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (i : Fin V.m) :
    finiteAffineSupportRestrict V W CW sX hX hW (2 * (q + 1 : ℤ)) i
      (localRegularImmersionClassOn (j := W.ι) rfl hTop t
        (ht.trans (Scheme.Opens.opensRange_ι W).symm) hX hW) =
      finiteAffineGeneratorClass sX V W CW t ht i := by
  let D := affineIntersectionCoverSystem V
  let j := finiteAffineSupportInclusion V W CW
  have hD : D.open_ ⊤ = ⊤ := affineIntersection_open_top V
  have hE : (D.complementSystem W CW).open_ ⊤ = W := by
    change W ⊓ D.open_ ⊤ = W
    rw [hD, inf_top_eq]
  have hTopU : IsAffineOpen (⊤ : (D.open_ ⊤).toScheme.Opens) :=
    regularImmersion_isAffineOpen_top (hD.symm ▸ hTop)
  have htU := ambientRegularImmersionGenerators_model_complement sX j t W ht ⊤ rfl
  have htI := ambientRegularImmersionGenerators_model_complement sX j t W ht
    (affineChartLabel V i) rfl
  have hI : IsAffineOpen (⊤ : (D.open_ (affineChartLabel V i)).toScheme.Opens) :=
    regularImmersion_isAffineOpen_top (by
      change IsAffineOpen (finiteBasisOpen (affineIntersectionHom V) (affineChartLabel V i))
      rw [affineIntersection_open_chart]
      exact V.isAffine i)
  exact j.globalSupportRestrict_generatorClass sX ⊤ (affineChartLabel V i) le_top
    W hD hE hX hW hTop hTopU hI t ht htU htI

/-- Equality of normalized supported classes is detected on a finite affine
cover, using purity in the preceding degree on its finite unions. -/
theorem localRegularImmersionClass_eq_of_finite_restrict_eq
    (hTop : IsAffineOpen (⊤ : X.Opens)) {q : ℕ}
    (t t' : Fin (q + 1) → Sec sX ⊤) (ht : basicOpenSup sX t = W)
    (ht' : basicOpenSup sX t' = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hvan : ∀ U : LowerSet (AffineIntersectionIndex.{u} V.m),
      Subsingleton ((finiteAffineSupportInclusion V W CW).Support sX U (2 * (q + 1 : ℤ) - 1)))
    (hlocal : ∀ i, finiteAffineGeneratorClass sX V W CW t' ht' i =
      finiteAffineGeneratorClass sX V W CW t ht i) :
    localRegularImmersionClassOn (j := W.ι) rfl hTop t'
        (ht'.trans (Scheme.Opens.opensRange_ι W).symm) hX hW =
      localRegularImmersionClassOn (j := W.ι) rfl hTop t
        (ht.trans (Scheme.Opens.opensRange_ι W).symm) hX hW := by
  let j := finiteAffineSupportInclusion V W CW
  let e := finiteAffineGlobalSupportEquiv V W CW sX hX hW (2 * (q + 1 : ℤ))
  let a := localRegularImmersionClassOn (j := W.ι) rfl hTop t'
    (ht'.trans (Scheme.Opens.opensRange_ι W).symm) hX hW
  let b := localRegularImmersionClassOn (j := W.ι) rfl hTop t
    (ht.trans (Scheme.Opens.opensRange_ι W).symm) hX hW
  have hres : ∀ i ∈ (Finset.univ : Finset (ULift.{u} (Fin V.m))),
      j.supportRestrict sX (show affineChartLabel V i.down ≤ ⊤ from le_top)
        (2 * (q + 1 : ℤ)) (e.symm a) =
      j.supportRestrict sX (show affineChartLabel V i.down ≤ ⊤ from le_top)
        (2 * (q + 1 : ℤ)) (e.symm b) := by
    intro i _
    exact (finiteAffineSupportRestrict_generatorClass sX V W CW hTop t' ht' hX hW i.down).trans
      ((hlocal i.down).trans
        (finiteAffineSupportRestrict_generatorClass sX V W CW hTop t ht hX hW i.down).symm)
  have heq := j.support_eq_of_finset_restrict_eq sX (2 * (q + 1 : ℤ)) hvan
    (j.support_subsingleton_of_open_eq sX ⊥ (finiteAffineSupportInclusion_bot V W CW) _)
    Finset.univ (fun i : ULift.{u} (Fin V.m) ↦ affineChartLabel V i.down) ⊤
    (affineChartLabel_cover V) (fun _ _ ↦ le_top) hres
  exact e.symm.injective heq

end NormalizedFiniteRestrictions

section OpenSupportedPurity

variable {K : Type u} [CommRing K] {X : Scheme.{u}}

/-- Purity in the preceding degree on open subpairs. The formulation allows
any presentation of an open complement, so it is stable under restriction
and the isomorphisms used by finite affine-cover descent. -/
def RegularImmersionOpenPurity (sX : X ⟶ Spec (CommRingCat.of K)) (W : X.Opens) (n : ℤ) : Prop :=
  ∀ (T Z : Scheme.{u}) [T.IsSeparated] [Z.IsSeparated]
    (sT : T ⟶ Spec (CommRingCat.of K)) (sZ : Z ⟶ Spec (CommRingCat.of K))
    (j : Z ⟶ T) [IsOpenImmersion j] (hj : j ≫ sT = sZ)
    (f : T ⟶ X) [IsOpenImmersion f], f ≫ sX = sT → j.opensRange = f ⁻¹ᵁ W →
    ∀ (hT : Nonempty (FinAffineCover T)) (hZ : Nonempty (FinAffineCover Z)),
      Subsingleton (H_dR_support hj hT hZ (n - 1))

theorem RegularImmersionOpenPurity.restrict
    {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {n : ℤ}
    (hp : RegularImmersionOpenPurity sX W n)
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (f : Y ⟶ X) [IsOpenImmersion f] (hf : f ≫ sX = sY) :
    RegularImmersionOpenPurity sY (f ⁻¹ᵁ W) n := by
  intro T Z _ _ sT sZ j _ hj g _ hg hW hT hZ
  apply hp T Z sT sZ j hj (g ≫ f)
  · rw [Category.assoc, hf, hg]
  · simpa only [Scheme.Hom.comp_preimage] using hW

variable [X.IsSeparated]

/-- Open-subpair purity supplies exactly the vanishing hypotheses of the
finite affine supported restriction system, including finite unions. -/
theorem RegularImmersionOpenPurity.finiteAffine
    {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {n : ℤ}
    (hp : RegularImmersionOpenPurity sX W n)
    (V : FinAffineCover X) (CW : FinAffineCover W.toScheme)
    (U : LowerSet (AffineIntersectionIndex.{u} V.m)) :
    Subsingleton ((finiteAffineSupportInclusion V W CW).Support sX U (n - 1)) := by
  let D := affineIntersectionCoverSystem V
  let E := D.complementSystem W CW
  let j := finiteAffineSupportInclusion V W CW
  apply hp (D.open_ U).toScheme (E.open_ U).toScheme
    ((D.open_ U).ι ≫ sX) ((E.open_ U).ι ≫ sX) (X.homOfLE (j.open_le U))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (D.open_ U).ι rfl
  rw [Scheme.opensRange_homOfLE]
  apply Opens.ext
  ext x
  change x.val ∈ W ∧ x.val ∈ D.open_ U ↔ x.val ∈ W
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.property⟩⟩

end OpenSupportedPurity

section CanonicalComplementComparison

variable {K : Type u} [Field K] [CharZero K]
variable {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {j : Y ⟶ X} [IsOpenImmersion j]

omit [CharZero K] [X.IsSeparated] in
/-- Pulling equations along the identity does not change them. -/
theorem regularImmersionPulledGenerators_id {q : ℕ} (t : Fin (q + 1) → Sec sX ⊤) :
    regularImmersionPulledGenerators (Category.id_comp sX) t = t := by
  funext i
  change (Scheme.Hom.appLE (𝟙 X) ⊤ ⊤ _).hom (t i) = t i
  simp only [Scheme.Hom.appLE]
  change (𝟙 _ ≫ X.presheaf.map (𝟙 _)).hom (t i) = t i
  erw [X.presheaf.map_id, Category.id_comp]
  rfl

/-- Equality may be proved using the canonical open complement, independently
of the chosen presentation of that complement. -/
theorem localRegularImmersionClassOn_eq_of_canonical_eq
    (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))
    {q : ℕ} (t t' : Fin (q + 1) → Sec sX ⊤)
    (ht : basicOpenSup sX t = j.opensRange) (ht' : basicOpenSup sX t' = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hW : Nonempty (FinAffineCover j.opensRange.toScheme))
    (heq : localRegularImmersionClassOn (j := j.opensRange.ι) rfl hTop t'
        (ht'.trans (Scheme.Opens.opensRange_ι _).symm) hX hW =
      localRegularImmersionClassOn (j := j.opensRange.ι) rfl hTop t
        (ht.trans (Scheme.Opens.opensRange_ι _).symm) hX hW) :
    localRegularImmersionClassOn hj hTop t' ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  let e : Y ≅ j.opensRange.toScheme := IsOpenImmersion.isoOfRangeEq j j.opensRange.ι (by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
      Scheme.Opens.opensRange_ι])
  have he : e.hom ≫ j.opensRange.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hs : e.hom ≫ (j.opensRange.ι ≫ sX) = sY := by rw [← Category.assoc, he, hj]
  have hsq : e.hom ≫ j.opensRange.ι = j ≫ (Iso.refl X).hom := by
    simpa only [Iso.refl_hom, Category.comp_id] using he
  have hc : ∀ (v : Fin (q + 1) → Sec sX ⊤)
      (hv : basicOpenSup sX v = j.opensRange),
      H_dR_support_iso hj rfl (Iso.refl X) e (Category.id_comp sX) hs hsq
        hX hX hY hW (2 * (q + 1 : ℤ))
        (localRegularImmersionClassOn (j := j.opensRange.ι) rfl hTop v
          (hv.trans (Scheme.Opens.opensRange_ι _).symm) hX hW) =
        localRegularImmersionClassOn hj hTop v hv hX hY := by
    intro v hv
    have hv' : basicOpenSup sX (regularImmersionPulledGenerators (Category.id_comp sX) v) =
        j.opensRange := by rw [regularImmersionPulledGenerators_id]; exact hv
    have h := localRegularImmersionClassOn_iso hj rfl (Iso.refl X) e
      (Category.id_comp sX) hs hsq hTop hTop v
      (hv.trans (Scheme.Opens.opensRange_ι _).symm) hv' hX hX hY hW
    simpa only [regularImmersionPulledGenerators_id] using h
  rw [← hc t' ht', ← hc t ht, heq]

end CanonicalComplementComparison

section FinitePrincipalCovers

variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (sX : X ⟶ Spec (CommRingCat.of K))

/-- Equations generating the unit ideal give a finite principal affine cover. -/
def regularImmersionPrincipalCover (hTop : IsAffineOpen (⊤ : X.Opens))
    {m : ℕ} (a : Fin m → Sec sX ⊤) (ha : Ideal.span (Set.range a) = ⊤) :
    FinAffineCover X where
  m := m
  open_ i := X.basicOpen (secToΓ sX ⊤ (a i))
  isAffine i := hTop.basicOpen _
  covers := by
    have hone : (1 : Sec sX ⊤) ∈ Ideal.span (Set.range a) := by rw [ha]; trivial
    have h := basicOpen_le_basicOpenSup_of_mem_span sX a hone
    rw [map_one, X.basicOpen_one] at h
    exact top_unique h

/-- The image of a unimodular family is unimodular under every ring map. -/
theorem span_range_map_eq_top {A B : Type u} [CommRing A] [CommRing B]
    {ι : Type} (f : A →+* B) (a : ι → A) (ha : Ideal.span (Set.range a) = ⊤) :
    Ideal.span (Set.range (f ∘ a)) = ⊤ := by
  rw [Set.range_comp, ← Ideal.map_span, ha, Ideal.map_top]

end FinitePrincipalCovers

section IntrinsicRowAddition

variable {K : Type u} [Field K] [CharZero K]
variable {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {j : Y ⟶ X} [IsOpenImmersion j]

/-- Arbitrary-coefficient row addition on an affine pair. The two principal
coefficient opens are constructed here; purity supplies their descent. -/
theorem localRegularImmersionClassOn_eq_of_rowAdd_general
    (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))
    {q : ℕ} (t : Fin (q + 2) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (i k : Fin (q + 2)) (hik : i ≠ k) (a : Sec sX ⊤)
    (ht' : basicOpenSup sX (regularImmersionRowAdd t i k a) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hp : RegularImmersionOpenPurity sX j.opensRange (2 * (q + 2 : ℤ))) :
    localRegularImmersionClassOn hj hTop (regularImmersionRowAdd t i k a) ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  let W := j.opensRange
  let CW := regularImmersionPairCover (j := W.ι) hTop t
    (ht.trans (Scheme.Opens.opensRange_ι W).symm)
  let coefficients : Fin 2 → Sec sX ⊤ := ![a, 1 + a]
  have hcoeff : Ideal.span (Set.range coefficients) = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have ha : a ∈ Ideal.span (Set.range coefficients) := Ideal.subset_span ⟨0, rfl⟩
    have hb : 1 + a ∈ Ideal.span (Set.range coefficients) := Ideal.subset_span ⟨1, rfl⟩
    simpa only [add_sub_cancel_right] using Ideal.sub_mem _ hb ha
  let V := regularImmersionPrincipalCover sX hTop coefficients hcoeff
  apply localRegularImmersionClassOn_eq_of_canonical_eq hj hTop t _ ht ht' hX hY ⟨CW⟩
  apply localRegularImmersionClass_eq_of_finite_restrict_eq sX V W CW hTop t _ ht ht'
    hX ⟨CW⟩ (hp.finiteAffine V CW)
  intro l
  let D := affineIntersectionCoverSystem V
  let E := D.complementSystem W CW
  let J := finiteAffineSupportInclusion V W CW
  let O := D.open_ (affineChartLabel V l)
  let ρ := secPullback (f := O.ι) (sY := sX) rfl (le_preimage_top O.ι ⊤)
  have hO : O = V.open_ l := affineIntersection_open_chart V l
  have hTopO : IsAffineOpen (⊤ : O.toScheme.Opens) :=
    regularImmersion_isAffineOpen_top (hO.symm ▸ V.isAffine l)
  have hgen : ambientRegularImmersionGenerators sX (regularImmersionRowAdd t i k a) O =
      regularImmersionRowAdd (ambientRegularImmersionGenerators sX t O) i k (ρ a) :=
    regularImmersionRowAdd_map ρ.toRingHom t i k a
  have htO := ambientRegularImmersionGenerators_model_complement sX J t W ht
    (affineChartLabel V l) rfl
  have htO' := ambientRegularImmersionGenerators_model_complement sX J
    (regularImmersionRowAdd t i k a) W ht' (affineChartLabel V l) rfl
  have htR : basicOpenSup (O.ι ≫ sX)
      (regularImmersionRowAdd (ambientRegularImmersionGenerators sX t O) i k (ρ a)) =
      (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange := by
    rw [← hgen]; exact htO'
  have hu : IsUnit (ρ (coefficients l)) :=
    isUnit_secPullback_of_range_le_basicOpen (f := O.ι) rfl _ (by
      rw [Scheme.Opens.opensRange_ι, hO]; exact le_rfl)
  have hc : localRegularImmersionClassOn
        (j := X.homOfLE (J.open_le (affineChartLabel V l)))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hTopO
        (regularImmersionRowAdd (ambientRegularImmersionGenerators sX t O) i k (ρ a)) htR
        ⟨D.cover (affineChartLabel V l)⟩ ⟨E.cover (affineChartLabel V l)⟩ =
      localRegularImmersionClassOn
        (j := X.homOfLE (J.open_le (affineChartLabel V l)))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hTopO
        (ambientRegularImmersionGenerators sX t O) htO
        ⟨D.cover (affineChartLabel V l)⟩ ⟨E.cover (affineChartLabel V l)⟩ := by
    have hunit : IsUnit (ρ a) ∨ IsUnit (1 + ρ a) := by
      fin_cases l
      · exact Or.inl hu
      · change IsUnit (ρ (1 + a)) at hu
        exact Or.inr (by simpa only [map_add, map_one] using hu)
    rcases hunit with ha | ha
    · exact localRegularImmersionClassOn_eq_of_isUnit_rowAdd _ hTopO _ htO i k hik
        (ρ a) ha htR _ _
    · exact localRegularImmersionClassOn_eq_of_one_add_isUnit_rowAdd _ hTopO _ htO i k hik
        (ρ a) ha htR _ _
  exact (localRegularImmersionClassOn_congr _ hTopO _ _ htO' htR _ _ hgen).trans hc

end IntrinsicRowAddition

section NormalizedMatrixPredicate

variable {K : Type u} [Field K] [CharZero K]

/-- Elementary row operations preserve the normalized class on a fixed pair. -/
theorem localRegularImmersionClassOn_eq_of_rowOp
    {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} [IsOpenImmersion j]
    (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))
    {q : ℕ} (op : RegularImmersionMatrixRowOp (Sec sX ⊤) (q + 2))
    (t : Fin (q + 2) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (ht' : basicOpenSup sX (op.applyGenerators t) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hp : RegularImmersionOpenPurity sX j.opensRange (2 * (q + 2 : ℤ))) :
    localRegularImmersionClassOn hj hTop (op.applyGenerators t) ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  cases op with
  | add i k hik a =>
    exact localRegularImmersionClassOn_eq_of_rowAdd_general hj hTop t ht i k hik a ht' hX hY hp
  | swap i k =>
    exact localRegularImmersionClassOn_eq_of_permutation hj hTop t ht (Equiv.swap i k) ht' hX hY
  | scale i a =>
    let d : Fin (q + 2) → (Sec sX ⊤)ˣ := fun l ↦ if l = i then a else 1
    have heq : (fun l ↦ (d l).val * t l) = Function.update t i (a.val * t i) := by
      funext l
      by_cases hl : l = i
      · subst l; simp only [d, ite_eq_left rfl, Function.update_self]
      · simp only [d, ite_eq_right hl, Units.val_one, one_mul, Function.update_of_ne hl]
    have htd : basicOpenSup sX (fun l ↦ (d l).val * t l) = j.opensRange := by
      rw [heq]; exact ht'
    have h := localRegularImmersionClassOn_eq_of_diagonal hj hTop t ht d htd hX hY
    exact (localRegularImmersionClassOn_congr hj hTop _ _ ht' htd hX hY heq.symm).trans h

/-- A matrix preserves normalized classes after every map from its coefficient
ring to the global functions of an affine pair satisfying open-subpair purity. -/
def RegularImmersionMatrixInvariant (K R : Type u) [Field K] [CharZero K] [CommRing R]
    (q : ℕ) (M : Matrix (Fin (q + 2)) (Fin (q + 2)) R) : Prop :=
  ∀ (X Y : Scheme.{u}) [X.IsSeparated] [Y.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (j : Y ⟶ X) [IsOpenImmersion j] (hj : j ≫ sX = sY)
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (f : R →+* Sec sX ⊤) (t : Fin (q + 2) → Sec sX ⊤)
    (ht : basicOpenSup sX t = j.opensRange)
    (ht' : basicOpenSup sX ((M.map f).mulVec t) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)),
    RegularImmersionOpenPurity sX j.opensRange (2 * (q + 2 : ℤ)) →
    localRegularImmersionClassOn hj hTop ((M.map f).mulVec t) ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY

variable (K) {R : Type u} [CommRing R] {q : ℕ}

/-- The identity matrix fixes the class. -/
theorem RegularImmersionMatrixInvariant.one :
    RegularImmersionMatrixInvariant K R q 1 := by
  intro X Y _ _ sX sY j _ hj hTop f t ht ht' hX hY hp
  have heq : ((1 : Matrix (Fin (q + 2)) (Fin (q + 2)) R).map f).mulVec t = t := by
    rw [Matrix.map_one f f.map_zero f.map_one, Matrix.one_mulVec]
  exact localRegularImmersionClassOn_congr hj hTop _ _ ht' ht hX hY heq

/-- A single elementary operation does not change matrix invariance. -/
theorem RegularImmersionMatrixInvariant.rowOp
    (op : RegularImmersionMatrixRowOp R (q + 2))
    (M : Matrix (Fin (q + 2)) (Fin (q + 2)) R) :
    RegularImmersionMatrixInvariant K R q (op.apply M) ↔ RegularImmersionMatrixInvariant K R q M := by
  have hstep : ∀ (X Y : Scheme.{u}) [X.IsSeparated] [Y.IsSeparated]
      (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
      (j : Y ⟶ X) [IsOpenImmersion j] (hj : j ≫ sX = sY)
      (hTop : IsAffineOpen (⊤ : X.Opens))
      (f : R →+* Sec sX ⊤) (t : Fin (q + 2) → Sec sX ⊤)
      (ht : basicOpenSup sX ((M.map f).mulVec t) = j.opensRange)
      (ht' : basicOpenSup sX (((op.apply M).map f).mulVec t) = j.opensRange)
      (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)),
      RegularImmersionOpenPurity sX j.opensRange (2 * (q + 2 : ℤ)) →
      localRegularImmersionClassOn hj hTop (((op.apply M).map f).mulVec t) ht' hX hY =
        localRegularImmersionClassOn hj hTop ((M.map f).mulVec t) ht hX hY := by
    intro X Y _ _ sX sY j _ hj hTop f t ht ht' hX hY hp
    have heq := congrArg (fun N ↦ N.mulVec t) (op.apply_map f M)
    rw [(op.map f).apply_mulVec] at heq
    have htc : basicOpenSup sX ((op.map f).applyGenerators ((M.map f).mulVec t)) =
        j.opensRange := by rw [← heq]; exact ht'
    have hc := localRegularImmersionClassOn_eq_of_rowOp hj hTop (op.map f)
      ((M.map f).mulVec t) ht htc hX hY hp
    exact (localRegularImmersionClassOn_congr hj hTop _ _ ht' htc hX hY heq).trans hc
  have hcomplement : ∀ {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
      (f : R →+* Sec sX ⊤) (t : Fin (q + 2) → Sec sX ⊤),
      basicOpenSup sX (((op.apply M).map f).mulVec t) =
        basicOpenSup sX ((M.map f).mulVec t) := by
    intro X sX f t
    rw [op.apply_map f M, (op.map f).apply_mulVec]
    exact basicOpenSup_eq_of_ideal_eq sX _ _ ((op.map f).span_applyGenerators _)
  constructor
  · intro h X Y _ _ sX sY j _ hj hTop f t ht ht' hX hY hp
    have ht'' := (hcomplement sX f t).trans ht'
    exact (hstep X Y sX sY j hj hTop f t ht' ht'' hX hY hp).symm.trans
      (h X Y sX sY j hj hTop f t ht ht'' hX hY hp)
  · intro h X Y _ _ sX sY j _ hj hTop f t ht ht' hX hY hp
    have ht'' := (hcomplement sX f t).symm.trans ht'
    exact (hstep X Y sX sY j hj hTop f t ht'' ht' hX hY hp).trans
      (h X Y sX sY j hj hTop f t ht ht'' hX hY hp)

/-- Invariance is constant along a finite sequence of elementary operations. -/
theorem RegularImmersionMatrixInvariant.reduction
    (M N : Matrix (Fin (q + 2)) (Fin (q + 2)) R)
    (h : RegularImmersionMatrixReduction M N) :
    RegularImmersionMatrixInvariant K R q M ↔ RegularImmersionMatrixInvariant K R q N := by
  induction h with
  | rel M N h =>
    obtain ⟨op, rfl⟩ := h
    exact (RegularImmersionMatrixInvariant.rowOp K op M).symm
  | refl M => exact Iff.rfl
  | symm M N h ih => exact ih.symm
  | trans M N P h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

end NormalizedMatrixPredicate

section MatrixLocality

variable (K : Type u) [Field K] [CharZero K]
variable {R : Type u} [CommRing R] {q : ℕ}

/-- The normalized-class matrix predicate descends over any finite principal
cover of its coefficient ring. Localization is mapped to chart functions by
its universal property, so no choice of affine coordinate presentation enters. -/
theorem RegularImmersionMatrixInvariant.local
    (M : Matrix (Fin (q + 2)) (Fin (q + 2)) R)
    {ι : Type} [Fintype ι] (a : ι → R) (ha : Ideal.span (Set.range a) = ⊤)
    (hloc : ∀ i, RegularImmersionMatrixInvariant K (Localization.Away (a i)) q
      (M.map (algebraMap R (Localization.Away (a i))))) :
    RegularImmersionMatrixInvariant K R q M := by
  intro X Y _ _ sX sY j _ hj hTop f t ht ht' hX hY hp
  let W := j.opensRange
  let CW := regularImmersionPairCover (j := W.ι) hTop t
    (ht.trans (Scheme.Opens.opensRange_ι W).symm)
  let e := Fintype.equivFin ι
  let b : Fin (Fintype.card ι) → Sec sX ⊤ := fun l ↦ f (a (e.symm l))
  have hrange : Set.range b = Set.range (f ∘ a) := by
    ext x
    constructor
    · rintro ⟨l, rfl⟩; exact ⟨e.symm l, rfl⟩
    · rintro ⟨l, rfl⟩; exact ⟨e l, by simp only [b, Equiv.symm_apply_apply]; rfl⟩
  have hb : Ideal.span (Set.range b) = ⊤ := by
    rw [hrange]; exact span_range_map_eq_top f a ha
  let V := regularImmersionPrincipalCover sX hTop b hb
  apply localRegularImmersionClassOn_eq_of_canonical_eq hj hTop t _ ht ht' hX hY ⟨CW⟩
  apply localRegularImmersionClass_eq_of_finite_restrict_eq sX V W CW hTop t _ ht ht'
    hX ⟨CW⟩ (hp.finiteAffine V CW)
  intro l
  let D := affineIntersectionCoverSystem V
  let E := D.complementSystem W CW
  let J := finiteAffineSupportInclusion V W CW
  let O := D.open_ (affineChartLabel V l)
  let Q := E.open_ (affineChartLabel V l)
  let ρ := secPullback (f := O.ι) (sY := sX) rfl (le_preimage_top O.ι ⊤)
  have hO : O = V.open_ l := affineIntersection_open_chart V l
  have hTopO : IsAffineOpen (⊤ : O.toScheme.Opens) :=
    regularImmersion_isAffineOpen_top (hO.symm ▸ V.isAffine l)
  have hu : IsUnit ((ρ.toRingHom.comp f) (a (e.symm l))) :=
    isUnit_secPullback_of_range_le_basicOpen (f := O.ι) rfl (b l) (by
      rw [Scheme.Opens.opensRange_ι, hO]; exact le_rfl)
  let B := Localization.Away (a (e.symm l))
  let g : B →+* Sec (O.ι ≫ sX) ⊤ := IsLocalization.Away.lift (a (e.symm l)) hu
  have hg : ∀ x : R, g (algebraMap R B x) = ρ (f x) :=
    IsLocalization.Away.lift_eq (a (e.symm l)) hu
  have hgen : ambientRegularImmersionGenerators sX ((M.map f).mulVec t) O =
      ((M.map (algebraMap R B)).map g).mulVec (ambientRegularImmersionGenerators sX t O) := by
    funext i
    change ρ.toRingHom ((M.map f).mulVec t i) = _
    rw [ρ.toRingHom.map_mulVec]
    have hm : (M.map f).map ρ.toRingHom = (M.map (algebraMap R B)).map g := by
      ext r s
      exact (hg (M r s)).symm
    rw [hm]
    rfl
  have htO := ambientRegularImmersionGenerators_model_complement sX J t W ht
    (affineChartLabel V l) rfl
  have htO' := ambientRegularImmersionGenerators_model_complement sX J
    ((M.map f).mulVec t) W ht' (affineChartLabel V l) rfl
  have htR : basicOpenSup (O.ι ≫ sX)
      (((M.map (algebraMap R B)).map g).mulVec (ambientRegularImmersionGenerators sX t O)) =
      (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange := by
    rw [← hgen]; exact htO'
  have hW : (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange = O.ι ⁻¹ᵁ W := by
    rw [Scheme.opensRange_homOfLE]
    apply Opens.ext
    ext x
    change x.val ∈ W ∧ x.val ∈ O ↔ x.val ∈ W
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.property⟩⟩
  have hpO : RegularImmersionOpenPurity (O.ι ≫ sX)
      (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange (2 * (q + 2 : ℤ)) := by
    rw [hW]; exact hp.restrict O.ι rfl
  have hc := hloc (e.symm l) O.toScheme Q.toScheme (O.ι ≫ sX) (Q.ι ≫ sX)
    (X.homOfLE (J.open_le (affineChartLabel V l)))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) hTopO g
    (ambientRegularImmersionGenerators sX t O) htO htR
    ⟨D.cover (affineChartLabel V l)⟩ ⟨E.cover (affineChartLabel V l)⟩ hpO
  exact (localRegularImmersionClassOn_congr _ hTopO _ _ htO' htR _ _ hgen).trans hc

/-- Every invertible matrix preserves normalized classes on affine pairs. -/
theorem RegularImmersionMatrixInvariant.of_isUnit_det
    (M : Matrix (Fin (q + 2)) (Fin (q + 2)) R) (hM : IsUnit M.det) :
    RegularImmersionMatrixInvariant K R q M :=
  matrix_local_elementary_induction (fun R _ M ↦ RegularImmersionMatrixInvariant K R q M)
    (fun _ _ ↦ RegularImmersionMatrixInvariant.one K)
    (fun _ _ M N h ↦ RegularImmersionMatrixInvariant.reduction K M N h)
    (fun _ _ M _ _ a ha hloc ↦ RegularImmersionMatrixInvariant.local K M a ha hloc) M hM

end MatrixLocality

section MatrixGeneratorIndependence

variable {K : Type u} [Field K] [CharZero K]
variable {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {j : Y ⟶ X} [IsOpenImmersion j]

/-- Generator independence for an arbitrary invertible coefficient matrix.
The degree is twice the number of equations; `q = 1` gives codimension three.
The fixed complementary immersion incorporates canonical cover transport. -/
theorem localRegularImmersionClass_eq_of_matrix
    (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))
    {q : ℕ} (t : Fin (q + 2) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (M : Matrix (Fin (q + 2)) (Fin (q + 2)) (Sec sX ⊤)) (hM : IsUnit M.det)
    (ht' : basicOpenSup sX (M.mulVec t) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hp : RegularImmersionOpenPurity sX j.opensRange (2 * (q + 2 : ℤ))) :
    localRegularImmersionClassOn hj hTop (M.mulVec t) ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  have h := RegularImmersionMatrixInvariant.of_isUnit_det K M hM
    X Y sX sY j hj hTop (RingHom.id _) t ht ht' hX hY hp
  exact h

end MatrixGeneratorIndependence

section TransitionMatrixCompatibility

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
variable {L : Type u} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

/-- Transition matrices imply equality of the two restricted normalized
classes. This is the overlap input to finite supported gluing. -/
theorem AffineOpenCoverSystem.Inclusion.generatorClass_compat_of_transitionMatrix
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) (U V : L)
    (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (hV : IsAffineOpen (⊤ : (D.open_ V).toScheme.Opens))
    (hUV : IsAffineOpen (⊤ : (D.open_ (U ⊓ V)).toScheme.Opens))
    (hcartU : E.open_ (U ⊓ V) = E.open_ U ⊓ D.open_ (U ⊓ V))
    (hcartV : E.open_ (U ⊓ V) = E.open_ V ⊓ D.open_ (U ⊓ V))
    {q : ℕ} (tU : Fin (q + 2) → Sec ((D.open_ U).ι ≫ sX) ⊤)
    (tV : Fin (q + 2) → Sec ((D.open_ V).ι ≫ sX) ⊤)
    (htU : basicOpenSup ((D.open_ U).ι ≫ sX) tU = (X.homOfLE (j.open_le U)).opensRange)
    (htV : basicOpenSup ((D.open_ V).ι ≫ sX) tV = (X.homOfLE (j.open_le V)).opensRange)
    (M : Matrix (Fin (q + 2)) (Fin (q + 2)) (Sec ((D.open_ (U ⊓ V)).ι ≫ sX) ⊤))
    (hM : IsUnit M.det)
    (htrans : D.generatorsRestrict sX inf_le_left tU =
      M.mulVec (D.generatorsRestrict sX inf_le_right tV))
    (hp : RegularImmersionOpenPurity ((D.open_ (U ⊓ V)).ι ≫ sX)
      (X.homOfLE (j.open_le (U ⊓ V))).opensRange (2 * (q + 2 : ℤ))) :
    j.supportRestrict sX inf_le_left (2 * (q + 2 : ℤ)) (j.generatorClass sX U hU tU htU) =
      j.supportRestrict sX inf_le_right (2 * (q + 2 : ℤ)) (j.generatorClass sX V hV tV htV) := by
  have htU' := j.generatorsRestrict_complement sX inf_le_left hcartU tU htU
  have htV' := j.generatorsRestrict_complement sX inf_le_right hcartV tV htV
  have hresU := j.generatorClass_restrict sX inf_le_left hU hUV tU htU htU'
  have hresV := j.generatorClass_restrict sX inf_le_right hV hUV tV htV htV'
  have htM : basicOpenSup ((D.open_ (U ⊓ V)).ι ≫ sX)
      (M.mulVec (D.generatorsRestrict sX inf_le_right tV)) =
      (X.homOfLE (j.open_le (U ⊓ V))).opensRange := by rw [← htrans]; exact htU'
  have hc := localRegularImmersionClass_eq_of_matrix
    (j := X.homOfLE (j.open_le (U ⊓ V)))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) hUV
    (D.generatorsRestrict sX inf_le_right tV) htV' M hM htM
    ⟨D.cover (U ⊓ V)⟩ ⟨E.cover (U ⊓ V)⟩ hp
  have hc' : j.generatorClass sX (U ⊓ V) hUV
      (D.generatorsRestrict sX inf_le_left tU) htU' =
      j.generatorClass sX (U ⊓ V) hUV (D.generatorsRestrict sX inf_le_right tV) htV' := by
    exact (localRegularImmersionClassOn_congr _ hUV _ _ htU' htM _ _ htrans).trans hc
  exact hresU.trans (hc'.trans hresV.symm)

end TransitionMatrixCompatibility

section TransitionMatrixGluing

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
variable (sX : X ⟶ Spec (CommRingCat.of K))
variable (V : FinAffineCover X) (W : X.Opens) (CW : FinAffineCover W.toScheme)

/-- Local equations and invertible transition matrices on a finite affine
cover. Purity is stated geometrically on open subpairs of each overlap;
compatibility of the supported classes is a theorem, not a field of this data. -/
structure RegularImmersionTransitionData (q : ℕ) where
  generators : ∀ i : Fin V.m, Fin (q + 2) →
    Sec (((affineIntersectionCoverSystem V).open_ (affineChartLabel V i)).ι ≫ sX) ⊤
  complement : ∀ i, basicOpenSup
    (((affineIntersectionCoverSystem V).open_ (affineChartLabel V i)).ι ≫ sX) (generators i) =
      (X.homOfLE ((finiteAffineSupportInclusion V W CW).open_le (affineChartLabel V i))).opensRange
  matrix : ∀ i k : Fin V.m, Matrix (Fin (q + 2)) (Fin (q + 2))
    (Sec (((affineIntersectionCoverSystem V).open_
      (affineChartLabel V i ⊓ affineChartLabel V k)).ι ≫ sX) ⊤)
  matrix_det_isUnit : ∀ i k, IsUnit (matrix i k).det
  transition : ∀ i k,
    (affineIntersectionCoverSystem V).generatorsRestrict sX inf_le_left (generators i) =
      (matrix i k).mulVec
        ((affineIntersectionCoverSystem V).generatorsRestrict sX inf_le_right (generators k))
  purity : ∀ i k, RegularImmersionOpenPurity
    (((affineIntersectionCoverSystem V).open_ (affineChartLabel V i ⊓ affineChartLabel V k)).ι ≫ sX)
    (X.homOfLE ((finiteAffineSupportInclusion V W CW).open_le
      (affineChartLabel V i ⊓ affineChartLabel V k))).opensRange (2 * (q + 2 : ℤ))

omit [CharZero K] in
/-- Every original chart in the finite intersection model is affine. -/
theorem affineChartLabel_isAffine_top (i : Fin V.m) :
    IsAffineOpen (⊤ : ((affineIntersectionCoverSystem V).open_ (affineChartLabel V i)).toScheme.Opens) :=
  regularImmersion_isAffineOpen_top (by
    change IsAffineOpen (finiteBasisOpen (affineIntersectionHom V) (affineChartLabel V i))
    rw [affineIntersection_open_chart]
    exact V.isAffine i)

omit [CharZero K] in
/-- Pairwise chart intersections are affine because the ambient scheme is separated. -/
theorem affineChartLabel_inf_isAffine_top (i k : Fin V.m) :
    IsAffineOpen (⊤ : ((affineIntersectionCoverSystem V).open_
      (affineChartLabel V i ⊓ affineChartLabel V k)).toScheme.Opens) := by
  apply regularImmersion_isAffineOpen_top
  rw [map_inf]
  change IsAffineOpen (finiteBasisOpen (affineIntersectionHom V) (affineChartLabel V i) ⊓
    finiteBasisOpen (affineIntersectionHom V) (affineChartLabel V k))
  rw [affineIntersection_open_chart, affineIntersection_open_chart]
  exact (V.isAffine i).inf (V.isAffine k)

namespace RegularImmersionTransitionData

variable {sX V W CW} {q : ℕ}
variable (T : RegularImmersionTransitionData sX V W CW q)

/-- The normalized class specified by the equations on a chart. -/
def localClass (i : Fin V.m) :
    (finiteAffineSupportInclusion V W CW).Support sX (affineChartLabel V i) (2 * (q + 2 : ℤ)) :=
  (finiteAffineSupportInclusion V W CW).generatorClass sX (affineChartLabel V i)
    (affineChartLabel_isAffine_top V i) (T.generators i) (T.complement i)

/-- Invertible transition matrices automatically give overlap compatibility. -/
theorem compatible (i k : Fin V.m) :
    (finiteAffineSupportInclusion V W CW).supportRestrict sX inf_le_left (2 * (q + 2 : ℤ))
      (T.localClass i) =
    (finiteAffineSupportInclusion V W CW).supportRestrict sX inf_le_right (2 * (q + 2 : ℤ))
      (T.localClass k) := by
  let D := affineIntersectionCoverSystem V
  let J := finiteAffineSupportInclusion V W CW
  have hcart : ∀ {A B : LowerSet (AffineIntersectionIndex.{u} V.m)}, B ≤ A →
      (D.complementSystem W CW).open_ B = (D.complementSystem W CW).open_ A ⊓ D.open_ B := by
    intro A B hBA
    change W ⊓ D.open_ B = (W ⊓ D.open_ A) ⊓ D.open_ B
    rw [inf_assoc, inf_eq_right.mpr (OrderHomClass.mono D.open_ hBA)]
  exact J.generatorClass_compat_of_transitionMatrix sX (affineChartLabel V i) (affineChartLabel V k)
    (affineChartLabel_isAffine_top V i) (affineChartLabel_isAffine_top V k)
    (affineChartLabel_inf_isAffine_top V i k) (hcart inf_le_left) (hcart inf_le_right)
    (T.generators i) (T.generators k) (T.complement i) (T.complement k)
    (T.matrix i k) (T.matrix_det_isUnit i k) (T.transition i k) (T.purity i k)

end RegularImmersionTransitionData

variable (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
variable {q : ℕ}
variable (hbase : ∀ b : AffineIntersectionIndex.{u} V.m, ∀ d, d < 2 * (q + 2 : ℤ) →
  Subsingleton ((finiteAffineSupportInclusion V W CW).Support sX (LowerSet.Iic b) d))
variable (T : RegularImmersionTransitionData sX V W CW q)

include hbase in
/-- Existence and uniqueness with overlap compatibility deduced from the
transition matrices. Affine-intersection purity supplies finite-union purity. -/
theorem existsUnique_gluedSupportClass_of_transitionMatrices :
    ∃! z : H_dR_support (j := W.ι) (sX := sX) rfl hX hW (2 * (q + 2 : ℤ)),
      ∀ i : Fin V.m, finiteAffineSupportRestrict V W CW sX hX hW (2 * (q + 2 : ℤ)) i z =
        T.localClass i :=
  existsUnique_gluedSupportClass sX V W CW hX hW (2 * (q + 2 : ℤ)) hbase T.localClass T.compatible

/-- The global normalized fundamental class obtained directly from local
equations and invertible transition matrices. -/
def gluedFundamentalClass_of_transitionMatrices :
    H_dR_support (j := W.ι) (sX := sX) rfl hX hW (2 * (q + 2 : ℤ)) :=
  gluedFundamentalClass sX V W CW hX hW (2 * (q + 2 : ℤ)) hbase T.localClass T.compatible

/-- The transition-matrix construction recovers the normalized chart class. -/
theorem gluedFundamentalClass_of_transitionMatrices_restrict (i : Fin V.m) :
    finiteAffineSupportRestrict V W CW sX hX hW (2 * (q + 2 : ℤ)) i
      (gluedFundamentalClass_of_transitionMatrices sX V W CW hX hW hbase T) = T.localClass i :=
  gluedFundamentalClass_restrict sX V W CW hX hW (2 * (q + 2 : ℤ)) hbase T.localClass T.compatible i

/-- The ambient de Rham image of the class constructed from transition matrices. -/
def gluedFundamentalClass_of_transitionMatrices_to_H_dR : H_dR sX hX (2 * (q + 2 : ℤ)) :=
  H_dR_support_to_H_dR rfl hX hW (2 * (q + 2 : ℤ))
    (gluedFundamentalClass_of_transitionMatrices sX V W CW hX hW hbase T)

/-- Its ambient image vanishes on the complement of the immersion. -/
theorem pullback_gluedFundamentalClass_of_transitionMatrices_to_H_dR :
    H_dR_pullback (f := W.ι) (sY := sX) rfl hW hX (2 * (q + 2 : ℤ))
      (gluedFundamentalClass_of_transitionMatrices_to_H_dR sX V W CW hX hW hbase T) = 0 :=
  H_dR_pullback_support_to_H_dR rfl hX hW (2 * (q + 2 : ℤ)) _

end TransitionMatrixGluing

end HodgeComputer.CechDeRham
