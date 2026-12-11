import Proposal.QcrSeedTraceFinal
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# QcrSeedTraceTheorem

Consolidated module combining: `QcrSeedTraceComplete`, `QcrSeedTraceSealed`, `QcrSeedTraceTheorem`.
-/

set_option autoImplicit false

section

/-!
# Integral Jacobian lifts and differential coordinates for seed trace

The local Jacobian map is surjective in every degree at least 25. Its solutions
can be lifted with prescribed seed reductions, giving degree-25 hyperplane
identities whose coefficients specialize to the raised certified identities.

The integral rational curve is étale over the rational parameter ring. This
gives integral differential trace and a unique relative `dt` coordinate.
The two horizontal differential coordinates also extend to the local ring;
their dual derivations specialize to the certified seed tangent vectors.
Together with the projection coordinate they form an integral relative Kähler
basis. All 33 explicit overlap candidates have uniquely normalized integral
scalar coordinates, and the weighted primitives satisfy the denominator-cleared
and normalized transport equations.

The remaining trace binding requires a two-open representative of the actual
Griffiths cocycle and its adjunction-normalized differential trace comparison
with the certified seed numerator. The concrete spread and nonvanishing
exports are not established in this module.
-/

noncomputable section

namespace QcrSeedTraceComplete

open QcrPfaffianSeed QcrPfaffianFamily QcrCurveIncidence QcrTraceForm
open QcrTraceFormInstance QcrSeedBindingConcrete QcrSeedSpecialization QcrSeedTraceBinding
open QcrSeedTraceFinal HodgeComputer.CechDeRham
open scoped BigOperators TensorProduct

/-- The universal sextic remains homogeneous over an arbitrary coefficient ring. -/
theorem familySextic_homogeneous {R : Type*} [CommRing R] (t : Fin 42 → R) :
    (phiMap (t 0) (paramN t) (paramR t) (t 41)).IsHomogeneous 6 := by
  have hN := polyN_homogeneous (paramN t)
  have hd0 : (d0 (R := R)).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 2).sub
      (MvPolynomial.isHomogeneous_X_pow 3 2)
  have hd1 : (d1 (R := R)).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 2).sub
      (MvPolynomial.isHomogeneous_X_pow 4 2)
  have hdet : (polyN (paramN t)).det.IsHomogeneous 6 := by
    rw [Matrix.det_fin_three]
    exact (((((((hN 0 0).mul (hN 1 1)).mul (hN 2 2)).sub
      (((hN 0 0).mul (hN 1 2)).mul (hN 2 1))).sub
      (((hN 0 1).mul (hN 1 0)).mul (hN 2 2))).add
      (((hN 0 1).mul (hN 1 2)).mul (hN 2 0))).add
      (((hN 0 2).mul (hN 1 0)).mul (hN 2 1))).sub
      (((hN 0 2).mul (hN 1 1)).mul (hN 2 0))
  have hR : (polyR (paramR t)).IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ (z_homogeneous i).C_mul _
  unfold phiMap FpMap
  apply MvPolynomial.IsHomogeneous.add
  · exact (hdet.C_mul _).add (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
        ((p_homogeneous i).mul (hN i j)).mul (p_homogeneous j))
  · have hc : (MvPolynomial.C (t 41) ^ 2 * d1 ^ 2).IsHomogeneous 4 := by
      rw [← map_pow]
      exact (hd1.pow 2).C_mul _
    exact ((hd0.pow 2).sub hc).mul hR

/-- The actual family equation over the local coefficient ring at the seed. -/
def localSextic : MvPolynomial (Fin 6) SeedLocalRing :=
  phiMap (localParameters 0) (paramN localParameters) (paramR localParameters)
    (localParameters 41)

theorem localSextic_specialize :
    MvPolynomial.map seedLocalEval localSextic = QcrSeedTrace.seedF109 := by
  have ht : (fun j ↦ seedLocalEval (localParameters j)) =
      (fun j ↦ (tinySeedZ j : SeedField)) := funext localParameters_specialize
  rw [localSextic, map_family_sextic]
  change phiMap ((fun j ↦ seedLocalEval (localParameters j)) 0)
    (paramN _) (paramR _) ((fun j ↦ seedLocalEval (localParameters j)) 41) = _
  rw [ht]
  have h := map_family_sextic (Int.castRingHom SeedField) tinySeedZ
  exact h.symm

def localJacobian (i : Fin 6) : MvPolynomial (Fin 6) SeedLocalRing :=
  MvPolynomial.pderiv i localSextic

theorem localJacobian_homogeneous (i : Fin 6) : (localJacobian i).IsHomogeneous 5 :=
  (familySextic_homogeneous localParameters).pderiv

theorem localJacobian_specialize (i : Fin 6) :
    MvPolynomial.map seedLocalEval (localJacobian i) = QcrSeedTraceST.seedJacobian i := by
  rw [localJacobian, ← MvPolynomial.pderiv_map, localSextic_specialize]
  rfl

theorem localCurveGrading_seedEquiv_value (d : ℕ) (x : localCurveGrading d) :
    (localCurveGrading_seedEquiv d ((1 : SeedField) ⊗ₜ[SeedLocalRing] x)).val =
      localCurveToSeed x.val := by
  have hpoly := localCurveGrading_seedEquiv_polynomial d
  generalize hE : localCurveGrading_seedEquiv d = E at hpoly ⊢
  rcases x with ⟨x, hx⟩
  obtain ⟨p, hp, rfl⟩ := hx
  change (E ((1 : SeedField) ⊗ₜ[SeedLocalRing]
    (⟨localCurveMap p, ⟨p, hp, rfl⟩⟩ : localCurveGrading d))).val =
      localCurveToSeed (localCurveMap p)
  rw [localCurveToSeed_mk]
  exact hpoly p hp

/-- A homogeneous seed element has a homogeneous lift over the local ring. -/
theorem localCurveGrading_lift_seed (d : ℕ) (x : seedCurveGrading d) :
    ∃ y : localCurveGrading d, localCurveToSeed y.val = x.val := by
  obtain ⟨p, hp, he⟩ := x.property
  obtain ⟨q, hq⟩ := MvPolynomial.map_surjective seedLocalEval seedLocalEval_surjective p
  let q' := MvPolynomial.homogeneousComponent d q
  have hq' : q'.IsHomogeneous d := MvPolynomial.homogeneousComponent_mem _ _
  refine ⟨⟨localCurveMap q', ⟨q', hq', rfl⟩⟩, ?_⟩
  rw [localCurveToSeed_mk, show MvPolynomial.map seedLocalEval q' = p from ?_]
  · exact he
  · change MvPolynomial.map seedLocalEval (MvPolynomial.homogeneousComponent d q) = p
    rw [homogeneousComponent_map, hq, MvPolynomial.homogeneousComponent_eq_self hp]

/-- Multiplication by the six hypersurface partials on a homogeneous curve piece. -/
def localJacobianMap (n : ℕ) :
    (Fin 6 → localCurveGrading (n + 20)) →ₗ[SeedLocalRing] localCurveGrading (n + 25) where
  toFun c := ⟨∑ i, (c i).val * localCurveMap (localJacobian i), by
    apply Submodule.sum_mem
    intro i _
    exact localCurveGrading_mul_mem (i := n + 20) (j := 5) (c i).property
      ⟨_, localJacobian_homogeneous i, rfl⟩⟩
  map_add' c e := Subtype.ext (by simp only [Pi.add_apply, Submodule.coe_add,
    add_mul, Finset.sum_add_distrib])
  map_smul' r c := Subtype.ext (by simp only [Pi.smul_apply, Submodule.coe_smul_of_tower,
    smul_mul_assoc, Finset.smul_sum, RingHom.id_apply])

theorem localJacobianMap_specialize (n : ℕ) (c : Fin 6 → localCurveGrading (n + 20)) :
    (localCurveGrading_seedEquiv (n + 25)
      (1 ⊗ₜ[SeedLocalRing] localJacobianMap n c) : QcrSeedTraceST.SeedCurve) =
      ∑ i, localCurveToSeed (c i).val * QcrSeedTraceST.curveMap (QcrSeedTraceST.seedJacobian i) := by
  rw [localCurveGrading_seedEquiv_value]
  change localCurveToSeed (∑ i, (c i).val * localCurveMap (localJacobian i)) = _
  simp only [map_sum, map_mul, localCurveToSeed_mk, localJacobian_specialize]

/-- The seed-local Jacobian generates every homogeneous piece of degree at least 25. -/
theorem localJacobianMap_surjective (n : ℕ) : Function.Surjective (localJacobianMap n) := by
  have hspec := localJacobianMap_specialize n
  generalize hf : localJacobianMap n = f at hspec ⊢
  generalize hE : localCurveGrading_seedEquiv (n + 25) = E at hspec
  apply seedLocal_surjective_of_seedTensor_surjective
  suffices h : Function.Surjective (f.baseChange SeedField) by
    simpa only [LinearMap.baseChange_eq_lTensor] using h
  apply surjective_of_linearEquiv_comp (f.baseChange SeedField)
    E
  intro x
  obtain ⟨c, hc, he⟩ := seedJacobian_representation n x x.property
  choose b hb using fun i ↦ localCurveGrading_lift_seed (n + 20) (⟨c i, hc i⟩ :
    seedCurveGrading (n + 20))
  refine ⟨1 ⊗ₜ[SeedLocalRing] b, ?_⟩
  apply Subtype.ext
  change (E
    (1 ⊗ₜ[SeedLocalRing] f b) : QcrSeedTraceST.SeedCurve) = _
  rw [hspec]
  simpa only [hb] using he.symm

/-- Any homogeneous element of sufficiently high degree has a local Jacobian representation. -/
theorem localJacobian_representation (n : ℕ) (q : LocalCurve)
    (hq : q ∈ localCurveGrading (n + 25)) :
    ∃ c : Fin 6 → LocalCurve, (∀ i, c i ∈ localCurveGrading (n + 20)) ∧
      q = ∑ i, c i * localCurveMap (localJacobian i) := by
  obtain ⟨c, hc⟩ := localJacobianMap_surjective n ⟨q, hq⟩
  exact ⟨fun i ↦ (c i).val, fun i ↦ (c i).property, (congrArg Subtype.val hc).symm⟩

theorem localEll0_mem : localEll0 ∈ localCurveGrading 1 :=
  ⟨QcrSeedTrace.ell0,
    ((MvPolynomial.isHomogeneous_X SeedLocalRing (0 : Fin 6)).add
      (MvPolynomial.isHomogeneous_X _ 2)).add (MvPolynomial.isHomogeneous_X _ 4), rfl⟩

theorem localEll1_mem : localEll1 ∈ localCurveGrading 1 :=
  ⟨QcrSeedTrace.ell1,
    ((MvPolynomial.isHomogeneous_X SeedLocalRing (1 : Fin 6)).add
      (MvPolynomial.isHomogeneous_X _ 3)).add (MvPolynomial.isHomogeneous_X _ 5), rfl⟩

/-- A local linear map preserves vanishing in the seed fiber. -/
theorem localCurveGrading_map_seed_zero {m n : ℕ}
    (f : localCurveGrading m →ₗ[SeedLocalRing] localCurveGrading n)
    (x : localCurveGrading m) (hx : localCurveToSeed x.val = 0) :
    localCurveToSeed (f x).val = 0 := by
  have hvalue := localCurveGrading_seedEquiv_value m x
  have hmap := localCurveGrading_seedEquiv_value n (f x)
  generalize hE : localCurveGrading_seedEquiv m = E at hvalue
  generalize hF : localCurveGrading_seedEquiv n = F at hmap
  have hzero : E ((1 : SeedField) ⊗ₜ[SeedLocalRing] x) = 0 :=
    Subtype.ext (hvalue.trans hx)
  have ht : (1 : SeedField) ⊗ₜ[SeedLocalRing] x = 0 :=
    E.injective (hzero.trans (map_zero E).symm)
  have hf : (1 : SeedField) ⊗ₜ[SeedLocalRing] f x = 0 := by
    rw [← LinearMap.baseChange_tmul, ht, map_zero]
  rw [hf, map_zero] at hmap
  exact hmap.symm

/-- The local Jacobian representation can be chosen to lift any prescribed seed solution. -/
theorem localJacobian_lift_solution (n : ℕ) (q : localCurveGrading (n + 25))
    (c : Fin 6 → seedCurveGrading (n + 20))
    (hc : localCurveToSeed q.val =
      ∑ i, (c i).val * QcrSeedTraceST.curveMap (QcrSeedTraceST.seedJacobian i)) :
    ∃ b : Fin 6 → localCurveGrading (n + 20), localJacobianMap n b = q ∧
      ∀ i, localCurveToSeed (b i).val = (c i).val := by
  choose b hb using fun i ↦ localCurveGrading_lift_seed (n + 20) (c i)
  obtain ⟨s, hs⟩ := (localJacobianMap n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (localJacobianMap_surjective n))
  let e := q - localJacobianMap n b
  have he : localCurveToSeed e.val = 0 := by
    have hv := localJacobianMap_specialize n b
    rw [localCurveGrading_seedEquiv_value] at hv
    change localCurveToSeed (q.val - (localJacobianMap n b).val) = 0
    rw [map_sub, hv, hc]
    simp only [hb, sub_self]
  refine ⟨b + s e, ?_, ?_⟩
  · have hse : localJacobianMap n (s e) = e := LinearMap.congr_fun hs e
    rw [map_add, hse]
    dsimp [e]
    abel
  · intro i
    have hi := localCurveGrading_map_seed_zero ((LinearMap.proj i).comp s) e he
    change localCurveToSeed ((b i).val + (s e i).val) = _
    rw [map_add, hb, show localCurveToSeed (s e i).val = 0 from hi, add_zero]

/-- Raising a certified degree-nine identity to degree 25 permits a lift with exactly
the prescribed seed coefficients. -/
theorem localHyperplane_lift (ell : localCurveGrading 1) (es : seedCurveGrading 1)
    (he : localCurveToSeed ell.val = es.val) (a : Fin 6 → seedCurveGrading 4)
    (ha : es.val ^ 9 = ∑ i, (a i).val *
      QcrSeedTraceST.curveMap (QcrSeedTraceST.seedJacobian i)) :
    ∃ b : Fin 6 → localCurveGrading 20,
      ell.val ^ 25 = ∑ i, (b i).val * localCurveMap (localJacobian i) ∧
      ∀ i, localCurveToSeed (b i).val = es.val ^ 16 * (a i).val := by
  let q : localCurveGrading 25 := ⟨ell.val ^ 25, by
    simpa using SetLike.pow_mem_graded 25 ell.property⟩
  let c : Fin 6 → seedCurveGrading 20 := fun i ↦ ⟨es.val ^ 16 * (a i).val, by
    exact SetLike.mul_mem_graded (i := 16) (j := 4)
      (by simpa using SetLike.pow_mem_graded 16 es.property) (a i).property⟩
  have hc : localCurveToSeed q.val =
      ∑ i, (c i).val * QcrSeedTraceST.curveMap (QcrSeedTraceST.seedJacobian i) := by
    change localCurveToSeed (ell.val ^ 25) = _
    rw [map_pow, he, show (25 : ℕ) = 16 + 9 from rfl, pow_add, ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
  obtain ⟨b, hb, hs⟩ := localJacobian_lift_solution 0 q c hc
  exact ⟨b, (congrArg Subtype.val hb).symm, hs⟩

theorem localHyperplaneLift0_exists :
    ∃ b : Fin 6 → localCurveGrading 20,
      localEll0 ^ 25 = ∑ i, (b i).val * localCurveMap (localJacobian i) ∧
      ∀ i, localCurveToSeed (b i).val = seedEll0 ^ 16 *
        QcrSeedTraceST.curveMap (QcrSeedTraceST.hyperplaneLift0 i) :=
  localHyperplane_lift ⟨localEll0, localEll0_mem⟩ ⟨seedEll0, seedEll0_mem⟩
    localCurveToSeed_ell0
    (fun i ↦ ⟨_, ⟨_, QcrSeedTraceST.hyperplaneLift0_homogeneous i, rfl⟩⟩)
    (QcrSeedTraceST.hyperplaneLift0_quotient QcrSeedTraceCert.seedArithmeticCertificates)

theorem localHyperplaneLift1_exists :
    ∃ b : Fin 6 → localCurveGrading 20,
      localEll1 ^ 25 = ∑ i, (b i).val * localCurveMap (localJacobian i) ∧
      ∀ i, localCurveToSeed (b i).val = seedEll1 ^ 16 *
        QcrSeedTraceST.curveMap (QcrSeedTraceST.hyperplaneLift1 i) :=
  localHyperplane_lift ⟨localEll1, localEll1_mem⟩ ⟨seedEll1, seedEll1_mem⟩
    localCurveToSeed_ell1
    (fun i ↦ ⟨_, ⟨_, QcrSeedTraceST.hyperplaneLift1_homogeneous i, rfl⟩⟩)
    (QcrSeedTraceST.hyperplaneLift1_quotient QcrSeedTraceCert.seedArithmeticCertificates)

def localHyperplaneLift0 : Fin 6 → localCurveGrading 20 :=
  Classical.choose localHyperplaneLift0_exists

def localHyperplaneLift1 : Fin 6 → localCurveGrading 20 :=
  Classical.choose localHyperplaneLift1_exists

theorem localHyperplaneLift0_identity :
    localEll0 ^ 25 = ∑ i, (localHyperplaneLift0 i).val * localCurveMap (localJacobian i) :=
  (Classical.choose_spec localHyperplaneLift0_exists).1

theorem localHyperplaneLift1_identity :
    localEll1 ^ 25 = ∑ i, (localHyperplaneLift1 i).val * localCurveMap (localJacobian i) :=
  (Classical.choose_spec localHyperplaneLift1_exists).1

theorem localHyperplaneLift0_specialize (i : Fin 6) :
    localCurveToSeed (localHyperplaneLift0 i).val =
      seedEll0 ^ 16 * QcrSeedTraceST.curveMap (QcrSeedTraceST.hyperplaneLift0 i) :=
  (Classical.choose_spec localHyperplaneLift0_exists).2 i

theorem localHyperplaneLift1_specialize (i : Fin 6) :
    localCurveToSeed (localHyperplaneLift1 i).val =
      seedEll1 ^ 16 * QcrSeedTraceST.curveMap (QcrSeedTraceST.hyperplaneLift1 i) :=
  (Classical.choose_spec localHyperplaneLift1_exists).2 i

/-- An invertible trace matrix stays nondegenerate after any field-valued base change. -/
theorem traceForm_baseChange_nondegenerate {R A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A)
    (hb : IsUnit (Algebra.traceMatrix R b).det)
    (k : Type*) [Field k] [Algebra R k] :
    (Algebra.traceForm k (k ⊗[R] A)).Nondegenerate := by
  have : Module.Free R A := Module.Free.of_basis b
  have : Module.Finite R A := Module.Finite.of_basis b
  have hm : Algebra.traceMatrix k (b.baseChange k) =
      (Algebra.traceMatrix R b).map (algebraMap R k) :=
    @traceMatrix_eq_of_baseChange R k A (k ⊗[R] A) ι
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance Algebra.TensorProduct.includeRight
      (TensorProduct.isBaseChange R A k) b (b.baseChange k)
      (fun i ↦ Module.Basis.baseChange_apply _ _ i)
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.baseChange k),
    ← Algebra.traceMatrix_of_basis, hm]
  have hd := RingHom.map_det (algebraMap R k) (Algebra.traceMatrix R b)
  exact hd ▸ (hb.map (algebraMap R k)).ne_zero

/-- A finite free algebra with unit trace discriminant is formally unramified. -/
theorem formallyUnramified_of_isUnit_traceMatrix {R A ι : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (hb : IsUnit (Algebra.traceMatrix R b).det) :
    Algebra.FormallyUnramified R A := by
  have : Module.Free R A := Module.Free.of_basis b
  have : Module.Finite R A := Module.Finite.of_basis b
  have : Module.Finite R (KaehlerDifferential R A) := Module.Finite.trans A _
  constructor
  apply (Module.support_eq_empty_iff (R := R) (M := KaehlerDifferential R A)).mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  let k := p.asIdeal.ResidueField
  have : Algebra.Etale k (k ⊗[R] A) :=
    etale_of_traceForm_nondegenerate k (k ⊗[R] A)
      (traceForm_baseChange_nondegenerate b hb k)
  let : Algebra A (k ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  have : Subsingleton (k ⊗[R] KaehlerDifferential R A) :=
    (KaehlerDifferential.tensorKaehlerEquivBase R k A (k ⊗[R] A)).subsingleton
  have hn := (Module.mem_support_iff_nontrivial_residueField_tensorProduct
    (M := KaehlerDifferential R A) p).mp hp
  exact not_subsingleton_iff_nontrivial.mpr hn inferInstance

/-- Unit trace discriminant proves étaleness over a Noetherian coefficient ring. -/
theorem etale_of_isUnit_traceMatrix {R A ι : Type*}
    [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A)
    (hb : IsUnit (Algebra.traceMatrix R b).det) : Algebra.Etale R A := by
  have : Module.Free R A := Module.Free.of_basis b
  have : Module.Finite R A := Module.Finite.of_basis b
  have : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FormallyUnramified R A := formallyUnramified_of_isUnit_traceMatrix b hb
  exact Algebra.Etale.of_formallyUnramified_of_flat

instance seedLocalRing_noetherian : IsNoetherianRing SeedLocalRing :=
  IsLocalization.isNoetherianRing seedPrime.primeCompl SeedLocalRing inferInstance

instance seedRationalRing_noetherian : IsNoetherianRing SeedRationalRing :=
  IsLocalization.isNoetherianRing seedRationalDenominators SeedRationalRing inferInstance

/-- The integral rational family is étale before passing to either field fiber. -/
instance seedRationalCurve_etale : Algebra.Etale SeedRationalRing SeedRationalCurve := by
  classical
  exact etale_of_isUnit_traceMatrix seedRationalCurveBasis seedRationalCurveTraceMatrix_det_isUnit

universe u

section DifferentialTrace

variable (K R A : Type u) [CommRing K] [CommRing R] [CommRing A]
variable [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
variable [Algebra.FormallyEtale R A]

/-- Differential trace for an étale algebra, before passing to fields. -/
def finiteEtaleDiffTrace (p : ℕ) : deRhamModule K A p →ₗ[R] deRhamModule K R p :=
  (TensorProduct.lid R (deRhamModule K R p)).toLinearMap.comp
    ((TensorProduct.map (Algebra.trace R A) LinearMap.id).comp
      ((deRhamModuleBaseChange K R A p).restrictScalars R).symm.toLinearMap)

theorem finiteEtaleDiffTrace_smul_map (p : ℕ) (a : A) (ω : deRhamModule K R p) :
    finiteEtaleDiffTrace K R A p
        (a • deRhamMap (IsScalarTower.toAlgHom K R A) p ω) =
      Algebra.trace R A a • ω := by
  rw [← deRhamModuleBaseChange_tmul K R A p a ω]
  simp only [finiteEtaleDiffTrace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.restrictScalars_symm_apply, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]

end DifferentialTrace

/-- Relative differentials of an étale polynomial algebra have the unique coordinate `dX`. -/
def polynomialEtaleDifferentialEquiv (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra (Polynomial R) A] [IsScalarTower R (Polynomial R) A]
    [Algebra.FormallyEtale (Polynomial R) A] : KaehlerDifferential R A ≃ₗ[A] A :=
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (Polynomial R) A).symm.trans
    ((LinearEquiv.baseChange (Polynomial R) A (KaehlerDifferential R (Polynomial R))
      (Polynomial R) (KaehlerDifferential.polynomialEquiv R)).trans
      (TensorProduct.AlgebraTensorModule.rid (Polynomial R) A A))

theorem polynomialEtaleDifferentialEquiv_D (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra (Polynomial R) A] [IsScalarTower R (Polynomial R) A]
    [Algebra.FormallyEtale (Polynomial R) A] :
    polynomialEtaleDifferentialEquiv R A
        (KaehlerDifferential.D R A (algebraMap (Polynomial R) A Polynomial.X)) = 1 := by
  simp only [polynomialEtaleDifferentialEquiv, LinearEquiv.trans_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearEquiv.baseChange_tmul, KaehlerDifferential.polynomialEquiv_D,
    Polynomial.derivative_X, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]

theorem polynomialEtaleDifferential_coordinate (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra (Polynomial R) A] [IsScalarTower R (Polynomial R) A]
    [Algebra.FormallyEtale (Polynomial R) A] (ω : KaehlerDifferential R A) :
    polynomialEtaleDifferentialEquiv R A ω •
        KaehlerDifferential.D R A (algebraMap (Polynomial R) A Polynomial.X) = ω := by
  apply (polynomialEtaleDifferentialEquiv R A).injective
  rw [map_smul, polynomialEtaleDifferentialEquiv_D, smul_eq_mul, mul_one]

instance seedLocalRationalAlgebra : Algebra SeedLocalRing SeedRationalRing :=
  ((algebraMap (Polynomial SeedLocalRing) SeedRationalRing).comp Polynomial.C).toAlgebra

instance seedLocalRationalTower :
    IsScalarTower SeedLocalRing (Polynomial SeedLocalRing) SeedRationalRing :=
  IsScalarTower.of_algebraMap_eq (R := SeedLocalRing) (S := Polynomial SeedLocalRing)
    (A := SeedRationalRing) fun _ ↦ rfl

/-- A named copy fixes the scalar structures for relative differentials. -/
def IntegralRationalCurve := SeedRationalCurve

instance : CommRing IntegralRationalCurve := inferInstanceAs (CommRing SeedRationalCurve)

instance : Algebra SeedRationalRing IntegralRationalCurve :=
  inferInstanceAs (Algebra SeedRationalRing SeedRationalCurve)

instance : Algebra (Polynomial SeedLocalRing) IntegralRationalCurve :=
  inferInstanceAs (Algebra (Polynomial SeedLocalRing) SeedRationalCurve)

instance : IsScalarTower (Polynomial SeedLocalRing) SeedRationalRing IntegralRationalCurve :=
  inferInstanceAs (IsScalarTower (Polynomial SeedLocalRing) SeedRationalRing SeedRationalCurve)

instance : Algebra.FormallyEtale SeedRationalRing IntegralRationalCurve :=
  inferInstanceAs (Algebra.FormallyEtale SeedRationalRing SeedRationalCurve)

instance seedLocalRationalCurveAlgebra : Algebra SeedLocalRing IntegralRationalCurve :=
  ((algebraMap SeedRationalRing IntegralRationalCurve).comp
    (algebraMap SeedLocalRing SeedRationalRing)).toAlgebra

instance seedLocalRationalCurveTower :
    IsScalarTower SeedLocalRing SeedRationalRing IntegralRationalCurve :=
  IsScalarTower.of_algebraMap_eq (R := SeedLocalRing) (S := SeedRationalRing)
    (A := IntegralRationalCurve) fun _ ↦ rfl

instance seedLocalPolynomialRationalCurveTower :
    IsScalarTower SeedLocalRing (Polynomial SeedLocalRing) IntegralRationalCurve :=
  IsScalarTower.to₁₂₄ SeedLocalRing (Polynomial SeedLocalRing) SeedRationalRing IntegralRationalCurve

instance seedRationalRing_formallyEtale :
    Algebra.FormallyEtale (Polynomial SeedLocalRing) SeedRationalRing :=
  Algebra.FormallyEtale.of_isLocalization (Rₘ := SeedRationalRing) seedRationalDenominators

instance seedRationalCurve_polynomialFormallyEtale :
    Algebra.FormallyEtale (Polynomial SeedLocalRing) IntegralRationalCurve :=
  Algebra.FormallyEtale.comp (Polynomial SeedLocalRing) SeedRationalRing IntegralRationalCurve

/-- The integral affine differential ratio, with respect to the projection parameter. -/
def seedRationalDifferentialRatio :
    KaehlerDifferential SeedLocalRing IntegralRationalCurve ≃ₗ[IntegralRationalCurve] IntegralRationalCurve :=
  polynomialEtaleDifferentialEquiv SeedLocalRing IntegralRationalCurve

theorem seedRationalDifferentialRatio_spec
    (ω : KaehlerDifferential SeedLocalRing IntegralRationalCurve) :
    seedRationalDifferentialRatio ω •
        KaehlerDifferential.D SeedLocalRing IntegralRationalCurve
          (algebraMap (Polynomial SeedLocalRing) IntegralRationalCurve Polynomial.X) = ω :=
  polynomialEtaleDifferential_coordinate SeedLocalRing IntegralRationalCurve ω

theorem seedJacobianDenominator_mem : jacDet40 ℤ ∈ seedPrime.primeCompl := by
  change seedBaseEval (jacDet40 ℤ) ≠ 0
  have he : seedBaseEval (jacDet40 ℤ) = (dPhi_sub_Z.det : SeedField) := by
    have h := MvPolynomial.hom_eval₂ (jacDet40 ℤ) (RingHom.id ℤ)
      (Int.castRingHom SeedField) tinySeedZ
    exact h.symm.trans (congrArg (Int.castRingHom SeedField) eval_jacDet40_seed)
  rw [he]
  exact seed_dPhi_det_mod109_ne_zero

theorem seedJacobianPowers_le : Submonoid.powers (jacDet40 ℤ) ≤ seedPrime.primeCompl :=
  Submonoid.powers_le.mpr seedJacobianDenominator_mem

instance seedSpreadAlgebra : Algebra (SpreadU ℤ) SeedLocalRing :=
  IsLocalization.localizationAlgebraOfSubmonoidLe (SpreadU ℤ) SeedLocalRing
    (Submonoid.powers (jacDet40 ℤ)) seedPrime.primeCompl seedJacobianPowers_le

instance seedSpreadTower : IsScalarTower SeedBase (SpreadU ℤ) SeedLocalRing :=
  IsLocalization.localization_isScalarTower_of_submonoid_le (SpreadU ℤ) SeedLocalRing
    (Submonoid.powers (jacDet40 ℤ)) seedPrime.primeCompl seedJacobianPowers_le

instance seedSpreadLocalization :
    IsLocalization (seedPrime.primeCompl.map (algebraMap SeedBase (SpreadU ℤ))) SeedLocalRing :=
  IsLocalization.isLocalization_of_submonoid_le (SpreadU ℤ) SeedLocalRing
    (Submonoid.powers (jacDet40 ℤ)) seedPrime.primeCompl seedJacobianPowers_le

instance seedSpreadFormallyEtale : Algebra.FormallyEtale (SpreadU ℤ) SeedLocalRing :=
  Algebra.FormallyEtale.of_isLocalization
    (seedPrime.primeCompl.map (algebraMap SeedBase (SpreadU ℤ)))

/-- The forty sextic coefficients act on the local parameter ring through the actual family. -/
instance seedCoefficientAlgebra : Algebra (MvPolynomial (Fin 40) ℤ) SeedLocalRing :=
  ((algebraMap (SpreadU ℤ) SeedLocalRing).comp
    (algebraMap (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ))).toAlgebra

instance seedCoefficientSpreadTower :
    IsScalarTower (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ) SeedLocalRing :=
  IsScalarTower.of_algebraMap_eq (R := MvPolynomial (Fin 40) ℤ)
    (S := SpreadU ℤ) (A := SeedLocalRing) fun _ ↦ rfl

/-- The two horizontal differential coordinates remain a basis at the integral seed point. -/
def seedLocalKaehlerBasis : Module.Basis (Fin 2) SeedLocalRing
    (KaehlerDifferential (MvPolynomial (Fin 40) ℤ) SeedLocalRing) :=
  ((spreadKaehlerBasis ℤ).baseChange SeedLocalRing).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
      (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ) SeedLocalRing)

theorem seedLocalKaehlerBasis_apply (j : Fin 2) :
    seedLocalKaehlerBasis j =
      KaehlerDifferential.D (MvPolynomial (Fin 40) ℤ) SeedLocalRing
        (localParameters (Fin.natAdd 40 j)) := by
  simp only [seedLocalKaehlerBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    spreadKaehlerBasis_apply, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D,
    localParameters]
  exact congrArg (KaehlerDifferential.D (MvPolynomial (Fin 40) ℤ) SeedLocalRing)
    (IsScalarTower.algebraMap_apply SeedBase (SpreadU ℤ) SeedLocalRing _).symm

def seedLocalCoordinateDerivation (j : Fin 2) :
    Derivation (MvPolynomial (Fin 40) ℤ) SeedLocalRing SeedLocalRing :=
  (seedLocalKaehlerBasis.coord j).compDer
    (KaehlerDifferential.D (MvPolynomial (Fin 40) ℤ) SeedLocalRing)

theorem seedLocalCoordinateDerivation_free (i j : Fin 2) :
    seedLocalCoordinateDerivation i (localParameters (Fin.natAdd 40 j)) =
      if j = i then 1 else 0 := by
  change seedLocalKaehlerBasis.repr
    (KaehlerDifferential.D (MvPolynomial (Fin 40) ℤ) SeedLocalRing
      (localParameters (Fin.natAdd 40 j))) i = _
  rw [← seedLocalKaehlerBasis_apply, Module.Basis.repr_self_apply]

/-- The local horizontal derivations are the base changes of the frozen Jacobian-open ones. -/
theorem seedLocalCoordinateDerivation_fromSpread (i : Fin 2) (a : SpreadU ℤ) :
    seedLocalCoordinateDerivation i (algebraMap (SpreadU ℤ) SeedLocalRing a) =
      algebraMap (SpreadU ℤ) SeedLocalRing (spreadCoordinateDerivation ℤ i a) := by
  change seedLocalKaehlerBasis.repr
    (KaehlerDifferential.D (MvPolynomial (Fin 40) ℤ) SeedLocalRing
      (algebraMap (SpreadU ℤ) SeedLocalRing a)) i = _
  rw [seedLocalKaehlerBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

theorem seedLocalEval_fromSpread (a : SpreadU ℤ) :
    seedLocalEval (algebraMap (SpreadU ℤ) SeedLocalRing a) = seedEval109 a := by
  have hr : seedEval109.comp (algebraMap SeedBase (SpreadU ℤ)) = seedBaseEval := by
    unfold seedEval109
    exact IsLocalization.Away.lift_comp (jacDet40 ℤ) _
  have hl : (seedLocalEval.comp (algebraMap (SpreadU ℤ) SeedLocalRing)).comp
      (algebraMap SeedBase (SpreadU ℤ)) = seedBaseEval := by
    apply RingHom.ext
    intro p
    change seedLocalEval (algebraMap (SpreadU ℤ) SeedLocalRing
      (algebraMap SeedBase (SpreadU ℤ) p)) = seedBaseEval p
    rw [← IsScalarTower.algebraMap_apply SeedBase (SpreadU ℤ) SeedLocalRing,
      seedLocalEval_algebraMap]
  exact RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (jacDet40 ℤ)) (hl.trans hr.symm)) a

theorem seedLocalCoordinateDerivation_seed_zero (j : Fin 42) :
    seedLocalEval (seedLocalCoordinateDerivation 0 (localParameters j)) = QcrSeedTrace.v1 j := by
  rw [localParameters, IsScalarTower.algebraMap_apply SeedBase (SpreadU ℤ) SeedLocalRing,
    seedLocalCoordinateDerivation_fromSpread, seedLocalEval_fromSpread]
  exact spreadCoordinateDerivation_seedEval_zero j

theorem seedLocalCoordinateDerivation_seed_one (j : Fin 42) :
    seedLocalEval (seedLocalCoordinateDerivation 1 (localParameters j)) = QcrSeedTrace.v2 j := by
  rw [localParameters, IsScalarTower.algebraMap_apply SeedBase (SpreadU ℤ) SeedLocalRing,
    seedLocalCoordinateDerivation_fromSpread, seedLocalEval_fromSpread]
  exact spreadCoordinateDerivation_seedEval_one j

section EtaleDerivation

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable [Algebra.FormallyEtale R A]

/-- Extend an absolute derivation through a formally étale algebra. -/
def etaleExtendDerivation (d : Derivation ℤ R R) : Derivation ℤ A A :=
  ((TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap.comp
    ((d.liftKaehlerDifferential.baseChange A).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R A).symm.toLinearMap)).compDer
    (KaehlerDifferential.D ℤ A)

theorem etaleExtendDerivation_algebraMap (d : Derivation ℤ R R) (r : R) :
    etaleExtendDerivation R A d (algebraMap R A r) = algebraMap R A (d r) := by
  change (TensorProduct.AlgebraTensorModule.rid R A A)
    (d.liftKaehlerDifferential.baseChange A
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R A).symm
        (KaehlerDifferential.D ℤ A (algebraMap R A r)))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.baseChange_tmul, Derivation.liftKaehlerDifferential_comp_D,
    TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]

/-- Derivations on an étale algebra are determined by their values on the base. -/
theorem etaleDerivation_ext {M : Type*} [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] (d e : Derivation ℤ A M)
    (h : ∀ r : R, d (algebraMap R A r) = e (algebraMap R A r)) : d = e := by
  have hm : (d.liftKaehlerDifferential.restrictScalars R).comp
        (KaehlerDifferential.map ℤ ℤ R A) =
      (e.liftKaehlerDifferential.restrictScalars R).comp
        (KaehlerDifferential.map ℤ ℤ R A) := by
    apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _
      (KaehlerDifferential.span_range_derivation ℤ R)).mpr
    rintro ⟨_, r, rfl⟩
    simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D] using h r
  have hl : d.liftKaehlerDifferential = e.liftKaehlerDifferential := by
    apply LinearMap.ext
    intro ω
    obtain ⟨t, rfl⟩ := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R A).surjective ω
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a ω =>
      simp only [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, map_smul]
      exact congrArg (a • ·) (LinearMap.congr_fun hm ω)
  ext a
  exact (d.liftKaehlerDifferential_comp_D a).symm.trans
    ((LinearMap.congr_fun hl _).trans (e.liftKaehlerDifferential_comp_D a))

end EtaleDerivation

local instance : Algebra ℤ (Polynomial SeedLocalRing) := Ring.toIntAlgebra _

/-- Horizontal differentiation on the polynomial projection chart, with `t` fixed. -/
def localPolynomialCoordinateDerivation (i : Fin 2) :
    Derivation ℤ (Polynomial SeedLocalRing) (Polynomial SeedLocalRing) :=
  PolynomialModule.equivPolynomialSelf.compDer
    (seedLocalCoordinateDerivation i |>.restrictScalars ℤ).mapCoeffs

theorem localPolynomialCoordinateDerivation_C (i : Fin 2) (c : SeedLocalRing) :
    localPolynomialCoordinateDerivation i (Polynomial.C c) =
      Polynomial.C (seedLocalCoordinateDerivation i c) := by
  change PolynomialModule.equivPolynomialSelf
    ((seedLocalCoordinateDerivation i |>.restrictScalars ℤ).mapCoeffs (Polynomial.C c)) = _
  rw [Derivation.mapCoeffs_C]
  rfl

theorem localPolynomialCoordinateDerivation_X (i : Fin 2) :
    localPolynomialCoordinateDerivation i Polynomial.X = 0 := by
  change PolynomialModule.equivPolynomialSelf
    ((seedLocalCoordinateDerivation i |>.restrictScalars ℤ).mapCoeffs Polynomial.X) = _
  rw [Derivation.mapCoeffs_X, map_zero]

/-- The three absolute derivations used to evaluate integral Griffiths three-forms. -/
def integralCurveDerivation : Fin 3 → Derivation ℤ IntegralRationalCurve IntegralRationalCurve :=
  ![etaleExtendDerivation (Polynomial SeedLocalRing) IntegralRationalCurve
      (localPolynomialCoordinateDerivation 0),
    etaleExtendDerivation (Polynomial SeedLocalRing) IntegralRationalCurve
      (localPolynomialCoordinateDerivation 1),
    etaleExtendDerivation (Polynomial SeedLocalRing) IntegralRationalCurve
      (Polynomial.derivative'.restrictScalars ℤ)]

/-- The affine curve maps into the integral rational curve by scalar extension. -/
def integralAffineMap : LocalCurveAffine0 →ₐ[Polynomial SeedLocalRing] IntegralRationalCurve :=
  (Algebra.TensorProduct.includeRight :
    LocalCurveAffine0 →ₐ[Polynomial SeedLocalRing] SeedRationalCurve)

def integralCurveMap : LocalCurve →+* IntegralRationalCurve :=
  integralAffineMap.toRingHom.comp (Ideal.Quotient.mk _)

def integralSpatialCoordinate (i : Fin 6) : IntegralRationalCurve :=
  integralCurveMap (localCurveMap (MvPolynomial.X i))

theorem integralCurveMap_ell0 :
    integralCurveMap localEll0 =
      algebraMap (Polynomial SeedLocalRing) IntegralRationalCurve Polynomial.X := by
  change integralAffineMap (Ideal.Quotient.mk _ localEll0) = _
  rw [← localAffine_algebraMap_X]
  exact integralAffineMap.commutes Polynomial.X

theorem integralCurveMap_ell1 : integralCurveMap localEll1 = 1 := by
  have h : (Ideal.Quotient.mk _ localEll1 : LocalCurveAffine0) = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one (Ideal.Quotient.mk _), ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [localAffineIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  change integralAffineMap (Ideal.Quotient.mk _ localEll1) = _
  rw [h, map_one]

theorem integralProjection_isUnit :
    IsUnit (algebraMap (Polynomial SeedLocalRing) IntegralRationalCurve Polynomial.X) := by
  have hx : (Polynomial.X : Polynomial SeedLocalRing) ∈ seedRationalDenominators := by
    rw [mem_seedRationalDenominators, Polynomial.map_X]
    exact Polynomial.X_ne_zero
  have h := (IsLocalization.map_units SeedRationalRing ⟨Polynomial.X, hx⟩).map
    (algebraMap SeedRationalRing IntegralRationalCurve)
  exact (IsScalarTower.algebraMap_apply (Polynomial SeedLocalRing) SeedRationalRing
    IntegralRationalCurve Polynomial.X) ▸ h

def integralProjectionUnit : IntegralRationalCurveˣ := integralProjection_isUnit.unit

theorem integralProjectionUnit_val :
    (integralProjectionUnit : IntegralRationalCurve) =
      algebraMap (Polynomial SeedLocalRing) IntegralRationalCurve Polynomial.X :=
  integralProjection_isUnit.unit_spec

/-- Evaluate an absolute differential on the two horizontal directions and `d/dt`. -/
def integralDifferentialCoordinates :
    KaehlerDifferential ℤ IntegralRationalCurve →ₗ[IntegralRationalCurve]
      (Fin 3 → IntegralRationalCurve) :=
  LinearMap.pi fun i ↦ (integralCurveDerivation i).liftKaehlerDifferential

/-- Alternating evaluation of an integral three-form on the ordered tangent directions. -/
def integralThreeFormEvaluation :
    deRhamModule ℤ IntegralRationalCurve 3 →ₗ[IntegralRationalCurve] IntegralRationalCurve :=
  exteriorPower.alternatingMapLinearEquiv
    ((Pi.basisFun IntegralRationalCurve (Fin 3)).det.compLinearMap integralDifferentialCoordinates)

theorem integralThreeFormEvaluation_wedge (x : Fin 3 → IntegralRationalCurve) :
    integralThreeFormEvaluation
      (exteriorPower.ιMulti IntegralRationalCurve 3
        (fun j ↦ KaehlerDifferential.D ℤ IntegralRationalCurve (x j))) =
      Matrix.det (fun i j ↦ integralCurveDerivation i (x j)) := by
  rw [integralThreeFormEvaluation, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply, Pi.basisFun_det_apply]
  have hM : Matrix.of (fun i ↦ integralDifferentialCoordinates
      (KaehlerDifferential.D ℤ IntegralRationalCurve (x i))) =
      (fun i j ↦ integralCurveDerivation j (x i)) := by
    funext i j
    exact Derivation.liftKaehlerDifferential_comp_D (integralCurveDerivation j) (x i)
  rw [hM]
  exact Matrix.det_transpose _

/-- The ordered horizontal coordinates followed by the projection parameter. -/
def integralFreeCoordinate : Fin 3 → IntegralRationalCurve :=
  ![algebraMap (Polynomial SeedLocalRing) IntegralRationalCurve
      (Polynomial.C (localParameters (Fin.natAdd 40 (0 : Fin 2)))),
    algebraMap (Polynomial SeedLocalRing) IntegralRationalCurve
      (Polynomial.C (localParameters (Fin.natAdd 40 (1 : Fin 2)))),
    algebraMap (Polynomial SeedLocalRing) IntegralRationalCurve Polynomial.X]

theorem integralCurveDerivation_free (i j : Fin 3) :
    integralCurveDerivation i (integralFreeCoordinate j) = if j = i then 1 else 0 := by
  have h00 : seedLocalCoordinateDerivation 0 (localParameters 40) = 1 :=
    seedLocalCoordinateDerivation_free 0 0
  have h01 : seedLocalCoordinateDerivation 0 (localParameters 41) = 0 :=
    seedLocalCoordinateDerivation_free 0 1
  have h10 : seedLocalCoordinateDerivation 1 (localParameters 40) = 0 :=
    seedLocalCoordinateDerivation_free 1 0
  have h11 : seedLocalCoordinateDerivation 1 (localParameters 41) = 1 :=
    seedLocalCoordinateDerivation_free 1 1
  fin_cases i <;> fin_cases j <;>
    simp [integralCurveDerivation, integralFreeCoordinate, etaleExtendDerivation_algebraMap,
      localPolynomialCoordinateDerivation_C, localPolynomialCoordinateDerivation_X,
      h00, h01, h10, h11]

/-- The integral alternating evaluation uses the same ordered unit top form as the generic chart. -/
theorem integralThreeFormEvaluation_top :
    integralThreeFormEvaluation
      (exteriorPower.ιMulti IntegralRationalCurve 3
        (fun j ↦ KaehlerDifferential.D ℤ IntegralRationalCurve (integralFreeCoordinate j))) = 1 := by
  rw [integralThreeFormEvaluation_wedge]
  have h : (fun i j ↦ integralCurveDerivation i (integralFreeCoordinate j)) =
      (1 : Matrix (Fin 3) (Fin 3) IntegralRationalCurve) := by
    ext i j
    simp only [integralCurveDerivation_free, Matrix.one_apply, eq_comm]
  rw [h, Matrix.det_one]

/-- The transported overlap three-form, with the lifted degree-25 hyperplane identities. -/
def integralGriffithsOverlap (a : Fin 33) : deRhamModule ℤ IntegralRationalCurve 3 :=
  ((↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) ^ 25 *
    integralCurveMap (localCurveMap (QcrMonomials.orbitPoly SeedLocalRing (QcrMonomials.B6 a)))) •
    ∑ i : Fin 6, ∑ j : Fin 6,
      (integralCurveMap (localHyperplaneLift0 i).val *
        integralCurveMap (localHyperplaneLift1 j).val) •
      QcrHodgeFrame.evaluatedEulerTwo ℤ integralSpatialCoordinate i j

/-- The integral scalar obtained by evaluating the transported Griffiths form. -/
def integralGriffithsRatio (a : Fin 33) : IntegralRationalCurve :=
  integralThreeFormEvaluation (integralGriffithsOverlap a)

theorem integralHyperplaneLift0_identity :
    (integralProjectionUnit : IntegralRationalCurve) ^ 25 =
      ∑ i, integralCurveMap (localHyperplaneLift0 i).val *
        integralCurveMap (localCurveMap (localJacobian i)) := by
  simpa only [map_pow, map_sum, map_mul, integralCurveMap_ell0,
    integralProjectionUnit_val] using congrArg integralCurveMap localHyperplaneLift0_identity

theorem integralHyperplaneLift1_identity :
    (1 : IntegralRationalCurve) =
      ∑ i, integralCurveMap (localHyperplaneLift1 i).val *
        integralCurveMap (localCurveMap (localJacobian i)) := by
  simpa only [map_pow, map_sum, map_mul, integralCurveMap_ell1, one_pow] using
    congrArg integralCurveMap localHyperplaneLift1_identity

/-- Seed specialization of the integral rational curve, with the fixed scalar structures. -/
def integralToSeed : IntegralRationalCurve →+* SeedGenericCurve :=
  seedRationalCurveToSeedGeneric.toRingHom

theorem integralToSeed_curveMap (a : LocalCurve) :
    integralToSeed (integralCurveMap a) =
      seedAffineToGeneric (seedAffineMap (localCurveToSeed a)) := by
  change (1 : SeedRationalRing) •
    seedAffineToGeneric (seedAffineMap (localCurveToSeed a)) = _
  exact one_smul _ _

theorem integralHyperplaneLift0_specialize (i : Fin 6) :
    integralToSeed (integralCurveMap (localHyperplaneLift0 i).val) =
      integralToSeed (integralProjectionUnit : IntegralRationalCurve) ^ 16 *
        seedAffineToGeneric
          (seedAffineMap (QcrSeedTraceST.curveMap (QcrSeedTraceST.hyperplaneLift0 i))) := by
  have ht : integralToSeed (integralProjectionUnit : IntegralRationalCurve) =
      seedAffineToGeneric (seedAffineMap seedEll0) := by
    rw [integralProjectionUnit_val, ← integralCurveMap_ell0,
      integralToSeed_curveMap, localCurveToSeed_ell0]
  rw [integralToSeed_curveMap, localHyperplaneLift0_specialize, map_mul, map_mul,
    map_pow, map_pow, ht]

theorem integralHyperplaneLift1_specialize (i : Fin 6) :
    integralToSeed (integralCurveMap (localHyperplaneLift1 i).val) =
      seedAffineToGeneric
        (seedAffineMap (QcrSeedTraceST.curveMap (QcrSeedTraceST.hyperplaneLift1 i))) := by
  rw [integralToSeed_curveMap, localHyperplaneLift1_specialize, map_mul, map_pow,
    seedAffine_ell1, one_pow, one_mul]

/-- The candidate scalar retains the complete alternating differential factor. -/
theorem integralGriffithsRatio_eq (a : Fin 33) :
    integralGriffithsRatio a =
      (↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) ^ 25 *
        integralCurveMap (localCurveMap
          (QcrMonomials.orbitPoly SeedLocalRing (QcrMonomials.B6 a))) *
        ∑ i : Fin 6, ∑ j : Fin 6,
          (integralCurveMap (localHyperplaneLift0 i).val *
            integralCurveMap (localHyperplaneLift1 j).val) *
          integralThreeFormEvaluation
            (QcrHodgeFrame.evaluatedEulerTwo ℤ integralSpatialCoordinate i j) := by
  simp only [integralGriffithsRatio, integralGriffithsOverlap, map_smul, map_sum,
    smul_eq_mul]

def seedRationalPolynomialMap : MvPolynomial (Fin 6) SeedField →+* SeedGenericCurve :=
  seedAffineToGeneric.toRingHom.comp (seedAffineMap.comp QcrSeedTraceST.curveMap.toRingHom)

theorem integralToSeed_polynomial (p : MvPolynomial (Fin 6) SeedLocalRing) :
    integralToSeed (integralCurveMap (localCurveMap p)) =
      seedRationalPolynomialMap (MvPolynomial.map seedLocalEval p) := by
  rw [integralToSeed_curveMap, localCurveToSeed_mk]
  rfl

/-- The raised degree-25 identities reduce to the certified degree-9 denominator;
the differential contraction factor is retained in every summand. -/
theorem integralGriffithsRatio_specialize (a : Fin 33) :
    integralToSeed (integralGriffithsRatio a) =
      integralToSeed (↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) ^ 9 *
        seedRationalPolynomialMap (QcrMonomials.orbitPoly SeedField (QcrMonomials.B6 a)) *
        ∑ i : Fin 6, ∑ j : Fin 6,
          (seedRationalPolynomialMap (QcrSeedTraceST.hyperplaneLift0 i) *
            seedRationalPolynomialMap (QcrSeedTraceST.hyperplaneLift1 j)) *
          integralToSeed (integralThreeFormEvaluation
            (QcrHodgeFrame.evaluatedEulerTwo ℤ integralSpatialCoordinate i j)) := by
  have hu : integralToSeed (↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) *
      integralToSeed (integralProjectionUnit : IntegralRationalCurve) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hp : integralToSeed (↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) ^ 25 *
      integralToSeed (integralProjectionUnit : IntegralRationalCurve) ^ 16 =
      integralToSeed (↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) ^ 9 := by
    rw [show 25 = 9 + 16 from rfl, pow_add, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
  rw [integralGriffithsRatio_eq]
  simp only [map_mul, map_pow, map_sum, integralToSeed_polynomial,
    QcrMonomials.orbitPoly_map, integralHyperplaneLift0_specialize,
    integralHyperplaneLift1_specialize, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = _ * ((seedRationalPolynomialMap (QcrSeedTraceST.hyperplaneLift0 i) *
    seedRationalPolynomialMap (QcrSeedTraceST.hyperplaneLift1 j)) * _)
  calc
    _ = (integralToSeed (↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) ^ 25 *
        integralToSeed (integralProjectionUnit : IntegralRationalCurve) ^ 16) *
        (seedRationalPolynomialMap (QcrMonomials.orbitPoly SeedField (QcrMonomials.B6 a)) *
          seedRationalPolynomialMap (QcrSeedTraceST.hyperplaneLift0 i) *
          seedRationalPolynomialMap (QcrSeedTraceST.hyperplaneLift1 j) *
          integralToSeed (integralThreeFormEvaluation
            (QcrHodgeFrame.evaluatedEulerTwo ℤ integralSpatialCoordinate i j))) := by
      simp only [seedRationalPolynomialMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom]
      ring
    _ = _ := by rw [hp]; ring

/-- The relative coefficient ring keeps the forty sextic coefficients fixed. -/
abbrev SeedCoefficientRing := MvPolynomial (Fin 40) ℤ

instance integralCoefficientAlgebra : Algebra SeedCoefficientRing IntegralRationalCurve :=
  ((algebraMap SeedLocalRing IntegralRationalCurve).comp
    (algebraMap SeedCoefficientRing SeedLocalRing)).toAlgebra

instance integralCoefficientLocalTower :
    IsScalarTower SeedCoefficientRing SeedLocalRing IntegralRationalCurve :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance integralCoefficientPolynomialTower :
    IsScalarTower SeedCoefficientRing (Polynomial SeedLocalRing) IntegralRationalCurve :=
  IsScalarTower.to₁₃₄ SeedCoefficientRing SeedLocalRing (Polynomial SeedLocalRing)
    IntegralRationalCurve

theorem integralCurveDerivation_coefficient (i : Fin 3) (c : SeedCoefficientRing) :
    integralCurveDerivation i (algebraMap SeedCoefficientRing IntegralRationalCurve c) = 0 := by
  rw [IsScalarTower.algebraMap_apply SeedCoefficientRing (Polynomial SeedLocalRing)
    IntegralRationalCurve]
  have hc : algebraMap SeedCoefficientRing (Polynomial SeedLocalRing) c =
      Polynomial.C (algebraMap SeedCoefficientRing SeedLocalRing c) := rfl
  rw [hc]
  fin_cases i <;>
    simp [integralCurveDerivation, etaleExtendDerivation_algebraMap,
      localPolynomialCoordinateDerivation_C, Derivation.map_algebraMap]

/-- An absolute derivation that kills the coefficient ring is a relative derivation. -/
def relativeDerivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation ℤ A A) (h : ∀ r : R, d (algebraMap R A r) = 0) : Derivation R A A where
  toFun := d
  map_add' := d.map_add
  map_smul' r a := by
    simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, h, mul_zero, add_zero,
      Algebra.algebraMap_self]
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' := d.leibniz

def integralRelativeDerivation (i : Fin 3) :
    Derivation SeedCoefficientRing IntegralRationalCurve IntegralRationalCurve :=
  relativeDerivation (integralCurveDerivation i) (integralCurveDerivation_coefficient i)

theorem integralRelativeDerivation_free (i j : Fin 3) :
    integralRelativeDerivation i (integralFreeCoordinate j) = if j = i then 1 else 0 :=
  integralCurveDerivation_free i j

def integralRelativeDifferentialCoordinates :
    KaehlerDifferential SeedCoefficientRing IntegralRationalCurve →ₗ[IntegralRationalCurve]
      (Fin 3 → IntegralRationalCurve) :=
  LinearMap.pi fun i ↦ (integralRelativeDerivation i).liftKaehlerDifferential

def integralRelativeKaehlerGens : Fin 3 → KaehlerDifferential SeedCoefficientRing IntegralRationalCurve :=
  fun j ↦ KaehlerDifferential.D SeedCoefficientRing IntegralRationalCurve (integralFreeCoordinate j)

theorem integralRelativeKaehlerGens_linearIndependent :
    LinearIndependent IntegralRationalCurve integralRelativeKaehlerGens := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (integralRelativeDerivation i).liftKaehlerDifferential hc
  simpa only [map_sum, map_smul, map_zero, integralRelativeKaehlerGens,
    Derivation.liftKaehlerDifferential_comp_D, integralRelativeDerivation_free,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

theorem integralRelativeKaehlerGens_span :
    ⊤ ≤ Submodule.span IntegralRationalCurve (Set.range integralRelativeKaehlerGens) := by
  let T := Submodule.span IntegralRationalCurve (Set.range integralRelativeKaehlerGens)
  have hc (a : SeedLocalRing) :
      KaehlerDifferential.D SeedCoefficientRing IntegralRationalCurve
        (algebraMap SeedLocalRing IntegralRationalCurve a) ∈ T := by
    have hm (ω : KaehlerDifferential SeedCoefficientRing SeedLocalRing) :
        KaehlerDifferential.map SeedCoefficientRing SeedCoefficientRing SeedLocalRing
          IntegralRationalCurve ω ∈ T := by
      rw [← seedLocalKaehlerBasis.sum_repr ω, map_sum]
      apply T.sum_mem
      intro j _
      rw [map_smul]
      apply (T.restrictScalars SeedLocalRing).smul_mem
      rw [seedLocalKaehlerBasis_apply, KaehlerDifferential.map_D]
      apply Submodule.subset_span
      refine ⟨Fin.castAdd 1 j, ?_⟩
      unfold integralRelativeKaehlerGens
      congr 1
      fin_cases j <;>
        exact (IsScalarTower.algebraMap_apply SeedLocalRing (Polynomial SeedLocalRing)
          IntegralRationalCurve _).symm
    simpa only [KaehlerDifferential.map_D] using
      hm (KaehlerDifferential.D SeedCoefficientRing SeedLocalRing a)
  have ht : KaehlerDifferential.D SeedCoefficientRing IntegralRationalCurve
      (algebraMap (Polynomial SeedLocalRing) IntegralRationalCurve Polynomial.X) ∈ T :=
    Submodule.subset_span ⟨2, rfl⟩
  have hp (P : Polynomial SeedLocalRing) :
      KaehlerDifferential.D SeedCoefficientRing IntegralRationalCurve
        (algebraMap (Polynomial SeedLocalRing) IntegralRationalCurve P) ∈ T := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simpa only [map_add] using T.add_mem hP hQ
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Derivation.leibniz]
      apply T.add_mem
      · apply T.smul_mem
        rw [map_pow, Derivation.leibniz_pow]
        exact T.nsmul_mem (T.smul_mem _ ht) n
      · apply T.smul_mem
        convert hc a using 1
        exact congrArg (KaehlerDifferential.D SeedCoefficientRing IntegralRationalCurve)
          (IsScalarTower.algebraMap_apply SeedLocalRing (Polynomial SeedLocalRing)
            IntegralRationalCurve a).symm
  have hm (ω : KaehlerDifferential SeedCoefficientRing (Polynomial SeedLocalRing)) :
      KaehlerDifferential.map SeedCoefficientRing SeedCoefficientRing (Polynomial SeedLocalRing)
        IntegralRationalCurve ω ∈ T := by
    have hω : ω ∈ Submodule.span (Polynomial SeedLocalRing)
        (Set.range (KaehlerDifferential.D SeedCoefficientRing (Polynomial SeedLocalRing))) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨P, rfl⟩ := hx
      simpa only [KaehlerDifferential.map_D] using hp P
    | zero => simpa only [map_zero] using T.zero_mem
    | add x y _ _ hx hy => simpa only [map_add] using T.add_mem hx hy
    | smul a x _ hx =>
      rw [map_smul]
      exact (Submodule.restrictScalars_mem _ _ _).mp
        ((T.restrictScalars (Polynomial SeedLocalRing)).smul_mem a hx)
  intro ω hω
  clear hω
  obtain ⟨z, rfl⟩ := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
    SeedCoefficientRing (Polynomial SeedLocalRing) IntegralRationalCurve).surjective ω
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add] using T.add_mem hx hy
  | tmul a ω =>
    simpa only [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul] using T.smul_mem a (hm ω)

/-- The integral rational curve has the three required relative differential coordinates. -/
def integralRelativeKaehlerBasis : Module.Basis (Fin 3) IntegralRationalCurve
    (KaehlerDifferential SeedCoefficientRing IntegralRationalCurve) :=
  Module.Basis.mk integralRelativeKaehlerGens_linearIndependent integralRelativeKaehlerGens_span

theorem integralRelativeKaehlerBasis_apply (j : Fin 3) :
    integralRelativeKaehlerBasis j = integralRelativeKaehlerGens j := by
  rw [integralRelativeKaehlerBasis, Module.Basis.coe_mk]

theorem integralRelativeKaehlerBasis_coord (i : Fin 3) :
    integralRelativeKaehlerBasis.coord i =
      (integralRelativeDerivation i).liftKaehlerDifferential := by
  apply integralRelativeKaehlerBasis.ext
  intro j
  rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply,
    integralRelativeKaehlerBasis_apply, integralRelativeKaehlerGens,
    Derivation.liftKaehlerDifferential_comp_D, integralRelativeDerivation_free]

def integralRelativeDeRhamBasis : Module.Basis (Set.powersetCard (Fin 3) 3)
    IntegralRationalCurve (deRhamModule SeedCoefficientRing IntegralRationalCurve 3) :=
  integralRelativeKaehlerBasis.exteriorPower 3

def integralRelativeTopForm : deRhamModule SeedCoefficientRing IntegralRationalCurve 3 :=
  integralRelativeDeRhamBasis polyTopIdx

theorem integralRelativeTopForm_eq_iota :
    integralRelativeTopForm =
      exteriorPower.ιMulti IntegralRationalCurve 3 integralRelativeKaehlerGens := by
  rw [integralRelativeTopForm, integralRelativeDeRhamBasis, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family]
  have he : Set.powersetCard.ofFinEmbEquiv.symm polyTopIdx = OrderEmbedding.id (Fin 3) :=
    (Finset.orderEmbOfFin_unique' (by simp) (fun _ ↦ Finset.mem_univ _)).symm
  rw [he]
  congr 1
  exact funext integralRelativeKaehlerBasis_apply

def integralRelativeThreeFormEvaluation :
    deRhamModule SeedCoefficientRing IntegralRationalCurve 3 →ₗ[IntegralRationalCurve]
      IntegralRationalCurve :=
  exteriorPower.alternatingMapLinearEquiv integralRelativeKaehlerBasis.det

theorem integralRelativeThreeFormEvaluation_top :
    integralRelativeThreeFormEvaluation integralRelativeTopForm = 1 := by
  rw [integralRelativeTopForm_eq_iota, integralRelativeThreeFormEvaluation,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  simpa only [show (⇑integralRelativeKaehlerBasis) = integralRelativeKaehlerGens from
    funext integralRelativeKaehlerBasis_apply] using integralRelativeKaehlerBasis.det_self

/-- Every relative integral three-form has one scalar coordinate, in the fixed orientation. -/
theorem integralRelativeThreeForm_coordinate
    (ω : deRhamModule SeedCoefficientRing IntegralRationalCurve 3) :
    integralRelativeThreeFormEvaluation ω • integralRelativeTopForm = ω := by
  have hω : ω = (integralRelativeDeRhamBasis.repr ω polyTopIdx) • integralRelativeTopForm := by
    have h := (integralRelativeDeRhamBasis.sum_repr ω).symm
    rw [Finset.sum_eq_single polyTopIdx] at h
    · exact h
    · intro i _ hi
      exact (hi (polyTopIdx_eq i)).elim
    · simp
  rw [hω, map_smul, integralRelativeThreeFormEvaluation_top, smul_eq_mul, mul_one]

def integralThreeFormToRelative : deRhamModule ℤ IntegralRationalCurve 3 →ₗ[IntegralRationalCurve]
    deRhamModule SeedCoefficientRing IntegralRationalCurve 3 :=
  exteriorPower.map 3 (KaehlerDifferential.map ℤ SeedCoefficientRing
    IntegralRationalCurve IntegralRationalCurve)

theorem integralThreeFormEvaluation_relative :
    integralRelativeThreeFormEvaluation.comp integralThreeFormToRelative =
      integralThreeFormEvaluation := by
  have hc (ω : KaehlerDifferential ℤ IntegralRationalCurve) (i : Fin 3) :
      integralRelativeKaehlerBasis.repr
          (KaehlerDifferential.map ℤ SeedCoefficientRing IntegralRationalCurve
            IntegralRationalCurve ω) i = integralDifferentialCoordinates ω i := by
    have he : (integralRelativeKaehlerBasis.coord i).comp
        (KaehlerDifferential.map ℤ SeedCoefficientRing IntegralRationalCurve IntegralRationalCurve) =
        (integralCurveDerivation i).liftKaehlerDifferential := by
      apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _
        (KaehlerDifferential.span_range_derivation ℤ IntegralRationalCurve)).mpr
      rintro ⟨_, a, rfl⟩
      simp only [LinearMap.comp_apply, integralRelativeKaehlerBasis_coord,
        KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply,
        Derivation.liftKaehlerDifferential_comp_D]
      rfl
    exact LinearMap.congr_fun he ω
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    integralThreeFormToRelative, exteriorPower.map_apply_ιMulti,
    integralRelativeThreeFormEvaluation, integralThreeFormEvaluation,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  rw [Pi.basisFun_det_apply, Module.Basis.det_apply]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  exact hc (v i) j

/-- The constructed scalar is the unique coordinate of the transported relative three-form. -/
theorem integralGriffithsRatio_spec (a : Fin 33) :
    integralGriffithsRatio a • integralRelativeTopForm =
      integralThreeFormToRelative (integralGriffithsOverlap a) := by
  have h := integralRelativeThreeForm_coordinate
    (integralThreeFormToRelative (integralGriffithsOverlap a))
  rw [← LinearMap.comp_apply, integralThreeFormEvaluation_relative] at h
  exact h

theorem integralGriffithsRatio_unique (a : Fin 33) (f : IntegralRationalCurve)
    (h : f • integralRelativeTopForm =
      integralThreeFormToRelative (integralGriffithsOverlap a)) : f = integralGriffithsRatio a := by
  have he := congrArg integralRelativeThreeFormEvaluation h
  rw [map_smul, integralRelativeThreeFormEvaluation_top, smul_eq_mul, mul_one,
    ← LinearMap.comp_apply, integralThreeFormEvaluation_relative] at he
  exact he

section CocycleTransport

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A weighted primitive of a cleared alternating Čech cocycle. -/
def weightedCocyclePrimitive (a : Fin 6 → R) (Q : Fin 6 → Fin 6 → M) (i : Fin 6) : M :=
  ∑ k, a k • Q k i

/-- The numerator transported from the Jacobian cover to the two hyperplane opens. -/
def weightedCocycleOverlap (a b : Fin 6 → R) (Q : Fin 6 → Fin 6 → M) : M :=
  ∑ k, ∑ j, (a k * b j) • Q k j

theorem weightedCocyclePrimitive_clears (F a : Fin 6 → R) (Q : Fin 6 → Fin 6 → M)
    (hQ : ∀ i j k, F i • Q j k - F j • Q i k + F k • Q i j = 0) (i j : Fin 6) :
    F i • weightedCocyclePrimitive a Q j - F j • weightedCocyclePrimitive a Q i =
      (∑ k, a k * F k) • Q i j := by
  have h (k : Fin 6) : F i • Q k j - F j • Q k i = F k • Q i j := by
    apply sub_eq_zero.mp
    convert congrArg Neg.neg (hQ k i j) using 1 <;> abel
  simp only [weightedCocyclePrimitive, Finset.smul_sum, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  calc
    F i • (a k • Q k j) - F j • (a k • Q k i) =
        a k • (F i • Q k j - F j • Q k i) := by
      rw [smul_sub, smul_comm (F i), smul_comm (F j)]
    _ = _ := by rw [h, smul_smul]

theorem weightedCocycleOverlap_clears (F a b : Fin 6 → R) (Q : Fin 6 → Fin 6 → M)
    (hQ : ∀ i j k, F i • Q j k - F j • Q i k + F k • Q i j = 0) (i : Fin 6) :
    F i • weightedCocycleOverlap a b Q =
      (∑ j, b j * F j) • weightedCocyclePrimitive a Q i -
        (∑ k, a k * F k) • weightedCocyclePrimitive b Q i := by
  have h (k j : Fin 6) : F i • Q k j = F j • Q k i - F k • Q j i := by
    apply sub_eq_zero.mp
    convert hQ k j i using 1; abel
  calc
    F i • weightedCocycleOverlap a b Q =
        ∑ k, ∑ j, (a k * b j) • (F i • Q k j) := by
      simp only [weightedCocycleOverlap, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
    _ = ∑ k, ∑ j, (a k * b j) • (F j • Q k i - F k • Q j i) := by
      simp only [h]
    _ = _ := by
      simp only [weightedCocyclePrimitive, smul_sub, Finset.sum_sub_distrib,
        Finset.sum_smul, Finset.smul_sum, smul_smul, Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        ring

private theorem units_cancel_two (u v w : Rˣ) : u * (v * (w * (u⁻¹ * v⁻¹))) = w := by
  calc
    _ = (u * u⁻¹) * (v * v⁻¹) * w := by ac_rfl
    _ = _ := by simp

/-- Dividing the weighted primitive by the hyperplane and Jacobian denominators
recovers the original cocycle on each pairwise Jacobian overlap. -/
theorem weightedCocyclePrimitive_difference (F a : Fin 6 → R) (Q : Fin 6 → Fin 6 → M)
    (hQ : ∀ i j k, F i • Q j k - F j • Q i k + F k • Q i j = 0)
    (h : Rˣ) (ha : ∑ k, a k * F k = (h : R)) (i j : Fin 6)
    (fi fj : Rˣ) (hi : (fi : R) = F i) (hj : (fj : R) = F j) :
    ((↑h⁻¹ : R) * ↑fj⁻¹) • weightedCocyclePrimitive a Q j -
        ((↑h⁻¹ : R) * ↑fi⁻¹) • weightedCocyclePrimitive a Q i =
      ((↑fi⁻¹ : R) * ↑fj⁻¹) • Q i j := by
  have hc := weightedCocyclePrimitive_clears F a Q hQ i j
  rw [ha, ← hi, ← hj] at hc
  apply QcrHodgeFrame.unit_scalar_injective ((h * fi * fj).isUnit)
  simpa [smul_sub, smul_smul, ← Units.val_mul, mul_assoc, mul_left_comm, mul_comm,
    units_cancel_two] using hc

/-- The normalized transported form is the difference of the two local primitives. -/
theorem weightedCocycleOverlap_difference (F a b : Fin 6 → R) (Q : Fin 6 → Fin 6 → M)
    (hQ : ∀ i j k, F i • Q j k - F j • Q i k + F k • Q i j = 0)
    (h₀ h₁ : Rˣ) (ha : ∑ k, a k * F k = (h₀ : R))
    (hb : ∑ k, b k * F k = (h₁ : R)) (i : Fin 6)
    (fi : Rˣ) (hi : (fi : R) = F i) :
    ((↑h₀⁻¹ : R) * ↑h₁⁻¹) • weightedCocycleOverlap a b Q =
      ((↑h₀⁻¹ : R) * ↑fi⁻¹) • weightedCocyclePrimitive a Q i -
        ((↑h₁⁻¹ : R) * ↑fi⁻¹) • weightedCocyclePrimitive b Q i := by
  have hc := weightedCocycleOverlap_clears F a b Q hQ i
  rw [ha, hb, ← hi] at hc
  apply QcrHodgeFrame.unit_scalar_injective ((h₀ * h₁ * fi).isUnit)
  simpa [smul_sub, smul_smul, ← Units.val_mul, mul_assoc, mul_left_comm, mul_comm,
    units_cancel_two] using hc

end CocycleTransport

end QcrSeedTraceComplete

end

end

section

/-!
# Comparison of the integral overlap with the concrete Griffiths class

This module transports the integral hyperplane identities to the actual generic
curve charts and builds the comparison with the frozen Čech cocycle.
-/

noncomputable section

namespace QcrSeedTraceSealed

open CategoryTheory AlgebraicGeometry TopologicalSpace
open QcrMonomials QcrSymbols QcrPfaffianSeed QcrPfaffianFamily QcrCurveIncidence
open QcrEtaleCharts QcrHodgeFrame QcrTraceForm QcrTraceFormInstance
open QcrSeedBindingConcrete QcrSeedSpecialization QcrSeedTraceBinding QcrSeedTraceFinal
open QcrSeedTraceComplete HodgeComputer.CechDeRham
open scoped BigOperators TensorProduct

/-- The local homogeneous curve maps to either of the frozen generic affine charts. -/
def localCurveToGenericChart (c : Fin 2) : LocalCurve →+* curveAffineRing c :=
  Ideal.Quotient.lift _
    ((curveAffineQuotient c).toRingHom.comp (MvPolynomial.map seedLocalToField)) (by
      intro p hp
      apply curveAffineQuotient_curve
      rw [← localCurveIdeal_toField]
      exact Ideal.mem_map_of_mem _ hp)

theorem localCurveToGenericChart_mk (c : Fin 2) (p : MvPolynomial (Fin 6) SeedLocalRing) :
    localCurveToGenericChart c (localCurveMap p) =
      curveAffineQuotient c (MvPolynomial.map seedLocalToField p) := rfl

theorem localSextic_toField : MvPolynomial.map seedLocalToField localSextic =
    pfaffianGenericF := by
  rw [localSextic, map_family_sextic]
  simp only [localParameters_toField]
  exact generic_incidence_equation.symm

theorem localJacobian_toField (i : Fin 6) :
    MvPolynomial.map seedLocalToField (localJacobian i) = MvPolynomial.pderiv i pfaffianGenericF := by
  rw [localJacobian, ← MvPolynomial.pderiv_map, localSextic_toField]

def localHyperplaneLift (c : Fin 2) (i : Fin 6) : localCurveGrading 20 :=
  ![localHyperplaneLift0, localHyperplaneLift1] c i

def localProjectionForm (c : Fin 2) : LocalCurve := ![localEll0, localEll1] c

theorem localHyperplaneLift_identity (c : Fin 2) :
    localProjectionForm c ^ 25 =
      ∑ i, (localHyperplaneLift c i).val * localCurveMap (localJacobian i) := by
  fin_cases c
  · exact localHyperplaneLift0_identity
  · exact localHyperplaneLift1_identity

theorem localProjectionForm_toGeneric (c d : Fin 2) :
    localCurveToGenericChart c (localProjectionForm d) = curveAffineQuotient c (projectionForms d) := by
  fin_cases d
  · change localCurveToGenericChart c (localCurveMap QcrSeedTrace.ell0) = _
    rw [localCurveToGenericChart_mk]
    simp [QcrSeedTrace.ell0, projectionForms]
  · change localCurveToGenericChart c (localCurveMap QcrSeedTrace.ell1) = _
    rw [localCurveToGenericChart_mk]
    simp [QcrSeedTrace.ell1, projectionForms]

def localHyperplanePolynomial (c : Fin 2) (i : Fin 6) : MvPolynomial (Fin 6) SeedLocalRing :=
  Classical.choose (localHyperplaneLift c i).property

theorem localHyperplanePolynomial_homogeneous (c : Fin 2) (i : Fin 6) :
    (localHyperplanePolynomial c i).IsHomogeneous 20 :=
  (Classical.choose_spec (localHyperplaneLift c i).property).1

theorem localHyperplanePolynomial_mk (c : Fin 2) (i : Fin 6) :
    localCurveMap (localHyperplanePolynomial c i) = (localHyperplaneLift c i).val :=
  (Classical.choose_spec (localHyperplaneLift c i).property).2

/-- Fixed homogeneous polynomials representing the lifted hyperplane coefficients. -/
def genericHyperplanePolynomial (c : Fin 2) (i : Fin 6) : MvPolynomial (Fin 6) PfaffianField :=
  MvPolynomial.map seedLocalToField (localHyperplanePolynomial c i)

theorem genericHyperplanePolynomial_homogeneous (c : Fin 2) (i : Fin 6) :
    (genericHyperplanePolynomial c i).IsHomogeneous 20 :=
  (localHyperplanePolynomial_homogeneous c i).map seedLocalToField

theorem genericHyperplanePolynomial_quotient (c d : Fin 2) (i : Fin 6) :
    curveAffineQuotient c (genericHyperplanePolynomial d i) =
      localCurveToGenericChart c (localHyperplaneLift d i).val := by
  rw [← localHyperplanePolynomial_mk, localCurveToGenericChart_mk]
  rfl

theorem genericHyperplane_identity (c d : Fin 2) :
    curveAffineQuotient c (projectionForms d) ^ 25 =
      ∑ i, curveAffineQuotient c (genericHyperplanePolynomial d i) *
        curveAffineQuotient c (MvPolynomial.pderiv i pfaffianGenericF) := by
  have h := congrArg (localCurveToGenericChart c) (localHyperplaneLift_identity d)
  simpa only [map_pow, map_sum, map_mul, localProjectionForm_toGeneric,
    localCurveToGenericChart_mk, localJacobian_toField,
    genericHyperplanePolynomial_quotient] using h

theorem genericHyperplane_chart_identity (c : Fin 2) :
    (1 : curveAffineRing c) =
      ∑ i, curveAffineQuotient c (genericHyperplanePolynomial c i) *
        curveAffineQuotient c (MvPolynomial.pderiv i pfaffianGenericF) := by
  simpa only [curveAffineQuotient_normalization, one_pow] using genericHyperplane_identity c c

theorem aeval_rescale {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (P : MvPolynomial (Fin 6) K) {d : ℕ} (hP : P.IsHomogeneous d)
    (u : A) (z : Fin 6 → A) :
    MvPolynomial.aeval (fun i ↦ u * z i) P = u ^ d * MvPolynomial.aeval z P := by
  have hz : (u • z : Fin 6 → A) = fun i ↦ u * z i := rfl
  simpa only [hz, MvPolynomial.eval_map, MvPolynomial.aeval_def] using
    (hP.map (algebraMap K A)).eval_smul u z

/-- The cleared Griffiths identity is unchanged by a unit rescaling of projective coordinates. -/
theorem gamma_rescaled_clears {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (F P : MvPolynomial (Fin 6) K) (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6)
    (ia jb : ChartIdx) (f : overlapRing F ia jb →ₐ[K] A) (z : Fin 6 → A)
    (u : Aˣ) (hz : ∀ i, f (overlapCoord F ia jb i) = (u : A) * z i) :
    (MvPolynomial.aeval z (MvPolynomial.pderiv ia.1.1 F) *
        MvPolynomial.aeval z (MvPolynomial.pderiv jb.1.1 F)) •
        deRhamMap f 3 (gamma F P ia jb) =
      MvPolynomial.aeval z P • evaluatedEulerTwo K z ia.1.1 jb.1.1 := by
  have heval (Q : MvPolynomial (Fin 6) K) {d : ℕ} (hQ : Q.IsHomogeneous d) :
      f (MvPolynomial.aeval (overlapCoord F ia jb) Q) =
        (u : A) ^ d * MvPolynomial.aeval z Q := by
    have hcomp : f.comp (MvPolynomial.aeval (overlapCoord F ia jb)) =
        MvPolynomial.aeval (fun i ↦ (u : A) * z i) := by
      ext i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, hz]
    exact (AlgHom.congr_fun hcomp Q).trans (aeval_rescale Q hQ (u : A) z)
  have heuler : evaluatedEulerTwo K (fun i ↦ f (overlapCoord F ia jb i)) ia.1.1 jb.1.1 =
      (u : A) ^ 4 • evaluatedEulerTwo K z ia.1.1 jb.1.1 := by
    simp only [hz]
    exact evaluatedEulerTwo_rescale (u : A) z ia.1.1 jb.1.1
  have h := gamma_pullback_denominator_clears F P ia jb f
  rw [heval _ hF.pderiv, heval _ hF.pderiv, heval P hP, heuler, smul_smul] at h
  have hl (a b : A) : ((u : A) ^ 5 * a) * ((u : A) ^ 5 * b) =
      (u : A) ^ 10 * (a * b) := by ring
  have hr (a : A) : ((u : A) ^ 6 * a) * (u : A) ^ 4 = (u : A) ^ 10 * a := by ring
  rw [hl, hr] at h
  apply unit_scalar_injective (u.isUnit.pow 10)
  simpa only [smul_smul] using h

private theorem secRes_comp_apply {U V W : genericCurveScheme.Opens}
    (hUV : U ≤ V) (hVW : V ≤ W) (a : Sec curveToK W) :
    secRes curveToK hUV (secRes curveToK hVW a) = secRes curveToK (hUV.trans hVW) a :=
  AlgHom.congr_fun (secRes_comp curveToK hUV hVW) a

def restrictedCurveCoord {W : genericCurveScheme.Opens} (c : Fin 2)
    (h : W ≤ genericCurveOpen c) (i : Fin 6) : Sec curveToK W :=
  secRes curveToK h (curveCoordSec c i)

theorem restrictedCurveCoord_aeval {W : genericCurveScheme.Opens} (c : Fin 2)
    (h : W ≤ genericCurveOpen c) (P : MvPolynomial (Fin 6) GenericField) :
    MvPolynomial.aeval (restrictedCurveCoord c h) P =
      secRes curveToK h (MvPolynomial.aeval (curveCoordSec c) P) := by
  have he : (secRes curveToK h).comp (MvPolynomial.aeval (curveCoordSec c)) =
      MvPolynomial.aeval (restrictedCurveCoord c h) := by
    ext i
    simp [restrictedCurveCoord]
  exact (AlgHom.congr_fun he P).symm

/-- The frozen Čech cochain has its expected denominator in either hyperplane chart. -/
theorem pullbackGammaOf_clears_on_chart (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) (α : Fin 2 → Fin 60) {W : genericCurveScheme.Opens}
    (hW : W ≤ opensInter curveJacobianCover.open_ α) (c : Fin 2)
    (hc : W ≤ genericCurveOpen c) :
    (MvPolynomial.aeval (restrictedCurveCoord c hc)
          (MvPolynomial.pderiv (curveCoverEquiv (α 0)).2.1.1 QcrSymbols.genericF) *
        MvPolynomial.aeval (restrictedCurveCoord c hc)
          (MvPolynomial.pderiv (curveCoverEquiv (α 1)).2.1.1 QcrSymbols.genericF)) •
        deRhamSecRes curveToK hW 3 (pullbackGammaOf P α) =
      MvPolynomial.aeval (restrictedCurveCoord c hc) P •
        evaluatedEulerTwo GenericField (restrictedCurveCoord c hc)
          (curveCoverEquiv (α 0)).2.1.1 (curveCoverEquiv (α 1)).2.1.1 := by
  let h₀ : W ≤ genericCurveOpen (curveCoverEquiv (α 0)).1 :=
    hW.trans ((opensInter_le curveJacobianCover.open_ α 0).trans
      (curveJacobianOpenPair_le _ _))
  obtain ⟨w, hw⟩ := curveCoordSec_rescale hc h₀
  let r := secRes curveToK hW
  let p := curvePairPoint α
  let f := r.comp (p.overlapMap genericF_homogeneous)
  let u : (Sec curveToK W)ˣ := Units.map r.toMonoidHom p.leftUnit⁻¹ * w
  have hz (i : Fin 6) : f (overlapCoord QcrSymbols.genericF
      (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2 i) =
      (u : Sec curveToK W) * restrictedCurveCoord c hc i := by
    change r (p.overlapMap genericF_homogeneous _) = _
    rw [p.overlapMap_coord, map_mul]
    have hh : r (p.coord i) = (w : Sec curveToK W) * restrictedCurveCoord c hc i := by
      change secRes curveToK hW (secRes curveToK _ (curveCoordSec _ i)) = _
      rw [secRes_comp_apply]
      exact hw i
    rw [hh, ← mul_assoc]
    rfl
  have h := gamma_rescaled_clears QcrSymbols.genericF P genericF_homogeneous hP
    (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2 f (restrictedCurveCoord c hc) u hz
  change _ • deRhamMap r 3 (deRhamMap (p.overlapMap genericF_homogeneous) 3 _) = _
  rw [← LinearMap.comp_apply, ← deRhamMap_comp]
  exact h

private theorem isUnit_secRes_of_le_basicOpen {U V : genericCurveScheme.Opens}
    (hU : IsAffineOpen U) (f : Sec curveToK U) (hle : V ≤ genericCurveScheme.basicOpen f) :
    IsUnit (secRes curveToK (hle.trans (genericCurveScheme.basicOpen_le f)) f) := by
  let g : Γ(genericCurveScheme, U) := f
  have : IsLocalization.Away g Γ(genericCurveScheme, genericCurveScheme.basicOpen g) :=
    hU.isLocalization_basicOpen g
  have hu : IsUnit (secRes curveToK (genericCurveScheme.basicOpen_le f) f) :=
    IsLocalization.Away.algebraMap_isUnit (S := Γ(genericCurveScheme,
      genericCurveScheme.basicOpen g)) g
  have hv := hu.map (secRes curveToK hle).toRingHom
  change IsUnit (secRes curveToK hle (secRes curveToK _ f)) at hv
  simpa only [secRes_comp_apply] using hv

theorem restrictedJacobian_isUnit {W : genericCurveScheme.Opens} (k : Fin 60)
    (hW : W ≤ curveJacobianCover.open_ k) (c : Fin 2) (hc : W ≤ genericCurveOpen c) :
    IsUnit (MvPolynomial.aeval (restrictedCurveCoord c hc)
      (MvPolynomial.pderiv (curveCoverEquiv k).2.1.1 QcrSymbols.genericF)) := by
  let d := (curveCoverEquiv k).1
  let ia := (curveCoverEquiv k).2
  let hd : W ≤ genericCurveOpen d := hW.trans (curveJacobianOpenPair_le d ia)
  have hu := isUnit_secRes_of_le_basicOpen (genericCurveOpen_isAffine d)
    (curveChartFactorSec d ia) hW
  have hfac : IsUnit (restrictedCurveCoord d hd ia.1.2 *
      MvPolynomial.aeval (restrictedCurveCoord d hd) (MvPolynomial.pderiv ia.1.1
        QcrSymbols.genericF)) := by
    simpa only [curveChartFactorSec_eq, map_mul, restrictedCurveCoord_aeval,
      restrictedCurveCoord] using hu
  have hj := (IsUnit.mul_iff.mp hfac).2
  obtain ⟨u, hu⟩ := curveCoordSec_rescale hc hd
  have hz : restrictedCurveCoord d hd = fun i ↦ (u : Sec curveToK W) *
      restrictedCurveCoord c hc i := funext hu
  rw [hz, aeval_rescale _ genericF_homogeneous.pderiv] at hj
  exact (IsUnit.mul_iff.mp hj).2

def chartHyperplaneCoefficient {W : genericCurveScheme.Opens} (c d : Fin 2)
    (h : W ≤ genericCurveOpen c) (i : Fin 6) : Sec curveToK W :=
  secRes curveToK h (curveChartSecEquiv c (curveAffineQuotient c (genericHyperplanePolynomial d i)))

def chartJacobian {W : genericCurveScheme.Opens} (c : Fin 2)
    (h : W ≤ genericCurveOpen c) (i : Fin 6) : Sec curveToK W :=
  MvPolynomial.aeval (restrictedCurveCoord c h) (MvPolynomial.pderiv i QcrSymbols.genericF)

theorem chartJacobian_eq {W : genericCurveScheme.Opens} (c : Fin 2)
    (h : W ≤ genericCurveOpen c) (i : Fin 6) :
    chartJacobian c h i = secRes curveToK h
      (curveChartSecEquiv c (curveAffineQuotient c (MvPolynomial.pderiv i pfaffianGenericF))) := by
  rw [chartJacobian, restrictedCurveCoord_aeval, aeval_curveCoordSec_eq,
    ← MvPolynomial.pderiv_map]
  rfl

theorem chartHyperplane_identity {W : genericCurveScheme.Opens} (c : Fin 2)
    (h : W ≤ genericCurveOpen c) :
    ∑ i, chartHyperplaneCoefficient c c h i * chartJacobian c h i = 1 := by
  have he := congrArg (fun x ↦ secRes curveToK h (curveChartSecEquiv c x))
    (genericHyperplane_chart_identity c)
  simpa only [map_one, map_sum, map_mul, chartHyperplaneCoefficient, chartJacobian_eq] using he.symm

def chartCocycle (P : MvPolynomial (Fin 6) GenericField) {W : genericCurveScheme.Opens}
    (c : Fin 2) (h : W ≤ genericCurveOpen c) (i j : Fin 6) : deRhamSec curveToK W 3 :=
  MvPolynomial.aeval (restrictedCurveCoord c h) P •
    evaluatedEulerTwo GenericField (restrictedCurveCoord c h) i j

theorem chartCocycle_gradient (P : MvPolynomial (Fin 6) GenericField)
    {W : genericCurveScheme.Opens} (c : Fin 2) (h : W ≤ genericCurveOpen c) (i j k : Fin 6) :
    chartJacobian c h i • chartCocycle P c h j k -
      chartJacobian c h j • chartCocycle P c h i k +
      chartJacobian c h k • chartCocycle P c h i j = 0 := by
  have he : MvPolynomial.aeval (restrictedCurveCoord c h) QcrSymbols.genericF = 0 := by
    rw [restrictedCurveCoord_aeval, aeval_curveCoordSec_genericF, map_zero]
  have hg := hypersurface_evaluatedEulerTwo_gradient (restrictedCurveCoord c h)
    QcrSymbols.genericF genericF_homogeneous he i j k
  have hp := congrArg (MvPolynomial.aeval (restrictedCurveCoord c h) P • ·) hg
  simpa only [chartJacobian, chartCocycle, smul_add, smul_sub, smul_zero,
    smul_comm (MvPolynomial.aeval (restrictedCurveCoord c h) P)] using hp

def chartWeightedPrimitive (P : MvPolynomial (Fin 6) GenericField)
    {W : genericCurveScheme.Opens} (c : Fin 2) (h : W ≤ genericCurveOpen c) (i : Fin 6) :
    deRhamSec curveToK W 3 :=
  weightedCocyclePrimitive (chartHyperplaneCoefficient c c h) (chartCocycle P c h) i

def chartPrimitive (P : MvPolynomial (Fin 6) GenericField) {W : genericCurveScheme.Opens}
    (k : Fin 60) (hW : W ≤ curveJacobianCover.open_ k) (c : Fin 2)
    (hc : W ≤ genericCurveOpen c) : deRhamSec curveToK W 3 :=
  (↑((restrictedJacobian_isUnit k hW c hc).unit⁻¹) : Sec curveToK W) •
    chartWeightedPrimitive P c hc (curveCoverEquiv k).2.1.1

theorem chartPrimitive_clears (P : MvPolynomial (Fin 6) GenericField)
    {W : genericCurveScheme.Opens} (k : Fin 60) (hW : W ≤ curveJacobianCover.open_ k)
    (c : Fin 2) (hc : W ≤ genericCurveOpen c) :
    chartJacobian c hc (curveCoverEquiv k).2.1.1 • chartPrimitive P k hW c hc =
      chartWeightedPrimitive P c hc (curveCoverEquiv k).2.1.1 := by
  rw [chartPrimitive, smul_smul]
  exact (congrArg (· • chartWeightedPrimitive P c hc (curveCoverEquiv k).2.1.1)
    (restrictedJacobian_isUnit k hW c hc).unit.mul_inv).trans (one_smul _ _)

theorem restrictedCurveCoord_res {U V : genericCurveScheme.Opens} (hUV : U ≤ V)
    (c : Fin 2) (hV : V ≤ genericCurveOpen c) (i : Fin 6) :
    secRes curveToK hUV (restrictedCurveCoord c hV i) =
      restrictedCurveCoord c (hUV.trans hV) i :=
  secRes_comp_apply hUV hV _

theorem chartHyperplaneCoefficient_res {U V : genericCurveScheme.Opens} (hUV : U ≤ V)
    (c d : Fin 2) (hV : V ≤ genericCurveOpen c) (i : Fin 6) :
    secRes curveToK hUV (chartHyperplaneCoefficient c d hV i) =
      chartHyperplaneCoefficient c d (hUV.trans hV) i :=
  secRes_comp_apply hUV hV _

theorem chartJacobian_res {U V : genericCurveScheme.Opens} (hUV : U ≤ V)
    (c : Fin 2) (hV : V ≤ genericCurveOpen c) (i : Fin 6) :
    secRes curveToK hUV (chartJacobian c hV i) =
      chartJacobian c (hUV.trans hV) i := by
  simp only [chartJacobian_eq, secRes_comp_apply]

theorem chartCocycle_res (P : MvPolynomial (Fin 6) GenericField)
    {U V : genericCurveScheme.Opens} (hUV : U ≤ V) (c : Fin 2)
    (hV : V ≤ genericCurveOpen c) (i j : Fin 6) :
    deRhamSecRes curveToK hUV 3 (chartCocycle P c hV i j) =
      chartCocycle P c (hUV.trans hV) i j := by
  rw [chartCocycle, deRhamSecRes_smul, restrictedCurveCoord_aeval, secRes_comp_apply,
    ← restrictedCurveCoord_aeval]
  change _ • deRhamMap (secRes curveToK hUV) 3 _ = _
  rw [evaluatedEulerTwo_natural]
  simp only [restrictedCurveCoord_res, chartCocycle]

theorem chartWeightedPrimitive_res (P : MvPolynomial (Fin 6) GenericField)
    {U V : genericCurveScheme.Opens} (hUV : U ≤ V) (c : Fin 2)
    (hV : V ≤ genericCurveOpen c) (i : Fin 6) :
    deRhamSecRes curveToK hUV 3 (chartWeightedPrimitive P c hV i) =
      chartWeightedPrimitive P c (hUV.trans hV) i := by
  simp only [chartWeightedPrimitive, weightedCocyclePrimitive, map_sum,
    deRhamSecRes_smul, chartHyperplaneCoefficient_res, chartCocycle_res]

theorem chartPrimitive_res (P : MvPolynomial (Fin 6) GenericField)
    {U V : genericCurveScheme.Opens} (hUV : U ≤ V) (k : Fin 60)
    (hV : V ≤ curveJacobianCover.open_ k) (c : Fin 2) (hc : V ≤ genericCurveOpen c) :
    deRhamSecRes curveToK hUV 3 (chartPrimitive P k hV c hc) =
      chartPrimitive P k (hUV.trans hV) c (hUV.trans hc) := by
  apply unit_scalar_injective (restrictedJacobian_isUnit k (hUV.trans hV) c (hUV.trans hc))
  have he := congrArg (deRhamSecRes curveToK hUV 3) (chartPrimitive_clears P k hV c hc)
  rw [deRhamSecRes_smul, chartJacobian_res, chartWeightedPrimitive_res] at he
  exact he.trans (chartPrimitive_clears P k (hUV.trans hV) c (hUV.trans hc)).symm

private theorem difference_of_cleared_primitives {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {f g : R} (hf : IsUnit f) (hg : IsUnit g)
    {b₀ b₁ q₀ q₁ q γ : M} (hb₀ : f • b₀ = q₀) (hb₁ : g • b₁ = q₁)
    (hq : f • q₁ - g • q₀ = q) (hγ : (f * g) • γ = q) : b₁ - b₀ = γ := by
  apply unit_scalar_injective (hf.mul hg)
  change (f * g) • (b₁ - b₀) = (f * g) • γ
  rw [smul_sub, mul_smul, hb₁, mul_smul, smul_comm f g, hb₀, hq, hγ]

/-- The explicit chart primitives trivialize the frozen Griffiths cocycle. -/
theorem chartPrimitive_difference (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) (α : Fin 2 → Fin 60) {W : genericCurveScheme.Opens}
    (hW : W ≤ opensInter curveJacobianCover.open_ α) (c : Fin 2)
    (hc : W ≤ genericCurveOpen c) :
    chartPrimitive P (α 1) (hW.trans (opensInter_le _ α 1)) c hc -
        chartPrimitive P (α 0) (hW.trans (opensInter_le _ α 0)) c hc =
      deRhamSecRes curveToK hW 3 (pullbackGammaOf P α) := by
  let i := (curveCoverEquiv (α 0)).2.1.1
  let j := (curveCoverEquiv (α 1)).2.1.1
  have hw := weightedCocyclePrimitive_clears (chartJacobian c hc)
    (chartHyperplaneCoefficient c c hc) (chartCocycle P c hc)
    (chartCocycle_gradient P c hc) i j
  rw [chartHyperplane_identity, one_smul] at hw
  exact difference_of_cleared_primitives
    (restrictedJacobian_isUnit (α 0) (hW.trans (opensInter_le _ α 0)) c hc)
    (restrictedJacobian_isUnit (α 1) (hW.trans (opensInter_le _ α 1)) c hc)
    (chartPrimitive_clears P (α 0) (hW.trans (opensInter_le _ α 0)) c hc)
    (chartPrimitive_clears P (α 1) (hW.trans (opensInter_le _ α 1)) c hc)
    hw (pullbackGammaOf_clears_on_chart P hP α hW c hc)

def chartPrimitiveCochain (P : MvPolynomial (Fin 6) GenericField) (c : Fin 2) :
    cechObj curveToK (fun k : Fin 60 ↦ curveJacobianCover.open_ k ⊓ genericCurveOpen c) 3 0 :=
  fun α ↦ chartPrimitive P (α 0) ((opensInter_le _ α 0).trans inf_le_left) c
    ((opensInter_le _ α 0).trans inf_le_right)

theorem chartPrimitiveCochain_diff (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) (c : Fin 2) :
    cechDiff curveToK (fun k : Fin 60 ↦ curveJacobianCover.open_ k ⊓ genericCurveOpen c) 3 0
      (chartPrimitiveCochain P c) =
      cechRes curveToK (fun _ : Fin 60 ↦ inf_le_left) 3 1 (pullbackGammaOf P) := by
  funext α
  let V : Fin 60 → genericCurveScheme.Opens := fun k ↦
    curveJacobianCover.open_ k ⊓ genericCurveOpen c
  change (∑ k : Fin 2, (-1 : ℤ) ^ k.val • deRhamSecRes curveToK
    (opensInter_le_face V α k) 3 (chartPrimitiveCochain P c (α ∘ k.succAbove))) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
    neg_smul, chartPrimitiveCochain, Function.comp_apply,
    Fin.succAbove_zero, Fin.succ_zero_eq_one]
  simp only [chartPrimitive_res]
  erw [chartPrimitive_res]
  simp only [Fin.succAbove_ne_zero_zero (by decide : (1 : Fin 2) ≠ 0), ← sub_eq_add_neg]
  change chartPrimitive P (α 1) _ c _ - chartPrimitive P (α 0) _ c _ = _
  exact chartPrimitive_difference P hP α (iInf_mono fun _ ↦ inf_le_left) c
    ((opensInter_le V α 0).trans inf_le_right)

def curveOverlapInverseUnit : curveOverlapRingˣ where
  val := curveOverlapInverse 0
  inv := curveOverlapLocalizationMap 0 (curveAffineOtherCoordinate 0)
  val_inv := (mul_comm (curveOverlapInverse 0) _).trans (curveOverlapInverse_mul 0)
  inv_val := curveOverlapInverse_mul 0

def overlapChangeUnit {W : genericCurveScheme.Opens} (h : W ≤ curveOpen0 ⊓ curveOpen1) :
    (Sec curveToK W)ˣ :=
  Units.map (secRes curveToK h).toMonoidHom
    (Units.map curveOverlapSecEquiv.toMonoidHom curveOverlapInverseUnit)

theorem overlapPolynomial_rescale (P : MvPolynomial (Fin 6) PfaffianField)
    {d : ℕ} (hP : P.IsHomogeneous d) {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) :
    secRes curveToK (h.trans inf_le_right) (curveChartSecEquiv 1 (curveAffineQuotient 1 P)) =
      (overlapChangeUnit h : Sec curveToK W) ^ d *
        secRes curveToK (h.trans inf_le_left) (curveChartSecEquiv 0 (curveAffineQuotient 0 P)) := by
  have he : curveOverlapChart1Map (curveAffineQuotient 1 P) =
      (curveOverlapInverseUnit : curveOverlapRing) ^ d * curveOverlapMap0 (curveAffineQuotient 0 P) := by
    change curveOverlapTransition 0 (curveOverlapLocalizationMap 1 (curveAffineQuotient 1 P)) =
      curveOverlapInverse 0 ^ d * curveOverlapPolynomialMap 0 P
    exact (curveOverlapTransition_base 0 (curveAffineQuotient 1 P)).trans
      ((curveOverlapChartMap_quotient 0 P).trans (curveOverlapScale_homogeneous 0 P d hP))
  rw [← secRes_comp_apply h inf_le_right, ← secRes_comp_apply h inf_le_left,
    curveOverlapSecEquiv_res1, curveOverlapSecEquiv_res0, he, map_mul, map_pow, map_mul, map_pow]
  rfl

theorem chartHyperplaneCoefficient_rescale {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) (c : Fin 2) (i : Fin 6) :
    chartHyperplaneCoefficient 1 c (h.trans inf_le_right) i =
      (overlapChangeUnit h : Sec curveToK W) ^ 20 *
        chartHyperplaneCoefficient 0 c (h.trans inf_le_left) i :=
  overlapPolynomial_rescale _ (genericHyperplanePolynomial_homogeneous c i) h

theorem overlapCoordinate_rescale {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) (i : Fin 6) :
    restrictedCurveCoord 1 (h.trans inf_le_right) i =
      (overlapChangeUnit h : Sec curveToK W) *
        restrictedCurveCoord 0 (h.trans inf_le_left) i := by
  simpa only [pow_one, restrictedCurveCoord, curveCoordSec, curveCoord] using
    overlapPolynomial_rescale (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X PfaffianField i) h

theorem chartJacobian_rescale {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) (i : Fin 6) :
    chartJacobian 1 (h.trans inf_le_right) i =
      (overlapChangeUnit h : Sec curveToK W) ^ 5 *
        chartJacobian 0 (h.trans inf_le_left) i := by
  simp only [chartJacobian, funext (overlapCoordinate_rescale h)]
  exact aeval_rescale _ genericF_homogeneous.pderiv _ _

theorem chartCocycle_rescale (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) (i j : Fin 6) :
    chartCocycle P 1 (h.trans inf_le_right) i j =
      (overlapChangeUnit h : Sec curveToK W) ^ 10 •
        chartCocycle P 0 (h.trans inf_le_left) i j := by
  have he : evaluatedEulerTwo GenericField
      (fun k ↦ (overlapChangeUnit h : Sec curveToK W) * restrictedCurveCoord 0 (h.trans inf_le_left) k)
      i j = (overlapChangeUnit h : Sec curveToK W) ^ 4 •
        evaluatedEulerTwo GenericField (restrictedCurveCoord 0 (h.trans inf_le_left)) i j :=
    evaluatedEulerTwo_rescale _ _ i j
  simp only [chartCocycle, funext (overlapCoordinate_rescale h), aeval_rescale P hP, he, smul_smul]
  congr 1
  ring

theorem chartWeightedPrimitive_rescale (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) (i : Fin 6) :
    chartWeightedPrimitive P 1 (h.trans inf_le_right) i =
      (overlapChangeUnit h : Sec curveToK W) ^ 30 •
        weightedCocyclePrimitive (chartHyperplaneCoefficient 0 1 (h.trans inf_le_left))
          (chartCocycle P 0 (h.trans inf_le_left)) i := by
  simp only [chartWeightedPrimitive, weightedCocyclePrimitive,
    chartHyperplaneCoefficient_rescale h, chartCocycle_rescale P hP h, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

theorem chartPrimitive_other_clears (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) {W : genericCurveScheme.Opens} (k : Fin 60)
    (hW : W ≤ curveJacobianCover.open_ k) (h : W ≤ curveOpen0 ⊓ curveOpen1) :
    chartJacobian 0 (h.trans inf_le_left) (curveCoverEquiv k).2.1.1 •
        chartPrimitive P k hW 1 (h.trans inf_le_right) =
      (overlapChangeUnit h : Sec curveToK W) ^ 25 •
        weightedCocyclePrimitive (chartHyperplaneCoefficient 0 1 (h.trans inf_le_left))
          (chartCocycle P 0 (h.trans inf_le_left)) (curveCoverEquiv k).2.1.1 := by
  have he := chartPrimitive_clears P k hW 1 (h.trans inf_le_right)
  rw [chartJacobian_rescale h, chartWeightedPrimitive_rescale P hP h] at he
  apply unit_scalar_injective ((overlapChangeUnit h).isUnit.pow 5)
  change _ ^ 5 • (_ • _) = _ ^ 5 • (_ ^ 25 • _)
  rw [← mul_smul, ← mul_smul, ← pow_add]
  exact he

theorem otherHyperplane_normalization {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) :
    (overlapChangeUnit h : Sec curveToK W) ^ 25 *
        (∑ i, chartHyperplaneCoefficient 0 1 (h.trans inf_le_left) i *
          chartJacobian 0 (h.trans inf_le_left) i) = 1 := by
  have he := chartHyperplane_identity 1 (h.trans inf_le_right)
  rw [← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [chartHyperplaneCoefficient_rescale h, chartJacobian_rescale h]
  ring

/-- The weighted hyperplane overlap on the actual generic curve. -/
def chartOverlap (P : MvPolynomial (Fin 6) GenericField) {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) : deRhamSec curveToK W 3 :=
  (overlapChangeUnit h : Sec curveToK W) ^ 25 •
    weightedCocycleOverlap (chartHyperplaneCoefficient 0 0 (h.trans inf_le_left))
      (chartHyperplaneCoefficient 0 1 (h.trans inf_le_left))
      (chartCocycle P 0 (h.trans inf_le_left))

theorem overlapChangeUnit_res {U V : genericCurveScheme.Opens} (hUV : U ≤ V)
    (hV : V ≤ curveOpen0 ⊓ curveOpen1) :
    secRes curveToK hUV (overlapChangeUnit hV : Sec curveToK V) =
      (overlapChangeUnit (hUV.trans hV) : Sec curveToK U) :=
  secRes_comp_apply hUV hV _

theorem chartOverlap_res (P : MvPolynomial (Fin 6) GenericField)
    {U V : genericCurveScheme.Opens} (hUV : U ≤ V) (hV : V ≤ curveOpen0 ⊓ curveOpen1) :
    deRhamSecRes curveToK hUV 3 (chartOverlap P hV) = chartOverlap P (hUV.trans hV) := by
  simp only [chartOverlap, deRhamSecRes_smul, map_pow, overlapChangeUnit_res,
    weightedCocycleOverlap, map_sum, map_mul, chartHyperplaneCoefficient_res, chartCocycle_res]

theorem chartOverlap_difference (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) {W : genericCurveScheme.Opens} (k : Fin 60)
    (hW : W ≤ curveJacobianCover.open_ k) (h : W ≤ curveOpen0 ⊓ curveOpen1) :
    chartOverlap P h = chartPrimitive P k hW 0 (h.trans inf_le_left) -
      chartPrimitive P k hW 1 (h.trans inf_le_right) := by
  have he := weightedCocycleOverlap_clears (chartJacobian 0 (h.trans inf_le_left))
    (chartHyperplaneCoefficient 0 0 (h.trans inf_le_left))
    (chartHyperplaneCoefficient 0 1 (h.trans inf_le_left))
    (chartCocycle P 0 (h.trans inf_le_left)) (chartCocycle_gradient P 0 (h.trans inf_le_left))
    (curveCoverEquiv k).2.1.1
  rw [chartHyperplane_identity, one_smul] at he
  apply unit_scalar_injective (restrictedJacobian_isUnit k hW 0 (h.trans inf_le_left))
  change chartJacobian 0 (h.trans inf_le_left) (curveCoverEquiv k).2.1.1 • chartOverlap P h =
    chartJacobian 0 (h.trans inf_le_left) (curveCoverEquiv k).2.1.1 • (_ - _)
  rw [smul_sub, chartPrimitive_clears, chartPrimitive_other_clears P hP k hW h,
    chartOverlap, smul_comm, he, smul_sub, smul_smul, otherHyperplane_normalization, one_smul]
  rfl

/-- A two-chart lift of the actual pulled-back Griffiths cochain, with explicit overlap form. -/
def pullbackGammaOfTwoOpenLift (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) :
    TwoOpenLift curveToK curveOpen0 curveOpen1 curveJacobianCover.open_ 3 (pullbackGammaOf P) where
  b₀ := chartPrimitiveCochain P 0
  binf := chartPrimitiveCochain P 1
  θ₀inf := chartOverlap P le_rfl
  hb₀ := chartPrimitiveCochain_diff P hP 0
  hbinf := chartPrimitiveCochain_diff P hP 1
  hθ := by
    funext α
    change deRhamSecRes curveToK _ 3 (chartOverlap P le_rfl) =
      deRhamSecRes curveToK _ 3 (chartPrimitive P (α 0) _ 0 _) -
        deRhamSecRes curveToK _ 3 (chartPrimitive P (α 0) _ 1 _)
    rw [chartOverlap_res]
    erw [chartPrimitive_res, chartPrimitive_res]
    exact chartOverlap_difference P hP (α 0)
      ((opensInter_le _ α 0).trans inf_le_left)
      ((opensInter_le _ α 0).trans inf_le_right)

def pullbackGammaTwoOpenLift (a : Fin 33) :
    TwoOpenLift curveToK curveOpen0 curveOpen1 curveJacobianCover.open_ 3 (pullbackGamma a) :=
  pullbackGammaOfTwoOpenLift (orbitPoly GenericField (B6 a))
    (numeratorSector_homogeneous _ (frameNumerator_sector a))

/-- The explicit weighted overlap computes the frozen concrete trace, with its fixed sign. -/
theorem concreteTraceForm_eq_chartOverlap (a : Fin 33) :
    concreteTraceForm a =
      concreteCurveResidue.residue (chartOverlap (orbitPoly GenericField (B6 a)) le_rfl) :=
  concreteCurveResidue.mapH_mkH curveOpen0_isAffine curveOpen1_isAffine curveJacobianCover
    (pullbackGamma a) (pullbackGamma_closed a) (pullbackGammaTwoOpenLift a)

/-- The same overlap written in the chart used by the integral specialization engine. -/
theorem chartOverlap_eq_chart1 (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) :
    chartOverlap P h =
      (↑(overlapChangeUnit h)⁻¹ : Sec curveToK W) ^ 25 •
        weightedCocycleOverlap (chartHyperplaneCoefficient 1 0 (h.trans inf_le_right))
          (chartHyperplaneCoefficient 1 1 (h.trans inf_le_right))
          (chartCocycle P 1 (h.trans inf_le_right)) := by
  have he : weightedCocycleOverlap (chartHyperplaneCoefficient 1 0 (h.trans inf_le_right))
      (chartHyperplaneCoefficient 1 1 (h.trans inf_le_right))
      (chartCocycle P 1 (h.trans inf_le_right)) =
      (overlapChangeUnit h : Sec curveToK W) ^ 50 •
        weightedCocycleOverlap (chartHyperplaneCoefficient 0 0 (h.trans inf_le_left))
          (chartHyperplaneCoefficient 0 1 (h.trans inf_le_left))
          (chartCocycle P 0 (h.trans inf_le_left)) := by
    simp only [weightedCocycleOverlap, chartHyperplaneCoefficient_rescale h,
      chartCocycle_rescale P hP h, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have hu : (↑(overlapChangeUnit h)⁻¹ : Sec curveToK W) ^ 25 *
      (overlapChangeUnit h : Sec curveToK W) ^ 50 = (overlapChangeUnit h : Sec curveToK W) ^ 25 := by
    calc
      _ = ((↑(overlapChangeUnit h)⁻¹ : Sec curveToK W) ^ 25 *
          (overlapChangeUnit h : Sec curveToK W) ^ 25) *
          (overlapChangeUnit h : Sec curveToK W) ^ 25 := by ring
      _ = _ := by rw [← mul_pow, (overlapChangeUnit h).inv_mul, one_pow, one_mul]
  rw [he, smul_smul, hu]
  rfl

theorem concreteTraceCoeff_eq_chartOverlap (a : Fin 33) :
    concreteTraceCoeff a = pfaffianTopCoord
      (concreteCurveResidue.residue (chartOverlap (orbitPoly GenericField (B6 a)) le_rfl)) :=
  congrArg pfaffianTopCoord (concreteTraceForm_eq_chartOverlap a)

section DifferentialBaseProjection

variable (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

def differentialBaseProjection (n : ℕ) : deRhamModule R A n →ₗ[A] deRhamModule S A n :=
  exteriorPower.map n (KaehlerDifferential.map R S A A)

theorem differentialBaseProjection_iota (n : ℕ) (x : Fin n → A) :
    differentialBaseProjection R S A n
        (exteriorPower.ιMulti A n (fun j ↦ KaehlerDifferential.D R A (x j))) =
      exteriorPower.ιMulti A n (fun j ↦ KaehlerDifferential.D S A (x j)) := by
  simp only [differentialBaseProjection, exteriorPower.map_apply_ιMulti,
    Function.comp_def, KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]

/-- Changing the constant ring preserves the contracted Euler form. -/
theorem differentialBaseProjection_euler (z : Fin 6 → A) (i j : Fin 6) :
    differentialBaseProjection R S A 3 (evaluatedEulerTwo R z i j) =
      evaluatedEulerTwo S z i j := by
  have hc : (KaehlerDifferential.map R S A A).comp (coordinateDifferentialMap R z) =
      coordinateDifferentialMap S z := by
    apply (Pi.basisFun A (Fin 6)).ext
    intro k
    simp only [LinearMap.comp_apply, coordinateDifferentialMap, Module.Basis.constr_basis,
      KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
  rw [differentialBaseProjection, evaluatedEulerTwo, ← LinearMap.comp_apply,
    ← exteriorPower.map_comp, hc]
  rfl

end DifferentialBaseProjection

/-- The relative integral overlap keeps the same spatial Euler expression. -/
theorem integralGriffithsRatio_relative_formula (a : Fin 33) :
    integralGriffithsRatio a • integralRelativeTopForm =
      ((↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) ^ 25 *
        integralCurveMap (localCurveMap (orbitPoly SeedLocalRing (B6 a)))) •
      ∑ i : Fin 6, ∑ j : Fin 6,
        (integralCurveMap (localHyperplaneLift0 i).val *
          integralCurveMap (localHyperplaneLift1 j).val) •
        evaluatedEulerTwo SeedCoefficientRing integralSpatialCoordinate i j := by
  rw [integralGriffithsRatio_spec]
  change differentialBaseProjection ℤ SeedCoefficientRing IntegralRationalCurve 3
    (integralGriffithsOverlap a) = _
  simp only [integralGriffithsOverlap, map_smul, map_sum, differentialBaseProjection_euler]

def integralToGeneric : IntegralRationalCurve →+* GenericProjectionFiber :=
  seedRationalCurveToGenericFiber.toRingHom

theorem integralToGeneric_curveMap (a : LocalCurve) :
    integralToGeneric (integralCurveMap a) = genericChart1Map (localCurveToGenericChart 1 a) := by
  have he : integralToGeneric (integralCurveMap a) =
      localAffineToGenericFiber (Ideal.Quotient.mk _ a) := by
    change (1 : SeedRationalRing) • localAffineToGenericFiber (Ideal.Quotient.mk _ a) = _
    exact one_smul _ _
  rw [he]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change genericChart1Map (localAffineToGeneric (Ideal.Quotient.mk _ (localCurveMap p))) = _
  rw [localAffineToGeneric_mk]
  rfl

theorem integralToGeneric_hyperplane (c : Fin 2) (i : Fin 6) :
    integralToGeneric (integralCurveMap (localHyperplaneLift c i).val) =
      genericChart1Map (curveAffineQuotient 1 (genericHyperplanePolynomial c i)) := by
  rw [integralToGeneric_curveMap, genericHyperplanePolynomial_quotient]

theorem integralToGeneric_coordinate (i : Fin 6) :
    integralToGeneric (integralSpatialCoordinate i) = genericChart1Map (curveCoord 1 i) := by
  rw [integralSpatialCoordinate, integralToGeneric_curveMap, localCurveToGenericChart_mk,
    MvPolynomial.map_X]
  rfl

theorem integralToGeneric_projection :
    integralToGeneric (integralProjectionUnit : IntegralRationalCurve) =
      algebraMap GenericFunctionField GenericProjectionFiber
        (algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X) := by
  rw [integralProjectionUnit_val, ← integralCurveMap_ell0, integralToGeneric_curveMap]
  change genericChart1Map (localCurveToGenericChart 1 (localProjectionForm 0)) = _
  rw [localProjectionForm_toGeneric]
  exact genericChart1Map_coordinate

theorem integerPhi_map (R : Type*) [CommRing R] (i : Fin 40) :
    MvPolynomial.map (Int.castRingHom R) (Phi ℤ i) = Phi R i := by
  have hs (j : Fin 40) : MvPolynomial.map (Int.castRingHom R) (seedCoordinate ℤ j) =
      seedCoordinate R j := by
    simpa only [seedCoordinate, MvPolynomial.map_X] using
      (map_phiCoords (MvPolynomial.map (Int.castRingHom R))
        (MvPolynomial.X : Fin 42 → MvPolynomial (Fin 42) ℤ) j).symm
  simp only [Phi, map_orbitCoordinates, hs]

def coefficientToGeneric : SeedCoefficientRing →+* GenericField :=
  (algebraMap ParamPoly GenericField).comp (MvPolynomial.map (Int.castRingHom ℂ))

theorem seedCoefficient_localMap (p : SeedCoefficientRing) :
    algebraMap SeedCoefficientRing SeedLocalRing p =
      algebraMap SeedBase SeedLocalRing (PhiAlgHom ℤ p) := by
  change algebraMap (SpreadU ℤ) SeedLocalRing
    (algebraMap SeedBase (SpreadU ℤ) (PhiAlgHom ℤ p)) = _
  exact (IsScalarTower.algebraMap_apply SeedBase (SpreadU ℤ) SeedLocalRing _).symm

theorem seedLocalToField_coefficient (p : SeedCoefficientRing) :
    seedLocalToField (algebraMap SeedCoefficientRing SeedLocalRing p) =
      genericToPfaffian (coefficientToGeneric p) := by
  have he : seedLocalToField.comp (algebraMap SeedCoefficientRing SeedLocalRing) =
      genericToPfaffian.comp coefficientToGeneric := by
    apply MvPolynomial.ringHom_ext
    · intro z
      have hc : MvPolynomial.C z = (z : SeedCoefficientRing) := map_intCast MvPolynomial.C z
      simp only [hc, map_intCast]
    · intro i
      change seedLocalToField (algebraMap SeedCoefficientRing SeedLocalRing (MvPolynomial.X i)) =
        genericToPfaffian (algebraMap ParamPoly GenericField
          (MvPolynomial.map (Int.castRingHom ℂ) (MvPolynomial.X i)))
      rw [seedCoefficient_localMap, seedLocalToField_algebraMap, genericToPfaffian_algebraMap,
        MvPolynomial.map_X]
      simp only [seedBaseToField, RingHom.comp_apply, PhiAlgHom, MvPolynomial.aeval_X, integerPhi_map]
  exact RingHom.congr_fun he p

private theorem deRhamMap_ιMulti {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (p : ℕ)
    (v : Fin p → KaehlerDifferential K A) :
    deRhamMap f p (exteriorPower.ιMulti A p v) =
      exteriorPower.ιMulti B p (fun i ↦ kaehlerMap f (v i)) := by
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ιMulti A p v) =
    ExteriorAlgebra.ιMulti B p (fun i ↦ kaehlerMap f (v i))
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 1

section DifferentialMapOver

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

def differentialMapOver (f : A →ₐ[R] B) (n : ℕ) :
    deRhamModule R A n →ₗ[R] deRhamModule S B n :=
  ((differentialBaseProjection R S B n).restrictScalars R).comp (deRhamMap f n)

theorem differentialMapOver_smul (f : A →ₐ[R] B) (n : ℕ) (a : A) (ω : deRhamModule R A n) :
    differentialMapOver (S := S) f n (a • ω) = f a • differentialMapOver (S := S) f n ω := by
  simp only [differentialMapOver, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    deRhamMap_smul, map_smul]

theorem differentialMapOver_euler (f : A →ₐ[R] B) (z : Fin 6 → A) (i j : Fin 6) :
    differentialMapOver (S := S) f 3 (evaluatedEulerTwo R z i j) =
      evaluatedEulerTwo S (fun k ↦ f (z k)) i j := by
  simp only [differentialMapOver, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    evaluatedEulerTwo_natural, differentialBaseProjection_euler]

theorem differentialMapOver_iota (f : A →ₐ[R] B) (n : ℕ) (x : Fin n → A) :
    differentialMapOver (S := S) f n
        (exteriorPower.ιMulti A n (fun j ↦ KaehlerDifferential.D R A (x j))) =
      exteriorPower.ιMulti B n (fun j ↦ KaehlerDifferential.D S B (f (x j))) := by
  simp only [differentialMapOver, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    deRhamMap_ιMulti, kaehlerMap_D, differentialBaseProjection_iota]

end DifferentialMapOver

instance coefficientGenericAlgebra : Algebra SeedCoefficientRing GenericField :=
  coefficientToGeneric.toAlgebra

instance genericFunctionFieldAlgebra : Algebra GenericField GenericFunctionField :=
  inferInstanceAs (Algebra GenericField (RatFunc PfaffianField))

instance genericFiberFieldAlgebra : Algebra GenericField GenericProjectionFiber :=
  ((algebraMap GenericFunctionField GenericProjectionFiber).comp
    (algebraMap GenericField GenericFunctionField)).toAlgebra

instance genericFiberFieldTower : IsScalarTower GenericField GenericFunctionField GenericProjectionFiber :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance coefficientGenericFiberAlgebra : Algebra SeedCoefficientRing GenericProjectionFiber :=
  ((algebraMap GenericField GenericProjectionFiber).comp coefficientToGeneric).toAlgebra

instance coefficientGenericFiberTower :
    IsScalarTower SeedCoefficientRing GenericField GenericProjectionFiber :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem integralToGeneric_local (c : SeedLocalRing) :
    integralToGeneric (algebraMap SeedLocalRing IntegralRationalCurve c) =
      algebraMap GenericFunctionField GenericProjectionFiber
        (algebraMap (Polynomial PfaffianField) GenericFunctionField (Polynomial.C (seedLocalToField c))) := by
  have he : integralToGeneric (algebraMap SeedLocalRing IntegralRationalCurve c) =
      algebraMap SeedRationalRing GenericProjectionFiber (algebraMap SeedLocalRing SeedRationalRing c) :=
    seedRationalCurveToGenericFiber.commutes (algebraMap SeedLocalRing SeedRationalRing c)
  rw [he]
  change algebraMap GenericFunctionField GenericProjectionFiber
    (seedRationalToGeneric (algebraMap (Polynomial SeedLocalRing) SeedRationalRing (Polynomial.C c))) = _
  rw [seedRationalToGeneric_algebraMap]
  change algebraMap GenericFunctionField GenericProjectionFiber
    (algebraMap (Polynomial PfaffianField) GenericFunctionField
      (Polynomial.map seedLocalToField (Polynomial.C c))) = _
  rw [Polynomial.map_C]

def integralToGenericCoefficientHom : IntegralRationalCurve →ₐ[SeedCoefficientRing] GenericProjectionFiber where
  __ := integralToGeneric
  commutes' p := by
    change integralToGeneric (algebraMap SeedCoefficientRing IntegralRationalCurve p) = _
    rw [IsScalarTower.algebraMap_apply SeedCoefficientRing SeedLocalRing IntegralRationalCurve,
      integralToGeneric_local, seedLocalToField_coefficient]
    rfl

def genericFreeCoordinate : Fin 3 → GenericFunctionField :=
  ![algebraMap (Polynomial PfaffianField) GenericFunctionField (Polynomial.C (genericParameters 40)),
    algebraMap (Polynomial PfaffianField) GenericFunctionField (Polynomial.C (genericParameters 41)),
    algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X]

theorem integralToGeneric_freeCoordinate (i : Fin 3) :
    integralToGeneric (integralFreeCoordinate i) =
      algebraMap GenericFunctionField GenericProjectionFiber (genericFreeCoordinate i) := by
  fin_cases i
  · change integralToGeneric (algebraMap SeedLocalRing IntegralRationalCurve (localParameters 40)) = _
    rw [integralToGeneric_local, localParameters_toField]
    rfl
  · change integralToGeneric (algebraMap SeedLocalRing IntegralRationalCurve (localParameters 41)) = _
    rw [integralToGeneric_local, localParameters_toField]
    rfl
  · change integralToGeneric (algebraMap (Polynomial SeedLocalRing) IntegralRationalCurve Polynomial.X) = _
    rw [← integralProjectionUnit_val]
    exact integralToGeneric_projection

def genericFiberTopForm : deRhamModule GenericField GenericProjectionFiber 3 :=
  deRhamMap (IsScalarTower.toAlgHom GenericField GenericFunctionField GenericProjectionFiber) 3
    (show deRhamModule GenericField GenericFunctionField 3 from ratFuncTopForm)

theorem genericFiberTopForm_eq_iota :
    genericFiberTopForm = exteriorPower.ιMulti GenericProjectionFiber 3
      (fun i ↦ KaehlerDifferential.D GenericField GenericProjectionFiber
        (algebraMap GenericFunctionField GenericProjectionFiber (genericFreeCoordinate i))) := by
  have he : (show deRhamModule GenericField GenericFunctionField 3 from ratFuncTopForm) =
      exteriorPower.ιMulti GenericFunctionField 3
        (fun i ↦ KaehlerDifferential.D GenericField GenericFunctionField (genericFreeCoordinate i)) := by
    rw [ratFuncTopForm_eq_iota]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [genericFiberTopForm, he, deRhamMap_ιMulti]
  simp only [kaehlerMap_D]
  rfl

theorem integralRelativeTopForm_toGeneric :
    differentialMapOver (S := GenericField) integralToGenericCoefficientHom 3 integralRelativeTopForm =
      genericFiberTopForm := by
  rw [integralRelativeTopForm_eq_iota]
  change differentialMapOver (S := GenericField) integralToGenericCoefficientHom 3
    (exteriorPower.ιMulti IntegralRationalCurve 3
      (fun j ↦ KaehlerDifferential.D SeedCoefficientRing IntegralRationalCurve (integralFreeCoordinate j))) = _
  rw [differentialMapOver_iota, genericFiberTopForm_eq_iota]
  congr 1
  funext i
  exact congrArg (KaehlerDifferential.D GenericField GenericProjectionFiber)
    (integralToGeneric_freeCoordinate i)

/-- The integral coordinate specializes to the actual generic differential coordinate. -/
theorem integralGriffithsRatio_generic_formula (a : Fin 33) :
    integralToGeneric (integralGriffithsRatio a) • genericFiberTopForm =
      (integralToGeneric (↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) ^ 25 *
        integralToGeneric (integralCurveMap (localCurveMap (orbitPoly SeedLocalRing (B6 a))))) •
      ∑ i : Fin 6, ∑ j : Fin 6,
        (genericChart1Map (curveAffineQuotient 1 (genericHyperplanePolynomial 0 i)) *
          genericChart1Map (curveAffineQuotient 1 (genericHyperplanePolynomial 1 j))) •
        evaluatedEulerTwo GenericField (fun k ↦ genericChart1Map (curveCoord 1 k)) i j := by
  have he := congrArg (differentialMapOver (S := GenericField) integralToGenericCoefficientHom 3)
    (integralGriffithsRatio_relative_formula a)
  simp only [differentialMapOver_smul, integralRelativeTopForm_toGeneric, map_mul, map_pow, map_sum,
    differentialMapOver_euler] at he
  change integralToGeneric _ • genericFiberTopForm =
    (integralToGeneric _ ^ 25 * integralToGeneric _) •
      ∑ i, ∑ j, (integralToGeneric (integralCurveMap (localHyperplaneLift 0 i).val) *
        integralToGeneric (integralCurveMap (localHyperplaneLift 1 j).val)) •
        evaluatedEulerTwo GenericField (fun k ↦ integralToGeneric (integralSpatialCoordinate k)) i j at he
  simpa only [integralToGeneric_hyperplane, integralToGeneric_coordinate] using he

attribute [local instance] curveOverlapAlgK

def genericOverlapHom : curveOverlapRing →ₐ[GenericField] GenericProjectionFiber where
  toRingHom := genericOverlap0Map
  commutes' k := genericChart0Map_constant (genericToPfaffian k)

def genericOverlapSecHom : Sec curveToK (curveOpen0 ⊓ curveOpen1) →ₐ[GenericField]
    GenericProjectionFiber :=
  genericOverlapHom.comp curveOverlapSecEquiv.symm.toAlgHom

theorem genericOverlapSecHom_chart1 (a : curveAffineRing1) :
    genericOverlapSecHom (secRes curveToK inf_le_right (curveChartSecEquiv 1 a)) =
      genericChart1Map a := by
  change genericOverlap0Map (curveOverlapSecEquiv.symm (secRes curveToK inf_le_right
    (curveChartSecEquiv 1 a))) = _
  rw [curveOverlapSecEquiv_res1, AlgEquiv.symm_apply_apply]
  change genericOverlap1Map (curveOverlapEquiv (curveOverlapEquiv.symm (curveOverlapMap1 a))) = _
  rw [AlgEquiv.apply_symm_apply, genericOverlap1Map_base]

theorem genericOverlapSecHom_coordinate (i : Fin 6) :
    genericOverlapSecHom (restrictedCurveCoord 1
      (inf_le_right : curveOpen0 ⊓ curveOpen1 ≤ curveOpen1) i) =
      genericChart1Map (curveCoord 1 i) :=
  genericOverlapSecHom_chart1 _

theorem genericOverlapSecHom_hyperplane (c : Fin 2) (i : Fin 6) :
    genericOverlapSecHom (chartHyperplaneCoefficient 1 c
      (inf_le_right : curveOpen0 ⊓ curveOpen1 ≤ curveOpen1) i) =
      genericChart1Map (curveAffineQuotient 1 (genericHyperplanePolynomial c i)) :=
  genericOverlapSecHom_chart1 _

theorem genericOverlapSecHom_projection :
    genericOverlapSecHom (overlapChangeUnit (le_rfl : curveOpen0 ⊓ curveOpen1 ≤ _) :
      Sec curveToK (curveOpen0 ⊓ curveOpen1)) =
      integralToGeneric (integralProjectionUnit : IntegralRationalCurve) := by
  have hu : secRes curveToK inf_le_right (curveChartSecEquiv 1 curveAffineCoordinate1) =
      (overlapChangeUnit (le_rfl : curveOpen0 ⊓ curveOpen1 ≤ _) :
        Sec curveToK (curveOpen0 ⊓ curveOpen1)) := by
    rw [curveOverlapSecEquiv_res1]
    change curveOverlapSecEquiv (curveOverlapChart1Map curveAffineCoordinate1) =
      secRes curveToK le_rfl (curveOverlapSecEquiv (curveOverlapInverse 0))
    rw [secRes_id]
    apply congrArg curveOverlapSecEquiv
    exact (curveOverlapTransition_base 0 curveAffineCoordinate1).trans
      (curveOverlapChartMap_coordinate 0)
  rw [← hu, genericOverlapSecHom_chart1, integralToGeneric_projection]
  exact genericChart1Map_coordinate

theorem genericOverlapSecHom_projection_inv :
    genericOverlapSecHom (↑(overlapChangeUnit (le_rfl : curveOpen0 ⊓ curveOpen1 ≤ _))⁻¹ :
      Sec curveToK (curveOpen0 ⊓ curveOpen1)) =
      integralToGeneric (↑integralProjectionUnit⁻¹ : IntegralRationalCurve) := by
  have he : Units.map genericOverlapSecHom.toMonoidHom
      (overlapChangeUnit (le_rfl : curveOpen0 ⊓ curveOpen1 ≤ _)) =
      Units.map integralToGeneric.toMonoidHom integralProjectionUnit :=
    Units.ext genericOverlapSecHom_projection
  exact congrArg (fun u : GenericProjectionFiberˣ ↦ (u⁻¹ : GenericProjectionFiberˣ).val) he

theorem integralToGeneric_numerator (a : Fin 33) :
    integralToGeneric (integralCurveMap (localCurveMap (orbitPoly SeedLocalRing (B6 a)))) =
      genericChart1Map (curveAffineQuotient 1 (orbitPoly PfaffianField (B6 a))) := by
  rw [integralToGeneric_curveMap, localCurveToGenericChart_mk, orbitPoly_map]

theorem genericOverlapSecHom_cocycle (a : Fin 33) (i j : Fin 6) :
    deRhamMap genericOverlapSecHom 3 (chartCocycle (orbitPoly GenericField (B6 a)) 1
      (inf_le_right : curveOpen0 ⊓ curveOpen1 ≤ curveOpen1) i j) =
      genericChart1Map (curveAffineQuotient 1 (orbitPoly PfaffianField (B6 a))) •
        evaluatedEulerTwo GenericField (fun k ↦ genericChart1Map (curveCoord 1 k)) i j := by
  rw [chartCocycle, deRhamMap_smul, restrictedCurveCoord_aeval, aeval_curveCoordSec_eq,
    genericOverlapSecHom_chart1, orbitPoly_map, evaluatedEulerTwo_natural]
  simp only [genericOverlapSecHom_coordinate]

/-- The explicit two-open lift has precisely the integral Griffiths ratio on the generic fiber. -/
theorem pullbackGammaTwoOpenLift_generic (a : Fin 33) :
    deRhamMap genericOverlapSecHom 3 (pullbackGammaTwoOpenLift a).θ₀inf =
      integralToGeneric (integralGriffithsRatio a) • genericFiberTopForm := by
  change deRhamMap genericOverlapSecHom 3 (chartOverlap (orbitPoly GenericField (B6 a)) le_rfl) = _
  rw [chartOverlap_eq_chart1 _ (numeratorSector_homogeneous _ (frameNumerator_sector a)),
    deRhamMap_smul, map_pow, genericOverlapSecHom_projection_inv, integralGriffithsRatio_generic_formula,
    integralToGeneric_numerator]
  simp only [weightedCocycleOverlap, map_sum, deRhamMap_smul, map_mul,
    genericOverlapSecHom_hyperplane, genericOverlapSecHom_cocycle, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

end QcrSeedTraceSealed

end

end

section

/-!
# Scalar residues of the concrete Griffiths trace

The actual two-open lift is compared with the multiplication trace of its integral
differential coordinate, retaining the reciprocal-coordinate differential factor.
-/

noncomputable section

namespace QcrSeedTraceTheorem

open CategoryTheory AlgebraicGeometry TopologicalSpace
open QcrMonomials QcrSymbols QcrPfaffianSeed QcrPfaffianFamily QcrCurveIncidence
open QcrEtaleCharts QcrHodgeFrame QcrTraceForm QcrTraceFormInstance
open QcrSeedBindingConcrete QcrSeedSpecialization QcrSeedTraceBinding QcrSeedTraceFinal
open QcrSeedTraceComplete QcrSeedTraceSealed HodgeComputer.CechDeRham
open scoped BigOperators TensorProduct

attribute [local instance] curveOverlapAlgK curveAffineAlgK

abbrev ConcretePrime := { P : Ideal curveFiberAlgebra // P ∈ curveMaximalIdeals }

def componentData (m : ConcretePrime) : CurveTraceData :=
  curveTraceDataOfPrime m.val ((mem_curveMaximalIdeals m.val).mp m.property)

abbrev Component (m : ConcretePrime) := (componentData m).E

instance componentFieldAlgebra (m : ConcretePrime) : Algebra PfaffianField (Component m) :=
  ((algebraMap (RatFunc PfaffianField) (Component m)).comp
    (algebraMap PfaffianField (RatFunc PfaffianField))).toAlgebra

instance componentPolynomialAlgebra (m : ConcretePrime) :
    Algebra (Polynomial PfaffianField) (Component m) :=
  ((algebraMap (RatFunc PfaffianField) (Component m)).comp
    (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField))).toAlgebra

instance componentFieldTower (m : ConcretePrime) :
    IsScalarTower PfaffianField (RatFunc PfaffianField) (Component m) :=
  IsScalarTower.of_algebraMap_eq (R := PfaffianField) (S := RatFunc PfaffianField)
    (A := Component m) fun _ ↦ rfl

instance componentPolynomialTower (m : ConcretePrime) :
    IsScalarTower (Polynomial PfaffianField) (RatFunc PfaffianField) (Component m) :=
  IsScalarTower.of_algebraMap_eq (R := Polynomial PfaffianField) (S := RatFunc PfaffianField)
    (A := Component m) fun _ ↦ rfl

instance componentBaseFieldTower (m : ConcretePrime) :
    IsScalarTower GenericField PfaffianField (Component m) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance componentBasePolynomialTower (m : ConcretePrime) :
    IsScalarTower GenericField (Polynomial PfaffianField) (Component m) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance componentFieldPolynomialTower (m : ConcretePrime) :
    IsScalarTower PfaffianField (Polynomial PfaffianField) (Component m) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

def componentQuotient (m : ConcretePrime) : curveFiberAlgebra →+* Component m :=
  Ideal.Quotient.mk m.val

def componentBaseMap (m : ConcretePrime) :
    RatFunc PfaffianField →ₐ[GenericField] Component m :=
  IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField) (Component m)

def componentFromGeneric (m : ConcretePrime) :
    GenericProjectionFiber →ₐ[GenericField] Component m where
  toRingHom := (componentQuotient m).comp genericProjectionFiberEquiv.toRingHom
  commutes' k := by
    change componentQuotient m (genericProjectionFiberEquiv
      (algebraMap GenericFunctionField GenericProjectionFiber
        (algebraMap GenericField GenericFunctionField k))) = _
    rw [genericProjectionFiberEquiv.commutes]
    change componentQuotient m (algebraMap (RatFunc PfaffianField) curveFiberAlgebra
      (ratFuncInv (algebraMap GenericField (RatFunc PfaffianField) k))) = _
    have he : ratFuncInv (algebraMap GenericField (RatFunc PfaffianField) k) =
        algebraMap GenericField (RatFunc PfaffianField) k :=
      (ratFuncInv.restrictScalars GenericField).commutes k
    rw [he]
    rfl

theorem componentFromGeneric_base (m : ConcretePrime) :
    (componentFromGeneric m).comp
        (IsScalarTower.toAlgHom GenericField GenericFunctionField GenericProjectionFiber) =
      (componentBaseMap m).comp (ratFuncInv.restrictScalars GenericField).toAlgHom := by
  ext r
  change componentQuotient m (genericProjectionFiberEquiv
    (algebraMap GenericFunctionField GenericProjectionFiber r)) = _
  rw [genericProjectionFiberEquiv.commutes]
  rfl

theorem componentFromGeneric_overlap (m : ConcretePrime) :
    (componentFromGeneric m).comp genericOverlapSecHom = (componentData m).generic := by
  ext x
  have he := RingHom.congr_fun genericFiberToReciprocal_overlap
    (curveOverlapEquiv (curveOverlapSecEquiv.symm x))
  change genericFiberToReciprocal (genericOverlap1Map (curveOverlapEquiv (curveOverlapSecEquiv.symm x))) =
    curveOverlapToFiberRing (curveOverlapEquiv.symm (curveOverlapEquiv (curveOverlapSecEquiv.symm x))) at he
  rw [AlgEquiv.symm_apply_apply] at he
  exact congrArg (componentQuotient m) he

theorem componentFromGeneric_topForm (m : ConcretePrime) :
    deRhamMap (componentFromGeneric m) 3 genericFiberTopForm =
      deRhamMap (componentBaseMap m) 3
        (deRhamMap (ratFuncInv.restrictScalars GenericField).toAlgHom 3 ratFuncTopForm) := by
  rw [genericFiberTopForm, ← LinearMap.comp_apply, ← deRhamMap_comp,
    componentFromGeneric_base]
  exact LinearMap.congr_fun (deRhamMap_comp (componentBaseMap m)
    (ratFuncInv.restrictScalars GenericField).toAlgHom 3) ratFuncTopForm

/-- The individual differential traces have the same reciprocal coordinate factor. -/
theorem component_pullback_trace (m : ConcretePrime) (a : Fin 33) :
    finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
        (deRhamMap (componentData m).generic 3 (pullbackGammaTwoOpenLift a).θ₀inf) =
      Algebra.trace (RatFunc PfaffianField) (Component m)
          (componentFromGeneric m (integralToGeneric (integralGriffithsRatio a))) •
        deRhamMap (ratFuncInv.restrictScalars GenericField).toAlgHom 3 ratFuncTopForm := by
  rw [← componentFromGeneric_overlap, deRhamMap_comp, LinearMap.comp_apply,
    pullbackGammaTwoOpenLift_generic, deRhamMap_smul, componentFromGeneric_topForm]
  exact finiteDiffTrace_smul_map GenericField (RatFunc PfaffianField) (Component m) 3 _ _

def concretePrimeEquiv : ConcretePrime ≃ MaximalSpectrum curveFiberAlgebra where
  toFun m := ⟨m.val, (mem_curveMaximalIdeals m.val).mp m.property⟩
  invFun m := ⟨m.asIdeal, (mem_curveMaximalIdeals m.asIdeal).mpr m.isMaximal⟩
  left_inv _ := rfl
  right_inv _ := rfl

def componentAlgEquiv (m : ConcretePrime) :
    (curveFiberAlgebra ⧸ m.val) ≃ₐ[RatFunc PfaffianField] Component m where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem component_trace_sum (x : curveFiberAlgebra) :
    (∑ m : ConcretePrime, Algebra.trace (RatFunc PfaffianField) (Component m)
      (componentQuotient m x)) = Algebra.trace (RatFunc PfaffianField) curveFiberAlgebra x := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum curveFiberAlgebra)
  rw [curveFiberAlgebra_trace_eq_sum_of_isReduced curveFiberAlgebra_isReduced]
  apply Fintype.sum_equiv concretePrimeEquiv
  intro m
  exact Algebra.trace_eq_of_algEquiv (componentAlgEquiv m) (Ideal.Quotient.mk m.val x)

theorem concrete_differential_trace (a : Fin 33) :
    (∑ m : ConcretePrime, finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
      (deRhamMap (componentData m).generic 3 (pullbackGammaTwoOpenLift a).θ₀inf)) =
      deRhamMap (ratFuncInv.restrictScalars GenericField).toAlgHom 3
        ((show RatFunc PfaffianField from Algebra.trace GenericFunctionField GenericProjectionFiber
          (integralToGeneric (integralGriffithsRatio a))) • ratFuncTopForm) := by
  simp only [component_pullback_trace, ← Finset.sum_smul]
  have he := component_trace_sum (genericProjectionFiberEquiv
    (integralToGeneric (integralGriffithsRatio a)))
  change (∑ m : ConcretePrime, Algebra.trace (RatFunc PfaffianField) (Component m)
    (componentQuotient m (genericProjectionFiberEquiv (integralToGeneric (integralGriffithsRatio a))))) • _ = _
  rw [he, genericProjectionFiber_trace]
  exact (deRhamMap_smul (ratFuncInv.restrictScalars GenericField).toAlgHom 3 _ ratFuncTopForm).symm

theorem concreteCurveResidue_eq_trace_sum
    (θ : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    concreteCurveResidue.residue θ =
      (ratFuncExpand (∑ m : ConcretePrime,
        finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
          (deRhamMap (componentData m).generic 3 θ))).coeff (-1) := by
  simp only [concreteCurveResidue, twoOpenResidueSum, LinearMap.sum_apply]
  change (∑ m ∈ curveMaximalIdeals.attach,
    (ratFuncExpand (finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
      (deRhamMap (componentData m).generic 3 θ))).coeff (-1)) = _
  simp only [map_sum, HahnSeries.coeff_sum]
  rfl

/-- Concrete scalar coefficients are residues of the reciprocal multiplication trace. -/
theorem concreteTraceCoeff_eq_reciprocal_residue (a : Fin 33) :
    concreteTraceCoeff a =
      (ratFuncToLaurent
        (ratFuncInv (Algebra.trace GenericFunctionField GenericProjectionFiber
            (integralToGeneric (integralGriffithsRatio a))) *
          -((algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X)⁻¹ ^ 2))).coeff (-1) := by
  have he : concreteTraceForm a =
      (ratFuncExpand (deRhamMap (ratFuncInv.restrictScalars GenericField).toAlgHom 3
        ((show RatFunc PfaffianField from Algebra.trace GenericFunctionField GenericProjectionFiber
          (integralToGeneric (integralGriffithsRatio a))) • ratFuncTopForm))).coeff (-1) := by
    rw [concreteTraceForm_eq_chartOverlap, concreteCurveResidue_eq_trace_sum]
    exact congrArg (fun ω ↦ (ratFuncExpand ω).coeff (-1)) (concrete_differential_trace a)
  have ht : ratFuncTopCoord ratFuncTopForm = 1 := by
    rw [← ratFuncDeRhamBasis3_coord_top]
    simp only [ratFuncTopForm, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  have hc (r : RatFunc PfaffianField) :
      pfaffianTopCoord ((ratFuncExpand (r • ratFuncTopForm)).coeff (-1)) =
        (ratFuncToLaurent r).coeff (-1) := by
    simp only [ratFuncExpand_coeff, map_smul, ht, smul_eq_mul, mul_one, pfaffianTopCoord_topForm]
  change pfaffianTopCoord (concreteTraceForm a) = _
  rw [he, reciprocal_deRham_smul_topForm]
  exact hc _

/-- A differential regular on the first affine chart has polynomial trace coordinate. -/
theorem component_chart0_trace_polynomial (m : ConcretePrime)
    (θ : deRhamSec curveToK curveOpen0 3) :
    ∃ P : Polynomial PfaffianField,
      ratFuncTopCoord (finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
        (deRhamMap (componentData m).generic 3 (deRhamSecRes curveToK inf_le_left 3 θ))) =
        algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P := by
  let e₀ := (curveChartSecEquiv 0).toRingEquiv
  let : Algebra (Polynomial PfaffianField) (Sec curveToK curveOpen0) :=
    (e₀.toRingHom.comp (algebraMap (Polynomial PfaffianField) curveAffineRing0)).toAlgebra
  have : Module.Finite (Polynomial PfaffianField) (Sec curveToK curveOpen0) := by
    let f : curveAffineRing0 →ₗ[Polynomial PfaffianField] Sec curveToK curveOpen0 :=
      { toFun := e₀
        map_add' := map_add _
        map_smul' := fun c x ↦ by
          change e₀ (algebraMap (Polynomial PfaffianField) curveAffineRing0 c * x) =
            e₀ (algebraMap (Polynomial PfaffianField) curveAffineRing0 c) * e₀ x
          exact map_mul _ _ _ }
    exact Module.Finite.of_surjective f e₀.surjective
  let φ := (componentData m).generic.comp (secRes curveToK
    (inf_le_left : curveOpen0 ⊓ curveOpen1 ≤ curveOpen0))
  have hp (P : Polynomial PfaffianField) :
      φ (algebraMap (Polynomial PfaffianField) (Sec curveToK curveOpen0) P) =
        algebraMap (Polynomial PfaffianField) (Component m) P := by
    change componentQuotient m (curveOverlapToFiberRing (curveOverlapSecEquiv.symm
      (secRes curveToK inf_le_left (curveChartSecEquiv 0
        (algebraMap (Polynomial PfaffianField) curveAffineRing0 P))))) = _
    rw [curveOverlapSecEquiv_res0, AlgEquiv.symm_apply_apply, curveOverlapToFiberRing_map0,
      curveAffine0ToFiber, ← IsScalarTower.algebraMap_apply (Polynomial PfaffianField)
        curveAffineRing0 curveFiberAlgebra,
      IsScalarTower.algebraMap_apply (Polynomial PfaffianField) (RatFunc PfaffianField) curveFiberAlgebra]
    rfl
  have hθ : deRhamMap (componentData m).generic 3 (deRhamSecRes curveToK inf_le_left 3 θ) =
      deRhamMap φ 3 θ := by
    rw [deRhamSecRes, ← LinearMap.comp_apply, ← deRhamMap_comp]
  rw [hθ]
  exact ratFuncTopCoord_finiteDiffTrace_mem_polynomial_of_finite φ hp θ

def projectionParameter : RatFunc PfaffianField :=
  algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X

def genericTraceScalar (a : Fin 33) : RatFunc PfaffianField :=
  Algebra.trace GenericFunctionField GenericProjectionFiber (integralToGeneric (integralGriffithsRatio a))

def reciprocalTraceScalar (a : Fin 33) : RatFunc PfaffianField :=
  ratFuncInv (genericTraceScalar a) * -(projectionParameter⁻¹ ^ 2)

def chart0RegularForm (a : Fin 33) : deRhamSec curveToK curveOpen0 3 :=
  weightedCocycleOverlap (chartHyperplaneCoefficient 0 0 le_rfl)
    (chartHyperplaneCoefficient 0 1 le_rfl)
    (chartCocycle (orbitPoly GenericField (B6 a)) 0 le_rfl)

theorem pullbackGammaTwoOpenLift_chart0 (a : Fin 33) :
    (pullbackGammaTwoOpenLift a).θ₀inf =
      (overlapChangeUnit (le_rfl : curveOpen0 ⊓ curveOpen1 ≤ _) :
        Sec curveToK (curveOpen0 ⊓ curveOpen1)) ^ 25 •
        deRhamSecRes curveToK inf_le_left 3 (chart0RegularForm a) := by
  change chartOverlap (orbitPoly GenericField (B6 a)) le_rfl = _
  simp only [chartOverlap, chart0RegularForm, weightedCocycleOverlap, map_sum,
    deRhamSecRes_smul, map_mul, chartHyperplaneCoefficient_res, chartCocycle_res]

theorem component_projection (m : ConcretePrime) :
    (componentData m).generic (overlapChangeUnit (le_rfl : curveOpen0 ⊓ curveOpen1 ≤ _) :
      Sec curveToK (curveOpen0 ⊓ curveOpen1)) =
      algebraMap (RatFunc PfaffianField) (Component m) projectionParameter⁻¹ := by
  rw [← componentFromGeneric_overlap]
  change componentFromGeneric m (genericOverlapSecHom _) = _
  rw [genericOverlapSecHom_projection, integralToGeneric_projection]
  have he := AlgHom.congr_fun (componentFromGeneric_base m)
    (algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X)
  change componentFromGeneric m (algebraMap GenericFunctionField GenericProjectionFiber _) =
    componentBaseMap m (ratFuncInv projectionParameter) at he
  rw [he]
  exact congrArg (componentBaseMap m) ratFuncInv_X

theorem component_trace_clear_denominator (m : ConcretePrime) (a : Fin 33) :
    finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
      (deRhamMap (componentData m).generic 3 (pullbackGammaTwoOpenLift a).θ₀inf) =
      projectionParameter⁻¹ ^ 25 •
        finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
          (deRhamMap (componentData m).generic 3
            (deRhamSecRes curveToK inf_le_left 3 (chart0RegularForm a))) := by
  rw [pullbackGammaTwoOpenLift_chart0, deRhamMap_smul, map_pow, component_projection, ← map_pow]
  rw [IsScalarTower.algebraMap_smul (Component m), map_smul]

theorem reciprocalTraceScalar_eq_sum (a : Fin 33) :
    reciprocalTraceScalar a =
      ∑ m : ConcretePrime, ratFuncTopCoord
        (finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
          (deRhamMap (componentData m).generic 3 (pullbackGammaTwoOpenLift a).θ₀inf)) := by
  have ht : ratFuncTopCoord ratFuncTopForm = 1 := by
    rw [← ratFuncDeRhamBasis3_coord_top]
    simp only [ratFuncTopForm, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  have he := congrArg ratFuncTopCoord (concrete_differential_trace a)
  rw [map_sum, reciprocal_deRham_smul_topForm] at he
  change _ = ratFuncTopCoord (reciprocalTraceScalar a • ratFuncTopForm) at he
  rw [map_smul, ht, smul_eq_mul, mul_one] at he
  exact he.symm

/-- Clearing the explicit order-25 chart denominator makes the total trace polynomial. -/
theorem reciprocalTraceScalar_polynomial (a : Fin 33) :
    ∃ P : Polynomial PfaffianField, reciprocalTraceScalar a =
      projectionParameter⁻¹ ^ 25 * algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P := by
  classical
  choose P hP using fun m : ConcretePrime ↦ component_chart0_trace_polynomial m (chart0RegularForm a)
  refine ⟨∑ m, P m, ?_⟩
  rw [reciprocalTraceScalar_eq_sum]
  simp only [component_trace_clear_denominator, map_smul, hP, smul_eq_mul,
    map_sum, Finset.mul_sum]

theorem projectionParameter_ne_zero : projectionParameter ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero ((IsFractionRing.injective (Polynomial PfaffianField)
    (RatFunc PfaffianField)) (h.trans (map_zero _).symm))

theorem ratFuncInv_projectionParameter : ratFuncInv projectionParameter = projectionParameter⁻¹ :=
  ratFuncInv_X

def reversedNumerator (P : Polynomial PfaffianField) : Polynomial PfaffianField :=
  ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (P.natDegree - i)

theorem reversedNumerator_spec (P : Polynomial PfaffianField) :
    algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (reversedNumerator P) =
      projectionParameter ^ P.natDegree *
        ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P) := by
  have hs : ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        algebraMap PfaffianField (RatFunc PfaffianField) (P.coeff i) * (projectionParameter⁻¹) ^ i := by
    rw [ratFuncInv_poly]
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rfl
  rw [hs, Finset.mul_sum]
  simp only [reversedNumerator, map_sum, map_mul, map_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hp : projectionParameter ^ P.natDegree * (projectionParameter⁻¹) ^ i =
      projectionParameter ^ (P.natDegree - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (G₀ := RatFunc PfaffianField) projectionParameter_ne_zero, one_pow, mul_one]
  change algebraMap PfaffianField (RatFunc PfaffianField) (P.coeff i) *
    projectionParameter ^ (P.natDegree - i) = _
  rw [← mul_assoc, mul_comm (projectionParameter ^ P.natDegree), mul_assoc, hp]

/-- A positive power of the chart-one coordinate clears the rational trace denominator. -/
theorem genericTraceScalar_polynomial (a : Fin 33) :
    ∃ (N : ℕ) (H : Polynomial PfaffianField), 0 < N ∧
      projectionParameter ^ N * genericTraceScalar a =
        algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) H := by
  obtain ⟨P, hP⟩ := reciprocalTraceScalar_polynomial a
  have he := congrArg ratFuncInv hP
  have hi : ratFuncInv projectionParameter⁻¹ = projectionParameter := by
    rw [← ratFuncInv_projectionParameter, ratFuncInv_involutive]
  simp only [reciprocalTraceScalar, map_mul, ratFuncInv_involutive, map_neg, map_pow,
    hi] at he
  have hf : genericTraceScalar a = -projectionParameter ^ 23 *
      ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P) := by
    let : Field (RatFunc PfaffianField) := RatFunc.instField PfaffianField
    apply mul_right_cancel₀ (M₀ := RatFunc PfaffianField)
      (b := -(projectionParameter ^ 2))
      (neg_ne_zero.mpr (pow_ne_zero 2 projectionParameter_ne_zero))
    rw [he]
    ring
  refine ⟨P.natDegree + 1, -(Polynomial.X ^ 24 * reversedNumerator P), Nat.zero_lt_succ _, ?_⟩
  rw [hf, map_neg, map_mul, map_pow, reversedNumerator_spec]
  change projectionParameter ^ (P.natDegree + 1) * (-projectionParameter ^ 23 * _) =
    -(projectionParameter ^ 24 * (projectionParameter ^ P.natDegree * _))
  ring

def scaledIntegralRatio (N : ℕ) (a : Fin 33) : SeedRationalCurve :=
  (algebraMap (Polynomial SeedLocalRing) SeedRationalRing Polynomial.X) ^ N •
    (show SeedRationalCurve from integralGriffithsRatio a)

theorem scaledIntegralRatio_generic_trace (N : ℕ) (a : Fin 33) :
    Algebra.trace GenericFunctionField GenericProjectionFiber
      (seedRationalCurveToGenericFiber (scaledIntegralRatio N a)) =
      (show GenericFunctionField from projectionParameter ^ N * genericTraceScalar a) := by
  have hm : seedRationalCurveToGenericFiber (scaledIntegralRatio N a) =
      (show GenericFunctionField from projectionParameter ^ N) •
        integralToGeneric (integralGriffithsRatio a) := by
    rw [scaledIntegralRatio, map_smul]
    change algebraMap GenericFunctionField GenericProjectionFiber
      (seedRationalToGeneric ((algebraMap (Polynomial SeedLocalRing) SeedRationalRing Polynomial.X) ^ N)) *
        integralToGeneric (integralGriffithsRatio a) = _
    rw [map_pow, seedRationalToGeneric_algebraMap]
    change algebraMap GenericFunctionField GenericProjectionFiber
      ((algebraMap (Polynomial PfaffianField) GenericFunctionField
        (Polynomial.map seedLocalToField Polynomial.X)) ^ N) * _ = _
    rw [Polynomial.map_X]
    exact (Algebra.smul_def (show GenericFunctionField from projectionParameter ^ N)
      (integralToGeneric (integralGriffithsRatio a))).symm
  rw [hm, map_smul]
  rfl

/-- The trace of every integral Griffiths ratio admits an integral polynomial numerator. -/
theorem integralTraceNumerator_exists (a : Fin 33) :
    ∃ (N : ℕ) (H : Polynomial SeedLocalRing), 0 < N ∧
      projectionParameter ^ N * genericTraceScalar a =
        algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (Polynomial.map seedLocalToField H) ∧
      Algebra.trace SeedFunctionField SeedGenericCurve
          (seedRationalCurveToSeedGeneric (scaledIntegralRatio N a)) =
        algebraMap (Polynomial SeedField) SeedFunctionField (Polynomial.map seedLocalEval H) := by
  obtain ⟨N, H, hN, hH⟩ := genericTraceScalar_polynomial a
  have he : Algebra.trace GenericFunctionField GenericProjectionFiber
      (seedRationalCurveToGenericFiber (scaledIntegralRatio N a)) =
      algebraMap (Polynomial PfaffianField) GenericFunctionField H :=
    (scaledIntegralRatio_generic_trace N a).trans hH
  obtain ⟨H₀, hH₀, hs⟩ := rationalCurve_trace_polynomial_specialization (scaledIntegralRatio N a) H he
  exact ⟨N, H₀, hN, hH₀ ▸ hH, hs⟩

theorem projectionParameter_laurent :
    ratFuncToLaurent projectionParameter = HahnSeries.single (1 : ℤ) (1 : PfaffianField) := by
  rw [projectionParameter, ratFuncToLaurent_poly, Polynomial.coe_X, HahnSeries.ofPowerSeries_X]

theorem projectionParameter_inv_laurent :
    ratFuncToLaurent projectionParameter⁻¹ = HahnSeries.single (-1 : ℤ) (1 : PfaffianField) := by
  have hm : ratFuncToLaurent projectionParameter * ratFuncToLaurent projectionParameter⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (G₀ := RatFunc PfaffianField) projectionParameter_ne_zero, map_one]
  have he := congrArg (HahnSeries.single (-1 : ℤ) (1 : PfaffianField) * ·) hm
  rw [mul_one, ← mul_assoc, projectionParameter_laurent, HahnSeries.single_mul_single,
    neg_add_cancel, mul_one, HahnSeries.single_zero_one, one_mul] at he
  exact he

/-- The reciprocal differential contributes a minus sign to the coefficient of `t⁻¹`. -/
theorem reciprocal_polynomial_residue (N : ℕ) (hN : 0 < N) (P : Polynomial PfaffianField) :
    (ratFuncToLaurent (ratFuncInv (projectionParameter⁻¹ ^ N *
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P) *
        -(projectionParameter⁻¹ ^ 2))).coeff (-1) = -P.coeff (N - 1) := by
  classical
  have hi : ratFuncInv projectionParameter⁻¹ = projectionParameter := by
    rw [← ratFuncInv_projectionParameter, ratFuncInv_involutive]
  have hs : ratFuncInv (projectionParameter⁻¹ ^ N *
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P) *
        -(projectionParameter⁻¹ ^ 2) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        algebraMap PfaffianField (RatFunc PfaffianField) (-P.coeff i) *
          (projectionParameter ^ N * projectionParameter⁻¹ ^ (i + 2)) := by
    rw [map_mul, map_pow, hi, ratFuncInv_poly]
    have hp : Polynomial.aeval projectionParameter⁻¹ P =
        ∑ i ∈ Finset.range (P.natDegree + 1),
          algebraMap PfaffianField (RatFunc PfaffianField) (P.coeff i) * projectionParameter⁻¹ ^ i := by
      simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    change projectionParameter ^ N * Polynomial.aeval projectionParameter⁻¹ P *
      -(projectionParameter⁻¹ ^ 2) = _
    rw [hp, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_neg]
    ring
  rw [hs, map_sum, HahnSeries.coeff_sum]
  have hc (i : ℕ) :
      (ratFuncToLaurent (algebraMap PfaffianField (RatFunc PfaffianField) (-P.coeff i) *
        (projectionParameter ^ N * projectionParameter⁻¹ ^ (i + 2)))).coeff (-1) =
        if i = N - 1 then -P.coeff i else 0 := by
    rw [map_mul, ratFuncToLaurent_pfaffian, map_mul, map_pow, map_pow,
      projectionParameter_laurent, projectionParameter_inv_laurent,
      HahnSeries.single_pow, HahnSeries.single_pow, HahnSeries.single_mul_single,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single]
    have he : (-1 : ℤ) = N • (1 : ℤ) + (i + 2) • (-1 : ℤ) ↔ i = N - 1 := by
      simp only [nsmul_eq_mul, mul_one, mul_neg_one, Nat.cast_add, Nat.cast_ofNat]
      omega
    simp only [he, one_pow, mul_one]
    split_ifs <;> simp
  simp_rw [hc]
  rw [Finset.sum_eq_single (N - 1)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hn
    have hd : P.natDegree < N - 1 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hd]

theorem concreteTraceCoeff_eq_integralNumerator (a : Fin 33) (N : ℕ) (hN : 0 < N)
    (H : Polynomial SeedLocalRing)
    (hH : projectionParameter ^ N * genericTraceScalar a =
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (Polynomial.map seedLocalToField H)) :
    concreteTraceCoeff a = seedLocalToField (-H.coeff (N - 1)) := by
  have hf : genericTraceScalar a = projectionParameter⁻¹ ^ N *
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (Polynomial.map seedLocalToField H) := by
    rw [← hH, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (G₀ := RatFunc PfaffianField) projectionParameter_ne_zero, one_pow, one_mul]
  rw [concreteTraceCoeff_eq_reciprocal_residue]
  change (ratFuncToLaurent (ratFuncInv (genericTraceScalar a) * -(projectionParameter⁻¹ ^ 2))).coeff (-1) = _
  rw [hf, reciprocal_polynomial_residue N hN, Polynomial.coeff_map, map_neg]

theorem concreteTraceCoeff_seedLocal (a : Fin 33) :
    ∃ c : SeedLocalRing, seedLocalToField c = concreteTraceCoeff a := by
  obtain ⟨N, H, hN, hH, _⟩ := integralTraceNumerator_exists a
  exact ⟨-H.coeff (N - 1), (concreteTraceCoeff_eq_integralNumerator a N hN H hH).symm⟩

/-- The unique seed-local lift of the actual trace coefficient. -/
def integralTraceCoefficient (a : Fin 33) : SeedLocalRing :=
  Classical.choose (concreteTraceCoeff_seedLocal a)

theorem integralTraceCoefficient_generic (a : Fin 33) :
    seedLocalToField (integralTraceCoefficient a) = concreteTraceCoeff a :=
  Classical.choose_spec (concreteTraceCoeff_seedLocal a)

theorem integralTraceCoefficient_eq (a : Fin 33) (N : ℕ) (hN : 0 < N)
    (H : Polynomial SeedLocalRing)
    (hH : projectionParameter ^ N * genericTraceScalar a =
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (Polynomial.map seedLocalToField H)) :
    integralTraceCoefficient a = -H.coeff (N - 1) := by
  apply seedLocalToField_injective
  exact (integralTraceCoefficient_generic a).trans (concreteTraceCoeff_eq_integralNumerator a N hN H hH)

/-- All thirty-three concrete coefficients spread out over one denominator avoiding the seed. -/
def concreteSpreadModelWithSeed : { M : ConcreteSpreadModel // seedBaseEval M.Δ ≠ 0 } := by
  classical
  choose f hf using fun a : Fin 33 ↦
    IsLocalization.mk'_surjective seedPrime.primeCompl (integralTraceCoefficient a)
  dsimp only at hf
  apply ConcreteSpreadModel.ofSeedLocalFractions (fun a ↦ (f a).1) (fun a ↦ (f a).2.val)
  · intro a
    exact (f a).2.property
  · intro a
    have he := IsLocalization.mk'_spec SeedLocalRing (f a).1 (f a).2
    rw [hf a] at he
    have hm := congrArg seedLocalToField he
    simpa only [map_mul, integralTraceCoefficient_generic, seedLocalToField_algebraMap,
      seedBaseToField, RingHom.comp_apply] using hm

def concreteSpreadModel : ConcreteSpreadModel := concreteSpreadModelWithSeed.val

theorem concreteSpreadModel_seed : seedBaseEval concreteSpreadModel.Δ ≠ 0 :=
  concreteSpreadModelWithSeed.property

def spreadToSeedLocal (Δ : SeedBase) (hΔ : seedBaseEval Δ ≠ 0) :
    SpreadTraceRing Δ →+* SeedLocalRing :=
  IsLocalization.Away.lift (jacDet40 ℤ * Δ)
    (g := algebraMap SeedBase SeedLocalRing)
    (IsLocalization.map_units SeedLocalRing
      ⟨jacDet40 ℤ * Δ, seedPrime.primeCompl.mul_mem seedJacobianDenominator_mem hΔ⟩)

theorem spreadToSeedLocal_base (Δ : SeedBase) (hΔ : seedBaseEval Δ ≠ 0) (p : SeedBase) :
    spreadToSeedLocal Δ hΔ (algebraMap SeedBase (SpreadTraceRing Δ) p) =
      algebraMap SeedBase SeedLocalRing p :=
  IsLocalization.Away.lift_eq _ _ p

theorem spreadToSeedLocal_generic (Δ : SeedBase) (hΔ : seedBaseEval Δ ≠ 0)
    (hn : Δ ≠ 0) (x : SpreadTraceRing Δ) :
    seedLocalToField (spreadToSeedLocal Δ hΔ x) = spreadTraceToField Δ hn x := by
  have he : seedLocalToField.comp (spreadToSeedLocal Δ hΔ) = spreadTraceToField Δ hn := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (jacDet40 ℤ * Δ))
    apply RingHom.ext
    intro p
    change seedLocalToField (spreadToSeedLocal Δ hΔ
      (algebraMap SeedBase (SpreadTraceRing Δ) p)) =
        spreadTraceToField Δ hn (algebraMap SeedBase (SpreadTraceRing Δ) p)
    rw [spreadToSeedLocal_base, seedLocalToField_algebraMap,
      spreadTraceToField, IsLocalization.Away.lift_eq]
    rfl
  exact RingHom.congr_fun he x

theorem spreadToSeedLocal_specialize (Δ : SeedBase) (hΔ : seedBaseEval Δ ≠ 0)
    (x : SpreadTraceRing Δ) :
    seedLocalEval (spreadToSeedLocal Δ hΔ x) = seedEvalTrace109 Δ hΔ x := by
  have he : seedLocalEval.comp (spreadToSeedLocal Δ hΔ) = seedEvalTrace109 Δ hΔ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (jacDet40 ℤ * Δ))
    apply RingHom.ext
    intro p
    change seedLocalEval (spreadToSeedLocal Δ hΔ
      (algebraMap SeedBase (SpreadTraceRing Δ) p)) =
        seedEvalTrace109 Δ hΔ (algebraMap SeedBase (SpreadTraceRing Δ) p)
    rw [spreadToSeedLocal_base, seedLocalEval_algebraMap]
    exact (IsLocalization.Away.lift_eq (jacDet40 ℤ * Δ) _ p).symm
  exact RingHom.congr_fun he x

theorem concreteSpreadModel_local (a : Fin 33) :
    spreadToSeedLocal concreteSpreadModel.Δ concreteSpreadModel_seed
      (concreteSpreadModel.integralCoeff a) = integralTraceCoefficient a := by
  apply seedLocalToField_injective
  rw [spreadToSeedLocal_generic _ _ concreteSpreadModel.Δ_ne_zero,
    concreteSpreadModel.compat, integralTraceCoefficient_generic]

theorem concreteSpreadModel_specialize (a : Fin 33) :
    seedEvalTrace109 concreteSpreadModel.Δ concreteSpreadModel_seed
      (concreteSpreadModel.integralCoeff a) = seedLocalEval (integralTraceCoefficient a) := by
  rw [← spreadToSeedLocal_specialize, concreteSpreadModel_local]

def seedProjectionParameter : SeedFunctionField :=
  algebraMap (Polynomial SeedField) SeedFunctionField Polynomial.X

theorem seedProjectionParameter_ne_zero : seedProjectionParameter ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero ((IsFractionRing.injective (Polynomial SeedField)
    SeedFunctionField) (h.trans (map_zero _).symm))

def seedTraceScalar (a : Fin 33) : SeedFunctionField :=
  Algebra.trace SeedFunctionField SeedGenericCurve (integralToSeed (integralGriffithsRatio a))

theorem scaledIntegralRatio_seed_trace (N : ℕ) (a : Fin 33) :
    Algebra.trace SeedFunctionField SeedGenericCurve
      (seedRationalCurveToSeedGeneric (scaledIntegralRatio N a)) =
      seedProjectionParameter ^ N * seedTraceScalar a := by
  have hm : seedRationalCurveToSeedGeneric (scaledIntegralRatio N a) =
      seedProjectionParameter ^ N • integralToSeed (integralGriffithsRatio a) := by
    rw [scaledIntegralRatio, map_smul]
    change algebraMap SeedFunctionField SeedGenericCurve
      (seedRationalToSeed ((algebraMap (Polynomial SeedLocalRing) SeedRationalRing Polynomial.X) ^ N)) *
        integralToSeed (integralGriffithsRatio a) = _
    rw [map_pow, seedRationalToSeed_algebraMap]
    change algebraMap SeedFunctionField SeedGenericCurve
      ((algebraMap (Polynomial SeedField) SeedFunctionField
        (Polynomial.map seedLocalEval Polynomial.X)) ^ N) * _ = _
    rw [Polynomial.map_X]
    exact (Algebra.smul_def (seedProjectionParameter ^ N)
      (integralToSeed (integralGriffithsRatio a))).symm
  rw [hm, map_smul]
  rfl

/-- One polynomial numerator serves both the generic trace and its seed specialization. -/
structure IntegralTraceNumerator (a : Fin 33) where
  order : ℕ
  positive : 0 < order
  polynomial : Polynomial SeedLocalRing
  generic_eq : projectionParameter ^ order * genericTraceScalar a =
    algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField)
      (Polynomial.map seedLocalToField polynomial)
  seed_eq : seedProjectionParameter ^ order * seedTraceScalar a =
    algebraMap (Polynomial SeedField) SeedFunctionField (Polynomial.map seedLocalEval polynomial)

def integralTraceNumerator (a : Fin 33) : IntegralTraceNumerator a :=
  Classical.choice (by
    obtain ⟨N, H, hN, hg, hs⟩ := integralTraceNumerator_exists a
    rw [scaledIntegralRatio_seed_trace] at hs
    exact ⟨⟨N, hN, H, hg, hs⟩⟩)

def laurentQuotient {R : Type*} [CommRing R] (N : ℕ) (P : Polynomial R) : LaurentPolynomial R :=
  P.toLaurent * LaurentPolynomial.T (-(N : ℤ))

theorem laurentQuotient_residue {R : Type*} [CommRing R] (N : ℕ) (hN : 0 < N)
    (P : Polynomial R) : laurentPolyRes R (laurentQuotient N P) = P.coeff (N - 1) := by
  change (P.toLaurent * LaurentPolynomial.T (-(N : ℤ))).coeff (-1) = _
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
    LaurentPolynomial.coeff_toLaurent]
  have he : (-1 : ℤ) + - -(N : ℤ) = ((N - 1 : ℕ) : ℤ) := by omega
  rw [he]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _

def seedTraceLaurent (a : Fin 33) : LaurentPolynomial SeedField :=
  laurentQuotient (integralTraceNumerator a).order
    (Polynomial.map seedLocalEval (integralTraceNumerator a).polynomial)

def seedLaurentToRational : LaurentPolynomial SeedField →+* SeedFunctionField :=
  LaurentPolynomial.eval₂
    ((algebraMap (Polynomial SeedField) SeedFunctionField).comp Polynomial.C)
    (Units.mk0 seedProjectionParameter seedProjectionParameter_ne_zero)

theorem seedLaurentToRational_quotient (N : ℕ) (P : Polynomial SeedField) :
    seedLaurentToRational (laurentQuotient N P) =
      algebraMap (Polynomial SeedField) SeedFunctionField P * seedProjectionParameter⁻¹ ^ N := by
  have hp : Polynomial.eval₂
      ((algebraMap (Polynomial SeedField) SeedFunctionField).comp Polynomial.C)
      seedProjectionParameter P = algebraMap (Polynomial SeedField) SeedFunctionField P := by
    have he : Polynomial.eval₂RingHom
        ((algebraMap (Polynomial SeedField) SeedFunctionField).comp Polynomial.C)
        seedProjectionParameter = algebraMap (Polynomial SeedField) SeedFunctionField := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
      · exact Polynomial.eval₂_X _ _
    exact RingHom.congr_fun he P
  rw [laurentQuotient, map_mul, seedLaurentToRational,
    LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T_neg_n]
  change Polynomial.eval₂ _ seedProjectionParameter P * seedProjectionParameter⁻¹ ^ N = _
  rw [hp]

theorem seedLaurentToRational_polynomial (P : Polynomial SeedField) :
    seedLaurentToRational P.toLaurent = algebraMap (Polynomial SeedField) SeedFunctionField P := by
  simpa only [laurentQuotient, Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero,
    mul_one, pow_zero] using seedLaurentToRational_quotient 0 P

theorem seedLaurentToRational_injective : Function.Injective seedLaurentToRational := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (Polynomial.X : Polynomial SeedField)) seedLaurentToRational).mpr
  intro P Q
  rw [LaurentPolynomial.algebraMap_eq_toLaurent, LaurentPolynomial.algebraMap_eq_toLaurent,
    seedLaurentToRational_polynomial, seedLaurentToRational_polynomial]
  constructor
  · intro h
    exact congrArg (algebraMap (Polynomial SeedField) SeedFunctionField)
      (Polynomial.toLaurent_injective h)
  · intro h
    exact congrArg Polynomial.toLaurent ((IsFractionRing.injective (Polynomial SeedField)
      SeedFunctionField) h)

/-- This Laurent polynomial represents the trace of the specialized differential ratio. -/
theorem seedTraceLaurent_represents (a : Fin 33) :
    seedLaurentToRational (seedTraceLaurent a) = seedTraceScalar a := by
  rw [seedTraceLaurent, seedLaurentToRational_quotient, ← (integralTraceNumerator a).seed_eq]
  rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ seedProjectionParameter_ne_zero, one_pow, one_mul]

/-- The concrete seed value is the negative residue in the reciprocal chart. -/
theorem concreteSpreadModel_seed_residue (a : Fin 33) :
    seedEvalTrace109 concreteSpreadModel.Δ concreteSpreadModel_seed
      (concreteSpreadModel.integralCoeff a) = -laurentPolyRes SeedField (seedTraceLaurent a) := by
  rw [concreteSpreadModel_specialize, integralTraceCoefficient_eq a
    (integralTraceNumerator a).order (integralTraceNumerator a).positive
    (integralTraceNumerator a).polynomial (integralTraceNumerator a).generic_eq]
  rw [map_neg, seedTraceLaurent, laurentQuotient_residue _ (integralTraceNumerator a).positive,
    Polynomial.coeff_map]

theorem concreteSeedBinding_iff_seed_residue :
    (∃ B : ConcreteSeedBinding concreteSpreadModel, B.seedTraceValue = 58) ↔
      laurentPolyRes SeedField (seedTraceLaurent ⟨28, by decide⟩) ≠ 0 := by
  rw [concreteSeedBinding_exists_iff]
  constructor
  · rintro ⟨hΔ, hv⟩
    rw [concreteSpreadModel_seed_residue, neg_ne_zero] at hv
    exact hv
  · intro h
    refine ⟨concreteSpreadModel_seed, ?_⟩
    rw [concreteSpreadModel_seed_residue, neg_ne_zero]
    exact h

/-- An explicit trace certificate can replace the classically chosen Laurent numerator. -/
theorem concreteSeedBinding_of_trace_certificate (P : LaurentPolynomial SeedField)
    (hP : seedLaurentToRational P = seedTraceScalar ⟨28, by decide⟩)
    (hres : laurentPolyRes SeedField P ≠ 0) :
    ∃ B : ConcreteSeedBinding concreteSpreadModel, B.seedTraceValue = 58 := by
  apply concreteSeedBinding_iff_seed_residue.mpr
  have he : P = seedTraceLaurent ⟨28, by decide⟩ :=
    seedLaurentToRational_injective (hP.trans (seedTraceLaurent_represents _).symm)
  exact he ▸ hres

/-- Candidate numerator obtained by Taylor expansion in the separable degree-eighty fiber.
Its identification with the differential trace is a separate certificate obligation. -/
def seedTraceCandidateNumerator : Polynomial SeedField :=
  densePoly [106, 53, 108, 82, 1, 67, 40, 4, 69, 20, 47, 27, 101, 18, 33, 46, 28]

def seedTraceCandidate : LaurentPolynomial SeedField :=
  laurentQuotient 9 seedTraceCandidateNumerator

theorem densePoly_coeff (c : Dense) (n : ℕ) :
    (densePoly c).coeff n = ((c[n]?.getD 0 : ℕ) : ZMod 109) := by
  induction c generalizing n with
  | nil => simp [densePoly]
  | cons a c ih =>
    cases n with
    | zero => simp [densePoly]
    | succ n => simp [densePoly, Polynomial.coeff_X_mul, ih]

/-- Kernel-checked residue of the explicit candidate, without expanding its polynomial terms. -/
theorem seedTraceCandidate_residue : laurentPolyRes SeedField seedTraceCandidate = 69 := by
  rw [seedTraceCandidate, laurentQuotient_residue 9 (by decide), seedTraceCandidateNumerator,
    densePoly_coeff]
  decide +kernel

theorem seedTraceCandidate_residue_ne_zero : laurentPolyRes SeedField seedTraceCandidate ≠ 0 := by
  rw [seedTraceCandidate_residue]
  decide +kernel

/-- The candidate represents the actual trace exactly when its cleared numerator agrees. -/
theorem seedTraceCandidate_represents_iff :
    seedLaurentToRational seedTraceCandidate = seedTraceScalar ⟨28, by decide⟩ ↔
      algebraMap (Polynomial SeedField) SeedFunctionField seedTraceCandidateNumerator =
        seedProjectionParameter ^ 9 * seedTraceScalar ⟨28, by decide⟩ := by
  rw [seedTraceCandidate, seedLaurentToRational_quotient]
  constructor
  · intro h
    rw [← h, mul_left_comm, ← mul_pow, mul_inv_cancel₀ seedProjectionParameter_ne_zero,
      one_pow, mul_one]
  · intro h
    rw [h, mul_right_comm, ← mul_pow, mul_inv_cancel₀ seedProjectionParameter_ne_zero,
      one_pow, one_mul]

/-- The explicit numerator identity suffices for the binding to the certified value `58`. -/
theorem concreteSeedBinding_of_candidate_identity
    (h : algebraMap (Polynomial SeedField) SeedFunctionField seedTraceCandidateNumerator =
      seedProjectionParameter ^ 9 * seedTraceScalar ⟨28, by decide⟩) :
    ∃ B : ConcreteSeedBinding concreteSpreadModel, B.seedTraceValue = 58 :=
  concreteSeedBinding_of_trace_certificate seedTraceCandidate
    (seedTraceCandidate_represents_iff.mpr h) seedTraceCandidate_residue_ne_zero

/-- The seed numerator retains the actual differential contraction in every summand. -/
def seedDifferentialNumerator (a : Fin 33) : SeedGenericCurve :=
  seedRationalPolynomialMap (orbitPoly SeedField (B6 a)) *
    ∑ i : Fin 6, ∑ j : Fin 6,
      (seedRationalPolynomialMap (QcrSeedTraceST.hyperplaneLift0 i) *
        seedRationalPolynomialMap (QcrSeedTraceST.hyperplaneLift1 j)) *
      integralToSeed (integralThreeFormEvaluation
        (evaluatedEulerTwo ℤ integralSpatialCoordinate i j))

theorem integralProjectionUnit_specialize :
    integralToSeed (integralProjectionUnit : IntegralRationalCurve) =
      algebraMap SeedFunctionField SeedGenericCurve seedProjectionParameter := by
  rw [integralProjectionUnit_val, ← integralCurveMap_ell0, integralToSeed_curveMap,
    localCurveToSeed_ell0, ← seedAffine_algebraMap_X, seedAffineToGeneric.commutes]
  exact IsScalarTower.algebraMap_apply (Polynomial SeedField) SeedFunctionField
    SeedGenericCurve Polynomial.X

theorem integralProjectionUnit_inv_specialize :
    integralToSeed (↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) =
      algebraMap SeedFunctionField SeedGenericCurve seedProjectionParameter⁻¹ := by
  have hu : integralToSeed (integralProjectionUnit : IntegralRationalCurve) *
      integralToSeed (↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [integralProjectionUnit_specialize] at hu
  have he := congrArg (algebraMap SeedFunctionField SeedGenericCurve seedProjectionParameter⁻¹ * ·) hu
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ seedProjectionParameter_ne_zero,
    map_one, one_mul, mul_one] at he
  exact he

/-- At the seed the certified degree-nine identities clear the differential trace denominator. -/
theorem seedTraceScalar_clear_ninth_power (a : Fin 33) :
    seedProjectionParameter ^ 9 * seedTraceScalar a =
      Algebra.trace SeedFunctionField SeedGenericCurve (seedDifferentialNumerator a) := by
  have he : integralToSeed (integralGriffithsRatio a) =
      seedProjectionParameter⁻¹ ^ 9 • seedDifferentialNumerator a := by
    rw [integralGriffithsRatio_specialize, integralProjectionUnit_inv_specialize]
    rw [← map_pow, seedDifferentialNumerator, Algebra.smul_def, mul_assoc]
  have ht : seedTraceScalar a = seedProjectionParameter⁻¹ ^ 9 *
      Algebra.trace SeedFunctionField SeedGenericCurve (seedDifferentialNumerator a) := by
    rw [seedTraceScalar, he, map_smul, smul_eq_mul]
  rw [ht, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ seedProjectionParameter_ne_zero,
    one_pow, one_mul]

/-- The last spatial coordinate is the primitive element in the certified fiber at zero. -/
def seedAffinePrimitive : SeedCurveAffine0 :=
  seedAffineMap (QcrSeedTraceST.curveMap (MvPolynomial.X 5))

/-- The integral affine basis with its cardinality made explicit. -/
def seedAffineBasis80 : Module.Basis (Fin 80) (Polynomial SeedField) SeedCurveAffine0 :=
  seedAffineBasis.reindex (Fintype.equivFinOfCardEq artinianBasisIndex_card)

/-- The certified monogenic fiber basis, indexed by `Fin 80`. -/
def seedRootPowerBasis : Module.Basis (Fin 80) SeedPointField FiberRoot :=
  (AdjoinRoot.powerBasis' fiberPolynomial_monic).basis.reindex
    (finCongr fiberPolynomial_natDegree)

theorem seedRootPowerBasis_apply (i : Fin 80) :
    seedRootPowerBasis i = fiberPrimitive ^ (i : ℕ) := by
  change ((AdjoinRoot.powerBasis' fiberPolynomial_monic).basis.reindex
    (finCongr fiberPolynomial_natDegree)) i = _
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- Powers of the primitive element are already a basis in the fiber at zero. -/
def seedPointPowerBasis : Module.Basis (Fin 80) SeedPointField SeedPointCurve :=
  seedRootPowerBasis.map seedPointEquiv.symm.toLinearEquiv

theorem seedPointPowerBasis_apply (i : Fin 80) :
    seedPointPowerBasis i = seedPointMap seedAffinePrimitive ^ (i : ℕ) := by
  apply seedPointEquiv.injective
  rw [seedPointPowerBasis, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
    AlgEquiv.apply_symm_apply, seedRootPowerBasis_apply, map_pow]
  change fiberPrimitive ^ (i : ℕ) = seedPointToRoot (seedPointMap seedAffinePrimitive) ^ (i : ℕ)
  rw [seedPointToRoot_map, seedAffinePrimitive, seedAffineToRoot_X5]

/-- Polynomial coordinates of the eighty powers; no rational inverses are used here. -/
def seedPowerTransition : Matrix (Fin 80) (Fin 80) (Polynomial SeedField) :=
  seedAffineBasis80.toMatrix (fun j : Fin 80 ↦ seedAffinePrimitive ^ (j : ℕ))

def seedPointBasis80 : Module.Basis (Fin 80) SeedPointField SeedPointCurve :=
  seedAffineBasis80.baseChange SeedPointField

theorem seedPointBasis80_repr (z : SeedCurveAffine0) (i : Fin 80) :
    seedPointBasis80.repr (seedPointMap z) i = seedPointEval (seedAffineBasis80.repr z i) := by
  change (seedAffineBasis80.baseChange SeedPointField).repr
    ((1 : SeedPointField) ⊗ₜ[Polynomial SeedField] z) i = _
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

theorem seedPowerTransition_point :
    seedPowerTransition.map seedPointEval = seedPointBasis80.toMatrix seedPointPowerBasis := by
  ext i j
  change seedPointEval (seedAffineBasis80.repr (seedAffinePrimitive ^ (j : ℕ)) i) =
    seedPointBasis80.repr (seedPointPowerBasis j) i
  rw [seedPointPowerBasis_apply, ← map_pow, seedPointBasis80_repr]

private theorem seedPointEval_map_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial SeedField)) :
    seedPointEval M.det = (M.map seedPointEval).det :=
  seedPointEval.map_det M

private theorem seedGenericEval_map_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial SeedField)) :
    algebraMap (Polynomial SeedField) SeedFunctionField M.det =
      (M.map (algebraMap (Polynomial SeedField) SeedFunctionField)).det :=
  (algebraMap (Polynomial SeedField) SeedFunctionField).map_det M

theorem seedPowerTransition_det_at_zero_ne_zero :
    seedPointEval seedPowerTransition.det ≠ 0 := by
  have h := seedPointBasis80.isUnit_det seedPointPowerBasis
  rw [Module.Basis.det_apply, ← seedPowerTransition_point, ← seedPointEval_map_det] at h
  exact h.ne_zero

theorem seedPowerTransition_det_ne_zero : seedPowerTransition.det ≠ 0 := by
  intro h
  apply seedPowerTransition_det_at_zero_ne_zero
  rw [h, map_zero]

/-- The same primitive element on the generic seed curve. -/
def seedGenericPrimitive : SeedGenericCurve := seedAffineToGeneric seedAffinePrimitive

def seedGenericBasis80 : Module.Basis (Fin 80) SeedFunctionField SeedGenericCurve :=
  seedAffineBasis80.baseChange SeedFunctionField

theorem seedGenericBasis80_repr (z : SeedCurveAffine0) (i : Fin 80) :
    seedGenericBasis80.repr (seedAffineToGeneric z) i =
      algebraMap (Polynomial SeedField) SeedFunctionField (seedAffineBasis80.repr z i) := by
  change (seedAffineBasis80.baseChange SeedFunctionField).repr
    ((1 : SeedFunctionField) ⊗ₜ[Polynomial SeedField] z) i = _
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

theorem seedPowerTransition_generic :
    seedPowerTransition.map (algebraMap (Polynomial SeedField) SeedFunctionField) =
      seedGenericBasis80.toMatrix (fun j : Fin 80 ↦ seedGenericPrimitive ^ (j : ℕ)) := by
  ext i j
  change algebraMap (Polynomial SeedField) SeedFunctionField
      (seedAffineBasis80.repr (seedAffinePrimitive ^ (j : ℕ)) i) =
    seedGenericBasis80.repr (seedAffineToGeneric seedAffinePrimitive ^ (j : ℕ)) i
  rw [← map_pow, seedGenericBasis80_repr]

theorem seedGenericPowers_isBasis :
    LinearIndependent SeedFunctionField (fun i : Fin 80 ↦ seedGenericPrimitive ^ (i : ℕ)) ∧
      Submodule.span SeedFunctionField
        (Set.range (fun i : Fin 80 ↦ seedGenericPrimitive ^ (i : ℕ))) = ⊤ := by
  apply seedGenericBasis80.is_basis_iff_det.mpr
  rw [Module.Basis.det_apply, ← seedPowerTransition_generic, ← seedGenericEval_map_det]
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact seedPowerTransition_det_ne_zero
    ((IsFractionRing.injective (Polynomial SeedField) SeedFunctionField)
      (h.trans (map_zero (algebraMap (Polynomial SeedField) SeedFunctionField)).symm))

/-- An explicit power basis of the generic curve, replacing the chosen homogeneous lifts. -/
def seedGenericPowerBasis : PowerBasis SeedFunctionField SeedGenericCurve where
  gen := seedGenericPrimitive
  dim := 80
  basis := Module.Basis.mk seedGenericPowers_isBasis.1 seedGenericPowers_isBasis.2.ge
  basis_eq_pow i := Module.Basis.mk_apply _ _ i

def seedPointPivotInverse : Dense :=
  [108, 52, 77, 42, 61, 75, 83, 4, 18, 32, 67, 81, 18, 93, 85, 57, 54, 33, 102, 91,
    37, 16, 23, 73, 34, 28, 30, 27, 67, 11, 57, 3, 76, 102, 4, 30, 84, 95, 47, 83,
    0, 20, 57, 72, 59, 71, 70, 64, 93, 88, 29, 51, 89, 65, 100, 19, 97, 16, 105, 59,
    29, 101, 84, 58, 5, 16, 89, 14, 37, 45, 23, 80, 8, 76, 87, 57, 51, 12, 94, 26]

def seedPointPivotQuotient : Dense :=
  [46, 95, 15, 68, 27, 57, 33, 23, 107, 75, 50, 89, 4, 85, 20, 68, 92, 108, 34, 5,
    79, 37, 104, 19, 73, 70, 16, 70, 36, 68, 10, 72, 68, 19, 77, 12, 12, 104, 62, 3,
    62, 101, 13, 0, 34, 58, 94, 72, 41, 21, 103, 18, 77, 44, 13, 86, 2, 64, 6, 11,
    21, 49, 99, 108, 37, 52, 94, 99, 46, 97, 95, 105, 36, 93, 51, 97, 8, 5, 55, 53,
    104, 100, 67, 39, 89, 14, 34, 16, 43, 59, 1, 52, 95, 8, 78, 64, 97, 28, 16, 20,
    34, 21, 0, 31, 91, 31, 93, 47, 3, 55, 92, 43, 44, 0, 10, 85, 64, 4, 54, 58,
    25, 45, 96, 97, 30, 74, 64, 104, 76, 79, 43, 102, 12, 16, 74, 25, 67, 53, 41, 35,
    9, 19, 46, 42, 58, 18, 11, 99, 41, 52, 28, 84, 67, 54, 3, 51, 32, 24]

theorem seedPointPivotInverse_check :
    denseCheckZero (denseAdd (denseMulFast 6 fiberB01 seedPointPivotInverse)
      (denseNeg (denseAdd [1] (denseMulFast 6 fiberPolynomialCoeffs
        seedPointPivotQuotient)))) = true := by
  decide +kernel

/-- The chosen Pfaffian pivot is invertible in the certified fiber. -/
theorem seedPointPivot_isUnit : IsUnit (fiberRootMk (densePoly fiberB01)) := by
  have h := denseCheckZero_sound _ seedPointPivotInverse_check
  rw [densePoly_add, densePoly_neg, densePoly_add, densePoly_mulFast,
    densePoly_mulFast] at h
  have hp : densePoly fiberB01 * densePoly seedPointPivotInverse =
      1 + fiberPolynomial * densePoly seedPointPivotQuotient := by
    apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg, densePoly_single, Nat.cast_one, map_one, fiberPolynomial] using h
  apply isUnit_iff_exists_inv.mpr
  refine ⟨fiberRootMk (densePoly seedPointPivotInverse), ?_⟩
  rw [← map_mul, hp, map_add, map_mul, map_one]
  have hf : fiberRootMk fiberPolynomial = 0 := AdjoinRoot.mk_self
  rw [hf, zero_mul, add_zero]

/-- The pivot used for the three-equation Pfaffian chart, in the actual affine ring. -/
def seedAffinePfaffianPivot : SeedCurveAffine0 :=
  seedAffineMap (QcrSeedTraceST.curveMap
    (MvPolynomial.map (Int.castRingHom SeedField) (seedB 0 1)))

theorem seedAffineToRoot_pivot :
    seedAffineToRoot seedAffinePfaffianPivot = fiberRootMk (densePoly fiberB01) := by
  rw [seedAffinePfaffianPivot, seedAffineToRoot_mk, seedCurveToRoot_mk]
  change fiberRootMk (fiberPolyEval109 (MvPolynomial.map (Int.castRingHom SeedField)
    (seedB 0 1))) = _
  rw [fiberPolyEval109_map, ← fiberBComputed_sound 0 1 (by decide)]
  rfl

theorem seedPointMap_pivot_isUnit : IsUnit (seedPointMap seedAffinePfaffianPivot) := by
  apply (isUnit_map_iff seedPointEquiv _).mp
  change IsUnit (seedPointToRoot (seedPointMap seedAffinePfaffianPivot))
  rw [seedPointToRoot_map, seedAffineToRoot_pivot]
  exact seedPointPivot_isUnit

/-- Multiplication matrices specialize entry by entry in the base-changed basis. -/
theorem leftMulMatrix_baseChange {R S A ι : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (z : A) :
    (algebraMap R S).mapMatrix (Algebra.leftMulMatrix b z) =
      Algebra.leftMulMatrix (b.baseChange S) ((1 : S) ⊗ₜ[R] z) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

/-- A unit in the fiber at zero is a unit after passing to the generic seed fiber. -/
theorem seedGeneric_isUnit_of_point (z : SeedCurveAffine0)
    (hz : IsUnit (seedPointMap z)) : IsUnit (seedAffineToGeneric z) := by
  let M := Algebra.leftMulMatrix seedAffineBasis80 z
  have hp : M.map seedPointEval = Algebra.leftMulMatrix seedPointBasis80
      (seedPointMap z) := by
    ext i j
    change seedPointEval ((Algebra.leftMulMatrix seedAffineBasis80 z) i j) =
      (Algebra.leftMulMatrix seedPointBasis80 (seedPointMap z)) i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
      ← seedPointBasis80_repr, map_mul]
    exact congrArg (fun x ↦ seedPointBasis80.repr (seedPointMap z * x) i)
      (Module.Basis.baseChange_apply SeedPointField seedAffineBasis80 j).symm
  have hg : M.map (algebraMap (Polynomial SeedField) SeedFunctionField) =
      Algebra.leftMulMatrix seedGenericBasis80 (seedAffineToGeneric z) := by
    ext i j
    change algebraMap (Polynomial SeedField) SeedFunctionField
        ((Algebra.leftMulMatrix seedAffineBasis80 z) i j) =
      (Algebra.leftMulMatrix seedGenericBasis80 (seedAffineToGeneric z)) i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
      ← seedGenericBasis80_repr, map_mul]
    exact congrArg (fun x ↦ seedGenericBasis80.repr (seedAffineToGeneric z * x) i)
      (Module.Basis.baseChange_apply SeedFunctionField seedAffineBasis80 j).symm
  have hpu := hz.map (Algebra.leftMulMatrix seedPointBasis80)
  have hd : M.det ≠ 0 := by
    intro h
    have hz' : (Algebra.leftMulMatrix seedPointBasis80 (seedPointMap z)).det = 0 := by
      rw [← hp, ← seedPointEval_map_det, h, map_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hpu).ne_zero hz'
  have hgu : IsUnit (Algebra.leftMulMatrix seedGenericBasis80 (seedAffineToGeneric z)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← hg, ← seedGenericEval_map_det]
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact hd ((IsFractionRing.injective (Polynomial SeedField) SeedFunctionField)
      (h.trans (map_zero (algebraMap (Polynomial SeedField) SeedFunctionField)).symm))
  apply (Algebra.lmul_isUnit_iff (R := SeedFunctionField)).mp
  exact (LinearMap.isUnit_toMatrix_iff seedGenericBasis80).mp hgu

/-- The Pfaffian pivot can be cancelled in the actual generic seed algebra. -/
theorem seedGenericPfaffianPivot_isUnit :
    IsUnit (seedAffineToGeneric seedAffinePfaffianPivot) :=
  seedGeneric_isUnit_of_point seedAffinePfaffianPivot seedPointMap_pivot_isUnit

end QcrSeedTraceTheorem

end

end
