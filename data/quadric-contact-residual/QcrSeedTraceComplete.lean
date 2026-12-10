import Proposal.QcrSeedTraceFinal
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Derivation.MapCoeffs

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

set_option autoImplicit false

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
