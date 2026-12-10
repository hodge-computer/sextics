import Proposal.QcrGysinBTCoherentGysin
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Descent of coherent four-normal fractions to quotient differential forms

Surjective algebra maps induce surjections on differential forms. For the ideal
spanned by four equations, the degree-three kernel is exactly `liftRelations`.
The proof constructs the degree-one quotient presentation using the universal
Kähler derivation and descends alternating maps to obtain the exterior cube.
Consequently `coherentLocalGysinOnQuotient` is defined on the actual quotient's
three-forms and agrees with both frozen localized logarithmic wedge formulas.

The universal supported-divisor normalization and compatibility with the curve's
two-open lift are not established in this module.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrPfaffianFamily (PfaffianField)
open QcrGysinBTFourNormal
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] curveClass finiteCurveTrace

open QcrGysinBTCoherentGysin QcrGysinBTMonicFractions

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap

namespace QcrGysinBTCoherentGysinClose

section AlternatingDescent

variable {R M N P : Type} [CommRing R]
variable [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module R N] [Module R P]

private theorem alternating_eq_of_comp_eq {n : ℕ} (q : M →ₗ[R] N)
    (F : M [⋀^Fin n]→ₗ[R] P)
    (hF : ∀ v i x, q x = 0 → F (Function.update v i x) = 0)
    (v w : Fin n → M) (hvw : ∀ i, q (v i) = q (w i)) : F v = F w := by
  classical
  apply sub_eq_zero.mp
  have h := F.toMultilinearMap.map_sub_map_piecewise v w Finset.univ
  simp only [Finset.piecewise_univ] at h
  change F.toMultilinearMap v - F.toMultilinearMap w = 0
  rw [h]
  apply Finset.sum_eq_zero
  intro i _
  let u := fun j ↦ if j ∈ Finset.univ → j < i then v j
    else if i = j then v j - w j else w j
  have hu : u i = v i - w i := by simp [u]
  change F u = 0
  rw [← Function.update_eq_self i u, hu]
  exact hF u i (v i - w i) (by rw [map_sub, hvw, sub_self])

private def alternatingLiftValue {n : ℕ} (q : M →ₗ[R] N)
    (hq : Function.Surjective q) (F : M [⋀^Fin n]→ₗ[R] P) (v : Fin n → N) : P :=
  F (Function.surjInv hq ∘ v)

private theorem alternatingLiftValue_comp {n : ℕ} (q : M →ₗ[R] N)
    (hq : Function.Surjective q) (F : M [⋀^Fin n]→ₗ[R] P)
    (hF : ∀ v i x, q x = 0 → F (Function.update v i x) = 0) (v : Fin n → M) :
    alternatingLiftValue q hq F (q ∘ v) = F v := by
  exact alternating_eq_of_comp_eq q F hF _ _
    (fun i ↦ Function.rightInverse_surjInv hq (q (v i)))

private def alternatingDesc {n : ℕ} (q : M →ₗ[R] N)
    (hq : Function.Surjective q) (F : M [⋀^Fin n]→ₗ[R] P)
    (hF : ∀ v i x, q x = 0 → F (Function.update v i x) = 0) :
    N [⋀^Fin n]→ₗ[R] P where
  toFun := alternatingLiftValue q hq F
  map_update_add' v i x y := by
    obtain ⟨u, rfl⟩ := hq.comp_left v
    obtain ⟨x, rfl⟩ := hq x
    obtain ⟨y, rfl⟩ := hq y
    simp only [← map_add, ← Function.comp_update,
      alternatingLiftValue_comp q hq F hF, F.map_update_add]
  map_update_smul' v i a x := by
    obtain ⟨u, rfl⟩ := hq.comp_left v
    obtain ⟨x, rfl⟩ := hq x
    simp only [← map_smul, ← Function.comp_update,
      alternatingLiftValue_comp q hq F hF, F.map_update_smul, RingHom.id_apply]
  map_eq_zero_of_eq' v i j hv hij := by
    exact F.map_eq_zero_of_eq _ (congrArg (Function.surjInv hq) hv) hij

end AlternatingDescent

section QuotientForms

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B]

theorem kaehlerMap_surjective (g : A →ₐ[K] B) (hg : Function.Surjective g) :
    Function.Surjective (kaehlerMap g) := by
  let : Algebra A B := g.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k ↦ (g.commutes k).symm
  exact KaehlerDifferential.map_surjective_of_surjective K K A B hg

/-- Surjective algebra maps induce surjections on differential forms in every degree. -/
theorem deRhamMap_surjective (g : A →ₐ[K] B) (hg : Function.Surjective g) (p : ℕ) :
    Function.Surjective (deRhamMap g p) := by
  classical
  intro omega
  have hmem : omega ∈ Submodule.span B
      (Set.range (exteriorPower.ιMulti B p (M := KaehlerDifferential K B))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hmem using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    choose u hu using fun i ↦ kaehlerMap_surjective g hg (v i)
    exact ⟨exteriorPower.ιMulti A p u, (deRhamMap_ιMulti K A g p u).trans
      (congrArg (exteriorPower.ιMulti B p) (funext hu))⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | smul b w _ hw =>
    obtain ⟨a, rfl⟩ := hg b
    obtain ⟨u, rfl⟩ := hw
    exact ⟨a • u, deRhamMap_smul g p a u⟩

/-- In particular, quotient three-forms always have ambient lifts. -/
theorem deRhamMap_quotient_surjective (I : Ideal A) (p : ℕ) :
    Function.Surjective (deRhamMap (Ideal.Quotient.mkₐ K I) p) :=
  deRhamMap_surjective _ (Ideal.Quotient.mk_surjective) p

private def conormalRelations (f : Fin 4 → A) : Submodule A (KaehlerDifferential K A) :=
  Submodule.span A
    ({w | ∃ a ∈ Ideal.span (Set.range f), ∃ eta : KaehlerDifferential K A, w = a • eta} ∪
      Set.range (fun i ↦ KaehlerDifferential.D K A (f i)))

private theorem conormalRelations_smul (f : Fin 4 → A) (a : A)
    (ha : a ∈ Ideal.span (Set.range f)) (eta : KaehlerDifferential K A) :
    a • eta ∈ conormalRelations (K := K) f :=
  Submodule.subset_span (Or.inl ⟨a, ha, eta, rfl⟩)

private theorem conormalRelations_D (f : Fin 4 → A) (a : A)
    (ha : a ∈ Ideal.span (Set.range f)) :
    KaehlerDifferential.D K A a ∈ conormalRelations f := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  | zero => simpa only [map_zero] using (conormalRelations (K := K) f).zero_mem
  | add a b _ _ ha hb =>
    simpa only [map_add] using (conormalRelations f).add_mem ha hb
  | smul a b hb hdb =>
    change KaehlerDifferential.D K A (a * b) ∈ _
    rw [Derivation.leibniz]
    exact (conormalRelations f).add_mem
      ((conormalRelations f).smul_mem a hdb) (conormalRelations_smul f b hb _)

private abbrev ConormalQuotient (f : Fin 4 → A) :=
  KaehlerDifferential K A ⧸ conormalRelations (K := K) f

private theorem conormalQuotient_torsion (f : Fin 4 → A) :
    Module.IsTorsionBySet A (ConormalQuotient (K := K) f) (Ideal.span (Set.range f)) := by
  intro w a
  induction w using Submodule.Quotient.induction_on with
  | H w =>
    change (conormalRelations f).mkQ (a.val • w) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (conormalRelations_smul f a.val a.property w)

private instance conormalQuotientModule (f : Fin 4 → A) :
    Module (A ⧸ Ideal.span (Set.range f)) (ConormalQuotient (K := K) f) :=
  (conormalQuotient_torsion f).module

private instance conormalQuotientTower (f : Fin 4 → A) :
    IsScalarTower K (A ⧸ Ideal.span (Set.range f)) (ConormalQuotient (K := K) f) :=
  (conormalQuotient_torsion f).isScalarTower

private def quotientDifferentialLinear (f : Fin 4 → A) :
    (A ⧸ Ideal.span (Set.range f)) →ₗ[K] ConormalQuotient (K := K) f :=
  ((Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))).toLinearMap.liftOfSurjective
    Ideal.Quotient.mk_surjective)
    ⟨((conormalRelations f).mkQ.restrictScalars K).comp
      (KaehlerDifferential.D K A).toLinearMap, by
        intro a ha
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        exact conormalRelations_D f a (Ideal.Quotient.eq_zero_iff_mem.mp ha)⟩

private theorem quotientDifferentialLinear_mk (f : Fin 4 → A) (a : A) :
    quotientDifferentialLinear (K := K) f (Ideal.Quotient.mk _ a) =
      (conormalRelations f).mkQ (KaehlerDifferential.D K A a) :=
  LinearMap.equivOfSurjective_apply _ _

private def quotientDifferential (f : Fin 4 → A) :
    Derivation K (A ⧸ Ideal.span (Set.range f)) (ConormalQuotient (K := K) f) where
  toLinearMap := quotientDifferentialLinear f
  map_one_eq_zero' := by
    change quotientDifferentialLinear f (Ideal.Quotient.mk _ 1) = 0
    rw [quotientDifferentialLinear_mk, Derivation.map_one_eq_zero, map_zero]
  leibniz' a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    change quotientDifferentialLinear f (Ideal.Quotient.mk _ (a * b)) = _
    rw [quotientDifferentialLinear_mk, Derivation.leibniz, map_add, map_smul, map_smul]
    rw [quotientDifferentialLinear_mk, quotientDifferentialLinear_mk]
    rfl

private theorem quotientDifferential_lift_map (f : Fin 4 → A)
    (w : KaehlerDifferential K A) :
    (quotientDifferential f).liftKaehlerDifferential
      (kaehlerMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) w) =
      (conormalRelations (K := K) f).mkQ w := by
  have hmem : w ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hmem using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [kaehlerMap_D, Derivation.liftKaehlerDifferential_comp_D]
    exact quotientDifferentialLinear_mk f a
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a w _ hw =>
    rw [kaehlerMap_smul, map_smul, hw, map_smul]
    rfl

private theorem kaehlerMap_quotient_ker_le (f : Fin 4 → A) (w : KaehlerDifferential K A)
    (hw : kaehlerMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) w = 0) :
    w ∈ conormalRelations (K := K) f := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (conormalRelations f).mkQ w = 0
  rw [← quotientDifferential_lift_map, hw, map_zero]

private def quotientAlternating (f : Fin 4 → A) :
    (KaehlerDifferential K A) [⋀^Fin 3]→ₗ[A] (deRhamModule K A 3 ⧸ liftRelations f) :=
  (liftRelations f).mkQ.compAlternatingMap (exteriorPower.ιMulti A 3)

private theorem quotientAlternating_head (f : Fin 4 → A)
    (v : Fin 3 → KaehlerDifferential K A) (k : Fin 4)
    (hv : v 0 = KaehlerDifferential.D K A (f k)) : quotientAlternating f v = 0 := by
  have heq : exteriorPower.ιMulti A 3 v = deRhamWedge K A 1 2
      (normalDifferential f k) (exteriorPower.ιMulti A 2 (fun i ↦ v i.succ)) := by
    apply Subtype.ext
    simp only [exteriorPower.ιMulti_apply_coe, deRhamWedge_coe, normalDifferential,
      ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one, hv]
    rfl
  change (liftRelations f).mkQ (exteriorPower.ιMulti A 3 v) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [heq]
  exact Submodule.subset_span (Or.inr ⟨k, _, rfl⟩)

private theorem quotientAlternating_normal (f : Fin 4 → A)
    (v : Fin 3 → KaehlerDifferential K A) (i : Fin 3) (k : Fin 4) :
    quotientAlternating f (Function.update v i (KaehlerDifferential.D K A (f k))) = 0 := by
  classical
  let w := Function.update v i (KaehlerDifferential.D K A (f k))
  have h := quotientAlternating_head f (w ∘ Equiv.swap 0 i) k (by simp [w])
  rw [AlternatingMap.map_perm] at h
  exact (smul_eq_zero_iff_eq (Equiv.Perm.sign (Equiv.swap 0 i))).mp h

private theorem quotientAlternating_conormal (f : Fin 4 → A)
    (v : Fin 3 → KaehlerDifferential K A) (i : Fin 3) (w : KaehlerDifferential K A)
    (hw : w ∈ conormalRelations f) : quotientAlternating f (Function.update v i w) = 0 := by
  classical
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨a, ha, eta, rfl⟩ | ⟨k, rfl⟩
    · rw [AlternatingMap.map_update_smul]
      change (liftRelations f).mkQ (a • exteriorPower.ιMulti A 3 (Function.update v i eta)) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span (Or.inl ⟨a, ha, _, rfl⟩))
    · exact quotientAlternating_normal f v i k
  | zero => exact (quotientAlternating f).map_coord_zero i (Function.update_self i 0 v)
  | add x y _ _ hx hy =>
    rw [AlternatingMap.map_update_add, hx, hy, add_zero]
  | smul a w _ hw =>
    rw [AlternatingMap.map_update_smul, hw, smul_zero]

private theorem quotientForms_torsion (f : Fin 4 → A) :
    Module.IsTorsionBySet A (deRhamModule K A 3 ⧸ liftRelations f)
      (Ideal.span (Set.range f)) := by
  intro w a
  induction w using Submodule.Quotient.induction_on with
  | H w =>
    change (liftRelations f).mkQ (a.val • w) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (Or.inl ⟨a.val, a.property, w, rfl⟩))

private instance quotientFormsModule (f : Fin 4 → A) :
    Module (A ⧸ Ideal.span (Set.range f)) (deRhamModule K A 3 ⧸ liftRelations f) :=
  (quotientForms_torsion f).module

private instance quotientFormsTower (f : Fin 4 → A) :
    IsScalarTower K (A ⧸ Ideal.span (Set.range f)) (deRhamModule K A 3 ⧸ liftRelations f) :=
  (quotientForms_torsion f).isScalarTower

private def quotientAlternatingDescA (f : Fin 4 → A) :
    (KaehlerDifferential K (A ⧸ Ideal.span (Set.range f))) [⋀^Fin 3]→ₗ[A]
      (deRhamModule K A 3 ⧸ liftRelations f) :=
  alternatingDesc (KaehlerDifferential.map K K A (A ⧸ Ideal.span (Set.range f)))
    (KaehlerDifferential.map_surjective_of_surjective K K A _ Ideal.Quotient.mk_surjective)
    (quotientAlternating f) (fun v i w hw ↦
      quotientAlternating_conormal f v i w (kaehlerMap_quotient_ker_le f w hw))

private def quotientAlternatingDesc (f : Fin 4 → A) :
    (KaehlerDifferential K (A ⧸ Ideal.span (Set.range f)))
      [⋀^Fin 3]→ₗ[A ⧸ Ideal.span (Set.range f)]
      (deRhamModule K A 3 ⧸ liftRelations f) where
  toFun := quotientAlternatingDescA f
  map_update_add' v i x y := (quotientAlternatingDescA f).map_update_add v i x y
  map_update_smul' v i a w := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change quotientAlternatingDescA f (Function.update v i (a • w)) =
      a • quotientAlternatingDescA f (Function.update v i w)
    exact (quotientAlternatingDescA f).map_update_smul v i a w
  map_eq_zero_of_eq' := (quotientAlternatingDescA f).map_eq_zero_of_eq

private def quotientFormsInverse (f : Fin 4 → A) :
    deRhamModule K (A ⧸ Ideal.span (Set.range f)) 3 →ₗ[A ⧸ Ideal.span (Set.range f)]
      (deRhamModule K A 3 ⧸ liftRelations f) :=
  exteriorPower.alternatingMapLinearEquiv (quotientAlternatingDesc f)

private theorem quotientFormsInverse_map (f : Fin 4 → A) (theta : deRhamModule K A 3) :
    quotientFormsInverse f
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) =
      (liftRelations f).mkQ theta := by
  have hmem : theta ∈ Submodule.span A
      (Set.range (exteriorPower.ιMulti A 3 (M := KaehlerDifferential K A))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hmem using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [deRhamMap_ιMulti]
    change exteriorPower.alternatingMapLinearEquiv (quotientAlternatingDesc f) _ = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact alternatingLiftValue_comp
      (KaehlerDifferential.map K K A (A ⧸ Ideal.span (Set.range f))) _
      (quotientAlternating f) (fun v i w hw ↦
        quotientAlternating_conormal f v i w (kaehlerMap_quotient_ker_le f w hw)) v
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a w _ hw =>
    rw [deRhamMap_smul, map_smul, hw, map_smul]
    rfl

/-- Every relation between ambient lifts is an ideal or conormal relation. -/
theorem deRhamMap_quotient_ker_le_liftRelations (f : Fin 4 → A) :
    LinearMap.ker (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3) ≤
      (liftRelations (K := K) f).restrictScalars K := by
  intro theta htheta
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (liftRelations f).mkQ theta = 0
  rw [← quotientFormsInverse_map, LinearMap.mem_ker.mp htheta, map_zero]

private theorem deRhamMap_normalDifferential (f : Fin 4 → A) (i : Fin 4) :
    deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 1
      (normalDifferential f i) = 0 := by
  have hi : Ideal.Quotient.mk (Ideal.span (Set.range f)) (f i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  apply Subtype.ext
  simp only [normalDifferential, deRhamMap_ιMulti, kaehlerMap_D,
    Ideal.Quotient.mkₐ_eq_mk, hi, map_zero, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
    ZeroMemClass.coe_zero]

/-- Ideal and conormal relations are exactly the kernel of quotient three-forms. -/
theorem deRhamMap_quotient_ker (f : Fin 4 → A) :
    LinearMap.ker (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3) =
      (liftRelations (K := K) f).restrictScalars K := by
  apply le_antisymm (deRhamMap_quotient_ker_le_liftRelations f)
  intro theta htheta
  induction htheta using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨a, ha, eta, rfl⟩ | ⟨i, eta, rfl⟩
    · change deRhamMap _ 3 (a • eta) = 0
      rw [deRhamMap_smul]
      change Ideal.Quotient.mk _ a • _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
    · change deRhamMap _ 3 (deRhamWedge K A 1 2 (normalDifferential f i) eta) = 0
      rw [deRhamMap_wedge _ 1 2, deRhamMap_normalDifferential]
      exact LinearMap.congr_fun (map_zero (deRhamWedge K _ 1 2)) _
  | zero => exact map_zero _
  | add x y _ _ hx hy => exact (map_add _ x y).trans (by rw [hx, hy, add_zero])
  | smul a w _ hw =>
    change deRhamMap _ 3 (a • w) = 0
    rw [deRhamMap_smul, LinearMap.mem_ker.mp hw, smul_zero]

/-- The coherent local Gysin map on the actual quotient's three-forms. -/
def coherentLocalGysinOnQuotient (f : Fin 4 → A) :
    deRhamModule K (A ⧸ Ideal.span (Set.range f)) 3 →ₗ[K]
      GenFrac (deRhamModule K A 7) f :=
  ((coherentLocalGysinQuotient f).restrictScalars K).comp
    ((quotientFormsInverse f).restrictScalars K)

/-- Evaluation on any ambient lift agrees with the ordered coherent fraction. -/
theorem coherentLocalGysinOnQuotient_map (f : Fin 4 → A) (theta : deRhamModule K A 3) :
    coherentLocalGysinOnQuotient f
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) =
      coherentLocalGysin f theta := by
  change coherentLocalGysinQuotient f (quotientFormsInverse f _) = _
  rw [quotientFormsInverse_map, coherentLocalGysinQuotient_mk]

/-- The quotient-form map is uniquely determined by its value on ambient lifts. -/
theorem coherentLocalGysinOnQuotient_unique (f : Fin 4 → A)
    (G : deRhamModule K (A ⧸ Ideal.span (Set.range f)) 3 →ₗ[K]
      GenFrac (deRhamModule K A 7) f)
    (hG : ∀ theta, G (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) =
      coherentLocalGysin f theta) : G = coherentLocalGysinOnQuotient f := by
  ext omega
  obtain ⟨theta, rfl⟩ := deRhamMap_quotient_surjective (Ideal.span (Set.range f)) 3 omega
  rw [hG, coherentLocalGysinOnQuotient_map]

/-- The localized ordered logarithmic wedge realizes the quotient-form map. -/
theorem localized_log_wedge_eq_coherentLocalGysinOnQuotient (f : Fin 4 → A)
    (theta : deRhamModule K A 3) :
    localizedTopFormToFraction f
      (deRhamWedge K (NormalLocalization f) 3 4
        (deRhamMap (IsScalarTower.toAlgHom K A (NormalLocalization f)) 3 theta)
        (regularImmersionTheta (K := K) (localizedNormalUnit f))) =
      coherentLocalGysinOnQuotient f
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) := by
  rw [coherentLocalGysinOnQuotient_map]
  exact localized_log_wedge_eq_coherentLocalGysin f theta

/-- The normals-first localized wedge has the same quotient-form fraction. -/
theorem localized_log_cup_eq_coherentLocalGysinOnQuotient (f : Fin 4 → A)
    (theta : deRhamModule K A 3) :
    localizedTopFormToFraction f
      (deRhamWedge K (NormalLocalization f) 4 3
        (regularImmersionTheta (K := K) (localizedNormalUnit f))
        (deRhamMap (IsScalarTower.toAlgHom K A (NormalLocalization f)) 3 theta)) =
      coherentLocalGysinOnQuotient f
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) := by
  rw [coherentLocalGysinOnQuotient_map]
  exact localized_log_cup_eq_coherentLocalGysin f theta

end QuotientForms

end QcrGysinBTCoherentGysinClose
