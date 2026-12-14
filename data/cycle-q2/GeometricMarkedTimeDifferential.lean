import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits KaehlerDifferential
open scoped TensorProduct

namespace CycleQ2MarkedTimeDifferential

/-- Under an injective coefficient change, the natural map on one-forms of a
smooth affine algebra is injective on the base-changed chart. -/
theorem injective_base_change (R K A B : Type*) [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [Algebra R K] [Algebra R A] [Algebra R B]
    [Algebra K B] [Algebra A B] [IsScalarTower R K B] [IsScalarTower R A B]
    [Algebra.IsPushout R K A B] [FaithfulSMul R K] [Algebra.Smooth R A] :
    Function.Injective (KaehlerDifferential.map R K A B) := by
  let := Module.Flat.trans R A Ω[A⁄R]
  intro x y h
  apply Module.Flat.tensorProduct_mk_injective R Ω[A⁄R] K
  apply (tensorKaehlerEquivBase R K A B).injective
  simpa only [TensorProduct.mk_apply, tensorKaehlerEquivBase_tmul, one_smul] using h

/-- A dense affine étale restriction preserves one-forms of a smooth algebra. -/
theorem injective_etale_restriction (K A B : Type*) [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FormallyEtale A B] [FaithfulSMul A B] [Algebra.Smooth K A] :
    Function.Injective (KaehlerDifferential.map K K A B) := by
  intro x y h
  apply Module.Flat.tensorProduct_mk_injective A Ω[A⁄K] B
  apply (tensorKaehlerEquivOfFormallyEtale K A B).injective
  simpa only [TensorProduct.mk_apply, tensorKaehlerEquivOfFormallyEtale_apply,
    mapBaseChange_tmul, one_smul] using h

variable {R : Type} [CommRing R] [IsDomain R] {X : Scheme}
    (p : X ⟶ Spec (CommRingCat.of R)) (U : X.Opens)

/-- The coefficient algebra on the actual sections of an affine open of the time scheme. -/
@[instance_reducible] def chartAlgebra : Algebra R Γ(X, U) :=
  ((p.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- On an affine chart of a smooth time scheme, passage to the fiber over the
generic coefficient field preserves differentials. -/
theorem affine_time_injective [Smooth p] (hU : IsAffineOpen U) :
    letI := chartAlgebra p U
    let K := FractionRing R
    Function.Injective (KaehlerDifferential.map R K Γ(X, U) (Γ(X, U) ⊗[R] K)) := by
  let := chartAlgebra p U
  let K := FractionRing R
  let : Algebra.Smooth R Γ(X, U) :=
    RingHom.Smooth.comp
      (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv))
      (p.smooth_appLE (isAffineOpen_top _) hU (by simp))
  let : Algebra.IsPushout R K Γ(X, U) (Γ(X, U) ⊗[R] K) := Algebra.IsPushout.symm inferInstance
  exact injective_base_change R K Γ(X, U) _

/-- On the pullback of an open of the incidence scheme along a coefficient
slice, a differential detected by a marked tangent remains nonzero over the
generic point of the slice. -/
theorem marked_time_generic {Y P : Scheme} (f : P ⟶ Y) [Smooth f]
    (i : Spec (CommRingCat.of R) ⟶ Y) (V : P.Opens)
    (U : (Limits.pullback i (V.ι ≫ f) : Scheme).Opens) (hU : IsAffineOpen U) :
    let p := Limits.pullback.fst i (V.ι ≫ f)
    let A := Γ(Limits.pullback i (V.ι ≫ f), U)
    letI := chartAlgebra p U
    let K := FractionRing R
    ∀ {M : Type} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
      (v : Derivation R A M) (ω : Ω[A⁄R]),
      v.liftKaehlerDifferential ω ≠ 0 →
      KaehlerDifferential.map R K A (A ⊗[R] K) ω ≠ 0 := by
  let p := Limits.pullback.fst i (V.ι ≫ f)
  let := chartAlgebra p U
  dsimp only
  intro M _ _ _ _ v ω h
  exact (map_ne_zero_iff _ (affine_time_injective p U hU)).mpr
    (fun hw => h (hw ▸ map_zero _))

/-- The geometric dense-open hypotheses on the common time chart imply
that restriction injects on one-forms of the generic coefficient fiber. -/
theorem dense_affine_open_injective
    (K A B : Type) [CommRing K] [CommRing A] [CommRing B] [IsReduced A]
    [Algebra K A] [Algebra A B] [Algebra K B] [IsScalarTower K A B] [Algebra.Smooth K A]
    [IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    Function.Injective (KaehlerDifferential.map K K A B) := by
  let φ := algebraMap A B
  let j := Spec.map (CommRingCat.ofHom φ)
  have h : RingHom.ker φ ≤ nilradical A :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).mp j.denseRange
  have := (faithfulSMul_iff_algebraMap_injective A B).mpr
    ((RingHom.injective_iff_ker_eq_bot φ).mpr (le_antisymm
      (h.trans_eq ((nilradical_eq_zero A).trans Ideal.zero_eq_bot)) bot_le))
  let : Algebra.Etale A B := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp (inferInstance : Etale j))
  exact injective_etale_restriction K A B

omit [IsDomain R] in
/-- The tensor algebra used for the generic time differential represents
the scheme-theoretic generic fiber of the original affine open. -/
theorem affine_time_fiber_square (hU : IsAffineOpen U) :
    letI := chartAlgebra p U
    let A := Γ(X, U)
    let K := FractionRing R
    let B := A ⊗[R] K
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hU.isoSpec.inv)
      (Spec.map (CommRingCat.ofHom (algebraMap K B))) (U.ι ≫ p)
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  let := chartAlgebra p U
  let A := Γ(X, U)
  let K := FractionRing R
  have hle : U ≤ p ⁻¹ᵁ ⊤ := by simp
  have hc : Spec.map (CommRingCat.ofHom (algebraMap R A)) = hU.fromSpec ≫ p := by
    change Spec.map ((Scheme.ΓSpecIso _).inv ≫ p.appLE ⊤ U hle) = _
    rw [Spec.map_comp, ← IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _) hU hle,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A K)
  refine sq.of_iso (Iso.refl _) hU.isoSpec.symm (Iso.refl _) (Iso.refl _)
    (by simp) (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) ?_ (by simp)
  simpa only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, IsAffineOpen.fromSpec, Category.assoc] using hc

end CycleQ2MarkedTimeDifferential

#print axioms CycleQ2MarkedTimeDifferential.affine_time_injective
#print axioms CycleQ2MarkedTimeDifferential.injective_etale_restriction

#print axioms CycleQ2MarkedTimeDifferential.marked_time_generic

#print axioms CycleQ2MarkedTimeDifferential.dense_affine_open_injective

#print axioms CycleQ2MarkedTimeDifferential.affine_time_fiber_square
