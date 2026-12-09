import Proposal.GenericSemilinearExterior
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.IsTensorProduct

/-! Exact dependency extraction from the pinned aa6b96f proposal.
Public declaration names and declaration/proof bodies are retained.
This file changes module placement only; see recovery/contraction-extraction.
Prepared with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
noncomputable section

namespace CycleQ2ExteriorBaseChange

open TensorProduct Module
open scoped TensorProduct

variable {R S M I : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
  [LinearOrder I] (b : Basis I R M) (n : ℕ)

/-- Exterior scalar extension in the source and target exterior bases. -/
def comparison : (S ⊗[R] (⋀[R]^n M)) ≃ₗ[S] (⋀[S]^n (S ⊗[R] M)) :=
  ((b.exteriorPower n).baseChange S).repr.trans (((b.baseChange S).exteriorPower n).repr.symm)

theorem comparison_basis (J : Set.powersetCard I n) :
    comparison (S := S) b n (1 ⊗ₜ[R] b.exteriorPower n J) = (b.baseChange S).exteriorPower n J := by
  rw [← Basis.baseChange_apply,comparison,LinearEquiv.trans_apply,Basis.repr_self]
  exact ((b.baseChange S).exteriorPower n).repr_symm_single _ 1 |>.trans (one_smul _ _)

/-- Every wedge, not only an exterior basis element, has the expected image. -/
theorem comparison_wedge (v : Fin n → M) :
    comparison (S := S) b n (1 ⊗ₜ[R] exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti S n (fun i => (1 : S) ⊗ₜ[R] v i) := by
  let c := (b.baseChange S).exteriorPower n
  apply c.repr.injective
  apply Finsupp.ext
  intro J
  change ((c.repr (c.repr.symm (((b.exteriorPower n).baseChange S).repr _))) J) = _
  rw [LinearEquiv.apply_symm_apply,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
  change algebraMap R S (((b.exteriorPower n).repr (exteriorPower.ιMulti R n v)) J) =
    ((b.baseChange S).exteriorPower n).repr (exteriorPower.ιMulti S n (fun i => (1 : S) ⊗ₜ[R] v i)) J
  rw [exteriorPower.basis_repr_apply,exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti,exteriorPower.ιMultiDual_apply_ιMulti,RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply,Basis.coord_apply,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
  rfl

end CycleQ2ExteriorBaseChange

namespace CycleQ2ProductExteriorComponents

def extEquiv {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N) : (⋀[R]^n M) ≃ₗ[R] (⋀[R]^n N) :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap) (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp,LinearEquiv.comp_symm,exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp,LinearEquiv.symm_comp,exteriorPower.map_id])

end CycleQ2ProductExteriorComponents

namespace CycleQ2ProjectiveExteriorBaseChange
open Module TensorProduct
open scoped TensorProduct
open CycleQ2GeometricExteriorSheaf (exteriorMap exteriorMap_wedge)
open CycleQ2ProductExteriorComponents (extEquiv)
variable {R S M N P : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- Under a scalar extension, the ordinary R-linear map can be viewed as
semilinear for the algebra map. -/
def semi {L : Type} [AddCommGroup L] [Module R L] [Module S L] [IsScalarTower R S L]
    (f : M →ₗ[R] L) : M →ₛₗ[algebraMap R S] L where
  __ := f.toAddHom
  map_smul' c x := (f.map_smul c x).trans (IsScalarTower.algebraMap_smul S c (f x)).symm

/-- The alternating-power map before tensoring the source. -/
def raw (n : ℕ) {L : Type} [AddCommGroup L] [Module R L] [Module S L] [IsScalarTower R S L]
    (f : M →ₗ[R] L) : (⋀[R]^n M) →ₗ[R] (⋀[S]^n L) where
  __ := (exteriorMap (algebraMap R S) (semi (S := S) f) n).toAddMonoidHom
  map_smul' c x := ((exteriorMap (algebraMap R S) (semi (S := S) f) n).map_smulₛₗ c x).trans
    (IsScalarTower.algebraMap_smul S c _)

theorem raw_wedge (n : ℕ) {L : Type} [AddCommGroup L] [Module R L] [Module S L] [IsScalarTower R S L]
    (f : M →ₗ[R] L) (v : Fin n → M) :
    raw (S := S) n f (exteriorPower.ιMulti R n v) = exteriorPower.ιMulti S n (f ∘ v) :=
  exteriorMap_wedge (algebraMap R S) (semi (S := S) f) n v

def canonical (n : ℕ) : S ⊗[R] (⋀[R]^n M) →ₗ[S] (⋀[S]^n (S ⊗[R] M)) :=
  (TensorProduct.isBaseChange R (⋀[R]^n M) S).lift (raw (S := S) n (TensorProduct.mk R S M 1))

theorem canonical_wedge (n : ℕ) (v : Fin n → M) :
    canonical (S := S) n (1 ⊗ₜ[R] exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti S n (fun i => 1 ⊗ₜ[R] v i) := by
  change (TensorProduct.isBaseChange R _ S).lift _ (TensorProduct.mk R S _ 1 _) = _
  rw [IsBaseChange.lift_eq,raw_wedge]
  rfl

private theorem tensor_wedge_ext (n : ℕ) {L : Type} [AddCommGroup L] [Module S L]
    [Module R L] [IsScalarTower R S L] (f g : S ⊗[R] (⋀[R]^n M) →ₗ[S] L)
    (h : ∀ v : Fin n → M, f (1 ⊗ₜ[R] exteriorPower.ιMulti R n v) = g (1 ⊗ₜ[R] exteriorPower.ιMulti R n v)) :
    f = g := by
  apply (TensorProduct.isBaseChange R (⋀[R]^n M) S).algHom_ext'
  apply exteriorPower.linearMap_ext
  exact AlternatingMap.ext h

private abbrev sourceMap (n : ℕ) (f : M →ₗ[R] N) := (exteriorPower.map n f).baseChange S
private abbrev targetMap (n : ℕ) (f : M →ₗ[R] N) := exteriorPower.map n (f.baseChange S)

theorem canonical_natural (n : ℕ) (f : M →ₗ[R] N) (x : S ⊗[R] (⋀[R]^n M)) :
    canonical n (sourceMap (S := S) n f x) = targetMap (S := S) n f (canonical n x) := by
  have h : (canonical n).comp (sourceMap (S := S) n f) =
      (targetMap (S := S) n f).comp (canonical n) := by
    apply tensor_wedge_ext
    intro v
    simp only [LinearMap.comp_apply,sourceMap,targetMap,LinearMap.baseChange_tmul,
      exteriorPower.map_apply_ιMulti,canonical_wedge]
    rfl
  exact LinearMap.congr_fun h x

private theorem free_bijective (n : ℕ) {m : ℕ} (b : Basis (Fin m) R M) :
    Function.Bijective (canonical (R := R) (M := M) (S := S) n) := by
  have h : canonical (R := R) (S := S) n = (CycleQ2ExteriorBaseChange.comparison (S := S) b n).toLinearMap :=
    tensor_wedge_ext n _ _ (fun v => (canonical_wedge n v).trans (CycleQ2ExteriorBaseChange.comparison_wedge b n v).symm)
  rw [h]
  exact LinearEquiv.bijective _

theorem bijective (n : ℕ) [Module.Finite R M] [Module.Projective R M] :
    Function.Bijective (canonical (R := R) (M := M) (S := S) n) := by
  obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨i,hi⟩ := Module.projective_lifting_property p (LinearMap.id (R := R) (M := M)) hp
  have hF := free_bijective (S := S) n (Pi.basisFun R (Fin m))
  have hD : (sourceMap (S := S) n p).comp (sourceMap n i) = LinearMap.id := by
    rw [sourceMap,sourceMap,← LinearMap.baseChange_comp,← exteriorPower.map_comp,hi,exteriorPower.map_id,LinearMap.baseChange_id]
  have hE : (targetMap (S := S) n p).comp (targetMap n i) = LinearMap.id := by
    rw [targetMap,targetMap,← exteriorPower.map_comp,← LinearMap.baseChange_comp,hi,LinearMap.baseChange_id,exteriorPower.map_id]
  constructor
  · intro x y h
    have hx : sourceMap (S := S) n i x = sourceMap n i y := hF.injective
      ((canonical_natural n i x).trans ((congrArg (targetMap n i) h).trans (canonical_natural n i y).symm))
    exact (LinearMap.congr_fun hD x).symm.trans ((congrArg (sourceMap n p) hx).trans (LinearMap.congr_fun hD y))
  · intro y
    obtain ⟨x,hx⟩ := hF.surjective (targetMap n i y)
    exact ⟨sourceMap n p x,(canonical_natural n p x).trans
      ((congrArg (targetMap n p) hx).trans (LinearMap.congr_fun hE y))⟩

theorem isBaseChange (n : ℕ) [Module.Finite R M] [Module.Projective R M]
    {L : Type} [AddCommGroup L] [Module R L] [Module S L] [IsScalarTower R S L]
    {f : M →ₗ[R] L} (h : IsBaseChange S f) : IsBaseChange S (raw (S := S) n f) := by
  let e := (LinearEquiv.ofBijective (canonical (R := R) (M := M) (S := S) n) (bijective n)).trans
    (extEquiv n h.equiv)
  apply IsBaseChange.of_equiv e
  intro w
  have m : ((e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R S _ 1)) = raw (S := S) n f := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change (extEquiv n h.equiv) (canonical n (1 ⊗ₜ[R] exteriorPower.ιMulti R n v)) = _
    rw [canonical_wedge]
    change exteriorPower.map n h.equiv.toLinearMap _ = raw (S := S) n f (exteriorPower.ιMulti R n v)
    rw [exteriorPower.map_apply_ιMulti,raw_wedge]
    apply congrArg (exteriorPower.ιMulti S n)
    funext a
    exact (h.equiv_tmul 1 (v a)).trans (one_smul _ _)
  exact LinearMap.congr_fun m w

theorem projective (n : ℕ) [Module.Finite R M] [Module.Projective R M] :
    Module.Projective R (⋀[R]^n M) := by
  obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨i,hi⟩ := Module.projective_lifting_property p (LinearMap.id (R := R) (M := M)) hp
  let := Module.Free.of_basis ((Pi.basisFun R (Fin m)).exteriorPower n)
  apply Module.Projective.of_split (exteriorPower.map n i) (exteriorPower.map n p)
  rw [← exteriorPower.map_comp,hi,exteriorPower.map_id]

end CycleQ2ProjectiveExteriorBaseChange

end
