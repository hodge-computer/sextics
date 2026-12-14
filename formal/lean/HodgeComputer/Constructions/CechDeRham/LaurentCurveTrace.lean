import HodgeComputer.Constructions.CechDeRham.LaurentTrace
import HodgeComputer.Constructions.CechDeRham.CurveTrace

/-!
# Coherent trace from integral charts over the projective line

For a finite cover of the projective line over a factorial base with a basis
of one-forms, the finite differential trace on the Laurent overlap has a
regular residue on the base. The two chart vanishing results put it in the
shared two-open descent formalism. This gives a linear map on coherent
cohomology, evaluated on any overlap lift of a representative.

The chart hypotheses are adapted from `data/four-plus-two-residual/FptCurveDvrTrace.lean`
by `benediamond`. Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open scoped Polynomial LaurentPolynomial
open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham.IntegralTrace

universe u

variable {K D F M : Type u} [Field K] [CharZero K]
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

section Overlap

variable (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
  [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
  [Algebra.IsIntegral D[T;T⁻¹] B]

/-- A scalar multiple of a regular preimage is a regular preimage of the
scalar multiple of the traced form. -/
theorem laurentTraceRes_smul (a : K) (θ : deRhamModule K B 2) :
    laurentTraceRes (F := F) (M := M) bD B (a • θ) =
      a • laurentTraceRes (F := F) (M := M) bD B θ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  obtain ⟨η, hη⟩ := trace_twoForm_regular_laurent (F := F) (M := M) bD B θ
  have h : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 (a • η) =
      finiteDiffTraceK K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 (a • θ)) := by
    rw [map_smul, hη, map_smul, map_smul]
    rfl
  rw [laurentTraceRes_spec bD B (a • θ) (a • η) h, laurentTraceRes_spec bD B θ η hη]
  exact map_smul ((laurentRes bD).restrictScalars K) a η

/-- The Laurent coefficient of the differential trace as a linear map over
the ground field. -/
def laurentTraceResLinear : deRhamModule K B 2 →ₗ[K] deRhamModule K D 1 where
  toFun := laurentTraceRes (F := F) (M := M) bD B
  map_add' := laurentTraceRes_add (F := F) (M := M) bD B
  map_smul' := laurentTraceRes_smul (F := F) (M := M) bD B

end Overlap

section Charts

variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) {U₀ Uinf : X.Opens}
  [Algebra D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))] [Algebra (Sec sX (U₀ ⊓ Uinf)) M]
  [IsScalarTower K D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
  [IsScalarTower K (Sec sX (U₀ ⊓ Uinf)) M]
  [IsScalarTower D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) M]
  [Algebra.IsIntegral D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
  [Algebra D[X] (Sec sX U₀)] [Algebra (Sec sX U₀) M]
  [IsScalarTower K D[X] (Sec sX U₀)] [IsScalarTower K (Sec sX U₀) M]
  [IsScalarTower D[X] (Sec sX U₀) M] [Algebra.IsIntegral D[X] (Sec sX U₀)]
  (hres₀ : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_left) =
    IsScalarTower.toAlgHom K (Sec sX U₀) M)
  [Algebra (Sec sX Uinf) M] [IsScalarTower K (Sec sX Uinf) M]
  (φinf : D[X] →ₐ[K] Sec sX Uinf)
  (hintInf : ∀ b : Sec sX Uinf, @IsIntegral D[X] (Sec sX Uinf) _ _ φinf.toRingHom.toAlgebra b)
  (hresInf : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_right) =
    IsScalarTower.toAlgHom K (Sec sX Uinf) M)
  (hcompatInf : (IsScalarTower.toAlgHom K (Sec sX Uinf) M).comp φinf =
    (IsScalarTower.toAlgHom K D[T;T⁻¹] M).comp (toLaurentInvAlgHom K D))

/-- Integral coordinates at zero and infinity force the Laurent residue
to vanish on both spaces of regular chart forms. -/
def laurentTwoOpenResidue : TwoOpenResidue sX U₀ Uinf 2 (deRhamModule K D 1) where
  residue := laurentTraceResLinear (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf))
  regular₀ := laurentTraceRes_vanish_of_poly (F := F) (M := M) bD
    (Sec sX (U₀ ⊓ Uinf)) (Sec sX U₀) (secRes sX inf_le_left) hres₀
  regularInf := laurentTraceRes_vanish_of_polyInv (F := F) (M := M) bD
    (Sec sX (U₀ ⊓ Uinf)) (Sec sX Uinf) φinf hintInf (secRes sX inf_le_right) hresInf hcompatInf

variable [X.IsSeparated] (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
  (V : FinAffineCover X)

/-- The descended trace on coherent first cohomology of two-forms. -/
def laurentCurveTrace : H_cech sX V 2 1 →ₗ[K] deRhamModule K D 1 :=
  (laurentTwoOpenResidue (F := F) (M := M) bD sX hres₀ φinf hintInf hresInf hcompatInf).mapH
    hU₀ hUinf V

/-- Any overlap lift computes the same regular differential on the base. -/
theorem laurentCurveTrace_mkH (c : cechObj sX V.open_ 2 1) (hc : cechDiff sX V.open_ 2 1 c = 0)
    (a : TwoOpenLift sX U₀ Uinf V.open_ 2 c) :
    laurentCurveTrace (F := F) (M := M) bD sX hres₀ φinf hintInf hresInf hcompatInf hU₀ hUinf V
        ((cechFormComplex sX V 2).mkH 1 c hc) =
      laurentTraceRes (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) a.θ₀inf :=
  (laurentTwoOpenResidue (F := F) (M := M) bD sX hres₀ φinf hintInf hresInf hcompatInf).mapH_mkH
    hU₀ hUinf V c hc a

end Charts

end HodgeComputer.CechDeRham.IntegralTrace
