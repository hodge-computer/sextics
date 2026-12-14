import HodgeComputer.Constructions.CechDeRham.LaurentRational

/-!
# A two-open residue over a rational function field

A finite extension of `RatFunc L` receives the sections on both integral
charts and the Laurent overlap. Compatibility with the coordinate and its
inverse supplies the two vanishing conditions for coherent trace. We use
the same residue over a factorial base and over its fraction field.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open scoped Polynomial LaurentPolynomial
open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham.IntegralTrace.LaurentRational

universe u

variable {K D : Type u} [Field K] [CharZero K] [CommRing D] [IsDomain D]
  [UniqueFactorizationMonoid D] (L M : Type u) [Field L] [Field M]
  [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
  [Algebra K M] [Algebra (RatFunc L) M] [IsScalarTower K (RatFunc L) M]
  [FiniteDimensional (RatFunc L) M]
  (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
  {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) {U₀ Uinf : X.Opens}
  [Algebra D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))] [Algebra (Sec sX (U₀ ⊓ Uinf)) M]
  [IsScalarTower K D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
  [IsScalarTower K (Sec sX (U₀ ⊓ Uinf)) M]
  [Algebra.IsIntegral D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
  (hB : ∀ x : D[T;T⁻¹], algebraMap (Sec sX (U₀ ⊓ Uinf)) M
      (algebraMap D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) x) =
    algebraMap (RatFunc L) M (laurentMap D L x))

section ChartActions

variable [Algebra D[X] (Sec sX U₀)] [Algebra (Sec sX U₀) M]
  [IsScalarTower K D[X] (Sec sX U₀)] [IsScalarTower K (Sec sX U₀) M]
  [Algebra.IsIntegral D[X] (Sec sX U₀)]
  (h₀ : ∀ P : D[X], algebraMap (Sec sX U₀) M (algebraMap D[X] (Sec sX U₀) P) =
    algebraMap (RatFunc L) M (polyMap D L P))
  (hres₀ : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_left) =
    IsScalarTower.toAlgHom K (Sec sX U₀) M)
  [Algebra (Sec sX Uinf) M] [IsScalarTower K (Sec sX Uinf) M]
  (φinf : D[X] →ₐ[K] Sec sX Uinf)
  (hintInf : ∀ b : Sec sX Uinf, @IsIntegral D[X] (Sec sX Uinf) _ _ φinf.toRingHom.toAlgebra b)
  (hresInf : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_right) =
    IsScalarTower.toAlgHom K (Sec sX Uinf) M)
  (hcompatInf : ∀ P : D[X], algebraMap (Sec sX Uinf) M (φinf P) =
    algebraMap (RatFunc L) M (laurentMap D L (toLaurentInvAlgHom K D P)))

/-- The residue of the finite differential trace over `RatFunc L` annihilates
forms from both integral polynomial charts. -/
def twoOpenResidue : TwoOpenResidue sX U₀ Uinf 2 (deRhamModule K D 1) := by
  letI := polyAlgebra D L
  letI := laurentAlgebra D L
  letI := polyExtension D L M
  letI := laurentExtension D L M
  haveI := polyTower K D L
  haveI := laurentTower K D L
  haveI := polyLaurentTower D L
  haveI := polyFraction D L
  haveI := laurentFraction D L
  haveI := polyExtensionTower K D L M
  haveI := laurentExtensionTower K D L M
  haveI := polyLaurentExtensionTower D L M
  haveI := polyFieldTower D L M
  haveI := laurentFieldTower D L M
  haveI : IsScalarTower D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) M :=
    IsScalarTower.of_algebraMap_eq fun x => (hB x).symm
  haveI : IsScalarTower D[X] (Sec sX U₀) M :=
    IsScalarTower.of_algebraMap_eq fun P => (h₀ P).symm
  exact laurentTwoOpenResidue (F := RatFunc L) (M := M) bD sX hres₀ φinf hintInf hresInf
    (AlgHom.ext hcompatInf)

/-- The descended functional uses exactly the Laurent overlap calculation. -/
theorem twoOpenResidue_apply (θ : deRhamSec sX (U₀ ⊓ Uinf) 2) :
    (twoOpenResidue L M bD sX hB h₀ hres₀ φinf hintInf hresInf hcompatInf).residue θ =
      residue L M bD (Sec sX (U₀ ⊓ Uinf)) hB θ := rfl

variable [X.IsSeparated] (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
  (V : FinAffineCover X)

/-- The coherent trace of a two-form cocycle over the rational function field. -/
def curveTrace : H_cech sX V 2 1 →ₗ[K] deRhamModule K D 1 :=
  (twoOpenResidue L M bD sX hB h₀ hres₀ φinf hintInf hresInf hcompatInf).mapH hU₀ hUinf V

/-- Evaluate the coherent trace using any lift on the two affine opens. -/
theorem curveTrace_mkH (c : cechObj sX V.open_ 2 1) (hc : cechDiff sX V.open_ 2 1 c = 0)
    (a : TwoOpenLift sX U₀ Uinf V.open_ 2 c) :
    curveTrace L M bD sX hB h₀ hres₀ φinf hintInf hresInf hcompatInf hU₀ hUinf V
        ((cechFormComplex sX V 2).mkH 1 c hc) =
      residue L M bD (Sec sX (U₀ ⊓ Uinf)) hB a.θ₀inf :=
  (twoOpenResidue L M bD sX hB h₀ hres₀ φinf hintInf hresInf hcompatInf).mapH_mkH
    hU₀ hUinf V c hc a

end ChartActions

section Restrictions

variable (φ₀ : D[X] →ₐ[K] Sec sX U₀) (φinf : D[X] →ₐ[K] Sec sX Uinf)
  (hint₀ : ∀ b : Sec sX U₀, @IsIntegral D[X] (Sec sX U₀) _ _ φ₀.toRingHom.toAlgebra b)
  (hintInf : ∀ b : Sec sX Uinf, @IsIntegral D[X] (Sec sX Uinf) _ _ φinf.toRingHom.toAlgebra b)
  (hc₀ : ∀ P : D[X], secRes sX (inf_le_left (b := Uinf)) (φ₀ P) =
    algebraMap D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) (toLaurentAlgHom K D P))
  (hcInf : ∀ P : D[X], secRes sX (inf_le_right (a := U₀)) (φinf P) =
    algebraMap D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) (toLaurentInvAlgHom K D P))

/-- It suffices to map the overlap ring into the extension field. Give
the chart rings their actions on that field by restricting to the overlap. -/
def twoOpenResidueOfRestriction : TwoOpenResidue sX U₀ Uinf 2 (deRhamModule K D 1) := by
  let e := IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M
  let e₀ := e.comp (secRes sX inf_le_left)
  let einf := e.comp (secRes sX inf_le_right)
  letI := e₀.toRingHom.toAlgebra
  letI := einf.toRingHom.toAlgebra
  letI := φ₀.toRingHom.toAlgebra
  haveI : IsScalarTower K (Sec sX U₀) M :=
    IsScalarTower.of_algebraMap_eq fun k => (e₀.commutes k).symm
  haveI : IsScalarTower K (Sec sX Uinf) M :=
    IsScalarTower.of_algebraMap_eq fun k => (einf.commutes k).symm
  haveI : IsScalarTower K D[X] (Sec sX U₀) :=
    IsScalarTower.of_algebraMap_eq fun k => (φ₀.commutes k).symm
  haveI : Algebra.IsIntegral D[X] (Sec sX U₀) := ⟨hint₀⟩
  refine twoOpenResidue L M bD sX hB ?_ (AlgHom.ext fun _ => rfl) φinf hintInf
    (AlgHom.ext fun _ => rfl) ?_
  · intro P
    change algebraMap (Sec sX (U₀ ⊓ Uinf)) M (secRes sX inf_le_left (φ₀ P)) = _
    rw [hc₀, hB]
    exact congrArg (algebraMap (RatFunc L) M) (laurentMap_toLaurent D L P)
  · intro P
    change algebraMap (Sec sX (U₀ ⊓ Uinf)) M (secRes sX inf_le_right (φinf P)) = _
    rw [hcInf, hB]

theorem twoOpenResidueOfRestriction_apply (θ : deRhamSec sX (U₀ ⊓ Uinf) 2) :
    (twoOpenResidueOfRestriction L M bD sX hB φ₀ φinf hint₀ hintInf hc₀ hcInf).residue θ =
      residue L M bD (Sec sX (U₀ ⊓ Uinf)) hB θ := rfl

end Restrictions

end HodgeComputer.CechDeRham.IntegralTrace.LaurentRational
