import HodgeComputer.Constructions.CechDeRham.LaurentRational

/-!
# Basis independence of the Laurent residue

The one-form on the base computed by the Laurent residue is independent of
the chosen generator of the base differentials. Consequently a single basis
over the function field can be used when comparing residues from different
local rings.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

noncomputable section

open scoped Polynomial LaurentPolynomial

namespace HodgeComputer.CechDeRham.IntegralTrace

universe u

section Residue

variable {K D : Type u} [CommRing K] [CommRing D] [Algebra K D]
  (b b' : Module.Basis (Fin 1) D (KaehlerDifferential K D))

/-- The volume form scales by the same factor as the base differential. -/
lemma laurentVolumeForm_smul (d : D) (hd : b 0 = d • b' 0) :
    laurentVolumeForm b = d • laurentVolumeForm b' := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower, laurentVolumeForm_coe, laurentVolumeForm_coe,
    laurentKaehlerBasis_zero, laurentKaehlerBasis_zero, laurentKaehlerBasis_one,
    laurentKaehlerBasis_one, hd, map_smul, ← algebraMap_smul D[T;T⁻¹] d,
    map_smul, algebraMap_smul, smul_mul_assoc]

/-- Changing the basis of the base differentials preserves the residue map. -/
theorem laurentRes_basis_independent : laurentRes b = laurentRes b' := by
  let d := b'.repr (b 0) 0
  have hd : b 0 = d • b' 0 := by
    have h := b'.sum_repr (b 0)
    rw [Fin.sum_univ_one] at h
    exact h.symm
  apply LinearMap.ext
  intro ω
  obtain ⟨P, rfl⟩ := (laurentTwoFormEquiv b).symm.surjective ω
  rw [laurentTwoFormEquiv_symm_apply, laurentRes_apply, laurentVolumeForm_smul b b' d hd,
    smul_comm P d, map_smul, laurentRes_apply, smul_neg]
  congr 1
  rw [smul_comm d]
  apply congrArg (fun η : deRhamModule K D 1 => P.coeff (-1) • η)
  apply Subtype.ext
  change ExteriorAlgebra.ι D (b 0) = d • ExteriorAlgebra.ι D (b' 0)
  rw [hd, map_smul]

end Residue

/-- After the finite differential trace, use any basis to compute the residue.
Both computations evaluate the same regular two-form on the Laurent chart. -/
theorem laurentTraceRes_basis_independent
    {K D F M : Type u} [Field K] [CharZero K]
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
    (b b' : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ : deRhamModule K B 2) :
    laurentTraceRes (F := F) (M := M) b B θ = laurentTraceRes (F := F) (M := M) b' B θ := by
  obtain ⟨η, hη⟩ := trace_twoForm_regular_laurent (F := F) (M := M) b B θ
  rw [laurentTraceRes_spec b B θ η hη, laurentTraceRes_spec b' B θ η hη,
    laurentRes_basis_independent b b']

namespace LaurentRational

/-- With the rational function field fixed, changing the generator of the
base differentials at any point leaves the integral overlap residue unchanged. -/
theorem residue_basis_independent
    {K D : Type u} [Field K] [CharZero K] [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] (L M : Type u) [Field L] [Field M]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    [Algebra K M] [Algebra (RatFunc L) M] [IsScalarTower K (RatFunc L) M]
    [FiniteDimensional (RatFunc L) M]
    (b b' : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [Algebra.IsIntegral D[T;T⁻¹] B]
    (hB : ∀ x : D[T;T⁻¹], algebraMap B M (algebraMap D[T;T⁻¹] B x) =
      algebraMap (RatFunc L) M (laurentMap D L x))
    (θ : deRhamModule K B 2) :
    residue L M b B hB θ = residue L M b' B hB θ := by
  let := polyAlgebra D L
  let := laurentAlgebra D L
  let := polyExtension D L M
  let := laurentExtension D L M
  have := polyTower K D L
  have := laurentTower K D L
  have := polyLaurentTower D L
  have := polyFraction D L
  have := laurentFraction D L
  have := polyExtensionTower K D L M
  have := laurentExtensionTower K D L M
  have := polyLaurentExtensionTower D L M
  have := polyFieldTower D L M
  have := laurentFieldTower D L M
  have : IsScalarTower D[T;T⁻¹] B M := IsScalarTower.of_algebraMap_eq fun x => (hB x).symm
  exact laurentTraceRes_basis_independent (F := RatFunc L) (M := M) b b' B θ

end LaurentRational

end HodgeComputer.CechDeRham.IntegralTrace
