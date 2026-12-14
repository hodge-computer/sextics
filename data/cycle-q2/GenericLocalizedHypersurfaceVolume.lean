import Proposal.GenericHypersurfaceVolume
import Proposal.GenericProjectiveExteriorBaseChange
import Proposal.NativeHypersurfaceContraction
import Mathlib.RingTheory.Etale.Kaehler

/-! Exact original residue-basis transport along formally etale coefficient extensions. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2HodgeHypersurfaceVolume

open Module TensorProduct
open CycleQ2HodgeEulerChartDerivations (Poly Hyp)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2ProjectiveExteriorBaseChange (raw)
open scoped KaehlerDifferential TensorProduct

variable {K S : Type} [CommRing K] [CommRing S] [Algebra K S]
  (q : Poly K) (hg : Ideal.span (Set.range (gradientEntry q)) = ⊤)
  [Algebra (Hyp q) S] [IsScalarTower K (Hyp q) S]
  [Algebra.FormallyEtale (Hyp q) S]
  [Module.Finite (Hyp q) Ω[Hyp q⁄K]] [Module.Projective (Hyp q) Ω[Hyp q⁄K]]

private theorem cotangent_baseChange :
    IsBaseChange S (KaehlerDifferential.map K K (Hyp q) S) :=
  KaehlerDifferential.isBaseChange_of_formallyEtale K (Hyp q) S

private theorem top_baseChange :
    IsBaseChange S (raw (S := S) 3 (KaehlerDifferential.map K K (Hyp q) S)) :=
  CycleQ2ProjectiveExteriorBaseChange.isBaseChange 3 (cotangent_baseChange (S := S) q)

/-- On every formally étale scalar extension, in particular every
actual chart localization, the same residue remains a basis. -/
def localizedVolumeEquiv : S ≃ₗ[S] (⋀[S]^3 Ω[S⁄K]) :=
  (TensorProduct.AlgebraTensorModule.rid (Hyp q) S S).symm.trans
    (((volumeEquiv q hg).baseChange (Hyp q) S _ _).trans (top_baseChange (S := S) q).equiv)

theorem localizedVolumeEquiv_apply (a : S) :
    localizedVolumeEquiv (S := S) q hg a =
      a • exteriorPullback (IsScalarTower.toAlgHom K (Hyp q) S) 3 (volume q hg) := by
  have ha : (TensorProduct.AlgebraTensorModule.rid (Hyp q) S S).symm a = a ⊗ₜ[Hyp q] (1 : Hyp q) := by
    apply (TensorProduct.AlgebraTensorModule.rid (Hyp q) S S).injective
    rw [LinearEquiv.apply_symm_apply,TensorProduct.AlgebraTensorModule.rid_tmul,one_smul]
  change (top_baseChange (S := S) q).equiv
    (((volumeEquiv q hg).baseChange (Hyp q) S _ _)
      ((TensorProduct.AlgebraTensorModule.rid (Hyp q) S S).symm a)) = _
  rw [ha,LinearEquiv.baseChange_tmul,volumeEquiv_apply,one_smul,IsBaseChange.equiv_tmul]
  exact congrArg (fun w => a • w)
    (CycleQ2NativeHypersurfaceContraction.formLocalization_eq_pullback
      (K := K) (A := Hyp q) (S := S) 3 (volume q hg))

end CycleQ2HodgeHypersurfaceVolume
end

#print axioms CycleQ2HodgeHypersurfaceVolume.localizedVolumeEquiv_apply
