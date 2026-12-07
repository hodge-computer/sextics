import Proposal.GeometricProtectedProjectiveSupport
import Proposal.GeometricProtectedPencilSpecialization
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import HodgeComputer.Constructions.CechDeRham.Support

/-! The function-field point lies in every dense open of the actual projective pencil
fiber. Restricting a divisor-supported projective residue to this point gives the certificate. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 500000
noncomputable section

namespace CycleQ2ProtectedPencilDensity
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham MvPolynomial
open CycleQ2ProtectedPencilAtlas
open CycleQ2ProtectedProjectiveSupport CycleQ2ProtectedPencilPoint
open CycleQ2ProtectedPencilVertex (value)
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2HodgeEuler (chart chartMap dehom)
open CycleQ2WeightedChartTransition

private abbrev B := chart coefficients 0
private abbrev ev : MvPolynomial (Fin 5) F →ₐ[F] B := (chartMap coefficients 0).comp (dehom 0)
private abbrev w : B := ev (X 4)

private theorem ev_surj : Function.Surjective ev := by
  have retraction : (dehom (R := F) 0).comp (rename Fin.succ) = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change dehom 0 (rename Fin.succ (X i)) = X i
    rw [rename_X]
    exact CycleQ2HodgeEuler.dehom_X_succAbove 0 i
  intro c
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {CycleQ2HodgeEuler.F coefficients 0}) c
  refine ⟨rename Fin.succ a, ?_⟩
  exact (congrArg (chartMap coefficients 0) (AlgHom.congr_fun retraction a)).trans ha

private theorem w_ne : chartPoint w ≠ 0 := by
  rw [show chartPoint w = value (X 4) from eval_at _]
  rw [CycleQ2ProtectedPencilVertex.value,aeval_X]
  change CycleQ2ProtectedWeightedResidue.t 1 ≠ 0
  intro h
  exact (pow_ne_zero 2 CycleQ2AffineWeightedTransfer.u_ne_zero) (congrArg Subtype.val h)

private theorem kernel_le (z : PrimeSpectrum B) (hz : w ∉ z.asIdeal) :
    RingHom.ker chartPoint.toRingHom ≤ z.asIdeal := by
  let R := z.asIdeal.ResidueField
  let L := AlgebraicClosure R
  let ρ := (algebraMap R L).comp (algebraMap B R)
  have hρ (b : B) : ρ b = 0 ↔ b ∈ z.asIdeal := by
    change algebraMap R L (algebraMap B R b) = 0 ↔ _
    rw [map_eq_zero, Ideal.algebraMap_residueField_eq_zero]
  let φ := ρ.comp ev.toRingHom
  have h₀ : φ (X 0) = 1 := by
    change ρ (chartMap coefficients 0 (dehom 0 (X (0:Fin 4).castSucc))) = 1
    rw [CycleQ2HodgeEuler.dehom_X_self,map_one,map_one]
  have hw : φ (X 4) ≠ 0 := fun h => hz ((hρ w).mp h)
  have hf : φ f = 0 := by
    rw [← equation_eq]
    change ρ (chartMap coefficients 0 (CycleQ2HodgeEuler.F coefficients 0)) = 0
    rw [CycleQ2HodgeEuler.chartMap_F,map_zero]
  intro b hb
  obtain ⟨q,rfl⟩ := ev_surj b
  apply (hρ _).mp
  apply CycleQ2ProtectedPencilSpecialization.vanishes_on_chart φ h₀ hw hf
  exact (eval_at q).symm.trans hb

private abbrev chartInclusion := (CycleQ2HodgeEulerChartBinding.affineChart coefficients 0).inv ≫ (coordinateOpen coefficients 0).ι
private abbrev fieldPoint := Spec.map (CommRingCat.ofHom chartPoint.toRingHom)

/-- The protected field point lies in every dense open of the pencil fiber. -/
theorem fieldPoint_in_open (V : T.Opens) (hd : Dense (V : Set T)) (y : Spec (CommRingCat.of E)) :
    point y ∈ V := by
  have hy : y = (⊥ : PrimeSpectrum E) := Subsingleton.elim _ _
  subst y
  let k : PrimeSpectrum B := fieldPoint (⊥ : PrimeSpectrum E)
  let W := PrimeSpectrum.basicOpen w
  have hk : k ∈ W := w_ne
  have hD := hd.preimage chartInclusion.isOpenEmbedding.isOpenMap
  obtain ⟨z,hzV,hzw⟩ := hD.exists_mem_open W.isOpen ⟨k,hk⟩
  have hle : k ≤ z := kernel_le z hzw
  have hspec := (PrimeSpectrum.le_iff_specializes k z).mp hle
  exact hspec.mem_open (V.isOpen.preimage chartInclusion.continuous) hzV

local instance : T.IsSeparated := by change (Proj _).IsSeparated; infer_instance

private theorem vanishes_of_factor {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {Y : Scheme} [Y.IsSeparated] {s : Y ⟶ Spec (CommRingCat.of k)} {C : FinAffineCover Y}
    {f₀ : MvPolynomial (Fin 5) k} (D : CycleQ2TriplePoleAtlas.Atlas s C f₀)
    (hf : f₀.IsWeightedHomogeneous CycleQ2DoublePoleWeights.sexticWeight 6)
    (p₀ : MvPolynomial (Fin 5) k) (hp : p₀.IsWeightedHomogeneous CycleQ2DoublePoleWeights.sexticWeight 12)
    {v : Spec (CommRingCat.of A) ⟶ Y} (hv : v ≫ s = CycleQ2AffineResidueEvaluation.specBase k A)
    (C₀ : FinAffineCover (Spec (CommRingCat.of A))) (V : Y.Opens) (hV : Nonempty (FinAffineCover V.toScheme))
    (j : Spec (CommRingCat.of A) ⟶ V.toScheme) (hj : j ≫ V.ι = v)
    (h : H_dR_pullback (f := V.ι) (sY := s) rfl hV ⟨C⟩ 3 (D.residueClass hf p₀ hp) = 0) :
    zeroRestriction D hf p₀ hp hv C₀ := by
  subst v
  have ho : j ≫ (V.ι ≫ s) = CycleQ2AffineResidueEvaluation.specBase k A := by rw [← Category.assoc,hv]
  unfold zeroRestriction
  have e := LinearMap.congr_fun (H_dR_pullback_comp ho (show V.ι ≫ s = _ from rfl) ⟨C₀⟩ hV ⟨C⟩ 3)
    (D.residueClass hf p₀ hp)
  exact e.trans (by rw [LinearMap.comp_apply,h,map_zero])

section DenseSupport
variable {k : Type} [Field k] {Y : Scheme} [Y.IsSeparated]
    {s : Y ⟶ Spec (CommRingCat.of k)} {C : FinAffineCover Y}
    {f₀ : MvPolynomial (Fin 5) k} (D : CycleQ2TriplePoleAtlas.Atlas s C f₀)
    (hf : f₀.IsWeightedHomogeneous CycleQ2DoublePoleWeights.sexticWeight 6)
    (p₀ : MvPolynomial (Fin 5) k) (hp : p₀.IsWeightedHomogeneous CycleQ2DoublePoleWeights.sexticWeight 12)

def supportedOnComplement : Prop :=
  ∃ (V : Y.Opens) (_ : Dense (V : Set Y)) (hV : Nonempty (FinAffineCover V.toScheme)),
    H_dR_pullback (f := V.ι) (sY := s) rfl hV ⟨C⟩ 3 (D.residueClass hf p₀ hp) = 0

private theorem zero_of_support {A : Type} [CommRing A] [Algebra k A]
    {v : Spec (CommRingCat.of A) ⟶ Y} (hv : v ≫ s = CycleQ2AffineResidueEvaluation.specBase k A)
    (C₀ : FinAffineCover (Spec (CommRingCat.of A))) (inside : ∀ (V : Y.Opens), Dense (V : Set Y) →
      ∀ y, v y ∈ V) (hs : supportedOnComplement D hf p₀ hp) : zeroRestriction D hf p₀ hp hv C₀ := by
  obtain ⟨V,hd,hV,hvan⟩ := hs
  have hr : Set.range v ⊆ Set.range V.ι := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨_,inside V hd y⟩,rfl⟩
  exact vanishes_of_factor D hf p₀ hp hv C₀ V hV (IsOpenImmersion.lift V.ι v hr)
    (IsOpenImmersion.lift_fac _ _ _) hvan
end DenseSupport

/-- The protected class restricts to zero on a dense open of the projective generic fiber. -/
def DivisorSupported : Prop := supportedOnComplement atlas
  (CycleQ2GeometricHodgeThreefold.equation_homogeneous coefficients) p numerator_homogeneous

theorem certificate_of_divisor_support (hs : DivisorSupported) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  certificate_of_projective_vanishing (zero_of_support atlas
    (CycleQ2GeometricHodgeThreefold.equation_homogeneous coefficients) p numerator_homogeneous point_over
    fieldCover fieldPoint_in_open hs)

end CycleQ2ProtectedPencilDensity
#print axioms CycleQ2ProtectedPencilDensity.certificate_of_divisor_support
