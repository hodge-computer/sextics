import Proposal.GeometricHodgeEulerChartDerivations
import Proposal.GeometricHodgeEulerContraction
import Proposal.GenericSignedOmitted
import Proposal.GenericOrdinaryExteriorPullback
import Proposal.GenericTopExteriorCoordinates
import Proposal.GeometricHodgeCotangentChartPresentation
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! Dependency extraction from the pinned aa6b96f proposal.
Public declaration names and mathematical statements are retained.
Explicit binder/coercion elaboration repairs are recorded in
recovery/contraction-extraction; no new mathematical premise is added.
Prepared with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
noncomputable section

namespace CycleQ2HodgeEulerContractionCharts

open MvPolynomial Module CycleQ2HodgeEulerChartDerivations CycleQ2HodgeEulerContraction
open CycleQ2LiteralThreefoldResidueContraction CycleQ2LiteralThreefoldResidueMinors
open scoped KaehlerDifferential

variable {K : Type} [CommRing K]

abbrev gradientEntry (q : Poly K) (j : Fin 4) := mk q (pderiv j q)
abbrev Patch (q : Poly K) (j : Fin 4) := Localization.Away (gradientEntry q j)

private def presentation (q : Poly K) (j : Fin 4) :
    Algebra.PreSubmersivePresentation K (Hyp q) (Fin 4) Unit where
  toPresentation :=
    { toGenerators := Algebra.Generators.naive (I := Ideal.span ({q} : Set (Poly K)))
      relation := fun _ => q
      span_range_relation_eq_ker := by rw [Algebra.Generators.ker_naive, Set.range_const] }
  map := fun _ => j
  map_inj := fun _ _ _ => Subsingleton.elim _ _

private theorem jacobian_eq (q : Poly K) (j : Fin 4) :
    (presentation q j).jacobian = gradientEntry q j := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
    Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rfl

private def smoothPresentation (q : Poly K) (j : Fin 4) :
    Algebra.SubmersivePresentation K (Patch q j) (Unit ⊕ Fin 4) (Unit ⊕ Unit) where
  toPreSubmersivePresentation :=
    (Algebra.PreSubmersivePresentation.localizationAway (Patch q j) (gradientEntry q j)).comp (presentation q j)
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, jacobian_eq,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Patch q j) _).mul
      (IsLocalization.Away.algebraMap_isUnit (S := Patch q j) _)

theorem patch_standardSmooth (q : Poly K) (j : Fin 4) :
    Algebra.IsStandardSmoothOfRelativeDimension 3 K (Patch q j) := by
  apply (smoothPresentation q j).isStandardSmoothOfRelativeDimension
  change Nat.card (Unit ⊕ Fin 4) - Nat.card (Unit ⊕ Unit) = 3
  norm_num [Nat.card_eq_fintype_card]

private def omitted (j : Fin 4) (a : Fin 3) : Unit ⊕ Fin 4 := Sum.inr (j.succAbove a)

private theorem omitted_injective (j : Fin 4) : Function.Injective (omitted j) :=
  Sum.inr_injective.comp j.succAbove_right_injective

private theorem complement (q : Poly K) (j : Fin 4) :
    IsCompl (Set.range (omitted j)) (Set.range (smoothPresentation q j).map) := by
  classical
  have hs : Set.range (smoothPresentation q j).map = {Sum.inl (), Sum.inr j} := by
    ext x
    change (∃ u : Unit ⊕ Unit, Sum.elim (fun _ => Sum.inl ()) (fun _ => Sum.inr j) u = x) ↔ _
    simp [Sum.exists, eq_comm]
  rw [hs]
  apply IsCompl.of_eq
  all_goals
    ext x
    cases x with
    | inl u => simp [omitted]
    | inr n =>
        have h : (∃ k, j.succAbove k = n) ↔ n ≠ j := by
          change n ∈ Set.range j.succAbove ↔ _
          rw [Fin.range_succAbove]
          rfl
        simp [omitted, Set.mem_range, h] <;> exact em _

def basis (q : Poly K) (j : Fin 4) :
    Basis (Fin 3) (Patch q j) Ω[Patch q j⁄K] :=
  (smoothPresentation q j).basisKaehlerOfIsCompl (omitted_injective j) (complement q j)

def dx {S : Type} [CommRing S] [Algebra K S] (q : Poly K) (f : Hyp q →ₐ[K] S) (a : Fin 4) :
    Ω[S⁄K] :=
  KaehlerDifferential.D K S (f (mk q (X a)))

abbrev patchMap (q : Poly K) (j : Fin 4) : Hyp q →ₐ[K] Patch q j :=
  IsScalarTower.toAlgHom K (Hyp q) (Patch q j)

theorem basis_apply (q : Poly K) (j : Fin 4) (a : Fin 3) :
    basis q j a = dx q (patchMap q j) (j.succAbove a) := by
  rw [basis, Algebra.SubmersivePresentation.basisKaehlerOfIsCompl_apply]
  rfl

section Residue
variable {S : Type} [CommRing S] [Algebra K S] (q : Poly K) (f : Hyp q →ₐ[K] S)

theorem gradient_relation : ∑ a : Fin 4, f (gradientEntry q a) • dx q f a = 0 := by
  have h := CycleQ2PolynomialChainRule.apply (f.comp (mk q)) (KaehlerDifferential.D K S) q
  change KaehlerDifferential.D K S (f (mk q q)) = _ at h
  rw [mk_equation, map_zero, map_zero] at h
  exact h.symm

def residueAlong (j : Fin 4) (h : IsUnit (f (gradientEntry q j))) : ⋀[S]^3 Ω[S⁄K] :=
  (↑h.unit⁻¹ : S) • signedOmitted S (dx q f) j

theorem partial_smul_residueAlong (j : Fin 4) (h : IsUnit (f (gradientEntry q j))) :
    f (gradientEntry q j) • residueAlong q f j h = signedOmitted S (dx q f) j := by
  have hu : f (gradientEntry q j) * (↑h.unit⁻¹ : S) = 1 := by
    simpa only [h.unit_spec] using h.unit.mul_inv
  rw [residueAlong, smul_smul, hu, one_smul]

/-- The signed residue agrees on the overlaps of any two gradient opens. -/
theorem residueAlong_eq (j k : Fin 4) (hj : IsUnit (f (gradientEntry q j))) (hk : IsUnit (f (gradientEntry q k))) :
    residueAlong q f j hj = residueAlong q f k hk := by
  apply (IsUnit.smul_left_cancel hj).mp
  apply (IsUnit.smul_left_cancel hk).mp
  rw [partial_smul_residueAlong, smul_comm (f (gradientEntry q k)) (f (gradientEntry q j)), partial_smul_residueAlong]
  exact signedOmitted_cross _ _ (gradient_relation q f) j k

end Residue

def patchUnit (q : Poly K) (j : Fin 4) : (Patch q j)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := Patch q j) (gradientEntry q j)).unit

def patchResidue (q : Poly K) (j : Fin 4) : ⋀[Patch q j]^3 Ω[Patch q j⁄K] :=
  residueAlong q (patchMap q j) j (IsLocalization.Away.algebraMap_isUnit (S := Patch q j) (gradientEntry q j))

theorem patchResidue_eq (q : Poly K) (j : Fin 4) :
    patchResidue q j =
      ((↑((patchUnit q j)⁻¹ * (-1 : (Patch q j)ˣ)^j.val) : Patch q j)) •
        exteriorPower.ιMulti (Patch q j) 3 (basis q j) := by
  have hb : dx q (patchMap q j) ∘ j.succAbove = basis q j :=
    funext (fun a => (basis_apply q j a).symm)
  simp only [patchResidue, residueAlong, signedOmitted, hb, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, patchUnit, mul_smul]
  rfl

def tangentToTwoForms (q : Poly K) (j : Fin 4) :
    Derivation K (Patch q j) (Patch q j) ≃ₗ[Patch q j] (⋀[Patch q j]^2 Ω[Patch q j⁄K]) :=
  (KaehlerDifferential.linearMapEquivDerivation K (Patch q j)).symm.trans
    (unitContractionEquiv (basis q j) ((patchUnit q j)⁻¹ * (-1 : (Patch q j)ˣ)^j.val))

theorem tangentToTwoForms_apply (q : Poly K) (j : Fin 4) (v : Derivation K (Patch q j) (Patch q j)) :
    tangentToTwoForms q j v = interior 2 v.liftKaehlerDifferential (patchResidue q j) := by
  rw [patchResidue_eq]
  exact unitContractionEquiv_apply _ _ _

/-- In the chart with the degree-one homogeneous coordinate number i set to one,
the oriented Euler volume has the additional sign from omitting that coordinate. -/
def projectiveResidue (q : Poly K) (i j : Fin 4) : ⋀[Patch q j]^3 Ω[Patch q j⁄K] :=
  (-1 : Patch q j)^i.val • patchResidue q j

theorem partial_smul_projectiveResidue (q : Poly K) (i j : Fin 4) :
    patchMap q j (gradientEntry q j) • projectiveResidue q i j =
      (-1 : Patch q j)^(i.val + j.val) • exteriorPower.ιMulti (Patch q j) 3 (basis q j) := by
  have hb : dx q (patchMap q j) ∘ j.succAbove = basis q j :=
    funext (fun a => (basis_apply q j a).symm)
  have hc := partial_smul_residueAlong q (patchMap q j) j
    (IsLocalization.Away.algebraMap_isUnit (S := Patch q j) (gradientEntry q j))
  change patchMap q j (gradientEntry q j) • patchResidue q j =
    (-1 : Patch q j)^j.val • exteriorPower.ιMulti (Patch q j) 3 (dx q (patchMap q j) ∘ j.succAbove) at hc
  rw [hb] at hc
  calc
    _ = (-1 : Patch q j)^i.val • (patchMap q j (gradientEntry q j) • patchResidue q j) :=
      smul_comm _ _ _
    _ = (-1 : Patch q j)^i.val • ((-1 : Patch q j)^j.val • exteriorPower.ιMulti _ 3 (basis q j)) :=
      congrArg (fun w : ⋀[Patch q j]^3 Ω[Patch q j⁄K] => (-1 : Patch q j)^i.val • w) hc
    _ = _ := by rw [pow_add, mul_smul]

def projectiveTangentToTwoForms (q : Poly K) (i j : Fin 4) :
    Derivation K (Patch q j) (Patch q j) ≃ₗ[Patch q j] (⋀[Patch q j]^2 Ω[Patch q j⁄K]) :=
  (tangentToTwoForms q j).trans (LinearEquiv.smulOfUnit ((-1 : (Patch q j)ˣ)^i.val))

theorem projectiveTangentToTwoForms_apply (q : Poly K) (i j : Fin 4)
    (v : Derivation K (Patch q j) (Patch q j)) :
    projectiveTangentToTwoForms q i j v =
      interior 2 v.liftKaehlerDifferential (projectiveResidue q i j) := by
  change ((↑((-1 : (Patch q j)ˣ)^i.val) : Patch q j)) • tangentToTwoForms q j v = _
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, tangentToTwoForms_apply,
    projectiveResidue, map_smul]

end CycleQ2HodgeEulerContractionCharts

namespace CycleQ2HodgeHypersurfaceVolume

open Module MvPolynomial
open CycleQ2HodgeEulerChartDerivations (Poly Hyp mk)
open CycleQ2HodgeEulerContractionCharts
  (gradientEntry dx Patch patchMap basis basis_apply residueAlong
    partial_smul_residueAlong patchResidue patchResidue_eq patchUnit)
open CycleQ2LiteralThreefoldResidueMinors (signedOmitted signedOmitted_cross)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback onePullback_d)
open CycleQ2AffineDeRhamFunctorial (exteriorPullback_id)
open CycleQ2GeometricExteriorSheaf (exteriorMap_wedge)
open CycleQ2ExteriorTopBaseChange (topCoordinateEquiv)
open scoped KaehlerDifferential

variable {K : Type} [CommRing K] (q : Poly K)
  (hg : Ideal.span (Set.range (gradientEntry q)) = ⊤)

include hg in
theorem bezout : ∃ c : Fin 4 → Hyp q, ∑ j, c j * gradientEntry q j = 1 :=
  Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp hg)

private def coefficient : Fin 4 → Hyp q := Classical.choose (bezout q hg)

private theorem coefficient_identity : ∑ j, coefficient q hg j * gradientEntry q j = 1 :=
  Classical.choose_spec (bezout q hg)

/-- The regular residue on the whole actual affine hypersurface chart. -/
def volume : ⋀[Hyp q]^3 Ω[Hyp q⁄K] :=
  ∑ j, coefficient q hg j • signedOmitted (Hyp q) (dx q (AlgHom.id K (Hyp q))) j

variable {S : Type} [CommRing S] [Algebra K S] (f : Hyp q →ₐ[K] S)

private theorem mapped_coefficient_identity :
    ∑ j, f (coefficient q hg j) * f (gradientEntry q j) = 1 := by
  simpa only [map_sum,map_mul,map_one] using congrArg f (coefficient_identity q hg)

private theorem pull_signedOmitted (j : Fin 4) :
    exteriorPullback f 3 (signedOmitted (Hyp q) (dx q (AlgHom.id K (Hyp q))) j) =
      signedOmitted S (dx q f) j := by
  rw [signedOmitted,map_smulₛₗ,CycleQ2ExactFrameThreeDeRham.exteriorPullback,
    exteriorMap_wedge]
  simp only [map_pow,map_neg,map_one]
  apply congrArg ((-1 : S)^j.val • ·)
  apply congrArg (exteriorPower.ιMulti S 3)
  funext a
  exact onePullback_d f (mk q (X (j.succAbove a)))

/-- All four gradient equations hold after the original algebra map,
including when some individual partials are zero divisors. -/
theorem gradient_smul_volume (j : Fin 4) :
    f (gradientEntry q j) • exteriorPullback f 3 (volume q hg) =
      signedOmitted S (dx q f) j := by
  let z := signedOmitted S (dx q f)
  have hc (a : Fin 4) : f (gradientEntry q j) • z a = f (gradientEntry q a) • z j :=
    signedOmitted_cross _ _ (CycleQ2HodgeEulerContractionCharts.gradient_relation q f) a j
  rw [volume,map_sum]
  simp only [map_smulₛₗ,pull_signedOmitted,Finset.smul_sum]
  change (∑ a, f (gradientEntry q j) • (f (coefficient q hg a) • z a)) = z j
  calc
    _ = ∑ a, (f (coefficient q hg a) * f (gradientEntry q a)) • z j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [smul_comm (f (gradientEntry q j)),hc,mul_smul]
    _ = _ := by rw [← Finset.sum_smul,mapped_coefficient_identity,one_smul]

/-- These equations determine the residue uniquely, so its normalization
does not depend on the chosen Bézout coefficients. -/
theorem volume_unique (ω : ⋀[S]^3 Ω[S⁄K])
    (hω : ∀ j, f (gradientEntry q j) • ω = signedOmitted S (dx q f) j) :
    ω = exteriorPullback f 3 (volume q hg) := by
  let v := exteriorPullback f 3 (volume q hg)
  calc
    ω = (∑ j, f (coefficient q hg j) * f (gradientEntry q j)) • ω := by
      rw [mapped_coefficient_identity,one_smul]
    _ = (∑ j, f (coefficient q hg j) * f (gradientEntry q j)) • v := by
      simp only [Finset.sum_smul,mul_smul]
      exact Finset.sum_congr rfl fun j _ =>
        congrArg (fun a => f (coefficient q hg j) • a)
          ((hω j).trans (gradient_smul_volume q hg f j).symm)
    _ = _ := by rw [mapped_coefficient_identity,one_smul]

theorem volume_eq_residue (j : Fin 4) (hj : IsUnit (f (gradientEntry q j))) :
    exteriorPullback f 3 (volume q hg) = residueAlong q f j hj :=
  (IsUnit.smul_left_cancel hj).mp ((gradient_smul_volume q hg f j).trans
    (partial_smul_residueAlong q f j hj).symm)

theorem volume_on_patch (j : Fin 4) :
    exteriorPullback (patchMap q j) 3 (volume q hg) = patchResidue q j :=
  volume_eq_residue q hg (patchMap q j) j
    (IsLocalization.Away.algebraMap_isUnit (S := Patch q j) _)

theorem coordinateForms_span :
    Submodule.span (Hyp q) (Set.range (dx q (AlgHom.id K (Hyp q)))) = ⊤ := by
  rw [eq_top_iff]
  intro ω _
  obtain ⟨v,rfl⟩ := CycleQ2HodgeCotangentChartPresentation.coordinateMap_surjective q ω
  rw [CycleQ2HodgeCotangentChartPresentation.coordinateMap_apply]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

private theorem omitted_coordinate (s : Set.powersetCard (Fin 4) 3) :
    ∃ j : Fin 4, Set.powersetCard.ofFinEmbEquiv.symm s = Fin.succAboveOrderEmb j := by
  obtain ⟨s,hs⟩ := s
  change s.card = 3 at hs
  have hcard : sᶜ.card = 1 := by simp [Finset.card_compl,hs]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hcard
  have he : s = {j}ᶜ := by rw [← hj,compl_compl]
  subst s
  exact ⟨j,Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb j⟩

private theorem wedge_coefficient (s : Set.powersetCard (Fin 4) 3) :
    ∃ c : Hyp q, c • volume q hg =
      exteriorPower.ιMulti_family (Hyp q) 3 (dx q (AlgHom.id K (Hyp q))) s := by
  obtain ⟨j,hj⟩ := omitted_coordinate s
  refine ⟨(-1 : Hyp q)^j.val * gradientEntry q j,?_⟩
  have hw := gradient_smul_volume q hg (AlgHom.id K (Hyp q)) j
  rw [exteriorPullback_id, AlgHom.id_apply] at hw
  rw [exteriorPower.ιMulti_family,hj,mul_smul,hw]
  let w := exteriorPower.ιMulti (Hyp q) 3 (dx q (AlgHom.id K (Hyp q)) ∘ j.succAbove)
  change (-1 : Hyp q)^j.val • ((-1 : Hyp q)^j.val • w) = w
  have hsign : (-1 : Hyp q)^j.val * (-1 : Hyp q)^j.val = 1 := by
    calc
      _ = ((-1 : Hyp q) * (-1 : Hyp q))^j.val := (mul_pow _ _ _).symm
      _ = (1 : Hyp q)^j.val := congrArg (fun a : Hyp q => a^j.val) (by ring)
      _ = 1 := one_pow _
  calc
    _ = ((-1 : Hyp q)^j.val * (-1 : Hyp q)^j.val) • w := smul_smul _ _ _
    _ = w := (congrArg (fun a : Hyp q => a • w) hsign).trans (one_smul (Hyp q) w)

private theorem volume_surjective : Function.Surjective (fun c : Hyp q => c • volume q hg) := by
  let m := LinearMap.toSpanSingleton (Hyp q) (⋀[Hyp q]^3 Ω[Hyp q⁄K]) (volume q hg)
  have hle : Submodule.span (Hyp q)
      (Set.range (exteriorPower.ιMulti_family (Hyp q) 3 (dx q (AlgHom.id K (Hyp q))))) ≤
      LinearMap.range m := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact wedge_coefficient q hg s
  have htop := exteriorPower.ιMulti_family_span_of_span (n := 3) (Hyp q) (coordinateForms_span q)
  exact LinearMap.range_eq_top.mp (top_le_iff.mp (htop ▸ hle) : LinearMap.range m = ⊤)

private theorem patch_volume_bijective (j : Fin 4) :
    Function.Bijective (fun c : Patch q j => c • patchResidue q j) := by
  let u : (Patch q j)ˣ := (patchUnit q j)⁻¹ * (-1 : (Patch q j)ˣ)^j.val
  let e := (LinearEquiv.smulOfUnit u : Patch q j ≃ₗ[Patch q j] Patch q j).trans
    (topCoordinateEquiv (basis q j)).symm
  have he (a : Patch q j) : e a = a • patchResidue q j := by
    rw [patchResidue_eq]
    change ((u : Patch q j) * a) • exteriorPower.ιMulti (Patch q j) 3 (basis q j) =
      a • ((u : Patch q j) • exteriorPower.ιMulti (Patch q j) 3 (basis q j))
    rw [smul_smul,mul_comm]
  have hef : (e : Patch q j → ⋀[Patch q j]^3 Ω[Patch q j⁄K]) =
      (fun a => a • patchResidue q j) := funext he
  rw [← hef]
  exact e.bijective

private theorem volume_injective : Function.Injective (fun c : Hyp q => c • volume q hg) := by
  intro c d hcd
  apply Localization.algebraMap_injective_of_span_eq_top _ hg
  funext a
  obtain ⟨a,⟨j,rfl⟩⟩ := a
  simp only [Pi.algebraMap_apply]
  apply (patch_volume_bijective q j).injective
  have he := congrArg (exteriorPullback (patchMap q j) 3) hcd
  simp only [map_smulₛₗ] at he
  rw [volume_on_patch q hg j] at he
  simpa only [AlgHom.toRingHom_eq_coe,patchMap,IsScalarTower.coe_toAlgHom] using he

/-- Every actual three-form has a unique coefficient in this regular
residue, over the coefficient ring itself. -/
theorem volume_bijective : Function.Bijective (fun c : Hyp q => c • volume q hg) :=
  ⟨volume_injective q hg,volume_surjective q hg⟩

def volumeEquiv : Hyp q ≃ₗ[Hyp q] (⋀[Hyp q]^3 Ω[Hyp q⁄K]) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton (Hyp q) _ (volume q hg))
    (volume_bijective q hg)

theorem volumeEquiv_apply (c : Hyp q) : volumeEquiv q hg c = c • volume q hg := rfl

end CycleQ2HodgeHypersurfaceVolume

end
