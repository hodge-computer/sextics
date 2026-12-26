import HodgeComputer.Constructions.EllipticPoints.TraceElimination

/-!
# Reading the vector field of a regular primitive

The coordinates b,c,d,e remain a differential basis after inverting S.
A three-form on that localization can therefore be written using four
coefficients in the localization. Passage to the fraction field preserves
those coefficients and the signed contraction.
-/

noncomputable section
namespace EllipticPoints.Explicit
open EllipticPoints.Affine CyclicCover CyclicCover.Skew Change.Skew Forms
open HodgeComputer.CechDeRham KaehlerDifferential

section
variable (A : Type) [CommRing A] [Algebra ℂ A] [Algebra Poly A] [IsScalarTower ℂ Poly A]
  [Algebra.FormallyEtale Poly A]

def baseCoord (i : Fin 4) : A := algebraMap Poly A (MvPolynomial.X i)
def etaleBasis : Module.Basis (Fin 4) A (KaehlerDifferential ℂ A) :=
  ((mvPolynomialBasis ℂ (Fin 4)).baseChange A).map
    (tensorKaehlerEquivOfFormallyEtale ℂ Poly A)

theorem etaleBasis_apply (i : Fin 4) :
    etaleBasis A i = KaehlerDifferential.D ℂ A (baseCoord A i) := by
  rw [etaleBasis,Module.Basis.map_apply,Module.Basis.baseChange_apply,mvPolynomialBasis_apply,
    tensorKaehlerEquivOfFormallyEtale_apply,mapBaseChange_tmul,one_smul,map_D]
  rfl

def etaleChart : Forms.Chart ℂ A 4 where
  x := baseCoord A
  d i := ((etaleBasis A).coord i).compDer (KaehlerDifferential.D ℂ A)
  action i j := by
    change (etaleBasis A).coord i (KaehlerDifferential.D ℂ A _) = _
    rw [← etaleBasis_apply,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  expansion a := by
    have h := (etaleBasis A).sum_repr (KaehlerDifferential.D ℂ A a)
    simp only [etaleBasis_apply] at h
    exact h.symm

end

theorem principal_etale (S : Poly) : Algebra.FormallyEtale Poly (Principal S) := by
  let := chart_etale
  let : Algebra.FormallyEtale U (Principal S) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (polyMap S))
  exact Algebra.FormallyEtale.comp Poly U _

theorem contract_surj (S : Poly) :
    Function.Surjective (contraction (loc S ∘ coord)) := by
  let := principal_etale S
  have h : contraction (loc S ∘ coord) = (etaleChart (Principal S)).contract := by
    funext v
    simp only [contraction,Forms.Chart.contract,Forms.Chart.faces_apply]
    rfl
  rw [h]
  exact Forms.Chart.contract_surjective _

theorem contraction_map {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (t c : Fin 4 → A) :
    deRhamMap φ 3 (contraction t c) = contraction (φ ∘ t) (φ ∘ c) := by
  rw [contraction,contraction,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [deRhamMap_smul,map_mul,map_pow,map_neg,map_one,map_volume]
  rfl

theorem volume_cancel : Function.Injective (fun c : Cover => c • volume ℂ x) := by
  have : Module.Free Cover (deRhamModule ℂ Cover 4) :=
    Module.Free.of_basis (Skew.generic.basis.exteriorPower 4)
  exact smul_left_injective Cover Skew.generic.volume_ne

theorem evaluate_contraction {S : Poly} (hs : S ≠ 0) (v : Fin 4 → Principal S) :
    deRhamDiff ℂ Cover 3 (deRhamMap (genericMap hs) 3 (contraction (loc S ∘ coord) v)) =
      (∑ i, δ i (genericMap hs (v i))) • volume ℂ x := by
  have he : genericMap hs ∘ (loc S ∘ coord) = x := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,generic_local,toField_coord]
  rw [contraction_map,he,contraction_generic,Forms.Chart.diff_contract]
  rfl

theorem regular_divergence {S : Poly} (hs : S ≠ 0) (χ : ℂ) (hχ : χ ≠ 0)
    (h : HasPrimitive (deRhamMap (loc S) 4 (form χ))) :
    ∃ v : Fin 4 → Principal S, ∑ i, δ i (genericMap hs (v i)) = phi (x 2) w := by
  obtain ⟨η,hη⟩ := h
  let k : ℂ := -χ/6
  have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr hχ) (by norm_num)
  obtain ⟨v,hv⟩ := contract_surj S (k⁻¹ • η)
  refine ⟨v,volume_cancel ?_⟩
  change (∑ i, δ i (genericMap hs (v i))) • volume ℂ x = phi (x 2) w • volume ℂ x
  have he : Skew.residueForm χ = k • (phi (x 2) w • volume ℂ x) := by
    rw [Skew.residueForm,Skew.residueScalar,Residue.coefficient_eq,
      ← smul_assoc k,Algebra.smul_def]
    congr 1
    unfold k
    rw [map_div₀,map_neg,map_ofNat]
    ring
  rw [← evaluate_contraction hs v,hv,← deRhamMap_diff,map_smul,hη,map_smul,
    ← LinearMap.comp_apply,← deRhamMap_comp,generic_loc,toField_form,he]
  exact inv_smul_smul₀ hk (phi (x 2) w • volume ℂ x)

theorem pair_of_primitive {S : Poly} (hs : S ≠ 0) (χ : ℂ) (hχ : χ ≠ 0)
    (h : HasPrimitive (deRhamMap (loc S) 4 (form χ))) :
    ∃ m : ℕ, ∃ a b : Poly, Solves (frac (g*S) m a) (frac (g*S) m b) := by
  obtain ⟨v,hv⟩ := regular_divergence hs χ hχ h
  exact descended_pair hs v hv

end EllipticPoints.Explicit
