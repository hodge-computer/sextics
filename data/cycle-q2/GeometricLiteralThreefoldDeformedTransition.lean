import Proposal.GeometricLiteralThreefoldDeformedVolume
import Proposal.GeometricLiteralThreefoldResidueGluing
import Mathlib.RingTheory.FiniteType

/-! Coordinate independence of the oriented relative residue of the first-order sextic.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldDeformedTransition

open Module MvPolynomial CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiEquations
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldKodairaSpencer CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldLiftDifference CycleQ2LiteralThreefoldDeformedVolume
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldResidueMinors
  CycleQ2IncidenceDehomogenizedChart CycleQ2LiteralThreefoldResidueGluing
  CycleQ2ExteriorTopBaseChange
open scoped TensorProduct

section Conormal
variable {R : Type} [CommRing R] [Algebra ℂ R] (S : Type) [CommRing S] [Algebra R S]

private def ambientD (v : R) : S ⊗[R] KaehlerDifferential ℂ R :=
  (1 : S) ⊗ₜ[R] KaehlerDifferential.D ℂ R v

private theorem ambientD_mul (a b : R) :
    ambientD S (a*b) = algebraMap R S a • ambientD S b + algebraMap R S b • ambientD S a := by
  simp only [ambientD, Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
    IsScalarTower.algebraMap_smul]

private theorem ambientD_polynomial (x : Index → R) (p : P) :
    ambientD S (aeval x p) = ∑ j : Fin 4,
      algebraMap R S (aeval x (pderiv (coordIndex j) p)) • restrictedDifferentials S x j := by
  rw [ambientD, differential_polynomial, TensorProduct.tmul_sum]
  rw [← Equiv.sum_comp coordIndex (fun j => (1 : S) ⊗ₜ[R]
    ((aeval x (pderiv j p)) • KaehlerDifferential.D ℂ R (aeval x (X j))))]
  simp only [TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul, restrictedDifferentials, aeval_X]

private def row (i : Fin 4) (x : Index → R) (e : S) (j : Fin 4) : S :=
  algebraMap R S (aeval x (pderiv (coordIndex j) (seedF i))) -
    e * algebraMap R S (aeval x (pderiv (coordIndex j) (test i)))

private theorem row_sum (i : Fin 4) (x : Index → R) (e : S) :
    ∑ j, row S i x e j • restrictedDifferentials S x j =
      ambientD S (aeval x (seedF i)) - e • ambientD S (aeval x (test i)) := by
  rw [ambientD_polynomial, ambientD_polynomial, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let a := algebraMap R S (aeval x (pderiv (coordIndex j) (seedF i)))
  let b := algebraMap R S (aeval x (pderiv (coordIndex j) (test i)))
  let m := restrictedDifferentials S x j
  exact (sub_smul a (e*b) m).trans (congrArg (fun z => a • m - z) (mul_smul e b m))

/-- The term coming from differentiating the coordinate factor cancels against
the test sextic, using the full equation F = ε B at the lifted point. -/
theorem row_change (i j : Fin 4) (x : Index → R) (t : R)
    (ht : t * linearValues i x j = 1) (e : S)
    (he : algebraMap R S (aeval x (seedF i)) = e * algebraMap R S (aeval x (test i))) :
    ∑ a, row S j (changedCoordinate i j x t) e a •
        restrictedDifferentials S (changedCoordinate i j x t) a =
      (algebraMap R S t)^6 • ∑ a, row S i x e a • restrictedDifferentials S x a := by
  rw [row_sum, row_sum,
    show aeval (changedCoordinate i j x t) (seedF j) = t^6 * aeval x (seedF i) from
      seedF_change i j x t ht,
    show aeval (changedCoordinate i j x t) (test j) = t^6 * aeval x (test i) from
      homogeneous_change i j x t ht _ test_homogeneous, ambientD_mul, ambientD_mul, he, map_pow]
  simp only [smul_add, smul_sub, mul_smul]
  rw [smul_comm e ((algebraMap R S t)^6)]
  abel

end Conormal

variable {S : Type} [CommRing S] [Algebra ℂ S]

private theorem map_aeval {R : Type} [CommRing R] [Algebra ℂ R] (h : R →ₐ[ℂ] Jet S)
    (x : Index → R) (p : P) : h (aeval x p) = aeval (fun a => h (x a)) p := by
  have e : h.comp (aeval x) = aeval (fun a => h (x a)) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, aeval_X]
  exact AlgHom.congr_fun e p

private def overlapMap (k : Fin 3) (x : Index → Jet S) (hu : IsUnit (x (some k))) :
    AmbientOverlap k →ₐ[ℂ] Jet S :=
  IsLocalization.Away.liftAlgHom (X (some k) : P) (f := aeval x) (by simpa only [aeval_X] using hu)

private theorem overlapMap_x (k : Fin 3) (x : Index → Jet S) (hu : IsUnit (x (some k))) (a : Index) :
    overlapMap k x hu (overlapCoordinates k a) = x a :=
  (IsLocalization.Away.lift_eq (S := AmbientOverlap k) (g := (aeval x).toRingHom)
    (X (some k)) (by change IsUnit (aeval x (X (some k))); rwa [aeval_X]) (X a)).trans (aeval_X _ _)

private theorem overlapMap_inverse (k : Fin 3) (x : Index → Jet S) (hu : IsUnit (x (some k)))
    (u : Jet S) (h : u * x (some k) = 1) : overlapMap k x hu (overlapInverse k) = u := by
  apply hu.mul_right_cancel
  rw [h, ← overlapMap_x k x hu (some k), ← map_mul, overlapInverse_mul, map_one]

attribute [local instance] CycleQ2LiteralThreefoldDeformedVolume.dualAlgebra
  CycleQ2LiteralThreefoldDeformedVolume.dualTower

set_option maxHeartbeats 1200000 in
/-- Both oriented relative residues pull back to the same actual relative
Kähler three-form at a lifted point in a weight-one chart overlap. -/
theorem volume_change (i : Fin 4) (k : Fin 3) (x : Lift i S) (u : Jet S)
    (hu : u * linearValues i x.x (i.succAbove k) = 1)
    (f : T i →ₐ[ℂ] S) (hx : LiesOver x f) (g : T (i.succAbove k) →ₐ[ℂ] S)
    (hy : LiesOver (change x (i.succAbove k) u hu) g) :
    (-1 : Jet S)^(i.succAbove k).val • volume (change x _ u hu) g hy =
      (-1 : Jet S)^i.val • volume x f hx := by
  let j := i.succAbove k
  let y := change x j u hu
  have hi : u * x.x (some k) = 1 := by simpa only [linearValues, Fin.insertNth_apply_succAbove] using hu
  have hunit : IsUnit (x.x (some k)) := isUnit_iff_exists_inv'.mpr ⟨u, hi⟩
  let h := overlapMap k x.x hunit
  let : Algebra (AmbientOverlap k) (Jet S) := h.toRingHom.toAlgebra
  let : IsScalarTower ℂ (AmbientOverlap k) (Jet S) := IsScalarTower.of_algHom h
  let x₀ := overlapCoordinates k
  let u₀ := overlapInverse k
  let y₀ := changedCoordinate i j x₀ u₀
  have hₓ : (fun a => h (x₀ a)) = x.x := funext (overlapMap_x k x.x hunit)
  have hᵤ : h u₀ = u := overlapMap_inverse k x.x hunit u hi
  have hᵧ : (fun a => h (y₀ a)) = y.x := by
    funext a
    change h (changedCoordinate i j x₀ u₀ a) = changedCoordinate i j x.x u a
    rw [show h (changedCoordinate i j x₀ u₀ a) = _ from map_changedCoordinate h.toRingHom i j x₀ u₀ a]
    change changedCoordinate i j (fun a => h (x₀ a)) (h u₀) a = _
    rw [hₓ, hᵤ]
  let E := Jet S
  let b := (overlapBasis k).baseChange E
  let v := restrictedDifferentials E y₀
  let p := (KaehlerDifferential.map ℂ Dual E E).comp
    (KaehlerDifferential.mapBaseChange ℂ (AmbientOverlap k) E)
  have hb : ⇑b = restrictedDifferentials E x₀ := by
    funext a
    simp only [b, Basis.baseChange_apply, overlapBasis_apply]
    rfl
  have hpd (z : Index → AmbientOverlap k) (a : Fin 4) :
      p (restrictedDifferentials E z a) = KaehlerDifferential.D Dual E (h (z (coordIndex a))) := by
    simp only [p, restrictedDifferentials, LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul,
      KaehlerDifferential.map_D]
    let a₀ := h (z (coordIndex a))
    exact (congrArg (KaehlerDifferential.map ℂ Dual E E)
      (one_smul E (KaehlerDifferential.D ℂ E a₀))).trans (KaehlerDifferential.map_D ℂ Dual E E a₀)
  have hpb : p ∘ b = coordinateDifferential x := by
    rw [hb]
    funext a
    exact (hpd _ _).trans (congrArg (KaehlerDifferential.D Dual E) (congrFun hₓ _))
  have hpv : p ∘ v = coordinateDifferential y := by
    funext a
    exact (hpd _ _).trans (congrArg (KaehlerDifferential.D Dual E) (congrFun hᵧ _))
  have hrow (l : Fin 4) (z : Index → AmbientOverlap k) (w : Lift l S)
      (hw : (fun a => h (z a)) = w.x) :
      row E l z (epsilon S) = gradient w := by
    funext a
    change h (aeval z _) - epsilon S * h (aeval z _) = _
    simp only [map_aeval, hw, gradient]
  have hn : ∑ a, gradient y a • v a = u^6 • ∑ a, gradient x a • b a := by
    rw [hb, ← hrow j y₀ y hᵧ, ← hrow i x₀ x hₓ, ← hᵤ]
    apply row_change E i j x₀ u₀
    · simpa only [j, x₀, u₀, linearValues, Fin.insertNth_apply_succAbove] using overlapInverse_mul k
    · change h (aeval x₀ _) = epsilon S * h (aeval x₀ _)
      rw [map_aeval, map_aeval, hₓ]
      exact x.equation
  have hv : (-1 : E)^j.val * b.det v = u^6 * (-1 : E)^i.val := by
    have hw : (-1 : E)^j.val • exteriorPower.ιMulti E 4 v =
        u^6 • ((-1 : E)^i.val • exteriorPower.ιMulti E 4 b) := by
      rw [hb, ← hᵤ]
      exact orientedRestrictedVolume_change i k E
    have e := congrArg (topCoordinate b) hw
    simp only [map_smul, smul_eq_mul] at e
    rw [topCoordinate_basis, mul_one, topCoordinate_wedge] at e
    exact e
  obtain ⟨c,hc⟩ := gradient_bezout x f hx
  obtain ⟨c',hc'⟩ := gradient_bezout y g hy
  apply bezout_residue_change b p (gradient x) (gradient y) c c' hc hc' v (u^6) _ _
    ((isUnit_iff_exists_inv.mpr ⟨x.x (some k), hi⟩).pow 6) hv hn
  · change ∑ a, gradient x a • (p ∘ b) a = 0
    rw [hpb]
    exact conormal x
  · intro a
    rw [hpb]
    exact gradient_smul_volume x f hx a
  · intro a
    rw [hpv]
    exact gradient_smul_volume y g hy a

/-- The normalization appearing in the actual Kodaira–Spencer edge preserves
the oriented relative volume, before taking its infinitesimal coefficient. -/
theorem normalized_volume (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S) :
    (-1 : Jet S)^(i.succAbove k).val • volume (normalizedLift i k g)
        (g.comp (fixedTargetMap i k)) (normalizedLift_fst i k g) =
      (-1 : Jet S)^i.val • volume (sourceLift i k g) (g.comp (sourceMap i k))
        (canonical_liesOver i (g.comp (sourceMap i k))) :=
  volume_change i k _ _ (sourceUnit_normalizes i k g) _ _ _ _

end CycleQ2LiteralThreefoldDeformedTransition

namespace CycleQ2LiteralThreefoldDeformedTransition.MarkedVolume

open CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueGluing
  CycleQ2GeometricIncidenceProj CycleQ2IncidenceDehomogenizedChart
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldLiftDifference

open Module MvPolynomial
open CycleQ2LiteralThreefoldResidueMinors (coordIndex signedOmitted)
open CycleQ2GeometricIncidenceProj (geometricWeight)
variable {K S : Type} [CommRing K] [Algebra ℂ K] [CommRing S] [Algebra K S]
local notation "I" => Option (Fin 3)
local notation "E" => TrivSqZeroExt S (Fin 4 → S)

private theorem jet_fst (x : I → E) (F : MvPolynomial I K) :
    (aeval x F).fst = aeval (fun l => (x l).fst) F := by
  have h : (TrivSqZeroExt.fstHom K S (Fin 4 → S)).comp (aeval x) = aeval (fun l => (x l).fst) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp
  exact AlgHom.congr_fun h F

private theorem jet_snd (x : I → E) (F : MvPolynomial I K) :
    (aeval x F).snd = ∑ l : Fin 4, aeval (fun a => (x a).fst) (pderiv (coordIndex l) F) •
      (x (coordIndex l)).snd := by
  rw [Equiv.sum_comp coordIndex (fun a => aeval (fun r => (x r).fst) (pderiv a F) • (x a).snd)]
  let f : MvPolynomial I K →ₐ[K] S := aeval (fun a => (x a).fst)
  induction F using MvPolynomial.induction_on with
  | C c => simp; rfl
  | add p q hp hq => simp only [map_add, TrivSqZeroExt.snd_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p l hp =>
    have h₁ : (∑ a : I, (f (pderiv a p) * f (X l)) • (x a).snd) =
        f (X l) • ∑ a : I, f (pderiv a p) • (x a).snd := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [smul_smul, mul_comm]
    have h₂ : (∑ a : I, (f p * f (pderiv a (X l))) • (x a).snd) =
        f p • (x l).snd := by simp [pderiv_X, Pi.single_apply, apply_ite]
    rw [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, hp, jet_fst, jet_fst, aeval_X]
    simp only [pderiv_mul, map_add, map_mul, add_smul, Finset.sum_add_distrib]
    change _ = (∑ a : I, (f (pderiv a p) * f (X l)) • (x a).snd) +
      ∑ a : I, (f p * f (pderiv a (X l))) • (x a).snd
    rw [h₁, h₂]
    exact add_comm _ _

private def formalCoordinate (x : I → S) (a : I) : E :=
  (x a, Pi.basisFun S (Fin 4) (coordIndex.symm a))

private def formalInverse (k : Fin 3) (t : S) : E :=
  (t, -(t^2) • Pi.basisFun S (Fin 4) k.succ)

private theorem formalInverse_mul (i : Fin 4) (k : Fin 3) (x : I → S) (t : S)
    (ht : t * x (some k) = 1) :
    formalInverse k t * linearValues i (formalCoordinate x) (i.succAbove k) = 1 := by
  rw [linearValues, Fin.insertNth_apply_succAbove]
  apply TrivSqZeroExt.ext
  · exact ht
  · rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
    change t • Pi.basisFun S (Fin 4) k.succ + x (some k) • (-(t^2) • Pi.basisFun S (Fin 4) k.succ) = 0
    rw [smul_smul, ← add_smul]
    have h : t + x (some k) * -(t^2) = 0 := by linear_combination -t * ht
    rw [h, zero_smul]

private theorem formalLinear_fst (i l : Fin 4) (x : I → S) :
    (linearValues i (formalCoordinate x) l).fst = linearValues i x l := by
  refine Fin.succAboveCases i ?_ (fun a => ?_) l <;> simp [linearValues, formalCoordinate]

private theorem formalLinear_snd (i l : Fin 4) (x : I → S) :
    (linearValues i (formalCoordinate x) l).snd = linearDirections (R := S) i l := by
  refine Fin.succAboveCases i ?_ (fun a => ?_) l <;>
    simp [linearValues, linearDirections, formalCoordinate, coordIndex]

private theorem formalChange_fst (i : Fin 4) (k : Fin 3) (x : I → S) (t : S) (a : I) :
    (changedCoordinate i (i.succAbove k) (formalCoordinate x) (formalInverse k t) a).fst =
      changedCoordinate i (i.succAbove k) x t a := by
  cases a with
  | none => simp [changedCoordinate, formalCoordinate, formalInverse]
  | some l =>
    change (linearValues i (formalCoordinate x) _ * formalInverse k t).fst = linearValues i x _ * t
    rw [TrivSqZeroExt.fst_mul, formalLinear_fst]
    rfl

private theorem formalChange_snd (i : Fin 4) (k : Fin 3) (x : I → S) (t : S) (l : Fin 4) :
    (changedCoordinate i (i.succAbove k) (formalCoordinate x) (formalInverse k t) (coordIndex l)).snd =
      jacobianColumns i k x t l := by
  induction l using Fin.cases with
  | zero =>
    change ((formalCoordinate x none) * formalInverse k t ^ 2).snd = _
    rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul, TrivSqZeroExt.snd_pow, TrivSqZeroExt.fst_pow]
    simp only [formalInverse, formalCoordinate, jacobianColumns, Fin.cons_zero, coordIndex,
      Nat.pred_eq_sub_one, Nat.reduceSub, pow_one, finSuccEquiv_symm_none, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk]
    ext n
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  | succ l =>
    change (linearValues i (formalCoordinate x) ((i.succAbove k).succAbove l) * formalInverse k t).snd = _
    rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul, formalLinear_fst, formalLinear_snd]
    simp only [formalInverse, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, jacobianColumns, Fin.cons_succ, smul_smul]
    module

/-- The two actual affine gradient rows transform by the same sixth power
as the ambient determinant, after evaluation on the hypersurface. -/
theorem gradient_change (F : MvPolynomial (Fin 5) K) (hF : F.IsWeightedHomogeneous geometricWeight 6)
    (i : Fin 4) (k : Fin 3) (x : I → S) (t : S) (ht : t * x (some k) = 1)
    (hz : aeval x (dehomogenize i F) = 0) :
    (∑ l : Fin 4, aeval (changedCoordinate i (i.succAbove k) x t)
      (pderiv (coordIndex l) (dehomogenize (i.succAbove k) F)) • jacobianColumns i k x t l) =
      t ^ 6 • ∑ l : Fin 4, aeval x (pderiv (coordIndex l) (dehomogenize i F)) • Pi.basisFun S (Fin 4) l := by
  letI : Algebra ℂ E := ((algebraMap K E).comp (algebraMap ℂ K)).toAlgebra
  have h := congrArg TrivSqZeroExt.snd (homogeneous_change_over i (i.succAbove k) (formalCoordinate x)
    (formalInverse k t) (formalInverse_mul i k x t ht) F hF)
  rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul, TrivSqZeroExt.fst_pow, jet_fst] at h
  change _ = t^6 • _ + aeval x (dehomogenize i F) • _ at h
  rw [hz, zero_smul, add_zero, jet_snd, jet_snd] at h
  simpa only [formalChange_fst, formalChange_snd, formalCoordinate, Equiv.symm_apply_apply, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk] using h

/-- Pullbacks of the Bézout residues agree in relative Kähler degree three
on a weighted chart intersection. -/
theorem oriented_change (F : MvPolynomial (Fin 5) K) (hF : F.IsWeightedHomogeneous geometricWeight 6)
    (i : Fin 4) (k : Fin 3) (x y : I → S) (t : S) (ht : t * x (some k) = 1)
    (hy : y = changedCoordinate i (i.succAbove k) x t)
    (hz : aeval x (dehomogenize i F) = 0)
    (c c' : Fin 4 → S)
    (hc : ∑ l, c l * aeval x (pderiv (coordIndex l) (dehomogenize i F)) = 1)
    (hc' : ∑ l, c' l * aeval y
      (pderiv (coordIndex l) (dehomogenize (i.succAbove k) F)) = 1)
    (ω ω' : ⋀[S]^3 (KaehlerDifferential K S))
    (hω : ∀ l, aeval x (pderiv (coordIndex l) (dehomogenize i F)) • ω =
      signedOmitted S (fun a => KaehlerDifferential.D K S (x (coordIndex a))) l)
    (hω' : ∀ l, aeval y
      (pderiv (coordIndex l) (dehomogenize (i.succAbove k) F)) • ω' =
      signedOmitted S (fun a => KaehlerDifferential.D K S
        (y (coordIndex a))) l) :
    (-1 : S)^(i.succAbove k).val • ω' = (-1 : S)^i.val • ω := by
  subst y
  let j := i.succAbove k
  let b := Pi.basisFun S (Fin 4)
  let v := jacobianColumns i k x t
  let q := differentialRealization K x
  have hb : q ∘ b = fun l => KaehlerDifferential.D K S (x (coordIndex l)) :=
    funext (realization_basis K x)
  have hv : q ∘ v = fun l => KaehlerDifferential.D K S (changedCoordinate i j x t (coordIndex l)) :=
    funext (realizedColumn K i k x t ht)
  have hg := (isUnit_of_dvd_one ⟨x (some k),ht.symm⟩ : IsUnit t).pow 6
  have hdet : (-1 : S)^j.val * b.det v = t^6 * (-1)^i.val := by
    rw [Basis.det_apply, jacobianColumns_det, pow_add]
    have h : (-1 : S)^j.val * (-1)^j.val = 1 := by rw [← mul_pow]; simp
    change (-1 : S)^j.val * ((-1)^i.val * (-1)^j.val * t^6) = _
    linear_combination (-1 : S)^i.val*t^6*h
  apply bezout_residue_change b q _ _ c c' hc hc' v (t^6) _ _ hg hdet
    (gradient_change F hF i k x t ht hz)
  · change (∑ l, aeval x (pderiv (coordIndex l) (dehomogenize i F)) • (q ∘ b) l) = 0
    rw [hb, Equiv.sum_comp coordIndex (fun a => aeval x (pderiv a (dehomogenize i F)) •
      KaehlerDifferential.D K S (x a))]
    have he := CycleQ2PolynomialChainRule.apply (aeval x) (KaehlerDifferential.D K S) (dehomogenize i F)
    simpa only [hz, map_zero, aeval_X] using he.symm
  · rw [hb]
    exact hω
  · rw [hv]
    exact hω'

/-- If source coordinate differentials omitting one index are a basis,
then on a target partial open the three retained target differentials are
a basis as well. The Jacobian and conormal control the change. -/
theorem retained_basis (F : MvPolynomial (Fin 5) K) (i : Fin 4) (k : Fin 3)
    (x : I → S) (t : S) (ht : t * x (some k) = 1)
    (a b : Fin 4) (e : Basis (Fin 3) S (KaehlerDifferential K S))
    (he : ∀ l, e l = KaehlerDifferential.D K S (x (coordIndex (a.succAbove l))))
    (hz : aeval (changedCoordinate i (i.succAbove k) x t) (dehomogenize (i.succAbove k) F) = 0)
    (hg : IsUnit (aeval (changedCoordinate i (i.succAbove k) x t)
      (pderiv (coordIndex b) (dehomogenize (i.succAbove k) F)))) :
    ∃ e' : Basis (Fin 3) S (KaehlerDifferential K S), ∀ l, e' l =
      KaehlerDifferential.D K S (changedCoordinate i (i.succAbove k) x t (coordIndex (b.succAbove l))) := by
  let j := i.succAbove k
  let y := changedCoordinate i j x t
  let v := fun l : Fin 4 => KaehlerDifferential.D K S (y (coordIndex l))
  let g := fun l : Fin 4 => aeval y (pderiv (coordIndex l) (dehomogenize j F))
  let W := Submodule.span S (Set.range (v ∘ b.succAbove))
  have hv : ∑ l : Fin 4, g l • v l = 0 := by
    have h := CycleQ2PolynomialChainRule.apply (aeval y) (KaehlerDifferential.D K S) (dehomogenize j F)
    change (aeval y) (dehomogenize j F) = 0 at hz
    rw [Equiv.sum_comp coordIndex (fun u => aeval y (pderiv u (dehomogenize j F)) •
      KaehlerDifferential.D K S (y u))]
    simpa only [hz, map_zero, aeval_X] using h.symm
  have hW (l : Fin 4) : v l ∈ W := by
    refine Fin.succAboveCases b ?_ (fun n => Submodule.subset_span ⟨n,rfl⟩) l
    rw [Fin.sum_univ_succAbove (fun m => g m • v m) b, add_eq_zero_iff_eq_neg] at hv
    have hsum : g b • v b ∈ W := hv ▸ W.neg_mem
      (Submodule.sum_mem W (fun n _ => W.smul_mem _ (Submodule.subset_span ⟨n,rfl⟩)))
    exact (W.smul_mem_iff_of_isUnit hg).mp hsum
  let d := differentialRealization K x
  let m := jacobianColumns i k x t
  have hdet : IsUnit ((Pi.basisFun S (Fin 4)).det m) := by
    rw [Basis.det_apply, jacobianColumns_det]
    exact (isUnit_one.neg.pow _).mul ((isUnit_of_dvd_one ⟨x (some k),ht.symm⟩ : IsUnit t).pow _)
  have hm : Submodule.span S (Set.range m) = ⊤ := ((Pi.basisFun S (Fin 4)).is_basis_iff_det.mpr hdet).2
  have hsub : Submodule.span S (Set.range m) ≤ W.comap d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    change d (m l) ∈ W
    rw [show d (m l) = v l from realizedColumn K i k x t ht l]
    exact hW l
  have hEt (l : Fin 3) : e l ∈ W := by
    rw [he l, ← realization_basis K x (a.succAbove l)]
    exact hsub (hm ▸ Submodule.mem_top)
  have htop : W = ⊤ := top_unique (e.span_eq ▸ Submodule.span_le.mpr (Set.forall_mem_range.mpr hEt))
  let T := e.constr S (v ∘ b.succAbove)
  have hR : W ≤ LinearMap.range T := Submodule.span_le.mpr <|
    Set.forall_mem_range.mpr fun l => ⟨e l,e.constr_basis _ _ _⟩
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.mp (top_unique (htop ▸ hR))
  let : Module.Finite S (KaehlerDifferential K S) := Module.Finite.of_basis e
  let f := LinearEquiv.ofBijective T (OrzechProperty.bijective_of_surjective_endomorphism T hsurj)
  refine ⟨e.map f, fun l => ?_⟩
  change T (e l) = _
  exact e.constr_basis S (v ∘ b.succAbove) l

section Marked

open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiber
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldChartVolume
  CycleQ2LiteralThreefoldLiftDifference.MarkedDifference
  CycleQ2GeometricExteriorSheaf
open MarkedSpread

variable {S : Type} [CommRing S] [Algebra ParameterAlgebra S]

/-- Relative exterior pullback of a marked chart form to an algebra of that chart. -/
def pull {m : Fin 4} (φ : FamilyChart m →ₐ[ParameterAlgebra] S) (n : ℕ) :=
  exteriorMap φ.toRingHom
    (CycleQ2LiteralThreefoldChartVolume.Relative.baseChangeWithD (AlgHom.id ℂ ParameterAlgebra) φ.toRingHom φ.commutes).val n

def point {m : Fin 4} (φ : FamilyChart m →ₐ[ParameterAlgebra] S) (a : I) : S :=
  φ (familyBasePoint m (X a))

theorem eval_point {m : Fin 4} (φ : FamilyChart m →ₐ[ParameterAlgebra] S)
    (p : MvPolynomial I ParameterAlgebra) :
    aeval (point φ) p = φ (familyBasePoint m p) := by
  have e : aeval (point φ) = φ.comp (familyBasePointAlg m) := by
    apply MvPolynomial.algHom_ext
    intro a
    rw [aeval_X]
    rfl
  exact AlgHom.congr_fun e p

theorem weights_point {m : Fin 4} (φ : FamilyChart m →ₐ[ParameterAlgebra] S) :
    ∑ l : Fin 4, φ (familyWeight m (coordIndex l)) *
      aeval (point φ) (pderiv (coordIndex l) (familyEquation m)) = 1 := by
  simp only [eval_point, ← map_mul, ← map_sum]
  rw [Equiv.sum_comp coordIndex (fun a => familyWeight m a *
    familyBasePoint m (pderiv a (familyEquation m))), familyWeight_pairing, map_one]

private theorem exterior_signed {A B M N : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]
    (φ : A →+* B) (d : M →ₛₗ[φ] N) (v : Fin 4 → M) (l : Fin 4) :
    exteriorMap φ d 3 (signedOmitted A v l) = signedOmitted B (d ∘ v) l := by
  rw [signedOmitted, map_smulₛₗ, map_pow, map_neg, map_one, exteriorMap_wedge]
  rfl

theorem gradient_pull {m : Fin 4} (φ : FamilyChart m →ₐ[ParameterAlgebra] S) (l : Fin 4) :
    aeval (point φ) (pderiv (coordIndex l) (familyEquation m)) • pull φ 3 (familyChartVolume m) =
      signedOmitted S (fun a => KaehlerDifferential.D ParameterAlgebra S (point φ (coordIndex a))) l := by
  let d := CycleQ2LiteralThreefoldChartVolume.Relative.baseChangeWithD (AlgHom.id ℂ ParameterAlgebra) φ.toRingHom φ.commutes
  let r := familyBasePoint m (pderiv (coordIndex l) (familyEquation m))
  let v := fun a => KaehlerDifferential.D ParameterAlgebra (FamilyChart m)
    (familyBasePoint m (X (coordIndex a)))
  have hv : d.val ∘ v = fun a => KaehlerDifferential.D ParameterAlgebra S (point φ (coordIndex a)) :=
    funext fun a => d.property _
  rw [eval_point]
  calc
    _ = pull φ 3 (r • familyChartVolume m) := ((pull φ 3).map_smulₛₗ r _).symm
    _ = pull φ 3 (signedOmitted _ v l) := congrArg (pull φ 3) (familyGradient_smul_volume m l)
    _ = signedOmitted _ (d.val ∘ v) l := exterior_signed φ.toRingHom d.val v l
    _ = _ := congrArg (fun w => signedOmitted S w l) hv

/-- The two oriented regular residues of the moving sextic restrict to the
same relative Kähler three-form on the actual marked double overlap. -/
theorem familyVolume_overlap_map (i : Fin 4) (k : Fin 3) (ρ : MarkedDifference.Ring i k →ₐ[ParameterAlgebra] S) :
    (-1 : S)^(i.succAbove k).val •
        pull (ρ.comp (targetRestrictionAlg i k)) 3 (familyChartVolume (i.succAbove k)) =
      (-1 : S)^i.val • pull (ρ.comp (sourceRestrictionAlg i k)) 3 (familyChartVolume i) := by
  let j := i.succAbove k
  let φ := ρ.comp (sourceRestrictionAlg i k)
  let ψ := ρ.comp (targetRestrictionAlg i k)
  let t := ρ (inversePivot i k)
  have ht : t * point φ (some k) = 1 := by
    change ρ (inversePivot i k) * ρ (sourceRestrictionAlg i k (familyBasePoint i (X (some k)))) = 1
    rw [← map_mul, inversePivot_mul, map_one]
  have hy : point ψ = changedCoordinate i j (point φ) t := by
    funext l
    exact (congrArg ρ (targetRestriction_coordinate i k l)).trans
      (map_changedCoordinate ρ.toRingHom i j _ _ l)
  have hz : aeval (point φ) (familyEquation i) = 0 := by
    rw [eval_point, familyBasePoint_equation, map_zero]
  apply oriented_change (pointEquationF incidencePoint) (pointEquationF_homogeneous _)
    i k (point φ) (point ψ) t ht hy hz (fun l => φ (familyWeight i (coordIndex l)))
    (fun l => ψ (familyWeight j (coordIndex l)))
  · exact weights_point φ
  · exact weights_point ψ
  · exact gradient_pull φ
  · exact gradient_pull ψ

theorem familyVolume_overlap (i : Fin 4) (k : Fin 3) :
    (-1 : MarkedDifference.Ring i k)^(i.succAbove k).val •
        pull (targetRestrictionAlg i k) 3 (familyChartVolume (i.succAbove k)) =
      (-1 : MarkedDifference.Ring i k)^i.val • pull (sourceRestrictionAlg i k) 3 (familyChartVolume i) := by
  simpa only [AlgHom.id_comp] using familyVolume_overlap_map i k (AlgHom.id ParameterAlgebra _)

/-- After restriction to any further algebra where three source coordinates
give a cotangent basis and the selected target partial is a unit, the three
retained target coordinates give a cotangent basis there. -/
theorem familyRetainedBasis (i : Fin 4) (k : Fin 3) (ρ : MarkedDifference.Ring i k →ₐ[ParameterAlgebra] S)
    (a b : Fin 4) (e : Basis (Fin 3) S (KaehlerDifferential ParameterAlgebra S))
    (he : ∀ l, e l = KaehlerDifferential.D ParameterAlgebra S
      (ρ (sourceRestrictionAlg i k (familyBasePoint i (X (coordIndex (a.succAbove l)))))))
    (hg : IsUnit (ρ (targetRestrictionAlg i k (familyBasePoint (i.succAbove k)
      (pderiv (coordIndex b) (familyEquation (i.succAbove k))))))) :
    ∃ e' : Basis (Fin 3) S (KaehlerDifferential ParameterAlgebra S), ∀ l, e' l =
      KaehlerDifferential.D ParameterAlgebra S (ρ (targetRestrictionAlg i k
        (familyBasePoint (i.succAbove k) (X (coordIndex (b.succAbove l)))))) := by
  let j := i.succAbove k
  let φ := ρ.comp (sourceRestrictionAlg i k)
  let ψ := ρ.comp (targetRestrictionAlg i k)
  let t := ρ (inversePivot i k)
  have ht : t * point φ (some k) = 1 := by
    change ρ (inversePivot i k) * ρ (sourceRestrictionAlg i k (familyBasePoint i (X (some k)))) = 1
    rw [← map_mul, inversePivot_mul, map_one]
  have hy : point ψ = changedCoordinate i j (point φ) t := by
    funext l
    exact (congrArg ρ (targetRestriction_coordinate i k l)).trans
      (map_changedCoordinate ρ.toRingHom i j _ _ l)
  have hz : aeval (point ψ) (familyEquation j) = 0 := by
    rw [eval_point, familyBasePoint_equation, map_zero]
  have hgu : IsUnit (aeval (point ψ) (pderiv (coordIndex b) (familyEquation j))) := by
    rw [eval_point]
    exact hg
  rw [hy] at hz hgu
  obtain ⟨w,hw⟩ := retained_basis (pointEquationF incidencePoint) i k (point φ) t ht a b e he hz hgu
  exact ⟨w, fun l => (hw l).trans (congrArg (KaehlerDifferential.D ParameterAlgebra S)
    (congrFun hy (coordIndex (b.succAbove l))).symm)⟩

end Marked

end CycleQ2LiteralThreefoldDeformedTransition.MarkedVolume
end

#print axioms CycleQ2LiteralThreefoldDeformedTransition.normalized_volume
#print axioms CycleQ2LiteralThreefoldDeformedTransition.MarkedVolume.familyVolume_overlap
#print axioms CycleQ2LiteralThreefoldDeformedTransition.MarkedVolume.familyRetainedBasis
