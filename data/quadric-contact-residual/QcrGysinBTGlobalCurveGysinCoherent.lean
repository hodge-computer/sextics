import Proposal.QcrGysinBTGlobalCurveGysinBridge

/-!+# Naturality of the coefficient comparison

The fixed principal family is canonically isomorphic to the principal family.
The normalized algebraic fraction comparison commutes with the row derivative.
These facts give the coherent fraction comparison and its derivative law once
the augmented principal comparison is known to be a quasi-isomorphism.

The quasi-isomorphism hypothesis in `genFracToCoherentTwoOfQuasiIso` is explicit:
this file does not establish the ordinary-to-ordered coefficient comparison.
The public alternating comparison in `Operations` concerns de Rham totals;
its fixed-form-degree version is private. In particular, no concentration or
equation-independence conclusion is asserted without that missing comparison.

Still outstanding are augmented common-cover concentration, cohomology-level
wedge and restriction compatibility, and the comparison with the geometric
fundamental class. The coefficient unit calculation below does not replace
that geometric sign check.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTGlobalCurveGysinBridge QcrGysinBTMonicFractions
open QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose QcrGysinBTCoherentRowSeal
open QcrGysinBTGlobalSupportEnlarge

namespace QcrGysinBTGlobalCurveGysinCoherent

section PrincipalFamily

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable {c : ℕ} (t : Fin c → Sec s W)

/-- Fixing a principal family inside its ambient chart leaves every open equal. -/
theorem fixedPrincipalFamily_eq : fixedFamily (basicOpenFam s t) W = basicOpenFam s t := by
  funext i
  exact inf_eq_right.mpr (basicOpenFam_le s t i)

/-- Undo the intersection with the ambient chart, by restriction on coefficients. -/
def principalUnfixEquiv (p q : ℕ) :
    cechObj s (fixedFamily (basicOpenFam s t) W) p q ≃ₗ[K]
      cechObj s (basicOpenFam s t) p q where
  toLinearMap := familyCechRestriction s (fixedFamily (basicOpenFam s t) W)
    (basicOpenFam s t) id (fun i => le_inf (basicOpenFam_le s t i) le_rfl) p q
  invFun := familyCechRestriction s (basicOpenFam s t)
    (fixedFamily (basicOpenFam s t) W) id (fun _ => inf_le_right) p q
  left_inv x := by
    funext α
    change deRhamSecRes s _ p (deRhamSecRes s _ p (x (id ∘ (id ∘ α)))) = x α
    rw [deRhamSecRes_comp_apply]
    exact LinearMap.congr_fun (deRhamSecRes_id s _ p) (x α)
  right_inv x := by
    funext α
    change deRhamSecRes s _ p (deRhamSecRes s _ p (x (id ∘ (id ∘ α)))) = x α
    rw [deRhamSecRes_comp_apply]
    exact LinearMap.congr_fun (deRhamSecRes_id s _ p) (x α)

/-- The geometric unfixing map is an isomorphism of coefficient complexes. -/
theorem principalUnfix_isQuasiIso (p : ℕ) :
    (familyCechRestrictionMap s (fixedFamily (basicOpenFam s t) W)
      (basicOpenFam s t) id (fun i => le_inf (basicOpenFam_le s t i) le_rfl) p).IsQuasiIso := by
  apply KChainMap.isQuasiIso_of_bijective
  intro n
  cases n with
  | ofNat q => exact (principalUnfixEquiv s t p q).bijective
  | negSucc _ =>
    change Function.Bijective (0 : PUnit →ₗ[K] PUnit)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨PUnit.unit, rfl⟩⟩

/-- Unfixing commutes with the exterior derivative before passing to cohomology. -/
theorem principalUnfixEquiv_d (p q : ℕ)
    (x : cechObj s (fixedFamily (basicOpenFam s t) W) p q) :
    principalUnfixEquiv s t (p + 1) q
        (familyDH s (fixedFamily (basicOpenFam s t) W) p q x) =
      familyDH s (basicOpenFam s t) p q (principalUnfixEquiv s t p q x) := by
  funext α
  exact deRhamMap_diff _ p (x (id ∘ α))

/-- Unfixing is compatible with both coefficient differentials. -/
def principalUnfixBicomplex :
    KBicomplexHom (familyBicomplex s (fixedFamily (basicOpenFam s t) W))
      (familyBicomplex s (basicOpenFam s t)) where
  map p q := (principalUnfixEquiv s t p q).toLinearMap
  commH := principalUnfixEquiv_d s t
  commV p q x := (familyCechRestriction_diff s _ _ id
    (fun i => le_inf (basicOpenFam_le s t i) le_rfl) p q x).symm

end PrincipalFamily

section AlgebraicDerivative

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable (t : Fin 3 → A)

private instance fractionGroup (p : ℕ) : AddCommGroup (GenFrac (deRhamModule K A p) t) :=
  genFracAddCommGroup t

private instance fractionModule (p : ℕ) : Module K (GenFrac (deRhamModule K A p) t) :=
  inferInstance

/-- The unsigned fraction-to-column equivalence respects the row derivative. -/
theorem fractionToAlgebraicColumn_d_row (p : ℕ) (x : GenFrac (deRhamModule K A p) t) :
    fractionToAlgebraicColumn t (p + 1) (d_row t p x) =
      rowD (algCechDeRhamBicomplex K A t) 3 p (fractionToAlgebraicColumn t p x) := by
  apply (fractionToAlgebraicColumn t (p + 1)).symm.injective
  change algebraicColumnToFraction t (p + 1)
      (fractionToAlgebraicColumn t (p + 1) (d_row t p x)) =
    algebraicColumnToFraction t (p + 1)
      (rowD (algCechDeRhamBicomplex K A t) 3 p (fractionToAlgebraicColumn t p x))
  rw [algebraicColumnToFraction_d_row]
  exact ((fractionToAlgebraicColumn t (p + 1)).symm_apply_apply _).trans
    (congrArg (d_row t p) ((fractionToAlgebraicColumn t p).symm_apply_apply x)).symm

/-- Normalizing the empty tuple introduces no derivative sign. -/
theorem fractionToNormalizedColumn_d_row (p : ℕ) (x : GenFrac (deRhamModule K A p) t) :
    fractionToNormalizedColumn t (p + 1) (d_row t p x) =
      rowD (algebraicBicomplex (K := K) t) 3 p (fractionToNormalizedColumn t p x) := by
  apply ((algebraicToOriginal_isQuasiIso t (p + 1)).equiv 3).injective
  unfold fractionToNormalizedColumn algebraicColumn
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [fractionToAlgebraicColumn_d_row]
  have hn := LinearMap.congr_fun (rowD_natural (algebraicToOriginal t) 3 p)
    (((algebraicToOriginal_isQuasiIso t p).equiv 3).symm (fractionToAlgebraicColumn t p x))
  simp only [LinearMap.comp_apply] at hn
  exact (congrArg (rowD (algCechDeRhamBicomplex K A t) 3 p)
    (((algebraicToOriginal_isQuasiIso t p).equiv 3).apply_symm_apply _)).symm.trans hn

end AlgebraicDerivative

section PrincipalDerivative

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) (t : Fin 3 → Sec s W)

/-- Strict commutation with differentiation descends to the augmented column. -/
theorem principalAugColumnToAlgebraic_d (p : ℕ)
    (x : (augFixedColumn s (basicOpenFam s t) p W).H 3) :
    (principalAugColumnToAlgebraic s hW t (p + 1)).mapH 3
        (rowD (augFixedBicomplex s (basicOpenFam s t) W) 3 p x) =
      rowD (algebraicBicomplex (K := K) t) 3 p
        ((principalAugColumnToAlgebraic s hW t p).mapH 3 x) :=
  (LinearMap.congr_fun (rowD_natural (principalAugToAlgebraic s hW t) 3 p) x).symm

/-- Restriction to ordered tuples respects right wedge with ambient forms. -/
theorem principalCoefficientRestriction_rightWedge (p a q : ℕ)
    (x : cechObj s (basicOpenFam s t) p q) (ω : deRhamSec s W a) :
    principalCoefficientRestriction s hW t (p + a) q
        (familyOperator (basicOpenFam s t) (basicOpenFam_le s t)
          (rightWedgeOperator s W p a ω) q x) =
      fun α => deRhamWedge K _ p a (principalCoefficientRestriction s hW t p q x α)
        (deRhamMap (IsScalarTower.toAlgHom K (Sec s W) _) a ω) := by
  funext α
  change deRhamMap (localizationToIntersection s hW t α).symm.toAlgHom (p + a)
      (deRhamWedge K _ p a (x α)
        (deRhamSecRes s (opensInter_le_of_le (basicOpenFam_le s t) α) a ω)) = _
  rw [deRhamMap_wedge]
  congr 1
  apply (formsEquiv (localizationToIntersection s hW t α) a).injective
  change formsEquiv (localizationToIntersection s hW t α) a
      ((formsEquiv (localizationToIntersection s hW t α) a).symm
        (deRhamSecRes s _ a ω)) = _
  rw [LinearEquiv.apply_symm_apply]
  change deRhamMap (secRes s _) a ω =
    deRhamMap (localizationToIntersection s hW t α).toAlgHom a
      (deRhamMap (IsScalarTower.toAlgHom K (Sec s W) _) a ω)
  rw [← deRhamMap_comp_apply, localizationToIntersection_base]

/-- Degree-three geometric comparison, with its still-needed hypothesis exposed. -/
def principalFractionEquivOfQuasiIso (p : ℕ)
    (hq : (principalAugColumnToAlgebraic s hW t p).IsQuasiIso) :
    GenFrac (deRhamSec s W p) t ≃ₗ[K]
      (cechCohomComplex s (basicOpenFam s t) p).H 2 :=
  (fractionToNormalizedColumn t p).trans
    ((hq.equiv 3).symm.trans
      ((augCoherentEquiv s (basicOpenFam s t) p W).trans
        ((principalUnfix_isQuasiIso s t p).equiv 2)))

/-- The conditional principal fraction equivalence has no row-derivative sign. -/
theorem principalFractionEquivOfQuasiIso_d (p : ℕ)
    (hq : ∀ p, (principalAugColumnToAlgebraic s hW t p).IsQuasiIso)
    (x : GenFrac (deRhamSec s W p) t) :
    principalFractionEquivOfQuasiIso s hW t (p + 1) (hq (p + 1)) (d_row t p x) =
      rowD (familyBicomplex s (basicOpenFam s t)) 2 p
        (principalFractionEquivOfQuasiIso s hW t p (hq p) x) := by
  have hd : ((hq (p + 1)).equiv 3).symm
        (fractionToNormalizedColumn t (p + 1) (d_row t p x)) =
      rowD (augFixedBicomplex s (basicOpenFam s t) W) 3 p
        (((hq p).equiv 3).symm (fractionToNormalizedColumn t p x)) := by
    apply ((hq (p + 1)).equiv 3).injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = (principalAugColumnToAlgebraic s hW t (p + 1)).mapH 3 _
    rw [principalAugColumnToAlgebraic_d]
    change _ = rowD (algebraicBicomplex (K := K) t) 3 p
      (((hq p).equiv 3) (((hq p).equiv 3).symm _))
    rw [LinearEquiv.apply_symm_apply, fractionToNormalizedColumn_d_row]
  change ((principalUnfixBicomplex s t).colMap (p + 1)).mapH 2
      (((hq (p + 1)).equiv 3).symm
        (fractionToNormalizedColumn t (p + 1) (d_row t p x))) = _
  rw [hd]
  exact (LinearMap.congr_fun (rowD_natural (principalUnfixBicomplex s t) 2 p) _).symm

end PrincipalDerivative

section CoherentComparison

variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) {U W : X.Opens}
variable (hW : IsAffineOpen W) (hcov : ⨆ i, V i = U)
variable (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)

/-- The proposed unsigned comparison, conditional on the missing coefficient result. -/
def genFracToCoherentTwoOfQuasiIso (p : ℕ)
    (hq : (principalAugColumnToAlgebraic s hW t p).IsQuasiIso) :
    GenFrac (deRhamSec s W p) t ≃ₗ[K] coherentTwo s V p W :=
  (principalFractionEquivOfQuasiIso s hW t p hq).trans
    (principalToCoherentTwo s V hV hW hcov t ht p)

theorem genFracToCoherentTwoOfQuasiIso_d_row (p : ℕ)
    (hq : ∀ p, (principalAugColumnToAlgebraic s hW t p).IsQuasiIso)
    (x : GenFrac (deRhamSec s W p) t) :
    genFracToCoherentTwoOfQuasiIso s V hV hW hcov t ht (p + 1) (hq (p + 1)) (d_row t p x) =
      coherentD s V p W (genFracToCoherentTwoOfQuasiIso s V hV hW hcov t ht p (hq p) x) := by
  change principalToCoherentTwo s V hV hW hcov t ht (p + 1)
    (principalFractionEquivOfQuasiIso s hW t (p + 1) (hq (p + 1)) (d_row t p x)) = _
  rw [principalFractionEquivOfQuasiIso_d, principalToCoherentTwo_d]
  rfl

/-- The positive row unit has coefficient sign minus one under the unsigned comparison.
This statement does not identify its image in geometric supported cohomology. -/
theorem genFracToCoherentTwoOfQuasiIso_positive_one
    (hq : (principalAugColumnToAlgebraic s hW t 3).IsQuasiIso) :
    genFracToCoherentTwoOfQuasiIso s V hV hW hcov t ht 3 hq
        (positiveNormalRowMap t 0 (deRhamOne (K := K))) =
      -genFracToCoherentTwoOfQuasiIso s V hV hW hcov t ht 3 hq
        (genFrac (normalWedge t) t) := by
  rw [positiveNormalRowMap_one, map_neg]

/-- Transport the positive normal row map when the coefficient comparison is supplied. -/
def positiveCoherentNormalMapOfQuasiIso (a : ℕ)
    (hq : (principalAugColumnToAlgebraic s hW t (3 + a)).IsQuasiIso) :
    deRhamModule K (Sec s W ⧸ Ideal.span (Set.range t)) a →ₗ[K]
      coherentTwo s V (3 + a) W :=
  (genFracToCoherentTwoOfQuasiIso s V hV hW hcov t ht (3 + a) hq).toLinearMap.comp
    (positiveNormalRowMap t a)

theorem positiveCoherentNormalMapOfQuasiIso_d (a : ℕ)
    (hq : ∀ p, (principalAugColumnToAlgebraic s hW t p).IsQuasiIso)
    (η : deRhamModule K (Sec s W ⧸ Ideal.span (Set.range t)) a) :
    coherentD s V (3 + a) W
        (positiveCoherentNormalMapOfQuasiIso s V hV hW hcov t ht a (hq (3 + a)) η) =
      positiveCoherentNormalMapOfQuasiIso s V hV hW hcov t ht (a + 1) (hq (3 + (a + 1)))
        (deRhamDiff K _ a η) := by
  change coherentD s V (3 + a) W
      (genFracToCoherentTwoOfQuasiIso s V hV hW hcov t ht (3 + a) (hq (3 + a))
        (positiveNormalRowMap t a η)) = _
  rw [← genFracToCoherentTwoOfQuasiIso_d_row, positiveNormalRowMap_diff]
  rfl

end CoherentComparison

end QcrGysinBTGlobalCurveGysinCoherent
