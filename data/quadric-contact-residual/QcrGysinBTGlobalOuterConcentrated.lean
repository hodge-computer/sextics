import Proposal.QcrGysinBTGlobalCurveGysinQuasiIso
import Proposal.QcrGysinBTCurveCoverMV
import Proposal.QcrGysinBTGlobalOuterRoof

/-!
# Concentration on the incidence cover and its projection square

All intersections, including repeated indices and empty opens, use the frozen
regular-data trichotomy. Normal coefficients use the positive normalization.
The chart maps below commute with derivatives and equation-list restriction;
their projection formula retains the degree-dependent Koszul sign. No
span-equality descent or all-opens normal-data construction is asserted here.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrTraceFormInstance
open QcrGysinBTMonicFractions QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose
open QcrGysinBTCoherentRowSeal QcrGysinBTCoherentRowGlobal
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTGlobalCurveGysinQuasiIso QcrGysinBTCoherentDescent
open QcrGysinBTCurveCoverMV QcrGysinBTGlobalOuterRoof
open scoped BigOperators TensorProduct

namespace QcrGysinBTGlobalOuterConcentrated

/-- The regular-data trichotomy implies concentration on an affine open. -/
theorem concentrated_of_regularData {W : ambientXL.Opens} (hW : IsAffineOpen W)
    (h : RegularData W hW) (a c : ℕ) (hc : c ≠ 3) :
    Subsingleton ((augFixedColumn sAmbientXL CW.toAmbient a W).H c) := by
  rcases h with h | ⟨t, ht, _, hcov, b, _⟩
  · exact ambientAugFixedColumn_acyclic_of_le a hW h c
  · exact augFixedColumn_concentrated_of_regular sAmbientXL CW.toAmbient
      CW.toAmbient_isAffine hW CW.toAmbient_iSup t
      ((inf_comm W U_C).trans hcov) (b.reindex finSumFinEquiv) ht a c (by exact_mod_cast hc)

/-- Concentration on every intersection of the original incidence cover. -/
theorem curveCover_outerConcentrated :
    OuterConcentrated sAmbientXL CW.toAmbient curveCover.open_ := by
  intro b α a c hc
  exact concentrated_of_regularData (curveCover.inter_isAffine α)
    (curveCover_inter_regular_data α) a c hc

/-- The same concentration theorem uniformly covers all four projection vertices. -/
theorem mv_outerConcentrated (v : Vertex) :
    OuterConcentrated sAmbientXL CW.toAmbient (restrictedFamily v) := by
  intro b α a c hc
  exact concentrated_of_regularData (restrictedInter_isAffine v α)
    (restrictedInter_regular_data v α) a c hc

theorem mvUnion_outerConcentrated :
    OuterConcentrated sAmbientXL CW.toAmbient (restrictedFamily .union) :=
  mv_outerConcentrated .union

theorem mvOpen0_outerConcentrated :
    OuterConcentrated sAmbientXL CW.toAmbient (restrictedFamily .left) :=
  mv_outerConcentrated .left

theorem mvOpen1_outerConcentrated :
    OuterConcentrated sAmbientXL CW.toAmbient (restrictedFamily .right) :=
  mv_outerConcentrated .right

theorem mvOverlap_outerConcentrated :
    OuterConcentrated sAmbientXL CW.toAmbient (restrictedFamily .overlap) :=
  mv_outerConcentrated .overlap

/-- Positive normal fractions commute with algebra pullback, including localization. -/
theorem positiveNormalRowMap_natural {K A B : Type} [Field K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    (t : Fin 3 → A) (a : ℕ)
    (η : deRhamModule K (A ⧸ Ideal.span (Set.range t)) a) :
    positiveNormalRowMap (φ ∘ t) a (deRhamMap (quotientMap φ t) a η) =
      genFracMap φ t (3 + a) (positiveNormalRowMap t a η) := by
  simp only [positiveNormalRowMap, signedNormalRowMap, LinearMap.neg_apply,
    LinearMap.smul_apply, map_neg, map_zsmul, normalRowMap_natural]

section ChartMaps

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] deRhamMap deRhamWedge normalWedge
attribute [local irreducible] coherentD coherentRes
attribute [local irreducible] positiveNormalRowMap genFracToCoherentTwo
attribute [local irreducible] positiveCoherentUnitCochain

variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) {U W : X.Opens}
variable (hW : IsAffineOpen W) (hcov : ⨆ i, V i = U)
variable (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)

/-- The positive normal map for a specified affine equation chart. -/
def positiveCoherentChartMap (a : ℕ) :
    deRhamModule K (Sec s W ⧸ Ideal.span (Set.range t)) a →ₗ[K]
      coherentTwo s V (3 + a) W :=
  (genFracToCoherentTwo s V hV hW hcov t ht (3 + a)).toLinearMap.comp
    (positiveNormalRowMap t a)

/-- The positive normalization strictly commutes with the row derivative. -/
theorem positiveCoherentChartMap_diff (a : ℕ)
    (η : deRhamModule K (Sec s W ⧸ Ideal.span (Set.range t)) a) :
    coherentD s V (3 + a) W (positiveCoherentChartMap s V hV hW hcov t ht a η) =
      positiveCoherentChartMap s V hV hW hcov t ht (a + 1)
        (deRhamDiff K _ a η) := by
  change coherentD s V (3 + a) W
    (genFracToCoherentTwo s V hV hW hcov t ht (3 + a) (positiveNormalRowMap t a η)) = _
  rw [← genFracToCoherentTwo_d_row, positiveNormalRowMap_diff]
  rfl

/-- Projection from an ambient lift has the forced Koszul sign. -/
theorem positiveCoherentChartMap_projection (a : ℕ) (ω : deRhamSec s W a) :
    positiveCoherentChartMap s V hV hW hcov t ht a
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a ω) =
      (-1 : ℤ) ^ (3 * a) • coherentRightWedge s V W 3 a ω
        (positiveCoherentChartMap s V hV hW hcov t ht 0 (deRhamOne (K := K))) := by
  change genFracToCoherentTwo s V hV hW hcov t ht (3 + a)
    (positiveNormalRowMap t a _) = _
  rw [positiveNormalRowMap_projection]
  rw [map_neg, map_zsmul, genFracToCoherentTwo_rightWedge]
  simp only [positiveCoherentChartMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    positiveNormalRowMap, signedNormalRowMap, LinearMap.neg_apply,
    Nat.mul_zero, pow_zero, one_zsmul, map_neg, smul_neg]

/-- Restriction is strict when the equation list is pulled back with the chart. -/
theorem positiveCoherentChartMap_restrict {W' : X.Opens} (hW' : IsAffineOpen W')
    (h : W' ≤ W) (ht' : W' ⊓ U = ⨆ i, basicOpenFam s ((secRes s h) ∘ t) i)
    (a : ℕ) (η : deRhamModule K (Sec s W ⧸ Ideal.span (Set.range t)) a) :
    positiveCoherentChartMap s V hV hW' hcov ((secRes s h) ∘ t) ht' a
        (deRhamMap (quotientMap (secRes s h) t) a η) =
      coherentRes s V (3 + a) h (positiveCoherentChartMap s V hV hW hcov t ht a η) := by
  change genFracToCoherentTwo s V hV hW' hcov ((secRes s h) ∘ t) ht' (3 + a)
    (positiveNormalRowMap ((secRes s h) ∘ t) a _) = _
  rw [positiveNormalRowMap_natural, genFracToCoherentTwo_restrict]
  rfl

/-- On a chart presented as an affine scheme, the unit is the frozen positive
coherent cochain coefficient. Its geometric sign is positive. -/
theorem positiveCoherentChartMap_one (hTop : IsAffineOpen (⊤ : X.Opens))
    (t₀ : Fin 3 → Sec s ⊤) (ht₀ : ⊤ ⊓ U = ⨆ i, basicOpenFam s t₀ i) :
    positiveCoherentChartMap s V hV hTop hcov t₀ ht₀ 0 (deRhamOne (K := K)) =
      positiveCoherentUnitCochain s V hV hTop hcov t₀ ht₀ 3 3 ⟨rfl⟩ ⟨rfl⟩ :=
  (positiveCoherentUnitCochain_coefficient s V hV hTop hcov t₀ ht₀).symm

end ChartMaps

end QcrGysinBTGlobalOuterConcentrated
