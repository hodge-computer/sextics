import Proposal.GeometricColumnCartierFaces
import Proposal.GeometricFirstOrderCurveChartFlat
import Proposal.GeometricLiteralIncidenceTimeCurve
import Proposal.GeometricContractionAlongMorphism
import Proposal.GeometricCurveNormalContraction
import Proposal.GeometricCurveParameterTangent
import Proposal.GeometricIncidenceChartDimension

/-!
# Time contraction of the first column along the moving Cartier divisor

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Ordered pole numerators on the incidence surface and the marked dual-number chart.
-/

noncomputable section
namespace CycleQ2IncidenceCartierFaces

open HodgeComputer.CechDeRham MvPolynomial CycleQ2SegreCech
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceImageLine CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceDehomogenizedChart CycleQ2RelativeCurveChart CycleQ2FirstOrderCurveChartFlat
  CycleQ2FirstOrderChartReduction CycleQ2IncidenceGenericPointSemantics
  CycleQ2IncidenceBasepointOpen CycleQ2EtaleIncidenceCurve
open CycleQ2GenericSexticGradient (CoeffRing universalF)
open CycleQ2MarkedRelativeResidue.OverRing (relative)
open scoped TensorProduct

attribute [local instance] CycleQ2RelativeCurveChart.dehomogenizedCommRing
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  CycleQ2FirstOrderTensorReduction.firstOrderTensorCommRing

variable {B : Type} [CommRing B] (b : Fin 4)
  (ρ : DehomogenizedRing incidencePoint b →+* B)

/-- The matrix of the incidence divisor in a common affine chart. -/
def entries : Matrix (Fin 3) (Fin 3) B :=
  fun i j => ρ (affineMatrixEntry incidencePoint b (i,j))

theorem cofactors : CycleQ2SegreLocal.cofactors (entries b ρ) = 0 :=
  cofactors_map_zero (ρ.comp (surfaceToDehomogenized incidencePoint b))
    (curveMatrix (pointMap incidencePoint))
    (curveMatrix_cofactors incidencePoint original_incidence_equations leading_unit)

variable (p q : Chart) (up uq : Bˣ)
  (hp : (up : B) = entries b ρ p.1 p.2) (hq : (uq : B) = entries b ρ q.1 q.2)

/-- The positive-divisor unit has g_p = u g_q in the common coordinate frame. -/
def positive := (transition (entries b ρ) (cofactors b ρ) p q up uq hp hq)⁻¹

abbrev eqn (t : Fin 3 → ℂ) (p : Chart) := ρ (affineSectionEquation incidencePoint t b p.1)

theorem equation_change (t : Fin 3 → ℂ) :
    eqn b ρ t p = (positive b ρ p q up uq hp hq : B) * eqn b ρ t q := by
  let u := transition (entries b ρ) (cofactors b ρ) p q up uq hp hq
  have hr : eqn b ρ t q = (u : B) * eqn b ρ t p := by
    simp only [eqn, affineSectionEquation_eq_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← IsScalarTower.algebraMap_smul ParameterAlgebra (t j) (affineMatrixEntry incidencePoint b (q.1, j)),
      ← IsScalarTower.algebraMap_smul ParameterAlgebra (t j) (affineMatrixEntry incidencePoint b (p.1, j))]
    simp only [Algebra.smul_def, map_mul]
    change _ * entries b ρ q.1 j = (u : B) * (_ * entries b ρ p.1 j)
    rw [row_overlap (entries b ρ) (cofactors b ρ) p q up uq hp hq j]
    ring
  rw [hr, ← mul_assoc, show (positive b ρ p q up uq hp hq : B) * (u : B) = 1 from u.inv_mul,
    one_mul]

def coordinates (a : Fin 5) : B :=
  ρ (dehomogenizedMap incidencePoint b (dehomogenize b (X a)))

open CycleQ2IncidenceTimeCurve (sexticToParameter sexticToParameter_X)
open CycleQ2IncidenceNormalForm (map_fullInvariantPolynomial)
open CycleQ2IncidenceFirstOrder (firstOrderMap)
open CycleQ2IncidenceEtaleParameter (seedMap)
open scoped DualNumber

/-- The chart coordinates satisfy the universal sextic with the incidence coefficients. -/
theorem evaluates_to_zero {K : Type} [CommRing K] [Algebra K B] (ψ : CoeffRing →+* K)
    (hs : (algebraMap K B).comp ψ =
      ρ.comp ((algebraMap ParameterAlgebra (DehomogenizedRing incidencePoint b)).comp sexticToParameter)) :
    aeval (coordinates b ρ) (MvPolynomial.map ψ universalF) = 0 := by
  let e := (ρ.comp (dehomogenizedMap incidencePoint b)).comp (dehomogenize b).toRingHom
  have he : eval₂Hom ((algebraMap K B).comp ψ) (coordinates b ρ) =
      e.comp (MvPolynomial.map sexticToParameter) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [eval₂Hom_C, hs]
      simp only [RingHom.comp_apply, map_C, e, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.algHom_C]
      rfl
    · intro j
      simp [e, coordinates]
  have hF : MvPolynomial.map sexticToParameter universalF = pointEquationF incidencePoint := by
    rw [universalF, map_fullInvariantPolynomial, pointEquationF, pointMap_familyF]
    congr 1
    funext j
    exact (sexticToParameter_X j).trans (incidence_sextic_fixed j).symm
  change aeval _ _ = 0
  rw [aeval_def, eval₂_map]
  change eval₂Hom _ _ universalF = _
  rw [he]
  change ρ (dehomogenizedMap incidencePoint b (dehomogenize b (MvPolynomial.map sexticToParameter universalF))) = 0
  rw [hF]
  exact (congrArg ρ (dehomogenizedMap_equation incidencePoint b 0)).trans (map_zero ρ)

abbrev firstOrderInclusion :=
  (Algebra.TensorProduct.includeRight (R := ParameterAlgebra) (A := ℂ[ε])
    (B := DehomogenizedRing incidencePoint b)).toRingHom

/-- The scalar identity takes place over dual numbers, before passing to the closed point. -/
theorem firstOrder_scalars {Z : Type} [CommRing Z] [Algebra ℂ[ε] Z] [Algebra ℂ Z]
    [IsScalarTower ℂ ℂ[ε] Z] (a : FirstOrderSurfaceChart b →ₐ[ℂ[ε]] Z) :
    (algebraMap ℂ Z).comp (seedMap.comp sexticToParameter) =
    (a.toRingHom.comp (firstOrderInclusion b)).comp
      ((algebraMap ParameterAlgebra (DehomogenizedRing incidencePoint b)).comp sexticToParameter) := by
  apply RingHom.ext
  intro r
  have h := DFunLike.congr_fun CycleQ2LiteralIncidenceTimeCurve.firstOrder_constant_sextic r
  change firstOrderMap (sexticToParameter r) = algebraMap ℂ ℂ[ε] (seedMap (sexticToParameter r)) at h
  change algebraMap ℂ Z _ = a (1 ⊗ₜ[ParameterAlgebra] (algebraMap ParameterAlgebra _ (sexticToParameter r)))
  rw [← Algebra.TensorProduct.algebraMap_apply']
  change algebraMap ℂ Z (seedMap (sexticToParameter r)) =
    a (algebraMap ℂ[ε] _ (firstOrderMap (sexticToParameter r)))
  rw [a.commutes, h, IsScalarTower.algebraMap_apply ℂ ℂ[ε] Z]

variable {R : Type} [CommRing R] [Algebra R B] (φ : CoeffRing →+* R)
open CycleQ2ColumnCartierFaces

theorem first_column_boundary (t : Fin 3 → ℂ) (i j k : Fin 5)
    (hf : aeval (coordinates b ρ) (MvPolynomial.map φ universalF) = 0)
    (hn : ∀ a ∈ [i,j,k], IsUnit (aeval (coordinates b ρ) (MvPolynomial.map φ (pderiv a universalF)))) :
    numerator φ (coordinates b ρ) (eqn b ρ t q) j k -
      numerator φ (coordinates b ρ) (eqn b ρ t q) i k +
        (↑(positive b ρ p q up uq hp hq)⁻¹ : B) •
          numerator φ (coordinates b ρ) (eqn b ρ t p) i j =
      (eqn b ρ t q) • face φ (coordinates b ρ) (positive b ρ p q up uq hp hq) i j := by
  rw [equation_change b ρ p q up uq hp hq t]
  exact pole_boundary _ _ _ _ _ _ _ hf (hn _ (by simp)) (hn _ (by simp)) (hn _ (by simp))

/-- The incidence transitions give the Čech two-cocycle identity in a common
affine coordinate chart. -/
theorem incidence_closed (r : Chart) (ur : Bˣ) (hr : (ur : B) = entries b ρ r.1 r.2)
    (i j k : Fin 5)
    (hf : aeval (coordinates b ρ) (MvPolynomial.map φ universalF) = 0)
    (hn : ∀ a ∈ [i,j,k], IsUnit (aeval (coordinates b ρ) (MvPolynomial.map φ (pderiv a universalF)))) :
    face φ (coordinates b ρ) (positive b ρ q r uq ur hq hr) j k -
      face φ (coordinates b ρ) (positive b ρ q r uq ur hq hr) i k +
      face φ (coordinates b ρ) (positive b ρ p r up ur hp hr) i j -
      face φ (coordinates b ρ) (positive b ρ p q up uq hp hq) i j = 0 := by
  have hc : positive b ρ p q up uq hp hq * positive b ρ q r uq ur hq hr =
      positive b ρ p r up ur hp hr := by
    unfold positive
    rw [← mul_inv, transition_cocycle]
  rw [← hc]
  exact closed _ _ _ _ _ _ _ hf (hn _ (by simp)) (hn _ (by simp)) (hn _ (by simp))

section Marked
variable {Z : Type} [CommRing Z] [Algebra ℂ[ε] Z] [Algebra ℂ Z] [IsScalarTower ℂ ℂ[ε] Z]
  (a : FirstOrderSurfaceChart b →ₐ[ℂ[ε]] Z)

private abbrev markedPoint := a.toRingHom.comp (firstOrderInclusion b)
abbrev markedCoefficients : CoeffRing →+* ℂ := seedMap.comp sexticToParameter

/-- On the actual marked dual-number surface, the local pole representatives
for the fixed sextic use the three original section rows and the moving pivots. -/
theorem marked_boundary (t : Fin 3 → ℂ) (i j k : Fin 5)
    (u v : Zˣ) (hu : (u : Z) = a (firstOrderPivot b p)) (hv : (v : Z) = a (firstOrderPivot b q))
    (hn : ∀ l ∈ [i,j,k], IsUnit (aeval (coordinates b (markedPoint b a))
      (MvPolynomial.map markedCoefficients (pderiv l universalF)))) :
    let x := coordinates b (markedPoint b a)
    let changeUnit := positive b (markedPoint b a) p q u v hu hv
    numerator markedCoefficients x (a (firstOrderSectionRow t b q.1)) j k -
      numerator markedCoefficients x (a (firstOrderSectionRow t b q.1)) i k +
      (↑changeUnit⁻¹ : Z) • numerator markedCoefficients x (a (firstOrderSectionRow t b p.1)) i j =
      a (firstOrderSectionRow t b q.1) • face markedCoefficients x changeUnit i j :=
  first_column_boundary b (markedPoint b a) p q u v hu hv markedCoefficients t i j k
    (evaluates_to_zero b _ _ (firstOrder_scalars b a)) hn

end Marked

variable {L T : Type} [CommRing L] [CommRing T] [Algebra R L] [Algebra L T] [Algebra R T]
  [IsScalarTower R L T] (f : B →ₐ[R] T)

theorem positive_map :
    Units.map f.toMonoidHom (positive b ρ p q up uq hp hq) =
      positive b (f.toRingHom.comp ρ) p q (Units.map f.toMonoidHom up) (Units.map f.toMonoidHom uq)
        (congrArg f hp) (congrArg f hq) := by
  apply Units.ext
  exact f.map_mul _ _

/-- On every affine test, the target uses the matrix and coordinates evaluated
anew there. The change of differential base keeps precisely the indicated constants. -/
theorem specialize (i j : Fin 5)
    (hn : ∀ a ∈ [i,j], IsUnit (aeval (coordinates b ρ) (MvPolynomial.map φ (pderiv a universalF)))) :
    relative R L 3 (deRhamMap f 3 (face φ (coordinates b ρ) (positive b ρ p q up uq hp hq) i j)) =
      face ((algebraMap R L).comp φ) (coordinates b (f.toRingHom.comp ρ))
        (positive b (f.toRingHom.comp ρ) p q (Units.map f.toMonoidHom up) (Units.map f.toMonoidHom uq)
          (congrArg f hp) (congrArg f hq)) i j := by
  rw [face_map φ (coordinates b ρ) f _ i j (hn _ (by simp)) (hn _ (by simp)), positive_map]
  rfl

section PrincipalOverlap

private abbrev Raw (b : Fin 4) := DehomogenizedRing incidencePoint b
private abbrev scalar := (algebraMap ParameterAlgebra (Raw b)).comp sexticToParameter
private def rawNormal (i : Fin 5) : Raw b :=
  eval₂Hom (scalar b) (coordinates b (RingHom.id _)) (pderiv i universalF)

private def factors (i j : Fin 5) : List (Raw b) :=
  [affineMatrixEntry incidencePoint b p, affineMatrixEntry incidencePoint b q, rawNormal b i, rawNormal b j]

private abbrev den (i j : Fin 5) := (factors b p q i j).prod
abbrev Source (i j : Fin 5) := Localization.Away (den b p q i j)
abbrev Marked (i j : Fin 5) := Localization.Away (firstOrderInclusion b (den b p q i j))

variable (i j : Fin 5)
private abbrev src := algebraMap (Raw b) (Source b p q i j)
private abbrev dst := (algebraMap (FirstOrderSurfaceChart b) (Marked b p q i j)).comp (firstOrderInclusion b)

local instance markedDualAlg : Algebra ℂ[ε] (Marked b p q i j) := inferInstance
local instance markedComplexAlg : Algebra ℂ (Marked b p q i j) := inferInstance
local instance markedDualSMul : SMul ℂ[ε] (Marked b p q i j) := (markedDualAlg b p q i j).toSMul
local instance markedComplexSMul : SMul ℂ (Marked b p q i j) := (markedComplexAlg b p q i j).toSMul
local instance markedDualTower : IsScalarTower ℂ ℂ[ε] (Marked b p q i j) :=
  ⟨fun c a z => by
    rw [Algebra.smul_def (R := ℂ[ε]) (A := Marked b p q i j),
      Algebra.smul_def (R := ℂ) (A := Marked b p q i j),
      Algebra.smul_def (R := ℂ[ε]) (A := Marked b p q i j),
      ← TrivSqZeroExt.inl_mul_eq_smul, map_mul, mul_assoc]
    rfl⟩

local instance srcAlg : Algebra CoeffRing (Source b p q i j) := ((src b p q i j).comp (scalar b)).toAlgebra
local instance markAlg : Algebra CoeffRing ℂ := markedCoefficients.toAlgebra
local instance dstAlg : Algebra CoeffRing (Marked b p q i j) :=
  ((algebraMap ℂ (Marked b p q i j)).comp markedCoefficients).toAlgebra
local instance dstSMul : SMul CoeffRing (Marked b p q i j) := (dstAlg b p q i j).toSMul
local instance markSMul : SMul CoeffRing ℂ := markAlg.toSMul
local instance dstTower : IsScalarTower CoeffRing ℂ (Marked b p q i j) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private abbrev toMarked := Localization.awayMap (firstOrderInclusion b) (den b p q i j)

private theorem toMarked_on (r : Raw b) :
    toMarked b p q i j (src b p q i j r) = dst b p q i j r :=
  IsLocalization.map_eq _ _

def markOverlap : Source b p q i j →ₐ[CoeffRing] Marked b p q i j where
  __ := toMarked b p q i j
  commutes' r := by
    change toMarked b p q i j (src b p q i j (scalar b r)) = _
    rw [toMarked_on]
    exact (DFunLike.congr_fun (firstOrder_scalars b
      (IsScalarTower.toAlgHom ℂ[ε] (FirstOrderSurfaceChart b) (Marked b p q i j))) r).symm

private theorem factor_unit (r : Raw b) (h : r ∈ factors b p q i j) :
    IsUnit (src b p q i j r) := by
  have H := IsLocalization.Away.algebraMap_isUnit (den b p q i j)
    (S := Source b p q i j)
  change IsUnit (src b p q i j (factors b p q i j).prod) at H
  rw [map_list_prod] at H
  exact List.prod_isUnit_iff.mp H _ (List.mem_map.mpr ⟨r,h,rfl⟩)

private theorem normal_on (k : Fin 5) :
    aeval (coordinates b (src b p q i j)) (MvPolynomial.map (RingHom.id CoeffRing) (pderiv k universalF)) =
      src b p q i j (rawNormal b k) := by
  rw [rawNormal, map_eval₂Hom, aeval_def, eval₂_map]
  rfl

private theorem pivotP : IsUnit (entries b (src b p q i j) p.1 p.2) :=
  factor_unit b p q i j _ (by simp [factors])
private theorem pivotQ : IsUnit (entries b (src b p q i j) q.1 q.2) :=
  factor_unit b p q i j _ (by simp [factors])

/-- The moving face on the joint principal open of the two pivots and both native normals. -/
def movingFace :=
  face (RingHom.id CoeffRing) (coordinates b (src b p q i j))
    (positive b _ p q (pivotP b p q i j).unit (pivotQ b p q i j).unit
      (pivotP b p q i j).unit_spec (pivotQ b p q i j).unit_spec) i j

private abbrev markedP := Units.map (markOverlap b p q i j).toMonoidHom (pivotP b p q i j).unit
private abbrev markedQ := Units.map (markOverlap b p q i j).toMonoidHom (pivotQ b p q i j).unit

private theorem markedP_val : (markedP b p q i j : Marked b p q i j) = entries b (dst b p q i j) p.1 p.2 := by
  change markOverlap b p q i j (↑(pivotP b p q i j).unit) = _
  rw [IsUnit.unit_spec]
  exact toMarked_on b p q i j _

private theorem markedQ_val : (markedQ b p q i j : Marked b p q i j) = entries b (dst b p q i j) q.1 q.2 := by
  change markOverlap b p q i j (↑(pivotQ b p q i j).unit) = _
  rw [IsUnit.unit_spec]
  exact toMarked_on b p q i j _

def markedFace :=
  face markedCoefficients (coordinates b (dst b p q i j))
    (positive b _ p q (markedP b p q i j) (markedQ b p q i j)
      (markedP_val b p q i j) (markedQ_val b p q i j)) i j

/-- The actual first-order incidence map takes the moving first-column face to the
face computed from the marked rows and their own coordinates. -/
theorem movingFace_at_mark :
    relative CoeffRing ℂ 3 (deRhamMap (markOverlap b p q i j) 3 (movingFace b p q i j)) =
      markedFace b p q i j := by
  have hc : (markOverlap b p q i j).toRingHom.comp (src b p q i j) = dst b p q i j :=
    RingHom.ext (toMarked_on b p q i j)
  have hn (k : Fin 5) (hk : k ∈ [i,j]) : IsUnit (aeval (coordinates b (src b p q i j))
      (MvPolynomial.map (RingHom.id CoeffRing) (pderiv k universalF))) := by
    rw [normal_on]
    apply factor_unit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [factors]
  unfold movingFace
  rw [specialize b (src b p q i j) p q _ _ _ _ (RingHom.id CoeffRing) (markOverlap b p q i j) i j hn]
  change face markedCoefficients (coordinates b ((markOverlap b p q i j).toRingHom.comp (src b p q i j))) _ i j = _
  unfold markedFace
  congr 1
  · exact congrArg (coordinates b) hc
  · apply Units.ext
    change (markOverlap b p q i j) (src b p q i j (affineMatrixEntry incidencePoint b (p.1,q.2))) * _ =
      dst b p q i j (affineMatrixEntry incidencePoint b (p.1,q.2)) * _
    rw [show markOverlap b p q i j (src b p q i j (affineMatrixEntry incidencePoint b (p.1,q.2))) = _
      from toMarked_on b p q i j _]

end PrincipalOverlap

end CycleQ2IncidenceCartierFaces

end

/-! Time contraction of the first column's moving Cartier pole and its regular correction.
-/

noncomputable section
namespace CycleQ2ColumnCartierContraction
open HodgeComputer.CechDeRham KaehlerDifferential CycleQ2ColumnCartierFaces
  CycleQ2ThreefoldContractionAlongMap CycleQ2GeometricAffineOverlap
  CycleQ2ExteriorSectionNaturality CycleQ2RelativeColumn

variable {B S : Type} [CommRing B] [CommRing S] [Algebra ℂ B] [Algebra ℂ S]
  (f : B →ₐ[ℂ] S) (v : Ω[B⁄ℂ] →ₛₗ[f.toRingHom] S)

private theorem prepend_two (a b c : Ω[B⁄ℂ]) :
    deRhamWedge ℂ B 1 2 (embedOne a) (exteriorPower.ιMulti B 2 ![b,c]) =
      exteriorPower.ιMulti B 3 ![a,b,c] := by
  apply Subtype.ext
  change ExteriorAlgebra.ι B a * ExteriorAlgebra.ιMulti B 2 ![b,c] = ExteriorAlgebra.ιMulti B 3 ![a,b,c]
  simp [ExteriorAlgebra.ιMulti_apply]

theorem prepend_one (a b : Ω[B⁄ℂ]) :
    deRhamWedge ℂ B 1 1 (embedOne a) (exteriorPower.ιMulti B 1 ![b]) =
      exteriorPower.ιMulti B 2 ![a,b] := by
  apply Subtype.ext
  change ExteriorAlgebra.ι B a * ExteriorAlgebra.ιMulti B 1 ![b] = ExteriorAlgebra.ιMulti B 2 ![a,b]
  simp [ExteriorAlgebra.ιMulti_apply]

/-- Evaluate the time tangent before restricting the spatial slots to the fibre. -/
theorem contract_wedge (a : Ω[B⁄ℂ]) (ω : Forms B 2) :
    along 2 f v (deRhamWedge ℂ B 1 2 (embedOne a) ω) =
      v a • exteriorDifferentialMap f 2 ω -
        deRhamWedge ℂ S 1 1 (embedOne (differentialMap f a)) (along 1 f v ω) := by
  have hw : ω ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B 2)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m,rfl⟩ := hz
    have hm : m = ![m 0,m 1] := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [hm, prepend_two, along_wedge]
    conv_rhs => rw [hm, exteriorDifferentialMap_wedge, along_wedge]
    conv_lhs => apply Fin.sum_univ_three
    conv_rhs => arg 2; arg 2; apply Fin.sum_univ_two
    let α := differentialMap f a
    let β := differentialMap f (m 0)
    let γ := differentialMap f (m 1)
    change (1 : ℤ) • (v a • exteriorPower.ιMulti S 2 ![β,γ]) +
        (-1 : ℤ) • (v (m 0) • exteriorPower.ιMulti S 2 ![α,γ]) +
        (1 : ℤ) • (v (m 1) • exteriorPower.ιMulti S 2 ![α,β]) =
      v a • exteriorPower.ιMulti S 2 ![β,γ] - deRhamWedge ℂ S 1 1 (embedOne α)
        ((1 : ℤ) • (v (m 0) • exteriorPower.ιMulti S 1 ![γ]) +
          (-1 : ℤ) • (v (m 1) • exteriorPower.ιMulti S 1 ![β]))
    simp only [one_zsmul, neg_one_zsmul, map_add, map_neg, map_smul, prepend_one]
    abel
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy, smul_add]; abel
  | smul r x _ hx => simp [map_smulₛₗ, hx, smul_sub, smul_comm (v a)]

/-- Contracting a varying transition retains its time derivative as well as
the negative of its spatial logarithmic differential. -/
theorem contract_log (u : Bˣ) (ω : Forms B 2) :
    along 2 f v (deRhamWedge ℂ B 1 2 (embedOne (CycleQ2SegreCech.unitDlog ℂ u)) ω) =
      (f (↑u⁻¹ : B) * v (D ℂ B (u : B))) • exteriorDifferentialMap f 2 ω -
        deRhamWedge ℂ S 1 1
          (embedOne (CycleQ2SegreCech.unitDlog ℂ (Units.map f.toMonoidHom u))) (along 1 f v ω) := by
  rw [contract_wedge]
  simp only [CycleQ2SegreCech.unitDlog, map_smulₛₗ, differentialMap_smul, differentialMap_D]
  rfl

private theorem forms_surjective (hs : Function.Surjective f) (n : ℕ) :
    Function.Surjective (exteriorDifferentialMap f n) := by
  have one : Function.Surjective (differentialMap f) := by
    intro x
    have hx : x ∈ Submodule.span S (Set.range (D ℂ S)) := by
      rw [span_range_derivation]
      trivial
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s,rfl⟩ := hz
      obtain ⟨b,rfl⟩ := hs s
      exact ⟨D ℂ B b, differentialMap_D f b⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b, map_add _ _ _⟩
    | smul s x _ hx =>
      obtain ⟨a,rfl⟩ := hs s
      obtain ⟨b,rfl⟩ := hx
      exact ⟨a • b, differentialMap_smul f a b⟩
  intro ω
  have hω : ω ∈ Submodule.span S (Set.range (exteriorPower.ιMulti S n)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m,rfl⟩ := hz
    choose l hl using fun i => one (m i)
    exact ⟨exteriorPower.ιMulti B n l, (exteriorDifferentialMap_wedge f n l).trans
      (congrArg (exteriorPower.ιMulti S n) (funext hl))⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b, map_add _ _ _⟩
  | smul s x _ hx =>
    obtain ⟨a,rfl⟩ := hs s
    obtain ⟨b,rfl⟩ := hx
    exact ⟨a • b, map_smulₛₗ _ _ _⟩

open CycleQ2IncidenceCartierFaces (markedCoefficients)
variable (x : Fin 5 → B) (i j : Fin 5)

/-- On an edge where the lifted tangent preserves the divisor ideal, subtracting
a regular form converts the contracted numerator into the marked pole numerator,
with the sign from passing the tangent across the first differential. -/
theorem tangent_pole (g : B) (h : S) (hg : v (D ℂ B g) = f g * h) :
    along 2 f v (CycleQ2ColumnCartierFaces.numerator markedCoefficients x g i j) -
      f g • (h • exteriorDifferentialMap f 2 (chartEdge markedCoefficients x 0 i j)) =
    -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) (along 1 f v (chartEdge markedCoefficients x 0 i j))) := by
  rw [CycleQ2ColumnCartierFaces.numerator, contract_wedge, hg, mul_smul, differentialMap_D]
  abel

/-- A unit change of divisor equation preserves the very same lifted curve
one-form. Its time derivative enters the regular correction explicitly. -/
theorem residue_change_frame (g : B) (u : Bˣ) (β : Forms S 1) (z : Forms S 2)
    (h : along 2 f v (numerator markedCoefficients x g i j) - f g • z =
      -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) β)) :
    ∃ z' : Forms S 2,
      along 2 f v (numerator markedCoefficients x ((u : B) * g) i j) - f ((u : B) * g) • z' =
        -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f ((u : B) * g)))) β) := by
  let w := along 2 f v (numerator markedCoefficients x (u : B) i j)
  let d := deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f (u : B)))) β
  refine ⟨z + f (↑u⁻¹ : B) • (w+d), ?_⟩
  have hP : numerator markedCoefficients x ((u : B) * g) i j =
      (u : B) • numerator markedCoefficients x g i j + g • numerator markedCoefficients x (u : B) i j := by
    simp only [CycleQ2ColumnCartierFaces.numerator, Derivation.leibniz, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have hD : deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f ((u : B) * g)))) β =
      f (u : B) • deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) β + f g • d := by
    simp only [map_mul, Derivation.leibniz, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, d]
  have hu : (f (u : B) * f g) * f (↑u⁻¹ : B) = f g := by
    rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
  rw [hP, map_add, map_smulₛₗ, map_smulₛₗ, hD, map_mul, smul_add, smul_smul, hu, mul_smul, smul_add]
  change f (u : B) • _ + f g • w - (f (u : B) • (f g • z) + (f g • w + f g • d)) =
    -(f (u : B) • _ + f g • d)
  have hh := congrArg (fun a : Forms S 2 => f (u : B) • a) h
  simp only [smul_sub, smul_neg] at hh
  have eqn := congrArg (fun a : Forms S 2 => a - f g • d) hh
  abel_nf at eqn ⊢
  exact eqn

private theorem all_frames_of_residue (g : B) (P : Forms S 1 → Prop)
    (h : ∃ (β : Forms S 1) (z : Forms S 2), P β ∧
      along 2 f v (CycleQ2ColumnCartierFaces.numerator markedCoefficients x g i j) - f g • z =
        -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) β)) :
    ∃ β, P β ∧ ∀ u : Bˣ, ∃ z' : Forms S 2,
      along 2 f v (CycleQ2ColumnCartierFaces.numerator markedCoefficients x ((u : B)*g) i j) -
        f ((u : B)*g) • z' = -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f ((u : B)*g)))) β) := by
  obtain ⟨β,z,hβ,hz⟩ := h
  exact ⟨β,hβ,fun u => residue_change_frame f v x i j g u β z hz⟩

section Time
variable [Algebra B S] [IsScalarTower ℂ B S]

/-- The normalized time slot recovers an arbitrary spatial form after reduction. -/
theorem contract_time (e : B) (he : algebraMap B S e = 0) (v : Derivation ℂ B S) (hv : v e = 1)
    (ω : Forms B 2) :
    ofDerivation 2 v (deRhamWedge ℂ B 1 2 (embedOne (D ℂ B e)) ω) =
      exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ B S) 2 ω := by
  change along 2 _ (alongCovector v) _ = _
  rw [contract_wedge, alongCovector_D, hv, one_smul, differentialMap_D]
  change _ - deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (algebraMap B S e))) _ = _
  simp [he]

theorem contraction_surjective (e : B) (he : algebraMap B S e = 0) (v : Derivation ℂ B S)
    (hv : v e = 1) (hs : Function.Surjective (algebraMap B S)) : Function.Surjective (ofDerivation 2 v) := by
  intro ω
  obtain ⟨a,ha⟩ := forms_surjective (IsScalarTower.toAlgHom ℂ B S) hs 2 ω
  exact ⟨_, (contract_time e he v hv a).trans ha⟩

/-- Two lifts of the same marked tangent contract a three-form identically on
a surface. Their difference descends to an ordinary tangent on the surface. -/
theorem time_unique (e : B) (hs : Function.Surjective (algebraMap B S))
    (hk : RingHom.ker (algebraMap B S) = Ideal.span {e})
    [Subsingleton (Forms S 3)] (v w : Derivation ℂ B S) (he : v e = w e) :
    ofDerivation 2 v = ofDerivation 2 w := by
  have he0 : algebraMap B S e = 0 := hk.ge (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨δ, hδ⟩ := CycleQ2CurveNormalContraction.exists_tangent_derivation (v-w) hs (by
    intro r hr
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp (hk.le hr)
    change v _ - w _ = 0
    simp only [v.leibniz, w.leibniz, Algebra.smul_def e, he0, zero_mul, he, sub_self])
  have hz : ofDerivation 2 (v-w) = 0 := by
    apply LinearMap.ext
    intro ω
    change along 2 (IsScalarTower.toAlgHom ℂ B S) (alongCovector (v-w)) ω = 0
    rw [along_from_target 2 _ _ δ.liftKaehlerDifferential (by
      intro r
      rw [alongCovector_D, Derivation.liftKaehlerDifferential_comp_D]
      exact (hδ r).symm)]
    rw [Subsingleton.elim (exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ B S) 3 ω) 0, map_zero]
  calc
    ofDerivation 2 v = ofDerivation 2 ((v-w)+w) := by rw [sub_add_cancel]
    _ = ofDerivation 2 w := by rw [ofDerivation_add, hz, zero_add]

variable {C : Type} [CommRing C] [Algebra ℂ C] [Algebra B C] [Algebra S C]
  [IsScalarTower ℂ S C] [IsScalarTower B S C] [IsScalarTower ℂ B C]
  [Module.Projective S (Ω[S⁄ℂ])]

omit [Module.Projective S (Ω[S⁄ℂ])] [IsScalarTower ℂ S C] [IsScalarTower ℂ B C] in
private theorem tangent_difference (e : B) (hs : Function.Surjective (algebraMap B S))
    (hk : RingHom.ker (algebraMap B S) = Ideal.span {e}) (d : Derivation ℂ B C) (hd : d e = 0) :
    ∃ δ : Derivation ℂ S C, ∀ r, δ (algebraMap B S r) = d r := by
  have he0 : algebraMap B S e = 0 := hk.ge (Ideal.subset_span (Set.mem_singleton _))
  have heC : algebraMap B C e = 0 := by
    rw [IsScalarTower.algebraMap_apply B S C, he0, map_zero]
  apply CycleQ2CurveNormalContraction.exists_tangent_derivation d hs
  intro r hr
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp (hk.le hr)
  simp only [d.leibniz, hd, Algebra.smul_def e, heC, zero_mul, smul_zero, add_zero]

/-- Adjust a surface velocity to a prescribed velocity along a closed subscheme.
Projectivity of the spatial differentials lifts their difference to the surface. -/
theorem lift_curve_velocity (e : B) (hs : Function.Surjective (algebraMap B S))
    (hk : RingHom.ker (algebraMap B S) = Ideal.span {e})
    (hc : Function.Surjective (algebraMap S C)) (v : Derivation ℂ B S) (w : Derivation ℂ B C)
    (he : w e = algebraMap S C (v e)) :
    ∃ u : Derivation ℂ B S, u e = v e ∧ ∀ r, algebraMap S C (u r) = w r := by
  let π := Algebra.linearMap S C
  let vC := (π.restrictScalars B).compDer v
  let d := w - vC
  have he0 : algebraMap B S e = 0 := hk.ge (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨δ,hδ⟩ := tangent_difference e hs hk d (sub_eq_zero.mpr he)
  obtain ⟨l,hl⟩ := Module.projective_lifting_property π δ.liftKaehlerDifferential hc
  let u := (l.compDer (D ℂ S)).compAlgebraMap B
  refine ⟨v + u, ?_, ?_⟩
  · change v e + l (D ℂ S (algebraMap B S e)) = v e
    rw [he0, map_zero, map_zero, add_zero]
  · intro r
    have h := LinearMap.congr_fun hl (D ℂ S (algebraMap B S r))
    change algebraMap S C (u r) = δ.liftKaehlerDifferential (D ℂ S (algebraMap B S r)) at h
    rw [Derivation.liftKaehlerDifferential_comp_D, hδ] at h
    change algebraMap S C (v r + u r) = w r
    rw [map_add, h]
    change algebraMap S C (v r) + (w r - algebraMap S C (v r)) = w r
    abel

omit [Module.Projective S (Ω[S⁄ℂ])] in
private theorem restrict_contraction (n : ℕ) (u : Derivation ℂ B S) (w : Derivation ℂ B C)
    (h : ∀ r, algebraMap S C (u r) = w r) (ω : Forms B (n+1)) :
    exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ S C) n (ofDerivation n u ω) = ofDerivation n w ω := by
  have hid : exteriorDifferentialMap (AlgHom.id ℂ B) (n+1) ω = ω :=
    CycleQ2GeometricExteriorSheaf.exteriorMap_identity (AlgHom.id ℂ B).toRingHom
      (differentialSemilinearMap (AlgHom.id ℂ B)) (fun _ => rfl) (fun z => differentialMap_id z) (n+1) ω
  have hc := along_natural n (IsScalarTower.toAlgHom ℂ B S) (IsScalarTower.toAlgHom ℂ B C)
    (AlgHom.id ℂ B) (IsScalarTower.toAlgHom ℂ S C)
    (AlgHom.ext fun r => (IsScalarTower.algebraMap_apply B S C r).symm)
    (alongCovector u) (alongCovector w) (fun r => by
      change algebraMap S C (alongCovector u (D ℂ B r)) = alongCovector w (D ℂ B r)
      rw [alongCovector_D, alongCovector_D]
      exact h r) ω
  rw [hid] at hc
  exact hc

omit [Module.Projective S (Ω[S⁄ℂ])] in
/-- On a further affine open, equality of the time speeds suffices for
compatibility of the surface contractions. The restriction map may be a localization. -/
theorem restrict_time (e : B) (hs : Function.Surjective (algebraMap B S))
    (hk : RingHom.ker (algebraMap B S) = Ideal.span {e}) [Subsingleton (Forms S 3)]
    (u : Derivation ℂ B S) (w : Derivation ℂ B C) (he : w e = algebraMap S C (u e))
    (ω : Forms B 3) :
    exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ S C) 2 (ofDerivation 2 u ω) = ofDerivation 2 w ω := by
  let π := IsScalarTower.toAlgHom ℂ S C
  let ρ := IsScalarTower.toAlgHom ℂ B C
  let f := IsScalarTower.toAlgHom ℂ B S
  let uC := ((Algebra.linearMap S C).restrictScalars B).compDer u
  let d := w - uC
  obtain ⟨δ,hδ⟩ := tangent_difference e hs hk d (sub_eq_zero.mpr he)
  have h := along_natural 2 ρ π f (AlgHom.id ℂ C)
    (AlgHom.ext fun r => IsScalarTower.algebraMap_apply B S C r)
    (alongCovector d) (alongCovector δ) (fun r => by
      change alongCovector d (D ℂ B r) = alongCovector δ (D ℂ S (algebraMap B S r))
      rw [alongCovector_D, alongCovector_D, hδ]) ω
  rw [Subsingleton.elim (exteriorDifferentialMap f 3 ω) 0, map_zero] at h
  have hi := CycleQ2GeometricExteriorSheaf.exteriorMap_identity (AlgHom.id ℂ C).toRingHom
    (differentialSemilinearMap (AlgHom.id ℂ C)) (fun _ => rfl) (fun z => differentialMap_id z)
    2 (ofDerivation 2 d ω)
  change exteriorDifferentialMap (AlgHom.id ℂ C) 2 (ofDerivation 2 d ω) = _ at hi
  have hz : ofDerivation 2 d ω = 0 := hi.symm.trans h
  have hw : w = d + uC := (sub_add_cancel w uC).symm
  calc
    _ = ofDerivation 2 uC ω := restrict_contraction 2 u uC (fun _ => rfl) ω
    _ = ofDerivation 2 w ω := by
      conv_rhs => rw [hw, ofDerivation_add]
      rw [LinearMap.add_apply, hz, zero_add]

/-- For any two-form on the thickening, a regular multiple of the reduced
equation accounts for the difference between the contracted numerator and
the negative adjunction numerator of its curve time coefficient. -/
theorem residue_lift_form (ω : Forms B 2) (e g : B) (hs : Function.Surjective (algebraMap B S))
    (hk : RingHom.ker (algebraMap B S) = Ideal.span {e})
    (hc : Function.Surjective (algebraMap S C))
    (hcurve : RingHom.ker (algebraMap S C) = Ideal.span {algebraMap B S g})
    (v : Derivation ℂ B S) (w : Derivation ℂ B C)
    (he : w e = algebraMap S C (v e)) (hg : w g = 0)
    [Subsingleton (Forms S 3)] :
    let f := IsScalarTower.toAlgHom ℂ B S
    let π := IsScalarTower.toAlgHom ℂ S C
    ∃ (β : Forms S 1) (z : Forms S 2),
      exteriorDifferentialMap π 1 β = ofDerivation 1 w ω ∧
      ofDerivation 2 v (deRhamWedge ℂ B 1 2 (embedOne (D ℂ B g)) ω) -
        f g • z = -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) β) := by
  dsimp only
  let f := IsScalarTower.toAlgHom ℂ B S
  obtain ⟨u,hu,huC⟩ := lift_curve_velocity e hs hk hc v w he
  have hmem : u g ∈ Ideal.span {algebraMap B S g} := hcurve ▸ (huC g).trans hg
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨ofDerivation 1 u ω, a • exteriorDifferentialMap f 2 ω, ?_, ?_⟩
  · exact restrict_contraction 1 u w huC ω
  · rw [time_unique e hs hk v u hu.symm]
    change along 2 f (alongCovector u) _ - _ = -(_)
    rw [contract_wedge, alongCovector_D, ha, mul_smul, differentialMap_D]
    let x := f g • (a • exteriorDifferentialMap f 2 ω)
    let y := deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) (along 1 f (alongCovector u) ω)
    change x - y - x = -y
    abel

/-- Specialization to the actual homogeneous double-pole edge. -/
theorem residue_lift (e g : B) (hs : Function.Surjective (algebraMap B S))
    (hk : RingHom.ker (algebraMap B S) = Ideal.span {e})
    (hc : Function.Surjective (algebraMap S C))
    (hcurve : RingHom.ker (algebraMap S C) = Ideal.span {algebraMap B S g})
    (v : Derivation ℂ B S) (w : Derivation ℂ B C)
    (he : w e = algebraMap S C (v e)) (hg : w g = 0)
    [Subsingleton (Forms S 3)] :
    let f := IsScalarTower.toAlgHom ℂ B S
    let π := IsScalarTower.toAlgHom ℂ S C
    let ω := chartEdge markedCoefficients x 0 i j
    ∃ (β : Forms S 1) (z : Forms S 2),
      exteriorDifferentialMap π 1 β = ofDerivation 1 w ω ∧
      ofDerivation 2 v (CycleQ2ColumnCartierFaces.numerator markedCoefficients x g i j) -
        f g • z = -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) β) :=
  residue_lift_form (chartEdge markedCoefficients x 0 i j) e g hs hk hc hcurve v w he hg

end Time

private theorem standardSurfaceThree (S : Type) [CommRing S] [Algebra ℂ S]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ S] : Subsingleton (Forms S 3) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Module.subsingleton S _
  let := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := S) 2
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := ℂ) (S := S) 2
  let b := Module.finBasis S (Ω[S⁄ℂ])
  exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt b b.span_eq 3 (by
    simp [Module.finrank, hr])

open CycleQ2IncidenceChartDimension CycleQ2GeometricIncidenceProj
  CycleQ2IncidencePolynomialJacobianBinding

abbrev SeedMinor (b : Fin 4) (q : Fin 2 ↪ Option (Fin 3)) :=
  JacobianPatch (seedPoint (57 : ℂ) Complex.I) b q q.injective

/-- On every marked Jacobian patch, a time-normalized insertion into a moving
three-form is independent of its lift through the first-order thickening. -/
theorem seed_minor_time_unique (b : Fin 4) (q : Fin 2 ↪ Option (Fin 3))
    [Algebra B (SeedMinor b q)]
    [IsScalarTower ℂ B (SeedMinor b q)]
    (e : B) (hs : Function.Surjective (algebraMap B (SeedMinor b q)))
    (hk : RingHom.ker (algebraMap B (SeedMinor b q)) = Ideal.span {e})
    (v w : Derivation ℂ B (SeedMinor b q)) (he : v e = w e)
    : ofDerivation 2 v = ofDerivation 2 w := by
  let := patch_standardSmooth (seedPoint (57 : ℂ) Complex.I) b q q.injective
  let := standardSurfaceThree (SeedMinor b q)
  exact time_unique e hs hk v w he

section MarkedThickening
open scoped DualNumber TensorProduct
open CycleQ2FirstOrderChartReduction CycleQ2FirstOrderLocalizedReduction
  CycleQ2DualNumberRegularQuotient CycleQ2IncidenceDehomogenizedChart
  CycleQ2IncidenceEtaleParameter CycleQ2FirstOrderTensorReduction
  CycleQ2IncidenceChartSeedFiber

attribute [local instance] parameterFirstOrderAlgebra parameterFirstOrderModule
  parameterFirstOrderSMul parameterFirstOrderTower firstOrderTensorCommRing
  CycleQ2RelativeCurveChart.dehomogenizedCommRing CycleQ2IncidenceSeedFiber.seedAlgebra

variable (b : Fin 4) (q : Fin 2 ↪ Option (Fin 3))
private abbrev seed := seedPoint (57 : ℂ) Complex.I
private abbrev jac := (prePresentation seed b q q.injective).jacobian

private abbrev reduce := (surfaceChartReductionEquiv b).toRingHom.comp
  (Ideal.Quotient.mk (epsilonIdeal (k := ℂ) (FirstOrderSurfaceChart b)))

private theorem reduce_surj : Function.Surjective (reduce b) :=
  (surfaceChartReductionEquiv b).surjective.comp Ideal.Quotient.mk_surjective

private def liftJac := (reduce_surj b (jac b q)).choose
private theorem liftJac_spec : reduce b (liftJac b q) = jac b q :=
  (reduce_surj b (jac b q)).choose_spec

/-- Localize the actual dual-number surface at a lift of the marked Jacobian minor. -/
abbrev FirstOrderMinor := Localization.Away (liftJac b q)

private abbrev redEquiv := localizedReductionEquiv (liftJac b q) (surfaceChartReductionEquiv b)
  (jac b q) (liftJac_spec b q)

def minorReduction : FirstOrderMinor b q →+* SeedMinor b q :=
  (redEquiv b q).toRingHom.comp (Ideal.Quotient.mk (epsilonIdeal (k := ℂ) (FirstOrderMinor b q)))

private theorem minor_scalar (c : ℂ) :
    minorReduction b q (algebraMap ℂ (FirstOrderMinor b q) c) = algebraMap ℂ (SeedMinor b q) c := by
  change minorReduction b q (algebraMap (FirstOrderSurfaceChart b) (FirstOrderMinor b q)
    (algebraMap ℂ (FirstOrderSurfaceChart b) c)) = _
  rw [minorReduction, RingHom.comp_apply]
  change localizedReductionEquiv _ _ _ _ _ = _
  rw [localizedReductionEquiv_mk]
  change algebraMap _ _ (CycleQ2IncidenceChartSeedFiber.seedChartFiberEquiv b
    (epsilonReductionEquiv (DehomogenizedRing incidencePoint b)
      (Ideal.Quotient.mk _ ((algebraMap ℂ ℂ[ε] c) ⊗ₜ[ParameterAlgebra] (1 : DehomogenizedRing incidencePoint b))))) = _
  rw [epsilonReductionEquiv_tmul]
  change algebraMap _ _ (seedChartFiberEquiv b (algebraMap ℂ _ c)) = _
  rw [AlgEquiv.commutes]
  rfl

local instance reductionAlgebra : Algebra (FirstOrderMinor b q) (SeedMinor b q) :=
  (minorReduction b q).toAlgebra

local instance reductionTower : IsScalarTower ℂ (FirstOrderMinor b q) (SeedMinor b q) :=
  IsScalarTower.of_algebraMap_eq (fun c => (minor_scalar b q c).symm)

private theorem reduction_surj : Function.Surjective (minorReduction b q) :=
  (redEquiv b q).surjective.comp Ideal.Quotient.mk_surjective

private theorem reduction_ker : RingHom.ker (minorReduction b q) =
    epsilonIdeal (k := ℂ) (FirstOrderMinor b q) := by
  rw [minorReduction, RingHom.ker_comp_of_injective _ (redEquiv b q).injective, Ideal.mk_ker]

/-- On the marked surface itself, contractions of a first-order three-form
by lifts with the same epsilon velocity agree on every Jacobian patch. -/
theorem marked_time_unique (v w : Derivation ℂ (FirstOrderMinor b q) (SeedMinor b q))
    (he : v (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) =
      w (algebraMap ℂ[ε] (FirstOrderMinor b q) ε)) : ofDerivation 2 v = ofDerivation 2 w :=
  seed_minor_time_unique b q _ (reduction_surj b q) (reduction_ker b q) v w he

private abbrev minorFiber := CycleQ2CurveParameterTangent.Fibre (k := ℂ) (FirstOrderMinor b q)

private def minorFiberEquiv : minorFiber b q ≃ₐ[ℂ] SeedMinor b q where
  __ := redEquiv b q
  commutes' := minor_scalar b q

private def fiberLinear : minorFiber b q →ₗ[FirstOrderMinor b q] SeedMinor b q where
  toFun := redEquiv b q
  map_add' := (redEquiv b q).map_add
  map_smul' a z := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl

/-- A velocity exists on the actual first-order surface, with unit speed in the
original dual-number direction. Formal smoothness of the marked patch supplies
the splitting used to take the coefficient of epsilon. -/
theorem marked_velocity :
    ∃ v : Derivation ℂ (FirstOrderMinor b q) (SeedMinor b q),
      v (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) = 1 := by
  let := CycleQ2FirstOrderChartFlatness.firstOrderSurfaceChart_flat b
  let := Module.Flat.trans ℂ[ε] (FirstOrderSurfaceChart b) (FirstOrderMinor b q)
  let := patch_standardSmooth seed b q q.injective
  let := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := SeedMinor b q) 2
  let := Algebra.FormallySmooth.of_equiv (minorFiberEquiv b q).symm
  refine ⟨(fiberLinear b q).compDer (CycleQ2CurveParameterTangent.velocity (k := ℂ) (FirstOrderMinor b q)), ?_⟩
  change redEquiv b q (CycleQ2CurveParameterTangent.velocity (k := ℂ) (FirstOrderMinor b q) _) = 1
  rw [CycleQ2CurveParameterTangent.velocity_epsilon, map_one]

/-- Insert the unit time tangent and restrict the other two slots to the marked surface. -/
def markedContraction := ofDerivation 2 (marked_velocity b q).choose

/-- With epsilon in the first slot, contraction is ordinary reduction of the spatial slots. -/
theorem markedContraction_time (ω : Forms (FirstOrderMinor b q) 2) :
    markedContraction b q (deRhamWedge ℂ _ 1 2
      (embedOne (D ℂ _ (algebraMap ℂ[ε] (FirstOrderMinor b q) ε))) ω) =
      exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ (FirstOrderMinor b q) (SeedMinor b q)) 2 ω := by
  apply contract_time _ _ (marked_velocity b q).choose (marked_velocity b q).choose_spec
  exact (reduction_ker b q).ge (Ideal.subset_span (Set.mem_singleton _))

/-- Every canonical two-form on the marked Jacobian patch is the contraction
of a moving three-form with the original time differential in the first slot. -/
theorem markedContraction_surjective : Function.Surjective (markedContraction b q) := by
  apply contraction_surjective _ _ (marked_velocity b q).choose (marked_velocity b q).choose_spec (reduction_surj b q)
  exact (reduction_ker b q).ge (Ideal.subset_span (Set.mem_singleton _))

theorem markedContraction_eq (v : Derivation ℂ (FirstOrderMinor b q) (SeedMinor b q))
    (hv : v (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) = 1) :
    markedContraction b q = ofDerivation 2 v :=
  marked_time_unique b q _ v ((marked_velocity b q).choose_spec.trans hv.symm)

variable {C : Type} [CommRing C] [Algebra ℂ C] [Algebra (FirstOrderMinor b q) C]
  [Algebra (SeedMinor b q) C] [IsScalarTower ℂ (FirstOrderMinor b q) C]
  [IsScalarTower ℂ (SeedMinor b q) C] [IsScalarTower (FirstOrderMinor b q) (SeedMinor b q) C]

abbrev markedRow (t : Fin 3 → ℂ) (p : Fin 3) :=
  algebraMap (FirstOrderSurfaceChart b) (FirstOrderMinor b q) (firstOrderSectionRow t b p)

/-- The marked contraction is compatible with restriction to an affine overlap. -/
theorem markedContraction_restrict (w : Derivation ℂ (FirstOrderMinor b q) C)
    (hw : w (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) = 1) (ω : Forms (FirstOrderMinor b q) 3) :
    exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ (SeedMinor b q) C) 2 (markedContraction b q ω) =
      ofDerivation 2 w ω := by
  let := patch_standardSmooth seed b q q.injective
  let := standardSurfaceThree (SeedMinor b q)
  apply restrict_time (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) (reduction_surj b q)
    (reduction_ker b q) (marked_velocity b q).choose w _ ω
  rw [(marked_velocity b q).choose_spec, map_one, hw]

/-- The original section row has the contracted first-column edge as its signed
residue. The input curve velocity has unit time speed and preserves this row. -/
theorem marked_section_residue (t : Fin 3 → ℂ) (p : Fin 3) (i j : Fin 5)
    (hc : Function.Surjective (algebraMap (SeedMinor b q) C))
    (w : Derivation ℂ (FirstOrderMinor b q) C)
    (hw : w (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) = 1)
    (hg : w (markedRow b q t p) = 0)
    (hC : RingHom.ker (algebraMap (SeedMinor b q) C) = Ideal.span {minorReduction b q (markedRow b q t p)}) :
    let φ := (algebraMap (FirstOrderSurfaceChart b) (FirstOrderMinor b q)).comp
      (CycleQ2IncidenceCartierFaces.firstOrderInclusion b)
    let x := CycleQ2IncidenceCartierFaces.coordinates b φ
    let ω := chartEdge markedCoefficients x 0 i j
    let π := IsScalarTower.toAlgHom ℂ (SeedMinor b q) C
    ∃ (β : Forms (SeedMinor b q) 1) (z : Forms (SeedMinor b q) 2),
      exteriorDifferentialMap π 1 β = ofDerivation 1 w ω ∧
      markedContraction b q (CycleQ2ColumnCartierFaces.numerator markedCoefficients x (markedRow b q t p) i j) -
        minorReduction b q (markedRow b q t p) • z =
          -(deRhamWedge ℂ (SeedMinor b q) 1 1 (embedOne (D ℂ _ (minorReduction b q (markedRow b q t p)))) β) := by
  let := patch_standardSmooth seed b q q.injective
  let := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := SeedMinor b q) 2
  let := standardSurfaceThree (SeedMinor b q)
  apply residue_lift _ i j (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) (markedRow b q t p)
    (reduction_surj b q) (reduction_ker b q) hc hC (marked_velocity b q).choose w _ hg
  rw [(marked_velocity b q).choose_spec, map_one, hw]

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- On the actual marked minor a single lift of the native curve edge works
in every unit multiple of its original Cartier frame. -/
theorem marked_residue_all_frames (t : Fin 3 → ℂ) (p : Fin 3) (i j : Fin 5)
    (hc : Function.Surjective (algebraMap (SeedMinor b q) C))
    (w : Derivation ℂ (FirstOrderMinor b q) C)
    (hw : w (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) = 1)
    (hg : w (markedRow b q t p) = 0)
    (hC : RingHom.ker (algebraMap (SeedMinor b q) C) = Ideal.span {minorReduction b q (markedRow b q t p)}) :
    let φ := (algebraMap (FirstOrderSurfaceChart b) (FirstOrderMinor b q)).comp
      (CycleQ2IncidenceCartierFaces.firstOrderInclusion b)
    let x := CycleQ2IncidenceCartierFaces.coordinates b φ
    let π := IsScalarTower.toAlgHom ℂ (SeedMinor b q) C
    ∃ β : Forms (SeedMinor b q) 1,
      exteriorDifferentialMap π 1 β = ofDerivation 1 w (chartEdge markedCoefficients x 0 i j) ∧
      ∀ u : (FirstOrderMinor b q)ˣ, ∃ z : Forms (SeedMinor b q) 2,
        let g := (u : FirstOrderMinor b q) * markedRow b q t p
        markedContraction b q (CycleQ2ColumnCartierFaces.numerator markedCoefficients x g i j) -
          minorReduction b q g • z = -(deRhamWedge ℂ _ 1 1 (embedOne (D ℂ _ (minorReduction b q g))) β) := by
  exact all_frames_of_residue (IsScalarTower.toAlgHom ℂ (FirstOrderMinor b q) (SeedMinor b q))
    (alongCovector (marked_velocity b q).choose) _ i j (markedRow b q t p) _
    (marked_section_residue b q t p i j hc w hw hg hC)

end MarkedThickening

end CycleQ2ColumnCartierContraction

end
