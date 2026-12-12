import Proposal.GeometricColumnCartierFaces
import Proposal.GeometricFirstOrderCurveChartFlat
import Proposal.GeometricLiteralIncidenceTimeCurve

/-! Ordered pole numerators on the incidence surface and the marked dual-number chart.
Prepared for fqlx with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
#print axioms CycleQ2IncidenceCartierFaces.first_column_boundary
#print axioms CycleQ2IncidenceCartierFaces.incidence_closed
#print axioms CycleQ2IncidenceCartierFaces.specialize
#print axioms CycleQ2IncidenceCartierFaces.marked_boundary
#print axioms CycleQ2IncidenceCartierFaces.movingFace_at_mark
