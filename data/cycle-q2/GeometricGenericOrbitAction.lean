import Proposal.GeometricMonicGenericSupport
import Proposal.GeometricLiteralOrbitAction
import Proposal.SeedLinkageComponents

/-!
# The cyclic action on the generic marked threefold

The diagonal coordinate action fixes the invariant sextic. It descends to the
homogeneous coordinate ring and induces a scheme automorphism over the coefficient
base. Its cube is the identity, and it preserves all four weight-one opens.
Conjugating by the generic Hodge comparison gives the automorphism of the ambient
scheme used by the marked graph.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option maxHeartbeats 280000
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2GenericOrbitAction

open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2GeometricHodgeThreefold CycleQ2IncidenceNormalForm CycleQ2GeometricIncidenceProj
open CycleQ2GenericSexticGradient (CoeffRing universalF)
open CycleQ2IncidenceEquations (HG)
open CycleQ2SeedCyclicAction (polynomialAction polynomialAction_X polynomialAction_C
  actionValues polynomialAction_monomial polynomialAction_homogeneous)
open CycleQ2LiteralOrbitAction (cyclicProjIso cyclicProjMap_cube cyclic_irrelevant_le_map)
open CycleQ2IncidenceFamilyContainment (projectiveMap_coefficientBase)

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R) (z : R) (hz : z ^ 3 = 1)

include hz in
theorem equation_fixed : polynomialAction z (equation φ) = equation φ := by
  have h : HG (equation φ) (6,0) := by
    rw [equation, universalF, map_fullInvariantPolynomial]
    exact fullInvariantPolynomial_homogeneous 6 _
  simpa using polynomialAction_homogeneous z hz (equation φ) 6 0 h

private theorem acts_on_grade {p : MvPolynomial (Fin 5) R} {n : ℕ}
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    (polynomialAction z p).IsWeightedHomogeneous geometricWeight n := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using isWeightedHomogeneous_zero R geometricWeight n
  | add p q _ _ hp hq => simpa only [map_add] using hp.add hq
  | monomial d c hd =>
    rw [polynomialAction_monomial]
    simpa only [zero_add] using
      (isWeightedHomogeneous_C geometricWeight _).mul
        (isWeightedHomogeneous_monomial geometricWeight d c hd)

/-- The equation is fixed before quotienting, so the diagonal action descends to the cone. -/
def coneAction : cone φ →ₐ[R] cone φ :=
  Ideal.quotientMapₐ (Ideal.span {equation φ}) (polynomialAction z) (by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change polynomialAction z (equation φ) ∈ Ideal.span {equation φ}
    rw [equation_fixed φ z hz]
    exact Ideal.subset_span (Set.mem_singleton _))

def gradedAction : grade φ →+*ᵍ grade φ where
  toRingHom := (coneAction φ z hz).toRingHom
  map_mem := by
    rintro n _ ⟨p,hp,rfl⟩
    exact ⟨polynomialAction z p, acts_on_grade z hp, rfl⟩

def coordinateScale (j : Fin 5) : R := ![z^2,z^2,z,1,1] j

include hz in
theorem coordinateScale_cube (j : Fin 5) : coordinateScale z j ^ 3 = 1 := by
  have h6 : (z^2)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
  fin_cases j <;> simp [coordinateScale, hz, h6]

theorem action_X (j : Fin 5) : polynomialAction z (X j) = C (coordinateScale z j) * X j := by
  fin_cases j <;> simp [actionValues, coordinateScale]

include hz in
private theorem polynomial_cube (p : MvPolynomial (Fin 5) R) :
    polynomialAction z (polynomialAction z (polynomialAction z p)) = p := by
  let f := polynomialAction z
  have he : f.comp (f.comp f) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    have h : (C (coordinateScale z i) : MvPolynomial (Fin 5) R)^3 = 1 := by
      rw [← map_pow, coordinateScale_cube z hz, map_one]
    simp only [f, AlgHom.comp_apply, action_X, map_mul, polynomialAction_C, AlgHom.id_apply]
    linear_combination X i * h
  exact AlgHom.congr_fun he p

theorem graded_cube (x : cone φ) :
    gradedAction φ z hz (gradedAction φ z hz (gradedAction φ z hz x)) = x := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (quotient φ) (polynomial_cube z hz p)

/-- The diagonal automorphism on each coefficient specialization of the invariant family. -/
def modelIso : threefold φ ≅ threefold φ :=
  cyclicProjIso (gradedAction φ z hz) (graded_cube φ z hz)

theorem model_over : (modelIso φ z hz).hom ≫ toBase φ = toBase φ := by
  change Proj.map (gradedAction φ z hz) _ ≫
      (Proj.toSpecZero (grade φ) ≫ Spec.map (CommRingCat.ofHom (coefficient φ))) = _
  refine projectiveMap_coefficientBase (gradedAction φ z hz)
    (cyclic_irrelevant_le_map _ (graded_cube φ z hz)) (coefficient φ) (coefficient φ) ?_
  apply RingHom.ext
  intro c
  apply Subtype.ext
  exact (coneAction φ z hz).commutes c

theorem model_cube :
    ((modelIso φ z hz).hom ≫ (modelIso φ z hz).hom) ≫ (modelIso φ z hz).hom = 𝟙 _ := by
  rw [Category.assoc]
  exact cyclicProjMap_cube _ (graded_cube φ z hz)

/-- Every standard weight-one chart of the original four-open cover is preserved. -/
theorem model_preimage_coordinate (j : Fin 4) :
    (modelIso φ z hz).hom ⁻¹ᵁ coordinateOpen φ j = coordinateOpen φ j := by
  let a := quotient φ (C (coordinateScale z j.castSucc))
  have ha : IsUnit a := ((CycleQ2SeedCyclicLocalization.cube_root_isUnit _ (coordinateScale_cube z hz j.castSucc)).map
    (C : R →+* MvPolynomial (Fin 5) R)).map (quotient φ)
  have htop : Proj.basicOpen (grade φ) a = ⊤ := by
    apply top_unique
    rw [← Proj.basicOpen_one (grade φ)]
    exact Proj.basicOpen_mono _ _ _ ha.dvd
  have hX : gradedAction φ z hz (coord φ j.castSucc) = a * coord φ j.castSucc := by
    change quotient φ (polynomialAction z (X j.castSucc)) = _
    rw [action_X, map_mul]
    rfl
  change (Proj.map (gradedAction φ z hz) _) ⁻¹ᵁ Proj.basicOpen _ _ = _
  rw [Proj.map_preimage_basicOpen, hX, Proj.basicOpen_mul, htop, top_inf_eq]
  rfl

section Transport

variable {T : Scheme} (e : threefold φ ≅ T)

/-- Transport of the same generator to an isomorphic model of the threefold. -/
def transportIso : T ≅ T := e.symm ≪≫ modelIso φ z hz ≪≫ e

theorem transport_over (s : T ⟶ Spec (CommRingCat.of R)) (he : e.hom ≫ s = toBase φ) :
    (transportIso φ z hz e).hom ≫ s = s := by
  change (e.inv ≫ (modelIso φ z hz).hom ≫ e.hom) ≫ s = s
  rw [Category.assoc, Category.assoc, he, model_over, ← he, e.inv_hom_id_assoc]

theorem transport_cube :
    ((transportIso φ z hz e).hom ≫ (transportIso φ z hz e).hom) ≫
      (transportIso φ z hz e).hom = 𝟙 _ := by
  have hc := model_cube φ z hz
  rw [Category.assoc] at hc
  simp only [transportIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    reassoc_of% hc, Iso.inv_hom_id]

end Transport

open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_over)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
local notation "ambientToField" => CategoryTheory.Limits.pullback.snd
  CycleQ2LiteralIncidenceRelativeCorrespondence.ambientStructure
  CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint

variable (w : K) (hw : w^3 = 1)

/-- The same action on the exact generic ambient scheme that carries the graph correspondence. -/
def ambientIso : genericAmbient ≅ genericAmbient :=
  transportIso coeff w hw genericHodgeIso

theorem ambient_over : (ambientIso w hw).hom ≫ ambientToField = ambientToField :=
  transport_over coeff w hw genericHodgeIso ambientToField genericHodgeIso_over

theorem ambient_cube :
    ((ambientIso w hw).hom ≫ (ambientIso w hw).hom) ≫ (ambientIso w hw).hom = 𝟙 _ :=
  transport_cube coeff w hw genericHodgeIso

/-- The image of the primitive root used by the original marked orbit. -/
abbrev primitive : K := algebraMap ℂ K CycleQ2LinkageComponentAlgebra.complexRoot

theorem primitive_root : IsPrimitiveRoot primitive 3 :=
  CycleQ2LinkageComponentAlgebra.complexRoot_primitive.map_of_injective
    (algebraMap ℂ K).injective

def generator : genericAmbient ≅ genericAmbient := ambientIso primitive primitive_root.pow_eq_one

theorem generator_over : generator.hom ≫ ambientToField = ambientToField := ambient_over _ _

theorem generator_cube : (generator.hom ≫ generator.hom) ≫ generator.hom = 𝟙 _ :=
  ambient_cube _ _

end CycleQ2GenericOrbitAction

#print axioms CycleQ2GenericOrbitAction.ambient_over
#print axioms CycleQ2GenericOrbitAction.ambient_cube

#print axioms CycleQ2GenericOrbitAction.model_preimage_coordinate
#print axioms CycleQ2GenericOrbitAction.generator_over
#print axioms CycleQ2GenericOrbitAction.generator_cube
