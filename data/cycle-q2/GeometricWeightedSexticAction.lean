import Proposal.GeometricCartierOrbit
import Proposal.GeometricHodgeThreefold
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! The diagonal action on any coefficient specialization of the invariant weighted sextic. -/

set_option maxHeartbeats 280000
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralOrbitAction
open CategoryTheory AlgebraicGeometry

section Projective
universe u
variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ 𝒜) (hf : ∀ x : A, f (f (f x)) = x)

include hf in
theorem cyclic_irrelevant_le_map :
    HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
  apply _root_.toIdeal_le_toIdeal_iff.mp
  apply (HomogeneousIdeal.toIdeal_irrelevant_le 𝒜).mpr
  intro n hn x hx
  have hy := HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hn (f.map_mem (f.map_mem hx))
  exact hf x ▸ Ideal.mem_map_of_mem f hy

def cyclicProjMap : Proj 𝒜 ⟶ Proj 𝒜 :=
  Proj.map f (cyclic_irrelevant_le_map f hf)

theorem cyclicProjMap_cube :
    cyclicProjMap f hf ≫ cyclicProjMap f hf ≫ cyclicProjMap f hf = 𝟙 _ := by
  have he : f.comp (f.comp f) = GradedRingHom.id 𝒜 := by
    apply GradedRingHom.ext
    exact hf
  unfold cyclicProjMap
  rw [← Proj.map_comp, ← Proj.map_comp]
  simp only [he, Proj.map_id]

def cyclicProjIso : Proj 𝒜 ≅ Proj 𝒜 where
  hom := cyclicProjMap f hf
  inv := cyclicProjMap f hf ≫ cyclicProjMap f hf
  hom_inv_id := cyclicProjMap_cube f hf
  inv_hom_id := by rw [Category.assoc, cyclicProjMap_cube]

theorem cyclicProjMap_naturality (g : ℬ →+*ᵍ ℬ) (hg : ∀ y : B, g (g (g y)) = y)
    (h : 𝒜 →+*ᵍ ℬ) (hh : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map h)
    (comm : ∀ x : A, g (h x) = h (f x)) :
    Proj.map h hh ≫ cyclicProjMap f hf = cyclicProjMap g hg ≫ Proj.map h hh := by
  have he : g.comp h = h.comp f := by
    apply GradedRingHom.ext
    exact comm
  unfold cyclicProjMap
  rw [← Proj.map_comp, ← Proj.map_comp]
  simp only [he]

end Projective

end CycleQ2LiteralOrbitAction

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

end CycleQ2GenericOrbitAction
end
