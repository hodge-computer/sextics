import Proposal.PencilMarkedOrbitCyclicCharts

/-! The cyclic surface action identifies each component ideal with the original
curve ideal after pullback. Its diagonal character also gives the correction
to the degree-seven projective transition functions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitCyclicIdeals
open CategoryTheory Opposite AlgebraicGeometry MvPolynomial
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2CartierSurfaceGrading CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2GeometricSeedNormalIdeals
  CycleQ2GeometricCartierNormalLift CycleQ2SeedProjectiveImageCocycle CycleQ2SeedCyclicAction
  CycleQ2LiteralOrbitAction CycleQ2SeedOrbitDivisor CycleQ2SeedProjectiveImageChart
  CycleQ2PencilMarkedOrbitChartQuotient CycleQ2PencilMarkedOrbitOverlapNormal
  CycleQ2PencilMarkedOrbitDivisorCharts CycleQ2PencilMarkedOrbitCyclicCharts

abbrev z (j : Fin 3) := (root j)^2
theorem inverse_root (j : Fin 3) : z j * root j = 1 := by
  rw [z,← pow_succ]
  exact CycleQ2LinkageComponentDecomposition.rootValues_cube _ CycleQ2LinkageComponentAlgebra.complexRoot_quadratic _
theorem cube (j : Fin 3) : (z j)^3 = 1 := by
  change ((root j)^2)^3=1
  rw [←pow_mul,Nat.mul_comm,pow_mul,CycleQ2LinkageComponentDecomposition.rootValues_cube _ CycleQ2LinkageComponentAlgebra.complexRoot_quadratic,one_pow]

abbrev action (j : Fin 3) := σ (z j) (cube j)
abbrev pre (j : Fin 3) (A : Chart) := pulled (z j) (cube j) A
abbrev ringEquiv (j : Fin 3) (A : Chart) : scalar A ≃+* scalar (pre j A) :=
  (asIso ((action j).hom.app A.V)).commRingCatIsoToRingEquiv

private theorem generators (A : Chart) (j : Fin 3) : part A j =
    Ideal.span (Set.range fun k : Fin 3 => polySection A (polynomialAction (root j) (curveEquations 57 1 k))) := by
  rw [part,componentSections,piece,component,originalCurveTranslateIdeal,Ideal.map_map,
    ambientCurveIdeal,Ideal.map_span,← Set.range_comp]
  rfl

private theorem equation_weight (k : Fin 3) : ∃ d, (curveEquations 57 1 k).IsWeightedHomogeneous weight d := by
  fin_cases k
  · exact ⟨2,originalF1_homogeneous 57⟩
  · exact ⟨2,originalF2_homogeneous⟩
  · exact ⟨3,thetaH_homogeneous 1⟩

def constantUnit (A : Chart) (u : ℂˣ) : (scalar A)ˣ :=
  Units.map ((polySection A).comp C).toMonoidHom u

private theorem action_comp_apply (u w : ℂ) (p : WeightedPoly) :
    polynomialAction u (polynomialAction w p) = polynomialAction (u*w) p := by
  have eq : (polynomialAction u).comp (polynomialAction w) = polynomialAction (u*w) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [AlgHom.comp_apply,actionValues,mul_pow] <;> ring
  exact AlgHom.congr_fun eq p

private theorem scale_generator (A : Chart) (j k : Fin 3) :
    ∃ u : (scalar (pre j A))ˣ,
      ringEquiv j A (polySection A (polynomialAction (root j) (curveEquations 57 1 k))) =
        u.val * polySection (pre j A) (polynomialAction (root 0) (curveEquations 57 1 k)) := by
  obtain ⟨n,hn⟩ := equation_weight k
  let u := (charUnit (z j) (cube j) A.i)⁻¹ ^ n
  refine ⟨constantUnit (pre j A) u,?_⟩
  have h := section_action (z j) (cube j) A n _ (polynomialAction_weighted (root j) hn)
  refine h.trans ?_
  unfold adjusted
  rw [action_comp_apply,inverse_root,map_mul,mul_comm]
  rfl

theorem component_image (A : Chart) (j : Fin 3) :
    (part A j).map (ringEquiv j A).toRingHom = part (pre j A) 0 := by
  rw [generators,generators,Ideal.map_span,←Set.range_comp]
  apply le_antisymm <;> apply Ideal.span_le.mpr <;> rintro _ ⟨k,rfl⟩
  · obtain ⟨u,h⟩ := scale_generator A j k
    exact (show ringEquiv j A _ ∈ _ from h.symm ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k,rfl⟩))
  · obtain ⟨u,h⟩ := scale_generator A j k
    apply (Ideal.unit_mul_mem_iff_mem _ u.isUnit).mp
    rw [←h]
    exact Ideal.subset_span ⟨k,rfl⟩

variable {A B : Chart}
abbrev lifted (j : Fin 3) (h : B.V ≤ A.V) : (pre j B).V ≤ (pre j A).V := (action j).hom.preimage_mono h
abbrev gauge (j : Fin 3) (A : Chart) (d : ℕ) := constantUnit (pre j A) ((charUnit (z j) (cube j) A.i)^d)
private theorem constants_res (h : B.V ≤ A.V) (u : ℂˣ) :
    resMap A.V h (constantUnit A u).val = (constantUnit B u).val := by
  have e := polynomialSection_change A.i B.i B.V (h.trans A.within) B.within 0 (C u.val) (isWeightedHomogeneous_C weight _)
  rw [pow_zero,one_mul] at e
  exact (polynomialSection_restrict A.i A.V B.V h A.within (C u.val)).trans e.symm

theorem corrected_transition (d : ℕ) (j : Fin 3) (h : B.V ≤ A.V) :
    (gauge j B d).val * ringEquiv j B (coefficient d h) =
      coefficient d (lifted j h) * resMap (pre j A).V (lifted j h) (gauge j A d).val := by
  let a := charUnit (z j) (cube j) A.i
  let b := charUnit (z j) (cube j) B.i
  let K := polySection (pre j B)
  let x : WeightedPoly := X A.i.succ.castSucc
  have hx : x.IsWeightedHomogeneous weight 1 := by
    simpa only [weight_castSucc] using isWeightedHomogeneous_X ℂ weight A.i.succ.castSucc
  have eq := section_action (z j) (cube j) B 1 x hx
  have ratio : (ringEquiv j B) (polySection B x) = K (C a.val) * K x * K (C b.inv) := by
    refine eq.trans ?_
    dsimp only [adjusted,x]
    rw [coord_action,pow_one,map_mul,map_mul]
    rfl
  have hg := constants_res (A := pre j A) (B := pre j B) (lifted j h) (a^d)
  change K (C (b.val ^ d)) * ringEquiv j B ((polySection B x)^d) =
    (K x)^d * resMap _ _ (constantUnit (pre j A) (a^d)).val
  rw [hg,map_pow (ringEquiv j B),ratio]
  change K (C (b.val ^ d)) * (K (C a.val) * K x * K (C b.inv))^d = (K x)^d * K (C (a.val ^ d))
  simp only [map_pow,←mul_pow]
  apply congrArg (· ^ d)
  have cancel : K (C b.val) * K (C b.inv) = 1 := by rw [←map_mul,←map_mul,b.val_inv,map_one,map_one]
  linear_combination (K (C a.val) * K x) * cancel

end CycleQ2PencilMarkedOrbitCyclicIdeals
#print axioms CycleQ2PencilMarkedOrbitCyclicIdeals.component_image
#print axioms CycleQ2PencilMarkedOrbitCyclicIdeals.corrected_transition
