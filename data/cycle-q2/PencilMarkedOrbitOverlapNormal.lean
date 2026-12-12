import Proposal.PencilMarkedOrbitNormalExact

/-! The intrinsic normal residue is compatible with the actual projective
coordinate changes and section restriction maps. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CycleQ2PencilMarkedOrbitOverlapNormal
open AlgebraicGeometry CategoryTheory MvPolynomial CycleQ2SeedTrace CycleQ2NormalConnecting
  CycleQ2GeometricSeedNormalIdeals CycleQ2CartierSurfaceGrading CycleQ2SeedCyclicAction
  CycleQ2GeometricCartierNormalLift CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2SeedOrbitDivisor CycleQ2PencilMarkedOrbitChartQuotient CycleQ2PencilMarkedOrbitPoleQuotient
  CycleQ2PencilMarkedOrbitNormal

private theorem action_weight (z : ℂ) {p : WeightedPoly} {d : ℕ} (h : p.IsWeightedHomogeneous weight d) :
    (polynomialAction z p).IsWeightedHomogeneous weight d := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using isWeightedHomogeneous_zero ℂ weight d
  | add p q hp hq ihp ihq => simpa only [map_add] using ihp.add ihq
  | monomial n c hn =>
    rw [polynomialAction_monomial]
    apply IsWeightedHomogeneous.C_mul
    exact isWeightedHomogeneous_monomial _ n c hn

private theorem equation_weight (a : Fin 3) : ∃ d, (curveEquations 57 1 a).IsWeightedHomogeneous weight d := by
  fin_cases a
  · exact ⟨2,originalF1_homogeneous 57⟩
  · exact ⟨2,originalF2_homogeneous⟩
  · exact ⟨3,thetaH_homogeneous 1⟩

variable (i a : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) (ha : V ≤ Patch a)
abbrev componentSections (j : Fin 3) := piece i (chartSectionMap i V hi) j
abbrev orbitSections := J i (chartSectionMap i V hi)

private theorem chart_generators (j : Fin 3) : componentSections i V hi j =
    Ideal.span (Set.range fun k : Fin 3 => polynomialSection i V hi (polynomialAction (root j) (curveEquations 57 1 k))) := by
  rw [componentSections,piece,component,originalCurveTranslateIdeal,Ideal.map_map,
    ambientCurveIdeal,Ideal.map_span,← Set.range_comp]
  rfl

private theorem piece_le (j : Fin 3) : componentSections a V ha j ≤ componentSections i V hi j := by
  rw [chart_generators,chart_generators]
  apply Ideal.span_le.mpr
  rintro _ ⟨k,rfl⟩
  obtain ⟨d,hd⟩ := equation_weight k
  dsimp only
  rw [polynomialSection_change i a V hi ha d _ (action_weight (root j) hd)]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k,rfl⟩)

theorem component_eq (j : Fin 3) : componentSections a V ha j = componentSections i V hi j :=
  le_antisymm (piece_le i a V hi ha j) (piece_le a i V ha hi j)

theorem orbit_eq : orbitSections a V ha = orbitSections i V hi := by
  simp only [orbitSections,J,orbit_eq_intersection]
  exact congrArg iInf (funext (component_eq i a V hi ha))

variable {W : Surface.Opens} (hw : W ≤ V) (hb : W ≤ Patch a)
abbrev resMap := (Surface.presheaf.map (homOfLE hw).op).hom

theorem component_res (j : Fin 3) :
    (componentSections i V hi j).map (resMap V hw) = componentSections a W hb j := by
  rw [component_eq i a W (hw.trans hi) hb,chart_generators,chart_generators,
    Ideal.map_span,← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  exact funext fun k => polynomialSection_restrict i V W hw hi _

theorem orbit_res : (orbitSections i V hi).map (resMap V hw) = orbitSections a W hb := by
  rw [orbit_eq i a W (hw.trans hi) hb]
  change ((OrbitIdeal i).map (chartSectionMap i V hi)).map _ = _
  rw [Ideal.map_map]
  apply congrArg (Ideal.map · (OrbitIdeal i))
  apply RingHom.ext
  intro r
  exact CycleQ2GeometricAffineChartSections.chartSection_naturality
    (CycleQ2GeometricSurfaceDehomogenizedCharts.coordinateAffineChart 57 1 i.succ)
    (V := Over.mk (homOfLE (hw.trans hi))) (W := Over.mk (homOfLE hi))
    (Over.homMk (show W ⟶ V from homOfLE hw)) r

/-- Changing the projective coordinate chart and restricting to a smaller
open carries the residue to the residue of the restricted functional. -/
theorem restrict_residue (v : dual i (chartSectionMap i V hi))
    (u : dual a (chartSectionMap a W hb))
    (hu : ∀ x : orbitSections i V hi,
      u ⟨resMap V hw x,(Ideal.map_le_iff_le_comap.mp (orbit_res i a V hi hw hb).le) x.property⟩ =
        resMap V hw (v x)) (j : Fin 3) (x : componentSections i V hi j) :
    let H := Ideal.map_le_iff_le_comap.mp (component_res i a V hi hw hb j).le
    residue a (chartSectionMap a W hb) j u ⟨resMap V hw x,H x.property⟩ =
      Ideal.quotientMap _ (resMap V hw) H (residue i (chartSectionMap i V hi) j v x) :=
  residue_natural i _ a _ _ (fun k => Ideal.map_le_iff_le_comap.mp (component_res i a V hi hw hb k).le)
    (Ideal.map_le_iff_le_comap.mp (orbit_res i a V hi hw hb).le) v u hu j x

end CycleQ2PencilMarkedOrbitOverlapNormal
#print axioms CycleQ2PencilMarkedOrbitOverlapNormal.component_res
#print axioms CycleQ2PencilMarkedOrbitOverlapNormal.restrict_residue
