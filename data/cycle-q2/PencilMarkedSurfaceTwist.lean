import Proposal.PencilMarkedTwistVanishing
import Proposal.GeometricGradedLocalizationDegree
import Proposal.GeometricSurfaceSectionCoefficients

/-! Čech primitives in the actual projective chart functions of the marked
surface, expressed in the standard weight-d frames on the three charts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedSurfaceTwist
open CategoryTheory Opposite AlgebraicGeometry CycleQ2GeometricSeedNormalIdeals
  CycleQ2CartierSurfaceGrading CycleQ2GeometricSurfaceCoordinates
  CycleQ2CartierProjectiveCover CycleQ2GeometricCartierNormalLift CycleQ2ProjectiveCoordinateCohomology
  CycleQ2ProjectiveCoordinateH2 CycleQ2GradedLocalizationProjection CycleQ2SurfaceSectionCoefficients
  CycleQ2LiteralCanonicalDegreeProjection
abbrev Cone (s : Finset (Fin 3)) := CoordinateLocal 57 1 s
abbrev Sections (s : Finset (Fin 3)) := Γ(projectiveSurface 57 1, coordinateIntersection 57 1 s)
abbrev res {s t : Finset (Fin 3)} := @coordinateRestriction 57 1 s t
private abbrev seed (s : Finset (Fin 3)) := seedCoordinateEquiv 57 s

private theorem seed_res {s t : Finset (Fin 3)} (h : s ⊆ t) (p : Cone s) :
    seed t (res h p) = CycleQ2PencilMarkedTwistVanishing.res h (seed s p) :=
  seedCoordinateEquiv_restriction 57 h p

private theorem cone_primitives (p01 : Cone {0,1}) (p02 : Cone {0,2}) (p12 : Cone {1,2})
    (hc : res (t:=Finset.univ) (by decide) p01 - res (by decide) p02 + res (by decide) p12 = 0) :
    ∃ (q0 : Cone {0}) (q1 : Cone {1}) (q2 : Cone {2}),
      p01 = res (by decide) q1 - res (by decide) q0 ∧
      p02 = res (by decide) q2 - res (by decide) q0 ∧
      p12 = res (by decide) q2 - res (by decide) q1 := by
  have z := congrArg (seed Finset.univ) hc
  simp only [map_add,map_sub,map_zero,seed_res] at z
  obtain ⟨q0,q1,q2,h01,h02,h12⟩ := CycleQ2PencilMarkedTwistVanishing.ungraded_primitives _ _ _ z
  refine ⟨(seed _).symm q0,(seed _).symm q1,(seed _).symm q2,?_,?_,?_⟩
  all_goals apply (seed _).injective
  all_goals simp only [map_sub,seed_res,RingEquiv.apply_symm_apply]
  all_goals assumption

def encode (d : ℕ) {s : Finset (Fin 3)} (i : Fin 3) (hi : i ∈ s) (x : Sections s) : Cone s :=
  algebraMap _ (Cone s) ((coordinateElement 57 1 i)^d) * sectionCoefficient 57 1 s ⟨i,hi⟩ x

private abbrev proj (d : ℕ) (s : Finset (Fin 3)) :=
  degreePlus (surfaceGrade 57 1) (coordinateProduct_mem_grade 57 1 s) d

private theorem proj_res (d : ℕ) {s t : Finset (Fin 3)} (h : s ⊆ t) (x : Cone s) :
    proj d t (res h x) = res h (proj d s x) :=
  degreePlus_restrict _ _ d (coordinateProduct_mem_grade 57 1 (t \ s)) _
    (coordinateProduct_factor 57 1 h)
    (by rw [Nat.add_comm,Finset.card_sdiff_add_card_eq_card h]) _ x

private theorem proj_encode (d : ℕ) {s : Finset (Fin 3)} (i : Fin 3) (hi : i ∈ s) (x : Sections s) :
    proj d s (encode d i hi x) = encode d i hi x := by
  apply degreePlus_mul_homogeneous_val
  simpa [nsmul_eq_mul] using SetLike.pow_mem_graded d (coordinateElement_mem_grade 57 1 i)

/-- Clear d further powers of the denominator and divide out the pivot to
obtain a degree-zero function on the projective open. -/
private theorem regular_primitive (d : ℕ) (s : Finset (Fin 3)) (i : Fin 3) (hi : i ∈ s) (p : Cone s) :
    ∃ x : Sections s, encode d i hi x = proj d s p := by
  obtain ⟨n,b,rfl⟩ := exists_fraction (coordinateProduct 57 1 s) p
  rw [show proj d s (fraction (coordinateProduct 57 1 s) n b) = _ from degreePlus_fraction _ _ d n b]
  let a := GradedRing.proj (surfaceGrade 57 1) (d + n * s.card) b
  have ha : a ∈ surfaceGrade 57 1 (d + n * s.card) :=
    (DirectSum.decompose (surfaceGrade 57 1) b (d + n * s.card)).property
  let g := coordinateProduct 57 1 (s.erase i)
  let f := coordinateProduct 57 1 s
  let x := coordinateElement 57 1 i
  have hf : f = x * g := (Finset.mul_prod_erase s (coordinateElement 57 1) hi).symm
  have hg : g ^ d ∈ surfaceGrade 57 1 (d * (s.erase i).card) := by
    simpa [g,nsmul_eq_mul] using SetLike.pow_mem_graded d (coordinateProduct_mem_grade 57 1 (s.erase i))
  have hd : d + n * s.card + d * (s.erase i).card = (n+d) * s.card := by
    have h := congrArg (d * ·) (Finset.card_erase_add_one hi)
    rw [Nat.mul_add,Nat.mul_one] at h
    rw [Nat.add_mul]
    omega
  let q := HomogeneousLocalization.Away.mk (surfaceGrade 57 1) (coordinateProduct_mem_grade 57 1 s)
    (n+d) (a * g^d) (by change _ ∈ surfaceGrade 57 1 ((n+d)*s.card); rw [← hd]; exact SetLike.mul_mem_graded ha hg)
  refine ⟨coordinateSections 57 1 s ⟨i,hi⟩ q, ?_⟩
  rw [encode,sectionCoefficient_sections]
  symm
  dsimp only [q]
  rw [HomogeneousLocalization.Away.val_mk,Localization.mk_eq_mk',IsLocalization.mul_mk'_eq_mk'_of_mul]
  apply IsLocalization.eq.mpr
  refine ⟨1,?_⟩
  change (1 : SurfaceRing 57 1) * (f^(n+d) * a) = 1 * (f^n * (x^d * (a * g^d)))
  rw [pow_add,hf,mul_pow]
  ring

/-- A degree-d Čech cocycle of regular chart functions has actual projective
vertex primitives, with each vertex normalized in its own weight-one coordinate. -/
theorem projective_primitives (d : ℕ) (a : Sections {0,1}) (b : Sections {0,2}) (c : Sections {1,2})
    (h : res (t:=Finset.univ) (by decide) (encode d 0 (by decide) a) -
      res (by decide) (encode d 0 (by decide) b) + res (by decide) (encode d 1 (by decide) c) = 0) :
    ∃ (u : Sections {0}) (v : Sections {1}) (w : Sections {2}),
      encode d 0 (by decide) a = res (by decide) (encode d 1 (by decide) v) -
        res (by decide) (encode d 0 (by decide) u) ∧
      encode d 0 (by decide) b = res (by decide) (encode d 2 (by decide) w) -
        res (by decide) (encode d 0 (by decide) u) ∧
      encode d 1 (by decide) c = res (by decide) (encode d 2 (by decide) w) -
        res (by decide) (encode d 1 (by decide) v) := by
  obtain ⟨p0,p1,p2,ab,ac,bc⟩ := cone_primitives _ _ _ h
  obtain ⟨u,hu⟩ := regular_primitive d {0} 0 (by decide) p0
  obtain ⟨v,hv⟩ := regular_primitive d {1} 1 (by decide) p1
  obtain ⟨w,hw⟩ := regular_primitive d {2} 2 (by decide) p2
  refine ⟨u,v,w,?_,?_,?_⟩
  · simpa only [hu,hv,map_sub,proj_res,proj_encode] using congrArg (proj d {0,1}) ab
  · simpa only [hu,hw,map_sub,proj_res,proj_encode] using congrArg (proj d {0,2}) ac
  · simpa only [hv,hw,map_sub,proj_res,proj_encode] using congrArg (proj d {1,2}) bc

end CycleQ2PencilMarkedSurfaceTwist
#print axioms CycleQ2PencilMarkedSurfaceTwist.projective_primitives
