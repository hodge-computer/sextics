import Proposal.CurveAndSeedCechCoordinates
import Proposal.GeometricGradedLocalizationDegree
import Proposal.GeometricSurfaceSectionCoefficients
import Proposal.GeometricLiteralNegativeTwistDescent
import Proposal.GeometricSeedProjectiveImageCocycle
import Proposal.GeometricAtlasCoordinateFrames
import Proposal.GeometricModuleLocalIso
import Proposal.PencilMarkedOrbitLine
import Proposal.GeometricClosedEmbeddingCohomology
import Proposal.PencilMarkedOrbitDivisorCharts
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# The marked orbit divisor sequence and cohomology of its terms

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Coordinate Čech vanishing for the twists entering the residue sequence
on the marked surface and on its orbit curves. -/
noncomputable section
namespace CycleQ2PencilMarkedTwistVanishing
section Surface
open CycleQ2SegreTangentLocal CycleQ2SeedQuotientFiniteFree CycleQ2SeedCechThreeOpen
  CycleQ2SeedCechLocalization CycleQ2SeedCechLocalizedBasis CycleQ2SeedCechRestrictions

abbrev RingAt (s : Finset (Fin 3)) := SeedLocal ℂ 57 Complex.I s
abbrev coords (s : Finset (Fin 3)) := localizedCoordinates ℂ 57 Complex.I s
abbrev res {s u : Finset (Fin 3)} := @restriction ℂ _ 57 Complex.I s u

/-- Only the total degree is fixed. Different cyclic characters can occur
in the same Laurent coordinate or in different summands. -/
def Weight (d : ℤ) {s : Finset (Fin 3)} (p : RingAt s) : Prop :=
  ∀ ab e, (shiftedGrade ab e).1 ≠ d → (coords s p ab).coeff e = 0

private def Supported (P : ℤ → Prop) {s : Finset (Fin 3)} (p : RingAt s) : Prop :=
  ∀ ab e, P (shiftedGrade ab e).1 → (coords s p ab).coeff e = 0

private theorem supported_primitives (P : ℤ → Prop) (p01 : RingAt {0,1}) (p02 : RingAt {0,2}) (p12 : RingAt {1,2})
    (h01 : Supported P p01) (h12 : Supported P p12)
    (hc : res (u:=Finset.univ) (by decide) p01 - res (by decide) p02 + res (by decide) p12 = 0) :
    ∃ (q0 : RingAt {0}) (q1 : RingAt {1}) (q2 : RingAt {2}),
      Supported P q0 ∧ Supported P q1 ∧ Supported P q2 ∧
      p01 = res (by decide) q1 - res (by decide) q0 ∧
      p02 = res (by decide) q2 - res (by decide) q0 ∧
      p12 = res (by decide) q2 - res (by decide) q1 := by
  let c := coords {0,1} p01
  let b := coords {0,2} p02
  let a := coords {1,2} p12
  let n := fun ab => nonnegativePart (c ab)
  have hz ab : c ab - b ab + a ab = 0 := by
    have z := congrArg (fun x => coords Finset.univ x ab) hc
    simpa only [c,b,a,res,coords,map_add,map_sub,map_zero,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,
      coordinates_restriction] using z
  have H ab := threeOpen_kernel (c ab) (b ab) (a ab)
    (localizedCoordinates_hasPoles ℂ 57 Complex.I _ p01 ab)
    (localizedCoordinates_hasPoles ℂ 57 Complex.I _ p02 ab)
    (localizedCoordinates_hasPoles ℂ 57 Complex.I _ p12 ab) (hz ab)
  obtain ⟨q0,hq0⟩ := (mem_range_localizedCoordinates ℂ 57 Complex.I {0} (fun ab => n ab - c ab)).2 (fun ab => (H ab).1)
  obtain ⟨q1,hq1⟩ := (mem_range_localizedCoordinates ℂ 57 Complex.I {1} n).2 (fun ab => (H ab).2.1)
  obtain ⟨q2,hq2⟩ := (mem_range_localizedCoordinates ℂ 57 Complex.I {2} (fun ab => a ab + n ab)).2 (fun ab => (H ab).2.2.1)
  have hn ab e (he : P (shiftedGrade ab e).1) : (n ab).coeff e = 0 := by
    simp [n,nonnegativePart_apply,c,h01 ab e he]
  refine ⟨q0,q1,q2,?_,?_,?_,?_,?_,?_⟩
  · intro ab e he
    simp only [coords,hq0,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hn ab e he]
    exact sub_eq_zero.mpr (h01 ab e he).symm
  · intro ab e he
    simpa only [coords,hq1] using hn ab e he
  · intro ab e he
    simp only [coords,hq2,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hn ab e he,add_zero]
    exact h12 ab e he
  · apply localizedCoordinates_injective ℂ 57 Complex.I {0,1}
    funext ab
    simpa only [res,map_sub,Pi.sub_apply,coordinates_restriction,hq0,hq1] using (H ab).2.2.2.1
  · apply localizedCoordinates_injective ℂ 57 Complex.I {0,2}
    funext ab
    simpa only [res,map_sub,Pi.sub_apply,coordinates_restriction,hq0,hq2] using (H ab).2.2.2.2.1
  · apply localizedCoordinates_injective ℂ 57 Complex.I {1,2}
    funext ab
    simpa only [res,map_sub,Pi.sub_apply,coordinates_restriction,hq1,hq2] using (H ab).2.2.2.2.2

theorem surface_primitives (d : ℤ) (p01 : RingAt {0,1}) (p02 : RingAt {0,2}) (p12 : RingAt {1,2})
    (h01 : Weight d p01) (h12 : Weight d p12)
    (hc : res (u:=Finset.univ) (by decide) p01 - res (by decide) p02 + res (by decide) p12 = 0) :
    ∃ (q0 : RingAt {0}) (q1 : RingAt {1}) (q2 : RingAt {2}),
      Weight d q0 ∧ Weight d q1 ∧ Weight d q2 ∧
      p01 = res (by decide) q1 - res (by decide) q0 ∧
      p02 = res (by decide) q2 - res (by decide) q0 ∧
      p12 = res (by decide) q2 - res (by decide) q1 :=
  supported_primitives (· ≠ d) p01 p02 p12 h01 h12 hc

/-- Exactness before projecting to the degree of a projective frame. -/
theorem ungraded_primitives (p01 : RingAt {0,1}) (p02 : RingAt {0,2}) (p12 : RingAt {1,2})
    (hc : res (u:=Finset.univ) (by decide) p01 - res (by decide) p02 + res (by decide) p12 = 0) :
    ∃ (q0 : RingAt {0}) (q1 : RingAt {1}) (q2 : RingAt {2}),
      p01 = res (by decide) q1 - res (by decide) q0 ∧
      p02 = res (by decide) q2 - res (by decide) q0 ∧
      p12 = res (by decide) q2 - res (by decide) q1 := by
  obtain ⟨a,b,c,_,_,_,edges⟩ := supported_primitives (fun _ => False) p01 p02 p12
    (fun _ _ h => h.elim) (fun _ _ h => h.elim) hc
  exact ⟨a,b,c,edges⟩

end Surface

section Orbit
open CycleQ2CurveRestriction CycleQ2CurveQuotientFiniteFree CycleQ2CurveCechTwoOpen
  CycleQ2CurveCechLocalization CycleQ2CurveCechLocalizedBasis CycleQ2CurveCechRestrictions

/-- Every overlap section of degree five on the original orbit component is
a difference of degree-five regular chart sections. -/
theorem orbit_primitives (p : CurveLocal ℂ .left 57 Complex.I {0,1})
    (hp : ∀ ab, HasDegree ab 5 (localizedCoordinates ℂ .left 57 Complex.I {0,1} p ab)) :
    ∃ (q0 : CurveLocal ℂ .left 57 Complex.I {0}) (q1 : CurveLocal ℂ .left 57 Complex.I {1}),
      (∀ ab, HasDegree ab 5 (localizedCoordinates ℂ .left 57 Complex.I {0} q0 ab)) ∧
      (∀ ab, HasDegree ab 5 (localizedCoordinates ℂ .left 57 Complex.I {1} q1 ab)) ∧
      p = restriction ℂ .left 57 Complex.I (by decide) q1 -
        restriction ℂ .left 57 Complex.I (by decide) q0 :=
  coordinateCech_exact ℂ .left 57 Complex.I 5 (by decide) p hp
end Orbit
end CycleQ2PencilMarkedTwistVanishing

end

/-! Čech primitives in the actual projective chart functions of the marked
surface, expressed in the standard weight-d frames on the three charts. -/

section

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

end

end

/-! Derived first cohomology of a sheaf whose three coordinate frames
are the standard weight-d frames on the marked projective surface. -/

section

set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedSurfaceTwistDescent
open AlgebraicGeometry CategoryTheory Opposite CycleQ2GeometricSeedNormalIdeals
  CycleQ2CartierProjectiveCover CycleQ2GeometricCartierNormalLift CycleQ2ProjectiveCoordinateCohomology
  CycleQ2ProjectiveCoordinateH2 CycleQ2SurfaceSectionCoefficients CycleQ2PencilMarkedSurfaceTwist
  CycleQ2GeometricProjectiveHOne CycleQ2FiniteInjectiveCech CycleQ2FiniteCechHOne
  CycleQ2FiniteCechDescent CycleQ2LiteralNegativeTwistDescent
open CycleQ2GeometricSheafLocalIso (PatchIso AddSheaf)
local notation "sr" => CycleQ2GeometricSheafLocalIso.res
abbrev S := projectiveSurface 57 1
abbrev O := coordinateIntersection 57 1
abbrev U (i : Fin 3) := O {i}
abbrev sheaf := structureAdditiveSheaf S
local instance : HasExt.{1} (AddSheaf S) := HasExt.standard _
variable (F : AddSheaf S) (d : ℕ)
theorem within {s : Finset (Fin 3)} (i : Fin 3) (h : i ∈ s) : O s ≤ U i :=
  coordinateIntersection_mono 57 1 (Finset.singleton_subset_iff.mpr h)
theorem pair_eq (i j : Fin 3) : O {i,j} = U i ⊓ U j := by
  simp only [O,U,coordinateIntersection_singleton,coordinateIntersection_pair]

variable (e : ∀ i, PatchIso F sheaf (U i))
def value {s : Finset (Fin 3)} (i : Fin 3) (hi : i ∈ s) (x : F.obj.obj (op (O s))) : Cone s :=
  encode d i hi ((e i).app (O s) (within i hi) x)

private theorem value_sub {s : Finset (Fin 3)} (i : Fin 3) (hi : i ∈ s) (a b : F.obj.obj (op (O s))) :
    value F d e i hi (a-b) = value F d e i hi a - value F d e i hi b := by
  simp only [value,encode,map_sub,mul_sub]

private theorem value_res {s t : Finset (Fin 3)} (i : Fin 3) (hi : i ∈ s) (h : s ⊆ t)
    (a : F.obj.obj (op (O s))) :
    CycleQ2PencilMarkedSurfaceTwist.res h (value F d e i hi a) =
    value F d e i (h hi) (sr F (coordinateIntersection_mono 57 1 h) a) := by
  unfold value encode
  rw [map_mul, CycleQ2GeometricSurfaceCoordinates.coordinateRestriction_base, ← sectionCoefficient_restrict]
  exact congrArg (fun z : Sections t => algebraMap _ (Cone t) ((CycleQ2GeometricSurfaceCoordinates.coordinateElement 57 1 i)^d) *
    sectionCoefficient 57 1 t ⟨i,h hi⟩ z) ((e i).naturality _ _ a)

private theorem value_injective {s : Finset (Fin 3)} (i : Fin 3) (hi : i ∈ s) :
    Function.Injective (value F d e i hi) := by
  intro a b h
  have u := (coordinateElement_isUnit 57 1 i hi).pow d
  unfold value encode at h
  rw [map_pow] at h
  apply (e i).app (O s) (within i hi) |>.injective
  apply (coordinateSections 57 1 s ⟨i,hi⟩).symm.injective
  apply HomogeneousLocalization.val_injective
  exact u.mul_left_cancel h

private theorem three_cases (P : Fin 3 → Fin 3 → Prop) (h01 : P 0 1) (h02 : P 0 2) (h12 : P 1 2)
    (i j : Fin 3) (hij : i < j) : P i j := by
  have cases : ∀ i j : Fin 3, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by decide
  rcases cases i j hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption

private theorem res_eq_injective {V W : S.Opens} (h : V = W) : Function.Injective (sr F h.le) := by
  subst W
  intro x y hxy
  simpa only [CycleQ2GeometricSheafLocalIso.res_self] using hxy

/-- Compatible local coordinates of degree d force H¹ to vanish. -/
theorem hOne (same : ∀ {s : Finset (Fin 3)} (i j : Fin 3) (hi : i ∈ s) (hj : j ∈ s)
      (x : F.obj.obj (op (O s))), value F d e i hi x = value F d e j hj x) :
    Subsingleton (F.H' 1 ⊤) := by
  have cov : ⨆ i, U i = ⊤ := by
    simpa only [U,O,coordinateIntersection_singleton] using coordinate_cover 57 1 one_ne_zero
  apply hOne_subsingleton_of_three_edges F U cov
  · intro i
    let h := coordinateIntersection_singleton 57 1 i
    exact affineFrameHOne_subsingleton (h ▸ coordinateOpenChart 57 1 i) F (overIsoOfPatchIso (e i))
  intro c hc
  let edge (i j : Fin 3) (s : Finset (Fin 3)) (hi : i ∈ s) (hj : j ∈ s) :=
    edgeValue F U c i j (O s) (within i hi) (within j hj)
  let pair (i j : Fin 3) := edge i j {i,j} (by simp) (by simp)
  let a (i j : Fin 3) : Sections {i,j} := (e i).app _ (within i (by simp)) (pair i j)
  have eq (i j : Fin 3) {s t : Finset (Fin 3)} (hi : i ∈ s) (hj : j ∈ s) (h : s ⊆ t) :
      sr F (coordinateIntersection_mono 57 1 h) (edge i j s hi hj) = edge i j t (h hi) (h hj) :=
    CycleQ2GeometricSheafLocalIso.res_comp F _ _ _
  have triple (i j : Fin 3) : CycleQ2PencilMarkedSurfaceTwist.res (Finset.subset_univ {i,j})
      (encode d i (by simp) (a i j)) =
      value F d e 0 (Finset.mem_univ _) (edge i j Finset.univ (by simp) (by simp)) := by
    exact (value_res F d e i (by simp : i ∈ ({i,j} : Finset _)) (Finset.subset_univ _) (pair i j)).trans
      ((congrArg (value F d e i (Finset.mem_univ _)) (eq i j (s:={i,j}) (t:=Finset.univ) (by simp) (by simp) (Finset.subset_univ _))).trans
        (same i 0 (Finset.mem_univ _) (Finset.mem_univ _) (edge i j Finset.univ (by simp) (by simp))))
  have closed := hc 0 1 2 (O Finset.univ) (within 0 (by simp)) (within 1 (by simp)) (within 2 (by simp))
  have z : CycleQ2PencilMarkedSurfaceTwist.res (t:=Finset.univ) (by decide) (encode d 0 (by decide) (a 0 1)) -
      CycleQ2PencilMarkedSurfaceTwist.res (by decide) (encode d 0 (by decide) (a 0 2)) +
      CycleQ2PencilMarkedSurfaceTwist.res (by decide) (encode d 1 (by decide) (a 1 2)) = 0 := by
    rw [triple,triple,triple]
    change edge 0 2 Finset.univ (by simp) (by simp) = edge 0 1 Finset.univ (by simp) (by simp) + edge 1 2 Finset.univ (by simp) (by simp) at closed
    rw [closed]
    simp only [value,encode,map_add,mul_add]
    abel
  obtain ⟨a0,a1,a2,h01,h02,h12⟩ := projective_primitives d (a 0 1) (a 0 2) (a 1 2) z
  let scalar : (i : Fin 3) → Sections {i} :=
    Fin.cases a0 (fun j => Fin.cases a1 (fun k => Fin.cases a2 (fun x => Fin.elim0 x) k) j)
  let p : Zero F U := fun i => ((e i).app _ le_rfl).symm (scalar i)
  have val (i : Fin 3) : value F d e i (Finset.mem_singleton_self i) (p i) = encode d i (by simp) (scalar i) := by
    unfold value p
    rw [AddEquiv.apply_symm_apply]
  refine ⟨p,?_⟩
  intro i j hij
  have H : encode d i (by simp) (a i j) =
      CycleQ2PencilMarkedSurfaceTwist.res (by simp) (encode d j (by simp) (scalar j)) -
      CycleQ2PencilMarkedSurfaceTwist.res (by simp) (encode d i (by simp) (scalar i)) := by
    let P (k l : Fin 3) := encode d k (by simp) (a k l) =
      CycleQ2PencilMarkedSurfaceTwist.res (by simp) (encode d l (by simp) (scalar l)) -
      CycleQ2PencilMarkedSurfaceTwist.res (by simp) (encode d k (by simp) (scalar k))
    exact three_cases P h01 h02 h12 i j hij
  rw [← val,← val,value_res,value_res] at H
  have he : pair i j = sr F (within j (by simp)) (p j) - sr F (within i (by simp)) (p i) := by
    apply value_injective F d e i (by simp)
    rw [value_sub, same i j _ _ (sr F _ (p j))]
    exact H
  have h := pair_eq i j
  apply res_eq_injective F h
  simpa only [pair,edge,edgeValue,map_sub,CycleQ2GeometricSheafLocalIso.res_comp] using he.symm

end CycleQ2PencilMarkedSurfaceTwistDescent

end

end

/-! Derived first cohomology of the actual marked hyperplane twists, constructed
from the native projective coordinate-ratio transition units. -/

section

set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedSurfaceLine
open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2PencilMarkedSurfaceTwistDescent CycleQ2PencilMarkedSurfaceTwist
  CycleQ2HodgeAtlasLine CycleQ2SurfaceSectionCoefficients CycleQ2CartierSurfaceGrading
  CycleQ2CartierProjectiveCover CycleQ2GeometricSurfaceCoordinates
  CycleQ2SeedTrace CycleQ2SeedProjectiveImageCocycle CycleQ2GeometricSurfaceDehomogenizedCharts
  CycleQ2SurfaceCoordinateSections
open CycleQ2GeometricSheafLocalIso (PatchIso AddSheaf)
local instance : HasExt.{1} (AddSheaf S) := HasExt.standard _

private theorem toPatch (i : Fin 3) : U i ≤ Patch i :=
  intersection_le_chart 57 1 i (Finset.mem_singleton_self i)

/-- The coefficients of a degree-d section in frame i are multiplied by
(x_j/x_i)^d when moving from frame j to frame i. -/
def twist (d : ℕ) : Transition U where
  unit i j V hi hj := (transitionUnit j i V (hj.trans (toPatch j)) (hi.trans (toPatch i))) ^ d
  self i V hi := by rw [transitionUnit_self, one_pow]
  compose i j k V hi hj hk := transitionUnit_power_cocycle d k j i V _ _ _
  restrict i j V W hi hj hW := by
    exact (map_pow _ _ d).trans (congrArg (· ^ d)
      (transitionUnit_restrict j i V W hW (hj.trans (toPatch j)) (hi.trans (toPatch i))))

abbrev lineSheaf (d : ℕ) : AddSheaf S := CycleQ2GeometricModuleLocalIso.addSheaf (line (twist d))

def frames (d : ℕ) (i : Fin 3) : PatchIso (lineSheaf d) sheaf (U i) where
  app V hi := (frame (twist d) i V hi).toAddEquiv
  naturality hWV hi a := (coordinate_restrict (twist d) i hi hWV a).symm

private theorem ratio (s : Finset (Fin 3)) (i j : Fin 3) (hi : i ∈ s) (hj : j ∈ s) :
    sectionCoefficient 57 1 s ⟨i,hi⟩ (transitionUnit j i (O s)
      ((within j hj).trans (toPatch j)) ((within i hi).trans (toPatch i)) : Γ(S,O s)) *
      algebraMap _ (Cone s) (coordinateElement 57 1 i) =
        algebraMap _ (Cone s) (coordinateElement 57 1 j) := by
  have wt : (X (chartIndex j).castSucc : WeightedPoly).IsWeightedHomogeneous weight 1 := by
    simpa only [weight_castSucc] using isWeightedHomogeneous_X ℂ weight (chartIndex j).castSucc
  change sectionCoefficient 57 1 s ⟨i,hi⟩ (coordinatePolynomialSection 57 1 (chartIndex i) (O s)
    (intersection_le_chart 57 1 i hi) (X (chartIndex j).castSucc)) * _ = _
  rw [coordinateElement_eq 57 1 j]
  simpa only [pow_one] using
    sectionCoefficient_homogeneous 57 1 ⟨i,hi⟩ i hi 1 (X (chartIndex j).castSucc) wt

/-- All nonnegative hyperplane twists on the marked surface have zero H¹. -/
theorem hOne (d : ℕ) : Subsingleton ((lineSheaf d).H' 1 ⊤) := by
  apply CycleQ2PencilMarkedSurfaceTwistDescent.hOne (lineSheaf d) d (frames d)
  intro s i j hi hj a
  let g := transitionUnit j i (O s) ((within j hj).trans (toPatch j)) ((within i hi).trans (toPatch i))
  let h := coordinate_transition (twist d) i j (O s) (within i hi) (within j hj) a
  let x := coordinate (twist d) j (O s) (within j hj) a
  change coordinate (twist d) i (O s) (within i hi) a = (g : Γ(S,O s)) ^ d * x at h
  change algebraMap _ (Cone s) ((coordinateElement 57 1 i)^d) *
      sectionCoefficient 57 1 s ⟨i,hi⟩ (coordinate (twist d) i (O s) (within i hi) a) =
    algebraMap _ (Cone s) ((coordinateElement 57 1 j)^d) * sectionCoefficient 57 1 s ⟨i,hi⟩ x
  rw [h,map_mul,map_pow,map_pow,map_pow,← mul_assoc,← mul_pow,mul_comm _ (sectionCoefficient _ _ _ _ (g : Γ(S,O s))),ratio s i j hi hj]

end CycleQ2PencilMarkedSurfaceLine

end

end

/-! Cohomology of the surface term and all translated curve terms in the
marked divisor sequence. -/

section

set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedDivisorCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  TopologicalSpace CycleQ2GeometricSheafLocalIso CycleQ2ProjectiveCurveSurface
  CycleQ2ProjectiveClosedImmersion CycleQ2ClosedEmbeddingCohomology CycleQ2ClosedEmbeddingSheafExact
  CycleQ2InjectiveCech CycleQ2PencilMarkedOrbitOverlap CycleQ2PencilMarkedSurfaceTwistDescent
local instance (X : Scheme.{0}) : HasExt.{1} (AddSheaf X) := HasExt.standard _

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

abbrev inclusion (σ : S ≅ S) : C₀ ⟶ S := curveToSurface 57 1 ≫ σ.hom
abbrev orbitTerm (σ : S ≅ S) : AddSheaf S := (CycleQ2ClosedEmbeddingSheafExact.push (inclusion σ).base).obj
  (CycleQ2PencilMarkedOrbitLine.F 5)

/-- Direct image of the degree-five twist on each actual translated closed curve. -/
theorem orbit_hOne (σ : S ≅ S) : Subsingleton ((orbitTerm σ).H' 1 ⊤) := by
  letI := curveToSurface_isClosedImmersion 57 1
  letI : IsClosedImmersion (inclusion σ) := inferInstanceAs (IsClosedImmersion (curveToSurface 57 1 ≫ σ.hom))
  letI := CycleQ2PencilMarkedOrbitLine.hOne 5 (by decide)
  exact (pushHEquiv (inclusion σ).base (inclusion σ).isClosedEmbedding
    (CycleQ2PencilMarkedOrbitLine.F 5) 1).symm.injective.subsingleton

abbrev terms (σ : Fin 3 → (S ≅ S)) : AddSheaf S := biproduct (fun i : Fin 3 => orbitTerm (σ i))

theorem terms_hOne (σ : Fin 3 → (S ≅ S)) : Subsingleton ((terms σ).H' 1 ⊤) := by
  let e := Ext.addEquivBiproduct (freeOpen (⊤ : S.Opens)) (biproduct.isBilimit (fun i => orbitTerm (σ i))) 1
  exact ⟨fun a b => e.injective (funext fun i => (orbit_hOne (σ i)).elim _ _)⟩

/-- For a divisor sequence with these outer sheaves, exactness forces
first cohomology of its middle sheaf to vanish. -/
theorem middle_hOne (σ : Fin 3 → (S ≅ S)) (D : ShortComplex (AddSheaf S)) (hd : D.ShortExact)
    (l : D.X₁ ≅ CycleQ2PencilMarkedSurfaceLine.lineSheaf 7) (r : D.X₃ ≅ terms σ) :
    Subsingleton (D.X₂.H' 1 ⊤) := by
  let A := freeOpen (⊤ : S.Opens)
  have left : Subsingleton (Ext A D.X₁ 1) := ⟨fun a b =>
    ((extFunctorObj A 1).mapIso l).addCommGroupIsoToAddEquiv.injective ((CycleQ2PencilMarkedSurfaceLine.hOne 7).elim _ _)⟩
  have right : Subsingleton (Ext A D.X₃ 1) := ⟨fun a b =>
    ((extFunctorObj A 1).mapIso r).addCommGroupIsoToAddEquiv.injective ((terms_hOne σ).elim _ _)⟩
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨y,e⟩ := Ext.covariant_sequence_exact₂ A hd x
    (right.elim (x.comp (Ext.mk₀ D.g) (add_zero 1)) 0)
  rw [← e,left.elim y 0,Ext.zero_comp]

end CycleQ2PencilMarkedDivisorCohomology

end

end

/-! The orbit divisor sequence glued from all three marked surface charts.
The presheaves below are extended by zero outside a basis before sheafification.
All maps on the basis are the coordinate restriction maps of the actual ideals. -/

section

set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitDivisorSequence
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2SeedProjectiveImageCocycle CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitPoleRestriction CycleQ2PencilMarkedOrbitOverlapNormal
open Classical in
abbrev SmallOpen (V : Surface.Opens) := ∃ i, V ≤ Patch i
def chooseChart (V : Surface.Opens) (h : SmallOpen V) : Chart := ⟨V,h.choose,h.choose_spec⟩

structure ChartGroups where
  group : Chart → AddCommGrpCat.{0}
  restrict : ∀ {A B : Chart}, B.V ≤ A.V → group A →+ group B
  self : ∀ (A : Chart) (x : group A), restrict (A := A) (B := A) le_rfl x = x
  comp : ∀ {A B C : Chart} (h : B.V ≤ A.V) (k : C.V ≤ B.V) (x : group A),
    restrict k (restrict h x) = restrict (k.trans h) x

variable (G : ChartGroups)
abbrev Witness (V : Surface.Opens) := PLift (SmallOpen V)
abbrev localFamily (V : Surface.Opens) := ∀ b : Witness V, G.group (chooseChart V b.down)

open Classical in
def familyRes {V W : Surface.Opens} (h : W ≤ V) : localFamily G V →+ localFamily G W where
  toFun s b := if a : SmallOpen V then G.restrict (A := chooseChart V a) (B := chooseChart W b.down) h (s ⟨a⟩) else 0
  map_zero' := by funext b; split <;> simp
  map_add' x y := by
    funext b
    by_cases a : SmallOpen V <;> simp [a, Pi.add_apply]

open Classical in
def presheaf (G : ChartGroups) : Surface.Opensᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj V := AddCommGrpCat.of (localFamily G V.unop)
  map {V W} f := AddCommGrpCat.ofHom (familyRes G f.unop.le)
  map_id V := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    funext b
    exact (dite_eq_left b.down).trans (G.self (chooseChart V.unop b.down) (x b))
  map_comp {V W T} f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    funext c
    change familyRes G _ s c = familyRes G g.unop.le (familyRes G f.unop.le s) c
    by_cases a : SmallOpen V.unop
    · have b : SmallOpen W.unop := ⟨a.choose,f.unop.le.trans a.choose_spec⟩
      simp only [familyRes,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_left a,dite_eq_left b, G.comp]
    · by_cases b : SmallOpen W.unop
      · simp only [familyRes,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_right a,dite_eq_left b,map_zero]
      · simp only [familyRes,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_right a,dite_eq_right b]

def chartMap {G H : ChartGroups} (f : ∀ A, G.group A →+ H.group A)
    (hf : ∀ {A B : Chart} (h : B.V ≤ A.V) (s : G.group A), H.restrict h (f A s) = f B (G.restrict h s)) :
    presheaf G ⟶ presheaf H where
  app V := AddCommGrpCat.ofHom (AddMonoidHom.pi (fun b => (f (chooseChart V.unop b.down)).comp (Pi.evalAddMonoidHom _ b)))
  naturality {V W} g := by
    classical
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    funext b
    change f _ (familyRes G g.unop.le s b) = familyRes H g.unop.le (fun t => f _ (s t)) b
    by_cases a : SmallOpen V.unop
    · simp only [familyRes, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dite_eq_left a]
      exact (hf _ _).symm
    · simp [familyRes, a]

def scalars (d : ℕ) : ChartGroups :=
  ⟨fun A => AddCommGrpCat.of (scalar A), fun h => scalarRes d h, fun _ x => scalarRes_self d x, scalarRes_comp d⟩
def poleGroups (d : ℕ) : ChartGroups :=
  ⟨fun A => AddCommGrpCat.of (poles A), fun h => poleRes d h, fun _ x => poleRes_self d x, poleRes_comp d⟩
def normalGroups (d : ℕ) : ChartGroups :=
  ⟨fun A => AddCommGrpCat.of (normals A), fun h => normalRes d h, fun _ x => normalRes_self d x, normalRes_comp d⟩

def inclusion (d : ℕ) : presheaf (scalars d) ⟶ presheaf (poleGroups d) :=
  chartMap (fun A => (inc A).toAddMonoidHom) (fun h r => inc_natural d h r)
def reduction (d : ℕ) : presheaf (poleGroups d) ⟶ presheaf (normalGroups d) :=
  chartMap (fun A => (red A).toAddMonoidHom) (fun h s => red_natural d h s)

def raw (d : ℕ) : ShortComplex (Surface.Opensᵒᵖ ⥤ AddCommGrpCat.{0}) :=
  ShortComplex.mk (inclusion d) (reduction d) (by
    ext V x
    funext b
    let A := chooseChart V.unop b.down
    change red A (inc A (x b)) = 0
    exact LinearMap.mem_ker.mp ((red_kernel A).ge (LinearMap.mem_range_self (inc A) (x b))))

theorem raw_shortExact (d : ℕ) : (raw d).ShortExact := by
  refine {exact := ?_, mono_f := ?_, epi_g := ?_}
  · apply (ShortComplex.exact_iff_isZero_homology _).mpr
    apply Functor.isZero
    intro V
    let E := (evaluation Surface.Opensᵒᵖ AddCommGrpCat.{0}).obj V
    apply ((raw d).mapHomologyIso E).isZero_iff.mp
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    apply (ShortComplex.ab_exact_iff _).mpr
    intro x hx
    have H (b : Witness V.unop) : ∃ r : scalar (chooseChart V.unop b.down), inc _ r = x b :=
      (red_kernel _).le (LinearMap.mem_ker.mpr (congrFun hx b))
    exact ⟨fun b => (H b).choose,funext fun b => (H b).choose_spec⟩
  · apply (NatTrans.mono_iff_mono_app _).mpr
    intro V
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro x y h
    exact funext fun b => inc_injective (chooseChart V.unop b.down) (congrFun h b)
  · apply (NatTrans.epi_iff_epi_app _).mpr
    intro V
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro n
    exact ⟨fun b => (red_surjective (chooseChart V.unop b.down) (n b)).choose,
      funext fun b => (red_surjective (chooseChart V.unop b.down) (n b)).choose_spec⟩

abbrev sheafify := presheafToSheaf (Opens.grothendieckTopology Surface) AddCommGrpCat.{0}
def sequence (d : ℕ) := (raw d).map sheafify

/-- The degree-seven sequence is globally short exact on the marked surface. -/
theorem shortExact (d : ℕ) : (sequence d).ShortExact :=
  (raw_shortExact d).map_of_exact sheafify

end CycleQ2PencilMarkedOrbitDivisorSequence

end

end
