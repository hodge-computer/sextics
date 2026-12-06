import Proposal.GeometricSeedOrbitDivisor
import Proposal.GeometricSeedProjectiveImageCocycle
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The quotient of the original orbit ideal splits into the three translated
curve quotients on each projective chart, and after every change of rings. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CycleQ2PencilMarkedOrbitChartQuotient
open AlgebraicGeometry Function CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2SeedOrbitDivisor CycleQ2SeedLinkageComponents CycleQ2SeedLinkageOrbitCover
  CycleQ2LinkageComponentDecomposition CycleQ2LinkageComponentAlgebra
  CycleQ2SegreTangentLocal CycleQ2SeedCechLocalizedBasis CycleQ2CurveRestriction

abbrev root := rootValues complexRoot
abbrev component (i j : Fin 3) := originalCurveTranslateIdeal i (root j)

private theorem cone_coprime (i j k : Fin 3) (hne : j ≠ k) :
    localComponent .left (57:ℂ) Complex.I {i} (root j) ⊔
      localComponent .left (57:ℂ) Complex.I {i} (root k) = ⊤ := by
  let f := localScalar (57:ℂ) Complex.I {i}
  let g := algebraMap (SeedRing (57:ℂ) Complex.I) (ConeRing i)
  have hI : Complex.I ≠ 1 := fun h => by have e := congrArg Complex.im h; norm_num at e
  have cov := local_orbit_vertex_cover .left (57:ℂ) Complex.I (by norm_num) Complex.I_ne_zero hI {i}
    (Finset.singleton_nonempty i)
  rw [localLinkageIdeal_eq_generic] at cov
  have eq (j : Fin 3) : (f (root j))^3 = 1 := by
    rw [← map_pow,rootValues_cube complexRoot complexRoot_quadratic,map_one]
  have hu := complexRoot_units j k hne
  apply components_sup_top _ _ _ _ _ _ (eq j) (eq k)
  · simpa only [map_sub] using hu.1.map f
  · simpa only [map_sub,map_pow] using hu.2.map f
  · exact cov

theorem coprime (i : Fin 3) : Pairwise (IsCoprime on component i) := by
  intro j k h
  apply Ideal.isCoprime_iff_sup_eq.mpr
  rw [component,component,originalCurveTranslateIdeal_eq_component i _ (rootValues_cube _ complexRoot_quadratic _),
    originalCurveTranslateIdeal_eq_component i _ (rootValues_cube _ complexRoot_quadratic _)]
  simpa only [affineComponentIdeal,Ideal.map_sup,Ideal.map_top] using
    congrArg (Ideal.map (coneToChart i)) (cone_coprime i j k h)

variable {T : Type} [CommRing T] (i : Fin 3) (f : AffineRing i →+* T)
abbrev piece (j : Fin 3) := (component i j).map f

theorem pieces_coprime : Pairwise (IsCoprime on piece i f) := by
  intro j k h
  apply Ideal.isCoprime_iff_sup_eq.mpr
  simpa only [piece,Ideal.map_sup,Ideal.map_top] using
    congrArg (Ideal.map f) (Ideal.isCoprime_iff_sup_eq.mp (coprime i h))

theorem orbit_eq_intersection : (OrbitIdeal i).map f = ⨅ j, piece i f j := by
  have hp : (OrbitIdeal i).map f = ∏ j, piece i f j := by
    rw [orbitIdeal_eq_originalCurveTranslate_product,Ideal.map_mul,Ideal.map_mul,Fin.prod_univ_three]
    rfl
  rw [hp]
  simpa only [Finset.mem_univ,true_implies,iInf_pos] using
    (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s:=Finset.univ) (J:=piece i f) (fun _ _ _ _ h => pieces_coprime i f h))

/-- The map on each component is the original quotient of the same function. -/
def split : (T ⧸ (OrbitIdeal i).map f) ≃+* (∀ j, T ⧸ piece i f j) :=
  (Ideal.quotEquivOfEq (orbit_eq_intersection i f)).trans
    (Ideal.quotientInfRingEquivPiQuotient (piece i f) (pieces_coprime i f))

@[simp] theorem split_mk (r : T) (j : Fin 3) :
    split i f (Ideal.Quotient.mk _ r) j = Ideal.Quotient.mk _ r := by
  simp only [split,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,Ideal.quotientInfRingEquivPiQuotient_mk_apply]

def changeRings {U : Type} [CommRing U] (g : T →+* U) (J : Ideal (AffineRing i)) :
    (T ⧸ J.map f) →+* (U ⧸ J.map (g.comp f)) :=
  Ideal.quotientMap _ g (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_map]))

/-- Component projections commute with restriction, including restrictions
from a projective chart to a smaller common open. -/
theorem split_natural {U : Type} [CommRing U] (g : T →+* U) (s : T ⧸ (OrbitIdeal i).map f) (j : Fin 3) :
    split i (g.comp f) (changeRings i f g (OrbitIdeal i) s) j =
      changeRings i f g (component i j) (split i f s j) := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective s
  simp only [changeRings,Ideal.quotientMap_mk,split_mk]

abbrev sections (V : Surface.Opens) (hi : V ≤ Patch i) := split i (chartSectionMap i V hi)

end CycleQ2PencilMarkedOrbitChartQuotient
#print axioms CycleQ2PencilMarkedOrbitChartQuotient.sections
