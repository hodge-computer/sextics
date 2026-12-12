import Proposal.GeometricLiteralThreefoldMixedLiftChange
import Proposal.GeometricThreefoldMixedWedge
import Proposal.GeometricLiteralThreefoldMixedRestriction
import Proposal.GeometricThreefoldMixedNormalIndependence
import Proposal.GeometricThreefoldMixedTimeVelocity

/-!
# The normalized threefold edge and its vertex corrections

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The evaluated native edge with its source and target vertex corrections

After contraction with a velocity along the actual threefold overlap,
the native edge differs from the adapted edge by the one-forms on
the two original vertices in their own projective coordinates.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldMixedEdgeGauge

open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldLiftDifference CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldTriangleLifts CycleQ2LiteralThreefoldTestEdges
  CycleQ2LiteralThreefoldMixedLiftChange CycleQ2LiteralThreefoldSurfaceNormal
  CycleQ2ThreefoldMixedCurveForm

variable {C : Type} [CommRing C] [Algebra ℂ C]
  (i : Fin 4) (k : Fin 3) [Algebra (FixedOverlap i k) C] [IsScalarTower ℂ (FixedOverlap i k) C]

private abbrev ρ : FixedOverlap i k →ₐ[ℂ] C := IsScalarTower.toAlgHom ℂ _ _

private theorem vertex_cocycle {U : Type} [CommRing U] [Algebra ℂ U] [Algebra U C] [IsScalarTower ℂ U C]
    {j : Fin 4} (f : T j →ₐ[ℂ] U) (x y z : Lift j C) (hx : LiesOver x ((IsScalarTower.toAlgHom ℂ U C).comp f))
    (hy : LiesOver y ((IsScalarTower.toAlgHom ℂ U C).comp f))
    (hz : LiesOver z ((IsScalarTower.toAlgHom ℂ U C).comp f)) (ν : Derivation ℂ U C) :
    vertexMixed f x z hx hz ν = vertexMixed f x y hx hy ν + vertexMixed f y z hy hz ν := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ (T j) U := IsScalarTower.of_algHom f
  let := ((IsScalarTower.toAlgHom ℂ U C).comp f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (T j) C := IsScalarTower.of_algHom ((IsScalarTower.toAlgHom ℂ U C).comp f)
  let : IsScalarTower (T j) U C := IsScalarTower.of_algebraMap_eq' rfl
  change mixed (tangent x z hx hz) _ _ = mixed (tangent x y hx hy) _ _ + mixed (tangent y z hy hz) _ _
  rw [tangent_cocycle x y z, CycleQ2ThreefoldMixedWedge.mixed_add_left]

theorem nativeEdge_mixed_change_of_lifts
    (z : Lift i C) (z' w : Lift (i.succAbove k) C) (hn : Normalizes z z')
    (hz : LiesOver z ((ρ i k).comp (sourceMap i k))) (hz' : LiesOver z' ((ρ i k).comp (fixedTargetMap i k)))
    (hw : LiesOver w ((ρ i k).comp (fixedTargetMap i k))) (ν : Derivation ℂ (FixedOverlap i k) C) :
    let a := sourceMap i k
    let b := fixedTargetMap i k
    contractRestrict ν (nativeEdge i k) +
      vertexMixed b (canonical _ ((ρ i k).comp b)) w (canonical_liesOver _ _) hw ν =
      vertexMixed a (canonical i ((ρ i k).comp a)) z (canonical_liesOver _ _) hz ν +
        vertexMixed b z' w hz' hw ν := by
  dsimp only
  rw [nativeEdge_vertexMixed]
  rw [← vertex_cocycle, vertex_cocycle _ _ z' w]
  rw [vertexMixed_normalizes i k (canonical_liesOver _ _) hz (normalizedLift_fst i k (ρ i k)) hz'
    (normalizedLift_normalizes i k (ρ i k)) hn ν]

end CycleQ2LiteralThreefoldMixedEdgeGauge
end

/-!
## The overlap and curve presentations of a vertex form

A vertex on the fixed overlap and the same vertex on the curve give
the same ordinary one-form when their ambient velocity agrees on
functions. This identifies both coefficient presentations explicitly.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldMixedVertexBinding

open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldLiftDifference CycleQ2LiteralThreefoldMixedLiftChange
  CycleQ2LiteralThreefoldMixedRestriction CycleQ2LiteralThreefoldSurfaceNormal CycleQ2ThreefoldMixedCurveForm

variable {C U : Type} [CommRing C] [Algebra ℂ C] [CommRing U] [Algebra ℂ U]
  [Algebra U C] [IsScalarTower ℂ U C]

theorem vertexMixed_eq_vertexForm {i : Fin 4} (a : T i →ₐ[ℂ] U) (b : T i →ₐ[ℂ] C)
    (h : (IsScalarTower.toAlgHom ℂ U C).comp a = b) (x y : Lift i C)
    (hx : LiesOver x ((IsScalarTower.toAlgHom ℂ U C).comp a)) (hy : LiesOver y ((IsScalarTower.toAlgHom ℂ U C).comp a))
    (hx' : LiesOver x b) (hy' : LiesOver y b) (ν : Derivation ℂ U C) :
    letI := b.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom b
    ∀ v : Derivation ℂ (T i) C, (∀ r, ν (a r) = v r) →
      vertexMixed a x y hx hy ν = vertexForm b x y hx' hy' v := by
  subst b
  let := a.toRingHom.toAlgebra
  let : IsScalarTower ℂ (T i) U := IsScalarTower.of_algHom a
  let b := (IsScalarTower.toAlgHom ℂ U C).comp a
  let := b.toRingHom.toAlgebra
  let : IsScalarTower ℂ (T i) C := IsScalarTower.of_algHom b
  let : IsScalarTower (T i) U C := IsScalarTower.of_algebraMap_eq' rfl
  intro v hv
  have e : ν.compAlgebraMap (T i) = v := Derivation.ext hv
  exact congrArg (fun w => mixed (tangent x y hx hy) w (orientedVolume i)) e

/-- The two presentations may use time velocities differing by a tangent
of the smooth curve. The vertex one-form is still unchanged. -/
theorem vertexMixed_eq_mod_curve_tangent {i : Fin 4}
    [Module.Projective C (KaehlerDifferential ℂ C)]
    [Subsingleton (CycleQ2ThreefoldContractionAlongMap.Forms C 2)]
    (a : T i →ₐ[ℂ] U) (b : T i →ₐ[ℂ] C) (h : (IsScalarTower.toAlgHom ℂ U C).comp a = b)
    (x y : Lift i C) (hx : LiesOver x ((IsScalarTower.toAlgHom ℂ U C).comp a))
    (hy : LiesOver y ((IsScalarTower.toAlgHom ℂ U C).comp a))
    (hx' : LiesOver x b) (hy' : LiesOver y b) (ν : Derivation ℂ U C) (τ : Derivation ℂ C C) :
    letI := b.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom b
    ∀ v : Derivation ℂ (T i) C, (∀ r, ν (a r) - v r = τ (b r)) →
      vertexMixed a x y hx hy ν = vertexForm b x y hx' hy' v := by
  subst b
  let := a.toRingHom.toAlgebra
  let : IsScalarTower ℂ (T i) U := IsScalarTower.of_algHom a
  let b := (IsScalarTower.toAlgHom ℂ U C).comp a
  let := b.toRingHom.toAlgebra
  let : IsScalarTower ℂ (T i) C := IsScalarTower.of_algHom b
  let : IsScalarTower (T i) U C := IsScalarTower.of_algebraMap_eq' rfl
  intro v hv
  apply CycleQ2ThreefoldMixedNormalIndependence.mixed_eq_of_tangent _ _ _ τ
  exact Derivation.ext hv

/-- Reindexing a projective chart or replacing either explicitly identified
lift preserves the same curve one-form. -/
theorem vertexForm_reindex {i j : Fin 4} (h : i = j) (f : T i →ₐ[ℂ] C) (g : T j →ₐ[ℂ] C)
    (he : ∀ p : MvPolynomial (Option (Fin 3)) ℂ, f (q i p) = g (q j p))
    (x y : Lift i C) (x' y' : Lift j C) (hx : LiesOver x f) (hy : LiesOver y f)
    (hx' : LiesOver x' g) (hy' : LiesOver y' g) (ex : x.x = x'.x) (ey : y.x = y'.x) :
    letI := f.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    letI := g.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom g
    ∀ (v : Derivation ℂ (T i) C) (w : Derivation ℂ (T j) C),
      (∀ p : MvPolynomial (Option (Fin 3)) ℂ, v (q i p) = w (q j p)) →
      vertexForm f x y hx hy v = vertexForm g x' y' hx' hy' w := by
  subst j
  have eg : f = g := by
    apply AlgHom.ext
    intro r
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact he p
  subst g
  obtain rfl := CycleQ2LiteralThreefoldLiftTransition.lift_ext ex
  obtain rfl := CycleQ2LiteralThreefoldLiftTransition.lift_ext ey
  let := f.toRingHom.toAlgebra
  let := IsScalarTower.of_algHom f
  intro v w hw
  apply congrArg
  apply Derivation.ext
  intro r
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact hw p

end CycleQ2LiteralThreefoldMixedVertexBinding
end

/-!
## A fixed-overlap test edge with two independently normalized chart velocities

An ambient overlap function is evaluated on the first-order section ring.
The velocity in each chart may be chosen separately, provided both take the
same value on the generator of the closed fibre. This gives the actual two
vertex corrections and the adapted edge in their respective coordinates.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldNormalizedEdge

open MvPolynomial CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldLiftDifference CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldTriangleLifts
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldMixedLiftChange CycleQ2LiteralThreefoldMixedEdgeGauge
  CycleQ2LiteralThreefoldMixedRestriction CycleQ2LiteralThreefoldMixedVertexBinding CycleQ2ThreefoldMixedCurveForm
  CycleQ2LiteralThreefoldSurfaceNormal CycleQ2LiteralThreefoldTangentOverlap
  CycleQ2ThreefoldContractionAlongMap CycleQ2ThreefoldMixedTimeVelocity

variable {B C : Type} [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C] [Algebra B C]
  [IsScalarTower ℂ B C] [Module.Projective C (KaehlerDifferential ℂ C)] [Subsingleton (Forms C 2)]

section Velocity
variable {U : Type} [CommRing U] [Algebra ℂ U] [Algebra U B] [IsScalarTower ℂ U B]
  [Algebra U C] [IsScalarTower ℂ U C] [IsScalarTower U B C]
  {i : Fin 4} (a : T i →ₐ[ℂ] U) (x y : Lift i C)
  (hx : LiesOver x ((IsScalarTower.toAlgHom ℂ U C).comp a))
  (hy : LiesOver y ((IsScalarTower.toAlgHom ℂ U C).comp a))

theorem vertex_same_speed (e : B) (surj : Function.Surjective (algebraMap B C))
    (ker : RingHom.ker (algebraMap B C) = Ideal.span {e})
    (v w : Derivation ℂ B C) (h : v e = w e) :
    vertexMixed a x y hx hy (v.compAlgebraMap U) = vertexMixed a x y hx hy (w.compAlgebraMap U) := by
  let f := (IsScalarTower.toAlgHom ℂ U C).comp a
  let g := (IsScalarTower.toAlgHom ℂ U B).comp a
  let := a.toRingHom.toAlgebra
  let := IsScalarTower.of_algHom a
  let := f.toRingHom.toAlgebra
  let := IsScalarTower.of_algHom f
  let := g.toRingHom.toAlgebra
  let := IsScalarTower.of_algHom g
  let : IsScalarTower (T i) B C := IsScalarTower.of_algebraMap_eq fun r => by
    exact IsScalarTower.algebraMap_apply U B C (a r)
  exact mixed_eq_of_speed e surj ker (tangent x y hx hy) v w h (orientedVolume i)
end Velocity

variable (i j : Fin 4) (k : Fin 3) (d : FixedOverlap i k →ₐ[ℂ] B)
  (f : T i →ₐ[ℂ] C) (g : T j →ₐ[ℂ] C)

private abbrev reduced := (IsScalarTower.toAlgHom ℂ B C).comp d

/-- The three correction terms are computed in their native chart. The
source and target velocities can come from different first-order charts. -/
theorem corrected (hij : i.succAbove k = j)
    (hf : (reduced (C := C) i k d).comp (sourceMap i k) = f)
    (hg : ∀ p : MvPolynomial (Option (Fin 3)) ℂ,
      reduced (C := C) i k d (fixedTargetMap i k (q (i.succAbove k) p)) = g (q j p))
    (x : Lift i C) (x' y : Lift j C) (hn : Normalizes x x')
    (hx : LiesOver x f) (hx' : LiesOver x' g) (hy : LiesOver y g)
    (e : B) (surj : Function.Surjective (algebraMap B C)) (ker : RingHom.ker (algebraMap B C) = Ideal.span {e})
    (v w : Derivation ℂ B C) (speed : v e = w e) :
    letI := d.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom d
    letI := (reduced (C := C) i k d).toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom (reduced (C := C) i k d)
    letI : IsScalarTower (FixedOverlap i k) B C := IsScalarTower.of_algebraMap_eq' rfl
    letI := f.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    letI := g.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom g
    ∀ (ν : Derivation ℂ (T i) C) (μ : Derivation ℂ (T j) C),
      (∀ r, v (d (sourceMap i k r)) = ν r) →
      (∀ p : MvPolynomial (Option (Fin 3)) ℂ,
        w (d (fixedTargetMap i k (q (i.succAbove k) p))) = μ (q j p)) →
      contractRestrict (v.compAlgebraMap (FixedOverlap i k)) (nativeEdge i k) +
        vertexForm g (canonical j g) y (canonical_liesOver j g) hy μ =
      vertexForm f (canonical i f) x (canonical_liesOver i f) hx ν +
        vertexForm g x' y hx' hy μ := by
  subst j
  have htarget : (reduced (C := C) i k d).comp (fixedTargetMap i k) = g := by
    apply AlgHom.ext
    intro r
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact hg p
  subst g
  subst f
  let := d.toRingHom.toAlgebra
  let := IsScalarTower.of_algHom d
  let := (reduced (C := C) i k d).toRingHom.toAlgebra
  let := IsScalarTower.of_algHom (reduced (C := C) i k d)
  let : IsScalarTower (FixedOverlap i k) B C := IsScalarTower.of_algebraMap_eq' rfl
  intro ν μ hν hμ
  have hw (r : T (i.succAbove k)) : w (d (fixedTargetMap i k r)) = μ r := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact hμ p
  let a := sourceMap i k
  let b := fixedTargetMap i k
  have target (z : Lift (i.succAbove k) C) (hz : LiesOver z ((reduced (C := C) i k d).comp b)) :
      vertexMixed b z y hz hy (v.compAlgebraMap (FixedOverlap i k)) =
        vertexForm ((reduced (C := C) i k d).comp b) z y hz hy μ :=
    (vertex_same_speed b z y hz hy e surj ker v w speed).trans
      (vertexMixed_eq_vertexForm b _ rfl z y hz hy hz hy (w.compAlgebraMap (FixedOverlap i k)) μ hw)
  have src := vertexMixed_eq_vertexForm a _ rfl (canonical i ((reduced (C := C) i k d).comp a)) x
    (canonical_liesOver _ _) hx (canonical_liesOver _ _) hx (v.compAlgebraMap (FixedOverlap i k)) ν hν
  exact ((congrArg (contractRestrict (v.compAlgebraMap (FixedOverlap i k)) (nativeEdge i k) + ·)
    (target _ (canonical_liesOver _ _))).symm.trans
    (nativeEdge_mixed_change_of_lifts i k x x' y hn hx hx' hy (v.compAlgebraMap (FixedOverlap i k)))).trans
      (congrArg₂ (· + ·) src (target x' hx'))

end CycleQ2LiteralThreefoldNormalizedEdge
end
