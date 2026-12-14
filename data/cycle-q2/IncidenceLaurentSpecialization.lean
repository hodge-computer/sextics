import HodgeComputer.Constructions.CechDeRham.CurveTrace
import HodgeComputer.Constructions.CechDeRham.RegularImmersionClass
import Proposal.IncidenceMarkedFiber
import Proposal.IncidenceFinitePencil
import HodgeComputer.Constructions.CechDeRham.CurveTraceRefinement
import Proposal.GeometricGenericTimeColumn
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Descent of the relative trace with its time scalars

An overlap residue linear in functions of time gives a linear map on
coherent cohomology over the time ring. This keeps the same coefficient
ring for differential forms and the same two-open lifts as for the generic
fiber trace.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedTimeCohomology (timeScalar timeComplex forgetTime)

variable {K B : Type} [CommRing K] [CommRing B]
  {X : Scheme} {s : X ⟶ Spec (CommRingCat.of K)} (p : X ⟶ Spec (CommRingCat.of B))
  {U₀ Uinf : X.Opens} {m : ℕ} {W V : Fin m → X.Opens}
  {n q : ℕ}

private def times (b : B) (z : cechObj s W n q) : cechObj s W n q :=
  fun α => timeScalar s p (opensInter W α) b • z α

private theorem times_restrict (h : ∀ i, V i ≤ W i) (b : B) (z : cechObj s W n q) :
    cechRes s h n q (times p b z) = times p b (cechRes s h n q z) := by
  funext α
  let e := opensInter_mono h α
  change deRhamMap (secRes s e) n (timeScalar s p _ b • z α) =
    timeScalar s p _ b • deRhamMap (secRes s e) n (z α)
  rw [deRhamMap_smul, show (secRes s e) (timeScalar s p _ b) = timeScalar s p _ b
    from (secRes p e).commutes b]

private theorem times_diff (b : B) (z : cechObj s W n 0) :
    cechDiff s W n 0 (times p b z) = times p b (cechDiff s W n 0 z) :=
  ((timeComplex s p W n).d 0).map_smul b z

private theorem times_aug {U : X.Opens} (h : ∀ i, W i ≤ U) (b : B) (z : deRhamSec s U n) :
    cechAug s W U h n (timeScalar s p U b • z) = times p b (cechAug s W U h n z) := by
  funext α
  let e := opensInter_le_of_le h α
  change deRhamMap (secRes s e) n (timeScalar s p _ b • z) = timeScalar s p _ b • deRhamMap (secRes s e) n z
  rw [deRhamMap_smul, show (secRes s e) (timeScalar s p _ b) = timeScalar s p _ b
    from (secRes p e).commutes b]

private def times_lift {z : cechObj s W n 1} (b : B) (l : TwoOpenLift s U₀ Uinf W n z) :
    TwoOpenLift s U₀ Uinf W n (times p b z) where
  b₀ := times p b l.b₀
  binf := times p b l.binf
  θ₀inf := timeScalar s p _ b • l.θ₀inf
  hb₀ := by rw [times_diff, l.hb₀, times_restrict]
  hbinf := by rw [times_diff, l.hbinf, times_restrict]
  hθ := by
    rw [times_aug, l.hθ, times_restrict, times_restrict]
    funext α
    exact smul_sub _ _ _

variable [X.IsSeparated] {T : Type} [AddCommGroup T] [Module K T] [Module B T]
  (R : TwoOpenResidue s U₀ Uinf n T)
  (hr : ∀ (b : B) (θ : deRhamSec s (U₀ ⊓ Uinf) n), R.residue (timeScalar s p (U₀ ⊓ Uinf) b • θ) = b • R.residue θ)
  (h₀ : IsAffineOpen U₀) (hinf : IsAffineOpen Uinf) (A : FinAffineCover X)

include hr in
/-- The two-open trace on the coherent row with scalars on the time chart. -/
def timeTrace : (timeComplex s p A.open_ n).H 1 →ₗ[B] T where
  toFun := fun x => R.mapH h₀ hinf A (forgetTime s p A.open_ n x)
  map_add' := fun x y => by rw [map_add, map_add]
  map_smul' := by
    intro b x
    refine Submodule.Quotient.induction_on _ x ?_
    intro z
    obtain ⟨l⟩ := exists_twoOpen_overlap_form s h₀ hinf A.open_ A.isAffine A.covers n z.val z.property
    have h : cechDiff s A.open_ n 1 (times p b z.val) = 0 :=
      (show (timeComplex s p A.open_ n).cycles 1 from b • z).property
    exact (R.mapH_mkH h₀ hinf A _ h (times_lift p b l)).trans
      ((hr b l.θ₀inf).trans (congrArg (fun y : T => b • y) (R.mapH_mkH h₀ hinf A _ z.property l).symm))

theorem timeTrace_mkH (z : cechObj s A.open_ n 1) (hz : cechDiff s A.open_ n 1 z = 0)
    (l : TwoOpenLift s U₀ Uinf A.open_ n z) :
    timeTrace p R hr h₀ hinf A ((timeComplex s p A.open_ n).mkH 1 z hz) = R.residue l.θ₀inf :=
  R.mapH_mkH h₀ hinf A z hz l

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.timeTrace_mkH

/-!
## The time-linear differential trace for an integral pencil

On the Laurent overlap the finite field trace is linear over the rational
functions. Pulling out a time scalar there and taking the Laurent coefficient
gives linearity in regular functions on the time base.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeComputer.CechDeRham HodgeComputer.CechDeRham.IntegralTrace
open HodgeComputer.CechDeRham.IntegralTrace.LaurentRational
open scoped LaurentPolynomial Polynomial TensorProduct
universe u

section Residue

variable {K D : Type u} [Field K] [CharZero K] [CommRing D] [IsDomain D]
  [UniqueFactorizationMonoid D] (L M : Type u) [Field L] [Field M]
  [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
  [Algebra K M] [Algebra (RatFunc L) M] [IsScalarTower K (RatFunc L) M]
  [FiniteDimensional (RatFunc L) M]
  (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
  (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
  [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [Algebra.IsIntegral D[T;T⁻¹] B]
  (hB : ∀ x : D[T;T⁻¹], algebraMap B M (algebraMap D[T;T⁻¹] B x) =
    algebraMap (RatFunc L) M (laurentMap D L x))

theorem laurent_smul (d : D) (θ : deRhamModule K B 2) :
    LaurentRational.residue L M bD B hB (algebraMap D[T;T⁻¹] B (algebraMap D D[T;T⁻¹] d) • θ) =
      d • LaurentRational.residue L M bD B hB θ := by
  let := polyAlgebra D L
  let := laurentAlgebra D L
  let := polyExtension D L M
  let := laurentExtension D L M
  have := polyTower K D L
  have := laurentTower K D L
  have := polyLaurentTower D L
  have := polyFraction D L
  have := laurentFraction D L
  have := polyExtensionTower K D L M
  have := laurentExtensionTower K D L M
  have := polyLaurentExtensionTower D L M
  have := polyFieldTower D L M
  have := laurentFieldTower D L M
  have : IsScalarTower D[T;T⁻¹] B M := IsScalarTower.of_algebraMap_eq fun x => (hB x).symm
  have : CharZero (RatFunc L) := charZero_of_injective_algebraMap (algebraMap K (RatFunc L)).injective
  have : Algebra.IsSeparable (RatFunc L) M := inferInstance
  let c := algebraMap D D[T;T⁻¹] d
  obtain ⟨η, hη⟩ := trace_twoForm_regular_laurent (F := RatFunc L) (M := M) bD B θ
  have h : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] (RatFunc L)) 2 (c • η) =
      finiteDiffTraceK K (RatFunc L) M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2
        (algebraMap D[T;T⁻¹] B c • θ)) := by
    rw [deRhamMap_smul, hη, deRhamMap_smul]
    change laurentMap D L c • _ = finiteDiffTrace K (RatFunc L) M 2
      (algebraMap B M (algebraMap D[T;T⁻¹] B c) • _)
    rw [hB, algebraMap_smul, map_smul]
  change laurentTraceRes (F := RatFunc L) (M := M) bD B (algebraMap D[T;T⁻¹] B c • θ) =
    d • laurentTraceRes (F := RatFunc L) (M := M) bD B θ
  rw [laurentTraceRes_spec bD B _ _ h, laurentTraceRes_spec bD B _ _ hη]
  unfold c
  rw [algebraMap_smul, map_smul]

/-- On the pullback of a two-form from the line the trace contributes the
degree of the chosen finite field extension. -/
theorem laurent_base (θ : deRhamModule K D[T;T⁻¹] 2) :
    LaurentRational.residue L M bD B hB (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] B) 2 θ) =
      Module.finrank (RatFunc L) M • laurentRes bD θ := by
  let := polyAlgebra D L
  let := laurentAlgebra D L
  let := polyExtension D L M
  let := laurentExtension D L M
  have := polyTower K D L
  have := laurentTower K D L
  have := polyLaurentTower D L
  have := polyFraction D L
  have := laurentFraction D L
  have := polyExtensionTower K D L M
  have := laurentExtensionTower K D L M
  have := polyLaurentExtensionTower D L M
  have := polyFieldTower D L M
  have := laurentFieldTower D L M
  have : IsScalarTower D[T;T⁻¹] B M := IsScalarTower.of_algebraMap_eq fun x => (hB x).symm
  have : CharZero (RatFunc L) := charZero_of_injective_algebraMap (algebraMap K (RatFunc L)).injective
  have : Algebra.IsSeparable (RatFunc L) M := inferInstance
  let n := Module.finrank (RatFunc L) M
  have hc : (IsScalarTower.toAlgHom K B M).comp (IsScalarTower.toAlgHom K D[T;T⁻¹] B) =
      (IsScalarTower.toAlgHom K (RatFunc L) M).comp (IsScalarTower.toAlgHom K D[T;T⁻¹] (RatFunc L)) := by
    apply AlgHom.ext
    exact hB
  have h : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] (RatFunc L)) 2 (n • θ) =
      finiteDiffTraceK K (RatFunc L) M 2
        (deRhamMap (IsScalarTower.toAlgHom K B M) 2 (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] B) 2 θ)) := by
    rw [map_nsmul, ← LinearMap.comp_apply (deRhamMap (IsScalarTower.toAlgHom K B M) 2),
      ← deRhamMap_comp, hc, deRhamMap_comp, LinearMap.comp_apply]
    change _ = finiteDiffTrace K (RatFunc L) M 2 (deRhamMap (IsScalarTower.toAlgHom K (RatFunc L) M) 2 _)
    rw [finiteDiffTrace_map, Nat.cast_smul_eq_nsmul]
  exact (laurentTraceRes_spec bD B _ _ h).trans (map_nsmul (laurentRes bD) n θ)

/-- The orientation of the Laurent coefficient is fixed so that `dz/z ∧ ds`
has positive residue with respect to the chosen time basis. -/
theorem laurent_normalization :
    LaurentRational.residue L M bD B hB (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] B) 2
      (-((LaurentPolynomial.T (-1) : D[T;T⁻¹]) • laurentVolumeForm bD))) =
      Module.finrank (RatFunc L) M •
        (⟨ExteriorAlgebra.ι D (bD 0), by simp⟩ : deRhamModule K D 1) := by
  rw [laurent_base, map_neg, IntegralTrace.laurentRes_apply, neg_neg]
  simp [LaurentPolynomial.T_apply]

end Residue

open CycleQ2IncidenceBoundaryProjection
open CycleQ2ProjectiveLineStructure
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2MarkedTimeCohomology (timeScalar timeComplex)
open scoped KaehlerDifferential

variable {k : Type} [Field k] [CharZero k]

section Residue
variable {D : Type} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] [Algebra k D]
  (sD : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of k)) (hD : sD = specBase k D)
  {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  (f : X ⟶ pullback sD (structureMap k)) [IsFinite f]
  (hf : f ≫ pullback.fst sD (structureMap k) ≫ sD = sX)
  (L M : Type) [Field L] [Field M] [Algebra k L] [Algebra D L] [IsScalarTower k D L]
  [IsFractionRing D L] [Algebra k M] [Algebra (RatFunc L) M] [IsScalarTower k (RatFunc L) M]
  [FiniteDimensional (RatFunc L) M] (e : Module.Basis (Fin 1) D Ω[D⁄k])

local notation "B" => Sec sX (U₀ sD f ⊓ Uinf sD f)

variable [Algebra (Sec sX (U₀ sD f ⊓ Uinf sD f)) M]
  [IsScalarTower k (Sec sX (U₀ sD f ⊓ Uinf sD f)) M]
  (hM : ∀ x : D[T;T⁻¹], algebraMap (Sec sX (U₀ sD f ⊓ Uinf sD f)) M (overlapHom sD hD f hf x) =
    algebraMap (RatFunc L) M (laurentMap D L x))

omit [CharZero k] [IsDomain D] [UniqueFactorizationMonoid D] [IsFinite f] in
theorem overlap_timeScalar (d : D) :
    overlapHom sD hD f hf (algebraMap D D[T;T⁻¹] d) =
      timeScalar sX (f ≫ pullback.fst sD (structureMap k)) (U₀ sD f ⊓ Uinf sD f) d := by
  change overlapHom sD hD f hf (LaurentPolynomial.C d) = _
  rw [← LaurentTensor.laurent_tmul_one k D d, overlapHom_tensor, rectangle_tmul,
    map_one, map_one, mul_one]
  subst sD
  change ((pullback.fst (specBase k D) (structureMap k)).appLE ⊤ _ _ ≫
    f.appLE _ _ _).hom ((Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom d) = _
  rw [Scheme.Hom.appLE_comp_appLE]
  rfl

theorem pencil_smul (d : D) (θ : deRhamModule k B 2) :
    (pencilResidue sD hD f hf L M e hM).residue
      (timeScalar sX (f ≫ pullback.fst sD (structureMap k)) (U₀ sD f ⊓ Uinf sD f) d • θ) =
      d • (pencilResidue sD hD f hf L M e hM).residue θ := by
  let := overlapAlgebra sD hD f hf
  have := overlap_tower sD hD f hf
  have := overlap_integral sD hD f hf
  rw [← overlap_timeScalar sD hD f hf]
  exact laurent_smul L M e B hM d θ

variable [X.IsSeparated] (A : FinAffineCover X)

/-- Integration on a finite pencil over an affine time chart.
Its source and target both retain the action of regular time functions. -/
def pencilTimeTrace :
    (timeComplex sX (f ≫ pullback.fst sD (structureMap k)) A.open_ 2).H 1 →ₗ[D] deRhamModule k D 1 :=
  timeTrace _ (pencilResidue sD hD f hf L M e hM) (pencil_smul sD hD f hf L M e hM)
    (affine_zero sD f) (affine_infty sD f) A

end Residue

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.pencilTimeTrace

/-!
## Čech classes of prescribed overlap forms

On a refinement of two opens, a form on their intersection determines a
cocycle and a lift whose overlap component is precisely the given form.
This permits evaluation on a logarithmic generator of a finite pencil.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedTimeCohomology (timeComplex)

variable {K : Type} [CommRing K] {X : Scheme} {s : X ⟶ Spec (CommRingCat.of K)}
  {n : ℕ} (U : Bool → X.Opens) (θ : deRhamSec s (U false ⊓ U true) n)

private def oriented (W : X.Opens) : ∀ (i j : Bool), W ≤ U i → W ≤ U j → deRhamSec s W n
  | false, false, _, _ => 0
  | false, true, hi, hj => deRhamSecRes s (le_inf hi hj) n θ
  | true, false, hi, hj => -deRhamSecRes s (le_inf hj hi) n θ
  | true, true, _, _ => 0

private theorem oriented_res {W W' : X.Opens} (e : W' ≤ W)
    (i j : Bool) (hi : W ≤ U i) (hj : W ≤ U j) :
    deRhamSecRes s e n (oriented U θ W i j hi hj) =
      oriented U θ W' i j (e.trans hi) (e.trans hj) := by
  cases i <;> cases j <;> simp only [oriented, map_zero, map_neg, deRhamSecRes_comp_apply]

private theorem oriented_sub (W : X.Opens) (i j k : Bool)
    (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    oriented U θ W i k hi hk - oriented U θ W i j hi hj = oriented U θ W j k hj hk := by
  cases i <;> cases j <;> cases k <;> simp [oriented]

variable {m : ℕ} (V : Fin m → X.Opens) (σ : Fin m → Bool) (hσ : ∀ i, V i ≤ U (σ i))

def overlapRow : cechObj s V n 1 :=
  fun α => oriented U θ _ (σ (α 0)) (σ (α 1))
    ((opensInter_le V α 0).trans (hσ _)) ((opensInter_le V α 1).trans (hσ _))

theorem overlapRow_closed : cechDiff s V n 1 (overlapRow U θ V σ hσ) = 0 := by
  funext α
  change ∑ k : Fin 3, (-1 : ℤ) ^ k.val •
    deRhamSecRes s (opensInter_le_face V α k) n (overlapRow U θ V σ hσ (α ∘ k.succAbove)) = 0
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_smul, Fin.val_one,
    pow_one, neg_smul, overlapRow, oriented_res]
  rw [show (-1 : ℤ) ^ (2 : Fin 3).val = 1 from by decide, one_smul]
  have h := oriented_sub U θ (opensInter V α) (σ (α 0)) (σ (α 1)) (σ (α 2))
    ((opensInter_le V α 0).trans (hσ _)) ((opensInter_le V α 1).trans (hσ _))
    ((opensInter_le V α 2).trans (hσ _))
  exact (show ∀ a b c : deRhamSec s (opensInter V α) n, b - c = a → a + -b + c = 0 by
    intro a b c hh; rw [← hh]; abel) _ _ _ h

private def overlapPrimitive (i : Bool) : cechObj s (fun a => V a ⊓ U i) n 0 :=
  fun α => oriented U θ _ i (σ (α 0))
    ((opensInter_le (fun a => V a ⊓ U i) α 0).trans inf_le_right)
    ((opensInter_le (fun a => V a ⊓ U i) α 0).trans (inf_le_left.trans (hσ _)))

private theorem overlapPrimitive_diff (i : Bool) :
    cechDiff s (fun a => V a ⊓ U i) n 0 (overlapPrimitive U θ V σ hσ i) =
      cechRes s (fun _ => inf_le_left) n 1 (overlapRow U θ V σ hσ) := by
  funext α
  let W := fun a => V a ⊓ U i
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.val •
    deRhamSecRes s (opensInter_le_face W α k) n (overlapPrimitive U θ V σ hσ i (α ∘ k.succAbove)) =
      deRhamSecRes s (opensInter_mono (V := W) (V' := V) (fun _ => inf_le_left) α)
        n (overlapRow U θ V σ hσ α)
  simp only [W, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_smul, overlapPrimitive, oriented_res, overlapRow, ← sub_eq_add_neg]
  exact oriented_sub U θ _ i (σ (α 0)) (σ (α 1)) _ _ _

def liftOverlap : TwoOpenLift s (U false) (U true) V n (overlapRow U θ V σ hσ) where
  b₀ := overlapPrimitive U θ V σ hσ false
  binf := overlapPrimitive U θ V σ hσ true
  θ₀inf := θ
  hb₀ := overlapPrimitive_diff U θ V σ hσ false
  hbinf := overlapPrimitive_diff U θ V σ hσ true
  hθ := by
    funext α
    let W := fun a => V a ⊓ (U false ⊓ U true)
    change deRhamSecRes s (opensInter_le_of_le (V := W) (fun _ => inf_le_right) α) n θ =
      deRhamSecRes s _ n (overlapPrimitive U θ V σ hσ false α) -
      deRhamSecRes s _ n (overlapPrimitive U θ V σ hσ true α)
    rw [overlapPrimitive, overlapPrimitive, oriented_res, oriented_res]
    have hi := (opensInter_le W α 0).trans (inf_le_right.trans inf_le_left)
    have hj := (opensInter_le W α 0).trans (inf_le_right.trans inf_le_right)
    have hk := (opensInter_le W α 0).trans (inf_le_left.trans (hσ _))
    exact eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp
      (oriented_sub U θ (opensInter W α) false true (σ (α 0)) hi hj hk)).symm

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.liftOverlap

/-!
## Normalization of the coherent pencil trace

The pullback of the logarithmic generator of the line has trace the
degree of the field extension times the time differential. This yields
surjectivity on every auxiliary affine cover.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeComputer.CechDeRham HodgeComputer.CechDeRham.IntegralTrace
open HodgeComputer.CechDeRham.IntegralTrace.LaurentRational
open scoped LaurentPolynomial Polynomial TensorProduct
open CycleQ2IncidenceBoundaryProjection
open CycleQ2ProjectiveLineStructure
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2MarkedTimeCohomology (timeScalar timeComplex)
open scoped KaehlerDifferential

variable {k : Type} [Field k] [CharZero k]

section Residue
variable {D : Type} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] [Algebra k D]
  (sD : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of k)) (hD : sD = specBase k D)
  {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  (f : X ⟶ pullback sD (structureMap k)) [IsFinite f]
  (hf : f ≫ pullback.fst sD (structureMap k) ≫ sD = sX)
  (L M : Type) [Field L] [Field M] [Algebra k L] [Algebra D L] [IsScalarTower k D L]
  [IsFractionRing D L] [Algebra k M] [Algebra (RatFunc L) M] [IsScalarTower k (RatFunc L) M]
  [FiniteDimensional (RatFunc L) M] (e : Module.Basis (Fin 1) D Ω[D⁄k])

local notation "B" => Sec sX (U₀ sD f ⊓ Uinf sD f)

variable [Algebra (Sec sX (U₀ sD f ⊓ Uinf sD f)) M]
  [IsScalarTower k (Sec sX (U₀ sD f ⊓ Uinf sD f)) M]
  (hM : ∀ x : D[T;T⁻¹], algebraMap (Sec sX (U₀ sD f ⊓ Uinf sD f)) M (overlapHom sD hD f hf x) =
    algebraMap (RatFunc L) M (laurentMap D L x))

variable [X.IsSeparated] (A : FinAffineCover X)

/-- Pullback of the ordered logarithmic two-form `dz/z ∧ ds` on the pencil.
Here `ds` denotes the chosen time basis vector. -/
def logForm : deRhamSec sX (U₀ sD f ⊓ Uinf sD f) 2 :=
  deRhamMap (overlapHom sD hD f hf) 2
    (-((LaurentPolynomial.T (-1) : D[T;T⁻¹]) • laurentVolumeForm e))

omit [CharZero k] [IsDomain D] [UniqueFactorizationMonoid D] [X.IsSeparated] in
private theorem laurent_wedge {R : Type} [CommRing R] [Algebra k R]
    (φ : D[T;T⁻¹] →ₐ[k] R) (t : D →ₐ[k] R)
    (ht : ∀ d, t d = φ (algebraMap D D[T;T⁻¹] d))
    (z : Rˣ) (hz : (z : R) = φ (LaurentPolynomial.T 1)) :
    deRhamMap φ 2 (-((LaurentPolynomial.T (-1) : D[T;T⁻¹]) • laurentVolumeForm e)) =
      deRhamWedge k R 1 1
        (-deRhamMap t 1 (⟨ExteriorAlgebra.ι D (e 0), by simp⟩ : deRhamModule k D 1))
        (regularImmersionTheta (K := k) (fun _ : Fin 1 ↦ z)) := by
  have hi : φ (LaurentPolynomial.T (-1)) = (↑z⁻¹ : R) := by
    apply z.isUnit.mul_left_cancel
    rw [Units.mul_inv, hz, ← map_mul, ← LaurentPolynomial.T_add,
      add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  have hd : kaehlerMap φ (KaehlerDifferential.map k k D D[T;T⁻¹] (e 0)) =
      kaehlerMap t (e 0) := by
    have hmem : e 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D k D)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨d, rfl⟩
      rw [KaehlerDifferential.map_D, kaehlerMap_D, kaehlerMap_D, ht]
    · simp
    · intro u v _ _ hu hv
      rw [map_add, map_add, map_add, hu, hv]
    · intro d u _ hu
      rw [map_smul, ← algebraMap_smul D[T;T⁻¹] d, kaehlerMap_smul, hu, kaehlerMap_smul, ht]
  rw [map_neg, deRhamMap_smul, hi]
  apply Subtype.ext
  change -((↑z⁻¹ : R) • deRhamAlgMap φ (laurentVolumeForm e).1) =
    -deRhamAlgMap t (ExteriorAlgebra.ι D (e 0)) *
      ExteriorAlgebra.ιMulti R 1 (fun _ ↦ regularImmersionDLog (K := k) z)
  rw [laurentVolumeForm_coe, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι,
    laurentKaehlerBasis_zero, laurentKaehlerBasis_one, hd, kaehlerMap_D, ← hz,
    deRhamAlgMap_ι, ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    mul_one, regularImmersionDLog, map_smul, mul_smul_comm, neg_mul, smul_neg]

omit [CharZero k] [IsDomain D] [UniqueFactorizationMonoid D] [X.IsSeparated] [IsFinite f] in
/-- With the time factor on the left, the logarithmic form acquires a
minus sign. The unit `z` is the Laurent coordinate on the overlap. -/
theorem logForm_wedge (t : D →ₐ[k] B)
    (ht : ∀ d, t d = timeScalar sX (f ≫ pullback.fst sD (structureMap k)) (U₀ sD f ⊓ Uinf sD f) d)
    (z : Bˣ) (hz : (z : B) = overlapHom sD hD f hf (LaurentPolynomial.T 1)) :
    logForm sD hD f hf e =
      deRhamWedge k B 1 1
        (-deRhamMap t 1 (⟨ExteriorAlgebra.ι D (e 0), by simp⟩ : deRhamModule k D 1))
        (regularImmersionTheta (K := k) (fun _ : Fin 1 ↦ z)) :=
  laurent_wedge e _ t (fun d => (ht d).trans (overlap_timeScalar sD hD f hf d).symm) z hz

private def logOpen (i : Bool) := if i then Uinf sD f else U₀ sD f
private def logIndex : Fin 2 → Bool := ![false, true]

omit [CharZero k] [IsDomain D] [UniqueFactorizationMonoid D] [Algebra k D] [X.IsSeparated] in
private theorem log_le (i : Fin 2) :
    (affineCover sD f).open_ i ≤ logOpen sD f (logIndex i) := by
  fin_cases i <;> exact le_rfl

/-- The logarithmic cocycle on the two inverse images of the line charts. -/
def logRow : cechObj sX (affineCover sD f).open_ 2 1 :=
  overlapRow (logOpen sD f) (logForm sD hD f hf e) (affineCover sD f).open_ logIndex (log_le sD f)

omit [CharZero k] [IsDomain D] [UniqueFactorizationMonoid D] [X.IsSeparated] in
theorem logRow_closed :
    cechDiff sX (affineCover sD f).open_ 2 1 (logRow sD hD f hf e) = 0 :=
  overlapRow_closed (logOpen sD f) _ _ _ _

omit [CharZero k] [IsDomain D] [UniqueFactorizationMonoid D] [X.IsSeparated] in
theorem logRow_pos (α : Fin 2 → Fin 2) (h₀ : α 0 = 0) (h₁ : α 1 = 1)
    (h : opensInter (affineCover sD f).open_ α ≤ U₀ sD f ⊓ Uinf sD f) :
    logRow sD hD f hf e α = deRhamSecRes sX h 2 (logForm sD hD f hf e) := by
  obtain rfl : α = ![0, 1] := by funext i; fin_cases i; exact h₀; exact h₁
  rfl

omit [CharZero k] [IsDomain D] [UniqueFactorizationMonoid D] [X.IsSeparated] in
theorem logRow_neg (α : Fin 2 → Fin 2) (h₀ : α 0 = 1) (h₁ : α 1 = 0)
    (h : opensInter (affineCover sD f).open_ α ≤ U₀ sD f ⊓ Uinf sD f) :
    logRow sD hD f hf e α = -deRhamSecRes sX h 2 (logForm sD hD f hf e) := by
  obtain rfl : α = ![1, 0] := by funext i; fin_cases i; exact h₀; exact h₁
  rfl

omit [CharZero k] [IsDomain D] [UniqueFactorizationMonoid D] [X.IsSeparated] in
theorem logRow_same (α : Fin 2 → Fin 2) (h : α 0 = α 1) :
    logRow sD hD f hf e α = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, α = fun _ => i := by
    refine ⟨α 1, ?_⟩
    funext j
    fin_cases j
    · exact h
    · rfl
  fin_cases i <;> rfl

/-- The logarithmic class on any auxiliary cover. We compare that cover
with the pencil cover through their common refinement. -/
def logClass : (timeComplex sX (f ≫ pullback.fst sD (structureMap k)) A.open_ 2).H 1 :=
  let P := affineCover sD f
  let z := (cechFormComplex sX P 2).mkH 1 _ (logRow_closed sD hD f hf e)
  let r : Refinement A (A.interCover P) := ⟨A.interCoverLeft P, A.interCoverLeft_le P⟩
  let r' : Refinement P (A.interCover P) := ⟨A.interCoverRight P, A.interCoverRight_le P⟩
  (CycleQ2MarkedTimeCohomology.forgetTime _ _ _ _).symm
    ((r.formEquiv sX 2 1).symm (r'.formEquiv sX 2 1 z))

omit [CharZero k] in
private theorem restrict_compared {P Q : FinAffineCover X}
    (ρ : Refinement P A) (r : Refinement A Q) (r' : Refinement P Q) (z : H_cech sX P 2 1) :
    (r.formEquiv sX 2 1).symm (r'.formEquiv sX 2 1 z) = ρ.mapH 2 1 z := by
  apply (r.formEquiv sX 2 1).symm_apply_eq.mpr
  exact LinearMap.congr_fun
    ((Refinement.mapH_eq sX r' 2 (r.comp ρ) 1).trans (Refinement.mapH_comp r ρ 2 1)) z

omit [CharZero k] [X.IsSeparated] in
private theorem restrict_mkH {P : FinAffineCover X} (ρ : Refinement P A)
    (x : cechObj sX P.open_ 2 1) (hx : cechDiff sX P.open_ 2 1 x = 0)
    (hy : cechDiff sX A.open_ 2 1 (ρ.cochainMap 2 1 x) = 0) :
    ρ.mapH 2 1 ((cechFormComplex sX P 2).mkH 1 x hx) =
      (cechFormComplex sX A 2).mkH 1 (ρ.cochainMap 2 1 x) hy :=
  KChainMap.mapH_mkH (ρ.formComplexMap 2) 1 x hx

omit [CharZero k] [IsDomain D] [UniqueFactorizationMonoid D] in
/-- When the auxiliary cover already refines the pencil cover, one may
simply restrict the ordered logarithmic cocycle along that refinement. -/
theorem logClass_of_refinement (ρ : Refinement (affineCover sD f) A) :
    logClass sD hD f hf e A =
      (timeComplex sX (f ≫ pullback.fst sD (structureMap k)) A.open_ 2).mkH 1
        (ρ.cochainMap 2 1 (logRow sD hD f hf e)) (by
          change cechDiff sX A.open_ 2 1 (ρ.cochainMap 2 1 (logRow sD hD f hf e)) = 0
          rw [ρ.cochainMap_diff, logRow_closed, map_zero]) := by
  let P := affineCover sD f
  let r : Refinement A (A.interCover P) := ⟨A.interCoverLeft P, A.interCoverLeft_le P⟩
  let r' : Refinement P (A.interCover P) := ⟨A.interCoverRight P, A.interCoverRight_le P⟩
  let x := logRow sD hD f hf e
  have hx := logRow_closed sD hD f hf e
  have hy : cechDiff sX A.open_ 2 1 (ρ.cochainMap 2 1 x) = 0 := by
    rw [ρ.cochainMap_diff, show cechDiff sX P.open_ 2 1 x = 0 from hx, map_zero]
  let p := f ≫ pullback.fst sD (structureMap k)
  let v := CycleQ2MarkedTimeCohomology.forgetTime sX p A.open_ 2
  let z := (cechFormComplex sX P 2).mkH 1 x hx
  have hm := restrict_mkH A ρ x hx hy
  have ht := CycleQ2MarkedTimeCohomology.forgetTime_mkH sX p A.open_ 2 _ hy
  exact (congrArg v.symm ((restrict_compared A ρ r r' z).trans hm)).trans
    (v.symm_apply_eq.mpr ht.symm)

/-- The time trace of the logarithmic class counts the field degree. -/
theorem pencil_logClass :
    pencilTimeTrace sD hD f hf L M e hM A (logClass sD hD f hf e A) =
      Module.finrank (RatFunc L) M •
        (⟨ExteriorAlgebra.ι D (e 0), by simp⟩ : deRhamModule k D 1) := by
  let P := affineCover sD f
  let r : Refinement A (A.interCover P) := ⟨A.interCoverLeft P, A.interCoverLeft_le P⟩
  let r' : Refinement P (A.interCover P) := ⟨A.interCoverRight P, A.interCoverRight_le P⟩
  let R := pencilResidue sD hD f hf L M e hM
  let a := affine_zero sD f
  let b := affine_infty sD f
  let z := (cechFormComplex sX P 2).mkH 1 _ (logRow_closed sD hD f hf e)
  change R.mapH a b A ((r.formEquiv sX 2 1).symm (r'.formEquiv sX 2 1 z)) = _
  refine (R.mapH_formEquiv_symm a b r _).trans ((R.mapH_formEquiv a b r' _).trans ?_)
  let l := liftOverlap (logOpen sD f) (logForm sD hD f hf e) P.open_ logIndex (log_le sD f)
  let := overlapAlgebra sD hD f hf
  have := overlap_tower sD hD f hf
  have := overlap_integral sD hD f hf
  exact (R.mapH_mkH a b P _ (logRow_closed sD hD f hf e) l).trans
    (laurent_normalization L M e B hM)

theorem pencil_degree :
    ∃ z : (timeComplex sX (f ≫ pullback.fst sD (structureMap k)) A.open_ 2).H 1,
      pencilTimeTrace sD hD f hf L M e hM A z =
      Module.finrank (RatFunc L) M •
        (⟨ExteriorAlgebra.ι D (e 0), by simp⟩ : deRhamModule k D 1) :=
  ⟨logClass sD hD f hf e A, pencil_logClass sD hD f hf L M e hM A⟩

omit [CharZero k] [IsDomain D] [UniqueFactorizationMonoid D] in
private theorem basis_form :
    (⟨ExteriorAlgebra.ι D (e 0), by simp⟩ : deRhamModule k D 1) =
      (exteriorPower.oneEquiv D Ω[D⁄k]).symm (e 0) := by
  apply Subtype.ext
  change ExteriorAlgebra.ι D (e 0) = ExteriorAlgebra.ιMulti D 1 (fun _ => e 0)
  simp [ExteriorAlgebra.ιMulti_apply]

theorem pencil_surjective :
    Function.Surjective (pencilTimeTrace sD hD f hf L M e hM A) := by
  let T := pencilTimeTrace sD hD f hf L M e hM A
  let n := Module.finrank (RatFunc L) M
  have hn : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  obtain ⟨z, hz⟩ := pencil_degree sD hD f hf L M e hM A
  let E := (exteriorPower.oneEquiv D Ω[D⁄k]).symm
  have h : T (algebraMap k D (n : k)⁻¹ • z) = E (e 0) := by
    rw [map_smul, hz, basis_form, algebraMap_smul, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hn]
  intro ω
  obtain ⟨d, hd⟩ : ∃ d : D, d • E (e 0) = ω := by
    refine ⟨e.repr (E.symm ω) 0, ?_⟩
    rw [← map_smul]
    have hb := e.sum_repr (E.symm ω)
    rw [Fin.sum_univ_one] at hb
    rw [hb, LinearEquiv.apply_symm_apply]
  refine ⟨d • (algebraMap k D (n : k)⁻¹ • z), ?_⟩
  change T _ = _
  rw [map_smul, h, hd]

end Residue

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.logClass_of_refinement
#print axioms CycleQ2IncidenceTimeTrace.logForm_wedge
#print axioms CycleQ2IncidenceTimeTrace.pencil_logClass
#print axioms CycleQ2IncidenceTimeTrace.pencil_surjective

/-!
## A generator of the generic time row

A class nonzero modulo the maximal ideal generates a finite time module
whose closed fiber has dimension at most one. On the generic curve every
coherent class comes from the original row after clearing one denominator,
including the change to the generic coefficient field.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace
open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2MarkedTimeCohomology (timeComplex timeScalar generic_cohomology_localized pullTimeComplex)
open CycleQ2RelativeRowSpecialization (changeForms changeForms_res onRow onRow_differential)
open CycleQ2RelativeCoefficientQuotient (relative_bijective_of_formallyUnramified section_scalars)
open scoped TensorProduct nonZeroDivisors

section Nakayama

open IsLocalRing Module

theorem generate_of_marked {B M : Type} [CommRing B] [IsLocalRing B]
    [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hd : finrank (ResidueField B) (ResidueField B ⊗[B] M) ≤ 1)
    {x : M} (hx : x ∉ maximalIdeal B • (⊤ : Submodule B M)) (y : M) :
    ∃ b : B, b • x = y := by
  let k := ResidueField B
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hd
  obtain ⟨a, ha⟩ := TensorProduct.mk_surjective B M k Ideal.Quotient.mk_surjective v
  have hspan : Submodule.span B {a} = ⊤ := by
    rw [← map_tensorProduct_mk_eq_top, Submodule.map_span, Set.image_singleton, ha]
    apply top_unique
    intro z _
    obtain ⟨c, rfl⟩ := hv z
    obtain ⟨d, hd⟩ := residue_surjective (R := B) c
    refine Submodule.mem_span_singleton.mpr ⟨d, ?_⟩
    exact (IsScalarTower.algebraMap_smul k d v).symm.trans (congrArg (fun r : k => r • v) hd)
  have h (w : M) := Submodule.mem_span_singleton.mp (show w ∈ Submodule.span B {a} by rw [hspan]; trivial)
  obtain ⟨b, hb⟩ := h x
  obtain ⟨d, hd⟩ := h y
  have hu : IsUnit b := by
    by_contra hnu
    exact hx (hb ▸ Submodule.smul_mem_smul (show b ∈ maximalIdeal B from hnu)
      (show a ∈ (⊤ : Submodule B M) from trivial))
  obtain ⟨b, rfl⟩ := hu
  exact ⟨d * (↑b⁻¹ : B), by rw [← hb, ← mul_smul, mul_assoc, Units.inv_mul, mul_one, hd]⟩

end Nakayama

variable {R k B L : Type} [CommRing R] [CommRing k] [Algebra R k]
  [Algebra.FormallyUnramified R k] [CommRing B] [Field L] [Algebra B L]
  {X Y : Scheme} (s : X ⟶ Spec (CommRingCat.of k)) (t : Y ⟶ Spec (CommRingCat.of R))
  (f : X ⟶ Y) (hf : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom (algebraMap R k)))
  (q : X ⟶ Spec (CommRingCat.of L)) (p : Y ⟶ Spec (CommRingCat.of B))
  (cart : IsPullback f q p (Spec.map (CommRingCat.ofHom (algebraMap B L))))
  {m : ℕ} (U : Fin m → Y.Opens)
local notation "a" => algebraMap R k
private abbrev pulled := fun i => f ⁻¹ᵁ U i
local notation "ρV" => pulled f U

private theorem identity_pullback (r : X ⟶ Spec (CommRingCat.of R)) (W : X.Opens) :
    secPullback (sX := r) (sY := r) (f := 𝟙 X) (U := W) (V := W)
      (Category.id_comp r) le_rfl = AlgHom.id R _ := by
  ext x
  change ((𝟙 X : X ⟶ X).appLE _ _ _).hom x = x
  erw [Scheme.Hom.appLE_eq_app]
  rfl

private theorem change_lift (r : X ⟶ Spec (CommRingCat.of R))
    (hr : r = s ≫ Spec.map (CommRingCat.ofHom (a)))
    (z : cechObj s (ρV) 2 1) (hz : cechDiff s (ρV) 2 1 z = 0) :
    ∃ w : cechObj r (ρV) 2 1, cechDiff r (ρV) 2 1 w = 0 ∧
      onRow (a) s r (f := 𝟙 X) (by rw [Category.id_comp, hr]) (ρV) (ρV) id (fun _ => le_rfl) 2 1 w = z := by
  subst r
  have hc (W : X.Opens) : Function.Bijective (changeForms (a) s W 2) := by
    let : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom (a))) W
    let : IsScalarTower R k (Sec s W) := IsScalarTower.of_algebraMap_eq' (section_scalars (a) s W)
    exact relative_bijective_of_formallyUnramified (B := Sec s W) (R := R) (A := k) 2
  choose w hw using fun α => (hc (opensInter (ρV) α)).surjective (z α)
  refine ⟨w, ?_, ?_⟩
  · funext α
    apply (hc _).injective
    change changeForms (a) s _ 2 (∑ i : Fin 3, (-1 : ℤ)^i.val •
      deRhamSecRes _ (opensInter_le_face (ρV) α i) 2 (w (α ∘ i.succAbove))) = changeForms (a) s _ 2 0
    simp only [map_sum, map_zsmul, changeForms_res, hw, map_zero]
    exact congrFun hz α
  · funext α
    refine Eq.trans ?_ (hw α)
    apply congrArg (changeForms (a) s _ 2)
    change deRhamMap (secPullback (sX := s ≫ Spec.map (CommRingCat.ofHom (a)))
      (sY := s ≫ Spec.map (CommRingCat.ofHom (a))) (f := 𝟙 X)
      (U := opensInter (ρV) α) (V := opensInter (ρV) α) (Category.id_comp _) le_rfl) 2 (w α) = w α
    rw [identity_pullback, deRhamMap_id]
    rfl

omit [Algebra.FormallyUnramified R k] [Algebra B L] in
private theorem timeSpecialize_mk (u : B →+* L) (h : f ≫ p = q ≫ Spec.map (CommRingCat.ofHom u))
    (z : cechObj t U 2 1) (hz : cechDiff t U 2 1 z = 0) :
    ∃ hc, timeSpecialize (a) s t hf u q p h U ((timeComplex t p U 2).mkH 1 z hz) =
      (timeComplex s q (ρV) 2).mkH 1 (onRow (a) s t hf (ρV) U id (fun _ => le_rfl) 2 1 z) hc := by
  obtain ⟨hc, hmk⟩ := CycleQ2RelativeRowSpecialization.onClass_mk (a) s t hf (ρV) U id
    (fun _ => le_rfl) 2 z hz
  exact ⟨hc, congrArg (CycleQ2MarkedTimeCohomology.forgetTime s q (ρV) 2).symm hmk⟩

private theorem mk_congr {D : KComplex.{0,0} L} {z w : D.obj 1} {hz : D.d 1 z = 0} {hw : D.d 1 w = 0}
    (e : z = w) : D.mkH 1 z hz = D.mkH 1 w hw := by subst w; rfl

include cart hf in
omit [Algebra.FormallyUnramified R k] in
private def fiberChange :
    (timeComplex (f ≫ t) (f ≫ p) (ρV) 2).H 1 →ₛₗ[algebraMap B L] (timeComplex s q (ρV) 2).H 1 :=
  timeSpecialize (f := 𝟙 X) (a) s (f ≫ t) (by rw [Category.id_comp, hf])
    (algebraMap B L) q (f ≫ p) (by rw [Category.id_comp, cart.w]) (ρV)

include cart hf in
omit [Algebra.FormallyUnramified R k] in
private theorem fiberChange_pull (x : (timeComplex t p U 2).H 1) :
    fiberChange s t f hf q p cart U ((pullTimeComplex t p U f 2).mapH 1 x) =
      timeSpecialize (a) s t hf (algebraMap B L) q p cart.w U x := by
  let C := timeComplex s q (ρV) 2
  let D := timeComplex (f ≫ t) (f ≫ p) (ρV) 2
  obtain ⟨⟨z, hz⟩, hx⟩ := ((timeComplex t p U 2).boundariesInCycles 1).mkQ_surjective x
  let j := pullTimeComplex t p U f 2
  let w : D.obj 1 := j.f 1 z
  change (timeComplex t p U 2).d 1 z = 0 at hz
  have hw : D.d 1 w = 0 := (j.comm_apply 1 z).trans (by rw [hz, map_zero])
  change (timeComplex t p U 2).mkH 1 z hz = x at hx
  rw [← hx]
  obtain ⟨_, hl⟩ := timeSpecialize_mk s (f ≫ t) (𝟙 X) (by rw [Category.id_comp, hf])
    q (f ≫ p) (ρV) (algebraMap B L) (by rw [Category.id_comp, cart.w]) w hw
  obtain ⟨_, hr⟩ := timeSpecialize_mk s t f hf q p U (algebraMap B L) cart.w z hz
  refine (congrArg (fiberChange s t f hf q p cart U) (j.mapH_mkH 1 z hz)).trans
    (hl.trans ((mk_congr (D := C) ?_).trans hr.symm))
  funext α
  let W := opensInter (ρV) α
  have he : (𝟙 X : X ⟶ X) ≫ f ≫ t = s ≫ Spec.map (CommRingCat.ofHom (a)) := by
    rw [Category.id_comp, hf]
  change changeForms (a) s W 2 (deRhamMap (secPullback he (U := W) (V := W) le_rfl) 2 (w α)) = _
  apply congrArg (changeForms (a) s W 2)
  let h' := CycleQ2RelativeHodgePullback.inter_le (f := f) (ρV) U id (fun _ => le_rfl) α
  change ((deRhamMap (secPullback he (U := W) (V := W) le_rfl) 2).comp
      (deRhamMap (secPullback (f := f) (sY := t) rfl h') 2)) (z α) =
    deRhamMap (secPullback hf h') 2 (z α)
  rw [← deRhamMap_comp]
  apply congrArg (fun g => deRhamMap g 2 (z α))
  ext x
  change (f.appLE _ _ h' ≫ (𝟙 X : X ⟶ X).appLE W W le_rfl).hom x = _
  erw [Scheme.Hom.appLE_eq_app]
  rfl

variable [IsDomain B] [IsFractionRing B L] [NoetherianSpace Y]
include cart hf in
/-- The generic row with the new coefficient base is generated after
clearing a single denominator in the original time ring. -/
theorem clear_time (z : (timeComplex s q (ρV) 2).H 1) :
    ∃ (r : B) (_ : r ≠ 0) (y : (timeComplex t p U 2).H 1),
      algebraMap B L r • z = timeSpecialize (a) s t hf (algebraMap B L) q p cart.w U y := by
  let D := timeComplex (f ≫ t) (f ≫ p) (ρV) 2
  let F := fiberChange s t f hf q p cart U
  have hs : Function.Surjective F := by
    intro x
    obtain ⟨v, rfl⟩ := ((timeComplex s q (ρV) 2).boundariesInCycles 1).mkQ_surjective x
    obtain ⟨w, hw, he⟩ := change_lift s f U (f ≫ t) hf v.val v.property
    refine ⟨D.mkH 1 w hw, ?_⟩
    obtain ⟨_, h⟩ := timeSpecialize_mk s (f ≫ t) (𝟙 X) (by rw [Category.id_comp, hf])
      q (f ≫ p) (ρV) (algebraMap B L) (by rw [Category.id_comp, cart.w]) w hw
    exact h.trans (mk_congr (D := timeComplex s q (ρV) 2) (hw := v.property) he)
  obtain ⟨w, rfl⟩ := hs z
  have := generic_cohomology_localized t p U f L q cart 2
  obtain ⟨⟨y, r⟩, hr⟩ := IsLocalizedModule.surj B⁰ ((pullTimeComplex t p U f 2).mapH 1) w
  refine ⟨r, nonZeroDivisors.ne_zero r.property, y, ?_⟩
  exact (map_smulₛₗ F (r : B) w).symm.trans
    ((congrArg F hr).trans (fiberChange_pull s t f hf q p cart U y))

variable [IsLocalRing B] [Module.Finite B ((timeComplex t p U 2).H 1)]
open IsLocalRing

include cart hf in
theorem detects_generator
    (hd : Module.finrank (ResidueField B)
      (ResidueField B ⊗[B] (timeComplex t p U 2).H 1) ≤ 1)
    (x : (timeComplex t p U 2).H 1)
    (hx : x ∉ maximalIdeal B • (⊤ : Submodule B ((timeComplex t p U 2).H 1)))
    {T : Type} [AddCommGroup T] [Module L T]
    (tr : (timeComplex s q (ρV) 2).H 1 →ₗ[L] T)
    (ht : Function.Surjective tr) (ω : T) (hω : ω ≠ 0) :
    tr (timeSpecialize (a) s t hf (algebraMap B L) q p cart.w U x) ≠ 0 := by
  intro he
  obtain ⟨z, hz⟩ := ht ω
  obtain ⟨r, hr, y, hy⟩ := clear_time s t f hf q p cart U z
  obtain ⟨b, rfl⟩ := generate_of_marked hd hx y
  have h := congrArg tr hy
  rw [map_smul, hz, map_smulₛₗ, map_smul, he, smul_zero] at h
  exact (smul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hr) hω) h

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.detects_generator

/-!
## Detection of the marked class by the generic pencil

On the local time chart the first column generates as soon as its finite
coherent row has closed fiber of dimension at most one. After passing to
the generic time point and generic monic coefficients it is therefore
detected by the actual finite differential trace on each pencil component.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2IncidenceTimeCurve (SexticRing)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceRelativeSpread (Time timeMap)
open CycleQ2LiteralIncidenceNormalizedSlice
  (MonicRing toRaw seedPoint seedPoint_toRaw monicSeedEval rawToMonic rawToMonic_surjective)
open CycleQ2LiteralIncidenceRelativeCylinder (tangent_over_coefficients)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2IncidenceBoundaryProjection
open CycleQ2ProjectiveLineStructure (structureMap)
open CycleQ2AffineResidueEvaluation (specBase)
open HodgeComputer.CechDeRham.IntegralTrace.LaurentRational (laurentMap)
open scoped TensorProduct KaehlerDifferential LaurentPolynomial

local notation "K" => FractionRing MonicRing

def genericRaw : SexticRing →+* K := (algebraMap MonicRing K).comp rawToMonic

private theorem unramified_of_quotient {R D F : Type} [CommRing R] [CommRing D] [Field F]
    [Algebra D F] [Algebra.FormallyUnramified D F] (r : R →+* D) (hr : Function.Surjective r) :
    letI := ((algebraMap D F).comp r).toAlgebra
    Algebra.FormallyUnramified R F := by
  let := ((algebraMap D F).comp r).toAlgebra
  let := r.toAlgebra
  have : IsScalarTower R D F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified R D := Algebra.FormallyUnramified.of_surjective (Algebra.ofId R D) hr
  exact Algebra.FormallyUnramified.comp R D F

theorem genericRaw_unramified :
    letI := genericRaw.toAlgebra
    Algebra.FormallyUnramified SexticRing K :=
  unramified_of_quotient (F := K) rawToMonic rawToMonic_surjective

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (reg : ∀ i, ChartRegular t i)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  {B : Type} [CommRing B] (a : Spec (CommRingCat.of B) ⟶ Time toRaw V) (v : B →+* DualNumber ℂ)
  (hv : Spec.map (CommRingCat.ofHom v) ≫ a = tangent V hV)

include hv in
theorem residue_surjective : Function.Surjective (residue v) := by
  let r := Spec.preimage (a ≫ timeMap toRaw V)
  have he : Spec.map (r ≫ CommRingCat.ofHom v) =
      Spec.map (CommRingCat.ofHom monicSeedEval ≫ CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) := by
    erw [Spec.map_comp, Spec.map_comp, show Spec.map r = _ from Spec.map_preimage _, ← Category.assoc, hv]
    exact tangent_over_coefficients toRaw V seedPoint seedPoint_toRaw hV
  intro c
  refine ⟨r.hom (MvPolynomial.C c), ?_⟩
  have hc := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) (MvPolynomial.C c)
  change v (r.hom (MvPolynomial.C c)) = algebraMap ℂ (DualNumber ℂ) (monicSeedEval (MvPolynomial.C c)) at hc
  rw [monicSeedEval, MvPolynomial.eval_C] at hc
  exact congrArg TrivSqZeroExt.fst hc

open IsLocalRing (maximalIdeal ResidueField)

variable [IsLocalRing B]

include hv ht reg in
theorem marked_generator :
    firstColumn t V a ∉ maximalIdeal B • (⊤ : Submodule B ((coherentRow t V a).H 1)) := by
  rw [← IsLocalRing.ker_eq_maximalIdeal (residue v) (residue_surjective V hV a v hv)]
  exact firstColumn_not_mem t V hV v a hv ht reg

variable [IsDomain B] [NoetherianSpace (family t V a)]
  [Module.Finite B ((coherentRow t V a).H 1)]
  (hd : Module.finrank (ResidueField B) (ResidueField B ⊗[B] (coherentRow t V a).H 1) ≤ 1)
  {L : Type} [Field L] [Algebra B L] [IsFractionRing B L] [Algebra K L]
  (sL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (hL : sL = specBase K L)
  {X : Scheme.{0}} [X.IsSeparated] (s : X ⟶ Spec (CommRingCat.of K))
  (f : X ⟶ family t V a)
  (hf : f ≫ overCoefficients t V a = s ≫ Spec.map (CommRingCat.ofHom genericRaw))
  (π : X ⟶ pullback sL (structureMap K)) [IsFinite π]
  (hπ : π ≫ pullback.fst sL (structureMap K) ≫ sL = s)
  (cart : IsPullback f (π ≫ pullback.fst sL (structureMap K)) (overTime t V a)
    (Spec.map (CommRingCat.ofHom (algebraMap B L))))
  (hA : ∀ i, IsAffineOpen (f ⁻¹ᵁ grad t V a i)) (hc : (⨆ i, f ⁻¹ᵁ grad t V a i) = ⊤)
  (M : Type) [Field M] [Algebra K M] [Algebra (RatFunc L) M] [IsScalarTower K (RatFunc L) M]
  [FiniteDimensional (RatFunc L) M] (e : Module.Basis (Fin 1) L Ω[L⁄K])

variable [Algebra (Sec s (U₀ sL π ⊓ Uinf sL π)) M]
  [IsScalarTower K (Sec s (U₀ sL π ⊓ Uinf sL π)) M]
  (hM : ∀ z : L[T;T⁻¹], algebraMap (Sec s (U₀ sL π ⊓ Uinf sL π)) M (overlapHom sL hL π hπ z) =
    algebraMap (RatFunc L) M (laurentMap L L z))

include ht reg hv hd in
/-- The trace of the normalized first column, computed using a finite pencil
on the generic curve over the actual monic coefficient field, is nonzero. -/
theorem marked_pencil_ne_zero :
    let A : FinAffineCover X := ⟨16, fun i => f ⁻¹ᵁ grad t V a i, hA, hc⟩
    pencilTimeTrace sL hL π hπ L M e hM A
      (timeSpecialize genericRaw s (overCoefficients t V a) hf (algebraMap B L)
        (π ≫ pullback.fst sL (structureMap K)) (overTime t V a) cart.w (grad t V a)
        (firstColumn t V a)) ≠ 0 := by
  let := genericRaw.toAlgebra
  have := genericRaw_unramified
  intro A
  let E := (exteriorPower.oneEquiv L Ω[L⁄K]).symm
  exact detects_generator s (overCoefficients t V a) f hf (π ≫ pullback.fst sL (structureMap K))
    (overTime t V a) cart (grad t V a) hd (firstColumn t V a)
    (marked_generator t ht reg V hV a v hv) _
    (pencil_surjective sL hL π hπ L M e hM A) (E (e 0)) ((map_ne_zero_iff E E.injective).mpr (e.ne_zero 0))

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.marked_pencil_ne_zero
