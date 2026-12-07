import Proposal.GeometricSeedNormalIdeals
import Proposal.GeometricProtectedWeightedSupport
import Proposal.GeometricProtectedPencilSpecialization
import Proposal.GeometricPencilAlgebraicDescent
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! A moving surface on the normalized chart of the protected complex pencil has a
proper orbit-invariant containing divisor. The three projection coordinates are
algebraically independent at the protected function-field point. -/

noncomputable section
namespace CycleQ2MovingCurveDivisor
open MvPolynomial
open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedPencilSmooth (parameter)
open CycleQ2ProtectedPencilVertex (homogeneousCoords value)
open CycleQ2PencilAlgebraicDescent (complexCoefficients complexScalars complexRealization)

/-- The literal marked seed curve does not lie on any transcendental member in
these coordinates. Its point [0:0:y:1:-y²], with y³=i−1, violates the protected
equation. Hence that curve cannot simply be used as the correspondence on this fiber. -/
theorem seed_curve_not_on_fiber (z : ℂ) (hz : Transcendental ℚ z) (r θ : ℂ) :
    CycleQ2ProtectedPencilQuotient.equation z ∉ (CycleQ2NormalConnecting.ambientCurveIdeal r θ).radical := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.I - 1) (by decide : 0 < 3)
  let ev := MvPolynomial.eval ![0,0,y,1,-y^2]
  have hI : CycleQ2NormalConnecting.ambientCurveIdeal r θ ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ev _ = 0
    fin_cases i <;>
      simp [ev, CycleQ2NormalConnecting.curveEquations, CycleQ2SeedTrace.originalF1,
        CycleQ2SeedTrace.originalF2, CycleQ2NormalConnecting.thetaH, CycleQ2SeedTrace.originalH,
        CycleQ2SeedTrace.originalB, hy]
  have hy₆ : y^6 = -2 * Complex.I := by
    rw [show 6 = 3*2 by decide, pow_mul, hy]
    linear_combination Complex.I_sq
  intro he
  obtain ⟨n,hn⟩ := he
  have hp := hI hn
  change ev (_^n) = 0 at hp
  rw [map_pow] at hp
  have heq := (pow_eq_zero_iff (by rintro rfl; simp at hp)).mp hp
  have hval : 1 + 2*Complex.I*z^6 = 0 := by
    simp [ev, CycleQ2ProtectedPencilQuotient.equation] at heq
    linear_combination (norm := ring) heq + (z^6) * (hy₆)
  have hpol : 4*z^12+1 = 0 := by
    linear_combination (norm := ring) (1-2*Complex.I*z^6)*hval + (4*z^12)*Complex.I_sq
  apply hz
  refine ⟨(4 * Polynomial.X^12 + 1 : Polynomial ℚ), ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval (0 : ℚ)) h
    norm_num at this
  · simpa [map_ofNat] using hpol

/-- The protected pencil at nonzero z cannot be written as a translated cube in
the weight-two variable plus a polynomial in the four weight-one variables.
This excludes graded changes of coordinates of the seed form w³+P(x). -/
theorem equation_ne_shifted_cube (z : ℂ) (hz : z ≠ 0) (a c : ℂ)
    (P Q : MvPolynomial (Fin 4) ℂ) :
    CycleQ2ProtectedPencilQuotient.equation z ≠
      C c * (C a * X 4 + rename Fin.castSucc Q)^3 + rename Fin.castSucc P := by
  intro he
  let v : Fin 4 → ℂ := ![1,0,1,0]
  let x (t : ℂ) : Fin 5 → ℂ := ![1,0,1,0,t]
  have restrict (t : ℂ) (q : MvPolynomial (Fin 4) ℂ) :
      eval (x t) (rename Fin.castSucc q) = eval v q := by
    change eval₂Hom (RingHom.id ℂ) _ _ = _
    have hx : x t ∘ Fin.castSucc = v := by funext i; fin_cases i <;> rfl
    rw [eval₂Hom_rename, hx]
    rfl
  let b := eval v Q
  let d := eval v P
  have h (t : ℂ) : 2 + (1+z^6)*t^3 + (z/2)*t^2 = c*(a*t+b)^3 + d := by
    have hh := congrArg (eval (x t)) he
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, restrict,
      CycleQ2ProtectedPencilQuotient.equation] at hh
    dsimp [x] at hh
    dsimp only [b,d]
    linear_combination hh
  have hlin : -(3*c*a*b^2) = 0 := by
    linear_combination h 1 - (1/3)*h (-1) - (1/2)*h 0 - (1/6)*h 2
  have hquad : z/2 - 3*c*a^2*b = 0 := by
    linear_combination (1/2)*h 1 + (1/2)*h (-1) - h 0
  have hzero : c = 0 ∨ a = 0 ∨ b = 0 := by
    simpa [mul_eq_zero, or_assoc, pow_eq_zero_iff] using hlin
  rcases hzero with h | h | h <;> simp [h, hz] at hquad

private def indices : Fin 3 → Fin 5 := ![4, 2, 3]

/-- The weight-two coordinate and the last two weight-one coordinates on X₀ = 1. -/
def projection : Fin 3 → E := homogeneousCoords ∘ indices

/-- Every point of the three-coordinate projection lifts, since the equation is monic
of degree six in the missing normal coordinate. -/
private theorem exists_normal {L : Type} [Field L] [IsAlgClosed L]
    (h : F →+* L) (v : Fin 3 → L) :
    ∃ a : L, eval₂Hom h ![1,a,v 1,v 2,v 0]
      (CycleQ2ProtectedPencilQuotient.equation parameter) = 0 := by
  let w := v 0
  let y := v 1
  let b := v 2
  let l := h parameter
  let c := h (algebraMap ℂ F (1 / 2))
  let d := 1 + y^6 + b^6 + (1+l^6)*w^3 + c*l*y*w^2
  let p : Polynomial L := Polynomial.X^6 +
    Polynomial.C (c*l*b*w) * Polynomial.X^3 +
    Polynomial.C (c*y*b) * Polynomial.X + Polynomial.C d
  have hd : p.natDegree = 6 := by
    dsimp only [p]
    compute_degree!
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (Polynomial.degree_ne_of_natDegree_ne (by omega : p.natDegree ≠ 0))
  refine ⟨a, ?_⟩
  change p.eval a = 0 at ha
  simp [p, d, l, w, y, b, c] at ha
  simp [CycleQ2ProtectedPencilQuotient.equation]
  linear_combination ha

/-- The protected chart point is generic in its three projection coordinates. -/
theorem projection_independent : AlgebraicIndependent F projection := by
  let R := MvPolynomial (Fin 3) F
  let K := FractionRing R
  let L := AlgebraicClosure K
  let j : R →+* L := (algebraMap K L).comp (algebraMap R K)
  have hj : Function.Injective j := (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  let v : Fin 3 → L := fun i => j (X i)
  let h : F →+* L := j.comp C
  obtain ⟨a,ha⟩ := exists_normal h v
  let g : Fin 5 → L := ![1,a,v 1,v 2,v 0]
  let φ := eval₂Hom h g
  apply algebraicIndependent_iff.mpr
  intro p hp
  have hv : value (rename indices p) = 0 := by
    simpa only [value, aeval_rename, projection] using hp
  have he := CycleQ2ProtectedPencilSpecialization.vanishes_on_chart φ
    (by simp [φ,g]) (by simpa [φ,g,v] using ((hj.ne (X_ne_zero 0)))) ha _ hv
  have hg : g ∘ indices = v := by funext i; fin_cases i <;> rfl
  have ej : eval₂Hom h v = j := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [h]
    · intro i; simp [v]
  apply hj
  simpa only [φ,eval₂Hom_rename,hg,ej,map_zero] using he

attribute [local instance 2100] Algebra.toSMul

/-- Projection coordinates at the protected point on the complex fiber at z. -/
def complexProjection : Fin 3 → AlgebraicClosure E := algebraMap E _ ∘ projection

theorem complexProjection_independent (z : ℂ) (hz : Transcendental ℚ z) :
    letI : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
    AlgebraicIndependent ℂ complexProjection := by
  let e := complexRealization z hz
  let : Algebra F ℂ := (complexCoefficients z hz).toAlgebra
  let eF : AlgebraicClosure F ≃ₐ[F] ℂ := { e.toRingEquiv with commutes' := fun _ => rfl }
  let : Algebra.IsAlgebraic F ℂ := eF.isAlgebraic
  let : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
  let : IsScalarTower F ℂ (AlgebraicClosure E) := IsScalarTower.of_algebraMap_eq' (by
    exact (CycleQ2PencilAlgebraicDescent.scalars_coefficients z hz).symm)
  let : IsScalarTower F E (AlgebraicClosure E) := IsScalarTower.of_algebraMap_eq' rfl
  apply (Algebra.IsAlgebraic.algebraicIndependent_iff F ℂ).mp
  exact projection_independent.map' (f := IsScalarTower.toAlgHom F E _) (RingHom.injective _)

/-- Normalized chart action on (w,y,b), including every power of the order-three generator. -/
def rotate {A : Type} [CommRing A] (r : A) (u : Fin 3 → A) : Fin 3 → A :=
  ![r^2 * u 0, r^2 * u 1, r * u 2]

private theorem rotate_cube {A : Type} [CommRing A] {r : A} (hr : r^3 = 1) (u : Fin 3 → A) :
    (rotate r u)^3 = u^3 := by
  have h₂ : (r^2)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hr, one_pow]
  funext i
  fin_cases i <;> simp [Pi.pow_apply, rotate, mul_pow, h₂, hr]

/-- A one-parameter family of curves has a single invariant equation vanishing on its
entire orbit, whose value at the protected complex function-field point is nonzero. -/
theorem exists_orbit_divisor (z : ℂ) (hz : Transcendental ℚ z)
    (K L : Type) [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L]
    (hb : Algebra.trdeg ℂ K ≤ 1) (hf : Algebra.trdeg K L ≤ 1) (u : Fin 3 → L) :
    ∃ H : MvPolynomial (Fin 3) ℂ,
      eval₂Hom (complexScalars z hz) complexProjection H ≠ 0 ∧
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (r : A), r^3 = 1 →
        ∀ v : Fin 3 → A, aeval (rotate r v) H = aeval v H) ∧ aeval u H = 0 := by
  have hdim : Algebra.trdeg ℂ L < 3 := by
    rw [← trdeg_add_eq (A := L) ℂ K]
    exact (add_le_add hb hf).trans_lt (by norm_num)
  have hdep : ¬AlgebraicIndependent ℂ (u^3) := fun h =>
    (not_le_of_gt hdim) (by simpa using h.cardinalMk_le_trdeg)
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨p, hzero, hp⟩ := hdep
  refine ⟨expand 3 p, ?_, ?_, by simpa only [aeval_expand] using hzero⟩
  · let : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
    intro he
    have h := (complexProjection_independent z hz).eq_zero_of_aeval_eq_zero _ he
    exact hp ((expand_injective (by decide : 0 < 3)) (h.trans (map_zero _).symm))
  · intro A _ _ r hr v
    simp only [aeval_expand, rotate_cube hr v]

private theorem eval_parameter {S : Type} [CommRing S] [Algebra ℂ S] (t : S)
    (v : Fin 3 → S) (p : MvPolynomial (Fin 4) ℂ) :
    Polynomial.eval₂RingHom (aeval v : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] S).toRingHom t
      (finSuccEquiv ℂ 3 p) = aeval (Fin.cons t v) p := by
  let e := Polynomial.eval₂RingHom (aeval v : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] S).toRingHom t
  change (e.comp (finSuccEquiv ℂ 3).toRingHom) p = _
  suffices he : e.comp (finSuccEquiv ℂ 3).toRingHom = (aeval (Fin.cons t v)).toRingHom from
    RingHom.congr_fun he p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [e, finSuccEquiv_apply]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [e, finSuccEquiv_apply]

/-- In a one-parameter deformation of a moving surface the special sweep still
has a proper orbit-invariant containing divisor. Removing the largest power of
the deformation parameter keeps the specialized equation nonzero. It vanishes
on every point of the special fiber, including points on nonreduced charts. -/
theorem exists_specialized_orbit_divisor (z : ℂ) (hz : Transcendental ℚ z)
    {S L : Type} [CommRing S] [IsDomain S] [Field L] [Algebra ℂ S] [Algebra ℂ L]
    (j : S →ₐ[ℂ] L) (hj : Function.Injective j) (hdim : Algebra.trdeg ℂ L < 4)
    (t : S) (ht : t ≠ 0) (u : Fin 3 → S) :
    ∃ H : MvPolynomial (Fin 3) ℂ,
      eval₂Hom (complexScalars z hz) complexProjection H ≠ 0 ∧
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (r : A), r^3 = 1 →
        ∀ v : Fin 3 → A, aeval (rotate r v) H = aeval v H) ∧
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (s : S →ₐ[ℂ] A), s t = 0 →
        aeval (s ∘ u) H = 0 := by
  have hdep : ¬AlgebraicIndependent ℂ (Fin.cons t (u^3)) := fun h =>
    (not_le_of_gt hdim) (by simpa using (h.map' hj).cardinalMk_le_trdeg)
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨p, hpzero, hp⟩ := hdep
  let P := finSuccEquiv ℂ 3 p
  have hP : P ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv ℂ 3).injective).mpr hp
  obtain ⟨Q,e,hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  simp only [map_zero, sub_zero, Polynomial.X_dvd_iff] at e hQ
  let f := (aeval (u^3) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] S).toRingHom
  let ev := Polynomial.eval₂RingHom f t
  have hval : ev P = 0 := (eval_parameter t (u^3) p).trans hpzero
  rw [e,map_mul,map_pow] at hval
  have van : ev Q = 0 := (mul_eq_zero.mp hval).resolve_left (pow_ne_zero _ (by simpa [ev] using ht))
  refine ⟨expand 3 (Q.coeff 0), ?_, ?_, ?_⟩
  · let : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
    intro he
    have h := (complexProjection_independent z hz).eq_zero_of_aeval_eq_zero _ he
    exact hQ ((expand_injective (by decide : 0 < 3)) (h.trans (map_zero _).symm))
  · intro A _ _ r hr v
    simp only [aeval_expand, rotate_cube hr v]
  · intro A _ _ s hs
    have h := congrArg s van
    change s.toRingHom (Q.eval₂ f t) = s 0 at h
    rw [Polynomial.hom_eval₂, show s.toRingHom t = 0 from hs, Polynomial.eval₂_at_zero, map_zero s] at h
    change s (aeval (u^3) (Q.coeff 0)) = 0 at h
    rw [MvPolynomial.comp_aeval_apply] at h
    have he : (s ∘ u)^3 = fun i => s ((u^3) i) := by
      funext i
      simp [Pi.pow_apply]
    rwa [aeval_expand, he]

/-- One equation works for every component of a finite union of moving surfaces. -/
theorem exists_common_orbit_divisor {ι : Type} [Fintype ι] (z : ℂ) (hz : Transcendental ℚ z)
    (K L : ι → Type) [∀ i, Field (K i)] [∀ i, Field (L i)]
    [∀ i, Algebra ℂ (K i)] [∀ i, Algebra ℂ (L i)] [∀ i, Algebra (K i) (L i)]
    [∀ i, IsScalarTower ℂ (K i) (L i)] (hb : ∀ i, Algebra.trdeg ℂ (K i) ≤ 1)
    (hf : ∀ i, Algebra.trdeg (K i) (L i) ≤ 1) (u : ∀ i, Fin 3 → L i) :
    ∃ H : MvPolynomial (Fin 3) ℂ,
      eval₂Hom (complexScalars z hz) complexProjection H ≠ 0 ∧
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (r : A), r^3 = 1 →
        ∀ v : Fin 3 → A, aeval (rotate r v) H = aeval v H) ∧ ∀ i, aeval (u i) H = 0 := by
  classical
  choose P hP hrot hzero using fun i => exists_orbit_divisor z hz (K i) (L i) (hb i) (hf i) (u i)
  refine ⟨∏ i, P i, ?_, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hP i
  · intro A _ _ r hr v
    simp only [map_prod, hrot _ A r hr v]
  · intro i
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i)

end CycleQ2MovingCurveDivisor

namespace CycleQ2MovingCurveDivisor
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2ProtectedWeightedResidue (E t)
open CycleQ2ProtectedWeightedSupport (B genericPoint residueCoefficient coord)
open CycleQ2PencilAlgebraicDescent (complexScalars extendedSpatialForm)

attribute [local instance 2100] Algebra.toSMul
section NormalChart
variable (M : Type) [Field M] [Algebra E M] [Algebra ℂ M]

private def includeOriginal : B →+* M := (algebraMap E M).comp genericPoint.toRingHom

/-- The original normal chart with the constants of the chosen geometric point. -/
def normalChart : Subalgebra ℂ M := Algebra.adjoin ℂ (Set.range (includeOriginal M))

def chartElement (b : B) : normalChart M :=
  ⟨includeOriginal M b, Algebra.subset_adjoin (Set.mem_range_self _)⟩

def chartProjection (i : Fin 3) : normalChart M := chartElement M (coord (![1,2,3] i))

private theorem projection_at_point : (normalChart M).val ∘ chartProjection M =
    algebraMap E M ∘ projection := by
  funext i
  fin_cases i <;> rfl

def divisorEquation (H : MvPolynomial (Fin 3) ℂ) : normalChart M := aeval (chartProjection M) H

theorem equation_at_point (H : MvPolynomial (Fin 3) ℂ) :
    (normalChart M).val (divisorEquation M H) = aeval (algebraMap E M ∘ projection) H := by
  rw [divisorEquation, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f : Fin 3 → M => aeval f H) (projection_at_point M)

/-- The spatial pole-three residue, regular where the normal derivative is inverted. -/
def regularResidue : deRhamModule ℂ (normalChart M) 3 :=
  chartElement M residueCoefficient • exteriorPower.ιMulti (normalChart M) 3
    (fun i => KaehlerDifferential.D ℂ (normalChart M) (chartProjection M i))

theorem residue_at_point : deRhamMap (normalChart M).val 3 (regularResidue M) =
    extendedSpatialForm ℂ M := by
  rw [regularResidue, deRhamMap_smul, extendedSpatialForm]
  have hc : (normalChart M).val (chartElement M residueCoefficient) =
      algebraMap E M (CycleQ2ProtectedWeightedResidue.weightedNormalSource /
        (2 * CycleQ2ProtectedWeightedResidue.jet 1 CycleQ2ProtectedWeightedResidue.Fnum)) :=
    congrArg (algebraMap E M) CycleQ2ProtectedWeightedSupport.generic_residueCoefficient
  rw [hc]
  congr 1
  apply Subtype.ext
  simp [ExteriorAlgebra.ιMulti_apply, deRhamAlgMap_ι, kaehlerMap_D, Matrix.vecTail]
  rfl

/-- Exactness on the actual principal complement of the proposed equation. -/
def BoundaryOff (H : MvPolynomial (Fin 3) ℂ) : Prop :=
  let s := divisorEquation M H
  deRhamMap (IsScalarTower.toAlgHom ℂ (normalChart M) (Localization.Away s)) 3
    (regularResidue M) ∈ LinearMap.range (deRhamDiff ℂ (Localization.Away s) 2)

theorem boundary_at_point (H : MvPolynomial (Fin 3) ℂ)
    (hH : aeval (algebraMap E M ∘ projection) H ≠ 0) (h : BoundaryOff M H) :
    ∃ η, deRhamDiff ℂ M 2 η = extendedSpatialForm ℂ M := by
  let s := divisorEquation M H
  let ev := (normalChart M).val
  have hu : IsUnit (ev s) := isUnit_iff_ne_zero.mpr (by rwa [equation_at_point])
  let f : Localization.Away s →ₐ[ℂ] M := IsLocalization.Away.liftAlgHom s hu
  let i := IsScalarTower.toAlgHom ℂ (normalChart M) (Localization.Away s)
  have he : f.comp i = ev := by
    apply AlgHom.ext
    exact IsLocalization.Away.lift_eq (S := Localization.Away s) s (g := ev.toRingHom) hu
  obtain ⟨η, hη⟩ := h
  refine ⟨deRhamMap f 2 η, ?_⟩
  rw [← deRhamMap_diff, hη]
  change ((deRhamMap f 3).comp (deRhamMap i 3)) _ = _
  rw [← deRhamMap_comp, he]
  exact residue_at_point M

end NormalChart


/-- If the equation pulls back to zero on an affine surface chart, the closure of
its image also misses the principal open. This includes limit points of the sweep. -/
private theorem closure_misses_basicOpen {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (s : R) (hs : f s = 0) :
    Disjoint (closure (Set.range (PrimeSpectrum.comap f)))
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)) := by
  apply Set.disjoint_left.mpr
  have hsub : Set.range (PrimeSpectrum.comap f) ⊆ (PrimeSpectrum.basicOpen s : Set _)ᶜ := by
    rintro _ ⟨p, rfl⟩ h
    exact h (show f s ∈ p.asIdeal from hs ▸ p.asIdeal.zero_mem)
  exact fun _ hx => (closure_minimal hsub (PrimeSpectrum.basicOpen s).isOpen.isClosed_compl) hx

/-- For affine charts of finitely many moving surfaces on the normal chart,
a single principal open contains the protected point and avoids the closure of
each image. The equation has the same value on all order-three translates. -/
theorem exists_sweep_complement {ι : Type} [Fintype ι] (z : ℂ) (hz : Transcendental ℚ z)
    (K L S : ι → Type) [∀ i, Field (K i)] [∀ i, Field (L i)] [∀ i, CommRing (S i)]
    [∀ i, Algebra ℂ (K i)] [∀ i, Algebra ℂ (L i)] [∀ i, Algebra ℂ (S i)]
    [∀ i, Algebra (K i) (L i)] [∀ i, IsScalarTower ℂ (K i) (L i)]
    (hb : ∀ i, Algebra.trdeg ℂ (K i) ≤ 1) (hf : ∀ i, Algebra.trdeg (K i) (L i) ≤ 1)
    (j : ∀ i, S i →ₐ[ℂ] L i) (hj : ∀ i, Function.Injective (j i)) :
    letI : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
    ∀ f : ∀ i, normalChart (AlgebraicClosure E) →ₐ[ℂ] S i,
    ∃ H : MvPolynomial (Fin 3) ℂ,
      (normalChart (AlgebraicClosure E)).val (divisorEquation (AlgebraicClosure E) H) ≠ 0 ∧
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (r : A), r^3 = 1 →
        ∀ v : Fin 3 → A, aeval (rotate r v) H = aeval v H) ∧
      ∀ i, Disjoint (closure (Set.range (PrimeSpectrum.comap (f i).toRingHom)))
        (PrimeSpectrum.basicOpen (divisorEquation (AlgebraicClosure E) H) : Set _) := by
  let : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
  intro f
  let v i := (j i).comp (f i)
  obtain ⟨H, hH, hrot, hzero⟩ := exists_common_orbit_divisor z hz K L hb hf
    (fun i => v i ∘ chartProjection (AlgebraicClosure E))
  refine ⟨H, ?_, hrot, fun i => closure_misses_basicOpen _ _ ?_⟩
  · rw [equation_at_point]
    exact hH
  · apply hj i
    rw [map_zero]
    change v i (aeval _ H) = 0
    rw [MvPolynomial.comp_aeval_apply]
    exact hzero i

/-- Off-divisor vanishing of the explicit normal-chart residue on one complex fiber
gives the protected certificate. -/
theorem certificate_of_boundary_off (z : ℂ) (hz : Transcendental ℚ z)
    (H : MvPolynomial (Fin 3) ℂ) (hH : H ≠ 0)
    (h : letI : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
         BoundaryOff (AlgebraicClosure E) H) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  let : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
  apply CycleQ2PencilAlgebraicDescent.certificate_of_complex_fiber_boundary z hz
  apply boundary_at_point _ H _ h
  exact fun hzero => hH ((complexProjection_independent z hz).eq_zero_of_aeval_eq_zero _ hzero)

end CycleQ2MovingCurveDivisor

#print axioms CycleQ2MovingCurveDivisor.seed_curve_not_on_fiber
#print axioms CycleQ2MovingCurveDivisor.exists_sweep_complement
#print axioms CycleQ2MovingCurveDivisor.certificate_of_boundary_off

#print axioms CycleQ2MovingCurveDivisor.exists_specialized_orbit_divisor

#print axioms CycleQ2MovingCurveDivisor.equation_ne_shifted_cube
