import Proposal.QcrMonomials
import Proposal.QcrEtaleCharts
import Proposal.QcrHodgeFrame
import Proposal.QcrCartierLift
import Proposal.QcrFermatWilson
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Comparison of the two Fermat chart presentations

The coordinate maps below identify the implicit-coordinate localization used in
the Fermat calculation with the derivative localization used by the family.
The monomial and orbit Griffiths cocycles and closed Cartier lifts agree under
these maps. The signed diagonal of Fermat eigenvalues represents `cartierOnH1`
and has unit determinant for every prime congruent to one modulo six. Laurent
homotopies establish the ambient projective vanishing in degrees two and three.
The full character-sector spanning theorem remains to be established.
-/

set_option autoImplicit false

noncomputable section

namespace QcrFermatCartier

open MvPolynomial QcrMonomials QcrEtaleCharts QcrHodgeFrame QcrCartierLift
open QcrFermatWilson HodgeComputer.CechDeRham
open scoped BigOperators

section NormalAndCalabiYau

/-- The character on numerator polynomials includes the determinant twist of the residue form. -/
def numeratorCharacter : H →* ℤˣ where
  toFun g := pairParity g.1.1.1
  map_one' := rfl
  map_mul' g h := map_mul pairParity g.1.1.1 h.1.1.1

theorem numeratorCharacter_eq_ambientDet_mul_chi (g : H) :
    numeratorCharacter g = ambientDet g * chi g := by
  change pairParity g.1.1.1 = (pairParity g.1.1.1 * chi g) * chi g
  rw [mul_assoc, Int.units_mul_self, mul_one]

theorem numeratorCharacter_tau : numeratorCharacter tau = -1 := rfl

/-- The five paired signs and exchanges omit the odd-parity coset of the actual group. -/
theorem tau_not_mem_five_generator_closure :
    tau ∉ Subgroup.closure ({s0, s1, s2, sigma0, sigma1} : Set H) := by
  have hle : Subgroup.closure ({s0, s1, s2, sigma0, sigma1} : Set H) ≤
      numeratorCharacter.ker := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact show numeratorCharacter _ = 1 from rfl
  intro ht
  exact (by decide : numeratorCharacter tau ≠ 1) (hle ht)

section JacobianKernel

universe u
variable {R : Type u} [CommRing R]

private theorem homogeneousComponent_mul_homogeneous
    (P Q : MvPolynomial (Fin 6) R) (m n : ℕ) (hQ : Q.IsHomogeneous n) :
    homogeneousComponent (m + n) (P * Q) = homogeneousComponent m P * Q := by
  induction P using MvPolynomial.induction_on' with
  | monomial e r =>
    have he := isHomogeneous_monomial (σ := Fin 6) r (d := e) rfl
    simp only [homogeneousComponent_of_mem (he.mul hQ),
      homogeneousComponent_of_mem he, ite_mul, zero_mul, Nat.add_right_cancel_iff]
  | add P P' hP hP' =>
    rw [add_mul, map_add, map_add, add_mul, hP, hP']

/-- In degree six, every element of the Jacobian ideal has linear polynomial coefficients. -/
theorem jacobian_degreeSix_linear_representation (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6) (hJ : P ∈ jacobianIdeal F) :
    ∃ Q : Fin 6 → MvPolynomial (Fin 6) R,
      (∀ k, (Q k).IsHomogeneous 1) ∧ P = ∑ k, Q k * pderiv k F := by
  obtain ⟨Q, hQ⟩ := (Submodule.mem_span_range_iff_exists_fun
    (MvPolynomial (Fin 6) R)).mp hJ
  refine ⟨fun k ↦ homogeneousComponent 1 (Q k),
    fun k ↦ homogeneousComponent_isHomogeneous 1 (Q k), ?_⟩
  have h := congrArg (homogeneousComponent 6) hQ
  simp only [smul_eq_mul, map_sum, homogeneousComponent_eq_self hP] at h
  simp only [homogeneousComponent_mul_homogeneous _ _ 1 5 hF.pderiv] at h
  exact h.symm

/-- A linear polynomial multiple of a partial derivative has zero Griffiths class. -/
theorem gammaH1_linearJacobian_eq_zero (F Q : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hQ : Q.IsHomogeneous 1) (k : Fin 6) :
    gammaH1 F hF (Q * pderiv k F) (hQ.mul hF.pderiv) = 0 := by
  apply (mkH1Omega3_eq_zero_iff _ _).mpr
  refine ⟨jacobianPrimitive F Q k, ?_⟩
  funext ia jb
  exact (gamma_jacobian_coboundary F Q hF hQ k ia jb).symm

/-- Jacobian-ideal membership implies vanishing in actual Čech cohomology. -/
theorem gammaH1_eq_zero_of_mem_jacobian (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6) (hJ : P ∈ jacobianIdeal F) :
    gammaH1 F hF P hP = 0 := by
  obtain ⟨Q, hQ, hPQ⟩ := jacobian_degreeSix_linear_representation F P hF hP hJ
  refine (gammaH1_congr F hF hPQ hP (hPQ ▸ hP)).trans ?_
  rw [gammaH1_sum F hF Finset.univ (fun k ↦ Q k * pderiv k F)
    (fun k ↦ (hQ k).mul hF.pderiv)]
  exact Finset.sum_eq_zero fun k _ ↦ gammaH1_linearJacobian_eq_zero F (Q k) hF (hQ k) k

/-- The degree-two Koszul cycle of a projective vector field has an explicit
linear Euler lift, obtained by dividing its divergence by six. -/
theorem homogeneous_bivector_euler_lift (h6 : IsUnit (6 : R))
    (B : Fin 6 → Fin 6 → MvPolynomial (Fin 6) R)
    (hB : ∀ i j, (B i j).IsHomogeneous 2)
    (hskew : ∀ i j, B i j = -B j i)
    (hcycle : ∀ i j k, X i * B j k - X j * B i k + X k * B i j = 0) :
    ∃ Q : Fin 6 → MvPolynomial (Fin 6) R,
      (∀ k, (Q k).IsHomogeneous 1) ∧ ∀ i k, B i k = X i * Q k - X k * Q i := by
  classical
  let S (k : Fin 6) := ∑ j, pderiv j (B j k)
  have hS (k : Fin 6) : (S k).IsHomogeneous 1 :=
    IsHomogeneous.sum Finset.univ _ 1 fun j _ ↦ (hB j k).pderiv
  have hanti (i : Fin 6) : (∑ j, pderiv j (B i j)) = -S i := by
    calc
      _ = ∑ j, -pderiv j (B j i) := by
        apply Finset.sum_congr rfl
        intro j _
        exact (congrArg (pderiv j) (hskew i j)).trans (map_neg _ _)
      _ = _ := by rw [Finset.sum_neg_distrib]
  have hc (i k : Fin 6) : X i * S k - X k * S i = (6 : R) • B i k := by
    have hd : ∑ j, pderiv j (X i * B j k - X j * B i k + X k * B i j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦
        (congrArg (pderiv j) (hcycle i j k)).trans (map_zero _)
    simp only [map_add, map_sub, pderiv_mul, pderiv_X, Pi.single_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
      (hB i k).sum_X_mul_pderiv, hanti, nsmul_eq_mul, Nat.cast_ofNat] at hd
    change X i * S k - X k * S i = _
    simp only [smul_eq_C_mul, map_ofNat]
    linear_combination hd
  refine ⟨fun k ↦ (↑h6.unit⁻¹ : R) • S k, fun k ↦ ?_, fun i k ↦ ?_⟩
  · simpa only [smul_eq_C_mul] using (hS k).C_mul (↑h6.unit⁻¹ : R)
  · rw [mul_smul_comm, mul_smul_comm, ← smul_sub, hc, smul_smul, h6.val_inv_mul, one_smul]

end JacobianKernel

section LocalNormalSequence

universe u
variable {R : Type u} [CommRing R]

private theorem derivation_gradient_zero {A : Type u} [CommRing A] [Algebra R A]
    (z g : Fin 6 → A)
    (hg : ∑ k, g k • KaehlerDifferential.D R A (z k) = 0)
    (D : Derivation R A A) : ∑ k, g k * D (z k) = 0 := by
  have h := congrArg D.liftKaehlerDifferential hg
  simpa only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    smul_eq_mul, map_zero] using h

private theorem derivation_components_iff {A : Type u} [CommRing A] [Algebra R A]
    (z g : Fin 6 → A) (ia : ChartIdx)
    (b : Module.Basis (EtaleCoord ia) A (KaehlerDifferential R A))
    (hb : ∀ k, b k = KaehlerDifferential.D R A (z k.1))
    (ha : z ia.1.2 = 1) (hi : IsUnit (g ia.1.1))
    (hg : ∑ k, g k • KaehlerDifferential.D R A (z k) = 0) (v : Fin 6 → A) :
    (v ia.1.2 = 0 ∧ ∑ k, g k * v k = 0) ↔
      ∃! D : Derivation R A A, ∀ k, D (z k) = v k := by
  classical
  constructor
  · rintro ⟨hva, hvg⟩
    let D := KaehlerDifferential.linearMapEquivDerivation R A
      (b.constr A fun k ↦ v k.1)
    have he (k : Fin 6) (hk : k ≠ ia.1.1) : D (z k) = v k := by
      by_cases hka : k = ia.1.2
      · subst k
        rw [ha, D.map_one_eq_zero, hva]
      · change (b.constr A fun k ↦ v k.1) (KaehlerDifferential.D R A (z k)) = v k
        rw [← hb ⟨k, hka, hk⟩, Module.Basis.constr_basis]
    have hdg := derivation_gradient_zero z g hg D
    have hd : ∀ k, D (z k) = v k := by
      intro k
      by_cases hk : k = ia.1.1
      · subst k
        have hsum : ∑ k, g k * (D (z k) - v k) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, hdg, hvg, sub_self]
        have hs : ∑ k, g k * (D (z k) - v k) =
            g ia.1.1 * (D (z ia.1.1) - v ia.1.1) := by
          apply Finset.sum_eq_single ia.1.1
          · intro j _ hj
            rw [he j hj, sub_self, mul_zero]
          · simp
        exact sub_eq_zero.mp (hi.mul_right_eq_zero.mp (hs.symm.trans hsum))
      · exact he k hk
    refine ⟨D, hd, ?_⟩
    intro D' hD'
    apply (KaehlerDifferential.linearMapEquivDerivation R A).symm.injective
    apply b.ext
    intro k
    change D'.liftKaehlerDifferential (b k) = D.liftKaehlerDifferential (b k)
    rw [hb, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, hD', hd]
  · rintro ⟨D, hD, _⟩
    constructor
    · rw [← hD, ha, D.map_one_eq_zero]
    · simpa only [hD] using derivation_gradient_zero z g hg D

private theorem chart_gradient_zero (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    ∑ k, aeval (etaleCoord F ia) (pderiv k F) •
      KaehlerDifferential.D R (etaleChartRing F ia) (etaleCoord F ia k) = 0 := by
  rw [← differential_aeval_eq_sum, etaleCoord_eval, etaleChart_equation, map_zero]

/-- Normalized six-component vectors satisfying the normal equation are exactly
the tangent derivations on a Jacobian chart. -/
theorem chart_tangent_components_iff (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (v : Fin 6 → etaleChartRing F ia) :
    (v ia.1.2 = 0 ∧ ∑ k, aeval (etaleCoord F ia) (pderiv k F) * v k = 0) ↔
      ∃! D : Derivation R (etaleChartRing F ia) (etaleChartRing F ia),
        ∀ k, D (etaleCoord F ia k) = v k := by
  apply derivation_components_iff _ _ ia (chartKaehlerBasis F ia)
  · intro k
    rw [chartKaehlerBasis_apply]
    congr 1
    change _ = etaleChartMap F ia (dehomog ia.1.2 (X k.1))
    rw [dehomog_X_ne ia.1.2 ⟨k.1, k.2.1⟩]
  · exact etaleCoord_normalized F ia
  · exact etale_partial_unit F ia
  · exact chart_gradient_zero F ia

/-- The same tangent-vector description on the actual pairwise overlap rings. -/
theorem overlap_tangent_components_iff (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (v : Fin 6 → overlapRing F ia jb) :
    (v ia.1.2 = 0 ∧ ∑ k, aeval (overlapCoord F ia jb) (pderiv k F) * v k = 0) ↔
      ∃! D : Derivation R (overlapRing F ia jb) (overlapRing F ia jb),
        ∀ k, D (overlapCoord F ia jb k) = v k := by
  apply derivation_components_iff _ _ ia (overlapKaehlerBasis F ia jb)
    (overlapKaehlerBasis_apply F ia jb)
  · rw [← resLeft_coord, etaleCoord_normalized, map_one]
  · rw [← resLeft_eval]
    exact (etale_partial_unit F ia).map (resLeft F ia jb)
  · exact (coordinateDifferentialMap_apply _ _).symm.trans
      (overlap_gradient_differential F ia jb)

/-- Local sections of the ambient projective tangent bundle, in the normalization
where coordinate `ia.1.2` is one. -/
def chartProjectiveTangent (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Submodule (etaleChartRing F ia) (Fin 6 → etaleChartRing F ia) :=
  LinearMap.ker (LinearMap.proj ia.1.2)

/-- The local normal map is evaluation of the gradient on a projective tangent vector. -/
def chartNormalMap (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    chartProjectiveTangent F ia →ₗ[etaleChartRing F ia] etaleChartRing F ia where
  toFun v := ∑ k, aeval (etaleCoord F ia) (pderiv k F) * v.1 k
  map_add' v w := by simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- A tangent derivation determines a normalized projective tangent vector. -/
def chartTangentInclusion (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Derivation R (etaleChartRing F ia) (etaleChartRing F ia) →ₗ[etaleChartRing F ia]
      chartProjectiveTangent F ia where
  toFun D := ⟨fun k ↦ D (etaleCoord F ia k), by
    change D (etaleCoord F ia ia.1.2) = 0
    rw [etaleCoord_normalized, D.map_one_eq_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chartTangentInclusion_injective (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Function.Injective (chartTangentInclusion F ia) := by
  intro D E h
  apply (KaehlerDifferential.linearMapEquivDerivation R (etaleChartRing F ia)).symm.injective
  apply (chartKaehlerBasis F ia).ext
  intro k
  have hb : chartKaehlerBasis F ia k =
      KaehlerDifferential.D R (etaleChartRing F ia) (etaleCoord F ia k.1) := by
    rw [chartKaehlerBasis_apply]
    congr 1
    change _ = etaleChartMap F ia (dehomog ia.1.2 (X k.1))
    rw [dehomog_X_ne ia.1.2 ⟨k.1, k.2.1⟩]
  change D.liftKaehlerDifferential _ = E.liftKaehlerDifferential _
  rw [hb, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D]
  exact congrArg (fun v : chartProjectiveTangent F ia ↦ v.1 k.1) h

/-- Exactness of the normal sequence on an actual Jacobian chart. -/
theorem chartNormal_exact (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    LinearMap.ker (chartNormalMap F ia) = LinearMap.range (chartTangentInclusion F ia) := by
  ext v
  constructor
  · intro hv
    obtain ⟨D, hD, _⟩ := (chart_tangent_components_iff F ia v.1).mp ⟨v.2, hv⟩
    exact ⟨D, Subtype.ext (funext hD)⟩
  · rintro ⟨D, rfl⟩
    exact derivation_gradient_zero _ _ (chart_gradient_zero F ia) D

/-- The selected invertible partial derivative splits the local normal map. -/
theorem chartNormal_surjective (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Function.Surjective (chartNormalMap F ia) := by
  classical
  intro P
  let u := (etale_partial_unit F ia).unit
  let v : Fin 6 → etaleChartRing F ia :=
    fun k ↦ if k = ia.1.1 then (↑u⁻¹ : etaleChartRing F ia) * P else 0
  refine ⟨⟨v, ?_⟩, ?_⟩
  · change v ia.1.2 = 0
    simp only [v, ite_eq_right ia.2.symm]
  · change (∑ k, aeval (etaleCoord F ia) (pderiv k F) * v k) = P
    simp only [v, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← (etale_partial_unit F ia).unit_spec, ← mul_assoc, Units.mul_inv, one_mul]

/-- The Euler vector field embeds scalars into the six projective components. -/
def chartEulerInclusion (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    etaleChartRing F ia →ₗ[etaleChartRing F ia] (Fin 6 → etaleChartRing F ia) :=
  LinearMap.toSpanSingleton (etaleChartRing F ia) _ (etaleCoord F ia)

/-- Subtracting the Euler component gives the normalized projective tangent vector. -/
def chartEulerProjection (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    (Fin 6 → etaleChartRing F ia) →ₗ[etaleChartRing F ia] chartProjectiveTangent F ia where
  toFun v := ⟨fun k ↦ v k - v ia.1.2 * etaleCoord F ia k, by
    change v ia.1.2 - v ia.1.2 * etaleCoord F ia ia.1.2 = 0
    rw [etaleCoord_normalized, mul_one, sub_self]⟩
  map_add' v w := by
    apply Subtype.ext
    funext k
    change (v k + w k) - (v ia.1.2 + w ia.1.2) * etaleCoord F ia k =
      (v k - v ia.1.2 * etaleCoord F ia k) + (w k - w ia.1.2 * etaleCoord F ia k)
    ring
  map_smul' c v := by
    apply Subtype.ext
    funext k
    change c * v k - (c * v ia.1.2) * etaleCoord F ia k =
      c * (v k - v ia.1.2 * etaleCoord F ia k)
    ring

theorem chartEulerInclusion_injective (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Function.Injective (chartEulerInclusion F ia) := by
  intro c d h
  have ha := congrFun h ia.1.2
  change c * etaleCoord F ia ia.1.2 = d * etaleCoord F ia ia.1.2 at ha
  simpa only [etaleCoord_normalized, mul_one] using ha

/-- Exactness of the local Euler sequence. -/
theorem chartEuler_exact (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    LinearMap.ker (chartEulerProjection F ia) = LinearMap.range (chartEulerInclusion F ia) := by
  ext v
  constructor
  · intro hv
    refine ⟨v ia.1.2, ?_⟩
    funext k
    have h := congrArg (fun w : chartProjectiveTangent F ia ↦ w.1 k) hv
    exact (sub_eq_zero.mp h).symm
  · rintro ⟨c, rfl⟩
    apply Subtype.ext
    funext k
    change c * etaleCoord F ia k -
      (c * etaleCoord F ia ia.1.2) * etaleCoord F ia k = 0
    rw [etaleCoord_normalized, mul_one, sub_self]

theorem chartEulerProjection_surjective (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Function.Surjective (chartEulerProjection F ia) := by
  intro v
  refine ⟨v.1, Subtype.ext (funext fun k ↦ ?_)⟩
  change v.1 k - v.1 ia.1.2 * etaleCoord F ia k = v.1 k
  rw [show v.1 ia.1.2 = 0 from v.2, zero_mul, sub_zero]

/-- The homogeneous Euler relation makes the normal map independent of the Euler component. -/
theorem chartNormalMap_euler (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia : ChartIdx) (v : Fin 6 → etaleChartRing F ia) :
    chartNormalMap F ia (chartEulerProjection F ia v) =
      ∑ k, aeval (etaleCoord F ia) (pderiv k F) * v k := by
  have he : ∑ k, etaleCoord F ia k * aeval (etaleCoord F ia) (pderiv k F) = 0 := by
    have h := congrArg (aeval (etaleCoord F ia)) hF.sum_X_mul_pderiv
    simpa only [map_sum, map_mul, aeval_X, map_nsmul, etaleCoord_eval,
      etaleChart_equation, smul_zero] using h
  change (∑ k, aeval (etaleCoord F ia) (pderiv k F) *
    (v k - v ia.1.2 * etaleCoord F ia k)) = _
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hs : (∑ k, aeval (etaleCoord F ia) (pderiv k F) *
      (v ia.1.2 * etaleCoord F ia k)) =
      v ia.1.2 * ∑ k, etaleCoord F ia k * aeval (etaleCoord F ia) (pderiv k F) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hs, he, mul_zero, sub_zero]

end LocalNormalSequence

section CalabiYauPairing

universe u
variable {R : Type u} [CommRing R]

private def scalarEquivOfUnique {A M : Type u} [CommRing A]
    [AddCommGroup M] [Module A M] (ω : M)
    (hω : ∀ η : M, ∃! c : A, η = c • ω) : M ≃ₗ[A] A :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton A M ω) ⟨by
    intro x y hxy
    exact (hω (x • ω)).unique rfl hxy,
    fun η ↦ let ⟨c, hc, _⟩ := hω η; ⟨c, hc.symm⟩⟩).symm

/-- The Calabi–Yau form identifies local top forms with their scalar coefficients. -/
def chartCYScalarEquiv (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    deRhamModule R (etaleChartRing F ia) 4 ≃ₗ[etaleChartRing F ia] etaleChartRing F ia :=
  scalarEquivOfUnique (omegaCYChart F ia) (omegaCYChart_unique F ia)

/-- The same scalar identification on the actual pairwise overlap ring. -/
def overlapCYScalarEquiv (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    deRhamModule R (overlapRing F ia jb) 4 ≃ₗ[overlapRing F ia jb] overlapRing F ia jb :=
  scalarEquivOfUnique (deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia))
    (omegaCYOverlap_unique F ia jb)

private theorem wedge31_bijective {A M I : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [Fintype I] (b : Module.Basis I A M)
    (hb : Fintype.card I = 4) (vol : ⋀[A]^4 M ≃ₗ[A] A) :
    Function.Bijective ((exteriorPower.wedge A M 3 1).compr₂ vol.toLinearMap) := by
  by_cases hA : Subsingleton A
  · let := hA
    let : Subsingleton (⋀[A]^3 M) := Module.subsingleton A _
    exact Function.bijective_of_subsingleton' _
  let : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  let : Module.Free A M := Module.Free.of_basis b
  let : Module.Finite A M := Module.Finite.of_basis b
  have hr : Module.finrank A M = 4 := (Module.finrank_eq_card_basis b).trans hb
  suffices ∀ (n : ℕ) (hn : Module.finrank A M = n) (v : ⋀[A]^n M ≃ₗ[A] A)
      (h : 3 + 1 = n),
      Function.Bijective ((exteriorPower.wedge A M 3 1).compr₂ (h.symm ▸ v.toLinearMap)) by
    exact this 4 hr vol rfl
  intro n hn v h
  subst n
  exact LinearMap.IsPerfPair.bijective_left (exteriorPower.wedgePairing v h)

/-- Pairing a three-form with a one-form against the local Calabi–Yau volume. -/
def chartCYThreeEquiv (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    deRhamModule R (etaleChartRing F ia) 3 ≃ₗ[etaleChartRing F ia]
      Module.Dual (etaleChartRing F ia) (deRhamModule R (etaleChartRing F ia) 1) :=
  LinearEquiv.ofBijective
    ((exteriorPower.wedge (etaleChartRing F ia)
      (KaehlerDifferential R (etaleChartRing F ia)) 3 1).compr₂
        (chartCYScalarEquiv F ia).toLinearMap)
    (wedge31_bijective (chartKaehlerBasis F ia) (card_etaleCoord ia) (chartCYScalarEquiv F ia))

/-- The Calabi–Yau perfect pairing on actual pairwise overlaps. -/
def overlapCYThreeEquiv (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    deRhamModule R (overlapRing F ia jb) 3 ≃ₗ[overlapRing F ia jb]
      Module.Dual (overlapRing F ia jb) (deRhamModule R (overlapRing F ia jb) 1) :=
  LinearEquiv.ofBijective
    ((exteriorPower.wedge (overlapRing F ia jb)
      (KaehlerDifferential R (overlapRing F ia jb)) 3 1).compr₂
        (overlapCYScalarEquiv F ia jb).toLinearMap)
    (wedge31_bijective (overlapKaehlerBasis F ia jb) (card_etaleCoord ia)
      (overlapCYScalarEquiv F ia jb))

/-- Three-forms are tangent derivations on each étale chart. -/
def chartCYTangentEquiv (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    deRhamModule R (etaleChartRing F ia) 3 ≃ₗ[etaleChartRing F ia]
      Derivation R (etaleChartRing F ia) (etaleChartRing F ia) :=
  ((chartCYThreeEquiv F ia).trans
    (exteriorPower.oneEquiv (etaleChartRing F ia)
      (KaehlerDifferential R (etaleChartRing F ia))).symm.dualMap).trans
        (KaehlerDifferential.linearMapEquivDerivation R (etaleChartRing F ia))

/-- Three-forms are tangent derivations on each actual pairwise overlap. -/
def overlapCYTangentEquiv (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    deRhamModule R (overlapRing F ia jb) 3 ≃ₗ[overlapRing F ia jb]
      Derivation R (overlapRing F ia jb) (overlapRing F ia jb) :=
  ((overlapCYThreeEquiv F ia jb).trans
    (exteriorPower.oneEquiv (overlapRing F ia jb)
      (KaehlerDifferential R (overlapRing F ia jb))).symm.dualMap).trans
        (KaehlerDifferential.linearMapEquivDerivation R (overlapRing F ia jb))

theorem chartCYScalarEquiv_spec (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (ω : deRhamModule R (etaleChartRing F ia) 4) :
    ω = chartCYScalarEquiv F ia ω • omegaCYChart F ia :=
  ((chartCYScalarEquiv F ia).symm_apply_apply ω).symm

theorem overlapCYScalarEquiv_spec (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (ω : deRhamModule R (overlapRing F ia jb) 4) :
    ω = overlapCYScalarEquiv F ia jb ω • deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia) :=
  ((overlapCYScalarEquiv F ia jb).symm_apply_apply ω).symm

theorem overlapCYScalarEquiv_volume (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    overlapCYScalarEquiv F ia jb (deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia)) = 1 := by
  have h := (overlapCYScalarEquiv F ia jb).apply_symm_apply 1
  change overlapCYScalarEquiv F ia jb
    ((1 : overlapRing F ia jb) • deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia)) = 1 at h
  simpa only [one_smul] using h

theorem chartCYScalarEquiv_resLeft (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (ω : deRhamModule R (etaleChartRing F ia) 4) :
    overlapCYScalarEquiv F ia jb (deRhamMap (resLeft F ia jb) 4 ω) =
      resLeft F ia jb (chartCYScalarEquiv F ia ω) := by
  apply (omegaCYOverlap_unique F ia jb (deRhamMap (resLeft F ia jb) 4 ω)).unique
  · exact overlapCYScalarEquiv_spec F ia jb _
  · exact (congrArg (deRhamMap (resLeft F ia jb) 4)
      (chartCYScalarEquiv_spec F ia ω)).trans (deRhamMap_smul _ _ _ _)

theorem chartCYScalarEquiv_resRight (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx)
    (ω : deRhamModule R (etaleChartRing F jb) 4) :
    overlapCYScalarEquiv F ia jb (deRhamMap (resRight F hF ia jb) 4 ω) =
      resRight F hF ia jb (chartCYScalarEquiv F jb ω) := by
  apply (omegaCYOverlap_unique F ia jb (deRhamMap (resRight F hF ia jb) 4 ω)).unique
  · exact overlapCYScalarEquiv_spec F ia jb _
  · exact ((congrArg (deRhamMap (resRight F hF ia jb) 4)
      (chartCYScalarEquiv_spec F jb ω)).trans (deRhamMap_smul _ _ _ _)).trans
        (congrArg (fun η ↦ resRight F hF ia jb (chartCYScalarEquiv F jb ω) • η)
          (omegaCYChart_glue F hF ia jb).symm)

theorem chartCYTangentEquiv_apply (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (η : deRhamModule R (etaleChartRing F ia) 3) (x : etaleChartRing F ia) :
    chartCYTangentEquiv F ia η x = chartCYScalarEquiv F ia
      (deRhamWedge R (etaleChartRing F ia) 3 1 η
        ((exteriorPower.oneEquiv (etaleChartRing F ia)
          (KaehlerDifferential R (etaleChartRing F ia))).symm
            (KaehlerDifferential.D R (etaleChartRing F ia) x))) := rfl

theorem overlapCYTangentEquiv_apply (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (η : deRhamModule R (overlapRing F ia jb) 3) (x : overlapRing F ia jb) :
    overlapCYTangentEquiv F ia jb η x = overlapCYScalarEquiv F ia jb
      (deRhamWedge R (overlapRing F ia jb) 3 1 η
        ((exteriorPower.oneEquiv (overlapRing F ia jb)
          (KaehlerDifferential R (overlapRing F ia jb))).symm
            (KaehlerDifferential.D R (overlapRing F ia jb) x))) := rfl

private theorem deRhamMap_oneForm {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : A) :
    deRhamMap f 1 ((exteriorPower.oneEquiv A (KaehlerDifferential R A)).symm
        (KaehlerDifferential.D R A x)) =
      (exteriorPower.oneEquiv B (KaehlerDifferential R B)).symm
        (KaehlerDifferential.D R B (f x)) := by
  apply Subtype.ext
  simp only [deRhamMap_coe, exteriorPower.oneEquiv_symm_apply,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one, deRhamAlgMap_ι, kaehlerMap_D]

attribute [local irreducible] chartCYScalarEquiv overlapCYScalarEquiv
  chartCYThreeEquiv overlapCYThreeEquiv chartCYTangentEquiv overlapCYTangentEquiv
  deRhamMap deRhamWedge

/-- The Calabi–Yau tangent identification respects the left restriction. -/
theorem chartCYTangentEquiv_resLeft (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (η : deRhamModule R (etaleChartRing F ia) 3) (x : etaleChartRing F ia) :
    overlapCYTangentEquiv F ia jb (deRhamMap (resLeft F ia jb) 3 η)
        (resLeft F ia jb x) = resLeft F ia jb (chartCYTangentEquiv F ia η x) := by
  simp only [overlapCYTangentEquiv_apply, chartCYTangentEquiv_apply,
    ← deRhamMap_oneForm (resLeft F ia jb) x, ← deRhamMap_wedge]
  exact chartCYScalarEquiv_resLeft F ia jb _

/-- The Calabi–Yau tangent identification respects the normalized right restriction. -/
theorem chartCYTangentEquiv_resRight (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx)
    (η : deRhamModule R (etaleChartRing F jb) 3) (x : etaleChartRing F jb) :
    overlapCYTangentEquiv F ia jb (deRhamMap (resRight F hF ia jb) 3 η)
        (resRight F hF ia jb x) = resRight F hF ia jb (chartCYTangentEquiv F jb η x) := by
  simp only [overlapCYTangentEquiv_apply, chartCYTangentEquiv_apply,
    ← deRhamMap_oneForm (resRight F hF ia jb) x, ← deRhamMap_wedge]
  exact chartCYScalarEquiv_resRight F hF ia jb _

/-- The Calabi–Yau identification realizes the kernel of the normal map by three-forms. -/
theorem chartCYNormal_exact (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    LinearMap.ker (chartNormalMap F ia) =
      LinearMap.range ((chartTangentInclusion F ia).comp
        (chartCYTangentEquiv F ia).toLinearMap) := by
  rw [chartNormal_exact]
  ext v
  constructor
  · rintro ⟨D, rfl⟩
    refine ⟨(chartCYTangentEquiv F ia).symm D, ?_⟩
    exact congrArg (chartTangentInclusion F ia) ((chartCYTangentEquiv F ia).apply_symm_apply D)
  · rintro ⟨η, rfl⟩
    exact ⟨chartCYTangentEquiv F ia η, rfl⟩

private theorem threeForm_mul_one {A : Type u} [CommRing A] [Algebra R A]
    (η : deRhamModule R A 3) (x : KaehlerDifferential R A) :
    η.1 * ExteriorAlgebra.ι A x = -(ExteriorAlgebra.ι A x * η.1) := by
  have hη : η ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A 3)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  refine Submodule.span_induction (p := fun η _ ↦
    η.1 * ExteriorAlgebra.ι A x = -(ExteriorAlgebra.ι A x * η.1)) ?_ ?_ ?_ ?_ hη
  · rintro _ ⟨v, rfl⟩
    have h : ExteriorAlgebra.ι A x * ExteriorAlgebra.ιMulti A 3 v =
        -(ExteriorAlgebra.ιMulti A 3 v * ExteriorAlgebra.ι A x) := by
      simpa only [show (-1 : ℤˣ) ^ 3 = -1 by decide, Units.neg_smul, one_smul] using
        ExteriorAlgebra.ι_mul_ιMulti_anticomm A x v
    simpa only [exteriorPower.ιMulti_apply_coe, neg_neg] using (congrArg Neg.neg h).symm
  · simp
  · intro η ξ _ _ hη hξ
    simpa only [Submodule.coe_add, add_mul, mul_add, neg_add] using congrArg₂ (· + ·) hη hξ
  · intro c η _ hη
    simpa only [Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, smul_neg] using
      congrArg (c • ·) hη

/-- The Euler two-contraction gives the normalized difference of the two normal lifts.
The sign uses the three-form-first wedge convention of `overlapCYTangentEquiv`. -/
theorem overlapCYTangentEquiv_eulerTwo (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx) (k : Fin 6) :
    overlapCYTangentEquiv F ia jb (evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1)
        (overlapCoord F ia jb k) =
      (if ia.1.1 = k then 1 else 0) * aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) -
      (if jb.1.1 = k then 1 else 0) * aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) +
      (if jb.1.1 = ia.1.2 then 1 else 0) * overlapCoord F ia jb k *
        aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) := by
  classical
  let A := overlapRing F ia jb
  let z := overlapCoord F ia jb
  let fi := aeval z (pderiv ia.1.1 F)
  let fj := aeval z (pderiv jb.1.1 F)
  let w := deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia)
  have h1i : (evaluatedEulerOne R z ia.1.1).1 = fi • w.1 :=
    (congrArg Subtype.val (omegaCYChart_left_clears F ia jb)).symm
  have h1j : (evaluatedEulerOne R z jb.1.1).1 = fj • w.1 := by
    have h := (congrArg Subtype.val (omegaCYChart_right_clears F hF ia jb)).symm
    exact h.trans (congrArg (fun ω : DeRhamAlg R A ↦ fj • ω)
      (congrArg Subtype.val (omegaCYChart_glue F hF ia jb)).symm)
  have ha : z ia.1.2 = 1 := by
    dsimp only [z]
    rw [← resLeft_coord, etaleCoord_normalized, map_one]
  have hX (i l : Fin 6) : aeval z (pderiv i (X l : MvPolynomial (Fin 6) R)) =
      if i = l then 1 else 0 := by
    by_cases h : i = l
    · subst l
      simp
    · rw [pderiv_X_of_ne (fun hli ↦ h hli.symm), map_zero, ite_eq_right h]
  have hd (l : Fin 6) :
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A (z l)) *
          (evaluatedEulerTwo R z ia.1.1 jb.1.1).1 =
        z l • evaluatedJacobianWedge R z ia.1.1 jb.1.1 -
          (if ia.1.1 = l then (1 : A) else 0) • (evaluatedEulerOne R z jb.1.1).1 +
          (if jb.1.1 = l then (1 : A) else 0) • (evaluatedEulerOne R z ia.1.1).1 := by
    simpa only [aeval_X, hX, one_nsmul] using evaluatedEulerTwo_wedge_differential z
      (X l : MvPolynomial (Fin 6) R) (isHomogeneous_X R l) ia.1.1 jb.1.1
  have hB : evaluatedJacobianWedge R z ia.1.1 jb.1.1 =
      -((if jb.1.1 = ia.1.2 then (1 : A) else 0) • (fi • w.1)) := by
    have h := hd ia.1.2
    simp only [ha, Derivation.map_one_eq_zero, map_zero, zero_mul,
      ite_eq_right ia.2, zero_smul, sub_zero, one_smul, h1i] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  let c : A := (if ia.1.1 = k then 1 else 0) * fj -
    (if jb.1.1 = k then 1 else 0) * fi +
    (if jb.1.1 = ia.1.2 then 1 else 0) * z k * fi
  have hw : deRhamWedge R A 3 1 (evaluatedEulerTwo R z ia.1.1 jb.1.1)
      ((exteriorPower.oneEquiv A (KaehlerDifferential R A)).symm
        (KaehlerDifferential.D R A (z k))) = c • w := by
    apply Subtype.ext
    simp only [deRhamWedge_coe, exteriorPower.oneEquiv_symm_apply,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one, Submodule.coe_smul]
    simp only [threeForm_mul_one, hd k, hB, h1i, h1j]
    dsimp only [c]
    simp only [smul_smul, ← neg_smul, ← sub_smul, ← add_smul]
    congr 1
    ring
  rw [overlapCYTangentEquiv_apply, hw, map_smul, overlapCYScalarEquiv_volume,
    smul_eq_mul, mul_one]

/-- The actual Griffiths cocycle has the expected normalized tangent components,
with its exact coefficient and sign. -/
theorem overlapCYTangentEquiv_gamma (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx) (k : Fin 6) :
    overlapCYTangentEquiv F ia jb (gamma F P ia jb) (overlapCoord F ia jb k) =
      gammaCoefficientMap F ia jb P *
        ((if ia.1.1 = k then 1 else 0) * aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) -
          (if jb.1.1 = k then 1 else 0) * aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) +
          (if jb.1.1 = ia.1.2 then 1 else 0) * overlapCoord F ia jb k *
            aeval (overlapCoord F ia jb) (pderiv ia.1.1 F)) := by
  have hg : gamma F P ia jb = gammaCoefficientMap F ia jb P •
      evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1 := rfl
  rw [hg, map_smul]
  change gammaCoefficientMap F ia jb P *
    overlapCYTangentEquiv F ia jb (evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1)
      (overlapCoord F ia jb k) = _
  rw [overlapCYTangentEquiv_eulerTwo F hF]

end CalabiYauPairing

section KernelDescent

attribute [local irreducible] chartCYScalarEquiv overlapCYScalarEquiv
  chartCYThreeEquiv overlapCYThreeEquiv chartCYTangentEquiv overlapCYTangentEquiv
  deRhamMap deRhamWedge

universe u
variable {R : Type u} [CommRing R]

/-- The local lift of a sextic numerator along the selected invertible partial. -/
def normalLift (F P : MvPolynomial (Fin 6) R) (ia : ChartIdx) (k : Fin 6) :
    etaleChartRing F ia :=
  if ia.1.1 = k then
    (↑(etale_partial_unit F ia).unit⁻¹ : etaleChartRing F ia) * aeval (etaleCoord F ia) P
  else 0

theorem normalLift_normalized (F P : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    normalLift F P ia ia.1.2 = 0 := by
  simp only [normalLift, ite_eq_right ia.2]

theorem normalLift_clears (F P : MvPolynomial (Fin 6) R) (ia : ChartIdx) (k : Fin 6) :
    aeval (etaleCoord F ia) (pderiv ia.1.1 F) * normalLift F P ia k =
      if ia.1.1 = k then aeval (etaleCoord F ia) P else 0 := by
  classical
  rw [normalLift, mul_ite, mul_zero]
  congr 1
  rw [← mul_assoc, (etale_partial_unit F ia).mul_val_inv, one_mul]

theorem normalLift_normal (F P : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    ∑ k, aeval (etaleCoord F ia) (pderiv k F) * normalLift F P ia k =
      aeval (etaleCoord F ia) P := by
  classical
  calc
    _ = aeval (etaleCoord F ia) (pderiv ia.1.1 F) * normalLift F P ia ia.1.1 := by
      apply Finset.sum_eq_single ia.1.1
      · intro k _ hk
        rw [normalLift, ite_eq_right (Ne.symm hk), mul_zero]
      · simp
    _ = _ := by rw [normalLift_clears, ite_eq_left rfl]

private theorem gammaCoefficientMap_clears (F P : MvPolynomial (Fin 6) R)
    (ia jb : ChartIdx) :
    (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) *
        aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) * gammaCoefficientMap F ia jb P =
      aeval (overlapCoord F ia jb) P := by
  let v := (overlap_units F ia jb).1.unit
  let w := (overlap_units F ia jb).2.2.unit
  have hv : aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) =
      (v : overlapRing F ia jb) := by
    rw [overlapCoord_eval]
    exact (overlap_units F ia jb).1.unit_spec.symm
  have hw : aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) =
      (w : overlapRing F ia jb) := by
    rw [overlapCoord_eval]
    exact (overlap_units F ia jb).2.2.unit_spec.symm
  rw [hv, hw]
  change ((v : overlapRing F ia jb) * w) *
    ((↑v⁻¹ * ↑w⁻¹) * aeval (overlapCoord F ia jb) P) = _
  calc
    _ = ((v : overlapRing F ia jb) * ↑v⁻¹) * ((w : overlapRing F ia jb) * ↑w⁻¹) *
        aeval (overlapCoord F ia jb) P := by ring
    _ = _ := by simp

/-- In a fixed affine patch, the tangent Griffiths cocycle is the difference of normal lifts. -/
theorem gamma_tangent_same_patch (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6)
    (a : Fin 6) (i j : AffineCoord a) (k : Fin 6) :
    overlapCYTangentEquiv F (affineChartIdx a i) (affineChartIdx a j)
        (gamma F P (affineChartIdx a i) (affineChartIdx a j))
        (overlapCoord F (affineChartIdx a i) (affineChartIdx a j) k) =
      resLeft F (affineChartIdx a i) (affineChartIdx a j)
          (normalLift F P (affineChartIdx a i) k) -
        resRight F hF (affineChartIdx a i) (affineChartIdx a j)
          (normalLift F P (affineChartIdx a j) k) := by
  classical
  let ia := affineChartIdx a i
  let jb := affineChartIdx a j
  let z := overlapCoord F ia jb
  let fi := aeval z (pderiv i.1 F)
  let fj := aeval z (pderiv j.1 F)
  have hscale : overlapScale F ia jb = 1 := overlapScale_same F a i j
  have hi : IsUnit fi := by
    rw [show fi = resLeft F ia jb (aeval (etaleCoord F ia) (pderiv i.1 F)) from
      (resLeft_eval F _ ia jb).symm]
    exact (etale_partial_unit F ia).map (resLeft F ia jb)
  have hj : IsUnit fj := by
    rw [show fj = resLeft F ia jb (aeval (etaleCoord F ia) (pderiv j.1 F)) from
      (resLeft_eval F _ ia jb).symm, etaleCoord_eval, resLeft_apply]
    exact (overlap_units F ia jb).2.2
  have hl : fi * resLeft F ia jb (normalLift F P ia k) =
      if i.1 = k then aeval z P else 0 := by
    have h := congrArg (resLeft F ia jb) (normalLift_clears F P ia k)
    simpa only [map_mul, apply_ite, map_zero, resLeft_eval] using h
  have hr : fj * resRight F hF ia jb (normalLift F P jb k) =
      if j.1 = k then aeval z P else 0 := by
    have h := congrArg (resRight F hF ia jb) (normalLift_clears F P jb k)
    simpa only [map_mul, apply_ite, map_zero, resRight_eval F _ hF ia jb hF.pderiv,
      resRight_eval F _ hF ia jb hP, hscale, inv_one, Units.val_one,
      one_pow, one_mul] using h
  apply (hi.mul hj).mul_right_inj.mp
  rw [overlapCYTangentEquiv_gamma F P hF]
  change (fi * fj) * (gammaCoefficientMap F ia jb P * _) = _
  rw [← mul_assoc, gammaCoefficientMap_clears]
  change aeval z P * ((if i.1 = k then 1 else 0) * fj -
    (if j.1 = k then 1 else 0) * fi + (if j.1 = a then 1 else 0) * z k * fi) = _
  rw [ite_eq_right j.2, zero_mul, zero_mul, add_zero]
  calc
    _ = fj * (if i.1 = k then aeval z P else 0) -
        fi * (if j.1 = k then aeval z P else 0) := by
      split_ifs <;> ring
    _ = _ := by rw [← hl, ← hr]; ring

private theorem chart_eq_of_etale_eq (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (a : Fin 6)
    {x y : chartRing F a}
    (hxy : ∀ i : AffineCoord a,
      algebraMap (chartRing F a) (etaleChartRing F (affineChartIdx a i)) x =
        algebraMap (chartRing F a) (etaleChartRing F (affineChartIdx a i)) y) : x = y := by
  apply Localization.algebraMap_injective_of_span_eq_top
    (Set.range fun i : AffineCoord a ↦ dehomogPart a i.1 F)
    (chartJacobianIdeal_eq_top F hF hs a)
  funext ⟨_, ⟨i, rfl⟩⟩
  exact hxy i

/-- The right normal lift has degree one under a change of projective normalization. -/
theorem normalLift_resRight_clears (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6) (ia jb : ChartIdx) (k : Fin 6) :
    (overlapScale F ia jb : overlapRing F ia jb) *
        aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) *
        resRight F hF ia jb (normalLift F P jb k) =
      if jb.1.1 = k then aeval (overlapCoord F ia jb) P else 0 := by
  classical
  let s := overlapScale F ia jb
  have h5 : (s : overlapRing F ia jb) ^ 6 * (↑s⁻¹ : overlapRing F ia jb) ^ 5 = s := by
    calc
      _ = (s : overlapRing F ia jb) * ((s : overlapRing F ia jb) * ↑s⁻¹) ^ 5 := by ring
      _ = _ := by simp
  have h6 : (s : overlapRing F ia jb) ^ 6 * (↑s⁻¹ : overlapRing F ia jb) ^ 6 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have h := congrArg (fun x ↦ (s : overlapRing F ia jb) ^ 6 * x)
    (congrArg (resRight F hF ia jb) (normalLift_clears F P jb k))
  dsimp only [s] at h h5 h6
  simp only [map_mul, apply_ite, map_zero, resRight_eval F _ hF ia jb hF.pderiv,
    resRight_eval F _ hF ia jb hP, mul_zero, ← mul_assoc, Nat.reduceSub] at h
  split_ifs at h ⊢ <;> simpa only [h5, h6, one_mul] using h

/-- On arbitrary overlaps the Griffiths tangent vector is the difference of the
normal lifts, after the Euler correction for the change of normalization. -/
theorem gamma_tangent_normal_lifts (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6) (ia jb : ChartIdx) (k : Fin 6) :
    overlapCYTangentEquiv F ia jb (gamma F P ia jb) (overlapCoord F ia jb k) =
      resLeft F ia jb (normalLift F P ia k) -
        (overlapScale F ia jb : overlapRing F ia jb) *
          (resRight F hF ia jb (normalLift F P jb k) -
            overlapCoord F ia jb k * resRight F hF ia jb (normalLift F P jb ia.1.2)) := by
  classical
  let z := overlapCoord F ia jb
  let fi := aeval z (pderiv ia.1.1 F)
  let fj := aeval z (pderiv jb.1.1 F)
  have hi : IsUnit fi := by
    rw [show fi = overlapBase F ia jb (dehomogPart ia.1.2 ia.1.1 F) from
      overlapCoord_eval F _ ia jb]
    exact (overlap_units F ia jb).1
  have hj : IsUnit fj := by
    rw [show fj = overlapBase F ia jb (dehomogPart ia.1.2 jb.1.1 F) from
      overlapCoord_eval F _ ia jb]
    exact (overlap_units F ia jb).2.2
  have hl : fi * resLeft F ia jb (normalLift F P ia k) =
      if ia.1.1 = k then aeval z P else 0 := by
    have h := congrArg (resLeft F ia jb) (normalLift_clears F P ia k)
    simpa only [map_mul, apply_ite, map_zero, resLeft_eval] using h
  apply (hi.mul hj).mul_right_inj.mp
  rw [overlapCYTangentEquiv_gamma F P hF]
  change (fi * fj) * (gammaCoefficientMap F ia jb P * _) = _
  rw [← mul_assoc, gammaCoefficientMap_clears]
  calc
    _ = fj * (if ia.1.1 = k then aeval z P else 0) -
        fi * ((if jb.1.1 = k then aeval z P else 0) -
          z k * (if jb.1.1 = ia.1.2 then aeval z P else 0)) := by
      split_ifs <;> ring
    _ = _ := by
      rw [← hl, ← normalLift_resRight_clears F P hF hP ia jb k,
        ← normalLift_resRight_clears F P hF hP ia jb ia.1.2]
      ring

private theorem derivation_normalized_coord {A : Type u} [CommRing A] [Algebra R A]
    (D : Derivation R A A) (s : Aˣ) (x : A) :
    D x = (s : A) * (D ((↑s⁻¹ : A) * x) - x * D (↑s⁻¹ : A)) := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, ← mul_assoc,
    Units.mul_inv, one_mul]

private theorem derivationEquiv_sub_apply {A M : Type u} [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] (e : M ≃ₗ[A] Derivation R A A) (η ξ : M) (x : A) :
    e (η - ξ) x = e η x - e ξ x := by
  rw [map_sub]
  rfl

private theorem corrected_lift_algebra {A : Type u} [CommRing A]
    (nL nR nRa dL dR dRa s x d : A)
    (hd : d - dL = nL - s * (nR - x * nRa))
    (he : d = s * (dR - x * dRa)) :
    nL + dL = s * ((nR + dR) - x * (nRa + dRa)) := by
  linear_combination -hd + he

/-- A Čech primitive of the Griffiths cocycle corrects the normal lifts to a
global projective tangent section on the actual thirty-open cover. -/
theorem corrected_normalLift_glue (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6) (h : Cech0 R F 3)
    (hh : cechDelta0 R F hF 3 h = gamma F P) (ia jb : ChartIdx) (k : Fin 6) :
    resLeft F ia jb (normalLift F P ia k +
        chartCYTangentEquiv F ia (h ia) (etaleCoord F ia k)) =
      (overlapScale F ia jb : overlapRing F ia jb) *
        (resRight F hF ia jb (normalLift F P jb k +
            chartCYTangentEquiv F jb (h jb) (etaleCoord F jb k)) -
          overlapCoord F ia jb k * resRight F hF ia jb (normalLift F P jb ia.1.2 +
            chartCYTangentEquiv F jb (h jb) (etaleCoord F jb ia.1.2))) := by
  let s := overlapScale F ia jb
  let z := overlapCoord F ia jb
  let D := overlapCYTangentEquiv F ia jb (deRhamMap (resRight F hF ia jb) 3 (h jb))
  have hD (l : Fin 6) : D ((↑s⁻¹ : overlapRing F ia jb) * z l) =
      resRight F hF ia jb (chartCYTangentEquiv F jb (h jb) (etaleCoord F jb l)) := by
    simpa only [resRight_coord] using chartCYTangentEquiv_resRight F hF ia jb (h jb)
      (etaleCoord F jb l)
  have hDa : D (↑s⁻¹ : overlapRing F ia jb) =
      resRight F hF ia jb (chartCYTangentEquiv F jb (h jb) (etaleCoord F jb ia.1.2)) := by
    have ha : z ia.1.2 = 1 := by
      rw [show z ia.1.2 = resLeft F ia jb (etaleCoord F ia ia.1.2) from
        (resLeft_coord F ia jb ia.1.2).symm, etaleCoord_normalized, map_one]
    simpa only [ha, mul_one] using hD ia.1.2
  have hDk := derivation_normalized_coord D s (z k)
  simp only [hD k, hDa] at hDk
  have hc : deRhamMap (resRight F hF ia jb) 3 (h jb) -
      deRhamMap (resLeft F ia jb) 3 (h ia) = gamma F P ia jb := congrFun (congrFun hh ia) jb
  have hleft := chartCYTangentEquiv_resLeft F ia jb (h ia) (etaleCoord F ia k)
  have hleft' : overlapCYTangentEquiv F ia jb (deRhamMap (resLeft F ia jb) 3 (h ia)) (z k) =
      resLeft F ia jb (chartCYTangentEquiv F ia (h ia) (etaleCoord F ia k)) :=
    (congrArg (overlapCYTangentEquiv F ia jb (deRhamMap (resLeft F ia jb) 3 (h ia)))
      (resLeft_coord F ia jb k)).symm.trans hleft
  have hd : D (z k) - resLeft F ia jb (chartCYTangentEquiv F ia (h ia) (etaleCoord F ia k)) =
      resLeft F ia jb (normalLift F P ia k) - (s : overlapRing F ia jb) *
        (resRight F hF ia jb (normalLift F P jb k) -
          z k * resRight F hF ia jb (normalLift F P jb ia.1.2)) :=
    (congrArg (fun x ↦ D (z k) - x) hleft').symm.trans
      ((derivationEquiv_sub_apply (overlapCYTangentEquiv F ia jb) _ _ (z k)).symm.trans
        ((congrArg (fun η ↦ overlapCYTangentEquiv F ia jb η (z k)) hc).trans
          (gamma_tangent_normal_lifts F P hF hP ia jb k)))
  simpa only [map_add] using corrected_lift_algebra _ _ _ _ _ _ _ _ _ hd hDk

/-- A vanishing Griffiths class supplies compatible corrected normal lifts on
every five-open Jacobian cover of an ordinary affine coordinate patch. -/
theorem gammaH1_eq_zero_affine_normal_lifts (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (hP : P.IsHomogeneous 6)
    (hzero : gammaH1 F hF P hP = 0) :
    ∃ h : Cech0 R F 3, cechDelta0 R F hF 3 h = gamma F P ∧
      ∃ g : (a : Fin 6) → Fin 6 → chartRing F a,
        (∀ a, g a a = 0) ∧
        (∀ a, ∑ k, dehomogPart a k F * g a k = chartMap F a (dehomog a P)) ∧
        ∀ (a : Fin 6) (i : AffineCoord a) (k : Fin 6),
          algebraMap (chartRing F a) (etaleChartRing F (affineChartIdx a i)) (g a k) =
            normalLift F P (affineChartIdx a i) k +
              chartCYTangentEquiv F (affineChartIdx a i) (h (affineChartIdx a i))
                (etaleCoord F (affineChartIdx a i) k) := by
  classical
  have hx : ∃ h : Cech0 R F 3, cechDelta0 R F hF 3 h = gamma F P :=
    (mkH1Omega3_eq_zero_iff (R := R) (F := F) (hF := hF) (gamma F P)
      (by funext ia jb kc; exact gamma_cech_closed F P hF hP ia jb kc)).mp hzero
  let h : Cech0 R F 3 := Classical.choose hx
  have hh : cechDelta0 R F hF 3 h = gamma F P := Classical.choose_spec hx
  let w (ia : ChartIdx) (k : Fin 6) := normalLift F P ia k +
    chartCYTangentEquiv F ia (h ia) (etaleCoord F ia k)
  have hw (a : Fin 6) (i j : AffineCoord a) (k : Fin 6) :
      resLeft F (affineChartIdx a i) (affineChartIdx a j) (w (affineChartIdx a i) k) =
        resRight F hF (affineChartIdx a i) (affineChartIdx a j)
          (w (affineChartIdx a j) k) := by
    have hz : w (affineChartIdx a j) a = 0 := by
      change normalLift F P (affineChartIdx a j) (affineChartIdx a j).1.2 +
        chartCYTangentEquiv F (affineChartIdx a j) (h (affineChartIdx a j))
          (etaleCoord F (affineChartIdx a j) (affineChartIdx a j).1.2) = 0
      rw [normalLift_normalized, etaleCoord_normalized, Derivation.map_one_eq_zero, add_zero]
    have hc := corrected_normalLift_glue F P hF hP h hh
      (affineChartIdx a i) (affineChartIdx a j) k
    change resLeft F (affineChartIdx a i) (affineChartIdx a j) (w (affineChartIdx a i) k) =
      (overlapScale F (affineChartIdx a i) (affineChartIdx a j) : _) *
        (resRight F hF (affineChartIdx a i) (affineChartIdx a j) (w (affineChartIdx a j) k) -
          overlapCoord F (affineChartIdx a i) (affineChartIdx a j) k *
            resRight F hF (affineChartIdx a i) (affineChartIdx a j) (w (affineChartIdx a j) a)) at hc
    simpa only [overlapScale_same, Units.val_one, one_mul, hz, map_zero, mul_zero, sub_zero] using hc
  choose g hg using fun (a : Fin 6) (k : Fin 6) ↦
    (actual_chart_localization_glue F hF hs a
      (fun i ↦ w (affineChartIdx a i) k) (fun i j ↦ hw a i j k)).exists
  refine ⟨h, hh, g, ?_, ?_, fun a i k ↦ hg a k i⟩
  · intro a
    apply chart_eq_of_etale_eq F hF hs a
    intro i
    rw [hg, map_zero]
    dsimp only [w]
    rw [normalLift_normalized, etaleCoord_normalized, Derivation.map_one_eq_zero, add_zero]
  · intro a
    apply chart_eq_of_etale_eq F hF hs a
    intro i
    let ia := affineChartIdx a i
    simp only [map_sum, map_mul]
    change (∑ k, etaleChartMap F ia (dehomog a (pderiv k F)) *
      algebraMap (chartRing F a) (etaleChartRing F ia) (g a k)) =
        etaleChartMap F ia (dehomog a P)
    have hpart (k : Fin 6) : etaleChartMap F ia (dehomog a (pderiv k F)) =
        aeval (etaleCoord F ia) (pderiv k F) := (etaleCoord_eval F _ ia).symm
    have hmap (k : Fin 6) :
        algebraMap (chartRing F a) (etaleChartRing F ia) (g a k) = w ia k := hg a k i
    rw [← etaleCoord_eval F P ia]
    simp_rw [hpart, hmap]
    dsimp only [w]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [normalLift_normal, derivation_gradient_zero _ _ (chart_gradient_zero F ia), add_zero]

end KernelDescent

end NormalAndCalabiYau

section FermatChartsAndLaurentCohomology

private theorem fermatEtaleCoord_sum (p : ℕ) (ia : ChartIdx) :
    ∑ r : Fin 6, etaleCoord (fermatF (ZMod p)) ia r ^ 6 = 0 := by
  have h := (etaleCoord_eval (fermatF (ZMod p)) (fermatF (ZMod p)) ia).trans
    (etaleChart_equation (fermatF (ZMod p)) ia)
  change aeval (etaleCoord (fermatF (ZMod p)) ia) (∑ r : Fin 6, X r ^ 6) = 0 at h
  simpa only [map_sum, map_pow, aeval_X] using h

private theorem fermatEtaleCoord_implicit_isUnit (p : ℕ) (ia : ChartIdx) :
    IsUnit (etaleCoord (fermatF (ZMod p)) ia ia.1.1) := by
  have h := etaleChart_partial_isUnit (fermatF (ZMod p)) ia
  rw [← etaleCoord_eval, pderiv_fermat, map_mul, map_pow, aeval_C, aeval_X] at h
  exact (isUnit_pow_iff (by decide : 5 ≠ 0)).mp (isUnit_of_mul_isUnit_right h)

/-- The map preserving all six normalized coordinates. -/
private def fermatChartToEtale (p : ℕ) (ia : ChartIdx) :
    fermatChartRing p ia →ₐ[ZMod p] etaleChartRing (fermatF (ZMod p)) ia :=
  fermatChartHom ia (etaleCoord (fermatF (ZMod p)) ia)
    (etaleCoord_normalized _ ia) (fermatEtaleCoord_implicit_isUnit p ia)
    (fermatEtaleCoord_sum p ia)

@[simp] private theorem fermatChartToEtale_variable (p : ℕ) (ia : ChartIdx) (r : Fin 6) :
    fermatChartToEtale p ia (fermatChartVariable p ia r) =
      etaleCoord (fermatF (ZMod p)) ia r :=
  fermatChartHom_variable _ _ _ _ _ r

private theorem fermatChart_partial_isUnit (p : ℕ) (h6 : IsUnit (6 : ZMod p)) (ia : ChartIdx) :
    IsUnit (aeval (fermatChartVariable p ia) (pderiv ia.1.1 (fermatF (ZMod p)))) := by
  rw [pderiv_fermat, map_mul, map_pow, aeval_C, aeval_X]
  exact (h6.map (algebraMap (ZMod p) (fermatChartRing p ia))).mul
    ((fermatChartVariable_isUnit_i p ia).pow 5)

private theorem fermatChart_aeval (p : ℕ) (ia : ChartIdx) :
    aeval (fermatChartVariable p ia) (fermatF (ZMod p)) = 0 :=
  fermatChart_fermatF p ia

/-- The inverse coordinate map, using the invertibility of six. -/
private def fermatEtaleToChart (p : ℕ) (h6 : IsUnit (6 : ZMod p)) (ia : ChartIdx) :
    etaleChartRing (fermatF (ZMod p)) ia →ₐ[ZMod p] fermatChartRing p ia :=
  etalePointMap (fermatF (ZMod p)) fermatF_homogeneous (fermatChartVariable p ia)
    (fermatChart_aeval p ia) ia 1 (fermatChartVariable_projective p ia)
    (fermatChart_partial_isUnit p h6 ia)

@[simp] private theorem fermatEtaleToChart_coord (p : ℕ) (h6 : IsUnit (6 : ZMod p))
    (ia : ChartIdx) (r : Fin 6) :
    fermatEtaleToChart p h6 ia (etaleCoord (fermatF (ZMod p)) ia r) =
      fermatChartVariable p ia r := by
  unfold fermatEtaleToChart
  rw [etalePointMap_coord]
  exact one_mul _

/-- Canonical identification of the implicit-coordinate and derivative Fermat charts. -/
def fermatChartEquiv (p : ℕ) (h6 : IsUnit (6 : ZMod p)) (ia : ChartIdx) :
    fermatChartRing p ia ≃ₐ[ZMod p] etaleChartRing (fermatF (ZMod p)) ia := by
  refine AlgEquiv.ofAlgHom (fermatChartToEtale p ia) (fermatEtaleToChart p h6 ia) ?_ ?_
  · apply etaleCoord_hom_ext
    intro r
    simp only [AlgHom.comp_apply, fermatEtaleToChart_coord, fermatChartToEtale_variable,
      AlgHom.id_apply]
  · apply fermatChartHom_ext ia
    intro r
    simp only [AlgHom.comp_apply, fermatChartToEtale_variable, fermatEtaleToChart_coord,
      AlgHom.id_apply]

@[simp] theorem fermatChartEquiv_variable (p : ℕ) (h6 : IsUnit (6 : ZMod p))
    (ia : ChartIdx) (r : Fin 6) :
    fermatChartEquiv p h6 ia (fermatChartVariable p ia r) =
      etaleCoord (fermatF (ZMod p)) ia r :=
  fermatChartToEtale_variable p ia r

@[simp] theorem fermatChartEquiv_symm_coord (p : ℕ) (h6 : IsUnit (6 : ZMod p))
    (ia : ChartIdx) (r : Fin 6) :
    (fermatChartEquiv p h6 ia).symm (etaleCoord (fermatF (ZMod p)) ia r) =
      fermatChartVariable p ia r :=
  fermatEtaleToChart_coord p h6 ia r

private theorem fermatOverlapCoord_right_isUnit (p : ℕ) (ia jb : ChartIdx) :
    IsUnit (overlapCoord (fermatF (ZMod p)) ia jb jb.1.1) := by
  have h := (overlap_units (fermatF (ZMod p)) ia jb).2.2
  change IsUnit (overlapBase _ _ _ (chartMap _ _ (dehomog _ (pderiv _ _)))) at h
  rw [← overlapCoord_eval, pderiv_fermat, map_mul, map_pow, aeval_C, aeval_X] at h
  exact (isUnit_pow_iff (by decide : 5 ≠ 0)).mp (isUnit_of_mul_isUnit_right h)

private theorem fermatOverlap_denominator_unit (p : ℕ) (ia jb : ChartIdx) :
    IsRingUnit (((resLeft (fermatF (ZMod p)) ia jb).comp (fermatChartToEtale p ia))
      (fermatChartVariable p ia jb.1.1 * fermatChartVariable p ia jb.1.2)) := by
  simp only [map_mul, AlgHom.comp_apply, fermatChartToEtale_variable, resLeft_coord]
  exact (fermatOverlapCoord_right_isUnit p ia jb).mul (overlap_units _ ia jb).2.1

/-- Coordinate-preserving comparison on pairwise overlaps. -/
private def fermatOverlapToEtale (p : ℕ) (ia jb : ChartIdx) :
    fermatOverlapRing p ia jb →ₐ[ZMod p] overlapRing (fermatF (ZMod p)) ia jb :=
  fermatAwayLift (fermatChartVariable p ia jb.1.1 * fermatChartVariable p ia jb.1.2)
    ((resLeft (fermatF (ZMod p)) ia jb).comp (fermatChartToEtale p ia))
    (fermatOverlap_denominator_unit p ia jb)

@[simp] private theorem fermatOverlapToEtale_variable (p : ℕ) (ia jb : ChartIdx) (r : Fin 6) :
    fermatOverlapToEtale p ia jb (fermatOverlapVar p ia jb r) =
      overlapCoord (fermatF (ZMod p)) ia jb r := by
  change fermatAwayLift _ _ _ (algebraMap _ _ (fermatChartVariable p ia r)) = _
  rw [fermatAwayLift_algebraMap, AlgHom.comp_apply, fermatChartToEtale_variable,
    resLeft_coord]

private theorem fermatOverlap_aeval (p : ℕ) (ia jb : ChartIdx) :
    aeval (fermatOverlapVar p ia jb) (fermatF (ZMod p)) = 0 := by
  change aeval (fermatOverlapVar p ia jb) (∑ r : Fin 6, X r ^ 6) = 0
  simpa only [map_sum, map_pow, aeval_X] using fermatOverlapVar_sum_sixth_powers p ia jb

private theorem fermatOverlap_partial_isUnit (p : ℕ) (h6 : IsUnit (6 : ZMod p))
    (ia jb : ChartIdx) (r : Fin 6) (hr : IsRingUnit (fermatOverlapVar p ia jb r)) :
    IsUnit (aeval (fermatOverlapVar p ia jb) (pderiv r (fermatF (ZMod p)))) := by
  rw [pderiv_fermat, map_mul, map_pow, aeval_C, aeval_X]
  exact (h6.map (algebraMap (ZMod p) (fermatOverlapRing p ia jb))).mul (hr.pow 5)

/-- The six Fermat overlap coordinates form a point in both derivative charts. -/
private def fermatOverlapPoint (p : ℕ) (h6 : IsUnit (6 : ZMod p)) (ia jb : ChartIdx) :
    PairPoint (fermatF (ZMod p)) ia jb (fermatOverlapRing p ia jb) where
  coord := fermatOverlapVar p ia jb
  equation := fermatOverlap_aeval p ia jb
  leftUnit := 1
  rightUnit := (fermatOverlapVar_isUnit_b p ia jb).unit
  left_spec := fermatOverlapVar_proj p ia jb
  right_spec := (fermatOverlapVar_isUnit_b p ia jb).unit_spec.symm
  left_partial := fermatOverlap_partial_isUnit p h6 ia jb ia.1.1
    (fermatOverlapVar_isUnit_i p ia jb)
  right_partial := fermatOverlap_partial_isUnit p h6 ia jb jb.1.1
    (fermatOverlapVar_isUnit_j p ia jb)

/-- The inverse overlap comparison. -/
private def fermatEtaleToOverlap (p : ℕ) (h6 : IsUnit (6 : ZMod p)) (ia jb : ChartIdx) :
    overlapRing (fermatF (ZMod p)) ia jb →ₐ[ZMod p] fermatOverlapRing p ia jb :=
  (fermatOverlapPoint p h6 ia jb).overlapMap fermatF_homogeneous

@[simp] private theorem fermatEtaleToOverlap_coord (p : ℕ) (h6 : IsUnit (6 : ZMod p))
    (ia jb : ChartIdx) (r : Fin 6) :
    fermatEtaleToOverlap p h6 ia jb (overlapCoord (fermatF (ZMod p)) ia jb r) =
      fermatOverlapVar p ia jb r := by
  unfold fermatEtaleToOverlap
  rw [PairPoint.overlapMap_coord]
  exact one_mul _

private theorem overlapCoord_hom_ext {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (f g : overlapRing F ia jb →ₐ[R] A)
    (h : ∀ r, f (overlapCoord F ia jb r) = g (overlapCoord F ia jb r)) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (overlapDenominator F ia jb))
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro r
  change f (overlapBase F ia jb (chartMap F ia.1.2 (X r))) =
    g (overlapBase F ia jb (chartMap F ia.1.2 (X r)))
  have hr := h r.1
  simpa only [overlapCoord, chartCoord, dehomog_X_ne] using hr

private theorem fermatOverlapVar_hom_ext {p : ℕ} {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (ia jb : ChartIdx) (f g : fermatOverlapRing p ia jb →ₐ[ZMod p] A)
    (h : ∀ r, f (fermatOverlapVar p ia jb r) = g (fermatOverlapVar p ia jb r)) :
    f = g := by
  apply IsLocalization.algHom_ext
    (Submonoid.powers (fermatChartVariable p ia jb.1.1 * fermatChartVariable p ia jb.1.2))
  exact fermatChartHom_ext ia h

/-- Canonical identification of both pairwise-overlap presentations. -/
def fermatOverlapEquiv (p : ℕ) (h6 : IsUnit (6 : ZMod p)) (ia jb : ChartIdx) :
    fermatOverlapRing p ia jb ≃ₐ[ZMod p] overlapRing (fermatF (ZMod p)) ia jb := by
  refine AlgEquiv.ofAlgHom (fermatOverlapToEtale p ia jb)
    (fermatEtaleToOverlap p h6 ia jb) ?_ ?_
  · apply overlapCoord_hom_ext
    intro r
    simp only [AlgHom.comp_apply, fermatEtaleToOverlap_coord,
      fermatOverlapToEtale_variable, AlgHom.id_apply]
  · apply fermatOverlapVar_hom_ext ia jb
    intro r
    simp only [AlgHom.comp_apply, fermatOverlapToEtale_variable,
      fermatEtaleToOverlap_coord, AlgHom.id_apply]

@[simp] theorem fermatOverlapEquiv_variable (p : ℕ) (h6 : IsUnit (6 : ZMod p))
    (ia jb : ChartIdx) (r : Fin 6) :
    fermatOverlapEquiv p h6 ia jb (fermatOverlapVar p ia jb r) =
      overlapCoord (fermatF (ZMod p)) ia jb r :=
  fermatOverlapToEtale_variable p ia jb r

@[simp] theorem fermatOverlapEquiv_symm_coord (p : ℕ) (h6 : IsUnit (6 : ZMod p))
    (ia jb : ChartIdx) (r : Fin 6) :
    (fermatOverlapEquiv p h6 ia jb).symm (overlapCoord (fermatF (ZMod p)) ia jb r) =
      fermatOverlapVar p ia jb r :=
  fermatEtaleToOverlap_coord p h6 ia jb r

theorem fermatOverlapEquiv_resLeft (p : ℕ) (h6 : IsUnit (6 : ZMod p))
    (ia jb : ChartIdx) :
    (fermatOverlapEquiv p h6 ia jb).toAlgHom.comp (fermatOverlapResLeft p ia jb) =
      (resLeft (fermatF (ZMod p)) ia jb).comp (fermatChartEquiv p h6 ia).toAlgHom := by
  apply fermatChartHom_ext ia
  intro r
  change fermatOverlapEquiv p h6 ia jb (fermatOverlapVar p ia jb r) =
    resLeft _ ia jb (fermatChartEquiv p h6 ia (fermatChartVariable p ia r))
  rw [fermatOverlapEquiv_variable, fermatChartEquiv_variable, resLeft_coord]

private theorem fermatOverlapEquiv_inverseScale (p : ℕ) (h6 : IsUnit (6 : ZMod p))
    (ia jb : ChartIdx) :
    fermatOverlapEquiv p h6 ia jb
        (@Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p ia jb).unit⁻¹) =
      (↑(overlapScale (fermatF (ZMod p)) ia jb)⁻¹ :
        overlapRing (fermatF (ZMod p)) ia jb) := by
  let e := fermatOverlapEquiv p h6 ia jb
  have hu : Units.map e.toMonoidHom (fermatOverlapVar_isUnit_b p ia jb).unit =
      overlapScale (fermatF (ZMod p)) ia jb := by
    apply Units.ext
    change e (↑(fermatOverlapVar_isUnit_b p ia jb).unit) = _
    rw [(fermatOverlapVar_isUnit_b p ia jb).unit_spec]
    exact (fermatOverlapEquiv_variable p h6 ia jb jb.1.2).trans
      (overlap_units (fermatF (ZMod p)) ia jb).2.1.unit_spec.symm
  exact congrArg Units.val ((map_inv (Units.map e.toMonoidHom) _).trans
    (congrArg Inv.inv hu))

theorem fermatOverlapEquiv_resRight (p : ℕ) (h6 : IsUnit (6 : ZMod p))
    (ia jb : ChartIdx) :
    (fermatOverlapEquiv p h6 ia jb).toAlgHom.comp (fermatOverlapResRight p ia jb) =
      (resRight (fermatF (ZMod p)) fermatF_homogeneous ia jb).comp
        (fermatChartEquiv p h6 jb).toAlgHom := by
  apply fermatChartHom_ext jb
  intro r
  change fermatOverlapEquiv p h6 ia jb
    (fermatOverlapResRight p ia jb (fermatChartVariable p jb r)) =
      resRight _ fermatF_homogeneous ia jb
        (fermatChartEquiv p h6 jb (fermatChartVariable p jb r))
  rw [fermatOverlapResRight_variable, map_mul, fermatOverlapEquiv_variable,
    fermatOverlapEquiv_inverseScale, fermatChartEquiv_variable, resRight_coord]
  exact mul_comm _ _

/-- The diagonal with the signs occurring in the Fermat orbit Cartier identities. -/
def fermatActualMatrix (p : ℕ) : Matrix (Fin 33) (Fin 33) (ZMod p) :=
  Matrix.diagonal (fun a ↦ -(fermatMultinomial p (B6 a) : ZMod p))

theorem fermatActualMatrix_eq_neg (p : ℕ) :
    fermatActualMatrix p = -fermatCartierMatrix p :=
  (Matrix.diagonal_neg _).symm

theorem fermatActualMatrix_det_ne_zero {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) : (fermatActualMatrix p).det ≠ 0 := by
  rw [fermatActualMatrix, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ fermat_orbit_cartier_eigenvalue_ne_zero hq a

theorem fermatActualMatrix_det_isUnit {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) : IsUnit (fermatActualMatrix p).det :=
  isUnit_iff_ne_zero.mpr (fermatActualMatrix_det_ne_zero hq)

attribute [local irreducible] fermatChartEquiv fermatOverlapEquiv deRhamMap deRhamWedge
  phi omegaCYChart

private theorem fermat_denominator_cancel {A : Type} [CommRing A]
    (c t x y : A) (hc : (36 : A) * c = 1) (hx : IsRingUnit x) (hy : IsRingUnit y) :
    ((6 : A) * x ^ 5 * ((6 : A) * y ^ 5)) *
      (c * t * (@Units.val A (ringMonoid A) (hx.unit⁻¹ ^ 5)) *
        (@Units.val A (ringMonoid A) (hy.unit⁻¹ ^ 5))) = t := by
  calc
    _ = ((36 : A) * c) * (x * @Units.val A (ringMonoid A) hx.unit⁻¹) ^ 5 *
        (y * @Units.val A (ringMonoid A) hy.unit⁻¹) ^ 5 * t := by
      simp only [Units.val_pow_eq_pow_val]
      ring
    _ = t := by rw [hc, isRingUnit_mul_inv hx, isRingUnit_mul_inv hy]; simp

private theorem fermatGammaExpr_denominator_clears {p : ℕ} [Fact p.Prime]
    (h6 : IsUnit (6 : ZMod p)) {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (e : Fin 6 → ℕ) (v : Fin 6 → A) (i j : Fin 6)
    (hi : IsRingUnit (v i)) (hj : IsRingUnit (v j)) :
    ((6 : A) * v i ^ 5 * ((6 : A) * v j ^ 5)) • fermatGammaExpr p e v i j hi hj =
      (∏ r : Fin 6, v r ^ e r) • fermatOmega3 p v i j := by
  have h36 : (36 : ZMod p) ≠ 0 := by
    rw [show (36 : ZMod p) = 6 * 6 by ring]
    exact mul_ne_zero h6.ne_zero h6.ne_zero
  have hc : (36 : A) * algebraMap (ZMod p) A (36 : ZMod p)⁻¹ = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (algebraMap (ZMod p) A) (mul_inv_cancel₀ h36)
  rw [fermatGammaExpr, smul_smul, fermat_denominator_cancel _ _ _ _ hc hi hj]

private def coordinateWedge (xs : List (Fin 6)) : ExteriorAlgebra ℤ (AmbientCotangent ℤ) :=
  (xs.map (fun k ↦ ExteriorAlgebra.ι ℤ (Pi.basisFun ℤ (Fin 6) k))).prod

private theorem contract_coordinateWedge (k : Fin 6) (xs : List (Fin 6)) (hn : xs.Nodup) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℤ (AmbientCotangent ℤ)))
      (coordinateCovector ℤ k) (coordinateWedge xs) =
        if k ∈ xs then (-1 : ℤ) ^ xs.idxOf k • coordinateWedge (xs.erase k) else 0 := by
  induction xs with
  | nil => simp [coordinateWedge]
  | cons a xs ih =>
    simp only [List.nodup_cons] at hn
    simp only [coordinateWedge, List.map_cons, List.prod_cons]
    rw [CliffordAlgebra.contractLeft_ι_mul]
    change (coordinateCovector ℤ k) (Pi.basisFun ℤ (Fin 6) a) • coordinateWedge xs -
      ExteriorAlgebra.ι ℤ (Pi.basisFun ℤ (Fin 6) a) *
        CliffordAlgebra.contractLeft (coordinateCovector ℤ k) (coordinateWedge xs) = _
    rw [ih hn.2]
    by_cases h : k = a
    · subst a
      simp [coordinateCovector, Pi.basisFun_apply, hn.1, coordinateWedge]
    · by_cases hm : k ∈ xs <;>
        simp [coordinateCovector, Pi.basisFun_apply, h, hm,
          pow_succ, coordinateWedge, Ne.symm h]
      rw [← mul_assoc, (Commute.neg_one_right _).pow_right, mul_assoc]

private theorem coordinateVolume_list :
    (freeCoordinateVolume ℤ).1 = coordinateWedge [0, 1, 2, 3, 4, 5] := by
  rw [freeCoordinateVolume_coe, ExteriorAlgebra.ιMulti_apply]
  rfl

private theorem coordinate_list_mem (r : Fin 6) : r ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by
  fin_cases r <;> decide

private def contractWord (k : Fin 6) (w : ℤ × List (Fin 6)) : ℤ × List (Fin 6) :=
  if k ∈ w.2 then (w.1 * (-1) ^ w.2.idxOf k, w.2.erase k) else (0, [])

private def evalWord (w : ℤ × List (Fin 6)) : ExteriorAlgebra ℤ (AmbientCotangent ℤ) :=
  w.1 • coordinateWedge w.2

private theorem contract_evalWord (k : Fin 6) (w : ℤ × List (Fin 6)) (hn : w.2.Nodup) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℤ (AmbientCotangent ℤ)))
      (coordinateCovector ℤ k) (evalWord w) = evalWord (contractWord k w) := by
  dsimp only [evalWord]
  rw [map_zsmul, contract_coordinateWedge k w.2 hn]
  by_cases h : k ∈ w.2 <;> simp [contractWord, h, mul_assoc]

private theorem contractWord_nodup (k : Fin 6) (w : ℤ × List (Fin 6)) (hn : w.2.Nodup) :
    (contractWord k w).2.Nodup := by
  dsimp only [contractWord]
  split_ifs
  · exact hn.erase k
  · exact List.nodup_nil

private def volumeWord : ℤ × List (Fin 6) := (1, [0, 1, 2, 3, 4, 5])

private theorem integral_one_word (i r : Fin 6) :
    integralEulerOnePiece r i = evalWord (contractWord i (contractWord r volumeWord)) := by
  dsimp only [integralEulerOnePiece]
  rw [coordinateVolume_list]
  have hv : evalWord volumeWord = coordinateWedge [0, 1, 2, 3, 4, 5] := by
    simp [evalWord, volumeWord]
  rw [← hv]
  change CliffordAlgebra.contractLeft (coordinateCovector ℤ i)
    (CliffordAlgebra.contractLeft (coordinateCovector ℤ r) (evalWord volumeWord)) = _
  rw [contract_evalWord _ _ (by decide),
    contract_evalWord _ _ (contractWord_nodup _ _ (by decide))]

private theorem integral_two_word (i j r : Fin 6) :
    integralEulerTwoPiece r i j =
      evalWord (contractWord j (contractWord i (contractWord r volumeWord))) := by
  dsimp only [integralEulerTwoPiece]
  rw [integral_one_word, contract_evalWord _ _
    (contractWord_nodup _ _ (contractWord_nodup _ _ (by decide)))]

private theorem coordinateWedge_sort (S : Finset (Fin 6)) (k : ℕ) (hS : S.card = k) :
    coordinateWedge (S.sort (· ≤ ·)) =
      ExteriorAlgebra.ιMulti ℤ k (fun t ↦ Pi.basisFun ℤ (Fin 6) (S.orderEmbOfFin hS t)) := by
  subst k
  rw [ExteriorAlgebra.ιMulti_apply]
  simp only [Finset.orderEmbOfFin_apply]
  unfold coordinateWedge
  change (List.map (fun k ↦ ExteriorAlgebra.ι ℤ (Pi.basisFun ℤ (Fin 6) k))
    (S.sort (· ≤ ·))).prod =
    (List.ofFn ((fun k ↦ ExteriorAlgebra.ι ℤ (Pi.basisFun ℤ (Fin 6) k)) ∘
      (fun i : Fin S.card ↦ (S.sort (· ≤ ·))[i]))).prod
  rw [← List.map_ofFn]
  congr 2
  have hlist (xs : List (Fin 6)) (n : ℕ) (h : xs.length = n) :
      xs = List.ofFn (fun i : Fin n ↦ xs[i.val]'(by omega)) := by
    subst n
    exact List.ofFn_getElem.symm
  exact hlist _ _ (Finset.length_sort _)

private theorem sort_double_complement (i r : Fin 6) :
    ((Finset.univ.erase i).erase r).sort (· ≤ ·) =
      ([0, 1, 2, 3, 4, 5] : List (Fin 6)).filter
        (fun k ↦ decide (k ≠ i ∧ k ≠ r)) := by
  let l := ([0, 1, 2, 3, 4, 5] : List (Fin 6)).filter
    (fun k ↦ decide (k ≠ i ∧ k ≠ r))
  have hset : l.toFinset = (Finset.univ.erase i).erase r := by
    ext k
    fin_cases k <;> simp [l, and_comm]
  have hn : l.Nodup := (by decide : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).Nodup).filter _
  have hp : l.Pairwise (· ≤ ·) :=
    (by decide : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).Pairwise (· ≤ ·)).filter _
  rw [← hset]
  exact (List.toFinset_sort (· ≤ ·) hn).mpr hp

private theorem sort_triple_complement (i j r : Fin 6) :
    (((Finset.univ.erase i).erase j).erase r).sort (· ≤ ·) =
      ([0, 1, 2, 3, 4, 5] : List (Fin 6)).filter
        (fun k ↦ decide (k ≠ i ∧ k ≠ j ∧ k ≠ r)) := by
  let l := ([0, 1, 2, 3, 4, 5] : List (Fin 6)).filter
    (fun k ↦ decide (k ≠ i ∧ k ≠ j ∧ k ≠ r))
  have hset : l.toFinset = ((Finset.univ.erase i).erase j).erase r := by
    ext k
    fin_cases k <;> simp [l, and_comm, and_assoc]
  have hn : l.Nodup := (by decide : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).Nodup).filter _
  have hp : l.Pairwise (· ≤ ·) :=
    (by decide : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).Pairwise (· ≤ ·)).filter _
  rw [← hset]
  exact (List.toFinset_sort (· ≤ ·) hn).mpr hp

private theorem one_word_data (i r : Fin 6) :
    contractWord i (contractWord r volumeWord) =
      if i ≠ r then (fermatOrientInt i r, (fermatCoordinateSet i r).sort (· ≤ ·))
      else (0, []) := by
  simp only [fermatCoordinateSet, sort_double_complement]
  decide +revert +kernel

private theorem two_word_data (i j r : Fin 6) :
    contractWord j (contractWord i (contractWord r volumeWord)) =
      if i ≠ j ∧ i ≠ r ∧ j ≠ r then
        (fermatEpsInt i j r, (((Finset.univ.erase i).erase j).erase r).sort (· ≤ ·))
      else (0, []) := by
  simp only [sort_triple_complement]
  decide +revert +kernel

private theorem integral_one_complement (i r : Fin 6) :
    integralEulerOnePiece r i =
      if h : i ≠ r then fermatOrientInt i r •
        ExteriorAlgebra.ιMulti ℤ 4 (fun t ↦ Pi.basisFun ℤ (Fin 6)
          ((fermatCoordinateSet i r).orderEmbOfFin (fermatCoordinateSet_card h) t))
      else 0 := by
  rw [integral_one_word, one_word_data]
  split_ifs with h
  · exact congrArg (fun x ↦ fermatOrientInt i r • x)
      (coordinateWedge_sort _ _ (fermatCoordinateSet_card h))
  · simp [evalWord]

private theorem integral_two_complement (i j r : Fin 6) :
    integralEulerTwoPiece r i j =
      if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then fermatEpsInt i j r •
        ExteriorAlgebra.ιMulti ℤ 3 (fun t ↦ Pi.basisFun ℤ (Fin 6)
          ((((Finset.univ.erase i).erase j).erase r).orderEmbOfFin
            (fermatTripleComplement_card h) t))
      else 0 := by
  rw [integral_two_word, two_word_data]
  split_ifs with h
  · exact congrArg (fun x ↦ fermatEpsInt i j r • x)
      (coordinateWedge_sort _ _ (fermatTripleComplement_card h))
  · simp [evalWord]

private theorem residueEval_wedge (p : ℕ) {A : Type} [CommRing A]
    [Algebra (ZMod p) A] (v : Fin 6 → A) (k : ℕ) (S : Finset (Fin 6)) (hS : S.card = k) :
    residueIntegralEval (ZMod p) v
      (ExteriorAlgebra.ιMulti ℤ k (fun t ↦ Pi.basisFun ℤ (Fin 6) (S.orderEmbOfFin hS t))) =
        (fermatWedge p v k S hS).1 := by
  have h := exteriorMap_ιMulti
    (fun x : AmbientCotangent ℤ ↦ residueDifferentialMap (ZMod p) v (integerCoordinates A x))
    (residueIntegralEval (ZMod p) v).toRingHom (residueIntegralEval_ι v)
    k (fun t ↦ Pi.basisFun ℤ (Fin 6) (S.orderEmbOfFin hS t))
  simp only [integerCoordinates_basis] at h
  simpa [fermatWedge, residueDifferentialMap,
    exteriorPower.ιMulti_apply_coe] using h

private theorem coordinateEval_wedge (p : ℕ) {A : Type} [CommRing A]
    [Algebra (ZMod p) A] (v : Fin 6 → A) (k : ℕ) (S : Finset (Fin 6)) (hS : S.card = k) :
    integralCoordinateEval (ZMod p) v
      (ExteriorAlgebra.ιMulti ℤ k (fun t ↦ Pi.basisFun ℤ (Fin 6) (S.orderEmbOfFin hS t))) =
        (fermatWedge p v k S hS).1 := by
  have h := exteriorMap_ιMulti
    (fun x : AmbientCotangent ℤ ↦ coordinateDifferentialMap (ZMod p) v (integerCoordinates A x))
    (integralCoordinateEval (ZMod p) v).toRingHom (integralCoordinateEval_ι v)
    k (fun t ↦ Pi.basisFun ℤ (Fin 6) (S.orderEmbOfFin hS t))
  simp only [integerCoordinates_basis] at h
  simpa [fermatWedge, coordinateDifferentialMap,
    exteriorPower.ιMulti_apply_coe] using h

/-- Wilson's four-form has the normalization of the once-contracted Euler form. -/
theorem fermatOmega4_eq_eulerResidueForm (p : ℕ) {A : Type} [CommRing A]
    [Algebra (ZMod p) A] (v : Fin 6 → A) (i : Fin 6) :
    fermatOmega4 p v i = eulerResidueForm (ZMod p) v i := by
  apply Subtype.ext
  rw [eulerResidueForm_coe_sum]
  simp only [fermatOmega4, Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_one_complement]
  split_ifs with h
  · simp only [Submodule.coe_smul, map_zsmul, residueEval_wedge]
    rw [smul_assoc, smul_comm]
  · simp only [map_zero, smul_zero, Submodule.coe_zero]

/-- Wilson's ordered three-form has exactly the contracted Euler-form normalization. -/
theorem fermatOmega3_eq_evaluatedEulerTwo (p : ℕ) {A : Type} [CommRing A]
    [Algebra (ZMod p) A] (v : Fin 6 → A) (i j : Fin 6) :
    fermatOmega3 p v i j = evaluatedEulerTwo (ZMod p) v i j := by
  apply Subtype.ext
  rw [evaluatedEulerTwo_coe_sum]
  simp only [fermatOmega3, Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_two_complement]
  split_ifs with h
  · simp only [Submodule.coe_smul, map_zsmul, coordinateEval_wedge]
    rw [smul_assoc, smul_comm]
  · simp only [map_zero, smul_zero, Submodule.coe_zero]

private theorem fermat_phiNumerator_monomial {R : Type} [CommRing R]
    (e : Fin 6 → ℕ) (i : Fin 6) :
    X i * phiNumeratorMap (fermatF R) i (monomial (toExp e) 1) =
      C (6 * ((e i : R) - 5)) * X i ^ 5 * monomial (toExp e) 1 := by
  have hd : pderiv i (C (6 : R) * X i ^ 5) = C (30 : R) * X i ^ 4 := by
    simp only [pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self, zero_mul, zero_add,
      mul_one, show 5 - 1 = 4 by decide]
    simp only [map_ofNat]
    ring
  have hm : X i * pderiv i (monomial (toExp e) (1 : R)) =
      C (e i : R) * monomial (toExp e) 1 := by
    simpa only [toExp_apply, nsmul_eq_mul, map_natCast] using
      (X_mul_pderiv_monomial (i := i) (m := toExp e) (r := (1 : R)))
  rw [phiNumeratorMap_apply, pderiv_fermat, hd]
  calc
    _ = C (6 : R) * X i ^ 5 * (X i * pderiv i (monomial (toExp e) 1)) -
        C (30 : R) * X i ^ 5 * monomial (toExp e) 1 := by ring
    _ = _ := by rw [hm]; simp only [map_mul, map_sub, map_ofNat]; ring

private theorem cubic_smul_transport {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (x c : A) (η ω E : M)
    (hη : x ^ 2 • η = c • ω) (hω : x • ω = E) : x ^ 3 • η = c • E := by
  calc
    _ = x • (x ^ 2 • η) := by rw [smul_smul, ← pow_succ']
    _ = x • (c • ω) := congrArg (x • ·) hη
    _ = c • (x • ω) := smul_comm _ _ _
    _ = _ := congrArg (c • ·) hω

private theorem deRhamMap_equiv_symm {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (n : ℕ) (ω : deRhamModule R B n) :
    deRhamMap e.toAlgHom n (deRhamMap e.symm.toAlgHom n ω) = ω := by
  have hcomp := congrArg (fun f ↦ f ω) (deRhamMap_comp e.toAlgHom e.symm.toAlgHom n)
  have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id R B := e.comp_symm
  exact hcomp.symm.trans ((congrArg (fun f ↦ deRhamMap f n ω) he).trans
    (congrArg (fun f ↦ f ω) (deRhamMap_id (K := R) (A := B) n)))

private theorem phi_pullback_cubic_clears {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] (F P : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (f : etaleChartRing F ia →ₐ[R] A) :
    f (aeval (etaleCoord F ia) (pderiv ia.1.1 F)) ^ 3 •
        deRhamMap f 4 (phi F ia P) =
      f (aeval (etaleCoord F ia) (phiNumeratorMap F ia.1.1 P)) •
        eulerResidueForm R (fun k ↦ f (etaleCoord F ia k)) ia.1.1 := by
  exact cubic_smul_transport (A := A) (M := deRhamModule R A 4) _ _ _ _ _
    (phi_pullback_denominator_clears F P ia f) (omegaCYChart_pullback_clears F ia f)

private theorem fermat_phi_denominator_cancel {A : Type} [CommRing A]
    (c d t x : A) (hc : (36 : A) * c = 1) (hx : IsRingUnit x) :
    (x * ((6 : A) * x ^ 5) ^ 3) *
      (c * d * t * (@Units.val A (ringMonoid A) (hx.unit⁻¹ ^ 11))) =
      6 * d * x ^ 5 * t := by
  calc
    _ = 6 * ((36 : A) * c) * d *
        (x * @Units.val A (ringMonoid A) hx.unit⁻¹) ^ 11 * x ^ 5 * t := by
      simp only [Units.val_pow_eq_pow_val]
      ring
    _ = _ := by rw [hc, isRingUnit_mul_inv hx]; simp

private theorem fermatPhiExpr_denominator_clears {p : ℕ} [Fact p.Prime]
    (h6 : IsUnit (6 : ZMod p)) {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (e : Fin 6 → ℕ) (v : Fin 6 → A) (i : Fin 6) (hi : IsRingUnit (v i)) :
    (v i * ((6 : A) * v i ^ 5) ^ 3) • fermatPhiExpr p e v i hi =
      (6 * ((e i : A) - 5) * v i ^ 5 * ∏ r : Fin 6, v r ^ e r) •
        eulerResidueForm (ZMod p) v i := by
  have h36 : (36 : ZMod p) ≠ 0 := by
    rw [show (36 : ZMod p) = 6 * 6 by ring]
    exact mul_ne_zero h6.ne_zero h6.ne_zero
  have hc : (36 : A) * algebraMap (ZMod p) A (36 : ZMod p)⁻¹ = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (algebraMap (ZMod p) A) (mul_inv_cancel₀ h36)
  rw [fermatPhiExpr, smul_smul, fermat_phi_denominator_cancel _ _ _ _ hc hi,
    fermatOmega4_eq_eulerResidueForm]
  simp only [map_sub, map_natCast, map_ofNat]

/-- The two local descent forms agree under the inverse chart comparison. -/
theorem fermatChartEquiv_symm_phi {p : ℕ} [Fact p.Prime]
    (h6 : IsUnit (6 : ZMod p)) (e : Fin 6 → ℕ) (ia : ChartIdx) :
    deRhamMap (fermatChartEquiv p h6 ia).symm.toAlgHom 4
        (phi (fermatF (ZMod p)) ia (monomial (toExp e) 1)) = fermatPhi p e ia := by
  let f := (fermatChartEquiv p h6 ia).symm.toAlgHom
  let v := fermatChartVariable p ia
  have hv : (fun r ↦ f (etaleCoord (fermatF (ZMod p)) ia r)) = v :=
    funext fun r ↦ fermatChartEquiv_symm_coord p h6 ia r
  have heval (P : MvPolynomial (Fin 6) (ZMod p)) :
      f (aeval (etaleCoord (fermatF (ZMod p)) ia) P) = aeval v P := by
    rw [comp_aeval_apply, hv]
  have hphi := phi_pullback_cubic_clears (fermatF (ZMod p))
    (monomial (toExp e) 1) ia f
  simp only [hv, heval] at hphi
  simp only [pderiv_fermat, map_mul, map_pow, aeval_X, map_ofNat] at hphi
  have hnum : v ia.1.1 *
      aeval v (phiNumeratorMap (fermatF (ZMod p)) ia.1.1 (monomial (toExp e) 1)) =
        6 * ((e ia.1.1 : fermatChartRing p ia) - 5) * v ia.1.1 ^ 5 *
          ∏ r : Fin 6, v r ^ e r := by
    simpa only [map_mul, map_pow, aeval_X, aeval_C, map_sub, map_natCast, map_ofNat,
      monomial_toExp, map_prod] using
      congrArg (aeval v) (fermat_phiNumerator_monomial (R := ZMod p) e ia.1.1)
  have h6A : IsUnit (6 : fermatChartRing p ia) := by
    simpa only [map_ofNat] using h6.map (algebraMap (ZMod p) (fermatChartRing p ia))
  have hu := (fermatChartVariable_isUnit_i p ia).mul
    ((h6A.mul ((fermatChartVariable_isUnit_i p ia).pow 5)).pow 3)
  apply hu.smul_left_cancel.mp
  rw [fermatPhi_eq_phiExpr, fermatPhiExpr_denominator_clears h6]
  change (v ia.1.1 * (6 * v ia.1.1 ^ 5) ^ 3) • _ = _
  rw [mul_smul, hphi, smul_smul, hnum]

/-- Transport of Wilson's local descent form to the family chart. -/
theorem fermatChartEquiv_phi {p : ℕ} [Fact p.Prime]
    (h6 : IsUnit (6 : ZMod p)) (e : Fin 6 → ℕ) (ia : ChartIdx) :
    deRhamMap (fermatChartEquiv p h6 ia).toAlgHom 4 (fermatPhi p e ia) =
      phi (fermatF (ZMod p)) ia (monomial (toExp e) 1) := by
  exact (congrArg (deRhamMap (fermatChartEquiv p h6 ia).toAlgHom 4)
    (fermatChartEquiv_symm_phi h6 e ia)).symm.trans
      (deRhamMap_equiv_symm (fermatChartEquiv p h6 ia) 4 _)

/-- Orbit sum of Wilson's primitives, transported to the derivative chart. -/
def fermatOrbitPrimitive {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (a : Fin 33) (ia : ChartIdx) :
    deRhamModule (ZMod p) (etaleChartRing (fermatF (ZMod p)) ia) 3 :=
  ∑ e ∈ orbitFinset (B6 a),
    deRhamMap (fermatChartEquiv p (six_isUnit hq) ia).toAlgHom 3 (fermatXi hq e ia)

theorem fermatOrbitPrimitive_diff {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (a : Fin 33) (ia : ChartIdx) :
    deRhamDiff (ZMod p) (etaleChartRing (fermatF (ZMod p)) ia) 3
        (fermatOrbitPrimitive hq a ia) = phiFrame (fermatF (ZMod p)) a ia := by
  simp only [fermatOrbitPrimitive, map_sum, ← deRhamMap_diff, phiFrame, orbitPoly]
  apply Finset.sum_congr rfl
  intro e he
  rw [fermatXi_diff hq e (orbitFinset_sum (QcrFermatWilson.B6_sum a) he)
      (orbitFinset_le_four (QcrFermatWilson.B6_le_four a) he), fermatChartEquiv_phi]

/-- The Fermat closed lift with Wilson's explicitly transported primitives. -/
def fermatClosedCartierLift {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (a : Fin 33) :
    ClosedCartierLift (fermatF (ZMod p)) fermatF_homogeneous (orbitPoly (ZMod p) (B6 a)) where
  primitive := fermatOrbitPrimitive hq a
  primitive_spec := fermatOrbitPrimitive_diff hq a

private theorem fermatOverlapEquiv_deRham_resLeft (p : ℕ) (h6 : IsUnit (6 : ZMod p))
    (ia jb : ChartIdx) (r : ℕ) (ω : deRhamModule (ZMod p) (fermatChartRing p ia) r) :
    deRhamMap (fermatOverlapEquiv p h6 ia jb).toAlgHom r
        (deRhamMap (fermatOverlapResLeft p ia jb) r ω) =
      deRhamMap (resLeft (fermatF (ZMod p)) ia jb) r
        (deRhamMap (fermatChartEquiv p h6 ia).toAlgHom r ω) := by
  exact ((congrArg (fun f ↦ f ω) (deRhamMap_comp (fermatOverlapEquiv p h6 ia jb).toAlgHom
      (fermatOverlapResLeft p ia jb) r)).symm.trans
    (congrArg (fun f ↦ deRhamMap f r ω) (fermatOverlapEquiv_resLeft p h6 ia jb))).trans
      (congrArg (fun f ↦ f ω) (deRhamMap_comp (resLeft (fermatF (ZMod p)) ia jb)
        (fermatChartEquiv p h6 ia).toAlgHom r))

private theorem fermatOverlapEquiv_deRham_resRight (p : ℕ) (h6 : IsUnit (6 : ZMod p))
    (ia jb : ChartIdx) (r : ℕ) (ω : deRhamModule (ZMod p) (fermatChartRing p jb) r) :
    deRhamMap (fermatOverlapEquiv p h6 ia jb).toAlgHom r
        (deRhamMap (fermatOverlapResRight p ia jb) r ω) =
      deRhamMap (resRight (fermatF (ZMod p)) fermatF_homogeneous ia jb) r
        (deRhamMap (fermatChartEquiv p h6 jb).toAlgHom r ω) := by
  exact ((congrArg (fun f ↦ f ω) (deRhamMap_comp (fermatOverlapEquiv p h6 ia jb).toAlgHom
      (fermatOverlapResRight p ia jb) r)).symm.trans
    (congrArg (fun f ↦ deRhamMap f r ω) (fermatOverlapEquiv_resRight p h6 ia jb))).trans
      (congrArg (fun f ↦ f ω) (deRhamMap_comp
        (resRight (fermatF (ZMod p)) fermatF_homogeneous ia jb)
        (fermatChartEquiv p h6 jb).toAlgHom r))

section LaurentCohomology

universe u
variable {R : Type u} [CommRing R]

private theorem exists_fourth_coordinate (a b c : Fin 6) :
    ∃ k : Fin 6, k ≠ a ∧ k ≠ b ∧ k ≠ c := by decide +revert

private theorem exists_fifth_coordinate (a b c d : Fin 6) :
    ∃ k : Fin 6, k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ k ≠ d := by decide +revert

/-- The coefficientwise Laurent homotopy from two-cochains to one-cochains. -/
def laurentPrimitive2 {d : ℤ} (c : Fin 6 → Fin 6 → Fin 6 → LaurentPiece R d)
    (a b : Fin 6) : LaurentPiece R d :=
  ∑ k : Fin 6, (c k a b).filter (fun e ↦ laurentAnchor e = k)

theorem laurentPrimitive2_coeff {d : ℤ}
    (c : Fin 6 → Fin 6 → Fin 6 → LaurentPiece R d)
    (a b : Fin 6) (e : LaurentExponent d) :
    laurentPrimitive2 c a b e = c (laurentAnchor e) a b e := by
  simp [laurentPrimitive2, Finsupp.filter_apply]

theorem laurentPrimitive2_regular {d : ℤ}
    (c : Fin 6 → Fin 6 → Fin 6 → LaurentPiece R d)
    (hc : ∀ a b k, LaurentRegularOn {a, b, k} (c a b k)) (a b : Fin 6) :
    LaurentRegularOn {a, b} (laurentPrimitive2 c a b) := by
  intro e k hk hek
  rw [laurentPrimitive2_coeff]
  by_cases hka : k = laurentAnchor e
  · have hall := laurentAnchor_negative e (hka ▸ hek)
    obtain ⟨j, hja, hjb, hjc⟩ := exists_fourth_coordinate (laurentAnchor e) a b
    exact hc _ _ _ e j (by simp [hja, hjb, hjc]) (hall j)
  · exact hc _ _ _ e k (by simpa [hka] using hk) hek

/-- All second cohomology groups of line bundles on projective five-space vanish. -/
theorem projective_H2_vanish {d : ℤ}
    (c : Fin 6 → Fin 6 → Fin 6 → LaurentPiece R d)
    (hc : ∀ a b k, LaurentRegularOn {a, b, k} (c a b k))
    (hcycle : ∀ a b k l, c b k l - c a k l + c a b l - c a b k = 0) :
    ∃ f : Fin 6 → Fin 6 → LaurentPiece R d,
      (∀ a b, LaurentRegularOn {a, b} (f a b)) ∧
        ∀ a b k, c a b k = f b k - f a k + f a b := by
  refine ⟨laurentPrimitive2 c, laurentPrimitive2_regular c hc, fun a b k ↦ ?_⟩
  ext e
  simp only [Finsupp.add_apply, Finsupp.sub_apply, laurentPrimitive2_coeff]
  have he := congrArg (fun f ↦ f e) (hcycle (laurentAnchor e) a b k)
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.zero_apply] at he
  linear_combination he

/-- The coefficientwise Laurent homotopy from three-cochains to two-cochains. -/
def laurentPrimitive3 {d : ℤ} (c : Fin 6 → Fin 6 → Fin 6 → Fin 6 → LaurentPiece R d)
    (a b k : Fin 6) : LaurentPiece R d :=
  ∑ l : Fin 6, (c l a b k).filter (fun e ↦ laurentAnchor e = l)

theorem laurentPrimitive3_coeff {d : ℤ}
    (c : Fin 6 → Fin 6 → Fin 6 → Fin 6 → LaurentPiece R d)
    (a b k : Fin 6) (e : LaurentExponent d) :
    laurentPrimitive3 c a b k e = c (laurentAnchor e) a b k e := by
  simp [laurentPrimitive3, Finsupp.filter_apply]

theorem laurentPrimitive3_regular {d : ℤ}
    (c : Fin 6 → Fin 6 → Fin 6 → Fin 6 → LaurentPiece R d)
    (hc : ∀ a b k l, LaurentRegularOn {a, b, k, l} (c a b k l)) (a b k : Fin 6) :
    LaurentRegularOn {a, b, k} (laurentPrimitive3 c a b k) := by
  intro e l hl hel
  rw [laurentPrimitive3_coeff]
  by_cases hla : l = laurentAnchor e
  · have hall := laurentAnchor_negative e (hla ▸ hel)
    obtain ⟨j, hja, hjb, hjc, hjd⟩ := exists_fifth_coordinate (laurentAnchor e) a b k
    exact hc _ _ _ _ e j (by simp [hja, hjb, hjc, hjd]) (hall j)
  · exact hc _ _ _ _ e l (by simpa [hla] using hl) hel

/-- All third cohomology groups of line bundles on projective five-space vanish. -/
theorem projective_H3_vanish {d : ℤ}
    (c : Fin 6 → Fin 6 → Fin 6 → Fin 6 → LaurentPiece R d)
    (hc : ∀ a b k l, LaurentRegularOn {a, b, k, l} (c a b k l))
    (hcycle : ∀ a b k l m,
      c b k l m - c a k l m + c a b l m - c a b k m + c a b k l = 0) :
    ∃ f : Fin 6 → Fin 6 → Fin 6 → LaurentPiece R d,
      (∀ a b k, LaurentRegularOn {a, b, k} (f a b k)) ∧
        ∀ a b k l, c a b k l = f b k l - f a k l + f a b l - f a b k := by
  refine ⟨laurentPrimitive3 c, laurentPrimitive3_regular c hc, fun a b k l ↦ ?_⟩
  ext e
  simp only [Finsupp.add_apply, Finsupp.sub_apply, laurentPrimitive3_coeff]
  have he := congrArg (fun f ↦ f e) (hcycle (laurentAnchor e) a b k l)
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.zero_apply] at he
  linear_combination he

/-- Multiplication by the equation, from degree `d - 6` to degree `d`. -/
def laurentEquationMul (F : MvPolynomial (Fin 6) R) (d : ℤ) :
    LaurentPiece R (d - 6) →ₗ[R] LaurentPiece R d where
  toFun c := laurentComponent d (polynomialToLaurent F * laurentPieceMap (d - 6) c)
  map_add' c e := by
    ext v
    simp only [laurentComponent_apply, map_add, mul_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]
  map_smul' r c := by
    ext v
    simp only [laurentComponent_apply, map_smul, mul_smul_comm,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, RingHom.id_apply]

theorem laurentEquationMul_val (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (d : ℤ) (c : LaurentPiece R (d - 6)) :
    laurentPieceMap d (laurentEquationMul F d c) =
      polynomialToLaurent F * laurentPieceMap (d - 6) c := by
  apply laurentPiece_component
  simpa only [Nat.cast_ofNat, show (6 : ℤ) + (d - 6) = d by omega] using
    laurentHomogeneous_mul _ _ (polynomialToLaurent_homogeneous F hF)
      (laurentHomogeneous_piece (d - 6) c)

theorem laurentEquationMul_injective (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (d : ℤ) :
    Function.Injective (laurentEquationMul F d) := by
  intro c e h
  apply laurentPieceMap_injective (d - 6)
  apply sub_eq_zero.mp
  apply smoothEquation_laurent_mul_eq_zero F hs
  rw [mul_sub, ← laurentEquationMul_val F hF, ← laurentEquationMul_val F hF, h, sub_self]

theorem laurentEquationMul_regular (F : MvPolynomial (Fin 6) R)
    (d : ℤ) (S : Finset (Fin 6)) (c : LaurentPiece R (d - 6))
    (hc : LaurentRegularOn S c) : LaurentRegularOn S (laurentEquationMul F d c) :=
  laurentComponent_regular S d _
    (laurentRegular_mul S _ _ (polynomialToLaurent_regular S F)
      ((laurentRegular_piece_iff S (d - 6) c).mpr hc))

private theorem laurentRegularOn_sub {d : ℤ} (S : Finset (Fin 6))
    (f g : LaurentPiece R d) (hf : LaurentRegularOn S f) (hg : LaurentRegularOn S g) :
    LaurentRegularOn S (f - g) := by
  intro e k hk he
  simp only [Finsupp.sub_apply, hf e k hk he, hg e k hk he, sub_self]

/-- Every regular Laurent one-cocycle modulo a smooth sextic is a coboundary modulo
the same equation. This holds in every twist, including `O_X` and `O_X(1)`. -/
theorem hypersurfaceLaurent_H1_vanish (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (d : ℤ)
    (L : Fin 6 → Fin 6 → LaurentPiece R d)
    (hL : ∀ a b, LaurentRegularOn {a, b} (L a b))
    (hcycle : ∀ a b k, ∃ s : LaurentPiece R (d - 6),
      LaurentRegularOn {a, b, k} s ∧
        L b k - L a k + L a b = laurentEquationMul F d s) :
    ∃ f : Fin 6 → LaurentPiece R d, ∃ t : Fin 6 → Fin 6 → LaurentPiece R (d - 6),
      (∀ a, LaurentRegularOn {a} (f a)) ∧
      (∀ a b, LaurentRegularOn {a, b} (t a b)) ∧
      ∀ a b, L a b = f b - f a + laurentEquationMul F d (t a b) := by
  choose s hsreg hdiff using hcycle
  have hsclosed (a b k l : Fin 6) : s b k l - s a k l + s a b l - s a b k = 0 := by
    apply laurentEquationMul_injective F hF hs d
    simp only [map_add, map_sub, map_zero]
    rw [← hdiff b k l, ← hdiff a k l, ← hdiff a b l, ← hdiff a b k]
    abel
  obtain ⟨t, ht, htδ⟩ := projective_H2_vanish s hsreg hsclosed
  let A (a b : Fin 6) := L a b - laurentEquationMul F d (t a b)
  have hAreg (a b : Fin 6) : LaurentRegularOn {a, b} (A a b) :=
    laurentRegularOn_sub _ _ _ (hL a b) (laurentEquationMul_regular F d _ _ (ht a b))
  have hAcycle (a b k : Fin 6) : A a b + A b k = A a k := by
    have h := hdiff a b k
    rw [htδ a b k, map_add, map_sub] at h
    apply sub_eq_zero.mp
    have hz := sub_eq_zero.mpr h
    convert hz using 1
    dsimp only [A]
    abel
  obtain ⟨f, hf, hfδ⟩ := projective_H1_vanish A hAreg hAcycle
  refine ⟨f, t, hf, ht, fun a b ↦ ?_⟩
  exact sub_eq_iff_eq_add.mp (hfδ a b)

/-- Every regular Laurent two-cocycle modulo a smooth sextic is a coboundary modulo
the equation, in every twist. In particular this proves the Laurent `H²(O_X)` vanishing. -/
theorem hypersurfaceLaurent_H2_vanish (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (d : ℤ)
    (L : Fin 6 → Fin 6 → Fin 6 → LaurentPiece R d)
    (hL : ∀ a b k, LaurentRegularOn {a, b, k} (L a b k))
    (hcycle : ∀ a b k l, ∃ s : LaurentPiece R (d - 6),
      LaurentRegularOn {a, b, k, l} s ∧
        L b k l - L a k l + L a b l - L a b k = laurentEquationMul F d s) :
    ∃ f : Fin 6 → Fin 6 → LaurentPiece R d,
    ∃ t : Fin 6 → Fin 6 → Fin 6 → LaurentPiece R (d - 6),
      (∀ a b, LaurentRegularOn {a, b} (f a b)) ∧
      (∀ a b k, LaurentRegularOn {a, b, k} (t a b k)) ∧
      ∀ a b k, L a b k = f b k - f a k + f a b + laurentEquationMul F d (t a b k) := by
  choose s hsreg hdiff using hcycle
  have hsclosed (a b k l m : Fin 6) :
      s b k l m - s a k l m + s a b l m - s a b k m + s a b k l = 0 := by
    apply laurentEquationMul_injective F hF hs d
    simp only [map_add, map_sub, map_zero]
    rw [← hdiff b k l m, ← hdiff a k l m, ← hdiff a b l m,
      ← hdiff a b k m, ← hdiff a b k l]
    abel
  obtain ⟨t, ht, htδ⟩ := projective_H3_vanish s hsreg hsclosed
  let A (a b k : Fin 6) := L a b k - laurentEquationMul F d (t a b k)
  have hAreg (a b k : Fin 6) : LaurentRegularOn {a, b, k} (A a b k) :=
    laurentRegularOn_sub _ _ _ (hL a b k) (laurentEquationMul_regular F d _ _ (ht a b k))
  have hAcycle (a b k l : Fin 6) : A b k l - A a k l + A a b l - A a b k = 0 := by
    have h := hdiff a b k l
    rw [htδ a b k l, map_sub, map_add, map_sub] at h
    have hz := sub_eq_zero.mpr h
    convert hz using 1
    dsimp only [A]
    abel
  obtain ⟨f, hf, hfδ⟩ := projective_H2_vanish A hAreg hAcycle
  refine ⟨f, t, hf, ht, fun a b k ↦ ?_⟩
  exact sub_eq_iff_eq_add.mp (hfδ a b k)

theorem laurentPolynomialPart_homogeneous (n : ℕ) (f : LaurentRing R)
    (hf : LaurentRegular ∅ f) (hd : LaurentHomogeneous n f) :
    (laurentPolynomialPart f).IsHomogeneous n := by
  apply IsHomogeneous.sum _ _ _
  intro e he
  have hne := Finsupp.mem_support_iff.mp he
  have hepos (k : Fin 6) : 0 ≤ e k := by
    by_contra hk
    exact hne (hf e k (by simp) (lt_of_not_ge hk))
  have hedeg : ∑ k, e k = (n : ℤ) := by
    by_contra h
    exact hne (hd e h)
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum]
  have hnat : ∑ k : Fin 6, ((e k).toNat : ℤ) = (n : ℤ) := by
    simpa only [Int.toNat_of_nonneg (hepos _)] using hedeg
  exact_mod_cast hnat

/-- Matching degree-`n` sections on the coordinate cover are homogeneous polynomials. -/
theorem projective_H0_polynomial (n : ℕ) (f : Fin 6 → LaurentPiece R n)
    (hf : ∀ a, LaurentRegularOn {a} (f a)) (hmatch : ∀ a b, f a = f b) :
    ∃ P : MvPolynomial (Fin 6) R, P.IsHomogeneous n ∧
      ∀ a, laurentPieceMap n (f a) = polynomialToLaurent P := by
  let A := laurentPieceMap (n : ℤ) (f 0)
  have hA : LaurentRegular ∅ A := by
    intro e k _ hek
    obtain ⟨a, ha⟩ : ∃ a : Fin 6, a ≠ k := by fin_cases k <;> decide
    have hreg : LaurentRegular {a} A := by
      dsimp only [A]
      rw [hmatch 0 a]
      exact (laurentRegular_piece_iff _ _ _).mpr (hf a)
    exact hreg e k (by simp [Ne.symm ha]) hek
  have hP : polynomialToLaurent (laurentPolynomialPart A) = A := by
    apply polynomialToLaurent_part
    intro e he k
    by_contra hk
    exact (Finsupp.mem_support_iff.mp he) (hA e k (by simp) (lt_of_not_ge hk))
  refine ⟨laurentPolynomialPart A,
    laurentPolynomialPart_homogeneous n A hA (laurentHomogeneous_piece n (f 0)), ?_⟩
  intro a
  rw [hmatch a 0]
  exact hP.symm

/-- Homogeneous sections modulo the equation have global polynomial representatives.
For `n = 6`, this is the Laurent form of `H⁰(X_F, O_X(6)) = S₆/(F)`. -/
theorem hypersurfaceLaurent_H0_polynomial (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (n : ℕ)
    (L : Fin 6 → LaurentPiece R n) (hL : ∀ a, LaurentRegularOn {a} (L a))
    (hmatch : ∀ a b, ∃ c : LaurentPiece R ((n : ℤ) - 6),
      LaurentRegularOn {a, b} c ∧ L b - L a = laurentEquationMul F n c) :
    ∃ P : MvPolynomial (Fin 6) R, P.IsHomogeneous n ∧
    ∃ t : Fin 6 → LaurentPiece R ((n : ℤ) - 6),
      (∀ a, LaurentRegularOn {a} (t a)) ∧
      ∀ a, laurentPieceMap n (L a) = polynomialToLaurent P +
        polynomialToLaurent F * laurentPieceMap ((n : ℤ) - 6) (t a) := by
  choose c hc hdiff using hmatch
  have hcycle (a b k : Fin 6) : c a b + c b k = c a k := by
    apply laurentEquationMul_injective F hF hs n
    rw [map_add, ← hdiff a b, ← hdiff b k, ← hdiff a k]
    abel
  obtain ⟨t, ht, htδ⟩ := projective_H1_vanish c hc hcycle
  let A (a : Fin 6) := L a - laurentEquationMul F n (t a)
  have hAreg (a : Fin 6) : LaurentRegularOn {a} (A a) :=
    laurentRegularOn_sub _ _ _ (hL a) (laurentEquationMul_regular F n _ _ (ht a))
  have hAmatch (a b : Fin 6) : A a = A b := by
    have h := hdiff a b
    rw [htδ a b, map_sub] at h
    apply sub_eq_zero.mp
    have hz := sub_eq_zero.mpr h.symm
    convert hz using 1
    dsimp only [A]
    abel
  obtain ⟨P, hP, hPeq⟩ := projective_H0_polynomial n A hAreg hAmatch
  refine ⟨P, hP, t, ht, fun a ↦ ?_⟩
  have h := hPeq a
  dsimp only [A] at h
  rw [map_sub, laurentEquationMul_val F hF] at h
  exact sub_eq_iff_eq_add.mp h

/-- The kernel in degree six consists exactly of scalar multiples of the equation. -/
theorem hypersurfaceLaurent_degreeSix_kernel (F P : MvPolynomial (Fin 6) R)
    (hs : SmoothWitness F)
    (hP : ∀ a : Fin 6, ∃ c : LaurentPiece R 0,
      LaurentRegularOn {a} c ∧
        polynomialToLaurent P = polynomialToLaurent F * laurentPieceMap 0 c) :
    ∃ r : R, P = r • F := by
  choose c hc hPc using hP
  have hmatch (a b : Fin 6) : c a = c b := by
    apply laurentPieceMap_injective 0
    apply sub_eq_zero.mp
    apply smoothEquation_laurent_mul_eq_zero F hs
    rw [mul_sub, ← hPc a, ← hPc b, sub_self]
  obtain ⟨r, hr, _⟩ := projective_H0_constants c hc hmatch
  refine ⟨r, polynomialToLaurent_injective ?_⟩
  rw [hPc 0, hr 0, laurentPieceMap_single, map_smul]
  change polynomialToLaurent F * algebraMap R (LaurentRing R) r = r • polynomialToLaurent F
  rw [Algebra.smul_def, mul_comm]

end LaurentCohomology

end FermatChartsAndLaurentCohomology

section GlobalDescentAndCartier

attribute [local irreducible] chartCYScalarEquiv overlapCYScalarEquiv
  chartCYThreeEquiv overlapCYThreeEquiv chartCYTangentEquiv overlapCYTangentEquiv
  fermatChartEquiv fermatOverlapEquiv deRhamMap deRhamWedge

section TwistedGlobalSections

universe u
variable {R : Type u} [CommRing R]

/-- Twisted sections on the thirty Jacobian charts have matching homogeneous
representatives on the six coordinate-open Laurent hypersurfaces. -/
theorem affine_twisted_sections_match (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (n : ℕ)
    (f : (ia : ChartIdx) → etaleChartRing F ia)
    (hf : ∀ ia jb, resLeft F ia jb (f ia) =
      (overlapScale F ia jb : overlapRing F ia jb) ^ n * resRight F hF ia jb (f jb))
    (g : (a : Fin 6) → chartRing F a)
    (hg : ∀ (a : Fin 6) (i : AffineCoord a),
      algebraMap (chartRing F a) (etaleChartRing F (affineChartIdx a i)) (g a) =
        f (affineChartIdx a i)) (a b : Fin 6) :
    laurentHypersurfaceCoord F {a, b} a ^ n * laurentChartMap F hF {a, b} a (by simp) (g a) =
      laurentHypersurfaceCoord F {a, b} b ^ n *
        laurentChartMap F hF {a, b} b (by simp) (g b) := by
  let B := laurentHypersurfaceRing F {a, b}
  let : CommRing B := inferInstance
  let : Algebra R B := inferInstance
  let s : AffineCoord a × AffineCoord b → B := fun ij ↦
    aeval (laurentHypersurfaceCoord F {a, b}) (pderiv ij.1.1 F) *
      aeval (laurentHypersurfaceCoord F {a, b}) (pderiv ij.2.1 F)
  apply Localization.algebraMap_injective_of_span_eq_top (Set.range s)
    (laurentHypersurface_pairPartial_span_eq_top F hF hs a b)
  funext ⟨_, ⟨⟨i, j⟩, rfl⟩⟩
  let Bij := Localization.Away (s (i, j))
  let : CommRing Bij := inferInstance
  let : Algebra B Bij := inferInstance
  let : Algebra R Bij := inferInstance
  let : IsScalarTower R B Bij := inferInstance
  let φ : B →ₐ[R] Bij := IsScalarTower.toAlgHom R B Bij
  change φ (_ * _) = φ (_ * _)
  have ha : a ∈ ({a, b} : Finset (Fin 6)) := by simp
  have hb : b ∈ ({a, b} : Finset (Fin 6)) := by simp
  have heval (P : MvPolynomial (Fin 6) R) :
      aeval (fun k ↦ φ (laurentHypersurfaceCoord F {a, b} k)) P =
        φ (aeval (laurentHypersurfaceCoord F {a, b}) P) := by
    have he : aeval (fun k ↦ φ (laurentHypersurfaceCoord F {a, b} k)) =
        φ.comp (aeval (laurentHypersurfaceCoord F {a, b})) := by
      ext k
      simp
    exact congrArg (fun ψ : MvPolynomial (Fin 6) R →ₐ[R] Bij ↦ ψ P) he
  have hu : IsUnit (φ (s (i, j))) := IsLocalization.Away.algebraMap_isUnit (s (i, j))
  let pt : PairPoint F (affineChartIdx a i) (affineChartIdx b j) Bij := {
    coord := fun k ↦ φ (laurentHypersurfaceCoord F {a, b} k)
    equation := by rw [heval, laurentHypersurface_equation, map_zero]
    leftUnit := Units.map φ.toMonoidHom (laurentHypersurfaceCoordinateUnit F {a, b} a ha)
    rightUnit := Units.map φ.toMonoidHom (laurentHypersurfaceCoordinateUnit F {a, b} b hb)
    left_spec := congrArg φ (laurentHypersurfaceCoord_unit F {a, b} a ha)
    right_spec := congrArg φ (laurentHypersurfaceCoord_unit F {a, b} b hb)
    left_partial := by
      rw [heval]
      exact isUnit_of_mul_isUnit_left (by simpa only [s, map_mul] using hu)
    right_partial := by
      rw [heval]
      exact isUnit_of_mul_isUnit_right (by simpa only [s, map_mul] using hu)
  }
  have hl : φ (laurentChartMap F hF {a, b} a ha (g a)) =
      pt.leftEtale hF (f (affineChartIdx a i)) := by
    have hc := congrArg (fun ψ : chartRing F a →ₐ[R] Bij ↦ ψ (g a))
      (laurentChartMap_comp_eq_chartPointMap F hF {a, b} a ha φ pt.equation pt.left_spec)
    exact hc.trans ((etalePointMap_base F hF pt.coord pt.equation (affineChartIdx a i)
      pt.leftUnit pt.left_spec pt.left_partial (g a)).symm.trans
        (congrArg (pt.leftEtale hF) (hg a i)))
  have hr : φ (laurentChartMap F hF {a, b} b hb (g b)) =
      pt.rightEtale hF (f (affineChartIdx b j)) := by
    have hc := congrArg (fun ψ : chartRing F b →ₐ[R] Bij ↦ ψ (g b))
      (laurentChartMap_comp_eq_chartPointMap F hF {a, b} b hb φ pt.equation pt.right_spec)
    exact hc.trans ((etalePointMap_base F hF pt.coord pt.equation (affineChartIdx b j)
      pt.rightUnit pt.right_spec pt.right_partial (g b)).symm.trans
        (congrArg (pt.rightEtale hF) (hg b j)))
  have hm : pt.leftEtale hF (f (affineChartIdx a i)) =
      pt.overlapMap hF (overlapScale F (affineChartIdx a i) (affineChartIdx b j)) ^ n *
        pt.rightEtale hF (f (affineChartIdx b j)) := by
    have he := congrArg (pt.overlapMap hF) (hf (affineChartIdx a i) (affineChartIdx b j))
    rw [map_mul, map_pow] at he
    have hleft := congrArg (fun ψ : etaleChartRing F (affineChartIdx a i) →ₐ[R] Bij ↦
      ψ (f (affineChartIdx a i))) (pt.resLeft_square hF)
    have hright := congrArg (fun ψ : etaleChartRing F (affineChartIdx b j) →ₐ[R] Bij ↦
      ψ (f (affineChartIdx b j))) (pt.resRight_square hF)
    exact hleft.symm.trans (he.trans (congrArg (fun x ↦
      pt.overlapMap hF (overlapScale F (affineChartIdx a i) (affineChartIdx b j)) ^ n * x)
        hright))
  have hscale : pt.overlapMap hF
      (overlapScale F (affineChartIdx a i) (affineChartIdx b j)) =
      (↑pt.leftUnit⁻¹ : Bij) * pt.rightUnit :=
    congrArg (fun u : Bijˣ ↦ (u : Bij)) (pt.scale_unit hF)
  rw [map_mul, map_mul, map_pow, map_pow, hl, hr]
  change pt.coord a ^ n * _ = pt.coord b ^ n * _
  rw [pt.left_spec, pt.right_spec, hm, hscale]
  rw [← mul_assoc, ← mul_pow, ← mul_assoc, Units.mul_inv, one_mul]

/-- Every actual global section of `O_X(n)`, for `n ≥ 0`, is represented by a
homogeneous polynomial of degree `n` on the thirty-open Jacobian cover. -/
theorem hypersurface_twisted_global_sections_polynomial (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (n : ℕ)
    (f : (ia : ChartIdx) → etaleChartRing F ia)
    (hf : ∀ ia jb, resLeft F ia jb (f ia) =
      (overlapScale F ia jb : overlapRing F ia jb) ^ n * resRight F hF ia jb (f jb)) :
    ∃ P : MvPolynomial (Fin 6) R, P.IsHomogeneous n ∧
      ∀ ia, f ia = aeval (etaleCoord F ia) P := by
  have hmatch (a : Fin 6) (i j : AffineCoord a) :
      resLeft F (affineChartIdx a i) (affineChartIdx a j) (f (affineChartIdx a i)) =
        resRight F hF (affineChartIdx a i) (affineChartIdx a j) (f (affineChartIdx a j)) := by
    simpa only [overlapScale_same, Units.val_one, one_pow, one_mul] using
      hf (affineChartIdx a i) (affineChartIdx a j)
  choose g hg using fun a ↦
    (actual_chart_localization_glue F hF hs a (fun i ↦ f (affineChartIdx a i))
      (hmatch a)).exists
  choose Q hQ using fun a ↦ (Ideal.Quotient.mk_surjective (g a))
  change ∀ a, chartMap F a (Q a) = g a at hQ
  let W (a : Fin 6) := polynomialToLaurent (X a ^ n : MvPolynomial (Fin 6) R) *
    affineLaurentLift a (Q a)
  have hW (a : Fin 6) : LaurentHomogeneous (n : ℤ) (W a) := by
    simpa only [add_zero] using laurentHomogeneous_mul _ _
      (polynomialToLaurent_homogeneous _ (isHomogeneous_X_pow a n))
      (affineLaurentLift_homogeneous a (Q a))
  have hWreg (a : Fin 6) : LaurentRegular {a} (W a) :=
    laurentRegular_mul _ _ _ (polynomialToLaurent_regular {a} _)
      (affineLaurentLift_regular a (Q a))
  let L (a : Fin 6) : LaurentPiece R n := laurentComponent n (W a)
  have hLval (a : Fin 6) : laurentPieceMap n (L a) = W a :=
    laurentPiece_component n _ (hW a)
  have hLreg (a : Fin 6) : LaurentRegularOn {a} (L a) :=
    laurentComponent_regular {a} n _ (hWreg a)
  have hLmatch (a b : Fin 6) : ∃ t : LaurentPiece R ((n : ℤ) - 6),
      LaurentRegularOn {a, b} t ∧ L b - L a = laurentEquationMul F n t := by
    let V (c : Fin 6) (hc : c ∈ ({a, b} : Finset (Fin 6))) : regularLaurentRing R {a, b} :=
      polynomialToRegularLaurent {a, b} (X c ^ n) *
        affineRegularLaurentMap {a, b} c hc (Q c)
    have hV (c : Fin 6) (hc : c ∈ ({a, b} : Finset (Fin 6))) :
        laurentHypersurfaceMap F {a, b} (V c hc) =
          laurentHypersurfaceCoord F {a, b} c ^ n *
            laurentChartMap F hF {a, b} c hc (g c) := by
      dsimp only [V]
      rw [map_mul, ← laurentHypersurface_aeval, map_pow, aeval_X,
        ← laurentChartMap_apply, hQ c]
    have hz : laurentHypersurfaceMap F {a, b}
        (V b (by simp) - V a (by simp)) = 0 := by
      rw [map_sub, hV, hV, sub_eq_zero]
      exact (affine_twisted_sections_match F hF hs n f hf g hg a b).symm
    obtain ⟨T, hT⟩ := (laurentHypersurfaceMap_kernel F {a, b} _).mp hz
    have hv : W b - W a = polynomialToLaurent F * T.1 := by
      have h := congrArg Subtype.val hT
      change polynomialToLaurent (X b ^ n : MvPolynomial (Fin 6) R) *
          (affineRegularLaurentMap {a, b} b (by simp) (Q b) : LaurentRing R) -
        polynomialToLaurent (X a ^ n : MvPolynomial (Fin 6) R) *
          (affineRegularLaurentMap {a, b} a (by simp) (Q a) : LaurentRing R) =
        polynomialToLaurent F * T.1 at h
      simpa only [affineRegularLaurentMap_val] using h
    refine ⟨laurentComponent ((n : ℤ) - 6) T.1,
      laurentComponent_regular {a, b} _ T.1 T.2, ?_⟩
    have hc := laurentComponent_mul_right 6 ((n : ℤ) - 6) (polynomialToLaurent F) T.1
      (polynomialToLaurent_homogeneous F hF)
    rw [show (6 : ℤ) + ((n : ℤ) - 6) = n by omega] at hc
    have he : laurentComponent n (W b - W a) =
        laurentEquationMul F n (laurentComponent ((n : ℤ) - 6) T.1) := by
      rw [hv]
      exact hc
    apply laurentPieceMap_injective n
    rw [map_sub, hLval, hLval]
    exact (laurentPiece_component n _ (laurentHomogeneous_sub _ _ (hW b) (hW a))).symm.trans
      (congrArg (laurentPieceMap n) he)
  obtain ⟨P, hP, t, ht, hPt⟩ := hypersurfaceLaurent_H0_polynomial F hF hs n L hLreg hLmatch
  have hgP (a : Fin 6) : g a = chartMap F a (dehomog a P) := by
    let T : regularLaurentRing R {a} :=
      ⟨laurentPieceMap ((n : ℤ) - 6) (t a),
        (laurentRegular_piece_iff {a} _ (t a)).mpr (ht a)⟩
    have he : polynomialToRegularLaurent {a} (X a ^ n) *
        affineRegularLaurentMap {a} a (by simp) (Q a) =
        polynomialToRegularLaurent {a} P + polynomialToRegularLaurent {a} F * T := by
      apply Subtype.ext
      change polynomialToLaurent (X a ^ n : MvPolynomial (Fin 6) R) *
          (affineRegularLaurentMap {a} a (by simp) (Q a) : LaurentRing R) =
        polynomialToLaurent P + polynomialToLaurent F * laurentPieceMap ((n : ℤ) - 6) (t a)
      rw [affineRegularLaurentMap_val]
      exact (hLval a).symm.trans (hPt a)
    have hd := congrArg (regularLaurentDehomog a) he
    rw [map_mul, regularLaurentDehomog_polynomialToRegularLaurent,
      regularLaurentDehomog_affineRegularLaurentMap, map_add, map_mul,
      regularLaurentDehomog_polynomialToRegularLaurent,
      regularLaurentDehomog_polynomialToRegularLaurent,
      map_pow, dehomog_X_self, one_pow, one_mul] at hd
    have h := congrArg (chartMap F a) hd
    rw [map_add, map_mul, chart_equation, zero_mul, add_zero] at h
    exact (hQ a).symm.trans h
  refine ⟨P, hP, ?_⟩
  rintro ⟨⟨i, a⟩, hi⟩
  have h := hg a ⟨i, hi⟩
  rw [hgP] at h
  exact h.symm.trans (etaleCoord_eval F P (affineChartIdx a ⟨i, hi⟩)).symm

end TwistedGlobalSections

section PolynomialKernel

universe u
variable {R : Type u} [CommRing R]

/-- Vanishing on the actual Jacobian charts gives homogeneous Laurent divisibility
by the equation on each ordinary coordinate open. -/
theorem hypersurface_polynomial_vanishing_laurent (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) {n : ℕ} (hP : P.IsHomogeneous n)
    (hz : ∀ ia, aeval (etaleCoord F ia) P = 0) (a : Fin 6) :
    ∃ c : LaurentPiece R ((n : ℤ) - 6), LaurentRegularOn {a} c ∧
      polynomialToLaurent P = polynomialToLaurent F * laurentPieceMap ((n : ℤ) - 6) c := by
  have hchart : chartMap F a (dehomog a P) = 0 := by
    apply chart_eq_of_etale_eq F hF hs a
    intro i
    rw [map_zero]
    exact (etaleCoord_eval F P (affineChartIdx a i)).symm.trans (hz _)
  rw [chartMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, dvd_def] at hchart
  obtain ⟨Q, hQ⟩ := hchart
  let U := regularLaurentCoordinateUnit R {a} a (Finset.mem_singleton_self a)
  let V : regularLaurentRing R {a} := (U : regularLaurentRing R {a}) ^ n *
    (↑U⁻¹ : regularLaurentRing R {a}) ^ 6 * affineRegularLaurentMap {a} a (by simp) Q
  let u := laurentMonomialUnit R (Pi.single a 1)
  have hv : polynomialToLaurent P = polynomialToLaurent F * V.1 := by
    have hmap := congrArg (affineLaurentLift a) hQ
    rw [map_mul, affineLaurentLift_dehomog a P hP,
      affineLaurentLift_dehomog a F hF] at hmap
    calc
      _ = (u : LaurentRing R) ^ n * ((↑u⁻¹ : LaurentRing R) ^ n * polynomialToLaurent P) := by
        rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
      _ = (u : LaurentRing R) ^ n * ((↑u⁻¹ : LaurentRing R) ^ 6 *
          polynomialToLaurent F * affineLaurentLift a Q) := congrArg (fun x ↦ (u : LaurentRing R) ^ n * x) hmap
      _ = _ := by
        change _ = polynomialToLaurent F * ((u : LaurentRing R) ^ n *
          (↑u⁻¹ : LaurentRing R) ^ 6 *
            (affineRegularLaurentMap {a} a (by simp) Q : LaurentRing R))
        rw [affineRegularLaurentMap_val]
        ring
  refine ⟨laurentComponent ((n : ℤ) - 6) V.1,
    laurentComponent_regular {a} _ V.1 V.2, ?_⟩
  have hc := laurentComponent_mul_right 6 ((n : ℤ) - 6) (polynomialToLaurent F) V.1
    (polynomialToLaurent_homogeneous F hF)
  rw [show (6 : ℤ) + ((n : ℤ) - 6) = n by omega, ← hv] at hc
  have he := congrArg (laurentPieceMap n) hc
  rw [laurentPiece_component n _ (polynomialToLaurent_homogeneous P hP)] at he
  exact he.trans (laurentEquationMul_val F hF n _)

/-- In degrees below six, a homogeneous polynomial is determined by its values
on the actual thirty-open hypersurface cover. -/
theorem hypersurface_polynomial_eq_zero_of_degree_lt_six (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) {n : ℕ} (hP : P.IsHomogeneous n)
    (hn : n < 6) (hz : ∀ ia, aeval (etaleCoord F ia) P = 0) : P = 0 := by
  choose c hc hPc using hypersurface_polynomial_vanishing_laurent F P hF hs hP hz
  have hmatch (a b : Fin 6) : c a = c b := by
    apply laurentPieceMap_injective ((n : ℤ) - 6)
    apply sub_eq_zero.mp
    apply smoothEquation_laurent_mul_eq_zero F hs
    rw [mul_sub, ← hPc a, ← hPc b, sub_self]
  have hzero := projective_H0_negative (show (n : ℤ) - 6 < 0 by omega) c hc hmatch
  apply polynomialToLaurent_injective
  rw [map_zero, hPc 0, hzero 0, map_zero, mul_zero]

/-- The degree-six kernel of restriction to the actual hypersurface charts is
exactly the scalar multiples of the equation. -/
theorem hypersurface_degreeSix_polynomial_kernel (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (hP : P.IsHomogeneous 6)
    (hz : ∀ ia, aeval (etaleCoord F ia) P = 0) : ∃ r : R, P = r • F := by
  exact hypersurfaceLaurent_degreeSix_kernel F P hs
    (hypersurface_polynomial_vanishing_laurent F P hF hs hP hz)

end PolynomialKernel

section GlobalNormalSequence

universe u
variable {R : Type u} [CommRing R]

/-- Global projective tangent sections on the actual Jacobian cover lift to six
homogeneous linear polynomials modulo the Euler vector field. -/
theorem projective_tangent_global_linear_lift (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (w : (ia : ChartIdx) → Fin 6 → etaleChartRing F ia)
    (hn : ∀ ia, w ia ia.1.2 = 0)
    (hw : ∀ ia jb k, resLeft F ia jb (w ia k) =
      (overlapScale F ia jb : overlapRing F ia jb) *
        (resRight F hF ia jb (w jb k) -
          overlapCoord F ia jb k * resRight F hF ia jb (w jb ia.1.2))) :
    ∃ Q : Fin 6 → MvPolynomial (Fin 6) R, (∀ k, (Q k).IsHomogeneous 1) ∧
      ∀ ia k, w ia k = aeval (etaleCoord F ia) (Q k) -
        etaleCoord F ia k * aeval (etaleCoord F ia) (Q ia.1.2) := by
  let b (i k : Fin 6) (ia : ChartIdx) :=
    etaleCoord F ia i * w ia k - etaleCoord F ia k * w ia i
  have hb (i k : Fin 6) (ia jb : ChartIdx) : resLeft F ia jb (b i k ia) =
      (overlapScale F ia jb : overlapRing F ia jb) ^ 2 * resRight F hF ia jb (b i k jb) := by
    dsimp only [b]
    rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul,
      resLeft_coord, resLeft_coord, resRight_coord, resRight_coord, hw, hw]
    let s := overlapScale F ia jb
    have hunit : (s : overlapRing F ia jb) ^ 2 * (↑s⁻¹ : overlapRing F ia jb) = s := by
      rw [pow_two, mul_assoc, Units.mul_inv, mul_one]
    calc
      _ = (s : overlapRing F ia jb) *
          (overlapCoord F ia jb i * resRight F hF ia jb (w jb k) -
            overlapCoord F ia jb k * resRight F hF ia jb (w jb i)) := by ring
      _ = (s : overlapRing F ia jb) ^ 2 * (↑s⁻¹ : overlapRing F ia jb) *
          (overlapCoord F ia jb i * resRight F hF ia jb (w jb k) -
            overlapCoord F ia jb k * resRight F hF ia jb (w jb i)) := by rw [hunit]
      _ = _ := by ring
  choose B hB hBeq using fun i k ↦
    hypersurface_twisted_global_sections_polynomial F hF hs 2 (b i k) (hb i k)
  have hskew (i k : Fin 6) : B i k = -B k i := by
    apply eq_neg_iff_add_eq_zero.mpr
    apply hypersurface_polynomial_eq_zero_of_degree_lt_six F _ hF hs
      ((hB i k).add (hB k i)) (by decide)
    intro ia
    rw [map_add, ← hBeq, ← hBeq]
    dsimp only [b]
    ring
  have hcycle (i j k : Fin 6) : X i * B j k - X j * B i k + X k * B i j = 0 := by
    apply hypersurface_polynomial_eq_zero_of_degree_lt_six F _ hF hs
      ((((isHomogeneous_X R i).mul (hB j k)).sub
        ((isHomogeneous_X R j).mul (hB i k))).add
          ((isHomogeneous_X R k).mul (hB i j))) (by decide)
    intro ia
    simp only [map_add, map_sub, map_mul, aeval_X, ← hBeq]
    dsimp only [b]
    ring
  obtain ⟨Q, hQ, hBQ⟩ := homogeneous_bivector_euler_lift h6 B hB hskew hcycle
  refine ⟨Q, hQ, fun ia k ↦ ?_⟩
  have he := congrArg (aeval (etaleCoord F ia)) (hBQ ia.1.2 k)
  rw [← hBeq, map_sub, map_mul, map_mul, aeval_X, aeval_X,
    etaleCoord_normalized, one_mul] at he
  simpa only [b, etaleCoord_normalized, hn, one_mul, mul_zero, sub_zero] using he

private theorem sum_euler_adjust {A : Type*} [CommRing A]
    (v q z g : Fin 6 → A) (c : A) (hv : ∀ k, v k = q k - z k * c) :
    (∑ k, q k * g k) = (∑ k, g k * v k) + c * ∑ k, z k * g k := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [hv k]
  ring

/-- A vanishing Griffiths class is a homogeneous Jacobian relation. The proof
uses actual Čech primitives, global tangent sections, and polynomial descent. -/
theorem gammaH1_mem_jacobian_of_eq_zero (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hP : P.IsHomogeneous 6) (hz : gammaH1 F hF P hP = 0) : P ∈ jacobianIdeal F := by
  classical
  have hx : ∃ h : Cech0 R F 3, cechDelta0 R F hF 3 h = gamma F P :=
    (mkH1Omega3_eq_zero_iff (R := R) (F := F) (hF := hF) (gamma F P)
      (by funext ia jb kc; exact gamma_cech_closed F P hF hP ia jb kc)).mp hz
  let h : Cech0 R F 3 := Classical.choose hx
  have hh : cechDelta0 R F hF 3 h = gamma F P := Classical.choose_spec hx
  let w (ia : ChartIdx) (k : Fin 6) := normalLift F P ia k +
    chartCYTangentEquiv F ia (h ia) (etaleCoord F ia k)
  have hn (ia : ChartIdx) : w ia ia.1.2 = 0 := by
    dsimp only [w]
    rw [normalLift_normalized, etaleCoord_normalized, Derivation.map_one_eq_zero, add_zero]
  obtain ⟨Q, hQ, hwQ⟩ := projective_tangent_global_linear_lift F hF hs h6 w hn
    (corrected_normalLift_glue F P hF hP h hh)
  let A := ∑ k, Q k * pderiv k F
  have hA : A.IsHomogeneous 6 :=
    IsHomogeneous.sum Finset.univ _ 6 fun k _ ↦ (hQ k).mul hF.pderiv
  have hAP (ia : ChartIdx) : aeval (etaleCoord F ia) A = aeval (etaleCoord F ia) P := by
    have hnormal : (∑ k, aeval (etaleCoord F ia) (pderiv k F) * w ia k) =
        aeval (etaleCoord F ia) P := by
      dsimp only [w]
      simp only [mul_add, Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) (normalLift_normal F P ia)
        (derivation_gradient_zero _ _ (chart_gradient_zero F ia)
          (chartCYTangentEquiv F ia (h ia)))).trans (add_zero _)
    have heuler : (∑ k, etaleCoord F ia k * aeval (etaleCoord F ia) (pderiv k F)) = 0 := by
      have he := congrArg (aeval (etaleCoord F ia)) hF.sum_X_mul_pderiv
      simpa only [map_sum, map_mul, aeval_X, map_nsmul, etaleCoord_eval,
        etaleChart_equation, smul_zero] using he
    have hsum := sum_euler_adjust (w ia) (fun k ↦ aeval (etaleCoord F ia) (Q k))
      (etaleCoord F ia) (fun k ↦ aeval (etaleCoord F ia) (pderiv k F))
      (aeval (etaleCoord F ia) (Q ia.1.2)) (hwQ ia)
    have hz : aeval (etaleCoord F ia) (Q ia.1.2) *
        (∑ k, etaleCoord F ia k * aeval (etaleCoord F ia) (pderiv k F)) = 0 :=
      (congrArg (aeval (etaleCoord F ia) (Q ia.1.2) * ·) heuler).trans (mul_zero _)
    have he : aeval (etaleCoord F ia) A =
        ∑ k, aeval (etaleCoord F ia) (Q k) * aeval (etaleCoord F ia) (pderiv k F) := by
      simp only [A, map_sum, map_mul]
    exact he.trans (hsum.trans ((congrArg₂ (· + ·) hnormal hz).trans (add_zero _)))
  obtain ⟨r, hr⟩ := hypersurface_degreeSix_polynomial_kernel F (P - A) hF hs (hP.sub hA)
    (fun ia ↦ by rw [map_sub, hAP, sub_self])
  have hJ (k : Fin 6) : pderiv k F ∈ jacobianIdeal F := Ideal.subset_span ⟨k, rfl⟩
  have hAJ : A ∈ jacobianIdeal F :=
    Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ (Q k) (hJ k)
  have h6F : (6 : R) • F ∈ jacobianIdeal F := by
    have he := hF.sum_X_mul_pderiv
    have hm : (∑ k, X k * pderiv k F) ∈ jacobianIdeal F :=
      Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ (X k) (hJ k)
    rw [he] at hm
    simpa only [ofNat_smul_eq_nsmul] using hm
  have hFJ : F ∈ jacobianIdeal F := by
    have hm := ((jacobianIdeal F).restrictScalars R).smul_mem (↑h6.unit⁻¹ : R) h6F
    simpa only [smul_smul, h6.val_inv_mul, one_smul, Submodule.restrictScalars_mem] using hm
  rw [sub_eq_iff_eq_add.mp hr]
  exact (jacobianIdeal F).add_mem
    (((jacobianIdeal F).restrictScalars R).smul_mem r hFJ) hAJ

/-- The kernel of the degree-six Griffiths map is the full homogeneous Jacobian ideal. -/
theorem gammaH1_eq_zero_iff_mem_jacobian (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hP : P.IsHomogeneous 6) : gammaH1 F hF P hP = 0 ↔ P ∈ jacobianIdeal F :=
  ⟨gammaH1_mem_jacobian_of_eq_zero F P hF hs h6 hP,
    gammaH1_eq_zero_of_mem_jacobian F P hF hP⟩

/-- The kernel has linear polynomial coefficients, with no extra multiple of
the equation needed because six is a unit and Euler's identity applies. -/
theorem gammaH1_eq_zero_iff_linearJacobian (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hP : P.IsHomogeneous 6) : gammaH1 F hF P hP = 0 ↔
      ∃ Q : Fin 6 → MvPolynomial (Fin 6) R,
        (∀ k, (Q k).IsHomogeneous 1) ∧ P = ∑ k, Q k * pderiv k F := by
  rw [gammaH1_eq_zero_iff_mem_jacobian F P hF hs h6 hP]
  constructor
  · exact jacobian_degreeSix_linear_representation F P hF hP
  · rintro ⟨Q, _, rfl⟩
    exact Ideal.sum_mem _ fun k _ ↦
      Ideal.mul_mem_left _ (Q k) (Ideal.subset_span ⟨k, rfl⟩)

/-- The Fermat Griffiths frame is independent in actual Čech cohomology. -/
theorem fermat_gammaFrameH1_linearIndependent (h6 : IsUnit (6 : R)) :
    LinearIndependent R (gammaFrameH1 (fermatF R) fermatF_homogeneous) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hterm (k : Fin 33) : (c k • orbitPoly R (B6 k)).IsHomogeneous 6 := by
    simpa only [smul_eq_C_mul] using
      (numeratorSector_homogeneous _ (frameNumerator_sector (R := R) k)).C_mul (c k)
  have hP : (frameSynth c).IsHomogeneous 6 :=
    IsHomogeneous.sum Finset.univ _ 6 fun k _ ↦ hterm k
  have hz : gammaH1 (fermatF R) fermatF_homogeneous (frameSynth c) hP = 0 := by
    have hsum := gammaH1_sum (fermatF R) fermatF_homogeneous Finset.univ
      (fun k ↦ c k • orbitPoly R (B6 k)) hterm
    refine hsum.trans ((Finset.sum_congr rfl (fun k _ ↦ ?_)).trans hc)
    exact gammaH1_smul (fermatF R) fermatF_homogeneous (c k) (orbitPoly R (B6 k))
      (numeratorSector_homogeneous _ (frameNumerator_sector k))
  have hJ := gammaH1_mem_jacobian_of_eq_zero (fermatF R) (frameSynth c)
    fermatF_homogeneous (smoothWitness_fermat h6) h6 hP hz
  simpa only [frameSynth_coeff] using
    fermat_jacobian_coeff_zero _ hJ (B6 i) (QcrMonomials.B6_le_four i)

/-- The actual Fermat cohomology frame is independent in every characteristic `6q + 1`. -/
theorem fermatF_gammaFrameH1_linearIndependent {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) :
    LinearIndependent (ZMod p) (gammaFrameH1 (fermatF (ZMod p)) fermatF_homogeneous) :=
  fermat_gammaFrameH1_linearIndependent (six_isUnit hq)

end GlobalNormalSequence

private theorem deRhamMap_comp_apply {R A B C : Type} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C]
    (g : B →ₐ[R] C) (f : A →ₐ[R] B) (n : ℕ) (ω : deRhamModule R A n) :
    deRhamMap g n (deRhamMap f n ω) = deRhamMap (g.comp f) n ω :=
  (congrArg (fun m ↦ m ω) (deRhamMap_comp g f n)).symm

private theorem deRhamMap_comp3_smul {R A B C D : Type} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [CommRing D] [Algebra R A] [Algebra R B]
    [Algebra R C] [Algebra R D] (g : C →ₐ[R] D) (f : B →ₐ[R] C) (e : A →ₐ[R] B)
    (n : ℕ) (c : R) (ω : deRhamModule R A n) :
    deRhamMap g n (deRhamMap f n (c • deRhamMap e n ω)) =
      c • deRhamMap ((g.comp f).comp e) n ω := by
  rw [map_smul, map_smul, deRhamMap_comp_apply, deRhamMap_comp_apply]

/-- Pulling a family monomial cocycle back gives Wilson's monomial cocycle exactly. -/
theorem fermatOverlapEquiv_symm_gamma {p : ℕ} [Fact p.Prime]
    (h6 : IsUnit (6 : ZMod p)) (e : Fin 6 → ℕ) (ia jb : ChartIdx) :
    deRhamMap (fermatOverlapEquiv p h6 ia jb).symm.toAlgHom 3
        (gamma (fermatF (ZMod p)) (monomial (toExp e) 1) ia jb) =
      fermatGamma p e ia jb := by
  let f := (fermatOverlapEquiv p h6 ia jb).symm.toAlgHom
  let v := fermatOverlapVar p ia jb
  have hv : (fun r ↦ f (overlapCoord (fermatF (ZMod p)) ia jb r)) = v :=
    funext fun r ↦ fermatOverlapEquiv_symm_coord p h6 ia jb r
  have heval (P : MvPolynomial (Fin 6) (ZMod p)) :
      f (aeval (overlapCoord (fermatF (ZMod p)) ia jb) P) = aeval v P := by
    rw [comp_aeval_apply, hv]
  have hgamma := gamma_pullback_denominator_clears (fermatF (ZMod p))
    (monomial (toExp e) 1) ia jb f
  simp only [hv, heval] at hgamma
  simp only [pderiv_fermat, map_mul, map_pow, aeval_X, map_ofNat] at hgamma
  have h6A : IsUnit (6 : fermatOverlapRing p ia jb) := by
    simpa only [map_ofNat] using h6.map (algebraMap (ZMod p) (fermatOverlapRing p ia jb))
  have hu : IsUnit ((6 : fermatOverlapRing p ia jb) * v ia.1.1 ^ 5 *
      ((6 : fermatOverlapRing p ia jb) * v jb.1.1 ^ 5)) :=
    (h6A.mul ((fermatOverlapVar_isUnit_i p ia jb).pow 5)).mul
      (h6A.mul ((fermatOverlapVar_isUnit_j p ia jb).pow 5))
  apply hu.smul_left_cancel.mp
  change _ = _ • fermatGammaExpr p e v ia.1.1 jb.1.1 _ _
  rw [fermatGammaExpr_denominator_clears h6, fermatOmega3_eq_evaluatedEulerTwo]
  exact hgamma.trans (congrArg (· • evaluatedEulerTwo (ZMod p) v ia.1.1 jb.1.1)
    (by simp only [monomial_toExp, map_prod, map_pow, aeval_X]))

/-- The monomial Griffiths cocycles agree under the canonical overlap isomorphism. -/
theorem fermatOverlapEquiv_gamma {p : ℕ} [Fact p.Prime]
    (h6 : IsUnit (6 : ZMod p)) (e : Fin 6 → ℕ) (ia jb : ChartIdx) :
    deRhamMap (fermatOverlapEquiv p h6 ia jb).toAlgHom 3 (fermatGamma p e ia jb) =
      gamma (fermatF (ZMod p)) (monomial (toExp e) 1) ia jb := by
  exact (congrArg (deRhamMap (fermatOverlapEquiv p h6 ia jb).toAlgHom 3)
    (fermatOverlapEquiv_symm_gamma h6 e ia jb)).symm.trans
      (deRhamMap_equiv_symm (fermatOverlapEquiv p h6 ia jb) 3 _)

/-- The orbit cocycle and the family frame agree without a scalar or sign correction. -/
theorem fermatGammaOrbit_eq_gammaFrame {p : ℕ} [Fact p.Prime]
    (h6 : IsUnit (6 : ZMod p)) (a : Fin 33) (ia jb : ChartIdx) :
    deRhamMap (fermatOverlapEquiv p h6 ia jb).toAlgHom 3 (fermatGammaOrbit p a ia jb) =
      gammaFrame (fermatF (ZMod p)) a ia jb := by
  simp only [fermatGammaOrbit, map_sum, fermatOverlapEquiv_gamma, gammaFrame, orbitPoly,
    gamma]

/-- The transported closed lift agrees with Wilson's closed orbit three-form. -/
theorem fermatClosedCartierLift_val {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (a : Fin 33) (ia jb : ChartIdx) :
    deRhamMap (fermatOverlapEquiv p (six_isUnit hq) ia jb).toAlgHom 3
        (fermatBetaOrbit hq a ia jb) = (fermatClosedCartierLift hq a).val ia jb := by
  have hg := fermatGammaOrbit_eq_gammaFrame (six_isUnit hq) a ia jb
  simp only [fermatGammaOrbit, map_sum] at hg
  simp only [fermatBetaOrbit, fermatBeta, map_sum, map_sub,
    fermatOverlapEquiv_deRham_resRight, fermatOverlapEquiv_deRham_resLeft,
    Finset.sum_sub_distrib]
  simp only [hg]
  simp only [ClosedCartierLift.val, fermatClosedCartierLift, fermatOrbitPrimitive,
    map_sum, gammaFrame]

private theorem fermatGammaOrbit_map {p : ℕ} [Fact p.Prime]
    (h6 : IsUnit (6 : ZMod p)) (F : MvPolynomial (Fin 6) (ZMod p))
    (hF : F = fermatF (ZMod p)) (a : Fin 33) (ia jb : ChartIdx)
    (f : fermatOverlapRing p ia jb →ₐ[ZMod p] overlapRing F ia jb)
    (hf : ∀ r, f (fermatOverlapVar p ia jb r) = overlapCoord F ia jb r) :
    deRhamMap f 3 (fermatGammaOrbit p a ia jb) = gammaFrame F a ia jb := by
  subst F
  have he : f = (fermatOverlapEquiv p h6 ia jb).toAlgHom :=
    fermatOverlapVar_hom_ext ia jb _ _ fun r ↦
      (hf r).trans (fermatOverlapEquiv_variable p h6 ia jb r).symm
  rw [he]
  exact fermatGammaOrbit_eq_gammaFrame h6 a ia jb

private theorem fermatGammaOrbitTwist_eq (p : ℕ) [Fact p.Prime]
    (a : Fin 33) (ia jb : ChartIdx) :
    fermatGammaOrbitTwist p a ia jb =
      deRhamMap (fermatFrobTwistEquiv p (fermatOverlapRing p ia jb)).toAlgHom 3
        (fermatGammaOrbit p a ia jb) := by
  simp only [fermatGammaOrbitTwist, fermatGammaTwist, fermatGammaOrbit, map_sum]

private def fermatTwistedOverlapMap (p : ℕ) [Fact p.Prime]
    (h6 : IsUnit (6 : ZMod p)) (ia jb : ChartIdx) :
    fermatOverlapRing p ia jb →ₐ[ZMod p]
      overlapRing (frobPoly p (fermatF (ZMod p))) ia jb :=
  ((frobTwistOverlapEquiv p (fermatF (ZMod p)) ia jb).toAlgHom.comp
    (FrobTwist.map (p := p) (fermatOverlapEquiv p h6 ia jb).toAlgHom)).comp
      (fermatFrobTwistEquiv p (fermatOverlapRing p ia jb)).toAlgHom

private theorem fermatTwistedOverlapMap_coord (p : ℕ) [Fact p.Prime]
    (h6 : IsUnit (6 : ZMod p)) (ia jb : ChartIdx) (r : Fin 6) :
    fermatTwistedOverlapMap p h6 ia jb (fermatOverlapVar p ia jb r) =
      overlapCoord (frobPoly p (fermatF (ZMod p))) ia jb r := by
  simp only [fermatTwistedOverlapMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    fermatFrobTwistEquiv_apply, FrobTwist.map_tmul, fermatOverlapEquiv_variable,
    frobTwistOverlapEquiv_coord]

/-- Wilson's eigenvalue formula on the actual family overlap rings. -/
theorem fermatClosedCartierLift_cartierCochain {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (a : Fin 33)
    (hP : (orbitPoly (ZMod p) (B6 a)).IsHomogeneous 6) (ia jb : ChartIdx) :
    (fermatClosedCartierLift hq a).cartierCochain p hP ia jb =
      (-(fermatMultinomial p (B6 a) : ZMod p)) •
        gammaFrame (frobPoly p (fermatF (ZMod p))) a ia jb := by
  have := fermatOverlap_hasEtaleFrobSquare hq ia jb
  have hc : (⟨(fermatClosedCartierLift hq a).val ia jb,
      (fermatClosedCartierLift hq a).deRham_closed hP ia jb⟩ :
      (deRhamFrobComplex (ZMod p) p (overlapRing (fermatF (ZMod p)) ia jb)).cycles 3) =
      mapClosedForm p (fermatOverlapEquiv p (six_isUnit hq) ia jb).toAlgHom 3
        (fermatBetaOrbitClosed hq a ia jb) := by
    apply Subtype.ext
    exact (fermatClosedCartierLift_val hq a ia jb).symm
  change overlapCartier p (fermatF (ZMod p)) ia jb 3
    ⟨(fermatClosedCartierLift hq a).val ia jb,
      (fermatClosedCartierLift hq a).deRham_closed hP ia jb⟩ = _
  refine (congrArg (overlapCartier p (fermatF (ZMod p)) ia jb 3) hc).trans ?_
  let g := (frobTwistOverlapEquiv p (fermatF (ZMod p)) ia jb).toAlgHom
  let f := (fermatOverlapEquiv p (six_isUnit hq) ia jb).toAlgHom
  let t := FrobTwist.map (p := p) f
  let e := (fermatFrobTwistEquiv p (fermatOverlapRing p ia jb)).toAlgHom
  have hnat := etaleCartier_natural (ZMod p) p 4 (fermatOverlapCoordinates p ia jb)
    4 (overlapCoordMap (fermatF (ZMod p)) ia jb) f 3 (fermatBetaOrbitClosed hq a ia jb)
  have htrans := (congrArg (deRhamMap g 3) hnat).trans
    (congrArg (fun ω ↦ deRhamMap g 3 (deRhamMap t 3 ω))
      (fermat_orbit_cartier_eigenvalue hq a ia jb))
  have htwist := congrArg (fun ω ↦ deRhamMap g 3 (deRhamMap t 3
      ((-(fermatMultinomial p (B6 a) : ZMod p)) • ω)))
    (fermatGammaOrbitTwist_eq p a ia jb)
  exact htrans.trans (htwist.trans ((deRhamMap_comp3_smul g t e 3 _ _).trans
    (congrArg ((-(fermatMultinomial p (B6 a) : ZMod p)) • ·)
      (fermatGammaOrbit_map (six_isUnit hq) _ (frobPoly_fermat p) a ia jb
        (fermatTwistedOverlapMap p (six_isUnit hq) ia jb)
        (fermatTwistedOverlapMap_coord p (six_isUnit hq) ia jb)))))

/-- The Fermat eigenvalue formula descends to Čech cohomology. -/
theorem fermatClosedCartierLift_cartierClass {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (a : Fin 33)
    (hP : (orbitPoly (ZMod p) (B6 a)).IsHomogeneous 6) :
    (fermatClosedCartierLift hq a).cartierClass p hP =
      (-(fermatMultinomial p (B6 a) : ZMod p)) •
        gammaFrameH1 (frobPoly p (fermatF (ZMod p)))
          (frobPoly_homogeneous p fermatF_homogeneous) a := by
  refine (mkH1Omega3_congr ?_ _ _).trans (mkH1Omega3_smul _ _ _).symm
  funext ia jb
  exact fermatClosedCartierLift_cartierCochain hq a hP ia jb

/-- Two is invertible for every modulus congruent to one modulo six. -/
theorem two_isUnit {p q : ℕ} (hq : p = 6 * q + 1) : IsUnit (2 : ZMod p) :=
  isUnit_of_mul_isUnit_left (show IsUnit ((2 : ZMod p) * 3) by
    norm_num only [show (2 : ZMod p) * 3 = 6 by norm_num]
    exact six_isUnit hq)

/-- The order of the symmetry group is invertible for the allowed moduli. -/
theorem sixtyFour_isUnit {p q : ℕ} (hq : p = 6 * q + 1) : IsUnit (64 : ZMod p) := by
  convert (two_isUnit hq).pow 6 using 1
  norm_num

/-- The actual Fermat Cartier matrix in the fixed Griffiths frame. -/
theorem fermatF_hasCartierMatrix {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) :
    HasCartierMatrix p (fermatF (ZMod p)) fermatF_homogeneous
      (smoothWitness_fermat (six_isUnit hq)) tauPolynomial_fermatF (two_isUnit hq)
      (fermatActualMatrix p) := by
  intro a
  rw [cartierOnH1_frame, cartierOnH1_eq_of_lift p _ _ _ _ _ _ _
    (fermatClosedCartierLift hq a), fermatClosedCartierLift_cartierClass]
  simp only [fermatActualMatrix, Matrix.diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The explicit Fermat matrix represents Cartier and has unit determinant. -/
theorem fermatF_hasInvertibleCartierMatrix {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) :
    HasCartierMatrix p (fermatF (ZMod p)) fermatF_homogeneous
        (smoothWitness_fermat (six_isUnit hq)) tauPolynomial_fermatF (two_isUnit hq)
        (fermatActualMatrix p) ∧ IsUnit (fermatActualMatrix p).det :=
  ⟨fermatF_hasCartierMatrix hq, fermatActualMatrix_det_isUnit hq⟩

/-- Every Cartier matrix over the localized family has nonzero determinant:
Fermat frame independence identifies its specialization with the explicit diagonal. -/
theorem localizedF_cartierMatrix_det_ne_zero {p q : ℕ} [Fact p.Prime]
    [CharP (Rloc (ZMod p)) p] (hq : p = 6 * q + 1)
    (M : Matrix (Fin 33) (Fin 33) (Rloc (ZMod p))) (h2 : IsUnit (2 : Rloc (ZMod p)))
    (hM : HasCartierMatrix p (localizedF (ZMod p)) localizedF_homogeneous
      localizedF_smooth tauPolynomial_localizedF h2 M) : M.det ≠ 0 := by
  let ψ := smoothFrameFermatSpecialization (six_isUnit hq)
  have hsp := hM.baseChange ψ (fermatF (ZMod p))
    (localizedF_fermat_specialization_eq (six_isUnit hq)) fermatF_homogeneous
    (smoothWitness_fermat (six_isUnit hq)) tauPolynomial_fermatF (two_isUnit hq)
  have hind : LinearIndependent (ZMod p)
      (gammaFrameH1 (frobPoly p (fermatF (ZMod p)))
        (frobPoly_homogeneous p fermatF_homogeneous)) := by
    have htransport (G : MvPolynomial (Fin 6) (ZMod p)) (hG : G.IsHomogeneous 6)
        (he : G = fermatF (ZMod p)) : LinearIndependent (ZMod p) (gammaFrameH1 G hG) := by
      subst G
      exact fermatF_gammaFrameH1_linearIndependent hq
    exact htransport _ _ (frobPoly_fermat p)
  have he : M.map ψ = fermatActualMatrix p := hsp.unique (fermatF_hasCartierMatrix hq) hind
  apply det_ne_zero_of_specialization ψ M
  rw [he]
  exact (fermatActualMatrix_det_isUnit hq).ne_zero

end GlobalDescentAndCartier

end QcrFermatCartier
