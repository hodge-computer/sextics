import Proposal.QcrMonomials
import Proposal.QcrEtaleCharts
import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex
import HodgeComputer.Constructions.CechDeRham.CechHodge

/-!
# Degree-six numerator coordinates for the quadric-contact family

The numerator character is the product of the residue character and the ambient
determinant character. In particular its polynomials are odd under `τ`.
-/

set_option autoImplicit false

noncomputable section

namespace QcrHodgeFrame

open MvPolynomial QcrMonomials QcrEtaleCharts
open scoped BigOperators

universe u

variable {R : Type u} [CommRing R]

/-- The canonical list of all 37 degree-six numerator orbits. -/
abbrev numeratorOrbit (R : Type u) [CommRing R] (i : NumeratorIdx) :
    MvPolynomial (Fin 6) R := orbitPoly R (numeratorTuple i)

theorem numeratorOrbit_tau (i : NumeratorIdx) :
    tauPolynomial R (numeratorOrbit R i) = -numeratorOrbit R i :=
  tauPolynomial_orbit_odd _ (numeratorTuple_pairedEven i) (numeratorTuple_odd i)

private theorem canonical_check :
    ∀ a0 a3 : Fin 7, a3.val ≤ a0.val → a0.val + a3.val ≤ 6 →
      (a0.val + a3.val) % 2 = 0 →
    ∀ a1 a4 : Fin 7, a4.val ≤ a1.val → a0.val + a1.val + a3.val + a4.val ≤ 6 →
      (a1.val + a4.val) % 2 = 0 →
    ∀ a5 : Fin 7, a0.val + a1.val + a3.val + a4.val + a5.val ≤ 6 →
      ((6 - (a0.val + a1.val + a3.val + a4.val + a5.val)) + a5.val) % 2 = 0 →
      (a3.val + a4.val + a5.val) % 2 = 1 →
      ∃ i : NumeratorIdx,
        ![a0.val, a1.val, 6 - (a0.val + a1.val + a3.val + a4.val + a5.val),
          a3.val, a4.val, a5.val] = numeratorTuple i := by
  set_option synthInstance.maxSize 4096 in
    decide +kernel

private theorem numeratorTuple_complete_canonical (e : Tuple) (hd : totalDeg e = 6)
    (hp : pairedEven e) (ho : yParity e = 1) (h03 : e 3 ≤ e 0) (h14 : e 4 ≤ e 1) :
    ∃ i : NumeratorIdx, e = numeratorTuple i := by
  dsimp [totalDeg] at hd
  have h2 : e 2 = 6 - (e 0 + e 1 + e 3 + e 4 + e 5) := by omega
  obtain ⟨i, hi⟩ := canonical_check
    ⟨e 0, by omega⟩ ⟨e 3, by omega⟩ h03 (by change e 0 + e 3 ≤ 6; omega) hp.1
    ⟨e 1, by omega⟩ ⟨e 4, by omega⟩ h14 (by change e 0 + e 1 + e 3 + e 4 ≤ 6; omega) hp.2.1
    ⟨e 5, by omega⟩ (by change e 0 + e 1 + e 3 + e 4 + e 5 ≤ 6; omega) (by simpa only [← h2] using hp.2.2) ho
  refine ⟨i, ?_⟩
  have ht : e = ![e 0, e 1, e 2, e 3, e 4, e 5] := by
    funext k
    fin_cases k <;> rfl
  exact ht.trans (by simpa only [← h2] using hi)

/-- No degree-six odd paired orbit is omitted from the canonical list. -/
theorem numeratorTuple_complete (e : Tuple) (hd : totalDeg e = 6)
    (hp : pairedEven e) (ho : yParity e = 1) :
    ∃ i : NumeratorIdx, canonical e = numeratorTuple i := by
  have hd' : totalDeg (canonical e) = 6 := by
    simp [canonical, totalDeg] at *
    omega
  have hp' : pairedEven (canonical e) := by
    simp [canonical, pairedEven] at *
    omega
  have ho' : yParity (canonical e) = 1 := by
    simp [canonical, yParity, pairedEven] at *
    omega
  exact numeratorTuple_complete_canonical _ hd' hp' ho' (min_le_max ..) (min_le_max ..)

theorem self_mem_canonical_orbit (e : Tuple) : e ∈ orbitFinset (canonical e) := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton]
  by_cases h03 : e 0 ≤ e 3 <;> by_cases h14 : e 1 ≤ e 4
  · right; right; right
    funext k
    fin_cases k <;> simp [canonical, sw0, sw1] <;> omega
  · right; left
    funext k
    fin_cases k <;> simp [canonical, sw0] <;> omega
  · right; right; left
    funext k
    fin_cases k <;> simp [canonical, sw1] <;> omega
  · left
    funext k
    fin_cases k <;> simp [canonical] <;> omega

theorem mem_numeratorOrbit_iff (e : Tuple) (i : NumeratorIdx) :
    e ∈ orbitFinset (numeratorTuple i) ↔ canonical e = numeratorTuple i := by
  constructor
  · intro he
    exact (canonical_of_mem he).trans (numeratorTuple_canonical i)
  · intro he
    rw [← he]
    exact self_mem_canonical_orbit e

/-- The support and exchange conditions defining the degree-six numerator character.
The exchanges act on coefficients, while paired signs and tau constrain the support. -/
def NumeratorSector (P : MvPolynomial (Fin 6) R) : Prop :=
  (∀ e : Tuple, P.coeff (toExp e) ≠ 0 →
    totalDeg e = 6 ∧ pairedEven e ∧ yParity e = 1) ∧
  ∀ e : Tuple, P.coeff (toExp e) = P.coeff (toExp (canonical e))

/-- Synthesis from the 37 canonical orbit coordinates. -/
def numeratorSynth (c : NumeratorIdx → R) : MvPolynomial (Fin 6) R :=
  ∑ i : NumeratorIdx, c i • numeratorOrbit R i

@[simp] theorem numeratorSynth_coeff (c : NumeratorIdx → R) (i : NumeratorIdx) :
    (numeratorSynth c).coeff (toExp (numeratorTuple i)) = c i := by
  simp only [numeratorSynth, coeff_sum, coeff_smul, numeratorOrbit, numeratorOrbit_coeff,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem numeratorSynth_injective : Function.Injective (numeratorSynth (R := R)) := by
  intro c d h
  funext i
  simpa using congrArg (fun P : MvPolynomial (Fin 6) R ↦
    P.coeff (toExp (numeratorTuple i))) h

/-- Every polynomial in the numerator character has its canonical orbit expansion. -/
theorem numeratorSector_expansion (P : MvPolynomial (Fin 6) R) (hP : NumeratorSector P) :
    P = numeratorSynth (fun i ↦ P.coeff (toExp (numeratorTuple i))) := by
  ext m
  let e : Tuple := fun k ↦ m k
  have hm : toExp e = m := by ext k; rfl
  rw [← hm]
  by_cases he : ∃ i : NumeratorIdx, canonical e = numeratorTuple i
  · obtain ⟨i, hi⟩ := he
    rw [hP.2 e, hi]
    simp only [numeratorSynth, coeff_sum, coeff_smul, numeratorOrbit,
      orbitPoly_coeff, mem_numeratorOrbit_iff, hi, numeratorTuple_injective.eq_iff]
    simp
  · have hz : P.coeff (toExp e) = 0 := by
      by_contra hn
      obtain ⟨hd, hp, ho⟩ := hP.1 e hn
      exact he (numeratorTuple_complete e hd hp ho)
    rw [hz]
    simp only [numeratorSynth, coeff_sum, coeff_smul, numeratorOrbit,
      orbitPoly_coeff, mem_numeratorOrbit_iff]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hn : ¬canonical e = numeratorTuple i := fun hi ↦ he ⟨i, hi⟩
    simp only [hn, ↓reduceIte, smul_zero]

/-- The 37 orbit coefficients are unique over every commutative base ring. -/
theorem numeratorSector_unique (P : MvPolynomial (Fin 6) R) (hP : NumeratorSector P) :
    ∃! c : NumeratorIdx → R, P = numeratorSynth c := by
  refine ⟨fun i ↦ P.coeff (toExp (numeratorTuple i)), numeratorSector_expansion P hP, ?_⟩
  intro c hc
  exact numeratorSynth_injective (hc.symm.trans (numeratorSector_expansion P hP))

/-- The numerator support and exchange conditions are linear. -/
def numeratorSector : Submodule R (MvPolynomial (Fin 6) R) where
  carrier := {P | NumeratorSector P}
  zero_mem' := by simp [NumeratorSector]
  add_mem' := by
    intro P Q hP hQ
    constructor
    · intro e he
      by_cases hp : P.coeff (toExp e) = 0
      · apply hQ.1 e
        intro hq
        exact he (by simp [hp, hq])
      · exact hP.1 e hp
    · intro e
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP.2 e, hQ.2 e]
  smul_mem' := by
    intro c P hP
    constructor
    · intro e he
      apply hP.1 e
      intro hp
      exact he (by simp [hp])
    · intro e
      simp only [coeff_smul, hP.2 e]

theorem orbit_pairedEven (a e : Tuple) (ha : pairedEven a) (he : e ∈ orbitFinset a) :
    pairedEven e := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simp [pairedEven, sw0, sw1] at * <;> omega

theorem canonical_idempotent (e : Tuple) : canonical (canonical e) = canonical e := by
  funext k
  fin_cases k <;> simp [canonical]

theorem numeratorOrbit_mem_sector (i : NumeratorIdx) : NumeratorSector (numeratorOrbit R i) := by
  constructor
  · intro e he
    have hm : e ∈ orbitFinset (numeratorTuple i) := by
      by_contra hn
      exact he (by simp [numeratorOrbit, orbitPoly_coeff, hn])
    exact ⟨(orbit_totalDeg _ _ hm).trans (numeratorTuple_degree i),
      orbit_pairedEven _ _ (numeratorTuple_pairedEven i) hm,
      (orbit_yParity _ _ (numeratorTuple_pairedEven i) hm).trans (numeratorTuple_odd i)⟩
  · intro e
    simp only [numeratorOrbit, orbitPoly_coeff, mem_numeratorOrbit_iff, canonical_idempotent]

theorem numeratorSynth_mem_sector (c : NumeratorIdx → R) :
    NumeratorSector (numeratorSynth c) := by
  change (∑ i : NumeratorIdx, c i • numeratorOrbit R i) ∈ numeratorSector
  exact (numeratorSector (R := R)).sum_mem fun i _ ↦
    (numeratorSector (R := R)).smul_mem (c i) (numeratorOrbit_mem_sector i)

/-- The 37 canonical orbits are an actual basis of the support-defined numerator space. -/
def numeratorBasis : Module.Basis NumeratorIdx R (numeratorSector (R := R)) :=
  Module.Basis.ofEquivFun
    { toFun := fun P i ↦ P.1.coeff (toExp (numeratorTuple i))
      invFun := fun c ↦ ⟨numeratorSynth c, numeratorSynth_mem_sector c⟩
      left_inv := fun P ↦ Subtype.ext (numeratorSector_expansion P.1 P.2).symm
      right_inv := fun c ↦ funext (numeratorSynth_coeff c)
      map_add' := by intro P Q; funext i; simp
      map_smul' := by intro c P; funext i; exact coeff_smul _ _ _ }

/-- The 33 chosen bounded orbit numerators. -/
def frameSynth (a : Fin 33 → R) : MvPolynomial (Fin 6) R :=
  ∑ i : Fin 33, a i • orbitPoly R (B6 i)

/-- The four Jacobian relations with their four scalar coefficients. -/
def relationSynth (F : MvPolynomial (Fin 6) R) (q : Fin 4 → R) :
    MvPolynomial (Fin 6) R :=
  ∑ r : Fin 4, q r • jacobianRelation F r

@[simp] theorem frameSynth_extra_coeff (a : Fin 33 → R) (j : Fin 4) :
    (frameSynth a).coeff (toExp (extraMonomial j)) = 0 := by
  change (∑ i : Fin 33, a i • orbitPoly R (numeratorTuple (Sum.inl i))).coeff
    (toExp (numeratorTuple (Sum.inr j))) = 0
  simp only [coeff_sum, coeff_smul, numeratorOrbit_coeff, Sum.inr_ne_inl, ↓reduceIte,
    smul_zero, Finset.sum_const_zero]

/-- Inverting the four-by-four minor gives existence of the 33-plus-4 decomposition. -/
theorem frame_decomposition_exists (F P : MvPolynomial (Fin 6) R)
    (hF : ∀ r : Fin 4, NumeratorSector (jacobianRelation F r))
    (hP : NumeratorSector P) (hu : IsUnit (frameMinorDet F)) :
    ∃ a : Fin 33 → R, ∃ q : Fin 4 → R, P = frameSynth a + relationSynth F q := by
  obtain ⟨q, hq⟩ := exists_clear_extra F P hu
  let Q := P - relationSynth F q
  have hQ : NumeratorSector Q := by
    apply (numeratorSector (R := R)).sub_mem hP
    change (∑ r : Fin 4, q r • jacobianRelation F r) ∈ numeratorSector
    exact (numeratorSector (R := R)).sum_mem fun r _ ↦
      (numeratorSector (R := R)).smul_mem (q r) (hF r)
  refine ⟨fun i ↦ Q.coeff (toExp (B6 i)), q, ?_⟩
  have he := numeratorSector_expansion Q hQ
  have hz (j : Fin 4) : Q.coeff (toExp (extraMonomial j)) = 0 := by
    simpa only [Q, relationSynth, smul_eq_C_mul] using hq j
  simp only [numeratorSynth, Fintype.sum_sum_type, numeratorOrbit, numeratorTuple,
    Sum.elim_inl, Sum.elim_inr, hz, zero_smul, Finset.sum_const_zero, add_zero] at he
  change Q = frameSynth _ at he
  dsimp [Q] at he
  exact sub_eq_iff_eq_add.mp he

/-- The invertible minor also makes the coefficients in that decomposition unique. -/
theorem frame_decomposition_injective (F : MvPolynomial (Fin 6) R)
    (hu : IsUnit (frameMinorDet F)) :
    Function.Injective (fun v : (Fin 33 → R) × (Fin 4 → R) ↦
      frameSynth v.1 + relationSynth F v.2) := by
  intro v w hvw
  have hm : IsUnit (frameMinorMat F).transpose :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by simpa [frameMinorDet] using hu)
  have hq : v.2 = w.2 := by
    apply Matrix.mulVec_injective_of_isUnit hm
    funext j
    have he := congrArg (fun P : MvPolynomial (Fin 6) R ↦
      P.coeff (toExp (extraMonomial j))) hvw
    simpa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, relationSynth, coeff_smul,
      Matrix.mulVec, dotProduct, frameMinorMat, mul_comm] using he
  apply Prod.ext ?_ hq
  have ha : frameSynth v.1 = frameSynth w.1 := by simpa only [hq, add_left_inj] using hvw
  have he : numeratorSynth (Sum.elim v.1 (fun _ ↦ 0)) =
      numeratorSynth (Sum.elim w.1 (fun _ ↦ 0)) := by
    simpa [numeratorSynth, Fintype.sum_sum_type, numeratorOrbit, numeratorTuple,
      frameSynth] using ha
  exact funext fun i ↦ congrFun (numeratorSynth_injective he) (Sum.inl i)

/-- The precise unique `37 / 4 = 33` polynomial numerator presentation. -/
theorem frame_decomposition_unique (F P : MvPolynomial (Fin 6) R)
    (hF : ∀ r : Fin 4, NumeratorSector (jacobianRelation F r))
    (hP : NumeratorSector P) (hu : IsUnit (frameMinorDet F)) :
    ∃! v : (Fin 33 → R) × (Fin 4 → R), P = frameSynth v.1 + relationSynth F v.2 := by
  obtain ⟨a, q, h⟩ := frame_decomposition_exists F P hF hP hu
  refine ⟨(a, q), h, fun v hv ↦ ?_⟩
  exact frame_decomposition_injective F hu (hv.symm.trans h)

@[simp] theorem frameSynth_coeff (a : Fin 33 → R) (i : Fin 33) :
    (frameSynth a).coeff (toExp (B6 i)) = a i := by
  change (∑ j : Fin 33, a j • orbitPoly R (numeratorTuple (Sum.inl j))).coeff
    (toExp (numeratorTuple (Sum.inl i))) = a i
  simp only [coeff_sum, coeff_smul, numeratorOrbit_coeff, Sum.inl.injEq,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- At Fermat the four relations are exactly six times the four extra orbit numerators. -/
theorem jacobianRelation_fermat (r : Fin 4) :
    jacobianRelation (fermatF R) r = (6 : R) • numeratorOrbit R (Sum.inr r) := by
  fin_cases r <;>
    simp [jacobianRelation, pderiv_fermat, numeratorOrbit, numeratorTuple, extraMonomial,
      orbitPoly, orbitFinset, sw0, sw1, monomial_toExp, Fin.prod_univ_succ,
      smul_eq_C_mul] <;> ring

theorem jacobianRelation_fermat_sector (r : Fin 4) :
    NumeratorSector (jacobianRelation (fermatF R) r) := by
  rw [jacobianRelation_fermat]
  exact (numeratorSector (R := R)).smul_mem 6 (numeratorOrbit_mem_sector (Sum.inr r))

/-- The 33 bounded orbits and four Jacobian relations give unique Fermat coordinates. -/
theorem fermat_frame_decomposition (P : MvPolynomial (Fin 6) R)
    (h6 : IsUnit (6 : R)) (hP : NumeratorSector P) :
    ∃! v : (Fin 33 → R) × (Fin 4 → R),
      P = frameSynth v.1 + relationSynth (fermatF R) v.2 :=
  frame_decomposition_unique _ P jacobianRelation_fermat_sector hP
    (frameMinorDet_fermat_isUnit h6)

/-- The 33 Fermat numerators are independent modulo the full homogeneous Jacobian ideal. -/
theorem fermatFrame_linearIndependent :
    LinearIndependent R (fun i : Fin 33 ↦
      (Ideal.Quotient.mkₐ R (jacobianIdeal (fermatF R))) (orbitPoly R (B6 i))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hm : frameSynth c ∈ jacobianIdeal (fermatF R) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (Ideal.Quotient.mkₐ R (jacobianIdeal (fermatF R))) (frameSynth c) = 0
    simpa only [frameSynth, map_sum, map_smul] using hc
  simpa only [frameSynth_coeff] using
    fermat_jacobian_coeff_zero _ hm (B6 i) (B6_le_four i)

/-! ## The explicit local Griffiths top-form cochain -/

/-- The numerator of `∂ᵢ(P/Fᵢ)`, as a linear map in `P`. -/
def phiNumeratorMap (F : MvPolynomial (Fin 6) R) (i : Fin 6) :
    MvPolynomial (Fin 6) R →ₗ[R] MvPolynomial (Fin 6) R :=
  pderiv i F • (pderiv i : Derivation R (MvPolynomial (Fin 6) R)
    (MvPolynomial (Fin 6) R)).toLinearMap - pderiv i (pderiv i F) • LinearMap.id

@[simp] theorem phiNumeratorMap_apply (F P : MvPolynomial (Fin 6) R) (i : Fin 6) :
    phiNumeratorMap F i P = pderiv i F * pderiv i P - pderiv i (pderiv i F) * P := rfl

/-- The actual coefficient `(Fᵢ ∂ᵢP - Fᵢᵢ P)/Fᵢ²` in the localized chart ring. -/
def phiCoefficientMap (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    MvPolynomial (Fin 6) R →ₗ[R] etaleChartRing F ia :=
  ((↑(etaleChart_partial_isUnit F ia).unit⁻¹ : etaleChartRing F ia) ^ 2) •
    ((etaleChartMap F ia).toLinearMap.comp
      ((dehomog ia.1.2).toLinearMap.comp (phiNumeratorMap F ia.1.1)))

/-- The local four-form `φᵢ(P) = ∂ᵢ(P/Fᵢ) ω_CY` on the actual Jacobian chart.
A total degree-four lift uses the component `-φ`, with the library's convention. -/
def phi (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    MvPolynomial (Fin 6) R →ₗ[R]
      HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4 :=
  ((LinearMap.toSpanSingleton (etaleChartRing F ia)
    (HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4)
    (omegaCYChart F ia)).restrictScalars R).comp (phiCoefficientMap F ia)

@[simp] theorem phi_apply (F P : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    phi F ia P = phiCoefficientMap F ia P • omegaCYChart F ia := rfl

/-- The local top cochains for the 33 specified numerators. -/
def phiFrame (F : MvPolynomial (Fin 6) R) (a : Fin 33) (ia : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4 :=
  phi F ia (orbitPoly R (B6 a))

/-- The numerator selected by the protected target. -/
def alphaANumerator (R : Type u) [CommRing R] : MvPolynomial (Fin 6) R :=
  orbitPoly R (B6 28)

theorem alphaANumerator_eq : alphaANumerator R = X 0 ^ 3 * X 3 ^ 3 := by
  exact QcrMonomials.orbitPoly_source R

/-! ## Verification of the universal family's four numerator relations -/

@[simp] theorem numeratorSynth_zero : numeratorSynth (0 : NumeratorIdx → R) = 0 := by
  simp [numeratorSynth]

theorem numeratorSynth_add (c d : NumeratorIdx → R) :
    numeratorSynth (c + d) = numeratorSynth c + numeratorSynth d := by
  simp only [numeratorSynth, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem numeratorSynth_single (i : NumeratorIdx) (c : R) :
    numeratorSynth (Pi.single i c) = c • numeratorOrbit R i := by
  classical
  unfold numeratorSynth
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
  · intro j _ hji
    simp only [Pi.single_eq_of_ne hji, zero_smul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Sparse orbit coordinates for the derivatives of the forty invariant equation orbits. -/
def equationRelationCoordinates (R : Type u) [CommRing R] :
    Fin 40 → Fin 4 → NumeratorIdx → R :=
  ![
    ![0, 0, Pi.single (Sum.inr 2) 6, 0],
    ![0, 0, Pi.single (Sum.inl 0) 4, Pi.single (Sum.inr 2) 2],
    ![0, 0, Pi.single (Sum.inr 3) 2, Pi.single (Sum.inl 0) 4],
    ![0, 0, 0, Pi.single (Sum.inr 3) 6],
    ![0, Pi.single (Sum.inl 4) 1, Pi.single (Sum.inl 2) 3, Pi.single (Sum.inl 1) 1],
    ![0, Pi.single (Sum.inl 6) 1, Pi.single (Sum.inl 3) 1, Pi.single (Sum.inl 2) 3],
    ![0, Pi.single (Sum.inl 1) 4, Pi.single (Sum.inl 4) 4, 0],
    ![0, Pi.single (Sum.inl 7) 2, Pi.single (Sum.inl 5) 2, 0],
    ![0, Pi.single (Sum.inl 2) 4, Pi.single (Sum.inl 6) 2, Pi.single (Sum.inl 4) 2],
    ![0, Pi.single (Sum.inl 9) 2, 0, Pi.single (Sum.inl 5) 2],
    ![0, Pi.single (Sum.inl 3) 4, 0, Pi.single (Sum.inl 6) 4],
    ![0, Pi.single (Sum.inl 5) 6 + Pi.single (Sum.inl 10) 1, Pi.single (Sum.inl 9) 1,
      Pi.single (Sum.inl 7) 1],
    ![0, Pi.single (Sum.inl 7) 4, Pi.single (Sum.inl 10) 2, 0],
    ![0, Pi.single (Sum.inl 8) 8 + Pi.single (Sum.inr 1) 2, 0, 0],
    ![0, Pi.single (Sum.inl 9) 4, 0, Pi.single (Sum.inl 10) 2],
    ![0, Pi.single (Sum.inr 1) 6, 0, 0],
    ![Pi.single (Sum.inl 19) 1, 0, Pi.single (Sum.inl 12) 3, Pi.single (Sum.inl 11) 1],
    ![Pi.single (Sum.inl 21) 1, 0, Pi.single (Sum.inl 13) 1, Pi.single (Sum.inl 12) 3],
    ![Pi.single (Sum.inl 22) 1, Pi.single (Sum.inl 15) 1, Pi.single (Sum.inl 14) 2, 0],
    ![Pi.single (Sum.inl 24) 1, Pi.single (Sum.inl 17) 1, 0, Pi.single (Sum.inl 14) 2],
    ![Pi.single (Sum.inl 25) 1, Pi.single (Sum.inl 14) 4, Pi.single (Sum.inl 17) 1,
      Pi.single (Sum.inl 15) 1],
    ![Pi.single (Sum.inl 26) 1, Pi.single (Sum.inl 16) 6 + Pi.single (Sum.inl 18) 1, 0, 0],
    ![Pi.single (Sum.inl 11) 4, 0, Pi.single (Sum.inl 19) 4, 0],
    ![Pi.single (Sum.inl 27) 2, 0, Pi.single (Sum.inl 20) 2, 0],
    ![Pi.single (Sum.inl 12) 4, 0, Pi.single (Sum.inl 21) 2, Pi.single (Sum.inl 19) 2],
    ![Pi.single (Sum.inl 29) 2, 0, 0, Pi.single (Sum.inl 20) 2],
    ![Pi.single (Sum.inl 13) 4, 0, 0, Pi.single (Sum.inl 21) 4],
    ![Pi.single (Sum.inl 14) 4, Pi.single (Sum.inl 25) 1, Pi.single (Sum.inl 24) 1,
      Pi.single (Sum.inl 22) 1],
    ![Pi.single (Sum.inl 15) 4, Pi.single (Sum.inl 22) 4, Pi.single (Sum.inl 25) 2, 0],
    ![Pi.single (Sum.inl 16) 4, Pi.single (Sum.inl 26) 2, 0, 0],
    ![Pi.single (Sum.inl 30) 2, Pi.single (Sum.inl 23) 4, 0, 0],
    ![Pi.single (Sum.inl 17) 4, Pi.single (Sum.inl 24) 4, 0, Pi.single (Sum.inl 25) 2],
    ![Pi.single (Sum.inl 18) 4, Pi.single (Sum.inl 26) 4, 0, 0],
    ![Pi.single (Sum.inl 20) 6 + Pi.single (Sum.inl 31) 1, 0, Pi.single (Sum.inl 29) 1,
      Pi.single (Sum.inl 27) 1],
    ![Pi.single (Sum.inl 23) 6 + Pi.single (Sum.inl 32) 1, Pi.single (Sum.inl 30) 1, 0, 0],
    ![Pi.single (Sum.inl 27) 4, 0, Pi.single (Sum.inl 31) 2, 0],
    ![Pi.single (Sum.inl 28) 8 + Pi.single (Sum.inr 0) 2, 0, 0, 0],
    ![Pi.single (Sum.inl 29) 4, 0, 0, Pi.single (Sum.inl 31) 2],
    ![Pi.single (Sum.inl 30) 4, Pi.single (Sum.inl 32) 4, 0, 0],
    ![Pi.single (Sum.inr 0) 6, 0, 0, 0]]

/-- Sparse orbit coordinates for the derivatives of the forty invariant equation orbits. -/
private def coordinatesNat :
    Fin 40 → Fin 4 → NumeratorIdx → ℕ :=
  ![
    ![0, 0, Pi.single (Sum.inr 2) 6, 0],
    ![0, 0, Pi.single (Sum.inl 0) 4, Pi.single (Sum.inr 2) 2],
    ![0, 0, Pi.single (Sum.inr 3) 2, Pi.single (Sum.inl 0) 4],
    ![0, 0, 0, Pi.single (Sum.inr 3) 6],
    ![0, Pi.single (Sum.inl 4) 1, Pi.single (Sum.inl 2) 3, Pi.single (Sum.inl 1) 1],
    ![0, Pi.single (Sum.inl 6) 1, Pi.single (Sum.inl 3) 1, Pi.single (Sum.inl 2) 3],
    ![0, Pi.single (Sum.inl 1) 4, Pi.single (Sum.inl 4) 4, 0],
    ![0, Pi.single (Sum.inl 7) 2, Pi.single (Sum.inl 5) 2, 0],
    ![0, Pi.single (Sum.inl 2) 4, Pi.single (Sum.inl 6) 2, Pi.single (Sum.inl 4) 2],
    ![0, Pi.single (Sum.inl 9) 2, 0, Pi.single (Sum.inl 5) 2],
    ![0, Pi.single (Sum.inl 3) 4, 0, Pi.single (Sum.inl 6) 4],
    ![0, Pi.single (Sum.inl 5) 6 + Pi.single (Sum.inl 10) 1, Pi.single (Sum.inl 9) 1,
      Pi.single (Sum.inl 7) 1],
    ![0, Pi.single (Sum.inl 7) 4, Pi.single (Sum.inl 10) 2, 0],
    ![0, Pi.single (Sum.inl 8) 8 + Pi.single (Sum.inr 1) 2, 0, 0],
    ![0, Pi.single (Sum.inl 9) 4, 0, Pi.single (Sum.inl 10) 2],
    ![0, Pi.single (Sum.inr 1) 6, 0, 0],
    ![Pi.single (Sum.inl 19) 1, 0, Pi.single (Sum.inl 12) 3, Pi.single (Sum.inl 11) 1],
    ![Pi.single (Sum.inl 21) 1, 0, Pi.single (Sum.inl 13) 1, Pi.single (Sum.inl 12) 3],
    ![Pi.single (Sum.inl 22) 1, Pi.single (Sum.inl 15) 1, Pi.single (Sum.inl 14) 2, 0],
    ![Pi.single (Sum.inl 24) 1, Pi.single (Sum.inl 17) 1, 0, Pi.single (Sum.inl 14) 2],
    ![Pi.single (Sum.inl 25) 1, Pi.single (Sum.inl 14) 4, Pi.single (Sum.inl 17) 1,
      Pi.single (Sum.inl 15) 1],
    ![Pi.single (Sum.inl 26) 1, Pi.single (Sum.inl 16) 6 + Pi.single (Sum.inl 18) 1, 0, 0],
    ![Pi.single (Sum.inl 11) 4, 0, Pi.single (Sum.inl 19) 4, 0],
    ![Pi.single (Sum.inl 27) 2, 0, Pi.single (Sum.inl 20) 2, 0],
    ![Pi.single (Sum.inl 12) 4, 0, Pi.single (Sum.inl 21) 2, Pi.single (Sum.inl 19) 2],
    ![Pi.single (Sum.inl 29) 2, 0, 0, Pi.single (Sum.inl 20) 2],
    ![Pi.single (Sum.inl 13) 4, 0, 0, Pi.single (Sum.inl 21) 4],
    ![Pi.single (Sum.inl 14) 4, Pi.single (Sum.inl 25) 1, Pi.single (Sum.inl 24) 1,
      Pi.single (Sum.inl 22) 1],
    ![Pi.single (Sum.inl 15) 4, Pi.single (Sum.inl 22) 4, Pi.single (Sum.inl 25) 2, 0],
    ![Pi.single (Sum.inl 16) 4, Pi.single (Sum.inl 26) 2, 0, 0],
    ![Pi.single (Sum.inl 30) 2, Pi.single (Sum.inl 23) 4, 0, 0],
    ![Pi.single (Sum.inl 17) 4, Pi.single (Sum.inl 24) 4, 0, Pi.single (Sum.inl 25) 2],
    ![Pi.single (Sum.inl 18) 4, Pi.single (Sum.inl 26) 4, 0, 0],
    ![Pi.single (Sum.inl 20) 6 + Pi.single (Sum.inl 31) 1, 0, Pi.single (Sum.inl 29) 1,
      Pi.single (Sum.inl 27) 1],
    ![Pi.single (Sum.inl 23) 6 + Pi.single (Sum.inl 32) 1, Pi.single (Sum.inl 30) 1, 0, 0],
    ![Pi.single (Sum.inl 27) 4, 0, Pi.single (Sum.inl 31) 2, 0],
    ![Pi.single (Sum.inl 28) 8 + Pi.single (Sum.inr 0) 2, 0, 0, 0],
    ![Pi.single (Sum.inl 29) 4, 0, 0, Pi.single (Sum.inl 31) 2],
    ![Pi.single (Sum.inl 30) 4, Pi.single (Sum.inl 32) 4, 0, 0],
    ![Pi.single (Sum.inr 0) 6, 0, 0, 0]]

private def castCoords (v : NumeratorIdx → ℕ) : NumeratorIdx → R := fun n ↦ (v n : R)
private theorem castCoords_zero : castCoords (R := R) 0 = 0 := by
  funext n
  simp [castCoords]
private theorem castCoords_single (n : NumeratorIdx) (k : ℕ) :
    castCoords (R := R) (Pi.single n k) = Pi.single n (k : R) := by
  funext m
  simp [castCoords, Pi.single_apply]
private theorem castCoords_add (a b : NumeratorIdx → ℕ) :
    castCoords (R := R) (a + b) = castCoords a + castCoords b := by
  funext n
  exact Nat.cast_add _ _
private theorem vec_map {α β : Type*} {n : ℕ} (f : α → β) (a : α) (v : Fin n → α) :
    f ∘ Matrix.vecCons a v = Matrix.vecCons (f a) (f ∘ v) := by
  funext i
  cases i using Fin.cases <;> rfl
private theorem vec_map_nil {α β : Type*} (f : α → β) : f ∘ ![] = ![] := by
  funext i
  exact Fin.elim0 i
private theorem coordinates_cast_fun :
    ((fun v : Fin 4 → NumeratorIdx → ℕ ↦ castCoords (R := R) ∘ v) ∘ coordinatesNat) =
      equationRelationCoordinates R := by
  simp only [coordinatesNat, equationRelationCoordinates, vec_map, castCoords_zero,
    castCoords_single, castCoords_add, vec_map_nil, Nat.cast_ofNat, Nat.cast_one]

private def shifted (a : Tuple) (i j : Fin 6) : Tuple :=
  fun k ↦ (a k - if k = j then 1 else 0) + if k = i then 1 else 0
private def orbitData (a : Tuple) : List Tuple := (orbitList a).dedup
private def crossData (a : Tuple) (i j : Fin 6) : List Tuple :=
  (orbitData a).flatMap fun m ↦ List.replicate (m j) (shifted m i j)
private def relationData (e : Fin 40) : Fin 4 → List Tuple :=
  ![crossData (E40 e) 0 3 ++ crossData (E40 e) 3 0,
    crossData (E40 e) 1 4 ++ crossData (E40 e) 4 1,
    crossData (E40 e) 2 5, crossData (E40 e) 5 2]
private def synthData (e : Fin 40) (r : Fin 4) : List Tuple :=
  ((List.finRange 33).map Sum.inl ++ (List.finRange 4).map Sum.inr).flatMap fun n ↦
    (List.replicate (coordinatesNat e r n) (orbitData (numeratorTuple n))).flatten
private theorem data_check : ∀ (e : Fin 40) (r : Fin 4),
    (relationData e r).Perm (synthData e r) := by
  decide +kernel

private def interpret (l : List Tuple) : MvPolynomial (Fin 6) R :=
  (l.map fun m ↦ monomial (toExp m) 1).sum
private theorem interpret_orbit (a : Tuple) : interpret (orbitData a) = orbitPoly R a := by
  unfold interpret orbitData orbitPoly
  rw [← List.sum_toFinset _ (List.nodup_dedup _)]
  simp [List.toFinset_dedup, orbitList_toFinset]
private theorem cross_monomial (a : Tuple) (i j : Fin 6) :
    X i * pderiv j (monomial (toExp a) (1 : R)) =
      a j • monomial (toExp (shifted a i j)) (1 : R) := by
  rw [pderiv_monomial, X, monomial_mul_monomial, smul_monomial]
  simp only [one_mul, toExp_apply, nsmul_eq_mul, mul_one]
  congr 2
  ext k
  simp [shifted, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, eq_comm, add_comm]
private theorem interpret_cross (a : Tuple) (i j : Fin 6) :
    interpret (crossData a i j) = X i * pderiv j (orbitPoly R a) := by
  rw [← interpret_orbit]
  unfold interpret crossData
  generalize orbitData a = l
  induction l with
  | nil => simp
  | cons m l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
        List.sum_replicate, List.map_cons, List.sum_cons, map_add, mul_add, ih, cross_monomial]
private theorem interpret_flatMap {α : Type*} (l : List α) (f : α → List Tuple) :
    interpret (l.flatMap f) = (l.map fun x ↦ interpret (f x) : List (MvPolynomial (Fin 6) R)).sum := by
  induction l with
  | nil => simp [interpret]
  | cons a l ih => simpa only [List.flatMap_cons, interpret, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons] using congrArg (interpret (f a) + ·) ih
private theorem interpret_replicate (k : ℕ) (l : List Tuple) :
    interpret (List.replicate k l).flatten = k • (interpret l : MvPolynomial (Fin 6) R) := by
  induction k with
  | zero => simp [interpret]
  | succ k ih => simpa only [List.replicate_succ, List.flatten_cons, interpret,
      List.map_append, List.sum_append, succ_nsmul'] using congrArg (interpret l + ·) ih
private theorem interpret_synth (e : Fin 40) (r : Fin 4) :
    interpret (synthData e r) = numeratorSynth (fun n ↦ (coordinatesNat e r n : R)) := by
  simp only [synthData, interpret_flatMap, interpret_replicate, interpret_orbit,
    List.map_append, List.sum_append, List.map_map, Function.comp_def, numeratorSynth,
    Fintype.sum_sum_type, Fin.sum_univ_def, numeratorOrbit, Nat.cast_smul_eq_nsmul]
private theorem interpret_append (l k : List Tuple) :
    interpret (l ++ k) = (interpret l : MvPolynomial (Fin 6) R) + interpret k := by
  simp only [interpret, List.map_append, List.sum_append]
private theorem interpret_relation (e : Fin 40) (r : Fin 4) :
    interpret (relationData e r) = jacobianRelation (orbitPoly R (E40 e)) r := by
  fin_cases r <;> simp only [relationData, jacobianRelation,
    Matrix.cons_val_zero', Matrix.cons_val_succ', interpret_append, interpret_cross]
private theorem interpret_perm {l k : List Tuple} (h : l.Perm k) :
    (interpret l : MvPolynomial (Fin 6) R) = interpret k := (h.map _).sum_eq

/-- Every derivative relation of an equation orbit lies in the numerator sector.
The calculation is over an arbitrary commutative ring, with integral coefficients. -/
theorem equationRelation_expansion (e : Fin 40) (r : Fin 4) :
    jacobianRelation (orbitPoly R (E40 e)) r =
      numeratorSynth (equationRelationCoordinates R e r) := by
  have hc : (fun n ↦ (coordinatesNat e r n : R)) = equationRelationCoordinates R e r :=
    congrFun (congrFun coordinates_cast_fun e) r
  exact (interpret_relation e r).symm.trans
    (((interpret_perm (data_check e r)).trans (interpret_synth e r)).trans
      (congrArg numeratorSynth hc))

theorem equationRelation_sector (e : Fin 40) (r : Fin 4) :
    NumeratorSector (jacobianRelation (orbitPoly R (E40 e)) r) := by
  rw [equationRelation_expansion]
  exact numeratorSynth_mem_sector _

theorem jacobianRelation_universal_expansion (r : Fin 4) :
    jacobianRelation (universalF R) r =
      ∑ e : Fin 40, (X e : MvPolynomial (Fin 40) R) •
        jacobianRelation (orbitPoly (MvPolynomial (Fin 40) R) (E40 e)) r := by
  fin_cases r <;>
    simp [jacobianRelation, universalF, smul_eq_C_mul, Finset.mul_sum,
      Finset.sum_add_distrib, mul_left_comm]

theorem jacobianRelation_universal_sector (r : Fin 4) :
    NumeratorSector (jacobianRelation (universalF R) r) := by
  rw [jacobianRelation_universal_expansion]
  exact (numeratorSector (R := MvPolynomial (Fin 40) R)).sum_mem fun e _ ↦
    (numeratorSector (R := MvPolynomial (Fin 40) R)).smul_mem (X e)
      (equationRelation_sector e r)

theorem NumeratorSector.map {S : Type*} [CommRing S] (f : R →+* S)
    {P : MvPolynomial (Fin 6) R} (hP : NumeratorSector P) : NumeratorSector (map f P) := by
  constructor
  · intro e he
    apply hP.1 e
    intro hn
    exact he (by simp only [coeff_map, hn, map_zero])
  · intro e
    simp only [coeff_map, hP.2 e]

theorem jacobianRelation_localized_sector (r : Fin 4) :
    NumeratorSector (jacobianRelation (localizedF R) r) := by
  rw [localizedF, jacobianRelation_map]
  exact (jacobianRelation_universal_sector r).map _

/-- The explicit smooth-frame localization has a unique 33-plus-4 numerator decomposition. -/
theorem localized_frame_decomposition (P : MvPolynomial (Fin 6) (Rloc R))
    (hP : NumeratorSector P) :
    ∃! v : (Fin 33 → Rloc R) × (Fin 4 → Rloc R),
      P = frameSynth v.1 + relationSynth (localizedF R) v.2 :=
  frame_decomposition_unique _ P jacobianRelation_localized_sector hP localizedF_frame

/-! ## Explicit inversion of the frame minor -/

/-- The eliminated coefficients are obtained by the inverse transpose of the four-by-four minor. -/
def frameRelationCoordinates (F P : MvPolynomial (Fin 6) R) : Fin 4 → R :=
  (frameMinorMat F).transpose⁻¹.mulVec (fun j ↦ P.coeff (toExp (extraMonomial j)))

/-- The retained coefficients after eliminating the four extra orbits. -/
def frameCoordinates (F P : MvPolynomial (Fin 6) R) : Fin 33 → R :=
  fun i ↦ (P - relationSynth F (frameRelationCoordinates F P)).coeff (toExp (B6 i))

theorem frameRelationCoordinates_clear (F P : MvPolynomial (Fin 6) R)
    (hu : IsUnit (frameMinorDet F)) (j : Fin 4) :
    (P - relationSynth F (frameRelationCoordinates F P)).coeff
      (toExp (extraMonomial j)) = 0 := by
  have hvec : (frameMinorMat F).transpose.mulVec (frameRelationCoordinates F P) =
      (fun j ↦ P.coeff (toExp (extraMonomial j))) := by
    rw [frameRelationCoordinates, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (by simpa only [Matrix.det_transpose, frameMinorDet] using hu),
      Matrix.one_mulVec]
  simp only [coeff_sub, relationSynth, coeff_sum, coeff_smul, smul_eq_mul]
  apply sub_eq_zero.mpr
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, frameMinorMat, mul_comm]
    using (congrFun hvec j).symm

/-- The four eliminated coefficients and 33 retained coefficients give the exact numerator. -/
theorem frame_decomposition_explicit (F P : MvPolynomial (Fin 6) R)
    (hF : ∀ r : Fin 4, NumeratorSector (jacobianRelation F r))
    (hP : NumeratorSector P) (hu : IsUnit (frameMinorDet F)) :
    P = frameSynth (frameCoordinates F P) + relationSynth F (frameRelationCoordinates F P) := by
  let Q := P - relationSynth F (frameRelationCoordinates F P)
  have hQ : NumeratorSector Q := by
    apply (numeratorSector (R := R)).sub_mem hP
    change (∑ r : Fin 4, frameRelationCoordinates F P r • jacobianRelation F r) ∈
      numeratorSector
    exact (numeratorSector (R := R)).sum_mem fun r _ ↦
      (numeratorSector (R := R)).smul_mem _ (hF r)
  have he := numeratorSector_expansion Q hQ
  have hz (j : Fin 4) : Q.coeff (toExp (extraMonomial j)) = 0 :=
    frameRelationCoordinates_clear F P hu j
  simp only [numeratorSynth, Fintype.sum_sum_type, numeratorOrbit, numeratorTuple,
    Sum.elim_inl, Sum.elim_inr, hz, zero_smul, Finset.sum_const_zero, add_zero] at he
  exact sub_eq_iff_eq_add.mp he

theorem numeratorSector_tau (P : MvPolynomial (Fin 6) R) (hP : NumeratorSector P) :
    tauPolynomial R P = -P := by
  rw [numeratorSector_expansion P hP]
  simp only [numeratorSynth, map_sum, map_smul, numeratorOrbit_tau,
    smul_neg, Finset.sum_neg_distrib]

theorem alphaANumerator_sector : NumeratorSector (alphaANumerator R) :=
  numeratorOrbit_mem_sector (Sum.inl 28)

@[simp] theorem phiCoefficientMap_apply (F P : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    phiCoefficientMap F ia P =
      (↑(etaleChart_partial_isUnit F ia).unit⁻¹ : etaleChartRing F ia) ^ 2 *
        etaleChartMap F ia (dehomog ia.1.2
          (pderiv ia.1.1 F * pderiv ia.1.1 P - pderiv ia.1.1 (pderiv ia.1.1 F) * P)) := rfl

/-- The displayed local top cochain is closed because the chart has no five-forms. -/
theorem phi_closed (F P : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamDiff R _ 4 (phi F ia P) = 0 :=
  chartTopForm_closed F ia _

/-! ## The explicit Griffiths overlap forms -/

/-- Send the six formal coordinate differentials to the differentials of six functions. -/
def coordinateDifferentialMap (R : Type u) [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] (z : Fin 6 → A) :
    AmbientCotangent A →ₗ[A] KaehlerDifferential R A :=
  (Pi.basisFun A (Fin 6)).constr A (fun k ↦ KaehlerDifferential.D R A (z k))

/-- The actual three-form obtained from `ιⱼ ιᵢ Ω_Euler` by coordinate substitution. -/
def evaluatedEulerTwo (R : Type u) [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] (z : Fin 6 → A) (i j : Fin 6) :
    HodgeComputer.CechDeRham.deRhamModule R A 3 :=
  exteriorPower.map 3 (coordinateDifferentialMap R z) (freeResidueTwo z i j)

@[simp] theorem evaluatedEulerTwo_self {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i : Fin 6) : evaluatedEulerTwo R z i i = 0 := by
  rw [evaluatedEulerTwo, freeResidueTwo_self, map_zero]

theorem evaluatedEulerTwo_antisymm {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i j : Fin 6) :
    evaluatedEulerTwo R z j i = -evaluatedEulerTwo R z i j := by
  rw [evaluatedEulerTwo, freeResidueTwo_antisymm, map_neg]
  rfl

/-- Euler's two relations imply the three-form Koszul relation. -/
theorem evaluatedEulerTwo_gradient {A : Type u} [CommRing A] [Algebra R A]
    (z v : Fin 6 → A) (hE : ∑ m, z m * v m = 0)
    (hD : coordinateDifferentialMap R z v = 0) (i j k : Fin 6) :
    v i • evaluatedEulerTwo R z j k - v j • evaluatedEulerTwo R z i k +
      v k • evaluatedEulerTwo R z i j = 0 :=
  freeResidueTwo_map_gradient (coordinateDifferentialMap R z) z v hE hD i j k

/-- The coefficient `P/(FᵢFⱼ)` in the actual pairwise-overlap ring. -/
def gammaCoefficientMap (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    MvPolynomial (Fin 6) R →ₗ[R] overlapRing F ia jb :=
  ((↑(overlap_units F ia jb).1.unit⁻¹ : overlapRing F ia jb) *
    ↑(overlap_units F ia jb).2.2.unit⁻¹) • (aeval (overlapCoord F ia jb)).toLinearMap

/-- The Griffiths residue three-form, linear in its degree-six numerator. -/
def gammaMap (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    MvPolynomial (Fin 6) R →ₗ[R]
      HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3 :=
  ((LinearMap.toSpanSingleton (overlapRing F ia jb)
    (HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3)
    (evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1)).restrictScalars R).comp
      (gammaCoefficientMap F ia jb)

/-- `γᵢⱼ(P) = P Ωᵢⱼ/(FᵢFⱼ)`, dehomogenized in the left overlap coordinates. -/
def gamma (F P : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3 :=
  gammaMap F ia jb P

theorem gamma_formula (F P : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    gamma F P ia jb =
      ((↑(overlap_units F ia jb).1.unit⁻¹ : overlapRing F ia jb) *
        ↑(overlap_units F ia jb).2.2.unit⁻¹ * aeval (overlapCoord F ia jb) P) •
          evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1 := rfl

@[simp] theorem gamma_eq_zero_of_same_partial (F P : MvPolynomial (Fin 6) R)
    (ia jb : ChartIdx) (hij : ia.1.1 = jb.1.1) : gamma F P ia jb = 0 := by
  let c : overlapRing F ia jb :=
    (↑(overlap_units F ia jb).1.unit⁻¹ : overlapRing F ia jb) *
      ↑(overlap_units F ia jb).2.2.unit⁻¹ * aeval (overlapCoord F ia jb) P
  have hz : evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1 = 0 :=
    (congrArg (fun i : Fin 6 ↦ evaluatedEulerTwo R (overlapCoord F ia jb) i jb.1.1)
      hij).trans (evaluatedEulerTwo_self _ _)
  calc
    gamma F P ia jb = c • evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1 :=
      gamma_formula F P ia jb
    _ = c • (0 : HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3) :=
      congrArg (fun w : HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3 ↦ c • w) hz
    _ = 0 := smul_zero c

@[simp] theorem gamma_add (F P Q : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    gamma F (P + Q) ia jb = gamma F P ia jb + gamma F Q ia jb :=
  map_add (gammaMap F ia jb) P Q

@[simp] theorem gamma_smul (F P : MvPolynomial (Fin 6) R) (c : R) (ia jb : ChartIdx) :
    gamma F (c • P) ia jb = c • gamma F P ia jb := map_smul (gammaMap F ia jb) c P

/-- The 33 explicit Griffiths three-form cochains. -/
def gammaFrame (F : MvPolynomial (Fin 6) R) (a : Fin 33) :=
  gamma F (orbitPoly R (B6 a))

/-- The signed Griffiths pair in bidegrees `(3,1)` and `(4,0)`. -/
def hodgeFramePair (F : MvPolynomial (Fin 6) R) (a : Fin 33) :
    ((ia jb : ChartIdx) → HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3) ×
      ((ia : ChartIdx) → HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4) :=
  (gammaFrame F a, fun ia ↦ -phiFrame F a ia)

/-- The signed Griffiths pair for the protected numerator `X₀³X₃³`. -/
def alphaA (F : MvPolynomial (Fin 6) R) := hodgeFramePair F ⟨28, by decide⟩

theorem alphaA_selected_numerator :
    orbitPoly R (B6 ⟨28, by decide⟩) = (X 0 ^ 3 * X 3 ^ 3 : MvPolynomial (Fin 6) R) := by
  have hi : (⟨28, by decide⟩ : Fin 33) = 28 := by decide
  have hp : orbitPoly R (B6 28) = (X 0 ^ 3 * X 3 ^ 3 : MvPolynomial (Fin 6) R) := by
    simpa only [alphaANumerator] using alphaANumerator_eq (R := R)
  exact (congrArg (fun i : Fin 33 ↦ orbitPoly R (B6 i)) hi).trans hp

theorem alphaA_gamma (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    (alphaA F).1 ia jb = gamma F (X 0 ^ 3 * X 3 ^ 3) ia jb := by
  simpa only [alphaA, hodgeFramePair, gammaFrame] using
    congrArg (fun P : MvPolynomial (Fin 6) R ↦ gamma F P ia jb) (alphaA_selected_numerator (R := R))

theorem alphaA_phi (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    (alphaA F).2 ia = -phi F ia (X 0 ^ 3 * X 3 ^ 3) := by
  simpa only [alphaA, hodgeFramePair, phiFrame] using
    congrArg (fun P : MvPolynomial (Fin 6) R ↦ -phi F ia P) (alphaA_selected_numerator (R := R))

/-! ## Tau invariance of the top component -/

/-- Every numerator in the chosen character sector is homogeneous of degree six. -/
theorem numeratorSector_homogeneous (P : MvPolynomial (Fin 6) R)
    (hP : NumeratorSector P) : P.IsHomogeneous 6 := by
  rw [numeratorSector_expansion P hP]
  exact IsHomogeneous.sum _ _ _ (fun i _ ↦
    by
      simpa only [smul_eq_C_mul] using
        (orbitPoly_homogeneous (R := R) (numeratorTuple i) 6
          (numeratorTuple_degree i)).C_mul _)

theorem phiNumerator_homogeneous (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6) (i : Fin 6) :
    (phiNumeratorMap F i P).IsHomogeneous 10 :=
  (hF.pderiv.mul hP.pderiv).sub (hF.pderiv.pderiv.mul hP)

/-- The numerator of the top component retains the odd tau character. -/
theorem phiNumerator_tau (F P : MvPolynomial (Fin 6) R)
    (hF : tauPolynomial R F = F) (hP : tauPolynomial R P = -P) (i : Fin 6) :
    tauPolynomial R (phiNumeratorMap F i P) = -phiNumeratorMap F i P := by
  have hFi := tauPolynomial_partial_of_fixed F hF i
  have hPi := tauPolynomial_pderiv i P
  have hFii := tauPolynomial_pderiv i (pderiv i F)
  rw [hP, map_neg] at hPi
  rw [hFi] at hFii
  by_cases hi : i.val < 3
  · simp only [tauSign, hi, ↓reduceIte, Units.val_one, one_mul] at hFi hPi hFii
    rw [phiNumeratorMap_apply, map_sub, map_mul, map_mul, hFi, ← hPi, ← hFii, hP]
    ring
  · simp only [tauSign, hi, ↓reduceIte, Units.val_neg, Units.val_one,
      neg_one_mul, map_neg] at hFi hPi hFii
    have hPi' : tauPolynomial R (pderiv i P) = pderiv i P := (neg_injective hPi).symm
    have hFii' : tauPolynomial R (pderiv i (pderiv i F)) =
        pderiv i (pderiv i F) := (neg_injective hFii).symm
    rw [phiNumeratorMap_apply, map_sub, map_mul, map_mul, hFi, hPi', hFii', hP]
    ring

private theorem map_inverse_unit_sq {A : Type*} [CommRing A] (f : A →+* A)
    (u s : Aˣ) (hs : s * s = 1) (hu : Units.map f.toMonoidHom u = s * u) :
    f (↑u⁻¹ : A) ^ 2 = (↑u⁻¹ : A) ^ 2 := by
  have hi : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs
  have hmap : Units.map f.toMonoidHom u⁻¹ = s * u⁻¹ := by
    rw [map_inv, hu, mul_inv_rev, hi, mul_comm]
  have hsq : (Units.map f.toMonoidHom u⁻¹) ^ 2 = (u⁻¹) ^ 2 := by
    rw [hmap, mul_pow, pow_two s, hs, one_mul]
  have hv := congrArg (fun t : Aˣ ↦ (t : A)) hsq
  change f (↑u⁻¹ : A) ^ 2 = (↑u⁻¹ : A) ^ 2 at hv
  exact hv

/-- Tau fixes the square of the inverse selected partial. -/
theorem tau_inversePartial_sq (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hτ : tauPolynomial R F = F) (ia : ChartIdx) :
    tauEtaleChart F hF hτ ia
      ((↑(etaleChart_partial_isUnit F ia).unit⁻¹ : etaleChartRing F ia) ^ 2) =
        (↑(etaleChart_partial_isUnit F ia).unit⁻¹ : etaleChartRing F ia) ^ 2 := by
  rw [map_pow]
  apply map_inverse_unit_sq (tauEtaleChart F hF hτ ia).toRingHom
    (etaleChart_partial_isUnit F ia).unit
    (tauSign (etaleChartRing F ia) ia.1.2 * tauSign (etaleChartRing F ia) ia.1.1)
  · apply Units.ext
    simp only [Units.val_mul, Units.val_one]
    rw [mul_mul_mul_comm, tauSign_sq, tauSign_sq, mul_one]
  · exact tau_chartPartialUnit F hF hτ ia

/-- The coefficient of the top cochain is odd under tau. -/
theorem phiCoefficient_tau (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hτ : tauPolynomial R F = F)
    (hP : NumeratorSector P) (ia : ChartIdx) :
    tauEtaleChart F hF hτ ia (phiCoefficientMap F ia P) =
      -phiCoefficientMap F ia P := by
  have hn := phiNumerator_homogeneous F P hF (numeratorSector_homogeneous P hP) ia.1.1
  have ht : tauEtaleChart F hF hτ ia
      (etaleChartMap F ia (dehomog ia.1.2 (phiNumeratorMap F ia.1.1 P))) =
        -etaleChartMap F ia (dehomog ia.1.2 (phiNumeratorMap F ia.1.1 P)) := by
    rw [tauEtaleChart_apply, tauAffine_dehomog _ _ hn,
      phiNumerator_tau F P hτ (numeratorSector_tau P hP)]
    by_cases ha : ia.1.2.val < 3 <;> norm_num [tauSign, ha]
  have heq : phiCoefficientMap F ia P =
      (↑(etaleChart_partial_isUnit F ia).unit⁻¹ : etaleChartRing F ia) ^ 2 *
        etaleChartMap F ia (dehomog ia.1.2 (phiNumeratorMap F ia.1.1 P)) := by
    simpa only [phiNumeratorMap_apply] using phiCoefficientMap_apply F P ia
  calc
    tauEtaleChart F hF hτ ia (phiCoefficientMap F ia P) =
        tauEtaleChart F hF hτ ia
          ((↑(etaleChart_partial_isUnit F ia).unit⁻¹ : etaleChartRing F ia) ^ 2 *
            etaleChartMap F ia (dehomog ia.1.2 (phiNumeratorMap F ia.1.1 P))) :=
      congrArg (tauEtaleChart F hF hτ ia) heq
    _ = tauEtaleChart F hF hτ ia
          ((↑(etaleChart_partial_isUnit F ia).unit⁻¹ : etaleChartRing F ia) ^ 2) *
        tauEtaleChart F hF hτ ia
          (etaleChartMap F ia (dehomog ia.1.2 (phiNumeratorMap F ia.1.1 P))) := map_mul _ _ _
    _ = (↑(etaleChart_partial_isUnit F ia).unit⁻¹ : etaleChartRing F ia) ^ 2 *
        (-etaleChartMap F ia (dehomog ia.1.2 (phiNumeratorMap F ia.1.1 P))) :=
      congrArg₂ (fun x y : etaleChartRing F ia ↦ x * y)
        (tau_inversePartial_sq F hF hτ ia) ht
    _ = -((↑(etaleChart_partial_isUnit F ia).unit⁻¹ : etaleChartRing F ia) ^ 2 *
        etaleChartMap F ia (dehomog ia.1.2 (phiNumeratorMap F ia.1.1 P))) := mul_neg _ _
    _ = -phiCoefficientMap F ia P := congrArg Neg.neg heq.symm

/-- The odd numerator cancels the residue generator's odd tau character. -/
theorem phi_tau (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hτ : tauPolynomial R F = F)
    (hP : NumeratorSector P) (ia : ChartIdx) :
    tauDeRhamMap F hF hτ ia 4 (phi F ia P) = phi F ia P := by
  calc
    tauDeRhamMap F hF hτ ia 4 (phi F ia P) =
        tauDeRhamMap F hF hτ ia 4 (phiCoefficientMap F ia P • omegaCYChart F ia) :=
      congrArg (tauDeRhamMap F hF hτ ia 4) (phi_apply F P ia)
    _ = tauEtaleChart F hF hτ ia (phiCoefficientMap F ia P) •
        tauDeRhamMap F hF hτ ia 4 (omegaCYChart F ia) :=
      HodgeComputer.CechDeRham.deRhamMap_smul (tauEtaleChart F hF hτ ia) 4 _ _
    _ = (-phiCoefficientMap F ia P) • (-omegaCYChart F ia) :=
      congrArg₂ (fun (a : etaleChartRing F ia)
        (w : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4) ↦ a • w)
        (phiCoefficient_tau F P hF hτ hP ia) (omegaCYChart_tau F hF hτ ia)
    _ = phiCoefficientMap F ia P • omegaCYChart F ia := neg_smul_neg _ _
    _ = phi F ia P := (phi_apply F P ia).symm

/-! ## The hypersurface differential relation in the overlap rings -/

theorem coordinateDifferentialMap_apply {A : Type u} [CommRing A] [Algebra R A]
    (z v : Fin 6 → A) :
    coordinateDifferentialMap R z v = ∑ k, v k • KaehlerDifferential.D R A (z k) := by
  classical
  simp [coordinateDifferentialMap]

theorem differential_aeval_eq_sum {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (P : MvPolynomial (Fin 6) R) :
    KaehlerDifferential.D R A (aeval z P) =
      ∑ k, aeval z (pderiv k P) • KaehlerDifferential.D R A (z k) := by
  classical
  have h := congrArg (HodgeComputer.CechDeRham.kaehlerMap (aeval z))
    ((KaehlerDifferential.mvPolynomialBasis R (Fin 6)).sum_repr
      (KaehlerDifferential.D R (MvPolynomial (Fin 6) R) P)).symm
  simpa only [map_sum, HodgeComputer.CechDeRham.kaehlerMap_smul,
    HodgeComputer.CechDeRham.kaehlerMap_D,
    KaehlerDifferential.mvPolynomialBasis_repr_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, aeval_X] using h

theorem overlap_gradient_differential (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    coordinateDifferentialMap R (overlapCoord F ia jb)
      (fun k ↦ aeval (overlapCoord F ia jb) (pderiv k F)) = 0 := by
  have he : aeval (overlapCoord F ia jb) F = 0 := by
    rw [overlapCoord_eval F F ia jb, chart_equation, map_zero]
  have h := differential_aeval_eq_sum (overlapCoord F ia jb) F
  rw [he, map_zero] at h
  exact (coordinateDifferentialMap_apply _ _).trans h.symm

theorem overlap_gradient_euler (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx) :
    ∑ k, overlapCoord F ia jb k *
      aeval (overlapCoord F ia jb) (pderiv k F) = 0 := by
  have h := congrArg (overlapBase F ia jb) (chartEuler F hF ia.1.2)
  simpa only [map_sum, map_mul, map_zero, overlapCoord_eval,
    overlapCoord, dehomogPart] using h

/-- The actual overlap Kähler module satisfies the Euler-form gradient identity. -/
theorem overlapEulerTwo_gradient (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx) (i j k : Fin 6) :
    aeval (overlapCoord F ia jb) (pderiv i F) •
        evaluatedEulerTwo R (overlapCoord F ia jb) j k -
      aeval (overlapCoord F ia jb) (pderiv j F) •
        evaluatedEulerTwo R (overlapCoord F ia jb) i k +
      aeval (overlapCoord F ia jb) (pderiv k F) •
        evaluatedEulerTwo R (overlapCoord F ia jb) i j = 0 :=
  evaluatedEulerTwo_gradient _ _ (overlap_gradient_euler F hF ia jb)
    (overlap_gradient_differential F ia jb) i j k

/-! ## Projective rescaling of the Euler forms -/

/-- Rescaling homogeneous coordinates changes their differentials by a rank-one term. -/
theorem coordinateDifferentialMap_smul {A : Type u} [CommRing A] [Algebra R A]
    (w : A) (z : Fin 6 → A) :
    coordinateDifferentialMap R (w • z) =
      w • coordinateDifferentialMap R z +
        (LinearMap.toSpanSingleton A (KaehlerDifferential R A)
          (KaehlerDifferential.D R A w)).comp
            (∑ k, z k • coordinateCovector A k) := by
  classical
  apply (Pi.basisFun A (Fin 6)).ext
  intro k
  simp [coordinateDifferentialMap, coordinateCovector, Derivation.leibniz, smul_eq_mul,
    Pi.single_apply, Finset.sum_add_distrib, ite_smul, mul_ite]

private theorem evaluated_horizontal_rescale {A : Type u} [CommRing A] [Algebra R A]
    (w : A) (z : Fin 6 → A) (n : ℕ)
    (α α' : ⋀[A]^(n + 1) (AmbientCotangent A)) (hscale : α' = w • α)
    (hα : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
      (∑ k, z k • coordinateCovector A k) α.1 = 0) :
    exteriorPower.map (n + 1) (coordinateDifferentialMap R (w • z)) α' =
      w ^ (n + 2) • exteriorPower.map (n + 1) (coordinateDifferentialMap R z) α := by
  apply Subtype.ext
  have h := rankone_map_horizontal w (coordinateDifferentialMap R z)
    (∑ k, z k • coordinateCovector A k) (KaehlerDifferential.D R A w) n α hα
  calc
    (exteriorPower.map (n + 1) (coordinateDifferentialMap R (w • z)) α').1 =
        w • ExteriorAlgebra.map (coordinateDifferentialMap R (w • z)) α.1 := by
      simp only [hscale, map_smul, Submodule.coe_smul, exteriorPower.coe_map]
    _ = w • ExteriorAlgebra.map
        (w • coordinateDifferentialMap R z +
          (LinearMap.toSpanSingleton A (KaehlerDifferential R A)
            (KaehlerDifferential.D R A w)).comp
              (∑ k, z k • coordinateCovector A k)) α.1 :=
      congrArg (fun f : AmbientCotangent A →ₗ[A] KaehlerDifferential R A ↦
        w • ExteriorAlgebra.map f α.1) (coordinateDifferentialMap_smul w z)
    _ = w • (w ^ (n + 1) • ExteriorAlgebra.map (coordinateDifferentialMap R z) α.1) :=
      congrArg (fun x : ExteriorAlgebra A (KaehlerDifferential R A) ↦ w • x) h
    _ = w ^ (n + 2) • ExteriorAlgebra.map (coordinateDifferentialMap R z) α.1 := by
      rw [smul_smul]
      exact congrArg (fun a : A ↦ a • ExteriorAlgebra.map (coordinateDifferentialMap R z) α.1)
        (pow_succ' w (n + 1)).symm
    _ = (w ^ (n + 2) • exteriorPower.map (n + 1) (coordinateDifferentialMap R z) α).1 := by
      simp only [Submodule.coe_smul, exteriorPower.coe_map]

/-- The twice-contracted Euler form has homogeneous weight four. -/
theorem evaluatedEulerTwo_rescale {A : Type u} [CommRing A] [Algebra R A]
    (w : A) (z : Fin 6 → A) (i j : Fin 6) :
    evaluatedEulerTwo R (w • z) i j = w ^ 4 • evaluatedEulerTwo R z i j := by
  simpa only [evaluatedEulerTwo] using
    evaluated_horizontal_rescale w z 2 (freeResidueTwo z i j) (freeResidueTwo (w • z) i j)
      (freeResidueTwo_smul w z i j) (freeResidueTwo_horizontal z i j)

/-- Evaluation of the once-contracted Euler form in an actual Kähler module. -/
def evaluatedEulerOne (R : Type u) [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i : Fin 6) : HodgeComputer.CechDeRham.deRhamModule R A 4 :=
  exteriorPower.map 4 (coordinateDifferentialMap R z) (freeResidueOne z i)

/-- The once-contracted Euler form has homogeneous weight five. -/
theorem evaluatedEulerOne_rescale {A : Type u} [CommRing A] [Algebra R A]
    (w : A) (z : Fin 6 → A) (i : Fin 6) :
    evaluatedEulerOne R (w • z) i = w ^ 5 • evaluatedEulerOne R z i := by
  simpa only [evaluatedEulerOne] using
    evaluated_horizontal_rescale w z 3 (freeResidueOne z i) (freeResidueOne (w • z) i)
      (freeResidueOne_smul w z i) (freeResidueOne_horizontal z i)

/-! ## Universal integral evaluation of coordinate forms -/

/-- Integral generators evaluated at the six coordinate differentials. -/
def integralDifferentialIota (R : Type u) [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] (z : Fin 6 → A) :
    AmbientCotangent ℤ →ₗ[ℤ] HodgeComputer.CechDeRham.DeRhamAlg R A :=
  (ExteriorAlgebra.ι A).restrictScalars ℤ ∘ₗ
    (coordinateDifferentialMap R z).restrictScalars ℤ ∘ₗ integerCoordinates A

@[simp] theorem integralDifferentialIota_apply {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (v : AmbientCotangent ℤ) :
    integralDifferentialIota R z v =
      ExteriorAlgebra.ι A (coordinateDifferentialMap R z (integerCoordinates A v)) := rfl

theorem integralDifferentialIota_sq {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (v : AmbientCotangent ℤ) :
    integralDifferentialIota R z v * integralDifferentialIota R z v = 0 := by
  rw [integralDifferentialIota_apply]
  exact ExteriorAlgebra.ι_sq_zero _

/-- Universal integral coordinate forms evaluated on six functions. -/
def integralCoordinateEval (R : Type u) [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] (z : Fin 6 → A) :
    ExteriorAlgebra ℤ (AmbientCotangent ℤ) →ₐ[ℤ] HodgeComputer.CechDeRham.DeRhamAlg R A :=
  ExteriorAlgebra.lift ℤ ⟨integralDifferentialIota R z, integralDifferentialIota_sq z⟩

@[simp] theorem integralCoordinateEval_ι {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (v : AmbientCotangent ℤ) :
    integralCoordinateEval R z (ExteriorAlgebra.ι ℤ v) =
      ExteriorAlgebra.ι A (coordinateDifferentialMap R z (integerCoordinates A v)) := by
  rw [integralCoordinateEval, ExteriorAlgebra.lift_ι_apply, integralDifferentialIota_apply]

@[simp] theorem integralCoordinateEval_basis {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (k : Fin 6) :
    integralCoordinateEval R z (ExteriorAlgebra.ι ℤ (Pi.basisFun ℤ (Fin 6) k)) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A (z k)) := by
  rw [integralCoordinateEval_ι, integerCoordinates_basis]
  simp [coordinateDifferentialMap]

theorem integralCoordinateEval_eq_map {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) :
    integralCoordinateEval R z =
      ((ExteriorAlgebra.map (coordinateDifferentialMap R z)).restrictScalars ℤ).comp
        (integerExteriorMap A) := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  change integralCoordinateEval R z (ExteriorAlgebra.ι ℤ v) =
    ExteriorAlgebra.map (coordinateDifferentialMap R z)
      (integerExteriorMap A (ExteriorAlgebra.ι ℤ v))
  rw [integralCoordinateEval_ι, integerExteriorMap_ι, ExteriorAlgebra.map_apply_ι]

theorem integralCoordinateEval_natural {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (z : Fin 6 → A) :
    ((HodgeComputer.CechDeRham.deRhamAlgMap f).restrictScalars ℤ).comp
      (integralCoordinateEval R z) =
        integralCoordinateEval R (fun k ↦ f (z k)) := by
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℤ (Fin 6)).ext
  intro k
  change HodgeComputer.CechDeRham.deRhamAlgMap f
      (integralCoordinateEval R z (ExteriorAlgebra.ι ℤ (Pi.basisFun ℤ (Fin 6) k))) =
    integralCoordinateEval R (fun k ↦ f (z k))
      (ExteriorAlgebra.ι ℤ (Pi.basisFun ℤ (Fin 6) k))
  rw [integralCoordinateEval_basis, integralCoordinateEval_basis,
    HodgeComputer.CechDeRham.deRhamAlgMap_ι, HodgeComputer.CechDeRham.kaehlerMap_D]

/-! ## Euler-form compatibility with restriction maps -/

theorem integralCoordinateEval_apply_eq_map {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (x : ExteriorAlgebra ℤ (AmbientCotangent ℤ)) :
    integralCoordinateEval R z x =
      ExteriorAlgebra.map (coordinateDifferentialMap R z) (integerExteriorMap A x) := by
  have h := congrArg (fun f : ExteriorAlgebra ℤ (AmbientCotangent ℤ) →ₐ[ℤ]
      HodgeComputer.CechDeRham.DeRhamAlg R A ↦ f x) (integralCoordinateEval_eq_map z)
  exact h

theorem integralCoordinateEval_sum {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (c : Fin 6 → A)
    (t : Fin 6 → ExteriorAlgebra ℤ (AmbientCotangent ℤ)) :
    ExteriorAlgebra.map (coordinateDifferentialMap R z)
        (∑ k, c k • integerExteriorMap A (t k)) =
      ∑ k, c k • integralCoordinateEval R z (t k) := by
  calc
    _ = ∑ k, ExteriorAlgebra.map (coordinateDifferentialMap R z)
        (c k • integerExteriorMap A (t k)) := map_sum _ _ Finset.univ
    _ = ∑ k, c k • ExteriorAlgebra.map (coordinateDifferentialMap R z)
        (integerExteriorMap A (t k)) :=
      Finset.sum_congr rfl (fun k _ ↦ map_smul _ _ _)
    _ = _ := Finset.sum_congr rfl (fun k _ ↦
      congrArg (fun x ↦ c k • x) (integralCoordinateEval_apply_eq_map z (t k)).symm)

theorem evaluatedEulerOne_coe_sum {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i : Fin 6) :
    (evaluatedEulerOne R z i).1 =
      ∑ k, z k • integralCoordinateEval R z (integralEulerOnePiece k i) := by
  calc
    _ = ExteriorAlgebra.map (coordinateDifferentialMap R z) (freeResidueOne z i).1 :=
      exteriorPower.coe_map _ _
    _ = ExteriorAlgebra.map (coordinateDifferentialMap R z)
        (∑ k, z k • integerExteriorMap A (integralEulerOnePiece k i)) :=
      congrArg (ExteriorAlgebra.map (coordinateDifferentialMap R z)) (freeResidueOne_sum_integer A z i)
    _ = _ := integralCoordinateEval_sum z z (fun k ↦ integralEulerOnePiece k i)

theorem evaluatedEulerTwo_coe_sum {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i j : Fin 6) :
    (evaluatedEulerTwo R z i j).1 =
      ∑ k, z k • integralCoordinateEval R z (integralEulerTwoPiece k i j) := by
  calc
    _ = ExteriorAlgebra.map (coordinateDifferentialMap R z) (freeResidueTwo z i j).1 :=
      exteriorPower.coe_map _ _
    _ = ExteriorAlgebra.map (coordinateDifferentialMap R z)
        (∑ k, z k • integerExteriorMap A (integralEulerTwoPiece k i j)) :=
      congrArg (ExteriorAlgebra.map (coordinateDifferentialMap R z)) (freeResidueTwo_sum_integer A z i j)
    _ = _ := integralCoordinateEval_sum z z (fun k ↦ integralEulerTwoPiece k i j)

theorem integralCoordinateEval_natural_apply {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (z : Fin 6 → A)
    (x : ExteriorAlgebra ℤ (AmbientCotangent ℤ)) :
    HodgeComputer.CechDeRham.deRhamAlgMap f (integralCoordinateEval R z x) =
      integralCoordinateEval R (fun k ↦ f (z k)) x := by
  have h := congrArg (fun g : ExteriorAlgebra ℤ (AmbientCotangent ℤ) →ₐ[ℤ]
    HodgeComputer.CechDeRham.DeRhamAlg R B ↦ g x) (integralCoordinateEval_natural f z)
  exact h

private theorem eulerAlgMap_smul {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (a : A)
    (x : HodgeComputer.CechDeRham.DeRhamAlg R A) :
    HodgeComputer.CechDeRham.deRhamAlgMap f (a • x) =
      f a • HodgeComputer.CechDeRham.deRhamAlgMap f x := by
  rw [Algebra.smul_def, map_mul, HodgeComputer.CechDeRham.deRhamAlgMap_algebraMap,
    ← Algebra.smul_def]

theorem integralCoordinateEval_sum_natural {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (z c : Fin 6 → A)
    (t : Fin 6 → ExteriorAlgebra ℤ (AmbientCotangent ℤ)) :
    HodgeComputer.CechDeRham.deRhamAlgMap f (∑ k, c k • integralCoordinateEval R z (t k)) =
      ∑ k, f (c k) • integralCoordinateEval R (fun k ↦ f (z k)) (t k) := by
  calc
    _ = ∑ k, HodgeComputer.CechDeRham.deRhamAlgMap f (c k • integralCoordinateEval R z (t k)) :=
      map_sum _ _ Finset.univ
    _ = ∑ k, f (c k) • HodgeComputer.CechDeRham.deRhamAlgMap f
        (integralCoordinateEval R z (t k)) :=
      Finset.sum_congr rfl (fun k _ ↦ eulerAlgMap_smul f _ _)
    _ = _ := Finset.sum_congr rfl (fun k _ ↦
      congrArg (fun x ↦ f (c k) • x) (integralCoordinateEval_natural_apply f z (t k)))

/-- Evaluation of the once-contracted Euler form commutes with every restriction map. -/
theorem evaluatedEulerOne_natural {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (z : Fin 6 → A) (i : Fin 6) :
    HodgeComputer.CechDeRham.deRhamMap f 4 (evaluatedEulerOne R z i) =
      evaluatedEulerOne R (fun k ↦ f (z k)) i := by
  apply Subtype.ext
  calc
    _ = HodgeComputer.CechDeRham.deRhamAlgMap f (evaluatedEulerOne R z i).1 :=
      HodgeComputer.CechDeRham.deRhamMap_coe f 4 _
    _ = HodgeComputer.CechDeRham.deRhamAlgMap f
        (∑ k, z k • integralCoordinateEval R z (integralEulerOnePiece k i)) :=
      congrArg (HodgeComputer.CechDeRham.deRhamAlgMap f) (evaluatedEulerOne_coe_sum z i)
    _ = ∑ k, f (z k) • integralCoordinateEval R (fun k ↦ f (z k)) (integralEulerOnePiece k i) :=
      integralCoordinateEval_sum_natural f z z (fun k ↦ integralEulerOnePiece k i)
    _ = _ := (evaluatedEulerOne_coe_sum (fun k ↦ f (z k)) i).symm

/-- Evaluation of the twice-contracted Euler form commutes with every restriction map. -/
theorem evaluatedEulerTwo_natural {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (z : Fin 6 → A) (i j : Fin 6) :
    HodgeComputer.CechDeRham.deRhamMap f 3 (evaluatedEulerTwo R z i j) =
      evaluatedEulerTwo R (fun k ↦ f (z k)) i j := by
  apply Subtype.ext
  calc
    _ = HodgeComputer.CechDeRham.deRhamAlgMap f (evaluatedEulerTwo R z i j).1 :=
      HodgeComputer.CechDeRham.deRhamMap_coe f 3 _
    _ = HodgeComputer.CechDeRham.deRhamAlgMap f
        (∑ k, z k • integralCoordinateEval R z (integralEulerTwoPiece k i j)) :=
      congrArg (HodgeComputer.CechDeRham.deRhamAlgMap f) (evaluatedEulerTwo_coe_sum z i j)
    _ = ∑ k, f (z k) • integralCoordinateEval R (fun k ↦ f (z k)) (integralEulerTwoPiece k i j) :=
      integralCoordinateEval_sum_natural f z z (fun k ↦ integralEulerTwoPiece k i j)
    _ = _ := (evaluatedEulerTwo_coe_sum (fun k ↦ f (z k)) i j).symm

/-! ## Clearing the Griffiths denominators -/

private theorem inverse_unit_pair_cancel {A : Type*} [CommRing A] (u v : Aˣ) (p : A) :
    ((u : A) * (v : A)) * ((↑u⁻¹ : A) * (↑v⁻¹ : A) * p) = p := by
  calc
    _ = ((u : A) * (↑u⁻¹ : A)) * ((v : A) * (↑v⁻¹ : A)) * p := by ring
    _ = p := by simp

/-- Multiplication by a unit is injective on any module. -/
theorem unit_scalar_injective {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {u : A} (hu : IsUnit u) : Function.Injective (fun x : M ↦ u • x) := by
  intro x y h
  change u • x = u • y at h
  have hz : u • (x - y) = 0 := by rw [smul_sub, h, sub_self]
  exact sub_eq_zero.mp
    ((Submodule.smul_mem_iff_of_isUnit (⊥ : Submodule A M) hu).mp hz)

/-- The displayed Griffiths form has its claimed denominator on the actual pairwise overlap. -/
theorem gamma_denominator_clears (F P : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) *
      aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) • gamma F P ia jb =
      aeval (overlapCoord F ia jb) P •
        evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1 := by
  let u := (overlap_units F ia jb).1.unit
  let v := (overlap_units F ia jb).2.2.unit
  have hi : aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) =
      (u : overlapRing F ia jb) := by
    rw [overlapCoord_eval F (pderiv ia.1.1 F) ia jb]
    exact (overlap_units F ia jb).1.unit_spec.symm
  have hj : aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) =
      (v : overlapRing F ia jb) := by
    rw [overlapCoord_eval F (pderiv jb.1.1 F) ia jb]
    exact (overlap_units F ia jb).2.2.unit_spec.symm
  calc
    _ = ((u : overlapRing F ia jb) * (v : overlapRing F ia jb)) •
        (((↑u⁻¹ : overlapRing F ia jb) * (↑v⁻¹ : overlapRing F ia jb) *
          aeval (overlapCoord F ia jb) P) •
          evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1) :=
      congrArg₂ (fun (a : overlapRing F ia jb)
        (w : HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3) ↦ a • w)
        (congrArg₂ (fun a b : overlapRing F ia jb ↦ a * b) hi hj) (gamma_formula F P ia jb)
    _ = _ := by
      rw [smul_smul, inverse_unit_pair_cancel]

/-! ## The Griffiths cocycle on all triple overlaps -/

/-- The Griffiths denominator identity after an arbitrary ring restriction. -/
theorem gamma_pullback_denominator_clears (F P : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    {B : Type u} [CommRing B] [Algebra R B] (f : overlapRing F ia jb →ₐ[R] B) :
    (f (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F)) *
      f (aeval (overlapCoord F ia jb) (pderiv jb.1.1 F))) •
        HodgeComputer.CechDeRham.deRhamMap f 3 (gamma F P ia jb) =
      f (aeval (overlapCoord F ia jb) P) •
        evaluatedEulerTwo R (fun k ↦ f (overlapCoord F ia jb k)) ia.1.1 jb.1.1 := by
  calc
    _ = f (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) *
        aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) •
          HodgeComputer.CechDeRham.deRhamMap f 3 (gamma F P ia jb) :=
      congrArg (fun a : B ↦ a • HodgeComputer.CechDeRham.deRhamMap f 3 (gamma F P ia jb))
        (map_mul f _ _).symm
    _ = HodgeComputer.CechDeRham.deRhamMap f 3
        ((aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) *
          aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) • gamma F P ia jb) :=
      (HodgeComputer.CechDeRham.deRhamMap_smul f 3 _ _).symm
    _ = HodgeComputer.CechDeRham.deRhamMap f 3
        (aeval (overlapCoord F ia jb) P •
          evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1) :=
      congrArg (HodgeComputer.CechDeRham.deRhamMap f 3) (gamma_denominator_clears F P ia jb)
    _ = f (aeval (overlapCoord F ia jb) P) •
        HodgeComputer.CechDeRham.deRhamMap f 3
          (evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1) :=
      HodgeComputer.CechDeRham.deRhamMap_smul f 3 _ _
    _ = _ := congrArg (fun w : HodgeComputer.CechDeRham.deRhamModule R B 3 ↦
      f (aeval (overlapCoord F ia jb) P) • w)
        (evaluatedEulerTwo_natural f (overlapCoord F ia jb) ia.1.1 jb.1.1)

private theorem cancel_rescaled_denominator {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (w : A) (hw : IsUnit w)
    (r d e : ℕ) (hde : d + e = r) (a p : A) (g ω : M)
    (h : (w ^ r * a) • g = (w ^ d * p) • (w ^ e • ω)) :
    a • g = p • ω := by
  have hc : (w ^ d * p) * w ^ e = w ^ r * p := by
    rw [mul_right_comm, ← pow_add, hde]
  apply unit_scalar_injective (hw.pow r)
  calc
    w ^ r • (a • g) = (w ^ r * a) • g := smul_smul _ _ _
    _ = (w ^ d * p) • (w ^ e • ω) := h
    _ = ((w ^ d * p) * w ^ e) • ω := smul_smul _ _ _
    _ = (w ^ r * p) • ω := congrArg (fun a : A ↦ a • ω) hc
    _ = w ^ r • (p • ω) := (smul_smul _ _ _).symm

/-- The Euler-form gradient identity on any algebra on which the hypersurface equation vanishes. -/
theorem hypersurface_evaluatedEulerTwo_gradient {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (he : aeval z F = 0) (i j k : Fin 6) :
    aeval z (pderiv i F) • evaluatedEulerTwo R z j k -
      aeval z (pderiv j F) • evaluatedEulerTwo R z i k +
      aeval z (pderiv k F) • evaluatedEulerTwo R z i j = 0 := by
  have hE : ∑ k, z k * aeval z (pderiv k F) = 0 := by
    have h := congrArg (aeval z) hF.sum_X_mul_pderiv
    simpa only [map_sum, map_mul, aeval_X, map_nsmul, he, nsmul_zero] using h
  have hD := differential_aeval_eq_sum z F
  rw [he, map_zero] at hD
  have hD' := (coordinateDifferentialMap_apply z (fun k ↦ aeval z (pderiv k F))).trans hD.symm
  exact evaluatedEulerTwo_gradient z (fun k ↦ aeval z (pderiv k F)) hE hD' i j k

theorem gamma_triple_left_clears (F P : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    (aeval (tripleCoord F ia jb kc) (pderiv ia.1.1 F) *
      aeval (tripleCoord F ia jb kc) (pderiv jb.1.1 F)) •
        HodgeComputer.CechDeRham.deRhamMap (overlapToTripleLeft F ia jb kc) 3
          (gamma F P ia jb) =
      aeval (tripleCoord F ia jb kc) P •
        evaluatedEulerTwo R (tripleCoord F ia jb kc) ia.1.1 jb.1.1 := by
  have hc : (fun k ↦ overlapToTripleLeft F ia jb kc (overlapCoord F ia jb k)) =
      tripleCoord F ia jb kc := by
    funext k
    simpa only [aeval_X] using triple_left_eval F (X k) ia jb kc
  simpa only [triple_left_eval, hc] using
    gamma_pullback_denominator_clears F P ia jb (overlapToTripleLeft F ia jb kc)

theorem gamma_triple_outer_clears (F P : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    (aeval (tripleCoord F ia jb kc) (pderiv ia.1.1 F) *
      aeval (tripleCoord F ia jb kc) (pderiv kc.1.1 F)) •
        HodgeComputer.CechDeRham.deRhamMap (overlapToTripleOuter F ia jb kc) 3
          (gamma F P ia kc) =
      aeval (tripleCoord F ia jb kc) P •
        evaluatedEulerTwo R (tripleCoord F ia jb kc) ia.1.1 kc.1.1 := by
  have hc : (fun k ↦ overlapToTripleOuter F ia jb kc (overlapCoord F ia kc k)) =
      tripleCoord F ia jb kc := by
    funext k
    simpa only [aeval_X] using triple_outer_eval F (X k) ia jb kc
  simpa only [triple_outer_eval, hc] using
    gamma_pullback_denominator_clears F P ia kc (overlapToTripleOuter F ia jb kc)

theorem gamma_triple_middle_clears (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6) (ia jb kc : ChartIdx) :
    (aeval (tripleCoord F ia jb kc) (pderiv jb.1.1 F) *
      aeval (tripleCoord F ia jb kc) (pderiv kc.1.1 F)) •
        HodgeComputer.CechDeRham.deRhamMap (overlapToTripleMiddle F hF ia jb kc) 3
          (gamma F P jb kc) =
      aeval (tripleCoord F ia jb kc) P •
        evaluatedEulerTwo R (tripleCoord F ia jb kc) jb.1.1 kc.1.1 := by
  let w : tripleOverlapRing F ia jb kc := ↑(tripleScale F ia jb kc)⁻¹
  have hw : IsUnit w := ((tripleScale F ia jb kc)⁻¹).isUnit
  have hc : (fun k ↦ overlapToTripleMiddle F hF ia jb kc (overlapCoord F jb kc k)) =
      w • tripleCoord F ia jb kc := by
    funext k
    exact triple_middle_coord F hF ia jb kc k
  have hΩ :
      evaluatedEulerTwo R
        (fun k ↦ overlapToTripleMiddle F hF ia jb kc (overlapCoord F jb kc k)) jb.1.1 kc.1.1 =
      w ^ 4 • evaluatedEulerTwo R (tripleCoord F ia jb kc) jb.1.1 kc.1.1 :=
    (congrArg (fun z ↦ evaluatedEulerTwo R z jb.1.1 kc.1.1) hc).trans
      (evaluatedEulerTwo_rescale w (tripleCoord F ia jb kc) jb.1.1 kc.1.1)
  have h := gamma_pullback_denominator_clears F P jb kc
    (overlapToTripleMiddle F hF ia jb kc)
  have hcoeff := congrArg₂ (fun a b : tripleOverlapRing F ia jb kc ↦ a * b)
    (triple_middle_eval F (pderiv jb.1.1 F) hF ia jb kc hF.pderiv)
    (triple_middle_eval F (pderiv kc.1.1 F) hF ia jb kc hF.pderiv)
  have hright := congrArg₂ (fun (a : tripleOverlapRing F ia jb kc)
    (ω : HodgeComputer.CechDeRham.deRhamModule R (tripleOverlapRing F ia jb kc) 3) ↦ a • ω)
    (triple_middle_eval F P hF ia jb kc hP) hΩ
  have hscaled := (congrArg (fun a : tripleOverlapRing F ia jb kc ↦ a •
    HodgeComputer.CechDeRham.deRhamMap (overlapToTripleMiddle F hF ia jb kc) 3
      (gamma F P jb kc)) hcoeff.symm).trans (h.trans hright)
  have hp : w ^ 10 * (aeval (tripleCoord F ia jb kc) (pderiv jb.1.1 F) *
      aeval (tripleCoord F ia jb kc) (pderiv kc.1.1 F)) =
      (w ^ 5 * aeval (tripleCoord F ia jb kc) (pderiv jb.1.1 F)) *
        (w ^ 5 * aeval (tripleCoord F ia jb kc) (pderiv kc.1.1 F)) := by ring
  exact cancel_rescaled_denominator (A := tripleOverlapRing F ia jb kc)
    (M := HodgeComputer.CechDeRham.deRhamModule R (tripleOverlapRing F ia jb kc) 3)
    w hw 10 6 4 (by decide)
    (aeval (tripleCoord F ia jb kc) (pderiv jb.1.1 F) *
      aeval (tripleCoord F ia jb kc) (pderiv kc.1.1 F))
    (aeval (tripleCoord F ia jb kc) P)
    (HodgeComputer.CechDeRham.deRhamMap (overlapToTripleMiddle F hF ia jb kc) 3 (gamma F P jb kc))
    (evaluatedEulerTwo R (tripleCoord F ia jb kc) jb.1.1 kc.1.1)
    ((congrArg (fun a : tripleOverlapRing F ia jb kc ↦ a •
      HodgeComputer.CechDeRham.deRhamMap (overlapToTripleMiddle F hF ia jb kc) 3
        (gamma F P jb kc)) hp).trans hscaled)

private theorem cleared_cech_identity {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (a b c p : A) (gM gO gL ωM ωO ωL : M)
    (hM : (b * c) • gM = p • ωM) (hO : (a * c) • gO = p • ωO)
    (hL : (a * b) • gL = p • ωL) (hω : a • ωM - b • ωO + c • ωL = 0) :
    (a * b * c) • (gM - gO + gL) = 0 := by
  have hm : (a * b * c) • gM = p • (a • ωM) := by
    calc
      _ = a • ((b * c) • gM) := by module
      _ = a • (p • ωM) := congrArg (fun x : M ↦ a • x) hM
      _ = p • (a • ωM) := smul_comm a p _
  have ho : (a * b * c) • gO = p • (b • ωO) := by
    calc
      _ = b • ((a * c) • gO) := by module
      _ = b • (p • ωO) := congrArg (fun x : M ↦ b • x) hO
      _ = p • (b • ωO) := smul_comm b p _
  have hl : (a * b * c) • gL = p • (c • ωL) := by
    calc
      _ = c • ((a * b) • gL) := by module
      _ = c • (p • ωL) := congrArg (fun x : M ↦ c • x) hL
      _ = p • (c • ωL) := smul_comm c p _
  calc
    _ = (a * b * c) • gM - (a * b * c) • gO + (a * b * c) • gL := by
      rw [smul_add, smul_sub]
    _ = p • (a • ωM) - p • (b • ωO) + p • (c • ωL) := by rw [hm, ho, hl]
    _ = p • (a • ωM - b • ωO + c • ωL) := by rw [smul_add, smul_sub]
    _ = 0 := by rw [hω, smul_zero]

/-- The explicit Griffiths one-cochain is Cech-closed on every actual triple overlap. -/
theorem gamma_cech_closed (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6) (ia jb kc : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamMap (overlapToTripleMiddle F hF ia jb kc) 3
        (gamma F P jb kc) -
      HodgeComputer.CechDeRham.deRhamMap (overlapToTripleOuter F ia jb kc) 3
        (gamma F P ia kc) +
      HodgeComputer.CechDeRham.deRhamMap (overlapToTripleLeft F ia jb kc) 3
        (gamma F P ia jb) = 0 := by
  have hu := triple_partial_units F ia jb kc
  have he : aeval (tripleCoord F ia jb kc) F = 0 := by
    rw [tripleCoord_eval F F ia jb kc, chart_equation, map_zero]
  have hω := hypersurface_evaluatedEulerTwo_gradient (tripleCoord F ia jb kc) F hF he
    ia.1.1 jb.1.1 kc.1.1
  have h := cleared_cech_identity (A := tripleOverlapRing F ia jb kc)
    (M := HodgeComputer.CechDeRham.deRhamModule R (tripleOverlapRing F ia jb kc) 3)
    (aeval (tripleCoord F ia jb kc) (pderiv ia.1.1 F))
    (aeval (tripleCoord F ia jb kc) (pderiv jb.1.1 F))
    (aeval (tripleCoord F ia jb kc) (pderiv kc.1.1 F))
    (aeval (tripleCoord F ia jb kc) P) _ _ _ _ _ _
    (gamma_triple_middle_clears F P hF hP ia jb kc)
    (gamma_triple_outer_clears F P ia jb kc) (gamma_triple_left_clears F P ia jb kc) hω
  apply unit_scalar_injective ((hu.1.mul hu.2.1).mul hu.2.2)
  exact h.trans (smul_zero _).symm

/-- Each of the 33 specified Griffiths frame cochains is Cech-closed. -/
theorem gammaFrame_cech_closed (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (a : Fin 33) (ia jb kc : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamMap (overlapToTripleMiddle F hF ia jb kc) 3
        (gammaFrame F a jb kc) -
      HodgeComputer.CechDeRham.deRhamMap (overlapToTripleOuter F ia jb kc) 3
        (gammaFrame F a ia kc) +
      HodgeComputer.CechDeRham.deRhamMap (overlapToTripleLeft F ia jb kc) 3
        (gammaFrame F a ia jb) = 0 := by
  have hp : (orbitPoly R (B6 a)).IsHomogeneous 6 :=
    orbitPoly_homogeneous (B6 a) 6 (by
      simpa only [numeratorTuple, Sum.elim_inl] using numeratorTuple_degree (Sum.inl a))
  simpa only [gammaFrame] using gamma_cech_closed F (orbitPoly R (B6 a)) hF hp ia jb kc

/-- The protected numerator's gamma component is Cech-closed. -/
theorem alphaA_gamma_cech_closed (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb kc : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamMap (overlapToTripleMiddle F hF ia jb kc) 3
        ((alphaA F).1 jb kc) -
      HodgeComputer.CechDeRham.deRhamMap (overlapToTripleOuter F ia jb kc) 3
        ((alphaA F).1 ia kc) +
      HodgeComputer.CechDeRham.deRhamMap (overlapToTripleLeft F ia jb kc) 3
        ((alphaA F).1 ia jb) = 0 := by
  simpa only [alphaA, hodgeFramePair] using
    gammaFrame_cech_closed F hF ⟨28, by decide⟩ ia jb kc

/-! ## Explicit Jacobian coboundaries -/

/-- The explicit zero-cochain whose coboundary is the Griffiths form of Q times F_k. -/
def jacobianPrimitive (F Q : MvPolynomial (Fin 6) R) (k : Fin 6) (ia : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 3 :=
  ((↑(etaleChart_partial_isUnit F ia).unit⁻¹ : etaleChartRing F ia) *
      aeval (etaleCoord F ia) Q) •
    evaluatedEulerTwo R (etaleCoord F ia) k ia.1.1

private theorem inverse_unit_single_cancel {A : Type*} [CommRing A] (u : Aˣ) (p : A) :
    (u : A) * ((↑u⁻¹ : A) * p) = p := by simp [← mul_assoc]

theorem jacobianPrimitive_denominator_clears (F Q : MvPolynomial (Fin 6) R)
    (k : Fin 6) (ia : ChartIdx) :
    aeval (etaleCoord F ia) (pderiv ia.1.1 F) • jacobianPrimitive F Q k ia =
      aeval (etaleCoord F ia) Q • evaluatedEulerTwo R (etaleCoord F ia) k ia.1.1 := by
  let u := (etaleChart_partial_isUnit F ia).unit
  have hi : aeval (etaleCoord F ia) (pderiv ia.1.1 F) = (u : etaleChartRing F ia) := by
    rw [etaleCoord_eval]
    exact (etaleChart_partial_isUnit F ia).unit_spec.symm
  calc
    _ = (u : etaleChartRing F ia) • jacobianPrimitive F Q k ia :=
      congrArg (fun a : etaleChartRing F ia ↦ a • jacobianPrimitive F Q k ia) hi
    _ = ((u : etaleChartRing F ia) *
        ((↑u⁻¹ : etaleChartRing F ia) * aeval (etaleCoord F ia) Q)) •
          evaluatedEulerTwo R (etaleCoord F ia) k ia.1.1 :=
      smul_smul _ _ _
    _ = _ := congrArg (fun a : etaleChartRing F ia ↦
      a • evaluatedEulerTwo R (etaleCoord F ia) k ia.1.1) (inverse_unit_single_cancel u _)

theorem jacobianPrimitive_pullback_clears (F Q : MvPolynomial (Fin 6) R)
    (k : Fin 6) (ia : ChartIdx) {B : Type u} [CommRing B] [Algebra R B]
    (f : etaleChartRing F ia →ₐ[R] B) :
    f (aeval (etaleCoord F ia) (pderiv ia.1.1 F)) •
      HodgeComputer.CechDeRham.deRhamMap f 3 (jacobianPrimitive F Q k ia) =
    f (aeval (etaleCoord F ia) Q) •
      evaluatedEulerTwo R (fun j ↦ f (etaleCoord F ia j)) k ia.1.1 := by
  calc
    _ = HodgeComputer.CechDeRham.deRhamMap f 3
        (aeval (etaleCoord F ia) (pderiv ia.1.1 F) • jacobianPrimitive F Q k ia) :=
      (HodgeComputer.CechDeRham.deRhamMap_smul f 3 _ _).symm
    _ = HodgeComputer.CechDeRham.deRhamMap f 3
        (aeval (etaleCoord F ia) Q • evaluatedEulerTwo R (etaleCoord F ia) k ia.1.1) :=
      congrArg (HodgeComputer.CechDeRham.deRhamMap f 3) (jacobianPrimitive_denominator_clears F Q k ia)
    _ = f (aeval (etaleCoord F ia) Q) •
        HodgeComputer.CechDeRham.deRhamMap f 3
          (evaluatedEulerTwo R (etaleCoord F ia) k ia.1.1) :=
      HodgeComputer.CechDeRham.deRhamMap_smul f 3 _ _
    _ = _ := congrArg (fun w : HodgeComputer.CechDeRham.deRhamModule R B 3 ↦
      f (aeval (etaleCoord F ia) Q) • w) (evaluatedEulerTwo_natural f (etaleCoord F ia) k ia.1.1)

theorem jacobianPrimitive_left_clears (F Q : MvPolynomial (Fin 6) R)
    (k : Fin 6) (ia jb : ChartIdx) :
    aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) •
      HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 3 (jacobianPrimitive F Q k ia) =
    aeval (overlapCoord F ia jb) Q • evaluatedEulerTwo R (overlapCoord F ia jb) k ia.1.1 := by
  have hc : (fun j ↦ resLeft F ia jb (etaleCoord F ia j)) = overlapCoord F ia jb :=
    funext (resLeft_coord F ia jb)
  simpa only [resLeft_eval, hc] using
    jacobianPrimitive_pullback_clears F Q k ia (resLeft F ia jb)

theorem jacobianPrimitive_right_clears (F Q : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hQ : Q.IsHomogeneous 1) (k : Fin 6) (ia jb : ChartIdx) :
    aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) •
      HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 3 (jacobianPrimitive F Q k jb) =
    aeval (overlapCoord F ia jb) Q • evaluatedEulerTwo R (overlapCoord F ia jb) k jb.1.1 := by
  let w : overlapRing F ia jb := ↑(overlapScale F ia jb)⁻¹
  have hw : IsUnit w := ((overlapScale F ia jb)⁻¹).isUnit
  have hc : (fun j ↦ resRight F hF ia jb (etaleCoord F jb j)) = w • overlapCoord F ia jb :=
    funext (resRight_coord F hF ia jb)
  have hΩ : evaluatedEulerTwo R
      (fun j ↦ resRight F hF ia jb (etaleCoord F jb j)) k jb.1.1 =
      w ^ 4 • evaluatedEulerTwo R (overlapCoord F ia jb) k jb.1.1 :=
    (congrArg (fun z ↦ evaluatedEulerTwo R z k jb.1.1) hc).trans
      (evaluatedEulerTwo_rescale w (overlapCoord F ia jb) k jb.1.1)
  have h := jacobianPrimitive_pullback_clears F Q k jb (resRight F hF ia jb)
  have hcoeff := resRight_eval F (pderiv jb.1.1 F) hF ia jb hF.pderiv
  have hright := congrArg₂ (fun (a : overlapRing F ia jb)
    (ω : HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3) ↦ a • ω)
    (resRight_eval F Q hF ia jb hQ) hΩ
  have hscaled := (congrArg (fun a : overlapRing F ia jb ↦ a •
    HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 3
      (jacobianPrimitive F Q k jb)) hcoeff.symm).trans (h.trans hright)
  exact cancel_rescaled_denominator (A := overlapRing F ia jb)
    (M := HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3)
    w hw 5 1 4 (by decide)
    (aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) (aeval (overlapCoord F ia jb) Q)
    (HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 3 (jacobianPrimitive F Q k jb))
    (evaluatedEulerTwo R (overlapCoord F ia jb) k jb.1.1) hscaled

private theorem koszul_difference {M : Type*} [AddCommGroup M]
    (x y z : M) (h : x - y + z = 0) : y - z = x := by
  have h' : x + z - y = 0 := by simpa only [sub_add_eq_add_sub] using h
  exact sub_eq_iff_eq_add.mpr (sub_eq_zero.mp h').symm

private theorem jacobian_coboundary_clears {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (a b c p : A) (u v ωu ωv ω : M)
    (hu : a • u = p • ωu) (hv : b • v = p • ωv)
    (hω : a • ωv - b • ωu = c • ω) :
    (a * b) • (v - u) = (p * c) • ω := by
  have hl : (a * b) • u = p • (b • ωu) := by
    calc
      _ = b • (a • u) := by module
      _ = b • (p • ωu) := congrArg (fun x : M ↦ b • x) hu
      _ = p • (b • ωu) := smul_comm b p _
  have hr : (a * b) • v = p • (a • ωv) := by
    calc
      _ = a • (b • v) := by module
      _ = a • (p • ωv) := congrArg (fun x : M ↦ a • x) hv
      _ = p • (a • ωv) := smul_comm a p _
  calc
    _ = (a * b) • v - (a * b) • u := smul_sub _ _ _
    _ = p • (a • ωv) - p • (b • ωu) := congrArg₂ (fun x y : M ↦ x - y) hr hl
    _ = p • (a • ωv - b • ωu) := (smul_sub _ _ _).symm
    _ = p • (c • ω) := congrArg (fun x : M ↦ p • x) hω
    _ = (p * c) • ω := smul_smul _ _ _

/-- A degree-one multiple of a Jacobian generator gives the stated explicit Cech coboundary. -/
theorem gamma_jacobian_coboundary (F Q : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hQ : Q.IsHomogeneous 1) (k : Fin 6) (ia jb : ChartIdx) :
    gamma F (Q * pderiv k F) ia jb =
      HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 3 (jacobianPrimitive F Q k jb) -
        HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 3 (jacobianPrimitive F Q k ia) := by
  have hi : IsUnit (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F)) := by
    simpa only [overlapCoord_eval, dehomogPart] using (overlap_units F ia jb).1
  have hj : IsUnit (aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) := by
    simpa only [overlapCoord_eval, dehomogPart] using (overlap_units F ia jb).2.2
  have hω := koszul_difference
    (aeval (overlapCoord F ia jb) (pderiv k F) •
      evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1)
    (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) •
      evaluatedEulerTwo R (overlapCoord F ia jb) k jb.1.1)
    (aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) •
      evaluatedEulerTwo R (overlapCoord F ia jb) k ia.1.1)
    (overlapEulerTwo_gradient F hF ia jb k ia.1.1 jb.1.1)
  have hc := jacobian_coboundary_clears (A := overlapRing F ia jb)
    (M := HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3)
    (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F))
    (aeval (overlapCoord F ia jb) (pderiv jb.1.1 F))
    (aeval (overlapCoord F ia jb) (pderiv k F)) (aeval (overlapCoord F ia jb) Q)
    (HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 3 (jacobianPrimitive F Q k ia))
    (HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 3 (jacobianPrimitive F Q k jb))
    (evaluatedEulerTwo R (overlapCoord F ia jb) k ia.1.1)
    (evaluatedEulerTwo R (overlapCoord F ia jb) k jb.1.1)
    (evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1)
    (jacobianPrimitive_left_clears F Q k ia jb)
    (jacobianPrimitive_right_clears F Q hF hQ k ia jb) hω
  have hg := (gamma_denominator_clears F (Q * pderiv k F) ia jb).trans
    (congrArg (fun a : overlapRing F ia jb ↦ a •
      evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1)
        (map_mul (aeval (overlapCoord F ia jb)) Q (pderiv k F)))
  apply unit_scalar_injective (hi.mul hj)
  exact hg.trans hc.symm

/-! ## Tau invariance of the Griffiths cocycle -/

/-- Differentials of the diagonal tau coordinates. -/
theorem coordinateDifferentialMap_tau {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) :
    coordinateDifferentialMap R (tauFreeCoordinates A z) =
      (coordinateDifferentialMap R z).comp (tauFreeCoordinates A) := by
  classical
  apply (Pi.basisFun A (Fin 6)).ext
  intro k
  rw [LinearMap.comp_apply, tauFreeCoordinates_basis, map_smul]
  simp only [coordinateDifferentialMap, Module.Basis.constr_basis]
  change KaehlerDifferential.D R A ((tauSign A k : A) * z k) =
    (tauSign A k : A) • KaehlerDifferential.D R A (z k)
  by_cases hk : k.val < 3 <;> simp [tauSign, hk]

private theorem evaluated_diagonal_tau {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (n : ℕ) (α α' : ⋀[A]^n (AmbientCotangent A)) (c : A)
    (h : tauFreeExteriorMap A α'.1 = c • α.1) :
    exteriorPower.map n (coordinateDifferentialMap R (tauFreeCoordinates A z)) α' =
      c • exteriorPower.map n (coordinateDifferentialMap R z) α := by
  apply Subtype.ext
  calc
    _ = ExteriorAlgebra.map (coordinateDifferentialMap R (tauFreeCoordinates A z)) α'.1 :=
      exteriorPower.coe_map _ _
    _ = ExteriorAlgebra.map ((coordinateDifferentialMap R z).comp (tauFreeCoordinates A)) α'.1 :=
      congrArg (fun f : AmbientCotangent A →ₗ[A] KaehlerDifferential R A ↦
        ExteriorAlgebra.map f α'.1) (coordinateDifferentialMap_tau z)
    _ = ExteriorAlgebra.map (coordinateDifferentialMap R z) (tauFreeExteriorMap A α'.1) :=
      congrArg (fun f : ExteriorAlgebra A (AmbientCotangent A) →ₐ[A]
        ExteriorAlgebra A (KaehlerDifferential R A) ↦ f α'.1)
          (ExteriorAlgebra.map_comp_map (tauFreeCoordinates A) (coordinateDifferentialMap R z)).symm
    _ = ExteriorAlgebra.map (coordinateDifferentialMap R z) (c • α.1) :=
      congrArg (ExteriorAlgebra.map (coordinateDifferentialMap R z)) h
    _ = _ := by simp only [map_smul, Submodule.coe_smul, exteriorPower.coe_map]

/-- The two coordinate contractions contribute the corresponding two tau signs. -/
theorem evaluatedEulerTwo_tau {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i j : Fin 6) :
    evaluatedEulerTwo R (tauFreeCoordinates A z) i j =
      -((tauSign A i : A) * (tauSign A j : A)) • evaluatedEulerTwo R z i j :=
  evaluated_diagonal_tau z 3 _ _ _ (tauFreeExteriorMap_residueTwo A z i j)

/-- The once-contracted Euler form has the determinant and coordinate signs. -/
theorem evaluatedEulerOne_tau {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i : Fin 6) :
    evaluatedEulerOne R (tauFreeCoordinates A z) i =
      -(tauSign A i : A) • evaluatedEulerOne R z i := by
  apply evaluated_diagonal_tau z 4
  simpa only [neg_smul] using tauFreeExteriorMap_residueOne A z i

theorem evaluatedEulerTwo_tauOverlap (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) :
    evaluatedEulerTwo R (fun k ↦ tauOverlap F hF hτ ia jb (overlapCoord F ia jb k))
        ia.1.1 jb.1.1 =
      -((tauSign (overlapRing F ia jb) ia.1.1 : overlapRing F ia jb) *
        (tauSign (overlapRing F ia jb) jb.1.1 : overlapRing F ia jb)) •
          evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1 := by
  have hz : (fun k ↦ tauOverlap F hF hτ ia jb (overlapCoord F ia jb k)) =
      (tauSign (overlapRing F ia jb) ia.1.2 : overlapRing F ia jb) •
        tauFreeCoordinates (overlapRing F ia jb) (overlapCoord F ia jb) := by
    ext k
    rw [tauOverlap_coord]
    simp only [Pi.smul_apply, smul_eq_mul, tauFreeCoordinates_apply, mul_assoc]
  calc
    _ = evaluatedEulerTwo R
        ((tauSign (overlapRing F ia jb) ia.1.2 : overlapRing F ia jb) •
          tauFreeCoordinates (overlapRing F ia jb) (overlapCoord F ia jb)) ia.1.1 jb.1.1 :=
      congrArg (fun z ↦ evaluatedEulerTwo R z ia.1.1 jb.1.1) hz
    _ = (tauSign (overlapRing F ia jb) ia.1.2 : overlapRing F ia jb) ^ 4 •
        evaluatedEulerTwo R
          (tauFreeCoordinates (overlapRing F ia jb) (overlapCoord F ia jb)) ia.1.1 jb.1.1 :=
      evaluatedEulerTwo_rescale _ _ _ _
    _ = evaluatedEulerTwo R
        (tauFreeCoordinates (overlapRing F ia jb) (overlapCoord F ia jb)) ia.1.1 jb.1.1 := by
      rw [show (tauSign (overlapRing F ia jb) ia.1.2 : overlapRing F ia jb) ^ 4 = 1 by
        simp only [show 4 = 2 * 2 from rfl, pow_mul, pow_two, tauSign_sq, mul_one], one_smul]
    _ = _ := evaluatedEulerTwo_tau _ _ _

private theorem signed_partial_product {A : Type*} [CommRing A] (a b c x y : A)
    (ha : a ^ 2 = 1) :
    ((a * b) * x) * ((a * c) * y) = (b * c) * (x * y) := by
  calc
    _ = a ^ 2 * ((b * c) * (x * y)) := by ring
    _ = _ := by rw [ha, one_mul]

private theorem negative_tau_scalar {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (p q : A) (w : M) :
    (-p) • ((-q) • w) = q • (p • w) := by
  rw [smul_smul, neg_mul_neg, mul_comm p q, ← smul_smul]

/-- The numerator and Euler determinant signs cancel in the Griffiths cocycle. -/
theorem gamma_tau (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hτ : tauPolynomial R F = F) (hP : NumeratorSector P)
    (ia jb : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamMap (tauOverlap F hF hτ ia jb) 3
      (gamma F P ia jb) = gamma F P ia jb := by
  let A := overlapRing F ia jb
  let q : A := (tauSign A ia.1.1 : A) * (tauSign A jb.1.1 : A)
  let fi := aeval (overlapCoord F ia jb) (pderiv ia.1.1 F)
  let fj := aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)
  have hi : IsUnit fi := by
    simpa only [fi, overlapCoord_eval, dehomogPart] using (overlap_units F ia jb).1
  have hj : IsUnit fj := by
    simpa only [fj, overlapCoord_eval, dehomogPart] using (overlap_units F ia jb).2.2
  have hq : IsUnit q := (tauSign A ia.1.1).isUnit.mul (tauSign A jb.1.1).isUnit
  apply unit_scalar_injective (hq.mul (hi.mul hj))
  have hden :
      (tauOverlap F hF hτ ia jb fi * tauOverlap F hF hτ ia jb fj) =
        q * (fi * fj) := by
    rw [tauOverlap_partial, tauOverlap_partial]
    exact signed_partial_product _ _ _ _ _ (by simpa only [pow_two] using tauSign_sq A ia.1.2)
  calc
    _ = (tauOverlap F hF hτ ia jb fi * tauOverlap F hF hτ ia jb fj) •
        HodgeComputer.CechDeRham.deRhamMap (tauOverlap F hF hτ ia jb) 3
          (gamma F P ia jb) :=
      congrArg (fun c : A ↦ c •
        HodgeComputer.CechDeRham.deRhamMap (tauOverlap F hF hτ ia jb) 3
          (gamma F P ia jb)) hden.symm
    _ = tauOverlap F hF hτ ia jb (aeval (overlapCoord F ia jb) P) •
        evaluatedEulerTwo R (fun k ↦ tauOverlap F hF hτ ia jb (overlapCoord F ia jb k))
          ia.1.1 jb.1.1 := gamma_pullback_denominator_clears F P ia jb _
    _ = (-aeval (overlapCoord F ia jb) P) •
        ((-q) • evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1) :=
      congrArg₂ (fun (c : A)
        (w : HodgeComputer.CechDeRham.deRhamModule R A 3) ↦ c • w)
        (tauOverlap_numerator F P hF hτ (numeratorSector_homogeneous P hP)
          (numeratorSector_tau P hP) ia jb)
        (evaluatedEulerTwo_tauOverlap F hF hτ ia jb)
    _ = q • (aeval (overlapCoord F ia jb) P •
        evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1) :=
      negative_tau_scalar (A := overlapRing F ia jb)
        (M := HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3) _ _ _
    _ = q • ((fi * fj) • gamma F P ia jb) :=
      congrArg (fun w : HodgeComputer.CechDeRham.deRhamModule R A 3 ↦ q • w)
        (gamma_denominator_clears F P ia jb).symm
    _ = _ := smul_smul q (fi * fj) (gamma F P ia jb)

/-! ## Exterior derivatives of the Euler forms -/

/-- Forms with constant integral coefficients in coordinate differentials are closed. -/
theorem integralCoordinateEval_closed {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (x : ExteriorAlgebra ℤ (AmbientCotangent ℤ)) :
    HodgeComputer.CechDeRham.deRhamTotalDiff R A (integralCoordinateEval R z x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c =>
      rw [AlgHom.commutes]
      have h1 : HodgeComputer.CechDeRham.deRhamTotalDiff R A (1 : HodgeComputer.CechDeRham.DeRhamAlg R A) = 0 := by
        simpa using HodgeComputer.CechDeRham.deRhamTotalDiff_algebraMap R A (1 : A)
      change HodgeComputer.CechDeRham.deRhamTotalDiff R A (c : HodgeComputer.CechDeRham.DeRhamAlg R A) = 0
      rw [show (c : HodgeComputer.CechDeRham.DeRhamAlg R A) = c • (1 : HodgeComputer.CechDeRham.DeRhamAlg R A) by simp, map_zsmul, h1, smul_zero]
  | ι v =>
      have hv : v = ∑ k, v k • Pi.basisFun ℤ (Fin 6) k := by
        simpa using ((Pi.basisFun ℤ (Fin 6)).sum_repr v).symm
      rw [hv, map_sum, map_sum, map_sum]
      apply Finset.sum_eq_zero
      intro k _
      rw [map_smul, map_smul, integralCoordinateEval_basis, map_zsmul,
        HodgeComputer.CechDeRham.deRhamTotalDiff_ι_D, smul_zero]
  | mul a b ha hb =>
      rw [map_mul, HodgeComputer.CechDeRham.deRhamTotalDiff_mul, ha, hb,
        zero_mul, mul_zero, add_zero]
  | add a b ha hb =>
      rw [map_add, map_add, ha, hb, add_zero]

theorem deRhamTotalDiff_smul {A : Type u} [CommRing A] [Algebra R A]
    (a : A) (x : HodgeComputer.CechDeRham.DeRhamAlg R A) :
    HodgeComputer.CechDeRham.deRhamTotalDiff R A (a • x) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * x +
        a • HodgeComputer.CechDeRham.deRhamTotalDiff R A x := by
  rw [Algebra.smul_def, HodgeComputer.CechDeRham.deRhamTotalDiff_mul,
    HodgeComputer.CechDeRham.deRhamTotalDiff_algebraMap,
    AlgHom.commutes, ← Algebra.smul_def]

/-- The exterior derivative of the homogeneous Euler contraction. -/
theorem evaluatedEulerTwo_diff_sum {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i j : Fin 6) :
    HodgeComputer.CechDeRham.deRhamTotalDiff R A (evaluatedEulerTwo R z i j).1 =
      ∑ k, ExteriorAlgebra.ι A (KaehlerDifferential.D R A (z k)) *
        integralCoordinateEval R z (integralEulerTwoPiece k i j) := by
  rw [evaluatedEulerTwo_coe_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [deRhamTotalDiff_smul, integralCoordinateEval_closed, smul_zero, add_zero]

/-- The constant four-form remaining after contracting two homogeneous coordinate directions. -/
def evaluatedJacobianWedge (R : Type u) [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] (z : Fin 6 → A) (i j : Fin 6) :
    HodgeComputer.CechDeRham.DeRhamAlg R A :=
  integralCoordinateEval R z (integralEulerOnePiece i j)

theorem evaluatedJacobianWedge_eq_map {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i j : Fin 6) :
    evaluatedJacobianWedge R z i j =
      ExteriorAlgebra.map (coordinateDifferentialMap R z)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
          (coordinateCovector A j)
          (CliffordAlgebra.contractLeft (coordinateCovector A i) (freeCoordinateVolume A).1)) := by
  rw [evaluatedJacobianWedge, integralCoordinateEval_apply_eq_map, integerExteriorMap_onePiece]

/-- The homogeneous Euler three-form differentiates to four times the constant four-form. -/
theorem evaluatedEulerTwo_diff {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i j : Fin 6) :
    HodgeComputer.CechDeRham.deRhamTotalDiff R A (evaluatedEulerTwo R z i j).1 =
      4 • evaluatedJacobianWedge R z i j := by
  have h := congrArg (integralCoordinateEval R z) (integralEulerTwoPiece_degree i j)
  simp only [map_sum, map_mul, integralCoordinateEval_basis, map_nsmul] at h
  exact (evaluatedEulerTwo_diff_sum z i j).trans h

/-- Wedge a polynomial differential against the two-contraction Euler residue. -/
theorem evaluatedEulerTwo_wedge_differential {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (P : MvPolynomial (Fin 6) R) {n : ℕ} (hP : P.IsHomogeneous n)
    (i j : Fin 6) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D R A (aeval z P)) *
        (evaluatedEulerTwo R z i j).1 =
      (n • aeval z P) • evaluatedJacobianWedge R z i j -
        aeval z (pderiv i P) • (evaluatedEulerOne R z j).1 +
        aeval z (pderiv j P) • (evaluatedEulerOne R z i).1 := by
  let v : Fin 6 → A := fun k ↦ aeval z (pderiv k P)
  have hd : coordinateDifferentialMap R z v = KaehlerDifferential.D R A (aeval z P) :=
    (coordinateDifferentialMap_apply z v).trans (differential_aeval_eq_sum z P).symm
  have he : ∑ k, z k * v k = n • aeval z P := by
    have h := congrArg (aeval z) hP.sum_X_mul_pderiv
    simpa only [map_sum, map_mul, aeval_X, map_nsmul] using h
  have h := congrArg (ExteriorAlgebra.map (coordinateDifferentialMap R z))
    (freeResidueOne_gradient z v i j)
  simp only [map_add, map_sub, map_smul, map_mul, ExteriorAlgebra.map_apply_ι, hd, he] at h
  have hb := evaluatedJacobianWedge_eq_map (R := R) z i j
  have h1i := exteriorPower.coe_map (coordinateDifferentialMap R z) (freeResidueOne z i)
  have h1j := exteriorPower.coe_map (coordinateDifferentialMap R z) (freeResidueOne z j)
  have h2 := exteriorPower.coe_map (coordinateDifferentialMap R z) (freeResidueTwo z i j)
  rw [← hb, ← h1i, ← h1j, ← h2] at h
  change v i • (evaluatedEulerOne R z j).1 - v j • (evaluatedEulerOne R z i).1 +
    ExteriorAlgebra.ι A (KaehlerDifferential.D R A (aeval z P)) *
      (evaluatedEulerTwo R z i j).1 = _ at h
  have h' := eq_sub_of_add_eq' h
  calc
    _ = (n • aeval z P) • evaluatedJacobianWedge R z i j -
        (v i • (evaluatedEulerOne R z j).1 - v j • (evaluatedEulerOne R z i).1) := h'
    _ = _ := by abel

/-! ## Cleared denominator identities for the total lift -/

private theorem inverse_unit_square_cancel {A : Type*} [CommRing A] (u : Aˣ) (p : A) :
    (u : A) ^ 2 * ((↑u⁻¹ : A) ^ 2 * p) = p := by
  calc
    _ = ((u : A) * (↑u⁻¹ : A)) ^ 2 * p := by ring
    _ = p := by simp

theorem phi_denominator_clears (F P : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    (aeval (etaleCoord F ia) (pderiv ia.1.1 F)) ^ 2 • phi F ia P =
      aeval (etaleCoord F ia) (phiNumeratorMap F ia.1.1 P) • omegaCYChart F ia := by
  let u := (etaleChart_partial_isUnit F ia).unit
  have hi : aeval (etaleCoord F ia) (pderiv ia.1.1 F) = (u : etaleChartRing F ia) := by
    rw [etaleCoord_eval]
    exact (etaleChart_partial_isUnit F ia).unit_spec.symm
  have hp : phiCoefficientMap F ia P =
      (↑u⁻¹ : etaleChartRing F ia) ^ 2 *
        aeval (etaleCoord F ia) (phiNumeratorMap F ia.1.1 P) := by
    rw [etaleCoord_eval]
    rfl
  calc
    _ = (u : etaleChartRing F ia) ^ 2 •
        (((↑u⁻¹ : etaleChartRing F ia) ^ 2 *
          aeval (etaleCoord F ia) (phiNumeratorMap F ia.1.1 P)) • omegaCYChart F ia) :=
      congrArg₂ (fun (a : etaleChartRing F ia)
        (ω : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4) ↦ a ^ 2 • ω)
        hi ((phi_apply F P ia).trans (congrArg (fun a : etaleChartRing F ia ↦ a • omegaCYChart F ia) hp))
    _ = _ := by rw [smul_smul, inverse_unit_square_cancel]

theorem phi_pullback_denominator_clears (F P : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    {B : Type u} [CommRing B] [Algebra R B] (f : etaleChartRing F ia →ₐ[R] B) :
    f (aeval (etaleCoord F ia) (pderiv ia.1.1 F)) ^ 2 •
        HodgeComputer.CechDeRham.deRhamMap f 4 (phi F ia P) =
      f (aeval (etaleCoord F ia) (phiNumeratorMap F ia.1.1 P)) •
        HodgeComputer.CechDeRham.deRhamMap f 4 (omegaCYChart F ia) := by
  calc
    _ = f ((aeval (etaleCoord F ia) (pderiv ia.1.1 F)) ^ 2) •
        HodgeComputer.CechDeRham.deRhamMap f 4 (phi F ia P) :=
      congrArg (fun a : B ↦ a • HodgeComputer.CechDeRham.deRhamMap f 4 (phi F ia P))
        (map_pow f _ 2).symm
    _ = HodgeComputer.CechDeRham.deRhamMap f 4
        ((aeval (etaleCoord F ia) (pderiv ia.1.1 F)) ^ 2 • phi F ia P) :=
      (HodgeComputer.CechDeRham.deRhamMap_smul f 4 _ _).symm
    _ = HodgeComputer.CechDeRham.deRhamMap f 4
        (aeval (etaleCoord F ia) (phiNumeratorMap F ia.1.1 P) • omegaCYChart F ia) :=
      congrArg (HodgeComputer.CechDeRham.deRhamMap f 4) (phi_denominator_clears F P ia)
    _ = _ := HodgeComputer.CechDeRham.deRhamMap_smul f 4 _ _

theorem phi_left_clears (F P : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F)) ^ 2 •
        HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (phi F ia P) =
      aeval (overlapCoord F ia jb) (phiNumeratorMap F ia.1.1 P) •
        HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia) := by
  have h := phi_pullback_denominator_clears F P ia (resLeft F ia jb)
  simpa only [resLeft_eval] using h

theorem phi_right_clears (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hP : P.IsHomogeneous 6) (ia jb : ChartIdx) :
    (aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) ^ 2 •
        HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (phi F jb P) =
      aeval (overlapCoord F ia jb) (phiNumeratorMap F jb.1.1 P) •
        HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia) := by
  let w : overlapRing F ia jb := (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb)
  have hf := resRight_eval F (pderiv jb.1.1 F) hF ia jb hF.pderiv
  have hp := resRight_eval F (phiNumeratorMap F jb.1.1 P) hF ia jb (phiNumerator_homogeneous F P hF hP jb.1.1)
  have h := phi_pullback_denominator_clears F P jb (resRight F hF ia jb)
  have hden : resRight F hF ia jb (aeval (etaleCoord F jb) (pderiv jb.1.1 F)) ^ 2 =
      w ^ 10 * (aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) ^ 2 := by
    rw [hf, mul_pow, ← pow_mul]
  have hnum : resRight F hF ia jb
      (aeval (etaleCoord F jb) (phiNumeratorMap F jb.1.1 P)) •
        HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (omegaCYChart F jb) =
      (w ^ 10 * aeval (overlapCoord F ia jb) (phiNumeratorMap F jb.1.1 P)) •
        HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia) :=
    congrArg₂ (fun (c : overlapRing F ia jb)
      (ω : HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 4) ↦ c • ω)
      hp (omegaCYChart_glue F hF ia jb).symm
  apply unit_scalar_injective (((overlapScale F ia jb)⁻¹).isUnit.pow 10)
  calc
    _ = (w ^ 10 * (aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) ^ 2) •
        HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (phi F jb P) :=
      smul_smul _ _ _
    _ = resRight F hF ia jb (aeval (etaleCoord F jb) (pderiv jb.1.1 F)) ^ 2 •
        HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (phi F jb P) :=
      congrArg (fun a : overlapRing F ia jb ↦ a •
        HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (phi F jb P)) hden.symm
    _ = (w ^ 10 * aeval (overlapCoord F ia jb) (phiNumeratorMap F jb.1.1 P)) •
        HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia) := h.trans hnum
    _ = _ := (smul_smul _ _ _).symm

/-- Differentiate an equality after clearing a single scalar denominator. -/
theorem deRhamTotalDiff_cleared {A : Type u} [CommRing A] [Algebra R A]
    (a p : A) (g w : HodgeComputer.CechDeRham.DeRhamAlg R A) (hclear : a • g = p • w) :
    a ^ 2 • HodgeComputer.CechDeRham.deRhamTotalDiff R A g =
      a • (ExteriorAlgebra.ι A (KaehlerDifferential.D R A p) * w +
        p • HodgeComputer.CechDeRham.deRhamTotalDiff R A w) -
      p • (ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * w) := by
  have h := congrArg (HodgeComputer.CechDeRham.deRhamTotalDiff R A) hclear
  rw [deRhamTotalDiff_smul, deRhamTotalDiff_smul] at h
  have h' := eq_sub_of_add_eq' h
  have hm : a • (ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * g) =
      p • (ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * w) := by
    calc
      _ = ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * (a • g) :=
        (mul_smul_comm _ _ _).symm
      _ = ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * (p • w) :=
        congrArg (fun x : HodgeComputer.CechDeRham.DeRhamAlg R A ↦
          ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * x) hclear
      _ = _ := mul_smul_comm _ _ _
  calc
    _ = a • (a • HodgeComputer.CechDeRham.deRhamTotalDiff R A g) :=
      (congrArg (fun c : A ↦ c • HodgeComputer.CechDeRham.deRhamTotalDiff R A g) (pow_two a)).trans
        (smul_smul a a _).symm
    _ = a • (ExteriorAlgebra.ι A (KaehlerDifferential.D R A p) * w +
        p • HodgeComputer.CechDeRham.deRhamTotalDiff R A w -
          ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * g) :=
      congrArg (fun x : HodgeComputer.CechDeRham.DeRhamAlg R A ↦ a • x) h'
    _ = _ := by rw [smul_sub, hm]

/-- Differentiate the cleared Griffiths denominator before cancelling any fractions. -/
theorem gamma_diff_denominator_clears (F P : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) *
        aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) ^ 2 •
      HodgeComputer.CechDeRham.deRhamTotalDiff R (overlapRing F ia jb) (gamma F P ia jb).1 =
    (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) *
        aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) •
      (ExteriorAlgebra.ι (overlapRing F ia jb)
          (KaehlerDifferential.D R (overlapRing F ia jb) (aeval (overlapCoord F ia jb) P)) *
            (evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1).1 +
        aeval (overlapCoord F ia jb) P •
          HodgeComputer.CechDeRham.deRhamTotalDiff R (overlapRing F ia jb)
            (evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1).1) -
      aeval (overlapCoord F ia jb) P •
        (ExteriorAlgebra.ι (overlapRing F ia jb)
          (KaehlerDifferential.D R (overlapRing F ia jb)
            (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) *
              aeval (overlapCoord F ia jb) (pderiv jb.1.1 F))) *
            (evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1).1) := by
  exact deRhamTotalDiff_cleared
    (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) *
      aeval (overlapCoord F ia jb) (pderiv jb.1.1 F))
    (aeval (overlapCoord F ia jb) P) (gamma F P ia jb).1
    (evaluatedEulerTwo R (overlapCoord F ia jb) ia.1.1 jb.1.1).1
    (congrArg Subtype.val (gamma_denominator_clears F P ia jb))

theorem differential_product_wedge {A : Type u} [CommRing A] [Algebra R A]
    (a b : A) (w : HodgeComputer.CechDeRham.DeRhamAlg R A) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D R A (a * b)) * w =
      b • (ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * w) +
        a • (ExteriorAlgebra.ι A (KaehlerDifferential.D R A b) * w) := by
  rw [Derivation.leibniz, map_add, map_smul, map_smul, add_mul, smul_mul_assoc, smul_mul_assoc]
  exact add_comm _ _

/-! ## The exact total de Rham lift -/

private theorem griffiths_numerator_identity {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M]
    (fi fj p pi pj fii fij fjj : A) (B w : M) :
    (fi * fj) • (((6 : A) * p) • B - pi • (fj • w) + pj • (fi • w) + p • ((4 : A) • B)) -
      p • (fj • (((5 : A) * fi) • B - fii • (fj • w) + fij • (fi • w)) +
        fi • (((5 : A) * fj) • B - fij • (fj • w) + fjj • (fi • w))) =
      (fi ^ 2 * (fj * pj - fjj * p) - fj ^ 2 * (fi * pi - fii * p)) • w := by
  module

private theorem squared_denominator_difference {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (fi fj ni nj : A) (u v w : M)
    (hu : fi ^ 2 • u = ni • w) (hv : fj ^ 2 • v = nj • w) :
    (fi * fj) ^ 2 • (v - u) = (fi ^ 2 * nj - fj ^ 2 * ni) • w := by
  calc
    _ = fi ^ 2 • (fj ^ 2 • v) - fj ^ 2 • (fi ^ 2 • u) := by module
    _ = fi ^ 2 • (nj • w) - fj ^ 2 • (ni • w) :=
      congrArg₂ (fun a b : M ↦ a - b) (congrArg (fun x : M ↦ fi ^ 2 • x) hv)
        (congrArg (fun x : M ↦ fj ^ 2 • x) hu)
    _ = _ := by module

/-- The explicit Griffiths three-form and top cochain obey the total de Rham lift identity. -/
theorem deRhamDiff_gamma (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6) (ia jb : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamDiff R (overlapRing F ia jb) 3 (gamma F P ia jb) =
      HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (phi F jb P) -
        HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (phi F ia P) := by
  let A := overlapRing F ia jb
  let z := overlapCoord F ia jb
  let fi := aeval z (pderiv ia.1.1 F)
  let fj := aeval z (pderiv jb.1.1 F)
  let p := aeval z P
  let pi := aeval z (pderiv ia.1.1 P)
  let pj := aeval z (pderiv jb.1.1 P)
  let fii := aeval z (pderiv ia.1.1 (pderiv ia.1.1 F))
  let fij := aeval z (pderiv ia.1.1 (pderiv jb.1.1 F))
  let fjj := aeval z (pderiv jb.1.1 (pderiv jb.1.1 F))
  let B := evaluatedJacobianWedge R z ia.1.1 jb.1.1
  let w := (HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia)).1
  have h1i : (evaluatedEulerOne R z ia.1.1).1 = fi • w :=
    (congrArg Subtype.val (omegaCYChart_left_clears F ia jb)).symm
  have h1j : (evaluatedEulerOne R z jb.1.1).1 = fj • w := by
    have h := (congrArg Subtype.val (omegaCYChart_right_clears F hF ia jb)).symm
    have hw := congrArg Subtype.val (omegaCYChart_glue F hF ia jb)
    exact h.trans (congrArg (fun x : HodgeComputer.CechDeRham.DeRhamAlg R A ↦ fj • x) hw.symm)
  have hdP :
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A p) *
          (evaluatedEulerTwo R z ia.1.1 jb.1.1).1 =
        ((6 : A) * p) • B - pi • (fj • w) + pj • (fi • w) := by
    simpa only [h1i, h1j, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub] using
      evaluatedEulerTwo_wedge_differential z P hP ia.1.1 jb.1.1
  have hdFi :
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A fi) *
          (evaluatedEulerTwo R z ia.1.1 jb.1.1).1 =
        ((5 : A) * fi) • B - fii • (fj • w) + fij • (fi • w) := by
    simpa only [h1i, h1j, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pderiv_comm jb.1.1 ia.1.1 F] using
      evaluatedEulerTwo_wedge_differential z (pderiv ia.1.1 F) hF.pderiv ia.1.1 jb.1.1
  have hdFj :
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A fj) *
          (evaluatedEulerTwo R z ia.1.1 jb.1.1).1 =
        ((5 : A) * fj) • B - fij • (fj • w) + fjj • (fi • w) := by
    simpa only [h1i, h1j, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub] using
      evaluatedEulerTwo_wedge_differential z (pderiv jb.1.1 F) hF.pderiv ia.1.1 jb.1.1
  have hdΩ : HodgeComputer.CechDeRham.deRhamTotalDiff R A
      (evaluatedEulerTwo R z ia.1.1 jb.1.1).1 = (4 : A) • B :=
    (evaluatedEulerTwo_diff z ia.1.1 jb.1.1).trans (Nat.cast_smul_eq_nsmul A 4 B).symm
  have hdprod :
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A (fi * fj)) *
          (evaluatedEulerTwo R z ia.1.1 jb.1.1).1 =
        fj • (((5 : A) * fi) • B - fii • (fj • w) + fij • (fi • w)) +
          fi • (((5 : A) * fj) • B - fij • (fj • w) + fjj • (fi • w)) := by
    exact (differential_product_wedge fi fj _).trans
      (congrArg₂ (fun a b : HodgeComputer.CechDeRham.DeRhamAlg R A ↦ fj • a + fi • b) hdFi hdFj)
  have hg :
      (fi * fj) ^ 2 • HodgeComputer.CechDeRham.deRhamTotalDiff R A (gamma F P ia jb).1 =
        (fi ^ 2 * (fj * pj - fjj * p) - fj ^ 2 * (fi * pi - fii * p)) • w := by
    have ht := congrArg₂ (fun a b : HodgeComputer.CechDeRham.DeRhamAlg R A ↦
        (fi * fj) • a - p • b)
      (congrArg₂ (fun a b : HodgeComputer.CechDeRham.DeRhamAlg R A ↦ a + p • b) hdP hdΩ) hdprod
    exact (gamma_diff_denominator_clears F P ia jb).trans
      (ht.trans (griffiths_numerator_identity fi fj p pi pj fii fij fjj B w))
  have hn (k : Fin 6) : aeval z (phiNumeratorMap F k P) =
      aeval z (pderiv k F) * aeval z (pderiv k P) -
        aeval z (pderiv k (pderiv k F)) * p := by
    simp only [phiNumeratorMap_apply, map_sub, map_mul, p]
  have hl :
      fi ^ 2 • (HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (phi F ia P)).1 =
        (fi * pi - fii * p) • w := by
    have h := congrArg Subtype.val (phi_left_clears F P ia jb)
    change fi ^ 2 • _ = aeval z (phiNumeratorMap F ia.1.1 P) • w at h
    exact h.trans (congrArg (fun c : A ↦ c • w) (hn ia.1.1))
  have hr :
      fj ^ 2 • (HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (phi F jb P)).1 =
        (fj * pj - fjj * p) • w := by
    have h := congrArg Subtype.val (phi_right_clears F P hF hP ia jb)
    change fj ^ 2 • _ = aeval z (phiNumeratorMap F jb.1.1 P) • w at h
    exact h.trans (congrArg (fun c : A ↦ c • w) (hn jb.1.1))
  have hv := squared_denominator_difference fi fj (fi * pi - fii * p) (fj * pj - fjj * p)
    _ _ w hl hr
  have hi : IsUnit fi := by
    simpa only [fi, z, overlapCoord_eval, dehomogPart] using (overlap_units F ia jb).1
  have hj : IsUnit fj := by
    simpa only [fj, z, overlapCoord_eval, dehomogPart] using (overlap_units F ia jb).2.2
  apply Subtype.ext
  apply unit_scalar_injective ((hi.mul hj).pow 2)
  exact hg.trans hv.symm

/-! ## Closed and invariant frame exports -/

/-- Cochains in the two bidegrees supporting a Griffiths total degree-four lift. -/
abbrev FourPair (F : MvPolynomial (Fin 6) R) :=
  ((ia jb : ChartIdx) → HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3) ×
    ((ia : ChartIdx) → HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4)

/-- The explicit pair with the sign required by the total-complex differential. -/
def griffithsPair (F P : MvPolynomial (Fin 6) R) : FourPair F :=
  (gamma F P, fun ia ↦ -phi F ia P)

/-- The three concrete equations for a total degree-four cocycle on the Jacobian cover. -/
def IsTotalFourCocycle (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (c : FourPair F) : Prop :=
  (∀ ia jb kc,
    HodgeComputer.CechDeRham.deRhamMap (overlapToTripleMiddle F hF ia jb kc) 3 (c.1 jb kc) -
      HodgeComputer.CechDeRham.deRhamMap (overlapToTripleOuter F ia jb kc) 3 (c.1 ia kc) +
      HodgeComputer.CechDeRham.deRhamMap (overlapToTripleLeft F ia jb kc) 3 (c.1 ia jb) = 0) ∧
  (∀ ia jb,
    HodgeComputer.CechDeRham.deRhamDiff R (overlapRing F ia jb) 3 (c.1 ia jb) +
      HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (c.2 jb) -
      HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (c.2 ia) = 0) ∧
  (∀ ia, HodgeComputer.CechDeRham.deRhamDiff R (etaleChartRing F ia) 4 (c.2 ia) = 0)

private theorem signed_linear_pair_closed {K L M N : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : L →ₗ[K] N) (g : M →ₗ[K] N)
    (x : L) (y : M) (z : N) (h : z = g y - f x) :
    z + g (-y) - f (-x) = 0 := by
  rw [map_neg, map_neg, h]
  abel

/-- The signed Griffiths pair is a total de Rham cocycle. -/
theorem griffithsPair_closed (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6) :
    IsTotalFourCocycle F hF (griffithsPair F P) := by
  dsimp only [IsTotalFourCocycle, griffithsPair]
  refine ⟨gamma_cech_closed F P hF hP, ?_, ?_⟩
  · intro ia jb
    exact signed_linear_pair_closed
      (HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4)
      (HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4)
      (phi F ia P) (phi F jb P) _ (deRhamDiff_gamma F P hF hP ia jb)
  · intro ia
    exact chartTopForm_closed F ia _

/-- Tau acts on both actual cochain components of a degree-four pair. -/
def tauFourPair (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (c : FourPair F) : FourPair F :=
  (fun ia jb ↦ HodgeComputer.CechDeRham.deRhamMap (tauOverlap F hF hτ ia jb) 3 (c.1 ia jb),
    fun ia ↦ tauDeRhamMap F hF hτ ia 4 (c.2 ia))

theorem griffithsPair_tau (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hτ : tauPolynomial R F = F) (hP : NumeratorSector P) :
    tauFourPair F hF hτ (griffithsPair F P) = griffithsPair F P := by
  dsimp only [tauFourPair, griffithsPair]
  apply Prod.ext
  · funext ia jb
    exact gamma_tau F P hF hτ hP ia jb
  · funext ia
    exact (map_neg (tauDeRhamMap F hF hτ ia 4) (phi F ia P)).trans
      (congrArg Neg.neg (phi_tau F P hF hτ hP ia))

/-- Each chosen degree-six orbit is in the required numerator character sector. -/
theorem frameNumerator_sector (a : Fin 33) : NumeratorSector (orbitPoly R (B6 a)) := by
  simpa only [numeratorOrbit, numeratorTuple, Sum.elim_inl] using
    numeratorOrbit_mem_sector (R := R) (Sum.inl a)

/-- All 33 exported frame pairs are total de Rham cocycles, with the component -phi. -/
theorem hodgeFramePair_closed (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (a : Fin 33) : IsTotalFourCocycle F hF (hodgeFramePair F a) :=
  griffithsPair_closed F _ hF (numeratorSector_homogeneous _ (frameNumerator_sector a))

theorem gammaFrame_tau (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (a : Fin 33) (ia jb : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamMap (tauOverlap F hF hτ ia jb) 3 (gammaFrame F a ia jb) =
      gammaFrame F a ia jb :=
  gamma_tau F _ hF hτ (frameNumerator_sector a) ia jb

theorem hodgeFramePair_tau (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (a : Fin 33) :
    tauFourPair F hF hτ (hodgeFramePair F a) = hodgeFramePair F a :=
  griffithsPair_tau F _ hF hτ (frameNumerator_sector a)

theorem alphaA_closed (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) :
    IsTotalFourCocycle F hF (alphaA F) :=
  hodgeFramePair_closed F hF ⟨28, by decide⟩

theorem alphaA_tau (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) : tauFourPair F hF hτ (alphaA F) = alphaA F :=
  hodgeFramePair_tau F hF hτ ⟨28, by decide⟩

/-! ## Spanning the polynomial image modulo explicit coboundaries -/

/-- Explicit primitives of the four numerator relations eliminated by the frame minor. -/
def relationPrimitive (F : MvPolynomial (Fin 6) R) (r : Fin 4) (ia : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 3 :=
  ![jacobianPrimitive F (X 0) 3 ia + jacobianPrimitive F (X 3) 0 ia,
    jacobianPrimitive F (X 1) 4 ia + jacobianPrimitive F (X 4) 1 ia,
    jacobianPrimitive F (X 2) 5 ia, jacobianPrimitive F (X 5) 2 ia] r

private theorem sum_two_coboundaries {K L M N : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : L →ₗ[K] N) (g : M →ₗ[K] N)
    (x₁ x₂ : L) (y₁ y₂ : M) (z₁ z₂ : N)
    (h₁ : z₁ = g y₁ - f x₁) (h₂ : z₂ = g y₂ - f x₂) :
    z₁ + z₂ = g (y₁ + y₂) - f (x₁ + x₂) := by
  rw [map_add, map_add, h₁, h₂]
  abel

private theorem four_relations_coboundary {K V L M N : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup L] [Module K L]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (c : V →ₗ[K] N) (l : L →ₗ[K] N) (r : M →ₗ[K] N)
    (p0 p1 p2 p3 p4 p5 : V) (l0 l1 l2 l3 l4 l5 : L) (r0 r1 r2 r3 r4 r5 : M)
    (h0 : c p0 = r r0 - l l0)
    (h1 : c p1 = r r1 - l l1)
    (h2 : c p2 = r r2 - l l2)
    (h3 : c p3 = r r3 - l l3)
    (h4 : c p4 = r r4 - l l4)
    (h5 : c p5 = r r5 - l l5)
    (i : Fin 4) : c (![p0 + p1, p2 + p3, p4, p5] i) =
      r (![r0 + r1, r2 + r3, r4, r5] i) - l (![l0 + l1, l2 + l3, l4, l5] i) := by
  fin_cases i
  · exact (map_add c _ _).trans (sum_two_coboundaries l r _ _ _ _ _ _ h0 h1)
  · exact (map_add c _ _).trans (sum_two_coboundaries l r _ _ _ _ _ _ h2 h3)
  · exact h4
  · exact h5

theorem gamma_relation_coboundary (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (r : Fin 4) (ia jb : ChartIdx) :
    gamma F (jacobianRelation F r) ia jb =
      HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 3 (relationPrimitive F r jb) -
        HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 3 (relationPrimitive F r ia) := by
  exact four_relations_coboundary (gammaMap F ia jb)
    (HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 3)
    (HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 3)
    (X 0 * pderiv 3 F)
    (X 3 * pderiv 0 F)
    (X 1 * pderiv 4 F)
    (X 4 * pderiv 1 F)
    (X 2 * pderiv 5 F)
    (X 5 * pderiv 2 F)
    (jacobianPrimitive F (X 0) 3 ia)
    (jacobianPrimitive F (X 3) 0 ia)
    (jacobianPrimitive F (X 1) 4 ia)
    (jacobianPrimitive F (X 4) 1 ia)
    (jacobianPrimitive F (X 2) 5 ia)
    (jacobianPrimitive F (X 5) 2 ia)
    (jacobianPrimitive F (X 0) 3 jb)
    (jacobianPrimitive F (X 3) 0 jb)
    (jacobianPrimitive F (X 1) 4 jb)
    (jacobianPrimitive F (X 4) 1 jb)
    (jacobianPrimitive F (X 2) 5 jb)
    (jacobianPrimitive F (X 5) 2 jb)
    (gamma_jacobian_coboundary F (X 0) hF (isHomogeneous_X R 0) 3 ia jb)
    (gamma_jacobian_coboundary F (X 3) hF (isHomogeneous_X R 3) 0 ia jb)
    (gamma_jacobian_coboundary F (X 1) hF (isHomogeneous_X R 1) 4 ia jb)
    (gamma_jacobian_coboundary F (X 4) hF (isHomogeneous_X R 4) 1 ia jb)
    (gamma_jacobian_coboundary F (X 2) hF (isHomogeneous_X R 2) 5 ia jb)
    (gamma_jacobian_coboundary F (X 5) hF (isHomogeneous_X R 5) 2 ia jb)
    r

private theorem linear_combination_coboundary {K I L M N : Type*} [CommRing K] [Fintype I]
    [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : L →ₗ[K] N) (g : M →ₗ[K] N)
    (c : I → K) (l : I → L) (r : I → M) (v : I → N)
    (h : ∀ i, v i = g (r i) - f (l i)) :
    (∑ i, c i • v i) = g (∑ i, c i • r i) - f (∑ i, c i • l i) := by
  simp only [h, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]

theorem gamma_frameSynth (F : MvPolynomial (Fin 6) R) (a : Fin 33 → R) (ia jb : ChartIdx) :
    gamma F (frameSynth a) ia jb = ∑ i : Fin 33, a i • gammaFrame F i ia jb := by
  exact (map_sum (gammaMap F ia jb) _ Finset.univ).trans
    (Finset.sum_congr rfl (fun i _ ↦ map_smul (gammaMap F ia jb) (a i) _))

theorem gamma_relationSynth (F : MvPolynomial (Fin 6) R) (q : Fin 4 → R) (ia jb : ChartIdx) :
    gamma F (relationSynth F q) ia jb = ∑ r : Fin 4, q r • gamma F (jacobianRelation F r) ia jb := by
  exact (map_sum (gammaMap F ia jb) _ Finset.univ).trans
    (Finset.sum_congr rfl (fun r _ ↦ map_smul (gammaMap F ia jb) (q r) _))

/-- The 33 cocycles span the polynomial image, with an explicit Cech coboundary as remainder. -/
theorem gamma_polynomial_image_span (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hsector : ∀ r : Fin 4, NumeratorSector (jacobianRelation F r))
    (hP : NumeratorSector P) (hu : IsUnit (frameMinorDet F)) :
    ∃ a : Fin 33 → R, ∃ h : (ia : ChartIdx) →
      HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 3,
      ∀ ia jb, gamma F P ia jb =
        (∑ i : Fin 33, a i • gammaFrame F i ia jb) +
          HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 3 (h jb) -
          HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 3 (h ia) := by
  obtain ⟨a, q, hp⟩ := frame_decomposition_exists F P hsector hP hu
  refine ⟨a, fun ia ↦ ∑ r : Fin 4, q r • relationPrimitive F r ia, ?_⟩
  intro ia jb
  have hc := linear_combination_coboundary
    (HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 3)
    (HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 3) q
    (fun r ↦ relationPrimitive F r ia) (fun r ↦ relationPrimitive F r jb)
    (fun r ↦ gamma F (jacobianRelation F r) ia jb) (fun r ↦ gamma_relation_coboundary F hF r ia jb)
  calc
    _ = (∑ i : Fin 33, a i • gammaFrame F i ia jb) +
        (∑ r : Fin 4, q r • gamma F (jacobianRelation F r) ia jb) :=
      (congrArg (fun Q : MvPolynomial (Fin 6) R ↦ gamma F Q ia jb) hp).trans
        ((gamma_add F _ _ ia jb).trans
          (congrArg₂ (fun u v : HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 3 ↦ u + v)
            (gamma_frameSynth F a ia jb) (gamma_relationSynth F q ia jb)))
    _ = _ := by rw [hc]; abel

theorem gamma_localized_polynomial_image_span (P : MvPolynomial (Fin 6) (Rloc R))
    (hP : NumeratorSector P) :
    ∃ a : Fin 33 → Rloc R, ∃ h : (ia : ChartIdx) →
      HodgeComputer.CechDeRham.deRhamModule (Rloc R) (etaleChartRing (localizedF R) ia) 3,
      ∀ ia jb, gamma (localizedF R) P ia jb =
        (∑ i : Fin 33, a i • gammaFrame (localizedF R) i ia jb) +
          HodgeComputer.CechDeRham.deRhamMap (resRight (localizedF R) (localizedF_homogeneous (R := R)) ia jb) 3 (h jb) -
          HodgeComputer.CechDeRham.deRhamMap (resLeft (localizedF R) ia jb) 3 (h ia) :=
  gamma_polynomial_image_span _ P (localizedF_homogeneous (R := R)) jacobianRelation_localized_sector hP localizedF_frame

-- Preserve the original exported bound-proof name after the new private helpers reuse it.
set_option linter.auxLemma false in
theorem relationPrimitive._proof_1 :
    @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (5 + 1) := inferInstance

end QcrHodgeFrame
