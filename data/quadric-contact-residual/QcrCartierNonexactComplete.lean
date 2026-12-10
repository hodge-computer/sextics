import Proposal.QcrCartierTheorem
import Proposal.QcrSeedTraceTheorem
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Closed two-open lifts, Cartier comparison interfaces, and curve coboundaries

Consolidated Track-D Cartier non-exactness tail combining:
- `QcrCartierNonexactFinal`: closed two-open lifts, differential vanishing, Frobenius
  localizations, and curve family base change;
- `QcrCartierNonexactSealed`: integral Laurent specialization, semilinear differential
  trace base change, complex curve identification, and `cartierReduction_of_geometric_relation`;
- `QcrCartierNonexactGlue`: ambient Cartier coboundary extraction and curve pullback;
- `QcrCartierNonexactComplete`: twisted Jacobian cover and `exists_twistedCurve_cartierMatrix_coboundary`.

Note: `QcrCartierNonexact` remains separate upstream of `QcrCartierCurveModP .. QcrCartierTheorem`
to preserve DAG convexity.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierNonexactFinal

open QcrCartierTheorem QcrCartierSealed QcrCartierFinal QcrCartierCurveModP
open QcrCartierNonexact QcrTraceFormInstance QcrTraceForm QcrCurveIncidence QcrPfaffianFamily
open HodgeComputer.CechDeRham MvPolynomial
open scoped BigOperators TensorProduct Matrix

section JacobianDifferentials

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- An invertible matrix of relations detects membership in a submodule. -/
theorem mem_submodule_of_invertible_relations {n : ℕ} (B : Matrix (Fin n) (Fin n) R)
    (hB : IsUnit B.det) (T : Submodule R V) (v : Fin n → V)
    (hv : ∀ i, ∑ j, B i j • v j ∈ T) (j : Fin n) : v j ∈ T := by
  have he : ∑ i, B⁻¹ j i • (∑ k, B i k • v k) = v j := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply]
    rw [Matrix.nonsing_inv_mul B hB]
    change (∑ k, (if j = k then (1 : R) else 0) • v k) = v j
    simp
  rw [← he]
  exact T.sum_mem fun i _ ↦ T.smul_mem _ (hv i)

end JacobianDifferentials

section PolynomialDifferentials

variable (L A : Type*) [CommRing L] [CommRing A] [Algebra L A]
variable (n : ℕ) [Algebra (MvPolynomial (Fin n) L) A]
variable [IsScalarTower L (MvPolynomial (Fin n) L) A]

/-- The polynomial chain rule for the coefficient-relative universal derivation. -/
theorem differential_polynomial_formula (P : MvPolynomial (Fin n) L) :
    KaehlerDifferential.D L A (algebraMap (MvPolynomial (Fin n) L) A P) =
      ∑ j, algebraMap (MvPolynomial (Fin n) L) A (pderiv j P) •
        KaehlerDifferential.D L A (algebraMap (MvPolynomial (Fin n) L) A (X j)) := by
  let d := (KaehlerDifferential.D L A).compAlgebraMap (MvPolynomial (Fin n) L)
  simpa only [map_sum, map_smul, KaehlerDifferential.mvPolynomialBasis_repr_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, Derivation.liftKaehlerDifferential_comp_D,
    d, Derivation.compAlgebraMap_apply, IsScalarTower.algebraMap_smul] using
    congrArg d.liftKaehlerDifferential
      ((KaehlerDifferential.mvPolynomialBasis L (Fin n)).sum_repr
        (KaehlerDifferential.D L (MvPolynomial (Fin n) L) P)).symm

/-- Coordinate differentials generate after a quotient and any further localization. -/
theorem polynomial_coordinate_differentials_span
    [Algebra.FormallyUnramified (MvPolynomial (Fin n) L) A] :
    Submodule.span A (Set.range fun j : Fin n ↦ KaehlerDifferential.D L A
      (algebraMap (MvPolynomial (Fin n) L) A (X j))) = ⊤ := by
  let T := Submodule.span A (Set.range fun j : Fin n ↦ KaehlerDifferential.D L A
    (algebraMap (MvPolynomial (Fin n) L) A (X j)))
  have hs : Function.Surjective
      (KaehlerDifferential.mapBaseChange L (MvPolynomial (Fin n) L) A) := by
    rw [← LinearMap.range_eq_top, KaehlerDifferential.range_mapBaseChange,
      LinearMap.ker_eq_top]
    exact Subsingleton.elim _ _
  have hm (ω : KaehlerDifferential L (MvPolynomial (Fin n) L)) :
      KaehlerDifferential.map L L (MvPolynomial (Fin n) L) A ω ∈ T := by
    rw [← (KaehlerDifferential.mvPolynomialBasis L (Fin n)).sum_repr ω, map_sum]
    apply T.sum_mem
    intro j _
    rw [map_smul]
    apply (T.restrictScalars (MvPolynomial (Fin n) L)).smul_mem
    apply Submodule.subset_span
    exact ⟨j, by rw [KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]⟩
  apply top_unique
  intro ω hω
  clear hω
  obtain ⟨z, rfl⟩ := hs ω
  induction z using TensorProduct.inductionOn with
  | tmul a ω => rw [KaehlerDifferential.mapBaseChange_tmul]; exact T.smul_mem a (hm ω)
  | add x y hx hy => rw [map_add]; exact T.add_mem hx hy

end PolynomialDifferentials

section OneCurveDifferential

variable (L A : Type*) [CommRing L] [CommRing A] [Algebra L A]
variable (n : ℕ) [Algebra (MvPolynomial (Fin (n + 1)) L) A]
variable [IsScalarTower L (MvPolynomial (Fin (n + 1)) L) A]
variable [Algebra.FormallyUnramified (MvPolynomial (Fin (n + 1)) L) A]

/-- A unit Jacobian minor leaves just the omitted coordinate differential. -/
theorem kaehler_span_singleton_of_jacobian
    (eqs : Fin n → MvPolynomial (Fin (n + 1)) L) (v : Fin (n + 1))
    (heqs : ∀ i, algebraMap (MvPolynomial (Fin (n + 1)) L) A (eqs i) = 0)
    (hjac : IsUnit (Matrix.of fun i j : Fin n ↦
      algebraMap (MvPolynomial (Fin (n + 1)) L) A (pderiv (v.succAbove j) (eqs i))).det) :
    Submodule.span A {(KaehlerDifferential.D L A
      (algebraMap (MvPolynomial (Fin (n + 1)) L) A (X v)))} = ⊤ := by
  let dx (j : Fin (n + 1)) := KaehlerDifferential.D L A
    (algebraMap (MvPolynomial (Fin (n + 1)) L) A (X j))
  let T := Submodule.span A {dx v}
  let B : Matrix (Fin n) (Fin n) A := fun i j ↦
    algebraMap (MvPolynomial (Fin (n + 1)) L) A (pderiv (v.succAbove j) (eqs i))
  have hv : dx v ∈ T := Submodule.subset_span (Set.mem_singleton _)
  have hrel (i : Fin n) : ∑ j, B i j • dx (v.succAbove j) ∈ T := by
    have h := differential_polynomial_formula L A (n + 1) (eqs i)
    rw [heqs i, map_zero, Fin.sum_univ_succAbove _ v] at h
    have he : ∑ j, B i j • dx (v.succAbove j) =
        -(algebraMap (MvPolynomial (Fin (n + 1)) L) A (pderiv v (eqs i)) • dx v) :=
      eq_neg_of_add_eq_zero_right h.symm
    rw [he]
    exact T.neg_mem (T.smul_mem _ hv)
  have hall (j : Fin (n + 1)) : dx j ∈ T := by
    rcases Fin.eq_self_or_eq_succAbove v j with rfl | ⟨k, rfl⟩
    · exact hv
    · exact mem_submodule_of_invertible_relations B hjac T (fun k ↦ dx (v.succAbove k))
        hrel k
  apply top_unique
  rw [← polynomial_coordinate_differentials_span L A (n + 1)]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact hall j

end OneCurveDifferential

section AbsoluteDifferentials

variable (K L A : Type*) [CommRing K] [CommRing L] [CommRing A]
variable [Algebra K L] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
variable (b : Module.Basis (Fin 2) L (KaehlerDifferential K L)) (t : A)

/-- The two parameter differentials together with one curve coordinate. -/
def curveDifferentialGenerators : Fin 3 → KaehlerDifferential K A :=
  Fin.append (fun j ↦ KaehlerDifferential.map K K L A (b j))
    (fun _ : Fin 1 ↦ KaehlerDifferential.D K A t)

/-- The transitivity sequence combines two parameter directions and one curve direction. -/
theorem curveDifferentialGenerators_span
    (ht : Submodule.span A {(KaehlerDifferential.D L A t)} = ⊤) :
    Submodule.span A (Set.range (curveDifferentialGenerators K L A b t)) = ⊤ := by
  let T := Submodule.span A (Set.range (curveDifferentialGenerators K L A b t))
  have hb (j : Fin 2) : KaehlerDifferential.map K K L A (b j) ∈ T :=
    Submodule.subset_span ⟨Fin.castAdd 1 j, Fin.append_left _ _ j⟩
  have hdt : KaehlerDifferential.D K A t ∈ T :=
    Submodule.subset_span ⟨Fin.natAdd 2 (0 : Fin 1), Fin.append_right _ _ 0⟩
  have hm (ω : KaehlerDifferential K L) : KaehlerDifferential.map K K L A ω ∈ T := by
    rw [← b.sum_repr ω, map_sum]
    apply T.sum_mem
    intro j _
    rw [map_smul]
    exact (T.restrictScalars L).smul_mem _ (hb j)
  have hker (ω : KaehlerDifferential K A)
      (hω : KaehlerDifferential.map K L A A ω = 0) : ω ∈ T := by
    have hmem : ω ∈ (KaehlerDifferential.mapBaseChange K L A).range := by
      rw [KaehlerDifferential.range_mapBaseChange]
      exact hω
    obtain ⟨z, rfl⟩ := hmem
    clear hω
    induction z using TensorProduct.inductionOn with
    | tmul a ω => rw [KaehlerDifferential.mapBaseChange_tmul]; exact T.smul_mem a (hm ω)
    | add x y hx hy => rw [map_add]; exact T.add_mem hx hy
  apply top_unique
  intro ω _
  have hmem : KaehlerDifferential.map K L A A ω ∈
      Submodule.span A {(KaehlerDifferential.D L A t)} := by rw [ht]; trivial
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  have hz : KaehlerDifferential.map K L A A
      (ω - a • KaehlerDifferential.D K A t) = 0 := by
    rw [map_sub, map_smul, KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
    exact sub_eq_zero.mpr ha.symm
  exact (T.sub_mem_iff_left (T.smul_mem a hdt)).mp (hker _ hz)

include b in
/-- Four-forms vanish once the relative curve cotangent module has one generator. -/
theorem deRham_four_subsingleton_of_curve_coordinate
    (ht : Submodule.span A {(KaehlerDifferential.D L A t)} = ⊤) :
    Subsingleton (deRhamModule K A 4) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt (curveDifferentialGenerators K L A b t)
    (curveDifferentialGenerators_span K L A b t ht) 4 (by simp only [Nat.card_fin]; omega)

end AbsoluteDifferentials

section JacobianMinors

variable {R : Type*} [CommRing R]

/-- Every maximal minor lies in the ideal generated by the omitted-column minors. -/
theorem det_submatrix_mem_maximalMinors {n : ℕ}
    (J : Matrix (Fin n) (Fin (n + 1)) R) (cols : Fin n → Fin (n + 1)) :
    (J.submatrix id cols).det ∈
      Ideal.span (Set.range fun v : Fin (n + 1) ↦ (J.submatrix id v.succAbove).det) := by
  classical
  by_cases hinj : Function.Injective cols
  · have hcompl : ∃ v : Fin (n + 1), ∀ j, cols j ≠ v := by
      by_contra hall
      push Not at hall
      have hcard := Fintype.card_le_of_surjective cols (fun v ↦ hall v)
      simp only [Fintype.card_fin] at hcard
      omega
    obtain ⟨v, hv⟩ := hcompl
    choose σ hσ using fun j ↦ Fin.exists_succAbove_eq (hv j)
    have hσinj : Function.Injective σ := fun j k h ↦ hinj
      ((hσ j).symm.trans ((congrArg v.succAbove h).trans (hσ k)))
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσinj)
    have hmat : J.submatrix id cols = (J.submatrix id v.succAbove).submatrix id e := by
      ext i j
      exact congrArg (J i) (hσ j).symm
    rw [hmat, Matrix.det_permute']
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
    rw [Matrix.det_zero_of_column_eq hne (fun k ↦ congrArg (J k) hij)]
    exact Ideal.zero_mem _

/-- Euler's radial relation promotes each four-column minor to the normalized five-row ideal. -/
theorem four_minor_mem_normalized_minors (J : Matrix (Fin 5) (Fin 6) R)
    (x : Fin 6 → R) (hx : ∀ i, ∑ u, x u * J i u = if i = 4 then 1 else 0)
    (cols : Fin 4 → Fin 6) :
    (J.submatrix Fin.castSucc cols).det ∈
      Ideal.span (Set.range fun v : Fin 6 ↦ (J.submatrix id v.succAbove).det) := by
  classical
  let M : Matrix (Fin 5) (Fin 5) R := fun i j ↦
    if h : j.val < 4 then J i (cols ⟨j.val, h⟩) else if i = 4 then 1 else 0
  have hdet : M.det = (J.submatrix Fin.castSucc cols).det := by
    rw [Matrix.det_succ_column M 4, Finset.sum_eq_single (4 : Fin 5)]
    · have hsub : M.submatrix (Fin.succAbove 4) (Fin.succAbove 4) =
          J.submatrix Fin.castSucc cols := by
        ext i j
        change M ((Fin.last 4).succAbove i) ((Fin.last 4).succAbove j) = _
        simp only [Fin.succAbove_last, M, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
          Fin.eta, Matrix.submatrix_apply]
      rw [hsub]
      norm_num [M]
    · intro i _ hi
      have hz : M i 4 = 0 := by simp [M, hi]
      rw [hz, mul_zero, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  let col (u : Fin 6) : Fin 5 → R := fun i ↦ J i u
  have hrow : Mᵀ = Matrix.updateRow Mᵀ 4 (∑ u, x u • col u) := by
    ext j i
    by_cases hj : j = 4
    · subst j
      simp only [Matrix.updateRow_apply, Matrix.transpose_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]
      exact (hx i).symm
    · simp [Matrix.updateRow_apply, hj]
  have hsum (s : Finset (Fin 6)) :
      (Matrix.updateRow Mᵀ 4 (∑ u ∈ s, x u • col u)).det =
        ∑ u ∈ s, x u * (Matrix.updateRow Mᵀ 4 (col u)).det := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero 4 (fun i ↦ by simp)
    | @insert u s hu ih =>
      rw [Finset.sum_insert hu, Finset.sum_insert hu, Matrix.det_updateRow_add,
        Matrix.det_updateRow_smul, ih]
  rw [← hdet, ← Matrix.det_transpose M, hrow, hsum Finset.univ]
  apply Ideal.sum_mem
  intro u _
  apply Ideal.mul_mem_left
  let cs : Fin 5 → Fin 6 := fun j ↦ if h : j.val < 4 then cols ⟨j.val, h⟩ else u
  have he : Matrix.updateRow Mᵀ 4 (col u) = (J.submatrix id cs)ᵀ := by
    ext j i
    by_cases hj : j = 4
    · subst j; simp [cs, col]
    · have hjlt : j.val < 4 := by omega
      simp [Matrix.updateRow_apply, Matrix.transpose_apply, hj, M, cs, hjlt]
      change (if h : j.val < 4 then J i (cols ⟨j.val, h⟩) else _) = _
      exact dite_eq_left hjlt
  rw [he, Matrix.det_transpose]
  exact det_submatrix_mem_maximalMinors J cs

end JacobianMinors

section NormalizedCurveEquations

open QcrCurveSmooth

variable {L : Type} [CommRing L] (t : Fin 42 → L) (a : Fin 2) (r : Fin 2)

/-- Four homogeneous incidence equations and the affine normalization equation. -/
def normalizedCurveEquations : Fin 5 → MvPolynomial (Fin 6) L :=
  ![familyPf t (j4EvenRows r 0), familyPf t (j4EvenRows r 1),
    familyPf t (j4EvenRows r 2), familyQ t, projectionForms a - 1]

def normalizedCurveJacobian : Matrix (Fin 5) (Fin 6) (Family.AffineRing t a) :=
  fun i j ↦ Family.quotient t a (pderiv j (normalizedCurveEquations t a r i))

def normalizedCurveMinor (v : Fin 6) : Family.AffineRing t a :=
  ((normalizedCurveJacobian t a r).submatrix id v.succAbove).det

theorem normalizedCurveEquations_zero (i : Fin 5) :
    Family.quotient t a (normalizedCurveEquations t a r i) = 0 := by
  fin_cases i
  · exact Family.quotient_curve t a _ (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩))
  · exact Family.quotient_curve t a _ (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩))
  · exact Family.quotient_curve t a _ (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩))
  · exact Family.quotient_curve t a _
      (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  · change Family.quotient t a (projectionForms a - 1) = 0
    rw [map_sub, Family.quotient_normalization, map_one, sub_self]

theorem normalizedCurveJacobian_euler (i : Fin 5) :
    ∑ u, Family.quotient t a (X u) * normalizedCurveJacobian t a r i u =
      if i = 4 then 1 else 0 := by
  have hsum : ∑ u, Family.quotient t a (X u) * normalizedCurveJacobian t a r i u =
      Family.quotient t a (∑ u, X u * pderiv u (normalizedCurveEquations t a r i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun u _ ↦ (map_mul (Family.quotient t a) _ _).symm
  rw [hsum]
  have hh {d : ℕ} (P : MvPolynomial (Fin 6) L) (hP : P.IsHomogeneous d)
      (hzero : Family.quotient t a P = 0) :
      Family.quotient t a (∑ u, X u * pderiv u P) = 0 := by
    rw [euler_identity P hP, map_mul, hzero, mul_zero]
  fin_cases i
  · exact hh _ (familyPf_homogeneous t _) (normalizedCurveEquations_zero t a r 0)
  · exact hh _ (familyPf_homogeneous t _) (normalizedCurveEquations_zero t a r 1)
  · exact hh _ (familyPf_homogeneous t _) (normalizedCurveEquations_zero t a r 2)
  · exact hh _ (familyQ_homogeneous t) (normalizedCurveEquations_zero t a r 3)
  · have hp : (projectionForms a : MvPolynomial (Fin 6) L).IsHomogeneous 1 := by
      fin_cases a
      · exact ((isHomogeneous_X _ 0).add (isHomogeneous_X _ 2)).add (isHomogeneous_X _ 4)
      · exact ((isHomogeneous_X _ 1).add (isHomogeneous_X _ 3)).add (isHomogeneous_X _ 5)
    change Family.quotient t a (∑ u, X u * pderiv u (projectionForms a - 1)) = 1
    simp only [map_sub, Derivation.map_one_eq_zero, sub_zero]
    rw [euler_identity _ hp, Nat.cast_one, map_one, one_mul, Family.quotient_normalization]

theorem familyJ4Even_mem_normalizedMinors (idx : Fin 6) :
    Family.quotient t a (familyJ4Even t idx) ∈
      Ideal.span (Set.range fun rv : Fin 2 × Fin 6 ↦ normalizedCurveMinor t a rv.1 rv.2) := by
  let row : Fin 2 := ⟨idx.val / 3, Nat.div_lt_of_lt_mul idx.isLt⟩
  let col : Fin 3 := ⟨idx.val % 3, Nat.mod_lt _ (by decide)⟩
  have he : Family.quotient t a (familyJ4Even t idx) =
      ((normalizedCurveJacobian t a row).submatrix Fin.castSucc (j4EvenCols col)).det := by
    change (Family.quotient t a).toRingHom
      (Matrix.of fun i j : Fin 4 ↦ pderiv (j4EvenCols col j) (familyJ4Block t row i)).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change Family.quotient t a (pderiv (j4EvenCols col j) (familyJ4Block t row i)) =
      Family.quotient t a
        (pderiv (j4EvenCols col j) (normalizedCurveEquations t a row (Fin.castSucc i)))
    fin_cases i <;> rfl
  rw [he]
  apply Ideal.span_mono (s := Set.range (normalizedCurveMinor t a row)) ?_
    (four_minor_mem_normalized_minors (normalizedCurveJacobian t a row)
      (fun u ↦ Family.quotient t a (X u)) (normalizedCurveJacobian_euler t a row)
      (j4EvenCols col))
  rintro _ ⟨v, rfl⟩
  exact ⟨(row, v), rfl⟩

/-- The existing six-minor certificate covers the normalized curve by five-minor opens. -/
theorem normalizedCurveMinor_span
    (hs : Ideal.span (Set.range fun idx : Fin 6 ↦
      Family.quotient t a (familyJ4Even t idx)) = ⊤) :
    Ideal.span (Set.range fun rv : Fin 2 × Fin 6 ↦ normalizedCurveMinor t a rv.1 rv.2) = ⊤ := by
  apply top_unique
  rw [← hs]
  apply Ideal.span_le.mpr
  rintro _ ⟨idx, rfl⟩
  exact familyJ4Even_mem_normalizedMinors t a idx

end NormalizedCurveEquations

section CurveTopDegree

variable (K L : Type) [CommRing K] [CommRing L] [Algebra K L]
variable (b : Module.Basis (Fin 2) L (KaehlerDifferential K L))
variable (t : Fin 42 → L) (a : Fin 2)

include b in
/-- The normalized Jacobian opens have no relative four-forms over the coefficient base. -/
theorem normalizedCurveChart_four_subsingleton (r : Fin 2) (v : Fin 6) :
    Subsingleton (deRhamModule K (Localization.Away (normalizedCurveMinor t a r v)) 4) := by
  let A := Family.AffineRing t a
  let B := Localization.Away (normalizedCurveMinor t a r v)
  have : Algebra.FormallyUnramified (MvPolynomial (Fin 6) L) B :=
    Algebra.FormallyUnramified.comp (MvPolynomial (Fin 6) L) A B
  apply deRham_four_subsingleton_of_curve_coordinate K L B b
    (algebraMap (MvPolynomial (Fin 6) L) B (X v))
  apply kaehler_span_singleton_of_jacobian L B 5 (normalizedCurveEquations t a r) v
  · intro i
    change algebraMap A B (Family.quotient t a (normalizedCurveEquations t a r i)) = 0
    rw [normalizedCurveEquations_zero, map_zero]
  · have he : (Matrix.of fun i j : Fin 5 ↦
        algebraMap (MvPolynomial (Fin 6) L) B
          (pderiv (v.succAbove j) (normalizedCurveEquations t a r i))) =
        (algebraMap A B).mapMatrix ((normalizedCurveJacobian t a r).submatrix id v.succAbove) :=
      rfl
    rw [he, ← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit (normalizedCurveMinor t a r v)

include b in
/-- The Jacobian unit-ideal certificate kills four-forms on the full affine chart. -/
theorem curveAffine_four_subsingleton
    (hs : Ideal.span (Set.range fun idx : Fin 6 ↦
      Family.quotient t a (QcrCurveSmooth.familyJ4Even t idx)) = ⊤) :
    Subsingleton (deRhamModule K (Family.AffineRing t a) 4) := by
  let A := Family.AffineRing t a
  let s : Set A := Set.range fun rv : Fin 2 × Fin 6 ↦ normalizedCurveMinor t a rv.1 rv.2
  let f (u : s) := deRhamMapA K A (Localization.Away u.val) 4
  have (u : s) : IsLocalizedModule.Away u.val (f u) :=
    isLocalizedModule_deRhamModule K A (Localization.Away u.val) (Submonoid.powers u.val) 4
  have hz (ω : deRhamModule K A 4) : ω = 0 := by
    apply Module.eq_zero_of_isLocalized_span s (normalizedCurveMinor_span t a hs)
      (fun u ↦ deRhamModule K (Localization.Away u.val) 4) f ω
    intro u
    obtain ⟨⟨r, v⟩, hu⟩ := u.property
    have hsub : Subsingleton (deRhamModule K (Localization.Away u.val) 4) := by
      rw [← hu]
      exact normalizedCurveChart_four_subsingleton K L b t a r v
    exact hsub.elim _ _
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

end CurveTopDegree

section AffineRestriction

open AlgebraicGeometry CategoryTheory

variable {K : Type} [CommRing K] {X : Scheme}
variable (sX : X ⟶ Spec (CommRingCat.of K))

/-- Restriction between affine opens is an étale map of the wrapped section rings. -/
theorem secRes_etale {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) : (secRes sX h).toRingHom.Etale := by
  change (X.presheaf.map (homOfLE h).op).hom.Etale
  have he : (𝟙 X : X ⟶ X).appLE U V h = X.presheaf.map (homOfLE h).op := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact Category.id_comp _
  rw [← he]
  exact Scheme.Hom.etale_appLE (𝟙 X) hU hV h

/-- Vanishing of forms restricts to every affine open, not just distinguished opens. -/
theorem deRhamSec_subsingleton_of_affine_restriction {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) (r : ℕ)
    [Subsingleton (deRhamSec sX U r)] : Subsingleton (deRhamSec sX V r) := by
  let : Algebra (Sec sX U) (Sec sX V) := (secRes sX h).toAlgebra
  have : IsScalarTower K (Sec sX U) (Sec sX V) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ ((secRes sX h).commutes k).symm
  have : Algebra.Etale (Sec sX U) (Sec sX V) :=
    RingHom.etale_algebraMap.mp (secRes_etale sX hU hV h)
  exact (deRhamModuleBaseChange K (Sec sX U) (Sec sX V) r).surjective.subsingleton

end AffineRestriction

section CurveAffineSections

open AlgebraicGeometry CategoryTheory

variable (K L : Type) [CommRing K] [CommRing L] [Algebra K L]
variable (b : Module.Basis (Fin 2) L (KaehlerDifferential K L))
variable (t : Fin 42 → L) (a : Fin 2)

include b in
/-- Four-forms vanish on every affine subopen of either normalized curve chart. -/
theorem curveAffineOpen_four_subsingleton
    (hs : Ideal.span (Set.range fun idx : Fin 6 ↦
      Family.quotient t a (QcrCurveSmooth.familyJ4Even t idx)) = ⊤)
    (W : (Family.curveScheme t).Opens) (hW : IsAffineOpen W) (hle : W ≤ Family.chartOpen t a) :
    Subsingleton (deRhamSec (curveStructure (K := K) t) W 4) := by
  have : Subsingleton (deRhamModule K (Family.AffineRing t a) 4) :=
    curveAffine_four_subsingleton K L b t a hs
  have : Subsingleton (deRhamSec (curveStructure (K := K) t) (Family.chartOpen t a) 4) :=
    (deRhamFormEquiv K (Family.AffineRing t a)
      (chartSecEquiv (K := K) t a) 4).surjective.subsingleton
  exact deRhamSec_subsingleton_of_affine_restriction (curveStructure t)
    (Family.chartOpen_isAffine t a) hW hle 4

end CurveAffineSections

section ReducedClosedLifts

open AlgebraicGeometry CategoryTheory

/-- A single nonzero integer protects the differential bound on both curve charts. -/
def curveSmoothBadInteger : ℤ := exists_smooth_good_integer.choose

theorem curveSmoothBadInteger_ne_zero : curveSmoothBadInteger ≠ 0 :=
  exists_smooth_good_integer.choose_spec.1

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]
variable (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger)

include hgood in
/-- The characteristic-p curve has no four-forms on any affine open in either chart. -/
theorem curveAffineOpenModP_four_subsingleton (a : Fin 2)
    (W : (Family.curveScheme (parametersModP p)).Opens)
    (hW : IsAffineOpen W) (hle : W ≤ Family.chartOpen (parametersModP p) a) :
    Subsingleton (deRhamSec (curveToKModP p) W 4) :=
  curveAffineOpen_four_subsingleton (GenericFieldModP p) (PfaffianFieldModP p)
    (pfaffianKaehlerBasisModP p) (parametersModP p) a
    (exists_smooth_good_integer.choose_spec.2 p hgood a) W hW hle

variable (h6 : (6 : ZMod p) ≠ 0)

/-- The actual two-open representative has closed splittings at every smooth good prime. -/
def closedTwoOpenRepresentativeModP (a : Fin 33) :
    ClosedTwoOpenLift (curveToKModP p)
      (Family.chartOpen (parametersModP p) 0) (Family.chartOpen (parametersModP p) 1)
      (curveJacobianCoverModP p h6).open_ 3 (closedPullbackGammaModP p h6 a).val := by
  have : Subsingleton (deRhamSec (curveToKModP p)
      (Family.chartOpen (parametersModP p) 0 ⊓ Family.chartOpen (parametersModP p) 1) 4) :=
    curveAffineOpenModP_four_subsingleton p hgood 0 _
      ((Family.chartOpen_isAffine (parametersModP p) 0).inf
        (Family.chartOpen_isAffine (parametersModP p) 1)) inf_le_left
  apply (twoOpenRepresentativeModP p h6 a).closedOfTopDegree
  · intro α
    have he : opensInter (fun i ↦ (curveJacobianCoverModP p h6).open_ i ⊓
        Family.chartOpen (parametersModP p) 0) α =
        (curveJacobianCoverModP p h6).open_ (α 0) ⊓ Family.chartOpen (parametersModP p) 0 := by
      apply le_antisymm (iInf_le _ 0)
      apply le_iInf
      intro k
      have hk : k = 0 := Fin.eq_zero k
      rw [hk]
    rw [he]
    exact
      curveAffineOpenModP_four_subsingleton p hgood 0 _
        (((curveJacobianCoverModP p h6).isAffine (α 0)).inf
          (Family.chartOpen_isAffine (parametersModP p) 0)) inf_le_right
  · intro α
    have he : opensInter (fun i ↦ (curveJacobianCoverModP p h6).open_ i ⊓
        Family.chartOpen (parametersModP p) 1) α =
        (curveJacobianCoverModP p h6).open_ (α 0) ⊓ Family.chartOpen (parametersModP p) 1 := by
      apply le_antisymm (iInf_le _ 0)
      apply le_iInf
      intro k
      have hk : k = 0 := Fin.eq_zero k
      rw [hk]
    rw [he]
    exact
      curveAffineOpenModP_four_subsingleton p hgood 1 _
        (((curveJacobianCoverModP p h6).isAffine (α 0)).inf
          (Family.chartOpen_isAffine (parametersModP p) 1)) inf_le_right

theorem closedTwoOpenRepresentativeModP_toTwoOpenLift (a : Fin 33) :
    (closedTwoOpenRepresentativeModP p hgood h6 a).toTwoOpenLift =
      twoOpenRepresentativeModP p h6 a := rfl

include hgood in
/-- The same integer protects the Jacobian certificate after Frobenius base change. -/
theorem twistedCurveJacobian_span (a : Fin 2) :
    Ideal.span (Set.range fun idx : Fin 6 ↦ Family.quotient (parametersFrobModP p) a
      (QcrCurveSmooth.familyJ4Even (parametersFrobModP p) idx)) = ⊤ := by
  let f := FrobTwist.includeLeft (GenericFieldModP p) p (PfaffianFieldModP p)
  have hs := congrArg (Ideal.map (Family.affineMap (parametersModP p) f a))
    (exists_smooth_good_integer.choose_spec.2 p hgood a)
  rw [Ideal.map_span, ← Set.range_comp, Ideal.map_top] at hs
  change Ideal.span (Set.range fun idx : Fin 6 ↦
    Family.quotient (fun j ↦ f (parametersModP p j)) a
      (QcrCurveSmooth.familyJ4Even (fun j ↦ f (parametersModP p j)) idx)) = ⊤
  simpa only [Function.comp_def, Family.affineMap_quotient, QcrCurveSmooth.map_familyJ4Even]
    using hs

include hgood in
/-- Four-forms also vanish on every affine subopen of each twisted curve chart. -/
theorem twistedCurveAffineOpenModP_four_subsingleton (a : Fin 2)
    (W : (Family.curveScheme (parametersFrobModP p)).Opens)
    (hW : IsAffineOpen W) (hle : W ≤ Family.chartOpen (parametersFrobModP p) a) :
    Subsingleton (deRhamSec (curveToKFrobModP p) W 4) :=
  curveAffineOpen_four_subsingleton (GenericFieldModP p)
    (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p))
    (pfaffianTwistedKaehlerBasisModP p) (parametersFrobModP p) a
    (twistedCurveJacobian_span p hgood a) W hW hle

/-- The Frobenius base change of the chosen overlap representative is closed. -/
theorem closedTwoOpenRepresentativeModP_twisted_closed (a : Fin 33) :
    deRhamDiff (GenericFieldModP p)
      (Sec (curveToKFrobModP p)
        (Family.chartOpen (parametersFrobModP p) 0 ⊓ Family.chartOpen (parametersFrobModP p) 1)) 3
      (frobeniusOverlapFormMap p 3 (closedTwoOpenRepresentativeModP p hgood h6 a).θ₀inf) = 0 :=
  (twistedCurveAffineOpenModP_four_subsingleton p hgood 0 _
    ((Family.chartOpen_isAffine (parametersFrobModP p) 0).inf
      (Family.chartOpen_isAffine (parametersFrobModP p) 1)) inf_le_left).elim _ _

end ReducedClosedLifts

section ClosedLiftTraces

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]
variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
variable (h6 : (6 : ZMod p) ≠ 0) (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger)

/-- Every overlap lift of the corrected cocycle computes the geometric trace. -/
theorem geometricTraceModP_eq_residue_of_lift (a : Fin 33)
    (lift : TwoOpenLift (curveToKModP p)
      (Family.chartOpen (parametersModP p) 0) (Family.chartOpen (parametersModP p) 1)
      (curveJacobianCoverModP p h6).open_ 3 (closedPullbackGammaModP p h6 a).val) :
    geometricTraceModP p h6 hres a = overlapResidueModP p lift.θ₀inf := by
  let tr := curveTrace (curveToKModP p) (Family.chartOpen_isAffine (parametersModP p) 0)
    (Family.chartOpen_isAffine (parametersModP p) 1) (curveJacobianCoverModP p h6) 2
    (ordinaryTwoOpenResidueModP p hres)
  exact (congrArg tr (closedPullbackGammaModP_toH_cech p h6 a).symm).trans
    ((ordinaryTwoOpenResidueModP p hres).mapH_mkH
      (Family.chartOpen_isAffine (parametersModP p) 0)
      (Family.chartOpen_isAffine (parametersModP p) 1) (curveJacobianCoverModP p h6)
      (closedPullbackGammaModP p h6 a).val (closedPullbackGammaModP p h6 a).cech_closed lift)

/-- The geometric trace is the residue of the now-closed overlap form. -/
theorem geometricTraceModP_eq_closedOverlapResidue
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger) (a : Fin 33) :
    geometricTraceModP p h6 hres a =
      overlapResidueModP p (closedTwoOpenRepresentativeModP p hgood h6 a).θ₀inf :=
  geometricTraceModP_eq_residue_of_lift p h6 hres a
    (closedTwoOpenRepresentativeModP p hgood h6 a).toTwoOpenLift

/-- The Frobenius base change of the closed overlap has the base-changed geometric residue. -/
theorem geometricTraceModP_closed_frobenius_residue
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger) (a : Fin 33) :
    twistedOverlapResidueModP p
      (frobeniusOverlapFormMap p 3 (closedTwoOpenRepresentativeModP p hgood h6 a).θ₀inf) =
      frobeniusFormMap (GenericFieldModP p) p (PfaffianFieldModP p) 2
        (geometricTraceModP p h6 hres a) :=
  (twistedOverlapResidueModP_baseChange p
    (closedTwoOpenRepresentativeModP p hgood h6 a).θ₀inf).trans
      (congrArg (frobeniusFormMap (GenericFieldModP p) p (PfaffianFieldModP p) 2)
        (geometricTraceModP_eq_closedOverlapResidue p h6 hres hgood a).symm)

end ClosedLiftTraces

section FrobeniusLocalizations

variable (R : Type) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {P A B : Type} [CommRing P] [CommRing A] [CommRing B]
variable [Algebra R P] [Algebra R A] [Algebra R B]

/-- Passing from an integral coordinate chart to any localization preserves its
relative Frobenius square, including localization to the generic fiber. -/
theorem hasEtaleFrobSquare_localization (φ : P →ₐ[R] A)
    [HasEtaleFrobSquare R p φ] (S : Submonoid A)
    [Algebra A B] [IsScalarTower R A B] [IsLocalization S B] :
    HasEtaleFrobSquare R p ((IsScalarTower.toAlgHom R A B).comp φ) := by
  let f := IsScalarTower.toAlgHom R A B
  let ψ := f.comp φ
  let e := etaleFrobeniusEquiv R p φ
  let g : A →+* EtaleFrobTensor R p ψ :=
    (EtaleFrobTensor.map R p φ f).comp e.symm.toRingHom
  have hg (x : A) : etaleFrobeniusMap R p ψ (g x) = f x := by
    change etaleFrobeniusMap R p (f.comp φ)
      (EtaleFrobTensor.map R p φ f (e.symm x)) = f x
    rw [etaleFrobeniusMap_natural]
    exact congrArg f (e.apply_symm_apply x)
  have hgb (b : P) : g (φ b) = EtaleFrobTensor.includeRight R p ψ b := by
    have he : e.symm (φ b) = EtaleFrobTensor.includeRight R p φ b := by
      apply e.injective
      rw [e.apply_symm_apply]
      change φ b = FrobTwist.relFrob R p A 1 * φ b
      rw [map_one, one_mul]
    change EtaleFrobTensor.map R p φ f (e.symm (φ b)) = _
    rw [he, EtaleFrobTensor.map_includeRight]
  have hu (s : S) : IsUnit (g s) := by
    apply (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
    rw [← etaleFrobeniusSource_map R p ψ, hg]
    exact (IsLocalization.map_units B s).map (etaleFrobeniusSource R p ψ)
  let s : B →+* EtaleFrobTensor R p ψ := IsLocalization.lift hu
  have hsg (x : A) : s (f x) = g x := IsLocalization.lift_eq hu x
  have hs : (etaleFrobeniusMap R p ψ).comp s = RingHom.id B := by
    apply IsLocalization.ringHom_ext S
    apply RingHom.ext
    intro x
    exact (congrArg (etaleFrobeniusMap R p ψ) (hsg x)).trans (hg x)
  exact hasEtaleFrobSquare_of_section R p ψ s (fun x ↦ RingHom.congr_fun hs x)
    (fun b ↦ (hsg (φ b)).trans (hgb b))

/-- Relative Frobenius squares compose along their coordinate maps. -/
theorem hasEtaleFrobSquare_comp (φ : P →ₐ[R] A) (ψ : A →ₐ[R] B)
    [HasEtaleFrobSquare R p φ] [HasEtaleFrobSquare R p ψ] :
    HasEtaleFrobSquare R p (ψ.comp φ) := by
  let e := etaleFrobeniusEquiv R p φ
  let g : A →+* EtaleFrobTensor R p (ψ.comp φ) :=
    (EtaleFrobTensor.map R p φ ψ).comp e.symm.toRingHom
  have hg (x : A) :
      etaleFrobeniusMap R p (ψ.comp φ) (g x) = ψ x := by
    change etaleFrobeniusMap R p (ψ.comp φ)
      (EtaleFrobTensor.map R p φ ψ (e.symm x)) = ψ x
    rw [etaleFrobeniusMap_natural]
    exact congrArg ψ (e.apply_symm_apply x)
  have hleft (c : FrobTwist R p A) :
      EtaleFrobTensor.includeLeft R p (ψ.comp φ) (FrobTwist.map ψ c) =
        g (FrobTwist.relFrob R p A c) := by
    have he : e.symm (FrobTwist.relFrob R p A c) =
        EtaleFrobTensor.includeLeft R p φ c := by
      apply e.injective
      rw [e.apply_symm_apply]
      change _ = FrobTwist.relFrob R p A c * φ 1
      rw [map_one, mul_one]
    change _ = EtaleFrobTensor.map R p φ ψ (e.symm _)
    rw [he]
    simp only [EtaleFrobTensor.includeLeft_apply, EtaleFrobTensor.map_tmul]
  let l := EtaleFrobTensor.lift R p ψ
    (EtaleFrobTensor.includeLeft R p (ψ.comp φ)) g hleft
  have hl (x : EtaleFrobTensor R p ψ) :
      etaleFrobeniusMap R p (ψ.comp φ) (l x) = etaleFrobeniusMap R p ψ x := by
    induction x using EtaleFrobTensor.induction_on with
    | pure c a =>
      change etaleFrobeniusMap R p (ψ.comp φ)
        (EtaleFrobTensor.lift R p ψ _ g hleft (EtaleFrobTensor.tmul R p ψ c a)) = _
      rw [EtaleFrobTensor.lift_tmul, map_mul, hg, etaleFrobeniusMap_tmul]
      congr 1
      change FrobTwist.relFrob R p B c * (ψ.comp φ) 1 = _
      rw [map_one, mul_one]
    | add x y hx hy => simp only [map_add, hx, hy]
  let eψ := etaleFrobeniusEquiv R p ψ
  let s := l.comp eψ.symm.toRingHom
  apply hasEtaleFrobSquare_of_section R p (ψ.comp φ) s
  · intro b
    exact (hl (eψ.symm b)).trans (eψ.apply_symm_apply b)
  · intro c
    have heψ : eψ.symm (ψ (φ c)) = EtaleFrobTensor.includeRight R p ψ (φ c) := by
      apply eψ.injective
      rw [eψ.apply_symm_apply]
      change ψ (φ c) = FrobTwist.relFrob R p B 1 * ψ (φ c)
      rw [map_one, one_mul]
    have he : e.symm (φ c) = EtaleFrobTensor.includeRight R p φ c := by
      apply e.injective
      rw [e.apply_symm_apply]
      change φ c = FrobTwist.relFrob R p A 1 * φ c
      rw [map_one, one_mul]
    change l (eψ.symm (ψ (φ c))) = _
    rw [heψ]
    change EtaleFrobTensor.lift R p ψ _ g hleft (EtaleFrobTensor.tmul R p ψ 1 (φ c)) = _
    rw [EtaleFrobTensor.lift_tmul, map_one, one_mul]
    change EtaleFrobTensor.map R p φ ψ (e.symm (φ c)) = _
    rw [he, EtaleFrobTensor.map_includeRight]

end FrobeniusLocalizations

section EtaleFields
variable {F E : Type} [CommRing F] [Field E] [Algebra F E]
/-- An étale field algebra is standard étale without a perfectness hypothesis. -/
theorem isStandardEtale_of_etale_field [Algebra.Etale F E] : Algebra.IsStandardEtale F E := by
  obtain ⟨f, hf, h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := F) (⊥ : Ideal E)
  have := h
  let e := IsLocalization.atUnit E (Localization.Away f) f (isUnit_iff_ne_zero.mpr hf)
  exact Algebra.IsStandardEtale.of_equiv (e.symm.restrictScalars F)
end EtaleFields

section EtaleFractionFields

variable (R : Type) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {P A E : Type} [CommRing P] [CommRing A] [IsDomain A] [Field E]
variable [Algebra R P] [Algebra R A] [Algebra R E] [Algebra P A] [Algebra A E]
variable [IsScalarTower R P A] [IsScalarTower R A E] [IsFractionRing A E]
/-- The fraction field of an étale domain retains its relative Frobenius square. -/
theorem hasEtaleFrobSquare_fraction_of_etale [Algebra.Etale P A] :
    HasEtaleFrobSquare R p
      ((IsScalarTower.toAlgHom R A E).comp (IsScalarTower.toAlgHom R P A)) := by
  obtain ⟨f, hf, h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := P) (⊥ : Ideal A)
  have : Algebra.IsStandardEtale P (Localization.Away f) := h
  have hu : IsUnit (algebraMap A E f) :=
    isUnit_iff_ne_zero.mpr (by
      simpa only [map_zero] using (IsFractionRing.injective A E).ne (show f ≠ 0 from hf))
  let l : Localization.Away f →ₐ[A] E :=
    { __ := IsLocalization.Away.lift f hu
      commutes' := IsLocalization.Away.lift_eq f hu }
  let : Algebra (Localization.Away f) E := l.toRingHom.toAlgebra
  have : IsScalarTower A (Localization.Away f) E :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (l.commutes a).symm
  have : IsScalarTower R (Localization.Away f) E :=
    IsScalarTower.to₁₃₄ R A (Localization.Away f) E
  have : IsFractionRing (Localization.Away f) E :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers f) _ _
  have : HasEtaleFrobSquare R p (IsScalarTower.toAlgHom R P (Localization.Away f)) :=
    hasEtaleFrobSquare_standardEtale R p _ (by
      change @Algebra.IsStandardEtale P (Localization.Away f) _ _
        (algebraMap P (Localization.Away f)).toAlgebra
      rw [toAlgebra_algebraMap]
      exact h)
  have hsq := hasEtaleFrobSquare_localization R p
    (IsScalarTower.toAlgHom R P (Localization.Away f))
    (nonZeroDivisors (Localization.Away f)) (B := E)
  convert hsq using 1
  ext a
  exact (IsScalarTower.algebraMap_apply A (Localization.Away f) E
    (algebraMap P A a))

end EtaleFractionFields

section CoefficientFractionFields

section Equiv
variable (R : Type) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
theorem hasEtaleFrobSquare_equiv (e : A ≃ₐ[R] B) : HasEtaleFrobSquare R p e.toAlgHom := by
  let s : B →+* EtaleFrobTensor R p e.toAlgHom :=
    (EtaleFrobTensor.includeRight R p e.toAlgHom).comp e.symm.toRingEquiv.toRingHom
  apply hasEtaleFrobSquare_of_section R p e.toAlgHom s
  · intro b
    change FrobTwist.relFrob R p B 1 * e (e.symm b) = b
    rw [map_one, one_mul, e.apply_symm_apply]
  · intro a
    change EtaleFrobTensor.includeRight R p e.toAlgHom (e.symm (e a)) = _
    rw [e.symm_apply_apply]
end Equiv

variable (R K A E : Type) [CommRing R] [IsDomain R] [Field K] [CommRing A] [IsDomain A]
  [Field E] [Algebra R K] [IsFractionRing R K] [Algebra R A] [Algebra R E]
  [Algebra K E] [Algebra A E] [IsScalarTower R K E] [IsScalarTower R A E]
  [IsFractionRing A E]
variable (n : ℕ) [Algebra (MvPolynomial (Fin n) R) A]
  [IsScalarTower R (MvPolynomial (Fin n) R) A]
  [Algebra.Etale (MvPolynomial (Fin n) R) A]
variable (p : ℕ) [Fact p.Prime] [CharP K p]
include R A in
/-- An étale integral coordinate presentation gives a Cartier chart after passing
both its coefficient domain and its total space to their fraction fields. -/
theorem frobeniusSquare_of_etale_fraction_baseChange :
    HasEtaleFrobSquare K p
      (MvPolynomial.aeval (R := K) fun j : Fin n ↦
        algebraMap A E (algebraMap (MvPolynomial (Fin n) R) A (MvPolynomial.X j))) := by
  let P := MvPolynomial (Fin n) R
  let Q := K ⊗[R] P
  let : Algebra P Q := Algebra.TensorProduct.rightAlgebra
  let D := Q ⊗[P] A
  let : Algebra A D := Algebra.TensorProduct.rightAlgebra
  let : Algebra P E := ((algebraMap A E).comp (algebraMap P A)).toAlgebra
  have : IsScalarTower P A E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R P E := IsScalarTower.to₁₂₄ R P A E
  let f : Q →ₐ[R] E := Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom R K E) (IsScalarTower.toAlgHom R P E)
    (fun _ _ ↦ Commute.all _ _)
  have hf (x : K) (y : P) :
      f (x ⊗ₜ[R] y) = algebraMap K E x * algebraMap P E y := rfl
  let : Algebra Q E := f.toRingHom.toAlgebra
  have : IsScalarTower P Q E := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap P E x = f (1 ⊗ₜ[R] x)
    simpa only [map_one, one_mul] using (hf 1 x).symm
  have : IsScalarTower K Q E := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap K E x = f (x ⊗ₜ[R] 1)
    simpa only [map_one, mul_one] using (hf x 1).symm
  let g : D →ₐ[P] E := Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom P Q E) (IsScalarTower.toAlgHom P A E)
    (fun _ _ ↦ Commute.all _ _)
  have hg (x : Q) (y : A) :
      g (x ⊗ₜ[P] y) = algebraMap Q E x * algebraMap A E y := rfl
  let : Algebra D E := g.toRingHom.toAlgebra
  have : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq
    (R := A) (S := D) (A := E) fun x ↦ by
    change algebraMap A E x = g (1 ⊗ₜ[P] x)
    simpa only [map_one, one_mul] using (hg 1 x).symm
  have : IsScalarTower Q D E := IsScalarTower.of_algebraMap_eq
    (R := Q) (S := D) (A := E) fun x ↦ by
    change algebraMap Q E x = g (x ⊗ₜ[P] 1)
    simpa only [map_one, mul_one] using (hg x 1).symm
  let : Algebra K D := Algebra.TensorProduct.leftAlgebra
  have : IsScalarTower K Q D := inferInstance
  have : IsScalarTower K D E := IsScalarTower.to₁₃₄ K Q D E
  let S := Algebra.algebraMapSubmonoid P (nonZeroDivisors R)
  have : IsLocalization S Q := inferInstance
  have : IsLocalization (Algebra.algebraMapSubmonoid A S) D := inferInstance
  have : IsFractionRing D E :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Algebra.algebraMapSubmonoid A S) D E
  have : IsDomain D := by
    apply IsLocalization.isDomain_of_le_nonZeroDivisors D
      (M := Algebra.algebraMapSubmonoid A S)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz, rfl⟩ := hy
    apply mem_nonZeroDivisors_of_ne_zero
    intro he
    have hz0 : algebraMap R E z = 0 := by
      rw [IsScalarTower.algebraMap_apply R A E,
        IsScalarTower.algebraMap_apply R P A]
      rw [he, map_zero]
    have hzK : algebraMap R K z = 0 := (algebraMap K E).injective (by
      simpa only [← IsScalarTower.algebraMap_apply R K E, map_zero] using hz0)
    exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hz) hzK
  have : Algebra.Etale Q D := inferInstance
  have hsq := hasEtaleFrobSquare_fraction_of_etale K p (P := Q) (A := D) (E := E)
  let e : Q ≃ₐ[K] MvPolynomial (Fin n) K := MvPolynomial.algebraTensorAlgEquiv R K
  have : HasEtaleFrobSquare K p e.symm.toAlgHom := hasEtaleFrobSquare_equiv K p e.symm
  let φ := (IsScalarTower.toAlgHom K D E).comp (IsScalarTower.toAlgHom K Q D)
  have : HasEtaleFrobSquare K p φ := hsq
  have he : φ.comp e.symm.toAlgHom = MvPolynomial.aeval (R := K)
      (fun j : Fin n ↦ algebraMap A E (algebraMap P A (MvPolynomial.X j))) := by
    ext j
    change g (e.symm (MvPolynomial.X j) ⊗ₜ[P] (1 : A)) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_symm_X, hg, map_one, mul_one]
    change f (1 ⊗ₜ[R] MvPolynomial.X j) = _
    rw [hf, map_one, one_mul, MvPolynomial.aeval_X]
    rfl
  rw [← he]
  exact hasEtaleFrobSquare_comp K p e.symm.toAlgHom φ

include R A in
theorem exists_frobeniusSquare_of_etale_fraction_baseChange :
    ∃ φ : MvPolynomial (Fin n) K →ₐ[K] E, HasEtaleFrobSquare K p φ :=
  ⟨_, frobeniusSquare_of_etale_fraction_baseChange R K A E n p⟩

end CoefficientFractionFields

/-- The two free Pfaffian parameters, viewed as relative polynomial coordinates. -/
def pfaffianFrobeniusCoordinatesModP (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)] :
    MvPolynomial (Fin 2) (GenericFieldModP p) →ₐ[GenericFieldModP p] PfaffianFieldModP p :=
  MvPolynomial.aeval fun j ↦ parametersModP p (Fin.natAdd 40 j)

/-- The actual free-parameter map has a relative Frobenius square at every prime
where the integral Jacobian remains nonzero. -/
instance pfaffianFrobeniusSquareModP (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)] :
    HasEtaleFrobSquare (GenericFieldModP p) p (pfaffianFrobeniusCoordinatesModP p) := by
  have hj := jacDet40_mod_ne_zero p (Fact.out : ¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)
  let f : SpreadU (ZMod p) →+* PfaffianFieldModP p :=
    IsLocalization.Away.lift (jacDet40 (ZMod p))
      (g := algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p))
      (isUnit_iff_ne_zero.mpr (by
        simpa only [map_zero] using
          (IsFractionRing.injective (MvPolynomial (Fin 42) (ZMod p))
            (PfaffianFieldModP p)).ne hj))
  have hf (P : MvPolynomial (Fin 42) (ZMod p)) :
      f (algebraMap _ (SpreadU (ZMod p)) P) =
        algebraMap _ (PfaffianFieldModP p) P := IsLocalization.Away.lift_eq _ _ P
  let : Algebra (SpreadU (ZMod p)) (PfaffianFieldModP p) := f.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin 42) (ZMod p)) (SpreadU (ZMod p))
      (PfaffianFieldModP p) :=
    IsScalarTower.of_algebraMap_eq fun P ↦ (hf P).symm
  have : IsScalarTower (MvPolynomial (Fin 40) (ZMod p)) (SpreadU (ZMod p))
      (PfaffianFieldModP p) := IsScalarTower.of_algebraMap_eq fun P ↦ by
    change algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)
      (PhiAlgHom (ZMod p) P) =
        f (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (SpreadU (ZMod p))
          (PhiAlgHom (ZMod p) P))
    exact (hf _).symm
  have : IsFractionRing (SpreadU (ZMod p)) (PfaffianFieldModP p) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers (jacDet40 (ZMod p))) _ _
  have : IsDomain (SpreadU (ZMod p)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (M := Submonoid.powers (jacDet40 (ZMod p)))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hj))
  have hs := frobeniusSquare_of_etale_fraction_baseChange
    (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p) (SpreadU (ZMod p))
    (PfaffianFieldModP p) 2 p
  convert hs using 1
  ext j
  rw [MvPolynomial.aeval_X]
  change _ = f (spreadFreeParameterMap (ZMod p) (MvPolynomial.X j))
  rw [spreadFreeParameterMap, MvPolynomial.aeval_X,
    pfaffianFrobeniusCoordinatesModP, MvPolynomial.aeval_X]
  exact (hf _).symm

theorem exists_pfaffianFrobeniusChartModP (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)] :
    ∃ φ : MvPolynomial (Fin 2) (GenericFieldModP p) →ₐ[GenericFieldModP p]
      PfaffianFieldModP p, HasEtaleFrobSquare (GenericFieldModP p) p φ :=
  ⟨pfaffianFrobeniusCoordinatesModP p, inferInstance⟩

/-- A verified Cartier chart on the actual reduced Pfaffian function field. -/
def pfaffianFrobeniusChartModP (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)] :
    CartierFrobChart (R := GenericFieldModP p) p (PfaffianFieldModP p) where
  dimension := 2
  coordinates := pfaffianFrobeniusCoordinatesModP p
  square := inferInstance

/-- The Cartier coordinate basis is the already fixed Pfaffian differential basis. -/
theorem pfaffianEtaleKaehlerBasisModP_eq (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)] :
    etaleKaehlerBasis (GenericFieldModP p) p 2 (pfaffianFrobeniusCoordinatesModP p) =
      pfaffianKaehlerBasisModP p := by
  apply DFunLike.ext
  intro j
  rw [etaleKaehlerBasis_apply, pfaffianFrobeniusCoordinatesModP, MvPolynomial.aeval_X,
    pfaffianKaehlerBasisModP_apply]
  rfl

section SchemeBaseChange

open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {K K' : Type} [CommRing K] [CommRing K']
variable {X X' : Scheme.{0}}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sX' : X' ⟶ Spec (CommRingCat.of K')}
variable {g : X' ⟶ X}

/-- Ring map on sections induced by a morphism of schemes. -/
def secBaseChange (sX : X ⟶ Spec (CommRingCat.of K)) (sX' : X' ⟶ Spec (CommRingCat.of K'))
    {g : X' ⟶ X} {U : X.Opens} {V : X'.Opens} (h : V ≤ g ⁻¹ᵁ U) :
    Sec sX U →+* Sec sX' V :=
  (g.appLE U V h).hom

theorem secBaseChange_algebraMap (ψ : K →+* K')
    (hg : g ≫ sX = sX' ≫ Spec.map (CommRingCat.ofHom ψ))
    {U : X.Opens} {V : X'.Opens} (h : V ≤ g ⁻¹ᵁ U) (k : K) :
    secBaseChange sX sX' h (algebraMap K (Sec sX U) k) =
      algebraMap K' (Sec sX' V) (ψ k) := by
  have happ : sX.appLE ⊤ U (le_preimage_top sX U) ≫ g.appLE U V h =
      (Spec.map (CommRingCat.ofHom ψ)).appTop ≫ sX'.appLE ⊤ V (le_preimage_top sX' V) := by
    rw [Scheme.Hom.appLE_comp_appLE]
    have h1 : (g ≫ sX).appLE ⊤ V (le_preimage_top (g ≫ sX) V) =
        (g ≫ sX).appTop ≫ X'.presheaf.map (homOfLE le_top).op := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    have h2 : (sX' ≫ Spec.map (CommRingCat.ofHom ψ)).appLE ⊤ V
        (le_preimage_top (sX' ≫ Spec.map (CommRingCat.ofHom ψ)) V) =
        (sX' ≫ Spec.map (CommRingCat.ofHom ψ)).appTop ≫ X'.presheaf.map (homOfLE le_top).op := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rw [h1, hg, ← h2]
    exact (Scheme.Hom.appLE_comp_appLE (f := sX') (g := Spec.map (CommRingCat.ofHom ψ))
      (U := ⊤) (V := ⊤) (W := V) (le_preimage_top _ _) (le_preimage_top _ _)).symm
  have h1 : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appLE ⊤ U (le_preimage_top sX U) ≫
      g.appLE U V h =
      CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (CommRingCat.of K')).inv ≫
        sX'.appLE ⊤ V (le_preimage_top sX' V) := by
    rw [happ, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ)).symm
  exact congrArg (fun φ : CommRingCat.of K ⟶ Γ(X', V) ↦ φ.hom k) h1

theorem secRes_comp_secBaseChange {U₁ U₂ : X.Opens} {V₁ V₂ : X'.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (h₁ : V₁ ≤ g ⁻¹ᵁ U₁) (h₂ : V₂ ≤ g ⁻¹ᵁ U₂) :
    (secRes sX' hV).toRingHom.comp (secBaseChange sX sX' h₂) =
      (secBaseChange sX sX' h₁).comp (secRes sX hU).toRingHom := by
  ext x
  change (g.appLE U₂ V₂ h₂ ≫ X'.presheaf.map (homOfLE hV).op).hom x =
    (X.presheaf.map (homOfLE hU).op ≫ g.appLE U₁ V₁ h₁).hom x
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

/-- Semilinear base change on differential forms of sections. -/
def deRhamSecBaseChange (ψ : K →+* K')
    (hg : g ≫ sX = sX' ≫ Spec.map (CommRingCat.ofHom ψ))
    {U : X.Opens} {V : X'.Opens} (h : V ≤ g ⁻¹ᵁ U) (r : ℕ) :
    deRhamSec sX U r →ₛₗ[ψ] deRhamSec sX' V r :=
  QcrCartierLift.deRhamBaseChange ψ (secBaseChange sX sX' h)
    (secBaseChange_algebraMap ψ hg h) r

theorem deRhamSecRes_baseChange (ψ : K →+* K')
    (hg : g ≫ sX = sX' ≫ Spec.map (CommRingCat.ofHom ψ))
    {U₁ U₂ : X.Opens} {V₁ V₂ : X'.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (h₁ : V₁ ≤ g ⁻¹ᵁ U₁) (h₂ : V₂ ≤ g ⁻¹ᵁ U₂)
    (r : ℕ) (ω : deRhamSec sX U₂ r) :
    deRhamSecRes sX' hV r (deRhamSecBaseChange ψ hg h₂ r ω) =
      deRhamSecBaseChange ψ hg h₁ r (deRhamSecRes sX hU r ω) :=
  (QcrCartierLift.deRhamBaseChange_comp_deRhamMap ψ
    (secBaseChange sX sX' h₂) (secBaseChange_algebraMap ψ hg h₂)
    (secBaseChange sX sX' h₁) (secBaseChange_algebraMap ψ hg h₁)
    (secRes sX hU) (secRes sX' hV)
    (fun x ↦ (RingHom.congr_fun (secRes_comp_secBaseChange hU hV h₁ h₂) x).symm) r ω).symm

private lemma opensInter_preimage_le_bc {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens}
    (hVW : ∀ i, V i ≤ g ⁻¹ᵁ W i) {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter V α ≤ g ⁻¹ᵁ opensInter W α := by
  intro x hx
  exact (mem_opensInter W α (g.base x)).mpr fun k ↦ hVW (α k) ((opensInter_le V α k) hx)

/-- Semilinear base change on Čech cochains. -/
def cechBaseChange (ψ : K →+* K')
    (hg : g ≫ sX = sX' ≫ Spec.map (CommRingCat.ofHom ψ))
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens}
    (hVW : ∀ i, V i ≤ g ⁻¹ᵁ W i) (r q : ℕ) :
    cechObj sX W r q →ₛₗ[ψ] cechObj sX' V r q where
  toFun c α := deRhamSecBaseChange ψ hg (opensInter_preimage_le_bc hVW α) r (c α)
  map_add' c d := by funext α; exact (deRhamSecBaseChange ψ hg _ r).map_add (c α) (d α)
  map_smul' k c := by funext α; exact (deRhamSecBaseChange ψ hg _ r).map_smulₛₗ k (c α)

theorem cechDiff_cechBaseChange (ψ : K →+* K')
    (hg : g ≫ sX = sX' ≫ Spec.map (CommRingCat.ofHom ψ))
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens}
    (hVW : ∀ i, V i ≤ g ⁻¹ᵁ W i) (r q : ℕ) (c : cechObj sX W r q) :
    cechDiff sX' V r q (cechBaseChange ψ hg hVW r q c) =
      cechBaseChange ψ hg hVW r (q + 1) (cechDiff sX W r q c) := by
  funext α
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX' (opensInter_le_face V α k) r
        (deRhamSecBaseChange ψ hg (opensInter_preimage_le_bc hVW (α ∘ k.succAbove)) r
          (c (α ∘ k.succAbove))) =
    deRhamSecBaseChange ψ hg (opensInter_preimage_le_bc hVW α) r
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face W α k) r (c (α ∘ k.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul, deRhamSecRes_baseChange ψ hg]

theorem cechRes_cechBaseChange (ψ : K →+* K')
    (hg : g ≫ sX = sX' ≫ Spec.map (CommRingCat.ofHom ψ))
    {m : ℕ} {V₁ V₂ : Fin m → X'.Opens} {W₁ W₂ : Fin m → X.Opens}
    (hV : ∀ i, V₁ i ≤ V₂ i) (hW : ∀ i, W₁ i ≤ W₂ i)
    (h₁ : ∀ i, V₁ i ≤ g ⁻¹ᵁ W₁ i) (h₂ : ∀ i, V₂ i ≤ g ⁻¹ᵁ W₂ i)
    (r q : ℕ) (c : cechObj sX W₂ r q) :
    cechRes sX' hV r q (cechBaseChange ψ hg h₂ r q c) =
      cechBaseChange ψ hg h₁ r q (cechRes sX hW r q c) := by
  funext α
  exact deRhamSecRes_baseChange ψ hg _ _ _ _ r (c α)

theorem cechBaseChange_cechAug (ψ : K →+* K')
    (hg : g ≫ sX = sX' ≫ Spec.map (CommRingCat.ofHom ψ))
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens}
    (hVW : ∀ i, V i ≤ g ⁻¹ᵁ W i) {U' : X'.Opens} {U : X.Opens}
    (hVU' : ∀ i, V i ≤ U') (hWU : ∀ i, W i ≤ U) (hUU : U' ≤ g ⁻¹ᵁ U)
    (r : ℕ) (ω : deRhamSec sX U r) :
    cechBaseChange ψ hg hVW r 0 (cechAug sX W U hWU r ω) =
      cechAug sX' V U' hVU' r (deRhamSecBaseChange ψ hg hUU r ω) := by
  funext α
  exact (deRhamSecRes_baseChange ψ hg _ _ _ _ r ω).symm

/-- Base change of a `TwoOpenLift` along a scheme morphism over `Spec ψ`. -/
def twoOpenLiftBaseChange (ψ : K →+* K')
    (hg : g ≫ sX = sX' ≫ Spec.map (CommRingCat.ofHom ψ))
    {U₀ Uinf : X.Opens} {U₀' Uinf' : X'.Opens}
    {m : ℕ} {W : Fin m → X.Opens} {V : Fin m → X'.Opens}
    (h₀ : U₀' ≤ g ⁻¹ᵁ U₀) (hinf : Uinf' ≤ g ⁻¹ᵁ Uinf) (hVW : ∀ i, V i ≤ g ⁻¹ᵁ W i)
    {r : ℕ} {c : cechObj sX W r 1} (L : TwoOpenLift sX U₀ Uinf W r c) :
    TwoOpenLift sX' U₀' Uinf' V r (cechBaseChange ψ hg hVW r 1 c) where
  b₀ := cechBaseChange ψ hg (V := fun i ↦ V i ⊓ U₀') (W := fun i ↦ W i ⊓ U₀)
    (fun i ↦ inf_le_inf (hVW i) h₀) r 0 L.b₀
  binf := cechBaseChange ψ hg (V := fun i ↦ V i ⊓ Uinf') (W := fun i ↦ W i ⊓ Uinf)
    (fun i ↦ inf_le_inf (hVW i) hinf) r 0 L.binf
  θ₀inf := deRhamSecBaseChange ψ hg (inf_le_inf h₀ hinf) r L.θ₀inf
  hb₀ := by
    have h1 := cechDiff_cechBaseChange ψ hg (V := fun i ↦ V i ⊓ U₀')
      (W := fun i ↦ W i ⊓ U₀) (fun i ↦ inf_le_inf (hVW i) h₀) r 0 L.b₀
    rw [L.hb₀, ← cechRes_cechBaseChange ψ hg (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_left)
      (fun i ↦ inf_le_inf (hVW i) h₀) hVW r 1 c] at h1
    exact h1
  hbinf := by
    have h1 := cechDiff_cechBaseChange ψ hg (V := fun i ↦ V i ⊓ Uinf')
      (W := fun i ↦ W i ⊓ Uinf) (fun i ↦ inf_le_inf (hVW i) hinf) r 0 L.binf
    rw [L.hbinf, ← cechRes_cechBaseChange ψ hg (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_left)
      (fun i ↦ inf_le_inf (hVW i) hinf) hVW r 1 c] at h1
    exact h1
  hθ := by
    have h1 := cechBaseChange_cechAug ψ hg
      (V := fun i ↦ V i ⊓ (U₀' ⊓ Uinf')) (W := fun i ↦ W i ⊓ (U₀ ⊓ Uinf))
      (fun i ↦ inf_le_inf (hVW i) (inf_le_inf h₀ hinf))
      (fun _ ↦ inf_le_right) (fun _ ↦ inf_le_right) (inf_le_inf h₀ hinf) r L.θ₀inf
    rw [L.hθ, map_sub,
      ← cechRes_cechBaseChange ψ hg (fun _ ↦ inf_le_inf_left _ inf_le_left)
        (fun _ ↦ inf_le_inf_left _ inf_le_left)
        (fun i ↦ inf_le_inf (hVW i) (inf_le_inf h₀ hinf))
        (fun i ↦ inf_le_inf (hVW i) h₀) r 0 L.b₀,
      ← cechRes_cechBaseChange ψ hg (fun _ ↦ inf_le_inf_left _ inf_le_right)
        (fun _ ↦ inf_le_inf_left _ inf_le_right)
        (fun i ↦ inf_le_inf (hVW i) (inf_le_inf h₀ hinf))
        (fun i ↦ inf_le_inf (hVW i) hinf) r 0 L.binf] at h1
    exact h1.symm

end SchemeBaseChange

section CurveFamilyFunctor

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {L L' : Type} [CommRing L] [CommRing L']
variable (t : Fin 42 → L) (f : L →+* L') (s : Fin 42 → L') (hs : ∀ j, f (t j) = s j)

/-- Specialization map on the overlap ring `Family.OverlapRing t 0`. -/
def familyOverlapMapTo : Family.OverlapRing t 0 →+* Family.OverlapRing s 0 :=
  IsLocalization.Away.lift (Family.coordinate t 0)
    (g := (Family.localize s 0).comp (Family.affineMapTo t f s hs 0))
    (by
      have hc : Family.affineMapTo t f s hs 0 (Family.coordinate t 0) = Family.coordinate s 0 := by
        change Family.quotient s 0 (MvPolynomial.map f (projectionForms (oppositeChart 0))) = _
        rw [Family.map_projectionForms]; rfl
      rw [RingHom.comp_apply, hc]
      exact IsLocalization.Away.algebraMap_isUnit (Family.coordinate s 0))

theorem familyOverlapMapTo_localize (a : Family.AffineRing t 0) :
    familyOverlapMapTo t f s hs (Family.localize t 0 a) =
      Family.localize s 0 (Family.affineMapTo t f s hs 0 a) :=
  IsLocalization.Away.lift_eq _ _ a

theorem familyOverlapMapTo_inverse :
    familyOverlapMapTo t f s hs (Family.inverse t 0) = Family.inverse s 0 := by
  have hu : IsUnit (Family.localize s 0 (Family.coordinate s 0)) :=
    IsLocalization.Away.algebraMap_isUnit (Family.coordinate s 0)
  apply hu.mul_left_cancel
  have hc : Family.affineMapTo t f s hs 0 (Family.coordinate t 0) = Family.coordinate s 0 := by
    change Family.quotient s 0 (MvPolynomial.map f (projectionForms (oppositeChart 0))) = _
    rw [Family.map_projectionForms]; rfl
  calc
    Family.localize s 0 (Family.coordinate s 0) * familyOverlapMapTo t f s hs (Family.inverse t 0)
      = familyOverlapMapTo t f s hs (Family.localize t 0 (Family.coordinate t 0)) *
          familyOverlapMapTo t f s hs (Family.inverse t 0) := by
        rw [familyOverlapMapTo_localize, hc]
    _ = familyOverlapMapTo t f s hs
          (Family.localize t 0 (Family.coordinate t 0) * Family.inverse t 0) := (map_mul _ _ _).symm
    _ = 1 := by rw [Family.coordinate_mul_inverse, map_one]
    _ = Family.localize s 0 (Family.coordinate s 0) * Family.inverse s 0 :=
      (Family.coordinate_mul_inverse s 0).symm

theorem familyOverlapMapTo_overlapRight (a : Family.AffineRing t 1) :
    familyOverlapMapTo t f s hs (Family.overlapRight t a) =
      Family.overlapRight s (Family.affineMapTo t f s hs 1 a) := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  change familyOverlapMapTo t f s hs (Family.changeChart t 0 (Family.quotient t (oppositeChart 0) P)) =
    Family.changeChart s 0 (Family.quotient s (oppositeChart 0) (MvPolynomial.map f P))
  rw [Family.changeChart_quotient, Family.changeChart_quotient]
  have he : (familyOverlapMapTo t f s hs).comp (Family.scale t 0).toRingHom =
      (Family.scale s 0).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Family.scale, MvPolynomial.aeval_C, MvPolynomial.map_C]
      change familyOverlapMapTo t f s hs (Family.localize t 0 (Family.quotient t 0 (C c))) =
        Family.localize s 0 (Family.quotient s 0 (C (f c)))
      rw [familyOverlapMapTo_localize, Family.affineMapTo_quotient, MvPolynomial.map_C]
    · intro k
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Family.scale, MvPolynomial.aeval_X, MvPolynomial.map_X, map_mul,
        familyOverlapMapTo_inverse]
      congr 1
      change familyOverlapMapTo t f s hs (Family.localize t 0 (Family.quotient t 0 (X k))) =
        Family.localize s 0 (Family.quotient s 0 (X k))
      rw [familyOverlapMapTo_localize, Family.affineMapTo_quotient, MvPolynomial.map_X]
  exact RingHom.congr_fun he P

/-- Scheme morphism `Family.curveScheme s ⟶ Family.curveScheme t` induced by `f : L →+* L'`. -/
def familyCurveMapTo : Family.curveScheme s ⟶ Family.curveScheme t :=
  colimit.desc (Family.gluingDiagram s)
    { pt := Family.curveScheme t
      ι := {
        app := fun k ↦ match k with
          | none => Spec.map (CommRingCat.ofHom (familyOverlapMapTo t f s hs)) ≫ overlapChart t
          | some i => Spec.map (CommRingCat.ofHom (Family.affineMapTo t f s hs i)) ≫ Family.chart t i
        naturality := by
          intro a b u
          cases u with
          | id k =>
            change (𝟙 _) ≫ _ = _ ≫ (𝟙 _)
            simp only [Category.id_comp, Category.comp_id]
          | init i =>
            change Family.inclusion s i ≫
                (Spec.map (CommRingCat.ofHom (Family.affineMapTo t f s hs i)) ≫ Family.chart t i) =
              (Spec.map (CommRingCat.ofHom (familyOverlapMapTo t f s hs)) ≫ overlapChart t) ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, ← inclusion_chart t i, ← Category.assoc]
            congr 1
            fin_cases i
            · change Spec.map (CommRingCat.ofHom (Family.localize s 0)) ≫
                  Spec.map (CommRingCat.ofHom (Family.affineMapTo t f s hs 0)) =
                Spec.map (CommRingCat.ofHom (familyOverlapMapTo t f s hs)) ≫
                  Spec.map (CommRingCat.ofHom (Family.localize t 0))
              rw [← Spec.map_comp, ← Spec.map_comp]
              congr 1
              exact CommRingCat.hom_ext (RingHom.ext fun a ↦ (familyOverlapMapTo_localize t f s hs a).symm)
            · change Family.inclusion1 s ≫
                  Spec.map (CommRingCat.ofHom (Family.affineMapTo t f s hs 1)) =
                Spec.map (CommRingCat.ofHom (familyOverlapMapTo t f s hs)) ≫ Family.inclusion1 t
              rw [← Family.spec_overlapRight s, ← Family.spec_overlapRight t,
                ← Spec.map_comp, ← Spec.map_comp]
              congr 1
              exact CommRingCat.hom_ext (RingHom.ext fun a ↦ (familyOverlapMapTo_overlapRight t f s hs a).symm) } }

theorem familyCurveMapTo_chart (i : Fin 2) :
    Family.chart s i ≫ familyCurveMapTo t f s hs =
      Spec.map (CommRingCat.ofHom (Family.affineMapTo t f s hs i)) ≫ Family.chart t i :=
  colimit.ι_desc (F := Family.gluingDiagram s) _ (some i)

theorem familyCurveMapTo_overlap :
    overlapChart s ≫ familyCurveMapTo t f s hs =
      Spec.map (CommRingCat.ofHom (familyOverlapMapTo t f s hs)) ≫ overlapChart t :=
  colimit.ι_desc (F := Family.gluingDiagram s) _ none

theorem familyCurveMapTo_structureMap :
    familyCurveMapTo t f s hs ≫ Family.structureMap t =
      Family.structureMap s ≫ Spec.map (CommRingCat.ofHom f) := by
  apply colimit.hom_ext
  intro k
  cases k with
  | none =>
    change (overlapChart s ≫ familyCurveMapTo t f s hs) ≫ Family.structureMap t =
      overlapChart s ≫ Family.structureMap s ≫ Spec.map (CommRingCat.ofHom f)
    rw [familyCurveMapTo_overlap, Category.assoc]
    have h1 : overlapChart t ≫ Family.structureMap t =
        QcrCurveSmooth.affineStructure L (Family.OverlapRing t 0) :=
      colimit.ι_desc (Family.structureCocone t) none
    have h2 : overlapChart s ≫ Family.structureMap s =
        QcrCurveSmooth.affineStructure L' (Family.OverlapRing s 0) :=
      colimit.ι_desc (Family.structureCocone s) none
    rw [h1, ← Category.assoc, h2, QcrCurveSmooth.affineStructure, QcrCurveSmooth.affineStructure,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change familyOverlapMapTo t f s hs (Family.localize t 0 (Family.quotient t 0 (C c))) =
      Family.localize s 0 (Family.quotient s 0 (C (f c)))
    rw [familyOverlapMapTo_localize, Family.affineMapTo_quotient, MvPolynomial.map_C]
  | some i =>
    change (Family.chart s i ≫ familyCurveMapTo t f s hs) ≫ Family.structureMap t =
      Family.chart s i ≫ Family.structureMap s ≫ Spec.map (CommRingCat.ofHom f)
    rw [familyCurveMapTo_chart, Category.assoc,
      Family.chart_structureMap, ← Category.assoc, Family.chart_structureMap,
      QcrCurveSmooth.affineStructure, QcrCurveSmooth.affineStructure,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change Family.affineMapTo t f s hs i (Family.quotient t i (C c)) =
      Family.quotient s i (C (f c))
    rw [Family.affineMapTo_quotient, MvPolynomial.map_C]

theorem familyCurveMapTo_curveStructure {K K' : Type} [CommRing K] [CommRing K']
    [Algebra K L] [Algebra K' L'] (ψ : K →+* K')
    (hψ : ∀ k, f (algebraMap K L k) = algebraMap K' L' (ψ k)) :
    familyCurveMapTo t f s hs ≫ curveStructure (K := K) t =
      curveStructure (K := K') s ≫ Spec.map (CommRingCat.ofHom ψ) := by
  rw [curveStructure, curveStructure, ← Category.assoc, familyCurveMapTo_structureMap,
    Category.assoc, Category.assoc]
  congr 1
  rw [QcrCurveSmooth.affineStructure, QcrCurveSmooth.affineStructure,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext hψ)

theorem familyCurveMapTo_chartOpen_le (i : Fin 2) :
    Family.chartOpen s i ≤ (familyCurveMapTo t f s hs) ⁻¹ᵁ Family.chartOpen t i := by
  rintro _ ⟨y, rfl⟩
  change familyCurveMapTo t f s hs (Family.chart s i y) ∈ Set.range (Family.chart t i)
  refine ⟨Spec.map (CommRingCat.ofHom (Family.affineMapTo t f s hs i)) y, ?_⟩
  exact (congrArg (fun φ : Family.affineScheme s i ⟶ Family.curveScheme t ↦ φ y)
    (familyCurveMapTo_chart t f s hs i)).symm

theorem familyCurveMapTo_overlapOpen_le :
    Family.chartOpen s 0 ⊓ Family.chartOpen s 1 ≤
      (familyCurveMapTo t f s hs) ⁻¹ᵁ (Family.chartOpen t 0 ⊓ Family.chartOpen t 1) :=
  inf_le_inf (familyCurveMapTo_chartOpen_le t f s hs 0) (familyCurveMapTo_chartOpen_le t f s hs 1)

private lemma secBaseChange_openImmersion
    {K K' A B : Type} [CommRing K] [CommRing K'] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K' B]
    {X X' : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K)) (sX' : X' ⟶ Spec (CommRingCat.of K'))
    (g : X' ⟶ X)
    (ιA : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ιA]
    (ιB : Spec (CommRingCat.of B) ⟶ X') [IsOpenImmersion ιB]
    (UA : X.Opens) (UB : X'.Opens) (hUA : UA = ιA.opensRange) (hUB : UB = ιB.opensRange)
    (φ : A →+* B) (hcomp : ιB ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ ιA)
    (hle : UB ≤ g ⁻¹ᵁ UA) (a : A) :
    let isoA : CommRingCat.of A ≅ Γ(X, UA) :=
      (Scheme.ΓSpecIso (CommRingCat.of A)).symm ≪≫ IsOpenImmersion.ΓIsoTop ιA ≪≫
        X.presheaf.mapIso (eqToIso hUA).op
    let isoB : CommRingCat.of B ≅ Γ(X', UB) :=
      (Scheme.ΓSpecIso (CommRingCat.of B)).symm ≪≫ IsOpenImmersion.ΓIsoTop ιB ≪≫
        X'.presheaf.mapIso (eqToIso hUB).op
    secBaseChange sX sX' hle (isoA.hom.hom a) = isoB.hom.hom (φ a) := by
  intro isoA isoB
  suffices hsq : isoA.hom ≫ g.appLE UA UB hle = CommRingCat.ofHom φ ≫ isoB.hom by
    exact congrArg (fun h : CommRingCat.of A ⟶ Γ(X', UB) ↦ h.hom a) hsq
  rw [← cancel_epi isoA.inv, ← cancel_mono isoB.inv]
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hinvA : isoA.inv =
      ιA.appLE UA ⊤ (by rw [hUA, ← Scheme.Hom.image_top_eq_opensRange,
        Scheme.Hom.preimage_image_eq]) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom := by
    simp only [isoA, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv, eqToHom_op,
      IsOpenImmersion.ΓIsoTop, Iso.symm_inv, Scheme.Hom.appIso_hom', Category.assoc,
      Scheme.Hom.map_appLE_assoc]
  have hinvB_eq : isoB.inv =
      ιB.appLE UB ⊤ (by rw [hUB, ← Scheme.Hom.image_top_eq_opensRange,
        Scheme.Hom.preimage_image_eq]) ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom := by
    simp only [isoB, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv, eqToHom_op,
      IsOpenImmersion.ΓIsoTop, Iso.symm_inv, Scheme.Hom.appIso_hom', Category.assoc,
      Scheme.Hom.map_appLE_assoc]
  have hinvB : g.appLE UA UB hle ≫ isoB.inv =
      (ιB ≫ g).appLE UA ⊤ (by
        rw [Scheme.Hom.comp_preimage]
        intro x _
        exact hle (by rw [hUB]; exact ⟨x, rfl⟩)) ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom := by
    rw [hinvB_eq, ← Category.assoc]
    congr 1
    exact Scheme.Hom.appLE_comp_appLE (f := ιB) (g := g) (U := UA) (V := UB) (W := ⊤) hle _
  rw [hinvB, hinvA, Category.assoc]
  have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
  rw [← hnat, ← Category.assoc]
  congr 1
  have htop : (ιB ≫ g).appLE UA ⊤ (by
      rw [Scheme.Hom.comp_preimage]
      intro x _
      exact hle (by rw [hUB]; exact ⟨x, rfl⟩)) =
      (Spec.map (CommRingCat.ofHom φ) ≫ ιA).appLE UA ⊤ (by
        rw [Scheme.Hom.comp_preimage, hUA, ← Scheme.Hom.image_top_eq_opensRange,
          Scheme.Hom.preimage_image_eq]
        exact le_preimage_top _ _) := by
    have hcongr : ∀ {f₁ f₂ : Spec (CommRingCat.of B) ⟶ X} (he : f₁ = f₂)
        (h₁ : ⊤ ≤ f₁ ⁻¹ᵁ UA) (h₂ : ⊤ ≤ f₂ ⁻¹ᵁ UA), f₁.appLE UA ⊤ h₁ = f₂.appLE UA ⊤ h₂ := by
      intro f₁ f₂ he h₁ h₂; subst he; rfl
    exact hcongr hcomp _ _
  rw [htop]
  exact (Scheme.Hom.appLE_comp_appLE (f := Spec.map (CommRingCat.ofHom φ)) (g := ιA)
    (U := UA) (V := ⊤) (W := ⊤)
    (by rw [hUA, ← Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.preimage_image_eq])
    (le_preimage_top _ _)).symm

theorem secBaseChange_chartSecEquiv {K K' : Type} [CommRing K] [CommRing K']
    [Algebra K L] [Algebra K' L'] (i : Fin 2)
    (a : Family.AffineRing t i) :
    secBaseChange (curveStructure (K := K) t) (curveStructure (K := K') s)
        (familyCurveMapTo_chartOpen_le t f s hs i) (chartSecEquiv (K := K) t i a) =
      chartSecEquiv (K := K') s i (Family.affineMapTo t f s hs i a) :=
  secBaseChange_openImmersion (curveStructure (K := K) t) (curveStructure (K := K') s)
    (familyCurveMapTo t f s hs) (Family.chart t i) (Family.chart s i)
    (Family.chartOpen t i) (Family.chartOpen s i) rfl rfl
    (Family.affineMapTo t f s hs i) (familyCurveMapTo_chart t f s hs i)
    (familyCurveMapTo_chartOpen_le t f s hs i) a

theorem secBaseChange_overlapSecEquiv {K K' : Type} [CommRing K] [CommRing K']
    [Algebra K L] [Algebra K' L']
    (a : Family.OverlapRing t 0) :
    secBaseChange (curveStructure (K := K) t) (curveStructure (K := K') s)
        (familyCurveMapTo_overlapOpen_le t f s hs) (overlapSecEquiv (K := K) t a) =
      overlapSecEquiv (K := K') s (familyOverlapMapTo t f s hs a) :=
  secBaseChange_openImmersion (curveStructure (K := K) t) (curveStructure (K := K') s)
    (familyCurveMapTo t f s hs) (overlapChart t) (overlapChart s)
    (Family.chartOpen t 0 ⊓ Family.chartOpen t 1) (Family.chartOpen s 0 ⊓ Family.chartOpen s 1)
    (overlapChart_opensRange t).symm (overlapChart_opensRange s).symm
    (familyOverlapMapTo t f s hs) (familyCurveMapTo_overlap t f s hs)
    (familyCurveMapTo_overlapOpen_le t f s hs) a

theorem familyCurveMapTo_jacobianOpen_le {K K' : Type} [CommRing K] [CommRing K']
    [Algebra K L] [Algebra K' L'] (ψ : K →+* K')
    (hψ : ∀ k, f (algebraMap K L k) = algebraMap K' L' (ψ k))
    (F : MvPolynomial (Fin 6) K) (i : Fin 2) (ia : QcrEtaleCharts.ChartIdx) :
    curveJacobianOpen s (MvPolynomial.map ψ F) i ia ≤
      (familyCurveMapTo t f s hs) ⁻¹ᵁ curveJacobianOpen t F i ia := by
  have hfac : secBaseChange (curveStructure (K := K) t) (curveStructure (K := K') s)
      (familyCurveMapTo_chartOpen_le t f s hs i)
      (QcrCartierTheorem.curveChartFactorSec t F i ia) =
      QcrCartierTheorem.curveChartFactorSec s (MvPolynomial.map ψ F) i ia := by
    rw [QcrCartierTheorem.curveChartFactorSec, QcrCartierTheorem.curveChartFactorSec,
      secBaseChange_chartSecEquiv]
    congr 1
    change Family.affineMapTo t f s hs i
      (Family.quotient t i (X ia.1.2 * pderiv ia.1.1 (MvPolynomial.map (algebraMap K L) F))) =
      Family.quotient s i
        (X ia.1.2 * pderiv ia.1.1 (MvPolynomial.map (algebraMap K' L') (MvPolynomial.map ψ F)))
    rw [Family.affineMapTo_quotient, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map,
      MvPolynomial.map_map, MvPolynomial.map_map,
      show f.comp (algebraMap K L) = (algebraMap K' L').comp ψ from RingHom.ext hψ,
      MvPolynomial.pderiv_map]
  rw [curveJacobianOpen, curveJacobianOpen]
  have hpre := Scheme.Hom.preimage_basicOpen (familyCurveMapTo t f s hs)
    (U := Family.chartOpen t i) (QcrCartierTheorem.curveChartFactorSec t F i ia)
  have hle := familyCurveMapTo_chartOpen_le t f s hs i
  intro x hx
  change x ∈ (familyCurveMapTo t f s hs) ⁻¹ᵁ
      (Family.curveScheme t).basicOpen (QcrCartierTheorem.curveChartFactorSec t F i ia)
  rw [hpre]
  have hres := Scheme.basicOpen_res (Family.curveScheme s)
    ((familyCurveMapTo t f s hs).app (Family.chartOpen t i)
      (QcrCartierTheorem.curveChartFactorSec t F i ia))
    (homOfLE hle).op
  have heq : (Family.curveScheme s).presheaf.map (homOfLE hle).op
      ((familyCurveMapTo t f s hs).app (Family.chartOpen t i)
        (QcrCartierTheorem.curveChartFactorSec t F i ia)) =
      QcrCartierTheorem.curveChartFactorSec s (MvPolynomial.map ψ F) i ia := hfac
  rw [heq] at hres
  exact (hres.symm ▸ hx).2

theorem cechBaseChange_pullbackGammaOf {K K' : Type} [CommRing K] [CommRing K']
    [Algebra K L] [Algebra K' L'] (ψ : K →+* K')
    (hψ : ∀ k, f (algebraMap K L k) = algebraMap K' L' (ψ k))
    (F P : MvPolynomial (Fin 6) K) (hF : F.IsHomogeneous 6)
    (hs_w : QcrEtaleCharts.SmoothWitness F)
    (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t)
    (hF' : (MvPolynomial.map ψ F).IsHomogeneous 6)
    (hs_w' : QcrEtaleCharts.SmoothWitness (MvPolynomial.map ψ F))
    (hcurve' : MvPolynomial.map (algebraMap K' L') (MvPolynomial.map ψ F) ∈ incidenceIdeal s) :
    cechBaseChange ψ (familyCurveMapTo_curveStructure t f s hs ψ hψ)
        (m := 60)
        (V := (QcrCartierTheorem.curveJacobianCover s (MvPolynomial.map ψ F) hF' hs_w' hcurve').open_)
        (W := (QcrCartierTheorem.curveJacobianCover t F hF hs_w hcurve).open_)
        (fun _ ↦ familyCurveMapTo_jacobianOpen_le t f s hs ψ hψ F _ _) 3 1
        (QcrCartierTheorem.pullbackGammaOf t F hF hs_w hcurve P) =
      QcrCartierTheorem.pullbackGammaOf s (MvPolynomial.map ψ F) hF' hs_w' hcurve'
        (MvPolynomial.map ψ P) := by
  funext α
  let g := familyCurveMapTo t f s hs
  let hg := familyCurveMapTo_curveStructure t f s hs ψ hψ
  let Wt : Fin 60 → (Family.curveScheme t).Opens :=
    (QcrCartierTheorem.curveJacobianCover t F hF hs_w hcurve).open_
  let Ws : Fin 60 → (Family.curveScheme s).Opens :=
    (QcrCartierTheorem.curveJacobianCover s (MvPolynomial.map ψ F) hF' hs_w' hcurve').open_
  let hVW : ∀ j : Fin 60, Ws j ≤ g ⁻¹ᵁ Wt j :=
    fun j ↦ familyCurveMapTo_jacobianOpen_le t f s hs ψ hψ F _ _
  let ia := (curveCoverEquiv (α 0)).2
  let jb := (curveCoverEquiv (α 1)).2
  let pt := QcrCartierTheorem.curvePairPoint t F hF hs_w hcurve α
  let ps := QcrCartierTheorem.curvePairPoint s (MvPolynomial.map ψ F) hF' hs_w' hcurve' α
  let bc := secBaseChange (curveStructure (K := K) t) (curveStructure (K := K') s)
    (opensInter_preimage_le_bc hVW α)
  have hbc_alg := secBaseChange_algebraMap ψ hg (opensInter_preimage_le_bc hVW α)
  have hcoord (k : Fin 6) : bc (pt.coord k) = ps.coord k := by
    have hres := RingHom.congr_fun (secRes_comp_secBaseChange
      (sX := curveStructure (K := K) t) (sX' := curveStructure (K := K') s)
      ((opensInter_le Wt α 0).trans (curveJacobianOpen_le t F _ _))
      ((opensInter_le Ws α 0).trans (curveJacobianOpen_le s _ _ _))
      (opensInter_preimage_le_bc hVW α)
      (familyCurveMapTo_chartOpen_le t f s hs (curveCoverEquiv (α 0)).1))
      (QcrCartierTheorem.curveCoordSec (K := K) t (curveCoverEquiv (α 0)).1 k)
    change bc (secRes (curveStructure (K := K) t)
        ((opensInter_le Wt α 0).trans (curveJacobianOpen_le t F _ _))
        (QcrCartierTheorem.curveCoordSec (K := K) t (curveCoverEquiv (α 0)).1 k)) =
      secRes (curveStructure (K := K') s)
        ((opensInter_le Ws α 0).trans (curveJacobianOpen_le s _ _ _))
        (QcrCartierTheorem.curveCoordSec (K := K') s (curveCoverEquiv (α 0)).1 k)
    change ((secBaseChange (curveStructure (K := K) t) (curveStructure (K := K') s)
        (opensInter_preimage_le_bc hVW α)).comp
      (secRes (curveStructure (K := K) t)
        ((opensInter_le Wt α 0).trans (curveJacobianOpen_le t F _ _))).toRingHom) _ = _
    rw [← hres, RingHom.comp_apply, QcrCartierTheorem.curveCoordSec,
      secBaseChange_chartSecEquiv, Family.affineMapTo_quotient, MvPolynomial.map_X]
    rfl
  have hsq : ∀ x, bc (pt.overlapMap hF x) =
      ps.overlapMap hF' (QcrCartierLift.overlapBaseChange ψ F (MvPolynomial.map ψ F) rfl ia jb x) := by
    have hring : bc.comp (pt.overlapMap hF).toRingHom =
        (ps.overlapMap hF').toRingHom.comp
          (QcrCartierLift.overlapBaseChange ψ F (MvPolynomial.map ψ F) rfl ia jb) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (QcrEtaleCharts.overlapDenominator F ia jb))
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro k
        change bc (pt.overlapMap hF (algebraMap K (QcrEtaleCharts.overlapRing F ia jb) k)) =
          ps.overlapMap hF' (QcrCartierLift.overlapBaseChange ψ F (MvPolynomial.map ψ F) rfl ia jb
            (algebraMap K (QcrEtaleCharts.overlapRing F ia jb) k))
        rw [AlgHom.commutes, QcrCartierLift.overlapBaseChange_algebraMap, AlgHom.commutes]
        exact hbc_alg k
      · intro k
        have h1 : (algebraMap (QcrEtaleCharts.chartRing F ia.1.2)
            (QcrEtaleCharts.overlapRing F ia jb))
            (Ideal.Quotient.mk (Ideal.span {QcrEtaleCharts.dehomog ia.1.2 F}) (X k)) =
            QcrEtaleCharts.overlapCoord F ia jb k.1 := by
          simp [QcrEtaleCharts.overlapCoord, QcrEtaleCharts.chartCoord,
            QcrEtaleCharts.overlapBase, QcrEtaleCharts.chartMap]
          rfl
        change bc (pt.overlapMap hF ((algebraMap (QcrEtaleCharts.chartRing F ia.1.2)
            (QcrEtaleCharts.overlapRing F ia jb))
            (Ideal.Quotient.mk (Ideal.span {QcrEtaleCharts.dehomog ia.1.2 F}) (X k)))) =
          ps.overlapMap hF' (QcrCartierLift.overlapBaseChange ψ F (MvPolynomial.map ψ F) rfl ia jb
            ((algebraMap (QcrEtaleCharts.chartRing F ia.1.2)
              (QcrEtaleCharts.overlapRing F ia jb))
              (Ideal.Quotient.mk (Ideal.span {QcrEtaleCharts.dehomog ia.1.2 F}) (X k))))
        rw [h1, QcrCartierLift.overlapBaseChange_coord, pt.overlapMap_coord hF k.1,
          ps.overlapMap_coord hF' k.1]
        exact (map_mul bc (pt.leftUnit⁻¹.val) (pt.coord k.1)).trans
          (congrArg₂ (· * ·) (by
            have hu : Units.map bc.toMonoidHom pt.leftUnit = ps.leftUnit := by
              apply Units.ext
              change bc pt.leftUnit.val = ps.leftUnit.val
              rw [← pt.left_spec, ← ps.left_spec, hcoord]
            exact congrArg (fun u : (Sec (curveStructure (K := K') s) (opensInter Ws α))ˣ ↦
              (u⁻¹).val) hu) (hcoord k.1))
    exact RingHom.congr_fun hring
  have hcomm := QcrCartierLift.deRhamBaseChange_comp_deRhamMap ψ
    (QcrCartierLift.overlapBaseChange ψ F (MvPolynomial.map ψ F) rfl ia jb)
    (QcrCartierLift.overlapBaseChange_algebraMap ψ F (MvPolynomial.map ψ F) rfl ia jb)
    bc hbc_alg (pt.overlapMap hF) (ps.overlapMap hF') hsq 3
    (QcrHodgeFrame.gamma F P ia jb)
  exact hcomm.trans (congrArg (deRhamMap (ps.overlapMap hF') 3)
    (QcrCartierLift.gamma_baseChange ψ F P (MvPolynomial.map ψ F) (MvPolynomial.map ψ P)
      rfl rfl ia jb))

end CurveFamilyFunctor

end QcrCartierNonexactFinal

namespace QcrCartierNonexactSealed

open QcrCartierNonexactFinal QcrCartierTheorem QcrCartierSealed QcrCartierComplete
open QcrCartierClosing QcrCartierFinal QcrCartierCurveModP QcrCartierNonexact
open QcrTraceFormInstance QcrTraceForm QcrCurveIncidence QcrPfaffianFamily QcrPfaffianSeed
open QcrSymbols QcrCurveSmooth QcrEtaleCharts QcrCartierLift QcrHodgeFrame QcrMonomials
open HodgeComputer.CechDeRham AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace MvPolynomial
open scoped BigOperators TensorProduct Matrix LaurentPolynomial

/-! ## Part 1: Integral Laurent Expansion and Base Change of Differential Trace -/

section PolynomialTrailingFactor

variable {R : Type*} [CommRing R]

/-- Factor out `X ^ (h.natTrailingDegree)` from a polynomial, leaving a polynomial
whose constant term is the lowest nonzero coefficient. -/
def trailingQuotient (h : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range (h.natDegree + 1 - h.natTrailingDegree),
    Polynomial.C (h.coeff (i + h.natTrailingDegree)) * Polynomial.X ^ i

theorem trailingQuotient_coeff (h : Polynomial R) (i : ℕ) :
    (trailingQuotient h).coeff i = h.coeff (i + h.natTrailingDegree) := by
  classical
  simp only [trailingQuotient, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < h.natDegree + 1 - h.natTrailingDegree
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [Finset.sum_eq_zero]
    · symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
    · intro j hj
      have hne : j ≠ i := by
        have := Finset.mem_range.mp hj
        omega
      simp [hne.symm]

theorem trailingQuotient_coeff_zero (h : Polynomial R) :
    (trailingQuotient h).coeff 0 = h.coeff h.natTrailingDegree := by
  simpa only [zero_add] using trailingQuotient_coeff h 0

theorem X_pow_mul_trailingQuotient (h : Polynomial R) :
    Polynomial.X ^ h.natTrailingDegree * trailingQuotient h = h := by
  ext n
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hn
  · rw [trailingQuotient_coeff, Nat.sub_add_cancel hn]
  · exact (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (not_le.mp hn)).symm

end PolynomialTrailingFactor

section IntegralLaurentExpand

variable {R : Type*} [CommRing R]

/-- Embed a polynomial ring into Laurent series via `ofPowerSeries`. -/
def polyToLaurent (R : Type*) [CommRing R] : Polynomial R →+* LaurentSeries R :=
  (HahnSeries.ofPowerSeries ℤ R).comp (Polynomial.coeToPowerSeries.ringHom (R := R))

theorem polyToLaurent_C (c : R) : polyToLaurent R (Polynomial.C c) = HahnSeries.C c := by
  simpa only [polyToLaurent, RingHom.comp_apply,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C] using
    HahnSeries.ofPowerSeries_C (Γ := ℤ) c

theorem polyToLaurent_X : polyToLaurent R Polynomial.X = HahnSeries.single 1 (1 : R) := by
  simpa only [polyToLaurent, RingHom.comp_apply,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] using
    (HahnSeries.ofPowerSeries_X (Γ := ℤ) (R := R))

theorem polyToLaurent_X_isUnit : IsUnit (polyToLaurent R Polynomial.X) := by
  rw [polyToLaurent_X]
  exact isUnit_iff_exists_inv.mpr ⟨HahnSeries.single (-1 : ℤ) (1 : R), by
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]⟩

theorem polyToLaurent_isUnit_of_coeff_zero {P : Polynomial R} (h0 : IsUnit (P.coeff 0)) :
    IsUnit (polyToLaurent R P) := by
  have hu : IsUnit (P : PowerSeries R) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa only [Polynomial.constantCoeff_coe] using h0
  exact hu.map (HahnSeries.ofPowerSeries ℤ R)

theorem polyToLaurent_X_mul_isUnit (h : Polynomial R)
    (h0 : IsUnit (h.coeff h.natTrailingDegree)) :
    IsUnit (polyToLaurent R (Polynomial.X * h)) := by
  have hfac : Polynomial.X * h = Polynomial.X ^ (h.natTrailingDegree + 1) * trailingQuotient h := by
    rw [pow_succ', mul_assoc, X_pow_mul_trailingQuotient]
  rw [hfac, map_mul, map_pow]
  exact (polyToLaurent_X_isUnit.pow _).mul
    (polyToLaurent_isUnit_of_coeff_zero (by rw [trailingQuotient_coeff_zero]; exact h0))

/-- Lift the Laurent expansion to `Localization.Away (X * h)` once `h`'s lowest coefficient is a unit. -/
def localizedPolyToLaurent (h : Polynomial R) (h0 : IsUnit (h.coeff h.natTrailingDegree)) :
    Localization.Away (Polynomial.X * h) →+* LaurentSeries R :=
  IsLocalization.Away.lift (Polynomial.X * h) (g := polyToLaurent R)
    (polyToLaurent_X_mul_isUnit h h0)

theorem localizedPolyToLaurent_algebraMap (h : Polynomial R)
    (h0 : IsUnit (h.coeff h.natTrailingDegree)) (P : Polynomial R) :
    localizedPolyToLaurent h h0 (algebraMap (Polynomial R) _ P) = polyToLaurent R P :=
  IsLocalization.Away.lift_eq _ _ P

/-- Coefficientwise specialization of Laurent series. -/
def laurentCoeffMap {S : Type*} [CommRing S] (f : R →+* S) :
    LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom

/-- Coefficientwise map on Laurent series commutes with `localizedPolyToLaurent`. -/
theorem map_localizedPolyToLaurent_coeff {L : Type} [Field L] (f : R →+* L)
    (h : Polynomial R) (h0 : IsUnit (h.coeff h.natTrailingDegree))
    (g : Localization.Away (Polynomial.X * h) →+* RatFunc L)
    (hg : ∀ P : Polynomial R, g (algebraMap (Polynomial R) _ P) =
      algebraMap (Polynomial L) (RatFunc L) (Polynomial.map f P))
    (x : Localization.Away (Polynomial.X * h)) (n : ℤ) :
    f ((localizedPolyToLaurent h h0 x).coeff n) =
      (projectionRatFuncToLaurent L (g x)).coeff n := by
  have hmap : (projectionRatFuncToLaurent L).comp g =
      (laurentCoeffMap f).comp (localizedPolyToLaurent h h0) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X * h))
    apply RingHom.ext
    intro P
    change projectionRatFuncToLaurent L (g (algebraMap (Polynomial R) _ P)) =
      laurentCoeffMap f (localizedPolyToLaurent h h0 (algebraMap (Polynomial R) _ P))
    rw [hg, localizedPolyToLaurent_algebraMap, projectionRatFuncToLaurent_poly]
    ext k
    cases k with
    | ofNat m =>
      change (HahnSeries.ofPowerSeries ℤ L
          (Polynomial.map f P : PowerSeries L)).coeff (m : ℤ) =
          f ((HahnSeries.ofPowerSeries ℤ R (P : PowerSeries R)).coeff (m : ℤ))
      simp only [HahnSeries.ofPowerSeries_apply_coeff, Polynomial.coeff_coe,
        Polynomial.coeff_map]
    | negSucc m =>
      change (HahnSeries.ofPowerSeries ℤ L _).coeff (Int.negSucc m) =
        f ((HahnSeries.ofPowerSeries ℤ R _).coeff (Int.negSucc m))
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support,
        HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support, map_zero]
      · rintro ⟨j, _, hj⟩; change (j : ℤ) = Int.negSucc m at hj; omega
      · rintro ⟨j, _, hj⟩; change (j : ℤ) = Int.negSucc m at hj; omega
  have he := RingHom.congr_fun hmap x
  exact (congrArg (fun s : LaurentSeries L ↦ s.coeff n) he).symm

end IntegralLaurentExpand

section DifferentialTraceSemilinearBaseChange

/-- Semilinear base change of `finiteAlgebraDiffTrace` along any commutative square of rings. -/
theorem finiteAlgebraDiffTrace_semilinear_baseChange
    {K K' R R' A A' : Type} [CommRing K] [CommRing K'] [CommRing R] [CommRing R']
    [CommRing A] [CommRing A']
    [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
    [Algebra K' R'] [Algebra K' A'] [Algebra R' A'] [IsScalarTower K' R' A']
    [Algebra.FormallyEtale R A] [Module.Free R A] [Module.Finite R A]
    [Algebra.FormallyEtale R' A'] [Module.Free R' A'] [Module.Finite R' A']
    (ψK : K →+* K') (ψR : R →+* R') (ψA : A →+* A')
    (hKR : ∀ k, ψR (algebraMap K R k) = algebraMap K' R' (ψK k))
    (hKA : ∀ k, ψA (algebraMap K A k) = algebraMap K' A' (ψK k))
    (hRA : ∀ r, ψA (algebraMap R A r) = algebraMap R' A' (ψR r))
    (e : letI := ψR.toAlgebra
      R' ⊗[R] A ≃ₐ[R'] A')
    (he : letI := ψR.toAlgebra
      ∀ a, e ((1 : R') ⊗ₜ[R] a) = ψA a)
    (r : ℕ) (ω : deRhamModule K A r) :
    finiteAlgebraDiffTrace K' R' A' r (QcrCartierLift.deRhamBaseChange ψK ψA hKA r ω) =
      QcrCartierLift.deRhamBaseChange ψK ψR hKR r (finiteAlgebraDiffTrace K R A r ω) := by
  let : Algebra R R' := ψR.toAlgebra
  have htr (a : A) : Algebra.trace R' A' (ψA a) = ψR (Algebra.trace R A a) := by
    rw [← he a, Algebra.trace_eq_of_algEquiv e, multiplicationTrace_baseChange]
    rfl
  obtain ⟨t, rfl⟩ := (deRhamModuleBaseChange K R A r).surjective ω
  induction t using TensorProduct.inductionOn with
  | tmul a η =>
    rw [deRhamModuleBaseChange_tmul, QcrCartierLift.deRhamBaseChange_smul,
      QcrCartierLift.deRhamBaseChange_comp_deRhamMap ψK ψR hKR ψA hKA
        (IsScalarTower.toAlgHom K R A) (IsScalarTower.toAlgHom K' R' A') hRA r η,
      finiteAlgebraDiffTrace_smul_map, finiteAlgebraDiffTrace_smul_map,
      QcrCartierLift.deRhamBaseChange_smul, htr]
  | add x y hx hy => simp only [map_add, hx, hy]

end DifferentialTraceSemilinearBaseChange

/-! ## Part 2: Identification of the Complex Concrete Curve and Fiber Trace -/

private lemma secBaseChange_of_openImmersion
    {K K' A B : Type} [CommRing K] [CommRing K'] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K' B]
    {X X' : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K)) (sX' : X' ⟶ Spec (CommRingCat.of K'))
    (g : X' ⟶ X)
    (ιA : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ιA]
    (ιB : Spec (CommRingCat.of B) ⟶ X') [IsOpenImmersion ιB]
    (UA : X.Opens) (UB : X'.Opens) (hUA : UA = ιA.opensRange) (hUB : UB = ιB.opensRange)
    (φ : A →+* B) (hcomp : ιB ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ ιA)
    (hle : UB ≤ g ⁻¹ᵁ UA) (a : A) :
    let isoA : CommRingCat.of A ≅ Γ(X, UA) :=
      (Scheme.ΓSpecIso (CommRingCat.of A)).symm ≪≫ IsOpenImmersion.ΓIsoTop ιA ≪≫
        X.presheaf.mapIso (eqToIso hUA).op
    let isoB : CommRingCat.of B ≅ Γ(X', UB) :=
      (Scheme.ΓSpecIso (CommRingCat.of B)).symm ≪≫ IsOpenImmersion.ΓIsoTop ιB ≪≫
        X'.presheaf.mapIso (eqToIso hUB).op
    secBaseChange sX sX' hle (isoA.hom.hom a) = isoB.hom.hom (φ a) := by
  intro isoA isoB
  suffices hsq : isoA.hom ≫ g.appLE UA UB hle = CommRingCat.ofHom φ ≫ isoB.hom by
    exact congrArg (fun h : CommRingCat.of A ⟶ Γ(X', UB) ↦ h.hom a) hsq
  rw [← cancel_epi isoA.inv, ← cancel_mono isoB.inv]
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hinvA : isoA.inv =
      ιA.appLE UA ⊤ (by rw [hUA, ← Scheme.Hom.image_top_eq_opensRange,
        Scheme.Hom.preimage_image_eq]) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom := by
    simp only [isoA, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv, eqToHom_op,
      IsOpenImmersion.ΓIsoTop, Iso.symm_inv, Scheme.Hom.appIso_hom', Category.assoc,
      Scheme.Hom.map_appLE_assoc]
  have hinvB_eq : isoB.inv =
      ιB.appLE UB ⊤ (by rw [hUB, ← Scheme.Hom.image_top_eq_opensRange,
        Scheme.Hom.preimage_image_eq]) ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom := by
    simp only [isoB, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv, eqToHom_op,
      IsOpenImmersion.ΓIsoTop, Iso.symm_inv, Scheme.Hom.appIso_hom', Category.assoc,
      Scheme.Hom.map_appLE_assoc]
  have hinvB : g.appLE UA UB hle ≫ isoB.inv =
      (ιB ≫ g).appLE UA ⊤ (by
        rw [Scheme.Hom.comp_preimage]
        intro x _
        exact hle (by rw [hUB]; exact ⟨x, rfl⟩)) ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom := by
    rw [hinvB_eq, ← Category.assoc]
    congr 1
    exact Scheme.Hom.appLE_comp_appLE (f := ιB) (g := g) (U := UA) (V := UB) (W := ⊤) hle _
  rw [hinvB, hinvA, Category.assoc]
  have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
  rw [← hnat, ← Category.assoc]
  congr 1
  have htop : (ιB ≫ g).appLE UA ⊤ (by
      rw [Scheme.Hom.comp_preimage]
      intro x _
      exact hle (by rw [hUB]; exact ⟨x, rfl⟩)) =
      (Spec.map (CommRingCat.ofHom φ) ≫ ιA).appLE UA ⊤ (by
        rw [Scheme.Hom.comp_preimage, hUA, ← Scheme.Hom.image_top_eq_opensRange,
          Scheme.Hom.preimage_image_eq]
        exact le_preimage_top _ _) := by
    have hcongr : ∀ {f₁ f₂ : Spec (CommRingCat.of B) ⟶ X} (he : f₁ = f₂)
        (h₁ : ⊤ ≤ f₁ ⁻¹ᵁ UA) (h₂ : ⊤ ≤ f₂ ⁻¹ᵁ UA), f₁.appLE UA ⊤ h₁ = f₂.appLE UA ⊤ h₂ := by
      intro f₁ f₂ he h₁ h₂; subst he; rfl
    exact hcongr hcomp _ _
  rw [htop]
  exact (Scheme.Hom.appLE_comp_appLE (f := Spec.map (CommRingCat.ofHom φ)) (g := ιA)
    (U := UA) (V := ⊤) (W := ⊤)
    (by rw [hUA, ← Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.preimage_image_eq])
    (le_preimage_top _ _)).symm

section ComplexCurveIdentification

/-- `Family.overlapRight genericParameters` coincides with `QcrCurveSmooth.overlapRight`. -/
theorem complexOverlapRight_eq :
    Family.overlapRight genericParameters = QcrCurveSmooth.overlapRight := by
  apply AlgHom.ext
  intro a
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Family.changeChart genericParameters 0
      (Family.quotient genericParameters (oppositeChart 0) P) =
    curveOverlapChartMap 0 (curveAffineQuotient (oppositeChart 0) P)
  rw [Family.changeChart_quotient, curveOverlapChartMap_quotient]
  rfl

/-- Canonical comparison from the frozen complex curve to the coefficient-parametrized family. -/
def complexCurveToFamily : genericCurveScheme ⟶ Family.curveScheme genericParameters :=
  colimit.desc curveGluingDiagram
    { pt := Family.curveScheme genericParameters
      ι := {
        app := fun k ↦ match k with
          | none => overlapChart genericParameters
          | some i => Family.chart genericParameters i
        naturality := by
          intro a b u
          cases u with
          | id k =>
            change (𝟙 _) ≫ _ = _ ≫ (𝟙 _)
            simp only [Category.id_comp, Category.comp_id]
          | init i =>
            fin_cases i
            · change Family.inclusion genericParameters 0 ≫ Family.chart genericParameters 0 =
                overlapChart genericParameters ≫ 𝟙 _
              simpa only [Category.comp_id] using inclusion_chart genericParameters 0
            · have h1 : curveOverlapInclusion 1 = Family.inclusion genericParameters 1 := by
                change curveOverlapInclusion1 = Family.inclusion1 genericParameters
                rw [← Family.spec_overlapRight genericParameters, complexOverlapRight_eq]
                exact QcrCurveSmooth.spec_overlapRight.symm
              change curveOverlapInclusion1 ≫ Family.chart genericParameters 1 =
                overlapChart genericParameters ≫ 𝟙 _
              exact (congrArg
                (fun h : Family.overlapScheme genericParameters ⟶ Family.affineScheme genericParameters 1 ↦
                  h ≫ Family.chart genericParameters 1) h1).trans
                ((inclusion_chart genericParameters 1).trans (Category.comp_id _).symm) } }

theorem complexCurveToFamily_chart (i : Fin 2) :
    genericCurveChart i ≫ complexCurveToFamily = Family.chart genericParameters i :=
  colimit.ι_desc (F := curveGluingDiagram) _ (some i)

theorem complexCurveToFamily_overlap :
    colimit.ι curveGluingDiagram none ≫ complexCurveToFamily = overlapChart genericParameters :=
  colimit.ι_desc (F := curveGluingDiagram) _ none

theorem complexCurveToFamily_curveToK :
    complexCurveToFamily ≫ curveStructure (K := GenericField) genericParameters = curveToK := by
  apply colimit.hom_ext
  intro k
  cases k with
  | none =>
    have hc : colimit.ι curveGluingDiagram none ≫ curveToK =
        affineStructure GenericField curveOverlapRing := by
      rw [curveToK, ← Category.assoc, curveOverlapChart_comp_toL]
      change (Spec.map (CommRingCat.ofHom curveOverlapStrHom) :
        Spec (CommRingCat.of curveOverlapRing) ⟶ Spec (CommRingCat.of PfaffianField)) ≫
        Spec.map (CommRingCat.ofHom genericToPfaffian) =
        affineStructure GenericField curveOverlapRing
      rw [← Spec.map_comp]
      rfl
    exact (Category.assoc ..).symm.trans
      ((congrArg (fun h : Family.overlapScheme genericParameters ⟶
        Family.curveScheme genericParameters ↦
          h ≫ curveStructure (K := GenericField) genericParameters)
        complexCurveToFamily_overlap).trans
        ((overlapChart_structure (K := GenericField) genericParameters).trans hc.symm))
  | some i =>
    have hc : genericCurveChart i ≫ curveToK =
        affineStructure GenericField (curveAffineRing i) := by
      rw [curveToK, ← Category.assoc, curveChart_comp_toL, curveAffineToL,
        ← Spec.map_comp]
      rfl
    exact (Category.assoc ..).symm.trans
      ((congrArg (fun h : Family.affineScheme genericParameters i ⟶
        Family.curveScheme genericParameters ↦
          h ≫ curveStructure (K := GenericField) genericParameters)
        (complexCurveToFamily_chart i)).trans
        ((chart_structure (K := GenericField) genericParameters i).trans hc.symm))

theorem complexCurveToFamily_chartOpen_le (i : Fin 2) :
    genericCurveOpen i ≤ complexCurveToFamily ⁻¹ᵁ Family.chartOpen genericParameters i := by
  rintro _ ⟨y, rfl⟩
  change complexCurveToFamily (genericCurveChart i y) ∈
    Set.range (Family.chart genericParameters i)
  refine ⟨y, ?_⟩
  exact (congrArg (fun φ : curveAffineScheme i ⟶ Family.curveScheme genericParameters ↦ φ y)
    (complexCurveToFamily_chart i)).symm

theorem complexCurveToFamily_overlapOpen_le :
    curveOpen0 ⊓ curveOpen1 ≤
      complexCurveToFamily ⁻¹ᵁ
        (Family.chartOpen genericParameters 0 ⊓ Family.chartOpen genericParameters 1) :=
  inf_le_inf (complexCurveToFamily_chartOpen_le 0) (complexCurveToFamily_chartOpen_le 1)

theorem complexCurveToFamily_secPullback_chart (i : Fin 2) (a : curveAffineRing i) :
    secPullback complexCurveToFamily_curveToK (complexCurveToFamily_chartOpen_le i)
        (chartSecEquiv (K := GenericField) genericParameters i a) =
      curveChartSecEquiv i a := by
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id (curveAffineRing i))) =
      𝟙 (curveAffineScheme i) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
  exact secBaseChange_of_openImmersion
    (curveStructure (K := GenericField) genericParameters) curveToK complexCurveToFamily
    (Family.chart genericParameters i) (genericCurveChart i)
    (Family.chartOpen genericParameters i) (genericCurveOpen i) rfl rfl
    (RingHom.id (curveAffineRing i))
    ((complexCurveToFamily_chart i).trans
      ((congrArg (fun h : curveAffineScheme i ⟶ curveAffineScheme i ↦
        h ≫ Family.chart genericParameters i) hid).trans (Category.id_comp _)).symm)
    (complexCurveToFamily_chartOpen_le i) a

theorem complexCurveToFamily_secPullback_overlap (a : curveOverlapRing) :
    secPullback complexCurveToFamily_curveToK complexCurveToFamily_overlapOpen_le
        (overlapSecEquiv (K := GenericField) genericParameters a) =
      curveOverlapSecEquiv a := by
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id curveOverlapRing)) =
      𝟙 (Spec (CommRingCat.of curveOverlapRing)) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
  exact secBaseChange_of_openImmersion
    (curveStructure (K := GenericField) genericParameters) curveToK complexCurveToFamily
    (overlapChart genericParameters) QcrTraceForm.genericCurveOverlapChart
    (Family.chartOpen genericParameters 0 ⊓ Family.chartOpen genericParameters 1)
    (curveOpen0 ⊓ curveOpen1) (overlapChart_opensRange genericParameters).symm curveOpen01_eq
    (RingHom.id curveOverlapRing)
    (complexCurveToFamily_overlap.trans
      ((congrArg (fun h : Spec (CommRingCat.of curveOverlapRing) ⟶
        Spec (CommRingCat.of curveOverlapRing) ↦ h ≫ overlapChart genericParameters) hid).trans
        (Category.id_comp _)).symm)
    complexCurveToFamily_overlapOpen_le a

end ComplexCurveIdentification

/-! ## A uniform integer for the geometric side conditions -/

/-- One integer ensures `p > 80`, smooth curve charts, and ordinary residue regularity. -/
def cartierGeometryBadInteger : ℤ :=
  (Nat.factorial 80 : ℤ) * ordinaryResidueBadInteger * curveSmoothBadInteger

theorem cartierGeometryBadInteger_ne_zero : cartierGeometryBadInteger ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero 80))
    ordinaryResidueBadInteger_ne_zero) curveSmoothBadInteger_ne_zero

/-- The geometric exclusions also ensure finite étaleness of the projection fiber. -/
theorem cartierGeometry_good (p : ℕ) [Fact p.Prime]
    (hgood : ¬ (p : ℤ) ∣ cartierGeometryBadInteger) :
    80 < p ∧ (6 : ZMod p) ≠ 0 ∧
      ¬ (p : ℤ) ∣ dPhi_sub_Z.det ∧
      ¬ (p : ℤ) ∣ ordinaryResidueBadInteger ∧
      ¬ (p : ℤ) ∣ curveSmoothBadInteger ∧
      Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) := by
  have hfac : ¬ (p : ℤ) ∣ (Nat.factorial 80 : ℤ) := fun h ↦
    hgood (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger := fun h ↦
    hgood (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hsmooth : ¬ (p : ℤ) ∣ curveSmoothBadInteger := fun h ↦
    hgood (dvd_mul_of_dvd_right h _)
  have h80 : 80 < p := lt_prime_of_not_dvd_factorial 80 p hfac
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro hz
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6) (by omega : 6 < p)
      ((ZMod.natCast_eq_zero_iff 6 p).mp hz)
  obtain ⟨hdet, hetale, _, _⟩ :=
    (Classical.choose_spec exists_ordinary_residue_good_integer).2 p hres
  exact ⟨h80, h6, hdet, hres, hsmooth, hetale⟩

section GeometricReductionAssembly

variable (M : ConcreteSpreadModel) (p : ℕ) [Fact p.Prime]
variable [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
variable (h6 : (6 : ZMod p) ≠ 0) (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger)
variable (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0)

/-- The ordinary comparison determines the twisted comparison with no further spread data. -/
theorem geometricTwistedResidue_eq_traceForm
    (htrace : ∀ a, geometricTraceModP p h6 hres a = M.traceFormModP p hΔp a)
    (a : Fin 33) :
    twistedOverlapResidueModP p
      (frobeniusOverlapFormMap p 3 (twoOpenRepresentativeModP p h6 a).θ₀inf) =
      twistedTraceFormModP M p hΔp a :=
  (geometricTraceModP_frobenius_residue p h6 hres a).trans
    ((congrArg (frobeniusFormMap (GenericFieldModP p) p (PfaffianFieldModP p) 2)
      (htrace a)).trans (twistedTraceFormModP_eq_frobeniusFormMap p M hΔp a).symm)

/-- Assemble a concrete reduction once the geometric comparison and Cartier matrix
relation have been proved. The twisted comparison follows from the ordinary one. -/
def cartierReduction_of_geometric_relation
    (htrace : ∀ a, geometricTraceModP p h6 hres a = M.traceFormModP p hΔp a)
    (C : Matrix (Fin 33) (Fin 33) (GenericFieldModP p)) (hdet : IsUnit C.det)
    (hrelation : ∀ a, etaleCartier (GenericFieldModP p) p 2
      (pfaffianFrobeniusCoordinatesModP p) 2
      ⟨geometricTraceModP p h6 hres a, geometricTraceModP_closed p h6 hres a⟩ =
        ∑ b, C b a • twistedOverlapResidueModP p
          (frobeniusOverlapFormMap p 3 (twoOpenRepresentativeModP p h6 b).θ₀inf)) :
    CartierReduction M p hΔp where
  dimension := 2
  coordinates := pfaffianFrobeniusCoordinatesModP p
  square := inferInstance
  matrix := C
  det_isUnit := hdet
  relation a :=
    (congrArg (etaleCartier (GenericFieldModP p) p 2 (pfaffianFrobeniusCoordinatesModP p) 2)
      (Subtype.ext (htrace a).symm)).trans
      ((hrelation a).trans (Finset.sum_congr rfl fun b _ ↦
        congrArg (fun ω ↦ C b a • ω)
          (geometricTwistedResidue_eq_traceForm M p h6 hres hΔp htrace b)))

end GeometricReductionAssembly

end QcrCartierNonexactSealed

namespace QcrCartierNonexactGlue

open QcrCartierNonexactSealed QcrCartierNonexactFinal QcrCartierTheorem
open QcrCartierSealed QcrCartierFinal QcrCartierCurveModP QcrCartierNonexact
open QcrTraceFormInstance QcrTraceForm QcrPfaffianFamily QcrPfaffianSeed
open QcrCurveIncidence QcrCartierLift QcrEtaleCharts QcrHodgeFrame QcrMonomials
open HodgeComputer.CechDeRham AlgebraicGeometry CategoryTheory
open scoped BigOperators TensorProduct

section MatrixCochains

variable {R : Type} [CommRing R]
variable (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)

/-- The cochain representing one column of a matrix applied to the Griffiths frame. -/
def frameCochain (a : Fin 33) : Cech1Omega3 R F := gamma F (orbitPoly R (B6 a))

theorem frameCochain_closed (a : Fin 33) :
    cechDelta1Omega3 R F hF (frameCochain F a) = 0 := by
  funext ia jb kc
  exact gamma_cech_closed F _ hF
    (numeratorSector_homogeneous _ (frameNumerator_sector a)) ia jb kc

def matrixFrameCochain (C : Matrix (Fin 33) (Fin 33) R) (a : Fin 33) : Cech1Omega3 R F :=
  ∑ b, C b a • frameCochain F b

theorem matrixFrameCochain_closed (C : Matrix (Fin 33) (Fin 33) R) (a : Fin 33) :
    cechDelta1Omega3 R F hF (matrixFrameCochain F C a) = 0 := by
  simp only [matrixFrameCochain, map_sum, map_smul, frameCochain_closed F hF,
    smul_zero, Finset.sum_const_zero]

theorem matrixFrameCochain_class (C : Matrix (Fin 33) (Fin 33) R) (a : Fin 33) :
    mkH1Omega3 (matrixFrameCochain F C a) (matrixFrameCochain_closed F hF C a) =
      ∑ b, C b a • gammaFrameH1 F hF b := by
  let z : Fin 33 → Z1Omega3 R F hF :=
    fun b ↦ ⟨frameCochain F b, frameCochain_closed F hF b⟩
  have hz : (⟨matrixFrameCochain F C a, matrixFrameCochain_closed F hF C a⟩ :
      Z1Omega3 R F hF) = ∑ b, C b a • z b := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    rfl
  change (B1Omega3 R F hF).mkQ _ = _
  rw [hz, map_sum]
  simp only [map_smul]
  rfl

end MatrixCochains

section AmbientCoboundary

variable {R : Type} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
variable (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))

def ambientCartierCochain (a : Fin 33)
    (Λ : ClosedCartierLift F hF (orbitPoly R (B6 a))) : Cech1Omega3 R (frobPoly p F) :=
  Λ.cartierCochain p (numeratorSector_homogeneous _ (frameNumerator_sector a))

/-- A matrix relation in ambient cohomology has an actual coboundary witness
for every choice of the closed lift. -/
theorem ambientCartierMatrix_coboundary
    (C : Matrix (Fin 33) (Fin 33) R) (hC : HasCartierMatrix p F hF hs hτ h2 C)
    (a : Fin 33) (Λ : ClosedCartierLift F hF (orbitPoly R (B6 a))) :
    ∃ ξ : Cech0 R (frobPoly p F) 3,
      cechDelta0 R (frobPoly p F) (frobPoly_homogeneous p hF) 3 ξ =
        ambientCartierCochain p F hF a Λ - matrixFrameCochain (frobPoly p F) C a := by
  have h := hC a
  rw [cartierOnH1_frame, cartierOnH1_eq_of_lift p F hF hs hτ h2 _
    (frameNumerator_sector a) Λ,
    ← matrixFrameCochain_class (frobPoly p F) (frobPoly_homogeneous p hF) C a] at h
  exact (mkH1Omega3_eq_iff _ _ _ _).mp h

end AmbientCoboundary

section CurveCoboundaries

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
variable (t : Fin 42 → L) (F : MvPolynomial (Fin 6) K) (hF : F.IsHomogeneous 6)
variable (hs : SmoothWitness F)
variable (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t)

local notation "sC" => curveStructure (K := K) t
local notation "VC" => curveJacobianCover t F hF hs hcurve

/-- The existing curve pullback with the ambient cochain wrapper retained. -/
def curveThreeCochainPullback : Cech1Omega3 K F →ₗ[K] cechObj sC (VC).open_ 3 1 :=
  curveCechOnePullback t F hF hs hcurve 3

theorem curveThreeCochainPullback_matrixFrame
    (C : Matrix (Fin 33) (Fin 33) K) (a : Fin 33) :
    curveThreeCochainPullback t F hF hs hcurve (matrixFrameCochain F C a) =
      ∑ b, C b a • pullbackGammaOf t F hF hs hcurve (orbitPoly K (B6 b)) := by
  simp only [matrixFrameCochain, map_sum, map_smul]
  rfl

/-- An explicit ambient coboundary remains an explicit coboundary on the
sixty-open curve cover. -/
theorem curveThreeCochainPullback_coboundary
    (c d : Cech1Omega3 K F) (ξ : Cech0 K F 3)
    (hξ : cechDelta0 K F hF 3 ξ = c - d) :
    cechDiff sC (VC).open_ 3 0 (curveCechZeroPullback t F hF hs hcurve 3 ξ) =
      curveThreeCochainPullback t F hF hs hcurve c -
        curveThreeCochainPullback t F hF hs hcurve d := by
  rw [curveCechPullback_coboundary t F hF hs hcurve 3 ξ, hξ]
  exact map_sub (curveThreeCochainPullback t F hF hs hcurve) c d

end CurveCoboundaries

section FrobeniusIncidence

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
variable (p : ℕ) [CharP K p] [Fact p.Prime]
variable (t : Fin 42 → L) (F : MvPolynomial (Fin 6) K)

/-- Frobenius on the ambient coefficients gives the equation of the actual
Frobenius-base-changed incidence curve, including its external base action. -/
theorem frobPoly_mem_incidence
    (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t) :
    MvPolynomial.map (algebraMap K (FrobTwist K p L)) (frobPoly p F) ∈
      incidenceIdeal (fun j ↦ FrobTwist.includeLeft K p L (t j)) := by
  have h := Ideal.mem_map_of_mem
    (MvPolynomial.map (FrobTwist.includeLeft K p L)) hcurve
  rw [Family.map_incidenceIdeal] at h
  convert h using 1
  rw [frobPoly, MvPolynomial.map_map, MvPolynomial.map_map]
  have he : (algebraMap K (FrobTwist K p L)).comp (frobenius K p) =
      (FrobTwist.includeLeft K p L).comp (algebraMap K L) :=
    RingHom.ext fun k ↦ (FrobTwist.includeLeft_algebraMap K p L k).symm
  rw [he]

end FrobeniusIncidence

end QcrCartierNonexactGlue

namespace QcrCartierNonexactComplete

open QcrCartierNonexactGlue QcrCartierNonexactSealed QcrCartierNonexactFinal
open QcrCartierTheorem QcrCartierSealed QcrCartierFinal QcrCartierCurveModP
open QcrCartierNonexact QcrTraceFormInstance QcrTraceForm QcrPfaffianFamily
open QcrPfaffianSeed QcrCurveIncidence QcrCartierLift QcrEtaleCharts
open QcrHodgeFrame QcrMonomials HodgeComputer.CechDeRham
open scoped BigOperators

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
variable (h6 : (6 : ZMod p) ≠ 0)

theorem twistedGenericFModP_mem_incidence :
    MvPolynomial.map (algebraMap (GenericFieldModP p)
      (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p)))
      (frobPoly p (genericFModP p)) ∈ incidenceIdeal (parametersFrobModP p) :=
  frobPoly_mem_incidence p (parametersModP p) (genericFModP p) (genericFModP_mem_incidence p)

/-- The actual Jacobian cover on the Frobenius-base-changed curve. -/
def twistedCurveJacobianCoverModP :
    FinAffineCover (Family.curveScheme (parametersFrobModP p)) :=
  curveJacobianCover (parametersFrobModP p) (frobPoly p (genericFModP p))
    (frobPoly_homogeneous p (genericFModP_homogeneous p))
    (frobPoly_smoothWitness p (genericFModP_smooth p h6))
    (twistedGenericFModP_mem_incidence p)

/-- Pullback from ambient twisted cochains to the actual twisted curve. -/
def twistedCurveThreeCochainPullbackModP :
    Cech1Omega3 (GenericFieldModP p) (frobPoly p (genericFModP p)) →ₗ[GenericFieldModP p]
      cechObj (curveToKFrobModP p) (twistedCurveJacobianCoverModP p h6).open_ 3 1 :=
  curveThreeCochainPullback (parametersFrobModP p) (frobPoly p (genericFModP p))
    (frobPoly_homogeneous p (genericFModP_homogeneous p))
    (frobPoly_smoothWitness p (genericFModP_smooth p h6))
    (twistedGenericFModP_mem_incidence p)

/-- The unconditional ambient Cartier matrix retains its entries and its
invertibility after pullback to the twisted incidence curve. The witness is
a genuine curve zero-cochain whose coboundary is the matrix relation. -/
theorem exists_twistedCurve_cartierMatrix_coboundary
    (q : ℕ) (hq : p = 6 * q + 1) :
    ∃ C : Matrix (Fin 33) (Fin 33) (GenericFieldModP p), IsUnit C.det ∧
      ∀ a : Fin 33,
        ∃ ξ : cechObj (curveToKFrobModP p)
          (twistedCurveJacobianCoverModP p h6).open_ 3 0,
          cechDiff (curveToKFrobModP p) (twistedCurveJacobianCoverModP p h6).open_ 3 0 ξ =
            twistedCurveThreeCochainPullbackModP p h6
              (ambientCartierCochain p (genericFModP p) (genericFModP_homogeneous p) a
                (ambientLiftModP p h6 a)) -
              ∑ b, C b a • twistedCurveThreeCochainPullbackModP p h6
                (frameCochain (frobPoly p (genericFModP p)) b) := by
  obtain ⟨hs, hτ, h2, C, hC, hdet⟩ := exists_genericFModP_cartierMatrix p q hq
  refine ⟨C, hdet, fun a ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := ambientCartierMatrix_coboundary p (genericFModP p)
    (genericFModP_homogeneous p) hs hτ h2 C hC a (ambientLiftModP p h6 a)
  refine ⟨curveCechZeroPullback (parametersFrobModP p) (frobPoly p (genericFModP p))
    (frobPoly_homogeneous p (genericFModP_homogeneous p))
    (frobPoly_smoothWitness p (genericFModP_smooth p h6))
    (twistedGenericFModP_mem_incidence p) 3 ξ, ?_⟩
  have h := curveThreeCochainPullback_coboundary (parametersFrobModP p)
    (frobPoly p (genericFModP p)) (frobPoly_homogeneous p (genericFModP_homogeneous p))
    (frobPoly_smoothWitness p (genericFModP_smooth p h6))
    (twistedGenericFModP_mem_incidence p) _ _ ξ hξ
  change _ = twistedCurveThreeCochainPullbackModP p h6 _ -
    twistedCurveThreeCochainPullbackModP p h6 (matrixFrameCochain _ C a) at h
  exact h.trans (congrArg (fun z ↦ twistedCurveThreeCochainPullbackModP p h6
    (ambientCartierCochain p (genericFModP p) (genericFModP_homogeneous p) a
      (ambientLiftModP p h6 a)) - z)
    (by simp only [matrixFrameCochain, map_sum, map_smul]))

end QcrCartierNonexactComplete
