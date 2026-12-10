import Proposal.QcrMonomials
import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Tactic.Module
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Ambient hypersurface charts for the quadric-contact family

The coordinate order is `X₀, X₁, X₂, Y₀, Y₁, Y₂`. All constructions in this
file are over a commutative ring; numerical invertibility is stated explicitly.

The results below construct affine charts and pairwise restrictions, smooth presentations,
local residue generators, an explicit universal smooth-frame localization, signed
polynomial symmetries, global residue-form gluing, hypersurface global-section descent
(`H⁰(X_F, O_X) = R`), and global top-character vanishing under `τ`.
-/

set_option autoImplicit false

noncomputable section

namespace QcrEtaleCharts

open MvPolynomial QcrMonomials
open scoped BigOperators

universe u

abbrev ChartIdx := {p : Fin 6 × Fin 6 // p.1 ≠ p.2}

theorem card_chartIdx : Fintype.card ChartIdx = 30 := by decide

/-- Coordinates remaining after setting coordinate `a` equal to one. -/
abbrev AffineCoord (a : Fin 6) := {k : Fin 6 // k ≠ a}

/-- The four independent coordinates on a Jacobian chart. -/
abbrev EtaleCoord (ia : ChartIdx) := {k : Fin 6 // k ≠ ia.1.2 ∧ k ≠ ia.1.1}

theorem card_affineCoord (a : Fin 6) : Fintype.card (AffineCoord a) = 5 := by
  fin_cases a <;> decide

theorem card_etaleCoord (ia : ChartIdx) : Fintype.card (EtaleCoord ia) = 4 := by
  rcases ia with ⟨⟨i, a⟩, h⟩
  fin_cases i <;> fin_cases a <;> first | contradiction | decide +revert

variable {R : Type u} [CommRing R]

/-- Dehomogenization is substitution, with no division in the base ring. -/
def dehomog (a : Fin 6) :
    MvPolynomial (Fin 6) R →ₐ[R] MvPolynomial (AffineCoord a) R :=
  aeval fun k ↦ if h : k = a then 1 else X ⟨k, h⟩

@[simp] theorem dehomog_X_self (a : Fin 6) : dehomog a (X a : MvPolynomial (Fin 6) R) = 1 :=
  by simp [dehomog]

@[simp] theorem dehomog_X_ne (a : Fin 6) (k : AffineCoord a) :
    dehomog a (X k.1 : MvPolynomial (Fin 6) R) = X k := by
  simp [dehomog, k.2]

theorem dehomog_pderiv (a : Fin 6) (k : AffineCoord a)
    (F : MvPolynomial (Fin 6) R) :
    pderiv k (dehomog a F) = dehomog a (pderiv k.1 F) := by
  have hx (j : Fin 6) : pderiv k (dehomog a (X j : MvPolynomial (Fin 6) R)) =
      dehomog a (pderiv k.1 (X j)) := by
    by_cases hja : j = a
    · subst j
      simp [dehomog, k.2]
    · by_cases hjk : j = k.1
      · subst j
        simp [dehomog, k.2]
      · simp [dehomog, hja, hjk, Subtype.ext_iff]
  induction F using MvPolynomial.induction_on with
  | C r => simp [dehomog]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP => simp only [map_mul, map_add, pderiv_mul, hP, hx]

/-- The ordinary affine hypersurface chart. -/
abbrev chartRing (F : MvPolynomial (Fin 6) R) (a : Fin 6) :=
  MvPolynomial (AffineCoord a) R ⧸ Ideal.span {dehomog a F}

def chartMap (F : MvPolynomial (Fin 6) R) (a : Fin 6) :
    MvPolynomial (AffineCoord a) R →ₐ[R] chartRing F a :=
  Ideal.Quotient.mkₐ R _

def dehomogPart (a i : Fin 6) (F : MvPolynomial (Fin 6) R) : chartRing F a :=
  chartMap F a (dehomog a (pderiv i F))

/-- Invert the selected partial derivative in the affine hypersurface ring. -/
abbrev etaleChartRing (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :=
  Localization.Away (dehomogPart ia.1.2 ia.1.1 F)

def etaleChartMap (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    MvPolynomial (AffineCoord ia.1.2) R →ₐ[R] etaleChartRing F ia :=
  (IsScalarTower.toAlgHom R (chartRing F ia.1.2) (etaleChartRing F ia)).comp
    (chartMap F ia.1.2)

/-- The coordinate map from the four-variable polynomial algebra. -/
def etaleCoordinateMap (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    MvPolynomial (EtaleCoord ia) R →ₐ[R] etaleChartRing F ia :=
  aeval fun k ↦ etaleChartMap F ia (X ⟨k.1, k.2.1⟩)

theorem chart_equation (F : MvPolynomial (Fin 6) R) (a : Fin 6) :
    chartMap F a (dehomog a F) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem etaleChart_equation (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    etaleChartMap F ia (dehomog ia.1.2 F) = 0 := by
  simp [etaleChartMap, chart_equation]

theorem etaleChart_partial_isUnit (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    IsUnit (etaleChartMap F ia (dehomog ia.1.2 (pderiv ia.1.1 F))) :=
  IsLocalization.Away.algebraMap_isUnit (dehomogPart ia.1.2 ia.1.1 F)

/-- A one-relation affine hypersurface presentation, selecting its Jacobian coordinate. -/
def chartPrePresentation (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Algebra.PreSubmersivePresentation R (chartRing F ia.1.2) (AffineCoord ia.1.2) Unit :=
  (Algebra.PreSubmersivePresentation.naive
    (v := fun _ : Unit ↦ dehomog ia.1.2 F)
    (fun _ ↦ ⟨ia.1.1, ia.2⟩) (Function.injective_of_subsingleton _)).ofAlgEquiv
      (Ideal.quotientEquivAlgOfEq R (by simp))

theorem chartPrePresentation_jacobian (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    (chartPrePresentation F ia).jacobian = dehomogPart ia.1.2 ia.1.1 F := by
  unfold chartPrePresentation
  rw [Algebra.PreSubmersivePresentation.jacobian_ofAlgEquiv,
    Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
    Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
  rw [dehomog_pderiv]
  rfl

/-- The localized hypersurface has six generators and two relations, with invertible Jacobian. -/
def chartSmoothPresentation (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Algebra.SubmersivePresentation R (etaleChartRing F ia)
      (Unit ⊕ AffineCoord ia.1.2) (Unit ⊕ Unit) where
  toPreSubmersivePresentation :=
    (Algebra.PreSubmersivePresentation.localizationAway (etaleChartRing F ia)
      (dehomogPart ia.1.2 ia.1.1 F)).comp (chartPrePresentation F ia)
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      chartPrePresentation_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit _).mul
      (IsLocalization.Away.algebraMap_isUnit _)

theorem chartSmoothPresentation_dimension (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    (chartSmoothPresentation F ia).dimension = 4 := by
  simp [Algebra.Presentation.dimension, Nat.card_eq_fintype_card]

theorem etaleChart_standardSmooth (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Algebra.IsStandardSmoothOfRelativeDimension 4 R (etaleChartRing F ia) :=
  (chartSmoothPresentation F ia).isStandardSmoothOfRelativeDimension
    (chartSmoothPresentation_dimension F ia)

def chartIndependentVar (ia : ChartIdx) (k : EtaleCoord ia) : Unit ⊕ AffineCoord ia.1.2 :=
  .inr ⟨k.1, k.2.1⟩

theorem chartIndependentVar_injective (ia : ChartIdx) :
    Function.Injective (chartIndependentVar ia) := by
  intro k l h
  exact Subtype.ext (congrArg (fun v ↦ v.1) (Sum.inr.inj h))

theorem chartIndependentVar_complement (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    IsCompl (Set.range (chartIndependentVar ia))
      (Set.range (chartSmoothPresentation F ia).map) := by
  have he : Set.range (chartIndependentVar ia) =
      (Set.range (chartSmoothPresentation F ia).map)ᶜ := by
    ext v
    change (∃ k : EtaleCoord ia, Sum.inr (⟨k.1, k.2.1⟩ : AffineCoord ia.1.2) = v) ↔
      ¬ ∃ u : Unit ⊕ Unit,
        Sum.elim (fun _ : Unit ↦ Sum.inl ())
          (fun _ : Unit ↦ Sum.inr (⟨ia.1.1, ia.2⟩ : AffineCoord ia.1.2)) u = v
    rcases v with u | k
    · cases u
      simp
    · simp only [Sum.exists, Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, exists_false,
        false_or, Sum.inr.injEq, exists_const]
      constructor
      · rintro ⟨l, hl⟩ heq
        exact l.2.2 (congrArg Subtype.val hl |>.trans (congrArg Subtype.val heq).symm)
      · intro hk
        refine ⟨⟨k.1, k.2, ?_⟩, rfl⟩
        intro heq
        exact hk (Subtype.ext heq.symm)
  rw [he]
  exact isCompl_compl.symm

/-- The four independent coordinate differentials form an actual Kähler basis. -/
def chartKaehlerBasis (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Module.Basis (EtaleCoord ia) (etaleChartRing F ia)
      (KaehlerDifferential R (etaleChartRing F ia)) :=
  (chartSmoothPresentation F ia).basisKaehlerOfIsCompl
    (chartIndependentVar_injective ia) (chartIndependentVar_complement F ia)

theorem chartKaehlerBasis_apply (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (k : EtaleCoord ia) :
    chartKaehlerBasis F ia k = KaehlerDifferential.D R (etaleChartRing F ia)
      (etaleChartMap F ia (X ⟨k.1, k.2.1⟩)) := by
  rw [chartKaehlerBasis, Algebra.SubmersivePresentation.basisKaehlerOfIsCompl_apply]
  rfl

def chartTopIndex (ia : ChartIdx) : Set.powersetCard (EtaleCoord ia) 4 :=
  ⟨Finset.univ, by simp [card_etaleCoord]⟩

theorem chartTopIndex_unique (ia : ChartIdx) (s : Set.powersetCard (EtaleCoord ia) 4) :
    s = chartTopIndex ia := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card s.1 (s.2.trans (card_etaleCoord ia).symm)

def chartTopBasis (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Module.Basis (Set.powersetCard (EtaleCoord ia) 4) (etaleChartRing F ia)
      (HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4) :=
  (chartKaehlerBasis F ia).exteriorPower 4

def chartVolume (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4 :=
  chartTopBasis F ia (chartTopIndex ia)

/-- The position of `i` in the ordered affine coordinates omitting `a`, together with
the sign of the `a`-summand in the homogeneous projective volume form. -/
def residueSignExponent (ia : ChartIdx) : ℕ :=
  ia.1.2.val + ia.1.1.val - if ia.1.2 < ia.1.1 then 1 else 0

def chartResidueUnit (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    (etaleChartRing F ia)ˣ :=
  (-1) ^ residueSignExponent ia * (etaleChart_partial_isUnit F ia).unit⁻¹

/-- The local adjunction form: signed inverse partial times the four coordinate differentials. -/
def omegaCYChart (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4 :=
  chartResidueUnit F ia • chartVolume F ia

private theorem unique_scalar_of_singleton_basis {A M I : Type*}
    [CommRing A] [AddCommGroup M] [Module A M] (b : Module.Basis I A M)
    (i : I) (hi : ∀ j : I, j = i) (v : M) : ∃! c : A, v = c • b i := by
  refine ⟨b.repr v i, ?_, ?_⟩
  · apply b.repr.injective
    ext j
    rw [hi j]
    simp
  · intro c hc
    have h := congrArg (fun w ↦ b.repr w i) hc.symm
    simpa using h

/-- Every local top form is uniquely a function times the explicit local residue form. -/
theorem omegaCYChart_unique (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (w : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4) :
    ∃! c : etaleChartRing F ia, w = c • omegaCYChart F ia := by
  let b := (chartTopBasis F ia).unitsSMul (fun _ ↦ chartResidueUnit F ia)
  simpa only [b, Module.Basis.unitsSMul_apply, omegaCYChart, chartVolume] using
    unique_scalar_of_singleton_basis b (chartTopIndex ia) (chartTopIndex_unique ia) w

/-- Coordinates on the affine chart, including its distinguished coordinate `1`. -/
def chartCoord (F : MvPolynomial (Fin 6) R) (a k : Fin 6) : chartRing F a :=
  chartMap F a (dehomog a (X k))

@[simp] theorem chartCoord_self (F : MvPolynomial (Fin 6) R) (a : Fin 6) :
    chartCoord F a a = 1 := by simp [chartCoord]

theorem chartCoord_eval (F P : MvPolynomial (Fin 6) R) (a : Fin 6) :
    aeval (chartCoord F a) P = chartMap F a (dehomog a P) := by
  have he : aeval (chartCoord F a) = (chartMap F a).comp (dehomog a) := by
    ext k
    simp [chartCoord]
  exact congrArg (fun f : MvPolynomial (Fin 6) R →ₐ[R] chartRing F a ↦ f P) he

section Normalization

variable {A : Type*} [CommRing A] [Algebra R A]

/-- Evaluation after normalizing the homogeneous coordinate `b` to one. -/
def normalizedEval (b : Fin 6) (z : Fin 6 → A) (v : Aˣ) :
    MvPolynomial (AffineCoord b) R →ₐ[R] A :=
  aeval fun k ↦ (↑v⁻¹ : A) * z k.1

theorem normalizedEval_dehomog (b : Fin 6) (z : Fin 6 → A) (v : Aˣ)
    (hv : z b = v) (P : MvPolynomial (Fin 6) R) {d : ℕ} (hP : P.IsHomogeneous d) :
    normalizedEval b z v (dehomog b P) = (↑v⁻¹ : A) ^ d * aeval z P := by
  have he : (normalizedEval (R := R) b z v).comp (dehomog b) =
      aeval ((↑v⁻¹ : A) • z) := by
    ext k
    by_cases hk : k = b
    · subst k
      simp [normalizedEval, hv]
    · simp [normalizedEval, dehomog, hk]
  change ((normalizedEval b z v).comp (dehomog b)) P = _
  rw [he]
  simpa only [aeval_def, eval_map] using
    (hP.map (algebraMap R A)).eval_smul (↑v⁻¹ : A) z

end Normalization

/-- The intersection, expressed in the left affine coordinates. -/
abbrev overlapRing (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :=
  Localization.Away
    (dehomogPart ia.1.2 ia.1.1 F *
      (chartCoord F ia.1.2 jb.1.2 * dehomogPart ia.1.2 jb.1.1 F))

def overlapBase (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    chartRing F ia.1.2 →ₐ[R] overlapRing F ia jb :=
  IsScalarTower.toAlgHom R _ _

def overlapCoord (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) (k : Fin 6) :
    overlapRing F ia jb := overlapBase F ia jb (chartCoord F ia.1.2 k)

theorem overlap_units (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    IsUnit (overlapBase F ia jb (dehomogPart ia.1.2 ia.1.1 F)) ∧
    IsUnit (overlapCoord F ia jb jb.1.2) ∧
    IsUnit (overlapBase F ia jb (dehomogPart ia.1.2 jb.1.1 F)) := by
  have h := IsLocalization.Away.algebraMap_isUnit
    (S := overlapRing F ia jb)
    (dehomogPart ia.1.2 ia.1.1 F *
      (chartCoord F ia.1.2 jb.1.2 * dehomogPart ia.1.2 jb.1.1 F))
  change IsUnit (algebraMap _ _ _) ∧ IsUnit (algebraMap _ _ _) ∧
    IsUnit (algebraMap _ _ _)
  simpa only [map_mul, IsUnit.mul_iff, and_assoc] using h

/-- Restriction from the left Jacobian chart. -/
def resLeft (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    etaleChartRing F ia →ₐ[R] overlapRing F ia jb :=
  IsLocalization.Away.liftAlgHom (dehomogPart ia.1.2 ia.1.1 F)
    (f := overlapBase F ia jb) (overlap_units F ia jb).1

theorem overlapCoord_eval (F P : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    aeval (overlapCoord F ia jb) P =
      overlapBase F ia jb (chartMap F ia.1.2 (dehomog ia.1.2 P)) := by
  have he : aeval (overlapCoord F ia jb) =
      (overlapBase F ia jb).comp (aeval (chartCoord F ia.1.2)) := by
    ext k
    simp [overlapCoord]
  rw [show aeval (overlapCoord F ia jb) P =
    overlapBase F ia jb (aeval (chartCoord F ia.1.2) P) from congrArg (fun f ↦ f P) he,
    chartCoord_eval]

def overlapScale (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    (overlapRing F ia jb)ˣ := (overlap_units F ia jb).2.1.unit

def overlapNormalizedEval (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    MvPolynomial (AffineCoord jb.1.2) R →ₐ[R] overlapRing F ia jb :=
  normalizedEval jb.1.2 (overlapCoord F ia jb) (overlapScale F ia jb)

theorem overlapNormalized_equation (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx) :
    overlapNormalizedEval F ia jb (dehomog jb.1.2 F) = 0 := by
  rw [overlapNormalizedEval, normalizedEval_dehomog _ _ _
    (by simp [overlapScale]) _ hF, overlapCoord_eval, chart_equation, map_zero, mul_zero]

def overlapRightBase (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb : ChartIdx) : chartRing F jb.1.2 →ₐ[R] overlapRing F ia jb :=
  Ideal.Quotient.liftₐ _ (overlapNormalizedEval F ia jb)
    (fun _ hx ↦ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (show dehomog jb.1.2 F ∈ RingHom.ker (overlapNormalizedEval F ia jb).toRingHom
        from overlapNormalized_equation F hF ia jb)) :
      Ideal.span {dehomog jb.1.2 F} ≤
        RingHom.ker (overlapNormalizedEval F ia jb).toRingHom) hx)

theorem overlapRight_partial_isUnit (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx) :
    IsUnit (overlapRightBase F hF ia jb (dehomogPart jb.1.2 jb.1.1 F)) := by
  change IsUnit (overlapNormalizedEval F ia jb (dehomog jb.1.2 (pderiv jb.1.1 F)))
  rw [overlapNormalizedEval, normalizedEval_dehomog _ _ _
    (by simp [overlapScale]) _ hF.pderiv, overlapCoord_eval]
  exact ((overlapScale F ia jb)⁻¹.isUnit.pow 5).mul (overlap_units F ia jb).2.2

/-- Restriction from the right chart includes the projective coordinate change. -/
def resRight (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) (ia jb : ChartIdx) :
    etaleChartRing F jb →ₐ[R] overlapRing F ia jb :=
  IsLocalization.Away.liftAlgHom (dehomogPart jb.1.2 jb.1.1 F)
    (f := overlapRightBase F hF ia jb) (overlapRight_partial_isUnit F hF ia jb)

theorem resLeft_apply (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (P : MvPolynomial (AffineCoord ia.1.2) R) :
    resLeft F ia jb (etaleChartMap F ia P) = overlapBase F ia jb (chartMap F ia.1.2 P) := by
  exact IsLocalization.Away.lift_eq _ (overlap_units F ia jb).1 _

theorem resRight_apply (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb : ChartIdx) (P : MvPolynomial (AffineCoord jb.1.2) R) :
    resRight F hF ia jb (etaleChartMap F jb P) = overlapNormalizedEval F ia jb P := by
  rw [resRight, etaleChartMap, AlgHom.comp_apply]
  change IsLocalization.Away.lift _ (overlapRight_partial_isUnit F hF ia jb)
    (algebraMap _ _ _) = _
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem etaleChart_hom_ext {A : Type*} [CommRing A] [Algebra R A]
    (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (f g : etaleChartRing F ia →ₐ[R] A)
    (h : ∀ k : AffineCoord ia.1.2,
      f (etaleChartMap F ia (X k)) = g (etaleChartMap F ia (X k))) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (dehomogPart ia.1.2 ia.1.1 F))
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  exact h

/-- The Jacobian ideal, without choosing a discriminant polynomial. -/
def jacobianIdeal (F : MvPolynomial (Fin 6) R) : Ideal (MvPolynomial (Fin 6) R) :=
  Ideal.span (Set.range fun i : Fin 6 ↦ pderiv i F)

/-- An explicit homogeneous Nullstellensatz witness for smoothness. -/
def SmoothWitness (F : MvPolynomial (Fin 6) R) : Prop :=
  ∃ N : ℕ, ∀ k : Fin 6, X k ^ N ∈ jacobianIdeal F

/-- Pointwise completeness of the thirty opens. The prime need not be homogeneous. -/
theorem exists_chart_of_prime (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (P : Ideal (MvPolynomial (Fin 6) R)) [P.IsPrime]
    (hFP : F ∈ P) (hproj : ∃ k : Fin 6, X k ∉ P) :
    ∃ ia : ChartIdx, X ia.1.2 * pderiv ia.1.1 F ∉ P := by
  obtain ⟨k, hk⟩ := hproj
  have hj : ¬ ∀ i : Fin 6, pderiv i F ∈ P := by
    intro h
    obtain ⟨N, hN⟩ := hs
    have hle : jacobianIdeal F ≤ P := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
    exact hk ((inferInstance : P.IsPrime).mem_of_pow_mem N (hle (hN k)))
  obtain ⟨i, hi⟩ := not_forall.mp hj
  by_cases ha : ∃ a : Fin 6, a ≠ i ∧ X a ∉ P
  · obtain ⟨a, hai, ha⟩ := ha
    exact ⟨⟨(i, a), Ne.symm hai⟩,
      fun h ↦ ((inferInstance : P.IsPrime).mem_or_mem h).elim ha hi⟩
  · have hz : ∀ a : Fin 6, a ≠ i → X a ∈ P := by
      intro a hai
      by_contra h
      exact ha ⟨a, hai, h⟩
    have hsum : ∑ a ∈ Finset.univ.erase i, X a * pderiv a F ∈ P :=
      P.sum_mem fun a ha ↦ P.mul_mem_right _ (hz a (Finset.mem_erase.mp ha).1)
    have he : X i * pderiv i F ∈ P := by
      have hEuler : ∑ a : Fin 6, X a * pderiv a F ∈ P := by
        rw [hF.sum_X_mul_pderiv]
        exact P.nsmul_mem hFP 6
      have heq := Finset.sum_erase_add (Finset.univ (α := Fin 6))
        (fun a ↦ X a * pderiv a F) (Finset.mem_univ i)
      rw [← heq] at hEuler
      exact (P.add_mem_iff_right hsum).mp hEuler
    have hxi : X i ∈ P := ((inferInstance : P.IsPrime).mem_or_mem he).resolve_right hi
    apply (hk ?_).elim
    by_cases hki : k = i
    · simpa [hki] using hxi
    · exact hz k hki

/-- Representatives of the four additional degree-six exchange orbits. -/
def extraMonomial : Fin 4 → Tuple :=
  ![![5, 0, 0, 1, 0, 0], ![0, 5, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 5], ![0, 0, 5, 0, 0, 1]]

abbrev NumeratorIdx := Fin 33 ⊕ Fin 4

def numeratorTuple : NumeratorIdx → Tuple := Sum.elim B6 extraMonomial

theorem card_numeratorIdx : Fintype.card NumeratorIdx = 37 := by decide

theorem numeratorTuple_injective : Function.Injective numeratorTuple := by decide +kernel

theorem numeratorTuple_canonical : ∀ e, canonical (numeratorTuple e) = numeratorTuple e :=
  by decide +kernel

theorem numeratorTuple_degree : ∀ e, totalDeg (numeratorTuple e) = 6 := by decide +kernel

theorem numeratorTuple_odd : ∀ e, yParity (numeratorTuple e) = 1 := by decide +kernel

theorem numeratorTuple_pairedEven : ∀ e, pairedEven (numeratorTuple e) := by decide +kernel

theorem numeratorTuple_mem_orbit_iff (i j : NumeratorIdx) :
    numeratorTuple i ∈ orbitFinset (numeratorTuple j) ↔ i = j := by
  constructor
  · intro h
    apply numeratorTuple_injective
    exact (numeratorTuple_canonical i).symm.trans
      ((canonical_of_mem h).trans (numeratorTuple_canonical j))
  · rintro rfl
    simp [orbitFinset]

theorem orbitPoly_coeff (a b : Tuple) :
    (orbitPoly R a).coeff (toExp b) = if b ∈ orbitFinset a then 1 else 0 := by
  simp [orbitPoly, coeff_monomial, toExp_injective.eq_iff, eq_comm]

theorem numeratorOrbit_coeff (i j : NumeratorIdx) :
    (orbitPoly R (numeratorTuple j)).coeff (toExp (numeratorTuple i)) =
      if i = j then 1 else 0 := by
  simp only [orbitPoly_coeff, numeratorTuple_mem_orbit_iff]

/-- The 33 bounded orbits and four extra orbits are independent over every base ring. -/
theorem numeratorOrbit_linearIndependent :
    LinearIndependent R (fun i : NumeratorIdx ↦ orbitPoly R (numeratorTuple i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hi := congrArg (fun P : MvPolynomial (Fin 6) R ↦
    P.coeff (toExp (numeratorTuple i))) hc
  simpa only [coeff_sum, smul_eq_C_mul, coeff_C_mul, numeratorOrbit_coeff,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hi

/-- Relations in the numerator character sector, in the order of the extra orbits. -/
def jacobianRelation (F : MvPolynomial (Fin 6) R) : Fin 4 → MvPolynomial (Fin 6) R :=
  ![X 0 * pderiv 3 F + X 3 * pderiv 0 F,
    X 1 * pderiv 4 F + X 4 * pderiv 1 F,
    X 2 * pderiv 5 F, X 5 * pderiv 2 F]

def frameMinorMat (F : MvPolynomial (Fin 6) R) : Matrix (Fin 4) (Fin 4) R :=
  fun r c ↦ (jacobianRelation F r).coeff (toExp (extraMonomial c))

def frameMinorDet (F : MvPolynomial (Fin 6) R) : R := (frameMinorMat F).det

theorem pderiv_fermat (i : Fin 6) :
    pderiv i (fermatF R) = C (6 : R) * X i ^ 5 := by
  simp [fermatF, Pi.single_apply, mul_ite, map_ofNat]

private theorem fermat_pair (i j : Fin 6) :
    X i * pderiv j (fermatF R) =
      C (6 : R) * monomial (Finsupp.single i 1 + Finsupp.single j 5) 1 := by
  rw [pderiv_fermat, monomial_add_single, ← X_pow_eq_monomial, pow_one]
  ring

theorem frameMinorMat_fermat :
    frameMinorMat (fermatF R) = 6 • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [frameMinorMat, jacobianRelation, fermat_pair, extraMonomial,
      coeff_C_mul, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ]

theorem frameMinorDet_fermat : frameMinorDet (fermatF R) = (6 : R) ^ 4 := by
  rw [frameMinorDet, frameMinorMat_fermat]
  have he : 6 • (1 : Matrix (Fin 4) (Fin 4) R) = (6 : R) • 1 := by
    ext i j
    simp [nsmul_eq_mul]
  rw [he, Matrix.det_smul]
  simp

theorem frameMinorDet_fermat_isUnit (h6 : IsUnit (6 : R)) :
    IsUnit (frameMinorDet (fermatF R)) := by
  rw [frameMinorDet_fermat]
  exact h6.pow 4

theorem smoothWitness_fermat (h6 : IsUnit (6 : R)) : SmoothWitness (fermatF R) := by
  refine ⟨5, fun k ↦ ?_⟩
  have h : C (6 : R) * X k ^ 5 ∈ jacobianIdeal (fermatF R) := by
    rw [← pderiv_fermat]
    exact Ideal.subset_span ⟨k, rfl⟩
  exact (Submodule.smul_mem_iff_of_isUnit _ (h6.map C)).mp h

theorem jacobianRelation_mem (F : MvPolynomial (Fin 6) R) (r : Fin 4) :
    jacobianRelation F r ∈ jacobianIdeal F := by
  have hp (i j : Fin 6) : X i * pderiv j F ∈ jacobianIdeal F :=
    (jacobianIdeal F).mul_mem_left _ (Ideal.subset_span ⟨j, rfl⟩)
  fin_cases r
  · exact (jacobianIdeal F).add_mem (hp 0 3) (hp 3 0)
  · exact (jacobianIdeal F).add_mem (hp 1 4) (hp 4 1)
  · exact hp 2 5
  · exact hp 5 2

theorem jacobianRelation_map {S : Type*} [CommRing S] (f : R →+* S)
    (F : MvPolynomial (Fin 6) R) (r : Fin 4) :
    jacobianRelation (map f F) r = map f (jacobianRelation F r) := by
  fin_cases r <;> simp [jacobianRelation, pderiv_map]

theorem frameMinorMat_map {S : Type*} [CommRing S] (f : R →+* S)
    (F : MvPolynomial (Fin 6) R) :
    frameMinorMat (map f F) = (frameMinorMat F).map f := by
  ext r c
  simp [frameMinorMat, jacobianRelation_map, coeff_map]

theorem frameMinorDet_map {S : Type*} [CommRing S] (f : R →+* S)
    (F : MvPolynomial (Fin 6) R) :
    frameMinorDet (map f F) = f (frameMinorDet F) := by
  rw [frameMinorDet, frameMinorMat_map]
  exact (f.map_det (frameMinorMat F)).symm

/-- Inverting the minor eliminates exactly the four extra coefficients. -/
theorem exists_clear_extra (F P : MvPolynomial (Fin 6) R)
    (h : IsUnit (frameMinorDet F)) :
    ∃ c : Fin 4 → R, ∀ j : Fin 4,
      (P - ∑ r : Fin 4, C (c r) * jacobianRelation F r).coeff
        (toExp (extraMonomial j)) = 0 := by
  have hu : IsUnit (frameMinorMat F).transpose :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by simpa [frameMinorDet] using h)
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu
    (fun j ↦ P.coeff (toExp (extraMonomial j)))
  refine ⟨c, fun j ↦ ?_⟩
  have hj := congrFun hc j
  simp only [coeff_sub, coeff_sum, coeff_C_mul]
  exact sub_eq_zero.mpr (by
    simpa [Matrix.mulVec, dotProduct, frameMinorMat, mul_comm] using hj.symm)

/-- The frame factor is a polynomial in the forty parameters. -/
def universalFrameFactor (R : Type u) [CommRing R] : MvPolynomial (Fin 40) R :=
  frameMinorDet (universalF R)

theorem universalFrameFactor_fermat :
    eval (fermatPoint R) (universalFrameFactor R) = (6 : R) ^ 4 := by
  rw [universalFrameFactor, ← frameMinorDet_map, map_universalF_fermat, frameMinorDet_fermat]

/-- The frame localization; a smoothness factor can subsequently be inverted as well. -/
abbrev FrameLocalizedBase (R : Type u) [CommRing R] :=
  Localization.Away (universalFrameFactor R)

theorem universalFrameFactor_isUnit :
    IsUnit (algebraMap (MvPolynomial (Fin 40) R) (FrameLocalizedBase R)
      (universalFrameFactor R)) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- Fermat specialization extends over the frame localization over every base with `6` a unit. -/
def frameFermatSpecialization (h6 : IsUnit (6 : R)) : FrameLocalizedBase R →+* R :=
  IsLocalization.Away.lift (universalFrameFactor R)
    (g := eval (fermatPoint R)) (by rw [universalFrameFactor_fermat]; exact h6.pow 4)

/-! ## An explicit smoothness factor -/

/-- All degree-25 monomials. Every such monomial is divisible by some `xᵢ⁵`. -/
abbrev SmoothIdx := {e : Fin 6 → Fin 26 // ∑ k : Fin 6, (e k).val = 25}

/-- Keep the large finite monomial index symbolic in matrix proofs. -/
noncomputable instance smoothIdxFintype : Fintype SmoothIdx := Fintype.ofFinite SmoothIdx

def smoothExponent (e : SmoothIdx) : Exp := toExp (fun k ↦ (e.1 k).val)

theorem smoothExponent_degree (e : SmoothIdx) : (smoothExponent e).degree = 25 := by
  simpa [smoothExponent, Finsupp.degree_eq_sum] using e.2

theorem smoothExponent_injective : Function.Injective smoothExponent := by
  intro e f hef
  apply Subtype.ext
  funext k
  exact Fin.ext (congrArg (fun m : Exp ↦ m k) hef)

theorem smooth_pivot_exists (e : SmoothIdx) : ∃ k : Fin 6, 5 ≤ smoothExponent e k := by
  by_contra h
  have hb : ∀ k : Fin 6, smoothExponent e k ≤ 4 := by
    intro k
    have : ¬ 5 ≤ smoothExponent e k := fun hk ↦ h ⟨k, hk⟩
    omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ hb k)
  rw [← Finsupp.degree_eq_sum, smoothExponent_degree] at hs
  norm_num at hs

def smoothPivot (e : SmoothIdx) : Fin 6 := Classical.choose (smooth_pivot_exists e)

theorem smoothPivot_le (e : SmoothIdx) :
    Finsupp.single (smoothPivot e) 5 ≤ smoothExponent e := by
  exact Finsupp.single_le_iff.mpr (Classical.choose_spec (smooth_pivot_exists e))

def macaulayColumn (F : MvPolynomial (Fin 6) R) (e : SmoothIdx) :
    MvPolynomial (Fin 6) R :=
  monomial (smoothExponent e - Finsupp.single (smoothPivot e) 5) 1 *
    pderiv (smoothPivot e) F

theorem macaulayColumn_homogeneous (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (e : SmoothIdx) : (macaulayColumn F e).IsHomogeneous 25 := by
  have hd : (smoothExponent e - Finsupp.single (smoothPivot e) 5).degree = 20 := by
    have h := congrArg Finsupp.degree (tsub_add_cancel_of_le (smoothPivot_le e))
    simp only [map_add, Finsupp.degree_single, smoothExponent_degree] at h
    omega
  exact (isHomogeneous_monomial (1 : R) hd).mul hF.pderiv

def macaulayMat (F : MvPolynomial (Fin 6) R) : Matrix SmoothIdx SmoothIdx R :=
  fun e f ↦ (macaulayColumn F f).coeff (smoothExponent e)

def smoothFactor (F : MvPolynomial (Fin 6) R) : R := (macaulayMat F).det

theorem macaulayColumn_fermat (e : SmoothIdx) :
    macaulayColumn (fermatF R) e = C (6 : R) * monomial (smoothExponent e) 1 := by
  rw [macaulayColumn, pderiv_fermat, mul_left_comm, X_pow_eq_monomial,
    monomial_mul_monomial, tsub_add_cancel_of_le (smoothPivot_le e), one_mul]

theorem macaulayMat_fermat :
    macaulayMat (fermatF R) = (6 : R) • (1 : Matrix SmoothIdx SmoothIdx R) := by
  ext e f
  simp [macaulayMat, macaulayColumn_fermat, coeff_C_mul, coeff_monomial,
    smoothExponent_injective.eq_iff, Matrix.one_apply, eq_comm]

theorem smoothFactor_fermat :
    smoothFactor (fermatF R) = (6 : R) ^ Fintype.card SmoothIdx := by
  simp [smoothFactor, macaulayMat_fermat]

theorem smoothExponent_surjective (m : Exp) (hm : m.degree = 25) :
    ∃ e : SmoothIdx, smoothExponent e = m := by
  have hb (k : Fin 6) : m k < 26 := by
    have h : m k ≤ ∑ j : Fin 6, m j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    rw [← Finsupp.degree_eq_sum, hm] at h
    omega
  refine ⟨⟨fun k ↦ ⟨m k, hb k⟩, by simpa [Finsupp.degree_eq_sum] using hm⟩, ?_⟩
  ext k
  rfl

/-- Invertibility of the explicit Macaulay minor gives the homogeneous Jacobian witness. -/
theorem homogeneous_mem_jacobian (F P : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 25) (hu : IsUnit (smoothFactor F)) :
    P ∈ jacobianIdeal F := by
  have hm : IsUnit (macaulayMat F) := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hm
    (fun e ↦ P.coeff (smoothExponent e))
  let Q : MvPolynomial (Fin 6) R := ∑ e : SmoothIdx, C (c e) * macaulayColumn F e
  have hcoeff (m : Exp) : Q.coeff m =
      ∑ e : SmoothIdx, c e * (macaulayColumn F e).coeff m := by
    simp only [Q, coeff_sum, coeff_C_mul]
  have hQ : Q.IsHomogeneous 25 :=
    IsHomogeneous.sum _ _ _ (fun e _ ↦ (macaulayColumn_homogeneous F hF e).C_mul _)
  have heq : Q = P := by
    ext m
    by_cases hd : m.degree = 25
    · obtain ⟨e, rfl⟩ := smoothExponent_surjective m hd
      have he := congrFun hc e
      rw [hcoeff]
      simpa only [Matrix.mulVec, dotProduct, macaulayMat, mul_comm] using he
    · rw [hQ.coeff_eq_zero hd, hP.coeff_eq_zero hd]
  rw [← heq]
  apply (jacobianIdeal F).sum_mem
  intro e _
  apply (jacobianIdeal F).mul_mem_left
  exact (jacobianIdeal F).mul_mem_left _ (Ideal.subset_span ⟨smoothPivot e, rfl⟩)

theorem smoothWitness_of_isUnit_smoothFactor (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hu : IsUnit (smoothFactor F)) : SmoothWitness F := by
  exact ⟨25, fun k ↦ homogeneous_mem_jacobian F (X k ^ 25) hF
    (isHomogeneous_X_pow k 25) hu⟩

theorem macaulayColumn_map {S : Type*} [CommRing S] (f : R →+* S)
    (F : MvPolynomial (Fin 6) R) (e : SmoothIdx) :
    macaulayColumn (map f F) e = map f (macaulayColumn F e) := by
  simp [macaulayColumn, pderiv_map]

theorem smoothFactor_map {S : Type*} [CommRing S] (f : R →+* S)
    (F : MvPolynomial (Fin 6) R) : smoothFactor (map f F) = f (smoothFactor F) := by
  have hm : macaulayMat (map f F) = (macaulayMat F).map f := by
    ext e k
    simp [macaulayMat, macaulayColumn_map, coeff_map]
  rw [smoothFactor, hm]
  exact (f.map_det (macaulayMat F)).symm

theorem orbit_totalDeg (a m : Tuple) (hm : m ∈ orbitFinset a) : totalDeg m = totalDeg a := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> simp [totalDeg, sw0, sw1] <;> omega

theorem orbitPoly_homogeneous (a : Tuple) (d : ℕ) (ha : totalDeg a = d) :
    (orbitPoly R a).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro m hm
  apply isHomogeneous_monomial
  have hd : (toExp m).degree = totalDeg m := by
    simp [Finsupp.degree_eq_sum, totalDeg, Fin.sum_univ_succ, add_assoc]
  rw [hd, orbit_totalDeg a m hm, ha]

theorem universalF_homogeneous (R : Type u) [CommRing R] :
    (universalF R).IsHomogeneous 6 := by
  apply IsHomogeneous.sum
  intro e _
  exact (orbitPoly_homogeneous (E40 e) 6 (E40_deg e)).C_mul _

/-- One explicit principal open on which both smoothness and the 33-element frame hold. -/
def universalSmoothFrameFactor (R : Type u) [CommRing R] : MvPolynomial (Fin 40) R :=
  smoothFactor (universalF R) * universalFrameFactor R

abbrev Rloc (R : Type u) [CommRing R] := Localization.Away (universalSmoothFrameFactor R)

def localizedF (R : Type u) [CommRing R] : MvPolynomial (Fin 6) (Rloc R) :=
  map (algebraMap (MvPolynomial (Fin 40) R) (Rloc R)) (universalF R)

theorem localizedF_homogeneous : (localizedF R).IsHomogeneous 6 :=
  (universalF_homogeneous R).map _

theorem localized_factors_isUnit :
    IsUnit (smoothFactor (localizedF R)) ∧ IsUnit (frameMinorDet (localizedF R)) := by
  have hu := IsLocalization.Away.algebraMap_isUnit
    (S := Rloc R) (universalSmoothFrameFactor R)
  change IsUnit (algebraMap (MvPolynomial (Fin 40) R) (Rloc R)
    (smoothFactor (universalF R) * universalFrameFactor R)) at hu
  rw [map_mul, IsUnit.mul_iff] at hu
  simpa only [localizedF, smoothFactor_map, frameMinorDet_map, universalFrameFactor] using hu

theorem localizedF_smooth : SmoothWitness (localizedF R) :=
  smoothWitness_of_isUnit_smoothFactor _ localizedF_homogeneous localized_factors_isUnit.1

theorem localizedF_frame : IsUnit (frameMinorDet (localizedF R)) :=
  localized_factors_isUnit.2

theorem universalSmoothFrameFactor_fermat :
    eval (fermatPoint R) (universalSmoothFrameFactor R) =
      (6 : R) ^ Fintype.card SmoothIdx * (6 : R) ^ 4 := by
  rw [universalSmoothFrameFactor, map_mul, ← smoothFactor_map,
    map_universalF_fermat, smoothFactor_fermat, universalFrameFactor_fermat]

/-- Fermat belongs to this explicit smooth-frame open over every base with `6` a unit. -/
def smoothFrameFermatSpecialization (h6 : IsUnit (6 : R)) : Rloc R →+* R :=
  IsLocalization.Away.lift (universalSmoothFrameFactor R)
    (g := eval (fermatPoint R)) (by
      rw [universalSmoothFrameFactor_fermat]
      exact (h6.pow _).mul (h6.pow 4))

/-! ## The paired-exchange symmetry group -/

/-- Signed symmetries of a coordinate pair. A quarter turn sends `(x,y)` to `(y,-x)`. -/
abbrev PairSym := DihedralGroup 4

/-- Product of the two coordinate signs of a signed pair permutation. -/
def pairParity : PairSym →* ℤˣ where
  toFun g := match g with
    | .r i => if i.val % 2 = 0 then 1 else -1
    | .sr i => if i.val % 2 = 0 then -1 else 1
  map_one' := rfl
  map_mul' := by decide +kernel

/-- Determinant of a signed pair permutation. -/
def pairDet : PairSym →* ℤˣ where
  toFun g := match g with
    | .r _ => 1
    | .sr _ => -1
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j) <;> simp

/-- The two exchanged pairs have the same product of coordinate signs. -/
def equalParitySubgroup : Subgroup (PairSym × PairSym) where
  carrier := {g | pairParity g.1 = pairParity g.2}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change pairParity g.1 = pairParity g.2 at hg
    change pairParity h.1 = pairParity h.2 at hh
    change pairParity (g.1 * h.1) = pairParity (g.2 * h.2)
    simp only [map_mul, hg, hh]
  inv_mem' := by
    intro g hg
    change pairParity g.1 = pairParity g.2 at hg
    change pairParity g.1⁻¹ = pairParity g.2⁻¹
    simp only [map_inv, hg]

instance : DecidablePred (fun g : PairSym × PairSym ↦ g ∈ equalParitySubgroup) :=
  fun g ↦ inferInstanceAs (Decidable (pairParity g.1 = pairParity g.2))

/-- The order-64 group; the last factor is the simultaneous sign on the third pair.
The common pair parity determines its relative `Y₂` sign. -/
abbrev H := equalParitySubgroup × Multiplicative (ZMod 2)

theorem card_H : Fintype.card H = 64 := by decide +kernel

def s0 : H := (⟨(.r 2, 1), by decide⟩, 1)
def s1 : H := (⟨(1, .r 2), by decide⟩, 1)
def s2 : H := (1, Multiplicative.ofAdd 1)
def sigma0 : H := (⟨(.sr 3, 1), by decide⟩, 1)
def sigma1 : H := (⟨(1, .sr 3), by decide⟩, 1)
def tau : H := (⟨(.sr 0, .sr 0), by decide⟩, 1)

/-- The residue character: paired signs and `τ` act trivially, each exchange acts by `-1`. -/
def chi : H →* ℤˣ where
  toFun g := pairDet g.1.1.1 * pairDet g.1.1.2
  map_one' := rfl
  map_mul' g h := by
    simp only [Prod.fst_mul, Subgroup.coe_mul, map_mul, Prod.snd_mul]
    exact mul_mul_mul_comm _ _ _ _

@[simp] theorem chi_s0 : chi s0 = 1 := rfl
@[simp] theorem chi_s1 : chi s1 = 1 := rfl
@[simp] theorem chi_s2 : chi s2 = 1 := rfl
@[simp] theorem chi_sigma0 : chi sigma0 = -1 := rfl
@[simp] theorem chi_sigma1 : chi sigma1 = -1 := rfl
@[simp] theorem chi_tau : chi tau = 1 := rfl

/-- The determinant character on all six coordinates. -/
def ambientDet : H →* ℤˣ where
  toFun g := pairParity g.1.1.1 * chi g
  map_one' := rfl
  map_mul' g h := by
    simp only [Prod.fst_mul, Subgroup.coe_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

@[simp] theorem ambientDet_tau : ambientDet tau = -1 := rfl

/-- Signed pair substitutions, in the coordinate convention used to define `H`. -/
def pairImage {A : Type*} [CommRing A] (g : PairSym) (x y : A) : Fin 2 → A :=
  match g with
  | .r i => match i.val with
    | 0 => ![x, y]
    | 1 => ![y, -x]
    | 2 => ![-x, -y]
    | _ => ![-y, x]
  | .sr i => match i.val with
    | 0 => ![x, -y]
    | 1 => ![-y, -x]
    | 2 => ![-x, y]
    | _ => ![y, x]

theorem pairImage_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (g : PairSym) (x y : A) (k : Fin 2) :
    f (pairImage g x y k) = pairImage g (f x) (f y) k := by
  rcases g with i | i <;> fin_cases i <;> fin_cases k <;> simp [pairImage, ZMod.val]

theorem pairImage_algHom {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B)
    (g : PairSym) (x y : A) (k : Fin 2) :
    f (pairImage g x y k) = pairImage g (f x) (f y) k :=
  pairImage_map f.toRingHom g x y k

private theorem pairImage_addMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+ B)
    (g : PairSym) (x y : A) (k : Fin 2) :
    f (pairImage g x y k) = pairImage g (f x) (f y) k := by
  rcases g with i | i <;> fin_cases i <;> fin_cases k <;> simp [pairImage, ZMod.val]

private theorem pairImage_mul_universal : ∀ (g h : PairSym) (k : Fin 2),
    pairImage (g * h) ((1, 0) : ℤ × ℤ) (0, 1) k =
      pairImage h (pairImage g ((1, 0) : ℤ × ℤ) (0, 1) 0)
        (pairImage g ((1, 0) : ℤ × ℤ) (0, 1) 1) k := by decide +kernel

theorem pairImage_mul {A : Type*} [CommRing A] (g h : PairSym) (x y : A) (k : Fin 2) :
    pairImage (g * h) x y k = pairImage h (pairImage g x y 0) (pairImage g x y 1) k := by
  let f : ℤ × ℤ →+ A :=
    { toFun := fun p ↦ p.1 • x + p.2 • y
      map_zero' := by simp
      map_add' := by
        rintro ⟨a, b⟩ ⟨c, d⟩
        dsimp
        simp only [add_zsmul]
        abel }
  have h0 : f (1, 0) = x := by simp [f]
  have h1 : f (0, 1) = y := by simp [f]
  simpa only [pairImage_addMap, h0, h1] using congrArg f (pairImage_mul_universal g h k)

def thirdSign : Multiplicative (ZMod 2) →* ℤˣ where
  toFun b := if b.toAdd.val = 0 then 1 else -1
  map_one' := rfl
  map_mul' := by decide +kernel

def coordinateImage (R : Type u) [CommRing R] (g : H) :
    Fin 6 → MvPolynomial (Fin 6) R :=
  ![pairImage g.1.1.1 (X 0) (X 3) 0,
    pairImage g.1.1.2 (X 1) (X 4) 0,
    ((thirdSign g.2 : ℤ) : MvPolynomial (Fin 6) R) * X 2,
    pairImage g.1.1.1 (X 0) (X 3) 1,
    pairImage g.1.1.2 (X 1) (X 4) 1,
    ((thirdSign g.2 : ℤ) : MvPolynomial (Fin 6) R) *
      ((pairParity g.1.1.1 : ℤ) : MvPolynomial (Fin 6) R) * X 5]

def polynomialAction (R : Type u) [CommRing R] (g : H) :
    MvPolynomial (Fin 6) R →ₐ[R] MvPolynomial (Fin 6) R :=
  aeval (coordinateImage R g)

@[simp] theorem polynomialAction_X (g : H) (k : Fin 6) :
    polynomialAction R g (X k) = coordinateImage R g k := by
  simp [polynomialAction]

theorem polynomialAction_one : polynomialAction R 1 = AlgHom.id R _ := by
  ext k : 1
  simp only [polynomialAction_X, AlgHom.id_apply]
  fin_cases k
  · rfl
  · rfl
  · dsimp [coordinateImage, thirdSign, ZMod.val]
    simp
  · rfl
  · rfl
  · dsimp [coordinateImage, thirdSign, pairParity, ZMod.val]
    simp

theorem polynomialAction_mul (g h : H) :
    polynomialAction R (g * h) = (polynomialAction R g).comp (polynomialAction R h) := by
  ext k : 1
  simp only [AlgHom.comp_apply, polynomialAction_X]
  fin_cases k
  · change pairImage (g.1.1.1 * h.1.1.1) (X 0) (X 3) 0 =
      polynomialAction R g (pairImage h.1.1.1 (X 0) (X 3) 0)
    rw [pairImage_algHom, polynomialAction_X, polynomialAction_X]
    exact pairImage_mul _ _ _ _ _
  · change pairImage (g.1.1.2 * h.1.1.2) (X 1) (X 4) 0 =
      polynomialAction R g (pairImage h.1.1.2 (X 1) (X 4) 0)
    rw [pairImage_algHom, polynomialAction_X, polynomialAction_X]
    exact pairImage_mul _ _ _ _ _
  · change ((thirdSign (g.2 * h.2) : ℤ) : MvPolynomial (Fin 6) R) * X 2 =
      polynomialAction R g (((thirdSign h.2 : ℤ) : MvPolynomial (Fin 6) R) * X 2)
    simp only [map_mul, map_intCast, Units.val_mul, Int.cast_mul, polynomialAction_X]
    change _ = ((thirdSign h.2 : ℤ) : MvPolynomial (Fin 6) R) *
      (((thirdSign g.2 : ℤ) : MvPolynomial (Fin 6) R) * X 2)
    ring
  · change pairImage (g.1.1.1 * h.1.1.1) (X 0) (X 3) 1 =
      polynomialAction R g (pairImage h.1.1.1 (X 0) (X 3) 1)
    rw [pairImage_algHom, polynomialAction_X, polynomialAction_X]
    exact pairImage_mul _ _ _ _ _
  · change pairImage (g.1.1.2 * h.1.1.2) (X 1) (X 4) 1 =
      polynomialAction R g (pairImage h.1.1.2 (X 1) (X 4) 1)
    rw [pairImage_algHom, polynomialAction_X, polynomialAction_X]
    exact pairImage_mul _ _ _ _ _
  · change ((thirdSign (g.2 * h.2) : ℤ) : MvPolynomial (Fin 6) R) *
        ((pairParity (g.1.1.1 * h.1.1.1) : ℤ) : MvPolynomial (Fin 6) R) * X 5 =
      polynomialAction R g (((thirdSign h.2 : ℤ) : MvPolynomial (Fin 6) R) *
        ((pairParity h.1.1.1 : ℤ) : MvPolynomial (Fin 6) R) * X 5)
    simp only [map_mul, map_intCast, Units.val_mul, Int.cast_mul, polynomialAction_X]
    change _ = ((thirdSign h.2 : ℤ) : MvPolynomial (Fin 6) R) *
      ((pairParity h.1.1.1 : ℤ) : MvPolynomial (Fin 6) R) *
      (((thirdSign g.2 : ℤ) : MvPolynomial (Fin 6) R) *
        ((pairParity g.1.1.1 : ℤ) : MvPolynomial (Fin 6) R) * X 5)
    ring

/-- Each signed substitution is an actual algebra automorphism. -/
def polynomialEquiv (R : Type u) [CommRing R] (g : H) :
    MvPolynomial (Fin 6) R ≃ₐ[R] MvPolynomial (Fin 6) R :=
  AlgEquiv.ofAlgHom (polynomialAction R g) (polynomialAction R g⁻¹)
    (by rw [← polynomialAction_mul, mul_inv_cancel, polynomialAction_one])
    (by rw [← polynomialAction_mul, inv_mul_cancel, polynomialAction_one])

/-- The actual coordinate substitution `(X,Y) ↦ (X,-Y)`. -/
def tauPolynomial (R : Type u) [CommRing R] :
    MvPolynomial (Fin 6) R →ₐ[R] MvPolynomial (Fin 6) R :=
  aeval fun k ↦ if k.val < 3 then X k else -X k

@[simp] theorem tauPolynomial_X (k : Fin 6) :
    tauPolynomial R (X k) = if k.val < 3 then X k else -X k := by
  simp [tauPolynomial]

@[simp] theorem tauPolynomial_C (r : R) : tauPolynomial R (C r) = C r := by
  simp [tauPolynomial]

theorem polynomialAction_tau : polynomialAction R tau = tauPolynomial R := by
  ext k : 1
  simp only [polynomialAction_X, tauPolynomial_X]
  fin_cases k
  · rfl
  · rfl
  · dsimp [coordinateImage, tau, thirdSign, ZMod.val]
    simp
  · rfl
  · rfl
  · change ((thirdSign 1 : ℤ) : MvPolynomial (Fin 6) R) *
      ((pairParity (DihedralGroup.sr 0) : ℤ) : MvPolynomial (Fin 6) R) * X 5 = -X 5
    rw [map_one, show pairParity (DihedralGroup.sr 0) = -1 from rfl]
    simp

theorem tauPolynomial_involutive : Function.Involutive (tauPolynomial R) := by
  have h : (tauPolynomial R).comp (tauPolynomial R) = AlgHom.id R _ := by
    ext k
    by_cases hk : k.val < 3 <;> simp [hk]
  exact fun P ↦ congrArg (fun f ↦ f P) h

/-- Tau's matrix on the ambient six-dimensional coordinate module. -/
def tauMatrix (R : Type u) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  Matrix.diagonal fun k ↦ if k.val < 3 then 1 else -1

theorem tauMatrix_det : (tauMatrix R).det = -1 := by
  simp [tauMatrix, Matrix.det_diagonal, Fin.prod_univ_succ]

theorem tauPolynomial_monomial (a : Tuple) :
    tauPolynomial R (monomial (toExp a) 1) =
      (-1) ^ (a 3 + a 4 + a 5) * (monomial (toExp a) 1 : MvPolynomial (Fin 6) R) := by
  simp [monomial_toExp, Fin.prod_univ_succ, pow_add]
  ring

theorem orbit_yParity (a m : Tuple) (hp : pairedEven a) (hm : m ∈ orbitFinset a) :
    yParity m = yParity a := by
  have hs0 (b : Tuple) (hb : pairedEven b) : yParity (sw0 b) = yParity b := by
    simp only [pairedEven] at hb
    change (b 0 + b 4 + b 5) % 2 = (b 3 + b 4 + b 5) % 2
    omega
  have hs1 : yParity (sw1 a) = yParity a := by
    simp only [pairedEven] at hp
    change (a 3 + a 1 + a 5) % 2 = (a 3 + a 4 + a 5) % 2
    omega
  have hp1 : pairedEven (sw1 a) := by
    simpa [pairedEven, sw1, Nat.add_comm] using hp
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · rfl
  · exact hs0 a hp
  · exact hs1
  · exact (hs0 (sw1 a) hp1).trans hs1

theorem tauPolynomial_orbit_odd (a : Tuple) (hp : pairedEven a) (ha : yParity a = 1) :
    tauPolynomial R (orbitPoly R a) = -orbitPoly R a := by
  rw [orbitPoly, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [tauPolynomial_monomial,
    (Nat.odd_iff.mpr ((orbit_yParity a m hp hm).trans ha)).neg_one_pow, neg_one_mul]

theorem tauPolynomial_orbit_even (a : Tuple) (hp : pairedEven a) (ha : yParity a = 0) :
    tauPolynomial R (orbitPoly R a) = orbitPoly R a := by
  rw [orbitPoly, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [tauPolynomial_monomial,
    (Nat.even_iff.mpr ((orbit_yParity a m hp hm).trans ha)).neg_one_pow, one_mul]

theorem tauPolynomial_B6 (e : Fin 33) :
    tauPolynomial R (orbitPoly R (B6 e)) = -orbitPoly R (B6 e) :=
  tauPolynomial_orbit_odd _ (B6_pairedEven e) (B6_odd e)

theorem tauPolynomial_universal :
    tauPolynomial (MvPolynomial (Fin 40) R) (universalF R) = universalF R := by
  simp only [universalF, map_sum, map_mul, tauPolynomial_C,
    tauPolynomial_orbit_even _ (E40_pairedEven _) (E40_even _)]

/-! ## Laurent support calculations for the standard projective cover -/

/-- A Laurent monomial of fixed total degree. -/
abbrev LaurentExponent (d : ℤ) := {e : Fin 6 → ℤ // ∑ k, e k = d}

/-- Finite Laurent sums in one homogeneous degree. -/
abbrev LaurentPiece (R : Type u) [CommRing R] (d : ℤ) := LaurentExponent d →₀ R

/-- On `D₊(∏ k ∈ S, xₖ)`, only exponents in `S` may be negative. -/
def LaurentRegularOn {d : ℤ} (S : Finset (Fin 6)) (f : LaurentPiece R d) : Prop :=
  ∀ (e : LaurentExponent d) (k : Fin 6), k ∉ S → e.1 k < 0 → f e = 0

private theorem exists_third_coordinate (a b : Fin 6) :
    ∃ k : Fin 6, k ≠ a ∧ k ≠ b := by decide +revert

/-- A matching family is one Laurent sum with nonnegative exponents everywhere. -/
theorem matching_nonnegative {d : ℤ} (f : Fin 6 → LaurentPiece R d)
    (hf : ∀ a, LaurentRegularOn {a} (f a))
    (hmatch : ∀ a b, f a = f b) (e : LaurentExponent d) (he : f 0 e ≠ 0) :
    ∀ k : Fin 6, 0 ≤ e.1 k := by
  intro k
  by_contra hk
  obtain ⟨a, hak, _⟩ := exists_third_coordinate k k
  have hz := hf a e k (by simpa using Ne.symm hak) (lt_of_not_ge hk)
  exact he (hmatch 0 a ▸ hz)

/-- `H⁰(O(d)) = 0` for negative twists, in the homogeneous Laurent Čech presentation. -/
theorem projective_H0_negative {d : ℤ} (hd : d < 0)
    (f : Fin 6 → LaurentPiece R d) (hf : ∀ a, LaurentRegularOn {a} (f a))
    (hmatch : ∀ a b, f a = f b) : ∀ a, f a = 0 := by
  have hz : f 0 = 0 := by
    ext e
    by_contra he
    have hnonneg := matching_nonnegative f hf hmatch e he
    have hsum : 0 ≤ ∑ k : Fin 6, e.1 k := Finset.sum_nonneg fun k _ ↦ hnonneg k
    rw [e.2] at hsum
    exact (not_le_of_gt hd) hsum
  intro a
  exact (hmatch a 0).trans hz

def zeroLaurentExponent : LaurentExponent 0 := ⟨0, by simp⟩

/-- `H⁰(O_{P⁵}) = R`, with its unique constant representative. -/
theorem projective_H0_constants (f : Fin 6 → LaurentPiece R 0)
    (hf : ∀ a, LaurentRegularOn {a} (f a)) (hmatch : ∀ a b, f a = f b) :
    ∃! c : R, ∀ a, f a = Finsupp.single zeroLaurentExponent c := by
  refine ⟨f 0 zeroLaurentExponent, ?_, ?_⟩
  · intro a
    rw [hmatch a 0]
    ext e
    by_cases he : e = zeroLaurentExponent
    · subst e
      simp
    · rw [Finsupp.single_eq_of_ne he]
      by_contra hne
      have hnonneg := matching_nonnegative f hf hmatch e hne
      have hz : ∀ k, e.1 k = 0 := by
        intro k
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hnonneg k)).mp e.2 k
          (Finset.mem_univ k)
      apply he
      exact Subtype.ext (funext hz)
  · intro c hc
    have h := congrArg (fun p ↦ p zeroLaurentExponent) (hc 0)
    simpa using h.symm

/-- A coordinate with a nonnegative exponent, when one exists. -/
def laurentAnchor {d : ℤ} (e : LaurentExponent d) : Fin 6 :=
  if h : ∃ k, 0 ≤ e.1 k then Classical.choose h else 0

theorem laurentAnchor_negative {d : ℤ} (e : LaurentExponent d)
    (h : e.1 (laurentAnchor e) < 0) : ∀ k, e.1 k < 0 := by
  unfold laurentAnchor at h
  split_ifs at h with hex
  · exact (not_lt_of_ge (Classical.choose_spec hex) h).elim
  · intro k
    exact lt_of_not_ge fun hk ↦ hex ⟨k, hk⟩

/-- Coefficientwise contracting homotopy; a finite sum preserves finite Laurent support. -/
def laurentPrimitive {d : ℤ} (c : Fin 6 → Fin 6 → LaurentPiece R d)
    (a : Fin 6) : LaurentPiece R d :=
  ∑ b : Fin 6, (c b a).filter (fun e ↦ laurentAnchor e = b)

theorem laurentPrimitive_coeff {d : ℤ} (c : Fin 6 → Fin 6 → LaurentPiece R d)
    (a : Fin 6) (e : LaurentExponent d) :
    laurentPrimitive c a e = c (laurentAnchor e) a e := by
  simp [laurentPrimitive, Finsupp.filter_apply]

theorem laurentPrimitive_regular {d : ℤ} (c : Fin 6 → Fin 6 → LaurentPiece R d)
    (hc : ∀ a b, LaurentRegularOn {a, b} (c a b)) (a : Fin 6) :
    LaurentRegularOn {a} (laurentPrimitive c a) := by
  intro e k hk hek
  rw [laurentPrimitive_coeff]
  by_cases hka : k = laurentAnchor e
  · have hall := laurentAnchor_negative e (hka ▸ hek)
    obtain ⟨j, hja, hjb⟩ := exists_third_coordinate (laurentAnchor e) a
    exact hc _ _ e j (by simp [hja, hjb]) (hall j)
  · exact hc _ _ e k (by simpa [hka] using hk) hek

/-- `H¹(O(d)) = 0` for every twist on `P⁵`, by Laurent monomial support. -/
theorem projective_H1_vanish {d : ℤ} (c : Fin 6 → Fin 6 → LaurentPiece R d)
    (hc : ∀ a b, LaurentRegularOn {a, b} (c a b))
    (hcycle : ∀ a b k, c a b + c b k = c a k) :
    ∃ f : Fin 6 → LaurentPiece R d,
      (∀ a, LaurentRegularOn {a} (f a)) ∧ ∀ a b, c a b = f b - f a := by
  refine ⟨laurentPrimitive c, laurentPrimitive_regular c hc, fun a b ↦ ?_⟩
  ext e
  simp only [Finsupp.sub_apply, laurentPrimitive_coeff]
  have he := congrArg (fun p ↦ p e) (hcycle (laurentAnchor e) a b)
  exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using he)

/-- The scalar cancellation used by top-character vanishing, valid over arbitrary bases. -/
theorem fixed_eq_zero_of_neg_generator {M : Type*} [AddCommGroup M] [Module R M]
    (h2 : IsUnit (2 : R)) (T : M →ₗ[R] M) (w : M)
    (hgen : ∀ v : M, ∃ c : R, v = c • w) (hw : T w = -w)
    (v : M) (hv : T v = v) : v = 0 := by
  obtain ⟨c, hc⟩ := hgen v
  have hneg : T v = -v := by rw [hc, map_smul, hw, smul_neg]
  have hdouble : (2 : R) • v = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (hv.symm.trans hneg)
  exact (Submodule.smul_mem_iff_of_isUnit (⊥ : Submodule R M) h2).mp hdouble

/-! ## A univariate presentation over the four independent coordinates -/

/-- Separate the Jacobian coordinate from the other affine coordinates. -/
def affineCoordOption (ia : ChartIdx) : AffineCoord ia.1.2 ≃ Option (EtaleCoord ia) where
  toFun k := if h : k.1 = ia.1.1 then none else some ⟨k.1, k.2, h⟩
  invFun k := k.elim ⟨ia.1.1, ia.2⟩ (fun l ↦ ⟨l.1, l.2.1⟩)
  left_inv k := by
    dsimp
    split_ifs with h
    · exact Subtype.ext h.symm
    · rfl
  right_inv k := by
    cases k with
    | none => simp
    | some k => simp [k.2.2]

/-- `uᵢ` is the univariate variable; all other coordinates are coefficients. -/
def chartPolynomialEquiv (ia : ChartIdx) :
    MvPolynomial (AffineCoord ia.1.2) R ≃ₐ[R]
      Polynomial (MvPolynomial (EtaleCoord ia) R) :=
  (renameEquiv R (affineCoordOption ia)).trans (optionEquivLeft R (EtaleCoord ia))

@[simp] theorem chartPolynomialEquiv_X_selected (ia : ChartIdx) :
    chartPolynomialEquiv (R := R) ia (X ⟨ia.1.1, ia.2⟩) = Polynomial.X := by
  simp [chartPolynomialEquiv, affineCoordOption]

@[simp] theorem chartPolynomialEquiv_X_independent (ia : ChartIdx) (k : EtaleCoord ia) :
    chartPolynomialEquiv (R := R) ia (X ⟨k.1, k.2.1⟩) = Polynomial.C (X k) := by
  simp [chartPolynomialEquiv, affineCoordOption, k.2.2]

/-- The equation in `P[Y]`, for `P = R[uₖ : k ≠ a,i]`. -/
def chartPolynomial (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Polynomial (MvPolynomial (EtaleCoord ia) R) :=
  chartPolynomialEquiv ia (dehomog ia.1.2 F)

theorem chartPolynomialEquiv_pderiv (ia : ChartIdx)
    (P : MvPolynomial (AffineCoord ia.1.2) R) :
    Polynomial.derivative (chartPolynomialEquiv ia P) =
      chartPolynomialEquiv ia (pderiv ⟨ia.1.1, ia.2⟩ P) := by
  have hx (k : AffineCoord ia.1.2) :
      Polynomial.derivative (chartPolynomialEquiv (R := R) ia (X k)) =
        chartPolynomialEquiv ia (pderiv ⟨ia.1.1, ia.2⟩ (X k)) := by
    by_cases hk : k.1 = ia.1.1
    · have he : k = ⟨ia.1.1, ia.2⟩ := Subtype.ext hk
      simp [he]
    · have he : k ≠ ⟨ia.1.1, ia.2⟩ := fun h ↦ hk (congrArg Subtype.val h)
      rw [show k = (⟨k.1, k.2⟩ : AffineCoord ia.1.2) from rfl,
        chartPolynomialEquiv_X_independent ia ⟨k.1, k.2, hk⟩]
      simp [he]
  induction P using MvPolynomial.induction_on with
  | C r => simp [chartPolynomialEquiv]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, map_add, pderiv_mul, Polynomial.derivative_mul, hP, hx]

theorem chartPolynomial_derivative (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    Polynomial.derivative (chartPolynomial F ia) =
      chartPolynomialEquiv ia (dehomog ia.1.2 (pderiv ia.1.1 F)) := by
  rw [chartPolynomial, chartPolynomialEquiv_pderiv, dehomog_pderiv]

/-- The quotient `P[Y]/(f)`, before inverting the derivative. -/
abbrev standardEtaleQuotient (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :=
  Polynomial (MvPolynomial (EtaleCoord ia) R) ⧸ Ideal.span {chartPolynomial F ia}

/-- The affine hypersurface quotient is the univariate quotient over `P`. -/
def chartQuotientEquiv (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    chartRing F ia.1.2 ≃ₐ[R] standardEtaleQuotient F ia :=
  Ideal.quotientEquivAlg _ _ (chartPolynomialEquiv ia)
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)

theorem chartQuotientEquiv_partial (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    chartQuotientEquiv F ia (dehomogPart ia.1.2 ia.1.1 F) =
      Ideal.Quotient.mk _ (Polynomial.derivative (chartPolynomial F ia)) := by
  rw [chartPolynomial_derivative]
  rfl

/-- The standard étale quotient-and-localization `((P[Y]/(f))[1/f'])`. -/
abbrev standardEtaleRing (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {chartPolynomial F ia})
    (Polynomial.derivative (chartPolynomial F ia)))

/-- Explicit identification with the standard étale presentation over four variables. -/
def standardEtaleEquiv (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    etaleChartRing F ia ≃ₐ[R] standardEtaleRing F ia :=
  IsLocalization.algEquivOfAlgEquiv
    (R := chartRing F ia.1.2) (P := standardEtaleQuotient F ia)
    (M := Submonoid.powers (dehomogPart ia.1.2 ia.1.1 F))
    (T := Submonoid.powers (Ideal.Quotient.mk (Ideal.span {chartPolynomial F ia})
      (Polynomial.derivative (chartPolynomial F ia))))
    _ _ (chartQuotientEquiv F ia) (by
      rw [Submonoid.map_powers, chartQuotientEquiv_partial])

/-! ## The five Jacobian opens cover each affine hypersurface chart -/

/-- The Jacobian ideal on the affine chart, omitting the distinguished coordinate. -/
def chartJacobianIdeal (F : MvPolynomial (Fin 6) R) (a : Fin 6) :
    Ideal (chartRing F a) :=
  Ideal.span (Set.range fun i : AffineCoord a ↦ dehomogPart a i.1 F)

theorem chartEuler (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) (a : Fin 6) :
    ∑ k : Fin 6, chartCoord F a k * dehomogPart a k F = 0 := by
  have h := congrArg (fun P ↦ chartMap F a (dehomog a P)) hF.sum_X_mul_pderiv
  simpa only [map_sum, map_mul, map_nsmul, chart_equation, nsmul_zero,
    chartCoord, dehomogPart] using h

theorem chartPartial_mem (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (a i : Fin 6) : dehomogPart a i F ∈ chartJacobianIdeal F a := by
  by_cases hi : i = a
  · subst i
    have hs : ∑ k ∈ Finset.univ.erase a, chartCoord F a k * dehomogPart a k F ∈
        chartJacobianIdeal F a := by
      apply Ideal.sum_mem
      intro k hk
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span
        ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, rfl⟩)
    have he := chartEuler F hF a
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), chartCoord_self, one_mul] at he
    exact (chartJacobianIdeal F a).add_mem_iff_right hs |>.mp (he.symm ▸ Ideal.zero_mem _)
  · exact Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- Smoothness gives a partition of unity for the five partials on every affine chart. -/
theorem chartJacobianIdeal_eq_top (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (a : Fin 6) :
    chartJacobianIdeal F a = ⊤ := by
  obtain ⟨N, hN⟩ := hs
  have hle : jacobianIdeal F ≤ (chartJacobianIdeal F a).comap
      ((chartMap F a).comp (dehomog a)).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact chartPartial_mem F hF a i
  apply Ideal.eq_top_of_isUnit_mem _
    (show (1 : chartRing F a) ∈ chartJacobianIdeal F a from
      by simpa using hle (hN a))
  exact isUnit_one

/-! ## Tau on affine equations and Jacobian charts -/

/-- The sign of a coordinate under `τ`. -/
def tauSign (A : Type*) [CommRing A] (k : Fin 6) : Aˣ :=
  if k.val < 3 then 1 else -1

@[simp] theorem tauSign_sq (A : Type*) [CommRing A] (k : Fin 6) :
    (tauSign A k : A) * (tauSign A k : A) = 1 := by
  unfold tauSign
  split_ifs <;> simp

theorem tauPolynomial_pderiv (i : Fin 6) (P : MvPolynomial (Fin 6) R) :
    pderiv i (tauPolynomial R P) =
      (tauSign (MvPolynomial (Fin 6) R) i : MvPolynomial (Fin 6) R) *
        tauPolynomial R (pderiv i P) := by
  have hx (k : Fin 6) : pderiv i (tauPolynomial R (X k)) =
      (tauSign (MvPolynomial (Fin 6) R) i : MvPolynomial (Fin 6) R) *
        tauPolynomial R (pderiv i (X k)) := by
    by_cases hki : k = i
    · subst k
      by_cases hi : i.val < 3 <;> simp [tauSign, hi]
    · by_cases hk : k.val < 3 <;> simp [tauSign, hk, hki]
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, mul_add]
  | mul_X P k hP =>
    simp only [map_mul, map_add, pderiv_mul, hP, hx]
    ring

/-- Tau in the affine coordinates `xₐ = 1`, including the normalization sign. -/
def tauAffine (a : Fin 6) :
    MvPolynomial (AffineCoord a) R →ₐ[R] MvPolynomial (AffineCoord a) R :=
  normalizedEval a
    (fun k ↦ (tauSign (MvPolynomial (AffineCoord a) R) k :
      MvPolynomial (AffineCoord a) R) * dehomog a (X k))
    (tauSign (MvPolynomial (AffineCoord a) R) a)

theorem tauAffine_dehomog (a : Fin 6) (P : MvPolynomial (Fin 6) R)
    {d : ℕ} (hP : P.IsHomogeneous d) :
    tauAffine a (dehomog a P) =
      (↑(tauSign (MvPolynomial (AffineCoord a) R) a)⁻¹ :
        MvPolynomial (AffineCoord a) R) ^ d * dehomog a (tauPolynomial R P) := by
  rw [tauAffine, normalizedEval_dehomog _ _ _ (by simp) _ hP]
  congr 1
  have he : aeval (fun k ↦ (tauSign (MvPolynomial (AffineCoord a) R) k :
        MvPolynomial (AffineCoord a) R) * dehomog a (X k)) =
      (dehomog (R := R) a).comp (tauPolynomial R) := by
    ext k
    by_cases hk : k.val < 3 <;> simp [tauSign, hk]
  exact congrArg (fun f ↦ f P) he

@[simp] theorem tauAffine_X (a : Fin 6) (k : AffineCoord a) :
    tauAffine (R := R) a (X k) =
      (↑(tauSign (MvPolynomial (AffineCoord a) R) a)⁻¹ :
        MvPolynomial (AffineCoord a) R) *
      ((tauSign (MvPolynomial (AffineCoord a) R) k.1 :
        MvPolynomial (AffineCoord a) R) * X k) := by
  simp [tauAffine, normalizedEval]

theorem tauAffine_equation (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (a : Fin 6) :
    tauAffine a (dehomog a F) = dehomog a F := by
  rw [tauAffine_dehomog a F hF, hτ]
  unfold tauSign
  split_ifs <;> norm_num

/-- Tau descends to the affine hypersurface quotient. -/
def tauChart (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (a : Fin 6) : chartRing F a →ₐ[R] chartRing F a :=
  Ideal.Quotient.liftₐ _ ((chartMap F a).comp (tauAffine a))
    (fun _ hx ↦ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (show dehomog a F ∈ RingHom.ker ((chartMap F a).comp (tauAffine a)).toRingHom by
        change chartMap F a (tauAffine a (dehomog a F)) = 0
        rw [tauAffine_equation F hF hτ, chart_equation])) :
      Ideal.span {dehomog a F} ≤
        RingHom.ker ((chartMap F a).comp (tauAffine a)).toRingHom) hx)

@[simp] theorem tauChart_apply (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (a : Fin 6)
    (P : MvPolynomial (AffineCoord a) R) :
    tauChart F hF hτ a (chartMap F a P) = chartMap F a (tauAffine a P) := rfl

theorem tauPolynomial_partial_of_fixed (F : MvPolynomial (Fin 6) R)
    (hτ : tauPolynomial R F = F) (i : Fin 6) :
    tauPolynomial R (pderiv i F) =
      (tauSign (MvPolynomial (Fin 6) R) i : MvPolynomial (Fin 6) R) * pderiv i F := by
  calc
    tauPolynomial R (pderiv i F) =
        (tauSign (MvPolynomial (Fin 6) R) i : MvPolynomial (Fin 6) R) *
          ((tauSign (MvPolynomial (Fin 6) R) i : MvPolynomial (Fin 6) R) *
            tauPolynomial R (pderiv i F)) := by
      rw [← mul_assoc, tauSign_sq, one_mul]
    _ = _ := by rw [← tauPolynomial_pderiv, hτ]

theorem tauChart_partial_isUnit (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hτ : tauPolynomial R F = F) (ia : ChartIdx) :
    IsUnit (algebraMap (chartRing F ia.1.2) (etaleChartRing F ia)
      (tauChart F hF hτ ia.1.2 (dehomogPart ia.1.2 ia.1.1 F))) := by
  change IsUnit (etaleChartMap F ia (tauAffine ia.1.2
    (dehomog ia.1.2 (pderiv ia.1.1 F))))
  rw [tauAffine_dehomog _ _ hF.pderiv, tauPolynomial_partial_of_fixed F hτ,
    map_mul, map_mul, map_mul]
  simp only [map_pow]
  exact (((tauSign (MvPolynomial (AffineCoord ia.1.2) R) ia.1.2)⁻¹.isUnit.map
    (etaleChartMap F ia)).pow 5).mul
      (((tauSign (MvPolynomial (Fin 6) R) ia.1.1).isUnit.map (dehomog ia.1.2)).map
        (etaleChartMap F ia) |>.mul (etaleChart_partial_isUnit F ia))

/-- The induced tau map on each of the thirty Jacobian localizations. -/
def tauEtaleChart (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) :
    etaleChartRing F ia →ₐ[R] etaleChartRing F ia :=
  IsLocalization.Away.liftAlgHom (dehomogPart ia.1.2 ia.1.1 F)
    (f := (IsScalarTower.toAlgHom R _ _).comp (tauChart F hF hτ ia.1.2))
    (tauChart_partial_isUnit F hF hτ ia)

@[simp] theorem tauEtaleChart_apply (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hτ : tauPolynomial R F = F) (ia : ChartIdx)
    (P : MvPolynomial (AffineCoord ia.1.2) R) :
    tauEtaleChart F hF hτ ia (etaleChartMap F ia P) =
      etaleChartMap F ia (tauAffine ia.1.2 P) := by
  change IsLocalization.Away.lift (S := etaleChartRing F ia)
    (g := (algebraMap (chartRing F ia.1.2) (etaleChartRing F ia)).comp
      (tauChart F hF hτ ia.1.2).toRingHom)
    (dehomogPart ia.1.2 ia.1.1 F) (tauChart_partial_isUnit F hF hτ ia)
    (algebraMap _ _ (chartMap F ia.1.2 P)) = _
  rw [IsLocalization.Away.lift_eq]
  rfl

/-- Pullback by tau on actual Kähler exterior powers. -/
def tauDeRhamMap (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) (r : ℕ) :
    HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) r →ₗ[R]
      HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) r :=
  HodgeComputer.CechDeRham.deRhamMap (tauEtaleChart F hF hτ ia) r

/-- Tau pullback commutes with the de Rham differential. -/
theorem tauDeRhamMap_diff (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) (r : ℕ)
    (w : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) r) :
    tauDeRhamMap F hF hτ ia (r + 1) (HodgeComputer.CechDeRham.deRhamDiff R _ r w) =
      HodgeComputer.CechDeRham.deRhamDiff R _ r (tauDeRhamMap F hF hτ ia r w) :=
  HodgeComputer.CechDeRham.deRhamMap_diff _ _ _

/-! ## Triple intersections -/

/-- The single denominator used in the pairwise localization. -/
abbrev overlapDenominator (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    chartRing F ia.1.2 :=
  dehomogPart ia.1.2 ia.1.1 F *
    (chartCoord F ia.1.2 jb.1.2 * dehomogPart ia.1.2 jb.1.1 F)

/-- The triple intersection in the left chart's affine coordinates. -/
abbrev tripleOverlapRing (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :=
  Localization.Away (overlapDenominator F ia jb * overlapDenominator F ia kc)

def tripleBase (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    chartRing F ia.1.2 →ₐ[R] tripleOverlapRing F ia jb kc :=
  IsScalarTower.toAlgHom R _ _

theorem triple_units (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    IsUnit (tripleBase F ia jb kc (overlapDenominator F ia jb)) ∧
      IsUnit (tripleBase F ia jb kc (overlapDenominator F ia kc)) := by
  have h := IsLocalization.Away.algebraMap_isUnit
    (S := tripleOverlapRing F ia jb kc)
    (overlapDenominator F ia jb * overlapDenominator F ia kc)
  change IsUnit (algebraMap _ _ (overlapDenominator F ia jb)) ∧
    IsUnit (algebraMap _ _ (overlapDenominator F ia kc))
  simpa only [map_mul, IsUnit.mul_iff] using h

/-- Restrict the first pairwise intersection to the triple intersection. -/
def overlapToTripleLeft (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    overlapRing F ia jb →ₐ[R] tripleOverlapRing F ia jb kc :=
  IsLocalization.Away.liftAlgHom (overlapDenominator F ia jb)
    (f := tripleBase F ia jb kc) (triple_units F ia jb kc).1

/-- Restrict the outer pairwise intersection to the triple intersection. -/
def overlapToTripleOuter (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    overlapRing F ia kc →ₐ[R] tripleOverlapRing F ia jb kc :=
  IsLocalization.Away.liftAlgHom (overlapDenominator F ia kc)
    (f := tripleBase F ia jb kc) (triple_units F ia jb kc).2

@[simp] theorem overlapToTripleLeft_base (F : MvPolynomial (Fin 6) R)
    (ia jb kc : ChartIdx) (x : chartRing F ia.1.2) :
    overlapToTripleLeft F ia jb kc (overlapBase F ia jb x) =
      tripleBase F ia jb kc x :=
  IsLocalization.Away.lift_eq _ (triple_units F ia jb kc).1 x

@[simp] theorem overlapToTripleOuter_base (F : MvPolynomial (Fin 6) R)
    (ia jb kc : ChartIdx) (x : chartRing F ia.1.2) :
    overlapToTripleOuter F ia jb kc (overlapBase F ia kc x) =
      tripleBase F ia jb kc x :=
  IsLocalization.Away.lift_eq _ (triple_units F ia jb kc).2 x

/-- The two restrictions of the left chart agree on every triple intersection. -/
theorem triple_resLeft_cocycle (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    (overlapToTripleLeft F ia jb kc).comp (resLeft F ia jb) =
      (overlapToTripleOuter F ia jb kc).comp (resLeft F ia kc) := by
  apply etaleChart_hom_ext
  intro k
  simp only [AlgHom.comp_apply, resLeft_apply, overlapToTripleLeft_base,
    overlapToTripleOuter_base]

theorem overlapRightBase_coord (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb : ChartIdx) (k : Fin 6) :
    overlapRightBase F hF ia jb (chartCoord F jb.1.2 k) =
      (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) * overlapCoord F ia jb k := by
  change overlapNormalizedEval F ia jb (dehomog jb.1.2 (X k)) = _
  rw [overlapNormalizedEval, normalizedEval_dehomog _ _ _ (by simp [overlapScale]) _
    (isHomogeneous_X R k)]
  simp

theorem overlapRightBase_partial (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb : ChartIdx) (k : Fin 6) :
    overlapRightBase F hF ia jb (dehomogPart jb.1.2 k F) =
      (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) ^ 5 *
        overlapBase F ia jb (dehomogPart ia.1.2 k F) := by
  change overlapNormalizedEval F ia jb (dehomog jb.1.2 (pderiv k F)) = _
  rw [overlapNormalizedEval, normalizedEval_dehomog _ _ _ (by simp [overlapScale]) _
    hF.pderiv, overlapCoord_eval]
  rfl

theorem triple_middle_denominator_isUnit (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb kc : ChartIdx) :
    IsUnit (((overlapToTripleLeft F ia jb kc).comp (overlapRightBase F hF ia jb))
      (overlapDenominator F jb kc)) := by
  have hc := (triple_units F ia jb kc).2
  dsimp only [overlapDenominator] at hc
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at hc
  change IsUnit (overlapToTripleLeft F ia jb kc
    (overlapRightBase F hF ia jb (overlapDenominator F jb kc)))
  dsimp only [overlapDenominator]
  simp only [map_mul, overlapRightBase_partial, overlapRightBase_coord, map_pow]
  have hu := ((overlapScale F ia jb)⁻¹.isUnit.map (overlapToTripleLeft F ia jb kc))
  simpa only [overlapCoord, overlapToTripleLeft_base] using
    (hu.pow 5 |>.mul ((overlap_units F ia jb).2.2.map
      (overlapToTripleLeft F ia jb kc))).mul
      ((hu.mul hc.2.1).mul ((hu.pow 5).mul hc.2.2))

/-- Restriction from the middle pair, including its projective coordinate change. -/
def overlapToTripleMiddle (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb kc : ChartIdx) : overlapRing F jb kc →ₐ[R] tripleOverlapRing F ia jb kc :=
  IsLocalization.Away.liftAlgHom (overlapDenominator F jb kc)
    (f := (overlapToTripleLeft F ia jb kc).comp (overlapRightBase F hF ia jb))
    (triple_middle_denominator_isUnit F hF ia jb kc)

/-- The two restrictions of the middle chart agree on triple intersections. -/
theorem triple_resMiddle_cocycle (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb kc : ChartIdx) :
    (overlapToTripleLeft F ia jb kc).comp (resRight F hF ia jb) =
      (overlapToTripleMiddle F hF ia jb kc).comp (resLeft F jb kc) := by
  apply etaleChart_hom_ext
  intro k
  rw [AlgHom.comp_apply, AlgHom.comp_apply, resRight_apply, resLeft_apply]
  exact (IsLocalization.Away.lift_eq (S := overlapRing F jb kc)
    (g := ((overlapToTripleLeft F ia jb kc).comp
      (overlapRightBase F hF ia jb)).toRingHom)
    (overlapDenominator F jb kc) (triple_middle_denominator_isUnit F hF ia jb kc)
    (chartMap F jb.1.2 (X k))).symm

@[simp] theorem overlapToTripleMiddle_base (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb kc : ChartIdx) (x : chartRing F jb.1.2) :
    overlapToTripleMiddle F hF ia jb kc (overlapBase F jb kc x) =
      overlapToTripleLeft F ia jb kc (overlapRightBase F hF ia jb x) := by
  exact IsLocalization.Away.lift_eq (S := overlapRing F jb kc) _
    (triple_middle_denominator_isUnit F hF ia jb kc) x

theorem triple_inverse_scale (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb kc : ChartIdx) :
    overlapToTripleMiddle F hF ia jb kc (↑(overlapScale F jb kc)⁻¹) *
      overlapToTripleLeft F ia jb kc (↑(overlapScale F ia jb)⁻¹) =
        overlapToTripleOuter F ia jb kc (↑(overlapScale F ia kc)⁻¹) := by
  have hs : overlapToTripleMiddle F hF ia jb kc (↑(overlapScale F jb kc)) =
      overlapToTripleLeft F ia jb kc (↑(overlapScale F ia jb)⁻¹) *
        overlapToTripleOuter F ia jb kc (↑(overlapScale F ia kc)) := by
    change overlapToTripleMiddle F hF ia jb kc
      (overlapBase F jb kc (chartCoord F jb.1.2 kc.1.2)) = _
    rw [overlapToTripleMiddle_base, overlapRightBase_coord, map_mul]
    simp only [overlapScale, IsUnit.unit_spec, overlapCoord, overlapToTripleLeft_base,
      overlapToTripleOuter_base]
  apply ((overlapScale F ia kc).isUnit.map
    (overlapToTripleOuter F ia jb kc)).mul_left_inj.mp
  calc
    _ = overlapToTripleMiddle F hF ia jb kc (↑(overlapScale F jb kc)) *
        overlapToTripleMiddle F hF ia jb kc (↑(overlapScale F jb kc)⁻¹) := by
      rw [hs]
      ring
    _ = _ := by rw [← map_mul, ← map_mul]; simp

/-- Projective normalization is transitive, giving the final triple cocycle law. -/
theorem triple_resRight_cocycle (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb kc : ChartIdx) :
    (overlapToTripleOuter F ia jb kc).comp (resRight F hF ia kc) =
      (overlapToTripleMiddle F hF ia jb kc).comp (resRight F hF jb kc) := by
  apply etaleChart_hom_ext
  intro k
  rw [AlgHom.comp_apply, AlgHom.comp_apply, resRight_apply, resRight_apply,
    ← dehomog_X_ne kc.1.2 k]
  change overlapToTripleOuter F ia jb kc
    (overlapRightBase F hF ia kc (chartCoord F kc.1.2 k.1)) =
      overlapToTripleMiddle F hF ia jb kc
        (overlapRightBase F hF jb kc (chartCoord F kc.1.2 k.1))
  rw [overlapRightBase_coord, overlapRightBase_coord, map_mul, map_mul]
  change _ = overlapToTripleMiddle F hF ia jb kc (↑(overlapScale F jb kc)⁻¹) *
    overlapToTripleMiddle F hF ia jb kc (overlapBase F jb kc (chartCoord F jb.1.2 k.1))
  rw [overlapToTripleMiddle_base, overlapRightBase_coord, map_mul]
  simp only [overlapCoord, overlapToTripleLeft_base, overlapToTripleOuter_base]
  rw [← mul_assoc (overlapToTripleMiddle F hF ia jb kc (↑(overlapScale F jb kc)⁻¹))
    (overlapToTripleLeft F ia jb kc (↑(overlapScale F ia jb)⁻¹))
    (tripleBase F ia jb kc (chartCoord F ia.1.2 k.1)), triple_inverse_scale]

theorem tauAffine_involutive (a : Fin 6) : Function.Involutive (tauAffine (R := R) a) := by
  have he : (tauAffine (R := R) a).comp (tauAffine a) = AlgHom.id R _ := by
    ext k
    by_cases ha : a.val < 3 <;> by_cases hk : k.1.val < 3 <;>
      simp [tauSign, ha, hk]
  exact fun P ↦ congrArg (fun f ↦ f P) he

theorem tauEtaleChart_comp (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) :
    (tauEtaleChart F hF hτ ia).comp (tauEtaleChart F hF hτ ia) = AlgHom.id R _ := by
  apply etaleChart_hom_ext
  intro k
  simp only [AlgHom.comp_apply, tauEtaleChart_apply, AlgHom.id_apply]
  exact congrArg (etaleChartMap F ia) (tauAffine_involutive ia.1.2 (X k))

/-- Tau is an algebra automorphism, not merely an endomorphism of the localization. -/
def tauEtaleEquiv (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) :
    etaleChartRing F ia ≃ₐ[R] etaleChartRing F ia :=
  AlgEquiv.ofAlgHom (tauEtaleChart F hF hτ ia) (tauEtaleChart F hF hτ ia)
    (tauEtaleChart_comp F hF hτ ia) (tauEtaleChart_comp F hF hτ ia)

private theorem deRhamMap_involutive_aux {A : Type u} [CommRing A] [Algebra R A]
    (f : A →ₐ[R] A) (hf : f.comp f = AlgHom.id R A) (r : ℕ) :
    Function.Involutive (HodgeComputer.CechDeRham.deRhamMap f r) := by
  intro w
  have h := LinearMap.congr_fun (HodgeComputer.CechDeRham.deRhamMap_comp f f r) w
  rw [hf, HodgeComputer.CechDeRham.deRhamMap_id] at h
  exact h.symm

theorem tauDeRhamMap_involutive (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) (r : ℕ) :
    Function.Involutive (tauDeRhamMap F hF hτ ia r) :=
  deRhamMap_involutive_aux (tauEtaleChart F hF hτ ia) (tauEtaleChart_comp F hF hτ ia) r

theorem tauPolynomial_map {S : Type*} [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Fin 6) R) :
    tauPolynomial S (map f P) = map f (tauPolynomial R P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    by_cases hk : k.val < 3 <;> simp [hP, hk]

theorem tauPolynomial_localized :
    tauPolynomial (Rloc R) (localizedF R) = localizedF R := by
  rw [localizedF, tauPolynomial_map, tauPolynomial_universal]

theorem tauPolynomial_fermat : tauPolynomial R (fermatF R) = fermatF R := by
  simp only [fermatF, map_sum, map_pow]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.val < 3
  · simp only [tauPolynomial_X, hk, ↓reduceIte]
  · simp only [tauPolynomial_X, hk, ↓reduceIte]
    ring

theorem fermatF_homogeneous : (fermatF R).IsHomogeneous 6 := by
  apply IsHomogeneous.sum
  intro k _
  exact isHomogeneous_X_pow k 6

/-- Bounded monomials detect no element of the Fermat Jacobian ideal. -/
theorem fermat_jacobian_coeff_zero (P : MvPolynomial (Fin 6) R)
    (hP : P ∈ jacobianIdeal (fermatF R)) (e : Tuple) (he : ∀ k, e k ≤ 4) :
    P.coeff (toExp e) = 0 := by
  let I : Ideal (MvPolynomial (Fin 6) R) :=
    Ideal.span ((fun m : Exp ↦ monomial m (1 : R)) ''
      Set.range (fun i : Fin 6 ↦ Finsupp.single i 5))
  have hle : jacobianIdeal (fermatF R) ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change pderiv i (fermatF R) ∈ I
    rw [pderiv_fermat, X_pow_eq_monomial]
    exact I.mul_mem_left _ (Ideal.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)
  by_contra hn
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := mem_ideal_span_monomial_image.mp (hle hP)
    (toExp e) (mem_support_iff.mpr hn)
  have h := hi i
  simp only [Finsupp.single_eq_same, toExp_apply] at h
  have hb := he i
  omega

/-! ## Descent on a finite principal affine cover -/

/-- The structure-sheaf equalizer theorem with an indexed finite list of denominators.
Repeated denominators are allowed, as they are on the thirty-open Jacobian cover. -/
theorem indexed_localization_glue {A I : Type*} [CommRing A] [Fintype I]
    (f : I → A) (hspan : Ideal.span (Set.range f) = ⊤)
    (g : (i : I) → Localization.Away (f i))
    (h : ∀ i j : I,
      IsLocalization.Away.awayToAwayRight (P := Localization.Away (f i * f j))
        (f i) (f j) (g i) = IsLocalization.Away.awayToAwayLeft (f j) (f i) (g j)) :
    ∃! x : A, ∀ i : I, algebraMap A (Localization.Away (f i)) x = g i := by
  classical
  apply existsUnique_of_exists_of_unique
  · choose n r hr using fun i ↦ IsLocalization.Away.surj (f i) (g i)
    let N := Finset.univ.sup n
    let r' i := f i ^ (N - n i) * r i
    have hr' i : g i * algebraMap A _ (f i ^ N) = algebraMap A _ (r' i) := by
      dsimp only [r']
      rw [map_mul, ← hr, mul_left_comm, ← map_pow, ← map_mul, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]
    have hpair i j : ∃ m, (f i * f j) ^ m * (r' i * f j ^ N) =
        (f i * f j) ^ m * (r' j * f i ^ N) :=
      IsLocalization.Away.exists_of_eq (S := Localization.Away (f i * f j)) _ (by
        simp_rw [map_mul,
          ← IsLocalization.Away.awayToAwayRight_eq (S := Localization.Away (f i))
            (f i) (f j) (r' i),
          ← IsLocalization.Away.awayToAwayLeft_eq (S := Localization.Away (f j))
            (f j) (f i) (r' j),
          ← hr', map_mul, IsLocalization.Away.awayToAwayRight_eq,
          IsLocalization.Away.awayToAwayLeft_eq, h, mul_assoc, ← map_mul, mul_comm])
    choose m hm using hpair
    let M := Finset.univ.sup (fun ij : I × I ↦ m ij.1 ij.2)
    have hpair' i j : (f i * f j) ^ M * (r' i * f j ^ N) =
        (f i * f j) ^ M * (r' j * f i ^ N) := by
      have hle : m i j ≤ M :=
        Finset.le_sup (f := fun ij : I × I ↦ m ij.1 ij.2) (Finset.mem_univ (i, j))
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hm, ← mul_assoc]
    let L := M + N
    let r'' i := f i ^ M * r' i
    have hr'' i : g i * algebraMap A _ (f i ^ L) = algebraMap A _ (r'' i) := by
      dsimp only [r'', L]
      rw [map_mul, ← hr', mul_left_comm, ← map_mul, ← pow_add]
    have hpair'' i j : r'' i * f j ^ L = r'' j * f i ^ L := by
      dsimp only [r'', L]
      rw [pow_add, mul_mul_mul_comm, ← mul_pow, hpair', mul_comm (f i),
        mul_pow, mul_mul_mul_comm, ← pow_add]
    have hpow : Ideal.span (Set.range (fun i ↦ f i ^ L)) = ⊤ := by
      rw [Set.range_comp' (fun x : A ↦ x ^ L) f]
      exact Ideal.span_pow_eq_top _ hspan L
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
      ((Ideal.eq_top_iff_one _).mp hpow)
    refine ⟨∑ j, c j * r'' j, fun i ↦
      ((IsLocalization.Away.algebraMap_isUnit (f i)).pow L).mul_left_inj.mp ?_⟩
    simp_rw [← map_pow, hr'', ← map_mul, Finset.sum_mul, mul_assoc, hpair'' _ i,
      mul_left_comm (c _), ← Finset.mul_sum, ← smul_eq_mul (a := c _), hc, mul_one]
  · intro x y hx hy
    apply Localization.algebraMap_injective_of_span_eq_top (Set.range f) hspan
    funext a
    rcases a with ⟨_, ⟨i, rfl⟩⟩
    exact (hx i).trans (hy i).symm

/-- Matching functions on the five Jacobian opens descend uniquely to the affine chart. -/
theorem chart_localization_glue (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (a : Fin 6)
    (g : (i : AffineCoord a) → Localization.Away (dehomogPart a i.1 F))
    (hg : ∀ i j : AffineCoord a,
      IsLocalization.Away.awayToAwayRight
        (P := Localization.Away (dehomogPart a i.1 F * dehomogPart a j.1 F))
        (dehomogPart a i.1 F) (dehomogPart a j.1 F) (g i) =
      IsLocalization.Away.awayToAwayLeft
        (dehomogPart a j.1 F) (dehomogPart a i.1 F) (g j)) :
    ∃! x : chartRing F a, ∀ i : AffineCoord a,
      algebraMap (chartRing F a) (Localization.Away (dehomogPart a i.1 F)) x = g i :=
  indexed_localization_glue _ (chartJacobianIdeal_eq_top F hF hs a) g hg

/-- Tau's normalized diagonal action on the four genuine coordinate differentials. -/
theorem tauKaehlerBasis (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) (k : EtaleCoord ia) :
    HodgeComputer.CechDeRham.kaehlerMap (tauEtaleChart F hF hτ ia)
      (chartKaehlerBasis F ia k) =
        ((tauSign ℤ ia.1.2 : ℤ) * (tauSign ℤ k.1 : ℤ)) • chartKaehlerBasis F ia k := by
  simp only [chartKaehlerBasis_apply, HodgeComputer.CechDeRham.kaehlerMap_D,
    tauEtaleChart_apply]
  by_cases ha : ia.1.2.val < 3 <;> by_cases hk : k.1.val < 3 <;>
    simp [tauAffine_X, tauSign, ha, hk]

/-- Tau pullback respects exterior products in every degree. -/
theorem tauDeRhamMap_wedge (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) (r s : ℕ)
    (v : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) r)
    (w : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) s) :
    tauDeRhamMap F hF hτ ia (r + s) (HodgeComputer.CechDeRham.deRhamWedge R _ r s v w) =
      HodgeComputer.CechDeRham.deRhamWedge R _ r s
        (tauDeRhamMap F hF hτ ia r v) (tauDeRhamMap F hF hτ ia s w) :=
  HodgeComputer.CechDeRham.deRhamMap_wedge _ _ _ _ _

/-- Exterior powers above the relative dimension four vanish on every Jacobian chart. -/
theorem chartForm_eq_zero (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) (r : ℕ)
    (hr : 4 < r) (w : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) r) :
    w = 0 := by
  apply ((chartKaehlerBasis F ia).exteriorPower r).repr.injective
  ext s
  have hs := Finset.card_le_univ s.1
  rw [s.2, card_etaleCoord] at hs
  omega

/-- In particular all local four-forms are de Rham closed. -/
theorem chartTopForm_closed (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (w : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4) :
    HodgeComputer.CechDeRham.deRhamDiff R _ 4 w = 0 :=
  chartForm_eq_zero F ia 5 (by decide) _

/-! ## Tau on the residue generator -/

/-- Increasing enumeration of the four independent coordinates. -/
def orderedEtaleCoord (ia : ChartIdx) : Fin 4 ↪o EtaleCoord ia :=
  Set.powersetCard.ofFinEmbEquiv.symm (chartTopIndex ia)

theorem orderedEtaleCoord_bijective (ia : ChartIdx) :
    Function.Bijective (orderedEtaleCoord ia) := by
  refine ⟨(orderedEtaleCoord ia).injective, fun k ↦ ?_⟩
  exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (chartTopIndex ia) k).mpr
    (by simp [chartTopIndex])

theorem chartVolume_coe (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    (chartVolume F ia : HodgeComputer.CechDeRham.DeRhamAlg R (etaleChartRing F ia)) =
      ExteriorAlgebra.ιMulti (etaleChartRing F ia) 4
        (fun j ↦ chartKaehlerBasis F ia (orderedEtaleCoord ia j)) := by
  exact congrArg Subtype.val
    (exteriorPower.basis_apply (etaleChartRing F ia) 4 (chartKaehlerBasis F ia)
      (chartTopIndex ia))

private theorem exterior_end_map_ιMulti_zsmul {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M]
    (f : ExteriorAlgebra A M → ExteriorAlgebra A M) (h1 : f 1 = 1)
    (hmul : ∀ x y, f (x * y) = f x * f y) (n : ℕ)
    (b : Fin n → M) (s : Fin n → ℤ)
    (h : ∀ j, f (ExteriorAlgebra.ι A (b j)) = s j • ExteriorAlgebra.ι A (b j)) :
    f (ExteriorAlgebra.ιMulti A n b) =
      (∏ j, s j) • ExteriorAlgebra.ιMulti A n b := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, hmul, h 0,
      ih (Matrix.vecTail b) (Matrix.vecTail s) (fun j ↦ h j.succ)]
    simp only [Fin.prod_univ_succ, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.vecTail, Function.comp_apply, Int.mul_comm]

private theorem tau_independent_sign_product : ∀ ia : ChartIdx,
    (∏ k : EtaleCoord ia, (tauSign ℤ ia.1.2 : ℤ) * (tauSign ℤ k.1 : ℤ)) =
      -((tauSign ℤ ia.1.2 : ℤ) * (tauSign ℤ ia.1.1 : ℤ)) := by
  decide +kernel

/-- Tau's action on the ordered coordinate volume, including affine normalization. -/
theorem tau_chartVolume (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) :
    tauDeRhamMap F hF hτ ia 4 (chartVolume F ia) =
      -((tauSign ℤ ia.1.2 : ℤ) * (tauSign ℤ ia.1.1 : ℤ)) • chartVolume F ia := by
  have hp : (∏ j : Fin 4,
      (tauSign ℤ ia.1.2 : ℤ) * (tauSign ℤ (orderedEtaleCoord ia j).1 : ℤ)) =
      -((tauSign ℤ ia.1.2 : ℤ) * (tauSign ℤ ia.1.1 : ℤ)) :=
    (Fintype.prod_bijective (orderedEtaleCoord ia) (orderedEtaleCoord_bijective ia)
      _ _ (fun _ ↦ rfl)).trans (tau_independent_sign_product ia)
  have ht := exterior_end_map_ιMulti_zsmul
    (A := etaleChartRing F ia) (M := KaehlerDifferential R (etaleChartRing F ia))
    (HodgeComputer.CechDeRham.deRhamAlgMap (tauEtaleChart F hF hτ ia))
    (map_one _) (map_mul _) 4
    (fun j ↦ chartKaehlerBasis F ia (orderedEtaleCoord ia j))
    (fun j ↦ (tauSign ℤ ia.1.2 : ℤ) * (tauSign ℤ (orderedEtaleCoord ia j).1 : ℤ))
    (fun j ↦ by
      change HodgeComputer.CechDeRham.deRhamAlgMap (tauEtaleChart F hF hτ ia)
        (ExteriorAlgebra.ι _ (chartKaehlerBasis F ia (orderedEtaleCoord ia j))) = _
      rw [HodgeComputer.CechDeRham.deRhamAlgMap_ι,
        tauKaehlerBasis F hF hτ ia (orderedEtaleCoord ia j)]
      simp only [map_zsmul])
  rw [hp] at ht
  apply Subtype.ext
  change HodgeComputer.CechDeRham.deRhamAlgMap (tauEtaleChart F hF hτ ia)
    (chartVolume F ia).1 =
      -((tauSign ℤ ia.1.2 : ℤ) * (tauSign ℤ ia.1.1 : ℤ)) • (chartVolume F ia).1
  simpa only [chartVolume_coe] using ht

theorem tauEtaleChart_partial (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) :
    tauEtaleChart F hF hτ ia
      (etaleChartMap F ia (dehomog ia.1.2 (pderiv ia.1.1 F))) =
        ((tauSign ℤ ia.1.2 : ℤ) * (tauSign ℤ ia.1.1 : ℤ)) •
          etaleChartMap F ia (dehomog ia.1.2 (pderiv ia.1.1 F)) := by
  rw [tauEtaleChart_apply, tauAffine_dehomog _ _ hF.pderiv,
    tauPolynomial_partial_of_fixed F hτ]
  by_cases ha : ia.1.2.val < 3 <;> by_cases hi : ia.1.1.val < 3 <;>
    norm_num [tauSign, ha, hi]

theorem tau_chartPartialUnit (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) :
    Units.map (tauEtaleChart F hF hτ ia).toMonoidHom
      (etaleChart_partial_isUnit F ia).unit =
        (tauSign (etaleChartRing F ia) ia.1.2 * tauSign (etaleChartRing F ia) ia.1.1) *
          (etaleChart_partial_isUnit F ia).unit := by
  apply Units.ext
  have ht := tauEtaleChart_partial F hF hτ ia
  by_cases ha : ia.1.2.val < 3 <;> by_cases hi : ia.1.1.val < 3 <;>
    simpa [tauSign, ha, hi] using ht

/-! ## The residue tau character -/

private theorem unit_map_signed_inverse {A : Type*} [CommRing A]
    (f : A →+* A) (u s : Aˣ) (d : ℕ) (hs : s * s = 1)
    (hu : Units.map f.toMonoidHom u = s * u) :
    Units.map f.toMonoidHom ((-1 : Aˣ) ^ d * u⁻¹) = s * ((-1 : Aˣ) ^ d * u⁻¹) := by
  have hm : Units.map f.toMonoidHom (-1 : Aˣ) = -1 := by
    apply Units.ext
    simp
  have hi : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs
  rw [map_mul, map_pow, map_inv, hm, hu, mul_inv_rev, hi]
  ac_rfl

private theorem tauSign_product_sq (A : Type*) [CommRing A] (a i : Fin 6) :
    (tauSign A a * tauSign A i) * (tauSign A a * tauSign A i) = 1 := by
  by_cases ha : a.val < 3 <;> by_cases hi : i.val < 3 <;> simp [tauSign, ha, hi]

private theorem tauSign_product_zsmul (A : Type*) [CommRing A] (a i : Fin 6) (c : A) :
    (↑(tauSign A a * tauSign A i) : A) * c =
      ((tauSign ℤ a : ℤ) * (tauSign ℤ i : ℤ)) • c := by
  by_cases ha : a.val < 3 <;> by_cases hi : i.val < 3 <;> simp [tauSign, ha, hi]

theorem tau_chartResidueUnit (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) :
    Units.map (tauEtaleChart F hF hτ ia).toMonoidHom (chartResidueUnit F ia) =
      (tauSign (etaleChartRing F ia) ia.1.2 * tauSign (etaleChartRing F ia) ia.1.1) *
        chartResidueUnit F ia :=
  unit_map_signed_inverse (tauEtaleChart F hF hτ ia).toRingHom
    (etaleChart_partial_isUnit F ia).unit _ (residueSignExponent ia)
    (tauSign_product_sq _ _ _) (tau_chartPartialUnit F hF hτ ia)

theorem tau_chartResidueUnit_val (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) :
    tauEtaleChart F hF hτ ia (chartResidueUnit F ia : etaleChartRing F ia) =
      ((tauSign ℤ ia.1.2 : ℤ) * (tauSign ℤ ia.1.1 : ℤ)) •
        (chartResidueUnit F ia : etaleChartRing F ia) := by
  have h := congrArg (fun u : (etaleChartRing F ia)ˣ ↦ (u : etaleChartRing F ia))
    (tau_chartResidueUnit F hF hτ ia)
  change tauEtaleChart F hF hτ ia (chartResidueUnit F ia : etaleChartRing F ia) =
    (↑(tauSign (etaleChartRing F ia) ia.1.2 * tauSign (etaleChartRing F ia) ia.1.1) :
      etaleChartRing F ia) * (chartResidueUnit F ia : etaleChartRing F ia) at h
  exact h.trans (tauSign_product_zsmul _ _ _ _)

private theorem opposite_character_smul {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (q : ℤ) (hq : q * q = 1) (c : A) (w : M) :
    (q • c) • ((-q) • w) = -(c • w) := by
  calc
    (q • c) • ((-q) • w) = q • (c • ((-q) • w)) := smul_assoc q c _
    _ = q • ((-q) • (c • w)) := congrArg (fun v : M ↦ q • v) (smul_comm c (-q) w)
    _ = (q * (-q)) • (c • w) := (mul_smul q (-q) (c • w)).symm
    _ = -(c • w) := by rw [mul_neg, hq, neg_one_smul]

theorem omegaCYChart_eq_scalar (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    omegaCYChart F ia = (chartResidueUnit F ia : etaleChartRing F ia) • chartVolume F ia :=
  Units.smul_def (chartResidueUnit F ia) (chartVolume F ia)

/-- The explicit local Calabi–Yau generator has tau character minus one. -/
theorem omegaCYChart_tau (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) :
    tauDeRhamMap F hF hτ ia 4 (omegaCYChart F ia) = -omegaCYChart F ia := by
  let q : ℤ := (tauSign ℤ ia.1.2 : ℤ) * (tauSign ℤ ia.1.1 : ℤ)
  have hq : q * q = 1 := by
    have h := congrArg (fun u : ℤˣ ↦ (u : ℤ)) (tauSign_product_sq ℤ ia.1.2 ia.1.1)
    simpa only [Units.val_mul, Units.val_one] using h
  calc
    tauDeRhamMap F hF hτ ia 4 (omegaCYChart F ia) =
        tauDeRhamMap F hF hτ ia 4
          ((chartResidueUnit F ia : etaleChartRing F ia) • chartVolume F ia) :=
      congrArg (tauDeRhamMap F hF hτ ia 4) (omegaCYChart_eq_scalar F ia)
    _ = tauEtaleChart F hF hτ ia (chartResidueUnit F ia : etaleChartRing F ia) •
        tauDeRhamMap F hF hτ ia 4 (chartVolume F ia) :=
      HodgeComputer.CechDeRham.deRhamMap_smul (tauEtaleChart F hF hτ ia) 4 _ _
    _ = (q • (chartResidueUnit F ia : etaleChartRing F ia)) •
        ((-q) • chartVolume F ia) :=
      congrArg₂ (fun (a : etaleChartRing F ia)
        (w : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4) ↦ a • w)
        (tau_chartResidueUnit_val F hF hτ ia) (tau_chartVolume F hF hτ ia)
    _ = -((chartResidueUnit F ia : etaleChartRing F ia) • chartVolume F ia) :=
      opposite_character_smul q hq _ _
    _ = -omegaCYChart F ia := congrArg Neg.neg (omegaCYChart_eq_scalar F ia).symm

/-! ## Contraction and homogeneous Euler forms -/

private theorem contraction_ιMulti_mem {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (l : Module.Dual A M) (r : ℕ)
    (v : Fin (r + 1) → M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A M)) l
      (ExteriorAlgebra.ιMulti A (r + 1) v) ∈ ⋀[A]^r M := by
  induction r with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
      CliffordAlgebra.contractLeft_ι, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (by simp [ExteriorAlgebra.exteriorPower])
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul]
    apply Submodule.sub_mem
    · exact Submodule.smul_mem _ _
        (ExteriorAlgebra.ιMulti_range A (r + 1) (Set.mem_range_self _))
    · have h1 : ExteriorAlgebra.ι A (v 0) ∈ ⋀[A]^1 M := by simp
      have hmul := SetLike.GradedMul.mul_mem h1 (ih (Matrix.vecTail v))
      simpa only [Nat.add_comm 1 r] using hmul

theorem contraction_mem_exteriorPower {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (l : Module.Dual A M) (r : ℕ)
    {x : ExteriorAlgebra A M} (hx : x ∈ ⋀[A]^(r + 1) M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A M)) l x ∈ ⋀[A]^r M := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A (r + 1)] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    exact contraction_ιMulti_mem l r v
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-- Interior multiplication lowers exterior degree by one. -/
def contractExteriorPower {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (l : Module.Dual A M) (r : ℕ) : (⋀[A]^(r + 1) M) →ₗ[A] (⋀[A]^r M) where
  toFun x := ⟨CliffordAlgebra.contractLeft l x.1, contraction_mem_exteriorPower l r x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' a x := Subtype.ext (map_smul _ a x.1)

/-- The free homogeneous coordinate differentials before imposing the hypersurface equation. -/
abbrev AmbientCotangent (A : Type*) := Fin 6 → A

/-- Contraction with the `i`th coordinate vector. -/
def coordinateCovector (A : Type*) [CommRing A] (i : Fin 6) :
    Module.Dual A (AmbientCotangent A) := LinearMap.proj i

@[simp] theorem coordinateCovector_apply {A : Type*} [CommRing A]
    (i : Fin 6) (v : AmbientCotangent A) : coordinateCovector A i v = v i := rfl

/-- The six-coordinate volume. -/
def freeCoordinateVolume (A : Type*) [CommRing A] : ⋀[A]^6 (AmbientCotangent A) :=
  exteriorPower.ιMulti A 6 (Pi.basisFun A (Fin 6))

/-- The projective Euler form `ι_E(dx₀ ∧ ⋯ ∧ dx₅)`. -/
def freeEulerForm {A : Type*} [CommRing A] (z : Fin 6 → A) :
    ⋀[A]^5 (AmbientCotangent A) :=
  contractExteriorPower (∑ k, z k • coordinateCovector A k) 5 (freeCoordinateVolume A)

/-- The once-contracted Euler form. -/
def freeResidueOne {A : Type*} [CommRing A] (z : Fin 6 → A) (i : Fin 6) :
    ⋀[A]^4 (AmbientCotangent A) :=
  contractExteriorPower (coordinateCovector A i) 4 (freeEulerForm z)

/-- The twice-contracted Euler form `Ωᵢⱼ = ιⱼ ιᵢ Ω_Euler`. -/
def freeResidueTwo {A : Type*} [CommRing A] (z : Fin 6 → A) (i j : Fin 6) :
    ⋀[A]^3 (AmbientCotangent A) :=
  contractExteriorPower (coordinateCovector A j) 3 (freeResidueOne z i)

@[simp] theorem freeResidueTwo_self {A : Type*} [CommRing A] (z : Fin 6 → A) (i : Fin 6) :
    freeResidueTwo z i i = 0 := by
  apply Subtype.ext
  simp only [freeResidueTwo, freeResidueOne, contractExteriorPower,
    LinearMap.coe_mk, AddHom.coe_mk]
  generalize (freeEulerForm z).1 = w
  exact CliffordAlgebra.contractLeft_contractLeft _ _

theorem freeResidueTwo_antisymm {A : Type*} [CommRing A] (z : Fin 6 → A) (i j : Fin 6) :
    freeResidueTwo z j i = -freeResidueTwo z i j := by
  apply Subtype.ext
  simp only [freeResidueTwo, freeResidueOne, contractExteriorPower,
    LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_neg]
  generalize (freeEulerForm z).1 = w
  exact CliffordAlgebra.contractLeft_comm _ _ _

/-! ## The homogeneous gradient identity for the Euler forms -/

/-- The free module on six coordinate differentials has no exterior degrees above six. -/
theorem ambientForm_eq_zero {A : Type*} [CommRing A] (r : ℕ) (hr : 6 < r)
    (w : ⋀[A]^r (AmbientCotangent A)) : w = 0 := by
  apply ((Pi.basisFun A (Fin 6)).exteriorPower r).repr.injective
  ext s
  have hs := Finset.card_le_univ s.1
  rw [s.2] at hs
  simp only [Fintype.card_fin] at hs
  omega

/-- Wedge with a vector and contraction with the Euler covector satisfy the Euler identity. -/
theorem freeEuler_wedge {A : Type*} [CommRing A] (z v : Fin 6 → A) :
    ExteriorAlgebra.ι A v * (freeEulerForm z).1 =
      (∑ k, z k * v k) • (freeCoordinateVolume A).1 := by
  have hm : ExteriorAlgebra.ι A v * (freeCoordinateVolume A).1 = 0 := by
    have h1 : ExteriorAlgebra.ι A v ∈ ⋀[A]^1 (AmbientCotangent A) := by simp
    exact congrArg Subtype.val
      (ambientForm_eq_zero 7 (by decide)
        ⟨_, SetLike.GradedMul.mul_mem h1 (freeCoordinateVolume A).2⟩)
  have hc := CliffordAlgebra.contractLeft_ι_mul
    (Q := (0 : QuadraticForm A (AmbientCotangent A)))
    (∑ k, z k • coordinateCovector A k) v (freeCoordinateVolume A).1
  rw [hm, map_zero] at hc
  have hval : (∑ k, z k • coordinateCovector A k) v = ∑ k, z k * v k := by
    simp [coordinateCovector]
  rw [hval] at hc
  exact (sub_eq_zero.mp hc.symm).symm

theorem freeResidueTwo_coe {A : Type*} [CommRing A] (z : Fin 6 → A) (i j : Fin 6) :
    (freeResidueTwo z i j).1 =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
        (coordinateCovector A j)
        (CliffordAlgebra.contractLeft (coordinateCovector A i) (freeEulerForm z).1) := by
  dsimp only [freeResidueTwo, freeResidueOne, contractExteriorPower]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]

private theorem linear_triple_leibniz {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (a b c : M →ₗ[A] M) (L : M → M)
    (av bv cv : A) (ha : ∀ w, a (L w) = av • w - L (a w))
    (hb : ∀ w, b (L w) = bv • w - L (b w))
    (hc : ∀ w, c (L w) = cv • w - L (c w)) (w : M) :
    c (b (a (L w))) = av • c (b w) - bv • c (a w) + cv • b (a w) - L (c (b (a w))) := by
  simp only [ha, hb, hc, map_sub, map_smul]
  abel

private theorem linear_gradient_identity {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (a b c : M →ₗ[A] M) (L : M → M)
    (av bv cv : A) (ha : ∀ w, a (L w) = av • w - L (a w))
    (hb : ∀ w, b (L w) = bv • w - L (b w))
    (hc : ∀ w, c (L w) = cv • w - L (c w)) (w t : M) (s : A)
    (h : L w = s • t) :
    av • c (b w) - bv • c (a w) + cv • b (a w) =
      L (c (b (a w))) + s • c (b (a t)) := by
  have hL := linear_triple_leibniz a b c L av bv cv ha hb hc w
  have hE := congrArg (fun x ↦ c (b (a x))) h
  have hS := (c.comp (b.comp a)).map_smul s t
  simp only [LinearMap.comp_apply] at hS
  exact eq_add_of_sub_eq' (hL.symm.trans (hE.trans hS))

/-- The three-contraction gradient identity, prior to imposing `F = dF = 0`. -/
theorem freeResidueTwo_gradient {A : Type*} [CommRing A] (z v : Fin 6 → A)
    (i j k : Fin 6) :
    v i • (freeResidueTwo z j k).1 - v j • (freeResidueTwo z i k).1 +
        v k • (freeResidueTwo z i j).1 =
      ExteriorAlgebra.ι A v *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
            (coordinateCovector A k) (freeResidueTwo z i j).1 +
        (∑ m, z m * v m) •
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
            (coordinateCovector A k)
            (CliffordAlgebra.contractLeft (coordinateCovector A j)
              (CliffordAlgebra.contractLeft (coordinateCovector A i)
                (freeCoordinateVolume A).1)) := by
  have hE := freeEuler_wedge z v
  simp only [ExteriorAlgebra.ι] at hE ⊢
  simp only [freeResidueTwo_coe]
  generalize (freeEulerForm z).1 = w at hE ⊢
  generalize (freeCoordinateVolume A).1 = t at hE ⊢
  have h := linear_gradient_identity (A := A) (M := ExteriorAlgebra A (AmbientCotangent A))
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
      (coordinateCovector A i))
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
      (coordinateCovector A j))
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
      (coordinateCovector A k))
    (fun w ↦ CliffordAlgebra.ι (0 : QuadraticForm A (AmbientCotangent A)) v * w) (v i) (v j) (v k)
    (fun w ↦ CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm A (AmbientCotangent A))) (coordinateCovector A i) v w)
    (fun w ↦ CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm A (AmbientCotangent A))) (coordinateCovector A j) v w)
    (fun w ↦ CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm A (AmbientCotangent A))) (coordinateCovector A k) v w)
    w t (∑ m, z m * v m)
    hE
  exact h

/-- After imposing the Euler and differential relations, the gradient gives a Koszul cocycle. -/
theorem freeResidueTwo_map_gradient {A N : Type*} [CommRing A]
    [AddCommGroup N] [Module A N] (f : AmbientCotangent A →ₗ[A] N)
    (z v : Fin 6 → A) (hE : ∑ m, z m * v m = 0) (hD : f v = 0)
    (i j k : Fin 6) :
    v i • exteriorPower.map 3 f (freeResidueTwo z j k) -
      v j • exteriorPower.map 3 f (freeResidueTwo z i k) +
      v k • exteriorPower.map 3 f (freeResidueTwo z i j) = 0 := by
  apply Subtype.ext
  have h := congrArg (ExteriorAlgebra.map f) (freeResidueTwo_gradient z v i j k)
  simp only [map_add, map_sub, map_smul, map_mul, ExteriorAlgebra.map_apply_ι,
    hD, map_zero, zero_mul, hE, zero_smul, add_zero] at h
  simpa only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
    exteriorPower.coe_map, Submodule.coe_zero] using h

/-! ## Descent from the actual Jacobian overlaps to an affine chart -/

/-- A Jacobian chart in the affine coordinate patch `xₐ = 1`. -/
abbrev affineChartIdx (a : Fin 6) (i : AffineCoord a) : ChartIdx := ⟨(i.1, a), i.2⟩

@[simp] theorem overlapScale_same (F : MvPolynomial (Fin 6) R) (a : Fin 6)
    (i j : AffineCoord a) :
    overlapScale F (affineChartIdx a i) (affineChartIdx a j) = 1 := by
  apply Units.ext
  change (↑(overlap_units F (affineChartIdx a i) (affineChartIdx a j)).2.1.unit :
    overlapRing F (affineChartIdx a i) (affineChartIdx a j)) = 1
  rw [IsUnit.unit_spec]
  simp [overlapCoord]

theorem overlapRightBase_same (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (a : Fin 6) (i j : AffineCoord a) :
    overlapRightBase F hF (affineChartIdx a i) (affineChartIdx a j) =
      overlapBase F (affineChartIdx a i) (affineChartIdx a j) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  have hc : chartMap F a (X k) = chartCoord F a k.1 := by simp [chartCoord]
  change overlapRightBase F hF (affineChartIdx a i) (affineChartIdx a j)
    (chartMap F a (X k)) = _
  rw [hc, overlapRightBase_coord, overlapScale_same]
  simpa only [overlapCoord, inv_one, Units.val_one, one_mul, AlgHom.comp_apply, chartMap] using
    congrArg (overlapBase F (affineChartIdx a i) (affineChartIdx a j)) hc.symm

theorem resLeft_base (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (x : chartRing F ia.1.2) :
    resLeft F ia jb (algebraMap _ (etaleChartRing F ia) x) = overlapBase F ia jb x :=
  IsLocalization.Away.lift_eq _ (overlap_units F ia jb).1 x

theorem resRight_base (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb : ChartIdx) (x : chartRing F jb.1.2) :
    resRight F hF ia jb (algebraMap _ (etaleChartRing F jb) x) =
      overlapRightBase F hF ia jb x :=
  IsLocalization.Away.lift_eq _ (overlapRight_partial_isUnit F hF ia jb) x

/-- Matching functions on the actual five Jacobian charts descend to their affine patch. -/
theorem actual_chart_localization_glue (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (a : Fin 6)
    (g : (i : AffineCoord a) → Localization.Away (dehomogPart a i.1 F))
    (hg : ∀ i j : AffineCoord a,
      resLeft F (affineChartIdx a i) (affineChartIdx a j) (g i) =
        resRight F hF (affineChartIdx a i) (affineChartIdx a j) (g j)) :
    ∃! x : chartRing F a, ∀ i : AffineCoord a,
      algebraMap (chartRing F a) (Localization.Away (dehomogPart a i.1 F)) x = g i := by
  apply chart_localization_glue F hF hs a g
  intro i j
  let A := chartRing F a
  let fi := dehomogPart a i.1 F
  let fj := dehomogPart a j.1 F
  let T := overlapRing F (affineChartIdx a i) (affineChartIdx a j)
  have hd : overlapDenominator F (affineChartIdx a i) (affineChartIdx a j) = fi * fj := by
    simp [overlapDenominator, affineChartIdx, fi, fj]
  let : IsLocalization.Away (fi * fj) T :=
    Eq.mp (congrArg (fun d : chartRing F a ↦ IsLocalization.Away d T) hd)
      (inferInstance : IsLocalization.Away
        (overlapDenominator F (affineChartIdx a i) (affineChartIdx a j)) T)
  let e : Localization.Away (fi * fj) ≃ₐ[A] T :=
    IsLocalization.algEquiv (Submonoid.powers (fi * fj)) _ _
  have hl : e.toRingHom.comp (IsLocalization.Away.awayToAwayRight
      (P := Localization.Away (fi * fj)) fi fj) =
        (resLeft F (affineChartIdx a i) (affineChartIdx a j)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers fi)
    apply RingHom.ext
    intro x
    change e (IsLocalization.Away.awayToAwayRight fi fj
      (algebraMap A (Localization.Away fi) x)) =
        resLeft F (affineChartIdx a i) (affineChartIdx a j)
          (algebraMap A (Localization.Away fi) x)
    rw [IsLocalization.Away.awayToAwayRight_eq, e.commutes, resLeft_base]
    rfl
  have hr : e.toRingHom.comp (IsLocalization.Away.awayToAwayLeft
      (P := Localization.Away (fi * fj)) fj fi) =
        (resRight F hF (affineChartIdx a i) (affineChartIdx a j)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers fj)
    apply RingHom.ext
    intro x
    change e (IsLocalization.Away.awayToAwayLeft fj fi
      (algebraMap A (Localization.Away fj) x)) =
        resRight F hF (affineChartIdx a i) (affineChartIdx a j)
          (algebraMap A (Localization.Away fj) x)
    rw [IsLocalization.Away.awayToAwayLeft_eq, e.commutes, resRight_base,
      overlapRightBase_same]
    rfl
  apply e.injective
  exact (congrArg (fun f ↦ f (g i)) hl).trans
    ((hg i j).trans (congrArg (fun f ↦ f (g j)) hr).symm)

/-- A matching family on all thirty Jacobian charts has a unique section on each of the six affine patches. -/
theorem matching_etale_affine_descent (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (f : (ia : ChartIdx) → etaleChartRing F ia)
    (hf : ∀ ia jb : ChartIdx, resLeft F ia jb (f ia) = resRight F hF ia jb (f jb)) :
    ∃! g : (a : Fin 6) → chartRing F a, ∀ (a : Fin 6) (i : AffineCoord a),
      algebraMap (chartRing F a) (Localization.Away (dehomogPart a i.1 F)) (g a) =
        f (affineChartIdx a i) := by
  classical
  have hglue (a : Fin 6) := actual_chart_localization_glue F hF hs a
    (fun i ↦ f (affineChartIdx a i))
    (fun i j ↦ hf (affineChartIdx a i) (affineChartIdx a j))
  choose g hg using fun a ↦ (hglue a).exists
  refine ⟨g, hg, ?_⟩
  intro g' hg'
  funext a
  exact (hglue a).unique (hg' a) (hg a)

/-! ## Homogeneous exterior forms under coordinate normalization -/

private theorem rankone_product {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    (c a : A) (x y U V : B) (n : ℕ) (hxy : x * y = -(y * x)) (hyy : y * y = 0) :
    (c • x + a • y) * (c ^ (n + 1) • U + c ^ n • (y * V)) =
      c ^ (n + 2) • (x * U) + c ^ (n + 1) • (y * (a • U - x * V)) := by
  simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm ]
  rw [← mul_assoc y y V, hyy, zero_mul, smul_zero, add_zero]
  rw [← mul_assoc x y V, hxy, neg_mul, mul_assoc]
  module

private theorem rankone_map_ιMulti {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (c : A) (f : M →ₗ[A] N) (l : Module.Dual A M) (v : N) (n : ℕ)
    (xs : Fin (n + 1) → M) :
    ExteriorAlgebra.map (c • f + (LinearMap.toSpanSingleton A N v).comp l)
        (ExteriorAlgebra.ιMulti A (n + 1) xs) =
      c ^ (n + 1) • ExteriorAlgebra.map f (ExteriorAlgebra.ιMulti A (n + 1) xs) +
        c ^ n • (ExteriorAlgebra.ι A v * ExteriorAlgebra.map f
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A M)) l
            (ExteriorAlgebra.ιMulti A (n + 1) xs))) := by
  let g := c • f + (LinearMap.toSpanSingleton A N v).comp l
  let Φ := ExteriorAlgebra.map f
  let Ψ := ExteriorAlgebra.map g
  have hi (x : M) : Ψ (ExteriorAlgebra.ι A x) =
      c • Φ (ExteriorAlgebra.ι A x) + l x • ExteriorAlgebra.ι A v := by
    simp [Φ, Ψ, g, ExteriorAlgebra.map_apply_ι]
  change Ψ (ExteriorAlgebra.ιMulti A (n + 1) xs) =
    c ^ (n + 1) • Φ (ExteriorAlgebra.ιMulti A (n + 1) xs) +
      c ^ n • (ExteriorAlgebra.ι A v * Φ
        (CliffordAlgebra.contractLeft l (ExteriorAlgebra.ιMulti A (n + 1) xs)))
  induction n with
  | zero =>
    simp only [Nat.zero_add, ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
      mul_one, hi, pow_one, pow_zero, one_smul, CliffordAlgebra.contractLeft_ι,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, mul_smul_comm]
  | succ n ih =>
    let W := ExteriorAlgebra.ιMulti A (n + 1) (Matrix.vecTail xs)
    let x := xs 0
    let K := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A M)) l
    have hw : ExteriorAlgebra.ιMulti A (n + 2) xs = ExteriorAlgebra.ι A x * W :=
      ExteriorAlgebra.ιMulti_succ_apply xs
    have hΦ : Φ (ExteriorAlgebra.ιMulti A (n + 2) xs) =
        Φ (ExteriorAlgebra.ι A x) * Φ W :=
      (congrArg Φ hw).trans (map_mul Φ _ _)
    have hK : Φ (K (ExteriorAlgebra.ιMulti A (n + 2) xs)) =
        l x • Φ W - Φ (ExteriorAlgebra.ι A x) * Φ (K W) := by
      calc
        Φ (K (ExteriorAlgebra.ιMulti A (n + 2) xs)) =
            Φ (K (ExteriorAlgebra.ι A x * W)) := congrArg (fun w ↦ Φ (K w)) hw
        _ = Φ (l x • W - ExteriorAlgebra.ι A x * K W) :=
          congrArg Φ (CliffordAlgebra.contractLeft_ι_mul l x W)
        _ = l x • Φ W - Φ (ExteriorAlgebra.ι A x) * Φ (K W) := by
          rw [map_sub, map_smul, map_mul]
    have hxy : Φ (ExteriorAlgebra.ι A x) * ExteriorAlgebra.ι A v =
        -(ExteriorAlgebra.ι A v * Φ (ExteriorAlgebra.ι A x)) := by
      simpa only [Φ, ExteriorAlgebra.map_apply_ι] using
        (add_eq_zero_iff_eq_neg.mp (ExteriorAlgebra.ι_add_mul_swap (f x) v))
    calc
      Ψ (ExteriorAlgebra.ιMulti A (n + 2) xs) =
          Ψ (ExteriorAlgebra.ι A x) * Ψ W :=
        (congrArg Ψ hw).trans (map_mul Ψ _ _)
      _ = (c • Φ (ExteriorAlgebra.ι A x) + l x • ExteriorAlgebra.ι A v) *
          (c ^ (n + 1) • Φ W + c ^ n • (ExteriorAlgebra.ι A v * Φ (K W))) :=
        congrArg₂ (fun a b : ExteriorAlgebra A N ↦ a * b) (hi x) (ih (Matrix.vecTail xs))
      _ = c ^ (n + 2) • (Φ (ExteriorAlgebra.ι A x) * Φ W) +
          c ^ (n + 1) • (ExteriorAlgebra.ι A v *
            (l x • Φ W - Φ (ExteriorAlgebra.ι A x) * Φ (K W))) :=
        rankone_product c (l x) (Φ (ExteriorAlgebra.ι A x)) (ExteriorAlgebra.ι A v)
          (Φ W) (Φ (K W)) n hxy (ExteriorAlgebra.ι_sq_zero v)
      _ = c ^ (n + 2) • Φ (ExteriorAlgebra.ιMulti A (n + 2) xs) +
          c ^ (n + 1) • (ExteriorAlgebra.ι A v *
            Φ (K (ExteriorAlgebra.ιMulti A (n + 2) xs))) :=
        congrArg₂ (fun a b : ExteriorAlgebra A N ↦
          c ^ (n + 2) • a + c ^ (n + 1) • (ExteriorAlgebra.ι A v * b)) hΦ.symm hK.symm

/-- The exterior-map formula for a rank-one perturbation, in a fixed exterior degree. -/
theorem rankone_map_exteriorPower {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (c : A) (f : M →ₗ[A] N) (l : Module.Dual A M) (v : N) (n : ℕ)
    (α : ⋀[A]^(n + 1) M) :
    ExteriorAlgebra.map (c • f + (LinearMap.toSpanSingleton A N v).comp l) α.1 =
      c ^ (n + 1) • ExteriorAlgebra.map f α.1 +
        c ^ n • (ExteriorAlgebra.ι A v * ExteriorAlgebra.map f
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A M)) l α.1)) := by
  have hα := (ExteriorAlgebra.ιMulti_span_fixedDegree A (n + 1)).ge α.2
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hα
  · rintro _ ⟨xs, rfl⟩
    exact rankone_map_ιMulti c f l v n xs
  · simp only [map_zero, smul_zero, mul_zero, add_zero]
  · intro a b _ _ ha hb
    simp only [map_add, ha, hb, smul_add, mul_add]
    abel
  · intro a b _ hb
    simp only [map_smul, hb, smul_add, mul_smul_comm]
    module

/-- A rank-one perturbation acts by scalar multiplication on horizontal exterior forms. -/
theorem rankone_map_horizontal {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (c : A) (f : M →ₗ[A] N) (l : Module.Dual A M) (v : N) (n : ℕ)
    (α : ⋀[A]^(n + 1) M)
    (hα : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A M)) l α.1 = 0) :
    ExteriorAlgebra.map (c • f + (LinearMap.toSpanSingleton A N v).comp l) α.1 =
      c ^ (n + 1) • ExteriorAlgebra.map f α.1 := by
  simpa only [hα, map_zero, mul_zero, smul_zero, add_zero] using
    rankone_map_exteriorPower c f l v n α

theorem freeEulerForm_coe {A : Type*} [CommRing A] (z : Fin 6 → A) :
    (freeEulerForm z).1 =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
        (∑ k, z k • coordinateCovector A k) (freeCoordinateVolume A).1 := by
  dsimp only [freeEulerForm, contractExteriorPower]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]

theorem freeResidueOne_coe {A : Type*} [CommRing A] (z : Fin 6 → A) (i : Fin 6) :
    (freeResidueOne z i).1 =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
        (coordinateCovector A i) (freeEulerForm z).1 := by
  dsimp only [freeResidueOne, contractExteriorPower]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]

private theorem contract_horizontal_once {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (l a : Module.Dual A M) (w : ExteriorAlgebra A M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A M)) l
      (CliffordAlgebra.contractLeft a (CliffordAlgebra.contractLeft l w)) = 0 := by
  calc
    _ = -(CliffordAlgebra.contractLeft a
        (CliffordAlgebra.contractLeft l (CliffordAlgebra.contractLeft l w))) :=
      CliffordAlgebra.contractLeft_comm l a _
    _ = -CliffordAlgebra.contractLeft a (0 : ExteriorAlgebra A M) :=
      congrArg (fun x : ExteriorAlgebra A M ↦ -CliffordAlgebra.contractLeft a x)
        (CliffordAlgebra.contractLeft_contractLeft l w)
    _ = 0 := by rw [map_zero, neg_zero]

private theorem contract_horizontal_twice {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (l a b : Module.Dual A M) (w : ExteriorAlgebra A M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A M)) l
      (CliffordAlgebra.contractLeft b
        (CliffordAlgebra.contractLeft a (CliffordAlgebra.contractLeft l w))) = 0 := by
  calc
    _ = -(CliffordAlgebra.contractLeft b (CliffordAlgebra.contractLeft l
        (CliffordAlgebra.contractLeft a (CliffordAlgebra.contractLeft l w)))) :=
      CliffordAlgebra.contractLeft_comm l b _
    _ = -CliffordAlgebra.contractLeft b (0 : ExteriorAlgebra A M) :=
      congrArg (fun x : ExteriorAlgebra A M ↦ -CliffordAlgebra.contractLeft b x)
        (contract_horizontal_once l a w)
    _ = 0 := by rw [map_zero, neg_zero]

theorem freeResidueOne_horizontal {A : Type*} [CommRing A] (z : Fin 6 → A) (i : Fin 6) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
      (∑ k, z k • coordinateCovector A k) (freeResidueOne z i).1 = 0 := by
  rw [freeResidueOne_coe, freeEulerForm_coe]
  generalize (freeCoordinateVolume A).1 = w
  exact contract_horizontal_once (A := A) (M := AmbientCotangent A)
    (∑ k, z k • coordinateCovector A k) (coordinateCovector A i) w

theorem freeResidueTwo_horizontal {A : Type*} [CommRing A] (z : Fin 6 → A) (i j : Fin 6) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
      (∑ k, z k • coordinateCovector A k) (freeResidueTwo z i j).1 = 0 := by
  have h := contract_horizontal_twice (A := A) (M := AmbientCotangent A)
    (∑ k, z k • coordinateCovector A k)
    (coordinateCovector A i) (coordinateCovector A j) (freeCoordinateVolume A).1
  rw [freeResidueTwo_coe z i j, freeEulerForm_coe z]
  exact h

theorem freeEulerForm_smul {A : Type*} [CommRing A] (c : A) (z : Fin 6 → A) :
    freeEulerForm (c • z) = c • freeEulerForm z := by
  have hl : (∑ k, (c • z) k • coordinateCovector A k) =
      c • (∑ k, z k • coordinateCovector A k) := by
    simp only [Pi.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]
  apply Subtype.ext
  simp only [freeEulerForm_coe, Submodule.coe_smul]
  let d := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
  calc
    d (∑ k, (c • z) k • coordinateCovector A k) (freeCoordinateVolume A).1 =
        d (c • (∑ k, z k • coordinateCovector A k)) (freeCoordinateVolume A).1 :=
      congrArg (fun l ↦ d l (freeCoordinateVolume A).1) hl
    _ = (c • d (∑ k, z k • coordinateCovector A k)) (freeCoordinateVolume A).1 :=
      congrArg (fun f : ExteriorAlgebra A (AmbientCotangent A) →ₗ[A]
        ExteriorAlgebra A (AmbientCotangent A) ↦ f (freeCoordinateVolume A).1)
          (map_smul d c _)
    _ = _ := LinearMap.smul_apply _ _ _

theorem freeResidueOne_smul {A : Type*} [CommRing A] (c : A) (z : Fin 6 → A) (i : Fin 6) :
    freeResidueOne (c • z) i = c • freeResidueOne z i :=
  (congrArg (contractExteriorPower (coordinateCovector A i) 4)
    (freeEulerForm_smul c z)).trans (map_smul _ _ _)

theorem freeResidueTwo_smul {A : Type*} [CommRing A] (c : A) (z : Fin 6 → A) (i j : Fin 6) :
    freeResidueTwo (c • z) i j = c • freeResidueTwo z i j :=
  (congrArg (contractExteriorPower (coordinateCovector A j) 3)
    (freeResidueOne_smul c z i)).trans (map_smul _ _ _)

/-! ## Integral coordinate forms and contraction naturality -/

/-- Contraction commutes with an exterior-algebra ring map that preserves its coefficient pairing. -/
theorem exteriorMap_contraction {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    (f : A →+* B) (u : M → N)
    (h : ExteriorAlgebra A M →+* ExteriorAlgebra B N)
    (hcoef : ∀ a, h (algebraMap A (ExteriorAlgebra A M) a) =
      algebraMap B (ExteriorAlgebra B N) (f a))
    (hι : ∀ v, h (ExteriorAlgebra.ι A v) = ExteriorAlgebra.ι B (u v))
    (l : Module.Dual A M) (l' : Module.Dual B N)
    (hl : ∀ v, l' (u v) = f (l v)) (x : ExteriorAlgebra A M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B N)) l' (h x) =
      h (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A M)) l x) := by
  have hs (a : A) (y : ExteriorAlgebra A M) : h (a • y) = f a • h y := by
    rw [Algebra.smul_def, map_mul, hcoef, ← Algebra.smul_def]
  dsimp only [ExteriorAlgebra.ι] at hι
  induction x using CliffordAlgebra.left_induction with
  | algebraMap a =>
    rw [hcoef, CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    have hp (y : ExteriorAlgebra A M) :
        h (CliffordAlgebra.ι (0 : QuadraticForm A M) v * y) =
          CliffordAlgebra.ι (0 : QuadraticForm B N) (u v) * h y :=
      (map_mul h _ _).trans (congrArg₂ (fun a b : ExteriorAlgebra B N ↦ a * b) (hι v) rfl)
    calc
      CliffordAlgebra.contractLeft l'
          (h (CliffordAlgebra.ι (0 : QuadraticForm A M) v * x)) =
          CliffordAlgebra.contractLeft l'
            (CliffordAlgebra.ι (0 : QuadraticForm B N) (u v) * h x) :=
        congrArg (CliffordAlgebra.contractLeft l') (hp x)
      _ = l' (u v) • h x - CliffordAlgebra.ι (0 : QuadraticForm B N) (u v) *
          CliffordAlgebra.contractLeft l' (h x) :=
        CliffordAlgebra.contractLeft_ι_mul l' (u v) (h x)
      _ = f (l v) • h x - CliffordAlgebra.ι (0 : QuadraticForm B N) (u v) *
          h (CliffordAlgebra.contractLeft l x) :=
        congrArg₂ (fun (a : B) (y : ExteriorAlgebra B N) ↦
          a • h x - CliffordAlgebra.ι (0 : QuadraticForm B N) (u v) * y) (hl v) hx
      _ = h (l v • x) - h (CliffordAlgebra.ι (0 : QuadraticForm A M) v *
          CliffordAlgebra.contractLeft l x) :=
        congrArg₂ (fun a b : ExteriorAlgebra B N ↦ a - b) (hs (l v) x).symm (hp _).symm
      _ = h (l v • x - CliffordAlgebra.ι (0 : QuadraticForm A M) v *
          CliffordAlgebra.contractLeft l x) := (map_sub h _ _).symm
      _ = h (CliffordAlgebra.contractLeft l
          (CliffordAlgebra.ι (0 : QuadraticForm A M) v * x)) :=
        congrArg h (CliffordAlgebra.contractLeft_ι_mul l v x).symm

/-- The coefficient-wise map from the integral homogeneous coordinate module. -/
def integerCoordinates (A : Type*) [CommRing A] :
    AmbientCotangent ℤ →ₗ[ℤ] AmbientCotangent A where
  toFun v k := (v k : A)
  map_add' v w := by ext k; simp
  map_smul' n v := by ext k; simp [Pi.smul_apply, zsmul_eq_mul]

@[simp] theorem integerCoordinates_basis (A : Type*) [CommRing A] (k : Fin 6) :
    integerCoordinates A (Pi.basisFun ℤ (Fin 6) k) = Pi.basisFun A (Fin 6) k := by
  ext j
  by_cases h : j = k <;> simp [integerCoordinates, Pi.basisFun_apply, h]

def integerIotaMap (A : Type*) [CommRing A] :
    AmbientCotangent ℤ →ₗ[ℤ] ExteriorAlgebra A (AmbientCotangent A) :=
  (ExteriorAlgebra.ι A).restrictScalars ℤ ∘ₗ integerCoordinates A

@[simp] theorem integerIotaMap_apply (A : Type*) [CommRing A] (v : AmbientCotangent ℤ) :
    integerIotaMap A v = ExteriorAlgebra.ι A (integerCoordinates A v) := rfl

theorem integerIotaMap_sq (A : Type*) [CommRing A] (v : AmbientCotangent ℤ) :
    integerIotaMap A v * integerIotaMap A v = 0 := by
  rw [integerIotaMap_apply]
  exact ExteriorAlgebra.ι_sq_zero _

/-- The exterior map from integral coordinate forms, with arbitrary target coefficients. -/
def integerExteriorMap (A : Type*) [CommRing A] :
    ExteriorAlgebra ℤ (AmbientCotangent ℤ) →ₐ[ℤ] ExteriorAlgebra A (AmbientCotangent A) :=
  ExteriorAlgebra.lift ℤ ⟨integerIotaMap A, integerIotaMap_sq A⟩

@[simp] theorem integerExteriorMap_ι (A : Type*) [CommRing A] (v : AmbientCotangent ℤ) :
    integerExteriorMap A (ExteriorAlgebra.ι ℤ v) =
      ExteriorAlgebra.ι A (integerCoordinates A v) := by
  rw [integerExteriorMap, ExteriorAlgebra.lift_ι_apply, integerIotaMap_apply]

theorem integerExteriorMap_coeff (A : Type*) [CommRing A] (n : ℤ) :
    integerExteriorMap A (algebraMap ℤ (ExteriorAlgebra ℤ (AmbientCotangent ℤ)) n) =
      algebraMap A (ExteriorAlgebra A (AmbientCotangent A)) (n : A) := by
  simp

/-- Ring maps on exterior algebras preserve pure wedge products of their generators. -/
theorem exteriorMap_ιMulti {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    (u : M → N) (h : ExteriorAlgebra A M →+* ExteriorAlgebra B N)
    (hι : ∀ v, h (ExteriorAlgebra.ι A v) = ExteriorAlgebra.ι B (u v))
    (n : ℕ) (xs : Fin n → M) :
    h (ExteriorAlgebra.ιMulti A n xs) =
      ExteriorAlgebra.ιMulti B n (fun i ↦ u (xs i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, hι, ih,
      ExteriorAlgebra.ιMulti_succ_apply]
    rfl

theorem freeCoordinateVolume_coe (A : Type*) [CommRing A] :
    (freeCoordinateVolume A).1 = ExteriorAlgebra.ιMulti A 6 (Pi.basisFun A (Fin 6)) := by
  simp only [freeCoordinateVolume, exteriorPower.ιMulti_apply_coe]

theorem integerExteriorMap_volume (A : Type*) [CommRing A] :
    integerExteriorMap A (freeCoordinateVolume ℤ).1 = (freeCoordinateVolume A).1 := by
  have hb : (fun i ↦ integerCoordinates A (Pi.basisFun ℤ (Fin 6) i)) =
      (Pi.basisFun A (Fin 6) : Fin 6 → AmbientCotangent A) :=
    funext (integerCoordinates_basis A)
  calc
    integerExteriorMap A (freeCoordinateVolume ℤ).1 =
        integerExteriorMap A (ExteriorAlgebra.ιMulti ℤ 6 (Pi.basisFun ℤ (Fin 6))) :=
      congrArg (integerExteriorMap A) (freeCoordinateVolume_coe ℤ)
    _ = ExteriorAlgebra.ιMulti A 6 (fun i ↦ integerCoordinates A (Pi.basisFun ℤ (Fin 6) i)) :=
      exteriorMap_ιMulti (integerCoordinates A) (integerExteriorMap A).toRingHom
        (integerExteriorMap_ι A) 6 (Pi.basisFun ℤ (Fin 6))
    _ = ExteriorAlgebra.ιMulti A 6 (Pi.basisFun A (Fin 6)) :=
      congrArg (ExteriorAlgebra.ιMulti A 6) hb
    _ = (freeCoordinateVolume A).1 := (freeCoordinateVolume_coe A).symm

theorem integerExteriorMap_contraction (A : Type*) [CommRing A] (k : Fin 6)
    (x : ExteriorAlgebra ℤ (AmbientCotangent ℤ)) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
      (coordinateCovector A k) (integerExteriorMap A x) =
        integerExteriorMap A (CliffordAlgebra.contractLeft
          (Q := (0 : QuadraticForm ℤ (AmbientCotangent ℤ))) (coordinateCovector ℤ k) x) :=
  exteriorMap_contraction (Int.castRingHom A) (integerCoordinates A)
    (integerExteriorMap A).toRingHom (integerExteriorMap_coeff A) (integerExteriorMap_ι A)
    (coordinateCovector ℤ k) (coordinateCovector A k) (fun _ ↦ rfl) x

/-! ## Integral constant pieces of the Euler residue forms -/

/-- The constant integral four-form obtained by removing coordinate directions k and i. -/
def integralEulerOnePiece (k i : Fin 6) : ExteriorAlgebra ℤ (AmbientCotangent ℤ) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℤ (AmbientCotangent ℤ)))
    (coordinateCovector ℤ i)
    (CliffordAlgebra.contractLeft (coordinateCovector ℤ k) (freeCoordinateVolume ℤ).1)

/-- The constant integral three-form obtained by removing coordinate directions k, i, and j. -/
def integralEulerTwoPiece (k i j : Fin 6) : ExteriorAlgebra ℤ (AmbientCotangent ℤ) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℤ (AmbientCotangent ℤ)))
    (coordinateCovector ℤ j) (integralEulerOnePiece k i)

theorem integerExteriorMap_onePiece (A : Type*) [CommRing A] (k i : Fin 6) :
    integerExteriorMap A (integralEulerOnePiece k i) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
        (coordinateCovector A i)
        (CliffordAlgebra.contractLeft (coordinateCovector A k) (freeCoordinateVolume A).1) := by
  dsimp only [integralEulerOnePiece]
  calc
    _ = CliffordAlgebra.contractLeft (coordinateCovector A i)
        (integerExteriorMap A (CliffordAlgebra.contractLeft
          (coordinateCovector ℤ k) (freeCoordinateVolume ℤ).1)) :=
      (integerExteriorMap_contraction A i _).symm
    _ = CliffordAlgebra.contractLeft (coordinateCovector A i)
        (CliffordAlgebra.contractLeft (coordinateCovector A k)
          (integerExteriorMap A (freeCoordinateVolume ℤ).1)) :=
      congrArg (CliffordAlgebra.contractLeft (coordinateCovector A i))
        (integerExteriorMap_contraction A k _).symm
    _ = _ := congrArg (fun x ↦ CliffordAlgebra.contractLeft (coordinateCovector A i)
      (CliffordAlgebra.contractLeft (coordinateCovector A k) x)) (integerExteriorMap_volume A)

theorem integerExteriorMap_twoPiece_step (A : Type*) [CommRing A] (k i j : Fin 6) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
      (coordinateCovector A j) (integerExteriorMap A (integralEulerOnePiece k i)) =
        integerExteriorMap A (integralEulerTwoPiece k i j) := by
  simpa only [integralEulerTwoPiece] using
    integerExteriorMap_contraction A j (integralEulerOnePiece k i)

theorem freeEulerForm_sum (A : Type*) [CommRing A] (z : Fin 6 → A) :
    (freeEulerForm z).1 = ∑ k, z k •
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
        (coordinateCovector A k) (freeCoordinateVolume A).1 := by
  let d := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
  calc
    (freeEulerForm z).1 = d (∑ k, z k • coordinateCovector A k) (freeCoordinateVolume A).1 :=
      freeEulerForm_coe z
    _ = (∑ k, d (z k • coordinateCovector A k)) (freeCoordinateVolume A).1 :=
      congrArg (fun f : ExteriorAlgebra A (AmbientCotangent A) →ₗ[A]
        ExteriorAlgebra A (AmbientCotangent A) ↦ f (freeCoordinateVolume A).1)
          (map_sum d (fun k ↦ z k • coordinateCovector A k) Finset.univ)
    _ = _ := by simp only [d, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

theorem freeResidueOne_sum_integer (A : Type*) [CommRing A] (z : Fin 6 → A) (i : Fin 6) :
    (freeResidueOne z i).1 = ∑ k, z k • integerExteriorMap A (integralEulerOnePiece k i) := by
  let ci := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
    (coordinateCovector A i)
  calc
    (freeResidueOne z i).1 = ci (freeEulerForm z).1 := freeResidueOne_coe z i
    _ = ci (∑ k, z k • CliffordAlgebra.contractLeft (coordinateCovector A k)
        (freeCoordinateVolume A).1) := congrArg ci (freeEulerForm_sum A z)
    _ = ∑ k, ci (z k • CliffordAlgebra.contractLeft (coordinateCovector A k)
        (freeCoordinateVolume A).1) := map_sum ci _ Finset.univ
    _ = ∑ k, z k • ci (CliffordAlgebra.contractLeft (coordinateCovector A k)
        (freeCoordinateVolume A).1) :=
      Finset.sum_congr rfl (fun k _ ↦ map_smul ci (z k) _)
    _ = ∑ k, z k • integerExteriorMap A (integralEulerOnePiece k i) :=
      Finset.sum_congr rfl (fun k _ ↦ congrArg (fun x ↦ z k • x)
        (integerExteriorMap_onePiece A k i).symm)

theorem freeResidueTwo_coe_one (A : Type*) [CommRing A] (z : Fin 6 → A) (i j : Fin 6) :
    (freeResidueTwo z i j).1 =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
        (coordinateCovector A j) (freeResidueOne z i).1 := by
  dsimp only [freeResidueTwo, contractExteriorPower]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]

theorem freeResidueTwo_sum_integer (A : Type*) [CommRing A] (z : Fin 6 → A) (i j : Fin 6) :
    (freeResidueTwo z i j).1 = ∑ k, z k • integerExteriorMap A (integralEulerTwoPiece k i j) := by
  let cj := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
    (coordinateCovector A j)
  calc
    (freeResidueTwo z i j).1 = cj (freeResidueOne z i).1 := freeResidueTwo_coe_one A z i j
    _ = cj (∑ k, z k • integerExteriorMap A (integralEulerOnePiece k i)) :=
      congrArg cj (freeResidueOne_sum_integer A z i)
    _ = ∑ k, cj (z k • integerExteriorMap A (integralEulerOnePiece k i)) :=
      map_sum cj _ Finset.univ
    _ = ∑ k, z k • cj (integerExteriorMap A (integralEulerOnePiece k i)) :=
      Finset.sum_congr rfl (fun k _ ↦ map_smul cj (z k) _)
    _ = ∑ k, z k • integerExteriorMap A (integralEulerTwoPiece k i j) :=
      Finset.sum_congr rfl (fun k _ ↦ congrArg (fun x ↦ z k • x)
        (integerExteriorMap_twoPiece_step A k i j))

/-! ## Homogeneous coordinates on actual triple overlaps -/

/-- Homogeneous polynomial values under the right affine coordinate change. -/
theorem overlapRightBase_polynomial (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb : ChartIdx) (P : MvPolynomial (Fin 6) R) {d : ℕ} (hP : P.IsHomogeneous d) :
    overlapRightBase F hF ia jb (chartMap F jb.1.2 (dehomog jb.1.2 P)) =
      (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) ^ d *
        overlapBase F ia jb (chartMap F ia.1.2 (dehomog ia.1.2 P)) := by
  change overlapNormalizedEval F ia jb (dehomog jb.1.2 P) = _
  rw [overlapNormalizedEval, normalizedEval_dehomog _ _ _ (by simp [overlapScale]) _ hP,
    overlapCoord_eval]

/-- The six homogeneous coordinate functions in the left normalization of a triple overlap. -/
def tripleCoord (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) (k : Fin 6) :
    tripleOverlapRing F ia jb kc := tripleBase F ia jb kc (chartCoord F ia.1.2 k)

theorem tripleCoord_eval (F P : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    aeval (tripleCoord F ia jb kc) P =
      tripleBase F ia jb kc (chartMap F ia.1.2 (dehomog ia.1.2 P)) := by
  have he : aeval (tripleCoord F ia jb kc) =
      (tripleBase F ia jb kc).comp (aeval (chartCoord F ia.1.2)) := by
    ext k
    simp [tripleCoord]
  exact (congrArg (fun f ↦ f P) he).trans
    (congrArg (tripleBase F ia jb kc) (chartCoord_eval F P ia.1.2))

theorem triple_left_eval (F P : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    overlapToTripleLeft F ia jb kc (aeval (overlapCoord F ia jb) P) =
      aeval (tripleCoord F ia jb kc) P := by
  rw [overlapCoord_eval F P ia jb, overlapToTripleLeft_base, tripleCoord_eval F P ia jb kc]

theorem triple_outer_eval (F P : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    overlapToTripleOuter F ia jb kc (aeval (overlapCoord F ia kc) P) =
      aeval (tripleCoord F ia jb kc) P := by
  rw [overlapCoord_eval F P ia kc, overlapToTripleOuter_base, tripleCoord_eval F P ia jb kc]

/-- The unit used to compare the middle normalization with the left normalization. -/
def tripleScale (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    (tripleOverlapRing F ia jb kc)ˣ :=
  Units.map (overlapToTripleLeft F ia jb kc).toMonoidHom (overlapScale F ia jb)

@[simp] theorem tripleScale_inv (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    overlapToTripleLeft F ia jb kc (↑(overlapScale F ia jb)⁻¹) =
      (↑(tripleScale F ia jb kc)⁻¹ : tripleOverlapRing F ia jb kc) := rfl

theorem triple_middle_coord (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb kc : ChartIdx) (k : Fin 6) :
    overlapToTripleMiddle F hF ia jb kc (overlapCoord F jb kc k) =
      (↑(tripleScale F ia jb kc)⁻¹ : tripleOverlapRing F ia jb kc) * tripleCoord F ia jb kc k := by
  change overlapToTripleMiddle F hF ia jb kc
    (overlapBase F jb kc (chartCoord F jb.1.2 k)) = _
  rw [overlapToTripleMiddle_base, overlapRightBase_coord, map_mul, tripleScale_inv]
  simp only [overlapCoord, overlapToTripleLeft_base, tripleCoord]

theorem triple_middle_eval (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb kc : ChartIdx) {d : ℕ} (hP : P.IsHomogeneous d) :
    overlapToTripleMiddle F hF ia jb kc (aeval (overlapCoord F jb kc) P) =
      (↑(tripleScale F ia jb kc)⁻¹ : tripleOverlapRing F ia jb kc) ^ d *
        aeval (tripleCoord F ia jb kc) P := by
  rw [overlapCoord_eval F P jb kc, overlapToTripleMiddle_base,
    overlapRightBase_polynomial F hF ia jb P hP, map_mul, map_pow, tripleScale_inv,
    overlapToTripleLeft_base, tripleCoord_eval F P ia jb kc]

theorem triple_partial_units (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    IsUnit (aeval (tripleCoord F ia jb kc) (pderiv ia.1.1 F)) ∧
      IsUnit (aeval (tripleCoord F ia jb kc) (pderiv jb.1.1 F)) ∧
      IsUnit (aeval (tripleCoord F ia jb kc) (pderiv kc.1.1 F)) := by
  have hi := (overlap_units F ia jb).1.map (overlapToTripleLeft F ia jb kc)
  have hj := (overlap_units F ia jb).2.2.map (overlapToTripleLeft F ia jb kc)
  have hk := (overlap_units F ia kc).2.2.map (overlapToTripleOuter F ia jb kc)
  constructor
  · simpa only [overlapToTripleLeft_base, dehomogPart, ← tripleCoord_eval] using hi
  constructor
  · simpa only [overlapToTripleLeft_base, dehomogPart, ← tripleCoord_eval] using hj
  · simpa only [overlapToTripleOuter_base, dehomogPart, ← tripleCoord_eval] using hk

/-! ## Coordinate restrictions from Jacobian charts -/

/-- All six homogeneous coordinate functions on a normalized Jacobian chart. -/
def etaleCoord (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) (k : Fin 6) :
    etaleChartRing F ia :=
  algebraMap (chartRing F ia.1.2) (etaleChartRing F ia) (chartCoord F ia.1.2 k)

theorem etaleCoord_eval (F P : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    aeval (etaleCoord F ia) P = etaleChartMap F ia (dehomog ia.1.2 P) := by
  have he : aeval (etaleCoord F ia) = (etaleChartMap F ia).comp (dehomog ia.1.2) := by
    ext k
    simp [etaleCoord, etaleChartMap, chartCoord]
  exact congrArg (fun f ↦ f P) he

theorem resLeft_coord (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) (k : Fin 6) :
    resLeft F ia jb (etaleCoord F ia k) = overlapCoord F ia jb k :=
  resLeft_base F ia jb (chartCoord F ia.1.2 k)

theorem resRight_coord (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb : ChartIdx) (k : Fin 6) :
    resRight F hF ia jb (etaleCoord F jb k) =
      (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) * overlapCoord F ia jb k :=
  (resRight_base F hF ia jb (chartCoord F jb.1.2 k)).trans
    (overlapRightBase_coord F hF ia jb k)

theorem resLeft_eval (F P : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    resLeft F ia jb (aeval (etaleCoord F ia) P) = aeval (overlapCoord F ia jb) P := by
  calc
    _ = aeval (fun k ↦ resLeft F ia jb (etaleCoord F ia k)) P :=
      MvPolynomial.comp_aeval_apply (etaleCoord F ia) (resLeft F ia jb) P
    _ = _ := congrArg (fun z ↦ aeval z P) (funext (resLeft_coord F ia jb))

theorem resRight_eval (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb : ChartIdx) {d : ℕ} (hP : P.IsHomogeneous d) :
    resRight F hF ia jb (aeval (etaleCoord F jb) P) =
      (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) ^ d *
        aeval (overlapCoord F ia jb) P := by
  rw [etaleCoord_eval F P jb, resRight_apply, overlapNormalizedEval,
    normalizedEval_dehomog _ _ _ (by simp [overlapScale]) _ hP]

theorem etale_partial_unit (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    IsUnit (aeval (etaleCoord F ia) (pderiv ia.1.1 F)) := by
  simpa only [etaleCoord_eval] using etaleChart_partial_isUnit F ia

/-! ## Tau on pairwise overlaps and homogeneous exterior forms -/

theorem tauChart_partial_unit_sign (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (a i : Fin 6) :
    tauChart F hF hτ a (dehomogPart a i F) =
      (↑(tauSign (chartRing F a) a * tauSign (chartRing F a) i) : chartRing F a) *
        dehomogPart a i F := by
  simp only [dehomogPart]
  rw [tauChart_apply, tauAffine_dehomog _ _ hF.pderiv,
    tauPolynomial_partial_of_fixed F hτ i]
  by_cases ha : a.val < 3 <;> by_cases hi : i.val < 3 <;> norm_num [tauSign, ha, hi]

theorem tauChart_coord_unit_sign (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (a k : Fin 6) :
    tauChart F hF hτ a (chartCoord F a k) =
      (↑(tauSign (chartRing F a) a * tauSign (chartRing F a) k) : chartRing F a) *
        chartCoord F a k := by
  simp only [chartCoord]
  rw [tauChart_apply, tauAffine_dehomog _ _ (isHomogeneous_X R k)]
  by_cases ha : a.val < 3 <;> by_cases hk : k.val < 3 <;> norm_num [tauSign, ha, hk]

theorem tauOverlap_denominator_unit (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) :
    IsUnit (((overlapBase F ia jb).comp (tauChart F hF hτ ia.1.2))
      (overlapDenominator F ia jb)) := by
  have hp (k : Fin 6) (hk : IsUnit (overlapBase F ia jb (dehomogPart ia.1.2 k F))) :
      IsUnit (overlapBase F ia jb (tauChart F hF hτ ia.1.2 (dehomogPart ia.1.2 k F))) := by
    rw [tauChart_partial_unit_sign F hF hτ ia.1.2 k, map_mul]
    exact ((tauSign (chartRing F ia.1.2) ia.1.2 * tauSign (chartRing F ia.1.2) k).isUnit.map
      (overlapBase F ia jb)).mul hk
  have hx : IsUnit (overlapBase F ia jb
      (tauChart F hF hτ ia.1.2 (chartCoord F ia.1.2 jb.1.2))) := by
    rw [tauChart_coord_unit_sign F hF hτ ia.1.2 jb.1.2, map_mul]
    exact ((tauSign (chartRing F ia.1.2) ia.1.2 * tauSign (chartRing F ia.1.2) jb.1.2).isUnit.map
      (overlapBase F ia jb)).mul (overlap_units F ia jb).2.1
  change IsUnit (overlapBase F ia jb
    (tauChart F hF hτ ia.1.2 (dehomogPart ia.1.2 ia.1.1 F *
      (chartCoord F ia.1.2 jb.1.2 * dehomogPart ia.1.2 jb.1.1 F))))
  simp only [map_mul]
  exact (hp ia.1.1 (overlap_units F ia jb).1).mul (hx.mul (hp jb.1.1 (overlap_units F ia jb).2.2))

/-- The induced tau action on the actual pairwise overlap localization. -/
def tauOverlap (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) :
    overlapRing F ia jb →ₐ[R] overlapRing F ia jb :=
  IsLocalization.Away.liftAlgHom (overlapDenominator F ia jb)
    (f := (overlapBase F ia jb).comp (tauChart F hF hτ ia.1.2))
    (tauOverlap_denominator_unit F hF hτ ia jb)

theorem tauOverlap_base (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) (x : chartRing F ia.1.2) :
    tauOverlap F hF hτ ia jb (overlapBase F ia jb x) =
      overlapBase F ia jb (tauChart F hF hτ ia.1.2 x) :=
  IsLocalization.Away.lift_eq _ (tauOverlap_denominator_unit F hF hτ ia jb) x

theorem tauOverlap_partial (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) (k : Fin 6) :
    tauOverlap F hF hτ ia jb (aeval (overlapCoord F ia jb) (pderiv k F)) =
      ((tauSign (overlapRing F ia jb) ia.1.2 : overlapRing F ia jb) *
        (tauSign (overlapRing F ia jb) k : overlapRing F ia jb)) *
          aeval (overlapCoord F ia jb) (pderiv k F) := by
  rw [overlapCoord_eval F (pderiv k F) ia jb]
  change tauOverlap F hF hτ ia jb (overlapBase F ia jb (dehomogPart ia.1.2 k F)) = _
  rw [tauOverlap_base, tauChart_partial_unit_sign F hF hτ ia.1.2 k, map_mul]
  by_cases ha : ia.1.2.val < 3 <;> by_cases hk : k.val < 3 <;> simp [tauSign, ha, hk, dehomogPart]

theorem tauOverlap_coord (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) (k : Fin 6) :
    tauOverlap F hF hτ ia jb (overlapCoord F ia jb k) =
      ((tauSign (overlapRing F ia jb) ia.1.2 : overlapRing F ia jb) *
        (tauSign (overlapRing F ia jb) k : overlapRing F ia jb)) * overlapCoord F ia jb k := by
  change tauOverlap F hF hτ ia jb (overlapBase F ia jb (chartCoord F ia.1.2 k)) = _
  rw [tauOverlap_base, tauChart_coord_unit_sign F hF hτ ia.1.2 k, map_mul]
  by_cases ha : ia.1.2.val < 3 <;> by_cases hk : k.val < 3 <;> simp [tauSign, ha, hk, overlapCoord]

theorem tauOverlap_numerator (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (hP : P.IsHomogeneous 6) (hχ : tauPolynomial R P = -P)
    (ia jb : ChartIdx) :
    tauOverlap F hF hτ ia jb (aeval (overlapCoord F ia jb) P) =
      -aeval (overlapCoord F ia jb) P := by
  rw [overlapCoord_eval F P ia jb, tauOverlap_base, tauChart_apply,
    tauAffine_dehomog _ _ hP, hχ]
  by_cases ha : ia.1.2.val < 3 <;> norm_num [tauSign, ha]

theorem tauOverlap_resLeft (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) :
    (tauOverlap F hF hτ ia jb).comp (resLeft F ia jb) =
      (resLeft F ia jb).comp (tauEtaleChart F hF hτ ia) := by
  apply etaleChart_hom_ext
  intro k
  simp only [AlgHom.comp_apply, resLeft_apply, tauOverlap_base,
    tauChart_apply, tauEtaleChart_apply]

/-- Tau on the free module of homogeneous coordinate differentials. -/
def tauFreeCoordinates (A : Type*) [CommRing A] :
    AmbientCotangent A →ₗ[A] AmbientCotangent A where
  toFun v k := (tauSign A k : A) * v k
  map_add' v w := by ext k; simp [mul_add]
  map_smul' a v := by ext k; simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]

@[simp] theorem tauFreeCoordinates_apply (A : Type*) [CommRing A]
    (v : AmbientCotangent A) (k : Fin 6) :
    tauFreeCoordinates A v k = (tauSign A k : A) * v k := rfl

theorem tauFreeCoordinates_basis (A : Type*) [CommRing A] (k : Fin 6) :
    tauFreeCoordinates A (Pi.basisFun A (Fin 6) k) =
      (tauSign A k : A) • Pi.basisFun A (Fin 6) k := by
  ext j
  by_cases h : j = k <;> simp [tauFreeCoordinates, Pi.basisFun_apply, h]

theorem tauFreeCoordinates_product (A : Type*) [CommRing A] :
    (∏ k : Fin 6, (tauSign A k : A)) = -1 := by
  simp [Fin.prod_univ_succ, tauSign]

def tauFreeExteriorMap (A : Type*) [CommRing A] :
    ExteriorAlgebra A (AmbientCotangent A) →ₐ[A] ExteriorAlgebra A (AmbientCotangent A) :=
  ExteriorAlgebra.map (tauFreeCoordinates A)

theorem tauFreeExteriorMap_volume (A : Type*) [CommRing A] :
    tauFreeExteriorMap A (freeCoordinateVolume A).1 = -(freeCoordinateVolume A).1 := by
  calc
    _ = tauFreeExteriorMap A (ExteriorAlgebra.ιMulti A 6 (Pi.basisFun A (Fin 6))) :=
      congrArg (tauFreeExteriorMap A) (freeCoordinateVolume_coe A)
    _ = ExteriorAlgebra.ιMulti A 6 (fun k ↦ tauFreeCoordinates A (Pi.basisFun A (Fin 6) k)) :=
      ExteriorAlgebra.map_apply_ιMulti (tauFreeCoordinates A) _
    _ = ExteriorAlgebra.ιMulti A 6 (fun k ↦ (tauSign A k : A) • Pi.basisFun A (Fin 6) k) :=
      congrArg (ExteriorAlgebra.ιMulti A 6) (funext (tauFreeCoordinates_basis A))
    _ = (∏ k : Fin 6, (tauSign A k : A)) •
        ExteriorAlgebra.ιMulti A 6 (Pi.basisFun A (Fin 6)) :=
      AlternatingMap.map_smul_univ _ _ _
    _ = -(freeCoordinateVolume A).1 := by
      rw [tauFreeCoordinates_product, neg_one_smul, freeCoordinateVolume_coe]

theorem tauFreeExteriorMap_contraction (A : Type*) [CommRing A] (i : Fin 6)
    (x : ExteriorAlgebra A (AmbientCotangent A)) :
    tauFreeExteriorMap A (CliffordAlgebra.contractLeft (coordinateCovector A i) x) =
      (tauSign A i : A) • CliffordAlgebra.contractLeft (coordinateCovector A i)
        (tauFreeExteriorMap A x) := by
  have hp (v : AmbientCotangent A) :
      ((tauSign A i : A) • coordinateCovector A i) (tauFreeCoordinates A v) =
        (RingHom.id A) (coordinateCovector A i v) := by
    change (tauSign A i : A) * ((tauSign A i : A) * v i) = v i
    rw [← mul_assoc, tauSign_sq, one_mul]
  have h := exteriorMap_contraction (RingHom.id A) (tauFreeCoordinates A)
    (tauFreeExteriorMap A).toRingHom (fun a ↦ (tauFreeExteriorMap A).commutes a)
    (ExteriorAlgebra.map_apply_ι (tauFreeCoordinates A)) (coordinateCovector A i)
    ((tauSign A i : A) • coordinateCovector A i) hp x
  calc
    _ = CliffordAlgebra.contractLeft ((tauSign A i : A) • coordinateCovector A i)
        (tauFreeExteriorMap A x) := h.symm
    _ = ((tauSign A i : A) • CliffordAlgebra.contractLeft
        (Q := (0 : QuadraticForm A (AmbientCotangent A))) (coordinateCovector A i))
        (tauFreeExteriorMap A x) :=
      congrArg (fun f : ExteriorAlgebra A (AmbientCotangent A) →ₗ[A]
        ExteriorAlgebra A (AmbientCotangent A) ↦ f (tauFreeExteriorMap A x))
          (map_smul (CliffordAlgebra.contractLeft
            (Q := (0 : QuadraticForm A (AmbientCotangent A)))) (tauSign A i : A) _)
    _ = _ := LinearMap.smul_apply _ _ _

theorem tauFreeExteriorMap_euler (A : Type*) [CommRing A] (z : Fin 6 → A) :
    tauFreeExteriorMap A (freeEulerForm (tauFreeCoordinates A z)).1 = -(freeEulerForm z).1 := by
  let l := ∑ k, z k • coordinateCovector A k
  let l' := ∑ k, tauFreeCoordinates A z k • coordinateCovector A k
  have hp (v : AmbientCotangent A) : l (tauFreeCoordinates A v) = (RingHom.id A) (l' v) := by
    simp only [l, l', LinearMap.sum_apply, LinearMap.smul_apply, coordinateCovector_apply,
      tauFreeCoordinates_apply, RingHom.id_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun k _ ↦ by ring)
  have hn := exteriorMap_contraction (RingHom.id A) (tauFreeCoordinates A)
    (tauFreeExteriorMap A).toRingHom (fun a ↦ (tauFreeExteriorMap A).commutes a)
    (ExteriorAlgebra.map_apply_ι (tauFreeCoordinates A)) l' l hp (freeCoordinateVolume A).1
  calc
    _ = tauFreeExteriorMap A (CliffordAlgebra.contractLeft l' (freeCoordinateVolume A).1) :=
      congrArg (tauFreeExteriorMap A) (freeEulerForm_coe (tauFreeCoordinates A z))
    _ = CliffordAlgebra.contractLeft l (tauFreeExteriorMap A (freeCoordinateVolume A).1) := hn.symm
    _ = CliffordAlgebra.contractLeft l (-(freeCoordinateVolume A).1) :=
      congrArg (CliffordAlgebra.contractLeft l) (tauFreeExteriorMap_volume A)
    _ = -CliffordAlgebra.contractLeft l (freeCoordinateVolume A).1 := map_neg _ _
    _ = -(freeEulerForm z).1 := congrArg Neg.neg (freeEulerForm_coe z).symm

theorem tauFreeExteriorMap_residueOne (A : Type*) [CommRing A] (z : Fin 6 → A) (i : Fin 6) :
    tauFreeExteriorMap A (freeResidueOne (tauFreeCoordinates A z) i).1 =
      -((tauSign A i : A) • (freeResidueOne z i).1) := by
  let ci := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
    (coordinateCovector A i)
  calc
    _ = tauFreeExteriorMap A (ci (freeEulerForm (tauFreeCoordinates A z)).1) :=
      congrArg (tauFreeExteriorMap A) (freeResidueOne_coe (tauFreeCoordinates A z) i)
    _ = (tauSign A i : A) • ci (tauFreeExteriorMap A
        (freeEulerForm (tauFreeCoordinates A z)).1) := tauFreeExteriorMap_contraction A i _
    _ = (tauSign A i : A) • ci (-(freeEulerForm z).1) :=
      congrArg (fun x ↦ (tauSign A i : A) • ci x) (tauFreeExteriorMap_euler A z)
    _ = -((tauSign A i : A) • ci (freeEulerForm z).1) := by rw [map_neg, smul_neg]
    _ = _ := congrArg (fun x ↦ -((tauSign A i : A) • x)) (freeResidueOne_coe z i).symm

private theorem negative_scalar_pair {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (a b : A) (m : M) :
    b • (-(a • m)) = -(a * b) • m := by
  rw [smul_neg, smul_smul, neg_smul, mul_comm b a]

theorem tauFreeExteriorMap_residueTwo (A : Type*) [CommRing A] (z : Fin 6 → A) (i j : Fin 6) :
    tauFreeExteriorMap A (freeResidueTwo (tauFreeCoordinates A z) i j).1 =
      -((tauSign A i : A) * (tauSign A j : A)) • (freeResidueTwo z i j).1 := by
  calc
    _ = tauFreeExteriorMap A ((CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A))) (coordinateCovector A j)) (freeResidueOne (tauFreeCoordinates A z) i).1) :=
      congrArg (tauFreeExteriorMap A) (freeResidueTwo_coe_one A (tauFreeCoordinates A z) i j)
    _ = (tauSign A j : A) • (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A))) (coordinateCovector A j)) (tauFreeExteriorMap A
        (freeResidueOne (tauFreeCoordinates A z) i).1) := tauFreeExteriorMap_contraction A j (freeResidueOne (tauFreeCoordinates A z) i).1
    _ = (tauSign A j : A) • (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A))) (coordinateCovector A j)) (-((tauSign A i : A) • (freeResidueOne z i).1)) :=
      congrArg (fun x ↦ (tauSign A j : A) • (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A))) (coordinateCovector A j)) x) (tauFreeExteriorMap_residueOne A z i)
    _ = (tauSign A j : A) • (-((tauSign A i : A) • (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A))) (coordinateCovector A j)) (freeResidueOne z i).1)) :=
      congrArg (fun x ↦ (tauSign A j : A) • x)
        ((map_neg (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A))) (coordinateCovector A j)) _).trans (congrArg Neg.neg (map_smul (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A))) (coordinateCovector A j)) (tauSign A i : A) _)))
    _ = -((tauSign A i : A) * (tauSign A j : A)) • (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A))) (coordinateCovector A j)) (freeResidueOne z i).1 :=
      negative_scalar_pair _ _ _
    _ = _ := congrArg (fun x ↦ -((tauSign A i : A) * (tauSign A j : A)) • x)
      (freeResidueTwo_coe_one A z i j).symm

/-! ## The normalized residue orientation -/

/-- Rank of the distinguished Jacobian coordinate after deleting the normalized coordinate. -/
def deletedJacobianCoord (ia : ChartIdx) : Fin 5 :=
  ⟨if ia.1.1 < ia.1.2 then ia.1.1.val else ia.1.1.val - 1, by
    have hi := ia.1.1.isLt
    have ha := ia.1.2.isLt
    have hia := ia.2
    split_ifs with h
    · exact Nat.lt_of_lt_of_le (show ia.1.1.val < ia.1.2.val from h) (by omega)
    · have hn : ia.1.1.val ≠ ia.1.2.val := fun h ↦ hia (Fin.ext h)
      have hle : ia.1.2.val < ia.1.1.val := by
        have hh : ¬ ia.1.1.val < ia.1.2.val := h
        omega
      omega⟩

theorem deletedJacobianCoord_spec (ia : ChartIdx) :
    ia.1.2.succAbove (deletedJacobianCoord ia) = ia.1.1 := by
  have hi := ia.1.1.isLt
  have ha := ia.1.2.isLt
  have hn : ia.1.1.val ≠ ia.1.2.val := fun h ↦ ia.2 (Fin.ext h)
  apply Fin.ext
  dsimp only [deletedJacobianCoord]
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc
    ]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

def explicitEtaleCoord (ia : ChartIdx) (k : Fin 4) : EtaleCoord ia :=
  ⟨ia.1.2.succAbove ((deletedJacobianCoord ia).succAbove k),
    Fin.succAbove_ne _ _, by
      intro h
      have h' := Fin.succAbove_right_injective
        (h.trans (deletedJacobianCoord_spec ia).symm)
      exact Fin.succAbove_ne _ _ h'⟩

theorem explicitEtaleCoord_strictMono (ia : ChartIdx) : StrictMono (explicitEtaleCoord ia) :=
  (Fin.strictMono_succAbove ia.1.2).comp (Fin.strictMono_succAbove (deletedJacobianCoord ia))

theorem orderedEtaleCoord_eq_explicit (ia : ChartIdx) (k : Fin 4) :
    orderedEtaleCoord ia k = explicitEtaleCoord ia k := by
  have h := Finset.orderEmbOfFin_unique (show (Finset.univ : Finset (EtaleCoord ia)).card = 4 by
      simp [card_etaleCoord])
    (f := explicitEtaleCoord ia) (fun _ ↦ Finset.mem_univ _) (explicitEtaleCoord_strictMono ia)
  exact (congrFun h k).symm

namespace Internal

private def orderedDeletionProduct {B : Type*} [Ring B] (w : Fin 6 → B)
    (i : Fin 6) (j : Fin 5) : B :=
  w (i.succAbove (j.succAbove 0)) *
    (w (i.succAbove (j.succAbove 1)) *
      (w (i.succAbove (j.succAbove 2)) *
        (w (i.succAbove (j.succAbove 3)) * 1)))

private theorem orderedDoubleDeletionLower {A B : Type*} [CommRing A] [Ring B]
    [Module A B] (z : Fin 6 → A) (w : Fin 6 → B) (a : Fin 4) (p : Fin 5)
    (hz : z (a.castAdd 2) = 1) (hw : w (a.castAdd 2) = 0) :
    -((-1 : A) ^ ((a.castAdd 2).succAbove p).val • ∑ j : Fin 5,
      ((-1 : A) ^ j.val * z (((a.castAdd 2).succAbove p).succAbove j)) •
        orderedDeletionProduct w ((a.castAdd 2).succAbove p) j) =
      (-1 : A) ^ ((a.castAdd 2).val + p.val) • orderedDeletionProduct w (a.castAdd 2) p := by
  fin_cases a <;> fin_cases p <;> simp only [Fin.sum_univ_succ]
  all_goals simp_all [orderedDeletionProduct,
      Fin.succAbove, Fin.lt_def, pow_succ]

end Internal

private theorem ordered_double_deletion_upper {A B : Type*} [CommRing A] [Ring B]
    [Module A B] (z : Fin 6 → A) (w : Fin 6 → B) (a : Fin 2) (p : Fin 5)
    (hz : z (a.natAdd 4) = 1) (hw : w (a.natAdd 4) = 0) :
    -((-1 : A) ^ ((a.natAdd 4).succAbove p).val • ∑ j : Fin 5,
      ((-1 : A) ^ j.val * z (((a.natAdd 4).succAbove p).succAbove j)) •
        Internal.orderedDeletionProduct w ((a.natAdd 4).succAbove p) j) =
      (-1 : A) ^ ((a.natAdd 4).val + p.val) • Internal.orderedDeletionProduct w (a.natAdd 4) p := by
  fin_cases a <;> fin_cases p <;> simp only [Fin.sum_univ_succ]
  all_goals simp_all [Internal.orderedDeletionProduct,
      Fin.succAbove, Fin.lt_def, pow_succ]

private theorem ordered_double_deletion_normalized {A B : Type*} [CommRing A] [Ring B]
    [Module A B] (z : Fin 6 → A) (w : Fin 6 → B) (a : Fin 6) (p : Fin 5)
    (hz : z a = 1) (hw : w a = 0) :
    -((-1 : A) ^ (a.succAbove p).val • ∑ j : Fin 5,
      ((-1 : A) ^ j.val * z ((a.succAbove p).succAbove j)) •
        Internal.orderedDeletionProduct w (a.succAbove p) j) =
      (-1 : A) ^ (a.val + p.val) • Internal.orderedDeletionProduct w a p  := by
  fin_cases a
  · exact Internal.orderedDoubleDeletionLower z w 0 p hz hw
  · exact Internal.orderedDoubleDeletionLower z w 1 p hz hw
  · exact Internal.orderedDoubleDeletionLower z w 2 p hz hw
  · exact Internal.orderedDoubleDeletionLower z w 3 p hz hw
  · exact ordered_double_deletion_upper z w 0 p hz hw
  · exact ordered_double_deletion_upper z w 1 p hz hw

private theorem contract_ordered_deletion {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (l : Module.Dual A M) (n : ℕ)
    (v : Fin (n + 1) → M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A M)) l
      (ExteriorAlgebra.ιMulti A (n + 1) v) =
      ∑ i : Fin (n + 1), ((-1 : A) ^ i.val * l (v i)) •
        ExteriorAlgebra.ιMulti A n (fun j ↦ v (i.succAbove j)) := by
  induction n with
  | zero =>
    simp [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
      CliffordAlgebra.contractLeft_ι, Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Function.comp_def, ExteriorAlgebra.ι, Fin.val_zero, pow_zero, one_mul, Fin.zero_succAbove,
      ExteriorAlgebra.ιMulti_succ_apply, Fin.succ_succAbove_zero,
      Fin.succ_succAbove_succ, Matrix.vecTail, Fin.val_succ, pow_succ, mul_neg_one,
      neg_smul, Finset.mul_sum, mul_smul_comm, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem contract_basis_volume {A : Type*} [CommRing A] (n : ℕ)
    (i : Fin (n + 1)) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (Fin (n + 1) → A)))
      (LinearMap.proj i) (ExteriorAlgebra.ιMulti A (n + 1) (Pi.basisFun A (Fin (n + 1)))) =
      (-1 : A) ^ i.val • ExteriorAlgebra.ιMulti A n
        (fun j ↦ Pi.basisFun A (Fin (n + 1)) (i.succAbove j)) := by
  rw [contract_ordered_deletion]
  simp [Pi.basisFun_apply, LinearMap.proj_apply, Pi.single_apply, mul_ite, ite_smul]

private theorem freeResidueOne_ordered {A : Type*} [CommRing A]
    (z : Fin 6 → A) (i : Fin 6) :
    (freeResidueOne z i).1 =
      -((-1 : A) ^ i.val • ∑ j : Fin 5, ((-1 : A) ^ j.val * z (i.succAbove j)) •
        ExteriorAlgebra.ιMulti A 4
          (fun k ↦ Pi.basisFun A (Fin 6) (i.succAbove (j.succAbove k)))) := by
  rw [freeResidueOne_coe, freeEulerForm_coe, freeCoordinateVolume_coe,
    CliffordAlgebra.contractLeft_comm]
  dsimp only [coordinateCovector]
  rw [contract_basis_volume (A := A) 5 i, map_smul, contract_ordered_deletion]
  simp [LinearMap.sum_apply, LinearMap.smul_apply, Pi.basisFun_apply, LinearMap.proj_apply, Pi.single_apply, mul_ite]

private theorem deletedJacobianCoord_sign (ia : ChartIdx) :
    ia.1.2.val + (deletedJacobianCoord ia).val = residueSignExponent ia := by
  have hn : ia.1.1.val ≠ ia.1.2.val := fun h ↦ ia.2 (Fin.ext h)
  simp only [deletedJacobianCoord, residueSignExponent]
  split_ifs <;> omega

/-- The normalized Euler residue is the signed ordered wedge of the four free coordinates. -/
theorem freeResidueOne_normalized {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (f : AmbientCotangent A →ₗ[A] M)
    (z : Fin 6 → A) (ia : ChartIdx) (hz : z ia.1.2 = 1)
    (hf : f (Pi.basisFun A (Fin 6) ia.1.2) = 0) :
    ExteriorAlgebra.map f (freeResidueOne z ia.1.1).1 =
      (-1 : A) ^ residueSignExponent ia •
        ExteriorAlgebra.ιMulti A 4
          (fun k ↦ f (Pi.basisFun A (Fin 6) (explicitEtaleCoord ia k).1)) := by
  rw [freeResidueOne_ordered]
  simp only [map_neg, map_smul, map_sum, ExteriorAlgebra.map_apply_ιMulti]
  have hw : ExteriorAlgebra.ι A (f (Pi.basisFun A (Fin 6) ia.1.2)) = 0 := by
    rw [hf, map_zero]
  have h := ordered_double_deletion_normalized z
    (fun k ↦ ExteriorAlgebra.ι A (f (Pi.basisFun A (Fin 6) k)))
    ia.1.2 (deletedJacobianCoord ia) hz hw
  simpa only [deletedJacobianCoord_spec, deletedJacobianCoord_sign,
    Internal.orderedDeletionProduct, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, Matrix.vecTail, Function.comp_apply, explicitEtaleCoord, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl] using h

/-! ## Evaluated Euler residues and their differential identities -/

private theorem linear_double_leibniz {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (a b : M →ₗ[A] M) (L : M → M)
    (av bv : A) (ha : ∀ w, a (L w) = av • w - L (a w))
    (hb : ∀ w, b (L w) = bv • w - L (b w)) (w : M) :
    b (a (L w)) = av • b w - bv • a w + L (b (a w)) := by
  simp only [ha, hb, map_sub, map_smul]
  abel

/-- The two-contraction gradient identity, including its Euler term. -/
theorem freeResidueOne_gradient {A : Type*} [CommRing A] (z v : Fin 6 → A)
    (i j : Fin 6) :
    v i • (freeResidueOne z j).1 - v j • (freeResidueOne z i).1 +
        ExteriorAlgebra.ι A v * (freeResidueTwo z i j).1 =
      (∑ m, z m * v m) •
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
          (coordinateCovector A j)
          (CliffordAlgebra.contractLeft (coordinateCovector A i) (freeCoordinateVolume A).1) := by
  let ci := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
    (coordinateCovector A i)
  let cj := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
    (coordinateCovector A j)
  have h := linear_double_leibniz ci cj
    (fun w ↦ ExteriorAlgebra.ι A v * w) (v i) (v j)
    (fun w ↦ CliffordAlgebra.contractLeft_ι_mul (coordinateCovector A i) v w)
    (fun w ↦ CliffordAlgebra.contractLeft_ι_mul (coordinateCovector A j) v w)
    (freeEulerForm z).1
  have hE := congrArg (fun w ↦ cj (ci w)) (freeEuler_wedge z v)
  have hs := (cj.comp ci).map_smul (∑ m, z m * v m) (freeCoordinateVolume A).1
  simp only [LinearMap.comp_apply] at hs
  have ht := h.symm.trans (hE.trans hs)
  simpa only [ci, cj, ← freeResidueOne_coe, ← freeResidueTwo_coe_one] using ht

/-- On a hypersurface the normalized residue generators satisfy the two-term Koszul relation. -/
theorem freeResidueOne_map_gradient {A N : Type*} [CommRing A]
    [AddCommGroup N] [Module A N] (f : AmbientCotangent A →ₗ[A] N)
    (z v : Fin 6 → A) (hE : ∑ m, z m * v m = 0) (hD : f v = 0)
    (i j : Fin 6) :
    v i • exteriorPower.map 4 f (freeResidueOne z j) =
      v j • exteriorPower.map 4 f (freeResidueOne z i) := by
  apply Subtype.ext
  have h := congrArg (ExteriorAlgebra.map f) (freeResidueOne_gradient z v i j)
  simp only [map_add, map_sub, map_smul, map_mul, ExteriorAlgebra.map_apply_ι,
    hD, map_zero, zero_mul, hE, zero_smul, add_zero] at h
  have hs := sub_eq_zero.mp h
  simpa only [Submodule.coe_smul, exteriorPower.coe_map] using hs

/-- The degree operator obtained by wedging and contracting dual coordinate bases. -/
def exteriorDegreeOperator (A : Type*) [CommRing A]
    (x : ExteriorAlgebra A (AmbientCotangent A)) : ExteriorAlgebra A (AmbientCotangent A) :=
  ∑ k, ExteriorAlgebra.ι A (Pi.basisFun A (Fin 6) k) *
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
      (coordinateCovector A k) x

theorem exteriorDegreeOperator_step (A : Type*) [CommRing A] (v : AmbientCotangent A)
    (x : ExteriorAlgebra A (AmbientCotangent A)) :
    exteriorDegreeOperator A (ExteriorAlgebra.ι A v * x) =
      ExteriorAlgebra.ι A v * x + ExteriorAlgebra.ι A v * exteriorDegreeOperator A x := by
  have hb : (∑ k, v k • ExteriorAlgebra.ι A (Pi.basisFun A (Fin 6) k)) =
      ExteriorAlgebra.ι A v := by
    have h := congrArg (ExteriorAlgebra.ι A) ((Pi.basisFun A (Fin 6)).sum_repr v)
    simpa only [map_sum, map_smul, Pi.basisFun_repr] using h
  calc
    _ = ∑ k, (v k • (ExteriorAlgebra.ι A (Pi.basisFun A (Fin 6) k) * x) +
        ExteriorAlgebra.ι A v *
          (ExteriorAlgebra.ι A (Pi.basisFun A (Fin 6) k) *
            CliffordAlgebra.contractLeft (coordinateCovector A k) x)) := by
      apply Finset.sum_congr rfl
      intro k _
      have hc := add_eq_zero_iff_eq_neg.mp
        (ExteriorAlgebra.ι_add_mul_swap (R := A) (Pi.basisFun A (Fin 6) k) v)
      have hk : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
          (coordinateCovector A k) (ExteriorAlgebra.ι A v * x) =
          v k • x - ExteriorAlgebra.ι A v * CliffordAlgebra.contractLeft (coordinateCovector A k) x :=
        CliffordAlgebra.contractLeft_ι_mul (coordinateCovector A k) v x
      calc
        _ = ExteriorAlgebra.ι A (Pi.basisFun A (Fin 6) k) *
            (v k • x - ExteriorAlgebra.ι A v * CliffordAlgebra.contractLeft (coordinateCovector A k) x) :=
          congrArg (fun y ↦ ExteriorAlgebra.ι A (Pi.basisFun A (Fin 6) k) * y) hk
        _ = v k • (ExteriorAlgebra.ι A (Pi.basisFun A (Fin 6) k) * x) -
            (ExteriorAlgebra.ι A (Pi.basisFun A (Fin 6) k) * ExteriorAlgebra.ι A v) *
              CliffordAlgebra.contractLeft (coordinateCovector A k) x := by rw [mul_sub, mul_smul_comm, mul_assoc]
        _ = _ := by rw [hc, neg_mul, sub_neg_eq_add, mul_assoc]
    _ = (∑ k, v k • ExteriorAlgebra.ι A (Pi.basisFun A (Fin 6) k)) * x +
        ExteriorAlgebra.ι A v * exteriorDegreeOperator A x := by
      simp only [Finset.sum_add_distrib, smul_mul_assoc, Finset.sum_mul, Finset.mul_sum,
        exteriorDegreeOperator]
    _ = _ := by rw [hb]

theorem exteriorDegreeOperator_ιMulti (A : Type*) [CommRing A] (n : ℕ)
    (v : Fin n → AmbientCotangent A) :
    exteriorDegreeOperator A (ExteriorAlgebra.ιMulti A n v) =
      n • ExteriorAlgebra.ιMulti A n v := by
  induction n with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply, exteriorDegreeOperator,
      CliffordAlgebra.contractLeft_one]
  | succ n ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, exteriorDegreeOperator_step, ih]
      rw [show ExteriorAlgebra.ι A (v 0) * n • ExteriorAlgebra.ιMulti A n (Matrix.vecTail v) =
        n • (ExteriorAlgebra.ι A (v 0) * ExteriorAlgebra.ιMulti A n (Matrix.vecTail v)) from
          (map_nsmul (AddMonoidHom.mulLeft (ExteriorAlgebra.ι A (v 0))) _ _)]
      exact (succ_nsmul' _ _).symm

theorem exteriorDegreeOperator_homogeneous (A : Type*) [CommRing A] (n : ℕ)
    (x : ⋀[A]^n (AmbientCotangent A)) :
    exteriorDegreeOperator A x.1 = n • x.1 := by
  have hx := (ExteriorAlgebra.ιMulti_span_fixedDegree A n).ge x.2
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    exact exteriorDegreeOperator_ιMulti A n v
  · simp [exteriorDegreeOperator]
  · intro a b _ _ ha hb
    simp only [exteriorDegreeOperator, map_add, mul_add, Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb, nsmul_add]
  · intro a b _ hb
    simp only [exteriorDegreeOperator, map_smul, mul_smul_comm, ← Finset.smul_sum] at hb ⊢
    rw [hb, smul_comm]

private theorem contraction_double_commute {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (a b c : Module.Dual A M)
    (x : ExteriorAlgebra A M) :
    CliffordAlgebra.contractLeft a (CliffordAlgebra.contractLeft b
      (CliffordAlgebra.contractLeft c x)) =
      CliffordAlgebra.contractLeft c (CliffordAlgebra.contractLeft a
        (CliffordAlgebra.contractLeft b x)) := by
  rw [CliffordAlgebra.contractLeft_comm b c, map_neg,
    CliffordAlgebra.contractLeft_comm a c, neg_neg]

/-- Differentiating the Euler three-form counts the four surviving coordinate slots. -/
theorem integralEulerTwoPiece_degree (i j : Fin 6) :
    (∑ k, ExteriorAlgebra.ι ℤ (Pi.basisFun ℤ (Fin 6) k) * integralEulerTwoPiece k i j) =
      4 • (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℤ (AmbientCotangent ℤ)))
        (coordinateCovector ℤ j)
        (CliffordAlgebra.contractLeft (coordinateCovector ℤ i) (freeCoordinateVolume ℤ).1)) := by
  let x := contractExteriorPower (coordinateCovector ℤ j) 4
    (contractExteriorPower (coordinateCovector ℤ i) 5 (freeCoordinateVolume ℤ))
  have h := exteriorDegreeOperator_homogeneous ℤ 4 x
  calc
    _ = exteriorDegreeOperator ℤ x.1 := by
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun y : ExteriorAlgebra ℤ (AmbientCotangent ℤ) ↦
        ExteriorAlgebra.ι ℤ (Pi.basisFun ℤ (Fin 6) k) * y)
          (contraction_double_commute (coordinateCovector ℤ j) (coordinateCovector ℤ i)
            (coordinateCovector ℤ k) (freeCoordinateVolume ℤ).1)
    _ = _ := h
def residueDifferentialMap (R : Type u) [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] (z : Fin 6 → A) :
    AmbientCotangent A →ₗ[A] KaehlerDifferential R A :=
  (Pi.basisFun A (Fin 6)).constr A (fun k ↦ KaehlerDifferential.D R A (z k))

theorem residueDifferentialMap_smul {A : Type u} [CommRing A] [Algebra R A]
    (w : A) (z : Fin 6 → A) :
    residueDifferentialMap R (w • z) =
      w • residueDifferentialMap R z +
        (LinearMap.toSpanSingleton A (KaehlerDifferential R A)
          (KaehlerDifferential.D R A w)).comp
            (∑ k, z k • coordinateCovector A k) := by
  classical
  apply (Pi.basisFun A (Fin 6)).ext
  intro k
  simp [residueDifferentialMap, coordinateCovector, Derivation.leibniz, smul_eq_mul,
    Pi.single_apply, Finset.sum_add_distrib, ite_smul, mul_ite]

private theorem residue_horizontal_rescale {A : Type u} [CommRing A] [Algebra R A]
    (w : A) (z : Fin 6 → A) (n : ℕ)
    (α α' : ⋀[A]^(n + 1) (AmbientCotangent A)) (hscale : α' = w • α)
    (hα : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (AmbientCotangent A)))
      (∑ k, z k • coordinateCovector A k) α.1 = 0) :
    exteriorPower.map (n + 1) (residueDifferentialMap R (w • z)) α' =
      w ^ (n + 2) • exteriorPower.map (n + 1) (residueDifferentialMap R z) α := by
  apply Subtype.ext
  have h := rankone_map_horizontal w (residueDifferentialMap R z)
    (∑ k, z k • coordinateCovector A k) (KaehlerDifferential.D R A w) n α hα
  calc
    (exteriorPower.map (n + 1) (residueDifferentialMap R (w • z)) α').1 =
        w • ExteriorAlgebra.map (residueDifferentialMap R (w • z)) α.1 := by
      simp only [hscale, map_smul, Submodule.coe_smul, exteriorPower.coe_map]
    _ = w • ExteriorAlgebra.map
        (w • residueDifferentialMap R z +
          (LinearMap.toSpanSingleton A (KaehlerDifferential R A)
            (KaehlerDifferential.D R A w)).comp
              (∑ k, z k • coordinateCovector A k)) α.1 :=
      congrArg (fun f : AmbientCotangent A →ₗ[A] KaehlerDifferential R A ↦
        w • ExteriorAlgebra.map f α.1) (residueDifferentialMap_smul w z)
    _ = w • (w ^ (n + 1) • ExteriorAlgebra.map (residueDifferentialMap R z) α.1) :=
      congrArg (fun x : ExteriorAlgebra A (KaehlerDifferential R A) ↦ w • x) h
    _ = w ^ (n + 2) • ExteriorAlgebra.map (residueDifferentialMap R z) α.1 := by
      rw [smul_smul]
      exact congrArg (fun a : A ↦ a • ExteriorAlgebra.map (residueDifferentialMap R z) α.1)
        (pow_succ' w (n + 1)).symm
    _ = (w ^ (n + 2) • exteriorPower.map (n + 1) (residueDifferentialMap R z) α).1 := by
      simp only [Submodule.coe_smul, exteriorPower.coe_map]

def eulerResidueForm (R : Type u) [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i : Fin 6) : HodgeComputer.CechDeRham.deRhamModule R A 4 :=
  exteriorPower.map 4 (residueDifferentialMap R z) (freeResidueOne z i)

/-- The once-contracted Euler form has homogeneous weight five. -/
theorem eulerResidueForm_rescale {A : Type u} [CommRing A] [Algebra R A]
    (w : A) (z : Fin 6 → A) (i : Fin 6) :
    eulerResidueForm R (w • z) i = w ^ 5 • eulerResidueForm R z i := by
  simpa only [eulerResidueForm] using
    residue_horizontal_rescale w z 3 (freeResidueOne z i) (freeResidueOne (w • z) i)
      (freeResidueOne_smul w z i) (freeResidueOne_horizontal z i)

def residueIntegralIota (R : Type u) [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] (z : Fin 6 → A) :
    AmbientCotangent ℤ →ₗ[ℤ] HodgeComputer.CechDeRham.DeRhamAlg R A :=
  (ExteriorAlgebra.ι A).restrictScalars ℤ ∘ₗ
    (residueDifferentialMap R z).restrictScalars ℤ ∘ₗ integerCoordinates A

@[simp] theorem residueIntegralIota_apply {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (v : AmbientCotangent ℤ) :
    residueIntegralIota R z v =
      ExteriorAlgebra.ι A (residueDifferentialMap R z (integerCoordinates A v)) := rfl

theorem residueIntegralIota_sq {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (v : AmbientCotangent ℤ) :
    residueIntegralIota R z v * residueIntegralIota R z v = 0 := by
  rw [residueIntegralIota_apply]
  exact ExteriorAlgebra.ι_sq_zero _

/-- Universal integral coordinate forms evaluated on six functions. -/
def residueIntegralEval (R : Type u) [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] (z : Fin 6 → A) :
    ExteriorAlgebra ℤ (AmbientCotangent ℤ) →ₐ[ℤ] HodgeComputer.CechDeRham.DeRhamAlg R A :=
  ExteriorAlgebra.lift ℤ ⟨residueIntegralIota R z, residueIntegralIota_sq z⟩

@[simp] theorem residueIntegralEval_ι {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (v : AmbientCotangent ℤ) :
    residueIntegralEval R z (ExteriorAlgebra.ι ℤ v) =
      ExteriorAlgebra.ι A (residueDifferentialMap R z (integerCoordinates A v)) := by
  rw [residueIntegralEval, ExteriorAlgebra.lift_ι_apply, residueIntegralIota_apply]

@[simp] theorem residueIntegralEval_basis {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (k : Fin 6) :
    residueIntegralEval R z (ExteriorAlgebra.ι ℤ (Pi.basisFun ℤ (Fin 6) k)) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A (z k)) := by
  rw [residueIntegralEval_ι, integerCoordinates_basis]
  simp [residueDifferentialMap]

theorem residueIntegralEval_eq_map {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) :
    residueIntegralEval R z =
      ((ExteriorAlgebra.map (residueDifferentialMap R z)).restrictScalars ℤ).comp
        (integerExteriorMap A) := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  change residueIntegralEval R z (ExteriorAlgebra.ι ℤ v) =
    ExteriorAlgebra.map (residueDifferentialMap R z)
      (integerExteriorMap A (ExteriorAlgebra.ι ℤ v))
  rw [residueIntegralEval_ι, integerExteriorMap_ι, ExteriorAlgebra.map_apply_ι]

theorem residueIntegralEval_natural {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (z : Fin 6 → A) :
    ((HodgeComputer.CechDeRham.deRhamAlgMap f).restrictScalars ℤ).comp
      (residueIntegralEval R z) =
        residueIntegralEval R (fun k ↦ f (z k)) := by
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℤ (Fin 6)).ext
  intro k
  change HodgeComputer.CechDeRham.deRhamAlgMap f
      (residueIntegralEval R z (ExteriorAlgebra.ι ℤ (Pi.basisFun ℤ (Fin 6) k))) =
    residueIntegralEval R (fun k ↦ f (z k))
      (ExteriorAlgebra.ι ℤ (Pi.basisFun ℤ (Fin 6) k))
  rw [residueIntegralEval_basis, residueIntegralEval_basis,
    HodgeComputer.CechDeRham.deRhamAlgMap_ι, HodgeComputer.CechDeRham.kaehlerMap_D]

/-! ## Euler-form compatibility with restriction maps -/

theorem residueIntegralEval_apply_eq_map {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (x : ExteriorAlgebra ℤ (AmbientCotangent ℤ)) :
    residueIntegralEval R z x =
      ExteriorAlgebra.map (residueDifferentialMap R z) (integerExteriorMap A x) := by
  have h := congrArg (fun f : ExteriorAlgebra ℤ (AmbientCotangent ℤ) →ₐ[ℤ]
      HodgeComputer.CechDeRham.DeRhamAlg R A ↦ f x) (residueIntegralEval_eq_map z)
  exact h

theorem residueIntegralEval_sum {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (c : Fin 6 → A)
    (t : Fin 6 → ExteriorAlgebra ℤ (AmbientCotangent ℤ)) :
    ExteriorAlgebra.map (residueDifferentialMap R z)
        (∑ k, c k • integerExteriorMap A (t k)) =
      ∑ k, c k • residueIntegralEval R z (t k) := by
  calc
    _ = ∑ k, ExteriorAlgebra.map (residueDifferentialMap R z)
        (c k • integerExteriorMap A (t k)) := map_sum _ _ Finset.univ
    _ = ∑ k, c k • ExteriorAlgebra.map (residueDifferentialMap R z)
        (integerExteriorMap A (t k)) :=
      Finset.sum_congr rfl (fun k _ ↦ map_smul _ _ _)
    _ = _ := Finset.sum_congr rfl (fun k _ ↦
      congrArg (fun x ↦ c k • x) (residueIntegralEval_apply_eq_map z (t k)).symm)

theorem eulerResidueForm_coe_sum {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i : Fin 6) :
    (eulerResidueForm R z i).1 =
      ∑ k, z k • residueIntegralEval R z (integralEulerOnePiece k i) := by
  calc
    _ = ExteriorAlgebra.map (residueDifferentialMap R z) (freeResidueOne z i).1 :=
      exteriorPower.coe_map _ _
    _ = ExteriorAlgebra.map (residueDifferentialMap R z)
        (∑ k, z k • integerExteriorMap A (integralEulerOnePiece k i)) :=
      congrArg (ExteriorAlgebra.map (residueDifferentialMap R z)) (freeResidueOne_sum_integer A z i)
    _ = _ := residueIntegralEval_sum z z (fun k ↦ integralEulerOnePiece k i)

theorem residueIntegralEval_natural_apply {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (z : Fin 6 → A)
    (x : ExteriorAlgebra ℤ (AmbientCotangent ℤ)) :
    HodgeComputer.CechDeRham.deRhamAlgMap f (residueIntegralEval R z x) =
      residueIntegralEval R (fun k ↦ f (z k)) x := by
  have h := congrArg (fun g : ExteriorAlgebra ℤ (AmbientCotangent ℤ) →ₐ[ℤ]
    HodgeComputer.CechDeRham.DeRhamAlg R B ↦ g x) (residueIntegralEval_natural f z)
  exact h

private theorem residueAlgMap_smul {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (a : A)
    (x : HodgeComputer.CechDeRham.DeRhamAlg R A) :
    HodgeComputer.CechDeRham.deRhamAlgMap f (a • x) =
      f a • HodgeComputer.CechDeRham.deRhamAlgMap f x := by
  rw [Algebra.smul_def, map_mul, HodgeComputer.CechDeRham.deRhamAlgMap_algebraMap,
    ← Algebra.smul_def]

theorem residueIntegralEval_sum_natural {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (z c : Fin 6 → A)
    (t : Fin 6 → ExteriorAlgebra ℤ (AmbientCotangent ℤ)) :
    HodgeComputer.CechDeRham.deRhamAlgMap f (∑ k, c k • residueIntegralEval R z (t k)) =
      ∑ k, f (c k) • residueIntegralEval R (fun k ↦ f (z k)) (t k) := by
  calc
    _ = ∑ k, HodgeComputer.CechDeRham.deRhamAlgMap f (c k • residueIntegralEval R z (t k)) :=
      map_sum _ _ Finset.univ
    _ = ∑ k, f (c k) • HodgeComputer.CechDeRham.deRhamAlgMap f
        (residueIntegralEval R z (t k)) :=
      Finset.sum_congr rfl (fun k _ ↦ residueAlgMap_smul f _ _)
    _ = _ := Finset.sum_congr rfl (fun k _ ↦
      congrArg (fun x ↦ f (c k) • x) (residueIntegralEval_natural_apply f z (t k)))

/-- Evaluation of the once-contracted Euler form commutes with every restriction map. -/
theorem eulerResidueForm_natural {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (z : Fin 6 → A) (i : Fin 6) :
    HodgeComputer.CechDeRham.deRhamMap f 4 (eulerResidueForm R z i) =
      eulerResidueForm R (fun k ↦ f (z k)) i := by
  apply Subtype.ext
  calc
    _ = HodgeComputer.CechDeRham.deRhamAlgMap f (eulerResidueForm R z i).1 :=
      HodgeComputer.CechDeRham.deRhamMap_coe f 4 _
    _ = HodgeComputer.CechDeRham.deRhamAlgMap f
        (∑ k, z k • residueIntegralEval R z (integralEulerOnePiece k i)) :=
      congrArg (HodgeComputer.CechDeRham.deRhamAlgMap f) (eulerResidueForm_coe_sum z i)
    _ = ∑ k, f (z k) • residueIntegralEval R (fun k ↦ f (z k)) (integralEulerOnePiece k i) :=
      residueIntegralEval_sum_natural f z z (fun k ↦ integralEulerOnePiece k i)
    _ = _ := (eulerResidueForm_coe_sum (fun k ↦ f (z k)) i).symm

theorem residueDifferentialMap_apply {A : Type u} [CommRing A] [Algebra R A]
    (z v : Fin 6 → A) :
    residueDifferentialMap R z v = ∑ k, v k • KaehlerDifferential.D R A (z k) := by
  classical
  simp [residueDifferentialMap]

theorem residueDifferential_aeval {A : Type u} [CommRing A] [Algebra R A]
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

theorem residueOverlap_gradient_differential (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    residueDifferentialMap R (overlapCoord F ia jb)
      (fun k ↦ aeval (overlapCoord F ia jb) (pderiv k F)) = 0 := by
  have he : aeval (overlapCoord F ia jb) F = 0 := by
    rw [overlapCoord_eval F F ia jb, chart_equation, map_zero]
  have h := residueDifferential_aeval (overlapCoord F ia jb) F
  rw [he, map_zero] at h
  exact (residueDifferentialMap_apply _ _).trans h.symm

theorem residueOverlap_gradient_euler (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx) :
    ∑ k, overlapCoord F ia jb k *
      aeval (overlapCoord F ia jb) (pderiv k F) = 0 := by
  have h := congrArg (overlapBase F ia jb) (chartEuler F hF ia.1.2)
  simpa only [map_sum, map_mul, map_zero, overlapCoord_eval,
    overlapCoord, dehomogPart] using h

/-! ## Gluing the Calabi–Yau generator on all overlaps -/

theorem etaleCoord_normalized (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    etaleCoord F ia ia.1.2 = 1 := by
  simp [etaleCoord, chartCoord]

theorem residueDifferentialMap_etale_basis (F : MvPolynomial (Fin 6) R)
    (ia : ChartIdx) (k : EtaleCoord ia) :
    residueDifferentialMap R (etaleCoord F ia) (Pi.basisFun (etaleChartRing F ia) (Fin 6) k.1) =
      chartKaehlerBasis F ia k := by
  rw [residueDifferentialMap, Module.Basis.constr_basis, chartKaehlerBasis_apply]
  exact congrArg (KaehlerDifferential.D R (etaleChartRing F ia))
    (by simp [etaleCoord, etaleChartMap, chartCoord, dehomog, k.2.1]; rfl)

/-- The Euler residue has exactly the orientation used in the local Calabi–Yau generator. -/
theorem eulerResidueForm_chart (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    eulerResidueForm R (etaleCoord F ia) ia.1.1 =
      (-1 : etaleChartRing F ia) ^ residueSignExponent ia • chartVolume F ia := by
  have hz := etaleCoord_normalized F ia
  have hf : residueDifferentialMap R (etaleCoord F ia)
      (Pi.basisFun (etaleChartRing F ia) (Fin 6) ia.1.2) = 0 := by
    rw [residueDifferentialMap, Module.Basis.constr_basis, hz, Derivation.map_one_eq_zero]
  have h := freeResidueOne_normalized (residueDifferentialMap R (etaleCoord F ia))
    (etaleCoord F ia) ia hz hf
  apply Subtype.ext
  calc
    _ = ExteriorAlgebra.map (residueDifferentialMap R (etaleCoord F ia))
        (freeResidueOne (etaleCoord F ia) ia.1.1).1 := exteriorPower.coe_map _ _
    _ = (-1 : etaleChartRing F ia) ^ residueSignExponent ia •
        ExteriorAlgebra.ιMulti (etaleChartRing F ia) 4
          (fun k ↦ residueDifferentialMap R (etaleCoord F ia)
            (Pi.basisFun (etaleChartRing F ia) (Fin 6) (explicitEtaleCoord ia k).1)) := h
    _ = (-1 : etaleChartRing F ia) ^ residueSignExponent ia •
        ExteriorAlgebra.ιMulti (etaleChartRing F ia) 4
          (fun k ↦ chartKaehlerBasis F ia (orderedEtaleCoord ia k)) := by
      congr 1
      apply congrArg (ExteriorAlgebra.ιMulti (etaleChartRing F ia) 4)
      funext k
      rw [residueDifferentialMap_etale_basis, orderedEtaleCoord_eq_explicit]
    _ = _ := congrArg (fun x : HodgeComputer.CechDeRham.DeRhamAlg R (etaleChartRing F ia) ↦
      (-1 : etaleChartRing F ia) ^ residueSignExponent ia • x) (chartVolume_coe F ia).symm

/-- Multiplying the local Calabi–Yau form by its Jacobian derivative gives the Euler residue. -/
theorem omegaCYChart_denominator_clears (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    aeval (etaleCoord F ia) (pderiv ia.1.1 F) • omegaCYChart F ia =
      eulerResidueForm R (etaleCoord F ia) ia.1.1 := by
  rw [eulerResidueForm_chart, omegaCYChart_eq_scalar, smul_smul]
  apply congrArg (fun a : etaleChartRing F ia ↦ a • chartVolume F ia)
  let u := (etaleChart_partial_isUnit F ia).unit
  have hu : aeval (etaleCoord F ia) (pderiv ia.1.1 F) = (u : etaleChartRing F ia) := by
    rw [etaleCoord_eval]
    exact (etaleChart_partial_isUnit F ia).unit_spec.symm
  rw [hu]
  change (u : etaleChartRing F ia) *
    (((-1 : etaleChartRing F ia) ^ residueSignExponent ia) * (↑u⁻¹ : etaleChartRing F ia)) = _
  calc
    _ = ((u : etaleChartRing F ia) * (↑u⁻¹ : etaleChartRing F ia)) *
        (-1 : etaleChartRing F ia) ^ residueSignExponent ia := by ring
    _ = _ := by simp

/-- Unit scalars can be cancelled on every module, including modules of differentials. -/
theorem unit_smul_injective {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {u : A} (hu : IsUnit u) : Function.Injective (fun x : M ↦ u • x) := by
  intro x y h
  change u • x = u • y at h
  have hz : u • (x - y) = 0 := by rw [smul_sub, h, sub_self]
  exact sub_eq_zero.mp
    ((Submodule.smul_mem_iff_of_isUnit (⊥ : Submodule A M) hu).mp hz)

theorem omegaCYChart_pullback_clears (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    {B : Type u} [CommRing B] [Algebra R B] (f : etaleChartRing F ia →ₐ[R] B) :
    f (aeval (etaleCoord F ia) (pderiv ia.1.1 F)) •
        HodgeComputer.CechDeRham.deRhamMap f 4 (omegaCYChart F ia) =
      eulerResidueForm R (fun k ↦ f (etaleCoord F ia k)) ia.1.1 := by
  calc
    _ = HodgeComputer.CechDeRham.deRhamMap f 4
        (aeval (etaleCoord F ia) (pderiv ia.1.1 F) • omegaCYChart F ia) :=
      (HodgeComputer.CechDeRham.deRhamMap_smul f 4 _ _).symm
    _ = HodgeComputer.CechDeRham.deRhamMap f 4
        (eulerResidueForm R (etaleCoord F ia) ia.1.1) :=
      congrArg (HodgeComputer.CechDeRham.deRhamMap f 4) (omegaCYChart_denominator_clears F ia)
    _ = _ := eulerResidueForm_natural f _ _

theorem omegaCYChart_left_clears (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) •
        HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia) =
      eulerResidueForm R (overlapCoord F ia jb) ia.1.1 := by
  calc
    _ = resLeft F ia jb (aeval (etaleCoord F ia) (pderiv ia.1.1 F)) •
        HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia) :=
      congrArg (fun a : overlapRing F ia jb ↦ a •
        HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia))
          (resLeft_eval F _ ia jb).symm
    _ = eulerResidueForm R (fun k ↦ resLeft F ia jb (etaleCoord F ia k)) ia.1.1 :=
      omegaCYChart_pullback_clears F ia _
    _ = _ := congrArg (fun z ↦ eulerResidueForm R z ia.1.1) (funext (resLeft_coord F ia jb))

theorem omegaCYChart_right_clears (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx) :
    aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) •
        HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (omegaCYChart F jb) =
      eulerResidueForm R (overlapCoord F ia jb) jb.1.1 := by
  let w : overlapRing F ia jb := (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb)
  have h := omegaCYChart_pullback_clears F jb (resRight F hF ia jb)
  have he : resRight F hF ia jb (aeval (etaleCoord F jb) (pderiv jb.1.1 F)) =
      w ^ 5 * aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) :=
    resRight_eval F _ hF ia jb hF.pderiv
  have hz : (fun k ↦ resRight F hF ia jb (etaleCoord F jb k)) = w • overlapCoord F ia jb :=
    funext (resRight_coord F hF ia jb)
  have hs : eulerResidueForm R (fun k ↦ resRight F hF ia jb (etaleCoord F jb k)) jb.1.1 =
      w ^ 5 • eulerResidueForm R (overlapCoord F ia jb) jb.1.1 :=
    (congrArg (fun z ↦ eulerResidueForm R z jb.1.1) hz).trans (eulerResidueForm_rescale w _ _)
  apply unit_smul_injective (((overlapScale F ia jb)⁻¹).isUnit.pow 5)
  calc
    _ = (w ^ 5 * aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) •
        HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (omegaCYChart F jb) :=
      smul_smul _ _ _
    _ = resRight F hF ia jb (aeval (etaleCoord F jb) (pderiv jb.1.1 F)) •
        HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (omegaCYChart F jb) :=
      congrArg (fun a : overlapRing F ia jb ↦ a •
        HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (omegaCYChart F jb)) he.symm
    _ = _ := h.trans hs

/-- The signed local Calabi–Yau forms agree on every actual pairwise overlap. -/
theorem omegaCYChart_glue (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia) =
      HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (omegaCYChart F jb) := by
  have hi : IsUnit (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F)) := by
    simpa only [overlapCoord_eval, dehomogPart] using (overlap_units F ia jb).1
  have hj : IsUnit (aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) := by
    simpa only [overlapCoord_eval, dehomogPart] using (overlap_units F ia jb).2.2
  have hg := freeResidueOne_map_gradient (residueDifferentialMap R (overlapCoord F ia jb))
    (overlapCoord F ia jb) (fun k ↦ aeval (overlapCoord F ia jb) (pderiv k F))
    (residueOverlap_gradient_euler F hF ia jb)
    (residueOverlap_gradient_differential F ia jb) ia.1.1 jb.1.1
  apply unit_smul_injective (hi.mul hj)
  calc
    _ = aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) •
        (aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) •
          HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia)) := by
      exact (smul_smul _ _ _).symm.trans (smul_comm _ _ _)
    _ = aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) •
        eulerResidueForm R (overlapCoord F ia jb) ia.1.1 :=
      congrArg (fun ω ↦ aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) • ω)
        (omegaCYChart_left_clears F ia jb)
    _ = aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) •
        eulerResidueForm R (overlapCoord F ia jb) jb.1.1 := hg.symm
    _ = aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) •
        (aeval (overlapCoord F ia jb) (pderiv jb.1.1 F) •
          HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (omegaCYChart F jb)) :=
      congrArg (fun ω ↦ aeval (overlapCoord F ia jb) (pderiv ia.1.1 F) • ω)
        (omegaCYChart_right_clears F hF ia jb).symm
    _ = _ := smul_smul _ _ _

/-- Global four-forms represented by matching sections on the thirty Jacobian charts. -/
def globalTopForms (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) :
    Submodule R ((ia : ChartIdx) →
      HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4) where
  carrier := {ω | ∀ ia jb,
    HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (ω ia) =
      HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (ω jb)}
  zero_mem' := by intro ia jb; simp
  add_mem' := by intro ω η hω hη ia jb; simp only [Pi.add_apply, map_add, hω ia jb, hη ia jb]
  smul_mem' := by intro c ω hω ia jb; simp only [Pi.smul_apply, map_smul, hω ia jb]

/-- The global Calabi–Yau form, with its proved compatibility on all pairwise overlaps. -/
def omegaCY (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) : globalTopForms F hF :=
  ⟨omegaCYChart F, omegaCYChart_glue F hF⟩

/-! ## Coefficients of global top forms -/

/-- The left Jacobian presentation remains smooth after passing to an actual overlap. -/
def overlapSmoothPresentation (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    Algebra.SubmersivePresentation R (overlapRing F ia jb)
      (Unit ⊕ AffineCoord ia.1.2) (Unit ⊕ Unit) where
  toPreSubmersivePresentation :=
    (Algebra.PreSubmersivePresentation.localizationAway (overlapRing F ia jb)
      (overlapDenominator F ia jb)).comp (chartPrePresentation F ia)
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      chartPrePresentation_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    exact (overlap_units F ia jb).1.mul
      (IsLocalization.Away.algebraMap_isUnit (overlapDenominator F ia jb))

theorem overlapIndependentVar_complement (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    IsCompl (Set.range (chartIndependentVar ia)) (Set.range (overlapSmoothPresentation F ia jb).map) :=
  chartIndependentVar_complement F ia

def overlapKaehlerBasis (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    Module.Basis (EtaleCoord ia) (overlapRing F ia jb)
      (KaehlerDifferential R (overlapRing F ia jb)) :=
  (overlapSmoothPresentation F ia jb).basisKaehlerOfIsCompl
    (chartIndependentVar_injective ia) (overlapIndependentVar_complement F ia jb)

theorem overlapKaehlerBasis_apply (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (k : EtaleCoord ia) :
    overlapKaehlerBasis F ia jb k = KaehlerDifferential.D R (overlapRing F ia jb)
      (overlapCoord F ia jb k.1) := by
  rw [overlapKaehlerBasis, Algebra.SubmersivePresentation.basisKaehlerOfIsCompl_apply]
  congr 1
  simp [overlapCoord, chartCoord, dehomog, k.2.1]
  rfl

def overlapTopBasis (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :=
  (overlapKaehlerBasis F ia jb).exteriorPower 4

def overlapVolume (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 4 :=
  overlapTopBasis F ia jb (chartTopIndex ia)

theorem resLeft_kaehlerBasis (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (k : EtaleCoord ia) :
    HodgeComputer.CechDeRham.kaehlerMap (resLeft F ia jb) (chartKaehlerBasis F ia k) =
      overlapKaehlerBasis F ia jb k := by
  rw [chartKaehlerBasis_apply, HodgeComputer.CechDeRham.kaehlerMap_D, resLeft_apply,
    overlapKaehlerBasis_apply]
  congr 1
  simp [overlapCoord, chartCoord, dehomog, k.2.1]

theorem resLeft_chartVolume (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (chartVolume F ia) =
      overlapVolume F ia jb := by
  apply Subtype.ext
  have hv : (overlapVolume F ia jb).1 =
      ExteriorAlgebra.ιMulti (overlapRing F ia jb) 4
        (fun k ↦ overlapKaehlerBasis F ia jb (orderedEtaleCoord ia k)) :=
    congrArg Subtype.val (exteriorPower.basis_apply (overlapRing F ia jb) 4
      (overlapKaehlerBasis F ia jb) (chartTopIndex ia))
  calc
    _ = HodgeComputer.CechDeRham.deRhamAlgMap (resLeft F ia jb) (chartVolume F ia).1 :=
      HodgeComputer.CechDeRham.deRhamMap_coe _ _ _
    _ = HodgeComputer.CechDeRham.deRhamAlgMap (resLeft F ia jb)
        (ExteriorAlgebra.ιMulti (etaleChartRing F ia) 4
          (fun k ↦ chartKaehlerBasis F ia (orderedEtaleCoord ia k))) :=
      congrArg (HodgeComputer.CechDeRham.deRhamAlgMap (resLeft F ia jb)) (chartVolume_coe F ia)
    _ = ExteriorAlgebra.ιMulti (overlapRing F ia jb) 4
        (fun k ↦ HodgeComputer.CechDeRham.kaehlerMap (resLeft F ia jb)
          (chartKaehlerBasis F ia (orderedEtaleCoord ia k))) :=
      exteriorMap_ιMulti (HodgeComputer.CechDeRham.kaehlerMap (resLeft F ia jb))
        (HodgeComputer.CechDeRham.deRhamAlgMap (resLeft F ia jb)).toRingHom
        (HodgeComputer.CechDeRham.deRhamAlgMap_ι (resLeft F ia jb)) 4 _
    _ = ExteriorAlgebra.ιMulti (overlapRing F ia jb) 4
        (fun k ↦ overlapKaehlerBasis F ia jb (orderedEtaleCoord ia k)) :=
      congrArg (ExteriorAlgebra.ιMulti (overlapRing F ia jb) 4)
        (funext (fun k ↦ resLeft_kaehlerBasis F ia jb (orderedEtaleCoord ia k)))
    _ = _ := hv.symm

/-- On every actual overlap the restricted Calabi–Yau form is still a free generator. -/
theorem omegaCYOverlap_unique (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (ω : HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 4) :
    ∃! c : overlapRing F ia jb,
      ω = c • HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia) := by
  let u := Units.map (resLeft F ia jb).toMonoidHom (chartResidueUnit F ia)
  let b := (overlapTopBasis F ia jb).unitsSMul (fun _ ↦ u)
  have hb : b (chartTopIndex ia) =
      HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia) := by
    calc
      _ = u • overlapVolume F ia jb := Module.Basis.unitsSMul_apply _
      _ = (u : overlapRing F ia jb) • overlapVolume F ia jb := Units.smul_def _ _
      _ = resLeft F ia jb (chartResidueUnit F ia : etaleChartRing F ia) •
          HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (chartVolume F ia) :=
        congrArg (fun ω : HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 4 ↦
          (u : overlapRing F ia jb) • ω) (resLeft_chartVolume F ia jb).symm
      _ = HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4
          ((chartResidueUnit F ia : etaleChartRing F ia) • chartVolume F ia) :=
        (HodgeComputer.CechDeRham.deRhamMap_smul _ 4 _ _).symm
      _ = _ := congrArg (HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4)
        (omegaCYChart_eq_scalar F ia).symm
  simpa only [hb] using unique_scalar_of_singleton_basis b (chartTopIndex ia)
    (chartTopIndex_unique ia) ω

/-- Coefficient of a local top form in the fixed Calabi–Yau generator. -/
def topFormCoefficient (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (ω : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4) :
    etaleChartRing F ia :=
  (omegaCYChart_unique F ia ω).choose

theorem topFormCoefficient_spec (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (ω : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4) :
    ω = topFormCoefficient F ia ω • omegaCYChart F ia :=
  (omegaCYChart_unique F ia ω).choose_spec.1

theorem topFormCoefficient_unique (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (ω : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4)
    (c : etaleChartRing F ia) (hc : ω = c • omegaCYChart F ia) :
    c = topFormCoefficient F ia ω :=
  (omegaCYChart_unique F ia ω).choose_spec.2 c hc

/-- The coefficient family of a matching top form. -/
def globalTopFormCoefficients (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ω : globalTopForms F hF) (ia : ChartIdx) : etaleChartRing F ia :=
  topFormCoefficient F ia (ω.1 ia)

/-- Matching four-forms have matching scalar coefficients on every pairwise overlap. -/
theorem globalTopFormCoefficients_match (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ω : globalTopForms F hF) (ia jb : ChartIdx) :
    resLeft F ia jb (globalTopFormCoefficients F hF ω ia) =
      resRight F hF ia jb (globalTopFormCoefficients F hF ω jb) := by
  let v := HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (ω.1 ia)
  have hl : v = resLeft F ia jb (globalTopFormCoefficients F hF ω ia) •
      HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia) :=
    (congrArg (HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4)
      (topFormCoefficient_spec F ia (ω.1 ia))).trans
        (HodgeComputer.CechDeRham.deRhamMap_smul _ 4 _ _)
  have hr : v = resRight F hF ia jb (globalTopFormCoefficients F hF ω jb) •
      HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia) := by
    calc
      _ = HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (ω.1 jb) := ω.2 ia jb
      _ = HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4
          (globalTopFormCoefficients F hF ω jb • omegaCYChart F jb) :=
        congrArg (HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4)
          (topFormCoefficient_spec F jb (ω.1 jb))
      _ = resRight F hF ia jb (globalTopFormCoefficients F hF ω jb) •
          HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (omegaCYChart F jb) :=
        HodgeComputer.CechDeRham.deRhamMap_smul _ 4 _ _
      _ = _ := congrArg (fun η : HodgeComputer.CechDeRham.deRhamModule R (overlapRing F ia jb) 4 ↦
        resRight F hF ia jb (globalTopFormCoefficients F hF ω jb) • η)
          (omegaCYChart_glue F hF ia jb).symm
  obtain ⟨c, _, hu⟩ := omegaCYOverlap_unique F ia jb v
  exact (hu _ hl).trans (hu _ hr).symm

/-! ## Tau compatibility with both restriction maps -/

theorem etaleCoord_hom_ext (F : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    {B : Type u} [CommRing B] [Algebra R B] (f g : etaleChartRing F ia →ₐ[R] B)
    (h : ∀ k, f (etaleCoord F ia k) = g (etaleCoord F ia k)) : f = g := by
  apply etaleChart_hom_ext
  intro k
  have hc : etaleCoord F ia k.1 = etaleChartMap F ia (X k) := by
    simp [etaleCoord, etaleChartMap, chartCoord, dehomog, k.2]
    rfl
  simpa only [hc] using h k.1

theorem tauEtaleChart_coord (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia : ChartIdx) (k : Fin 6) :
    tauEtaleChart F hF hτ ia (etaleCoord F ia k) =
      (tauSign (etaleChartRing F ia) ia.1.2 : etaleChartRing F ia) *
        (tauSign (etaleChartRing F ia) k : etaleChartRing F ia) * etaleCoord F ia k := by
  have hc : etaleCoord F ia k = etaleChartMap F ia (dehomog ia.1.2 (X k)) := by
    simp [etaleCoord, etaleChartMap, chartCoord]
  rw [hc, tauEtaleChart_apply, tauAffine_dehomog _ _ (isHomogeneous_X R k)]
  by_cases ha : ia.1.2.val < 3 <;> by_cases hk : k.val < 3 <;>
    norm_num [tauSign, ha, hk]

theorem tauOverlap_scale (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) :
    Units.map (tauOverlap F hF hτ ia jb).toMonoidHom (overlapScale F ia jb) =
      (tauSign (overlapRing F ia jb) ia.1.2 * tauSign (overlapRing F ia jb) jb.1.2) *
        overlapScale F ia jb := by
  apply Units.ext
  have he : (overlapScale F ia jb : overlapRing F ia jb) = overlapCoord F ia jb jb.1.2 :=
    (overlap_units F ia jb).2.1.unit_spec
  calc
    _ = tauOverlap F hF hτ ia jb (overlapCoord F ia jb jb.1.2) :=
      congrArg (tauOverlap F hF hτ ia jb) he
    _ = ((tauSign (overlapRing F ia jb) ia.1.2 : overlapRing F ia jb) *
        (tauSign (overlapRing F ia jb) jb.1.2 : overlapRing F ia jb)) *
          overlapCoord F ia jb jb.1.2 := tauOverlap_coord F hF hτ ia jb jb.1.2
    _ = _ := congrArg (fun x : overlapRing F ia jb ↦
      ((tauSign (overlapRing F ia jb) ia.1.2 : overlapRing F ia jb) *
        (tauSign (overlapRing F ia jb) jb.1.2 : overlapRing F ia jb)) * x) he.symm

theorem tauOverlap_inverseScale (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) :
    tauOverlap F hF hτ ia jb (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) =
      ((tauSign (overlapRing F ia jb) ia.1.2 : overlapRing F ia jb) *
        (tauSign (overlapRing F ia jb) jb.1.2 : overlapRing F ia jb)) *
          (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) := by
  have hs : (tauSign (overlapRing F ia jb) ia.1.2 * tauSign (overlapRing F ia jb) jb.1.2) *
      (tauSign (overlapRing F ia jb) ia.1.2 * tauSign (overlapRing F ia jb) jb.1.2) = 1 := by
    by_cases ha : ia.1.2.val < 3 <;> by_cases hb : jb.1.2.val < 3 <;>
      simp [tauSign, ha, hb]
  have h := unit_map_signed_inverse (tauOverlap F hF hτ ia jb).toRingHom
    (overlapScale F ia jb)
    (tauSign (overlapRing F ia jb) ia.1.2 * tauSign (overlapRing F ia jb) jb.1.2)
    0 hs (tauOverlap_scale F hF hτ ia jb)
  simp only [pow_zero, one_mul] at h
  exact congrArg (fun u : (overlapRing F ia jb)ˣ ↦ (u : overlapRing F ia jb)) h

private theorem signed_coordinate_product {A : Type*} [CommRing A] (a b c x y : A)
    (ha : a * a = 1) :
    ((a * b) * x) * ((a * c) * y) = (b * c) * (x * y) := by
  calc
    _ = (a * a) * ((b * c) * (x * y)) := by ring
    _ = _ := by rw [ha, one_mul]

/-- Tau commutes with the right restriction, including its projective normalization. -/
theorem tauOverlap_resRight (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) :
    (tauOverlap F hF hτ ia jb).comp (resRight F hF ia jb) =
      (resRight F hF ia jb).comp (tauEtaleChart F hF hτ jb) := by
  apply etaleCoord_hom_ext
  intro k
  let A := overlapRing F ia jb
  let w : A := (↑(overlapScale F ia jb)⁻¹ : A)
  let z := overlapCoord F ia jb k
  have hl : tauOverlap F hF hτ ia jb (resRight F hF ia jb (etaleCoord F jb k)) =
      ((tauSign A jb.1.2 : A) * (tauSign A k : A)) * (w * z) := by
    calc
      _ = tauOverlap F hF hτ ia jb (w * z) :=
        congrArg (tauOverlap F hF hτ ia jb) (resRight_coord F hF ia jb k)
      _ = tauOverlap F hF hτ ia jb w * tauOverlap F hF hτ ia jb z := map_mul _ _ _
      _ = (((tauSign A ia.1.2 : A) * (tauSign A jb.1.2 : A)) * w) *
          (((tauSign A ia.1.2 : A) * (tauSign A k : A)) * z) :=
        congrArg₂ (fun a b : A ↦ a * b)
          (tauOverlap_inverseScale F hF hτ ia jb) (tauOverlap_coord F hF hτ ia jb k)
      _ = _ := signed_coordinate_product _ _ _ _ _ (tauSign_sq A ia.1.2)
  have hc : resRight F hF ia jb
      ((tauSign (etaleChartRing F jb) jb.1.2 : etaleChartRing F jb) *
        (tauSign (etaleChartRing F jb) k : etaleChartRing F jb)) =
      (tauSign A jb.1.2 : A) * (tauSign A k : A) := by
    by_cases hb : jb.1.2.val < 3 <;> by_cases hk : k.val < 3 <;> simp [tauSign, hb, hk]
  have hr : resRight F hF ia jb (tauEtaleChart F hF hτ jb (etaleCoord F jb k)) =
      ((tauSign A jb.1.2 : A) * (tauSign A k : A)) * (w * z) := by
    calc
      _ = resRight F hF ia jb
          (((tauSign (etaleChartRing F jb) jb.1.2 : etaleChartRing F jb) *
            (tauSign (etaleChartRing F jb) k : etaleChartRing F jb)) * etaleCoord F jb k) :=
        congrArg (resRight F hF ia jb) (tauEtaleChart_coord F hF hτ jb k)
      _ = _ := (map_mul _ _ _).trans
        (congrArg₂ (fun a b : A ↦ a * b) hc (resRight_coord F hF ia jb k))
  exact hl.trans hr.symm

/-! ## The global tau action and its determinant character -/

theorem tauDeRham_resLeft (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) (r : ℕ)
    (ω : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) r) :
    HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) r (tauDeRhamMap F hF hτ ia r ω) =
      HodgeComputer.CechDeRham.deRhamMap (tauOverlap F hF hτ ia jb) r
        (HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) r ω) := by
  have h := LinearMap.congr_fun
    (congrArg (fun f : etaleChartRing F ia →ₐ[R] overlapRing F ia jb ↦
      HodgeComputer.CechDeRham.deRhamMap f r) (tauOverlap_resLeft F hF hτ ia jb)) ω
  simpa only [HodgeComputer.CechDeRham.deRhamMap_comp, LinearMap.comp_apply, tauDeRhamMap] using h.symm

theorem tauDeRham_resRight (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) (ia jb : ChartIdx) (r : ℕ)
    (ω : HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F jb) r) :
    HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) r (tauDeRhamMap F hF hτ jb r ω) =
      HodgeComputer.CechDeRham.deRhamMap (tauOverlap F hF hτ ia jb) r
        (HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) r ω) := by
  have h := LinearMap.congr_fun
    (congrArg (fun f : etaleChartRing F jb →ₐ[R] overlapRing F ia jb ↦
      HodgeComputer.CechDeRham.deRhamMap f r) (tauOverlap_resRight F hF hτ ia jb)) ω
  simpa only [HodgeComputer.CechDeRham.deRhamMap_comp, LinearMap.comp_apply, tauDeRhamMap] using h.symm

/-- The induced tau action on matching global four-forms. -/
def tauGlobalTopForms (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) : globalTopForms F hF →ₗ[R] globalTopForms F hF where
  toFun ω := ⟨fun ia ↦ tauDeRhamMap F hF hτ ia 4 (ω.1 ia), by
    intro ia jb
    exact (tauDeRham_resLeft F hF hτ ia jb 4 (ω.1 ia)).trans
      ((congrArg (HodgeComputer.CechDeRham.deRhamMap (tauOverlap F hF hτ ia jb) 4)
        (ω.2 ia jb)).trans (tauDeRham_resRight F hF hτ ia jb 4 (ω.1 jb)).symm)⟩
  map_add' ω η := by
    apply Subtype.ext
    funext ia
    exact map_add (tauDeRhamMap F hF hτ ia 4) _ _
  map_smul' c ω := by
    apply Subtype.ext
    funext ia
    exact map_smul (tauDeRhamMap F hF hτ ia 4) c _

/-- The global Calabi–Yau form has the determinant character of tau. -/
theorem omegaCY_tau (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hτ : tauPolynomial R F = F) :
    tauGlobalTopForms F hF hτ (omegaCY F hF) = -omegaCY F hF := by
  apply Subtype.ext
  funext ia
  exact omegaCYChart_tau F hF hτ ia

/-! ## Equation regularity over an arbitrary coefficient ring -/

/-- An injective base-b encoding on exponent vectors with every coordinate below b. -/
def kroneckerExponent (b : ℕ) (e : Fin 6 → ℕ) : ℕ :=
  ∑ k, b ^ k.val * e k

theorem kroneckerExponent_digits (b : ℕ) (e : Fin 6 → ℕ) :
    kroneckerExponent b e = Nat.ofDigits b (List.ofFn e) := by
  simp [kroneckerExponent, Fin.sum_univ_succ, List.ofFn_succ, Nat.ofDigits]
  ring

theorem kroneckerExponent_inj (b : ℕ) (hb : 1 < b) (e f : Fin 6 → ℕ)
    (he : ∀ k, e k < b) (hf : ∀ k, f k < b)
    (h : kroneckerExponent b e = kroneckerExponent b f) : e = f := by
  apply List.ofFn_injective
  apply Nat.ofDigits_inj_of_len_eq hb (by simp)
    (List.forall_mem_ofFn_iff.mpr he) (List.forall_mem_ofFn_iff.mpr hf)
  simpa only [← kroneckerExponent_digits] using h

/-- Sparse univariate specialization, preserving a bounded finite set of exponent vectors. -/
def kroneckerSubstitution (b : ℕ) :
    MvPolynomial (Fin 6) R →ₐ[R] Polynomial R :=
  aeval fun k ↦ Polynomial.X ^ (b ^ k.val)

theorem kroneckerSubstitution_monomial (b : ℕ) (e : Fin 6 →₀ ℕ) (r : R) :
    kroneckerSubstitution (R := R) b (monomial e r) =
      Polynomial.monomial (kroneckerExponent b e) r := by
  rw [kroneckerSubstitution, aeval_monomial, Finsupp.prod_fintype]
  · change Polynomial.C r * _ = _
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, kroneckerExponent]
  · intro k
    simp

/-- Coefficients are unchanged when no two supported monomials collide under the encoding. -/
theorem kroneckerSubstitution_coeff (P : MvPolynomial (Fin 6) R) (b : ℕ) (hb : 1 < b)
    (hP : ∀ e ∈ P.support, ∀ k, e k < b) (e : Fin 6 →₀ ℕ) (he : e ∈ P.support) :
    (kroneckerSubstitution b P).coeff (kroneckerExponent b e) = P.coeff e := by
  have hsum : kroneckerSubstitution b P =
      ∑ t ∈ P.support, Polynomial.monomial (kroneckerExponent b t) (P.coeff t) := by
    calc
      _ = kroneckerSubstitution b (∑ t ∈ P.support, monomial t (P.coeff t)) :=
        congrArg (kroneckerSubstitution b) P.as_sum
      _ = _ := by simp only [map_sum, kroneckerSubstitution_monomial]
  rw [hsum]
  simp only [Polynomial.finsetSum_coeff]
  calc
    _ = (Polynomial.monomial (kroneckerExponent b e) (P.coeff e)).coeff
        (kroneckerExponent b e) := by
      apply Finset.sum_eq_single e
      · intro t ht hte
        have hne : kroneckerExponent b t ≠ kroneckerExponent b e := by
          intro h
          exact hte (Finsupp.ext fun k ↦ congrFun
            (kroneckerExponent_inj b hb t e (hP t ht) (hP e he) h) k)
        simp [Polynomial.coeff_monomial, hne]
      · exact fun hn ↦ (hn he).elim
    _ = _ := by simp

/-- A multivariate McCoy lemma obtained by a coefficient-preserving univariate specialization. -/
theorem polynomial_eq_zero_of_mul_eq_zero_of_smul (F : MvPolynomial (Fin 6) R)
    (hF : ∀ r : R, r • F = 0 → r = 0) (G : MvPolynomial (Fin 6) R)
    (hFG : F * G = 0) : G = 0 := by
  let b := F.totalDegree + G.totalDegree + 2
  have hb : 1 < b := by omega
  have hboundF (e : Fin 6 →₀ ℕ) (he : e ∈ F.support) (k : Fin 6) : e k < b := by
    have h := (le_degreeOf_of_mem_support k he).trans (degreeOf_le_totalDegree F k)
    omega
  have hboundG (e : Fin 6 →₀ ℕ) (he : e ∈ G.support) (k : Fin 6) : e k < b := by
    have h := (le_degreeOf_of_mem_support k he).trans (degreeOf_le_totalDegree G k)
    omega
  have hreg : ∀ r : R, r • kroneckerSubstitution b F = 0 → r = 0 := by
    intro r hr
    apply hF r
    apply MvPolynomial.ext
    intro e
    simp only [coeff_smul, smul_eq_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases he : e ∈ F.support
    · have h := congrArg (fun Q : Polynomial R ↦ Q.coeff (kroneckerExponent b e)) hr
      simpa only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        kroneckerSubstitution_coeff F b hb hboundF e he, Polynomial.coeff_zero] using h
    · simp only [notMem_support_iff.mp he, mul_zero]
  have hz : kroneckerSubstitution b G = 0 :=
    Polynomial.eq_zero_of_mul_eq_zero_of_smul _ hreg _ (by
      rw [← map_mul, hFG, map_zero])
  apply MvPolynomial.ext
  intro e
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases he : e ∈ G.support
  · have h := congrArg (fun Q : Polynomial R ↦ Q.coeff (kroneckerExponent b e)) hz
    simpa only [kroneckerSubstitution_coeff G b hb hboundG e he, Polynomial.coeff_zero] using h
  · exact notMem_support_iff.mp he

/-- A smoothness witness forces scalar faithfulness of the hypersurface equation. -/
theorem smoothEquation_scalar_faithful (F : MvPolynomial (Fin 6) R) (hs : SmoothWitness F)
    (r : R) (hr : r • F = 0) : r = 0 := by
  let I : Ideal (MvPolynomial (Fin 6) R) := {
    carrier := {P | C r * P = 0}
    zero_mem' := by simp
    add_mem' := by
      intro P Q hP hQ
      change C r * P = 0 at hP
      change C r * Q = 0 at hQ
      change C r * (P + Q) = 0
      rw [mul_add, hP, hQ, add_zero]
    smul_mem' := by
      intro a P hP
      change C r * (a * P) = 0
      rw [mul_left_comm, hP, mul_zero] }
  have hJ : jacobianIdeal F ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change C r * pderiv i F = 0
    have h := congrArg (pderiv i) (show C r * F = 0 by simpa only [smul_eq_C_mul] using hr)
    simpa only [pderiv_mul, pderiv_C, zero_mul, zero_add, map_zero] using h
  obtain ⟨N, hN⟩ := hs
  have hx : C r * X (0 : Fin 6) ^ N = 0 := hJ (hN 0)
  have h := congrArg (fun P : MvPolynomial (Fin 6) R ↦ P.coeff (Finsupp.single 0 N)) hx
  simpa [coeff_C_mul, X_pow_eq_monomial] using h

/-- A smooth homogeneous equation is a non-zero-divisor even over a base ring with zero-divisors. -/
theorem smoothEquation_mul_eq_zero (F G : MvPolynomial (Fin 6) R)
    (hs : SmoothWitness F) (hFG : F * G = 0) : G = 0 :=
  polynomial_eq_zero_of_mul_eq_zero_of_smul F (smoothEquation_scalar_faithful F hs) G hFG

/-! ## Ambient Laurent rings and coordinate-open descent adapters -/

/-- The ambient ring of finite Laurent polynomials in the six homogeneous coordinates. -/
abbrev LaurentRing (R : Type u) [CommRing R] := AddMonoidAlgebra R (Fin 6 → ℤ)

def polynomialLaurentExponent : (Fin 6 →₀ ℕ) →+ (Fin 6 → ℤ) where
  toFun e k := e k
  map_zero' := by ext k; simp
  map_add' e f := by ext k; simp

theorem polynomialLaurentExponent_injective : Function.Injective polynomialLaurentExponent := by
  intro e f h
  apply Finsupp.ext
  intro k
  exact Int.ofNat.inj (congrFun h k)

/-- Embed the homogeneous coordinate polynomial ring into its Laurent ring. -/
def polynomialToLaurent : MvPolynomial (Fin 6) R →ₐ[R] LaurentRing R :=
  AddMonoidAlgebra.mapDomainAlgHom R R polynomialLaurentExponent

theorem polynomialToLaurent_injective : Function.Injective (polynomialToLaurent (R := R)) :=
  AddMonoidAlgebra.mapDomain_injective polynomialLaurentExponent_injective

@[simp] theorem polynomialToLaurent_monomial (e : Fin 6 →₀ ℕ) (r : R) :
    polynomialToLaurent (monomial e r) =
      AddMonoidAlgebra.single (polynomialLaurentExponent e) r :=
  AddMonoidAlgebra.mapDomain_single

/-- Every Laurent monomial with coefficient one is a unit. -/
def laurentMonomialUnit (R : Type u) [CommRing R] (e : Fin 6 → ℤ) : (LaurentRing R)ˣ where
  val := AddMonoidAlgebra.single e 1
  inv := AddMonoidAlgebra.single (-e) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl

/-- A homogeneous Laurent piece regarded as an element of the full Laurent ring. -/
def laurentPieceMap (d : ℤ) : LaurentPiece R d →ₗ[R] LaurentRing R :=
  (AddMonoidAlgebra.mapDomainLinearMap R R (Subtype.val : LaurentExponent d → Fin 6 → ℤ)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap

@[simp] theorem laurentPieceMap_coeff (d : ℤ) (f : LaurentPiece R d) (e : LaurentExponent d) :
    (laurentPieceMap d f).coeff e.1 = f e :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective f e

theorem laurentPieceMap_injective (d : ℤ) : Function.Injective (laurentPieceMap (R := R) d) := by
  intro f g h
  ext e
  exact (laurentPieceMap_coeff d f e).symm.trans
    ((congrArg (fun L : LaurentRing R ↦ L.coeff e.1) h).trans (laurentPieceMap_coeff d g e))

theorem laurentPieceMap_coeff_ne_degree (d : ℤ) (f : LaurentPiece R d) (e : Fin 6 → ℤ)
    (he : ∑ k, e k ≠ d) : (laurentPieceMap d f).coeff e = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨t, rfl⟩
  exact he t.2

/-- Extract one homogeneous component from a Laurent polynomial. -/
def laurentComponent (d : ℤ) (f : LaurentRing R) : LaurentPiece R d :=
  f.coeff.comapDomain Subtype.val Subtype.val_injective.injOn

@[simp] theorem laurentComponent_apply (d : ℤ) (f : LaurentRing R) (e : LaurentExponent d) :
    laurentComponent d f e = f.coeff e.1 := rfl

theorem laurentComponent_piece (d : ℤ) (f : LaurentPiece R d) :
    laurentComponent d (laurentPieceMap d f) = f := by
  ext e
  exact laurentPieceMap_coeff d f e

/-- Regularity outside a set of coordinates, expressed in the ambient Laurent ring. -/
def LaurentRegular (S : Finset (Fin 6)) (f : LaurentRing R) : Prop :=
  ∀ e k, k ∉ S → e k < 0 → f.coeff e = 0

theorem laurentRegular_mul (S : Finset (Fin 6)) (f g : LaurentRing R)
    (hf : LaurentRegular S f) (hg : LaurentRegular S g) : LaurentRegular S (f * g) := by
  classical
  intro e k hk he
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a k < 0
  · rw [hf a k hk ha, zero_mul]
  · have hneg : (-a + e) k < 0 := by
      change -a k + e k < 0
      omega
    rw [hg (-a + e) k hk hneg, mul_zero]

theorem laurentRegular_piece_iff (S : Finset (Fin 6)) (d : ℤ) (f : LaurentPiece R d) :
    LaurentRegular S (laurentPieceMap d f) ↔ LaurentRegularOn S f := by
  constructor
  · intro h e k hk he
    exact (laurentPieceMap_coeff d f e).symm.trans (h e.1 k hk he)
  · intro h e k hk he
    by_cases hd : ∑ j, e j = d
    · exact (laurentPieceMap_coeff d f ⟨e, hd⟩).trans (h ⟨e, hd⟩ k hk he)
    · exact laurentPieceMap_coeff_ne_degree d f e hd

def laurentNaturalExponent (e : Fin 6 → ℤ) : Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun k ↦ (e k).toNat)

@[simp] theorem laurentNaturalExponent_apply (e : Fin 6 → ℤ) (k : Fin 6) :
    laurentNaturalExponent e k = (e k).toNat := rfl

theorem polynomialLaurentExponent_natural (e : Fin 6 → ℤ) (he : ∀ k, 0 ≤ e k) :
    polynomialLaurentExponent (laurentNaturalExponent e) = e := by
  funext k
  exact Int.toNat_of_nonneg (he k)

def laurentPolynomialPart (f : LaurentRing R) : MvPolynomial (Fin 6) R :=
  ∑ e ∈ f.coeff.support, monomial (laurentNaturalExponent e) (f.coeff e)

theorem polynomialToLaurent_part (f : LaurentRing R)
    (hf : ∀ e ∈ f.coeff.support, ∀ k, 0 ≤ e k) :
    polynomialToLaurent (laurentPolynomialPart f) = f := by
  calc
    _ = ∑ e ∈ f.coeff.support,
        AddMonoidAlgebra.single (polynomialLaurentExponent (laurentNaturalExponent e)) (f.coeff e) := by
      simp only [laurentPolynomialPart, map_sum, polynomialToLaurent_monomial]
    _ = ∑ e ∈ f.coeff.support, AddMonoidAlgebra.single e (f.coeff e) :=
      Finset.sum_congr rfl (fun e he ↦ congrArg (fun v : Fin 6 → ℤ ↦
        AddMonoidAlgebra.single v (f.coeff e)) (polynomialLaurentExponent_natural e (hf e he)))
    _ = _ := AddMonoidAlgebra.sum_coeff_single f

theorem laurentRegular_empty_range (f : LaurentRing R) (hf : LaurentRegular ∅ f) :
    ∃ P : MvPolynomial (Fin 6) R, polynomialToLaurent P = f := by
  refine ⟨laurentPolynomialPart f, polynomialToLaurent_part f ?_⟩
  intro e he k
  by_contra h
  exact (Finsupp.mem_support_iff.mp he) (hf e k (by simp) (lt_of_not_ge h))

def laurentDenominatorShift (f : LaurentRing R) (k : Fin 6) : ℕ :=
  f.coeff.support.sup (fun e ↦ (-e k).toNat)

/-- Multiplying by an explicit Laurent monomial clears every negative exponent. -/
theorem laurent_denominator_clears (f : LaurentRing R) :
    LaurentRegular ∅
      ((laurentMonomialUnit R (fun k ↦ (laurentDenominatorShift f k : ℤ)) : LaurentRing R) * f) := by
  classical
  intro e k _ he
  change (AddMonoidAlgebra.single (fun j ↦ (laurentDenominatorShift f j : ℤ)) 1 * f).coeff e = 0
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  by_contra h
  have ht : (- (fun j ↦ (laurentDenominatorShift f j : ℤ)) + e) ∈ f.coeff.support :=
    Finsupp.mem_support_iff.mpr h
  have hb : (-((- (fun j ↦ (laurentDenominatorShift f j : ℤ)) + e) k)).toNat ≤
      laurentDenominatorShift f k := Finset.le_sup (f := fun t : Fin 6 → ℤ ↦ (-t k).toNat) ht
  simp only [Pi.add_apply, Pi.neg_apply] at hb
  omega

/-- Every Laurent polynomial is a polynomial after multiplication by one explicit monomial unit. -/
theorem laurent_exists_polynomial_multiple (f : LaurentRing R) :
    ∃ u : (LaurentRing R)ˣ, ∃ P : MvPolynomial (Fin 6) R,
      (u : LaurentRing R) * f = polynomialToLaurent P := by
  obtain ⟨P, hP⟩ := laurentRegular_empty_range _ (laurent_denominator_clears f)
  exact ⟨_, P, hP.symm⟩

/-- The smooth equation remains a non-zero-divisor in the ambient Laurent ring. -/
theorem smoothEquation_laurent_mul_eq_zero (F : MvPolynomial (Fin 6) R)
    (hs : SmoothWitness F) (g : LaurentRing R) (h : polynomialToLaurent F * g = 0) : g = 0 := by
  obtain ⟨u, P, hP⟩ := laurent_exists_polynomial_multiple g
  have hz : polynomialToLaurent (F * P) = 0 := by
    calc
      _ = polynomialToLaurent F * polynomialToLaurent P := map_mul _ _ _
      _ = polynomialToLaurent F * ((u : LaurentRing R) * g) :=
        congrArg (fun x : LaurentRing R ↦ polynomialToLaurent F * x) hP.symm
      _ = (u : LaurentRing R) * (polynomialToLaurent F * g) := by ring
      _ = 0 := by rw [h, mul_zero]
  have hp : P = 0 := smoothEquation_mul_eq_zero F P hs
    (polynomialToLaurent_injective (hz.trans (map_zero polynomialToLaurent).symm))
  apply u.isUnit.mul_right_inj.mp
  simpa only [hp, map_zero, mul_zero] using hP

theorem laurentRegular_single (S : Finset (Fin 6)) (e : Fin 6 → ℤ) (r : R)
    (he : ∀ k, k ∉ S → 0 ≤ e k) :
    LaurentRegular S (AddMonoidAlgebra.single e r) := by
  intro v k hk hv
  apply Finsupp.single_eq_of_ne
  intro h
  exact (not_lt_of_ge (he k hk)) (h ▸ hv)

/-- Laurent polynomials regular on the coordinate open indexed by S. -/
def regularLaurentRing (R : Type u) [CommRing R] (S : Finset (Fin 6)) :
    Subalgebra R (LaurentRing R) where
  carrier := {f | LaurentRegular S f}
  zero_mem' := by intro e k _ _; simp
  one_mem' := laurentRegular_single S 0 1 (by intros; exact le_rfl)
  add_mem' := by
    intro f g hf hg e k hk he
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf e k hk he, hg e k hk he, add_zero]
  mul_mem' := by intro f g hf hg; exact laurentRegular_mul S f g hf hg
  algebraMap_mem' r := laurentRegular_single S 0 r (by intros; exact le_rfl)

theorem polynomialToLaurent_regular (S : Finset (Fin 6)) (P : MvPolynomial (Fin 6) R) :
    LaurentRegular S (polynomialToLaurent P) := by
  intro e k _ he
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨t, rfl⟩
  exact (not_lt_of_ge (Int.natCast_nonneg (t k))) he

def polynomialToRegularLaurent (S : Finset (Fin 6)) :
    MvPolynomial (Fin 6) R →ₐ[R] regularLaurentRing R S :=
  polynomialToLaurent.codRestrict _ (fun P ↦ by
    change LaurentRegular S (polynomialToLaurent P)
    exact polynomialToLaurent_regular S P)

def regularLaurentMonomialUnit (R : Type u) [CommRing R] (S : Finset (Fin 6))
    (e : Fin 6 → ℤ) (he : ∀ k, k ∉ S → e k = 0) : (regularLaurentRing R S)ˣ where
  val := ⟨(laurentMonomialUnit R e : LaurentRing R),
    by
      change LaurentRegular S (AddMonoidAlgebra.single e (1 : R))
      exact laurentRegular_single S e 1 (fun k hk ↦ (he k hk).symm.le)⟩
  inv := ⟨(↑(laurentMonomialUnit R e)⁻¹ : LaurentRing R),
    by
      change LaurentRegular S (AddMonoidAlgebra.single (-e) (1 : R))
      apply laurentRegular_single
      intro k hk
      change 0 ≤ -e k
      rw [he k hk, neg_zero]⟩
  val_inv := Subtype.ext (laurentMonomialUnit R e).val_inv
  inv_val := Subtype.ext (laurentMonomialUnit R e).inv_val

def regularLaurentCoordinateUnit (R : Type u) [CommRing R] (S : Finset (Fin 6))
    (a : Fin 6) (ha : a ∈ S) : (regularLaurentRing R S)ˣ :=
  regularLaurentMonomialUnit R S (Pi.single a 1) (by
    intro k hk
    apply Pi.single_eq_of_ne
    intro h
    exact hk (h ▸ ha))

@[simp] theorem polynomialLaurentExponent_single (a : Fin 6) (n : ℕ) :
    polynomialLaurentExponent (Finsupp.single a n) = Pi.single a (n : ℤ) := by
  funext k
  simp [polynomialLaurentExponent, Finsupp.single_apply, Pi.single_apply, eq_comm]

@[simp] theorem polynomialToLaurent_X (a : Fin 6) :
    polynomialToLaurent (X a : MvPolynomial (Fin 6) R) = AddMonoidAlgebra.single (Pi.single a 1) 1 := by
  change polynomialToLaurent (monomial (Finsupp.single a 1) 1) = _
  rw [polynomialToLaurent_monomial, polynomialLaurentExponent_single]
  rfl

theorem polynomialToRegularLaurent_X_unit (S : Finset (Fin 6)) (a : Fin 6) (ha : a ∈ S) :
    polynomialToRegularLaurent S (X a : MvPolynomial (Fin 6) R) =
      (regularLaurentCoordinateUnit R S a ha : regularLaurentRing R S) := by
  apply Subtype.ext
  change polynomialToLaurent (X a : MvPolynomial (Fin 6) R) =
    AddMonoidAlgebra.single (Pi.single a 1) 1
  exact polynomialToLaurent_X a

/-! ## Homogeneous Laurent hypersurface H0 correction -/

/-- A Laurent polynomial supported in one total homogeneous degree. -/
def LaurentHomogeneous (d : ℤ) (f : LaurentRing R) : Prop :=
  ∀ e, (∑ k, e k) ≠ d → f.coeff e = 0

theorem laurentHomogeneous_piece (d : ℤ) (f : LaurentPiece R d) :
    LaurentHomogeneous d (laurentPieceMap d f) :=
  laurentPieceMap_coeff_ne_degree d f

theorem laurentPiece_component (d : ℤ) (f : LaurentRing R) (hf : LaurentHomogeneous d f) :
    laurentPieceMap d (laurentComponent d f) = f := by
  apply AddMonoidAlgebra.coeff_injective
  ext e
  by_cases hd : ∑ k, e k = d
  · exact laurentPieceMap_coeff d (laurentComponent d f) ⟨e, hd⟩
  · exact (laurentPieceMap_coeff_ne_degree d _ e hd).trans (hf e hd).symm

theorem laurentHomogeneous_mul {d e : ℤ} (f g : LaurentRing R)
    (hf : LaurentHomogeneous d f) (hg : LaurentHomogeneous e g) :
    LaurentHomogeneous (d + e) (f * g) := by
  classical
  intro v hv
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : ∑ k, t k = d
  · have hw : (∑ k, (-t + v) k) ≠ e := by
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      omega
    rw [hg _ hw, mul_zero]
  · rw [hf t ht, zero_mul]

theorem laurentHomogeneous_sub {d : ℤ} (f g : LaurentRing R)
    (hf : LaurentHomogeneous d f) (hg : LaurentHomogeneous d g) :
    LaurentHomogeneous d (f - g) := by
  intro e he
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hf e he, hg e he, sub_self]

theorem laurentComponent_regular (S : Finset (Fin 6)) (d : ℤ) (f : LaurentRing R)
    (hf : LaurentRegular S f) : LaurentRegularOn S (laurentComponent d f) :=
  fun e k hk he ↦ hf e.1 k hk he

/-- Multiplication by a homogeneous equation only sees the corresponding degree of its second factor. -/
theorem laurentComponent_mul_right (d e : ℤ) (f g : LaurentRing R)
    (hf : LaurentHomogeneous d f) :
    laurentComponent (d + e) (f * g) =
      laurentComponent (d + e) (f * laurentPieceMap e (laurentComponent e g)) := by
  classical
  ext v
  change (f * g).coeff v.1 = (f * laurentPieceMap e (laurentComponent e g)).coeff v.1
  rw [AddMonoidAlgebra.coeff_mul_apply_left, AddMonoidAlgebra.coeff_mul_apply_left]
  apply Finset.sum_congr rfl
  intro t ht
  have htd : ∑ k, t k = d := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp ht) (hf t h)
  have hwd : ∑ k, (-t + v.1) k = e := by
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [htd, v.2]
    omega
  exact congrArg (fun c : R ↦ f.coeff t * c)
    (laurentPieceMap_coeff e (laurentComponent e g) ⟨-t + v.1, hwd⟩).symm

theorem polynomialToLaurent_homogeneous (P : MvPolynomial (Fin 6) R) {n : ℕ}
    (hP : P.IsHomogeneous n) : LaurentHomogeneous n (polynomialToLaurent P) := by
  intro e he
  apply Finsupp.mapDomain_of_notMem_image_support
  rintro ⟨t, ht, rfl⟩
  apply he
  have hd : t.degree = n := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp ht) (hP.coeff_eq_zero h)
  rw [Finsupp.degree_eq_sum] at hd
  change (∑ k : Fin 6, (t k : ℤ)) = (n : ℤ)
  exact_mod_cast hd

@[simp] theorem laurentPieceMap_single (d : ℤ) (e : LaurentExponent d) (r : R) :
    laurentPieceMap d (Finsupp.single e r) = AddMonoidAlgebra.single e.1 r :=
  AddMonoidAlgebra.mapDomain_single

theorem laurentRegular_sub (S : Finset (Fin 6)) (f g : LaurentRing R)
    (hf : LaurentRegular S f) (hg : LaurentRegular S g) : LaurentRegular S (f - g) := by
  intro e k hk he
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hf e k hk he, hg e k hk he, sub_self]

private theorem corrected_overlap {M : Type*} [AddCommGroup M]
    (a b da db : M) (h : b - a = db - da) : a - da = b - db := by
  have hz : b - a - (db - da) = 0 := sub_eq_zero.mpr h
  calc
    _ = (a - da) + (b - a - (db - da)) := by rw [hz, add_zero]
    _ = _ := by abel

/-- The Laurent H1 calculation descends compatible degree-zero lifts modulo the actual equation. -/
theorem hypersurfaceLaurent_H0_exists (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (L : Fin 6 → LaurentPiece R 0)
    (hL : ∀ a, LaurentRegularOn {a} (L a))
    (hmatch : ∀ a b, ∃ c : LaurentPiece R (-6),
      LaurentRegularOn {a, b} c ∧
        laurentPieceMap 0 (L b) - laurentPieceMap 0 (L a) =
          polynomialToLaurent F * laurentPieceMap (-6) c) :
    ∃ c : R, ∃ d : Fin 6 → LaurentPiece R (-6),
      (∀ a, LaurentRegularOn {a} (d a)) ∧
        ∀ a, laurentPieceMap 0 (L a) =
          AddMonoidAlgebra.single 0 c + polynomialToLaurent F * laurentPieceMap (-6) (d a) := by
  choose c hc hdiff using hmatch
  have hcycle : ∀ a b k, c a b + c b k = c a k := by
    intro a b k
    apply laurentPieceMap_injective (-6)
    apply sub_eq_zero.mp
    apply smoothEquation_laurent_mul_eq_zero F hs
    rw [map_add, mul_sub, mul_add, ← hdiff a b, ← hdiff b k, ← hdiff a k]
    abel
  obtain ⟨d, hd, hprim⟩ := projective_H1_vanish c hc hcycle
  let A : Fin 6 → LaurentRing R := fun a ↦ laurentPieceMap 0 (L a) -
    polynomialToLaurent F * laurentPieceMap (-6) (d a)
  have hAdegree (a : Fin 6) : LaurentHomogeneous 0 (A a) := by
    apply laurentHomogeneous_sub
    · exact laurentHomogeneous_piece 0 (L a)
    · simpa only [Nat.cast_ofNat, show (6 : ℤ) + (-6) = 0 from rfl] using
        laurentHomogeneous_mul (polynomialToLaurent F) (laurentPieceMap (-6) (d a))
          (polynomialToLaurent_homogeneous F hF) (laurentHomogeneous_piece (-6) (d a))
  have hAregular (a : Fin 6) : LaurentRegular {a} (A a) :=
    laurentRegular_sub _ _ _ ((laurentRegular_piece_iff _ _ _).mpr (hL a))
      (laurentRegular_mul _ _ _ (polynomialToLaurent_regular _ F)
        ((laurentRegular_piece_iff _ _ _).mpr (hd a)))
  have hAmatch (a b : Fin 6) : A a = A b := by
    apply corrected_overlap
    have h := hdiff a b
    rw [hprim a b, map_sub, mul_sub] at h
    exact h
  let A0 : Fin 6 → LaurentPiece R 0 := fun a ↦ laurentComponent 0 (A a)
  obtain ⟨r, hr, _⟩ := projective_H0_constants A0
    (fun a ↦ laurentComponent_regular {a} 0 (A a) (hAregular a))
    (fun a b ↦ congrArg (laurentComponent 0) (hAmatch a b))
  refine ⟨r, d, hd, ?_⟩
  intro a
  have hAr : A a = AddMonoidAlgebra.single 0 r := by
    calc
      _ = laurentPieceMap 0 (A0 a) := (laurentPiece_component 0 (A a) (hAdegree a)).symm
      _ = laurentPieceMap 0 (Finsupp.single zeroLaurentExponent r) :=
        congrArg (laurentPieceMap 0) (hr a)
      _ = _ := laurentPieceMap_single _ _ _
  exact sub_eq_iff_eq_add.mp hAr

/-- A constant divisible by the equation in every regular coordinate chart is zero. -/
theorem hypersurfaceLaurent_constant_unique (F : MvPolynomial (Fin 6) R)
    (hs : SmoothWitness F) (r : R) (d : Fin 6 → LaurentPiece R (-6))
    (hd : ∀ a, LaurentRegularOn {a} (d a))
    (hr : ∀ a, AddMonoidAlgebra.single 0 r =
      polynomialToLaurent F * laurentPieceMap (-6) (d a)) : r = 0 := by
  have hmatch (a b : Fin 6) : d a = d b := by
    apply laurentPieceMap_injective (-6)
    apply sub_eq_zero.mp
    apply smoothEquation_laurent_mul_eq_zero F hs
    rw [mul_sub, ← hr a, ← hr b, sub_self]
  have hz := projective_H0_negative (show (-6 : ℤ) < 0 by decide) d hd hmatch
  have hzero : (AddMonoidAlgebra.single 0 r : LaurentRing R) = 0 :=
    (hr 0).trans (by rw [hz 0, map_zero, mul_zero])
  have h := congrArg (fun f : LaurentRing R ↦ f.coeff 0) hzero
  simpa using h

/-! ## Homogeneous point evaluation and actual overlap compatibility -/

/-- Evaluate an affine hypersurface chart at a homogeneous point with an invertible normalized coordinate. -/
def chartPointMap (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    {B : Type u} [CommRing B] [Algebra R B] (z : Fin 6 → B) (hz : aeval z F = 0)
    (a : Fin 6) (v : Bˣ) (hv : z a = v) : chartRing F a →ₐ[R] B :=
  Ideal.Quotient.liftₐ _ (normalizedEval a z v)
    (fun _ hx ↦ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (show dehomog a F ∈ RingHom.ker (normalizedEval a z v).toRingHom from by
        change normalizedEval a z v (dehomog a F) = 0
        rw [normalizedEval_dehomog a z v hv F hF, hz, mul_zero])) :
      Ideal.span {dehomog a F} ≤ RingHom.ker (normalizedEval a z v).toRingHom) hx)

theorem chartPointMap_apply (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    {B : Type u} [CommRing B] [Algebra R B] (z : Fin 6 → B) (hz : aeval z F = 0)
    (a : Fin 6) (v : Bˣ) (hv : z a = v) (Q : MvPolynomial (AffineCoord a) R) :
    chartPointMap F hF z hz a v hv (chartMap F a Q) = normalizedEval a z v Q := rfl

theorem chartPointMap_coord (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    {B : Type u} [CommRing B] [Algebra R B] (z : Fin 6 → B) (hz : aeval z F = 0)
    (a : Fin 6) (v : Bˣ) (hv : z a = v) (k : Fin 6) :
    chartPointMap F hF z hz a v hv (chartCoord F a k) = (↑v⁻¹ : B) * z k := by
  rw [chartCoord, chartPointMap_apply, normalizedEval_dehomog a z v hv _ (isHomogeneous_X R k)]
  simp only [pow_one, aeval_X]

theorem chartPointMap_partial (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    {B : Type u} [CommRing B] [Algebra R B] (z : Fin 6 → B) (hz : aeval z F = 0)
    (a : Fin 6) (v : Bˣ) (hv : z a = v) (i : Fin 6) :
    chartPointMap F hF z hz a v hv (dehomogPart a i F) =
      (↑v⁻¹ : B) ^ 5 * aeval z (pderiv i F) := by
  rw [dehomogPart, chartPointMap_apply, normalizedEval_dehomog a z v hv _ hF.pderiv]

theorem etalePoint_partial_unit (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    {B : Type u} [CommRing B] [Algebra R B] (z : Fin 6 → B) (hz : aeval z F = 0)
    (ia : ChartIdx) (v : Bˣ) (hv : z ia.1.2 = v) (hi : IsUnit (aeval z (pderiv ia.1.1 F))) :
    IsUnit (chartPointMap F hF z hz ia.1.2 v hv (dehomogPart ia.1.2 ia.1.1 F)) := by
  rw [chartPointMap_partial]
  exact (v⁻¹.isUnit.pow 5).mul hi

/-- Evaluation on a Jacobian chart, with its inverted derivative sent to a unit. -/
def etalePointMap (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    {B : Type u} [CommRing B] [Algebra R B] (z : Fin 6 → B) (hz : aeval z F = 0)
    (ia : ChartIdx) (v : Bˣ) (hv : z ia.1.2 = v) (hi : IsUnit (aeval z (pderiv ia.1.1 F))) :
    etaleChartRing F ia →ₐ[R] B :=
  IsLocalization.Away.liftAlgHom (dehomogPart ia.1.2 ia.1.1 F)
    (f := chartPointMap F hF z hz ia.1.2 v hv) (etalePoint_partial_unit F hF z hz ia v hv hi)

theorem etalePointMap_base (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    {B : Type u} [CommRing B] [Algebra R B] (z : Fin 6 → B) (hz : aeval z F = 0)
    (ia : ChartIdx) (v : Bˣ) (hv : z ia.1.2 = v) (hi : IsUnit (aeval z (pderiv ia.1.1 F)))
    (x : chartRing F ia.1.2) :
    etalePointMap F hF z hz ia v hv hi (algebraMap _ _ x) =
      chartPointMap F hF z hz ia.1.2 v hv x :=
  IsLocalization.Away.lift_eq _ (etalePoint_partial_unit F hF z hz ia v hv hi) x

theorem etalePointMap_coord (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    {B : Type u} [CommRing B] [Algebra R B] (z : Fin 6 → B) (hz : aeval z F = 0)
    (ia : ChartIdx) (v : Bˣ) (hv : z ia.1.2 = v) (hi : IsUnit (aeval z (pderiv ia.1.1 F)))
    (k : Fin 6) :
    etalePointMap F hF z hz ia v hv hi (etaleCoord F ia k) = (↑v⁻¹ : B) * z k :=
  (etalePointMap_base F hF z hz ia v hv hi _).trans
    (chartPointMap_coord F hF z hz ia.1.2 v hv k)

/-- A homogeneous point lying on two selected Jacobian charts. -/
structure PairPoint (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (B : Type u) [CommRing B] [Algebra R B] where
  coord : Fin 6 → B
  equation : aeval coord F = 0
  leftUnit : Bˣ
  rightUnit : Bˣ
  left_spec : coord ia.1.2 = leftUnit
  right_spec : coord jb.1.2 = rightUnit
  left_partial : IsUnit (aeval coord (pderiv ia.1.1 F))
  right_partial : IsUnit (aeval coord (pderiv jb.1.1 F))

namespace PairPoint

variable {F : MvPolynomial (Fin 6) R} {ia jb : ChartIdx}
  {B : Type u} [CommRing B] [Algebra R B]

def leftChart (p : PairPoint F ia jb B) (hF : F.IsHomogeneous 6) :
    chartRing F ia.1.2 →ₐ[R] B :=
  chartPointMap F hF p.coord p.equation ia.1.2 p.leftUnit p.left_spec

def leftEtale (p : PairPoint F ia jb B) (hF : F.IsHomogeneous 6) :
    etaleChartRing F ia →ₐ[R] B :=
  etalePointMap F hF p.coord p.equation ia p.leftUnit p.left_spec p.left_partial

def rightEtale (p : PairPoint F ia jb B) (hF : F.IsHomogeneous 6) :
    etaleChartRing F jb →ₐ[R] B :=
  etalePointMap F hF p.coord p.equation jb p.rightUnit p.right_spec p.right_partial

theorem denominator_unit (p : PairPoint F ia jb B) (hF : F.IsHomogeneous 6) :
    IsUnit (p.leftChart hF (overlapDenominator F ia jb)) := by
  change IsUnit (chartPointMap F hF p.coord p.equation ia.1.2 p.leftUnit p.left_spec
    (dehomogPart ia.1.2 ia.1.1 F *
      (chartCoord F ia.1.2 jb.1.2 * dehomogPart ia.1.2 jb.1.1 F)))
  rw [map_mul, map_mul, chartPointMap_partial, chartPointMap_partial, chartPointMap_coord]
  exact (((p.leftUnit⁻¹).isUnit.pow 5).mul p.left_partial).mul
    (((p.leftUnit⁻¹).isUnit.mul (p.right_spec.symm ▸ p.rightUnit.isUnit)).mul
      (((p.leftUnit⁻¹).isUnit.pow 5).mul p.right_partial))

/-- Evaluation of the actual overlap ring at a homogeneous pair point. -/
def overlapMap (p : PairPoint F ia jb B) (hF : F.IsHomogeneous 6) :
    overlapRing F ia jb →ₐ[R] B :=
  IsLocalization.Away.liftAlgHom (overlapDenominator F ia jb)
    (f := p.leftChart hF) (p.denominator_unit hF)

theorem overlapMap_base (p : PairPoint F ia jb B) (hF : F.IsHomogeneous 6)
    (x : chartRing F ia.1.2) :
    p.overlapMap hF (overlapBase F ia jb x) = p.leftChart hF x :=
  IsLocalization.Away.lift_eq _ (p.denominator_unit hF) x

theorem overlapMap_coord (p : PairPoint F ia jb B) (hF : F.IsHomogeneous 6) (k : Fin 6) :
    p.overlapMap hF (overlapCoord F ia jb k) = (↑p.leftUnit⁻¹ : B) * p.coord k :=
  (p.overlapMap_base hF _).trans
    (chartPointMap_coord F hF p.coord p.equation ia.1.2 p.leftUnit p.left_spec k)

theorem scale_unit (p : PairPoint F ia jb B) (hF : F.IsHomogeneous 6) :
    Units.map (p.overlapMap hF).toMonoidHom (overlapScale F ia jb) =
      p.leftUnit⁻¹ * p.rightUnit := by
  apply Units.ext
  have he : (overlapScale F ia jb : overlapRing F ia jb) = overlapCoord F ia jb jb.1.2 :=
    (overlap_units F ia jb).2.1.unit_spec
  calc
    _ = p.overlapMap hF (overlapCoord F ia jb jb.1.2) :=
      congrArg (p.overlapMap hF) he
    _ = (↑p.leftUnit⁻¹ : B) * p.coord jb.1.2 := p.overlapMap_coord hF jb.1.2
    _ = _ := congrArg (fun x : B ↦ (↑p.leftUnit⁻¹ : B) * x) p.right_spec

theorem inverseScale (p : PairPoint F ia jb B) (hF : F.IsHomogeneous 6) :
    p.overlapMap hF (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) =
      (↑p.rightUnit⁻¹ : B) * (p.leftUnit : B) := by
  have h := (map_inv (Units.map (p.overlapMap hF).toMonoidHom) (overlapScale F ia jb)).trans
    (congrArg Inv.inv (p.scale_unit hF))
  have h' : Units.map (p.overlapMap hF).toMonoidHom (overlapScale F ia jb)⁻¹ =
      p.rightUnit⁻¹ * p.leftUnit := by
    simpa only [mul_inv_rev, inv_inv] using h
  exact congrArg (fun u : Bˣ ↦ (u : B)) h'

theorem resLeft_square (p : PairPoint F ia jb B) (hF : F.IsHomogeneous 6) :
    (p.overlapMap hF).comp (resLeft F ia jb) = p.leftEtale hF := by
  apply etaleCoord_hom_ext
  intro k
  exact (congrArg (p.overlapMap hF) (resLeft_coord F ia jb k)).trans
    ((p.overlapMap_coord hF k).trans
      (etalePointMap_coord F hF p.coord p.equation ia p.leftUnit p.left_spec p.left_partial k).symm)

private theorem cancel_point_scale {A : Type*} [CommRing A] (u v : Aˣ) (z : A) :
    ((↑v⁻¹ : A) * (u : A)) * ((↑u⁻¹ : A) * z) = (↑v⁻¹ : A) * z := by
  calc
    _ = (↑v⁻¹ : A) * (((u : A) * (↑u⁻¹ : A)) * z) := by ring
    _ = _ := by simp

theorem resRight_square (p : PairPoint F ia jb B) (hF : F.IsHomogeneous 6) :
    (p.overlapMap hF).comp (resRight F hF ia jb) = p.rightEtale hF := by
  apply etaleCoord_hom_ext
  intro k
  calc
    _ = p.overlapMap hF
        ((↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) * overlapCoord F ia jb k) :=
      congrArg (p.overlapMap hF) (resRight_coord F hF ia jb k)
    _ = p.overlapMap hF (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) *
        p.overlapMap hF (overlapCoord F ia jb k) := map_mul _ _ _
    _ = ((↑p.rightUnit⁻¹ : B) * (p.leftUnit : B)) *
        ((↑p.leftUnit⁻¹ : B) * p.coord k) :=
      congrArg₂ (fun a b : B ↦ a * b) (p.inverseScale hF) (p.overlapMap_coord hF k)
    _ = (↑p.rightUnit⁻¹ : B) * p.coord k := cancel_point_scale _ _ _
    _ = _ := (etalePointMap_coord F hF p.coord p.equation jb p.rightUnit p.right_spec p.right_partial k).symm

end PairPoint

/-! ## Normalized Laurent lifts and hypersurface coordinate quotients -/

theorem laurentHomogeneous_single (d : ℤ) (e : Fin 6 → ℤ) (r : R) (he : ∑ k, e k = d) :
    LaurentHomogeneous d (AddMonoidAlgebra.single e r) := by
  intro v hv
  apply Finsupp.single_eq_of_ne
  intro h
  exact hv (h ▸ he)

theorem laurentHomogeneous_add {d : ℤ} (f g : LaurentRing R)
    (hf : LaurentHomogeneous d f) (hg : LaurentHomogeneous d g) :
    LaurentHomogeneous d (f + g) := by
  intro e he
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf e he, hg e he, add_zero]

/-- The degree-zero Laurent lift of a polynomial on x_a = 1. -/
def affineLaurentLift (a : Fin 6) :
    MvPolynomial (AffineCoord a) R →ₐ[R] LaurentRing R :=
  normalizedEval a (fun k ↦ polynomialToLaurent (X k))
    (laurentMonomialUnit R (Pi.single a 1))

theorem affineLaurentLift_X (a : Fin 6) (k : AffineCoord a) :
    affineLaurentLift (R := R) a (X k) =
      AddMonoidAlgebra.single (-Pi.single a 1 + Pi.single k.1 1) 1 := by
  rw [affineLaurentLift, normalizedEval, aeval_X]
  change AddMonoidAlgebra.single (-Pi.single a 1) 1 * polynomialToLaurent (X k.1) = _
  rw [polynomialToLaurent_X, AddMonoidAlgebra.single_mul_single, mul_one]

theorem affineLaurentLift_homogeneous (a : Fin 6) (P : MvPolynomial (AffineCoord a) R) :
    LaurentHomogeneous 0 (affineLaurentLift a P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
      change LaurentHomogeneous 0 (affineLaurentLift a (algebraMap R _ r))
      rw [AlgHom.commutes]
      apply laurentHomogeneous_single
      simp
  | add P Q hP hQ =>
      rw [map_add]
      exact laurentHomogeneous_add _ _ hP hQ
  | mul_X P k hP =>
      rw [map_mul, affineLaurentLift_X]
      have hX : LaurentHomogeneous 0
          (AddMonoidAlgebra.single (-Pi.single a 1 + Pi.single k.1 1) (1 : R)) := by
        apply laurentHomogeneous_single
        simp [Pi.single_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      simpa only [add_zero] using laurentHomogeneous_mul _ _ hP hX

/-- The same normalized affine lift, retaining regularity on the chosen coordinate open. -/
def affineRegularLaurentMap (S : Finset (Fin 6)) (a : Fin 6) (ha : a ∈ S) :
    MvPolynomial (AffineCoord a) R →ₐ[R] regularLaurentRing R S :=
  normalizedEval a (fun k ↦ polynomialToRegularLaurent S (X k))
    (regularLaurentCoordinateUnit R S a ha)

theorem affineRegularLaurentMap_X (S : Finset (Fin 6)) (a : Fin 6) (ha : a ∈ S)
    (k : AffineCoord a) :
    (affineRegularLaurentMap (R := R) S a ha (X k) : LaurentRing R) =
      AddMonoidAlgebra.single (-Pi.single a 1 + Pi.single k.1 1) 1 := by
  rw [affineRegularLaurentMap, normalizedEval, aeval_X]
  change AddMonoidAlgebra.single (-Pi.single a 1) 1 * polynomialToLaurent (X k.1) = _
  rw [polynomialToLaurent_X, AddMonoidAlgebra.single_mul_single, mul_one]

theorem affineRegularLaurentMap_val (S : Finset (Fin 6)) (a : Fin 6) (ha : a ∈ S)
    (P : MvPolynomial (AffineCoord a) R) :
    (affineRegularLaurentMap S a ha P : LaurentRing R) = affineLaurentLift a P := by
  have h : (regularLaurentRing R S).val.comp (affineRegularLaurentMap S a ha) =
      affineLaurentLift (R := R) a := by
    apply MvPolynomial.algHom_ext
    intro k
    exact (affineRegularLaurentMap_X (R := R) S a ha k).trans (affineLaurentLift_X (R := R) a k).symm
  exact congrArg (fun f : MvPolynomial (AffineCoord a) R →ₐ[R] LaurentRing R ↦ f P) h

theorem affineLaurentLift_regular (a : Fin 6) (P : MvPolynomial (AffineCoord a) R) :
    LaurentRegular {a} (affineLaurentLift a P) := by
  have h := (affineRegularLaurentMap {a} a (Finset.mem_singleton_self a) P).2
  exact (affineRegularLaurentMap_val {a} a (Finset.mem_singleton_self a) P) ▸ h

theorem affineLaurentLift_dehomog (a : Fin 6) (P : MvPolynomial (Fin 6) R)
    {d : ℕ} (hP : P.IsHomogeneous d) :
    affineLaurentLift a (dehomog a P) =
      (↑(laurentMonomialUnit R (Pi.single a 1))⁻¹ : LaurentRing R) ^ d * polynomialToLaurent P := by
  have he : aeval (fun k : Fin 6 ↦ polynomialToLaurent (X k : MvPolynomial (Fin 6) R)) =
      polynomialToLaurent := by
    ext k
    simp
  rw [affineLaurentLift, normalizedEval_dehomog _ _ _
    (polynomialToLaurent_X a) _ hP, he]

/-- Normalized coordinate evaluation commutes with every coefficient-algebra map. -/
theorem normalizedEval_natural {B C : Type u} [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (f : B →ₐ[R] C) (a : Fin 6) (z : Fin 6 → B) (v : Bˣ) :
    f.comp (normalizedEval a z v) =
      normalizedEval a (fun k ↦ f (z k)) (Units.map f.toMonoidHom v) := by
  ext k
  simp only [AlgHom.comp_apply, normalizedEval, aeval_X, map_mul]
  rfl

/-- The hypersurface equation inside the coordinate-open Laurent ring. -/
abbrev laurentHypersurfaceRing (F : MvPolynomial (Fin 6) R) (S : Finset (Fin 6)) :=
  regularLaurentRing R S ⧸ Ideal.span {polynomialToRegularLaurent S F}

def laurentHypersurfaceMap (F : MvPolynomial (Fin 6) R) (S : Finset (Fin 6)) :
    regularLaurentRing R S →ₐ[R] laurentHypersurfaceRing F S :=
  Ideal.Quotient.mkₐ R _

def laurentHypersurfaceCoord (F : MvPolynomial (Fin 6) R) (S : Finset (Fin 6)) (k : Fin 6) :
    laurentHypersurfaceRing F S :=
  laurentHypersurfaceMap F S (polynomialToRegularLaurent S (X k))

theorem laurentHypersurface_equation (F : MvPolynomial (Fin 6) R) (S : Finset (Fin 6)) :
    aeval (laurentHypersurfaceCoord F S) F = 0 := by
  have h : aeval (laurentHypersurfaceCoord F S) =
      (laurentHypersurfaceMap F S).comp (polynomialToRegularLaurent S) := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [aeval_X]
    rfl
  rw [show aeval (laurentHypersurfaceCoord F S) F =
    laurentHypersurfaceMap F S (polynomialToRegularLaurent S F) from
      congrArg (fun f : MvPolynomial (Fin 6) R →ₐ[R] laurentHypersurfaceRing F S ↦ f F) h]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

def laurentHypersurfaceCoordinateUnit (F : MvPolynomial (Fin 6) R) (S : Finset (Fin 6))
    (a : Fin 6) (ha : a ∈ S) : (laurentHypersurfaceRing F S)ˣ :=
  Units.map (laurentHypersurfaceMap F S).toMonoidHom (regularLaurentCoordinateUnit R S a ha)

theorem laurentHypersurfaceCoord_unit (F : MvPolynomial (Fin 6) R) (S : Finset (Fin 6))
    (a : Fin 6) (ha : a ∈ S) :
    laurentHypersurfaceCoord F S a =
      (laurentHypersurfaceCoordinateUnit F S a ha : laurentHypersurfaceRing F S) :=
  congrArg (laurentHypersurfaceMap F S) (polynomialToRegularLaurent_X_unit S a ha)

theorem affineRegularLaurentMap_dehomog (S : Finset (Fin 6)) (a : Fin 6) (ha : a ∈ S)
    (P : MvPolynomial (Fin 6) R) {d : ℕ} (hP : P.IsHomogeneous d) :
    affineRegularLaurentMap S a ha (dehomog a P) =
      (↑(regularLaurentCoordinateUnit R S a ha)⁻¹ : regularLaurentRing R S) ^ d *
        polynomialToRegularLaurent S P := by
  have he : aeval (fun k : Fin 6 ↦ polynomialToRegularLaurent S (X k : MvPolynomial (Fin 6) R)) =
      polynomialToRegularLaurent S := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [aeval_X]
  rw [affineRegularLaurentMap, normalizedEval_dehomog _ _ _
    (polynomialToRegularLaurent_X_unit S a ha) _ hP, he]

theorem affineLaurentHypersurface_equation (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (S : Finset (Fin 6)) (a : Fin 6) (ha : a ∈ S) :
    ((laurentHypersurfaceMap F S).comp (affineRegularLaurentMap S a ha)) (dehomog a F) = 0 := by
  have hz : laurentHypersurfaceMap F S (polynomialToRegularLaurent S F) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change laurentHypersurfaceMap F S (affineRegularLaurentMap S a ha (dehomog a F)) = 0
  rw [affineRegularLaurentMap_dehomog S a ha F hF, map_mul, hz, mul_zero]

/-- The ordinary affine hypersurface chart maps to its homogeneous Laurent coordinate open. -/
def laurentChartMap (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (S : Finset (Fin 6)) (a : Fin 6) (ha : a ∈ S) :
    chartRing F a →ₐ[R] laurentHypersurfaceRing F S :=
  Ideal.Quotient.liftₐ _ ((laurentHypersurfaceMap F S).comp (affineRegularLaurentMap S a ha))
    (fun _ hx ↦ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (show dehomog a F ∈ RingHom.ker
        ((laurentHypersurfaceMap F S).comp (affineRegularLaurentMap S a ha)).toRingHom from
          affineLaurentHypersurface_equation F hF S a ha))) hx)

theorem laurentChartMap_apply (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (S : Finset (Fin 6)) (a : Fin 6) (ha : a ∈ S) (P : MvPolynomial (AffineCoord a) R) :
    laurentChartMap F hF S a ha (chartMap F a P) =
      laurentHypersurfaceMap F S (affineRegularLaurentMap S a ha P) := rfl

theorem laurentHypersurfaceMap_kernel (F : MvPolynomial (Fin 6) R) (S : Finset (Fin 6))
    (P : regularLaurentRing R S) :
    laurentHypersurfaceMap F S P = 0 ↔
      ∃ Q : regularLaurentRing R S, P = polynomialToRegularLaurent S F * Q := by
  rw [laurentHypersurfaceMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, dvd_def]

/-! ## Dehomogenization of coordinate-open Laurent rings -/

/-- Drop coordinate `a` and convert the remaining nonnegative exponents to a polynomial exponent. -/
def affineExponent (a : Fin 6) (e : Fin 6 → ℤ) : AffineCoord a →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun k ↦ (e k.1).toNat)

@[simp] theorem affineExponent_apply (a : Fin 6) (e : Fin 6 → ℤ) (k : AffineCoord a) :
    affineExponent a e k = (e k.1).toNat := rfl

theorem affineExponent_zero (a : Fin 6) : affineExponent a 0 = 0 := by
  ext k
  simp [affineExponent]

theorem affineExponent_add (a : Fin 6) (e₁ e₂ : Fin 6 → ℤ)
    (h₁ : ∀ k, k ≠ a → 0 ≤ e₁ k) (h₂ : ∀ k, k ≠ a → 0 ≤ e₂ k) :
    affineExponent a (e₁ + e₂) = affineExponent a e₁ + affineExponent a e₂ := by
  ext k
  simpa only [affineExponent_apply, Pi.add_apply, Finsupp.add_apply] using
    Int.toNat_add (h₁ k.1 k.2) (h₂ k.1 k.2)

/-- Linear evaluation setting `Xₐ = 1` on Laurent polynomials. -/
def laurentDehomogLinear (a : Fin 6) :
    LaurentRing R →ₗ[R] MvPolynomial (AffineCoord a) R :=
  AddMonoidAlgebra.mapDomainLinearMap R R (affineExponent a)

theorem laurentDehomogLinear_single (a : Fin 6) (e : Fin 6 → ℤ) (r : R) :
    laurentDehomogLinear (R := R) a (AddMonoidAlgebra.single e r) =
      monomial (affineExponent a e) r :=
  AddMonoidAlgebra.mapDomain_single

/-- Setting `Xₐ = 1` is an algebra homomorphism on Laurent polynomials regular on `{a}`. -/
def regularLaurentDehomog (a : Fin 6) :
    regularLaurentRing R {a} →ₐ[R] MvPolynomial (AffineCoord a) R where
  toFun f := laurentDehomogLinear a f.1
  map_one' := by
    change laurentDehomogLinear a (AddMonoidAlgebra.single 0 (1 : R)) = 1
    rw [laurentDehomogLinear_single, affineExponent_zero, monomial_zero']
    exact map_one C
  map_mul' f g := by
    change laurentDehomogLinear a (f.1 * g.1) =
      laurentDehomogLinear a f.1 * laurentDehomogLinear a g.1
    have hsum (u : LaurentRing R) :
        laurentDehomogLinear a u =
          ∑ e ∈ u.coeff.support, monomial (affineExponent a e) (u.coeff e) := by
      have hu : ∑ e ∈ u.coeff.support, AddMonoidAlgebra.single e (u.coeff e) = u :=
        AddMonoidAlgebra.sum_coeff_single u
      calc
        laurentDehomogLinear a u
          = laurentDehomogLinear a
              (∑ e ∈ u.coeff.support, AddMonoidAlgebra.single e (u.coeff e)) :=
            congrArg (laurentDehomogLinear a) hu.symm
        _ = ∑ e ∈ u.coeff.support, laurentDehomogLinear a (AddMonoidAlgebra.single e (u.coeff e)) :=
            map_sum _ _ _
        _ = ∑ e ∈ u.coeff.support, monomial (affineExponent a e) (u.coeff e) :=
            Finset.sum_congr rfl (fun e _ ↦ laurentDehomogLinear_single a e (u.coeff e))
    have hf_eq : ∑ e₁ ∈ f.1.coeff.support, AddMonoidAlgebra.single e₁ (f.1.coeff e₁) = f.1 :=
      AddMonoidAlgebra.sum_coeff_single f.1
    have hg_eq : ∑ e₂ ∈ g.1.coeff.support, AddMonoidAlgebra.single e₂ (g.1.coeff e₂) = g.1 :=
      AddMonoidAlgebra.sum_coeff_single g.1
    rw [hsum f.1, hsum g.1]
    calc
      laurentDehomogLinear a (f.1 * g.1)
        = laurentDehomogLinear a
            ((∑ e₁ ∈ f.1.coeff.support, AddMonoidAlgebra.single e₁ (f.1.coeff e₁)) *
             (∑ e₂ ∈ g.1.coeff.support, AddMonoidAlgebra.single e₂ (g.1.coeff e₂))) := by
          rw [hf_eq, hg_eq]
      _ = ∑ e₁ ∈ f.1.coeff.support, ∑ e₂ ∈ g.1.coeff.support,
            laurentDehomogLinear a
              (AddMonoidAlgebra.single e₁ (f.1.coeff e₁) *
               AddMonoidAlgebra.single e₂ (g.1.coeff e₂)) := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum, map_sum]
      _ = ∑ e₁ ∈ f.1.coeff.support, ∑ e₂ ∈ g.1.coeff.support,
            monomial (affineExponent a e₁) (f.1.coeff e₁) *
              monomial (affineExponent a e₂) (g.1.coeff e₂) := by
          apply Finset.sum_congr rfl
          intro e₁ he₁
          apply Finset.sum_congr rfl
          intro e₂ he₂
          have h₁ : ∀ k, k ≠ a → 0 ≤ e₁ k := by
            intro k hk
            by_contra hlt
            exact (Finsupp.mem_support_iff.mp he₁)
              (f.2 e₁ k (by simpa [Finset.mem_singleton] using hk) (lt_of_not_ge hlt))
          have h₂ : ∀ k, k ≠ a → 0 ≤ e₂ k := by
            intro k hk
            by_contra hlt
            exact (Finsupp.mem_support_iff.mp he₂)
              (g.2 e₂ k (by simpa [Finset.mem_singleton] using hk) (lt_of_not_ge hlt))
          rw [AddMonoidAlgebra.single_mul_single, laurentDehomogLinear_single,
            affineExponent_add a e₁ e₂ h₁ h₂, monomial_mul_monomial]
      _ = (∑ e₁ ∈ f.1.coeff.support, monomial (affineExponent a e₁) (f.1.coeff e₁)) *
          (∑ e₂ ∈ g.1.coeff.support, monomial (affineExponent a e₂) (g.1.coeff e₂)) := by
          rw [Finset.sum_mul_sum]
  map_zero' := map_zero (laurentDehomogLinear a)
  map_add' f g := map_add (laurentDehomogLinear a) f.1 g.1
  commutes' r := by
    change laurentDehomogLinear a (AddMonoidAlgebra.single 0 r) = C r
    rw [laurentDehomogLinear_single, affineExponent_zero, monomial_zero']

theorem regularLaurentDehomog_apply (a : Fin 6) (f : regularLaurentRing R {a}) :
    regularLaurentDehomog a f = laurentDehomogLinear a f.1 := rfl

theorem regularLaurentDehomog_affineRegularLaurentMap (a : Fin 6)
    (P : MvPolynomial (AffineCoord a) R) :
    regularLaurentDehomog a (affineRegularLaurentMap {a} a (Finset.mem_singleton_self a) P) = P := by
  have h : (regularLaurentDehomog (R := R) a).comp
      (affineRegularLaurentMap {a} a (Finset.mem_singleton_self a)) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro k
    change laurentDehomogLinear a
      (affineRegularLaurentMap {a} a (Finset.mem_singleton_self a) (X k)).1 = X k
    rw [affineRegularLaurentMap_X, laurentDehomogLinear_single]
    have he : affineExponent a (-Pi.single a 1 + Pi.single k.1 1) = Finsupp.single k 1 := by
      ext j
      simp only [affineExponent_apply, Pi.add_apply, Pi.neg_apply, Pi.single_apply,
        Finsupp.single_apply, j.2, ↓reduceIte, neg_zero, zero_add]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hval : j.1 ≠ k.1 := fun hv ↦ hjk (Subtype.ext hv)
        simp [Ne.symm hjk, hval]
    rw [he, X]
  exact congrArg (fun φ : MvPolynomial (AffineCoord a) R →ₐ[R] MvPolynomial (AffineCoord a) R ↦ φ P) h

theorem regularLaurentDehomog_polynomialToRegularLaurent (a : Fin 6)
    (P : MvPolynomial (Fin 6) R) :
    regularLaurentDehomog a (polynomialToRegularLaurent {a} P) = dehomog a P := by
  have h : (regularLaurentDehomog (R := R) a).comp (polynomialToRegularLaurent {a}) = dehomog a := by
    apply MvPolynomial.algHom_ext
    intro k
    change laurentDehomogLinear a (polynomialToLaurent (X k : MvPolynomial (Fin 6) R)) = dehomog a (X k)
    rw [polynomialToLaurent_X, laurentDehomogLinear_single]
    by_cases hka : k = a
    · subst hka
      have he : affineExponent k (Pi.single k 1) = 0 := by
        ext j
        simp [affineExponent, Pi.single_apply, j.2]
      rw [he, monomial_zero', dehomog_X_self]
      exact map_one C
    · have he : affineExponent a (Pi.single k 1) = Finsupp.single ⟨k, hka⟩ 1 := by
        ext j
        simp only [affineExponent_apply, Pi.single_apply, Finsupp.single_apply]
        by_cases hjk : j = ⟨k, hka⟩
        · subst hjk; simp
        · have hval : j.1 ≠ k := fun hv ↦ hjk (Subtype.ext hv)
          simp [Ne.symm hjk, hval]
      rw [he, ← X, ← dehomog_X_ne a ⟨k, hka⟩]
  exact congrArg (fun φ : MvPolynomial (Fin 6) R →ₐ[R] MvPolynomial (AffineCoord a) R ↦ φ P) h

/-! ## Pairwise descent to coordinate-open Laurent hypersurfaces -/

theorem laurentHypersurface_aeval (F : MvPolynomial (Fin 6) R) (S : Finset (Fin 6))
    (P : MvPolynomial (Fin 6) R) :
    aeval (laurentHypersurfaceCoord F S) P =
      laurentHypersurfaceMap F S (polynomialToRegularLaurent S P) := by
  have h : aeval (laurentHypersurfaceCoord F S) =
      (laurentHypersurfaceMap F S).comp (polynomialToRegularLaurent S) := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [aeval_X]
    rfl
  exact congrArg (fun φ : MvPolynomial (Fin 6) R →ₐ[R] laurentHypersurfaceRing F S ↦ φ P) h

theorem laurentChartMap_dehomogPart (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (S : Finset (Fin 6)) (c : Fin 6) (hc : c ∈ S) (i : Fin 6) :
    laurentChartMap F hF S c hc (dehomogPart c i F) =
      (↑(laurentHypersurfaceCoordinateUnit F S c hc)⁻¹ : laurentHypersurfaceRing F S) ^ 5 *
        aeval (laurentHypersurfaceCoord F S) (pderiv i F) := by
  rw [dehomogPart, laurentChartMap_apply, affineRegularLaurentMap_dehomog S c hc _ hF.pderiv,
    map_mul, map_pow, laurentHypersurface_aeval]
  rfl

theorem laurentHypersurface_partial_span_eq_top (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (S : Finset (Fin 6)) (c : Fin 6) (hc : c ∈ S) :
    Ideal.span (Set.range (fun i : AffineCoord c ↦
      aeval (laurentHypersurfaceCoord F S) (pderiv i.1 F))) = ⊤ := by
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun (chartRing F c)).mp
    ((Ideal.eq_top_iff_one _).mp (chartJacobianIdeal_eq_top F hF hs c))
  rw [Ideal.eq_top_iff_one]
  refine (Submodule.mem_span_range_iff_exists_fun (laurentHypersurfaceRing F S)).mpr ?_
  refine ⟨fun i ↦ laurentChartMap F hF S c hc (u i) *
      (↑(laurentHypersurfaceCoordinateUnit F S c hc)⁻¹ : laurentHypersurfaceRing F S) ^ 5, ?_⟩
  have hmap := congrArg (laurentChartMap F hF S c hc) hu
  simp only [map_sum, smul_eq_mul, map_mul, map_one,
    laurentChartMap_dehomogPart F hF S c hc] at hmap
  simpa only [smul_eq_mul, mul_assoc] using hmap

theorem laurentHypersurface_pairPartial_span_eq_top (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (a b : Fin 6) :
    Ideal.span (Set.range (fun ij : AffineCoord a × AffineCoord b ↦
      aeval (laurentHypersurfaceCoord F {a, b}) (pderiv ij.1.1 F) *
        aeval (laurentHypersurfaceCoord F {a, b}) (pderiv ij.2.1 F))) = ⊤ := by
  have ha : a ∈ ({a, b} : Finset (Fin 6)) := by simp
  have hb : b ∈ ({a, b} : Finset (Fin 6)) := by simp
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun (laurentHypersurfaceRing F {a, b})).mp
    ((Ideal.eq_top_iff_one _).mp (laurentHypersurface_partial_span_eq_top F hF hs {a, b} a ha))
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun (laurentHypersurfaceRing F {a, b})).mp
    ((Ideal.eq_top_iff_one _).mp (laurentHypersurface_partial_span_eq_top F hF hs {a, b} b hb))
  rw [Ideal.eq_top_iff_one]
  refine (Submodule.mem_span_range_iff_exists_fun (laurentHypersurfaceRing F {a, b})).mpr
    ⟨fun ij ↦ u ij.1 * v ij.2, ?_⟩
  simp only [smul_eq_mul] at hu hv ⊢
  calc
    ∑ ij : AffineCoord a × AffineCoord b,
        u ij.1 * v ij.2 *
          (aeval (laurentHypersurfaceCoord F {a, b}) (pderiv ij.1.1 F) *
            aeval (laurentHypersurfaceCoord F {a, b}) (pderiv ij.2.1 F))
      = ∑ i : AffineCoord a, ∑ j : AffineCoord b,
          (u i * aeval (laurentHypersurfaceCoord F {a, b}) (pderiv i.1 F)) *
            (v j * aeval (laurentHypersurfaceCoord F {a, b}) (pderiv j.1 F)) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = (∑ i : AffineCoord a, u i * aeval (laurentHypersurfaceCoord F {a, b}) (pderiv i.1 F)) *
          (∑ j : AffineCoord b, v j * aeval (laurentHypersurfaceCoord F {a, b}) (pderiv j.1 F)) := by
        rw [Finset.sum_mul_sum]
    _ = 1 := by rw [hu, hv, one_mul]

theorem laurentChartMap_comp_eq_chartPointMap (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (S : Finset (Fin 6)) (c : Fin 6) (hc : c ∈ S)
    {C : Type u} [CommRing C] [Algebra R C] (φ : laurentHypersurfaceRing F S →ₐ[R] C)
    (hz : aeval (fun k ↦ φ (laurentHypersurfaceCoord F S k)) F = 0)
    (hspec : φ (laurentHypersurfaceCoord F S c) =
      (Units.map φ.toMonoidHom (laurentHypersurfaceCoordinateUnit F S c hc) : C)) :
    φ.comp (laurentChartMap F hF S c hc) =
      chartPointMap F hF (fun k ↦ φ (laurentHypersurfaceCoord F S k)) hz c
        (Units.map φ.toMonoidHom (laurentHypersurfaceCoordinateUnit F S c hc)) hspec := by
  apply Ideal.Quotient.algHom_ext
  have h1 : (φ.comp (laurentChartMap F hF S c hc)).comp (Ideal.Quotient.mkₐ R _) =
      (φ.comp (laurentHypersurfaceMap F S)).comp (affineRegularLaurentMap S c hc) := rfl
  have h2 : (chartPointMap F hF (fun k ↦ φ (laurentHypersurfaceCoord F S k)) hz c
      (Units.map φ.toMonoidHom (laurentHypersurfaceCoordinateUnit F S c hc)) hspec).comp
        (Ideal.Quotient.mkₐ R _) =
      normalizedEval c (fun k ↦ φ (laurentHypersurfaceCoord F S k))
        (Units.map φ.toMonoidHom (laurentHypersurfaceCoordinateUnit F S c hc)) := rfl
  rw [h1, h2, affineRegularLaurentMap, normalizedEval_natural]
  rfl

/-- Sections descended to the six affine charts agree on every coordinate-open Laurent hypersurface. -/
theorem affine_sections_match_on_laurentHypersurface (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (f : (ia : ChartIdx) → etaleChartRing F ia)
    (hf : ∀ ia jb : ChartIdx, resLeft F ia jb (f ia) = resRight F hF ia jb (f jb))
    (g : (a : Fin 6) → chartRing F a)
    (hg : ∀ (a : Fin 6) (i : AffineCoord a),
      algebraMap (chartRing F a) (Localization.Away (dehomogPart a i.1 F)) (g a) =
        f (affineChartIdx a i))
    (a b : Fin 6) :
    laurentChartMap F hF {a, b} a (by simp) (g a) =
      laurentChartMap F hF {a, b} b (by simp) (g b) := by
  let B := laurentHypersurfaceRing F {a, b}
  let s : AffineCoord a × AffineCoord b → B := fun ij ↦
    aeval (laurentHypersurfaceCoord F {a, b}) (pderiv ij.1.1 F) *
      aeval (laurentHypersurfaceCoord F {a, b}) (pderiv ij.2.1 F)
  apply Localization.algebraMap_injective_of_span_eq_top (Set.range s)
    (laurentHypersurface_pairPartial_span_eq_top F hF hs a b)
  funext ⟨_, ⟨⟨i, j⟩, rfl⟩⟩
  let Bij := Localization.Away (s (i, j))
  let φ : B →ₐ[R] Bij := IsScalarTower.toAlgHom R B Bij
  have ha : a ∈ ({a, b} : Finset (Fin 6)) := by simp
  have hb : b ∈ ({a, b} : Finset (Fin 6)) := by simp
  have haeval (P : MvPolynomial (Fin 6) R) :
      aeval (fun k ↦ φ (laurentHypersurfaceCoord F {a, b} k)) P =
        φ (aeval (laurentHypersurfaceCoord F {a, b}) P) := by
    have hcomp : aeval (fun k ↦ φ (laurentHypersurfaceCoord F {a, b} k)) =
        φ.comp (aeval (laurentHypersurfaceCoord F {a, b})) := by
      apply MvPolynomial.algHom_ext
      intro k
      simp
    exact congrArg (fun ψ : MvPolynomial (Fin 6) R →ₐ[R] Bij ↦ ψ P) hcomp
  have hprod_unit : IsUnit (φ (s (i, j))) := IsLocalization.Away.algebraMap_isUnit (s (i, j))
  have hi_unit : IsUnit (aeval (fun k ↦ φ (laurentHypersurfaceCoord F {a, b} k)) (pderiv i.1 F)) := by
    rw [haeval]
    exact isUnit_of_mul_isUnit_left (by simpa only [s, map_mul] using hprod_unit)
  have hj_unit : IsUnit (aeval (fun k ↦ φ (laurentHypersurfaceCoord F {a, b} k)) (pderiv j.1 F)) := by
    rw [haeval]
    exact isUnit_of_mul_isUnit_right (by simpa only [s, map_mul] using hprod_unit)
  let pt : PairPoint F (affineChartIdx a i) (affineChartIdx b j) Bij := {
    coord := fun k ↦ φ (laurentHypersurfaceCoord F {a, b} k)
    equation := by rw [haeval, laurentHypersurface_equation, map_zero]
    leftUnit := Units.map φ.toMonoidHom (laurentHypersurfaceCoordinateUnit F {a, b} a ha)
    rightUnit := Units.map φ.toMonoidHom (laurentHypersurfaceCoordinateUnit F {a, b} b hb)
    left_spec := congrArg φ (laurentHypersurfaceCoord_unit F {a, b} a ha)
    right_spec := congrArg φ (laurentHypersurfaceCoord_unit F {a, b} b hb)
    left_partial := hi_unit
    right_partial := hj_unit
  }
  have hleft_chart : φ (laurentChartMap F hF {a, b} a ha (g a)) = pt.leftChart hF (g a) :=
    congrArg (fun ψ : chartRing F a →ₐ[R] Bij ↦ ψ (g a))
      (laurentChartMap_comp_eq_chartPointMap F hF {a, b} a ha φ pt.equation pt.left_spec)
  have hright_chart : φ (laurentChartMap F hF {a, b} b hb (g b)) =
      chartPointMap F hF pt.coord pt.equation b pt.rightUnit pt.right_spec (g b) :=
    congrArg (fun ψ : chartRing F b →ₐ[R] Bij ↦ ψ (g b))
      (laurentChartMap_comp_eq_chartPointMap F hF {a, b} b hb φ pt.equation pt.right_spec)
  change φ (laurentChartMap F hF {a, b} a ha (g a)) =
    φ (laurentChartMap F hF {a, b} b hb (g b))
  calc
    φ (laurentChartMap F hF {a, b} a ha (g a))
      = pt.leftChart hF (g a) := hleft_chart
    _ = pt.leftEtale hF (algebraMap (chartRing F a)
          (etaleChartRing F (affineChartIdx a i)) (g a)) :=
        (etalePointMap_base F hF pt.coord pt.equation (affineChartIdx a i)
          pt.leftUnit pt.left_spec pt.left_partial (g a)).symm
    _ = pt.leftEtale hF (f (affineChartIdx a i)) := congrArg (pt.leftEtale hF) (hg a i)
    _ = pt.overlapMap hF (resLeft F (affineChartIdx a i) (affineChartIdx b j)
          (f (affineChartIdx a i))) :=
        (congrArg (fun ψ : etaleChartRing F (affineChartIdx a i) →ₐ[R] Bij ↦
          ψ (f (affineChartIdx a i))) (pt.resLeft_square hF)).symm
    _ = pt.overlapMap hF (resRight F hF (affineChartIdx a i) (affineChartIdx b j)
          (f (affineChartIdx b j))) :=
        congrArg (pt.overlapMap hF) (hf (affineChartIdx a i) (affineChartIdx b j))
    _ = pt.rightEtale hF (f (affineChartIdx b j)) :=
        congrArg (fun ψ : etaleChartRing F (affineChartIdx b j) →ₐ[R] Bij ↦
          ψ (f (affineChartIdx b j))) (pt.resRight_square hF)
    _ = pt.rightEtale hF (algebraMap (chartRing F b)
          (etaleChartRing F (affineChartIdx b j)) (g b)) :=
        congrArg (pt.rightEtale hF) (hg b j).symm
    _ = chartPointMap F hF pt.coord pt.equation b pt.rightUnit pt.right_spec (g b) :=
        etalePointMap_base F hF pt.coord pt.equation (affineChartIdx b j)
          pt.rightUnit pt.right_spec pt.right_partial (g b)
    _ = φ (laurentChartMap F hF {a, b} b hb (g b)) := hright_chart.symm

/-! ## Global sections of smooth sextic hypersurfaces -/

/-- Every compatible family of functions on the thirty étale charts of a smooth sextic
hypersurface is a unique constant from the base ring `R`: `H⁰(X_F, O_X) = R`. -/
theorem hypersurface_global_sections_eq_constants (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (f : (ia : ChartIdx) → etaleChartRing F ia)
    (hf : ∀ ia jb : ChartIdx, resLeft F ia jb (f ia) = resRight F hF ia jb (f jb)) :
    ∃! c : R, ∀ ia : ChartIdx, f ia = algebraMap R (etaleChartRing F ia) c := by
  classical
  obtain ⟨g, hg, _⟩ := matching_etale_affine_descent F hF hs f hf
  have hlift (a : Fin 6) : ∃ P : MvPolynomial (AffineCoord a) R, chartMap F a P = g a :=
    Ideal.Quotient.mk_surjective (g a)
  choose P hP using hlift
  let L : Fin 6 → LaurentPiece R 0 := fun a ↦ laurentComponent 0 (affineLaurentLift a (P a))
  have hLval (a : Fin 6) : laurentPieceMap 0 (L a) = affineLaurentLift a (P a) :=
    laurentPiece_component 0 (affineLaurentLift a (P a)) (affineLaurentLift_homogeneous a (P a))
  have hLreg (a : Fin 6) : LaurentRegularOn {a} (L a) :=
    laurentComponent_regular {a} 0 _ (affineLaurentLift_regular a (P a))
  have hLmatch (a b : Fin 6) : ∃ q : LaurentPiece R (-6),
      LaurentRegularOn {a, b} q ∧
        laurentPieceMap 0 (L b) - laurentPieceMap 0 (L a) =
          polynomialToLaurent F * laurentPieceMap (-6) q := by
    have hmatch := affine_sections_match_on_laurentHypersurface F hF hs f hf g hg a b
    have hzero : laurentHypersurfaceMap F {a, b}
        (affineRegularLaurentMap {a, b} b (by simp) (P b) -
          affineRegularLaurentMap {a, b} a (by simp) (P a)) = 0 := by
      rw [map_sub, sub_eq_zero, ← laurentChartMap_apply, ← laurentChartMap_apply, hP a, hP b]
      exact hmatch.symm
    obtain ⟨Q, hQ⟩ := (laurentHypersurfaceMap_kernel F {a, b} _).mp hzero
    refine ⟨laurentComponent (-6) Q.1, laurentComponent_regular {a, b} (-6) Q.1 Q.2, ?_⟩
    have hval : laurentPieceMap 0 (L b) - laurentPieceMap 0 (L a) =
        polynomialToLaurent F * Q.1 := by
      have hsub := congrArg Subtype.val hQ
      change (affineRegularLaurentMap {a, b} b (by simp) (P b) : LaurentRing R) -
          (affineRegularLaurentMap {a, b} a (by simp) (P a) : LaurentRing R) =
        polynomialToLaurent F * Q.1 at hsub
      simpa only [hLval, affineRegularLaurentMap_val] using hsub
    have hdeg_lhs : LaurentHomogeneous 0 (laurentPieceMap 0 (L b) - laurentPieceMap 0 (L a)) :=
      laurentHomogeneous_sub _ _ (laurentHomogeneous_piece 0 (L b))
        (laurentHomogeneous_piece 0 (L a))
    have hdeg_rhs : LaurentHomogeneous 0
        (polynomialToLaurent F * laurentPieceMap (-6) (laurentComponent (-6) Q.1)) := by
      simpa only [Nat.cast_ofNat, show (6 : ℤ) + (-6) = 0 from rfl] using
        laurentHomogeneous_mul (polynomialToLaurent F)
          (laurentPieceMap (-6) (laurentComponent (-6) Q.1))
          (polynomialToLaurent_homogeneous F hF)
          (laurentHomogeneous_piece (-6) (laurentComponent (-6) Q.1))
    have hcomp := laurentComponent_mul_right 6 (-6) (polynomialToLaurent F) Q.1
      (polynomialToLaurent_homogeneous F hF)
    rw [show (6 : ℤ) + (-6) = 0 from rfl] at hcomp
    calc
      laurentPieceMap 0 (L b) - laurentPieceMap 0 (L a)
        = laurentPieceMap 0 (laurentComponent 0
            (laurentPieceMap 0 (L b) - laurentPieceMap 0 (L a))) :=
          (laurentPiece_component 0 _ hdeg_lhs).symm
      _ = laurentPieceMap 0 (laurentComponent 0 (polynomialToLaurent F * Q.1)) :=
          congrArg (fun x ↦ laurentPieceMap 0 (laurentComponent 0 x)) hval
      _ = laurentPieceMap 0 (laurentComponent 0
            (polynomialToLaurent F * laurentPieceMap (-6) (laurentComponent (-6) Q.1))) :=
          congrArg (laurentPieceMap 0) hcomp
      _ = polynomialToLaurent F * laurentPieceMap (-6) (laurentComponent (-6) Q.1) :=
          laurentPiece_component 0 _ hdeg_rhs
  obtain ⟨c, d, hd, hc⟩ := hypersurfaceLaurent_H0_exists F hF hs L hLreg hLmatch
  have hg_const (a : Fin 6) : g a = algebraMap R (chartRing F a) c := by
    let da : regularLaurentRing R {a} :=
      ⟨laurentPieceMap (-6) (d a), (laurentRegular_piece_iff {a} (-6) (d a)).mpr (hd a)⟩
    have heq : affineRegularLaurentMap {a} a (Finset.mem_singleton_self a) (P a) =
        algebraMap R (regularLaurentRing R {a}) c + polynomialToRegularLaurent {a} F * da := by
      apply Subtype.ext
      change (affineRegularLaurentMap {a} a (Finset.mem_singleton_self a) (P a) : LaurentRing R) =
        AddMonoidAlgebra.single 0 c + polynomialToLaurent F * laurentPieceMap (-6) (d a)
      rw [affineRegularLaurentMap_val, ← hLval a]
      exact hc a
    have hdehom := congrArg (regularLaurentDehomog a) heq
    rw [regularLaurentDehomog_affineRegularLaurentMap, map_add, map_mul,
      AlgHom.commutes, regularLaurentDehomog_polynomialToRegularLaurent] at hdehom
    calc
      g a = chartMap F a (P a) := (hP a).symm
      _ = chartMap F a (algebraMap R (MvPolynomial (AffineCoord a) R) c +
            dehomog a F * regularLaurentDehomog a da) := congrArg (chartMap F a) hdehom
      _ = algebraMap R (chartRing F a) c +
            chartMap F a (dehomog a F) * chartMap F a (regularLaurentDehomog a da) := by
          rw [map_add, map_mul, AlgHom.commutes]
      _ = algebraMap R (chartRing F a) c := by
          rw [chart_equation, zero_mul, add_zero]
  have hf_const (ia : ChartIdx) : f ia = algebraMap R (etaleChartRing F ia) c := by
    rcases ia with ⟨⟨i₀, a₀⟩, h₀⟩
    have hstep := hg a₀ ⟨i₀, h₀⟩
    rw [hg_const a₀, ← IsScalarTower.algebraMap_apply R (chartRing F a₀)] at hstep
    exact hstep.symm
  refine ⟨c, hf_const, ?_⟩
  intro c' hc'
  apply sub_eq_zero.mp
  let r : R := c' - c
  have hr_etale (ia : ChartIdx) : algebraMap R (etaleChartRing F ia) r = 0 := by
    rw [map_sub, ← hc' ia, ← hf_const ia, sub_self]
  have hr_chart (a : Fin 6) : algebraMap R (chartRing F a) r = 0 := by
    have hglue := actual_chart_localization_glue F hF hs a
      (fun _ ↦ (0 : _)) (fun i j ↦ by simp)
    apply hglue.unique
    · intro i
      rw [← IsScalarTower.algebraMap_apply R (chartRing F a)]
      exact hr_etale (affineChartIdx a i)
    · intro i
      exact map_zero _
  have hr_div (a : Fin 6) : ∃ Q : MvPolynomial (AffineCoord a) R,
      MvPolynomial.C r = dehomog a F * Q := by
    have hz : chartMap F a (MvPolynomial.C r) = 0 := by
      change chartMap F a (algebraMap R (MvPolynomial (AffineCoord a) R) r) = 0
      rw [AlgHom.commutes]
      exact hr_chart a
    rw [chartMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, dvd_def] at hz
    exact hz
  choose Q hQ using hr_div
  let uinv (a : Fin 6) : LaurentRing R :=
    (↑(laurentMonomialUnit R (Pi.single a 1))⁻¹ : LaurentRing R) ^ 6
  have huinv_reg (a : Fin 6) : LaurentRegular {a} (uinv a) := by
    have h1 : LaurentRegular {a} (↑(laurentMonomialUnit R (Pi.single a 1))⁻¹ : LaurentRing R) := by
      apply laurentRegular_single
      intro k hk
      have hka : k ≠ a := by simpa [Finset.mem_singleton] using hk
      simp [hka]
    exact (regularLaurentRing R {a}).pow_mem h1 6
  have hpow_hom {d : ℤ} {x : LaurentRing R} (hx : LaurentHomogeneous d x) (n : ℕ) :
      LaurentHomogeneous ((n : ℤ) * d) (x ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul]
      change LaurentHomogeneous 0 (AddMonoidAlgebra.single 0 (1 : R))
      exact laurentHomogeneous_single 0 0 1 (by simp)
    | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact laurentHomogeneous_mul _ _ ih hx
  have huinv_hom (a : Fin 6) : LaurentHomogeneous (-6) (uinv a) := by
    have h1 : LaurentHomogeneous (-1)
        (↑(laurentMonomialUnit R (Pi.single a 1))⁻¹ : LaurentRing R) := by
      apply laurentHomogeneous_single
      simp [Pi.single_apply]
    dsimp only [uinv]
    simpa only [Nat.cast_ofNat, mul_neg, mul_one] using hpow_hom h1 6
  let q (a : Fin 6) : LaurentPiece R (-6) :=
    laurentComponent (-6) (uinv a * affineLaurentLift a (Q a))
  have hq_reg (a : Fin 6) : LaurentRegularOn {a} (q a) :=
    laurentComponent_regular {a} (-6) _
      (laurentRegular_mul {a} _ _ (huinv_reg a) (affineLaurentLift_regular a (Q a)))
  have hq_eq (a : Fin 6) : AddMonoidAlgebra.single 0 r =
      polynomialToLaurent F * laurentPieceMap (-6) (q a) := by
    have hhom : LaurentHomogeneous (-6) (uinv a * affineLaurentLift a (Q a)) := by
      simpa only [add_zero] using
        laurentHomogeneous_mul _ _ (huinv_hom a) (affineLaurentLift_homogeneous a (Q a))
    have hmap := congrArg (affineLaurentLift a) (hQ a)
    rw [map_mul, affineLaurentLift_dehomog a F hF] at hmap
    have hC : affineLaurentLift a (MvPolynomial.C r) = AddMonoidAlgebra.single 0 r := by
      change affineLaurentLift a (algebraMap R _ r) = _
      rw [AlgHom.commutes]
      rfl
    rw [hC] at hmap
    rw [laurentPiece_component (-6) _ hhom]
    calc
      AddMonoidAlgebra.single 0 r
        = uinv a * polynomialToLaurent F * affineLaurentLift a (Q a) := hmap
      _ = polynomialToLaurent F * (uinv a * affineLaurentLift a (Q a)) := by ring
  exact hypersurfaceLaurent_constant_unique F hs r q hq_reg hq_eq

theorem localizedF_global_sections_eq_constants
    (f : (ia : ChartIdx) → etaleChartRing (localizedF R) ia)
    (hf : ∀ ia jb : ChartIdx,
      resLeft (localizedF R) ia jb (f ia) =
        resRight (localizedF R) localizedF_homogeneous ia jb (f jb)) :
    ∃! c : Rloc R, ∀ ia : ChartIdx, f ia = algebraMap (Rloc R) (etaleChartRing (localizedF R) ia) c :=
  hypersurface_global_sections_eq_constants (localizedF R) localizedF_homogeneous
    localizedF_smooth f hf

theorem fermatF_global_sections_eq_constants (h6 : IsUnit (6 : R))
    (f : (ia : ChartIdx) → etaleChartRing (fermatF R) ia)
    (hf : ∀ ia jb : ChartIdx,
      resLeft (fermatF R) ia jb (f ia) =
        resRight (fermatF R) fermatF_homogeneous ia jb (f jb)) :
    ∃! c : R, ∀ ia : ChartIdx, f ia = algebraMap R (etaleChartRing (fermatF R) ia) c :=
  hypersurface_global_sections_eq_constants (fermatF R) fermatF_homogeneous
    (smoothWitness_fermat h6) f hf

/-! ## Global top forms and top-character vanishing -/

/-- Every global four-form on a smooth sextic hypersurface is a unique base-ring scalar
multiple of the glued Calabi–Yau form `omegaCY`. -/
theorem globalTopForms_unique_scalar (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (ω : globalTopForms F hF) :
    ∃! c : R, ω = c • omegaCY F hF := by
  obtain ⟨c, hc, huniq⟩ := hypersurface_global_sections_eq_constants F hF hs
    (globalTopFormCoefficients F hF ω) (globalTopFormCoefficients_match F hF ω)
  refine ⟨c, ?_, ?_⟩
  · apply Subtype.ext
    funext ia
    calc
      ω.1 ia = globalTopFormCoefficients F hF ω ia • omegaCYChart F ia :=
        topFormCoefficient_spec F ia (ω.1 ia)
      _ = algebraMap R (etaleChartRing F ia) c • omegaCYChart F ia :=
        congrArg (fun a : etaleChartRing F ia ↦ a • omegaCYChart F ia) (hc ia)
      _ = c • omegaCYChart F ia := algebraMap_smul (etaleChartRing F ia) c (omegaCYChart F ia)
  · intro c' hc'
    apply huniq c'
    intro ia
    have hia : ω.1 ia = algebraMap R (etaleChartRing F ia) c' • omegaCYChart F ia := by
      have h := congrArg (fun η : globalTopForms F hF ↦ η.1 ia) hc'
      exact h.trans (algebraMap_smul (etaleChartRing F ia) c' (omegaCYChart F ia)).symm
    exact (topFormCoefficient_unique F ia (ω.1 ia) _ hia).symm

/-- Top-character vanishing: every `τ`-invariant global four-form on a smooth `τ`-invariant
sextic hypersurface vanishes when `2` is invertible in the base ring. -/
theorem top_char_vanishing (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (ω : globalTopForms F hF)
    (hfix : tauGlobalTopForms F hF hτ ω = ω) : ω = 0 :=
  fixed_eq_zero_of_neg_generator h2 (tauGlobalTopForms F hF hτ) (omegaCY F hF)
    (fun η ↦ (globalTopForms_unique_scalar F hF hs η).exists)
    (omegaCY_tau F hF hτ) ω hfix

/-- Chart-level formulation of top-character vanishing. -/
theorem top_char_vanishing_charts (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (ω : (ia : ChartIdx) → HodgeComputer.CechDeRham.deRhamModule R (etaleChartRing F ia) 4)
    (hglue : ∀ ia jb,
      HodgeComputer.CechDeRham.deRhamMap (resLeft F ia jb) 4 (ω ia) =
        HodgeComputer.CechDeRham.deRhamMap (resRight F hF ia jb) 4 (ω jb))
    (hfix : ∀ ia, tauDeRhamMap F hF hτ ia 4 (ω ia) = ω ia) :
    ∀ ia, ω ia = 0 := by
  have hz := top_char_vanishing F hF hs hτ h2 ⟨ω, hglue⟩
    (Subtype.ext (funext hfix))
  intro ia
  exact congrArg (fun η : globalTopForms F hF ↦ η.1 ia) hz

theorem tauPolynomial_localizedF :
    tauPolynomial (Rloc R) (localizedF R) = localizedF R := by
  have hcomp : (tauPolynomial (Rloc R)).toRingHom.comp
      (map (algebraMap (MvPolynomial (Fin 40) R) (Rloc R))) =
      (map (algebraMap (MvPolynomial (Fin 40) R) (Rloc R))).comp
        (tauPolynomial (MvPolynomial (Fin 40) R)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro k
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_X, tauPolynomial_X]
      by_cases hk : k.val < 3 <;> simp [hk]
  have h := congrArg (fun φ : MvPolynomial (Fin 6) (MvPolynomial (Fin 40) R) →+*
      MvPolynomial (Fin 6) (Rloc R) ↦ φ (universalF R)) hcomp
  exact h.trans (congrArg (map (algebraMap (MvPolynomial (Fin 40) R) (Rloc R)))
    (tauPolynomial_universal (R := R)))

theorem tauPolynomial_fermatF :
    tauPolynomial R (fermatF R) = fermatF R := by
  simp only [fermatF, map_sum, map_pow, tauPolynomial_X]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.val < 3
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    ring

theorem localizedF_top_char_vanishing (h2 : IsUnit (2 : Rloc R))
    (ω : globalTopForms (localizedF R) localizedF_homogeneous)
    (hfix : tauGlobalTopForms (localizedF R) localizedF_homogeneous
      tauPolynomial_localizedF ω = ω) : ω = 0 :=
  top_char_vanishing (localizedF R) localizedF_homogeneous localizedF_smooth
    tauPolynomial_localizedF h2 ω hfix

theorem fermatF_top_char_vanishing (h6 : IsUnit (6 : R))
    (ω : globalTopForms (fermatF R) fermatF_homogeneous)
    (hfix : tauGlobalTopForms (fermatF R) fermatF_homogeneous
      tauPolynomial_fermatF ω = ω) : ω = 0 :=
  top_char_vanishing (fermatF R) fermatF_homogeneous (smoothWitness_fermat h6)
    tauPolynomial_fermatF
    (isUnit_of_mul_isUnit_left (show IsUnit ((2 : R) * 3) by norm_num; exact h6)) ω hfix

end QcrEtaleCharts
