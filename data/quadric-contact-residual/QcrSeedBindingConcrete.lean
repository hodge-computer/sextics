import Proposal.QcrTraceFormInstance
import Proposal.QcrSeedTraceCert
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Depth.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Concrete seed binding: projective nonvanishing and normalization

The arithmetic certificate detects the seed numerator in the projective quotient.
Explicit Pfaffian homotopies, depth descent, and graded lifting prove acyclicity
of the six-variable seed curve complex and regularity of its two hyperplanes.
Local splitting and finite-product trace identities provide further algebraic
ingredients for the comparison.
The comparison with specialization of the concrete characteristic-zero trace still
requires seed-local integral coefficients and their geometric trace comparison.
-/

set_option autoImplicit false

noncomputable section

namespace QcrSeedBindingConcrete

open QcrPfaffianSeed QcrPfaffianFamily QcrTraceForm QcrTraceFormInstance
open HodgeComputer.CechDeRham

/-- The certified seed numerator is nonzero in the projective two-open quotient. -/
theorem seedClass_ne_zero (hreg : ProjectiveRegularPair seedEll0 seedEll1) :
    QcrSeedTraceCert.seedClass ≠ 0 := by
  intro hz
  have hn := QcrSeedTraceCert.seedArtinianTrace_ne_zero hreg
  exact hn (by rw [hz, map_zero])

/-- The arithmetic trace certificate excludes the seed numerator from the boundary ideal. -/
theorem seedNumerator_not_mem (hreg : ProjectiveRegularPair seedEll0 seedEll1) :
    QcrSeedTraceST.curveMap QcrSeedTraceST.seedNumerator ∉
      twoPowerIdeal seedEll0 seedEll1 9 9 :=
  (projTwoOpenH1_injective_of_regular QcrSeedTraceCert.seedGradedPieces hreg 6 8
    QcrSeedTraceCert.seedNumeratorPiece).mp (seedClass_ne_zero hreg)

/-- The same numerator gives a nonzero class in the concrete trace module's grading. -/
theorem seedConcreteClass_ne_zero (hreg : ProjectiveRegularPair seedEll0 seedEll1) :
    projTwoOpenClass seedGradedPieces 6 8 seedNumeratorPiece ≠ 0 :=
  (projTwoOpenH1_injective_of_regular seedGradedPieces hreg 6 8 seedNumeratorPiece).mpr
    (seedNumerator_not_mem hreg)

/-- The two constructions of the normalized degree-eight functional agree. -/
theorem seedLevel0Functional_eq_cert :
    seedLevel0Functional = QcrSeedTraceCert.seedSocleFunctional := by
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ q =>
    rcases q with ⟨q, hq⟩
    rcases hq with ⟨p, hp, rfl⟩
    rfl

/-- The concrete trace module's Artinian functional has the certified exact value `58`. -/
theorem seedConcreteArtinianTrace_eq_58 (hreg : ProjectiveRegularPair seedEll0 seedEll1) :
    artinianTrace seedGradedPieces hreg 6 seedArtinianAbove8 seedLevel0Functional
      (projTwoOpenClass seedGradedPieces 6 8 seedNumeratorPiece) = 58 := by
  rw [seedLevel0Functional_eq_cert]
  exact QcrSeedTraceCert.seedArtinianTrace_eq_58 hreg

private theorem exists_unit_mul_58_iff (x : ZMod 109) :
    (∃ scale : (ZMod 109)ˣ, x = (scale : ZMod 109) * 58) ↔ x ≠ 0 := by
  constructor
  · rintro ⟨scale, rfl⟩
    exact mul_ne_zero scale.ne_zero (by decide)
  · intro hx
    refine ⟨Units.mk0 (x / 58) (div_ne_zero hx (by decide)), ?_⟩
    exact (div_mul_cancel₀ x (by decide : (58 : ZMod 109) ≠ 0)).symm

/-- Every nonzero functional on the concrete seed class has the required unit normalization. -/
theorem seedTrace_scale (hreg : ProjectiveRegularPair seedEll0 seedEll1)
    (tau : ProjTwoOpenH1 seedGradedPieces 6 →ₗ[QcrSeedTrace.k] QcrSeedTrace.k)
    (htau : ∃ z, tau z ≠ 0) :
    ∃ scale : (ZMod 109)ˣ,
      tau (projTwoOpenClass seedGradedPieces 6 8 seedNumeratorPiece) =
        (scale : ZMod 109) * 58 :=
  (exists_unit_mul_58_iff _).mpr
    (nonzero_functional_ne_zero_of_finrank_one (seedProjH1_finrank hreg) tau htau
      (seedConcreteClass_ne_zero hreg))

/-- A binding to the certified value exists exactly when the integral coefficient has a
nonzero seed specialization. This criterion retains the specialization obligation. -/
theorem concreteSeedBinding_exists_iff (M : ConcreteSpreadModel) :
    (∃ B : ConcreteSeedBinding M, B.seedTraceValue = 58) ↔
      ∃ hΔ : MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 109))
          (fun j ↦ (tinySeedZ j : ZMod 109)) M.Δ ≠ 0,
        seedEvalTrace109 M.Δ hΔ (M.integralCoeff ⟨28, by decide⟩) ≠ 0 := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B.Δ_seed_ne_zero, ?_⟩
    rw [B.seed_eval_eq, hB]
    exact mul_ne_zero B.scale.ne_zero (by decide)
  · rintro ⟨hΔ, hv⟩
    obtain ⟨scale, hs⟩ := (exists_unit_mul_58_iff _).mpr hv
    exact ⟨⟨hΔ, scale, 58, hs⟩, rfl⟩

section LocalSplitting

variable {R L M N : Type*} [CommRing R] [IsLocalRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]

/-- Exactness after residue-field reduction makes the induced map on the preceding
cokernel injective after reduction. -/
private theorem residue_coker_map_injective (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hgf : g.comp f = 0)
    (hex : Function.Exact (f.lTensor (IsLocalRing.ResidueField R))
      (g.lTensor (IsLocalRing.ResidueField R))) :
    Function.Injective
      (((LinearMap.range f).liftQ g (LinearMap.range_le_ker_iff.mpr hgf)).lTensor
        (IsLocalRing.ResidueField R)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := (LinearMap.range f).mkQ.lTensor_surjective
    (IsLocalRing.ResidueField R) (Submodule.mkQ_surjective _) a
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, Submodule.liftQ_mkQ] at ha
  exact (lTensor_exact (IsLocalRing.ResidueField R) f.exact_map_mkQ_range
    (Submodule.mkQ_surjective _) b).mpr ((hex b).mp ha)

/-- For a complex of finite modules with a free last term over a local ring,
exactness at the middle term after residue-field reduction makes the cokernel free.
This applies to the last two differentials of each graded Pfaffian--Koszul complex. -/
theorem free_coker_of_exact_mod_maximal [Module.Finite R M]
    [Module.Finite R N] [Module.Free R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hgf : g.comp f = 0)
    (hex : Function.Exact (f.lTensor (IsLocalRing.ResidueField R))
      (g.lTensor (IsLocalRing.ResidueField R))) :
    Module.Free R (N ⧸ LinearMap.range g) := by
  let g' := (LinearMap.range f).liftQ g (LinearMap.range_le_ker_iff.mpr hgf)
  have hfree := Module.free_of_lTensor_residueField_injective g'
    (LinearMap.range g').mkQ (Submodule.mkQ_surjective _) g'.exact_map_mkQ_range
    (residue_coker_map_injective f g hgf hex)
  have hrange : LinearMap.range g' = LinearMap.range g :=
    Submodule.range_liftQ _ _ _
  exact hrange ▸ hfree

/-- The free cokernel has the same rank as its residue-field fiber. -/
theorem coker_finrank_eq_residue_of_exact_mod_maximal [Module.Finite R M]
    [Module.Finite R N] [Module.Free R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hgf : g.comp f = 0)
    (hex : Function.Exact (f.lTensor (IsLocalRing.ResidueField R))
      (g.lTensor (IsLocalRing.ResidueField R))) :
    Module.finrank R (N ⧸ LinearMap.range g) =
      Module.finrank (IsLocalRing.ResidueField R)
        (TensorProduct R (IsLocalRing.ResidueField R) (N ⧸ LinearMap.range g)) := by
  have := free_coker_of_exact_mod_maximal f g hgf hex
  exact Module.finrank_baseChange.symm

/-- Under the same finiteness hypotheses, residue-field exactness also lifts to
exactness over the local ring itself. -/
theorem exact_of_exact_mod_maximal [Module.Finite R M]
    [Module.Finite R N] [Module.Free R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hgf : g.comp f = 0)
    (hex : Function.Exact (f.lTensor (IsLocalRing.ResidueField R))
      (g.lTensor (IsLocalRing.ResidueField R))) : Function.Exact f g := by
  let g' := (LinearMap.range f).liftQ g (LinearMap.range_le_ker_iff.mpr hgf)
  obtain ⟨r, hr⟩ :=
    (IsLocalRing.split_injective_iff_lTensor_residueField_injective g').mpr
      (residue_coker_map_injective f g hgf hex)
  have hinj : Function.Injective g' :=
    Function.HasLeftInverse.injective ⟨r, LinearMap.congr_fun hr⟩
  exact LinearMap.exact_of_comp_of_mem_range hgf fun x hx ↦
    (Submodule.Quotient.mk_eq_zero _).mp (hinj (hx.trans (map_zero g').symm))

end LocalSplitting

/-- In every degree at least 25, the seed hypersurface Jacobian generates the
entire curve piece, with homogeneous coefficients of the required degree. -/
theorem seedJacobian_representation (n : ℕ) (q : QcrSeedTraceST.SeedCurve)
    (hq : q ∈ seedCurveGrading (n + 25)) :
    ∃ c : Fin 6 → QcrSeedTraceST.SeedCurve,
      (∀ i, c i ∈ seedCurveGrading (n + 20)) ∧
      q = ∑ i, c i * QcrSeedTraceST.curveMap (QcrSeedTraceST.seedJacobian i) := by
  have hp : q ∈ twoPowerIdeal seedEll0 seedEll1 9 9 :=
    seedGradedPieces.vanish_above_power_top seedArtinianAbove8 n 8 8 q (by
      change q ∈ seedCurveGrading (8 + n + 1 + 8 + 8)
      simpa only [show 8 + n + 1 + 8 + 8 = n + 25 by omega] using hq)
  obtain ⟨r, hr, t, ht, he⟩ :=
    (mem_twoPowerIdeal_homogeneous seedCurveGrading seedEll0_mem seedEll1_mem
      (n + 7) 9 9 q hq).mp hp
  refine ⟨fun i ↦ r * QcrSeedTraceST.curveMap (QcrSeedTraceST.hyperplaneLift0 i) +
    t * QcrSeedTraceST.curveMap (QcrSeedTraceST.hyperplaneLift1 i), ?_, ?_⟩
  · intro i
    exact (seedCurveGrading (n + 20)).add_mem
      (SetLike.mul_mem_graded (i := n + 16) (j := 4) hr
        (show QcrSeedTraceST.curveMap (QcrSeedTraceST.hyperplaneLift0 i) ∈
          seedCurveGrading 4 from
          ⟨_, QcrSeedTraceST.hyperplaneLift0_homogeneous i, rfl⟩))
      (SetLike.mul_mem_graded (i := n + 16) (j := 4) ht
        (show QcrSeedTraceST.curveMap (QcrSeedTraceST.hyperplaneLift1 i) ∈
          seedCurveGrading 4 from
          ⟨_, QcrSeedTraceST.hyperplaneLift1_homogeneous i, rfl⟩))
  · rw [he, seedEll0, seedEll1,
      QcrSeedTraceST.hyperplaneLift0_quotient QcrSeedTraceCert.seedArithmeticCertificates,
      QcrSeedTraceST.hyperplaneLift1_quotient QcrSeedTraceCert.seedArithmeticCertificates]
    simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib,
      mul_comm r, mul_comm t, mul_assoc]

/-- The certified numerator raised to denominator exponent 25, where the full
homogeneous Jacobian representation is available. -/
def seedNumeratorPiece25 : seedGradedPieces.piece 56 :=
  ⟨(seedEll0 * seedEll1) ^ 16 * seedNumeratorPiece,
    seedGradedPieces.mul_xy_pow 24 16 seedNumeratorPiece seedNumeratorPiece.property⟩

/-- Raising the denominator from exponent 9 to exponent 25 preserves the certified class. -/
theorem seedConcreteClass_raise_to_25 :
    projTwoOpenClass seedGradedPieces 6 24 seedNumeratorPiece25 =
      projTwoOpenClass seedGradedPieces 6 8 seedNumeratorPiece := by
  apply Subtype.ext
  exact projectiveFraction_raise seedEll0 seedEll1 seedNumeratorPiece 8 24 (by decide)

section QuadricOpenExactness

open QcrCurveIncidence

/-- On the open where the quadric is invertible, the entire Pfaffian--quadric
complex is exact, including surjectivity on the right and injectivity on the left. -/
theorem curveComplex_exact_of_quadric_isUnit {R : Type*} [CommRing R]
    (B : Matrix (Fin 5) (Fin 5) R) (hd : ∀ i, B i i = 0)
    (hs : ∀ i j, B j i = -B i j) (q : R) (hq : IsUnit q) :
    Function.Surjective (curveD1 B q) ∧
    Function.Exact (curveD2 B q) (curveD1 B q) ∧
    Function.Exact (curveD3 B q) (curveD2 B q) ∧
    Function.Exact (curveD4 B q) (curveD3 B q) ∧
    Function.Injective (curveD4 B q) := by
  obtain ⟨u, rfl⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨(0, (↑u⁻¹ : R) * a), ?_⟩
    simp [curveD1, pfRow, smul_eq_mul, ← mul_assoc]
  · apply LinearMap.exact_of_comp_of_mem_range (curveD1_D2 B hd hs (u : R))
    rintro ⟨v, a⟩ h
    change pfRow B v + (u : R) * a = 0 at h
    refine ⟨(0, (↑u⁻¹ : R) • v), ?_⟩
    apply Prod.ext
    · change B.mulVec 0 + (u : R) • ((↑u⁻¹ : R) • v) = v
      simp [smul_smul]
    · change -pfRow B ((↑u⁻¹ : R) • v) = a
      rw [map_smul]
      have h' := congrArg (fun z : R ↦ (↑u⁻¹ : R) * z) h
      simp only [mul_add, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h'
      exact (eq_neg_of_add_eq_zero_right h').symm
  · apply LinearMap.exact_of_comp_of_mem_range (curveD2_D3 B hd hs (u : R))
    rintro ⟨v, w⟩ h
    have h' : B.mulVec v + (u : R) • w = 0 := congrArg Prod.fst h
    refine ⟨(0, -((↑u⁻¹ : R) • v)), ?_⟩
    apply Prod.ext
    · change pfCol B 0 - (u : R) • (-((↑u⁻¹ : R) • v)) = v
      simp [map_zero, smul_smul]
    · change B.mulVec (-((↑u⁻¹ : R) • v)) = w
      rw [Matrix.mulVec_neg, Matrix.mulVec_smul]
      have h'' := congrArg (fun z : Fin 5 → R ↦ (↑u⁻¹ : R) • z) h'
      simp only [smul_add, smul_smul, Units.inv_mul, one_smul, smul_zero] at h''
      exact (eq_neg_of_add_eq_zero_right h'').symm
  · apply LinearMap.exact_of_comp_of_mem_range (curveD3_D4 B hd hs (u : R))
    rintro ⟨a, v⟩ h
    have h' : pfCol B a - (u : R) • v = 0 := congrArg Prod.fst h
    refine ⟨(↑u⁻¹ : R) * a, ?_⟩
    apply Prod.ext
    · change (u : R) * ((↑u⁻¹ : R) * a) = a
      exact u.mul_inv_cancel_left a
    · change pfCol B ((↑u⁻¹ : R) • a) = v
      rw [map_smul, sub_eq_zero.mp h', smul_smul, Units.inv_mul, one_smul]
  · intro a b h
    have h' : (u : R) * a = (u : R) * b := congrArg Prod.fst h
    have h'' := congrArg (fun z : R ↦ (↑u⁻¹ : R) * z) h'
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using h''

end QuadricOpenExactness

section PfaffianOpenExactness

open QcrCurveIncidence

/-- Matrix giving a contracting homotopy after inverting the indicated Pfaffian. -/
def pfaffianHomotopyMatrix {R : Type*} [CommRing R]
    (B : Matrix (Fin 5) (Fin 5) R) (k : Fin 5) : Matrix (Fin 5) (Fin 5) R :=
  ![![![0, 0, 0, 0, 0],
      ![0, 0, -B 3 4, B 2 4, -B 2 3],
      ![0, B 3 4, 0, -B 1 4, B 1 3],
      ![0, -B 2 4, B 1 4, 0, -B 1 2],
      ![0, B 2 3, -B 1 3, B 1 2, 0]],
    ![![0, 0, B 3 4, -B 2 4, B 2 3],
      ![0, 0, 0, 0, 0],
      ![-B 3 4, 0, 0, B 0 4, -B 0 3],
      ![B 2 4, 0, -B 0 4, 0, B 0 2],
      ![-B 2 3, 0, B 0 3, -B 0 2, 0]],
    ![![0, -B 3 4, 0, B 1 4, -B 1 3],
      ![B 3 4, 0, 0, -B 0 4, B 0 3],
      ![0, 0, 0, 0, 0],
      ![-B 1 4, B 0 4, 0, 0, -B 0 1],
      ![B 1 3, -B 0 3, 0, B 0 1, 0]],
    ![![0, B 2 4, -B 1 4, 0, B 1 2],
      ![-B 2 4, 0, B 0 4, 0, -B 0 2],
      ![B 1 4, -B 0 4, 0, 0, B 0 1],
      ![0, 0, 0, 0, 0],
      ![-B 1 2, B 0 2, -B 0 1, 0, 0]],
    ![![0, -B 2 3, B 1 3, -B 1 2, 0],
      ![B 2 3, 0, -B 0 3, B 0 2, 0],
      ![-B 1 3, B 0 3, 0, -B 0 1, 0],
      ![B 1 2, -B 0 2, B 0 1, 0, 0],
      ![0, 0, 0, 0, 0]]] k

-- Retain the public equation theorem generated by the original proof.
section
attribute [local simp] pfaffianHomotopyMatrix.eq_1
end

private theorem fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ k, P k :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4 (fun i => Fin.elim0 i)))))

/-- The two cofactor identities for the signed Pfaffian convention used by the complex. -/
theorem pfaffianHomotopy_identities {R : Type*} [CommRing R]
    (B : Matrix (Fin 5) (Fin 5) R) (hd : ∀ i, B i i = 0)
    (hs : ∀ i j, B j i = -B i j) (k : Fin 5) :
    B * pfaffianHomotopyMatrix B k = pf5 B k • (1 : Matrix (Fin 5) (Fin 5) R) -
      Matrix.vecMulVec (Pi.single k 1) (pf5 B) ∧
    pfaffianHomotopyMatrix B k * B = pf5 B k • (1 : Matrix (Fin 5) (Fin 5) R) -
      Matrix.vecMulVec (pf5 B) (Pi.single k 1) := by
  have hleft : B * pfaffianHomotopyMatrix B k =
      pf5 B k • (1 : Matrix (Fin 5) (Fin 5) R) -
        Matrix.vecMulVec (Pi.single k 1) (pf5 B) := by
    ext i j
    change (∑ l, B i l * pfaffianHomotopyMatrix B k l j) = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    revert k i j
    refine fin5_cases ?_ ?_ ?_ ?_ ?_
    all_goals refine fin5_cases ?_ ?_ ?_ ?_ ?_
    all_goals refine fin5_cases ?_ ?_ ?_ ?_ ?_
    · change B 0 0 * (0) + (B 0 1 * (0) + (B 0 2 * (0) + (B 0 3 * (0) + (B 0 4 * (0) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 1 - 1 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd]; ring
    · change B 0 0 * (0) + (B 0 1 * (0) + (B 0 2 * (B 3 4) + (B 0 3 * (-B 2 4) + (B 0 4 * (B 2 3) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 1 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd]; ring
    · change B 0 0 * (0) + (B 0 1 * (-B 3 4) + (B 0 2 * (0) + (B 0 3 * (B 1 4) + (B 0 4 * (-B 1 3) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 1 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd]; ring
    · change B 0 0 * (0) + (B 0 1 * (B 2 4) + (B 0 2 * (-B 1 4) + (B 0 3 * (0) + (B 0 4 * (B 1 2) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 1 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd]; ring
    · change B 0 0 * (0) + (B 0 1 * (-B 2 3) + (B 0 2 * (B 1 3) + (B 0 3 * (-B 1 2) + (B 0 4 * (0) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 1 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd]; ring
    · change B 1 0 * (0) + (B 1 1 * (0) + (B 1 2 * (0) + (B 1 3 * (0) + (B 1 4 * (0) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (0) + (B 1 1 * (0) + (B 1 2 * (B 3 4) + (B 1 3 * (-B 2 4) + (B 1 4 * (B 2 3) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 1 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (0) + (B 1 1 * (-B 3 4) + (B 1 2 * (0) + (B 1 3 * (B 1 4) + (B 1 4 * (-B 1 3) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (0) + (B 1 1 * (B 2 4) + (B 1 2 * (-B 1 4) + (B 1 3 * (0) + (B 1 4 * (B 1 2) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (0) + (B 1 1 * (-B 2 3) + (B 1 2 * (B 1 3) + (B 1 3 * (-B 1 2) + (B 1 4 * (0) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 1]; ring
    · change B 2 0 * (0) + (B 2 1 * (0) + (B 2 2 * (0) + (B 2 3 * (0) + (B 2 4 * (0) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (0) + (B 2 1 * (0) + (B 2 2 * (B 3 4) + (B 2 3 * (-B 2 4) + (B 2 4 * (B 2 3) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (0) + (B 2 1 * (-B 3 4) + (B 2 2 * (0) + (B 2 3 * (B 1 4) + (B 2 4 * (-B 1 3) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 1 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (0) + (B 2 1 * (B 2 4) + (B 2 2 * (-B 1 4) + (B 2 3 * (0) + (B 2 4 * (B 1 2) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (0) + (B 2 1 * (-B 2 3) + (B 2 2 * (B 1 3) + (B 2 3 * (-B 1 2) + (B 2 4 * (0) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 3 0 * (0) + (B 3 1 * (0) + (B 3 2 * (0) + (B 3 3 * (0) + (B 3 4 * (0) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (0) + (B 3 1 * (0) + (B 3 2 * (B 3 4) + (B 3 3 * (-B 2 4) + (B 3 4 * (B 2 3) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (0) + (B 3 1 * (-B 3 4) + (B 3 2 * (0) + (B 3 3 * (B 1 4) + (B 3 4 * (-B 1 3) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (0) + (B 3 1 * (B 2 4) + (B 3 2 * (-B 1 4) + (B 3 3 * (0) + (B 3 4 * (B 1 2) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 1 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (0) + (B 3 1 * (-B 2 3) + (B 3 2 * (B 1 3) + (B 3 3 * (-B 1 2) + (B 3 4 * (0) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 4 0 * (0) + (B 4 1 * (0) + (B 4 2 * (0) + (B 4 3 * (0) + (B 4 4 * (0) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (0) + (B 4 1 * (0) + (B 4 2 * (B 3 4) + (B 4 3 * (-B 2 4) + (B 4 4 * (B 2 3) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (0) + (B 4 1 * (-B 3 4) + (B 4 2 * (0) + (B 4 3 * (B 1 4) + (B 4 4 * (-B 1 3) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (0) + (B 4 1 * (B 2 4) + (B 4 2 * (-B 1 4) + (B 4 3 * (0) + (B 4 4 * (B 1 2) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (0) + (B 4 1 * (-B 2 3) + (B 4 2 * (B 1 3) + (B 4 3 * (-B 1 2) + (B 4 4 * (0) + (0))))) = (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) * 1 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 0 0 * (0) + (B 0 1 * (0) + (B 0 2 * (-B 3 4) + (B 0 3 * (B 2 4) + (B 0 4 * (-B 2 3) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 1 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd]; ring
    · change B 0 0 * (0) + (B 0 1 * (0) + (B 0 2 * (0) + (B 0 3 * (0) + (B 0 4 * (0) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd]; ring
    · change B 0 0 * (B 3 4) + (B 0 1 * (0) + (B 0 2 * (0) + (B 0 3 * (-B 0 4) + (B 0 4 * (B 0 3) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd]; ring
    · change B 0 0 * (-B 2 4) + (B 0 1 * (0) + (B 0 2 * (B 0 4) + (B 0 3 * (0) + (B 0 4 * (-B 0 2) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd]; ring
    · change B 0 0 * (B 2 3) + (B 0 1 * (0) + (B 0 2 * (-B 0 3) + (B 0 3 * (B 0 2) + (B 0 4 * (0) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd]; ring
    · change B 1 0 * (0) + (B 1 1 * (0) + (B 1 2 * (-B 3 4) + (B 1 3 * (B 2 4) + (B 1 4 * (-B 2 3) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 1 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (0) + (B 1 1 * (0) + (B 1 2 * (0) + (B 1 3 * (0) + (B 1 4 * (0) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 1 - 1 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (B 3 4) + (B 1 1 * (0) + (B 1 2 * (0) + (B 1 3 * (-B 0 4) + (B 1 4 * (B 0 3) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 1 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (-B 2 4) + (B 1 1 * (0) + (B 1 2 * (B 0 4) + (B 1 3 * (0) + (B 1 4 * (-B 0 2) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 1 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (B 2 3) + (B 1 1 * (0) + (B 1 2 * (-B 0 3) + (B 1 3 * (B 0 2) + (B 1 4 * (0) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 1 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 1]; ring
    · change B 2 0 * (0) + (B 2 1 * (0) + (B 2 2 * (-B 3 4) + (B 2 3 * (B 2 4) + (B 2 4 * (-B 2 3) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (0) + (B 2 1 * (0) + (B 2 2 * (0) + (B 2 3 * (0) + (B 2 4 * (0) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (B 3 4) + (B 2 1 * (0) + (B 2 2 * (0) + (B 2 3 * (-B 0 4) + (B 2 4 * (B 0 3) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 1 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (-B 2 4) + (B 2 1 * (0) + (B 2 2 * (B 0 4) + (B 2 3 * (0) + (B 2 4 * (-B 0 2) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (B 2 3) + (B 2 1 * (0) + (B 2 2 * (-B 0 3) + (B 2 3 * (B 0 2) + (B 2 4 * (0) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 3 0 * (0) + (B 3 1 * (0) + (B 3 2 * (-B 3 4) + (B 3 3 * (B 2 4) + (B 3 4 * (-B 2 3) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (0) + (B 3 1 * (0) + (B 3 2 * (0) + (B 3 3 * (0) + (B 3 4 * (0) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (B 3 4) + (B 3 1 * (0) + (B 3 2 * (0) + (B 3 3 * (-B 0 4) + (B 3 4 * (B 0 3) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (-B 2 4) + (B 3 1 * (0) + (B 3 2 * (B 0 4) + (B 3 3 * (0) + (B 3 4 * (-B 0 2) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 1 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (B 2 3) + (B 3 1 * (0) + (B 3 2 * (-B 0 3) + (B 3 3 * (B 0 2) + (B 3 4 * (0) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 4 0 * (0) + (B 4 1 * (0) + (B 4 2 * (-B 3 4) + (B 4 3 * (B 2 4) + (B 4 4 * (-B 2 3) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (0) + (B 4 1 * (0) + (B 4 2 * (0) + (B 4 3 * (0) + (B 4 4 * (0) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (B 3 4) + (B 4 1 * (0) + (B 4 2 * (0) + (B 4 3 * (-B 0 4) + (B 4 4 * (B 0 3) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (-B 2 4) + (B 4 1 * (0) + (B 4 2 * (B 0 4) + (B 4 3 * (0) + (B 4 4 * (-B 0 2) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (B 2 3) + (B 4 1 * (0) + (B 4 2 * (-B 0 3) + (B 4 3 * (B 0 2) + (B 4 4 * (0) + (0))))) = (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) * 1 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 0 0 * (0) + (B 0 1 * (B 3 4) + (B 0 2 * (0) + (B 0 3 * (-B 1 4) + (B 0 4 * (B 1 3) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 1 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd]; ring
    · change B 0 0 * (-B 3 4) + (B 0 1 * (0) + (B 0 2 * (0) + (B 0 3 * (B 0 4) + (B 0 4 * (-B 0 3) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd]; ring
    · change B 0 0 * (0) + (B 0 1 * (0) + (B 0 2 * (0) + (B 0 3 * (0) + (B 0 4 * (0) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd]; ring
    · change B 0 0 * (B 1 4) + (B 0 1 * (-B 0 4) + (B 0 2 * (0) + (B 0 3 * (0) + (B 0 4 * (B 0 1) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd]; ring
    · change B 0 0 * (-B 1 3) + (B 0 1 * (B 0 3) + (B 0 2 * (0) + (B 0 3 * (-B 0 1) + (B 0 4 * (0) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd]; ring
    · change B 1 0 * (0) + (B 1 1 * (B 3 4) + (B 1 2 * (0) + (B 1 3 * (-B 1 4) + (B 1 4 * (B 1 3) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (-B 3 4) + (B 1 1 * (0) + (B 1 2 * (0) + (B 1 3 * (B 0 4) + (B 1 4 * (-B 0 3) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 1 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (0) + (B 1 1 * (0) + (B 1 2 * (0) + (B 1 3 * (0) + (B 1 4 * (0) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (B 1 4) + (B 1 1 * (-B 0 4) + (B 1 2 * (0) + (B 1 3 * (0) + (B 1 4 * (B 0 1) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (-B 1 3) + (B 1 1 * (B 0 3) + (B 1 2 * (0) + (B 1 3 * (-B 0 1) + (B 1 4 * (0) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 1]; ring
    · change B 2 0 * (0) + (B 2 1 * (B 3 4) + (B 2 2 * (0) + (B 2 3 * (-B 1 4) + (B 2 4 * (B 1 3) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 1 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (-B 3 4) + (B 2 1 * (0) + (B 2 2 * (0) + (B 2 3 * (B 0 4) + (B 2 4 * (-B 0 3) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 1 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (0) + (B 2 1 * (0) + (B 2 2 * (0) + (B 2 3 * (0) + (B 2 4 * (0) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 1 - 1 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (B 1 4) + (B 2 1 * (-B 0 4) + (B 2 2 * (0) + (B 2 3 * (0) + (B 2 4 * (B 0 1) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 1 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (-B 1 3) + (B 2 1 * (B 0 3) + (B 2 2 * (0) + (B 2 3 * (-B 0 1) + (B 2 4 * (0) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 1 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 3 0 * (0) + (B 3 1 * (B 3 4) + (B 3 2 * (0) + (B 3 3 * (-B 1 4) + (B 3 4 * (B 1 3) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (-B 3 4) + (B 3 1 * (0) + (B 3 2 * (0) + (B 3 3 * (B 0 4) + (B 3 4 * (-B 0 3) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (0) + (B 3 1 * (0) + (B 3 2 * (0) + (B 3 3 * (0) + (B 3 4 * (0) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (B 1 4) + (B 3 1 * (-B 0 4) + (B 3 2 * (0) + (B 3 3 * (0) + (B 3 4 * (B 0 1) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 1 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (-B 1 3) + (B 3 1 * (B 0 3) + (B 3 2 * (0) + (B 3 3 * (-B 0 1) + (B 3 4 * (0) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 4 0 * (0) + (B 4 1 * (B 3 4) + (B 4 2 * (0) + (B 4 3 * (-B 1 4) + (B 4 4 * (B 1 3) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (-B 3 4) + (B 4 1 * (0) + (B 4 2 * (0) + (B 4 3 * (B 0 4) + (B 4 4 * (-B 0 3) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (0) + (B 4 1 * (0) + (B 4 2 * (0) + (B 4 3 * (0) + (B 4 4 * (0) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (B 1 4) + (B 4 1 * (-B 0 4) + (B 4 2 * (0) + (B 4 3 * (0) + (B 4 4 * (B 0 1) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (-B 1 3) + (B 4 1 * (B 0 3) + (B 4 2 * (0) + (B 4 3 * (-B 0 1) + (B 4 4 * (0) + (0))))) = (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) * 1 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 0 0 * (0) + (B 0 1 * (-B 2 4) + (B 0 2 * (B 1 4) + (B 0 3 * (0) + (B 0 4 * (-B 1 2) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 1 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd]; ring
    · change B 0 0 * (B 2 4) + (B 0 1 * (0) + (B 0 2 * (-B 0 4) + (B 0 3 * (0) + (B 0 4 * (B 0 2) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd]; ring
    · change B 0 0 * (-B 1 4) + (B 0 1 * (B 0 4) + (B 0 2 * (0) + (B 0 3 * (0) + (B 0 4 * (-B 0 1) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd]; ring
    · change B 0 0 * (0) + (B 0 1 * (0) + (B 0 2 * (0) + (B 0 3 * (0) + (B 0 4 * (0) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd]; ring
    · change B 0 0 * (B 1 2) + (B 0 1 * (-B 0 2) + (B 0 2 * (B 0 1) + (B 0 3 * (0) + (B 0 4 * (0) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd]; ring
    · change B 1 0 * (0) + (B 1 1 * (-B 2 4) + (B 1 2 * (B 1 4) + (B 1 3 * (0) + (B 1 4 * (-B 1 2) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (B 2 4) + (B 1 1 * (0) + (B 1 2 * (-B 0 4) + (B 1 3 * (0) + (B 1 4 * (B 0 2) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 1 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (-B 1 4) + (B 1 1 * (B 0 4) + (B 1 2 * (0) + (B 1 3 * (0) + (B 1 4 * (-B 0 1) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (0) + (B 1 1 * (0) + (B 1 2 * (0) + (B 1 3 * (0) + (B 1 4 * (0) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (B 1 2) + (B 1 1 * (-B 0 2) + (B 1 2 * (B 0 1) + (B 1 3 * (0) + (B 1 4 * (0) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 1]; ring
    · change B 2 0 * (0) + (B 2 1 * (-B 2 4) + (B 2 2 * (B 1 4) + (B 2 3 * (0) + (B 2 4 * (-B 1 2) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (B 2 4) + (B 2 1 * (0) + (B 2 2 * (-B 0 4) + (B 2 3 * (0) + (B 2 4 * (B 0 2) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (-B 1 4) + (B 2 1 * (B 0 4) + (B 2 2 * (0) + (B 2 3 * (0) + (B 2 4 * (-B 0 1) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 1 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (0) + (B 2 1 * (0) + (B 2 2 * (0) + (B 2 3 * (0) + (B 2 4 * (0) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (B 1 2) + (B 2 1 * (-B 0 2) + (B 2 2 * (B 0 1) + (B 2 3 * (0) + (B 2 4 * (0) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 3 0 * (0) + (B 3 1 * (-B 2 4) + (B 3 2 * (B 1 4) + (B 3 3 * (0) + (B 3 4 * (-B 1 2) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 1 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (B 2 4) + (B 3 1 * (0) + (B 3 2 * (-B 0 4) + (B 3 3 * (0) + (B 3 4 * (B 0 2) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 1 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (-B 1 4) + (B 3 1 * (B 0 4) + (B 3 2 * (0) + (B 3 3 * (0) + (B 3 4 * (-B 0 1) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 1 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (0) + (B 3 1 * (0) + (B 3 2 * (0) + (B 3 3 * (0) + (B 3 4 * (0) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 1 - 1 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (B 1 2) + (B 3 1 * (-B 0 2) + (B 3 2 * (B 0 1) + (B 3 3 * (0) + (B 3 4 * (0) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 1 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 4 0 * (0) + (B 4 1 * (-B 2 4) + (B 4 2 * (B 1 4) + (B 4 3 * (0) + (B 4 4 * (-B 1 2) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (B 2 4) + (B 4 1 * (0) + (B 4 2 * (-B 0 4) + (B 4 3 * (0) + (B 4 4 * (B 0 2) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (-B 1 4) + (B 4 1 * (B 0 4) + (B 4 2 * (0) + (B 4 3 * (0) + (B 4 4 * (-B 0 1) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (0) + (B 4 1 * (0) + (B 4 2 * (0) + (B 4 3 * (0) + (B 4 4 * (0) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (B 1 2) + (B 4 1 * (-B 0 2) + (B 4 2 * (B 0 1) + (B 4 3 * (0) + (B 4 4 * (0) + (0))))) = (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) * 1 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 0 0 * (0) + (B 0 1 * (B 2 3) + (B 0 2 * (-B 1 3) + (B 0 3 * (B 1 2) + (B 0 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 1 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd]; ring
    · change B 0 0 * (-B 2 3) + (B 0 1 * (0) + (B 0 2 * (B 0 3) + (B 0 3 * (-B 0 2) + (B 0 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd]; ring
    · change B 0 0 * (B 1 3) + (B 0 1 * (-B 0 3) + (B 0 2 * (0) + (B 0 3 * (B 0 1) + (B 0 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd]; ring
    · change B 0 0 * (-B 1 2) + (B 0 1 * (B 0 2) + (B 0 2 * (-B 0 1) + (B 0 3 * (0) + (B 0 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd]; ring
    · change B 0 0 * (0) + (B 0 1 * (0) + (B 0 2 * (0) + (B 0 3 * (0) + (B 0 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd]; ring
    · change B 1 0 * (0) + (B 1 1 * (B 2 3) + (B 1 2 * (-B 1 3) + (B 1 3 * (B 1 2) + (B 1 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (-B 2 3) + (B 1 1 * (0) + (B 1 2 * (B 0 3) + (B 1 3 * (-B 0 2) + (B 1 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 1 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (B 1 3) + (B 1 1 * (-B 0 3) + (B 1 2 * (0) + (B 1 3 * (B 0 1) + (B 1 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (-B 1 2) + (B 1 1 * (B 0 2) + (B 1 2 * (-B 0 1) + (B 1 3 * (0) + (B 1 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 1]; ring
    · change B 1 0 * (0) + (B 1 1 * (0) + (B 1 2 * (0) + (B 1 3 * (0) + (B 1 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 1]; ring
    · change B 2 0 * (0) + (B 2 1 * (B 2 3) + (B 2 2 * (-B 1 3) + (B 2 3 * (B 1 2) + (B 2 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (-B 2 3) + (B 2 1 * (0) + (B 2 2 * (B 0 3) + (B 2 3 * (-B 0 2) + (B 2 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (B 1 3) + (B 2 1 * (-B 0 3) + (B 2 2 * (0) + (B 2 3 * (B 0 1) + (B 2 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 1 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (-B 1 2) + (B 2 1 * (B 0 2) + (B 2 2 * (-B 0 1) + (B 2 3 * (0) + (B 2 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 2 0 * (0) + (B 2 1 * (0) + (B 2 2 * (0) + (B 2 3 * (0) + (B 2 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 2, hs 1 2]; ring
    · change B 3 0 * (0) + (B 3 1 * (B 2 3) + (B 3 2 * (-B 1 3) + (B 3 3 * (B 1 2) + (B 3 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (-B 2 3) + (B 3 1 * (0) + (B 3 2 * (B 0 3) + (B 3 3 * (-B 0 2) + (B 3 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (B 1 3) + (B 3 1 * (-B 0 3) + (B 3 2 * (0) + (B 3 3 * (B 0 1) + (B 3 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (-B 1 2) + (B 3 1 * (B 0 2) + (B 3 2 * (-B 0 1) + (B 3 3 * (0) + (B 3 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 1 - 0 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 3 0 * (0) + (B 3 1 * (0) + (B 3 2 * (0) + (B 3 3 * (0) + (B 3 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 0 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 3, hs 1 3, hs 2 3]; ring
    · change B 4 0 * (0) + (B 4 1 * (B 2 3) + (B 4 2 * (-B 1 3) + (B 4 3 * (B 1 2) + (B 4 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 1 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (-B 2 3) + (B 4 1 * (0) + (B 4 2 * (B 0 3) + (B 4 3 * (-B 0 2) + (B 4 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 1 * (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3))
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (B 1 3) + (B 4 1 * (-B 0 3) + (B 4 2 * (0) + (B 4 3 * (B 0 1) + (B 4 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 1 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (-B 1 2) + (B 4 1 * (B 0 2) + (B 4 2 * (-B 0 1) + (B 4 3 * (0) + (B 4 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 0 - 1 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2))
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
    · change B 4 0 * (0) + (B 4 1 * (0) + (B 4 2 * (0) + (B 4 3 * (0) + (B 4 4 * (0) + (0))))) = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * 1 - 1 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)
      simp only [hd, hs 0 4, hs 1 4, hs 2 4, hs 3 4]; ring
  have hB : B.transpose = -B := by
    ext i j
    exact hs i j
  have hC : (pfaffianHomotopyMatrix B k).transpose = -pfaffianHomotopyMatrix B k := by
    ext i j
    change pfaffianHomotopyMatrix B k j i = -pfaffianHomotopyMatrix B k i j
    clear hleft
    revert k i j
    refine fin5_cases ?_ ?_ ?_ ?_ ?_
    all_goals refine fin5_cases ?_ ?_ ?_ ?_ ?_
    all_goals refine fin5_cases ?_ ?_ ?_ ?_ ?_
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (B 3 4) = -(-B 3 4); ring
    · change (-B 2 4) = -(B 2 4); ring
    · change (B 2 3) = -(-B 2 3); ring
    · change (0) = -(0); ring
    · change (-B 3 4) = -(B 3 4); ring
    · change (0) = -(0); ring
    · change (B 1 4) = -(-B 1 4); ring
    · change (-B 1 3) = -(B 1 3); ring
    · change (0) = -(0); ring
    · change (B 2 4) = -(-B 2 4); ring
    · change (-B 1 4) = -(B 1 4); ring
    · change (0) = -(0); ring
    · change (B 1 2) = -(-B 1 2); ring
    · change (0) = -(0); ring
    · change (-B 2 3) = -(B 2 3); ring
    · change (B 1 3) = -(-B 1 3); ring
    · change (-B 1 2) = -(B 1 2); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (-B 3 4) = -(B 3 4); ring
    · change (B 2 4) = -(-B 2 4); ring
    · change (-B 2 3) = -(B 2 3); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (B 3 4) = -(-B 3 4); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (-B 0 4) = -(B 0 4); ring
    · change (B 0 3) = -(-B 0 3); ring
    · change (-B 2 4) = -(B 2 4); ring
    · change (0) = -(0); ring
    · change (B 0 4) = -(-B 0 4); ring
    · change (0) = -(0); ring
    · change (-B 0 2) = -(B 0 2); ring
    · change (B 2 3) = -(-B 2 3); ring
    · change (0) = -(0); ring
    · change (-B 0 3) = -(B 0 3); ring
    · change (B 0 2) = -(-B 0 2); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (B 3 4) = -(-B 3 4); ring
    · change (0) = -(0); ring
    · change (-B 1 4) = -(B 1 4); ring
    · change (B 1 3) = -(-B 1 3); ring
    · change (-B 3 4) = -(B 3 4); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (B 0 4) = -(-B 0 4); ring
    · change (-B 0 3) = -(B 0 3); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (B 1 4) = -(-B 1 4); ring
    · change (-B 0 4) = -(B 0 4); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (B 0 1) = -(-B 0 1); ring
    · change (-B 1 3) = -(B 1 3); ring
    · change (B 0 3) = -(-B 0 3); ring
    · change (0) = -(0); ring
    · change (-B 0 1) = -(B 0 1); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (-B 2 4) = -(B 2 4); ring
    · change (B 1 4) = -(-B 1 4); ring
    · change (0) = -(0); ring
    · change (-B 1 2) = -(B 1 2); ring
    · change (B 2 4) = -(-B 2 4); ring
    · change (0) = -(0); ring
    · change (-B 0 4) = -(B 0 4); ring
    · change (0) = -(0); ring
    · change (B 0 2) = -(-B 0 2); ring
    · change (-B 1 4) = -(B 1 4); ring
    · change (B 0 4) = -(-B 0 4); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (-B 0 1) = -(B 0 1); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (B 1 2) = -(-B 1 2); ring
    · change (-B 0 2) = -(B 0 2); ring
    · change (B 0 1) = -(-B 0 1); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (B 2 3) = -(-B 2 3); ring
    · change (-B 1 3) = -(B 1 3); ring
    · change (B 1 2) = -(-B 1 2); ring
    · change (0) = -(0); ring
    · change (-B 2 3) = -(B 2 3); ring
    · change (0) = -(0); ring
    · change (B 0 3) = -(-B 0 3); ring
    · change (-B 0 2) = -(B 0 2); ring
    · change (0) = -(0); ring
    · change (B 1 3) = -(-B 1 3); ring
    · change (-B 0 3) = -(B 0 3); ring
    · change (0) = -(0); ring
    · change (B 0 1) = -(-B 0 1); ring
    · change (0) = -(0); ring
    · change (-B 1 2) = -(B 1 2); ring
    · change (B 0 2) = -(-B 0 2); ring
    · change (-B 0 1) = -(B 0 1); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
    · change (0) = -(0); ring
  have ht := congrArg Matrix.transpose hleft
  rw [Matrix.transpose_mul, hB, hC, neg_mul_neg, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_vecMulVec] at ht
  exact ⟨hleft, ht⟩

/-- The cofactor identities acting on vectors in the Pfaffian complex. -/
theorem pfaffianHomotopy_mulVec {R : Type*} [CommRing R]
    (B : Matrix (Fin 5) (Fin 5) R) (hd : ∀ i, B i i = 0)
    (hs : ∀ i j, B j i = -B i j) (k : Fin 5) (v : Fin 5 → R) :
    B.mulVec ((pfaffianHomotopyMatrix B k).mulVec v) =
      pf5 B k • v - Pi.single k (pfRow B v) ∧
    (pfaffianHomotopyMatrix B k).mulVec (B.mulVec v) =
      pf5 B k • v - pfCol B (v k) := by
  constructor
  · rw [Matrix.mulVec_mulVec, (pfaffianHomotopy_identities B hd hs k).1,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    congr 1
    ext i
    by_cases hi : i = k
    · subst i
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, pfRow]
    · simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Pi.single_apply, hi]
  · rw [Matrix.mulVec_mulVec, (pfaffianHomotopy_identities B hd hs k).2,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    congr 1
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Pi.single_apply,
      pfCol, mul_comm]

/-- A unit maximal Pfaffian makes the Buchsbaum--Eisenbud complex exact. -/
theorem pfaffianComplex_exact_of_isUnit {R : Type*} [CommRing R]
    (B : Matrix (Fin 5) (Fin 5) R) (hd : ∀ i, B i i = 0)
    (hs : ∀ i j, B j i = -B i j) (k : Fin 5) (hk : IsUnit (pf5 B k)) :
    Function.Surjective (pfRow B) ∧
    Function.Exact B.mulVecLin (pfRow B) ∧
    Function.Exact (pfCol B) B.mulVecLin ∧
    Function.Injective (pfCol B) := by
  obtain ⟨u, hu⟩ := hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨Pi.single k ((↑u⁻¹ : R) * a), ?_⟩
    simp [pfRow, Pi.single_apply, ← hu, ← mul_assoc]
  · apply LinearMap.exact_of_comp_of_mem_range
      (LinearMap.ext (pfRow_skew B hd hs))
    intro v hv
    have h := (pfaffianHomotopy_mulVec B hd hs k v).1
    rw [hv, Pi.single_zero, sub_zero] at h
    refine ⟨(↑u⁻¹ : R) • (pfaffianHomotopyMatrix B k).mulVec v, ?_⟩
    change B.mulVec ((↑u⁻¹ : R) • (pfaffianHomotopyMatrix B k).mulVec v) = v
    rw [Matrix.mulVec_smul, h, ← hu, smul_smul, Units.inv_mul, one_smul]
  · apply LinearMap.exact_of_comp_of_mem_range
      (LinearMap.ext (skew_pfCol B hd hs))
    intro v hv
    have h := (pfaffianHomotopy_mulVec B hd hs k v).2
    change B.mulVec v = 0 at hv
    rw [hv, Matrix.mulVec_zero] at h
    have h' : (u : R) • v = pfCol B (v k) := by
      rw [hu]
      exact sub_eq_zero.mp h.symm
    refine ⟨(↑u⁻¹ : R) * v k, ?_⟩
    change pfCol B ((↑u⁻¹ : R) • v k) = v
    rw [map_smul, ← h', smul_smul, Units.inv_mul, one_smul]
  · intro a b h
    have h' : a * pf5 B k = b * pf5 B k := congrFun h k
    have h'' := congrArg (fun z : R ↦ z * (↑u⁻¹ : R)) h'
    simpa only [← hu, mul_assoc, Units.mul_inv, mul_one] using h''

/-- On a unit Pfaffian open, tensoring with the quadric Koszul complex preserves
exactness, including both ends of the complex. -/
theorem curveComplex_exact_of_pfaffian_isUnit {R : Type*} [CommRing R]
    (B : Matrix (Fin 5) (Fin 5) R) (hd : ∀ i, B i i = 0)
    (hs : ∀ i j, B j i = -B i j) (q : R)
    (k : Fin 5) (hk : IsUnit (pf5 B k)) :
    Function.Surjective (curveD1 B q) ∧
    Function.Exact (curveD2 B q) (curveD1 B q) ∧
    Function.Exact (curveD3 B q) (curveD2 B q) ∧
    Function.Exact (curveD4 B q) (curveD3 B q) ∧
    Function.Injective (curveD4 B q) := by
  obtain ⟨hrow, hB, hcol, hinj⟩ := pfaffianComplex_exact_of_isUnit B hd hs k hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨v, hv⟩ := hrow a
    refine ⟨(v, 0), ?_⟩
    change pfRow B v + q * 0 = a
    simpa only [mul_zero, add_zero] using hv
  · apply LinearMap.exact_of_comp_of_mem_range (curveD1_D2 B hd hs q)
    rintro ⟨v, a⟩ h
    change pfRow B v + q * a = 0 at h
    obtain ⟨w, hw⟩ := hrow (-a)
    have hr : pfRow B (v - q • w) = 0 := by
      rw [map_sub, map_smul, hw]
      simpa only [smul_eq_mul, mul_neg, sub_neg_eq_add] using h
    obtain ⟨z, hz⟩ := (hB (v - q • w)).mp hr
    refine ⟨(z, w), ?_⟩
    apply Prod.ext
    · change B.mulVec z + q • w = v
      rw [show B.mulVec z = v - q • w from hz, sub_add_cancel]
    · change -pfRow B w = a
      rw [hw, neg_neg]
  · apply LinearMap.exact_of_comp_of_mem_range (curveD2_D3 B hd hs q)
    rintro ⟨v, w⟩ h
    have hv : B.mulVec v + q • w = 0 := congrArg Prod.fst h
    have hw : pfRow B w = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
    obtain ⟨z, hz⟩ := (hB w).mp hw
    have hr : B.mulVec (v + q • z) = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, show B.mulVec z = w from hz]
      exact hv
    obtain ⟨a, ha⟩ := (hcol (v + q • z)).mp hr
    refine ⟨(a, z), ?_⟩
    apply Prod.ext
    · change pfCol B a - q • z = v
      rw [ha, add_sub_cancel_right]
    · exact hz
  · apply LinearMap.exact_of_comp_of_mem_range (curveD3_D4 B hd hs q)
    rintro ⟨a, v⟩ h
    have ha : pfCol B a - q • v = 0 := congrArg Prod.fst h
    have hv : B.mulVec v = 0 := congrArg Prod.snd h
    obtain ⟨b, hb⟩ := (hcol v).mp hv
    have hab : a = q * b := by
      apply hinj
      change pfCol B a = pfCol B (q • b)
      rw [map_smul, hb]
      exact sub_eq_zero.mp ha
    exact ⟨b, Prod.ext hab.symm hb⟩
  · intro a b h
    exact hinj (congrArg Prod.snd h)

/-- Every maximal Pfaffian sends positive-degree cycles to boundaries, without
inverting that Pfaffian. At the left end it annihilates the kernel. -/
theorem curveComplex_pfaffian_smul_boundaries {R : Type*} [CommRing R]
    (B : Matrix (Fin 5) (Fin 5) R) (hd : ∀ i, B i i = 0)
    (hs : ∀ i j, B j i = -B i j) (q : R) (k : Fin 5) :
    (∀ z, curveD1 B q z = 0 → pf5 B k • z ∈ LinearMap.range (curveD2 B q)) ∧
    (∀ z, curveD2 B q z = 0 → pf5 B k • z ∈ LinearMap.range (curveD3 B q)) ∧
    (∀ z, curveD3 B q z = 0 → pf5 B k • z ∈ LinearMap.range (curveD4 B q)) ∧
    (∀ a, curveD4 B q a = 0 → pf5 B k * a = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨v, a⟩ h
    change pfRow B v + q * a = 0 at h
    refine ⟨((pfaffianHomotopyMatrix B k).mulVec v, -Pi.single k a), ?_⟩
    apply Prod.ext
    · change B.mulVec ((pfaffianHomotopyMatrix B k).mulVec v) +
        q • (-Pi.single k a) = pf5 B k • v
      rw [(pfaffianHomotopy_mulVec B hd hs k v).1, smul_neg,
        ← sub_eq_add_neg, sub_sub, ← Pi.single_smul]
      change pf5 B k • v - (Pi.single k (pfRow B v) + Pi.single k (q * a)) = _
      rw [← Pi.single_add, h, Pi.single_zero, sub_zero]
    · change -pfRow B (-Pi.single k a) = pf5 B k * a
      rw [map_neg, neg_neg]
      simp [pfRow, Pi.single_apply]
  · rintro ⟨v, w⟩ h
    have hv : B.mulVec v + q • w = 0 := congrArg Prod.fst h
    have hw : pfRow B w = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
    refine ⟨(v k, (pfaffianHomotopyMatrix B k).mulVec w), ?_⟩
    apply Prod.ext
    · have hc := (pfaffianHomotopy_mulVec B hd hs k v).2
      rw [eq_neg_of_add_eq_zero_left hv, Matrix.mulVec_neg, Matrix.mulVec_smul] at hc
      change pfCol B (v k) - q • (pfaffianHomotopyMatrix B k).mulVec w = pf5 B k • v
      rw [sub_eq_add_neg, hc]
      abel
    · change B.mulVec ((pfaffianHomotopyMatrix B k).mulVec w) = pf5 B k • w
      rw [(pfaffianHomotopy_mulVec B hd hs k w).1, hw, Pi.single_zero, sub_zero]
  · rintro ⟨a, v⟩ h
    have ha : pfCol B a - q • v = 0 := congrArg Prod.fst h
    have hv : B.mulVec v = 0 := congrArg Prod.snd h
    refine ⟨v k, ?_⟩
    apply Prod.ext
    · have ha' : a * pf5 B k = q * v k := congrFun (sub_eq_zero.mp ha) k
      change q * v k = pf5 B k * a
      exact ha'.symm.trans (mul_comm a (pf5 B k))
    · have hc := (pfaffianHomotopy_mulVec B hd hs k v).2
      rw [hv, Matrix.mulVec_zero] at hc
      exact (sub_eq_zero.mp hc.symm).symm
  · intro a h
    have h' : a * pf5 B k = 0 := congrFun (congrArg Prod.snd h) k
    simpa only [mul_comm] using h'

/-- The quadric also sends all positive-degree cycles to boundaries and
annihilates the leftmost kernel, without a unit hypothesis. -/
theorem curveComplex_quadric_smul_boundaries {R : Type*} [CommRing R]
    (B : Matrix (Fin 5) (Fin 5) R) (q : R) :
    (∀ z, curveD1 B q z = 0 → q • z ∈ LinearMap.range (curveD2 B q)) ∧
    (∀ z, curveD2 B q z = 0 → q • z ∈ LinearMap.range (curveD3 B q)) ∧
    (∀ z, curveD3 B q z = 0 → q • z ∈ LinearMap.range (curveD4 B q)) ∧
    (∀ a, curveD4 B q a = 0 → q * a = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨v, a⟩ h
    change pfRow B v + q * a = 0 at h
    refine ⟨(0, v), ?_⟩
    apply Prod.ext
    · change B.mulVec 0 + q • v = q • v
      simp
    · exact (eq_neg_of_add_eq_zero_right h).symm
  · rintro ⟨v, w⟩ h
    have hv : B.mulVec v + q • w = 0 := congrArg Prod.fst h
    refine ⟨(0, -v), ?_⟩
    apply Prod.ext
    · change pfCol B 0 - q • (-v) = q • v
      simp
    · change B.mulVec (-v) = q • w
      rw [Matrix.mulVec_neg]
      exact (eq_neg_of_add_eq_zero_right hv).symm
  · rintro ⟨a, v⟩ h
    have ha : pfCol B a - q • v = 0 := congrArg Prod.fst h
    exact ⟨a, Prod.ext rfl (sub_eq_zero.mp ha)⟩
  · intro a h
    exact congrArg Prod.fst h

/-- Scalars sending the kernel of the second map into the image of the first. -/
def cycleBoundaryIdeal {R L M N : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : L →ₗ[R] M) (g : M →ₗ[R] N) : Ideal R where
  carrier := {r | ∀ z, g z = 0 → r • z ∈ LinearMap.range f}
  zero_mem' := by
    intro z _
    simpa only [zero_smul] using (LinearMap.range f).zero_mem
  add_mem' := by
    intro a b ha hb z hz
    rw [add_smul]
    exact (LinearMap.range f).add_mem (ha z hz) (hb z hz)
  smul_mem' := by
    intro a r hr z hz
    change (a * r) • z ∈ LinearMap.range f
    rw [mul_smul]
    exact (LinearMap.range f).smul_mem a (hr z hz)

/-- It suffices to check the six curve equations to annihilate cycles modulo boundaries. -/
theorem curveIdeal_le_cycleBoundaryIdeal {R L M N : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (B : Matrix (Fin 5) (Fin 5) R) (q : R) (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hp : ∀ k, pf5 B k ∈ cycleBoundaryIdeal f g)
    (hq : q ∈ cycleBoundaryIdeal f g) : curveIdeal B q ≤ cycleBoundaryIdeal f g := by
  apply sup_le
  · rw [surfaceIdeal, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact hp k
  · rw [Ideal.span_le]
    rintro _ rfl
    exact hq

/-- The defining ideal annihilates every positive homology module of the curve complex. -/
theorem curveComplex_ideal_smul_boundaries {R : Type*} [CommRing R]
    (B : Matrix (Fin 5) (Fin 5) R) (hd : ∀ i, B i i = 0)
    (hs : ∀ i j, B j i = -B i j) (q : R) {r : R} (hr : r ∈ curveIdeal B q) :
    (∀ z, curveD1 B q z = 0 → r • z ∈ LinearMap.range (curveD2 B q)) ∧
    (∀ z, curveD2 B q z = 0 → r • z ∈ LinearMap.range (curveD3 B q)) ∧
    (∀ z, curveD3 B q z = 0 → r • z ∈ LinearMap.range (curveD4 B q)) ∧
    (∀ a, curveD4 B q a = 0 → r * a = 0) := by
  have hp := curveComplex_pfaffian_smul_boundaries B hd hs q
  have hq := curveComplex_quadric_smul_boundaries B q
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact curveIdeal_le_cycleBoundaryIdeal B q _ _ (fun k ↦ (hp k).1) hq.1 hr
  · exact curveIdeal_le_cycleBoundaryIdeal B q _ _ (fun k ↦ (hp k).2.1) hq.2.1 hr
  · exact curveIdeal_le_cycleBoundaryIdeal B q _ _ (fun k ↦ (hp k).2.2.1) hq.2.2.1 hr
  · have ht : curveIdeal B q ≤ cycleBoundaryIdeal (0 : R →ₗ[R] R) (curveD4 B q) := by
      apply curveIdeal_le_cycleBoundaryIdeal B q
      · intro k a ha
        simpa only [LinearMap.range_zero, Submodule.mem_bot, smul_eq_mul] using (hp k).2.2.2 a ha
      · intro a ha
        simpa only [LinearMap.range_zero, Submodule.mem_bot, smul_eq_mul] using hq.2.2.2 a ha
    intro a ha
    simpa only [LinearMap.range_zero, Submodule.mem_bot, smul_eq_mul] using ht hr a ha

/-- Signed Pfaffians commute with arbitrary changes of coefficient ring. -/
theorem pf5_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (B : Matrix (Fin 5) (Fin 5) R) (k : Fin 5) :
    pf5 (fun i j ↦ f (B i j)) k = f (pf5 B k) := by
  fin_cases k <;> simp [pf5]

/-- Reduction modulo 109 followed by the two seed hyperplane substitutions. -/
def seedEliminate109 : QcrSeedTrace.S6 ℤ →+* QcrSeedTrace.S4 QcrSeedTrace.k :=
  QcrSeedTrace.eliminate.toRingHom.comp (MvPolynomial.map (Int.castRingHom QcrSeedTrace.k))

/-- The alternating seed matrix after eliminating the two hyperplanes. -/
def seedB4 : Matrix (Fin 5) (Fin 5) (QcrSeedTrace.S4 QcrSeedTrace.k) :=
  fun i j ↦ seedEliminate109 (seedB i j)

def seedQ4 : QcrSeedTrace.S4 QcrSeedTrace.k := seedEliminate109 seedQ

theorem seedB4_diag (i : Fin 5) : seedB4 i i = 0 := by
  change seedEliminate109 (familyB tinySeedZ i i) = 0
  rw [familyB_diag, map_zero]

theorem seedB4_skew (i j : Fin 5) : seedB4 j i = -seedB4 i j := by
  change seedEliminate109 (familyB tinySeedZ j i) = -seedEliminate109 (familyB tinySeedZ i j)
  rw [familyB_skew, map_neg]

/-- The eliminated curve complex has precisely the certified Artinian ideal. -/
theorem seedB4_curveIdeal : curveIdeal seedB4 seedQ4 = QcrSeedTrace.seedIdeal4 := by
  have he (k : Fin 5) : pf5 seedB4 k = QcrSeedTrace.seedGenerators4 k.castSucc := by
    change pf5 (fun i j ↦ seedEliminate109 (seedB i j)) k = _
    rw [pf5_map]
    fin_cases k <;> rfl
  rw [QcrSeedTrace.seedIdeal4_eq]
  apply le_antisymm
  · apply sup_le
    · rw [surfaceIdeal, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [he]
      exact Ideal.subset_span ⟨k.castSucc, rfl⟩
    · rw [Ideal.span_le]
      rintro _ rfl
      exact Ideal.subset_span ⟨5, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hp (k : Fin 5) : pf5 seedB4 k ∈ curveIdeal seedB4 seedQ4 :=
      Ideal.mem_sup_left (Ideal.subset_span ⟨k, rfl⟩)
    have hq : seedQ4 ∈ curveIdeal seedB4 seedQ4 :=
      Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    fin_cases i
    · change QcrSeedTrace.seedGenerators4 (Fin.castSucc (0 : Fin 5)) ∈ _
      rw [← he]
      exact hp 0
    · change QcrSeedTrace.seedGenerators4 (Fin.castSucc (1 : Fin 5)) ∈ _
      rw [← he]
      exact hp 1
    · change QcrSeedTrace.seedGenerators4 (Fin.castSucc (2 : Fin 5)) ∈ _
      rw [← he]
      exact hp 2
    · change QcrSeedTrace.seedGenerators4 (Fin.castSucc (3 : Fin 5)) ∈ _
      rw [← he]
      exact hp 3
    · change QcrSeedTrace.seedGenerators4 (Fin.castSucc (4 : Fin 5)) ∈ _
      rw [← he]
      exact hp 4
    · exact hq

/-- Each ninth coordinate power belongs to the certified Artinian ideal. -/
theorem seed_X_pow_nine_mem (i : Fin 4) :
    (MvPolynomial.X i : QcrSeedTrace.S4 QcrSeedTrace.k) ^ 9 ∈ QcrSeedTrace.seedIdeal4 := by
  let a : QcrSeedTrace.E4 :=
    (if i = 0 then 9 else 0, if i = 1 then 9 else 0,
      if i = 2 then 9 else 0, if i = 3 then 9 else 0)
  have ha : 9 ≤ QcrSeedTrace.totalExp a := by
    fin_cases i <;> norm_num [a, QcrSeedTrace.totalExp]
  have he : QcrSeedTrace.exp4 a = Finsupp.single i 9 := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [a, QcrSeedTrace.exp4]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h := QcrSeedTrace.artinianMonomial_zero_above a ha
  simpa only [QcrSeedTrace.artinianMonomial, he, ← MvPolynomial.X_pow_eq_monomial,
    Ideal.Quotient.mkₐ_eq_mk] using h

/-- Every ninth coordinate power sends seed cycles to boundaries in all positive degrees. -/
theorem seedCurveComplex_X_pow_nine_boundaries (i : Fin 4) :
    let r : QcrSeedTrace.S4 QcrSeedTrace.k := MvPolynomial.X i ^ 9
    (∀ z, curveD1 seedB4 seedQ4 z = 0 → r • z ∈ LinearMap.range (curveD2 seedB4 seedQ4)) ∧
    (∀ z, curveD2 seedB4 seedQ4 z = 0 → r • z ∈ LinearMap.range (curveD3 seedB4 seedQ4)) ∧
    (∀ z, curveD3 seedB4 seedQ4 z = 0 → r • z ∈ LinearMap.range (curveD4 seedB4 seedQ4)) ∧
    (∀ a, curveD4 seedB4 seedQ4 a = 0 → r * a = 0) :=
  curveComplex_ideal_smul_boundaries seedB4 seedB4_diag seedB4_skew seedQ4
    (seedB4_curveIdeal ▸ seed_X_pow_nine_mem i)

end PfaffianOpenExactness

section DepthAcyclicity

/-- Positive depth excludes a nonzero element annihilated by the ideal. -/
theorem eq_zero_of_positive_depth {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (I : Ideal R)
    (hd : 0 < ModuleCat.depth (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R M))
    (x : M) (hx : ∀ r ∈ I, r • x = 0) : x = 0 := by
  have : Subsingleton ((R ⧸ I) →ₗ[R] M) := by
    apply not_nontrivial_iff_subsingleton.mp
    intro hn
    have hz := (ModuleCat.depth_eq_zero_iff_nontrivial_linearMap
      (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R M)).mpr hn
    exact (ne_of_gt hd) hz
  let f : (R ⧸ I) →ₗ[R] M := I.liftQ (LinearMap.toSpanSingleton R M x) (by
    intro r hr
    exact hx r hr)
  have hf : f = 0 := Subsingleton.elim _ _
  have h := LinearMap.congr_fun hf (Ideal.Quotient.mk I 1)
  change (1 : R) • x = 0 at h
  simpa only [one_smul] using h

/-- Ideal-annihilated homology vanishes when the preceding cokernel has positive depth. -/
theorem exact_of_positive_coker_depth {R L M N : Type} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (I : Ideal R) (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hgf : g.comp f = 0) (hI : I ≤ cycleBoundaryIdeal f g)
    (hd : 0 < ModuleCat.depth (ModuleCat.of R (R ⧸ I))
      (ModuleCat.of R (M ⧸ LinearMap.range f))) : Function.Exact f g := by
  intro z
  constructor
  · intro hz
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mp
    apply eq_zero_of_positive_depth I hd
    intro r hr
    change r • (LinearMap.range f).mkQ z = 0
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mpr (hI hr z hz)
  · rintro ⟨x, rfl⟩
    exact LinearMap.congr_fun hgf x

/-- The depth inequality for the cokernel of an injection, in linear-map form. -/
theorem depth_coker_of_injective {R L M : Type} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    (I : Ideal R) (f : L →ₗ[R] M) (hf : Function.Injective f) :
    ModuleCat.depth (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R M) ⊓
        (ModuleCat.depth (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R L) - 1) ≤
      ModuleCat.depth (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (M ⧸ LinearMap.range f)) := by
  let S := ModuleCat.shortComplexOfCompEqZero f (LinearMap.range f).mkQ
    f.exact_map_mkQ_range.linearMap_comp_eq_zero
  have hS := ModuleCat.shortComplex_shortExact S f.exact_map_mkQ_range hf
    (Submodule.mkQ_surjective _)
  exact ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
    (ModuleCat.of R (R ⧸ I)) S hS

/-- One descent step in the depth proof of acyclicity. -/
theorem exact_and_next_coker_depth {R L M N : Type} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (I : Ideal R) (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hgf : g.comp f = 0) (hI : I ≤ cycleBoundaryIdeal f g) (n : ℕ)
    (hM : (n + 2 : ℕ) ≤ ModuleCat.depth (ModuleCat.of R (R ⧸ I))
      (ModuleCat.of R (M ⧸ LinearMap.range f)))
    (hN : (n + 1 : ℕ) ≤ ModuleCat.depth (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R N)) :
    Function.Exact f g ∧
    (n + 1 : ℕ) ≤ ModuleCat.depth (ModuleCat.of R (R ⧸ I))
      (ModuleCat.of R (N ⧸ LinearMap.range g)) := by
  have hex : Function.Exact f g := exact_of_positive_coker_depth I f g hgf hI
    (lt_of_lt_of_le (by exact_mod_cast Nat.zero_lt_succ (n + 1)) hM)
  refine ⟨hex, ?_⟩
  let g' := (LinearMap.range f).liftQ g (LinearMap.range_le_ker_iff.mpr hgf)
  have hg' : Function.Injective g' := LinearMap.ker_eq_bot.mp
    ((LinearMap.range f).ker_liftQ_eq_bot g _ (by
      intro z hz
      exact (hex z).mp hz))
  have hd := depth_coker_of_injective I g' hg'
  have hr : LinearMap.range g' = LinearMap.range g := Submodule.range_liftQ _ _ _
  rw [hr] at hd
  apply le_trans (le_inf hN ?_) hd
  calc
    ((n + 1 : ℕ) : ℕ∞) = ((n + 2 : ℕ) : ℕ∞) - 1 := by norm_cast
    _ ≤ _ := tsub_le_tsub_right hM 1

/-- Four-step acyclicity from depth and annihilation of positive homology.
The depth bounds are the only local-algebra input. -/
theorem fourStep_exact_of_depth {R F₀ F₁ F₂ F₃ F₄ : Type} [CommRing R]
    [AddCommGroup F₀] [Module R F₀] [AddCommGroup F₁] [Module R F₁]
    [AddCommGroup F₂] [Module R F₂] [AddCommGroup F₃] [Module R F₃]
    [AddCommGroup F₄] [Module R F₄] (I : Ideal R)
    (d₁ : F₁ →ₗ[R] F₀) (d₂ : F₂ →ₗ[R] F₁)
    (d₃ : F₃ →ₗ[R] F₂) (d₄ : F₄ →ₗ[R] F₃)
    (h₁₂ : d₁.comp d₂ = 0) (h₂₃ : d₂.comp d₃ = 0) (h₃₄ : d₃.comp d₄ = 0)
    (hI₁ : I ≤ cycleBoundaryIdeal d₂ d₁) (hI₂ : I ≤ cycleBoundaryIdeal d₃ d₂)
    (hI₃ : I ≤ cycleBoundaryIdeal d₄ d₃)
    (hI₄ : ∀ r ∈ I, ∀ z, d₄ z = 0 → r • z = 0)
    (h₁ : 1 ≤ ModuleCat.depth (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R F₁))
    (h₂ : 2 ≤ ModuleCat.depth (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R F₂))
    (h₃ : 3 ≤ ModuleCat.depth (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R F₃))
    (h₄ : 4 ≤ ModuleCat.depth (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R F₄)) :
    Function.Exact d₂ d₁ ∧ Function.Exact d₃ d₂ ∧ Function.Exact d₄ d₃ ∧
      Function.Injective d₄ := by
  have hi : Function.Injective d₄ := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro z hz
    exact eq_zero_of_positive_depth I (lt_of_lt_of_le (by norm_num) h₄) z
      (fun r hr ↦ hI₄ r hr z hz)))
  have hQ₃ : 3 ≤ ModuleCat.depth (ModuleCat.of R (R ⧸ I))
      (ModuleCat.of R (F₃ ⧸ LinearMap.range d₄)) := by
    apply le_trans (le_inf h₃ ?_) (depth_coker_of_injective I d₄ hi)
    calc
      (3 : ℕ∞) = (4 : ℕ∞) - 1 := ENat.natCast_sub 4 1
      _ ≤ _ := tsub_le_tsub_right h₄ 1
  obtain ⟨he₃, hQ₂⟩ := exact_and_next_coker_depth I d₄ d₃ h₃₄ hI₃ 1 hQ₃ h₂
  obtain ⟨he₂, hQ₁⟩ := exact_and_next_coker_depth I d₃ d₂ h₂₃ hI₂ 0 hQ₂ h₁
  exact ⟨exact_of_positive_coker_depth I d₂ d₁ h₁₂ hI₁
    (lt_of_lt_of_le (by norm_num) hQ₁), he₂, he₃, hi⟩

/-- A new polynomial variable remains regular after killing any other variables. -/
theorem coordinate_isSMulRegular_quotient {k σ : Type*} [CommRing k]
    (s : Set σ) (i : σ) (hi : i ∉ s) :
    IsSMulRegular (MvPolynomial σ k ⧸ Ideal.span ((MvPolynomial.X (R := k)) '' s))
      (MvPolynomial.X i : MvPolynomial σ k) := by
  classical
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro p hp
  change MvPolynomial.X i * p ∈ Ideal.span ((MvPolynomial.X (R := k)) '' s) at hp
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  have hm' : Finsupp.single i 1 + m ∈ (MvPolynomial.X i * p).support := by
    simpa only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul] using hm
  obtain ⟨j, hj, he⟩ := MvPolynomial.mem_ideal_span_X_image.mp hp _ hm'
  have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
  exact ⟨j, hj, by simpa [Finsupp.single_apply, Ne.symm hji] using he⟩

/-- List form of regularity of a variable modulo other coordinate variables. -/
theorem coordinate_isSMulRegular_quotient_list {k σ : Type*} [CommRing k]
    (l : List σ) (i : σ) (hi : i ∉ l) :
    IsSMulRegular (MvPolynomial σ k ⧸ Ideal.ofList (l.map (MvPolynomial.X (R := k))))
      (MvPolynomial.X i : MvPolynomial σ k) := by
  have he : Ideal.ofList (l.map (MvPolynomial.X (R := k))) =
      Ideal.span ((MvPolynomial.X (R := k)) '' {j | j ∈ l}) := by
    apply congrArg Ideal.span
    ext p
    constructor
    · intro h
      obtain ⟨j, hj, he⟩ := List.mem_map.mp h
      exact ⟨j, hj, he⟩
    · rintro ⟨j, hj, rfl⟩
      exact List.mem_map.mpr ⟨j, hj, rfl⟩
  rw [he]
  exact coordinate_isSMulRegular_quotient _ i hi

/-- The four coordinate variables form a weakly regular sequence over any coefficient ring. -/
theorem four_coordinates_weaklyRegular (k : Type*) [CommRing k] :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 4) k)
      [(MvPolynomial.X 0 : MvPolynomial (Fin 4) k), MvPolynomial.X 1,
        MvPolynomial.X 2, MvPolynomial.X 3] := by
  constructor
  intro i hi
  have hi' : i < 4 := hi
  interval_cases i
  all_goals rw [Ideal.smul_eq_mul, Ideal.mul_top]
  · change IsSMulRegular (MvPolynomial (Fin 4) k ⧸
      Ideal.ofList (([] : List (Fin 4)).map (MvPolynomial.X (R := k)))) (MvPolynomial.X 0)
    exact coordinate_isSMulRegular_quotient_list [] 0 (by simp)
  · change IsSMulRegular (MvPolynomial (Fin 4) k ⧸
      Ideal.ofList ([0].map (MvPolynomial.X (R := k)))) (MvPolynomial.X 1)
    exact coordinate_isSMulRegular_quotient_list [0] 1 (by decide)
  · change IsSMulRegular (MvPolynomial (Fin 4) k ⧸
      Ideal.ofList ([0, 1].map (MvPolynomial.X (R := k)))) (MvPolynomial.X 2)
    exact coordinate_isSMulRegular_quotient_list [0, 1] 2 (by decide)
  · change IsSMulRegular (MvPolynomial (Fin 4) k ⧸
      Ideal.ofList ([0, 1, 2].map (MvPolynomial.X (R := k)))) (MvPolynomial.X 3)
    exact coordinate_isSMulRegular_quotient_list [0, 1, 2] 3 (by decide)

open scoped Pointwise TensorProduct

/-- The ideal of the origin in the four-variable polynomial ring. -/
def fourCoordinateIdeal (k : Type*) [CommRing k] : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.ofList [MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3]

theorem fourCoordinateIdeal_ne_top (k : Type*) [CommRing k] [Nontrivial k] :
    fourCoordinateIdeal k ≠ ⊤ := by
  apply ne_top_of_le_ne_top (RingHom.ker_ne_top
    (MvPolynomial.eval₂Hom (RingHom.id k) (fun _ : Fin 4 ↦ 0)))
  apply Ideal.span_le.mpr
  intro r hr
  change r ∈ [MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp

/-- A quotient onto the coefficient ring detects properness of an ideal times a module. -/
theorem ideal_smul_top_ne_top_of_surjective {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (I : Ideal R) (hI : I ≠ ⊤)
    (f : M →ₗ[R] R) (hf : Function.Surjective f) : I • (⊤ : Submodule R M) ≠ ⊤ := by
  intro h
  have he := congrArg (Submodule.map f) h
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf,
    Ideal.smul_eq_mul, Ideal.mul_top] at he
  exact hI he

/-- Finite free modules over a four-variable polynomial ring have depth at least four
against a quotient annihilated by ninth powers of the coordinates. -/
theorem four_coordinates_depth {k M : Type} [Field k] [AddCommGroup M]
    [Module (MvPolynomial (Fin 4) k) M] [Module.Free (MvPolynomial (Fin 4) k) M]
    [Module.Finite (MvPolynomial (Fin 4) k) M]
    (I : Ideal (MvPolynomial (Fin 4) k))
    (hpow : ∀ i : Fin 4, MvPolynomial.X i ^ 9 ∈ I)
    (f : M →ₗ[MvPolynomial (Fin 4) k] MvPolynomial (Fin 4) k) (hf : Function.Surjective f) :
    4 ≤ ModuleCat.depth (ModuleCat.of (MvPolynomial (Fin 4) k) ((MvPolynomial (Fin 4) k) ⧸ I))
      (ModuleCat.of (MvPolynomial (Fin 4) k) M) := by
  let R := MvPolynomial (Fin 4) k
  let rs : List R := [MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3]
  have hproper : fourCoordinateIdeal k • (⊤ : Submodule R M) < ⊤ :=
    lt_top_iff_ne_top.mpr (ideal_smul_top_ne_top_of_surjective _
      (fourCoordinateIdeal_ne_top k) f hf)
  have hw : RingTheory.Sequence.IsWeaklyRegular M rs :=
    ((TensorProduct.lid R M).isWeaklyRegular_congr rs).mp
      ((four_coordinates_weaklyRegular k).isWeaklyRegular_rTensor (M₂ := M))
  have hreg : RingTheory.Sequence.IsRegular M rs := ⟨hw, (ne_of_lt hproper).symm⟩
  have hsupp : Module.support R (R ⧸ I) ⊆ PrimeSpectrum.zeroLocus (fourCoordinateIdeal k) := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient,
      PrimeSpectrum.zeroLocus_subset_zeroLocus_iff]
    apply Ideal.span_le.mpr
    intro r hr
    change r ∈ rs at hr
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨9, hpow 0⟩
    · exact ⟨9, hpow 1⟩
    · exact ⟨9, hpow 2⟩
    · exact ⟨9, hpow 3⟩
  apply le_sSup
  intro i hi
  exact ModuleCat.subsingleton_ext_of_exists_isRegular (fourCoordinateIdeal k)
    (ModuleCat.of R (R ⧸ I)) hsupp (ModuleCat.of R M) hproper rs
    (fun r hr ↦ Ideal.subset_span hr) hreg i (by exact_mod_cast hi)

open QcrCurveIncidence

/-- Unconditional acyclicity of the eliminated seed Pfaffian--quadric complex. -/
theorem seedCurveComplex4_exact :
    Function.Exact (curveD2 seedB4 seedQ4) (curveD1 seedB4 seedQ4) ∧
    Function.Exact (curveD3 seedB4 seedQ4) (curveD2 seedB4 seedQ4) ∧
    Function.Exact (curveD4 seedB4 seedQ4) (curveD3 seedB4 seedQ4) ∧
    Function.Injective (curveD4 seedB4 seedQ4) := by
  let R := QcrSeedTrace.S4 QcrSeedTrace.k
  have hd₁ : 4 ≤ ModuleCat.depth (ModuleCat.of R (R ⧸ QcrSeedTrace.seedIdeal4))
      (ModuleCat.of R ((Fin 5 → R) × R)) :=
    four_coordinates_depth _ seed_X_pow_nine_mem (LinearMap.snd R _ _)
      (fun a ↦ ⟨(0, a), rfl⟩)
  let p₂ : ((Fin 5 → R) × (Fin 5 → R)) →ₗ[R] R :=
    { toFun := fun z ↦ z.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hd₂ : 4 ≤ ModuleCat.depth (ModuleCat.of R (R ⧸ QcrSeedTrace.seedIdeal4))
      (ModuleCat.of R ((Fin 5 → R) × (Fin 5 → R))) :=
    four_coordinates_depth _ seed_X_pow_nine_mem p₂ (fun a ↦ ⟨(fun _ ↦ a, 0), rfl⟩)
  have hd₃ : 4 ≤ ModuleCat.depth (ModuleCat.of R (R ⧸ QcrSeedTrace.seedIdeal4))
      (ModuleCat.of R (R × (Fin 5 → R))) :=
    four_coordinates_depth _ seed_X_pow_nine_mem (LinearMap.fst R _ _)
      (fun a ↦ ⟨(a, 0), rfl⟩)
  have hd₄ : 4 ≤ ModuleCat.depth (ModuleCat.of R (R ⧸ QcrSeedTrace.seedIdeal4))
      (ModuleCat.of R R) :=
    four_coordinates_depth _ seed_X_pow_nine_mem (LinearMap.id : R →ₗ[R] R)
      Function.surjective_id
  have hb (r : R) (hr : r ∈ QcrSeedTrace.seedIdeal4) :=
    curveComplex_ideal_smul_boundaries seedB4 seedB4_diag seedB4_skew seedQ4
      (seedB4_curveIdeal ▸ hr)
  exact fourStep_exact_of_depth QcrSeedTrace.seedIdeal4 _ _ _ _
    (curveD1_D2 seedB4 seedB4_diag seedB4_skew seedQ4)
    (curveD2_D3 seedB4 seedB4_diag seedB4_skew seedQ4)
    (curveD3_D4 seedB4 seedB4_diag seedB4_skew seedQ4)
    (fun _ hr ↦ (hb _ hr).1) (fun _ hr ↦ (hb _ hr).2.1)
    (fun _ hr ↦ (hb _ hr).2.2.1) (fun _ hr ↦ (hb _ hr).2.2.2)
    (le_trans (by norm_num) hd₁) (le_trans (by norm_num) hd₂)
    (le_trans (by norm_num) hd₃) hd₄

end DepthAcyclicity

section GradedLifting

open scoped Pointwise

variable {R L M N : Type*} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]

/-- Exactness modulo a scalar lifts a cycle to a boundary plus a scalar multiple. -/
theorem cycle_lift_of_exact_quot_smul (x : R) (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hex : Function.Exact (QuotSMulTop.map x f) (QuotSMulTop.map x g))
    (z : M) (hz : g z = 0) : ∃ w v, z = f w + x • v := by
  have hz' : QuotSMulTop.map x g (Submodule.Quotient.mk z) = 0 := by
    rw [QuotSMulTop.map_apply_mk, hz, Submodule.Quotient.mk_zero]
  obtain ⟨w, hw⟩ := (hex _).mp hz'
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  have hm : z - f w ∈ x • (⊤ : Submodule R M) :=
    (Submodule.Quotient.eq _).mp hw.symm
  obtain ⟨v, _, hv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
  exact ⟨w, v, (sub_eq_iff_eq_add.mp hv.symm).trans (add_comm _ _)⟩

/-- Exactness lifts through a positive-degree scalar on modules with finite
homogeneous decompositions. Only the middle module needs a decomposition. -/
theorem exact_of_exact_quot_smul_graded (x : R) (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hgf : g.comp f = 0) (hx : IsSMulRegular N x)
    (hex : Function.Exact (QuotSMulTop.map x f) (QuotSMulTop.map x g))
    (P : ℕ → L →+ L) (Q : ℕ → M →+ M)
    (hf : ∀ n w, Q n (f w) = f (P n w))
    (hx₀ : ∀ v, Q 0 (x • v) = 0)
    (hxₛ : ∀ n v, Q (n + 1) (x • v) = x • Q n v)
    (hfin : ∀ z, ∃ s : Finset ℕ, z = ∑ n ∈ s, Q n z) : Function.Exact f g := by
  have hpiece : ∀ n z, g z = 0 → Q n z ∈ LinearMap.range f := by
    intro n
    induction n with
    | zero =>
      intro z hz
      obtain ⟨w, v, hv⟩ := cycle_lift_of_exact_quot_smul x f g hex z hz
      rw [hv, map_add, hf, hx₀, add_zero]
      exact LinearMap.mem_range_self f _
    | succ n ih =>
      intro z hz
      obtain ⟨w, v, hv⟩ := cycle_lift_of_exact_quot_smul x f g hex z hz
      have hgv : g v = 0 := by
        apply hx
        have he := congrArg g hv
        rw [hz, map_add, map_smul] at he
        have hfw : g (f w) = 0 := LinearMap.congr_fun hgf w
        simpa only [hfw, zero_add, smul_zero] using he.symm
      rw [hv, map_add, hf, hxₛ]
      exact (LinearMap.range f).add_mem (LinearMap.mem_range_self f _)
        ((LinearMap.range f).smul_mem x (ih v hgv))
  apply LinearMap.exact_of_comp_of_mem_range hgf
  intro z hz
  obtain ⟨s, hs⟩ := hfin z
  rw [hs]
  exact (LinearMap.range f).sum_mem fun n _ ↦ hpiece n z hz

/-- Exactness after reduction and regularity on the last term imply regularity
on its cokernel; exactness of the unreduced complex is not needed. -/
theorem regular_coker_of_exact_quot_smul (x : R) (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hgf : g.comp f = 0) (hx : IsSMulRegular N x)
    (hex : Function.Exact (QuotSMulTop.map x f) (QuotSMulTop.map x g)) :
    IsSMulRegular (N ⧸ LinearMap.range g) x := by
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro z hz
  obtain ⟨y, hy⟩ := hz
  have hy' : QuotSMulTop.map x g (Submodule.Quotient.mk y) = 0 := by
    rw [QuotSMulTop.map_apply_mk, hy]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_pointwise_smul z x ⊤ trivial)
  obtain ⟨w, hw⟩ := (hex _).mp hy'
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  have hm : y - f w ∈ x • (⊤ : Submodule R M) :=
    (Submodule.Quotient.eq _).mp hw.symm
  obtain ⟨v, _, hv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
  refine ⟨v, hx ?_⟩
  have he := congrArg g hv
  have hfw : g (f w) = 0 := LinearMap.congr_fun hgf w
  simpa only [map_smul, map_sub, hy, hfw, sub_zero] using he

/-- The homogeneous projector on a polynomial module shifted by `s`. -/
def shiftedHomogeneousComponent {k σ : Type*} [CommRing k] (s n : ℕ) :
    MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  if s ≤ n then MvPolynomial.homogeneousComponent (n - s) else 0

/-- A homogeneous factor of degree greater than the projected degree contributes zero. -/
theorem homogeneousComponent_mul_eq_zero_of_lt {k σ : Type*} [CommRing k]
    {q : MvPolynomial σ k} {d n : ℕ} (hq : q.IsHomogeneous d) (hn : n < d)
    (p : MvPolynomial σ k) : MvPolynomial.homogeneousComponent n (p * q) = 0 := by
  classical
  conv_lhs => arg 2; lhs; rw [← MvPolynomial.sum_homogeneousComponent p]
  rw [Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [MvPolynomial.homogeneousComponent_of_mem
    ((MvPolynomial.homogeneousComponent_isHomogeneous i p).mul hq), ite_eq_right (by omega)]

/-- Multiplication by a homogeneous coefficient respects the shifted projectors. -/
theorem shiftedHomogeneousComponent_mul {k σ : Type*} [CommRing k]
    {q : MvPolynomial σ k} {d : ℕ} (hq : q.IsHomogeneous d)
    (s n : ℕ) (p : MvPolynomial σ k) :
    shiftedHomogeneousComponent s n (p * q) =
      shiftedHomogeneousComponent (s + d) n p * q := by
  by_cases hsn : s ≤ n
  · by_cases hsd : s + d ≤ n
    · simp only [shiftedHomogeneousComponent, ite_eq_left hsn, ite_eq_left hsd]
      simpa only [MvPolynomial.homogeneousComponent, Nat.sub_sub] using
        MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
          (f := p) hq (show d ≤ n - s by omega)
    · simp only [shiftedHomogeneousComponent, ite_eq_left hsn, ite_eq_right hsd, LinearMap.zero_apply, zero_mul]
      exact homogeneousComponent_mul_eq_zero_of_lt hq (by omega) p
  · have hsd : ¬s + d ≤ n := by omega
    simp only [shiftedHomogeneousComponent, ite_eq_right hsn, ite_eq_right hsd, LinearMap.zero_apply, zero_mul]

/-- The shifted components still reconstruct every polynomial by a finite sum. -/
theorem sum_shiftedHomogeneousComponent {k σ : Type*} [CommRing k]
    (s : ℕ) (p : MvPolynomial σ k) :
    (∑ n ∈ Finset.range (s + (p.totalDegree + 1)), shiftedHomogeneousComponent s n p) = p := by
  rw [Finset.sum_range_add]
  have hz : (∑ n ∈ Finset.range s, shiftedHomogeneousComponent s n p) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp only [shiftedHomogeneousComponent, ite_eq_right (not_le.mpr (Finset.mem_range.mp hn)),
      LinearMap.zero_apply]
  rw [hz, zero_add]
  simpa only [shiftedHomogeneousComponent, ite_eq_left (Nat.le_add_right s _),
    Nat.add_sub_cancel_left] using MvPolynomial.sum_homogeneousComponent p

/-- Shifted homogeneous components vanish above the polynomial's degree bound. -/
theorem shiftedHomogeneousComponent_eq_zero {k σ : Type*} [CommRing k]
    (s n : ℕ) (p : MvPolynomial σ k) (hn : s + p.totalDegree < n) :
    shiftedHomogeneousComponent s n p = 0 := by
  rw [shiftedHomogeneousComponent, ite_eq_left (show s ≤ n by omega)]
  exact MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)

/-- Any larger finite cutoff also reconstructs a shifted polynomial. -/
theorem sum_shiftedHomogeneousComponent_of_bound {k σ : Type*} [CommRing k]
    (s N : ℕ) (p : MvPolynomial σ k) (hN : s + p.totalDegree < N) :
    (∑ n ∈ Finset.range N, shiftedHomogeneousComponent s n p) = p := by
  apply Eq.trans _ (sum_shiftedHomogeneousComponent s p)
  symm
  apply Finset.sum_subset
  · exact Finset.range_mono (by omega)
  · intro n _ hn
    exact shiftedHomogeneousComponent_eq_zero s n p (by
      have := Nat.le_of_not_gt (show ¬ n < s + (p.totalDegree + 1) from
        fun h ↦ hn (Finset.mem_range.mpr h))
      omega)

/-- Multiplication by a linear form raises the shifted degree by one. -/
theorem shiftedHomogeneousComponent_linear_succ {k σ : Type*} [CommRing k]
    {x : MvPolynomial σ k} (hx : x.IsHomogeneous 1) (s n : ℕ) (p : MvPolynomial σ k) :
    shiftedHomogeneousComponent s (n + 1) (x * p) =
      x * shiftedHomogeneousComponent s n p := by
  rw [mul_comm x p, shiftedHomogeneousComponent_mul hx]
  simp only [shiftedHomogeneousComponent, Nat.add_le_add_iff_right,
    Nat.add_sub_add_right]
  exact mul_comm _ x

/-- A linear form has no component of shifted degree zero. -/
theorem shiftedHomogeneousComponent_linear_zero {k σ : Type*} [CommRing k]
    {x : MvPolynomial σ k} (hx : x.IsHomogeneous 1) (s : ℕ) (p : MvPolynomial σ k) :
    shiftedHomogeneousComponent s 0 (x * p) = 0 := by
  rw [mul_comm x p, shiftedHomogeneousComponent_mul hx]
  simp only [shiftedHomogeneousComponent, ite_eq_right (show ¬ s + 1 ≤ 0 by omega),
    LinearMap.zero_apply, zero_mul]

/-- Coordinatewise homogeneous projectors on a finite product. -/
def piDegreeProjection {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (P : ∀ i, ℕ → A i →+ A i) (n : ℕ) : (∀ i, A i) →+ (∀ i, A i) where
  toFun z i := P i n (z i)
  map_zero' := by ext i; exact map_zero _
  map_add' z w := by ext i; exact map_add _ _ _

/-- Finite coordinatewise decompositions have a common cutoff. -/
theorem sum_piDegreeProjection {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (P : ∀ i, ℕ → A i →+ A i)
    (hP : ∀ i z, ∃ N, ∀ D, N ≤ D → (∑ n ∈ Finset.range D, P i n z) = z)
    (z : ∀ i, A i) :
    ∃ N, ∀ D, N ≤ D → (∑ n ∈ Finset.range D, piDegreeProjection P n z) = z := by
  classical
  choose N hN using fun i ↦ hP i (z i)
  refine ⟨Finset.univ.sup N, ?_⟩
  intro D hD
  ext i
  rw [Finset.sum_apply]
  exact hN i D ((Finset.le_sup (Finset.mem_univ i)).trans hD)

/-- Two finite decompositions can be reconstructed with the same cutoff. -/
theorem sum_prodDegreeProjection {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (P : ℕ → A →+ A) (Q : ℕ → B →+ B)
    (hP : ∀ z, ∃ N, ∀ D, N ≤ D → (∑ n ∈ Finset.range D, P n z) = z)
    (hQ : ∀ z, ∃ N, ∀ D, N ≤ D → (∑ n ∈ Finset.range D, Q n z) = z)
    (z : A × B) :
    ∃ N, ∀ D, N ≤ D → (∑ n ∈ Finset.range D, (P n).prodMap (Q n) z) = z := by
  obtain ⟨N, hN⟩ := hP z.1
  obtain ⟨M, hM⟩ := hQ z.2
  refine ⟨max N M, ?_⟩
  intro D hD
  apply Prod.ext
  · rw [Prod.fst_sum]
    change (∑ n ∈ Finset.range D, P n z.1) = z.1
    exact hN D ((le_max_left _ _).trans hD)
  · rw [Prod.snd_sum]
    change (∑ n ∈ Finset.range D, Q n z.2) = z.2
    exact hM D ((le_max_right _ _).trans hD)

/-- Every shifted polynomial decomposition has a cutoff after which every sum is exact. -/
theorem shiftedHomogeneousComponent_reconstructs {k σ : Type*} [CommRing k]
    (s : ℕ) (p : MvPolynomial σ k) :
    ∃ N, ∀ D, N ≤ D → (∑ n ∈ Finset.range D,
      (shiftedHomogeneousComponent s n).toAddMonoidHom p) = p :=
  ⟨s + p.totalDegree + 1, fun D hD ↦
    sum_shiftedHomogeneousComponent_of_bound s D p (by omega)⟩

open QcrCurveIncidence

/-- Left-factor form of compatibility with the shifted degree. -/
theorem shiftedHomogeneousComponent_mul_left {k σ : Type*} [CommRing k]
    {q : MvPolynomial σ k} {d : ℕ} (hq : q.IsHomogeneous d)
    (s n : ℕ) (p : MvPolynomial σ k) :
    shiftedHomogeneousComponent s n (q * p) =
      q * shiftedHomogeneousComponent (s + d) n p := by
  rw [mul_comm q p, shiftedHomogeneousComponent_mul hq, mul_comm]

/-- Coordinatewise projector on a rank-five free polynomial module with one shift. -/
def polyVectorProjection {k σ : Type*} [CommRing k] (s n : ℕ) :
    (Fin 5 → MvPolynomial σ k) →+ (Fin 5 → MvPolynomial σ k) :=
  piDegreeProjection (fun _ ↦ fun d ↦ (shiftedHomogeneousComponent s d).toAddMonoidHom) n

def curveDegreeProjection1 {k σ : Type*} [CommRing k] (n : ℕ) :
    ((Fin 5 → MvPolynomial σ k) × MvPolynomial σ k) →+
      ((Fin 5 → MvPolynomial σ k) × MvPolynomial σ k) :=
  (polyVectorProjection 4 n).prodMap (shiftedHomogeneousComponent 2 n).toAddMonoidHom

def curveDegreeProjection2 {k σ : Type*} [CommRing k] (n : ℕ) :
    ((Fin 5 → MvPolynomial σ k) × (Fin 5 → MvPolynomial σ k)) →+
      ((Fin 5 → MvPolynomial σ k) × (Fin 5 → MvPolynomial σ k)) :=
  (polyVectorProjection 6 n).prodMap (polyVectorProjection 6 n)

def curveDegreeProjection3 {k σ : Type*} [CommRing k] (n : ℕ) :
    (MvPolynomial σ k × (Fin 5 → MvPolynomial σ k)) →+
      (MvPolynomial σ k × (Fin 5 → MvPolynomial σ k)) :=
  (shiftedHomogeneousComponent 10 n).toAddMonoidHom.prodMap (polyVectorProjection 8 n)

/-- The last differential respects the shifts four and two. -/
theorem curveD1_degree {k σ : Type*} [CommRing k]
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ k))
    (hpf : ∀ i, (pf5 B i).IsHomogeneous 4) (q : MvPolynomial σ k) (hq : q.IsHomogeneous 2)
    (n : ℕ) (z : (Fin 5 → MvPolynomial σ k) × MvPolynomial σ k) :
    shiftedHomogeneousComponent 0 n (curveD1 B q z) =
      curveD1 B q (curveDegreeProjection1 n z) := by
  rcases z with ⟨v, a⟩
  change shiftedHomogeneousComponent 0 n ((∑ i, pf5 B i * v i) + q * a) =
    (∑ i, pf5 B i * shiftedHomogeneousComponent 4 n (v i)) +
      q * shiftedHomogeneousComponent 2 n a
  rw [map_add, map_sum, shiftedHomogeneousComponent_mul_left hq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ shiftedHomogeneousComponent_mul_left (hpf i) 0 n (v i)

/-- The middle differential respects the shifts six, four, and two. -/
theorem curveD2_degree {k σ : Type*} [CommRing k]
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ k))
    (hB : ∀ i j, (B i j).IsHomogeneous 2) (hpf : ∀ i, (pf5 B i).IsHomogeneous 4)
    (q : MvPolynomial σ k) (hq : q.IsHomogeneous 2) (n : ℕ)
    (z : (Fin 5 → MvPolynomial σ k) × (Fin 5 → MvPolynomial σ k)) :
    curveDegreeProjection1 n (curveD2 B q z) = curveD2 B q (curveDegreeProjection2 n z) := by
  rcases z with ⟨v, w⟩
  apply Prod.ext
  · apply funext
    intro i
    change shiftedHomogeneousComponent 4 n ((∑ j, B i j * v j) + q * w i) =
      (∑ j, B i j * shiftedHomogeneousComponent 6 n (v j)) +
        q * shiftedHomogeneousComponent 6 n (w i)
    rw [map_add, map_sum, shiftedHomogeneousComponent_mul_left hq]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ shiftedHomogeneousComponent_mul_left (hB i j) 4 n (v j)
  · change shiftedHomogeneousComponent 2 n (-(∑ i, pf5 B i * w i)) =
      -(∑ i, pf5 B i * shiftedHomogeneousComponent 6 n (w i))
    rw [map_neg, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ shiftedHomogeneousComponent_mul_left (hpf i) 2 n (w i)

/-- The next differential respects the shifts ten, eight, and six. -/
theorem curveD3_degree {k σ : Type*} [CommRing k]
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ k))
    (hB : ∀ i j, (B i j).IsHomogeneous 2) (hpf : ∀ i, (pf5 B i).IsHomogeneous 4)
    (q : MvPolynomial σ k) (hq : q.IsHomogeneous 2) (n : ℕ)
    (z : MvPolynomial σ k × (Fin 5 → MvPolynomial σ k)) :
    curveDegreeProjection2 n (curveD3 B q z) = curveD3 B q (curveDegreeProjection3 n z) := by
  rcases z with ⟨a, v⟩
  apply Prod.ext
  · apply funext
    intro i
    change shiftedHomogeneousComponent 6 n (a * pf5 B i - q * v i) =
      shiftedHomogeneousComponent 10 n a * pf5 B i -
        q * shiftedHomogeneousComponent 8 n (v i)
    rw [map_sub, shiftedHomogeneousComponent_mul (hpf i),
      shiftedHomogeneousComponent_mul_left hq]
  · apply funext
    intro i
    change shiftedHomogeneousComponent 6 n (∑ j, B i j * v j) =
      ∑ j, B i j * shiftedHomogeneousComponent 8 n (v j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ shiftedHomogeneousComponent_mul_left (hB i j) 6 n (v j)

/-- The first differential respects the shifts twelve, ten, and eight. -/
theorem curveD4_degree {k σ : Type*} [CommRing k]
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ k))
    (hpf : ∀ i, (pf5 B i).IsHomogeneous 4)
    (q : MvPolynomial σ k) (hq : q.IsHomogeneous 2) (n : ℕ) (a : MvPolynomial σ k) :
    curveDegreeProjection3 n (curveD4 B q a) =
      curveD4 B q (shiftedHomogeneousComponent 12 n a) := by
  apply Prod.ext
  · exact shiftedHomogeneousComponent_mul_left hq 10 n a
  · apply funext
    intro i
    exact shiftedHomogeneousComponent_mul (hpf i) 8 n a

/-- Compatibility of a family of projectors with a scalar of degree one. -/
structure RaisesDegree (x : R) (P : ℕ → M →+ M) : Prop where
  zero : ∀ z, P 0 (x • z) = 0
  succ : ∀ n z, P (n + 1) (x • z) = x • P n z

theorem RaisesDegree.prod {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {x : R} {P : ℕ → A →+ A} {Q : ℕ → B →+ B}
    (hP : RaisesDegree x P) (hQ : RaisesDegree x Q) :
    RaisesDegree x (fun n ↦ (P n).prodMap (Q n)) := by
  constructor
  · intro z
    exact Prod.ext (hP.zero z.1) (hQ.zero z.2)
  · intro n z
    exact Prod.ext (hP.succ n z.1) (hQ.succ n z.2)

theorem RaisesDegree.pi {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    {x : R} {P : ∀ i, ℕ → A i →+ A i} (hP : ∀ i, RaisesDegree x (P i)) :
    RaisesDegree x (piDegreeProjection P) := by
  constructor
  · intro z
    exact funext fun i ↦ (hP i).zero (z i)
  · intro n z
    exact funext fun i ↦ (hP i).succ n (z i)

theorem shiftedHomogeneousComponent_raisesDegree {k σ : Type*} [CommRing k]
    {x : MvPolynomial σ k} (hx : x.IsHomogeneous 1) (s : ℕ) :
    RaisesDegree x (fun n ↦ (shiftedHomogeneousComponent (k := k) (σ := σ) s n).toAddMonoidHom) :=
  ⟨shiftedHomogeneousComponent_linear_zero hx s,
    shiftedHomogeneousComponent_linear_succ hx s⟩

theorem polyVectorProjection_raisesDegree {k σ : Type*} [CommRing k]
    {x : MvPolynomial σ k} (hx : x.IsHomogeneous 1) (s : ℕ) :
    RaisesDegree x (polyVectorProjection (k := k) (σ := σ) s) :=
  RaisesDegree.pi (fun _ ↦ shiftedHomogeneousComponent_raisesDegree hx s)

theorem polyVectorProjection_reconstructs {k σ : Type*} [CommRing k]
    (s : ℕ) (v : Fin 5 → MvPolynomial σ k) :
    ∃ N, ∀ D, N ≤ D → (∑ n ∈ Finset.range D, polyVectorProjection s n v) = v :=
  sum_piDegreeProjection _ (fun _ ↦ shiftedHomogeneousComponent_reconstructs s) v

theorem curveDegreeProjection1_reconstructs {k σ : Type*} [CommRing k]
    (z : (Fin 5 → MvPolynomial σ k) × MvPolynomial σ k) :
    ∃ N, ∀ D, N ≤ D → (∑ n ∈ Finset.range D, curveDegreeProjection1 n z) = z :=
  sum_prodDegreeProjection _ _ (polyVectorProjection_reconstructs 4)
    (shiftedHomogeneousComponent_reconstructs 2) z

theorem curveDegreeProjection2_reconstructs {k σ : Type*} [CommRing k]
    (z : (Fin 5 → MvPolynomial σ k) × (Fin 5 → MvPolynomial σ k)) :
    ∃ N, ∀ D, N ≤ D → (∑ n ∈ Finset.range D, curveDegreeProjection2 n z) = z :=
  sum_prodDegreeProjection _ _ (polyVectorProjection_reconstructs 6)
    (polyVectorProjection_reconstructs 6) z

theorem curveDegreeProjection3_reconstructs {k σ : Type*} [CommRing k]
    (z : MvPolynomial σ k × (Fin 5 → MvPolynomial σ k)) :
    ∃ N, ∀ D, N ≤ D → (∑ n ∈ Finset.range D, curveDegreeProjection3 n z) = z :=
  sum_prodDegreeProjection _ _ (shiftedHomogeneousComponent_reconstructs 10)
    (polyVectorProjection_reconstructs 8) z

/-- The same degree induction lifts injectivity from reduction modulo a linear form. -/
theorem injective_of_injective_quot_smul_graded (x : R) (g : M →ₗ[R] N)
    (hx : IsSMulRegular N x) (hg : Function.Injective (QuotSMulTop.map x g))
    (Q : ℕ → M →+ M) (hQ : RaisesDegree x Q)
    (hfin : ∀ z, ∃ s : Finset ℕ, z = ∑ n ∈ s, Q n z) : Function.Injective g := by
  apply (LinearMap.exact_zero_iff_injective M g).mp
  apply exact_of_exact_quot_smul_graded x (0 : M →ₗ[R] M) g (by simp) hx
    (by simpa only [map_zero] using (LinearMap.exact_zero_iff_injective (QuotSMulTop x M) _).mpr hg)
    Q Q (by intros; simp only [LinearMap.zero_apply, map_zero]) hQ.zero hQ.succ hfin

/-- An eventual reconstruction supplies the finite decomposition used by degree induction. -/
theorem finite_sum_of_reconstructs {A : Type*} [AddCommGroup A] (P : ℕ → A →+ A)
    (hP : ∀ z, ∃ N, ∀ D, N ≤ D → (∑ n ∈ Finset.range D, P n z) = z) :
    ∀ z, ∃ s : Finset ℕ, z = ∑ n ∈ s, P n z := by
  intro z
  obtain ⟨N, hN⟩ := hP z
  exact ⟨Finset.range N, (hN N le_rfl).symm⟩

/-- Acyclicity of the graded Pfaffian--quadric complex lifts through any nonzero linear form. -/
theorem curveComplex_exact_of_exact_mod_linearForm {k σ : Type*} [Field k]
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ k))
    (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j)
    (hB : ∀ i j, (B i j).IsHomogeneous 2) (hpf : ∀ i, (pf5 B i).IsHomogeneous 4)
    (q : MvPolynomial σ k) (hq : q.IsHomogeneous 2)
    (x : MvPolynomial σ k) (hx : x.IsHomogeneous 1) (hx₀ : x ≠ 0)
    (he₁ : Function.Exact (QuotSMulTop.map x (curveD2 B q)) (QuotSMulTop.map x (curveD1 B q)))
    (he₂ : Function.Exact (QuotSMulTop.map x (curveD3 B q)) (QuotSMulTop.map x (curveD2 B q)))
    (he₃ : Function.Exact (QuotSMulTop.map x (curveD4 B q)) (QuotSMulTop.map x (curveD3 B q)))
    (he₄ : Function.Injective (QuotSMulTop.map x (curveD4 B q))) :
    Function.Exact (curveD2 B q) (curveD1 B q) ∧
    Function.Exact (curveD3 B q) (curveD2 B q) ∧
    Function.Exact (curveD4 B q) (curveD3 B q) ∧ Function.Injective (curveD4 B q) ∧
    IsSMulRegular (MvPolynomial σ k ⧸ LinearMap.range (curveD1 B q)) x := by
  have h₁ : RaisesDegree x (curveDegreeProjection1 (k := k) (σ := σ)) :=
    (polyVectorProjection_raisesDegree hx 4).prod (shiftedHomogeneousComponent_raisesDegree hx 2)
  have h₂ : RaisesDegree x (curveDegreeProjection2 (k := k) (σ := σ)) :=
    (polyVectorProjection_raisesDegree hx 6).prod (polyVectorProjection_raisesDegree hx 6)
  have h₃ : RaisesDegree x (curveDegreeProjection3 (k := k) (σ := σ)) :=
    (shiftedHomogeneousComponent_raisesDegree hx 10).prod (polyVectorProjection_raisesDegree hx 8)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact exact_of_exact_quot_smul_graded x (curveD2 B q) (curveD1 B q) (curveD1_D2 B hd hs q)
      (IsSMulRegular.of_ne_zero hx₀) he₁ curveDegreeProjection2 curveDegreeProjection1 (curveD2_degree B hB hpf q hq)
      h₁.zero h₁.succ (finite_sum_of_reconstructs _ curveDegreeProjection1_reconstructs)
  · exact exact_of_exact_quot_smul_graded x (curveD3 B q) (curveD2 B q) (curveD2_D3 B hd hs q)
      (IsSMulRegular.of_ne_zero hx₀) he₂ curveDegreeProjection3 curveDegreeProjection2 (curveD3_degree B hB hpf q hq)
      h₂.zero h₂.succ (finite_sum_of_reconstructs _ curveDegreeProjection2_reconstructs)
  · exact exact_of_exact_quot_smul_graded x (curveD4 B q) (curveD3 B q) (curveD3_D4 B hd hs q)
      (IsSMulRegular.of_ne_zero hx₀) he₃
      (fun n ↦ (shiftedHomogeneousComponent 12 n).toAddMonoidHom) curveDegreeProjection3 (curveD4_degree B hpf q hq)
      h₃.zero h₃.succ (finite_sum_of_reconstructs _ curveDegreeProjection3_reconstructs)
  · exact injective_of_injective_quot_smul_graded x (curveD4 B q)
      (IsSMulRegular.of_ne_zero hx₀) he₄
      (fun n ↦ (shiftedHomogeneousComponent 12 n).toAddMonoidHom)
      (shiftedHomogeneousComponent_raisesDegree hx 12)
      (finite_sum_of_reconstructs _ (shiftedHomogeneousComponent_reconstructs 12))
  · exact regular_coker_of_exact_quot_smul x (curveD2 B q) (curveD1 B q) (curveD1_D2 B hd hs q)
      (IsSMulRegular.of_ne_zero hx₀) he₁

/-- Every differential commutes with a change of coefficient ring. -/
theorem curveD1_map {S : Type*} [CommRing S] (φ : R →+* S)
    (B : Matrix (Fin 5) (Fin 5) R) (q : R) (z : (Fin 5 → R) × R) :
    φ (curveD1 B q z) = curveD1 (fun i j ↦ φ (B i j)) (φ q)
      (fun i ↦ φ (z.1 i), φ z.2) := by
  change φ ((∑ i, pf5 B i * z.1 i) + q * z.2) =
    (∑ i, pf5 (fun i j ↦ φ (B i j)) i * φ (z.1 i)) + φ q * φ z.2
  simp only [map_add, map_sum, map_mul, pf5_map]

theorem curveD2_map {S : Type*} [CommRing S] (φ : R →+* S)
    (B : Matrix (Fin 5) (Fin 5) R) (q : R) (z : (Fin 5 → R) × (Fin 5 → R)) :
    ((fun i ↦ φ ((curveD2 B q z).1 i)), φ (curveD2 B q z).2) =
      curveD2 (fun i j ↦ φ (B i j)) (φ q) (fun i ↦ φ (z.1 i), fun i ↦ φ (z.2 i)) := by
  apply Prod.ext
  · apply funext
    intro i
    change φ ((∑ j, B i j * z.1 j) + q * z.2 i) =
      (∑ j, φ (B i j) * φ (z.1 j)) + φ q * φ (z.2 i)
    simp only [map_add, map_sum, map_mul]
  · change φ (-(∑ i, pf5 B i * z.2 i)) =
      -(∑ i, pf5 (fun i j ↦ φ (B i j)) i * φ (z.2 i))
    simp only [map_neg, map_sum, map_mul, pf5_map]

theorem curveD3_map {S : Type*} [CommRing S] (φ : R →+* S)
    (B : Matrix (Fin 5) (Fin 5) R) (q : R) (z : R × (Fin 5 → R)) :
    ((fun i ↦ φ ((curveD3 B q z).1 i)), fun i ↦ φ ((curveD3 B q z).2 i)) =
      curveD3 (fun i j ↦ φ (B i j)) (φ q) (φ z.1, fun i ↦ φ (z.2 i)) := by
  apply Prod.ext
  · apply funext
    intro i
    change φ (z.1 * pf5 B i - q * z.2 i) =
      φ z.1 * pf5 (fun i j ↦ φ (B i j)) i - φ q * φ (z.2 i)
    simp only [map_sub, map_mul, pf5_map]
  · apply funext
    intro i
    change φ (∑ j, B i j * z.2 j) = ∑ j, φ (B i j) * φ (z.2 j)
    simp only [map_sum, map_mul]

theorem curveD4_map {S : Type*} [CommRing S] (φ : R →+* S)
    (B : Matrix (Fin 5) (Fin 5) R) (q a : R) :
    (φ (curveD4 B q a).1, fun i ↦ φ ((curveD4 B q a).2 i)) =
      curveD4 (fun i j ↦ φ (B i j)) (φ q) (φ a) := by
  apply Prod.ext
  · exact map_mul φ q a
  · apply funext
    intro i
    change φ (a * pf5 B i) = φ a * pf5 (fun i j ↦ φ (B i j)) i
    simp only [map_mul, pf5_map]

/-- An additive presentation of reduction modulo one scalar. -/
structure ScalarReduction (x : R) (A : Type*) [AddCommGroup A] [Module R A]
    (B : Type*) [AddCommGroup B] where
  map : A →+ B
  surjective : Function.Surjective map
  kernel : ∀ z, map z = 0 ↔ ∃ v, x • v = z

theorem ScalarReduction.eq_zero_iff_mem {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] {x : R} (r : ScalarReduction x A B) (z : A) :
    r.map z = 0 ↔ z ∈ x • (⊤ : Submodule R A) := by
  rw [r.kernel, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

/-- Scalar reduction applied coordinatewise. -/
def ScalarReduction.pi {ι : Type*} {A B : ι → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)]
    {x : R} (r : ∀ i, ScalarReduction x (A i) (B i)) : ScalarReduction x (∀ i, A i) (∀ i, B i) where
  map :=
    { toFun := fun z i ↦ (r i).map (z i)
      map_zero' := funext fun i ↦ map_zero (r i).map
      map_add' := fun z w ↦ funext fun i ↦ map_add (r i).map (z i) (w i) }
  surjective := by
    intro z
    choose v hv using fun i ↦ (r i).surjective (z i)
    exact ⟨v, funext hv⟩
  kernel z := by
    constructor
    · intro hz
      choose v hv using fun i ↦ ((r i).kernel (z i)).mp (congrFun hz i)
      exact ⟨v, funext hv⟩
    · rintro ⟨v, rfl⟩
      exact funext fun i ↦ ((r i).kernel _).mpr ⟨v i, rfl⟩

/-- Scalar reduction applied to the two summands of a free term. -/
def ScalarReduction.prod {A B C D : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [AddCommGroup C] [Module R C] [AddCommGroup D]
    {x : R} (r : ScalarReduction x A B) (s : ScalarReduction x C D) :
    ScalarReduction x (A × C) (B × D) where
  map := r.map.prodMap s.map
  surjective := by
    rintro ⟨b, d⟩
    obtain ⟨a, ha⟩ := r.surjective b
    obtain ⟨c, hc⟩ := s.surjective d
    exact ⟨(a, c), Prod.ext ha hc⟩
  kernel z := by
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := (r.kernel z.1).mp (congrArg Prod.fst hz)
      obtain ⟨c, hc⟩ := (s.kernel z.2).mp (congrArg Prod.snd hz)
      exact ⟨(a, c), Prod.ext ha hc⟩
    · rintro ⟨v, rfl⟩
      exact Prod.ext ((r.kernel _).mpr ⟨v.1, rfl⟩) ((s.kernel _).mpr ⟨v.2, rfl⟩)

/-- A surjective ring homomorphism with the prescribed principal kernel is a scalar reduction. -/
def ScalarReduction.ofRingHom {S : Type*} [CommRing S] (x : R) (φ : R →+* S)
    (hφ : Function.Surjective φ) (hker : ∀ z, φ z = 0 ↔ x ∣ z) : ScalarReduction x R S where
  map := φ.toAddMonoidHom
  surjective := hφ
  kernel z := by
    change φ z = 0 ↔ ∃ v, x * v = z
    rw [hker, dvd_def]
    exact exists_congr fun v ↦ eq_comm

/-- A compatible reduction identifies exactness with exactness of the quotient maps. -/
theorem exact_quot_smul_of_reduction {L' M' N' : Type*}
    [AddCommGroup L'] [AddCommGroup M'] [AddCommGroup N']
    (x : R) (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hgf : g.comp f = 0)
    (rL : ScalarReduction x L L') (rM : ScalarReduction x M M') (rN : ScalarReduction x N N')
    (f' : L' →+ M') (g' : M' →+ N')
    (hf : ∀ z, rM.map (f z) = f' (rL.map z)) (hg : ∀ z, rN.map (g z) = g' (rM.map z))
    (hex : Function.Exact f' g') : Function.Exact (QuotSMulTop.map x f) (QuotSMulTop.map x g) := by
  intro z
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  constructor
  · intro hz
    have hz' : g' (rM.map z) = 0 := by
      rw [← hg]
      exact (rN.eq_zero_iff_mem _).mpr ((Submodule.Quotient.mk_eq_zero _).mp hz)
    obtain ⟨w', hw'⟩ := (hex _).mp hz'
    obtain ⟨w, hw⟩ := rL.surjective w'
    have hm : z - f w ∈ x • (⊤ : Submodule R M) := by
      apply (rM.eq_zero_iff_mem _).mp
      rw [map_sub, hf, hw, hw', sub_self]
    refine ⟨Submodule.Quotient.mk w, ?_⟩
    exact ((Submodule.Quotient.eq _).mpr hm).symm
  · rintro ⟨w, hw⟩
    rw [← hw, ← LinearMap.comp_apply, ← QuotSMulTop.map_comp, hgf, map_zero, LinearMap.zero_apply]

/-- Injectivity transports through compatible scalar reductions. -/
theorem injective_quot_smul_of_reduction {M' N' : Type*} [AddCommGroup M'] [AddCommGroup N']
    (x : R) (g : M →ₗ[R] N) (rM : ScalarReduction x M M') (rN : ScalarReduction x N N')
    (g' : M' →+ N') (hg : ∀ z, rN.map (g z) = g' (rM.map z)) (hinj : Function.Injective g') :
    Function.Injective (QuotSMulTop.map x g) := by
  apply (injective_iff_map_eq_zero (QuotSMulTop.map x g)).mpr
  intro z hz
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply (rM.eq_zero_iff_mem _).mp
  apply hinj
  rw [map_zero, ← hg]
  exact (rN.eq_zero_iff_mem _).mpr ((Submodule.Quotient.mk_eq_zero _).mp hz)

/-- Exactness after a ring reduction is exactness of the scalar-quotient complex. -/
theorem curveComplex_exact_quot_of_reduction {S : Type*} [CommRing S]
    (x : R) (φ : R →+* S) (hφ : Function.Surjective φ)
    (hker : ∀ z, φ z = 0 ↔ x ∣ z)
    (B : Matrix (Fin 5) (Fin 5) R) (hd : ∀ i, B i i = 0)
    (hs : ∀ i j, B j i = -B i j) (q : R)
    (he₁ : Function.Exact (curveD2 (fun i j ↦ φ (B i j)) (φ q))
      (curveD1 (fun i j ↦ φ (B i j)) (φ q)))
    (he₂ : Function.Exact (curveD3 (fun i j ↦ φ (B i j)) (φ q))
      (curveD2 (fun i j ↦ φ (B i j)) (φ q)))
    (he₃ : Function.Exact (curveD4 (fun i j ↦ φ (B i j)) (φ q))
      (curveD3 (fun i j ↦ φ (B i j)) (φ q)))
    (he₄ : Function.Injective (curveD4 (fun i j ↦ φ (B i j)) (φ q))) :
    Function.Exact (QuotSMulTop.map x (curveD2 B q)) (QuotSMulTop.map x (curveD1 B q)) ∧
    Function.Exact (QuotSMulTop.map x (curveD3 B q)) (QuotSMulTop.map x (curveD2 B q)) ∧
    Function.Exact (QuotSMulTop.map x (curveD4 B q)) (QuotSMulTop.map x (curveD3 B q)) ∧
    Function.Injective (QuotSMulTop.map x (curveD4 B q)) := by
  let r := ScalarReduction.ofRingHom x φ hφ hker
  let v := ScalarReduction.pi (fun _ : Fin 5 ↦ r)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact exact_quot_smul_of_reduction x (curveD2 B q) (curveD1 B q)
      (curveD1_D2 B hd hs q) (v.prod v) (v.prod r) r
      (curveD2 (fun i j ↦ φ (B i j)) (φ q)).toAddMonoidHom
      (curveD1 (fun i j ↦ φ (B i j)) (φ q)).toAddMonoidHom
      (curveD2_map φ B q) (curveD1_map φ B q) he₁
  · exact exact_quot_smul_of_reduction x (curveD3 B q) (curveD2 B q)
      (curveD2_D3 B hd hs q) (r.prod v) (v.prod v) (v.prod r)
      (curveD3 (fun i j ↦ φ (B i j)) (φ q)).toAddMonoidHom
      (curveD2 (fun i j ↦ φ (B i j)) (φ q)).toAddMonoidHom
      (curveD3_map φ B q) (curveD2_map φ B q) he₂
  · exact exact_quot_smul_of_reduction x (curveD4 B q) (curveD3 B q)
      (curveD3_D4 B hd hs q) r (r.prod v) (v.prod v)
      (curveD4 (fun i j ↦ φ (B i j)) (φ q)).toAddMonoidHom
      (curveD3 (fun i j ↦ φ (B i j)) (φ q)).toAddMonoidHom
      (curveD4_map φ B q) (curveD3_map φ B q) he₃
  · exact injective_quot_smul_of_reduction x (curveD4 B q) r (r.prod v)
      (curveD4 (fun i j ↦ φ (B i j)) (φ q)).toAddMonoidHom
      (curveD4_map φ B q) he₄

/-- Evaluate the first coordinate at a polynomial in the remaining coordinates. -/
def firstCoordinateEval (k : Type*) [CommRing k] (n : ℕ) (a : MvPolynomial (Fin n) k) :
    MvPolynomial (Fin (n + 1)) k →+* MvPolynomial (Fin n) k :=
  (Polynomial.evalRingHom a).comp (MvPolynomial.finSuccEquiv k n).toRingHom

theorem firstCoordinateEval_surjective (k : Type*) [CommRing k] (n : ℕ)
    (a : MvPolynomial (Fin n) k) : Function.Surjective (firstCoordinateEval k n a) :=
  (Polynomial.eval_surjective a).comp (MvPolynomial.finSuccEquiv k n).surjective

@[simp] theorem firstCoordinateEval_C (k : Type*) [CommRing k] (n : ℕ)
    (a : MvPolynomial (Fin n) k) (c : k) :
    firstCoordinateEval k n a (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [firstCoordinateEval, MvPolynomial.finSuccEquiv_apply]

@[simp] theorem firstCoordinateEval_X_zero (k : Type*) [CommRing k] (n : ℕ)
    (a : MvPolynomial (Fin n) k) : firstCoordinateEval k n a (MvPolynomial.X 0) = a := by
  simp [firstCoordinateEval, MvPolynomial.finSuccEquiv_X_zero]

@[simp] theorem firstCoordinateEval_X_succ (k : Type*) [CommRing k] (n : ℕ)
    (a : MvPolynomial (Fin n) k) (i : Fin n) :
    firstCoordinateEval k n a (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simp [firstCoordinateEval, MvPolynomial.finSuccEquiv_X_succ]

theorem firstCoordinateEval_eq_aeval (k : Type*) [CommRing k] (n : ℕ)
    (a : MvPolynomial (Fin n) k) : firstCoordinateEval k n a =
      (MvPolynomial.aeval (Fin.cases a MvPolynomial.X)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

theorem firstCoordinateEval_homogeneous {k : Type*} [CommRing k] {n d : ℕ}
    {a : MvPolynomial (Fin n) k} (ha : a.IsHomogeneous 1)
    {p : MvPolynomial (Fin (n + 1)) k} (hp : p.IsHomogeneous d) :
    (firstCoordinateEval k n a p).IsHomogeneous d := by
  let g : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cases a MvPolynomial.X
  have he : firstCoordinateEval k n a p =
      MvPolynomial.eval₂ (MvPolynomial.C : k →+* MvPolynomial (Fin n) k) g p := by
    rw [firstCoordinateEval_eq_aeval]
    rfl
  rw [he]
  have hg (i : Fin (n + 1)) : (g i).IsHomogeneous 1 :=
    Fin.cases ha (fun j ↦ MvPolynomial.isHomogeneous_X k j) i
  simpa only [one_mul] using hp.eval₂
    (MvPolynomial.C : k →+* MvPolynomial (Fin n) k) g
    (fun c ↦ MvPolynomial.isHomogeneous_C (Fin n) c) hg

theorem firstCoordinateEval_eq_zero_iff {k : Type*} [CommRing k] {n : ℕ}
    (a : MvPolynomial (Fin n) k) (x : MvPolynomial (Fin (n + 1)) k)
    (hx : MvPolynomial.finSuccEquiv k n x = Polynomial.X - Polynomial.C a)
    (p : MvPolynomial (Fin (n + 1)) k) : firstCoordinateEval k n a p = 0 ↔ x ∣ p := by
  change (MvPolynomial.finSuccEquiv k n p).eval a = 0 ↔ _
  rw [← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot, ← hx]
  exact map_dvd_iff (MvPolynomial.finSuccEquiv k n)

/-- Lift the curve complex across a linear coordinate elimination. -/
theorem curveComplex_exact_of_linear_reduction {k σ S : Type*} [Field k] [CommRing S]
    (B : Matrix (Fin 5) (Fin 5) (MvPolynomial σ k))
    (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j)
    (hB : ∀ i j, (B i j).IsHomogeneous 2) (hpf : ∀ i, (pf5 B i).IsHomogeneous 4)
    (q : MvPolynomial σ k) (hq : q.IsHomogeneous 2)
    (x : MvPolynomial σ k) (hx : x.IsHomogeneous 1) (hx₀ : x ≠ 0)
    (φ : MvPolynomial σ k →+* S) (hφ : Function.Surjective φ)
    (hker : ∀ z, φ z = 0 ↔ x ∣ z)
    (he : Function.Exact (curveD2 (fun i j ↦ φ (B i j)) (φ q))
        (curveD1 (fun i j ↦ φ (B i j)) (φ q)) ∧
      Function.Exact (curveD3 (fun i j ↦ φ (B i j)) (φ q))
        (curveD2 (fun i j ↦ φ (B i j)) (φ q)) ∧
      Function.Exact (curveD4 (fun i j ↦ φ (B i j)) (φ q))
        (curveD3 (fun i j ↦ φ (B i j)) (φ q)) ∧
      Function.Injective (curveD4 (fun i j ↦ φ (B i j)) (φ q))) :
    Function.Exact (curveD2 B q) (curveD1 B q) ∧
    Function.Exact (curveD3 B q) (curveD2 B q) ∧
    Function.Exact (curveD4 B q) (curveD3 B q) ∧
    Function.Injective (curveD4 B q) ∧
    IsSMulRegular (MvPolynomial σ k ⧸ LinearMap.range (curveD1 B q)) x := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := curveComplex_exact_quot_of_reduction x φ hφ hker
    B hd hs q he.1 he.2.1 he.2.2.1 he.2.2.2
  exact curveComplex_exact_of_exact_mod_linearForm B hd hs hB hpf q hq x hx hx₀ h₁ h₂ h₃ h₄

/-- The incidence ideal maps to the incidence ideal of the specialized matrix. -/
theorem curveIdeal_image_mem {S : Type*} [CommRing S] (φ : R →+* S)
    (B : Matrix (Fin 5) (Fin 5) R) (q z : R) (hz : z ∈ curveIdeal B q) :
    φ z ∈ curveIdeal (B.map φ) (φ q) := by
  rw [← curveD1_range] at hz ⊢
  obtain ⟨w, rfl⟩ := hz
  exact ⟨(fun i ↦ φ (w.1 i), φ w.2), (curveD1_map φ B q w).symm⟩

/-- Membership after eliminating one variable lifts modulo that variable. -/
theorem curveIdeal_preimage_mem {S : Type*} [CommRing S] (φ : R →+* S)
    (hφ : Function.Surjective φ) (x : R) (hker : ∀ z, φ z = 0 ↔ x ∣ z)
    (B : Matrix (Fin 5) (Fin 5) R) (q z : R)
    (hz : φ z ∈ curveIdeal (B.map φ) (φ q)) :
    ∃ a, z - x * a ∈ curveIdeal B q := by
  rw [← curveD1_range] at hz
  obtain ⟨w', hw'⟩ := hz
  obtain ⟨a, ha⟩ := hφ w'.2
  choose v hv using fun i ↦ hφ (w'.1 i)
  have hw : φ (curveD1 B q (v, a)) = φ z := by
    rw [curveD1_map]
    exact (congrArg (curveD1 (B.map φ) (φ q))
      (Prod.ext (funext hv) ha)).trans hw'
  have hz₀ : φ (z - curveD1 B q (v, a)) = 0 := by rw [map_sub, hw, sub_self]
  obtain ⟨b, hb⟩ := (hker _).mp hz₀
  have hb' : z - x * b = curveD1 B q (v, a) := by linear_combination hb
  refine ⟨b, ?_⟩
  rw [hb', ← curveD1_range]
  exact ⟨(v, a), rfl⟩

/-- Regularity in the original and eliminated cokernels gives the regular-pair interface. -/
theorem regularPair_curveIdeal_of_reduction {S : Type*} [CommRing S]
    (φ : R →+* S) (hφ : Function.Surjective φ) (x y : R)
    (hker : ∀ z, φ z = 0 ↔ x ∣ z) (B : Matrix (Fin 5) (Fin 5) R) (q : R)
    (hx : IsSMulRegular (R ⧸ curveIdeal B q) x)
    (hy : IsSMulRegular (S ⧸ curveIdeal (B.map φ) (φ q)) (φ y)) :
    ProjectiveRegularPair (Ideal.Quotient.mk (curveIdeal B q) x)
      (Ideal.Quotient.mk (curveIdeal B q) y) := by
  let I := curveIdeal B q
  let J := curveIdeal (B.map φ) (φ q)
  have hφx : φ x = 0 := (hker x).mpr (dvd_refl x)
  constructor
  · intro a b hab
    apply hx
    simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hab
  · intro z hz
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hm : y * z - x * a ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_mul, map_mul, ha, sub_self]
    have hm' : φ y * φ z ∈ J := by
      have h := curveIdeal_image_mem φ B q _ hm
      simpa only [map_sub, map_mul, hφx, zero_mul, sub_zero] using h
    have hzq : (Ideal.Quotient.mk J (φ z)) = 0 := by
      apply hy
      change (φ y) • Ideal.Quotient.mk J (φ z) = (φ y) • (0 : S ⧸ J)
      have hzero : Ideal.Quotient.mk J (φ y * φ z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm'
      simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul, mul_zero] using hzero
    obtain ⟨b, hb⟩ := curveIdeal_preimage_mem φ hφ x hker B q z
      (Ideal.Quotient.eq_zero_iff_mem.mp hzq)
    refine ⟨Ideal.Quotient.mk I b, ?_⟩
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    simpa only [map_sub, map_mul, sub_eq_zero] using h

/-- The seed matrix before hyperplane elimination, reduced modulo 109. -/
def seedB6 : Matrix (Fin 5) (Fin 5) (QcrSeedTrace.S6 QcrSeedTrace.k) :=
  fun i j ↦ MvPolynomial.map (Int.castRingHom QcrSeedTrace.k) (seedB i j)

def seedQ6 : QcrSeedTrace.S6 QcrSeedTrace.k := QcrSeedTrace.seedQ109

def seedReduction6 : QcrSeedTrace.S6 QcrSeedTrace.k →+* MvPolynomial (Fin 5) QcrSeedTrace.k :=
  firstCoordinateEval QcrSeedTrace.k 5 (-(MvPolynomial.X 1 + MvPolynomial.X 3))

def seedReduction5 : MvPolynomial (Fin 5) QcrSeedTrace.k →+* QcrSeedTrace.S4 QcrSeedTrace.k :=
  firstCoordinateEval QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3))

def seedEll5 : MvPolynomial (Fin 5) QcrSeedTrace.k :=
  MvPolynomial.X 0 + MvPolynomial.X 2 + MvPolynomial.X 4

def seedB5 : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) QcrSeedTrace.k) :=
  fun i j ↦ seedReduction6 (seedB6 i j)

def seedQ5 : MvPolynomial (Fin 5) QcrSeedTrace.k := seedReduction6 seedQ6

theorem seedReduction6_form : MvPolynomial.finSuccEquiv QcrSeedTrace.k 5 QcrSeedTrace.ell0 =
    Polynomial.X - Polynomial.C (-(MvPolynomial.X 1 + MvPolynomial.X 3)) := by
  change MvPolynomial.finSuccEquiv QcrSeedTrace.k 5
    (MvPolynomial.X 0 + MvPolynomial.X (1 : Fin 5).succ + MvPolynomial.X (3 : Fin 5).succ) = _
  simp only [map_add, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ,
    map_neg, sub_neg_eq_add, add_assoc]

theorem seedReduction5_form : MvPolynomial.finSuccEquiv QcrSeedTrace.k 4 seedEll5 =
    Polynomial.X - Polynomial.C (-(MvPolynomial.X 1 + MvPolynomial.X 3)) := by
  change MvPolynomial.finSuccEquiv QcrSeedTrace.k 4
    (MvPolynomial.X 0 + MvPolynomial.X (1 : Fin 4).succ + MvPolynomial.X (3 : Fin 4).succ) = _
  simp only [map_add, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ,
    map_neg, sub_neg_eq_add, add_assoc]

theorem seedReduction6_kernel (p : QcrSeedTrace.S6 QcrSeedTrace.k) :
    seedReduction6 p = 0 ↔ QcrSeedTrace.ell0 ∣ p :=
  firstCoordinateEval_eq_zero_iff _ _ seedReduction6_form p

theorem seedReduction5_kernel (p : MvPolynomial (Fin 5) QcrSeedTrace.k) :
    seedReduction5 p = 0 ↔ seedEll5 ∣ p :=
  firstCoordinateEval_eq_zero_iff _ _ seedReduction5_form p

theorem seedReduction_comp : seedReduction5.comp seedReduction6 =
    (QcrSeedTrace.eliminate : QcrSeedTrace.S6 QcrSeedTrace.k →ₐ[QcrSeedTrace.k]
      QcrSeedTrace.S4 QcrSeedTrace.k).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [seedReduction5, seedReduction6]
  · intro i
    change seedReduction5 (seedReduction6 (MvPolynomial.X i)) =
      QcrSeedTrace.eliminate (MvPolynomial.X i)
    simp only [QcrSeedTrace.eliminate, MvPolynomial.aeval_X]
    fin_cases i
    · change firstCoordinateEval QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3))
        (firstCoordinateEval QcrSeedTrace.k 5 (-(MvPolynomial.X 1 + MvPolynomial.X 3)) (MvPolynomial.X 0)) =
          -(MvPolynomial.X 0 + MvPolynomial.X 2)
      rw [firstCoordinateEval_X_zero, map_neg, map_add]
      change -(firstCoordinateEval QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3)) (MvPolynomial.X (0 : Fin 4).succ) +
        firstCoordinateEval QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3)) (MvPolynomial.X (2 : Fin 4).succ)) = _
      rw [firstCoordinateEval_X_succ, firstCoordinateEval_X_succ]
    · change firstCoordinateEval QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3))
        (firstCoordinateEval QcrSeedTrace.k 5 (-(MvPolynomial.X 1 + MvPolynomial.X 3)) (MvPolynomial.X (0 : Fin 5).succ)) = _
      rw [firstCoordinateEval_X_succ, firstCoordinateEval_X_zero]
      rfl
    · change firstCoordinateEval QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3))
        (firstCoordinateEval QcrSeedTrace.k 5 (-(MvPolynomial.X 1 + MvPolynomial.X 3)) (MvPolynomial.X (1 : Fin 5).succ)) = _
      rw [firstCoordinateEval_X_succ]
      exact firstCoordinateEval_X_succ QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3)) (0 : Fin 4)
    · change firstCoordinateEval QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3))
        (firstCoordinateEval QcrSeedTrace.k 5 (-(MvPolynomial.X 1 + MvPolynomial.X 3)) (MvPolynomial.X (2 : Fin 5).succ)) = _
      rw [firstCoordinateEval_X_succ]
      exact firstCoordinateEval_X_succ QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3)) (1 : Fin 4)
    · change firstCoordinateEval QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3))
        (firstCoordinateEval QcrSeedTrace.k 5 (-(MvPolynomial.X 1 + MvPolynomial.X 3)) (MvPolynomial.X (3 : Fin 5).succ)) = _
      rw [firstCoordinateEval_X_succ]
      exact firstCoordinateEval_X_succ QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3)) (2 : Fin 4)
    · change firstCoordinateEval QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3))
        (firstCoordinateEval QcrSeedTrace.k 5 (-(MvPolynomial.X 1 + MvPolynomial.X 3)) (MvPolynomial.X (4 : Fin 5).succ)) = _
      rw [firstCoordinateEval_X_succ]
      exact firstCoordinateEval_X_succ QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3)) (3 : Fin 4)

theorem seedReduction5_B (i j : Fin 5) : seedReduction5 (seedB5 i j) = seedB4 i j := by
  change (seedReduction5.comp seedReduction6) (seedB6 i j) = _
  rw [seedReduction_comp]
  rfl

theorem seedReduction5_Q : seedReduction5 seedQ5 = seedQ4 := by
  change (seedReduction5.comp seedReduction6) seedQ6 = _
  rw [seedReduction_comp]
  rfl

theorem seedB6_diag (i : Fin 5) : seedB6 i i = 0 := by
  change MvPolynomial.map (Int.castRingHom QcrSeedTrace.k) (familyB tinySeedZ i i) = 0
  rw [familyB_diag, map_zero]

theorem seedB6_skew (i j : Fin 5) : seedB6 j i = -seedB6 i j := by
  change MvPolynomial.map (Int.castRingHom QcrSeedTrace.k) (familyB tinySeedZ j i) = _
  rw [familyB_skew, map_neg]
  rfl

theorem seedB6_homogeneous (i j : Fin 5) : (seedB6 i j).IsHomogeneous 2 :=
  (familyB_homogeneous tinySeedZ i j).map (Int.castRingHom QcrSeedTrace.k)

theorem seedPf6_homogeneous (i : Fin 5) : (pf5 seedB6 i).IsHomogeneous 4 := by
  change (pf5 (fun i j ↦ MvPolynomial.map (Int.castRingHom QcrSeedTrace.k) (seedB i j)) i).IsHomogeneous 4
  rw [pf5_map]
  exact (familyPf_homogeneous tinySeedZ i).map (Int.castRingHom QcrSeedTrace.k)

theorem seedQ6_homogeneous : seedQ6.IsHomogeneous 2 :=
  (familyQ_homogeneous tinySeedZ).map (Int.castRingHom QcrSeedTrace.k)

theorem seedReduction6_homogeneous {d : ℕ} {p : QcrSeedTrace.S6 QcrSeedTrace.k}
    (hp : p.IsHomogeneous d) : (seedReduction6 p).IsHomogeneous d :=
  firstCoordinateEval_homogeneous
    ((MvPolynomial.isHomogeneous_X QcrSeedTrace.k 1).add (MvPolynomial.isHomogeneous_X QcrSeedTrace.k 3)).neg hp

theorem seedB5_diag (i : Fin 5) : seedB5 i i = 0 := by
  change seedReduction6 (seedB6 i i) = 0
  rw [seedB6_diag, map_zero]

theorem seedB5_skew (i j : Fin 5) : seedB5 j i = -seedB5 i j := by
  change seedReduction6 (seedB6 j i) = -seedReduction6 (seedB6 i j)
  rw [seedB6_skew, map_neg]

theorem seedB5_homogeneous (i j : Fin 5) : (seedB5 i j).IsHomogeneous 2 :=
  seedReduction6_homogeneous (seedB6_homogeneous i j)

theorem seedPf5_homogeneous (i : Fin 5) : (pf5 seedB5 i).IsHomogeneous 4 := by
  change (pf5 (fun i j ↦ seedReduction6 (seedB6 i j)) i).IsHomogeneous 4
  rw [pf5_map]
  exact seedReduction6_homogeneous (seedPf6_homogeneous i)

theorem seedQ5_homogeneous : seedQ5.IsHomogeneous 2 :=
  seedReduction6_homogeneous seedQ6_homogeneous

/-- Exactness after one hyperplane elimination, together with regularity of the other form. -/
theorem seedCurveComplex5_exact_and_regular :
    Function.Exact (curveD2 seedB5 seedQ5) (curveD1 seedB5 seedQ5) ∧
    Function.Exact (curveD3 seedB5 seedQ5) (curveD2 seedB5 seedQ5) ∧
    Function.Exact (curveD4 seedB5 seedQ5) (curveD3 seedB5 seedQ5) ∧
    Function.Injective (curveD4 seedB5 seedQ5) ∧
    IsSMulRegular (MvPolynomial (Fin 5) QcrSeedTrace.k ⧸ LinearMap.range (curveD1 seedB5 seedQ5))
      seedEll5 := by
  have hx : seedEll5.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X QcrSeedTrace.k 0).add (MvPolynomial.isHomogeneous_X QcrSeedTrace.k 2)).add
      (MvPolynomial.isHomogeneous_X QcrSeedTrace.k 4)
  have hx₀ : seedEll5 ≠ 0 := by
    intro h
    have he := seedReduction5_form
    rw [h, map_zero] at he
    exact Polynomial.X_sub_C_ne_zero _ he.symm
  apply curveComplex_exact_of_linear_reduction seedB5 seedB5_diag seedB5_skew
    seedB5_homogeneous seedPf5_homogeneous seedQ5 seedQ5_homogeneous seedEll5 hx hx₀
    seedReduction5 (firstCoordinateEval_surjective QcrSeedTrace.k 4 (-(MvPolynomial.X 1 + MvPolynomial.X 3))) seedReduction5_kernel
  simpa only [seedReduction5_B, seedReduction5_Q] using seedCurveComplex4_exact

/-- Six-variable exactness and regularity of the first seed hyperplane. -/
theorem seedCurveComplex6_exact_and_regular :
    Function.Exact (curveD2 seedB6 seedQ6) (curveD1 seedB6 seedQ6) ∧
    Function.Exact (curveD3 seedB6 seedQ6) (curveD2 seedB6 seedQ6) ∧
    Function.Exact (curveD4 seedB6 seedQ6) (curveD3 seedB6 seedQ6) ∧
    Function.Injective (curveD4 seedB6 seedQ6) ∧
    IsSMulRegular (QcrSeedTrace.S6 QcrSeedTrace.k ⧸ LinearMap.range (curveD1 seedB6 seedQ6))
      (QcrSeedTrace.ell0 : QcrSeedTrace.S6 QcrSeedTrace.k) := by
  have hx : (QcrSeedTrace.ell0 : QcrSeedTrace.S6 QcrSeedTrace.k).IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X QcrSeedTrace.k 0).add (MvPolynomial.isHomogeneous_X QcrSeedTrace.k 2)).add
      (MvPolynomial.isHomogeneous_X QcrSeedTrace.k 4)
  have hx₀ : (QcrSeedTrace.ell0 : QcrSeedTrace.S6 QcrSeedTrace.k) ≠ 0 := by
    intro h
    have he := seedReduction6_form
    rw [h, map_zero] at he
    exact Polynomial.X_sub_C_ne_zero _ he.symm
  apply curveComplex_exact_of_linear_reduction seedB6 seedB6_diag seedB6_skew
    seedB6_homogeneous seedPf6_homogeneous seedQ6 seedQ6_homogeneous QcrSeedTrace.ell0 hx hx₀
    seedReduction6 (firstCoordinateEval_surjective QcrSeedTrace.k 5 (-(MvPolynomial.X 1 + MvPolynomial.X 3))) seedReduction6_kernel
  exact ⟨seedCurveComplex5_exact_and_regular.1, seedCurveComplex5_exact_and_regular.2.1,
    seedCurveComplex5_exact_and_regular.2.2.1, seedCurveComplex5_exact_and_regular.2.2.2.1⟩

/-- The seed Pfaffian–quadric complex is exact in six variables. -/
theorem seedCurveComplex6_exact :
    Function.Exact (curveD2 seedB6 seedQ6) (curveD1 seedB6 seedQ6) ∧
    Function.Exact (curveD3 seedB6 seedQ6) (curveD2 seedB6 seedQ6) ∧
    Function.Exact (curveD4 seedB6 seedQ6) (curveD3 seedB6 seedQ6) ∧
    Function.Injective (curveD4 seedB6 seedQ6) :=
  ⟨seedCurveComplex6_exact_and_regular.1, seedCurveComplex6_exact_and_regular.2.1,
    seedCurveComplex6_exact_and_regular.2.2.1, seedCurveComplex6_exact_and_regular.2.2.2.1⟩

/-- Every homogeneous component of a seed cycle has a boundary of the same shifted degree. -/
theorem seedCurveComplex6_homogeneous_boundaries (d : ℕ) :
    (∀ z, curveD1 seedB6 seedQ6 z = 0 →
      ∃ w, curveD2 seedB6 seedQ6 (curveDegreeProjection2 d w) = curveDegreeProjection1 d z) ∧
    (∀ z, curveD2 seedB6 seedQ6 z = 0 →
      ∃ w, curveD3 seedB6 seedQ6 (curveDegreeProjection3 d w) = curveDegreeProjection2 d z) ∧
    (∀ z, curveD3 seedB6 seedQ6 z = 0 →
      ∃ w, curveD4 seedB6 seedQ6 (shiftedHomogeneousComponent 12 d w) =
        curveDegreeProjection3 d z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw⟩ := (seedCurveComplex6_exact.1 z).mp hz
    exact ⟨w, (curveD2_degree seedB6 seedB6_homogeneous seedPf6_homogeneous
      seedQ6 seedQ6_homogeneous d w).symm.trans (congrArg (curveDegreeProjection1 d) hw)⟩
  · intro z hz
    obtain ⟨w, hw⟩ := (seedCurveComplex6_exact.2.1 z).mp hz
    exact ⟨w, (curveD3_degree seedB6 seedB6_homogeneous seedPf6_homogeneous
      seedQ6 seedQ6_homogeneous d w).symm.trans (congrArg (curveDegreeProjection2 d) hw)⟩
  · intro z hz
    obtain ⟨w, hw⟩ := (seedCurveComplex6_exact.2.2.1 z).mp hz
    exact ⟨w, (curveD4_degree seedB6 seedPf6_homogeneous seedQ6 seedQ6_homogeneous d w).symm.trans
      (congrArg (curveDegreeProjection3 d) hw)⟩

/-- The six-variable complex presents the existing seed curve ring, including its signs. -/
theorem seedB6_curveIdeal : curveIdeal seedB6 seedQ6 = QcrSeedTraceST.curveIdeal := by
  have he (i : Fin 5) : pf5 seedB6 i =
      MvPolynomial.map (Int.castRingHom QcrSeedTrace.k) (seedPf5 i) :=
    pf5_map (MvPolynomial.map (Int.castRingHom QcrSeedTrace.k)) seedB i
  have hg (i : Fin 6) : QcrSeedTraceST.curveGenerators i ∈ QcrSeedTraceST.curveIdeal :=
    Ideal.subset_span ⟨i, rfl⟩
  have hp (i : Fin 5) : pf5 seedB6 i ∈ QcrSeedTraceST.curveIdeal := by
    rw [he]
    fin_cases i
    · exact hg 0
    · exact (Ideal.neg_mem_iff _).mp (hg 1)
    · exact hg 2
    · exact (Ideal.neg_mem_iff _).mp (hg 3)
    · exact hg 4
  have hp' (i : Fin 5) : MvPolynomial.map (Int.castRingHom QcrSeedTrace.k) (seedPf5 i) ∈
      curveIdeal seedB6 seedQ6 := by
    rw [← he]
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hq : seedQ6 ∈ curveIdeal seedB6 seedQ6 :=
    Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  apply le_antisymm
  · apply sup_le
    · rw [surfaceIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hp i
    · rw [Ideal.span_le]
      rintro _ rfl
      exact hg 5
  · rw [QcrSeedTraceST.curveIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hp' 0
    · exact (Ideal.neg_mem_iff _).mpr (hp' 1)
    · exact hp' 2
    · exact (Ideal.neg_mem_iff _).mpr (hp' 3)
    · exact hp' 4
    · exact hq

theorem seedReduction6_ell1 : seedReduction6 QcrSeedTrace.ell1 = seedEll5 := by
  change firstCoordinateEval QcrSeedTrace.k 5 (-(MvPolynomial.X 1 + MvPolynomial.X 3))
    (MvPolynomial.X (0 : Fin 5).succ + MvPolynomial.X (2 : Fin 5).succ +
      MvPolynomial.X (4 : Fin 5).succ) = _
  simp only [map_add, firstCoordinateEval_X_succ]
  rfl

/-- The two seed hyperplanes form a regular pair on the actual seed curve ring. -/
theorem seedRegularPair : ProjectiveRegularPair seedEll0 seedEll1 := by
  have hx := seedCurveComplex6_exact_and_regular.2.2.2.2
  rw [curveD1_range] at hx
  have hy := seedCurveComplex5_exact_and_regular.2.2.2.2
  rw [curveD1_range] at hy
  have hy' : IsSMulRegular
      (MvPolynomial (Fin 5) QcrSeedTrace.k ⧸
        curveIdeal (fun i j ↦ seedReduction6 (seedB6 i j)) (seedReduction6 seedQ6))
      (seedReduction6 QcrSeedTrace.ell1) := by
    rw [seedReduction6_ell1]
    exact hy
  have h := regularPair_curveIdeal_of_reduction seedReduction6
    (firstCoordinateEval_surjective QcrSeedTrace.k 5 (-(MvPolynomial.X 1 + MvPolynomial.X 3))) QcrSeedTrace.ell0 QcrSeedTrace.ell1
    seedReduction6_kernel seedB6 seedQ6 hx hy'
  rw [seedB6_curveIdeal] at h
  exact h

end GradedLifting

section GenericFiberTrace

/-- Multiplication trace on a finite product is the unweighted sum of the
multiplication traces on its factors. -/
theorem algebra_trace_pi {R ι : Type*} [CommRing R] [Fintype ι]
    (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, Module.Free R (S i)] [∀ i, Module.Finite R (S i)]
    (x : ∀ i, S i) :
    Algebra.trace R (∀ i, S i) x = ∑ i, Algebra.trace R (S i) (x i) := by
  classical
  have hmul : Algebra.lmul R (∀ i, S i) x =
      ∑ i, ((LinearMap.single R S i).comp (Algebra.lmul R (S i) (x i))).comp
        (LinearMap.proj i) := by
    apply LinearMap.ext
    intro y
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', LinearMap.single_apply, Pi.mul_apply] using
      (LinearMap.sum_single_apply S (x * y)).symm
  rw [Algebra.trace_apply, hmul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
    LinearMap.proj_comp_single_same, LinearMap.id_comp]
  rfl

/-- A product decomposition identifies multiplication trace with the sum of
component traces, with no multiplicities. -/
theorem algebra_trace_eq_sum_of_equiv_pi {R A ι : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Fintype ι]
    (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, Module.Free R (S i)] [∀ i, Module.Finite R (S i)]
    (e : A ≃ₐ[R] ∀ i, S i) (x : A) :
    Algebra.trace R A x = ∑ i, Algebra.trace R (S i) (e x i) :=
  (Algebra.trace_eq_of_algEquiv e x).symm.trans (algebra_trace_pi S (e x))

/-- Component differential traces commute with summation on scalar multiples
of a common form pulled back from the base field. -/
theorem finiteDiffTrace_sum_smul_map {K F ι : Type}
    [CommRing K] [Field F] [Algebra K F] [Fintype ι]
    (E : ι → Type) [∀ i, Field (E i)]
    [∀ i, Algebra K (E i)] [∀ i, Algebra F (E i)]
    [∀ i, IsScalarTower K F (E i)] [∀ i, Algebra.IsSeparable F (E i)]
    (p : ℕ) (x : ∀ i, E i) (ω : deRhamModule K F p) :
    (∑ i, finiteDiffTrace K F (E i) p
      (x i • deRhamMap (IsScalarTower.toAlgHom K F (E i)) p ω)) =
        (∑ i, Algebra.trace F (E i) (x i)) • ω := by
  calc
    _ = ∑ i, Algebra.trace F (E i) (x i) • ω :=
      Finset.sum_congr rfl fun i _ ↦ finiteDiffTrace_smul_map K F (E i) p (x i) ω
    _ = _ := Finset.sum_smul.symm

/-- For a product of finite separable fields, the sum of differential traces
on a scalar multiple of a pulled-back form is its multiplication trace times the form. -/
theorem finiteDiffTrace_sum_eq_mulTrace {K F A ι : Type}
    [CommRing K] [Field F] [CommRing A] [Algebra K F] [Algebra F A]
    [Fintype ι] (E : ι → Type) [∀ i, Field (E i)]
    [∀ i, Algebra K (E i)] [∀ i, Algebra F (E i)]
    [∀ i, IsScalarTower K F (E i)]
    [∀ i, FiniteDimensional F (E i)] [∀ i, Algebra.IsSeparable F (E i)]
    (e : A ≃ₐ[F] ∀ i, E i) (p : ℕ) (x : A) (ω : deRhamModule K F p) :
    (∑ i, finiteDiffTrace K F (E i) p
      (e x i • deRhamMap (IsScalarTower.toAlgHom K F (E i)) p ω)) =
        Algebra.trace F A x • ω :=
  (finiteDiffTrace_sum_smul_map E p (e x) ω).trans
    (congrArg (fun c : F ↦ c • ω)
      (algebra_trace_eq_sum_of_equiv_pi (R := F) (A := A) E e x).symm)

/-- A reduced concrete generic fiber splits over the parameter function field
into its maximal-ideal residue fields. -/
def curveFiberAlgebraEquivProd_of_isReduced (hred : IsReduced curveFiberAlgebra) :
    curveFiberAlgebra ≃ₐ[RatFunc PfaffianField]
      ∀ m : MaximalSpectrum curveFiberAlgebra, curveFiberAlgebra ⧸ m.asIdeal := by
  have := hred
  exact
    { toRingEquiv := (IsArtinianRing.equivPi curveFiberAlgebra).toRingEquiv
      commutes' r := by
        ext m
        rfl }

/-- Multiplication trace on the reduced concrete generic fiber is the unweighted
sum of the traces of its actual maximal-ideal residue fields. -/
theorem curveFiberAlgebra_trace_eq_sum_of_isReduced (hred : IsReduced curveFiberAlgebra)
    (x : curveFiberAlgebra) :
    letI := Fintype.ofFinite (MaximalSpectrum curveFiberAlgebra)
    Algebra.trace (RatFunc PfaffianField) curveFiberAlgebra x =
      ∑ m : MaximalSpectrum curveFiberAlgebra,
        Algebra.trace (RatFunc PfaffianField) (curveFiberAlgebra ⧸ m.asIdeal)
          (Ideal.Quotient.mk m.asIdeal x) := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum curveFiberAlgebra)
  have (m : MaximalSpectrum curveFiberAlgebra) :
      Module.Free (RatFunc PfaffianField) (curveFiberAlgebra ⧸ m.asIdeal) :=
    @Module.Free.of_divisionRing (RatFunc PfaffianField) (curveFiberAlgebra ⧸ m.asIdeal)
      inferInstance (Submodule.Quotient.addCommGroup m.asIdeal)
      (Submodule.Quotient.module' m.asIdeal)
  have (m : MaximalSpectrum curveFiberAlgebra) :
      Module.Finite (RatFunc PfaffianField) (curveFiberAlgebra ⧸ m.asIdeal) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ (RatFunc PfaffianField) m.asIdeal).toLinearMap
      (Ideal.Quotient.mkₐ_surjective (RatFunc PfaffianField) m.asIdeal)
  exact algebra_trace_eq_sum_of_equiv_pi (R := RatFunc PfaffianField)
    (fun m : MaximalSpectrum curveFiberAlgebra ↦ curveFiberAlgebra ⧸ m.asIdeal)
    (curveFiberAlgebraEquivProd_of_isReduced hred) x

end GenericFiberTrace

end QcrSeedBindingConcrete
