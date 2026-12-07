import Proposal.GeometricPencilMeromorphicForm
import Proposal.AffineResidueDeRhamComplex
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! The pole-three residue on the weighted quotient in the actual protected function field. -/
set_option maxHeartbeats 500000
noncomputable section

namespace CycleQ2ProtectedWeightedResidue
open HodgeComputer HodgeComputer.CechDeRham CycleQ2AffineDifferentials
open CycleQ2AffineHypersurface CycleQ2AffineClearing CycleQ2AffineExterior
open CycleQ2AffineWeightedTransfer (z u v parameter u_ne_zero parameter_mul_u)
open CycleQ2ProtectedPencilQuotient (equation numerator)

theorem ordinary_diff_eq_exteriorD3 : deRhamDiff ℂ K 3 = exteriorD3 := by
  apply exteriorD3_unique
  intro a i
  apply Subtype.ext
  rw [deRhamDiff_coe, wedgeOneThree_coe, Submodule.coe_smul_of_tower, Algebra.smul_def,
    deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap]
  have h : deRhamTotalDiff ℂ K ((thirdBasis i : Form 3) : ExteriorAlgebra K Omega) = 0 := by
    rw [thirdBasis_apply, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    simp [List.ofFn_succ, coordinateDifferential, Fin.removeNth, deRhamTotalDiff_mul]
  rw [h, mul_zero, add_zero]

/-- Coordinates (x,w,y,b,λ) in the function field of the actual protected hypersurface. -/
def coordinates : Fin 5 → K := ![z 0, u^2, z 2, z 3, parameter]

def weightedField : IntermediateField ℂ K := IntermediateField.adjoin ℂ (Set.range coordinates)
abbrev E := ↥weightedField
abbrev includeE : E →ₐ[ℂ] K := weightedField.val

def t (i : Fin 5) : E := ⟨coordinates i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩

theorem include_t (i : Fin 5) : includeE (t i) = coordinates i := rfl

/-- Substitute the tangential coordinates and leave x as the formal normal variable. -/
private def normalLine : AmbientPoly 4 →ₐ[ℂ] Polynomial K :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C u, Polynomial.C (z 2),
    Polynomial.C (z 3), Polynomial.C v]

private theorem line_deriv (p : AmbientPoly 4) :
    normalLine (MvPolynomial.pderiv 0 p) = Polynomial.derivative (normalLine p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [normalLine]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, ha]
    have hv : normalLine (MvPolynomial.pderiv 0 (MvPolynomial.X i)) =
        Polynomial.derivative (normalLine (MvPolynomial.X i)) := by
      fin_cases i <;> simp [normalLine, MvPolynomial.pderiv_X]
    rw [hv]
    ring

private theorem line_eval (p : AmbientPoly 4) : (normalLine p).eval (z 0) = affineMap p := by
  suffices h : (Polynomial.evalRingHom (z 0)).comp normalLine.toRingHom = affineMap from
    RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [normalLine, affineMap_constant]
  · intro i
    fin_cases i <;> simp [normalLine, z, u, v]

/-- Normal polynomial of a downstairs homogeneous polynomial on Z0=1. -/
def normalPolynomial {S : Type} [CommRing S] (c : Fin 5 → S)
    (p : MvPolynomial (Fin 5) S) : Polynomial S :=
  MvPolynomial.aeval ![1,Polynomial.X,Polynomial.C (c 2),Polynomial.C (c 3),Polynomial.C (c 1)] p

def Fnum : Polynomial E := normalPolynomial t (equation (t 4))
def Anum : Polynomial E := normalPolynomial t (numerator (t 4))

theorem map_normalEquation {S T : Type} [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]
    (f : S →ₐ[ℂ] T) (c : Fin 5 → S) :
    (normalPolynomial c (equation (c 4))).map f.toRingHom =
      normalPolynomial (f ∘ c) (equation (f (c 4))) := by
  simp [normalPolynomial, equation, AlgHom.commutes]

theorem map_normalNumerator {S T : Type} [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]
    (f : S →ₐ[ℂ] T) (c : Fin 5 → S) :
    (normalPolynomial c (numerator (c 4))).map f.toRingHom =
      normalPolynomial (f ∘ c) (numerator (f (c 4))) := by
  simp [normalPolynomial, numerator]

private theorem map_Fnum : Fnum.map includeE.toRingHom = normalLine affineF := by
  refine Eq.trans ?_ (congrArg normalLine CycleQ2AffineGeometry.affineF_formula.symm)
  simp [Fnum, normalPolynomial, equation, normalLine, include_t, coordinates,
    ← parameter_mul_u]
  ring

private theorem map_Anum : Anum.map includeE.toRingHom = normalLine affineA := by
  rw [CycleQ2AffineWeightedTransfer.affineA_formula]
  simp [Anum, normalPolynomial, numerator, normalLine, include_t, coordinates, ← parameter_mul_u]
  ring

def jet (n : ℕ) (p : Polynomial E) : E := (Polynomial.derivative^[n] p).eval (t 0)

private theorem map_jet (n : ℕ) (p : Polynomial E) (q : AmbientPoly 4)
    (hp : p.map includeE.toRingHom = normalLine q) :
    includeE (jet n p) = affineMap ((MvPolynomial.pderiv 0)^[n] q) := by
  have h : (Polynomial.derivative^[n] p).map includeE.toRingHom =
      normalLine ((MvPolynomial.pderiv 0)^[n] q) := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      simp only [Function.iterate_succ_apply', ← Polynomial.derivative_map, ih, line_deriv]
  change includeE.toRingHom ((Polynomial.derivative^[n] p).eval _) = _
  rw [← Polynomial.eval_map_apply includeE.toRingHom, h]
  exact line_eval _



def weightedNormalSource : E :=
  SplitHigherResidue.normalSourceTwo (jet 0 Anum) (jet 1 Anum) (jet 2 Anum)
    (jet 1 Fnum) (jet 2 Fnum) (jet 3 Fnum)

theorem weighted_equation_zero : jet 0 Fnum = 0 := by
  apply includeE.injective
  change includeE (jet 0 Fnum) = includeE 0
  rw [map_zero, map_jet 0 Fnum affineF map_Fnum]
  exact affineMap_F

theorem include_normalSource : includeE weightedNormalSource =
    CycleQ2AffineResidueClosure.affineNormalSource affineA := by
  simp only [weightedNormalSource, CycleQ2AffineResidueClosure.affineNormalSource,
    SplitHigherResidue.normalSourceTwo, map_mul, map_div₀, map_sub, map_add, map_pow, map_ofNat, map_one,
    map_jet _ _ _ map_Anum, map_jet _ _ _ map_Fnum]
  rfl

theorem include_normalDensity : includeE (jet 1 Fnum) = CycleQ2AffineExactness.normalDensity :=
  map_jet 1 _ _ map_Fnum

theorem weighted_normal_ne_zero : jet 1 Fnum ≠ 0 := by
  intro hz
  apply CycleQ2AffineExactness.normalDensity_ne_zero
  rw [← include_normalDensity, hz, map_zero]

def fourVolume {S : Type} [CommRing S] [Algebra ℂ S] (a b c e : S) : deRhamModule ℂ S 4 :=
  let δ := KaehlerDifferential.D ℂ S
  exteriorPower.ιMulti S 4 ![δ a,δ b,δ c,δ e]

def weightedResidue : deRhamModule ℂ E 4 :=
  (weightedNormalSource / (2 * jet 1 Fnum)) • fourVolume (t 1) (t 2) (t 3) (t 4)

theorem map_fourVolume {S T : Type} [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]
    (f : S →ₐ[ℂ] T) (a b c e : S) :
    deRhamMap f 4 (fourVolume a b c e) = fourVolume (f a) (f b) (f c) (f e) := by
  apply Subtype.ext
  simp [fourVolume, ExteriorAlgebra.ιMulti_apply, deRhamAlgMap_ι, kaehlerMap_D]

private theorem update_four {M : Type*} (a b c e s : M) :
    Function.update ![a,b,c,e] (0 : Fin 4) s = ![s,b,c,e] ∧
    Function.update ![a,b,c,e] (3 : Fin 4) s = ![a,b,c,s] := by
  constructor <;> funext i <;> fin_cases i <;> rfl

private theorem weighted_fourVolume {S : Type} [CommRing S] [Algebra ℂ S] (a y b l : S) :
    fourVolume (a^2) y b l = (2 : S) • fourVolume a y b (l*a) := by
  let δ := KaehlerDifferential.D ℂ S
  let alt := exteriorPower.ιMulti S 4 (M := KaehlerDifferential ℂ S)
  change alt ![δ (a^2), δ y, δ b, δ l] = (2 : S) • alt ![δ a, δ y, δ b, δ (l*a)]
  rw [pow_two, δ.leibniz, ← add_smul, ← two_mul,
    ← (update_four (δ a) (δ y) (δ b) (δ l) _).1, alt.map_update_smul,
    (update_four (δ a) (δ y) (δ b) (δ l) _).1, δ.leibniz,
    ← (update_four (δ a) (δ y) (δ b) (δ l) (l • δ a + a • δ l)).2, alt.map_update_add,
    alt.map_update_smul, alt.map_update_smul, (update_four (δ a) (δ y) (δ b) (δ l) _).2,
    (update_four (δ a) (δ y) (δ b) (δ l) _).2]
  have hz := alt.map_eq_zero_of_eq ![δ a,δ y,δ b,δ a] (i := 0) (j := 3) rfl (by decide)
  rw [hz, smul_zero, zero_add, smul_smul]

private theorem pull_volume :
    deRhamMap includeE 4 (fourVolume (t 1) (t 2) (t 3) (t 4)) = (2 : K) • volume := by
  have h : fourVolume u (z 2) (z 3) v = volume := by
    rfl
  rw [map_fourVolume]
  rw [show includeE (t 1) = u^2 from rfl, show includeE (t 2) = z 2 from rfl,
    show includeE (t 3) = z 3 from rfl, show includeE (t 4) = parameter from rfl]
  rw [weighted_fourVolume, parameter_mul_u, h]

local instance : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective

theorem pull_weightedResidue :
    deRhamMap includeE 4 weightedResidue = CycleQ2AffineExactness.residueSourceForm affineA := by
  rw [weightedResidue, deRhamMap_smul, pull_volume, map_div₀, map_mul, map_ofNat,
    include_normalSource, include_normalDensity, smul_smul, CycleQ2AffineExactness.residueSourceForm,
    div_mul_eq_div_div_swap, div_mul_cancel₀ _ (by norm_num : (2 : K) ≠ 0)]

/-- An ordinary three-form primitive over the explicit weighted subfield suffices for the
protected certificate. The denominator and vector field are recovered by the affine residue theorem. -/
theorem certificate_of_weighted_residue_exact
    (h : ∃ η : deRhamModule ℂ E 3, deRhamDiff ℂ E 3 η = weightedResidue) :
    HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨η,hη⟩ := h
  apply CycleQ2AffineExactness.protected_certificate_of_exact_residueSourceForm
  exact ⟨deRhamMap includeE 3 η, by rw [← ordinary_diff_eq_exteriorD3, ← deRhamMap_diff, hη, pull_weightedResidue]⟩

end CycleQ2ProtectedWeightedResidue
#print axioms CycleQ2ProtectedWeightedResidue.pull_weightedResidue
#print axioms CycleQ2ProtectedWeightedResidue.certificate_of_weighted_residue_exact
