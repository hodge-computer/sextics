import Proposal.GeometricProtectedWeightedResidue
import Proposal.GeometricPencilEtaleDescent
import Mathlib.RingTheory.Localization.Away.Basic

/-! The support-to-certificate implication for the actual weighted pencil. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
noncomputable section

namespace CycleQ2ProtectedWeightedSupport
open CycleQ2ProtectedWeightedResidue HodgeComputer HodgeComputer.CechDeRham
open CycleQ2ProtectedPencilQuotient (equation numerator)

/-- The coordinate algebra of the weighted image in its function field, on w and F_x nonzero.
Adjoining the inverses gives the coordinate ring of this principal open. -/
def chartRing : Subalgebra ℂ E :=
  Algebra.adjoin ℂ (Set.range t ∪ {(t 1)⁻¹, (jet 1 Fnum)⁻¹})

abbrev B := ↥chartRing
abbrev genericPoint : B →ₐ[ℂ] E := chartRing.val
def coord (i : Fin 5) : B :=
  ⟨t i, Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self i))⟩

/-- The named field really is the fraction field of the displayed chart. -/
theorem chart_fraction_field : IsFractionRing B E := by
  have hinj : Function.Injective (algebraMap B E) := fun _ _ h => Subtype.ext h
  let φ : FractionRing B →ₐ[B] E :=
    { IsFractionRing.lift hinj with commutes' := IsFractionRing.lift_algebraMap hinj }
  let ψ := φ.restrictScalars ℂ
  have hg : weightedField ≤ ψ.fieldRange.map includeE := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    apply (IntermediateField.mem_map _).mpr
    refine ⟨t i, ?_, rfl⟩
    exact ⟨algebraMap B (FractionRing B) (coord i), φ.commutes (coord i)⟩
  apply IsFractionRing.of_algEquiv (AlgEquiv.ofBijective φ ⟨φ.injective, ?_⟩)
  intro x
  obtain ⟨y, hy, hxy⟩ := (IntermediateField.mem_map _).mp (hg x.property)
  have he : y = x := Subtype.ext hxy
  exact he ▸ hy

def inverseNormal : B :=
  ⟨(jet 1 Fnum)⁻¹, Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl))⟩

private abbrev nPoly := normalPolynomial coord (numerator (coord 4))
private abbrev fPoly := normalPolynomial coord (equation (coord 4))

private theorem map_fPoly : fPoly.map genericPoint.toRingHom = Fnum :=
  map_normalEquation genericPoint coord

private theorem map_nPoly : nPoly.map genericPoint.toRingHom = Anum :=
  map_normalNumerator genericPoint coord

private def normalJet (n : ℕ) (p : Polynomial B) : B := (Polynomial.derivative^[n] p).eval (coord 0)

private theorem map_normalJet (n : ℕ) (p : Polynomial B) :
    genericPoint (normalJet n p) = jet n (p.map genericPoint.toRingHom) := by
  change genericPoint.toRingHom ((Polynomial.derivative^[n] p).eval (coord 0)) = _
  rw [← Polynomial.eval_map_apply genericPoint.toRingHom]
  suffices h : (Polynomial.derivative^[n] p).map genericPoint.toRingHom =
      Polynomial.derivative^[n] (p.map genericPoint.toRingHom) by rw [h]; rfl
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ← Polynomial.derivative_map, ih]

private def scaledVolume {S : Type} [CommRing S] [Algebra ℂ S] (a : S) (c : Fin 5 → S) :
    deRhamModule ℂ S 4 := a • fourVolume (c 1) (c 2) (c 3) (c 4)

private theorem map_scaledVolume {S T : Type} [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]
    (f : S →ₐ[ℂ] T) (a : S) (c : Fin 5 → S) :
    deRhamMap f 4 (scaledVolume a c) = scaledVolume (f a) (f ∘ c) := by
  simp [scaledVolume, deRhamMap_smul, map_fourVolume]

/-- Coefficient of the protected normal residue in the regular chart ring. -/
def residueCoefficient : B :=
  let n := fun i => normalJet i nPoly
  let f := fun i => normalJet i fPoly
  let h := inverseNormal
  algebraMap ℂ B (1/4) *
    (n 2*h^2 - (3*n 1*f 2 + n 0*f 3)*h^3 + 3*n 0*(f 2)^2*h^4) * h

theorem generic_residueCoefficient : genericPoint residueCoefficient =
    weightedNormalSource / (2 * jet 1 Fnum) := by
  simp only [residueCoefficient, map_mul, AlgHom.commutes, map_add, map_sub,
    map_pow, map_ofNat, map_normalJet, map_fPoly, map_nPoly]
  change algebraMap ℂ E (1/4) * (_ * (jet 1 Fnum)⁻¹ ^ 2 - _ * (jet 1 Fnum)⁻¹ ^ 3 +
    _ * (jet 1 Fnum)⁻¹ ^ 4) * (jet 1 Fnum)⁻¹ = _
  simp [weightedNormalSource, SplitHigherResidue.normalSourceTwo, div_eq_mul_inv, map_ofNat]
  ring

/-- The degree-four differential on the normal chart, with only the displayed normal derivative
in the denominator. The factor 1/4 includes the second normal residue and the double cover. -/
def chartResidue : deRhamModule ℂ B 4 :=
  scaledVolume residueCoefficient coord

theorem generic_chartResidue : deRhamMap genericPoint 4 chartResidue = weightedResidue := by
  rw [chartResidue, map_scaledVolume, generic_residueCoefficient]
  rfl

/-- A principal open on which the displayed four-form is a de Rham boundary. -/
def BoundaryOnOpen {S : Type} [CommRing S] [Algebra ℂ S] (s : S) (α : deRhamModule ℂ S 4) : Prop :=
  deRhamMap (IsScalarTower.toAlgHom ℂ S (Localization.Away s)) 4 α ∈
    LinearMap.range (deRhamDiff ℂ (Localization.Away s) 3)

private theorem boundary_at_point {S L : Type} [CommRing S] [CommRing L] [Algebra ℂ S] [Algebra ℂ L]
    (point : S →ₐ[ℂ] L) (s : S) (hs : IsUnit (point s)) (α : deRhamModule ℂ S 4)
    (h : BoundaryOnOpen s α) :
    ∃ η, deRhamDiff ℂ L 3 η = deRhamMap point 4 α := by
  obtain ⟨η,hη⟩ := h
  let extPoint : Localization.Away s →ₐ[ℂ] L := IsLocalization.Away.liftAlgHom s hs
  let inc := IsScalarTower.toAlgHom ℂ S (Localization.Away s)
  have he : extPoint.comp inc = point := by
    apply AlgHom.ext
    intro b
    exact IsLocalization.Away.lift_eq (S := Localization.Away s) s (g := point.toRingHom) hs b
  refine ⟨deRhamMap extPoint 3 η, ?_⟩
  rw [← deRhamMap_diff, hη]
  change ((deRhamMap extPoint 4).comp (deRhamMap inc 4)) α = _
  rw [← deRhamMap_comp, he]

section Spread
open scoped nonZeroDivisors
variable {R T : Type} [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T]
private def oneForm (s : R) : deRhamModule ℂ R 1 :=
  exteriorPower.ιMulti R 1 ![KaehlerDifferential.D ℂ R s]

private theorem map_oneForm (f : R →ₐ[ℂ] T) (s : R) :
    deRhamMap f 1 (oneForm s) = oneForm (f s) := by
  apply Subtype.ext
  simp [oneForm, ExteriorAlgebra.ιMulti_apply, deRhamAlgMap_ι, kaehlerMap_D]

private theorem diff_smul (s : R) (ξ : deRhamModule ℂ R 3) :
    deRhamDiff ℂ R 3 (s • ξ) = deRhamWedge ℂ R 1 3 (oneForm s) ξ + s • deRhamDiff ℂ R 3 ξ := by
  apply Subtype.ext
  simp [Algebra.smul_def, deRhamTotalDiff_mul]
  change _ = (oneForm s).1 * ξ.1
  simp [oneForm, ExteriorAlgebra.ιMulti_apply]

/-- The numerator of d(ξ/s) after multiplication by s². -/
private def clearedDiff (s : R) (ξ : deRhamModule ℂ R 3) : deRhamModule ℂ R 4 :=
  s • deRhamDiff ℂ R 3 ξ - deRhamWedge ℂ R 1 3 (oneForm s) ξ

private theorem clearedDiff_multiple (s : R) (ξ : deRhamModule ℂ R 3) :
    clearedDiff s (s • ξ) = s^2 • deRhamDiff ℂ R 3 ξ := by
  rw [clearedDiff, diff_smul, smul_add, map_smul, smul_smul, pow_two, add_sub_cancel_left]

private theorem map_clearedDiff (f : R →ₐ[ℂ] T) (s : R) (ξ : deRhamModule ℂ R 3) :
    deRhamMap f 4 (clearedDiff s ξ) = clearedDiff (f s) (deRhamMap f 3 ξ) := by
  simp [clearedDiff, deRhamMap_smul, deRhamMap_diff]
  exact (deRhamMap_wedge f 1 3 (oneForm s) ξ).trans (by rw [map_oneForm])

variable [IsDomain R] (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] [Algebra ℂ L] [IsScalarTower ℂ R L]

/-- Clearing the two denominators of a rational differential identity gives a single principal open. -/
theorem spread_generic_boundary (α : deRhamModule ℂ R 4) (η : deRhamModule ℂ L 3)
    (hη : deRhamDiff ℂ L 3 η = deRhamMap (IsScalarTower.toAlgHom ℂ R L) 4 α) :
    ∃ s : R, s ≠ 0 ∧ BoundaryOnOpen s α := by
  let f := IsScalarTower.toAlgHom ℂ R L
  have := isLocalizedModule_deRhamModule ℂ R L R⁰ 3
  have := isLocalizedModule_deRhamModule ℂ R L R⁰ 4
  -- Represent the generic three-form by b/s.
  obtain ⟨⟨b,s⟩,hb⟩ := IsLocalizedModule.surj R⁰ (deRhamMapA ℂ R L 3) η
  have hb' : deRhamMap f 3 b = f s • η := by
    change _ = algebraMap R L s • η
    rw [algebraMap_smul]
    exact hb.symm
  have e : deRhamMapA ℂ R L 4 (clearedDiff (s : R) b) = deRhamMapA ℂ R L 4 ((s:R)^2 • α) := by
    change deRhamMap f 4 _ = deRhamMap f 4 _
    rw [map_clearedDiff, hb', clearedDiff_multiple, hη, deRhamMap_smul, map_pow]
  -- A second denominator kills the difference of the two four-forms before localization.
  obtain ⟨r,hr⟩ := IsLocalizedModule.exists_of_eq (S := R⁰) e
  let t : R := s * r
  refine ⟨t, mul_ne_zero (nonZeroDivisors.ne_zero s.property) (nonZeroDivisors.ne_zero r.property), ?_⟩
  let g := IsScalarTower.toAlgHom ℂ R (Localization.Away t)
  have ht : IsUnit (g (s : R) * g (r : R)) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t
  obtain ⟨hs,hu⟩ := IsUnit.mul_iff.mp ht
  let ζ := (↑hs.unit⁻¹ : Localization.Away t) • deRhamMap g 3 b
  have hz : g (s : R) • ζ = deRhamMap g 3 b := by
    change g (s : R) • ((↑hs.unit⁻¹ : Localization.Away t) • _) = _
    rw [smul_smul, show g (s : R) * ↑hs.unit⁻¹ = 1 from hs.unit.mul_inv, one_smul]
  refine ⟨ζ, ?_⟩
  have eq := congrArg (deRhamMap g 4) hr
  change deRhamMap g 4 ((r : R) • clearedDiff (s : R) b) =
    deRhamMap g 4 ((r : R) • ((s : R)^2 • α)) at eq
  rw [deRhamMap_smul, map_clearedDiff, ← hz, clearedDiff_multiple, deRhamMap_smul,
    deRhamMap_smul, map_pow] at eq
  exact (hs.pow 2).smul_left_cancel.mp (hu.smul_left_cancel.mp eq)

end Spread

/-- Generic exactness of this residue is equivalent to a boundary on a single nonempty
principal open of the weighted chart. -/
theorem support_iff_weighted_residue_exact :
    (∃ s : B, s ≠ 0 ∧ BoundaryOnOpen s chartResidue) ↔
      ∃ η, deRhamDiff ℂ E 3 η = weightedResidue := by
  have := chart_fraction_field
  constructor
  · rintro ⟨s,hs,h⟩
    rw [← generic_chartResidue]
    exact boundary_at_point genericPoint s (isUnit_iff_ne_zero.mpr (fun e => hs (Subtype.ext e))) _ h
  · rintro ⟨η,hη⟩
    apply spread_generic_boundary E chartResidue η
    exact hη.trans generic_chartResidue.symm

/-- A boundary on any nonempty principal open of the weighted chart gives the protected certificate. -/
theorem certificate_of_boundary_on_open (s : B) (hs : s ≠ 0) (h : BoundaryOnOpen s chartResidue) :
    HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  certificate_of_weighted_residue_exact (support_iff_weighted_residue_exact.mp ⟨s,hs,h⟩)

private theorem w_unit : IsUnit (coord 1) := by
  let v : B := ⟨(t 1)⁻¹, Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_insert _ _))⟩
  have ht : t 1 ≠ 0 := by
    intro h
    apply pow_ne_zero 2 CycleQ2AffineWeightedTransfer.u_ne_zero
    exact (congrArg includeE h).trans (map_zero _)
  apply IsUnit.of_mul_eq_one v
  exact Subtype.ext (mul_inv_cancel₀ ht)

def BoundaryOnPairedOpen {S : Type} [CommRing S] [Algebra ℂ S] (d s : S) (α : deRhamModule ℂ S 4) : Prop :=
  let inc := IsScalarTower.toAlgHom ℂ S (Localization.Away s)
  let w := inc d
  ∃ η, deRhamDiff ℂ (CycleQ2PencilEtaleDescent.Cover w) 3 η =
    CycleQ2PencilEtaleDescent.pull w 4 (deRhamMap inc 4 α)

private theorem boundary_of_paired {S : Type} [CommRing S] [Algebra ℂ S] (d s : S) (hd : IsUnit d)
    (α : deRhamModule ℂ S 4) (h : BoundaryOnPairedOpen d s α) : BoundaryOnOpen s α := by
  let inc := IsScalarTower.toAlgHom ℂ S (Localization.Away s)
  let w := inc d
  have : Algebra.Etale (Localization.Away s) (CycleQ2PencilEtaleDescent.Cover w) :=
    CycleQ2PencilEtaleDescent.etale w
      (by simpa only [map_ofNat] using (isUnit_of_invertible (2 : ℂ)).map (algebraMap ℂ (Localization.Away s)))
      (hd.map inc)
  exact (CycleQ2PencilEtaleDescent.exact_pull_iff w 3 (deRhamMap inc 4 α)).mp h

/-- A boundary after adjoining the original square root of w also gives a certificate. -/
theorem certificate_of_boundary_on_paired_open (s : B) (hs : s ≠ 0)
    (h : BoundaryOnPairedOpen (coord 1) s chartResidue) :
    HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  certificate_of_boundary_on_open s hs (boundary_of_paired _ s w_unit _ h)

end CycleQ2ProtectedWeightedSupport
#print axioms CycleQ2ProtectedWeightedSupport.certificate_of_boundary_on_open
