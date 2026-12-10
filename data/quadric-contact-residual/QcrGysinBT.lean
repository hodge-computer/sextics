import Proposal.QcrGysinBindingFinal
import Proposal.QcrGysinClassFinal

/-!
# Curve pullback and trace comparison for the supported correspondence

The pullback of a two-component total cocycle to the curve loses its four-form
component. This gives the frame comparison from an explicit chart representative.
The coordinate change lifts to a projective automorphism and scales the top trace by
a unit. Affine translations act identically on even projective cohomology. The actual
projective incidence support admits excision to its two affine projection charts,
and the hypersurface inclusion identifies the support complements under base change.

The universal geometric trace identity is still an explicit input to the binding
constructor. A support-preserving divisor Gysin map and its identification with finite
differential trace followed by Laurent residue remain to be constructed.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrTraceForm QcrTraceFormInstance QcrCartierNonexact
open QcrGysinBinding QcrGysinBindingFinal
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceBridge (sX hX genericX H4XChi jXOpen_comp_sX hXOpen)
open scoped TensorProduct Matrix BigOperators

namespace QcrGysinBT

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_cup H_dR_cast
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] QcrHypersurfaceResidue.traceP5 H_dR_kunnethEquiv
attribute [local irreducible] QcrHypersurfaceResidue.H_dR_ProjSpace_even_equiv

section ProjectionCoordinates

variable (R : Type*) [CommRing R]

/-- The determinant-one coordinate change placing the projection forms first. -/
def projectionMatrix : Matrix (Fin 6) (Fin 6) R :=
  !![1, 0, 1, 0, 1, 0;
     0, 1, 0, 1, 0, 1;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

theorem projectionMatrix_upperTriangular : (projectionMatrix R).IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [projectionMatrix]

theorem projectionMatrix_det : (projectionMatrix R).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (projectionMatrix_upperTriangular R)]
  norm_num [projectionMatrix, Fin.prod_univ_succ]

/-- The six new homogeneous coordinates. -/
def projectionCoordinates : Fin 6 → MvPolynomial (Fin 6) R :=
  ![MvPolynomial.X 0 + MvPolynomial.X 2 + MvPolynomial.X 4,
    MvPolynomial.X 1 + MvPolynomial.X 3 + MvPolynomial.X 5,
    MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4, MvPolynomial.X 5]

/-- The inverse triangular substitution. -/
def inverseProjectionCoordinates : Fin 6 → MvPolynomial (Fin 6) R :=
  ![MvPolynomial.X 0 - MvPolynomial.X 2 - MvPolynomial.X 4,
    MvPolynomial.X 1 - MvPolynomial.X 3 - MvPolynomial.X 5,
    MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4, MvPolynomial.X 5]

/-- The polynomial automorphism implementing the proposed linear coordinate change. -/
def projectionPolynomialEquiv :
    MvPolynomial (Fin 6) R ≃ₐ[R] MvPolynomial (Fin 6) R :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval (projectionCoordinates R))
    (MvPolynomial.aeval (inverseProjectionCoordinates R))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;>
        simp [projectionCoordinates, inverseProjectionCoordinates, sub_eq_add_neg,
          add_assoc, add_left_comm, add_comm])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;>
        simp [projectionCoordinates, inverseProjectionCoordinates, sub_eq_add_neg,
          add_assoc, add_left_comm, add_comm])

/-- The two designated coordinates are exactly the finite-projection linear forms. -/
theorem projectionPolynomialEquiv_first (i : Fin 2) :
    projectionPolynomialEquiv R (MvPolynomial.X (Fin.castAdd 4 i)) =
      QcrCurveIncidence.projectionForms i := by
  change MvPolynomial.aeval (projectionCoordinates R) (MvPolynomial.X (Fin.castAdd 4 i)) = _
  rw [MvPolynomial.aeval_X]
  fin_cases i <;> rfl

end ProjectionCoordinates

section ProjectiveChange

open QcrHypersurfaceResidue

theorem projectionCoordinates_homogeneous (i : Fin 6) :
    (projectionCoordinates GenericField i).IsHomogeneous 1 := by
  fin_cases i <;> dsimp [projectionCoordinates]
  · exact ((MvPolynomial.isHomogeneous_X _ _).add
      (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
  · exact ((MvPolynomial.isHomogeneous_X _ _).add
      (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
  all_goals exact MvPolynomial.isHomogeneous_X _ _

theorem inverseProjectionCoordinates_homogeneous (i : Fin 6) :
    (inverseProjectionCoordinates GenericField i).IsHomogeneous 1 := by
  fin_cases i <;> dsimp [inverseProjectionCoordinates]
  · exact ((MvPolynomial.isHomogeneous_X _ _).sub
      (MvPolynomial.isHomogeneous_X _ _)).sub (MvPolynomial.isHomogeneous_X _ _)
  · exact ((MvPolynomial.isHomogeneous_X _ _).sub
      (MvPolynomial.isHomogeneous_X _ _)).sub (MvPolynomial.isHomogeneous_X _ _)
  all_goals exact MvPolynomial.isHomogeneous_X _ _

/-- The coordinate substitution preserves the projective grading. -/
def projectionGraded : ProjGrad GenericField 5 →+*ᵍ ProjGrad GenericField 5 where
  toRingHom := (projectionPolynomialEquiv GenericField).toRingHom
  map_mem {i} {x} hx := by
    change (MvPolynomial.aeval (projectionCoordinates GenericField) x).IsHomogeneous i
    simpa only [one_mul] using hx.aeval _ projectionCoordinates_homogeneous

/-- The inverse substitution also preserves the grading. -/
def inverseProjectionGraded : ProjGrad GenericField 5 →+*ᵍ ProjGrad GenericField 5 where
  toRingHom := (projectionPolynomialEquiv GenericField).symm.toRingHom
  map_mem {i} {x} hx := by
    change (MvPolynomial.aeval (inverseProjectionCoordinates GenericField) x).IsHomogeneous i
    simpa only [one_mul] using hx.aeval _ inverseProjectionCoordinates_homogeneous

/-- The actual projective automorphism induced contravariantly by the coordinate substitution. -/
def projChange : P5_K ≅ P5_K where
  hom := Proj.map projectionGraded
    (irrelevant_le_map_of_graded_surj _ (projectionPolynomialEquiv GenericField).surjective)
  inv := Proj.map inverseProjectionGraded
    (irrelevant_le_map_of_graded_surj _ (projectionPolynomialEquiv GenericField).symm.surjective)
  hom_inv_id := by
    rw [← Proj.map_comp]
    have h : projectionGraded.comp inverseProjectionGraded = GradedRingHom.id _ := by
      apply GradedRingHom.ext
      intro p
      exact (projectionPolynomialEquiv GenericField).apply_symm_apply p
    have aux (f : ProjGrad GenericField 5 →+*ᵍ ProjGrad GenericField 5)
        (hf : f = GradedRingHom.id _) (hirr : HomogeneousIdeal.irrelevant _ ≤
          (HomogeneousIdeal.irrelevant _).map f) : Proj.map f hirr = 𝟙 P5_K := by
      subst f
      exact Proj.map_id
    exact aux _ h _
  inv_hom_id := by
    rw [← Proj.map_comp]
    have h : inverseProjectionGraded.comp projectionGraded = GradedRingHom.id _ := by
      apply GradedRingHom.ext
      intro p
      exact (projectionPolynomialEquiv GenericField).symm_apply_apply p
    have aux (f : ProjGrad GenericField 5 →+*ᵍ ProjGrad GenericField 5)
        (hf : f = GradedRingHom.id _) (hirr : HomogeneousIdeal.irrelevant _ ≤
          (HomogeneousIdeal.irrelevant _).map f) : Proj.map f hirr = 𝟙 P5_K := by
      subst f
      exact Proj.map_id
    exact aux _ h _

theorem projChange_comp_sP5 : projChange.hom ≫ sP5 = sP5 := by
  refine projMap_comp_sProj (projZeroEquiv GenericField 5) (projZeroEquiv GenericField 5)
    projectionGraded _ (fun c ↦ (projectionPolynomialEquiv GenericField).commutes c)
    (fun i : Fin 6 ↦ MvPolynomial.X i) (mem_ProjGrad_X GenericField 5) ?_
  have h := projChange.hom.iSup_preimage_eq_top (iSup_projOpen_eq_top GenericField 5)
  simpa only [projChange, projOpen, Proj.map_preimage_basicOpen] using h

/-- The inverse images of the first two coordinate charts are the projection charts. -/
theorem projChange_preimage_first (i : Fin 2) :
    projChange.hom ⁻¹ᵁ projOpen GenericField 5 (Fin.castAdd 4 i) =
      Proj.basicOpen (ProjGrad GenericField 5) (QcrCurveIncidence.projectionForms i) := by
  change Proj.map projectionGraded _ ⁻¹ᵁ
    Proj.basicOpen _ (MvPolynomial.X (Fin.castAdd 4 i)) = _
  rw [Proj.map_preimage_basicOpen]
  exact congrArg (Proj.basicOpen (ProjGrad GenericField 5))
    (projectionPolynomialEquiv_first GenericField i)

/-- Pullback by the coordinate change is an actual automorphism on top cohomology. -/
def projChangeTopEquiv : H_dR sP5 hP5 10 ≃ₗ[GenericField] H_dR sP5 hP5 10 :=
  LinearEquiv.ofBijective (H_dR_pullback projChange_comp_sP5 hP5 hP5 10)
    (H_dR_pullback_bijective_of_isIso projChange_comp_sP5 hP5 hP5 10)

/-- An automorphism of a space equipped with a one-dimensional trace acts by a unit. -/
theorem exists_trace_unit {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] K) (f : V ≃ₗ[K] V) :
    ∃ c : Kˣ, ∀ z : V, e (f z) = (c : K) * e z := by
  have hne : e (f (e.symm 1)) ≠ 0 := by
    intro h
    have hz := e.injective (h.trans (map_zero e).symm)
    have hz' := f.injective (hz.trans (map_zero f).symm)
    have := congrArg e hz'
    simp only [LinearEquiv.apply_symm_apply, map_zero] at this
    exact one_ne_zero this
  refine ⟨Units.mk0 _ hne, fun z ↦ ?_⟩
  have hz : z = e z • e.symm 1 := by
    apply e.injective
    simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [hz]
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Coordinate change scales the top projective trace by a nonzero unit. -/
theorem traceP5_projChange : ∃ c : GenericFieldˣ, ∀ z : H_dR sP5 hP5 10,
    traceP5 (H_dR_pullback projChange_comp_sP5 hP5 hP5 10 z) =
      (c : GenericField) * traceP5 z :=
  exists_trace_unit traceP5 projChangeTopEquiv

end ProjectiveChange

section ProjectiveTranslations

open QcrHypersurfaceResidue

variable (K : Type) [Field K] (m : ℕ)

/-- Homogeneous coordinates for translation on the standard affine chart. -/
def translationPoly (a : Fin m → K) :
    MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
    (fun j ↦ MvPolynomial.X j.succ + MvPolynomial.C (a j) * MvPolynomial.X 0))

theorem translationPoly_X_zero (a : Fin m → K) :
    translationPoly K m a (MvPolynomial.X 0) = MvPolynomial.X 0 :=
  MvPolynomial.aeval_X _ _

theorem translationPoly_X_succ (a : Fin m → K) (j : Fin m) :
    translationPoly K m a (MvPolynomial.X j.succ) =
      MvPolynomial.X j.succ + MvPolynomial.C (a j) * MvPolynomial.X 0 :=
  MvPolynomial.aeval_X _ _

theorem translationPoly_C (a : Fin m → K) (c : K) :
    translationPoly K m a (MvPolynomial.C c) = MvPolynomial.C c :=
  (translationPoly K m a).commutes c

theorem translationPoly_add (a b : Fin m → K) :
    (translationPoly K m a).comp (translationPoly K m b) = translationPoly K m (a + b) := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [AlgHom.comp_apply, translationPoly_X_zero]
  · simp only [AlgHom.comp_apply, translationPoly_X_succ, map_add, map_mul,
      translationPoly_C, translationPoly_X_zero, Pi.add_apply]
    ring

theorem translationPoly_zero : translationPoly K m 0 = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact translationPoly_X_zero K m 0
  · simp only [translationPoly_X_succ, Pi.zero_apply, map_zero, zero_mul, add_zero,
      AlgHom.id_apply]

def translationPolyEquiv (a : Fin m → K) :
    MvPolynomial (Fin (m + 1)) K ≃ₐ[K] MvPolynomial (Fin (m + 1)) K :=
  AlgEquiv.ofAlgHom (translationPoly K m a) (translationPoly K m (-a))
    (by rw [translationPoly_add, add_neg_cancel, translationPoly_zero])
    (by rw [translationPoly_add, neg_add_cancel, translationPoly_zero])

def translationGraded (a : Fin m → K) : ProjGrad K m →+*ᵍ ProjGrad K m where
  toRingHom := (translationPoly K m a).toRingHom
  map_mem {i} {x} hx := by
    change (translationPoly K m a x).IsHomogeneous i
    have hc (j : Fin (m + 1)) :
        (Fin.cases (MvPolynomial.X 0)
          (fun j ↦ MvPolynomial.X j.succ + MvPolynomial.C (a j) * MvPolynomial.X 0) j :
            MvPolynomial (Fin (m + 1)) K).IsHomogeneous 1 := by
      refine Fin.cases (MvPolynomial.isHomogeneous_X _ _) (fun k ↦ ?_) j
      exact (MvPolynomial.isHomogeneous_X _ _).add
        ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _))
    simpa only [translationPoly, one_mul] using hx.aeval _ hc

theorem translationGraded_add (a b : Fin m → K) :
    (translationGraded K m a).comp (translationGraded K m b) =
      translationGraded K m (a + b) := by
  apply GradedRingHom.ext
  intro p
  exact AlgHom.congr_fun (translationPoly_add K m a b) p

theorem translationGraded_zero : translationGraded K m 0 = GradedRingHom.id _ := by
  apply GradedRingHom.ext
  intro p
  exact AlgHom.congr_fun (translationPoly_zero K m) p

theorem projectiveMap_eq_of_graded_eq
    (f g : ProjGrad K m →+*ᵍ ProjGrad K m) (hfg : f = g)
    (hf : HomogeneousIdeal.irrelevant _ ≤ (HomogeneousIdeal.irrelevant _).map f)
    (hg : HomogeneousIdeal.irrelevant _ ≤ (HomogeneousIdeal.irrelevant _).map g) :
    Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

/-- Translation extends to an automorphism of projective space. -/
def translationProj (a : Fin m → K) : ProjSpace K m ≅ ProjSpace K m where
  hom := Proj.map (translationGraded K m a)
    (irrelevant_le_map_of_graded_surj _ (translationPolyEquiv K m a).surjective)
  inv := Proj.map (translationGraded K m (-a))
    (irrelevant_le_map_of_graded_surj _ (translationPolyEquiv K m (-a)).surjective)
  hom_inv_id := by
    rw [← Proj.map_comp]
    exact (projectiveMap_eq_of_graded_eq K m _ _
      ((translationGraded_add K m a (-a)).trans
        (by rw [add_neg_cancel, translationGraded_zero])) _ _).trans Proj.map_id
  inv_hom_id := by
    rw [← Proj.map_comp]
    exact (projectiveMap_eq_of_graded_eq K m _ _
      ((translationGraded_add K m (-a) a).trans
        (by rw [neg_add_cancel, translationGraded_zero])) _ _).trans Proj.map_id

theorem translationProj_comp_structure (a : Fin m → K) :
    (translationProj K m a).hom ≫ sProjSpace K m = sProjSpace K m := by
  refine projMap_comp_sProj (projZeroEquiv K m) (projZeroEquiv K m)
    (translationGraded K m a) _ (fun c ↦ translationPoly_C K m a c)
    (fun i : Fin (m + 1) ↦ MvPolynomial.X i) (mem_ProjGrad_X K m) ?_
  have h := (translationProj K m a).hom.iSup_preimage_eq_top (iSup_projOpen_eq_top K m)
  simpa only [translationProj, projOpen, Proj.map_preimage_basicOpen] using h

variable [CharZero K]

def doubleCoordinateUnits : Fin (m + 1) → Kˣ :=
  Fin.cases 1 (fun _ ↦ Units.mk0 2 (by norm_num))

theorem translationGraded_double (a : Fin m → K) :
    (translationGraded K m a).comp (signedPermGraded K m 1 (doubleCoordinateUnits K m)) =
      (signedPermGraded K m 1 (doubleCoordinateUnits K m)).comp
        ((translationGraded K m a).comp (translationGraded K m a)) := by
  have h : (translationPoly K m a).comp
        (signedPermPoly K m 1 (doubleCoordinateUnits K m)).toAlgHom =
      (signedPermPoly K m 1 (doubleCoordinateUnits K m)).toAlgHom.comp
        ((translationPoly K m a).comp (translationPoly K m a)) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [AlgHom.comp_apply, translationPoly_X_zero, signedPermPoly_X,
        doubleCoordinateUnits]
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, signedPermPoly_X,
        Equiv.Perm.one_apply, doubleCoordinateUnits, Fin.cases_succ, Fin.cases_zero,
        Units.val_mk0, Units.val_one, map_mul, map_add, translationPoly_X_succ,
        translationPoly_X_zero, translationPoly_C]
      simp only [map_one, one_mul, ← MvPolynomial.algebraMap_eq,
        AlgEquiv.commutes, map_ofNat]
      ring
  apply GradedRingHom.ext
  intro p
  exact AlgHom.congr_fun h p

theorem translationProj_double (a : Fin m → K) :
    (translationProj K m a).hom ≫ signedPermProj K m 1 (doubleCoordinateUnits K m) =
      signedPermProj K m 1 (doubleCoordinateUnits K m) ≫
        ((translationProj K m a).hom ≫ (translationProj K m a).hom) := by
  dsimp only [signedPermProj, translationProj]
  rw [← Proj.map_comp, ← Proj.map_comp, ← Proj.map_comp]
  exact projectiveMap_eq_of_graded_eq K m _ _ (translationGraded_double K m a) _ _

omit [CharZero K] in
/-- An invertible pullback satisfying the doubling relation with a trivial action is trivial. -/
theorem pullback_eq_id_of_double_relation {Y : Scheme.{0}} [Y.IsSeparated]
    (sY : Y ⟶ Spec (CommRingCat.of K)) (hY : Nonempty (FinAffineCover Y))
    (t : Y ≅ Y) (s : Y ⟶ Y) (ht : t.hom ≫ sY = sY) (hs : s ≫ sY = sY)
    (hrel : t.hom ≫ s = s ≫ (t.hom ≫ t.hom)) (n : ℤ)
    (hS : H_dR_pullback hs hY hY n = LinearMap.id) :
    H_dR_pullback ht hY hY n = LinearMap.id := by
  have htt : (t.hom ≫ t.hom) ≫ sY = sY := by rw [Category.assoc, ht, ht]
  have hcongr (f g : Y ⟶ Y) (hfg : f = g) (hf : f ≫ sY = sY) (hg : g ≫ sY = sY) :
      H_dR_pullback hf hY hY n = H_dR_pullback hg hY hY n := by
    subst g
    rfl
  have h := hcongr (t.hom ≫ s) (s ≫ (t.hom ≫ t.hom)) hrel
    (by rw [Category.assoc, hs, ht]) (by rw [Category.assoc, htt, hs])
  let T := H_dR_pullback ht hY hY n
  let S := H_dR_pullback hs hY hY n
  have hlin : T.comp S = S.comp (T.comp T) :=
    (H_dR_pullback_comp ht hs hY hY hY n).symm.trans
      (h.trans ((H_dR_pullback_comp hs htt hY hY hY n).trans
        (congrArg S.comp (H_dR_pullback_comp ht ht hY hY hY n))))
  change T.comp (H_dR_pullback hs hY hY n) =
    (H_dR_pullback hs hY hY n).comp (T.comp T) at hlin
  rw [hS, LinearMap.id_comp, LinearMap.comp_id] at hlin
  apply LinearMap.ext
  intro z
  apply (H_dR_pullback_bijective_of_isIso ht hY hY n).1
  exact (LinearMap.congr_fun hlin z).symm

/-- Translation acts identically on even projective cohomology. The proof uses the relation
between translation and doubling, diagonal invariance, and invertibility of pullback. -/
theorem translationProj_pullback_even_eq_id (a : Fin m → K) (r : ℕ) (hr : r ≤ m) :
    H_dR_pullback (translationProj_comp_structure K m a)
      (hProjSpace K m) (hProjSpace K m) (Int.ofNat (2 * r)) = LinearMap.id :=
  pullback_eq_id_of_double_relation K (sProjSpace K m) (hProjSpace K m)
    (translationProj K m a) (signedPermProj K m 1 (doubleCoordinateUnits K m))
    (translationProj_comp_structure K m a)
    (signedPermProj_comp_sProj K m 1 (doubleCoordinateUnits K m))
    (translationProj_double K m a) (Int.ofNat (2 * r))
    (signedPermProj_diag_eq_id K m r hr (doubleCoordinateUnits K m))

/-- In particular, affine translations preserve the normalized top trace of `ℙ⁴`. -/
theorem traceP4_translation (a : Fin 4 → K)
    (z : H_dR (sProjSpace K 4) (hProjSpace K 4) 8) :
    H_dR_ProjSpace_even_equiv K 4 4 le_rfl
      (H_dR_pullback (translationProj_comp_structure K 4 a)
        (hProjSpace K 4) (hProjSpace K 4) 8 z) =
      H_dR_ProjSpace_even_equiv K 4 4 le_rfl z := by
  exact congrArg (H_dR_ProjSpace_even_equiv K 4 4 le_rfl)
    (LinearMap.congr_fun (translationProj_pullback_even_eq_id K 4 a 4 le_rfl) z)

end ProjectiveTranslations

section ProjectiveExcision

open CategoryTheory.Limits TopologicalSpace QcrHypersurfaceResidue
open QcrCurveIncidence

/-- The projective ambient space over the Pfaffian field, viewed over the generic field. -/
abbrev ambientP5L : Scheme.{0} := pullback sP sP5

abbrev projectivePrP : ambientP5L ⟶ P := pullback.fst sP sP5

abbrev projectivePr5 : ambientP5L ⟶ P5_K := pullback.snd sP sP5

def sAmbientP5L : ambientP5L ⟶ Spec (CommRingCat.of GenericField) := projectivePrP ≫ sP

instance projectivePr5_isAffineHom : IsAffineHom projectivePr5 := by
  refine ⟨fun V hV ↦ ?_⟩
  have h := (KProdData.ofPullback sP sP5).rect_affine (isAffineOpen_top P) hV
  change IsAffineOpen (projectivePrP ⁻¹ᵁ ⊤ ⊓ projectivePr5 ⁻¹ᵁ V) at h
  simpa only [Scheme.Hom.preimage_top, top_inf_eq] using h

def projectiveProductCover : FinAffineCover ambientP5L where
  m := (projStdCover GenericField 5).m
  open_ i := projectivePr5 ⁻¹ᵁ (projStdCover GenericField 5).open_ i
  isAffine i := ((projStdCover GenericField 5).isAffine i).preimage projectivePr5
  covers := projectivePr5.iSup_preimage_eq_top (projStdCover GenericField 5).covers

theorem hAmbientP5L : Nonempty (FinAffineCover ambientP5L) := ⟨projectiveProductCover⟩

/-- The actual curve morphism into the projective product. -/
def iCP5 : genericCurveScheme ⟶ ambientP5L :=
  pullback.lift curveToP genericCurveToProjective genericCurveToProjective_comp_structure.symm

theorem iCP5_comp_prP : iCP5 ≫ projectivePrP = curveToP :=
  pullback.lift_fst _ _ _

theorem iCP5_comp_pr5 : iCP5 ≫ projectivePr5 = genericCurveToProjective :=
  pullback.lift_snd _ _ _

instance iCP5_isProper : IsProper iCP5 := by
  have : IsProper (iCP5 ≫ projectivePrP) := by
    rw [iCP5_comp_prP]
    exact inferInstanceAs (IsProper QcrCurveSmooth.genericCurveStructure)
  exact IsProper.of_comp iCP5 projectivePrP

/-- The open complement of the actual closed incidence image in the projective product. -/
def projectiveCurveComplement : ambientP5L.Opens :=
  ⟨(Set.range iCP5)ᶜ, iCP5.isClosedMap.isClosed_range.isOpen_compl⟩

/-- The two-open excision neighbourhood `D(ℓ₀) ∪ D(ℓ₁)`. -/
def projectiveProjectionNeighbourhood : ambientP5L.Opens :=
  ⨆ a : Fin 2, projectivePr5 ⁻¹ᵁ projectionOpen a

/-- The excision neighbourhood has the stated two affine opens, rather than only an
abstract finite affine cover. -/
def projectiveProjectionCover : FinAffineCover projectiveProjectionNeighbourhood.toScheme where
  m := 2
  open_ a := projectiveProjectionNeighbourhood.ι ⁻¹ᵁ
    (projectivePr5 ⁻¹ᵁ projectionOpen a)
  isAffine a := by
    have hle : projectivePr5 ⁻¹ᵁ projectionOpen a ≤ projectiveProjectionNeighbourhood :=
      le_iSup (fun a : Fin 2 ↦ projectivePr5 ⁻¹ᵁ projectionOpen a) a
    apply projectiveProjectionNeighbourhood.ι.isAffineOpen_iff_of_isOpenImmersion.mp
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hle]
    exact (Proj.isAffineOpen_basicOpen projectiveGrading
      (projectionForms (R := GenericField) a) (projectionForms_mem_grading a)
      Nat.zero_lt_one).preimage projectivePr5
  covers := by
    rw [← Scheme.Hom.preimage_iSup]
    apply top_unique
    intro x _
    exact x.property

/-- In the changed projective coordinates, this is the standard two-coordinate open. -/
theorem projectiveProjectionNeighbourhood_eq_changed_coordinates :
    projectiveProjectionNeighbourhood = (projectivePr5 ≫ projChange.hom) ⁻¹ᵁ
      (⨆ a : Fin 2, projOpen GenericField 5 (Fin.castAdd 4 a)) := by
  rw [Scheme.Hom.preimage_iSup]
  apply congrArg iSup
  funext a
  rw [Scheme.Hom.comp_preimage, projChange_preimage_first]
  rfl

theorem iCP5_preimage_projectionOpen (a : Fin 2) :
    iCP5 ⁻¹ᵁ (projectivePr5 ⁻¹ᵁ projectionOpen a) = genericCurveOpen a := by
  rw [← Scheme.Hom.comp_preimage, iCP5_comp_pr5]
  exact genericCurveToProjective_preimage_projectionOpen a

theorem iCP5_preimage_projectionNeighbourhood :
    iCP5 ⁻¹ᵁ projectiveProjectionNeighbourhood = ⊤ := by
  unfold projectiveProjectionNeighbourhood
  rw [Scheme.Hom.preimage_iSup]
  simp only [iCP5_preimage_projectionOpen, genericCurveOpen_cover]

/-- Closedness of the image makes this a genuine support excision cover. -/
theorem projectiveCurveComplement_sup_projectionNeighbourhood :
    projectiveCurveComplement ⊔ projectiveProjectionNeighbourhood = ⊤ := by
  classical
  apply top_unique
  intro x _
  by_cases hx : x ∈ Set.range iCP5
  · obtain ⟨y, rfl⟩ := hx
    apply Or.inr
    have h : y ∈ iCP5 ⁻¹ᵁ projectiveProjectionNeighbourhood := by
      rw [iCP5_preimage_projectionNeighbourhood]
      trivial
    exact h
  · exact Or.inl hx

instance ambientP5L_isNoetherian : AlgebraicGeometry.IsNoetherian ambientP5L where
  toIsLocallyNoetherian := by
    have : LocallyOfFiniteType sP5 :=
      inferInstanceAs (LocallyOfFiniteType (sProjSpace GenericField 5))
    exact inferInstanceAs (IsLocallyNoetherian (pullback sP sP5))
  toCompactSpace := projectiveProductCover.compactSpace

theorem hProjectiveOpen (V : ambientP5L.Opens) :
    Nonempty (FinAffineCover V.toScheme) := by
  have : NoetherianSpace ambientP5L := AlgebraicGeometry.IsNoetherian.noetherianSpace
  have : CompactSpace V.toScheme := inferInstanceAs (CompactSpace (V : Set ambientP5L))
  exact ⟨finiteAffineCoverOfCompact V.toScheme⟩

/-- Excision for the actual incidence support in `P × ℙ⁵`, in every degree. -/
def projectiveCurveSupportExcision (n : ℤ) :
    H_dR_support (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
      hAmbientP5L (hProjectiveOpen projectiveCurveComplement) n ≃ₗ[GenericField]
    H_dR_support (j := ambientP5L.homOfLE
      (inf_le_right : projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood ≤
        projectiveProjectionNeighbourhood))
      (sX := projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (hProjectiveOpen projectiveProjectionNeighbourhood)
      (hProjectiveOpen (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood)) n :=
  H_dR_support_excision sAmbientP5L projectiveCurveComplement_sup_projectionNeighbourhood
    hAmbientP5L (hProjectiveOpen projectiveCurveComplement)
    (hProjectiveOpen projectiveProjectionNeighbourhood)
    (hProjectiveOpen (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood)) n

/-- Base change of the hypersurface inclusion to the Pfaffian field. -/
def ambientToProjective : ambientXL ⟶ ambientP5L :=
  pullback.lift prP (prX ≫ QcrHypersurfaceBridge.iX)
    (by rw [Category.assoc]; exact pullback.condition)

theorem ambientToProjective_comp_prP : ambientToProjective ≫ projectivePrP = prP :=
  pullback.lift_fst _ _ _

theorem ambientToProjective_comp_pr5 :
    ambientToProjective ≫ projectivePr5 = prX ≫ QcrHypersurfaceBridge.iX :=
  pullback.lift_snd _ _ _

theorem ambientToProjective_isPullback :
    IsPullback ambientToProjective prX projectivePr5 QcrHypersurfaceBridge.iX := by
  have h : IsPullback (ambientToProjective ≫ projectivePrP) prX sP
      (QcrHypersurfaceBridge.iX ≫ sP5) := by
    rw [ambientToProjective_comp_prP]
    exact IsPullback.of_hasPullback sP sX
  exact h.of_right ambientToProjective_comp_pr5 (IsPullback.of_hasPullback sP sP5)

instance ambientToProjective_isClosedImmersion : IsClosedImmersion ambientToProjective :=
  MorphismProperty.of_isPullback ambientToProjective_isPullback.flip
    (inferInstanceAs (IsClosedImmersion QcrHypersurfaceBridge.iX))

theorem iC_comp_ambientToProjective : iC ≫ ambientToProjective = iCP5 := by
  apply pullback.hom_ext
  · rw [Category.assoc, ambientToProjective_comp_prP, iC_comp_prP, iCP5_comp_prP]
  · rw [Category.assoc, ambientToProjective_comp_pr5, iC_comp_projective, iCP5_comp_pr5]

/-- The complement of the curve pulls back to the existing hypersurface support pair. -/
theorem ambientToProjective_preimage_curveComplement :
    ambientToProjective ⁻¹ᵁ projectiveCurveComplement = U_C := by
  ext x
  change ambientToProjective x ∉ Set.range iCP5 ↔ x ∈ U_C
  rw [mem_U_C_iff]
  change ambientToProjective x ∉ Set.range iCP5 ↔ x ∉ (iC.ker.support : Set ambientXL)
  rw [QcrGysinClassFinal.iC_support_eq_range]
  apply not_congr
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ambientToProjective.isClosedEmbedding.injective ?_⟩
    have h := congrArg (fun f : genericCurveScheme ⟶ ambientP5L ↦ f y)
      iC_comp_ambientToProjective
    exact h.trans hy
  · rintro ⟨y, rfl⟩
    exact ⟨y, (congrArg (fun f : genericCurveScheme ⟶ ambientP5L ↦ f y)
      iC_comp_ambientToProjective).symm⟩

end ProjectiveExcision

/-- The two constructions of the curve structure morphism agree. -/
theorem curveToK_eq_genericCurveToGenericField :
    curveToK = QcrCurveSmooth.genericCurveToGenericField := by
  apply QcrCurveSmooth.curveOpenCover.hom_ext
  intro i
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Spec.map (CommRingCat.ofHom genericToPfaffian))
      (curveChart_comp_toL i)).trans
      ((congrArg (· ≫ sP) (QcrCurveSmooth.genericCurveChart_structure i).symm).trans
        (Category.assoc _ _ _)))

/-- The curve-to-hypersurface map is a morphism over the coefficient field. -/
theorem curveToX_comp_sX : genericCurveToX ≫ sX = curveToK :=
  genericCurveToX_comp_sX.trans curveToK_eq_genericCurveToGenericField.symm

/-- Incidence into the product is a morphism over the coefficient field. -/
theorem iC_comp_sAmbientXL : iC ≫ sAmbientXL = curveToK :=
  (Category.assoc iC prP sP).symm.trans
    ((congrArg (· ≫ sP) iC_comp_prP).trans curveToK_eq_genericCurveToGenericField.symm)

section CurvePullback

variable {Y : Scheme.{0}} [Y.IsSeparated]
variable {sY : Y ⟶ Spec (CommRingCat.of GenericField)}
variable {f : genericCurveScheme ⟶ Y} (hf : f ≫ sY = curveToK)
variable (V : FinAffineCover Y) (U : FinAffineCover genericCurveScheme)
variable (rho : Fin U.m → Fin V.m) (hrho : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (rho i))

/-- Pullback of the three-form slot, with the chosen actual cover map. -/
def pulledThreeCochain (c : cechObj sY V.open_ 3 1) : cechObj curveToK U.open_ 3 1 :=
  (pullbackChainMap hf U V rho hrho).f 4
    ((cechDeRhamBicomplex sY V).twoStep 3 c 0) 3 1 ⟨rfl⟩

omit [Y.IsSeparated] in
/-- Pullback of a two-component representative has zero four-form component. -/
theorem pullback_twoStep (c : cechObj sY V.open_ 3 1)
    (b : cechObj sY V.open_ 4 0) :
    (pullbackChainMap hf U V rho hrho).f 4
      ((cechDeRhamBicomplex sY V).twoStep 3 c b) =
        (cechDeRhamBicomplex curveToK U).twoStep 3
          (pulledThreeCochain hf V U rho hrho c) 0 := by
  funext p q hpq alpha
  have hn : p + q = 4 := hpq.down
  cases q with
  | zero =>
    have hp : p = 4 := by omega
    subst p
    exact (curveAffine_deRham_four_eq_zero (IsAffineOpen.iInf fun i ↦ U.isAffine (alpha i))
      _).trans
        (curveAffine_deRham_four_eq_zero (IsAffineOpen.iInf fun i ↦ U.isAffine (alpha i))
          _).symm
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 3 := by omega
      subst p
      rfl
    | succ q =>
      change deRhamMap _ p 0 = 0
      exact map_zero _

/-- A chart formula for the three-form slot determines the entire pulled-back class. -/
theorem pullback_liftClass (hY : Nonempty (FinAffineCover Y))
    (c : cechObj sY V.open_ 3 1) (b : cechObj sY V.open_ 4 0)
    (hc : cechDiff sY V.open_ 3 1 c = 0)
    (hcb : cechDeRhamDH sY V 3 1 c = cechDiff sY V.open_ 4 0 b)
    (hb : cechDeRhamDH sY V 4 0 b = 0)
    (d : cechObj curveToK U.open_ 3 1) (hd : cechDiff curveToK U.open_ 3 1 d = 0)
    (hcd : pulledThreeCochain hf V U rho hrho c = d) :
    H_dR_pullback hf hCurve hY 4
      (H_dR_equiv sY hY V 4 (cechDeRhamLiftClass sY V 3 c b hc hcb hb)) =
        curvePureThreeClassOn U d hd := by
  rw [H_dR_pullback_eq_pullbackChainMap hf hCurve hY U V rho hrho 4]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  apply congrArg (H_dR_equiv curveToK hCurve U 4)
  apply congrArg ((cechDeRhamComplex curveToK U).boundariesInCycles 4).mkQ
  apply Subtype.ext
  exact (pullback_twoStep hf V U rho hrho c b).trans
    (congrArg (fun e ↦ (cechDeRhamBicomplex curveToK U).twoStep 3 e 0) hcd)

end CurvePullback

/-- Scalar multiplication of a pure three-form representative multiplies its total class. -/
theorem curvePureThreeClassOn_smul (U : FinAffineCover genericCurveScheme)
    (c : cechObj curveToK U.open_ 3 1) (hc : cechDiff curveToK U.open_ 3 1 c = 0)
    (k : GenericField) :
    curvePureThreeClassOn U (k • c) (by rw [map_smul, hc, smul_zero]) =
      k • curvePureThreeClassOn U c hc := by
  have he : (pureCurveCocycle U (k • c) (by rw [map_smul, hc, smul_zero])).val =
      k • (pureCurveCocycle U c hc).val := by
    funext p q hpq alpha
    have hn : p + q = 4 := hpq.down
    cases q with
    | zero =>
      have hp : p = 4 := by omega
      subst p
      exact (curveAffine_deRham_four_eq_zero
        (IsAffineOpen.iInf fun i ↦ U.isAffine (alpha i)) _).trans
          (curveAffine_deRham_four_eq_zero
            (IsAffineOpen.iInf fun i ↦ U.isAffine (alpha i)) _).symm
    | succ q =>
      cases q with
      | zero =>
        have hp : p = 3 := by omega
        subst p
        rfl
      | succ q => exact (smul_zero k).symm
  change H_dR_equiv curveToK hCurve U 4
    (((cechDeRhamComplex curveToK U).boundariesInCycles 4).mkQ
      (pureCurveCocycle U (k • c) _)) =
    k • H_dR_equiv curveToK hCurve U 4
      (((cechDeRhamComplex curveToK U).boundariesInCycles 4).mkQ (pureCurveCocycle U c hc))
  exact (congrArg (H_dR_equiv curveToK hCurve U 4)
    (congrArg ((cechDeRhamComplex curveToK U).boundariesInCycles 4).mkQ (Subtype.ext he))).trans
      ((congrArg (H_dR_equiv curveToK hCurve U 4)
        (map_smul ((cechDeRhamComplex curveToK U).boundariesInCycles 4).mkQ k
          (pureCurveCocycle U c hc))).trans
        (map_smul (H_dR_equiv curveToK hCurve U 4) k _))

/-- The frame comparison follows from the actual total representative and its chart pullback. -/
theorem pullback_frame_of_chart_formula (V : FinAffineCover genericX)
    (rho : Fin curveJacobianCover.m → Fin V.m)
    (hrho : ∀ i, curveJacobianCover.open_ i ≤ genericCurveToX ⁻¹ᵁ V.open_ (rho i))
    (a : Fin 33) (alpha : H_dR sX hX 4) (k : GenericField)
    (c : cechObj sX V.open_ 3 1) (b : cechObj sX V.open_ 4 0)
    (hc : cechDiff sX V.open_ 3 1 c = 0)
    (hcb : cechDeRhamDH sX V 3 1 c = cechDiff sX V.open_ 4 0 b)
    (hb : cechDeRhamDH sX V 4 0 b = 0)
    (hrep : alpha = H_dR_equiv sX hX V 4 (cechDeRhamLiftClass sX V 3 c b hc hcb hb))
    (hchart : pulledThreeCochain curveToX_comp_sX V curveJacobianCover rho hrho c =
      k • pullbackGamma a) :
    H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha = k • curveFrameClass a := by
  rw [hrep]
  exact (pullback_liftClass curveToX_comp_sX V curveJacobianCover rho hrho hX
    c b hc hcb hb (k • pullbackGamma a)
    (by rw [map_smul, pullbackGamma_closed, smul_zero]) hchart).trans
      (curvePureThreeClassOn_smul curveJacobianCover (pullbackGamma a)
        (pullbackGamma_closed a) k)

/-- The `(2,8)` Künneth component followed by hypersurface Gysin on the second factor. -/
def kunnethGysinComponent : H_dR sAmbientXL hAmbient 10 →ₗ[GenericField]
    H_dR sP hP 2 ⊗[GenericField]
      H_dR QcrHypersurfaceResidue.sP5 QcrHypersurfaceResidue.hP5 10 :=
  (TensorProduct.map LinearMap.id QcrHypersurfaceBridge.gysinX).comp
    ((HdRTensor.proj sP hP sX hX 2 8 rfl).comp
      (H_dR_kunnethEquiv ambientProductData hP hX hAmbient 10).symm.toLinearMap)

/-- The trace factorization is exact at the Künneth component level.
Identifying this component with a local supported pushforward is a separate geometric step. -/
theorem kunnethPushforward_traceX_factorization (z : H_dR sAmbientXL hAmbient 10) :
    kunnethPushforward ambientProductData hP hX hAmbient 2 8
      QcrHypersurfaceBridge.traceX z =
      TensorProduct.rid GenericField (H_dR sP hP 2)
        (TensorProduct.map LinearMap.id QcrHypersurfaceResidue.traceP5.toLinearMap
          (kunnethGysinComponent z)) := by
  have htrace : QcrHypersurfaceBridge.traceX =
      QcrHypersurfaceResidue.traceP5.toLinearMap.comp QcrHypersurfaceBridge.gysinX := by
    unfold QcrHypersurfaceBridge.traceX
    rfl
  unfold kunnethPushforward kunnethGysinComponent
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [htrace]
  apply congrArg (TensorProduct.rid GenericField (H_dR sP hP 2))
  exact (TensorProduct.map_map LinearMap.id QcrHypersurfaceResidue.traceP5.toLinearMap
    LinearMap.id QcrHypersurfaceBridge.gysinX _).symm

/-- The actual supported correspondence followed by the hypersurface trace. -/
def correspondenceTrace
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6) :
    H_dR sX hX 4 →ₗ[GenericField] H_dR sP hP 2 :=
  (kunnethPushforward ambientProductData hP hX hAmbient 2 8
    QcrHypersurfaceBridge.traceX).comp
      (((H_dR_cup sAmbientXL hAmbient 6 4)
        (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL)
          rfl hAmbient hUC 6 gammaSupp)).comp
        (H_dR_pullback ambientProductData.h₂ hAmbient hX 4))

/-- Restricting to the incidence curve and applying its unconditional direct trace. -/
def restrictedCurveTrace : H_dR sX hX 4 →ₗ[GenericField] H_dR sP hP 2 :=
  curveTrace_dR.comp (H_dR_pullback curveToX_comp_sX hCurve hX 4)

/-- Once the universal geometric trace comparison is proved, the chart frame comparison
supplies the binding, with the product of the two unit normalizations. -/
def frameTraceBinding_of_universal_trace
    (alphaFrame : Fin 33 → H_dR sX hX 4)
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (c₁ c₂ : GenericFieldˣ)
    (hframe : ∀ a : Fin 33, H_dR_pullback curveToX_comp_sX hCurve hX 4 (alphaFrame a) =
      (c₁ : GenericField) • curveFrameClass a)
    (hgeometry : correspondenceTrace gammaSupp = (c₂ : GenericField) • restrictedCurveTrace) :
    FrameTraceBinding QcrHypersurfaceBridge.traceX alphaFrame gammaSupp where
  normalization := c₂ * c₁
  eval_cup a := by
    have h := LinearMap.congr_fun hgeometry (alphaFrame a)
    change correspondenceTrace gammaSupp (alphaFrame a) =
      (c₂ : GenericField) • curveTrace_dR
        (H_dR_pullback curveToX_comp_sX hCurve hX 4 (alphaFrame a)) at h
    change correspondenceTrace gammaSupp (alphaFrame a) = _
    exact h.trans ((congrArg (fun z ↦ (c₂ : GenericField) • curveTrace_dR z) (hframe a)).trans
      ((congrArg ((c₂ : GenericField) • ·) (map_smul curveTrace_dR (c₁ : GenericField)
        (curveFrameClass a))).trans
        ((congrArg (fun z ↦ (c₂ : GenericField) • (c₁ : GenericField) • z)
          (curveTrace_dR_pullbackGamma a)).trans (smul_smul _ _ _))))

/-- Supported extraction from the universal trace comparison and the frame's chart
and character properties. The frame remains explicit until its compiled export is available. -/
theorem exists_nonzero_supported_chi_eigenvector_of_universal_trace
    (alphaFrame : Fin 33 → H_dR sX hX 4)
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (c₁ c₂ : GenericFieldˣ)
    (hframe : ∀ a : Fin 33, H_dR_pullback curveToX_comp_sX hCurve hX 4
      (alphaFrame a) = (c₁ : GenericField) • curveFrameClass a)
    (hgeometry : correspondenceTrace gammaSupp = (c₂ : GenericField) • restrictedCurveTrace)
    (hchi : ∀ a : Fin 33, alphaFrame a ∈ H4XChi)
    (hnonzero : ∃ a : Fin 33, concreteTraceFormClass a ≠ 0) :
    ∃ beta : H_dR sX hX 4, beta ≠ 0 ∧ beta ∈ H4XChi ∧
      H_dR_pullback jXOpen_comp_sX hXOpen hX 4 beta = 0 :=
  QcrGysinBindingFinal.exists_nonzero_supported_chi_eigenvector
    alphaFrame hchi gammaSupp
    (frameTraceBinding_of_universal_trace alphaFrame gammaSupp c₁ c₂ hframe hgeometry) hnonzero

section SplittingFieldDescent

variable {K F E N : Type} [CommRing K] [Field F] [Field E] [Field N]
variable [Algebra K F] [Algebra K E] [Algebra K N] [Algebra F E] [Algebra F N]
variable [IsScalarTower K F E] [IsScalarTower K F N]
variable [Algebra.IsSeparable F E] [Algebra.IsSeparable F N]

/-- An equality with the sum of split point values descends on absolute differential forms.
The geometric point-value calculation is the premise; descent itself uses injectivity. -/
theorem differentialTrace_eq_of_split_values {ι : Type} [Fintype ι]
    (sigma : ι → E →ₐ[F] N)
    (htrace : ∀ x : E, algebraMap F N (Algebra.trace F E x) = ∑ i, sigma i x)
    (p : ℕ) (omega : deRhamModule K E p) (theta : deRhamModule K F p)
    (hsplit : deRhamMap (IsScalarTower.toAlgHom K F N) p theta =
      ∑ i, deRhamMap ((sigma i).restrictScalars K) p omega) :
    theta = finiteDiffTrace K F E p omega := by
  apply deRhamMap_injective_of_isSeparable K F N p
  exact hsplit.trans (finiteDiffTrace_eq_sum_of_embeddings K F E N sigma htrace p omega).symm

end SplittingFieldDescent

end QcrGysinBT
