import Proposal.QcrGysinClassFinal

/-!
# Cotangent coordinates for the localized incidence quotient

The polynomial model below has six differential coordinates after imposing the sextic
and normalization equations. Its comparison with the actual ambient refinement is
surjective and preserves the three incidence generators. Injectivity of that comparison,
coverage by the Jacobian refinements, and the global fundamental class remain open.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrCurveSmooth QcrGysinClass
open QcrGysinClassFinal HodgeComputer.CechDeRham
open scoped TensorProduct Matrix

namespace QcrGysinClassClosing

section PolynomialDifferentials

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] {σ : Type*}

/-- Extend a coefficient derivation while holding every polynomial variable fixed. -/
def coefficientDerivationLinearMap (δ : Derivation K L L) :
    MvPolynomial σ L →ₗ[K] MvPolynomial σ L :=
  (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap δ.toLinearMap ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem coefficientDerivationLinearMap_coeff (δ : Derivation K L L)
    (p : MvPolynomial σ L) (d : σ →₀ ℕ) :
    (coefficientDerivationLinearMap δ p).coeff d = δ (p.coeff d) := rfl

def coefficientDerivation (δ : Derivation K L L) :
    Derivation K (MvPolynomial σ L) (MvPolynomial σ L) :=
  Derivation.mk' (coefficientDerivationLinearMap δ) (by
    classical
    intro p q
    simp only [smul_eq_mul]
    rw [mul_comm q (coefficientDerivationLinearMap δ p)]
    ext d
    change δ ((p * q).coeff d) =
      (p * coefficientDerivationLinearMap δ q).coeff d +
        (coefficientDerivationLinearMap δ p * q).coeff d
    simp only [MvPolynomial.coeff_mul, coefficientDerivationLinearMap_coeff,
      map_sum, δ.leibniz, smul_eq_mul,
      Finset.sum_add_distrib]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))

theorem coefficientDerivation_C (δ : Derivation K L L) (a : L) :
    coefficientDerivation (σ := σ) δ (MvPolynomial.C a) = MvPolynomial.C (δ a) := by
  classical
  ext d
  change δ ((MvPolynomial.C a).coeff d) = (MvPolynomial.C (δ a)).coeff d
  by_cases h : (0 : σ →₀ ℕ) = d
  · simp only [MvPolynomial.coeff_C, h, ↓reduceIte]
  · simp only [MvPolynomial.coeff_C, h, ↓reduceIte, map_zero]

theorem coefficientDerivation_X (δ : Derivation K L L) (i : σ) :
    coefficientDerivation δ (MvPolynomial.X i) = 0 := by
  classical
  ext d
  change δ ((MvPolynomial.X i).coeff d) = 0
  simp only [MvPolynomial.coeff_X, apply_ite, δ.map_one_eq_zero, map_zero, ite_self]

theorem coefficientDerivation_lift_map (δ : Derivation K L L) :
    (coefficientDerivation (σ := σ) δ).liftKaehlerDifferential.restrictScalars L ∘ₗ
      KaehlerDifferential.map K K L (MvPolynomial σ L) =
        (Algebra.linearMap L (MvPolynomial σ L)).comp δ.liftKaehlerDifferential := by
  apply (KaehlerDifferential.linearMapEquivDerivation K L
    (M := MvPolynomial σ L)).injective
  apply Derivation.ext
  intro a
  change (coefficientDerivation δ).liftKaehlerDifferential
    (KaehlerDifferential.map K K L (MvPolynomial σ L)
      (KaehlerDifferential.D K L a)) =
        algebraMap L (MvPolynomial σ L) (δ.liftKaehlerDifferential
          (KaehlerDifferential.D K L a))
  rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D]
  exact coefficientDerivation_C δ a

theorem spatialDerivation_lift_map (i : σ) :
    ((MvPolynomial.pderiv i).restrictScalars K).liftKaehlerDifferential.restrictScalars L ∘ₗ
      KaehlerDifferential.map K K L (MvPolynomial σ L) = 0 := by
  apply (KaehlerDifferential.linearMapEquivDerivation K L
    (M := MvPolynomial σ L)).injective
  apply Derivation.ext
  intro a
  change ((MvPolynomial.pderiv i).restrictScalars K).liftKaehlerDifferential
    (KaehlerDifferential.map K K L (MvPolynomial σ L)
      (KaehlerDifferential.D K L a)) = 0
  rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
  exact MvPolynomial.pderiv_C

variable {ι : Type*} [Fintype ι] [Fintype σ]

def polynomialCotangentVectors (b : Module.Basis ι L (KaehlerDifferential K L)) :
    ι ⊕ σ → KaehlerDifferential K (MvPolynomial σ L) :=
  Sum.elim (fun i ↦ KaehlerDifferential.map K K L (MvPolynomial σ L) (b i))
    (fun j ↦ KaehlerDifferential.D K (MvPolynomial σ L) (MvPolynomial.X j))

private theorem polynomialCotangentVectors_linearIndependent
    (b : Module.Basis ι L (KaehlerDifferential K L)) :
    LinearIndependent (MvPolynomial σ L) (polynomialCotangentVectors (σ := σ) b) := by
  classical
  let S := MvPolynomial σ L
  let v := polynomialCotangentVectors (σ := σ) b
  let δ (i : ι) := (b.coord i).compDer (KaehlerDifferential.D K L)
  have hδ (i : ι) : (δ i).liftKaehlerDifferential = b.coord i :=
    (KaehlerDifferential.linearMapEquivDerivation K L (M := L)).injective
      (Derivation.ext (Derivation.liftKaehlerDifferential_comp_D (δ i)))
  let ψ : ι ⊕ σ → KaehlerDifferential K S →ₗ[S] S :=
    Sum.elim (fun i ↦ (coefficientDerivation (σ := σ) (δ i)).liftKaehlerDifferential)
      (fun j ↦ ((MvPolynomial.pderiv j).restrictScalars K).liftKaehlerDifferential)
  have hdiag (i : ι ⊕ σ) : ψ i (v i) = 1 := by
    cases i with
    | inl i =>
      have h := LinearMap.congr_fun (coefficientDerivation_lift_map (σ := σ) (δ i)) (b i)
      change ψ (Sum.inl i) (v (Sum.inl i)) =
        algebraMap L S ((δ i).liftKaehlerDifferential (b i)) at h
      rw [h, hδ, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, map_one]
    | inr i =>
      change ((MvPolynomial.pderiv i).restrictScalars K).liftKaehlerDifferential
        (KaehlerDifferential.D K S (MvPolynomial.X i)) = 1
      rw [Derivation.liftKaehlerDifferential_comp_D]
      change MvPolynomial.pderiv i (MvPolynomial.X i) = 1
      rw [MvPolynomial.pderiv_X_self]
  have hoff (i j : ι ⊕ σ) (hij : i ≠ j) : ψ i (v j) = 0 := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have h := LinearMap.congr_fun (coefficientDerivation_lift_map (σ := σ) (δ i)) (b j)
        change ψ (Sum.inl i) (v (Sum.inl j)) =
          algebraMap L S ((δ i).liftKaehlerDifferential (b j)) at h
        rw [h, hδ, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (fun he ↦ hij (congrArg Sum.inl he)), map_zero]
      | inr j =>
        change (coefficientDerivation (δ i)).liftKaehlerDifferential
          (KaehlerDifferential.D K S (MvPolynomial.X j)) = 0
        rw [Derivation.liftKaehlerDifferential_comp_D, coefficientDerivation_X]
    | inr i =>
      cases j with
      | inl j =>
        exact LinearMap.congr_fun (spatialDerivation_lift_map (K := K) (L := L) i) (b j)
      | inr j =>
        change ((MvPolynomial.pderiv i).restrictScalars K).liftKaehlerDifferential
          (KaehlerDifferential.D K S (MvPolynomial.X j)) = 0
        rw [Derivation.liftKaehlerDifferential_comp_D]
        change MvPolynomial.pderiv i (MvPolynomial.X j) = 0
        rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (fun he ↦ hij (congrArg Sum.inr he.symm))]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := (map_sum (ψ i) _ _).symm.trans ((congrArg (ψ i) hc).trans (map_zero (ψ i)))
  have hsingle : ∑ x : ι ⊕ σ, ψ i (c x • v x) = c i := by
    rw [Finset.sum_eq_single i
      (fun x _ hx ↦ by rw [map_smul, hoff i x hx.symm, smul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim),
      map_smul, hdiag i, smul_eq_mul, mul_one]
  exact hsingle.symm.trans h

omit [Fintype σ] in
private theorem polynomialCotangentVectors_span
    (b : Module.Basis ι L (KaehlerDifferential K L)) :
    ⊤ ≤ Submodule.span (MvPolynomial σ L) (Set.range (polynomialCotangentVectors (σ := σ) b)) := by
  let S := MvPolynomial σ L
  let T := Submodule.span S (Set.range (polynomialCotangentVectors (σ := σ) b))
  have hbase (ω : KaehlerDifferential K L) :
      KaehlerDifferential.map K K L S ω ∈ T := by
    rw [← b.sum_repr ω, map_sum]
    refine T.sum_mem fun i _ ↦ ?_
    rw [map_smul]
    exact (T.restrictScalars L).smul_mem _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
  rw [← KaehlerDifferential.span_range_derivation K S]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  change KaehlerDifferential.D K S p ∈ T
  induction p using MvPolynomial.induction_on with
  | C a => exact (KaehlerDifferential.map_D K K L S a) ▸
      hbase (KaehlerDifferential.D K L a)
  | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
  | mul_X p j hp =>
    rw [Derivation.leibniz]
    exact T.add_mem
      (T.smul_mem _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)) (T.smul_mem _ hp)

/-- Polynomial variables and a coefficient cotangent basis give the absolute cotangent basis. -/
def polynomialCotangentBasis (b : Module.Basis ι L (KaehlerDifferential K L)) :
    Module.Basis (ι ⊕ σ) (MvPolynomial σ L)
      (KaehlerDifferential K (MvPolynomial σ L)) :=
  Module.Basis.mk (polynomialCotangentVectors_linearIndependent b)
    (polynomialCotangentVectors_span b)

@[simp]
theorem polynomialCotangentBasis_apply (b : Module.Basis ι L (KaehlerDifferential K L))
    (i : ι ⊕ σ) : polynomialCotangentBasis (σ := σ) b i = polynomialCotangentVectors b i :=
  Module.Basis.mk_apply _ _ _

theorem polynomialCotangentBasis_spatial_repr_D
    (b : Module.Basis ι L (KaehlerDifferential K L)) (p : MvPolynomial σ L) (j : σ) :
    (polynomialCotangentBasis b).repr
      (KaehlerDifferential.D K (MvPolynomial σ L) p) (Sum.inr j) = MvPolynomial.pderiv j p := by
  classical
  have hcoord : (polynomialCotangentBasis b).coord (Sum.inr j) =
      ((MvPolynomial.pderiv j).restrictScalars K).liftKaehlerDifferential := by
    refine (polynomialCotangentBasis b).ext fun i ↦ ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, polynomialCotangentBasis_apply]
    cases i with
    | inl i =>
      rw [Finsupp.single_eq_of_ne Sum.inl_ne_inr.symm]
      exact (LinearMap.congr_fun (spatialDerivation_lift_map (K := K) (L := L) j) (b i)).symm
    | inr i =>
      change Finsupp.single (Sum.inr i) (1 : MvPolynomial σ L) (Sum.inr j) =
        ((MvPolynomial.pderiv j).restrictScalars K).liftKaehlerDifferential
          (KaehlerDifferential.D K (MvPolynomial σ L) (MvPolynomial.X i))
      rw [Derivation.liftKaehlerDifferential_comp_D]
      change Finsupp.single (Sum.inr i) (1 : MvPolynomial σ L) (Sum.inr j) =
        MvPolynomial.pderiv j (MvPolynomial.X i)
      rw [MvPolynomial.pderiv_X, Pi.single_apply, Finsupp.single_apply]
      by_cases h : i = j
      · subst h; simp only [↓reduceIte]
      · simp only [Sum.inr.injEq, h, ↓reduceIte]
  exact (LinearMap.congr_fun hcoord (KaehlerDifferential.D K (MvPolynomial σ L) p)).trans
    (Derivation.liftKaehlerDifferential_comp_D _ p)

end PolynomialDifferentials

section BasisExtension

/-- A unit coordinate minor allows the prescribed vectors to replace the corresponding basis part. -/
theorem exists_basis_extending_of_isUnit_initialMinor
    {A M ι κ : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Fintype ι] [Fintype κ] [DecidableEq ι] (b : Module.Basis (ι ⊕ κ) A M) (v : ι → M)
    (hu : IsUnit (Matrix.of fun i j : ι ↦ b.repr (v j) (Sum.inl i)).det) :
    ∃ c : Module.Basis (ι ⊕ κ) A M,
      (∀ i, c (Sum.inl i) = v i) ∧ (∀ j, c (Sum.inr j) = b (Sum.inr j)) := by
  classical
  let w : ι ⊕ κ → M := Sum.elim v (fun j ↦ b (Sum.inr j))
  let P : Matrix ι ι A := Matrix.of fun i j ↦ b.repr (v j) (Sum.inl i)
  let Q : Matrix κ ι A := Matrix.of fun i j ↦ b.repr (v j) (Sum.inr i)
  have hmat : b.toMatrix w = Matrix.fromBlocks P 0 Q 1 := by
    ext i j
    cases i <;> cases j
    · rfl
    · simp only [Module.Basis.toMatrix_apply, w, Sum.elim_inr, Module.Basis.repr_self,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact Finsupp.single_eq_of_ne Sum.inl_ne_inr
    · rfl
    · simp only [Module.Basis.toMatrix_apply, w, Sum.elim_inr, Module.Basis.repr_self,
        Finsupp.single_apply, Sum.inr.injEq, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, eq_comm]
  have hdet : IsUnit (b.toMatrix w).det := by
    rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hu
  let c := b.map (Matrix.toLinearEquiv b (b.toMatrix w) hdet)
  have hc (i : ι ⊕ κ) : c i = w i := by
    rw [Module.Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self]
    exact b.sum_repr (w i)
  exact ⟨c, fun i ↦ hc (Sum.inl i), fun j ↦ hc (Sum.inr j)⟩

end BasisExtension

section LocalizedPolynomialCoordinates

abbrev SpatialPolynomial := MvPolynomial (Fin 6) PfaffianField

private theorem jacobianBasisIndex_bijective (v : Fin 6) :
    Function.Bijective
      (Sum.elim (fun k : Fin 5 ↦ Sum.inr (v.succAbove k))
        (Fin.cases (Sum.inr v) (fun i : Fin 2 ↦ Sum.inl i))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by decide⟩
  intro x y hxy
  cases x with
  | inl kx =>
    cases y with
    | inl ky => exact congrArg Sum.inl (v.succAbove_right_injective (Sum.inr.inj hxy))
    | inr jy =>
      refine Fin.cases ?_ (fun _ h ↦ nomatch h) jy hxy
      intro h; exact (v.succAbove_ne kx (Sum.inr.inj h)).elim
  | inr jx =>
    cases y with
    | inl ky =>
      refine Fin.cases ?_ (fun _ h ↦ nomatch h) jx hxy
      intro h; exact (v.succAbove_ne ky (Sum.inr.inj h).symm).elim
    | inr jy =>
      refine Fin.cases (fun h ↦ Fin.cases (fun _ ↦ rfl) (fun _ h ↦ nomatch h) jy h)
        (fun ix h ↦ Fin.cases (fun h ↦ nomatch h)
          (fun iy h ↦ congrArg (Sum.inr ∘ Fin.succ) (Sum.inl.inj h)) jy h) jx hxy

/-- Five pivot coordinates, followed by the free spatial coordinate and two base coordinates. -/
def jacobianBasisIndex (v : Fin 6) : (Fin 5 ⊕ Fin 3) ≃ (Fin 2 ⊕ Fin 6) :=
  Equiv.ofBijective
    (Sum.elim (fun k ↦ Sum.inr (v.succAbove k))
      (Fin.cases (Sum.inr v) (fun i ↦ Sum.inl i)))
    (jacobianBasisIndex_bijective v)

def localizedPolynomialBasis (D : SpatialPolynomial) (v : Fin 6) :
    Module.Basis (Fin 5 ⊕ Fin 3) (Localization.Away D)
      (KaehlerDifferential GenericField (Localization.Away D)) := by
  have : Algebra.FormallyEtale SpatialPolynomial (Localization.Away D) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.Away D) (Submonoid.powers D)
  exact (((polynomialCotangentBasis (σ := Fin 6) pfaffianKaehlerBasis).reindex
    (jacobianBasisIndex v).symm).baseChange (Localization.Away D)).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField
        SpatialPolynomial (Localization.Away D))

theorem localizedPolynomialBasis_spatial_repr_D (D p : SpatialPolynomial) (v : Fin 6)
    (k : Fin 5) :
    (localizedPolynomialBasis D v).repr
      (KaehlerDifferential.D GenericField (Localization.Away D)
        (algebraMap SpatialPolynomial (Localization.Away D) p)) (Sum.inl k) =
      algebraMap SpatialPolynomial (Localization.Away D) (MvPolynomial.pderiv (v.succAbove k) p) := by
  have : Algebra.FormallyEtale SpatialPolynomial (Localization.Away D) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.Away D) (Submonoid.powers D)
  change (((polynomialCotangentBasis (σ := Fin 6) pfaffianKaehlerBasis).reindex
    (jacobianBasisIndex v).symm).baseChange (Localization.Away D)).repr
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField
        SpatialPolynomial (Localization.Away D)).symm _) (Sum.inl k) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Module.Basis.baseChange_repr_tmul, Module.Basis.repr_reindex_apply]
  change ((polynomialCotangentBasis pfaffianKaehlerBasis).repr
    (KaehlerDifferential.D GenericField SpatialPolynomial p) (Sum.inr (v.succAbove k))) •
      (1 : Localization.Away D) = _
  rw [polynomialCotangentBasis_spatial_repr_D, Algebra.smul_def, mul_one]

def polynomialJacobianMatrix (t : Fin 5 → SpatialPolynomial) (v : Fin 6) :
    Matrix (Fin 5) (Fin 5) SpatialPolynomial :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv (v.succAbove j) (t i)

theorem exists_localized_jacobianBasis (t : Fin 5 → SpatialPolynomial) (v : Fin 6)
    (D : SpatialPolynomial)
    (hu : IsUnit ((polynomialJacobianMatrix t v).map
      (algebraMap SpatialPolynomial (Localization.Away D))).det) :
    ∃ b : Module.Basis (Fin 8) (Localization.Away D)
        (KaehlerDifferential GenericField (Localization.Away D)),
      ∀ i : Fin 5, b (Fin.castAdd 3 i) =
        KaehlerDifferential.D GenericField (Localization.Away D)
          (algebraMap SpatialPolynomial (Localization.Away D) (t i)) := by
  let b := localizedPolynomialBasis D v
  let w : Fin 5 → KaehlerDifferential GenericField (Localization.Away D) := fun i ↦
    KaehlerDifferential.D GenericField (Localization.Away D)
      (algebraMap SpatialPolynomial (Localization.Away D) (t i))
  have hmat : (Matrix.of fun i j : Fin 5 ↦ b.repr (w j) (Sum.inl i)) =
      ((polynomialJacobianMatrix t v).map
        (algebraMap SpatialPolynomial (Localization.Away D)))ᵀ := by
    ext i j
    exact localizedPolynomialBasis_spatial_repr_D D (t j) v i
  have hminor : IsUnit (Matrix.of fun i j : Fin 5 ↦ b.repr (w j) (Sum.inl i)).det := by
    rw [hmat, Matrix.det_transpose]
    exact hu
  obtain ⟨c, hc, _⟩ := exists_basis_extending_of_isUnit_initialMinor b w hminor
  refine ⟨c.reindex (finSumFinEquiv (m := 5) (n := 3)), fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd]
  exact hc i

/-- Impose the first two differential coordinates, retaining a six-element cotangent basis. -/
theorem exists_six_basis_after_two_coordinate_quotients
    {A : Type*} [CommRing A] [Algebra GenericField A]
    (t : Fin 5 → A) (b : Module.Basis (Fin 8) A (KaehlerDifferential GenericField A))
    (hb : ∀ i : Fin 5, b (Fin.castAdd 3 i) = KaehlerDifferential.D GenericField A (t i)) :
    let B := A ⧸ Ideal.span {t 0}
    let C := B ⧸ Ideal.span {algebraMap A B (t 1)}
    ∃ c : Module.Basis (Fin 6) C (KaehlerDifferential GenericField C),
      ∀ i : Fin 3, c (Fin.castAdd 3 i) =
        KaehlerDifferential.D GenericField C
          (algebraMap B C (algebraMap A B (t i.succ.succ))) := by
  let B := A ⧸ Ideal.span {t 0}
  let C := B ⧸ Ideal.span {algebraMap A B (t 1)}
  obtain ⟨b₇, hb₇⟩ := exists_kaehlerBasis_quotient_coordinate (K := GenericField)
    (n := 7) (t 0) b (hb 0)
  have h₇ : b₇ 0 = KaehlerDifferential.D GenericField B (algebraMap A B (t 1)) :=
    (hb₇ 0).trans ((congrArg (KaehlerDifferential.map GenericField GenericField A B)
      (hb 1)).trans (KaehlerDifferential.map_D GenericField GenericField A B (t 1)))
  obtain ⟨b₆, hb₆⟩ := exists_kaehlerBasis_quotient_coordinate (K := GenericField)
    (n := 6) (algebraMap A B (t 1)) b₇ h₇
  refine ⟨b₆, fun i ↦ (hb₆ (Fin.castAdd 3 i)).trans ?_⟩
  have hi : (Fin.castAdd 3 i).succ.succ = Fin.castAdd 3 i.succ.succ := Fin.ext rfl
  exact (congrArg (KaehlerDifferential.map GenericField GenericField B C)
    ((hb₇ (Fin.castAdd 3 i).succ).trans
      ((congrArg (KaehlerDifferential.map GenericField GenericField A B)
        ((congrArg b hi).trans (hb i.succ.succ))).trans
          (KaehlerDifferential.map_D GenericField GenericField A B (t i.succ.succ))))).trans
    (KaehlerDifferential.map_D GenericField GenericField B C _)

end LocalizedPolynomialCoordinates

section FormalAmbientModel

variable (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
  (hr : r ∈ pivotCurveIndices i j) (v : Fin 6)

def formalRefinementDenominator : SpatialPolynomial :=
  (familyB genericParameters i j * refinementCoefficientPolynomial i j r) *
    (polynomialJacobianMatrix (ambientJacobianEquations a i j hij r hr) v).det

abbrev FormalPolynomialLocalization := Localization.Away (formalRefinementDenominator a i j hij r hr v)

def formalLocalizedEquations : Fin 5 → FormalPolynomialLocalization a i j hij r hr v :=
  algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v) ∘
    ambientJacobianEquations a i j hij r hr

abbrev FormalSexticQuotient := FormalPolynomialLocalization a i j hij r hr v ⧸
  Ideal.span {formalLocalizedEquations a i j hij r hr v 0}

def formalNormalizationIdeal : Ideal (FormalSexticQuotient a i j hij r hr v) :=
  Ideal.span {(algebraMap (FormalPolynomialLocalization a i j hij r hr v)
    (FormalSexticQuotient a i j hij r hr v) (formalLocalizedEquations a i j hij r hr v 1))}

def FormalAmbientRefinementRing : Type :=
  FormalSexticQuotient a i j hij r hr v ⧸ formalNormalizationIdeal a i j hij r hr v

instance formalAmbient_commRing : CommRing (FormalAmbientRefinementRing a i j hij r hr v) :=
  Ideal.Quotient.commRing (formalNormalizationIdeal a i j hij r hr v)

instance formalAmbient_algebra :
    Algebra (FormalSexticQuotient a i j hij r hr v) (FormalAmbientRefinementRing a i j hij r hr v) :=
  Ideal.Quotient.algebra (FormalSexticQuotient a i j hij r hr v)

instance formalAmbient_baseAlgebra : Algebra GenericField (FormalAmbientRefinementRing a i j hij r hr v) :=
  Ideal.Quotient.algebra GenericField

instance formalAmbient_scalarTower : IsScalarTower GenericField
    (FormalSexticQuotient a i j hij r hr v) (FormalAmbientRefinementRing a i j hij r hr v) :=
  inferInstanceAs (IsScalarTower GenericField (FormalSexticQuotient a i j hij r hr v)
    (FormalSexticQuotient a i j hij r hr v ⧸ formalNormalizationIdeal a i j hij r hr v))

def formalAmbientGenerators (k : Fin 3) : FormalAmbientRefinementRing a i j hij r hr v := by
  let A := FormalPolynomialLocalization a i j hij r hr v
  let B := FormalSexticQuotient a i j hij r hr v
  let C := FormalAmbientRefinementRing a i j hij r hr v
  exact algebraMap B C (algebraMap A B (algebraMap SpatialPolynomial A
    (refinementPolynomialGenerators i j hij r hr k)))

theorem formalJacobian_isUnit :
    IsUnit ((polynomialJacobianMatrix (ambientJacobianEquations a i j hij r hr) v).map
      (algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v))).det := by
  change IsUnit ((algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v)).mapMatrix
    (polynomialJacobianMatrix (ambientJacobianEquations a i j hij r hr) v)).det
  rw [← RingHom.map_det]
  have h := IsLocalization.Away.algebraMap_isUnit (formalRefinementDenominator a i j hij r hr v)
    (S := FormalPolynomialLocalization a i j hij r hr v)
  change IsUnit ((algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v))
    ((familyB genericParameters i j * refinementCoefficientPolynomial i j r) *
      (polynomialJacobianMatrix (ambientJacobianEquations a i j hij r hr) v).det)) at h
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

/-- The formal localized hypersurface model has the six differential coordinates needed for purity. -/
theorem formalAmbient_has_six_differential_coordinates :
    ∃ b : Module.Basis (Fin 6) (FormalAmbientRefinementRing a i j hij r hr v)
        (KaehlerDifferential GenericField (FormalAmbientRefinementRing a i j hij r hr v)),
      ∀ k : Fin 3, b (Fin.castAdd 3 k) =
        KaehlerDifferential.D GenericField (FormalAmbientRefinementRing a i j hij r hr v)
          (formalAmbientGenerators a i j hij r hr v k) := by
  obtain ⟨b, hb⟩ := exists_localized_jacobianBasis (ambientJacobianEquations a i j hij r hr) v
    (formalRefinementDenominator a i j hij r hr v) (formalJacobian_isUnit a i j hij r hr v)
  exact exists_six_basis_after_two_coordinate_quotients
    (formalLocalizedEquations a i j hij r hr v) b hb

def smoothAmbientPolynomialMap : SpatialPolynomial →+* SmoothAmbientRefinementRing a i j hij r hr v :=
  (algebraMap (AmbientRefinementRing a i j r) (SmoothAmbientRefinementRing a i j hij r hr v)).comp
    (ambientRefinementPolynomialMap a i j r)

theorem smoothAmbientPolynomialMap_denominator_isUnit :
    IsUnit (smoothAmbientPolynomialMap a i j hij r hr v
      (formalRefinementDenominator a i j hij r hr v)) := by
  rw [formalRefinementDenominator, map_mul]
  apply IsUnit.mul
  · exact (IsLocalization.Away.algebraMap_isUnit (ambientRefinementDenominator a i j r)
      (S := AmbientRefinementRing a i j r)).map
        (algebraMap (AmbientRefinementRing a i j r) (SmoothAmbientRefinementRing a i j hij r hr v))
  · rw [RingHom.map_det]
    exact smoothAmbientJacobian_isUnit a i j hij r hr v

def formalPolynomialToAmbient : FormalPolynomialLocalization a i j hij r hr v →+*
    SmoothAmbientRefinementRing a i j hij r hr v :=
  Localization.awayLift (smoothAmbientPolynomialMap a i j hij r hr v)
    (formalRefinementDenominator a i j hij r hr v)
      (smoothAmbientPolynomialMap_denominator_isUnit a i j hij r hr v)

@[simp]
theorem formalPolynomialToAmbient_algebraMap (p : SpatialPolynomial) :
    formalPolynomialToAmbient a i j hij r hr v
      (algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v) p) =
        smoothAmbientPolynomialMap a i j hij r hr v p :=
  IsLocalization.Away.lift_eq _ (smoothAmbientPolynomialMap_denominator_isUnit a i j hij r hr v) p

theorem smoothAmbientPolynomialMap_sextic :
    smoothAmbientPolynomialMap a i j hij r hr v pfaffianGenericF = 0 := by
  change algebraMap (AmbientRefinementRing a i j r) (SmoothAmbientRefinementRing a i j hij r hr v)
    (algebraMap (AmbientChartRing a) (AmbientRefinementRing a i j r)
      (ambientPolynomialMap a pfaffianGenericF)) = 0
  rw [ambientPolynomialMap_sextic_eq_zero, map_zero, map_zero]

theorem smoothAmbientPolynomialMap_normalization :
    smoothAmbientPolynomialMap a i j hij r hr v (projectionForms a - 1) = 0 := by
  have hn : ambientPolynomialMap a (projectionForms a) = 1 := by
    change relativeToAmbientSections a (normalizedPolynomialMap a (projectionForms a)) = 1
    rw [normalizedPolynomialMap_normalization, map_one]
  change algebraMap (AmbientRefinementRing a i j r) (SmoothAmbientRefinementRing a i j hij r hr v)
    (algebraMap (AmbientChartRing a) (AmbientRefinementRing a i j r)
      (ambientPolynomialMap a (projectionForms a - 1))) = 0
  rw [map_sub, map_one, hn, sub_self, map_zero, map_zero]

private theorem span_singleton_le_ker {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {x : R} (hx : f x = 0) : Ideal.span {x} ≤ RingHom.ker f :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)

def formalSexticToAmbient : FormalSexticQuotient a i j hij r hr v →+*
    SmoothAmbientRefinementRing a i j hij r hr v :=
  Ideal.Quotient.lift _ (formalPolynomialToAmbient a i j hij r hr v)
    (span_singleton_le_ker (formalPolynomialToAmbient a i j hij r hr v)
      ((formalPolynomialToAmbient_algebraMap a i j hij r hr v pfaffianGenericF).trans
        (smoothAmbientPolynomialMap_sextic a i j hij r hr v)))

private theorem formalSexticToAmbient_mk (p : FormalPolynomialLocalization a i j hij r hr v) :
    formalSexticToAmbient a i j hij r hr v
      (Ideal.Quotient.mk (Ideal.span {formalLocalizedEquations a i j hij r hr v 0}) p) =
        formalPolynomialToAmbient a i j hij r hr v p := rfl

/-- The formal coordinate model maps canonically to the actual ambient refinement. -/
def formalAmbientToActual : FormalAmbientRefinementRing a i j hij r hr v →+*
    SmoothAmbientRefinementRing a i j hij r hr v :=
  Ideal.Quotient.lift (formalNormalizationIdeal a i j hij r hr v)
    (formalSexticToAmbient a i j hij r hr v)
    (span_singleton_le_ker (formalSexticToAmbient a i j hij r hr v)
      ((formalSexticToAmbient_mk a i j hij r hr v _).trans
        ((formalPolynomialToAmbient_algebraMap a i j hij r hr v (projectionForms a - 1)).trans
          (smoothAmbientPolynomialMap_normalization a i j hij r hr v))))

theorem formalAmbientToActual_mk (p : FormalSexticQuotient a i j hij r hr v) :
    formalAmbientToActual a i j hij r hr v
      (Ideal.Quotient.mk (formalNormalizationIdeal a i j hij r hr v) p) =
        formalSexticToAmbient a i j hij r hr v p := rfl

theorem formalAmbientToActual_generators (k : Fin 3) :
    formalAmbientToActual a i j hij r hr v (formalAmbientGenerators a i j hij r hr v k) =
      smoothAmbientGenerators a i j hij r hr v k :=
  ((formalAmbientToActual_mk a i j hij r hr v _).trans
    ((formalSexticToAmbient_mk a i j hij r hr v _).trans
      (formalPolynomialToAmbient_algebraMap a i j hij r hr v _))).trans
    (congrArg (algebraMap (AmbientRefinementRing a i j r)
      (SmoothAmbientRefinementRing a i j hij r hr v))
      (refinementPolynomialGenerators_map a i j hij r hr k))

theorem smoothAmbient_isLocalization :
    IsLocalization.Away (ambientPolynomialMap a (formalRefinementDenominator a i j hij r hr v))
      (SmoothAmbientRefinementRing a i j hij r hr v) := by
  let A := AmbientChartRing a
  let R := AmbientRefinementRing a i j r
  let S := SmoothAmbientRefinementRing a i j hij r hr v
  let J := (polynomialJacobianMatrix (ambientJacobianEquations a i j hij r hr) v).det
  have hJ : algebraMap A R (ambientPolynomialMap a J) = (ambientJacobianMatrix a i j hij r hr v).det := by
    change ambientRefinementPolynomialMap a i j r J = _
    rw [RingHom.map_det]
    rfl
  have : IsLocalization.Away (algebraMap A R (ambientPolynomialMap a J)) S := by
    rw [hJ]
    exact inferInstanceAs (IsLocalization.Away (ambientJacobianMatrix a i j hij r hr v).det S)
  have hloc := IsLocalization.Away.mul' R S (ambientRefinementDenominator a i j r)
    (ambientPolynomialMap a J)
  change IsLocalization.Away (ambientPolynomialMap a
    ((familyB genericParameters i j * refinementCoefficientPolynomial i j r) * J)) S
  rw [map_mul]
  exact hloc

private theorem away_surjective_of_surjective {P A T S : Type*}
    [CommRing P] [CommRing A] [CommRing T] [CommRing S]
    [Algebra P T] [Algebra A S] (f : P →+* A) (D : P)
    [IsLocalization.Away D T] [IsLocalization.Away (f D) S]
    (hf : Function.Surjective f) (g : T →+* S)
    (hg : ∀ p, g (algebraMap P T p) = algebraMap A S (f p)) :
    Function.Surjective g := by
  have hs : Function.Surjective (IsLocalization.Away.map T S f D) :=
    (IsLocalization.Away.map_surjective_iff T S f D).mpr fun x ↦
      let ⟨p, hp⟩ := hf x
      ⟨p, 0, by rw [pow_zero, one_mul]; exact hp⟩
  have hm : IsLocalization.Away.map T S f D = g := by
    apply IsLocalization.ringHom_ext (Submonoid.powers D)
    refine RingHom.ext fun p ↦ ?_
    have hy : Submonoid.powers D ≤ (Submonoid.powers (f D)).comap f := by
      rintro _ ⟨n, rfl⟩; exact ⟨n, (map_pow f D n).symm⟩
    exact (IsLocalization.map_eq (M := Submonoid.powers D) (T := Submonoid.powers (f D)) hy p).trans
      (hg p).symm
  exact hm ▸ hs

theorem formalPolynomialToAmbient_surjective :
    Function.Surjective (formalPolynomialToAmbient a i j hij r hr v) := by
  have : IsLocalization.Away (ambientPolynomialMap a (formalRefinementDenominator a i j hij r hr v))
      (SmoothAmbientRefinementRing a i j hij r hr v) :=
    smoothAmbient_isLocalization a i j hij r hr v
  exact away_surjective_of_surjective (P := SpatialPolynomial) (A := AmbientChartRing a)
    (T := FormalPolynomialLocalization a i j hij r hr v)
    (S := SmoothAmbientRefinementRing a i j hij r hr v)
    (ambientPolynomialMap a) (formalRefinementDenominator a i j hij r hr v)
    ((relativeToAmbientSections_surjective a).comp (normalizedPolynomialMap_surjective a))
    (formalPolynomialToAmbient a i j hij r hr v)
    (fun p ↦ (formalPolynomialToAmbient_algebraMap a i j hij r hr v p).trans
      (IsScalarTower.algebraMap_apply (AmbientChartRing a) (AmbientRefinementRing a i j r)
        (SmoothAmbientRefinementRing a i j hij r hr v) (ambientPolynomialMap a p)).symm)

theorem formalAmbientToActual_surjective :
    Function.Surjective (formalAmbientToActual a i j hij r hr v) := fun z ↦
  let ⟨p, hp⟩ := formalPolynomialToAmbient_surjective a i j hij r hr v z
  ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ p),
    ((formalAmbientToActual_mk a i j hij r hr v _).trans
      (formalSexticToAmbient_mk a i j hij r hr v p)).trans hp⟩

end FormalAmbientModel

section NormalizationCoordinates

abbrev AffineFivePolynomial := MvPolynomial (Fin 5) PfaffianField

def normalizationPivot (a : Fin 2) : Fin 6 := if a = 0 then 0 else 1

def normalizationCoordinates (a : Fin 2) : Fin 6 → AffineFivePolynomial :=
  if a = 0 then
    ![1 - MvPolynomial.X 1 - MvPolynomial.X 3, MvPolynomial.X 0, MvPolynomial.X 1,
      MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4]
  else
    ![MvPolynomial.X 0, 1 - MvPolynomial.X 2 - MvPolynomial.X 4, MvPolynomial.X 1,
      MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4]

def normalizationEval (a : Fin 2) : SpatialPolynomial →ₐ[PfaffianField] AffineFivePolynomial :=
  MvPolynomial.aeval (normalizationCoordinates a)

theorem normalizationEval_relation (a : Fin 2) :
    normalizationEval a (projectionForms a - 1) = 0 := by
  have h1 : ∀ x y : AffineFivePolynomial, (1 - x - y) + x + y - 1 = 0 := fun x y ↦ by
    rw [sub_right_comm, sub_add_cancel, sub_add_cancel, sub_self]
  match a with
  | 0 =>
    change normalizationEval 0 (MvPolynomial.X 0 + MvPolynomial.X 2 + MvPolynomial.X 4 - 1) = 0
    simp only [map_sub, map_add, map_one, normalizationEval, MvPolynomial.aeval_X]
    exact h1 (MvPolynomial.X 1) (MvPolynomial.X 3)
  | 1 =>
    change normalizationEval 1 (MvPolynomial.X 1 + MvPolynomial.X 3 + MvPolynomial.X 5 - 1) = 0
    simp only [map_sub, map_add, map_one, normalizationEval, MvPolynomial.aeval_X]
    exact h1 (MvPolynomial.X 2) (MvPolynomial.X 4)

abbrev NormalizationQuotient (a : Fin 2) := SpatialPolynomial ⧸ Ideal.span {projectionForms a - 1}

def normalizationMk (a : Fin 2) : SpatialPolynomial →ₐ[PfaffianField] NormalizationQuotient a :=
  Ideal.Quotient.mkₐ PfaffianField _

def normalizationQuotientEval (a : Fin 2) :
    NormalizationQuotient a →ₐ[PfaffianField] AffineFivePolynomial :=
  Ideal.Quotient.liftₐ _ (normalizationEval a)
    (by
      change Ideal.span {projectionForms a - 1} ≤ RingHom.ker (normalizationEval a).toRingHom
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (normalizationEval_relation a)))

def normalizationQuotientCoordinates (a : Fin 2) :
    AffineFivePolynomial →ₐ[PfaffianField] NormalizationQuotient a :=
  MvPolynomial.aeval (fun k ↦ normalizationMk a (MvPolynomial.X ((normalizationPivot a).succAbove k)))

theorem normalizationEval_free (a : Fin 2) (k : Fin 5) :
    normalizationEval a (MvPolynomial.X ((normalizationPivot a).succAbove k)) = MvPolynomial.X k := by
  rw [normalizationEval, MvPolynomial.aeval_X]
  match a, k with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 => rfl

private theorem eq_sub_sub_of_add_add_sub_eq_zero {R : Type*} [Ring R] {x y z : R}
    (h : x + y + z - 1 = 0) : 1 - y - z = x := by
  have h1 : x + y + z = 1 := sub_eq_zero.mp h
  have h2 : x + y = 1 - z := eq_sub_of_add_eq h1
  have h3 : x = 1 - z - y := eq_sub_of_add_eq h2
  rw [h3, sub_right_comm]

theorem normalizationQuotientCoordinates_comp_eval (a : Fin 2) :
    (normalizationQuotientCoordinates a).comp (normalizationEval a) =
      normalizationMk a := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  by_cases hk : k = normalizationPivot a
  · subst hk
    have hn : normalizationMk a (projectionForms a - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    match a with
    | 0 =>
      change normalizationQuotientCoordinates 0 (normalizationEval 0 (MvPolynomial.X 0)) =
        normalizationMk 0 (MvPolynomial.X 0)
      rw [normalizationEval, MvPolynomial.aeval_X]
      change normalizationQuotientCoordinates 0 (1 - MvPolynomial.X 1 - MvPolynomial.X 3) = _
      simp only [map_sub, map_one, normalizationQuotientCoordinates, MvPolynomial.aeval_X]
      change normalizationMk 0 (MvPolynomial.X 0 + MvPolynomial.X 2 + MvPolynomial.X 4 - 1) = 0 at hn
      simp only [map_sub, map_add, map_one] at hn
      exact eq_sub_sub_of_add_add_sub_eq_zero hn
    | 1 =>
      change normalizationQuotientCoordinates 1 (normalizationEval 1 (MvPolynomial.X 1)) =
        normalizationMk 1 (MvPolynomial.X 1)
      rw [normalizationEval, MvPolynomial.aeval_X]
      change normalizationQuotientCoordinates 1 (1 - MvPolynomial.X 2 - MvPolynomial.X 4) = _
      simp only [map_sub, map_one, normalizationQuotientCoordinates, MvPolynomial.aeval_X]
      change normalizationMk 1 (MvPolynomial.X 1 + MvPolynomial.X 3 + MvPolynomial.X 5 - 1) = 0 at hn
      simp only [map_sub, map_add, map_one] at hn
      exact eq_sub_sub_of_add_add_sub_eq_zero hn
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [AlgHom.comp_apply, normalizationEval_free, normalizationQuotientCoordinates, MvPolynomial.aeval_X]

theorem normalizationQuotientEval_comp_coordinates (a : Fin 2) :
    (normalizationQuotientEval a).comp (normalizationQuotientCoordinates a) =
      AlgHom.id PfaffianField AffineFivePolynomial := by
  apply MvPolynomial.algHom_ext
  intro k
  rw [AlgHom.comp_apply, normalizationQuotientCoordinates, MvPolynomial.aeval_X]
  change normalizationEval a (MvPolynomial.X ((normalizationPivot a).succAbove k)) = MvPolynomial.X k
  exact normalizationEval_free a k

def normalizationQuotientEquiv (a : Fin 2) :
    NormalizationQuotient a ≃ₐ[PfaffianField] AffineFivePolynomial :=
  AlgEquiv.ofAlgHom (normalizationQuotientEval a) (normalizationQuotientCoordinates a)
    (normalizationQuotientEval_comp_coordinates a) (by
      apply AlgHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change normalizationQuotientCoordinates a (normalizationEval a p) = normalizationMk a p
      exact AlgHom.congr_fun (normalizationQuotientCoordinates_comp_eval a) p)

instance normalizationQuotient_uniqueFactorization (a : Fin 2) :
    UniqueFactorizationMonoid (NormalizationQuotient a) :=
  (normalizationQuotientEquiv a).symm.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance

end NormalizationCoordinates

section NormalizationFirst

variable (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
  (hr : r ∈ pivotCurveIndices i j) (v : Fin 6)

abbrev formalNormalizationBaseIdeal : Ideal SpatialPolynomial := Ideal.span {projectionForms a - 1}

abbrev NormalizedPolynomialLocalization := FormalPolynomialLocalization a i j hij r hr v ⧸
  (formalNormalizationBaseIdeal a).map
    (algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v))

instance normalizedPolynomialLocalization_uniqueFactorization :
    UniqueFactorizationMonoid (NormalizedPolynomialLocalization a i j hij r hr v) :=
  UniqueFactorizationMonoid.of_isLocalization
    (Algebra.algebraMapSubmonoid (NormalizationQuotient a)
      (Submonoid.powers (formalRefinementDenominator a i j hij r hr v)))
    (NormalizedPolynomialLocalization a i j hij r hr v)

theorem formalNormalizationBaseIdeal_map :
    (formalNormalizationBaseIdeal a).map
      (algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v)) =
        Ideal.span {formalLocalizedEquations a i j hij r hr v 1} := by
  rw [formalNormalizationBaseIdeal, Ideal.map_span, Set.image_singleton]
  rfl

private theorem exists_quotient_derivation_eq_one
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (t : Fin 5 → A) (I : Ideal A) (hI : I = Ideal.span {t 1})
    (b : Module.Basis (Fin 8) A (KaehlerDifferential K A))
    (hb : ∀ k : Fin 5, b (Fin.castAdd 3 k) = KaehlerDifferential.D K A (t k)) :
    ∃ δ : Derivation K (A ⧸ I) (A ⧸ I), δ (algebraMap A (A ⧸ I) (t 0)) = 1 := by
  let π : A →ₐ[K] A ⧸ I := Ideal.Quotient.mkₐ K I
  let δ : Derivation K A A := (b.coord 0).compDer (KaehlerDifferential.D K A)
  have hδ₀ : δ (t 0) = 1 := by
    change b.repr (KaehlerDifferential.D K A (t 0)) 0 = 1
    rw [← hb 0, Module.Basis.repr_self]
    exact Finsupp.single_eq_same
  have hδ₁ : δ (t 1) = 0 := by
    change b.repr (KaehlerDifferential.D K A (t 1)) 0 = 0
    rw [← hb 1, Module.Basis.repr_self]
    exact Finsupp.single_eq_of_ne (by decide)
  have hzero (x : A) (hx : π x = 0) : π (δ x) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hx' : x ∈ Ideal.span {t 1} := hI ▸ Ideal.Quotient.eq_zero_iff_mem.mp hx
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hx'
    rw [hI, δ.leibniz, hδ₁, smul_zero, zero_add, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  refine ⟨Derivation.liftOfSurjective (f := π) Ideal.Quotient.mk_surjective hzero, ?_⟩
  change Derivation.liftOfSurjective (f := π) Ideal.Quotient.mk_surjective hzero (π (t 0)) = 1
  rw [Derivation.liftOfSurjective_apply (f := π) Ideal.Quotient.mk_surjective hzero, hδ₀, map_one]

theorem exists_normalized_derivation_sextic_eq_one :
    ∃ δ : Derivation GenericField (NormalizedPolynomialLocalization a i j hij r hr v)
        (NormalizedPolynomialLocalization a i j hij r hr v),
      δ (algebraMap (FormalPolynomialLocalization a i j hij r hr v)
        (NormalizedPolynomialLocalization a i j hij r hr v)
          (formalLocalizedEquations a i j hij r hr v 0)) = 1 := by
  obtain ⟨b, hb⟩ := exists_localized_jacobianBasis (ambientJacobianEquations a i j hij r hr) v
    (formalRefinementDenominator a i j hij r hr v) (formalJacobian_isUnit a i j hij r hr v)
  exact exists_quotient_derivation_eq_one (formalLocalizedEquations a i j hij r hr v) _
    (formalNormalizationBaseIdeal_map a i j hij r hr v) b hb

theorem normalized_sexticQuotient_isReduced :
    IsReduced (NormalizedPolynomialLocalization a i j hij r hr v ⧸
      Ideal.span {(algebraMap (FormalPolynomialLocalization a i j hij r hr v)
        (NormalizedPolynomialLocalization a i j hij r hr v)
          (formalLocalizedEquations a i j hij r hr v 0))}) := by
  obtain ⟨δ, hδ⟩ := exists_normalized_derivation_sextic_eq_one a i j hij r hr v
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  exact isRadical_iff_span_singleton.mp
    (QcrHypersurfaceBridge.squarefree_of_unit_derivation δ (hδ.symm ▸ isUnit_one)).isRadical

instance formalAmbient_isReduced : IsReduced (FormalAmbientRefinementRing a i j hij r hr v) := by
  let A := FormalPolynomialLocalization a i j hij r hr v
  let t := formalLocalizedEquations a i j hij r hr v
  let I : Ideal A := Ideal.span {t 0}
  let J : Ideal A := (formalNormalizationBaseIdeal a).map (algebraMap SpatialPolynomial A)
  let N := NormalizedPolynomialLocalization a i j hij r hr v
  have hJ : J.map (Ideal.Quotient.mk I) = formalNormalizationIdeal a i j hij r hr v := by
    rw [show J = Ideal.span {t 1} from formalNormalizationBaseIdeal_map a i j hij r hr v,
      Ideal.map_span, Set.image_singleton]
    rfl
  have hI : I.map (Ideal.Quotient.mk J) = Ideal.span {algebraMap A N (t 0)} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let e₁ : FormalAmbientRefinementRing a i j hij r hr v ≃+*
      ((A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) :=
    (Ideal.quotientEquivAlgOfEq GenericField hJ.symm).toRingEquiv
  let e₂ := DoubleQuot.quotQuotEquivComm I J
  let e₃ : ((A ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) ≃+*
      (N ⧸ Ideal.span {algebraMap A N (t 0)}) :=
    (Ideal.quotientEquivAlgOfEq GenericField hI).toRingEquiv
  let : IsReduced (N ⧸ Ideal.span {algebraMap A N (t 0)}) :=
    normalized_sexticQuotient_isReduced a i j hij r hr v
  exact isReduced_of_injective (e₁.trans (e₂.trans e₃)).toRingHom
    (e₁.trans (e₂.trans e₃)).injective

end NormalizationFirst

section FormalProjectiveMap

variable (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
  (hr : r ∈ pivotCurveIndices i j) (v : Fin 6)

instance formalAmbient_coefficientAlgebra :
    Algebra PfaffianField (FormalAmbientRefinementRing a i j hij r hr v) :=
  Ideal.Quotient.algebra PfaffianField

instance formalAmbient_coefficientTower : IsScalarTower PfaffianField
    (FormalSexticQuotient a i j hij r hr v) (FormalAmbientRefinementRing a i j hij r hr v) :=
  inferInstanceAs (IsScalarTower PfaffianField (FormalSexticQuotient a i j hij r hr v)
    (FormalSexticQuotient a i j hij r hr v ⧸ formalNormalizationIdeal a i j hij r hr v))

instance formalAmbient_baseCoefficientTower : IsScalarTower GenericField PfaffianField
    (FormalAmbientRefinementRing a i j hij r hr v) :=
  inferInstanceAs (IsScalarTower GenericField PfaffianField
    (FormalSexticQuotient a i j hij r hr v ⧸ formalNormalizationIdeal a i j hij r hr v))

def formalPolynomialEval : SpatialPolynomial →+* FormalAmbientRefinementRing a i j hij r hr v :=
  (Ideal.Quotient.mk (formalNormalizationIdeal a i j hij r hr v)).comp
    ((Ideal.Quotient.mk (Ideal.span {formalLocalizedEquations a i j hij r hr v 0})).comp
      (algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v)))

theorem formalPolynomialEval_C (c : PfaffianField) :
    formalPolynomialEval a i j hij r hr v (MvPolynomial.C c) =
      algebraMap PfaffianField (FormalAmbientRefinementRing a i j hij r hr v) c := by
  let A := FormalPolynomialLocalization a i j hij r hr v
  let B := FormalSexticQuotient a i j hij r hr v
  let C := FormalAmbientRefinementRing a i j hij r hr v
  change algebraMap B C (algebraMap A B (algebraMap SpatialPolynomial A (MvPolynomial.C c))) = _
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply PfaffianField SpatialPolynomial A,
    ← IsScalarTower.algebraMap_apply PfaffianField A B,
    ← IsScalarTower.algebraMap_apply PfaffianField B C]

def formalPolynomialEvalₐ : SpatialPolynomial →ₐ[PfaffianField]
    FormalAmbientRefinementRing a i j hij r hr v where
  __ := formalPolynomialEval a i j hij r hr v
  commutes' := formalPolynomialEval_C a i j hij r hr v

theorem formalPolynomialEval_sextic : formalPolynomialEval a i j hij r hr v pfaffianGenericF = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span {formalLocalizedEquations a i j hij r hr v 0}))
      (formalLocalizedEquations a i j hij r hr v 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change Ideal.Quotient.mk (formalNormalizationIdeal a i j hij r hr v)
    ((Ideal.Quotient.mk _)
      (algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v) pfaffianGenericF)) = 0
  exact (congrArg (Ideal.Quotient.mk (formalNormalizationIdeal a i j hij r hr v)) h).trans (map_zero _)

theorem formalPolynomialEval_normalization :
    formalPolynomialEval a i j hij r hr v (projectionForms a) = 1 := by
  have h : formalPolynomialEval a i j hij r hr v (projectionForms a - 1) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h

def formalGenericPolynomialEval : GenericSpatialPoly →+*
    FormalAmbientRefinementRing a i j hij r hr v :=
  (formalPolynomialEval a i j hij r hr v).comp (MvPolynomial.map genericToPfaffian)

theorem formalGenericPolynomialEval_sextic :
    formalGenericPolynomialEval a i j hij r hr v genericF = 0 :=
  formalPolynomialEval_sextic a i j hij r hr v

theorem formalGenericPolynomialEval_normalization :
    formalGenericPolynomialEval a i j hij r hr v (projectionForms (R := GenericField) a) = 1 := by
  change formalPolynomialEval a i j hij r hr v
    (MvPolynomial.map genericToPfaffian (projectionForms a)) = 1
  rw [projectionForms_map]
  exact formalPolynomialEval_normalization a i j hij r hr v

theorem formalGenericPolynomialEval_inverse_one :
    formalGenericPolynomialEval a i j hij r hr v (projectionForms (R := GenericField) a) * 1 = 1 := by
  rw [mul_one, formalGenericPolynomialEval_normalization]

def formalToProjective : Spec (CommRingCat.of (FormalAmbientRefinementRing a i j hij r hr v)) ⟶
    QcrHypersurfaceResidue.ProjSpace GenericField 5 :=
  normalizedProjectiveMap (formalGenericPolynomialEval a i j hij r hr v)
    (projectionForms (R := GenericField) a) 1 (formalGenericPolynomialEval_inverse_one a i j hij r hr v)
    (projectionForms_mem_grading a) Nat.zero_lt_one

theorem formalToProjective_preimage_complement :
    formalToProjective a i j hij r hr v ⁻¹ᵁ QcrHypersurfaceBridge.complementOpen = ⊥ := by
  dsimp only [formalToProjective, QcrHypersurfaceBridge.complementOpen,
    QcrHypersurfaceResidue.projOpenH]
  exact @normalizedProjectiveMap_preimage_eq_bot (FormalAmbientRefinementRing a i j hij r hr v)
    inferInstance (formalGenericPolynomialEval a i j hij r hr v)
    (projectionForms (R := GenericField) a) 1 (formalGenericPolynomialEval_inverse_one a i j hij r hr v)
    1 (projectionForms_mem_grading a) Nat.zero_lt_one genericF 6
    (show genericF ∈ projectiveGrading 6 from QcrGriffithsBridge.Euler.genericF_homogeneous)
    (by decide) (formalGenericPolynomialEval_sextic a i j hij r hr v)

theorem formalToProjective_range_subset_closed :
    Set.range (formalToProjective a i j hij r hr v) ⊆
      (QcrHypersurfaceBridge.hypersurfaceClosed : Set (QcrHypersurfaceResidue.ProjSpace GenericField 5)) := by
  rintro _ ⟨x, rfl⟩
  change formalToProjective a i j hij r hr v x ∉ QcrHypersurfaceBridge.complementOpen
  intro hx
  have h : x ∈ formalToProjective a i j hij r hr v ⁻¹ᵁ QcrHypersurfaceBridge.complementOpen := hx
  rw [formalToProjective_preimage_complement] at h
  exact h

theorem hypersurfaceIdeal_le_formalProjectiveKer :
    QcrHypersurfaceBridge.hypersurfaceIdeal ≤ (formalToProjective a i j hij r hr v).ker := by
  have h := Scheme.IdealSheafData.map_vanishingIdeal (formalToProjective a i j hij r hr v)
    (⊤ : Closeds (Spec (CommRingCat.of (FormalAmbientRefinementRing a i j hij r hr v))))
  rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot] at h
  have hker : (formalToProjective a i j hij r hr v).ker = Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure (Set.range (formalToProjective a i j hij r hr v))) := by
    simpa only [Closeds.coe_top, Set.image_univ] using h
  rw [hker]
  exact Scheme.IdealSheafData.vanishingIdeal_antimono
    (Closeds.closure_le.mpr (formalToProjective_range_subset_closed a i j hij r hr v))

def formalToX : Spec (CommRingCat.of (FormalAmbientRefinementRing a i j hij r hr v)) ⟶ X_K :=
  (formalToProjective a i j hij r hr v).toImage ≫
    Scheme.IdealSheafData.inclusion (hypersurfaceIdeal_le_formalProjectiveKer a i j hij r hr v)

theorem formalToX_comp_iX : formalToX a i j hij r hr v ≫ iX = formalToProjective a i j hij r hr v :=
  (Category.assoc _ _ _).trans
    ((congrArg ((formalToProjective a i j hij r hr v).toImage ≫ ·)
      (Scheme.IdealSheafData.inclusion_subschemeι
        (hypersurfaceIdeal_le_formalProjectiveKer a i j hij r hr v))).trans
          (formalToProjective a i j hij r hr v).toImage_imageι)

theorem formalGenericPolynomialEval_C (c : GenericField) :
    formalGenericPolynomialEval a i j hij r hr v (MvPolynomial.C c) =
      algebraMap GenericField (FormalAmbientRefinementRing a i j hij r hr v) c := by
  change formalPolynomialEval a i j hij r hr v (MvPolynomial.map genericToPfaffian (MvPolynomial.C c)) = _
  rw [MvPolynomial.map_C, formalPolynomialEval_C]
  exact (IsScalarTower.algebraMap_apply GenericField PfaffianField
    (FormalAmbientRefinementRing a i j hij r hr v) c).symm

def formalProjectionChartEval : projectionChartRing a →ₐ[GenericField]
    FormalAmbientRefinementRing a i j hij r hr v where
  toRingHom := homogeneousAwayEval (formalGenericPolynomialEval a i j hij r hr v)
    (projectionForms (R := GenericField) a) 1 (formalGenericPolynomialEval_inverse_one a i j hij r hr v)
  commutes' c :=
    (homogeneousAwayEval_fromZero (formalGenericPolynomialEval a i j hij r hr v)
      (projectionForms (R := GenericField) a) 1
      (formalGenericPolynomialEval_inverse_one a i j hij r hr v) c).trans
        (formalGenericPolynomialEval_C a i j hij r hr v c)

theorem formalProjectionChartEval_coordinate (k : Fin 6) :
    formalProjectionChartEval a i j hij r hr v (projectionChartCoordinate a k) =
      formalPolynomialEval a i j hij r hr v (MvPolynomial.X k) := by
  exact (homogeneousAwayEval_mk (formalGenericPolynomialEval a i j hij r hr v)
    (projectionForms (R := GenericField) a) 1 (formalGenericPolynomialEval_inverse_one a i j hij r hr v)
    (projectionForms_mem_grading a) 1 (MvPolynomial.X k)
    (QcrHypersurfaceResidue.mem_ProjGrad_X GenericField 5 k)).trans (by
      rw [one_pow, mul_one]
      exact congrArg (formalPolynomialEval a i j hij r hr v) (MvPolynomial.map_X genericToPfaffian k))

def formalRelativeProjectionEval : RelativeProjectionRing a →ₐ[PfaffianField]
    FormalAmbientRefinementRing a i j hij r hr v where
  toRingHom := (Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom GenericField PfaffianField (FormalAmbientRefinementRing a i j hij r hr v))
    (formalProjectionChartEval a i j hij r hr v) (fun _ _ ↦ Commute.all _ _)).toRingHom
  commutes' c := by
    change Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom GenericField PfaffianField (FormalAmbientRefinementRing a i j hij r hr v))
      (formalProjectionChartEval a i j hij r hr v) (fun _ _ ↦ Commute.all _ _) (c ⊗ₜ[GenericField] 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl

theorem formalRelativeProjectionEval_comp_normalized :
    (formalRelativeProjectionEval a i j hij r hr v).comp (normalizedPolynomialMap a) =
      formalPolynomialEvalₐ a i j hij r hr v := by
  apply MvPolynomial.algHom_ext
  intro k
  change formalRelativeProjectionEval a i j hij r hr v (normalizedPolynomialMap a (MvPolynomial.X k)) =
    formalPolynomialEval a i j hij r hr v (MvPolynomial.X k)
  rw [normalizedPolynomialMap, MvPolynomial.aeval_X]
  change Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom GenericField PfaffianField (FormalAmbientRefinementRing a i j hij r hr v))
    (formalProjectionChartEval a i j hij r hr v) (fun _ _ ↦ Commute.all _ _)
      (1 ⊗ₜ[GenericField] projectionChartCoordinate a k) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact formalProjectionChartEval_coordinate a i j hij r hr v k

def formalRelativeChart : Spec (CommRingCat.of (FormalAmbientRefinementRing a i j hij r hr v)) ⟶
    pullback (affineStructure GenericField PfaffianField)
      (affineStructure GenericField (projectionChartRing a)) :=
  Spec.map (CommRingCat.ofHom (formalRelativeProjectionEval a i j hij r hr v).toRingHom) ≫
    (pullbackSpecIso GenericField PfaffianField (projectionChartRing a)).inv

theorem formalRelativeChart_comp_snd :
    formalRelativeChart a i j hij r hr v ≫
      pullback.snd (affineStructure GenericField PfaffianField)
        (affineStructure GenericField (projectionChartRing a)) =
          Spec.map (CommRingCat.ofHom (formalProjectionChartEval a i j hij r hr v).toRingHom) := by
  rw [formalRelativeChart, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  change Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom GenericField PfaffianField (FormalAmbientRefinementRing a i j hij r hr v))
    (formalProjectionChartEval a i j hij r hr v) (fun _ _ ↦ Commute.all _ _) (1 ⊗ₜ[GenericField] y) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

theorem formalRelativeChart_comp_projective :
    formalRelativeChart a i j hij r hr v ≫
      (pullback.snd (affineStructure GenericField PfaffianField)
        (affineStructure GenericField (projectionChartRing a)) ≫ projectionChartMap a) =
          formalToProjective a i j hij r hr v := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ projectionChartMap a)
      (formalRelativeChart_comp_snd a i j hij r hr v)).trans rfl)

def formalIntoNormalizationChart :
    Spec (CommRingCat.of (FormalAmbientRefinementRing a i j hij r hr v)) ⟶ ambientProjectionChart a :=
  (ambientChartToRelative_isPullback a).lift (formalToX a i j hij r hr v)
    (formalRelativeChart a i j hij r hr v)
    ((formalToX_comp_iX a i j hij r hr v).trans (formalRelativeChart_comp_projective a i j hij r hr v).symm)

theorem formalIntoNormalizationChart_comp_relative :
    formalIntoNormalizationChart a i j hij r hr v ≫ ambientChartToRelative a =
      formalRelativeChart a i j hij r hr v :=
  (ambientChartToRelative_isPullback a).lift_snd _ _ _

theorem formalIntoNormalizationChart_comp_relativeSpec :
    formalIntoNormalizationChart a i j hij r hr v ≫ ambientChartToRelativeSpec a =
      Spec.map (CommRingCat.ofHom (formalRelativeProjectionEval a i j hij r hr v).toRingHom) := by
  rw [ambientChartToRelativeSpec, ← Category.assoc, formalIntoNormalizationChart_comp_relative,
    formalRelativeChart, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def actualNormalizationToFormal : AmbientChartRing a →+* FormalAmbientRefinementRing a i j hij r hr v :=
  ((formalIntoNormalizationChart a i j hij r hr v).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of (FormalAmbientRefinementRing a i j hij r hr v))).hom).hom

theorem actualNormalizationToFormal_comp_relative :
    (actualNormalizationToFormal a i j hij r hr v).comp (relativeToAmbientSections a) =
      (formalRelativeProjectionEval a i j hij r hr v).toRingHom := by
  change (((Scheme.ΓSpecIso (CommRingCat.of (RelativeProjectionRing a))).inv ≫
    (ambientChartToRelativeSpec a).appTop) ≫
      ((formalIntoNormalizationChart a i j hij r hr v).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (FormalAmbientRefinementRing a i j hij r hr v))).hom)).hom = _
  rw [Category.assoc, ← Category.assoc (ambientChartToRelativeSpec a).appTop,
    ← Scheme.Hom.comp_appTop, formalIntoNormalizationChart_comp_relativeSpec,
    Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rfl

theorem actualNormalizationToFormal_comp_polynomial :
    (actualNormalizationToFormal a i j hij r hr v).comp (ambientPolynomialMap a) =
      formalPolynomialEval a i j hij r hr v := by
  change ((actualNormalizationToFormal a i j hij r hr v).comp (relativeToAmbientSections a)).comp
    (normalizedPolynomialMap a).toRingHom = _
  rw [actualNormalizationToFormal_comp_relative]
  exact congrArg AlgHom.toRingHom (formalRelativeProjectionEval_comp_normalized a i j hij r hr v)

theorem formalPolynomialEval_denominator_isUnit :
    IsUnit (formalPolynomialEval a i j hij r hr v (formalRefinementDenominator a i j hij r hr v)) :=
  ((IsLocalization.Away.algebraMap_isUnit (formalRefinementDenominator a i j hij r hr v)
    (S := FormalPolynomialLocalization a i j hij r hr v)).map
      (Ideal.Quotient.mk (Ideal.span {formalLocalizedEquations a i j hij r hr v 0}))).map
        (Ideal.Quotient.mk (formalNormalizationIdeal a i j hij r hr v))

theorem actualNormalizationToFormal_denominator_isUnit :
    IsUnit (actualNormalizationToFormal a i j hij r hr v
      (ambientPolynomialMap a (formalRefinementDenominator a i j hij r hr v))) := by
  have h := RingHom.congr_fun (actualNormalizationToFormal_comp_polynomial a i j hij r hr v)
    (formalRefinementDenominator a i j hij r hr v)
  exact h.symm ▸ formalPolynomialEval_denominator_isUnit a i j hij r hr v

def actualToFormal : SmoothAmbientRefinementRing a i j hij r hr v →+*
    FormalAmbientRefinementRing a i j hij r hr v := by
  have : IsLocalization.Away (ambientPolynomialMap a (formalRefinementDenominator a i j hij r hr v))
      (SmoothAmbientRefinementRing a i j hij r hr v) := smoothAmbient_isLocalization a i j hij r hr v
  exact IsLocalization.Away.lift
    (ambientPolynomialMap a (formalRefinementDenominator a i j hij r hr v))
    (actualNormalizationToFormal_denominator_isUnit a i j hij r hr v)

theorem actualToFormal_algebraMap (x : AmbientChartRing a) :
    actualToFormal a i j hij r hr v
      (algebraMap (AmbientChartRing a) (SmoothAmbientRefinementRing a i j hij r hr v) x) =
        actualNormalizationToFormal a i j hij r hr v x := by
  have : IsLocalization.Away (ambientPolynomialMap a (formalRefinementDenominator a i j hij r hr v))
      (SmoothAmbientRefinementRing a i j hij r hr v) := smoothAmbient_isLocalization a i j hij r hr v
  exact IsLocalization.Away.lift_eq _
    (actualNormalizationToFormal_denominator_isUnit a i j hij r hr v) x

theorem actualToFormal_polynomial (p : SpatialPolynomial) :
    actualToFormal a i j hij r hr v (smoothAmbientPolynomialMap a i j hij r hr v p) =
      formalPolynomialEval a i j hij r hr v p := by
  change actualToFormal a i j hij r hr v
    (algebraMap (AmbientRefinementRing a i j r) (SmoothAmbientRefinementRing a i j hij r hr v)
      (algebraMap (AmbientChartRing a) (AmbientRefinementRing a i j r) (ambientPolynomialMap a p))) = _
  rw [← IsScalarTower.algebraMap_apply (AmbientChartRing a) (AmbientRefinementRing a i j r)
    (SmoothAmbientRefinementRing a i j hij r hr v), actualToFormal_algebraMap]
  exact RingHom.congr_fun (actualNormalizationToFormal_comp_polynomial a i j hij r hr v) p

theorem actualToFormal_comp_formalPolynomialToAmbient :
    (actualToFormal a i j hij r hr v).comp (formalPolynomialToAmbient a i j hij r hr v) =
      (Ideal.Quotient.mk (formalNormalizationIdeal a i j hij r hr v)).comp
        (Ideal.Quotient.mk (Ideal.span {formalLocalizedEquations a i j hij r hr v 0})) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (formalRefinementDenominator a i j hij r hr v))
  apply RingHom.ext
  intro p
  change actualToFormal a i j hij r hr v
    (formalPolynomialToAmbient a i j hij r hr v
      (algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v) p)) = _
  rw [formalPolynomialToAmbient_algebraMap, actualToFormal_polynomial]
  rfl

theorem actualToFormal_leftInverse :
    Function.LeftInverse (actualToFormal a i j hij r hr v) (formalAmbientToActual a i j hij r hr v) := by
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := formalNormalizationIdeal a i j hij r hr v) x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [formalAmbientToActual_mk, formalSexticToAmbient_mk]
  exact RingHom.congr_fun (actualToFormal_comp_formalPolynomialToAmbient a i j hij r hr v) p

theorem formalAmbientToActual_bijective : Function.Bijective (formalAmbientToActual a i j hij r hr v) :=
  ⟨(actualToFormal_leftInverse a i j hij r hr v).injective,
    formalAmbientToActual_surjective a i j hij r hr v⟩

end FormalProjectiveMap

section ActualAmbientDifferentials

variable (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
  (hr : r ∈ pivotCurveIndices i j) (v : Fin 6)

instance smoothAmbient_formalAlgebra : Algebra (FormalAmbientRefinementRing a i j hij r hr v)
    (SmoothAmbientRefinementRing a i j hij r hr v) :=
  (formalAmbientToActual a i j hij r hr v).toAlgebra

instance smoothAmbient_baseAlgebra : Algebra GenericField (SmoothAmbientRefinementRing a i j hij r hr v) :=
  ((formalAmbientToActual a i j hij r hr v).comp
    (algebraMap GenericField (FormalAmbientRefinementRing a i j hij r hr v))).toAlgebra

instance smoothAmbient_formalTower : IsScalarTower GenericField
    (FormalAmbientRefinementRing a i j hij r hr v) (SmoothAmbientRefinementRing a i j hij r hr v) :=
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

def formalAmbientEquiv : FormalAmbientRefinementRing a i j hij r hr v ≃ₐ[GenericField]
    SmoothAmbientRefinementRing a i j hij r hr v :=
  AlgEquiv.ofBijective
    { toRingHom := formalAmbientToActual a i j hij r hr v
      commutes' := fun _ ↦ rfl }
    (formalAmbientToActual_bijective a i j hij r hr v)

instance smoothAmbient_formallyEtale : Algebra.FormallyEtale
    (FormalAmbientRefinementRing a i j hij r hr v) (SmoothAmbientRefinementRing a i j hij r hr v) :=
  Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective (Algebra.ofId (FormalAmbientRefinementRing a i j hij r hr v)
      (SmoothAmbientRefinementRing a i j hij r hr v)) (formalAmbientToActual_bijective a i j hij r hr v))

private theorem exists_differentialBasis_of_formallyEtale
    {K C S ι τ : Type*} [CommRing K] [CommRing C] [CommRing S]
    [Algebra K C] [Algebra K S] [Algebra C S] [IsScalarTower K C S]
    [Algebra.FormallyEtale C S]
    (b : Module.Basis ι C (KaehlerDifferential K C))
    (t : τ → C) (u : τ → S) (j : τ → ι)
    (hb : ∀ k, b (j k) = KaehlerDifferential.D K C (t k))
    (htu : ∀ k, algebraMap C S (t k) = u k) :
    ∃ c : Module.Basis ι S (KaehlerDifferential K S),
      ∀ k, c (j k) = KaehlerDifferential.D K S (u k) := by
  refine ⟨(b.baseChange S).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K C S), fun k ↦ ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, hb k,
    KaehlerDifferential.map_D, htu k]

theorem smoothAmbient_has_six_differential_coordinates :
    ∃ b : Module.Basis (Fin 6) (SmoothAmbientRefinementRing a i j hij r hr v)
        (KaehlerDifferential GenericField (SmoothAmbientRefinementRing a i j hij r hr v)),
      ∀ k : Fin 3, b (Fin.castAdd 3 k) =
        KaehlerDifferential.D GenericField (SmoothAmbientRefinementRing a i j hij r hr v)
          (smoothAmbientGenerators a i j hij r hr v k) := by
  obtain ⟨b, hb⟩ := formalAmbient_has_six_differential_coordinates a i j hij r hr v
  exact exists_differentialBasis_of_formallyEtale b
    (formalAmbientGenerators a i j hij r hr v)
    (smoothAmbientGenerators a i j hij r hr v) (Fin.castAdd 3) hb
    (formalAmbientToActual_generators a i j hij r hr v)

theorem specMap_sections_factor {R : Type} [CommRing R] {Z : Scheme.{0}} [IsAffine Z]
    (f : Spec (CommRingCat.of R) ⟶ Z) :
    Spec.map (f.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) ≫ (Scheme.isoSpec Z).inv = f := by
  rw [Spec.map_comp, SpecMap_ΓSpecIso_hom, ← Scheme.toSpecΓ_naturality,
    Category.assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]

def smoothAmbientToNormalization :
    Spec (CommRingCat.of (SmoothAmbientRefinementRing a i j hij r hr v)) ⟶ ambientProjectionChart a :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (AmbientChartRing a) (SmoothAmbientRefinementRing a i j hij r hr v))) ≫
      (Scheme.isoSpec (ambientProjectionChart a)).inv

private theorem spec_comp_of_tower {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra R S] [Algebra A S] [IsScalarTower A R S]
    {Z W : Scheme.{0}} (e : Spec (CommRingCat.of A) ⟶ Z) (p : Z ⟶ W) :
    Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap A R)) ≫ e) ≫ p =
    (Spec.map (CommRingCat.ofHom (algebraMap A S)) ≫ e) ≫ p := by
  have h : CommRingCat.ofHom (algebraMap A R) ≫ CommRingCat.ofHom (algebraMap R S) =
      CommRingCat.ofHom (algebraMap A S) :=
    CommRingCat.hom_ext (IsScalarTower.algebraMap_eq A R S).symm
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, h]

theorem smoothAmbientChart_eq_normalization :
    smoothAmbientChart a i j hij r hr v = smoothAmbientToNormalization a i j hij r hr v ≫
      pullback.fst (prX ≫ iX) (projectionChartι a) :=
  spec_comp_of_tower (A := AmbientChartRing a) (R := AmbientRefinementRing a i j r)
    (S := SmoothAmbientRefinementRing a i j hij r hr v)
    (Scheme.isoSpec (ambientProjectionChart a)).inv
    (pullback.fst (prX ≫ iX) (projectionChartι a))

private theorem specMap_comp_isoSpec_of_eq {Z : Scheme.{0}} [IsAffine Z]
    {S C : Type} [CommRing S] [CommRing C]
    (f : Spec (CommRingCat.of C) ⟶ Z) (g : Γ(Z, ⊤) →+* S) (h : S →+* C)
    (heq : ∀ x, h (g x) = (f.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of C)).hom).hom x) :
    Spec.map (CommRingCat.ofHom h) ≫ (Spec.map (CommRingCat.ofHom g) ≫ (Scheme.isoSpec Z).inv) = f := by
  have hcomp : CommRingCat.ofHom g ≫ CommRingCat.ofHom h =
      f.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of C)).hom :=
    CommRingCat.hom_ext (RingHom.ext heq)
  rw [← Category.assoc, ← Spec.map_comp, hcomp]
  exact specMap_sections_factor f

theorem actualToFormal_comp_normalization :
    Spec.map (CommRingCat.ofHom (actualToFormal a i j hij r hr v)) ≫
      smoothAmbientToNormalization a i j hij r hr v = formalIntoNormalizationChart a i j hij r hr v :=
  specMap_comp_isoSpec_of_eq (formalIntoNormalizationChart a i j hij r hr v)
    (algebraMap (AmbientChartRing a) (SmoothAmbientRefinementRing a i j hij r hr v))
    (actualToFormal a i j hij r hr v)
    (actualToFormal_algebraMap a i j hij r hr v)

theorem formalIntoNormalizationChart_comp_X :
    formalIntoNormalizationChart a i j hij r hr v ≫
      (pullback.fst (prX ≫ iX) (projectionChartι a) ≫ prX) = formalToX a i j hij r hr v :=
  (ambientChartToRelative_isPullback a).lift_fst _ _ _

theorem formalIntoNormalizationChart_comp_structure :
    formalIntoNormalizationChart a i j hij r hr v ≫
      pullback.fst (prX ≫ iX) (projectionChartι a) ≫ sAmbientXL =
        affineStructure GenericField (FormalAmbientRefinementRing a i j hij r hr v) := by
  calc
    _ = (formalIntoNormalizationChart a i j hij r hr v ≫
        (pullback.fst (prX ≫ iX) (projectionChartι a) ≫ prX)) ≫ sX := by
      simp only [Category.assoc, prX_comp_sX]
    _ = formalToX a i j hij r hr v ≫ sX := by rw [formalIntoNormalizationChart_comp_X]
    _ = formalToProjective a i j hij r hr v ≫ QcrHypersurfaceResidue.sProjSpace GenericField 5 := by
      change formalToX a i j hij r hr v ≫ (iX ≫ QcrHypersurfaceResidue.sProjSpace GenericField 5) = _
      rw [← Category.assoc, formalToX_comp_iX]
    _ = _ := by
      rw [formalToProjective, normalizedProjectiveMap_comp_structure]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact RingHom.ext (formalGenericPolynomialEval_C a i j hij r hr v)

theorem actualToFormal_bijective : Function.Bijective (actualToFormal a i j hij r hr v) := by
  have hl := actualToFormal_leftInverse a i j hij r hr v
  constructor
  · intro x y hxy
    obtain ⟨c, rfl⟩ := formalAmbientToActual_surjective a i j hij r hr v x
    obtain ⟨d, rfl⟩ := formalAmbientToActual_surjective a i j hij r hr v y
    rw [hl, hl] at hxy
    exact congrArg (formalAmbientToActual a i j hij r hr v) hxy
  · intro c
    exact ⟨formalAmbientToActual a i j hij r hr v c, hl c⟩

private theorem specMap_isIso_of_bijective {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Bijective f) :
    IsIso (Spec.map (CommRingCat.ofHom f)) := by
  have : IsIso (CommRingCat.ofHom f) :=
    inferInstanceAs (IsIso (RingEquiv.ofBijective f hf).toCommRingCatIso.hom)
  infer_instance

instance actualToFormalSpec_isIso :
    IsIso (Spec.map (CommRingCat.ofHom (actualToFormal a i j hij r hr v))) :=
  specMap_isIso_of_bijective (actualToFormal a i j hij r hr v)
    (actualToFormal_bijective a i j hij r hr v)

theorem actualToFormal_comp_base :
    (actualToFormal a i j hij r hr v).comp
      (algebraMap GenericField (SmoothAmbientRefinementRing a i j hij r hr v)) =
        algebraMap GenericField (FormalAmbientRefinementRing a i j hij r hr v) := by
  apply RingHom.ext
  intro c
  exact actualToFormal_leftInverse a i j hij r hr v
    (algebraMap GenericField (FormalAmbientRefinementRing a i j hij r hr v) c)

private theorem chart_comp_structure_of_iso {K C S : Type} [CommRing K] [CommRing C] [CommRing S]
    [Algebra K C] [Algebra K S] {Z W : Scheme.{0}}
    (chart : Spec (CommRingCat.of S) ⟶ W) (toNorm : Spec (CommRingCat.of S) ⟶ Z)
    (p : Z ⟶ W) (sW : W ⟶ Spec (CommRingCat.of K))
    (f : S →+* C) [IsIso (Spec.map (CommRingCat.ofHom f))]
    (fnorm : Spec (CommRingCat.of C) ⟶ Z)
    (hchart : chart = toNorm ≫ p)
    (hnorm : Spec.map (CommRingCat.ofHom f) ≫ toNorm = fnorm)
    (hstr : fnorm ≫ p ≫ sW = affineStructure K C)
    (hbase : f.comp (algebraMap K S) = algebraMap K C) :
    chart ≫ sW = affineStructure K S := by
  apply (cancel_epi (Spec.map (CommRingCat.ofHom f))).mp
  rw [hchart, Category.assoc, ← Category.assoc (Spec.map _), hnorm, hstr,
    affineStructure, affineStructure, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext hbase.symm)

theorem smoothAmbientChart_comp_structure :
    smoothAmbientChart a i j hij r hr v ≫ sAmbientXL =
      affineStructure GenericField (SmoothAmbientRefinementRing a i j hij r hr v) :=
  chart_comp_structure_of_iso (smoothAmbientChart a i j hij r hr v)
    (smoothAmbientToNormalization a i j hij r hr v)
    (pullback.fst (prX ≫ iX) (projectionChartι a)) sAmbientXL
    (actualToFormal a i j hij r hr v)
    (formalIntoNormalizationChart a i j hij r hr v)
    (smoothAmbientChart_eq_normalization a i j hij r hr v)
    (actualToFormal_comp_normalization a i j hij r hr v)
    (formalIntoNormalizationChart_comp_structure a i j hij r hr v)
    (actualToFormal_comp_base a i j hij r hr v)

def smoothAmbientSecEquiv : Sec sAmbientXL (smoothAmbientOpen a i j hij r hr v) ≃ₐ[GenericField]
    SmoothAmbientRefinementRing a i j hij r hr v :=
  secEquivOfAffineChart sAmbientXL (smoothAmbientChart a i j hij r hr v)
    (smoothAmbientChart_comp_structure a i j hij r hr v) _ rfl

theorem exists_differentialBasis_of_algEquiv
    {K A B ι τ : Type*} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] B) (b : Module.Basis ι A (KaehlerDifferential K A))
    (t : τ → A) (j : τ → ι) (hb : ∀ k, b (j k) = KaehlerDifferential.D K A (t k)) :
    ∃ c : Module.Basis ι B (KaehlerDifferential K B),
      ∀ k, c (j k) = KaehlerDifferential.D K B (e (t k)) := by
  let : Algebra A B := e.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun k ↦ (e.commutes k).symm)
  let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective (Algebra.ofId A B) e.bijective)
  refine ⟨(b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B), fun k ↦ ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul]
  calc
    _ = KaehlerDifferential.map K K A B (b (j k)) := one_smul B _
    _ = KaehlerDifferential.map K K A B (KaehlerDifferential.D K A (t k)) :=
      congrArg (KaehlerDifferential.map K K A B) (hb k)
    _ = KaehlerDifferential.D K B (algebraMap A B (t k)) := KaehlerDifferential.map_D K K A B _
    _ = _ := rfl

def smoothAmbientSecGenerators : Fin 3 → Sec sAmbientXL (smoothAmbientOpen a i j hij r hr v) :=
  (smoothAmbientSecEquiv a i j hij r hr v).symm ∘ smoothAmbientGenerators a i j hij r hr v

theorem smoothAmbientSec_has_six_differential_coordinates :
    ∃ b : Module.Basis (Fin 6) (Sec sAmbientXL (smoothAmbientOpen a i j hij r hr v))
        (KaehlerDifferential GenericField (Sec sAmbientXL (smoothAmbientOpen a i j hij r hr v))),
      ∀ k : Fin 3, b (Fin.castAdd 3 k) =
        KaehlerDifferential.D GenericField (Sec sAmbientXL (smoothAmbientOpen a i j hij r hr v))
          (smoothAmbientSecGenerators a i j hij r hr v k) := by
  obtain ⟨b, hb⟩ := smoothAmbient_has_six_differential_coordinates a i j hij r hr v
  exact exists_differentialBasis_of_algEquiv (smoothAmbientSecEquiv a i j hij r hr v).symm b
    (smoothAmbientGenerators a i j hij r hr v) (Fin.castAdd 3) hb

end ActualAmbientDifferentials

section JacobianCoverage

open QcrPfaffianSeed

theorem jacobianMinor_ne_zero_of_localized_span
    {F : Type*} [Field F] (φ : SpatialPolynomial →+* F)
    (t u : Fin 5 → SpatialPolynomial) (D : SpatialPolynomial) (v : Fin 6)
    (ht : ∀ i, φ (t i) = 0) (hu : ∀ i, φ (u i) = 0) (hD : φ D ≠ 0)
    (hmem : ∀ i, algebraMap SpatialPolynomial (Localization.Away D) (u i) ∈
      (Ideal.span (Set.range t)).map (algebraMap SpatialPolynomial (Localization.Away D)))
    (hjac : ((polynomialJacobianMatrix u v).map φ).det ≠ 0) :
    ((polynomialJacobianMatrix t v).map φ).det ≠ 0 := by
  classical
  have hcoeff (i : Fin 5) : ∃ n : ℕ, ∃ c : Fin 5 → SpatialPolynomial,
      D ^ n * u i = ∑ j, c j * t j := by
    obtain ⟨d, ⟨n, rfl⟩, hd⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers D)
        (Localization.Away D) (Ideal.span (Set.range t)) (u i)).mp (hmem i)
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hd
    exact ⟨n, c, hc.symm⟩
  choose n c hc using hcoeff
  let M : Matrix (Fin 5) (Fin 5) F := fun i j ↦ φ (c i j)
  have hderiv (i : Fin 5) (k : Fin 6) :
      (φ D) ^ n i * φ (MvPolynomial.pderiv k (u i)) =
        ∑ j, M i j * φ (MvPolynomial.pderiv k (t j)) := by
    have h := congrArg (fun p ↦ φ (MvPolynomial.pderiv k p)) (hc i)
    simpa only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_sum, map_pow,
      ht, hu, zero_mul, add_zero, M] using h
  have hmat : Matrix.diagonal (fun i ↦ (φ D) ^ n i) * (polynomialJacobianMatrix u v).map φ =
      M * (polynomialJacobianMatrix t v).map φ := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact hderiv i (v.succAbove j)
  intro hzero
  have h := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_mul, hzero, mul_zero] at h
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ pow_ne_zero (n i) hD)) hjac h

abbrev CoefficientPolynomialLocalization (i j : Fin 5) (r : Fin 6) :=
  Localization.Away (familyB genericParameters i j * refinementCoefficientPolynomial i j r)

theorem curveAffineIdeal_map_le_fiveEquations (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) :
    (curveAffineIdeal a).map (algebraMap SpatialPolynomial (CoefficientPolynomialLocalization i j r)) ≤
      Ideal.span (Set.range (algebraMap SpatialPolynomial (CoefficientPolynomialLocalization i j r) ∘
        ambientJacobianEquations a i j hij r hr)) := by
  let T := CoefficientPolynomialLocalization i j r
  let α : SpatialPolynomial →+* T := algebraMap SpatialPolynomial T
  let J := Ideal.span (Set.range (α ∘ ambientJacobianEquations a i j hij r hr))
  let Q := T ⧸ J
  let f : SpatialPolynomial →+* Q := (Ideal.Quotient.mk J).comp α
  have hF : f pfaffianGenericF = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span ⟨0, rfl⟩
  have hnorm : f (projectionForms a - 1) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span ⟨1, rfl⟩
  have hgen (k : Fin 3) : f (refinementPolynomialGenerators i j hij r hr k) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.subset_span
    refine ⟨k.succ.succ, ?_⟩
    simp only [Function.comp_apply, ambientJacobianEquations, Fin.cons_succ]
  have hunit : IsUnit (f (familyB genericParameters i j * refinementCoefficientPolynomial i j r)) :=
    (IsLocalization.Away.algebraMap_isUnit
      (familyB genericParameters i j * refinementCoefficientPolynomial i j r) (S := T)).map
        (Ideal.Quotient.mk J)
  rw [map_mul] at hunit
  have hc : IsUnit (pivotCurveCoefficients ((familyB genericParameters).map f)
      (familyHypersurfaceCoefficients f genericParameters) (familyQuadricCoefficient f genericParameters)
        i j r) := by
    rw [← refinementCoefficientPolynomial_map]
    exact isUnit_of_mul_isUnit_right hunit
  have hinc := family_three_equations f genericParameters
    (by rw [← generic_incidence_equation]; exact hF) i j (isUnit_of_mul_isUnit_left hunit) r hr hc
  have hzero : (incidenceIdeal genericParameters).map f = ⊥ := by
    rw [hinc, Ideal.span_eq_bot]
    rintro _ ⟨s, hs, rfl⟩
    have hs' : s ∈ Set.range (threeEquationIndex i j hij r hr) := by
      rw [range_threeEquationIndex]
      exact hs
    obtain ⟨k, rfl⟩ := hs'
    exact (map_curveGenerators f (familyB genericParameters) (familyQ genericParameters) _).symm.trans (hgen k)
  have hker : curveAffineIdeal a ≤ RingHom.ker f := by
    rw [curveAffineIdeal, sup_le_iff]
    exact ⟨(Ideal.map_eq_bot_iff_le_ker f).mp hzero,
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hnorm)⟩
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  change α p ∈ J
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hker hp)

theorem generic_pivot_five_generator_relation (i j : Fin 5) :
    familyB genericParameters i j * (MvPolynomial.C (genericParameters 0) ^ 2 * pfaffianGenericF) =
      ∑ k : Fin 6, refinementCoefficientPolynomial i j k *
        curveGenerators (familyB genericParameters) (familyQ genericParameters) k := by
  have hs := family_sextic_identity genericParameters
  rw [← generic_incidence_equation] at hs
  have hrel : MvPolynomial.C (genericParameters 0) ^ 2 * pfaffianGenericF =
      (∑ k : Fin 5, (-familyM genericParameters (Fin.castSucc k) 5) *
        pf5 (familyB genericParameters) k) +
      (MvPolynomial.C (genericParameters 0) ^ 2 * qmMap (genericParameters 41) *
        polyR (paramR genericParameters)) * familyQ genericParameters := by
    rw [hs]
    change -(∑ k : Fin 5, familyM genericParameters (Fin.castSucc k) 5 *
        pf5 (familyB genericParameters) k) +
      MvPolynomial.C (genericParameters 0) ^ 2 * familyQ genericParameters *
        qmMap (genericParameters 41) * polyR (paramR genericParameters) = _
    rw [← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ (neg_mul _ _).symm)
      (by rw [mul_assoc, mul_assoc, mul_comm (familyQ genericParameters), ← mul_assoc, ← mul_assoc])
  have h := pivot_equation (familyB genericParameters)
    (familyB_diag genericParameters) (familyB_skew genericParameters)
    (fun k ↦ -familyM genericParameters (Fin.castSucc k) 5)
    (MvPolynomial.C (genericParameters 0) ^ 2 * qmMap (genericParameters 41) *
      polyR (paramR genericParameters))
    (familyQ genericParameters) (MvPolynomial.C (genericParameters 0) ^ 2 * pfaffianGenericF) hrel i j
  simpa only [Fin.sum_univ_castSucc, refinementCoefficientPolynomial,
    pivotCurveCoefficients, curveGenerators, Fin.snoc_castSucc, Fin.snoc_last] using h

theorem exists_nonzero_refinementCoefficient
    {F : Type*} [Field F] (φ : SpatialPolynomial →+* F) (a : Fin 2) (i j : Fin 5)
    (hnorm : φ (projectionForms a) = 1) (hF : φ pfaffianGenericF = 0)
    (hg : ∀ k, φ (curveGenerators (familyB genericParameters) (familyQ genericParameters) k) = 0)
    (hB : φ (familyB genericParameters i j) ≠ 0) :
    ∃ r : Fin 6, r ∈ pivotCurveIndices i j ∧ φ (refinementCoefficientPolynomial i j r) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hc (k : Fin 6) : φ (refinementCoefficientPolynomial i j k) = 0 := by
    by_cases hk : k ∈ pivotCurveIndices i j
    · exact hall k hk
    · have hk' : k = Fin.castSucc i ∨ k = Fin.castSucc j := by
        simpa only [pivotCurveIndices, Finset.mem_erase, Finset.mem_univ, and_true,
          not_and_or, not_not, or_comm] using hk
      rcases hk' with rfl | rfl
      · simp only [refinementCoefficientPolynomial, pivotCurveCoefficients, Fin.snoc_castSucc,
          pivotCoefficient_left _ (familyB_diag genericParameters) (familyB_skew genericParameters),
          map_zero]
      · simp only [refinementCoefficientPolynomial, pivotCurveCoefficients, Fin.snoc_castSucc,
          pivotCoefficient_right _ (familyB_diag genericParameters), map_zero]
  have hcunit : φ (MvPolynomial.C (genericParameters 0) ^ 2) ≠ 0 :=
    (((generic_c_isUnit.map MvPolynomial.C).pow 2).map φ).ne_zero
  have hd (k : Fin 6) : φ (MvPolynomial.pderiv k pfaffianGenericF) = 0 := by
    have h := congrArg (fun p ↦ φ (MvPolynomial.pderiv k p))
      (generic_pivot_five_generator_relation i j)
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_sum,
      hF, hg, hc, mul_zero, zero_mul, add_zero, Finset.sum_const_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hB)).resolve_left hcunit
  have hle : pfaffianGenericFJacobianIdeal ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact hd k
  have hX (k : Fin 6) : φ (MvPolynomial.X k) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 25)
    rw [← map_pow, MvPolynomial.X_pow_eq_monomial]
    exact hle (pfaffianGenericF_jacobian_covers (Finsupp.single k 25) (by rw [Finsupp.degree_single]))
  have hz : φ (projectionForms a) = 0 := by
    match a with
    | 0 =>
      change φ (MvPolynomial.X 0 + MvPolynomial.X 2 + MvPolynomial.X 4) = 0
      rw [map_add, map_add, hX, hX, hX, add_zero, add_zero]
    | 1 =>
      change φ (MvPolynomial.X 1 + MvPolynomial.X 3 + MvPolynomial.X 5) = 0
      rw [map_add, map_add, hX, hX, hX, add_zero, add_zero]
  exact zero_ne_one (hz.symm.trans hnorm)

theorem chartEqs_mem_curveAffineIdeal (a : Fin 2) (e : Fin 7) (k : Fin 5) :
    chartEqs a e k ∈ curveAffineIdeal a := by
  match k with
  | 0 => exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩))
  | 1 => exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩))
  | 2 => exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩))
  | 3 => exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  | 4 => exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))

theorem ambientJacobianEquations_mem_curveAffineIdeal (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (k : Fin 5) :
    ambientJacobianEquations a i j hij r hr k ∈ curveAffineIdeal a := by
  refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun l ↦ ?_) k) k
  · exact Ideal.mem_sup_left pfaffianGenericF_mem_curveIdeal
  · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  · apply Ideal.mem_sup_left
    change curveGenerators (familyB genericParameters) (familyQ genericParameters) _ ∈
      curveIdeal (familyB genericParameters) (familyQ genericParameters)
    rw [curveIdeal_eq_span_generators]
    exact Ideal.mem_span_range_self

private theorem B7Pairs_ne (e : Fin 7) : (B7Pairs e).1 ≠ (B7Pairs e).2 := by
  fin_cases e <;> decide

theorem newJacobian_ne_zero_of_curveChart
    {F : Type*} [Field F] (φ : SpatialPolynomial →+* F) (a : Fin 2) (e : Fin 7) (v : Fin 6)
    (hker : curveAffineIdeal a ≤ RingHom.ker φ)
    (hB : φ (pivotB e) ≠ 0)
    (hJ : ((polynomialJacobianMatrix (chartEqs a e) v).map φ).det ≠ 0) :
    ∃ r : Fin 6, ∃ hr : r ∈ pivotCurveIndices (B7Pairs e).1 (B7Pairs e).2,
      φ (formalRefinementDenominator a (B7Pairs e).1 (B7Pairs e).2
        (B7Pairs_ne e) r hr v) ≠ 0 := by
  classical
  have hnorm : φ (projectionForms a) = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one φ, ← map_sub]
    exact hker (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  have hg (k : Fin 6) :
      φ (curveGenerators (familyB genericParameters) (familyQ genericParameters) k) = 0 := by
    apply hker
    apply Ideal.mem_sup_left
    change _ ∈ curveIdeal (familyB genericParameters) (familyQ genericParameters)
    rw [curveIdeal_eq_span_generators]
    exact Ideal.mem_span_range_self
  obtain ⟨r, hr, hcoeff⟩ := exists_nonzero_refinementCoefficient φ a (B7Pairs e).1 (B7Pairs e).2
    hnorm (hker (Ideal.mem_sup_left pfaffianGenericF_mem_curveIdeal)) hg hB
  have hij : (B7Pairs e).1 ≠ (B7Pairs e).2 := B7Pairs_ne e
  have hJ' := jacobianMinor_ne_zero_of_localized_span φ
    (ambientJacobianEquations a _ _ hij r hr) (chartEqs a e)
    (familyB genericParameters (B7Pairs e).1 (B7Pairs e).2 *
      refinementCoefficientPolynomial (B7Pairs e).1 (B7Pairs e).2 r) v
    (fun k ↦ hker (ambientJacobianEquations_mem_curveAffineIdeal a _ _ hij r hr k))
    (fun k ↦ hker (chartEqs_mem_curveAffineIdeal a e k))
    (by rw [map_mul]; exact mul_ne_zero hB hcoeff)
    (fun k ↦ by
      have h := curveAffineIdeal_map_le_fiveEquations a _ _ hij r hr
        (Ideal.mem_map_of_mem _ (chartEqs_mem_curveAffineIdeal a e k))
      simpa only [Ideal.map_span, ← Set.range_comp] using h) hJ
  refine ⟨r, hr, ?_⟩
  rw [formalRefinementDenominator, map_mul, RingHom.map_det]
  exact mul_ne_zero (by rw [map_mul]; exact mul_ne_zero hB hcoeff) hJ'

theorem exists_smoothDenominator_notMem_of_prime
    {R : Type*} [CommRing R] (a : Fin 2) (q : SpatialPolynomial →+* R)
    (I : Ideal R) [I.IsPrime] (e : Fin 7) (v : Fin 6)
    (hq : curveAffineIdeal a ≤ RingHom.ker q)
    (hev : q (pivotB e) * ((polynomialJacobianMatrix (chartEqs a e) v).map q).det ∉ I) :
    ∃ r : Fin 6, ∃ hr : r ∈ pivotCurveIndices (B7Pairs e).1 (B7Pairs e).2,
      q (formalRefinementDenominator a (B7Pairs e).1 (B7Pairs e).2
        (B7Pairs_ne e) r hr v) ∉ I := by
  let F := Ideal.ResidueField (R := R) I
  let β : R →+* F := algebraMap R F
  let φ : SpatialPolynomial →+* F := β.comp q
  have hβ (p : R) : β p = 0 ↔ p ∈ I := Ideal.algebraMap_residueField_eq_zero
  have hB : φ (pivotB e) ≠ 0 := fun hzero ↦ hev (Ideal.mul_mem_right _ _ ((hβ _).mp hzero))
  have hJ : ((polynomialJacobianMatrix (chartEqs a e) v).map φ).det ≠ 0 := by
    have hdet : ((polynomialJacobianMatrix (chartEqs a e) v).map φ).det =
        β ((polynomialJacobianMatrix (chartEqs a e) v).map q).det :=
      (φ.map_det _).symm.trans (congrArg β (q.map_det _))
    rw [hdet]
    exact fun hzero ↦ hev (Ideal.mul_mem_left _ _ ((hβ _).mp hzero))
  have hker : curveAffineIdeal a ≤ RingHom.ker φ := fun p hp ↦
    (congrArg β (hq hp)).trans (map_zero β)
  obtain ⟨r, hr, hD⟩ := newJacobian_ne_zero_of_curveChart φ a e v hker hB hJ
  exact ⟨r, hr, fun hm ↦ hD ((hβ _).mpr hm)⟩

theorem exists_smoothDenominator_notMem (a : Fin 2) (z : curveAffineScheme a) :
    ∃ i j : Fin 5, ∃ hij : i ≠ j, ∃ r : Fin 6, ∃ hr : r ∈ pivotCurveIndices i j,
      ∃ v : Fin 6, curveAffineQuotient a (formalRefinementDenominator a i j hij r hr v) ∉ z.asIdeal := by
  classical
  have hex : ∃ ev : Fin 7 × Fin 6, chartElem a ev.1 ev.2 ∉ z.asIdeal := by
    by_contra hall
    push Not at hall
    have hle : Ideal.span (Set.range fun ev : Fin 7 × Fin 6 ↦ chartElem a ev.1 ev.2) ≤
        z.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨ev, rfl⟩; exact hall ev)
    rw [chartElem_span_eq_top a] at hle
    exact z.isPrime.ne_top (top_le_iff.mp hle)
  obtain ⟨⟨e, v⟩, hev⟩ := hex
  let R : CommRingCat := CommRingCat.of (curveAffineRing a)
  let q : SpatialPolynomial →+* R := (curveAffineQuotient a).toRingHom
  let I : Ideal R := z.asIdeal
  let : I.IsPrime := z.isPrime
  have hq : curveAffineIdeal a ≤ RingHom.ker q :=
    fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have hE : q (pivotB e) * ((polynomialJacobianMatrix (chartEqs a e) v).map q).det ∉ I := hev
  obtain ⟨r, hr, hD⟩ := @exists_smoothDenominator_notMem_of_prime R R.commRing a q I z.isPrime e v hq hE
  exact ⟨(B7Pairs e).1, (B7Pairs e).2, B7Pairs_ne e, r, hr, v, hD⟩

theorem ambientCurveSectionEval_comp_polynomial (a : Fin 2) :
    (ambientCurveSectionEval a).comp (ambientPolynomialMap a) =
      (curveAffineQuotient a).toRingHom := by
  change ((ambientCurveSectionEval a).comp (relativeToAmbientSections a)).comp
    (normalizedPolynomialMap a).toRingHom = _
  rw [ambientCurveSectionEval_comp]
  exact congrArg AlgHom.toRingHom (relativeCurveEval_normalizedPolynomialMap a)

private theorem point_mem_opensRange_of_away {Z X : Scheme.{0}} [IsAffine Z]
    {S : Type} [CommRing S] [Algebra Γ(Z, ⊤) S]
    (D : Γ(Z, ⊤)) [IsLocalization.Away D S]
    (p : Z ⟶ X) (chart : Spec (CommRingCat.of S) ⟶ X) [IsOpenImmersion chart]
    (hchart : chart = (Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, ⊤) S)) ≫ (Scheme.isoSpec Z).inv) ≫ p)
    {B : CommRingCat} (ev : Γ(Z, ⊤) →+* B) (c : Spec B ⟶ Z)
    (hc : Spec.map (CommRingCat.ofHom ev) ≫ (Scheme.isoSpec Z).inv = c)
    (z : Spec B) (hD : ev D ∉ z.asIdeal) :
    (c ≫ p) z ∈ chart.opensRange := by
  have hmem : PrimeSpectrum.comap ev z ∈ (PrimeSpectrum.basicOpen D : Set _) := hD
  rw [← PrimeSpectrum.localization_away_comap_range S D] at hmem
  obtain ⟨w, hw⟩ := hmem
  refine ⟨w, ?_⟩
  rw [hchart]
  change p ((Scheme.isoSpec Z).inv (PrimeSpectrum.comap (algebraMap Γ(Z, ⊤) S) w)) = (c ≫ p) z
  rw [hw]
  have hcomp : Spec.map (CommRingCat.ofHom ev) ≫ (Scheme.isoSpec Z).inv ≫ p = c ≫ p := by
    rw [← Category.assoc, hc]
  exact congrArg (fun f : Spec B ⟶ X ↦ f z) hcomp

theorem curvePoint_mem_smoothAmbientOpen (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (v : Fin 6)
    (z : curveAffineScheme a)
    (hz : curveAffineQuotient a (formalRefinementDenominator a i j hij r hr v) ∉ z.asIdeal) :
    iC (genericCurveChart a z) ∈ smoothAmbientOpen a i j hij r hr v := by
  let D := ambientPolynomialMap a (formalRefinementDenominator a i j hij r hr v)
  let : IsLocalization.Away D (SmoothAmbientRefinementRing a i j hij r hr v) :=
    smoothAmbient_isLocalization a i j hij r hr v
  have hD : ambientCurveSectionEval a D ∉ z.asIdeal :=
    (congrArg (fun f : SpatialPolynomial →+* curveAffineRing a ↦
      f (formalRefinementDenominator a i j hij r hr v))
        (ambientCurveSectionEval_comp_polynomial a)) ▸ hz
  have hmem := point_mem_opensRange_of_away (Z := ambientProjectionChart a)
    (S := SmoothAmbientRefinementRing a i j hij r hr v)
    (B := CommRingCat.of (curveAffineRing a)) D
    (pullback.fst (prX ≫ iX) (projectionChartι a))
    (smoothAmbientChart a i j hij r hr v)
    (smoothAmbientChart_eq_normalization a i j hij r hr v)
    (ambientCurveSectionEval a) (curveIntoAmbientChart a)
    (specMap_sections_factor (curveIntoAmbientChart a)) z hD
  exact (congrArg (fun f : curveAffineScheme a ⟶ ambientXL ↦ f z)
    (curveIntoAmbientChart_comp_fst a)) ▸ hmem

end JacobianCoverage

abbrev CurveRefinementIndex :=
  Σ _a : Fin 2, Σ p : {p : Fin 5 × Fin 5 // p.1 ≠ p.2},
    {r : Fin 6 // r ∈ pivotCurveIndices p.1.1 p.1.2} × Fin 6

def curveRefinementOpen : CurveRefinementIndex → ambientXL.Opens
  | ⟨a, ⟨⟨i, j⟩, hij⟩, ⟨⟨r, hr⟩, v⟩⟩ => smoothAmbientOpen a i j hij r hr v

theorem curveRefinementOpen_isAffine (u : CurveRefinementIndex) :
    IsAffineOpen (curveRefinementOpen u) := by
  rcases u with ⟨a, ⟨⟨i, j⟩, hij⟩, ⟨⟨r, hr⟩, v⟩⟩
  exact smoothAmbientOpen_isAffine a i j hij r hr v

theorem curveRefinementOpens_cover_curve (y : genericCurveScheme) :
    iC y ∈ ⨆ u : CurveRefinementIndex, curveRefinementOpen u := by
  obtain ⟨a, z, rfl⟩ := curveOpenCover.exists_eq y
  obtain ⟨i, j, hij, r, hr, v, hv⟩ := exists_smoothDenominator_notMem a z
  exact Opens.mem_iSup.mpr ⟨⟨a, ⟨⟨i, j⟩, hij⟩, ⟨⟨r, hr⟩, v⟩⟩,
    curvePoint_mem_smoothAmbientOpen a i j hij r hr v z hv⟩

/-- The finite ambient cover by smooth incidence refinements and the curve complement. -/
def curveCover : FinAffineCover ambientXL :=
  coverWithCurveComplement curveRefinementOpen curveRefinementOpen_isAffine curveRefinementOpens_cover_curve

theorem ideal_comap_top_of_open {Z T : Scheme.{0}} [IsAffine Z] [IsAffine T]
    (I : Z.IdealSheafData) (f : T ⟶ Z) [IsOpenImmersion f] :
    (I.comap f).ideal ⟨⊤, isAffineOpen_top T⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top Z⟩).map f.appTop.hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hm := I.map_ideal (U := ⟨f ''ᵁ ⊤, (isAffineOpen_top T).image_of_isOpenImmersion f⟩)
    (V := ⟨⊤, isAffineOpen_top Z⟩) (le_top : f ''ᵁ ⊤ ≤ ⊤)
  have hf : f.appTop ≫ (f.appIso ⊤).inv =
      Z.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op := by
    have happ : f.appLE ⊤ ⊤ (le_preimage_top f ⊤) = f.appTop := by
      change f.appTop ≫ T.presheaf.map (𝟙 (Opposite.op (⊤ : T.Opens))) = f.appTop
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact happ ▸ f.appLE_appIso_inv (le_preimage_top f ⊤)
  rw [← hm]
  change Ideal.comap (f.appIso ⊤).inv.hom
    ((I.ideal ⟨⊤, isAffineOpen_top Z⟩).map
      (Z.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op).hom) = _
  rw [← hf, CommRingCat.hom_comp, ← Ideal.map_map]
  exact Ideal.comap_map_of_bijective (f.appIso ⊤).inv.hom
    (ConcreteCategory.bijective_of_isIso (f.appIso ⊤).inv)

theorem curveIdeal_comap_normalization (a : Fin 2) :
    iC.ker.comap (pullback.fst (prX ≫ iX) (projectionChartι a)) =
      (curveIntoAmbientChart a).ker := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  rw [← Scheme.Hom.ker_comp_of_isIso (curveIntoAmbientChart_isPullback a).isoPullback.hom,
    (curveIntoAmbientChart_isPullback a).isoPullback_hom_fst]

private theorem specMap_isoSpec_appTop {Z : Scheme.{0}} [IsAffine Z]
    {S : Type} [CommRing S] (g : Γ(Z, ⊤) →+* S) :
    (Spec.map (CommRingCat.ofHom g) ≫ (Scheme.isoSpec Z).inv).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom = CommRingCat.ofHom g := by
  apply Spec.map_injective
  apply (cancel_mono (Scheme.isoSpec Z).inv).mp
  exact specMap_sections_factor (Spec.map (CommRingCat.ofHom g) ≫ (Scheme.isoSpec Z).inv)

theorem smoothAmbientToNormalization_appTop (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    (smoothAmbientToNormalization a i j hij r hr v).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of (SmoothAmbientRefinementRing a i j hij r hr v))).hom =
        CommRingCat.ofHom (algebraMap (AmbientChartRing a) (SmoothAmbientRefinementRing a i j hij r hr v)) :=
  specMap_isoSpec_appTop (Z := ambientProjectionChart a)
    (algebraMap (AmbientChartRing a) (SmoothAmbientRefinementRing a i j hij r hr v))

private theorem specMap_isoSpec_isOpenImmersion {Z : Scheme.{0}} [IsAffine Z]
    {S : Type} [CommRing S] [Algebra Γ(Z, ⊤) S]
    (D : Γ(Z, ⊤)) [IsLocalization.Away D S] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, ⊤) S)) ≫ (Scheme.isoSpec Z).inv) := by
  have := IsOpenImmersion.of_isLocalization (R := Γ(Z, ⊤)) (S := S) D
  infer_instance

instance smoothAmbientToNormalization_isOpenImmersion (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    IsOpenImmersion (smoothAmbientToNormalization a i j hij r hr v) := by
  let : IsLocalization.Away (ambientPolynomialMap a (formalRefinementDenominator a i j hij r hr v))
      (SmoothAmbientRefinementRing a i j hij r hr v) := smoothAmbient_isLocalization a i j hij r hr v
  exact specMap_isoSpec_isOpenImmersion (Z := ambientProjectionChart a)
    (S := SmoothAmbientRefinementRing a i j hij r hr v)
    (ambientPolynomialMap a (formalRefinementDenominator a i j hij r hr v))

private theorem ideal_comap_chart_eq_span {Z X : Scheme.{0}} [IsAffine Z]
    {R S : Type} [CommRing R] [CommRing S]
    [Algebra Γ(Z, ⊤) R] [Algebra R S] [Algebra Γ(Z, ⊤) S] [IsScalarTower Γ(Z, ⊤) R S]
    (p : Z ⟶ X) (I : X.IdealSheafData) (I₀ : Ideal Γ(Z, ⊤)) (gens : Fin 3 → S)
    (chart : Spec (CommRingCat.of S) ⟶ X) (toNorm : Spec (CommRingCat.of S) ⟶ Z)
    [IsOpenImmersion toNorm]
    (hchart : chart = toNorm ≫ p)
    (hcomap : (I.comap p).ideal ⟨⊤, isAffineOpen_top Z⟩ = I₀)
    (happ : toNorm.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom =
      CommRingCat.ofHom (algebraMap Γ(Z, ⊤) S))
    (hspan : (I₀.map (algebraMap Γ(Z, ⊤) R)).map (algebraMap R S) = Ideal.span (Set.range gens)) :
    ((I.comap chart).ideal ⟨⊤, isAffineOpen_top _⟩).map
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom = Ideal.span (Set.range gens) := by
  rw [hchart, Scheme.IdealSheafData.comap_comp, ideal_comap_top_of_open, Ideal.map_map,
    ← CommRingCat.hom_comp, happ, hcomap]
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at hspan
  exact hspan

theorem smoothAmbient_curveIdealTop_eq_span (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    ((iC.ker.comap (smoothAmbientChart a i j hij r hr v)).ideal
      ⟨⊤, isAffineOpen_top _⟩).map
        (Scheme.ΓSpecIso (CommRingCat.of (SmoothAmbientRefinementRing a i j hij r hr v))).hom.hom =
      Ideal.span (Set.range (smoothAmbientGenerators a i j hij r hr v)) :=
  ideal_comap_chart_eq_span (Z := ambientProjectionChart a)
    (R := AmbientRefinementRing a i j r)
    (S := SmoothAmbientRefinementRing a i j hij r hr v)
    (pullback.fst (prX ≫ iX) (projectionChartι a)) iC.ker
    (RingHom.ker (ambientCurveSectionEval a))
    (smoothAmbientGenerators a i j hij r hr v)
    (smoothAmbientChart a i j hij r hr v)
    (smoothAmbientToNormalization a i j hij r hr v)
    (smoothAmbientChart_eq_normalization a i j hij r hr v)
    ((congrArg (fun J : (ambientProjectionChart a).IdealSheafData ↦ J.ideal ⟨⊤, isAffineOpen_top _⟩)
      (curveIdeal_comap_normalization a)).trans
        ((curveIntoAmbientChart_ker_eq_span a).trans (ambientCurveSectionEval_ker_eq_span a).symm))
    (smoothAmbientToNormalization_appTop a i j hij r hr v)
    (smoothAmbient_curveIdeal_eq_span a i j hij r hr v)

theorem ideal_map_secEquivOfAffineChart
    {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (g : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion g]
    (hg : g ≫ sX = affineStructure K A) (I : X.IdealSheafData) :
    (I.ideal ⟨g.opensRange, isAffineOpen_opensRange g⟩).map
      (secEquivOfAffineChart sX g hg g.opensRange rfl).toRingHom =
    ((I.comap g).ideal ⟨⊤, isAffineOpen_top _⟩).map
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom := by
  have hi : (I.comap g).ideal ⟨⊤, isAffineOpen_top _⟩ =
      (I.ideal ⟨g ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion g⟩).map
        (g.appIso ⊤).hom.hom := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    exact Ideal.comap_symm (g.appIso ⊤).commRingCatIsoToRingEquiv
  rw [Scheme.Hom.appIso_hom'] at hi
  let J (U : {U : X.Opens // IsAffineOpen U ∧
      (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ g ⁻¹ᵁ U}) :
      Ideal Γ(Spec (CommRingCat.of A), ⊤) :=
    (I.ideal ⟨U.1, U.2.1⟩).map (g.appLE U.1 ⊤ U.2.2).hom
  have hchange := congrArg J (show
      (⟨g ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion g,
        fun x _ ↦ ⟨x, trivial, rfl⟩⟩ : {U : X.Opens // IsAffineOpen U ∧
          (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ g ⁻¹ᵁ U}) =
      ⟨g.opensRange, isAffineOpen_opensRange g, fun x _ ↦ ⟨x, rfl⟩⟩ from
        Subtype.ext g.image_top_eq_opensRange)
  change (I.ideal ⟨g.opensRange, isAffineOpen_opensRange g⟩).map
    ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.comp
      (g.appLE g.opensRange ⊤ (fun x _ ↦ ⟨x, rfl⟩)).hom) = _
  rw [← Ideal.map_map]
  exact (congrArg (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom)
    (hi.trans hchange)).symm

private theorem ideal_eq_span_of_map_equiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) {ι : Type*} (g : ι → B)
    (h : I.map e.toRingHom = Ideal.span (Set.range g)) :
    I = Ideal.span (Set.range (e.symm ∘ g)) := by
  have hegen : e.toRingHom ∘ (e.symm ∘ g) = g := funext fun _ ↦ e.apply_symm_apply _
  have hs : (Ideal.span (Set.range (e.symm ∘ g))).map e.toRingHom = Ideal.span (Set.range g) := by
    rw [Ideal.map_span, ← Set.range_comp, hegen]
  have heq := congrArg (Ideal.map e.symm.toRingHom) (h.trans hs.symm)
  exact (Ideal.map_of_equiv e).symm.trans (heq.trans (Ideal.map_of_equiv e))

theorem smoothAmbientSec_curveIdeal_eq_span (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    iC.ker.ideal ⟨smoothAmbientOpen a i j hij r hr v, smoothAmbientOpen_isAffine a i j hij r hr v⟩ =
      Ideal.span (Set.range (smoothAmbientSecGenerators a i j hij r hr v)) :=
  ideal_eq_span_of_map_equiv (smoothAmbientSecEquiv a i j hij r hr v).toRingEquiv
    (iC.ker.ideal ⟨smoothAmbientOpen a i j hij r hr v, smoothAmbientOpen_isAffine a i j hij r hr v⟩)
    (smoothAmbientGenerators a i j hij r hr v)
    ((ideal_map_secEquivOfAffineChart sAmbientXL (smoothAmbientChart a i j hij r hr v)
      (smoothAmbientChart_comp_structure a i j hij r hr v) iC.ker).trans
        (smoothAmbient_curveIdealTop_eq_span a i j hij r hr v))

theorem curveComplement_eq_basicOpenSup_of_span (W : ambientXL.Opens) (hW : IsAffineOpen W)
    (t : Fin 3 → Sec sAmbientXL W)
    (ht : iC.ker.ideal ⟨W, hW⟩ = Ideal.span (Set.range t)) :
    U_C ⊓ W = ⨆ k, ambientXL.basicOpen (secToΓ sAmbientXL W (t k)) := by
  classical
  let u : Fin 3 → Γ(ambientXL, W) := fun k ↦ secToΓ sAmbientXL W (t k)
  have ht' : iC.ker.ideal ⟨W, hW⟩ = Ideal.span (Set.range u) := ht
  have hzero : ambientXL.zeroLocus (U := W) (iC.ker.ideal ⟨W, hW⟩) =
      ambientXL.zeroLocus (U := W) (Set.range u) :=
    (congrArg (fun J : Ideal Γ(ambientXL, W) ↦ ambientXL.zeroLocus (U := W) (J : Set Γ(ambientXL, W)))
      ht').trans (ambientXL.zeroLocus_span (Set.range u))
  ext x
  constructor
  · rintro ⟨hxC, hxW⟩
    apply Opens.mem_iSup.mpr
    by_contra hall
    push Not at hall
    have hz : x ∈ ambientXL.zeroLocus (U := W) (iC.ker.ideal ⟨W, hW⟩) := by
      apply hzero.symm ▸ (ambientXL.mem_zeroLocus_iff (Set.range u) x).mpr ?_
      rintro _ ⟨k, rfl⟩
      exact hall k
    exact (mem_U_C_iff x).mp hxC
      ((Scheme.IdealSheafData.mem_support_iff_of_mem (I := iC.ker) (U := ⟨W, hW⟩) hxW).mpr hz)
  · intro hx
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx
    have hxW : x ∈ W := ambientXL.basicOpen_le _ hk
    refine ⟨(mem_U_C_iff x).mpr (fun hC ↦ ?_), hxW⟩
    have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := iC.ker) (U := ⟨W, hW⟩) hxW).mp hC
    have hz' := (ambientXL.mem_zeroLocus_iff (Set.range u) x).mp (hzero ▸ hz)
    exact hz' (u k) ⟨k, rfl⟩ hk

structure CurveDifferentialChart (W : ambientXL.Opens) where
  isAffine : IsAffineOpen W
  generators : Fin 3 → Sec sAmbientXL W
  ideal_eq : iC.ker.ideal ⟨W, isAffine⟩ = Ideal.span (Set.range generators)
  coordinates : ∃ b : Module.Basis (Fin 3 ⊕ Fin 3) (Sec sAmbientXL W)
      (KaehlerDifferential GenericField (Sec sAmbientXL W)),
    ∀ k, b (Sum.inl k) = KaehlerDifferential.D GenericField (Sec sAmbientXL W) (generators k)

def smoothAmbientDifferentialChart (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    CurveDifferentialChart (smoothAmbientOpen a i j hij r hr v) where
  isAffine := smoothAmbientOpen_isAffine a i j hij r hr v
  generators := smoothAmbientSecGenerators a i j hij r hr v
  ideal_eq := smoothAmbientSec_curveIdeal_eq_span a i j hij r hr v
  coordinates := by
    obtain ⟨b, hb⟩ := smoothAmbientSec_has_six_differential_coordinates a i j hij r hr v
    refine ⟨b.reindex (finSumFinEquiv (m := 3) (n := 3)).symm, fun k ↦ ?_⟩
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hb k

def curveRefinementDifferentialChart : ∀ u : CurveRefinementIndex,
    CurveDifferentialChart (curveRefinementOpen u)
  | ⟨a, ⟨⟨i, j⟩, hij⟩, ⟨⟨r, hr⟩, v⟩⟩ => smoothAmbientDifferentialChart a i j hij r hr v

theorem curveCover_chartData (k : Fin curveCover.m) :
    Nonempty (CurveDifferentialChart (curveCover.open_ k)) ∨ curveCover.open_ k ≤ U_C := by
  cases hl : (Fintype.equivFin (CurveRefinementIndex ⊕ Fin CW.m)).symm k with
  | inl u =>
      have ho : curveCover.open_ k = curveRefinementOpen u := by
        dsimp only [curveCover, coverWithCurveComplement]
        rw [hl]
      exact Or.inl ⟨ho.symm ▸ curveRefinementDifferentialChart u⟩
  | inr l =>
      have ho : curveCover.open_ k = U_C.ι ''ᵁ CW.open_ l := by
        dsimp only [curveCover, coverWithCurveComplement]
        rw [hl]
      exact Or.inr (ho ▸ ((U_C.ι.image_mono (le_top : CW.open_ l ≤ ⊤)).trans
        (Scheme.Opens.ι_image_top U_C).le))

def curveDifferentialChart (k : Fin curveCover.m) (hk : ¬ curveCover.open_ k ≤ U_C) :
    CurveDifferentialChart (curveCover.open_ k) :=
  Classical.choice ((curveCover_chartData k).resolve_right hk)

def curveLocalGenerators (k : Fin curveCover.m) : Fin 3 → Sec sAmbientXL (curveCover.open_ k) := by
  classical
  exact if hk : curveCover.open_ k ≤ U_C then Fin.cons 1 (fun _ ↦ 0)
    else (curveDifferentialChart k hk).generators

theorem curveLocalGenerators_eq (k : Fin curveCover.m) (hk : ¬ curveCover.open_ k ≤ U_C) :
    curveLocalGenerators k = (curveDifferentialChart k hk).generators := by
  classical
  exact dite_eq_right hk

attribute [irreducible] curveCover

theorem curveLocalGenerators_complement (k : Fin curveCover.m) :
    U_C ⊓ curveCover.open_ k = ⨆ l, ambientXL.basicOpen
      (secToΓ sAmbientXL (curveCover.open_ k) (curveLocalGenerators k l)) := by
  classical
  by_cases hk : curveCover.open_ k ≤ U_C
  · rw [inf_eq_right.mpr hk]
    apply le_antisymm
    · have h1 : ambientXL.basicOpen (secToΓ sAmbientXL (curveCover.open_ k)
          (curveLocalGenerators k 0)) = curveCover.open_ k := by
        rw [curveLocalGenerators, dite_eq_left hk]
        exact ambientXL.basicOpen_one
      exact h1.ge.trans (le_iSup (fun l ↦ ambientXL.basicOpen
        (secToΓ sAmbientXL (curveCover.open_ k) (curveLocalGenerators k l))) 0)
    · exact iSup_le fun _ ↦ ambientXL.basicOpen_le _
  · rw [curveLocalGenerators_eq k hk]
    exact curveComplement_eq_basicOpenSup_of_span _ (curveDifferentialChart k hk).isAffine _
      (curveDifferentialChart k hk).ideal_eq

theorem curveCover_differentialCharts (k : Fin curveCover.m) :
    curveCover.open_ k ≤ U_C ∨
      ∃ t : Fin 3 → Sec sAmbientXL (curveCover.open_ k),
        (U_C ⊓ curveCover.open_ k = ⨆ l, ambientXL.basicOpen
          (secToΓ sAmbientXL (curveCover.open_ k) (t l))) ∧
        ∃ (r : ℕ) (b : Module.Basis (Fin 3 ⊕ Fin r) (Sec sAmbientXL (curveCover.open_ k))
          (KaehlerDifferential GenericField (Sec sAmbientXL (curveCover.open_ k)))),
          ∀ l, b (Sum.inl l) = KaehlerDifferential.D GenericField
            (Sec sAmbientXL (curveCover.open_ k)) (t l) := by
  classical
  by_cases hk : curveCover.open_ k ≤ U_C
  · exact Or.inl hk
  · refine Or.inr ⟨curveLocalGenerators k, curveLocalGenerators_complement k, 3, ?_⟩
    rw [curveLocalGenerators_eq k hk]
    exact (curveDifferentialChart k hk).coordinates

theorem curveCover_purity (a : AffineIntersectionIndex.{0} curveCover.m) (n : ℤ) (hn : n < 6) :
    Subsingleton ((finiteAffineSupportInclusion curveCover U_C CW).Support sAmbientXL
      (LowerSet.Iic a) n) :=
  affineIntersection_purity_of_differentialCharts curveCover curveCover_differentialCharts a n hn

theorem exists_differentialBasis_of_openPullback
    {K : Type} [CommRing K] {X Y : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ sY = sX)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : U ≤ f ⁻¹ᵁ V) {ι τ : Type}
    (b : Module.Basis ι (Sec sY V) (KaehlerDifferential K (Sec sY V)))
    (t : τ → Sec sY V) (j : τ → ι)
    (hb : ∀ k, b (j k) = KaehlerDifferential.D K (Sec sY V) (t k)) :
    ∃ c : Module.Basis ι (Sec sX U) (KaehlerDifferential K (Sec sX U)),
      ∀ k, c (j k) = KaehlerDifferential.D K (Sec sX U) (secPullback hf hUV (t k)) := by
  let A := Sec sY V
  let B := Sec sX U
  let φ : A →ₐ[K] B := secPullback hf hUV
  let : Algebra A B := φ.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun k ↦ (φ.commutes k).symm)
  have hEt : (algebraMap A B).Etale := f.etale_appLE hV hU hUV
  let : Algebra.Etale A B := RingHom.etale_algebraMap.mp hEt
  refine ⟨(b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B), fun k ↦ ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul]
  calc
    _ = KaehlerDifferential.map K K A B (b (j k)) := one_smul B _
    _ = KaehlerDifferential.map K K A B (KaehlerDifferential.D K A (t k)) :=
      congrArg (KaehlerDifferential.map K K A B) (hb k)
    _ = KaehlerDifferential.D K B (algebraMap A B (t k)) := KaehlerDifferential.map_D K K A B _
    _ = _ := rfl

theorem ideal_comap_of_open_appLE {X Y : Scheme.{0}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V) :
    (I.comap f).ideal ⟨U, hU⟩ = (I.ideal ⟨V, hV⟩).map (f.appLE V U e).hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hle : f ''ᵁ U ≤ V := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact e hx
  have hm := I.map_ideal (U := ⟨f ''ᵁ U, hU.image_of_isOpenImmersion f⟩) (V := ⟨V, hV⟩) hle
  rw [← hm]
  change Ideal.comap (f.appIso U).inv.hom
    ((I.ideal ⟨V, hV⟩).map (Y.presheaf.map (homOfLE hle).op).hom) = _
  rw [← f.appLE_appIso_inv e, CommRingCat.hom_comp, ← Ideal.map_map]
  exact Ideal.comap_map_of_bijective (f.appIso U).inv.hom
    (ConcreteCategory.bijective_of_isIso (f.appIso U).inv)

def openTopSectionMap {K : Type} [CommRing K] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {O V : X.Opens} (hOV : O ≤ V) :
    Sec sX V →ₐ[K] Sec (O.ι ≫ sX) ⊤ :=
  secPullback (f := O.ι) rfl (fun x _ ↦ hOV x.property)

theorem openTopSectionMap_basicOpen {K : Type} [CommRing K] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {O V : X.Opens} (hOV : O ≤ V) (t : Sec sX V) :
    O.toScheme.basicOpen (secToΓ (O.ι ≫ sX) ⊤ (openTopSectionMap sX hOV t)) =
      O.ι ⁻¹ᵁ X.basicOpen (secToΓ sX V t) := by
  exact (Scheme.basicOpen_appLE O.ι ⊤ V _ t).trans (inf_eq_right.mpr le_top)

theorem openTopSectionMap_ideal (O V : ambientXL.Opens) (hO : IsAffineOpen O)
    (hV : IsAffineOpen V) (hOV : O ≤ V) (t : Fin 3 → Sec sAmbientXL V)
    (ht : iC.ker.ideal ⟨V, hV⟩ = Ideal.span (Set.range t)) :
    (iC.ker.comap O.ι).ideal ⟨⊤, regularImmersion_isAffineOpen_top hO⟩ =
      Ideal.span (Set.range (openTopSectionMap sAmbientXL hOV ∘ t)) := by
  have h := ideal_comap_of_open_appLE iC.ker O.ι
    (regularImmersion_isAffineOpen_top hO) hV (fun x _ ↦ hOV x.property)
  exact h.trans ((congrArg (Ideal.map (openTopSectionMap sAmbientXL hOV).toRingHom) ht).trans
    ((Ideal.map_span _ _).trans (congrArg Ideal.span (Set.range_comp _ _).symm)))

theorem pullback_generators_complement
    {K : Type} [CommRing K] {X Y : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {V W : Y.Opens}
    (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ V) (t : Fin 3 → Sec sY V)
    (ht : W ⊓ V = ⨆ k, Y.basicOpen (secToΓ sY V (t k))) :
    basicOpenSup sX (secPullback hf e ∘ t) = f ⁻¹ᵁ W := by
  change (⨆ k, X.basicOpen (secToΓ sX ⊤ (secPullback hf e (t k)))) = _
  have hbasic (k : Fin 3) : X.basicOpen (secToΓ sX ⊤ (secPullback hf e (t k))) =
      f ⁻¹ᵁ Y.basicOpen (secToΓ sY V (t k)) :=
    (Scheme.basicOpen_appLE f ⊤ V e (t k)).trans (inf_eq_right.mpr le_top)
  simp_rw [hbasic]
  rw [← Scheme.Hom.preimage_iSup, ← ht, Scheme.Hom.preimage_inf, top_le_iff.mp e,
    inf_eq_left.mpr le_top]

def isoPullbackCover {X Y : Scheme.{0}} (Cov : FinAffineCover Y) (e : X ≅ Y) : FinAffineCover X where
  m := Cov.m
  open_ k := e.hom ⁻¹ᵁ Cov.open_ k
  isAffine k := (Cov.isAffine k).preimage e.hom
  covers := by rw [← Scheme.Hom.preimage_iSup, Cov.covers, Scheme.Hom.preimage_top]

theorem supported_vanish_of_differentialBasis
    {T Z : Scheme.{0}} [T.IsSeparated] [Z.IsSeparated]
    (sT : T ⟶ Spec (CommRingCat.of GenericField)) (sZ : Z ⟶ Spec (CommRingCat.of GenericField))
    (j : Z ⟶ T) [IsOpenImmersion j] (hj : j ≫ sT = sZ)
    (hTop : IsAffineOpen (⊤ : T.Opens)) [IsNoetherianRing (Sec sT ⊤)]
    (t : Fin 3 → Sec sT ⊤) (ht : basicOpenSup sT t = j.opensRange)
    (b : Module.Basis (Fin 3 ⊕ Fin 3) (Sec sT ⊤) (KaehlerDifferential GenericField (Sec sT ⊤)))
    (hb : ∀ k, b (Sum.inl k) = KaehlerDifferential.D GenericField (Sec sT ⊤) (t k))
    (hT : Nonempty (FinAffineCover T)) (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) (hn : n < 6) :
    Subsingleton (H_dR_support hj hT hZ n) := by
  let W := j.opensRange
  let eZ : Z ≅ W.toScheme := IsOpenImmersion.isoOfRangeEq j W.ι (by
    exact (Scheme.Hom.coe_opensRange j).symm.trans
      ((congrArg (fun U : T.Opens ↦ (U : Set T)) (Scheme.Opens.opensRange_ι W).symm).trans
        (Scheme.Hom.coe_opensRange W.ι)))
  have heZ : eZ.hom ≫ W.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let hW : Nonempty (FinAffineCover W.toScheme) := ⟨isoPullbackCover (Classical.choice hZ) eZ.symm⟩
  let : LinearOrder (Fin 3 ⊕ Fin 3) :=
    LinearOrder.lift' (finSumFinEquiv (m := 3) (n := 3)) finSumFinEquiv.injective
  have hvan := H_dR_support_vanish_of_permRegular_affine sT hTop t
    (isPermRegular_of_differentialBasis t b hb) b hb ht.symm hT hW n hn
  let e := H_dR_support_iso hj (sX₂ := sT) (sU₂ := W.ι ≫ sT) rfl
    (Iso.refl T) eZ (Category.id_comp sT)
    (by rw [← Category.assoc, heZ, hj])
    (by simpa only [Iso.refl_hom, Category.comp_id] using heZ) hT hT hZ hW n
  exact @Equiv.subsingleton _ _ e.symm.toEquiv hvan

theorem curveDifferentialChart_openPurity (V : ambientXL.Opens) (d : CurveDifferentialChart V) :
    RegularImmersionOpenPurity (V.ι ≫ sAmbientXL) (V.ι ⁻¹ᵁ U_C) 6 := by
  intro T Z _ _ sT sZ j _ hj f _ hf hjrange hT hZ
  let fA := f ≫ V.ι
  have hfA : fA ≫ sAmbientXL = sT := by
    exact (Category.assoc f V.ι sAmbientXL).trans hf
  let : IsLocallyNoetherian T := isLocallyNoetherian_of_isOpenImmersion fA
  let W := j.opensRange
  let eZ : Z ≅ W.toScheme := IsOpenImmersion.isoOfRangeEq j W.ι (by
    exact (Scheme.Hom.coe_opensRange j).symm.trans
      ((congrArg (fun U : T.Opens ↦ (U : Set T)) (Scheme.Opens.opensRange_ι W).symm).trans
        (Scheme.Hom.coe_opensRange W.ι)))
  have heZ : eZ.hom ≫ W.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let hW : Nonempty (FinAffineCover W.toScheme) := ⟨isoPullbackCover (Classical.choice hZ) eZ.symm⟩
  have hvan : Subsingleton (H_dR_support (j := W.ι) (sX := sT) rfl hT hW (6 - 1)) := by
    let C := Classical.choice hT
    refine H_dR_support_vanish_of_affine_cover sT C.open_ C.isAffine
      (by rw [C.covers, sup_top_eq]) hT hW 6 ?_ (6 - 1) (by norm_num)
    intro O hOaff _ hO hWO n hn
    let fO := O.ι ≫ fA
    have hfO : fO ≫ sAmbientXL = O.ι ≫ sT := by
      exact (Category.assoc O.ι fA sAmbientXL).trans (congrArg (O.ι ≫ ·) hfA)
    have hOV : (⊤ : O.toScheme.Opens) ≤ fO ⁻¹ᵁ V := fun x _ ↦ (f x.val).property
    obtain ⟨b, hb⟩ := d.coordinates
    obtain ⟨bO, hbO⟩ := exists_differentialBasis_of_openPullback (O.ι ≫ sT) sAmbientXL fO hfO
      (regularImmersion_isAffineOpen_top hOaff) d.isAffine hOV b d.generators Sum.inl hb
    let t := secPullback hfO hOV ∘ d.generators
    have ht : basicOpenSup (O.ι ≫ sT) t =
        (T.homOfLE (inf_le_right : W ⊓ O ≤ O)).opensRange := by
      have hbc := pullback_generators_complement (O.ι ≫ sT) sAmbientXL fO hfO hOV d.generators
        (curveComplement_eq_basicOpenSup_of_span V d.isAffine d.generators d.ideal_eq)
      have hpre : fO ⁻¹ᵁ U_C = O.ι ⁻¹ᵁ W := by
        rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, ← hjrange]
      have hrange : (T.homOfLE (inf_le_right : W ⊓ O ≤ O)).opensRange = O.ι ⁻¹ᵁ W := by
        rw [Scheme.opensRange_homOfLE]
        ext x
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.property⟩⟩
      exact hbc.trans (hpre.trans hrange.symm)
    let : IsNoetherianRing (Sec (O.ι ≫ sT) ⊤) :=
      IsLocallyNoetherian.component_noetherian
        ⟨⊤, regularImmersion_isAffineOpen_top hOaff⟩
    exact supported_vanish_of_differentialBasis (O.ι ≫ sT) ((W ⊓ O).ι ≫ sT)
      (T.homOfLE (inf_le_right : W ⊓ O ≤ O)) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (regularImmersion_isAffineOpen_top hOaff) t ht bO hbO hO hWO n hn
  let e := H_dR_support_iso hj (sX₂ := sT) (sU₂ := W.ι ≫ sT) rfl
    (Iso.refl T) eZ (Category.id_comp sT)
    (by rw [← Category.assoc, heZ, hj])
    (by simpa only [Iso.refl_hom, Category.comp_id] using heZ) hT hT hZ hW (6 - 1)
  exact @Equiv.subsingleton _ _ e.symm.toEquiv hvan

theorem curveSystem_complementRange (U : LowerSet (AffineIntersectionIndex.{0} curveCover.m)) :
    (ambientXL.homOfLE ((finiteAffineSupportInclusion curveCover U_C CW).open_le U)).opensRange =
      ((affineIntersectionCoverSystem curveCover).open_ U).ι ⁻¹ᵁ U_C := by
  rw [Scheme.opensRange_homOfLE]
  ext x
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.property⟩⟩

def curveModelGenerators (k : Fin curveCover.m) :
    Fin 3 → Sec (((affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL) ⊤ :=
  openTopSectionMap sAmbientXL (affineIntersection_open_chart curveCover k).le ∘ curveLocalGenerators k

theorem curveModelGenerators_complement (k : Fin curveCover.m) :
    basicOpenSup (((affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL)
        (curveModelGenerators k) =
      (ambientXL.homOfLE ((finiteAffineSupportInclusion curveCover U_C CW).open_le (affineChartLabel curveCover k))).opensRange := by
  exact (pullback_generators_complement
    (((affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL) sAmbientXL
    ((affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover k)).ι rfl
    (fun x _ ↦ (affineIntersection_open_chart curveCover k).le x.property)
    (curveLocalGenerators k) (curveLocalGenerators_complement k)).trans
      (curveSystem_complementRange _).symm

def curveLocalClass (k : Fin curveCover.m) :
    (finiteAffineSupportInclusion curveCover U_C CW).Support sAmbientXL (affineChartLabel curveCover k) 6 :=
  (finiteAffineSupportInclusion curveCover U_C CW).generatorClass sAmbientXL (affineChartLabel curveCover k)
    (affineChartLabel_isAffine_top curveCover k) (curveModelGenerators k)
    (curveModelGenerators_complement k)

theorem appLE_of_hom_eq {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (V : Y.Opens) (U : X.Opens) (e : U ≤ f ⁻¹ᵁ V) :
    f.appLE V U e = g.appLE V U (h ▸ e) := by
  subst h
  rfl

theorem openTopSectionMap_restrict {K : Type} [CommRing K] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {O V W : X.Opens} (hOV : O ≤ V) (hVW : V ≤ W) :
    (secPullback (f := X.homOfLE hOV)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (le_preimage_top _ ⊤)).comp
        (openTopSectionMap sX hVW) = openTopSectionMap sX (hOV.trans hVW) := by
  ext a
  have h := Scheme.Hom.appLE_comp_appLE (X.homOfLE hOV) V.ι W ⊤ ⊤
    (fun x _ ↦ hVW x.property) (le_preimage_top _ ⊤)
  exact congrArg (fun g ↦ g.hom a)
    (h.trans (appLE_of_hom_eq (Scheme.homOfLE_ι X hOV) W ⊤ _))

theorem curveModelGenerators_restrict (k : Fin curveCover.m)
    {U : LowerSet (AffineIntersectionIndex.{0} curveCover.m)}
    (h : U ≤ affineChartLabel curveCover k) :
    (affineIntersectionCoverSystem curveCover).generatorsRestrict sAmbientXL h (curveModelGenerators k) =
      openTopSectionMap sAmbientXL
        ((OrderHomClass.mono (affineIntersectionCoverSystem curveCover).open_ h).trans (affineIntersection_open_chart curveCover k).le) ∘
          curveLocalGenerators k := by
  funext l
  exact congrArg (fun φ ↦ φ (curveLocalGenerators k l))
    (openTopSectionMap_restrict sAmbientXL (OrderHomClass.mono (affineIntersectionCoverSystem curveCover).open_ h)
      (affineIntersection_open_chart curveCover k).le)

theorem curveOverlap_isAffine (i k : Fin curveCover.m) :
    IsAffineOpen ((affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover i ⊓ affineChartLabel curveCover k)) := by
  rw [map_inf]
  change IsAffineOpen (finiteBasisOpen (affineIntersectionHom curveCover) (affineChartLabel curveCover i) ⊓
    finiteBasisOpen (affineIntersectionHom curveCover) (affineChartLabel curveCover k))
  rw [affineIntersection_open_chart, affineIntersection_open_chart]
  exact (curveCover.isAffine i).inf (curveCover.isAffine k)

theorem curveLocalGenerators_ideal (k : Fin curveCover.m) (hk : ¬ curveCover.open_ k ≤ U_C) :
    iC.ker.ideal ⟨curveCover.open_ k, curveCover.isAffine k⟩ =
      Ideal.span (Set.range (curveLocalGenerators k)) := by
  rw [curveLocalGenerators_eq k hk]
  exact (curveDifferentialChart k hk).ideal_eq

theorem curveOverlap_sameIdeal (i k : Fin curveCover.m)
    (hi : ¬ curveCover.open_ i ≤ U_C) (hk : ¬ curveCover.open_ k ≤ U_C) :
    Ideal.span (Set.range ((affineIntersectionCoverSystem curveCover).generatorsRestrict sAmbientXL inf_le_left (curveModelGenerators i))) =
      Ideal.span (Set.range ((affineIntersectionCoverSystem curveCover).generatorsRestrict sAmbientXL inf_le_right (curveModelGenerators k))) := by
  rw [curveModelGenerators_restrict, curveModelGenerators_restrict]
  exact (openTopSectionMap_ideal _ _ (curveOverlap_isAffine i k) (curveCover.isAffine i) _
    (curveLocalGenerators i) (curveLocalGenerators_ideal i hi)).symm.trans
      (openTopSectionMap_ideal _ _ (curveOverlap_isAffine i k) (curveCover.isAffine k) _
        (curveLocalGenerators k) (curveLocalGenerators_ideal k hk))

theorem curveOverlap_differentialBasis (i k : Fin curveCover.m)
    (hi : ¬ curveCover.open_ i ≤ U_C) :
    ∃ b : Module.Basis (Fin 3 ⊕ Fin 3)
      (Sec (((affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover i ⊓ affineChartLabel curveCover k)).ι ≫ sAmbientXL) ⊤)
      (KaehlerDifferential GenericField
        (Sec (((affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover i ⊓ affineChartLabel curveCover k)).ι ≫ sAmbientXL) ⊤)),
      ∀ l, b (Sum.inl l) = KaehlerDifferential.D GenericField _
        ((affineIntersectionCoverSystem curveCover).generatorsRestrict sAmbientXL inf_le_left (curveModelGenerators i) l) := by
  rw [curveModelGenerators_restrict, curveLocalGenerators_eq i hi]
  obtain ⟨b, hb⟩ := (curveDifferentialChart i hi).coordinates
  exact exists_differentialBasis_of_openPullback _ sAmbientXL _ rfl
    (affineChartLabel_inf_isAffine_top curveCover i k) (curveCover.isAffine i) _ b
    (curveDifferentialChart i hi).generators Sum.inl hb

theorem curveOverlap_openPurity (i k : Fin curveCover.m)
    (hi : ¬ curveCover.open_ i ≤ U_C) :
    RegularImmersionOpenPurity
      (((affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover i ⊓ affineChartLabel curveCover k)).ι ≫ sAmbientXL)
      (ambientXL.homOfLE ((finiteAffineSupportInclusion curveCover U_C CW).open_le
        (affineChartLabel curveCover i ⊓ affineChartLabel curveCover k))).opensRange 6 := by
  let hle := (OrderHomClass.mono (affineIntersectionCoverSystem curveCover).open_ (inf_le_left :
    affineChartLabel curveCover i ⊓ affineChartLabel curveCover k ≤ affineChartLabel curveCover i)).trans
      (affineIntersection_open_chart curveCover i).le
  have h := (curveDifferentialChart_openPurity _ (curveDifferentialChart i hi)).restrict
    (ambientXL.homOfLE hle) (by rw [← Category.assoc, Scheme.homOfLE_ι])
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι] at h
  exact (curveSystem_complementRange _).symm ▸ h

private theorem supportRestrict_eq_of_int_eq
    {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) {U V UV : L}
    (hUV_L : UV ≤ U) (hUV_R : UV ≤ V) {n₁ n₂ : ℤ} (hn : n₁ = n₂)
    (x : j.Support sX U n₂) (y : j.Support sX V n₂)
    (h : j.supportRestrict sX hUV_L n₂ x = j.supportRestrict sX hUV_R n₂ y) :
    j.supportRestrict sX hUV_L n₁ (hn ▸ x) = j.supportRestrict sX hUV_R n₁ (hn ▸ y) := by
  subst hn; exact h

theorem generatorClass_compat_codimensionThree
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) {U V UV : L}
    (hUV_L : UV ≤ U) (hUV_R : UV ≤ V)
    (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (hV : IsAffineOpen (⊤ : (D.open_ V).toScheme.Opens))
    (hUV : IsAffineOpen (⊤ : (D.open_ UV).toScheme.Opens))
    (hcartU : E.open_ UV = E.open_ U ⊓ D.open_ UV)
    (hcartV : E.open_ UV = E.open_ V ⊓ D.open_ UV)
    (tU : Fin 3 → Sec ((D.open_ U).ι ≫ sX) ⊤)
    (tV : Fin 3 → Sec ((D.open_ V).ι ≫ sX) ⊤)
    (htU : basicOpenSup ((D.open_ U).ι ≫ sX) tU = (X.homOfLE (j.open_le U)).opensRange)
    (htV : basicOpenSup ((D.open_ V).ι ≫ sX) tV = (X.homOfLE (j.open_le V)).opensRange)
    (hspan : Ideal.span (Set.range (D.generatorsRestrict sX hUV_L tU)) =
      Ideal.span (Set.range (D.generatorsRestrict sX hUV_R tV))) {ι : Type}
    (b : Module.Basis (Fin 3 ⊕ ι) (Sec ((D.open_ UV).ι ≫ sX) ⊤)
      (KaehlerDifferential K (Sec ((D.open_ UV).ι ≫ sX) ⊤)))
    (hb : ∀ i, b (Sum.inl i) = KaehlerDifferential.D K
      (Sec ((D.open_ UV).ι ≫ sX) ⊤) (D.generatorsRestrict sX hUV_L tU i))
    (hp : RegularImmersionOpenPurity ((D.open_ UV).ι ≫ sX)
      (X.homOfLE (j.open_le UV)).opensRange 6) :
    j.supportRestrict sX hUV_L 6 (j.generatorClass sX U hU tU htU) =
      j.supportRestrict sX hUV_R 6 (j.generatorClass sX V hV tV htV) := by
  have hn : (6 : ℤ) = 2 * ((1 + 1 : ℕ) + 1 : ℤ) := rfl
  exact supportRestrict_eq_of_int_eq j sX hUV_L hUV_R hn _ _
    (generatorClass_compat_of_sameIdeal (q := 1) j sX hUV_L hUV_R hU hV hUV hcartU hcartV
      tU tV htU htV hspan b hb hp)

private def SupportRestrictEqField {K : Type} [Field K]
    {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}
    (j : D.Inclusion E) {U V UV : L} (hUV_L : UV ≤ U) (hUV_R : UV ≤ V) (n : ℤ)
    (sX : X ⟶ Spec (CommRingCat.of K))
    (x : j.Support sX U n) (y : j.Support sX V n) : Prop :=
  j.supportRestrict sX hUV_L n x = j.supportRestrict sX hUV_R n y

private theorem supportRestrict_transfer_from_field
    {K : Type} (fK : Field K) [c₁ : CommRing K] (hc : c₁ = fK.toCommRing)
    {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}
    (j : D.Inclusion E) {U V UV : L} (hUV_L : UV ≤ U) (hUV_R : UV ≤ V) (n : ℤ)
    (sX₁ : X ⟶ Spec (CommRingCat.of K))
    (x₁ : j.Support sX₁ U n) (y₁ : j.Support sX₁ V n)
    {sX₂ : X ⟶ Spec (@CommRingCat.of K fK.toCommRing)}
    {x₂ : @AffineOpenCoverSystem.Inclusion.Support K fK.toCommRing X _ L _ D E j sX₂ U n}
    {y₂ : @AffineOpenCoverSystem.Inclusion.Support K fK.toCommRing X _ L _ D E j sX₂ V n}
    (h : @SupportRestrictEqField K fK X _ L _ D E j U V UV hUV_L hUV_R n sX₂ x₂ y₂)
    (hsX : HEq sX₁ sX₂) (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) :
    j.supportRestrict sX₁ hUV_L n x₁ = j.supportRestrict sX₁ hUV_R n y₁ := by
  subst hc; cases hsX; cases hx; cases hy; exact h

private theorem genericField_commRing_eq :
    (OreLocalization.instCommRing : CommRing GenericField) =
      (FractionRing.field ParamPoly : Field GenericField).toCommRing := rfl

theorem curveLocalClass_compatible (i k : Fin curveCover.m) :
    (finiteAffineSupportInclusion curveCover U_C CW).supportRestrict sAmbientXL inf_le_left 6 (curveLocalClass i) =
      (finiteAffineSupportInclusion curveCover U_C CW).supportRestrict sAmbientXL inf_le_right 6 (curveLocalClass k) := by
  classical
  let U := affineChartLabel curveCover i ⊓ affineChartLabel curveCover k
  by_cases hi : curveCover.open_ i ≤ U_C
  · exact @Subsingleton.elim ((finiteAffineSupportInclusion curveCover U_C CW).Support sAmbientXL U 6)
      (finiteAffineSupport_vanish_on_complement curveCover U
      ((OrderHomClass.mono (affineIntersectionCoverSystem curveCover).open_ (inf_le_left : U ≤ affineChartLabel curveCover i)).trans
        ((affineIntersection_open_chart curveCover i).le.trans hi)) 6) _ _
  by_cases hk : curveCover.open_ k ≤ U_C
  · exact @Subsingleton.elim ((finiteAffineSupportInclusion curveCover U_C CW).Support sAmbientXL U 6)
      (finiteAffineSupport_vanish_on_complement curveCover U
      ((OrderHomClass.mono (affineIntersectionCoverSystem curveCover).open_ (inf_le_right : U ≤ affineChartLabel curveCover k)).trans
        ((affineIntersection_open_chart curveCover k).le.trans hk)) 6) _ _
  obtain ⟨b, hb⟩ := curveOverlap_differentialBasis i k hi
  have hcartU : ((affineIntersectionCoverSystem curveCover).complementSystem U_C CW).open_
      (affineChartLabel curveCover i ⊓ affineChartLabel curveCover k) =
      ((affineIntersectionCoverSystem curveCover).complementSystem U_C CW).open_ (affineChartLabel curveCover i) ⊓
        (affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover i ⊓ affineChartLabel curveCover k) := by
    change U_C ⊓ (affineIntersectionCoverSystem curveCover).open_ U =
      (U_C ⊓ (affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover i)) ⊓ (affineIntersectionCoverSystem curveCover).open_ U
    rw [inf_assoc, inf_eq_right.mpr (OrderHomClass.mono (affineIntersectionCoverSystem curveCover).open_
      (inf_le_left : U ≤ affineChartLabel curveCover i))]
  have hcartV : ((affineIntersectionCoverSystem curveCover).complementSystem U_C CW).open_
      (affineChartLabel curveCover i ⊓ affineChartLabel curveCover k) =
      ((affineIntersectionCoverSystem curveCover).complementSystem U_C CW).open_ (affineChartLabel curveCover k) ⊓
        (affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover i ⊓ affineChartLabel curveCover k) := by
    change U_C ⊓ (affineIntersectionCoverSystem curveCover).open_ U =
      (U_C ⊓ (affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover k)) ⊓ (affineIntersectionCoverSystem curveCover).open_ U
    rw [inf_assoc, inf_eq_right.mpr (OrderHomClass.mono (affineIntersectionCoverSystem curveCover).open_
      (inf_le_right : U ≤ affineChartLabel curveCover k))]
  have hcompat : @SupportRestrictEqField GenericField (FractionRing.field ParamPoly)
      ambientXL _ _ _ _ _ (finiteAffineSupportInclusion curveCover U_C CW)
      (affineChartLabel curveCover i) (affineChartLabel curveCover k)
      (affineChartLabel curveCover i ⊓ affineChartLabel curveCover k)
      inf_le_left inf_le_right 6 sAmbientXL
      ((finiteAffineSupportInclusion curveCover U_C CW).generatorClass sAmbientXL
        (affineChartLabel curveCover i) (affineChartLabel_isAffine_top curveCover i)
        (curveModelGenerators i) (curveModelGenerators_complement i))
      ((finiteAffineSupportInclusion curveCover U_C CW).generatorClass sAmbientXL
        (affineChartLabel curveCover k) (affineChartLabel_isAffine_top curveCover k)
        (curveModelGenerators k) (curveModelGenerators_complement k)) :=
    generatorClass_compat_codimensionThree (K := GenericField) (X := ambientXL)
      (D := (affineIntersectionCoverSystem curveCover)) (E := (affineIntersectionCoverSystem curveCover).complementSystem U_C CW)
      (U := affineChartLabel curveCover i) (V := affineChartLabel curveCover k)
      (UV := affineChartLabel curveCover i ⊓ affineChartLabel curveCover k) (ι := Fin 3)
      (finiteAffineSupportInclusion curveCover U_C CW) sAmbientXL inf_le_left inf_le_right
      (affineChartLabel_isAffine_top curveCover i) (affineChartLabel_isAffine_top curveCover k)
      (affineChartLabel_inf_isAffine_top curveCover i k) hcartU hcartV
      (curveModelGenerators i) (curveModelGenerators k)
      (curveModelGenerators_complement i) (curveModelGenerators_complement k)
      (curveOverlap_sameIdeal i k hi hk) b hb (curveOverlap_openPurity i k hi)
  exact supportRestrict_transfer_from_field (K := GenericField)
    (FractionRing.field ParamPoly) genericField_commRing_eq
    (finiteAffineSupportInclusion curveCover U_C CW) inf_le_left inf_le_right 6
    sAmbientXL (curveLocalClass i) (curveLocalClass k)
    hcompat HEq.rfl
    (by dsimp only [curveLocalClass]; exact HEq.rfl)
    (by dsimp only [curveLocalClass]; exact HEq.rfl)

/-- The codimension-three incidence fundamental class, with its geometric support. -/
def gammaSupported : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC (Int.ofNat 6) :=
  gluedFundamentalClass (K := GenericField) (X := ambientXL) sAmbientXL curveCover U_C CW hAmbient hUC 6
    curveCover_purity curveLocalClass curveLocalClass_compatible

/-- Each affine restriction is the normalized class of the three incidence equations. -/
theorem gammaSupported_restrict (k : Fin curveCover.m) :
    finiteAffineSupportRestrict curveCover U_C CW sAmbientXL hAmbient hUC 6 k gammaSupported =
      curveLocalClass k :=
  gluedFundamentalClass_restrict (K := GenericField) (X := ambientXL)
    sAmbientXL curveCover U_C CW hAmbient hUC 6
    curveCover_purity curveLocalClass curveLocalClass_compatible k

/-- The ambient de Rham image of the incidence fundamental class. -/
def gamma : H_dR sAmbientXL hAmbient (Int.ofNat 6) :=
  H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 gammaSupported

theorem gamma_restrict_UG_eq_zero :
    H_dR_pullback (f := ambientDivisorComplement.ι) (sY := sAmbientXL) rfl
      hAmbientDivisorComplement hAmbient 6 gamma = 0 :=
  QcrGysinClass.curveSupportedClass_restrict_UG_eq_zero gammaSupported

end QcrGysinClassClosing
