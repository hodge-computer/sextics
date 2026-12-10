import Proposal.QcrHypersurfaceResidue
import Proposal.QcrSupportDivisor
import Proposal.QcrTraceForm
import HodgeComputer.Constructions.CechDeRham.KunnethPullback
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Geometry for the generic hypersurface residue bridge

The closed scheme below carries the reduced induced structure on `V(genericF)`.
The complement and the support-divisor open are actual open subschemes of the
ambient projective space and the hypersurface, respectively.

The constructions include Jacobian covers, local cotangent frames, geometric
symmetry actions, and global smooth-divisor data on the ambient space and its
support-divisor complement. The residue maps commute with open restriction;
the top Gysin map defines the hypersurface trace. Symmetry naturality and
bijectivity of the Euler comparison maps remain to be established before this
setup yields a hypersurface residue bridge.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham QcrSymbols QcrHypersurfaceResidue
open QcrGriffithsBridge
open scoped BigOperators

namespace QcrHypersurfaceBridge

attribute [local irreducible] SmoothDivisorData.residue SmoothDivisorData.gysinPushforward

/-- The projective principal open `D₊(genericF)`. -/
def complementOpen : (ProjSpace GenericField 5).Opens := projOpenH GenericField 5 genericF

/-- The projective zero locus of the generic equation. -/
def hypersurfaceClosed : Closeds (ProjSpace GenericField 5) :=
  ⟨(complementOpen : Set (ProjSpace GenericField 5))ᶜ,
    complementOpen.isOpen.isClosed_compl⟩

/-- The radical ideal sheaf of the projective zero locus. -/
def hypersurfaceIdeal : (ProjSpace GenericField 5).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal hypersurfaceClosed

/-- The reduced projective zero scheme of the generic sextic. -/
def genericX : Scheme.{0} := hypersurfaceIdeal.subscheme

/-- Closed inclusion into projective five-space. -/
def iX : genericX ⟶ (ProjSpace GenericField 5) := hypersurfaceIdeal.subschemeι

instance : IsClosedImmersion iX :=
  inferInstanceAs (IsClosedImmersion hypersurfaceIdeal.subschemeι)

/-- Structure morphism of the generic zero scheme. -/
def sX : genericX ⟶ Spec (CommRingCat.of GenericField) := iX ≫ (sProjSpace GenericField 5)

lemma iX_comp_sP5 : iX ≫ (sProjSpace GenericField 5) = sX := rfl

instance : genericX.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from iX]
  infer_instance

/-- The six coordinate affine opens restricted to the closed scheme. -/
def xCover : FinAffineCover genericX where
  m := 6
  open_ a := iX ⁻¹ᵁ projOpen GenericField 5 a
  isAffine a := (isAffineOpen_projOpen GenericField 5 a).preimage iX
  covers := by
    rw [← Scheme.Hom.preimage_iSup, iSup_projOpen_eq_top]
    rfl

lemma hX : Nonempty (FinAffineCover genericX) := ⟨xCover⟩

/-- The ambient hypersurface complement. -/
def U_X : Scheme.{0} := complementOpen.toScheme

def jU : U_X ⟶ (ProjSpace GenericField 5) := complementOpen.ι

instance : IsOpenImmersion jU := inferInstanceAs (IsOpenImmersion complementOpen.ι)

def sU : U_X ⟶ Spec (CommRingCat.of GenericField) := jU ≫ (sProjSpace GenericField 5)

lemma jU_comp_sP5 : jU ≫ (sProjSpace GenericField 5) = sU := rfl

lemma complementOpen_isAffine : IsAffineOpen complementOpen :=
  isAffineOpen_projOpenH GenericField 5 (by decide : 0 < 6) Euler.genericF_homogeneous

instance : IsAffine U_X := complementOpen_isAffine

instance : U_X.IsSeparated := inferInstance

lemma hU : Nonempty (FinAffineCover U_X) := ⟨FinAffineCover.ofAffine U_X⟩

/-- The degree-zero part of the homogeneous localization at the sextic. -/
abbrev complementRing := ProjSecAway (projZeroEquiv GenericField 5) genericF

/-- The canonical affine presentation of the projective hypersurface complement. -/
def complementSpecIso : U_X ≅ Spec (CommRingCat.of complementRing) :=
  Proj.basicOpenIsoSpec (ProjGrad GenericField 5) genericF
    Euler.genericF_homogeneous (by decide : 0 < 6)

/-- The affine presentation respects the coefficient-field algebra structures. -/
def complementSectionsEquiv : complementRing ≃ₐ[GenericField] Sec sU ⊤ :=
  (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
    Euler.genericF_homogeneous (by decide : 0 < 6)).trans
      (secTopOpenEquiv (sProjSpace GenericField 5) complementOpen).symm

/-- Comparison with ordinary algebraic de Rham cohomology of `(K[x]_F)₀`. -/
def complementDeRhamEquiv (n : ℤ) :
    (deRhamComplex GenericField complementRing).H n ≃ₗ[GenericField] H_dR sU hU n :=
  (deRhamComplexEquiv complementSectionsEquiv n).trans (H_dR_of_isAffine sU hU n)

lemma range_iX : Set.range iX = (complementOpen : Set (ProjSpace GenericField 5))ᶜ := by
  change Set.range hypersurfaceIdeal.subschemeι = _
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal hypersurfaceClosed

/-- The additional projective open supplied by the support polynomial. -/
def supportOpen : (ProjSpace GenericField 5).Opens :=
  projOpenH GenericField 5 QcrSupportDivisor.supportDivisorPoly

/-- Positive homogeneous degree of the chosen support polynomial. -/
def supportDegree : ℕ := Classical.choose QcrSupportDivisor.supportDivisorPoly_homogeneous

lemma supportDegree_pos : 0 < supportDegree :=
  (Classical.choose_spec QcrSupportDivisor.supportDivisorPoly_homogeneous).1

lemma supportDegree_homogeneous :
    QcrSupportDivisor.supportDivisorPoly.IsHomogeneous supportDegree :=
  (Classical.choose_spec QcrSupportDivisor.supportDivisorPoly_homogeneous).2

lemma supportOpen_isAffine : IsAffineOpen supportOpen := by
  obtain ⟨d, hd, hG⟩ := QcrSupportDivisor.supportDivisorPoly_homogeneous
  exact isAffineOpen_projOpenH GenericField 5 hd hG

/-- `X` with the support divisor removed. -/
def xOpen : genericX.Opens := iX ⁻¹ᵁ supportOpen

def X_open : Scheme.{0} := xOpen.toScheme

def jXOpen : X_open ⟶ genericX := xOpen.ι

instance : IsOpenImmersion jXOpen := inferInstanceAs (IsOpenImmersion xOpen.ι)

def sXOpen : X_open ⟶ Spec (CommRingCat.of GenericField) := jXOpen ≫ sX

lemma jXOpen_comp_sX : jXOpen ≫ sX = sXOpen := rfl

lemma xOpen_isAffine : IsAffineOpen xOpen := supportOpen_isAffine.preimage iX

instance : IsAffine X_open := xOpen_isAffine

instance : X_open.IsSeparated := inferInstance

lemma hXOpen : Nonempty (FinAffineCover X_open) :=
  ⟨FinAffineCover.ofAffine X_open⟩

/-- The ambient space after removing the support divisor. -/
def P5_open : Scheme.{0} := supportOpen.toScheme

def jP5Open : P5_open ⟶ ProjSpace GenericField 5 := supportOpen.ι

def sP5Open : P5_open ⟶ Spec (CommRingCat.of GenericField) :=
  jP5Open ≫ sProjSpace GenericField 5

instance : IsAffine P5_open := supportOpen_isAffine

instance : P5_open.IsSeparated := inferInstance

lemma hP5Open : Nonempty (FinAffineCover P5_open) :=
  ⟨FinAffineCover.ofAffine P5_open⟩

/-- Restriction of the closed hypersurface inclusion to `D₊(G)`. -/
def iXOpen : X_open ⟶ P5_open := iX ∣_ supportOpen

instance : IsClosedImmersion iXOpen :=
  IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance supportOpen

@[reassoc]
lemma iXOpen_jP5Open : iXOpen ≫ jP5Open = jXOpen ≫ iX :=
  morphismRestrict_ι iX supportOpen

lemma iXOpen_comp_sP5Open : iXOpen ≫ sP5Open = sXOpen := by
  change iXOpen ≫ (jP5Open ≫ sProjSpace GenericField 5) = _
  rw [← Category.assoc, iXOpen_jP5Open, Category.assoc]
  rfl

/-- The principal open `D₊(F G)`. -/
def doubleComplementOpen : (ProjSpace GenericField 5).Opens :=
  projOpenH GenericField 5 (genericF * QcrSupportDivisor.supportDivisorPoly)

lemma doubleComplementOpen_eq : doubleComplementOpen = complementOpen ⊓ supportOpen :=
  Proj.basicOpen_mul _ _ _

lemma doubleComplementOpen_isAffine : IsAffineOpen doubleComplementOpen := by
  obtain ⟨d, hd, hG⟩ := QcrSupportDivisor.supportDivisorPoly_homogeneous
  exact isAffineOpen_projOpenH GenericField 5 (by omega : 0 < 6 + d)
    (Euler.genericF_homogeneous.mul hG)

def U_open : Scheme.{0} := doubleComplementOpen.toScheme

def jUOpen : U_open ⟶ U_X :=
  (ProjSpace GenericField 5).homOfLE (doubleComplementOpen_eq.le.trans inf_le_left)

def jUOpenAmbient : U_open ⟶ P5_open :=
  (ProjSpace GenericField 5).homOfLE (doubleComplementOpen_eq.le.trans inf_le_right)

def sUOpen : U_open ⟶ Spec (CommRingCat.of GenericField) :=
  doubleComplementOpen.ι ≫ sProjSpace GenericField 5

instance : IsAffine U_open := doubleComplementOpen_isAffine

instance : U_open.IsSeparated := inferInstance

lemma hUOpen : Nonempty (FinAffineCover U_open) :=
  ⟨FinAffineCover.ofAffine U_open⟩

lemma jUOpen_comp_sU : jUOpen ≫ sU = sUOpen := by
  dsimp only [jUOpen, sU, jU, sUOpen, U_X, U_open]
  rw [← Category.assoc, Scheme.homOfLE_ι]

lemma jUOpenAmbient_comp_sP5Open : jUOpenAmbient ≫ sP5Open = sUOpen := by
  dsimp only [jUOpenAmbient, sP5Open, jP5Open, sUOpen, P5_open, U_open]
  rw [← Category.assoc, Scheme.homOfLE_ι]

/-- The degree-zero coordinate algebra of `D₊(F G)`. -/
abbrev doubleComplementRing :=
  ProjSecAway (projZeroEquiv GenericField 5)
    (genericF * QcrSupportDivisor.supportDivisorPoly)

def doubleComplementSectionsEquiv :
    doubleComplementRing ≃ₐ[GenericField] Sec sUOpen ⊤ :=
  (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
    (Euler.genericF_homogeneous.mul supportDegree_homogeneous)
    (by omega : 0 < 6 + supportDegree)).trans
      (secTopOpenEquiv (sProjSpace GenericField 5) doubleComplementOpen).symm

def doubleComplementDeRhamEquiv (n : ℤ) :
    (deRhamComplex GenericField doubleComplementRing).H n ≃ₗ[GenericField]
      H_dR sUOpen hUOpen n :=
  (deRhamComplexEquiv doubleComplementSectionsEquiv n).trans
    (H_dR_of_isAffine sUOpen hUOpen n)

/-- The homogeneous prime ideal `(genericF)`. -/
def equationIdeal : HomogeneousIdeal (ProjGrad GenericField 5) :=
  ⟨Ideal.span {genericF}, Ideal.homogeneous_span _ _ (by
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact ⟨6, Euler.genericF_homogeneous⟩)⟩

/-- The generic point of the projective hypersurface, viewed in the ambient space. -/
def hypersurfaceGenericPoint : ProjSpace GenericField 5 where
  asHomogeneousIdeal := equationIdeal
  isPrime := Ideal.isPrime_span_singleton_of_prime genericF_prime
  not_irrelevant_le := by
    intro h
    have hx := h (HomogeneousIdeal.mem_irrelevant_of_mem
      (ProjGrad GenericField 5) (by decide : 0 < 1) (mem_ProjGrad_X GenericField 5 0))
    exact Euler.genericF_not_dvd_coordinate 0 (Ideal.mem_span_singleton.mp hx)

lemma hypersurfaceGenericPoint_mem_closed :
    hypersurfaceGenericPoint ∈ hypersurfaceClosed := by
  change ¬ genericF ∉ (Ideal.span {genericF} : Ideal GenericSpatialPoly)
  exact not_not.mpr (Ideal.subset_span (Set.mem_singleton genericF))

lemma hypersurfaceGenericPoint_mem_supportOpen :
    hypersurfaceGenericPoint ∈ supportOpen :=
  fun h ↦ QcrSupportDivisor.supportDivisorPoly_not_dvd_genericF
    (Ideal.mem_span_singleton.mp h)

/-- The support divisor is a proper closed subset of the generic zero scheme. -/
theorem xOpen_nonempty : (xOpen : Set genericX).Nonempty := by
  have hp : hypersurfaceGenericPoint ∈ Set.range iX := by
    rw [range_iX]
    exact hypersurfaceGenericPoint_mem_closed
  obtain ⟨x, hx⟩ := hp
  refine ⟨x, ?_⟩
  change iX x ∈ supportOpen
  rw [hx]
  exact hypersurfaceGenericPoint_mem_supportOpen

/-- Restrict an ambient morphism that preserves the hypersurface closed set. -/
def closedRestriction (f : ProjSpace GenericField 5 ⟶ ProjSpace GenericField 5)
    (hf : f '' (hypersurfaceClosed : Set (ProjSpace GenericField 5)) ⊆ hypersurfaceClosed) :
    genericX ⟶ genericX :=
  Scheme.IdealSheafData.subschemeMap hypersurfaceIdeal hypersurfaceIdeal f (by
    rw [hypersurfaceIdeal, Scheme.IdealSheafData.map_vanishingIdeal]
    exact Scheme.IdealSheafData.vanishingIdeal_antimono (Closeds.closure_le.mpr hf))

@[reassoc]
lemma closedRestriction_iX (f : ProjSpace GenericField 5 ⟶ ProjSpace GenericField 5)
    (hf : f '' (hypersurfaceClosed : Set (ProjSpace GenericField 5)) ⊆ hypersurfaceClosed) :
    closedRestriction f hf ≫ iX = iX ≫ f :=
  Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _

lemma closedRestriction_id
    (hf : (𝟙 (ProjSpace GenericField 5)) ''
      (hypersurfaceClosed : Set (ProjSpace GenericField 5)) ⊆ hypersurfaceClosed) :
    closedRestriction (𝟙 _) hf = 𝟙 genericX := by
  apply (cancel_mono iX).mp
  simp only [closedRestriction_iX, Category.id_comp, Category.comp_id]

lemma closedRestriction_comp (f g : ProjSpace GenericField 5 ⟶ ProjSpace GenericField 5)
    (hf : f '' (hypersurfaceClosed : Set (ProjSpace GenericField 5)) ⊆ hypersurfaceClosed)
    (hg : g '' (hypersurfaceClosed : Set (ProjSpace GenericField 5)) ⊆ hypersurfaceClosed)
    (hfg : (f ≫ g) ''
      (hypersurfaceClosed : Set (ProjSpace GenericField 5)) ⊆ hypersurfaceClosed) :
    closedRestriction (f ≫ g) hfg = closedRestriction f hf ≫ closedRestriction g hg := by
  apply (cancel_mono iX).mp
  simp only [closedRestriction_iX, Category.assoc, closedRestriction_iX_assoc]

lemma closedRestriction_comp_sX (f : ProjSpace GenericField 5 ⟶ ProjSpace GenericField 5)
    (hf : f '' (hypersurfaceClosed : Set (ProjSpace GenericField 5)) ⊆ hypersurfaceClosed)
    (hs : f ≫ sProjSpace GenericField 5 = sProjSpace GenericField 5) :
    closedRestriction f hf ≫ sX = sX := by
  change closedRestriction f hf ≫ (iX ≫ sProjSpace GenericField 5) = _
  rw [← Category.assoc, closedRestriction_iX, Category.assoc, hs]
  rfl

/-! ## Degree-zero homogeneous functions and the Euler derivation -/

/-- Inclusion of the homogeneous degree-zero localization in the localized cone. -/
def awayValAlg (T : GenericSpatialPoly) :
    ProjSecAway (projZeroEquiv GenericField 5) T →ₐ[GenericField] Localization.Away T where
  toRingHom := ProjSecAway.valHom (projZeroEquiv GenericField 5) T
  commutes' c := Localization.mk_one_eq_algebraMap (MvPolynomial.C c)

lemma awayEuler_polynomial_eq (T P : GenericSpatialPoly) :
    Euler.awayEuler T (algebraMap GenericSpatialPoly (Localization.Away T) P) =
      algebraMap GenericSpatialPoly (Localization.Away T)
        (∑ i : Fin 6, MvPolynomial.X i * MvPolynomial.pderiv i P) := by
  simp [Euler.awayEuler, Algebra.smul_def, map_sum, map_mul]

lemma awayEuler_polynomial (T : GenericSpatialPoly) {P : GenericSpatialPoly} {n : ℕ}
    (hP : P.IsHomogeneous n) :
    Euler.awayEuler T (algebraMap GenericSpatialPoly (Localization.Away T) P) =
      (n : Localization.Away T) * algebraMap GenericSpatialPoly (Localization.Away T) P := by
  rw [awayEuler_polynomial_eq, Euler.polynomial_euler hP, map_nsmul, nsmul_eq_mul]

/-- Homogeneous fractions of degree zero are annihilated by the Euler derivation. -/
lemma awayEuler_awayValAlg (T : GenericSpatialPoly) {d : ℕ} (hT : T.IsHomogeneous d)
    (x : ProjSecAway (projZeroEquiv GenericField 5) T) :
    Euler.awayEuler T (awayValAlg T x) = 0 := by
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (ProjGrad GenericField 5) hT x
  let z : Localization.Away T :=
    (HomogeneousLocalization.Away.mk (ProjGrad GenericField 5) hT n a ha).val
  have hz : z * algebraMap GenericSpatialPoly (Localization.Away T) (T ^ n) =
      algebraMap GenericSpatialPoly (Localization.Away T) a := by
    change Localization.mk a ⟨T ^ n, _⟩ * _ = _
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  have hd := congrArg (Euler.awayEuler T) hz
  rw [Derivation.leibniz, awayEuler_polynomial T (hT.pow n),
    awayEuler_polynomial T ha] at hd
  have hu : IsUnit (algebraMap GenericSpatialPoly (Localization.Away T) (T ^ n)) :=
    IsLocalization.map_units _ ⟨T ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers _) n⟩
  simp only [smul_eq_mul, Nat.mul_comm d n] at hd
  have hp : z * ((n * d : ℕ) *
      algebraMap GenericSpatialPoly (Localization.Away T) (T ^ n)) =
      (n * d : ℕ) * algebraMap GenericSpatialPoly (Localization.Away T) a := by
    rw [mul_left_comm, hz]
  rw [hp] at hd
  change Euler.awayEuler T z = 0
  apply hu.mul_left_inj.mp
  simpa only [mul_comm, zero_mul] using (add_eq_left.mp hd)

/-- Euler-invariant localized functions have degree-zero homogeneous representatives. -/
lemma exists_awayValAlg_of_euler_zero (T : GenericSpatialPoly) (hTne : T ≠ 0)
    {d : ℕ} (hT : T.IsHomogeneous d) (x : Localization.Away T)
    (hx : Euler.awayEuler T x = 0) :
    ∃ y : ProjSecAway (projZeroEquiv GenericField 5) T, awayValAlg T y = x := by
  obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers T) x
  obtain ⟨n, hn⟩ := t.property
  have hxt : x * algebraMap GenericSpatialPoly (Localization.Away T) (T ^ n) =
      algebraMap GenericSpatialPoly (Localization.Away T) a := by
    simpa only [← hn] using ht
  have hd := congrArg (Euler.awayEuler T) hxt
  rw [Derivation.leibniz, hx, smul_zero, add_zero,
    awayEuler_polynomial T (hT.pow n), awayEuler_polynomial_eq] at hd
  have he : (∑ i : Fin 6, MvPolynomial.X i * MvPolynomial.pderiv i a) =
      (n * d) • a := by
    apply IsLocalization.injective (M := Submonoid.powers T) (Localization.Away T)
      (by
        rintro _ ⟨k, rfl⟩
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hTne))
    rw [map_nsmul, nsmul_eq_mul]
    simp only [smul_eq_mul, Nat.mul_comm d n] at hd
    rw [mul_left_comm, hxt] at hd
    exact hd.symm
  have ha : a.IsHomogeneous (n • d) := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using
      Symmetry.polynomial_isHomogeneous_of_euler a (n * d) he
  refine ⟨HomogeneousLocalization.Away.mk (ProjGrad GenericField 5) hT n a ha, ?_⟩
  have hu : IsUnit (algebraMap GenericSpatialPoly (Localization.Away T) (T ^ n)) :=
    IsLocalization.map_units _ ⟨T ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers _) n⟩
  apply hu.mul_right_inj.mp
  have hy : awayValAlg T
      (HomogeneousLocalization.Away.mk (ProjGrad GenericField 5) hT n a ha) *
      algebraMap GenericSpatialPoly (Localization.Away T) (T ^ n) =
      algebraMap GenericSpatialPoly (Localization.Away T) a := by
    change Localization.mk a ⟨T ^ n, _⟩ * _ = _
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  simpa only [mul_comm] using hy.trans hxt.symm

/-- The degree-zero homogeneous coordinate ring is the kernel of the cone Euler field. -/
def complementEulerZeroMap : complementRing →ₐ[GenericField] Euler.degreeZeroRing :=
  (awayValAlg genericF).codRestrict Euler.degreeZeroRing (fun x ↦ by
    change Euler.eulerDerivation (awayValAlg genericF x) = 0
    rw [← Euler.awayEuler_genericF]
    exact awayEuler_awayValAlg genericF Euler.genericF_homogeneous x)

def complementEulerZeroEquiv : complementRing ≃ₐ[GenericField] Euler.degreeZeroRing :=
  AlgEquiv.ofBijective complementEulerZeroMap ⟨fun _ _ h ↦
    HomogeneousLocalization.val_injective _ (congrArg Subtype.val h), by
      intro x
      obtain ⟨y, hy⟩ := exists_awayValAlg_of_euler_zero genericF genericF_ne_zero
        Euler.genericF_homogeneous x.val (by
          rw [Euler.awayEuler_genericF]
          exact x.property)
      exact ⟨y, Subtype.ext hy⟩⟩

/-! ## The affine-to-Euler cochain map -/

section ZeroVectorField

variable (A : Type) [CommRing A] [Algebra GenericField A]

lemma interiorContraction_zero (ω : DeRhamAlg GenericField A) :
    Euler.interiorContraction (0 : KaehlerDifferential GenericField A →ₗ[A] A) ω = 0 := by
  induction ω using ExteriorAlgebra.induction with
  | algebraMap a => exact Euler.interiorContraction_algebraMap _ a
  | ι ω => rw [Euler.interiorContraction_ι, LinearMap.zero_apply, map_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y hx hy => rw [Euler.interiorContraction_mul, hx, hy, zero_mul, mul_zero, add_zero]

lemma lieDeriv_zero (ω : DeRhamAlg GenericField A) :
    Euler.lieDeriv (0 : KaehlerDifferential GenericField A →ₗ[A] A) ω = 0 := by
  rw [Euler.lieDeriv_apply, interiorContraction_zero, interiorContraction_zero,
    map_zero, add_zero]

def zeroBasicFormsEquiv (p : ℕ) :
    deRhamModule GenericField A p ≃ₗ[GenericField]
      Euler.basicForms (0 : KaehlerDifferential GenericField A →ₗ[A] A) p where
  toFun ω := ⟨ω, interiorContraction_zero A ω.val, lieDeriv_zero A ω.val⟩
  invFun ω := ω.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zeroBasicChain : KChainMap (deRhamComplex GenericField A)
    (Euler.basicComplex (0 : KaehlerDifferential GenericField A →ₗ[A] A)) where
  f n := match n with
    | Int.ofNat p => (zeroBasicFormsEquiv A p).toLinearMap
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat _ => LinearMap.ext fun _ ↦ Subtype.ext rfl
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
        change 0 = (zeroBasicFormsEquiv A 0).toLinearMap 0
        rw [map_zero]
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

end ZeroVectorField

lemma awayEulerCoord_awayValAlg (T : GenericSpatialPoly) {d : ℕ}
    (hT : T.IsHomogeneous d)
    (ω : KaehlerDifferential GenericField (ProjSecAway (projZeroEquiv GenericField 5) T)) :
    Euler.awayEulerCoord T (kaehlerMap (awayValAlg T) ω) = 0 := by
  have hω : ω ∈ Submodule.span (ProjSecAway (projZeroEquiv GenericField 5) T)
      (Set.range (KaehlerDifferential.D GenericField _)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hω using Submodule.span_induction with
  | mem ω hω =>
      obtain ⟨a, rfl⟩ := hω
      rw [kaehlerMap_D, Euler.awayEulerCoord, Derivation.liftKaehlerDifferential_comp_D]
      exact awayEuler_awayValAlg T hT a
  | zero => rw [map_zero, map_zero]
  | add ω η _ _ hω hη => rw [map_add, map_add, hω, hη, add_zero]
  | smul a ω _ hω => rw [kaehlerMap_smul, map_smul, hω, smul_zero]

/-- Canonical cochain map from the affine homogeneous chart to the basic cone complex. -/
def awayAffineToEulerChain (T : GenericSpatialPoly) {d : ℕ} (hT : T.IsHomogeneous d) :
    KChainMap (deRhamComplex GenericField (ProjSecAway (projZeroEquiv GenericField 5) T))
      (Euler.basicComplex (Euler.awayEulerCoord T)) :=
  (Euler.basicComplexMap (awayValAlg T) 0 (Euler.awayEulerCoord T) (fun ω ↦ by
    simpa only [LinearMap.zero_apply, map_zero] using awayEulerCoord_awayValAlg T hT ω)).comp
      (zeroBasicChain _)

def complementAffineToEulerChain :
    KChainMap (deRhamComplex GenericField complementRing) Euler.eulerComplex := by
  rw [Euler.eulerComplex, ← Euler.awayEulerCoord_genericF]
  exact awayAffineToEulerChain genericF Euler.genericF_homogeneous

def doubleComplementAffineToEulerChain :
    KChainMap (deRhamComplex GenericField doubleComplementRing)
      (eulerComplexAway QcrSupportDivisor.supportDivisorPoly) :=
  awayAffineToEulerChain _ (Euler.genericF_homogeneous.mul supportDegree_homogeneous)

def complementToEuler (n : ℤ) : H_dR sU hU n →ₗ[GenericField] Euler.eulerComplex.H n :=
  (complementAffineToEulerChain.mapH n).comp (complementDeRhamEquiv n).symm.toLinearMap

def doubleComplementToEuler (n : ℤ) :
    H_dR sUOpen hUOpen n →ₗ[GenericField]
      (eulerComplexAway QcrSupportDivisor.supportDivisorPoly).H n :=
  (doubleComplementAffineToEulerChain.mapH n).comp
    (doubleComplementDeRhamEquiv n).symm.toLinearMap

/-- Restriction of homogeneous affine coordinate functions from `D₊(F)` to `D₊(F G)`. -/
def complementRestrictionAlg : complementRing →ₐ[GenericField] doubleComplementRing :=
  projAwayMapAlg (projZeroEquiv GenericField 5) supportDegree_homogeneous rfl

lemma awayValAlg_complementRestriction (x : complementRing) :
    awayValAlg (genericF * QcrSupportDivisor.supportDivisorPoly)
      (complementRestrictionAlg x) =
        Euler.resAwayAlg QcrSupportDivisor.supportDivisorPoly (awayValAlg genericF x) := by
  exact HomogeneousLocalization.val_awayMap (ProjGrad GenericField 5)
    supportDegree_homogeneous rfl x

lemma awayValAlg_complementRestriction_comp :
    (awayValAlg (genericF * QcrSupportDivisor.supportDivisorPoly)).comp
        complementRestrictionAlg =
      (Euler.resAwayAlg QcrSupportDivisor.supportDivisorPoly).comp (awayValAlg genericF) :=
  AlgHom.ext awayValAlg_complementRestriction

/-- The affine-to-Euler comparison commutes with localization at the support polynomial. -/
lemma affineToEulerChain_restriction :
    doubleComplementAffineToEulerChain.comp
        (QcrHypersurfaceResidue.deRhamComplexMap complementRestrictionAlg) =
      (Euler.resAwayChain QcrSupportDivisor.supportDivisorPoly).comp
        complementAffineToEulerChain := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat p =>
    apply LinearMap.ext
    intro ω
    change deRhamModule GenericField complementRing p at ω
    apply Subtype.ext
    change deRhamMap (awayValAlg (genericF * QcrSupportDivisor.supportDivisorPoly)) p
        (deRhamMap complementRestrictionAlg p ω) =
      deRhamMap (Euler.resAwayAlg QcrSupportDivisor.supportDivisorPoly) p
        (deRhamMap (awayValAlg genericF) p ω)
    rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply,
      awayValAlg_complementRestriction_comp]
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl

/-! ## Local cotangent frames for a smooth principal divisor -/

/-- A vector with a unit zeroth coordinate can be taken as the zeroth basis vector. -/
lemma exists_basis_zero_eq_of_isUnit_repr {A V : Type} [CommRing A]
    [AddCommGroup V] [Module A V] {n : ℕ} (b : Module.Basis (Fin (n + 1)) A V)
    (v : V) (hv : IsUnit (b.repr v 0)) :
    ∃ b' : Module.Basis (Fin (n + 1)) A V, b' 0 = v := by
  have hc : 1 + b.coord 0 (v - b 0) = b.repr v 0 := by
    simp [Module.Basis.coord_apply, sub_eq_add_neg, add_comm]
  have hu : IsUnit (1 + b.coord 0 (v - b 0)) := hc.symm ▸ hv
  refine ⟨b.map (LinearEquiv.dilatransvection hu), ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.dilatransvection.apply]
  simp [Module.Basis.coord_apply, sub_eq_add_neg, add_left_comm]

/-- Jacobian-chart criterion for the local smooth-divisor interface. -/
lemma isSmoothPrincipal_of_unit_differential_coordinate {A : Type} [CommRing A]
    [Algebra GenericField A] (t : A) (ht : IsSMulRegular A t) {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) A (KaehlerDifferential GenericField A))
    (hu : IsUnit (b.repr (KaehlerDifferential.D GenericField A t) 0)) :
    IsSmoothPrincipal GenericField t :=
  ⟨Or.inr ⟨ht, n,
    exists_basis_zero_eq_of_isUnit_repr b (KaehlerDifferential.D GenericField A t) hu⟩⟩

/-- Cotangent basis on a principal localization of affine five-space. -/
def polynomialAwayBasis (T : MvPolynomial (Fin 5) GenericField) :
    Module.Basis (Fin 5) (Localization.Away T)
      (KaehlerDifferential GenericField (Localization.Away T)) := by
  have : Algebra.FormallyEtale (MvPolynomial (Fin 5) GenericField) (Localization.Away T) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.Away T) (Submonoid.powers T)
  exact ((KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5)).baseChange
    (Localization.Away T)).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField
        (MvPolynomial (Fin 5) GenericField) (Localization.Away T))

lemma polynomialAwayBasis_repr_D (T P : MvPolynomial (Fin 5) GenericField) (i : Fin 5) :
    (polynomialAwayBasis T).repr
        (KaehlerDifferential.D GenericField (Localization.Away T)
          (algebraMap (MvPolynomial (Fin 5) GenericField) (Localization.Away T) P)) i =
      algebraMap (MvPolynomial (Fin 5) GenericField) (Localization.Away T)
        (MvPolynomial.pderiv i P) := by
  have : Algebra.FormallyEtale (MvPolynomial (Fin 5) GenericField) (Localization.Away T) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.Away T) (Submonoid.powers T)
  change ((KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5)).baseChange
    (Localization.Away T)).repr
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField
        (MvPolynomial (Fin 5) GenericField) (Localization.Away T)).symm _) i = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Module.Basis.baseChange_repr_tmul, KaehlerDifferential.mvPolynomialBasis_repr_apply,
    Algebra.smul_def, mul_one]

/-- A nonzero affine hypersurface equation is smooth principal after inverting a partial. -/
lemma polynomialJacobianChart_smooth (P : MvPolynomial (Fin 5) GenericField) (hP : P ≠ 0)
    (j : Fin 5) : IsSmoothPrincipal GenericField
      (algebraMap (MvPolynomial (Fin 5) GenericField)
        (Localization.Away (MvPolynomial.pderiv j P)) P) := by
  let T := MvPolynomial.pderiv j P
  have hreg : IsSMulRegular (Localization.Away T)
      (algebraMap (MvPolynomial (Fin 5) GenericField) (Localization.Away T) P) :=
    IsSMulRegular.of_isLocalization (Localization.Away T) (Submonoid.powers T)
      (IsRegular.isSMulRegular (isRegular_iff_ne_zero.mpr hP))
  apply isSmoothPrincipal_of_unit_differential_coordinate _ hreg
    ((polynomialAwayBasis T).reindex (Equiv.swap j 0))
  simpa only [Module.Basis.repr_reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right,
    polynomialAwayBasis_repr_D] using
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away T) T)

/-! ## The ambient Jacobian cover -/

/-- The existing Macaulay determinant witness proves smoothness of the generic equation. -/
lemma genericSmoothWitness : QcrEtaleCharts.SmoothWitness genericF :=
  QcrEtaleCharts.smoothWitness_of_isUnit_smoothFactor genericF Euler.genericF_homogeneous
    QcrTraceForm.smoothFactor_genericF_isUnit

/-- Ambient Jacobian open where a coordinate and a different partial are both invertible. -/
def jacobianOpen (ia : QcrEtaleCharts.ChartIdx) : (ProjSpace GenericField 5).Opens :=
  projOpenH GenericField 5
    (MvPolynomial.X ia.val.2 * MvPolynomial.pderiv ia.val.1 genericF)

lemma jacobianOpen_isAffine (ia : QcrEtaleCharts.ChartIdx) : IsAffineOpen (jacobianOpen ia) :=
  isAffineOpen_projOpenH GenericField 5 (by decide : 0 < 1 + (6 - 1))
    ((mem_ProjGrad_X GenericField 5 ia.val.2).mul
      (Euler.genericF_homogeneous.pderiv (i := ia.val.1)))

def jacobianAmbientOpens :
    Fin (Fintype.card QcrEtaleCharts.ChartIdx + 1) → (ProjSpace GenericField 5).Opens :=
  Fin.cases complementOpen
    (fun k ↦ jacobianOpen ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k))

lemma exists_jacobianOpen_of_mem_closed (p : ProjSpace GenericField 5)
    (hp : p ∈ hypersurfaceClosed) : ∃ ia : QcrEtaleCharts.ChartIdx, p ∈ jacobianOpen ia := by
  have : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
  have hF : genericF ∈ p.asHomogeneousIdeal := not_not.mp hp
  have hcoord : ∃ k : Fin 6, MvPolynomial.X k ∉ p.asHomogeneousIdeal.toIdeal := by
    have hp : p ∈ ⨆ k : Fin 6, projOpen GenericField 5 k := by
      rw [iSup_projOpen_eq_top]
      trivial
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hp
    exact ⟨k, hk⟩
  exact QcrEtaleCharts.exists_chart_of_prime genericF Euler.genericF_homogeneous
    genericSmoothWitness p.asHomogeneousIdeal.toIdeal hF hcoord

/-- The complement open and the thirty Jacobian opens cover the whole ambient space. -/
def jacobianAmbientCover : FinAffineCover (ProjSpace GenericField 5) where
  m := Fintype.card QcrEtaleCharts.ChartIdx + 1
  open_ := jacobianAmbientOpens
  isAffine k := Fin.cases complementOpen_isAffine
    (fun k ↦ jacobianOpen_isAffine ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k)) k
  covers := by
    apply le_antisymm le_top
    intro p _
    by_cases hF : genericF ∈ p.asHomogeneousIdeal
    · obtain ⟨ia, hia⟩ := exists_jacobianOpen_of_mem_closed p (not_not.mpr hF)
      apply (le_iSup jacobianAmbientOpens
        ((Fintype.equivFin QcrEtaleCharts.ChartIdx) ia).succ)
      simpa only [jacobianAmbientOpens, Fin.cases_succ, Equiv.symm_apply_apply] using hia
    · exact (le_iSup jacobianAmbientOpens 0) hF

/-- The thirty affine Jacobian opens on the actual closed hypersurface scheme. -/
def xJacobianCover : FinAffineCover genericX where
  m := Fintype.card QcrEtaleCharts.ChartIdx
  open_ k := iX ⁻¹ᵁ jacobianOpen ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k)
  isAffine k := (jacobianOpen_isAffine
    ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k)).preimage iX
  covers := by
    apply le_antisymm le_top
    intro x _
    have hx : iX x ∈ Set.range iX := ⟨x, rfl⟩
    rw [range_iX] at hx
    obtain ⟨ia, hia⟩ := exists_jacobianOpen_of_mem_closed (iX x) hx
    apply Opens.mem_iSup.mpr
    refine ⟨(Fintype.equivFin QcrEtaleCharts.ChartIdx) ia, ?_⟩
    simpa only [Scheme.Hom.mem_preimage, Equiv.symm_apply_apply] using hia

lemma xJacobianCover_card : xJacobianCover.m = 30 := QcrEtaleCharts.card_chartIdx

/-! ## The thirty-three numerator classes on the complement -/

/-- The degree-six part of the existing 168-dimensional frame, with its original normalization. -/
def alphaFrameEuler (a : Fin 33) : Euler.eulerComplex.H 5 :=
  griffithsFrame (Pi.single (Sum.inl a : QcrMonomials.Label) 1)

lemma alphaFrameEuler_mem_chi (a : Fin 33) : alphaFrameEuler a ∈ eulerH5Chi := by
  rw [← range_griffithsFrame_eq_eulerH5Chi]
  exact ⟨Pi.single (Sum.inl a : QcrMonomials.Label) 1, rfl⟩

lemma alphaFrameEuler_character (a : Fin 33) (g : Symmetry.H) :
    Symmetry.eulerH5Action g (alphaFrameEuler a) =
      (Symmetry.chi g : GenericField) • alphaFrameEuler a := by
  have h := (mem_eulerH5Chi_iff (alphaFrameEuler a)).mp (alphaFrameEuler_mem_chi a) g
  exact (Symmetry.eulerH5_smul g (alphaFrameEuler a)).symm.trans h

lemma alphaFrameEuler_eq_symbol (a : Fin 33) :
    alphaFrameEuler a = griffithsSymbolMap (basisSymbol genericF (Sum.inl a)) := by
  unfold alphaFrameEuler griffithsFrame
  rw [LinearMap.comp_apply]
  congr 1
  simp [vectorRealize, Pi.single_apply]

lemma alphaFrameNumerator_homogeneous (a : Fin 33) :
    (QcrMonomials.orbitPoly GenericField (QcrMonomials.B6 a)).IsHomogeneous 6 :=
  QcrEtaleCharts.orbitPoly_homogeneous _ 6 (QcrMonomials.B6_deg a)

lemma alphaFrameEuler_eq_poleClass (a : Fin 33) :
    alphaFrameEuler a = Euler.poleClass 1
      (QcrMonomials.orbitPoly GenericField (QcrMonomials.B6 a))
      (alphaFrameNumerator_homogeneous a) := by
  rw [alphaFrameEuler_eq_symbol]
  exact Euler.griffithsSymbolMap_symbol_homogeneous 1 _ (alphaFrameNumerator_homogeneous a)

/-! ## Canonical connecting maps in the support exact sequence -/

attribute [local irreducible] H_dR H_dR_support

section SupportSequence

lemma fib_exact_at_B_six {A B : KComplex GenericField} (f : KChainMap A B) (b : B.H 5) :
    KComplex.fibConnecting f 6 b = 0 ↔ ∃ a : A.H 5, f.mapH 5 a = b :=
  KComplex.fib_exact_at_B f 6 b

lemma fib_exact_at_fib_six {A B : KComplex GenericField} (f : KChainMap A B)
    (z : (KComplex.fib f).H 6) :
    (KComplex.fibProj f).mapH 6 z = 0 ↔
      ∃ b : B.H 5, KComplex.fibConnecting f 6 b = z :=
  KComplex.fib_exact_at_fib f 6 z

variable {M U : Scheme.{0}} [M.IsSeparated] [U.IsSeparated]
    {sM : M ⟶ Spec (CommRingCat.of GenericField)}
    {sV : U ⟶ Spec (CommRingCat.of GenericField)} {j : U ⟶ M}

/-- Connecting map `H⁵(U) → H⁶_{M ∖ U}(M)`, before applying divisor purity. -/
def supportConnectingFive (hj : j ≫ sM = sV)
    (hM : Nonempty (FinAffineCover M)) (hV : Nonempty (FinAffineCover U)) :
    H_dR sV hV 5 →ₗ[GenericField] H_dR_support hj hM hV 6 where
  toFun x := by
    unfold H_dR_support
    let V := Classical.choice hM
    let hex := FinAffineCover.exists_refining_preimage hV j V
    let f := pullbackChainMap hj hex.choose V hex.choose_spec.choose hex.choose_spec.choose_spec
    exact (KComplex.fibConnecting f 6) ((H_dR_equiv sV hV hex.choose 5).symm x)
  map_add' x y := by
    unfold H_dR_support
    dsimp only [id_eq]
    exact map_add ((KComplex.fibConnecting _ 6).comp
      (H_dR_equiv sV hV _ 5).symm.toLinearMap) x y
  map_smul' k x := by
    unfold H_dR_support
    dsimp only [id_eq]
    exact map_smul ((KComplex.fibConnecting _ 6).comp
      (H_dR_equiv sV hV _ 5).symm.toLinearMap) k x

attribute [irreducible] supportConnectingFive

end SupportSequence

/-! ## The character projector on arbitrary cohomology representations -/

section CharacterProjector

variable {V : Type} [AddCommGroup V] [Module GenericField V]

lemma characterAverage_character (ρ : Symmetry.H →* Module.End GenericField V)
    (x : V) (g : Symmetry.H) :
    ρ g (Symmetry.characterAverage ρ x) =
      (Symmetry.chi g : GenericField) • Symmetry.characterAverage ρ x := by
  have h := LinearMap.congr_fun (Symmetry.twistedRepresentation_average ρ g) x
  change (Symmetry.chi g : GenericField) • (ρ g (Symmetry.characterAverage ρ x)) =
    Symmetry.characterAverage ρ x at h
  have h' := congrArg (fun y ↦ (Symmetry.chi g : GenericField) • y) h
  simpa only [smul_smul, Symmetry.chi_mul_self, one_smul] using h'

lemma characterAverage_eq_self_of_character (ρ : Symmetry.H →* Module.End GenericField V)
    (x : V) (hx : ∀ g : Symmetry.H, ρ g x = (Symmetry.chi g : GenericField) • x) :
    Symmetry.characterAverage ρ x = x := by
  rw [Symmetry.characterAverage, LinearMap.smul_apply, LinearMap.sum_apply]
  change (1 / 64 : GenericField) •
    ∑ g : Symmetry.H, (Symmetry.chi g : GenericField) • ρ g x = x
  simp_rw [hx, smul_smul, Symmetry.chi_mul_self, one_smul]
  rw [Finset.sum_const, Finset.card_univ, Symmetry.card_H,
    ← Nat.cast_smul_eq_nsmul GenericField, smul_smul]
  norm_num

lemma mem_characterAverage_range_iff (ρ : Symmetry.H →* Module.End GenericField V) (x : V) :
    x ∈ LinearMap.range (Symmetry.characterAverage ρ) ↔
      ∀ g : Symmetry.H, ρ g x = (Symmetry.chi g : GenericField) • x := by
  constructor
  · rintro ⟨y, rfl⟩ g
    exact characterAverage_character ρ y g
  · intro hx
    exact ⟨x, characterAverage_eq_self_of_character ρ x hx⟩

lemma characterAverage_natural {W : Type} [AddCommGroup W] [Module GenericField W]
    (ρ : Symmetry.H →* Module.End GenericField V)
    (σ : Symmetry.H →* Module.End GenericField W) (f : V →ₗ[GenericField] W)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) (x : V) :
    f (Symmetry.characterAverage ρ x) = Symmetry.characterAverage σ (f x) := by
  rw [Symmetry.characterAverage, Symmetry.characterAverage, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  change f ((Symmetry.chi g : GenericField) • ρ g x) =
    (Symmetry.chi g : GenericField) • σ g (f x)
  rw [map_smul, hf]

end CharacterProjector

/-! ## Restriction of the ambient symmetry action -/

/-- Identify the two upstream presentations of the paired-exchange group. -/
def supportSymmetry (g : Symmetry.H) : QcrSupportDivisor.H := ⟨g.swaps, g.signs⟩

lemma polynomialAction_eq_supportAction (g : Symmetry.H) :
    Symmetry.polynomialAction g = QcrSupportDivisor.actH (supportSymmetry g) := rfl

lemma H_projAction_preimage_basicOpen (g : Symmetry.H) (T : GenericSpatialPoly) :
    H_projAction g ⁻¹ᵁ projOpenH GenericField 5 T =
      projOpenH GenericField 5 (Symmetry.polynomialAction g T) := by
  change Proj.map (signedPermGraded GenericField 5 (H_coordPerm g) (H_coordSign g)) _
    ⁻¹ᵁ Proj.basicOpen _ T = _
  rw [Proj.map_preimage_basicOpen]
  change projOpenH GenericField 5
    ((signedPermPoly GenericField 5 (H_coordPerm g) (H_coordSign g)).toAlgHom T) = _
  rw [signedPermPoly_eq_polynomialAction]

lemma H_projAction_preimage_complement (g : Symmetry.H) :
    H_projAction g ⁻¹ᵁ complementOpen = complementOpen := by
  change H_projAction g ⁻¹ᵁ projOpenH GenericField 5 genericF = _
  rw [H_projAction_preimage_basicOpen, Symmetry.polynomialAction_genericF]
  rfl

lemma H_projAction_preimage_support (g : Symmetry.H) :
    H_projAction g ⁻¹ᵁ supportOpen = supportOpen := by
  change H_projAction g ⁻¹ᵁ
    projOpenH GenericField 5 QcrSupportDivisor.supportDivisorPoly = _
  rw [H_projAction_preimage_basicOpen, polynomialAction_eq_supportAction,
    QcrSupportDivisor.supportDivisorPoly_H_invariant]
  rfl

lemma H_projAction_preserves_hypersurface (g : Symmetry.H) :
    H_projAction g '' (hypersurfaceClosed : Set P5_K) ⊆ hypersurfaceClosed := by
  rintro _ ⟨p, hp, rfl⟩
  change p ∉ H_projAction g ⁻¹ᵁ complementOpen
  rw [H_projAction_preimage_complement]
  exact hp

/-- The actual action on the closed hypersurface scheme. -/
def H_X_Action (g : Symmetry.H) : genericX ⟶ genericX :=
  closedRestriction (H_projAction g) (H_projAction_preserves_hypersurface g)

@[reassoc]
lemma H_X_Action_iX (g : Symmetry.H) : H_X_Action g ≫ iX = iX ≫ H_projAction g :=
  closedRestriction_iX _ _

lemma H_X_Action_one : H_X_Action 1 = 𝟙 genericX := by
  apply (cancel_mono iX).mp
  rw [H_X_Action_iX, H_projAction_one, Category.comp_id, Category.id_comp]

lemma H_X_Action_mul (g h : Symmetry.H) :
    H_X_Action (g * h) = H_X_Action g ≫ H_X_Action h := by
  apply (cancel_mono iX).mp
  rw [H_X_Action_iX, H_projAction_mul, Category.assoc, H_X_Action_iX,
    H_X_Action_iX_assoc]

lemma H_X_Action_comp_sX (g : Symmetry.H) : H_X_Action g ≫ sX = sX :=
  closedRestriction_comp_sX _ _ (H_projAction_comp_sP5 g)

/-- Cohomology representation associated to an action by morphisms over the base field. -/
def cohomologyRepresentation {Z : Scheme.{0}} [Z.IsSeparated]
    (sZ : Z ⟶ Spec (CommRingCat.of GenericField)) (hZ : Nonempty (FinAffineCover Z))
    (act : Symmetry.H → (Z ⟶ Z)) (h₁ : act 1 = 𝟙 Z)
    (h₂ : ∀ g h, act (g * h) = act g ≫ act h) (hs : ∀ g, act g ≫ sZ = sZ)
    (n : ℤ) : Symmetry.H →* Module.End GenericField (H_dR sZ hZ n) where
  toFun g := H_dR_pullback (hs g) hZ hZ n
  map_one' := by
    have aux : ∀ (f : Z ⟶ Z) (hf : f = 𝟙 Z) (hsf : f ≫ sZ = sZ),
        H_dR_pullback hsf hZ hZ n = LinearMap.id := by
      intro f hf hsf
      subst hf
      exact H_dR_pullback_id sZ hZ n
    exact aux _ h₁ _
  map_mul' g h := by
    have aux : ∀ (f : Z ⟶ Z) (hf : f = act g ≫ act h) (hsf : f ≫ sZ = sZ),
        H_dR_pullback hsf hZ hZ n =
          (H_dR_pullback (hs g) hZ hZ n).comp (H_dR_pullback (hs h) hZ hZ n) := by
      intro f hf hsf
      subst hf
      exact H_dR_pullback_comp (hs g) (hs h) hZ hZ hZ n
    exact aux _ (h₂ g h) _

/-- The representation on hypersurface de Rham cohomology in every degree. -/
def H_X_Rep (n : ℤ) : Symmetry.H →* Module.End GenericField (H_dR sX hX n) :=
  cohomologyRepresentation sX hX H_X_Action H_X_Action_one H_X_Action_mul
    H_X_Action_comp_sX n

lemma H_X_Action_preimage_xOpen (g : Symmetry.H) :
    H_X_Action g ⁻¹ᵁ xOpen = xOpen := by
  change H_X_Action g ⁻¹ᵁ (iX ⁻¹ᵁ supportOpen) = _
  rw [← Scheme.Hom.comp_preimage, H_X_Action_iX, Scheme.Hom.comp_preimage,
    H_projAction_preimage_support]
  rfl

/-- The symmetry action on the support-divisor complement in the hypersurface. -/
def H_XOpen_Action (g : Symmetry.H) : X_open ⟶ X_open :=
  openRestrictHom (H_X_Action g) xOpen xOpen (H_X_Action_preimage_xOpen g).ge

@[reassoc]
lemma H_XOpen_Action_jXOpen (g : Symmetry.H) :
    H_XOpen_Action g ≫ jXOpen = jXOpen ≫ H_X_Action g :=
  openRestrictHom_ι _ _ _ _

lemma H_XOpen_Action_one : H_XOpen_Action 1 = 𝟙 X_open := by
  apply (cancel_mono jXOpen).mp
  rw [H_XOpen_Action_jXOpen, H_X_Action_one, Category.comp_id, Category.id_comp]

lemma H_XOpen_Action_mul (g h : Symmetry.H) :
    H_XOpen_Action (g * h) = H_XOpen_Action g ≫ H_XOpen_Action h := by
  apply (cancel_mono jXOpen).mp
  rw [H_XOpen_Action_jXOpen, H_X_Action_mul, Category.assoc,
    H_XOpen_Action_jXOpen, H_XOpen_Action_jXOpen_assoc]

lemma H_XOpen_Action_comp_sXOpen (g : Symmetry.H) :
    H_XOpen_Action g ≫ sXOpen = sXOpen := by
  change H_XOpen_Action g ≫ (jXOpen ≫ sX) = _
  rw [← Category.assoc, H_XOpen_Action_jXOpen, Category.assoc, H_X_Action_comp_sX]
  rfl

/-- The representation on the divisor-complement cohomology in every degree. -/
def H_XOpen_Rep (n : ℤ) : Symmetry.H →* Module.End GenericField (H_dR sXOpen hXOpen n) :=
  cohomologyRepresentation sXOpen hXOpen H_XOpen_Action H_XOpen_Action_one
    H_XOpen_Action_mul H_XOpen_Action_comp_sXOpen n

/-- Ambient pullback is equivariant for the restricted geometric action. -/
lemma H_X_Rep_iX (n : ℤ) (g : Symmetry.H) :
    (H_X_Rep n g).comp (H_dR_pullback iX_comp_sP5 hX hP5 n) =
      (H_dR_pullback iX_comp_sP5 hX hP5 n).comp (H_P5_Rep n g) := by
  change (H_dR_pullback (H_X_Action_comp_sX g) hX hX n).comp
      (H_dR_pullback iX_comp_sP5 hX hP5 n) =
    (H_dR_pullback iX_comp_sP5 hX hP5 n).comp
      (H_dR_pullback (H_projAction_comp_sP5 g) hP5 hP5 n)
  rw [← H_dR_pullback_comp]
  have aux : ∀ (f : genericX ⟶ P5_K) (hf : f = iX ≫ H_projAction g)
      (hs : f ≫ sP5 = sX), H_dR_pullback hs hX hP5 n =
        (H_dR_pullback iX_comp_sP5 hX hP5 n).comp
          (H_dR_pullback (H_projAction_comp_sP5 g) hP5 hP5 n) := by
    intro f hf hs
    subst hf
    exact H_dR_pullback_comp iX_comp_sP5 (H_projAction_comp_sP5 g) hX hP5 hP5 n
  exact aux _ (H_X_Action_iX g) _

/-- Restriction to the support-divisor complement is equivariant in every degree. -/
lemma H_XOpen_Rep_restrict (n : ℤ) (g : Symmetry.H) :
    (H_XOpen_Rep n g).comp (H_dR_pullback jXOpen_comp_sX hXOpen hX n) =
      (H_dR_pullback jXOpen_comp_sX hXOpen hX n).comp (H_X_Rep n g) := by
  change (H_dR_pullback (H_XOpen_Action_comp_sXOpen g) hXOpen hXOpen n).comp
      (H_dR_pullback jXOpen_comp_sX hXOpen hX n) =
    (H_dR_pullback jXOpen_comp_sX hXOpen hX n).comp
      (H_dR_pullback (H_X_Action_comp_sX g) hX hX n)
  rw [← H_dR_pullback_comp]
  have aux : ∀ (f : X_open ⟶ genericX) (hf : f = jXOpen ≫ H_X_Action g)
      (hs : f ≫ sX = sXOpen), H_dR_pullback hs hXOpen hX n =
        (H_dR_pullback jXOpen_comp_sX hXOpen hX n).comp
          (H_dR_pullback (H_X_Action_comp_sX g) hX hX n) := by
    intro f hf hs
    subst hf
    exact H_dR_pullback_comp jXOpen_comp_sX (H_X_Action_comp_sX g) hXOpen hX hX n
  exact aux _ (H_XOpen_Action_jXOpen g) _

/-- Canonical character projector on the fourth hypersurface cohomology. -/
def projH4Chi : Module.End GenericField (H_dR sX hX 4) :=
  Symmetry.characterAverage (H_X_Rep 4)

def H4XChi : Submodule GenericField (H_dR sX hX 4) := LinearMap.range projH4Chi

lemma projH4Chi_idempotent : projH4Chi.comp projH4Chi = projH4Chi :=
  Symmetry.characterAverage_idempotent (H_X_Rep 4)

lemma projH4Chi_character (x : H_dR sX hX 4) (g : Symmetry.H) :
    H_X_Rep 4 g (projH4Chi x) = (Symmetry.chi g : GenericField) • projH4Chi x :=
  characterAverage_character (H_X_Rep 4) x g

lemma mem_H4XChi_iff (x : H_dR sX hX 4) :
    x ∈ H4XChi ↔ ∀ g : Symmetry.H, H_X_Rep 4 g x = (Symmetry.chi g : GenericField) • x :=
  mem_characterAverage_range_iff (H_X_Rep 4) x

lemma projH4Chi_restrict (x : H_dR sX hX 4) :
    H_dR_pullback jXOpen_comp_sX hXOpen hX 4 (projH4Chi x) =
      Symmetry.characterAverage (H_XOpen_Rep 4)
        (H_dR_pullback jXOpen_comp_sX hXOpen hX 4 x) :=
  characterAverage_natural (H_X_Rep 4) (H_XOpen_Rep 4)
    (H_dR_pullback jXOpen_comp_sX hXOpen hX 4)
    (fun g x ↦ (LinearMap.congr_fun (H_XOpen_Rep_restrict 4 g) x).symm) x

lemma projH4Chi_supported (x : H_dR sX hX 4)
    (hx : H_dR_pullback jXOpen_comp_sX hXOpen hX 4 x = 0) :
    H_dR_pullback jXOpen_comp_sX hXOpen hX 4 (projH4Chi x) = 0 := by
  rw [projH4Chi_restrict, hx, map_zero]

/-! ## Local equations on the Jacobian charts -/

lemma dehomogPoly_pderiv (a : Fin 6) (k : Fin 5) (P : GenericSpatialPoly) :
    MvPolynomial.pderiv k (dehomogPoly GenericField 5 a P) =
      dehomogPoly GenericField 5 a (MvPolynomial.pderiv (a.succAbove k) P) := by
  have hx (j : Fin 6) :
      MvPolynomial.pderiv k (dehomogPoly GenericField 5 a (MvPolynomial.X j)) =
        dehomogPoly GenericField 5 a
          (MvPolynomial.pderiv (a.succAbove k) (MvPolynomial.X j)) := by
    rcases Fin.eq_self_or_eq_succAbove a j with rfl | ⟨l, rfl⟩
    · simp [dehomogPoly_X_self]
    · by_cases h : k = l
      · subst l
        simp [dehomogPoly_X_succAbove]
      · have h' : a.succAbove k ≠ a.succAbove l :=
          fun hkl ↦ h (Fin.succAbove_right_injective hkl)
        simp [dehomogPoly_X_succAbove, h, h']
  induction P using MvPolynomial.induction_on with
  | C r => simp [dehomogPoly]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP => simp only [map_mul, map_add, MvPolynomial.pderiv_mul, hP, hx]

/-- Dehomogenization is injective on each fixed homogeneous degree. -/
lemma dehomogPoly_ne_zero (a : Fin 6) {d : ℕ} {P : GenericSpatialPoly}
    (hP : P.IsHomogeneous d) (hne : P ≠ 0) : dehomogPoly GenericField 5 a P ≠ 0 := by
  intro hz
  let t := MvPolynomial.X a (R := GenericField)
  let z := ProjSecAway.mk (projZeroEquiv GenericField 5)
    (mem_ProjGrad_X GenericField 5 a) d P (by simpa using hP)
  have hz0 : z = 0 := (projAwayEquivPoly GenericField 5 a).injective (by
    simpa only [z, projAwayEquivPoly_mk, map_zero] using hz)
  have hv : awayValAlg t z = 0 := by rw [hz0, map_zero]
  have hm : awayValAlg t z * algebraMap GenericSpatialPoly (Localization.Away t) (t ^ d) =
      algebraMap GenericSpatialPoly (Localization.Away t) P := by
    change Localization.mk P ⟨t ^ d, _⟩ * _ = _
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  have hi : Function.Injective (algebraMap GenericSpatialPoly (Localization.Away t)) :=
    IsLocalization.injective (M := Submonoid.powers t) (Localization.Away t) (by
      rintro _ ⟨n, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (MvPolynomial.X_ne_zero a)))
  apply hne
  apply hi
  rw [map_zero, ← hm, hv, zero_mul]

/-- The remaining affine coordinate corresponding to the inverted projective partial. -/
def jacobianAffineIndex (ia : QcrEtaleCharts.ChartIdx) : Fin 5 :=
  Classical.choose (Fin.exists_succAbove_eq ia.property)

lemma jacobianAffineIndex_spec (ia : QcrEtaleCharts.ChartIdx) :
    ia.val.2.succAbove (jacobianAffineIndex ia) = ia.val.1 :=
  Classical.choose_spec (Fin.exists_succAbove_eq ia.property)

/-- Affine equation of the sextic in the chart whose distinguished coordinate is one. -/
def affineGenericEquation (a : Fin 6) : MvPolynomial (Fin 5) GenericField :=
  dehomogPoly GenericField 5 a genericF

lemma affineGenericEquation_ne_zero (a : Fin 6) : affineGenericEquation a ≠ 0 :=
  dehomogPoly_ne_zero a Euler.genericF_homogeneous genericF_ne_zero

/-- Coordinate ring of the ambient Jacobian chart before imposing the sextic equation. -/
abbrev jacobianAmbientRing (ia : QcrEtaleCharts.ChartIdx) :=
  Localization.Away
    (dehomogPoly GenericField 5 ia.val.2 (MvPolynomial.pderiv ia.val.1 genericF))

/-- The local defining equation in the ambient Jacobian chart. -/
def jacobianLocalEquation (ia : QcrEtaleCharts.ChartIdx) : jacobianAmbientRing ia :=
  algebraMap (MvPolynomial (Fin 5) GenericField) (jacobianAmbientRing ia)
    (affineGenericEquation ia.val.2)

lemma jacobianLocalEquation_smooth (ia : QcrEtaleCharts.ChartIdx) :
    IsSmoothPrincipal GenericField (jacobianLocalEquation ia) := by
  have hs := polynomialJacobianChart_smooth (affineGenericEquation ia.val.2)
    (affineGenericEquation_ne_zero ia.val.2) (jacobianAffineIndex ia)
  have ht : MvPolynomial.pderiv (jacobianAffineIndex ia) (affineGenericEquation ia.val.2) =
      dehomogPoly GenericField 5 ia.val.2 (MvPolynomial.pderiv ia.val.1 genericF) := by
    rw [affineGenericEquation, dehomogPoly_pderiv, jacobianAffineIndex_spec]
  unfold jacobianLocalEquation jacobianAmbientRing
  rw [← ht]
  exact hs

/-- The standard localization realizes any algebra localization with the same universal property. -/
def localizationAlgEquiv {A B : Type} [CommRing A] [CommRing B]
    [Algebra GenericField A] [Algebra GenericField B] {f : A →ₐ[GenericField] B} {t : A}
    (hf : IsAlgLocAway f t) : Localization.Away t ≃ₐ[GenericField] B := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower GenericField A B :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (f.commutes k).symm
  let : IsLocalization (Submonoid.powers t) B := hf.toIsLocalization
  exact (IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) B).restrictScalars
    GenericField

lemma localizationAlgEquiv_algebraMap {A B : Type} [CommRing A] [CommRing B]
    [Algebra GenericField A] [Algebra GenericField B] {f : A →ₐ[GenericField] B} {t : A}
    (hf : IsAlgLocAway f t) (a : A) :
    localizationAlgEquiv hf (algebraMap A (Localization.Away t) a) = f a := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower GenericField A B :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (f.commutes k).symm
  let : IsLocalization (Submonoid.powers t) B := hf.toIsLocalization
  change (IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) B)
    (algebraMap A (Localization.Away t) a) = f a
  exact (IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) B).commutes a

lemma genericPartial_homogeneous (i : Fin 6) :
    (MvPolynomial.pderiv i genericF).IsHomogeneous 5 :=
  Euler.genericF_homogeneous.pderiv

/-- Homogeneous coordinate ring of the ambient Jacobian open. -/
abbrev jacobianProjRing (ia : QcrEtaleCharts.ChartIdx) :=
  ProjSecAway (projZeroEquiv GenericField 5)
    (MvPolynomial.X ia.val.2 * MvPolynomial.pderiv ia.val.1 genericF)

def jacobianBaseToProj (ia : QcrEtaleCharts.ChartIdx) :
    MvPolynomial (Fin 5) GenericField →ₐ[GenericField] jacobianProjRing ia :=
  (projAwayMapAlg (projZeroEquiv GenericField 5) (genericPartial_homogeneous ia.val.1)
    rfl).comp (projAwayEquivPoly GenericField 5 ia.val.2).symm.toAlgHom

lemma jacobianBaseToProj_isLocalization (ia : QcrEtaleCharts.ChartIdx) :
    IsAlgLocAway (jacobianBaseToProj ia)
      (dehomogPoly GenericField 5 ia.val.2 (MvPolynomial.pderiv ia.val.1 genericF)) := by
  have hf := isAlgLocAway_projAway_mul (projZeroEquiv GenericField 5)
    (mem_ProjGrad_X GenericField 5 ia.val.2)
    (show (MvPolynomial.pderiv ia.val.1 genericF).IsHomogeneous (5 • 1) from
      genericPartial_homogeneous ia.val.1)
  have ht := isAlgLocAway_of_equiv (f₂ := jacobianBaseToProj ia)
    (projAwayEquivPoly GenericField 5 ia.val.2) (AlgEquiv.refl : jacobianProjRing ia ≃ₐ[
      GenericField] jacobianProjRing ia)
    (fun a ↦ by simp [jacobianBaseToProj]) hf
  exact (congrArg (IsAlgLocAway (jacobianBaseToProj ia))
    (projAwayEquivPoly_mk GenericField 5 ia.val.2 5
      (MvPolynomial.pderiv ia.val.1 genericF) (genericPartial_homogeneous ia.val.1))).mp ht

/-- Polynomial localization and the homogeneous coordinate ring describe the same Jacobian open. -/
def jacobianProjEquiv (ia : QcrEtaleCharts.ChartIdx) :
    jacobianAmbientRing ia ≃ₐ[GenericField] jacobianProjRing ia :=
  localizationAlgEquiv (jacobianBaseToProj_isLocalization ia)

lemma jacobianProjEquiv_algebraMap (ia : QcrEtaleCharts.ChartIdx)
    (P : MvPolynomial (Fin 5) GenericField) :
    jacobianProjEquiv ia
      (algebraMap (MvPolynomial (Fin 5) GenericField) (jacobianAmbientRing ia) P) =
        jacobianBaseToProj ia P :=
  localizationAlgEquiv_algebraMap (jacobianBaseToProj_isLocalization ia) P

def jacobianProjEquation (ia : QcrEtaleCharts.ChartIdx) : jacobianProjRing ia :=
  jacobianBaseToProj ia (affineGenericEquation ia.val.2)

lemma jacobianProjEquation_smooth (ia : QcrEtaleCharts.ChartIdx) :
    IsSmoothPrincipal GenericField (jacobianProjEquation ia) := by
  have hs := isSmoothPrincipal_of_algEquiv (jacobianProjEquiv ia)
    (jacobianLocalEquation_smooth ia)
  change IsSmoothPrincipal GenericField (jacobianProjEquiv ia
    (algebraMap (MvPolynomial (Fin 5) GenericField) (jacobianAmbientRing ia)
      (affineGenericEquation ia.val.2))) at hs
  rw [jacobianProjEquiv_algebraMap] at hs
  exact hs

def jacobianProjSectionsEquiv (ia : QcrEtaleCharts.ChartIdx) :
    jacobianProjRing ia ≃ₐ[GenericField]
      Sec (sProjSpace GenericField 5) (jacobianOpen ia) :=
  projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
    ((mem_ProjGrad_X GenericField 5 ia.val.2).mul (genericPartial_homogeneous ia.val.1))
    (by decide : 0 < 1 + 5)

/-- The smooth principal equation as a section on the actual ambient Jacobian open. -/
def jacobianSection (ia : QcrEtaleCharts.ChartIdx) :
    Sec (sProjSpace GenericField 5) (jacobianOpen ia) :=
  jacobianProjSectionsEquiv ia (jacobianProjEquation ia)

lemma jacobianSection_smooth (ia : QcrEtaleCharts.ChartIdx) :
    IsSmoothPrincipal GenericField (jacobianSection ia) :=
  isSmoothPrincipal_of_algEquiv (jacobianProjSectionsEquiv ia)
    (jacobianProjEquation_smooth ia)

lemma squarefree_of_unit_derivation {A : Type} [CommRing A] [Algebra GenericField A]
    (δ : Derivation GenericField A A) {t : A} (ht : IsUnit (δ t)) : Squarefree t := by
  rintro a ⟨b, hb⟩
  apply isUnit_of_dvd_unit _ ht
  refine ⟨a * δ b + (δ a + δ a) * b, ?_⟩
  rw [hb, Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

/-- A smooth principal equation has no repeated factor, including on a localization. -/
lemma isSmoothPrincipal_squarefree {A : Type} [CommRing A] [Algebra GenericField A]
    {t : A} (ht : IsSmoothPrincipal GenericField t) : Squarefree t := by
  rcases ht.isUnit_or_basis with hu | ⟨_, n, b, hb⟩
  · exact hu.squarefree
  · let δ : Derivation GenericField A A :=
      (b.coord 0).compDer (KaehlerDifferential.D GenericField A)
    have hd : δ t = 1 := by
      change b.repr (KaehlerDifferential.D GenericField A t) 0 = 1
      rw [← hb]
      simp
    exact squarefree_of_unit_derivation δ (hd.symm ▸ isUnit_one)

lemma jacobianLocalEquation_squarefree (ia : QcrEtaleCharts.ChartIdx) :
    Squarefree (jacobianLocalEquation ia) :=
  isSmoothPrincipal_squarefree (jacobianLocalEquation_smooth ia)

/-- The local equation cuts out a reduced affine scheme on every Jacobian chart. -/
lemma jacobianLocalEquation_ideal_isRadical (ia : QcrEtaleCharts.ChartIdx) :
    (Ideal.span ({jacobianLocalEquation ia} : Set (jacobianAmbientRing ia))).IsRadical :=
  isRadical_iff_span_singleton.mp (jacobianLocalEquation_squarefree ia).isRadical

lemma jacobianLocalQuotient_isReduced (ia : QcrEtaleCharts.ChartIdx) :
    IsReduced (jacobianAmbientRing ia ⧸ Ideal.span {jacobianLocalEquation ia}) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (jacobianLocalEquation_ideal_isRadical ia)

lemma jacobianSection_ideal_isRadical (ia : QcrEtaleCharts.ChartIdx) :
    (Ideal.span ({jacobianSection ia} :
      Set (Sec (sProjSpace GenericField 5) (jacobianOpen ia)))).IsRadical := by
  let e := (jacobianProjEquiv ia).trans (jacobianProjSectionsEquiv ia)
  let : UniqueFactorizationMonoid
      (Sec (sProjSpace GenericField 5) (jacobianOpen ia)) :=
    e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  exact isRadical_iff_span_singleton.mp
    (isSmoothPrincipal_squarefree (jacobianSection_smooth ia)).isRadical

/-- Restriction of functions to the actual closed hypersurface on a Jacobian open. -/
def jacobianClosedRestriction (ia : QcrEtaleCharts.ChartIdx) :
    Sec (sProjSpace GenericField 5) (jacobianOpen ia) →ₐ[GenericField]
      Sec sX (iX ⁻¹ᵁ jacobianOpen ia) :=
  secPullback iX_comp_sP5 le_rfl

lemma jacobianClosedRestriction_surjective (ia : QcrEtaleCharts.ChartIdx) :
    Function.Surjective (jacobianClosedRestriction ia) := by
  change Function.Surjective (iX.appLE (jacobianOpen ia) _ le_rfl).hom
  rw [Scheme.Hom.appLE_eq_app]
  exact hypersurfaceIdeal.subschemeι_app_surjective
    ⟨jacobianOpen ia, jacobianOpen_isAffine ia⟩

lemma jacobianClosedRestriction_ker (ia : QcrEtaleCharts.ChartIdx) :
    RingHom.ker (jacobianClosedRestriction ia).toRingHom =
      hypersurfaceIdeal.ideal ⟨jacobianOpen ia, jacobianOpen_isAffine ia⟩ := by
  change RingHom.ker (iX.appLE (jacobianOpen ia) _ le_rfl).hom = _
  rw [Scheme.Hom.appLE_eq_app]
  exact hypersurfaceIdeal.ker_subschemeι_app
    ⟨jacobianOpen ia, jacobianOpen_isAffine ia⟩

lemma projBasicOpenSections_fromSpec {d : ℕ} {T : GenericSpatialPoly}
    (hT : T ∈ ProjGrad GenericField 5 d) (hd : 0 < d)
    (hU : IsAffineOpen (Proj.basicOpen (ProjGrad GenericField 5) T)) :
    Spec.map (Proj.awayToSection (ProjGrad GenericField 5) T) ≫
      Proj.awayι (ProjGrad GenericField 5) T hT hd =
        hU.fromSpec := by
  have : IsIso (Proj.basicOpen (ProjGrad GenericField 5) T).toSpecΓ := by
    change IsIso hU.isoSpec.hom
    infer_instance
  apply (cancel_epi (Proj.basicOpen (ProjGrad GenericField 5) T).toSpecΓ).mp
  rw [← Category.assoc, ← Proj.basicOpenToSpec,
    ← Proj.basicOpenIsoSpec_hom (ProjGrad GenericField 5) T hT hd,
    Proj.awayι, Iso.hom_inv_id_assoc, IsAffineOpen.toSpecΓ_fromSpec]

lemma jacobianProjEquation_eq (ia : QcrEtaleCharts.ChartIdx) :
    jacobianProjEquation ia =
      projAwayMapAlg (projZeroEquiv GenericField 5) (genericPartial_homogeneous ia.val.1) rfl
        (ProjSecAway.mk (projZeroEquiv GenericField 5)
          (mem_ProjGrad_X GenericField 5 ia.val.2) 6 genericF Euler.genericF_homogeneous) := by
  unfold jacobianProjEquation jacobianBaseToProj affineGenericEquation
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  have h := projAwayEquivPoly_mk GenericField 5 ia.val.2 6 genericF
    Euler.genericF_homogeneous
  rw [← h, AlgEquiv.symm_apply_apply]

def jacobianAwayι (ia : QcrEtaleCharts.ChartIdx) :
    Spec (CommRingCat.of (jacobianProjRing ia)) ⟶ Proj (ProjGrad GenericField 5) :=
  Proj.awayι (ProjGrad GenericField 5) _
    ((mem_ProjGrad_X GenericField 5 ia.val.2).mul (genericPartial_homogeneous ia.val.1))
    (by decide : 0 < 1 + 5)

lemma jacobianAwayι_preimage_complement (ia : QcrEtaleCharts.ChartIdx) :
    jacobianAwayι ia ⁻¹ᵁ Proj.basicOpen (ProjGrad GenericField 5) genericF =
      PrimeSpectrum.basicOpen (jacobianProjEquation ia) := by
  have hfactor := Proj.SpecMap_awayMap_awayι (𝒜 := ProjGrad GenericField 5)
    (mem_ProjGrad_X GenericField 5 ia.val.2) (by decide : 0 < 1)
    (genericPartial_homogeneous ia.val.1) (rfl :
      MvPolynomial.X ia.val.2 * MvPolynomial.pderiv ia.val.1 genericF =
        MvPolynomial.X ia.val.2 * MvPolynomial.pderiv ia.val.1 genericF)
  let f : ProjSecAway (projZeroEquiv GenericField 5) (MvPolynomial.X ia.val.2) →ₐ[
      GenericField] jacobianProjRing ia :=
    projAwayMapAlg (projZeroEquiv GenericField 5) (genericPartial_homogeneous ia.val.1) rfl
  let t := ProjSecAway.mk (projZeroEquiv GenericField 5)
    (mem_ProjGrad_X GenericField 5 ia.val.2) 6 genericF Euler.genericF_homogeneous
  let i := Proj.awayι (ProjGrad GenericField 5) (MvPolynomial.X ia.val.2)
    (mem_ProjGrad_X GenericField 5 ia.val.2) (by decide : 0 < 1)
  have hi : i ⁻¹ᵁ Proj.basicOpen (ProjGrad GenericField 5) genericF =
      PrimeSpectrum.basicOpen t := by
    have hz : HomogeneousLocalization.Away.isLocalizationElem
        (mem_ProjGrad_X GenericField 5 ia.val.2) Euler.genericF_homogeneous = t := by
      apply HomogeneousLocalization.val_injective _
      change Localization.mk (genericF ^ 1) ⟨MvPolynomial.X ia.val.2 ^ 6, _⟩ =
        Localization.mk genericF ⟨MvPolynomial.X ia.val.2 ^ 6, _⟩
      exact congrArg (fun P : GenericSpatialPoly ↦ Localization.mk P
        (⟨MvPolynomial.X ia.val.2 ^ 6, ⟨6, rfl⟩⟩ :
          Submonoid.powers (MvPolynomial.X ia.val.2 : GenericSpatialPoly))) (pow_one genericF)
    exact (Proj.awayι_preimage_basicOpen (ProjGrad GenericField 5)
      (mem_ProjGrad_X GenericField 5 ia.val.2) (by decide : 0 < 1)
      Euler.genericF_homogeneous (by decide : 0 < 6)).trans
        (congrArg PrimeSpectrum.basicOpen hz)
  have heq : (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ i) ⁻¹ᵁ
      Proj.basicOpen (ProjGrad GenericField 5) genericF =
        PrimeSpectrum.basicOpen (f t) :=
    congrArg (fun V ↦ Spec.map (CommRingCat.ofHom f.toRingHom) ⁻¹ᵁ V) hi
  exact (congrArg (fun k ↦ k ⁻¹ᵁ Proj.basicOpen (ProjGrad GenericField 5) genericF)
    hfactor.symm).trans (heq.trans
      (congrArg PrimeSpectrum.basicOpen (jacobianProjEquation_eq ia).symm))

lemma jacobianSection_preimage_complement (ia : QcrEtaleCharts.ChartIdx) :
    (jacobianOpen_isAffine ia).fromSpec ⁻¹ᵁ complementOpen =
      PrimeSpectrum.basicOpen (jacobianSection ia) := by
  let e := jacobianProjSectionsEquiv ia
  have hfac : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ jacobianAwayι ia =
      (jacobianOpen_isAffine ia).fromSpec :=
    projBasicOpenSections_fromSpec
      ((mem_ProjGrad_X GenericField 5 ia.val.2).mul (genericPartial_homogeneous ia.val.1))
      (by decide : 0 < 1 + 5) (jacobianOpen_isAffine ia)
  have hpre : (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ jacobianAwayι ia) ⁻¹ᵁ
      complementOpen = PrimeSpectrum.basicOpen (jacobianSection ia) :=
    congrArg (fun V ↦ Spec.map (CommRingCat.ofHom e.toRingHom) ⁻¹ᵁ V)
      (jacobianAwayι_preimage_complement ia)
  exact (congrArg (fun f ↦ f ⁻¹ᵁ complementOpen) hfac.symm).trans hpre

lemma jacobianSection_basicOpen (ia : QcrEtaleCharts.ChartIdx) :
    (ProjSpace GenericField 5).basicOpen (jacobianSection ia) =
      jacobianOpen ia ⊓ complementOpen := by
  have h₁ := ((jacobianOpen_isAffine ia).fromSpec_image_basicOpen (jacobianSection ia)).symm
  have h₂ := congrArg (fun V ↦ (jacobianOpen_isAffine ia).fromSpec ''ᵁ V)
    (jacobianSection_preimage_complement ia).symm
  have h₃ := (jacobianOpen_isAffine ia).fromSpec.image_preimage_eq_opensRange_inf complementOpen
  have h₄ := congrArg (fun V ↦ V ⊓ complementOpen)
    (jacobianOpen_isAffine ia).opensRange_fromSpec
  exact h₁.trans (h₂.trans (h₃.trans h₄))

lemma hypersurfaceIdeal_jacobian (ia : QcrEtaleCharts.ChartIdx) :
    hypersurfaceIdeal.ideal ⟨jacobianOpen ia, jacobianOpen_isAffine ia⟩ =
      Ideal.span {jacobianSection ia} := by
  have hset : (jacobianOpen_isAffine ia).fromSpec ⁻¹'
      (hypersurfaceClosed : Set (ProjSpace GenericField 5)) =
        PrimeSpectrum.zeroLocus
          (Ideal.span {jacobianSection ia} :
            Set (Sec (sProjSpace GenericField 5) (jacobianOpen ia))) := by
    have h := congrArg
      (fun V : (Spec (CommRingCat.of
        (Sec (sProjSpace GenericField 5) (jacobianOpen ia)))).Opens ↦
          (V : Set (Spec (CommRingCat.of
            (Sec (sProjSpace GenericField 5) (jacobianOpen ia))))))
      (jacobianSection_preimage_complement ia)
    have hc := congrArg (fun S : Set (Spec (CommRingCat.of
      (Sec (sProjSpace GenericField 5) (jacobianOpen ia)))) ↦ Sᶜ) h
    have hz := congrArg (fun S : Set (PrimeSpectrum
      (Sec (sProjSpace GenericField 5) (jacobianOpen ia))) ↦ Sᶜ)
        (PrimeSpectrum.basicOpen_eq_zeroLocus_compl (jacobianSection ia))
    exact hc.trans (hz.trans ((compl_compl _).trans
      (PrimeSpectrum.zeroLocus_span {jacobianSection ia}).symm))
  change PrimeSpectrum.vanishingIdeal
    ((jacobianOpen_isAffine ia).fromSpec ⁻¹' (hypersurfaceClosed : Set _)) = _
  exact (congrArg PrimeSpectrum.vanishingIdeal hset).trans
    ((PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical _).trans
      (jacobianSection_ideal_isRadical ia).radical)

lemma jacobianClosedRestriction_isQuotient (ia : QcrEtaleCharts.ChartIdx) :
    IsAlgQuotBy (jacobianClosedRestriction ia) (jacobianSection ia) where
  surj := jacobianClosedRestriction_surjective ia
  ker_eq := (jacobianClosedRestriction_ker ia).trans (hypersurfaceIdeal_jacobian ia)

lemma isAlgLocAway_of_isLocalization {A B : Type} [CommRing A] [CommRing B]
    [Algebra GenericField A] [Algebra GenericField B] [Algebra A B]
    (f : A →ₐ[GenericField] B) (t : A) [IsLocalization (Submonoid.powers t) B]
    (hf : algebraMap A B = f.toRingHom) : IsAlgLocAway f t := by
  have hf' (a : A) : algebraMap A B a = f a :=
    congrArg (fun φ : A →+* B ↦ φ a) hf
  refine ⟨?_, ?_, ?_⟩
  · exact (hf' t) ▸ IsLocalization.Away.algebraMap_isUnit (S := B) t
  · intro b
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers t) b
    obtain ⟨n, hn⟩ := s.property
    refine ⟨n, a, ?_⟩
    have hs' : b * f (t ^ n) = f a := by
      rw [← hf', ← hf']
      simpa only [← hn] using hs
    simpa only [map_pow, mul_comm] using hs'
  · intro a b hab
    have h : algebraMap A B a = algebraMap A B b := by rw [hf', hf']; exact hab
    obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers t) (S := B) h
    obtain ⟨n, hn⟩ := s.property
    exact ⟨n, by simpa only [← hn] using hs⟩

lemma secRes_basicOpen_isLocalization {M : Scheme.{0}}
    (sM : M ⟶ Spec (CommRingCat.of GenericField)) {V : M.Opens}
    (hV : IsAffineOpen V) (t : Sec sM V) :
    IsAlgLocAway (secRes sM (M.basicOpen_le t)) t := by
  let : Algebra (Sec sM V) (Sec sM (M.basicOpen t)) :=
    (secRes sM (M.basicOpen_le t)).toRingHom.toAlgebra
  have : IsLocalization (Submonoid.powers t) (Sec sM (M.basicOpen t)) :=
    hV.isLocalization_basicOpen t
  exact isAlgLocAway_of_isLocalization (secRes sM (M.basicOpen_le t)) t rfl

lemma secPullback_isLocalization_of_image {M U : Scheme.{0}} (f : U ⟶ M)
    [IsOpenImmersion f] (sM : M ⟶ Spec (CommRingCat.of GenericField))
    {V : M.Opens} (hV : IsAffineOpen V) (t : Sec sM V) (W : U.Opens)
    (hW : W ≤ f ⁻¹ᵁ V) (hImage : f ''ᵁ W = M.basicOpen t) :
    IsAlgLocAway (secPullback (rfl : f ≫ sM = f ≫ sM) hW) t := by
  have hWB : W ≤ f ⁻¹ᵁ M.basicOpen t := by
    rw [← hImage]
    exact (f.preimage_image_eq W).ge
  let e : Sec sM (M.basicOpen t) ≃ₐ[GenericField] Sec (f ≫ sM) W :=
    AlgEquiv.ofBijective (secPullback rfl hWB)
      (KunnethPullbackAux.bijective_appLE_of_eq f hImage hWB)
  have hcomm (a : Sec sM V) : e (secRes sM (M.basicOpen_le t) a) =
      secPullback (rfl : f ≫ sM = f ≫ sM) hW a := by
    change (M.presheaf.map (homOfLE (M.basicOpen_le t)).op ≫
      f.appLE (M.basicOpen t) W hWB).hom a = (f.appLE V W hW).hom a
    rw [Scheme.Hom.map_appLE]
  exact isAlgLocAway_of_equiv AlgEquiv.refl e hcomm (secRes_basicOpen_isLocalization sM hV t)

lemma jacobianComplementRestriction_isLocalization (ia : QcrEtaleCharts.ChartIdx) :
    IsAlgLocAway
      (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia)))
      (jacobianSection ia) := by
  have hImage : jU ''ᵁ (jU ⁻¹ᵁ jacobianOpen ia) =
      (ProjSpace GenericField 5).basicOpen (jacobianSection ia) := by
    have h := (jU.image_preimage_eq_opensRange_inf (jacobianOpen ia)).trans
      (congrArg (fun V ↦ V ⊓ jacobianOpen ia) (Scheme.Opens.opensRange_ι complementOpen))
    exact h.trans ((inf_comm _ _).trans (jacobianSection_basicOpen ia).symm)
  exact secPullback_isLocalization_of_image jU (sProjSpace GenericField 5)
    (jacobianOpen_isAffine ia) (jacobianSection ia) (jU ⁻¹ᵁ jacobianOpen ia) le_rfl hImage

/-! ## Extending the divisor equations to affine intersections -/

lemma isSmoothPrincipal_of_etale {A B : Type} [CommRing A] [CommRing B]
    [Algebra GenericField A] [Algebra GenericField B] (f : A →ₐ[GenericField] B)
    (hf : f.toRingHom.Etale) {t : A} (ht : IsSmoothPrincipal GenericField t) :
    IsSmoothPrincipal GenericField (f t) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower GenericField A B :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (f.commutes k).symm
  have : Algebra.Etale A B := hf
  refine ⟨?_⟩
  rcases ht.isUnit_or_basis with hu | ⟨hreg, n, b, hb⟩
  · exact Or.inl (hu.map f.toRingHom)
  · refine Or.inr ⟨hreg.of_flat, n, ?_⟩
    let b' := (b.baseChange B).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField A B)
    refine ⟨b', ?_⟩
    dsimp only [b']
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl

lemma secRes_etale {M : Scheme.{0}} (sM : M ⟶ Spec (CommRingCat.of GenericField))
    {U V : M.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (secRes sM h).toRingHom.Etale := by
  have he : (𝟙 M : M ⟶ M).appLE U V h = M.presheaf.map (homOfLE h).op := by
    rfl
  have hf := (𝟙 M : M ⟶ M).etale_appLE hU hV h
  rw [he] at hf
  exact hf

lemma secRes_isSmoothPrincipal {M : Scheme.{0}}
    (sM : M ⟶ Spec (CommRingCat.of GenericField)) {U V : M.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) {t : Sec sM U}
    (ht : IsSmoothPrincipal GenericField t) :
    IsSmoothPrincipal GenericField (secRes sM h t) :=
  isSmoothPrincipal_of_etale (secRes sM h) (secRes_etale sM hU hV h) ht

lemma unit_mul_of_span_singleton_eq {A : Type} [CommRing A] {a b : A}
    (hb : IsSMulRegular A b) (h : Ideal.span ({a} : Set A) = Ideal.span {b}) :
    ∃ u : Aˣ, a = (u : A) * b := by
  have hab : b ∣ a := Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span (Set.mem_singleton a))
  have hba : a ∣ b := Ideal.mem_span_singleton.mp (h.symm ▸
    Ideal.subset_span (Set.mem_singleton b))
  obtain ⟨x, hx⟩ := hab
  obtain ⟨y, hy⟩ := hba
  have hxy : x * y = 1 := by
    apply hb
    change b * (x * y) = b * 1
    rw [← mul_assoc, ← hx, ← hy, mul_one]
  exact ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, by simpa [mul_comm] using hx⟩

lemma isSmoothPrincipal_regular {A : Type} [CommRing A] [Algebra GenericField A]
    {t : A} (ht : IsSmoothPrincipal GenericField t) : IsSMulRegular A t := by
  rcases ht.isUnit_or_basis with hu | ⟨hreg, _⟩
  · exact hu.isRegular.isSMulRegular
  · exact hreg

lemma ideal_restriction_eq_span {M : Scheme.{0}}
    (sM : M ⟶ Spec (CommRingCat.of GenericField)) (I : M.IdealSheafData)
    {U V : M.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (t : Sec sM U) (hI : I.ideal ⟨U, hU⟩ = Ideal.span {t}) :
    I.ideal ⟨V, hV⟩ = Ideal.span {secRes sM h t} := by
  have hm := I.map_ideal (U := ⟨V, hV⟩) (V := ⟨U, hU⟩) h
  have hs : (Ideal.span ({t} : Set (Sec sM U))).map (secRes sM h).toRingHom =
      Ideal.span {secRes sM h t} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  exact hm.symm.trans ((congrArg (fun J : Ideal (Sec sM U) ↦
    J.map (secRes sM h).toRingHom) hI).trans hs)

lemma opensInter_preimage {M U : Scheme.{0}} (j : U ⟶ M) {m q : ℕ}
    (V : Fin m → M.Opens) (α : Fin (q + 1) → Fin m) :
    opensInter (fun k ↦ j ⁻¹ᵁ V k) α = j ⁻¹ᵁ opensInter V α := by
  ext x
  exact (mem_opensInter (fun k ↦ j ⁻¹ᵁ V k) α x).trans
    (mem_opensInter V α (j x)).symm

lemma secRes_basicOpen_inter {M : Scheme.{0}}
    (sM : M ⟶ Spec (CommRingCat.of GenericField)) {U V O : M.Opens} (h : V ≤ U)
    (t : Sec sM U) (ht : M.basicOpen t = U ⊓ O) :
    M.basicOpen (secRes sM h t) = V ⊓ O := by
  have hb : M.basicOpen (secRes sM h t) = V ⊓ M.basicOpen t :=
    M.basicOpen_res t (homOfLE h).op
  have hl : V ⊓ (U ⊓ O) = V ⊓ O := by rw [← inf_assoc, inf_eq_left.mpr h]
  exact hb.trans ((congrArg (fun W ↦ V ⊓ W) ht).trans hl)

section AffineDivisorAssembly

variable {M : Scheme.{0}} [M.IsSeparated]
    (sM : M ⟶ Spec (CommRingCat.of GenericField)) (C : FinAffineCover M)
    (τ : ∀ k, Sec sM (C.open_ k))

def intersectionEquation {q : ℕ} (α : Fin (q + 1) → Fin C.m) : Sec sM (C.inter α) :=
  secRes sM (opensInter_le C.open_ α 0) (τ (α 0))

lemma intersectionEquation_smooth
    (hτ : ∀ k, IsSmoothPrincipal GenericField (τ k))
    {q : ℕ} (α : Fin (q + 1) → Fin C.m) :
    IsSmoothPrincipal GenericField (intersectionEquation sM C τ α) :=
  secRes_isSmoothPrincipal sM (C.isAffine (α 0)) (C.inter_isAffine α)
    (opensInter_le C.open_ α 0) (hτ (α 0))

lemma intersectionEquation_ideal (I : M.IdealSheafData)
    (hτ : ∀ k, I.ideal ⟨C.open_ k, C.isAffine k⟩ = Ideal.span {τ k})
    {q : ℕ} (α : Fin (q + 1) → Fin C.m) :
    I.ideal ⟨C.inter α, C.inter_isAffine α⟩ =
      Ideal.span {intersectionEquation sM C τ α} :=
  ideal_restriction_eq_span sM I (C.isAffine (α 0)) (C.inter_isAffine α)
    (opensInter_le C.open_ α 0) (τ (α 0)) (hτ (α 0))

omit [M.IsSeparated] in
lemma intersectionEquation_basicOpen (O : M.Opens)
    (hτ : ∀ k, M.basicOpen (τ k) = C.open_ k ⊓ O)
    {q : ℕ} (α : Fin (q + 1) → Fin C.m) :
    M.basicOpen (intersectionEquation sM C τ α) = C.inter α ⊓ O :=
  secRes_basicOpen_inter sM (opensInter_le C.open_ α 0) (τ (α 0)) (hτ (α 0))

lemma intersectionEquation_face (I : M.IdealSheafData)
    (hτ : ∀ k, I.ideal ⟨C.open_ k, C.isAffine k⟩ = Ideal.span {τ k})
    (hsmooth : ∀ k, IsSmoothPrincipal GenericField (τ k))
    {q : ℕ} (α : Fin (q + 2) → Fin C.m) (k : Fin (q + 2)) :
    ∃ u : (Sec sM (C.inter α))ˣ,
      secRes sM (opensInter_le_face C.open_ α k)
          (intersectionEquation sM C τ (α ∘ k.succAbove)) =
        (u : Sec sM (C.inter α)) * intersectionEquation sM C τ α := by
  have hI := intersectionEquation_ideal sM C τ I hτ (α ∘ k.succAbove)
  have hres := ideal_restriction_eq_span sM I
    (C.inter_isAffine (α ∘ k.succAbove)) (C.inter_isAffine α)
    (opensInter_le_face C.open_ α k) _ hI
  exact unit_mul_of_span_singleton_eq
    (isSmoothPrincipal_regular (intersectionEquation_smooth sM C τ hsmooth α))
    (hres.symm.trans (intersectionEquation_ideal sM C τ I hτ α))

end AffineDivisorAssembly

lemma idealClosedRestriction_isQuotient {M : Scheme.{0}}
    (sM : M ⟶ Spec (CommRingCat.of GenericField)) (I : M.IdealSheafData)
    {V : M.Opens} (hV : IsAffineOpen V) (t : Sec sM V)
    (hI : I.ideal ⟨V, hV⟩ = Ideal.span {t}) (W : I.subscheme.Opens)
    (hW : W = I.subschemeι ⁻¹ᵁ V) (hle : W ≤ I.subschemeι ⁻¹ᵁ V) :
    IsAlgQuotBy (secPullback (rfl : I.subschemeι ≫ sM = I.subschemeι ≫ sM) hle) t := by
  subst W
  refine ⟨?_, ?_⟩
  · change Function.Surjective (I.subschemeι.appLE V _ le_rfl).hom
    rw [Scheme.Hom.appLE_eq_app]
    exact I.subschemeι_app_surjective ⟨V, hV⟩
  · change RingHom.ker (I.subschemeι.appLE V _ le_rfl).hom = _
    rw [Scheme.Hom.appLE_eq_app]
    exact (I.ker_subschemeι_app ⟨V, hV⟩).trans hI

lemma closedRestriction_isQuotient {M Z : Scheme.{0}} (i : Z ⟶ M)
    [IsClosedImmersion i] (sM : M ⟶ Spec (CommRingCat.of GenericField))
    {sZ : Z ⟶ Spec (CommRingCat.of GenericField)} (hi : i ≫ sM = sZ)
    (I : M.IdealSheafData) (hI : i.ker = I)
    {V : M.Opens} (hV : IsAffineOpen V) (t : Sec sM V)
    (ht : I.ideal ⟨V, hV⟩ = Ideal.span {t}) (W : Z.Opens)
    (hW : W = i ⁻¹ᵁ V) (hle : W ≤ i ⁻¹ᵁ V) :
    IsAlgQuotBy (secPullback hi hle) t := by
  subst W
  refine ⟨?_, ?_⟩
  · change Function.Surjective (i.appLE V _ le_rfl).hom
    rw [Scheme.Hom.appLE_eq_app]
    exact i.app_surjective V hV
  · change RingHom.ker (i.appLE V _ le_rfl).hom = _
    rw [Scheme.Hom.appLE_eq_app]
    exact (i.ker_apply ⟨V, hV⟩).symm.trans
      ((congrArg (fun J : M.IdealSheafData ↦ J.ideal ⟨V, hV⟩) hI).trans ht)

lemma secPullback_isLocalization_of_image_over {M U : Scheme.{0}} (f : U ⟶ M)
    [IsOpenImmersion f] (sM : M ⟶ Spec (CommRingCat.of GenericField))
    {sU : U ⟶ Spec (CommRingCat.of GenericField)} (hf : f ≫ sM = sU)
    {V : M.Opens} (hV : IsAffineOpen V) (t : Sec sM V) (W : U.Opens)
    (hW : W ≤ f ⁻¹ᵁ V) (hImage : f ''ᵁ W = M.basicOpen t) :
    IsAlgLocAway (secPullback hf hW) t := by
  have hWB : W ≤ f ⁻¹ᵁ M.basicOpen t := by
    rw [← hImage]
    exact (f.preimage_image_eq W).ge
  let e : Sec sM (M.basicOpen t) ≃ₐ[GenericField] Sec sU W :=
    AlgEquiv.ofBijective (secPullback hf hWB)
      (KunnethPullbackAux.bijective_appLE_of_eq f hImage hWB)
  have hcomm (a : Sec sM V) : e (secRes sM (M.basicOpen_le t) a) =
      secPullback hf hW a := by
    change (M.presheaf.map (homOfLE (M.basicOpen_le t)).op ≫
      f.appLE (M.basicOpen t) W hWB).hom a = (f.appLE V W hW).hom a
    rw [Scheme.Hom.map_appLE]
  exact isAlgLocAway_of_equiv AlgEquiv.refl e hcomm (secRes_basicOpen_isLocalization sM hV t)

/-- Assemble the logarithmic divisor interface from principal equations on affine opens. -/
def divisorFromAffineCover {M U Z : Scheme.{0}}
    [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
    (sM : M ⟶ Spec (CommRingCat.of GenericField)) (I : M.IdealSheafData)
    (i : Z ⟶ M) [IsClosedImmersion i] (hI : i.ker = I)
    (j : U ⟶ M) [IsOpenImmersion j]
    {sU : U ⟶ Spec (CommRingCat.of GenericField)}
    {sZ : Z ⟶ Spec (CommRingCat.of GenericField)}
    (hj : j ≫ sM = sU) (hi : i ≫ sM = sZ)
    (C : FinAffineCover M) (τ : ∀ k, Sec sM (C.open_ k))
    (hsmooth : ∀ k, IsSmoothPrincipal GenericField (τ k))
    (hideal : ∀ k, I.ideal ⟨C.open_ k, C.isAffine k⟩ = Ideal.span {τ k})
    (hopen : ∀ k, M.basicOpen (τ k) = C.open_ k ⊓ j.opensRange) :
    SmoothDivisorData (K := GenericField) hj hi := by
  exact {
  covM := C
  openU k := j ⁻¹ᵁ C.open_ k
  isAffineU k := by
    apply j.isAffineOpen_iff_of_isOpenImmersion.mp
    have he : j ''ᵁ (j ⁻¹ᵁ C.open_ k) = M.basicOpen (τ k) :=
      (j.image_preimage_eq_opensRange_inf _).trans ((inf_comm _ _).trans (hopen k).symm)
    exact he.symm ▸ (C.isAffine k).basicOpen (τ k)
  coversU := j.iSup_preimage_eq_top C.covers
  hUle _ := le_rfl
  openZ k := i ⁻¹ᵁ C.open_ k
  isAffineZ k := (C.isAffine k).preimage i
  coversZ := i.iSup_preimage_eq_top C.covers
  hZle _ := le_rfl
  t := intersectionEquation sM C τ
  hSmooth := intersectionEquation_smooth sM C τ hsmooth
  hQuot α := closedRestriction_isQuotient i sM hi I hI (C.inter_isAffine α)
    (intersectionEquation sM C τ α) (intersectionEquation_ideal sM C τ I hideal α) _
    (opensInter_preimage i C.open_ α) _
  hLoc α := by
    apply secPullback_isLocalization_of_image_over j sM hj (C.inter_isAffine α)
    have he := congrArg (fun W ↦ j ''ᵁ W) (opensInter_preimage j C.open_ α)
    exact he.trans ((j.image_preimage_eq_opensRange_inf _).trans
      ((inf_comm _ _).trans
        (intersectionEquation_basicOpen sM C τ j.opensRange hopen α).symm))
  hFace := intersectionEquation_face sM C τ I hideal hsmooth }

lemma hypersurfaceIdeal_complement :
    hypersurfaceIdeal.ideal ⟨complementOpen, complementOpen_isAffine⟩ =
      Ideal.span ({1} : Set (Sec (sProjSpace GenericField 5) complementOpen)) := by
  have hempty : complementOpen_isAffine.fromSpec ⁻¹'
      (hypersurfaceClosed : Set (ProjSpace GenericField 5)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hmem : complementOpen_isAffine.fromSpec p ∈ complementOpen := by
      have hr : complementOpen_isAffine.fromSpec p ∈
          Set.range complementOpen_isAffine.fromSpec := ⟨p, rfl⟩
      exact (congrArg (fun S : Set (ProjSpace GenericField 5) ↦
        complementOpen_isAffine.fromSpec p ∈ S) complementOpen_isAffine.range_fromSpec).mp hr
    exact hp hmem
  change PrimeSpectrum.vanishingIdeal
    (complementOpen_isAffine.fromSpec ⁻¹' (hypersurfaceClosed : Set _)) = _
  exact (congrArg PrimeSpectrum.vanishingIdeal hempty).trans
    (PrimeSpectrum.vanishingIdeal_empty.trans Ideal.span_singleton_one.symm)

def ambientChartSection (k : Fin jacobianAmbientCover.m) :
    Sec (sProjSpace GenericField 5) (jacobianAmbientCover.open_ k) :=
  Fin.cases (1 : Sec (sProjSpace GenericField 5) complementOpen)
    (fun k ↦ jacobianSection ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k)) k

lemma ambientChartSection_smooth (k : Fin jacobianAmbientCover.m) :
    IsSmoothPrincipal GenericField (ambientChartSection k) := by
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · exact ⟨Or.inl isUnit_one⟩
  · exact jacobianSection_smooth ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k)

lemma ambientChartSection_ideal (k : Fin jacobianAmbientCover.m) :
    hypersurfaceIdeal.ideal
      ⟨jacobianAmbientCover.open_ k, jacobianAmbientCover.isAffine k⟩ =
        Ideal.span {ambientChartSection k} := by
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · exact hypersurfaceIdeal_complement
  · exact hypersurfaceIdeal_jacobian ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k)

lemma ambientChartSection_basicOpen (k : Fin jacobianAmbientCover.m) :
    (ProjSpace GenericField 5).basicOpen (ambientChartSection k) =
      jacobianAmbientCover.open_ k ⊓ jU.opensRange := by
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · have h : complementOpen ⊓ jU.opensRange = complementOpen :=
      (congrArg (fun W ↦ complementOpen ⊓ W) (Scheme.Opens.opensRange_ι complementOpen)).trans
        (inf_idem complementOpen)
    exact (Scheme.basicOpen_one (ProjSpace GenericField 5)).trans h.symm
  · exact (jacobianSection_basicOpen
      ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k)).trans
      (congrArg (fun W ↦ jacobianOpen
        ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k) ⊓ W)
        (Scheme.Opens.opensRange_ι complementOpen).symm)

/-- Global smooth divisor data for the actual generic sextic in projective five-space. -/
def hypersurfaceDivisorData : SmoothDivisorData (K := GenericField)
    jU_comp_sP5 iX_comp_sP5 := by
  exact divisorFromAffineCover (sProjSpace GenericField 5) hypersurfaceIdeal
    iX hypersurfaceIdeal.ker_subschemeι jU jU_comp_sP5 iX_comp_sP5
    jacobianAmbientCover ambientChartSection ambientChartSection_smooth
    ambientChartSection_ideal ambientChartSection_basicOpen

/-- Residue of the actual projective hypersurface complement in degree five. -/
def residueX : H_dR sU hU 5 →ₗ[GenericField] H_dR sX hX 4 :=
  hypersurfaceDivisorData.residue hP5 hU hX 4

/-- Top-degree codimension-one pushforward for the generic sextic. -/
def gysinX : H_dR sX hX 8 →ₗ[GenericField] H_dR sP5 hP5 10 :=
  hypersurfaceDivisorData.gysinPushforward hP5 hU hX 8

/-- The hypersurface trace obtained from the ambient projective trace. -/
def traceX : H_dR sX hX 8 →ₗ[GenericField] GenericField :=
  traceP5.toLinearMap.comp gysinX

attribute [irreducible] residueX gysinX traceX

instance : IsOpenImmersion jP5Open := inferInstanceAs (IsOpenImmersion supportOpen.ι)

instance : IsOpenImmersion jUOpenAmbient :=
  inferInstanceAs (IsOpenImmersion ((ProjSpace GenericField 5).homOfLE
    (doubleComplementOpen_eq.le.trans inf_le_right)))

instance : IsOpenImmersion jUOpen :=
  inferInstanceAs (IsOpenImmersion ((ProjSpace GenericField 5).homOfLE
    (doubleComplementOpen_eq.le.trans inf_le_left)))

def supportRestrictedCover : FinAffineCover P5_open where
  m := jacobianAmbientCover.m
  open_ k := jP5Open ⁻¹ᵁ jacobianAmbientCover.open_ k
  isAffine k := by
    apply jP5Open.isAffineOpen_iff_of_isOpenImmersion.mp
    have he : jP5Open ''ᵁ (jP5Open ⁻¹ᵁ jacobianAmbientCover.open_ k) =
        supportOpen ⊓ jacobianAmbientCover.open_ k :=
      (jP5Open.image_preimage_eq_opensRange_inf _).trans
        (congrArg (fun W ↦ W ⊓ jacobianAmbientCover.open_ k)
          (Scheme.Opens.opensRange_ι supportOpen))
    exact he.symm ▸ supportOpen_isAffine.inf (jacobianAmbientCover.isAffine k)
  covers := jP5Open.iSup_preimage_eq_top jacobianAmbientCover.covers

def openChartSection (k : Fin supportRestrictedCover.m) :
    Sec sP5Open (supportRestrictedCover.open_ k) :=
  secPullback (rfl : jP5Open ≫ sProjSpace GenericField 5 = sP5Open) le_rfl
    (ambientChartSection k)

lemma openChartSection_smooth (k : Fin supportRestrictedCover.m) :
    IsSmoothPrincipal GenericField (openChartSection k) :=
  isSmoothPrincipal_of_etale _
    (jP5Open.etale_appLE (jacobianAmbientCover.isAffine k)
      (supportRestrictedCover.isAffine k) le_rfl) (ambientChartSection_smooth k)

lemma jUOpenAmbient_opensRange : jUOpenAmbient.opensRange = jP5Open ⁻¹ᵁ complementOpen := by
  change ((ProjSpace GenericField 5).homOfLE _).opensRange = _
  rw [Scheme.opensRange_homOfLE, doubleComplementOpen_eq, Scheme.Hom.preimage_inf,
    Scheme.Opens.ι_preimage_self, inf_top_eq]
  rfl

lemma openChartSection_ideal (k : Fin supportRestrictedCover.m) :
    iXOpen.ker.ideal ⟨supportRestrictedCover.open_ k, supportRestrictedCover.isAffine k⟩ =
      Ideal.span {openChartSection k} := by
  let W := supportRestrictedCover.open_ k
  have hle : jP5Open ''ᵁ W ≤ jacobianAmbientCover.open_ k :=
    jP5Open.image_preimage_le _
  have hi := hypersurfaceIdeal.ker_subschemeι
  have hk : iXOpen.ker.ideal ⟨W, supportRestrictedCover.isAffine k⟩ =
      hypersurfaceIdeal.ideal
        ⟨jP5Open ''ᵁ W,
          (supportRestrictedCover.isAffine k).image_of_isOpenImmersion jP5Open⟩ :=
    (Scheme.ker_morphismRestrict_ideal iX supportOpen
      ⟨W, supportRestrictedCover.isAffine k⟩).trans
      (congrArg (fun I : (ProjSpace GenericField 5).IdealSheafData ↦ I.ideal
        ⟨jP5Open ''ᵁ W,
          (supportRestrictedCover.isAffine k).image_of_isOpenImmersion jP5Open⟩) hi)
  have hr := ideal_restriction_eq_span (sProjSpace GenericField 5) hypersurfaceIdeal
    (jacobianAmbientCover.isAffine k)
    ((supportRestrictedCover.isAffine k).image_of_isOpenImmersion jP5Open) hle
    (ambientChartSection k) (ambientChartSection_ideal k)
  have ht : secRes (sProjSpace GenericField 5) hle (ambientChartSection k) =
      openChartSection k := by
    change (ProjSpace GenericField 5).presheaf.map (homOfLE hle).op (ambientChartSection k) =
      jP5Open.appLE _ W le_rfl (ambientChartSection k)
    exact congrArg (fun f ↦ f.hom (ambientChartSection k))
      (Scheme.Opens.ι_appLE supportOpen (jacobianAmbientCover.open_ k) W le_rfl).symm
  exact hk.trans (hr.trans (congrArg (fun t ↦ Ideal.span {t}) ht))

lemma openChartSection_basicOpen (k : Fin supportRestrictedCover.m) :
    P5_open.basicOpen (openChartSection k) =
      supportRestrictedCover.open_ k ⊓ jUOpenAmbient.opensRange := by
  have ht : jP5Open.app (jacobianAmbientCover.open_ k) (ambientChartSection k) =
      openChartSection k :=
    congrArg (fun f ↦ f.hom (ambientChartSection k))
      (jP5Open.appLE_eq_app (U := jacobianAmbientCover.open_ k)).symm
  have hb : jP5Open ⁻¹ᵁ (ProjSpace GenericField 5).basicOpen (ambientChartSection k) =
      P5_open.basicOpen (openChartSection k) :=
    (jP5Open.preimage_basicOpen (ambientChartSection k)).trans
      (congrArg P5_open.basicOpen ht)
  have ha : (ProjSpace GenericField 5).basicOpen (ambientChartSection k) =
      jacobianAmbientCover.open_ k ⊓ complementOpen :=
    (ambientChartSection_basicOpen k).trans
      (congrArg (fun W ↦ jacobianAmbientCover.open_ k ⊓ W)
        (Scheme.Opens.opensRange_ι complementOpen))
  have hpre : jP5Open ⁻¹ᵁ (ProjSpace GenericField 5).basicOpen (ambientChartSection k) =
      supportRestrictedCover.open_ k ⊓ jUOpenAmbient.opensRange :=
    (congrArg (fun W ↦ jP5Open ⁻¹ᵁ W) ha).trans
      (congrArg (fun W ↦ supportRestrictedCover.open_ k ⊓ W) jUOpenAmbient_opensRange.symm)
  exact hb.symm.trans hpre

/-- Smooth divisor data after removing the support divisor from the ambient projective space. -/
def hypersurfaceOpenDivisorData : SmoothDivisorData (K := GenericField)
    jUOpenAmbient_comp_sP5Open iXOpen_comp_sP5Open :=
  divisorFromAffineCover sP5Open iXOpen.ker iXOpen rfl jUOpenAmbient
    jUOpenAmbient_comp_sP5Open iXOpen_comp_sP5Open supportRestrictedCover openChartSection
    openChartSection_smooth openChartSection_ideal openChartSection_basicOpen

lemma jUOpen_ambient_square : jUOpen ≫ jU = jUOpenAmbient ≫ jP5Open := by
  change (ProjSpace GenericField 5).homOfLE _ ≫ complementOpen.ι =
    (ProjSpace GenericField 5).homOfLE _ ≫ supportOpen.ι
  rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]

def hypersurfaceRestrictionHom : SmoothDivisorHom
    hypersurfaceDivisorData hypersurfaceOpenDivisorData
    (rfl : jP5Open ≫ sP5 = sP5Open) jUOpen_comp_sU jXOpen_comp_sX where
  hsqU := jUOpen_ambient_square
  hsqZ := iXOpen_jP5Open.symm
  ρ := id
  hρM _ := le_rfl
  hρU k := by
    change jUOpenAmbient ⁻¹ᵁ (jP5Open ⁻¹ᵁ jacobianAmbientCover.open_ k) ≤
      jUOpen ⁻¹ᵁ (jU ⁻¹ᵁ jacobianAmbientCover.open_ k)
    exact (congrArg (fun f ↦ f ⁻¹ᵁ jacobianAmbientCover.open_ k) jUOpen_ambient_square).ge
  hρZ k := by
    change iXOpen ⁻¹ᵁ (jP5Open ⁻¹ᵁ jacobianAmbientCover.open_ k) ≤
      jXOpen ⁻¹ᵁ (iX ⁻¹ᵁ jacobianAmbientCover.open_ k)
    exact (congrArg (fun f ↦ f ⁻¹ᵁ jacobianAmbientCover.open_ k) iXOpen_jP5Open).le
  hUnit {q} α := by
    change Fin (q + 1) → Fin supportRestrictedCover.m at α
    refine ⟨1, ?_⟩
    simp only [Units.val_one, one_mul]
    change ((ProjSpace GenericField 5).presheaf.map
        (homOfLE (opensInter_le jacobianAmbientCover.open_ α 0)).op ≫
      jP5Open.appLE _ _ _).hom (ambientChartSection (α 0)) =
        (jP5Open.appLE _ _ _ ≫ P5_open.presheaf.map
          (homOfLE (opensInter_le supportRestrictedCover.open_ α 0)).op).hom
            (ambientChartSection (α 0))
    have hα : supportRestrictedCover.inter α ≤
        jP5Open ⁻¹ᵁ jacobianAmbientCover.inter α :=
      (opensInter_preimage jP5Open jacobianAmbientCover.open_ α).le
    have hL := jP5Open.map_appLE hα
      (homOfLE (opensInter_le jacobianAmbientCover.open_ α 0)).op
    have hR := jP5Open.appLE_map (le_refl
      (jP5Open ⁻¹ᵁ jacobianAmbientCover.open_ (α 0)))
      (homOfLE (opensInter_le supportRestrictedCover.open_ α 0)).op
    exact congrArg (fun f ↦ f.hom (ambientChartSection (α 0))) (hL.trans hR.symm)

def residueOpen : H_dR sUOpen hUOpen 5 →ₗ[GenericField] H_dR sXOpen hXOpen 4 :=
  hypersurfaceOpenDivisorData.residue hP5Open hUOpen hXOpen 4

attribute [irreducible] residueOpen hypersurfaceRestrictionHom

attribute [local irreducible] H_dR_pullback

lemma residueX_restrict (x : H_dR sU hU (Int.ofNat (4 + 1))) :
    H_dR_pullback jXOpen_comp_sX hXOpen hX (Int.ofNat 4)
        (hypersurfaceDivisorData.residue hP5 hU hX 4 x) =
      hypersurfaceOpenDivisorData.residue hP5Open hUOpen hXOpen 4
        (H_dR_pullback jUOpen_comp_sU hUOpen hU (Int.ofNat (4 + 1)) x) :=
  hypersurfaceRestrictionHom.residue_natural hP5 hU hX hP5Open hUOpen hXOpen 4 x

lemma ideal_comap_appLE {M N : Scheme.{0}} (f : N ⟶ M) [IsOpenImmersion f]
    (I : M.IdealSheafData) {V : M.Opens} {W : N.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ f ⁻¹ᵁ V) :
    (I.ideal ⟨V, hV⟩).map (f.appLE V W h).hom = (I.comap f).ideal ⟨W, hW⟩ := by
  have him : f ''ᵁ W ≤ V := Set.image_subset_iff.mpr h
  have hfac : M.presheaf.map (homOfLE him).op ≫ (f.appIso W).hom = f.appLE V W h := by
    rw [f.appIso_hom', Scheme.Hom.map_appLE]
  let e := (f.appIso W).commRingCatIsoToRingEquiv
  have hr : (f.appLE V W h).hom = e.toRingHom.comp
      (M.presheaf.map (homOfLE him).op).hom :=
    congrArg CommRingCat.Hom.hom hfac.symm
  rw [hr, ← Ideal.map_map]
  have hm := I.map_ideal (U := ⟨f ''ᵁ W, hW.image_of_isOpenImmersion f⟩)
    (V := ⟨V, hV⟩) him
  exact (congrArg (fun J ↦ J.map e.toRingHom) hm).trans
    ((Ideal.map_comap_of_equiv e).trans
      (I.ideal_comap_of_isOpenImmersion f ⟨W, hW⟩).symm)

lemma residueX_exact_at_complement (n : ℕ) (x : H_dR sU hU (Int.ofNat (n + 1))) :
    hypersurfaceDivisorData.residue hP5 hU hX n x = 0 ↔
      ∃ y : H_dR sP5 hP5 (Int.ofNat (n + 1)),
        H_dR_pullback jU_comp_sP5 hU hP5 (Int.ofNat (n + 1)) y = x :=
  hypersurfaceDivisorData.residue_eq_zero_iff hP5 hU hX n x

lemma residueX_exact_at_hypersurface (n : ℕ) (x : H_dR sX hX (Int.ofNat n)) :
    hypersurfaceDivisorData.gysinPushforward hP5 hU hX n x = 0 ↔
      ∃ y : H_dR sU hU (Int.ofNat (n + 1)),
        hypersurfaceDivisorData.residue hP5 hU hX n y = x :=
  hypersurfaceDivisorData.gysinPushforward_eq_zero_iff hP5 hU hX n x

lemma residueOpen_exact_at_complement (n : ℕ)
    (x : H_dR sUOpen hUOpen (Int.ofNat (n + 1))) :
    hypersurfaceOpenDivisorData.residue hP5Open hUOpen hXOpen n x = 0 ↔
      ∃ y : H_dR sP5Open hP5Open (Int.ofNat (n + 1)),
        H_dR_pullback jUOpenAmbient_comp_sP5Open hUOpen hP5Open (Int.ofNat (n + 1)) y = x :=
  hypersurfaceOpenDivisorData.residue_eq_zero_iff hP5Open hUOpen hXOpen n x

lemma residueOpen_exact_at_hypersurface (n : ℕ)
    (x : H_dR sXOpen hXOpen (Int.ofNat n)) :
    hypersurfaceOpenDivisorData.gysinPushforward hP5Open hUOpen hXOpen n x = 0 ↔
      ∃ y : H_dR sUOpen hUOpen (Int.ofNat (n + 1)),
        hypersurfaceOpenDivisorData.residue hP5Open hUOpen hXOpen n y = x :=
  hypersurfaceOpenDivisorData.gysinPushforward_eq_zero_iff hP5Open hUOpen hXOpen n x

end QcrHypersurfaceBridge
