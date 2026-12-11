import Proposal.QcrGysinBTGlobalOuterFiber

/-!
# QcrGysinBTGlobalOuterPrism

Consolidated module combining: `QcrGysinBTGlobalOuterSupport`, `QcrGysinBTGlobalOuterGysin`, `QcrGysinBTGlobalOuterPrism`.
-/

set_option autoImplicit false

section

/-!
# Homotopy corrections for the outer support comparison

The two inclusions into a double Čech complex commute with refinement up to
the prism homotopy. Mapping fibers therefore need its off-diagonal correction.

This module is incomplete. The double Čech application below concerns two
covers of the same scheme. It has not been extended to the ambient scheme and
its actual open complement, nor identified with `H_dR_support_equiv`.
`gysinFromDeRhamToAugmentationFiber` consequently lands only in the augmentation
fiber. The requested `globalGysinFromData`, its restriction and MV theorems,
and its global projection formula are not exported here.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber

namespace QcrGysinBTGlobalOuterSupport

variable {K : Type} [CommRing K]

private theorem differential_transport (B : KComplex K) {i j k : ℤ}
    (h : i = j) (e : j + 1 = k) (e' : i + 1 = k) (x : B.obj i) :
    B.dEq e (B.objEq h x) = B.dEq e' x := by
  subst h
  subst e
  rfl

private theorem shift_dEq (C : KComplex K) (k : ℕ) {i j : ℤ}
    (h : i + 1 = j) (x : C.obj (i + k)) :
    (shiftComplex C k).dEq h x = C.dEq (by omega : (i + k) + 1 = j + k) x := by
  subst h
  exact C.objEq_d _ x

private theorem shift_cycle (C : KComplex K) (k : ℕ) (n : ℤ)
    (x : C.obj (n + k)) :
    (shiftComplex C k).d n x = 0 ↔ C.d (n + k) x = 0 := by
  change C.objEq _ (C.d (n + k) x) = 0 ↔ _
  exact (C.objEq _).map_eq_zero_iff

private theorem shift_boundary (C : KComplex K) (k : ℕ) (n : ℤ)
    (x : C.obj (n + k)) :
    x ∈ (shiftComplex C k).boundaries n ↔ x ∈ C.boundaries (n + k) := by
  constructor
  · rintro ⟨y, hy⟩
    change C.obj ((n - 1) + k) at y
    refine ⟨C.objEq (by omega : (n - 1) + k = (n + k) - 1) y, ?_⟩
    rw [differential_transport]
    exact (shift_dEq C k (sub_add_cancel n 1) y).symm.trans hy
  · rintro ⟨y, hy⟩
    refine ⟨C.objEq (by omega : (n + k) - 1 = (n - 1) + k) y, ?_⟩
    rw [shift_dEq, differential_transport]
    exact hy

/-- Cohomology transport for the frozen convention `shiftComplex C k`.
Its degree `n` is the unshifted degree `n+k`. -/
def shiftCohomologyEquiv (C : KComplex K) (k : ℕ) (n : ℤ) :
    (shiftComplex C k).H n ≃ₗ[K] C.H (n + k) := by
  let e : (shiftComplex C k).cycles n ≃ₗ[K] C.cycles (n + k) :=
    { toFun x := ⟨x.1, (shift_cycle C k n x.1).mp x.2⟩
      invFun x := ⟨x.1, (shift_cycle C k n x.1).mpr x.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  apply Submodule.Quotient.equiv _ _ e
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (shift_boundary C k n y.1).mp hy
  · intro hx
    exact ⟨e.symm x, (shift_boundary C k n x.1).mpr hx, e.apply_symm_apply x⟩

/-- Homotopic arrows have isomorphic fibers. For `φ - ψ = dh + hd`, the
correction from `Fib φ` to `Fib ψ` is `(a,b) ↦ (a,b-h(a))`. -/
def fiberHomotopyMap {A B : KComplex K} {φ ψ : KChainMap A B}
    (H : KHomotopy φ ψ) : KChainMap (KComplex.fib φ) (KComplex.fib ψ) where
  f n :=
    { toFun x := (x.1, x.2 - H.h n x.1)
      map_add' x y := Prod.ext rfl (by
        change x.2 + y.2 - H.h n (x.1 + y.1) =
          (x.2 - H.h n x.1) + (y.2 - H.h n y.1)
        rw [map_add]
        abel)
      map_smul' t x := Prod.ext rfl (by
        change t • x.2 - H.h n (t • x.1) = t • (x.2 - H.h n x.1)
        rw [map_smul, smul_sub]) }
  comm n := by
    refine LinearMap.ext fun (x : A.obj n × B.obj (n - 1)) ↦ Prod.ext rfl ?_
    change B.objEq (add_sub_cancel_right n 1).symm
        (ψ.f n x.1 - B.dEq (sub_add_cancel n 1) (x.2 - H.h n x.1)) =
      B.objEq (add_sub_cancel_right n 1).symm
        (φ.f n x.1 - B.dEq (sub_add_cancel n 1) x.2) - H.h (n + 1) (A.d n x.1)
    have he := H.eq n x.1
    rw [sub_eq_iff_eq_add] at he
    rw [he]
    simp only [map_sub, map_add, B.objEq_objEq_apply]
    simp only [KComplex.objEq_refl, LinearEquiv.refl_apply]
    abel

/-- Reverse a chain homotopy without changing the degree transports. -/
def reverseHomotopy {A B : KComplex K} {φ ψ : KChainMap A B}
    (H : KHomotopy φ ψ) : KHomotopy ψ φ where
  h n := -H.h n
  eq n x := by
    change ψ.f n x - φ.f n x =
      B.dEq (sub_add_cancel n 1) (-H.h n x) +
        B.objEq (add_sub_cancel_right n 1) (-H.h (n + 1) (A.d n x))
    rw [map_neg, map_neg, ← neg_add, ← H.eq]
    abel

theorem fiberHomotopyMap_inverse {A B : KComplex K} {φ ψ : KChainMap A B}
    (H : KHomotopy φ ψ) :
    (fiberHomotopyMap (reverseHomotopy H)).comp (fiberHomotopyMap H) =
      KChainMap.id (KComplex.fib φ) := by
  apply KChainMap.ext
  intro n
  apply LinearMap.ext
  intro x
  change (x.1, x.2 - H.h n x.1 - (-H.h n x.1)) = x
  exact Prod.ext rfl (by rw [sub_neg_eq_add, sub_add_cancel])

theorem fiberHomotopyMap_isQuasiIso {A B : KComplex K} {φ ψ : KChainMap A B}
    (H : KHomotopy φ ψ) : (fiberHomotopyMap H).IsQuasiIso := by
  apply isQuasiIso_of_degreewise_bijective
  intro n
  change Function.Bijective (fun x : A.obj n × B.obj (n - 1) ↦
    (x.1, x.2 - H.h n x.1))
  refine ⟨?_, ?_⟩
  · intro x y h
    change (x.1, x.2 - H.h n x.1) = (y.1, y.2 - H.h n y.1) at h
    have ha := congrArg (fun z : A.obj n × B.obj (n - 1) ↦ z.1) h
    have hb := congrArg (fun z : A.obj n × B.obj (n - 1) ↦ z.2) h
    change x.1 = y.1 at ha
    change x.2 - H.h n x.1 = y.2 - H.h n y.1 at hb
    rw [ha] at hb
    exact Prod.ext ha (sub_left_inj.mp hb)
  · intro y
    refine ⟨(y.1, y.2 + H.h n y.1), ?_⟩
    change (y.1, y.2 + H.h n y.1 - H.h n y.1) = y
    exact Prod.ext rfl (add_sub_cancel_right _ _)

/-- A comparison of fibers for a triangle commuting by a specified homotopy. -/
def fiberComparisonOfHomotopy {A B C : KComplex K}
    (f : KChainMap A B) (j : KChainMap B C) (g : KChainMap A C)
    (H : KHomotopy (j.comp f) g) :
    KChainMap (KComplex.fib f) (KComplex.fib g) :=
  (fiberHomotopyMap H).comp
    (KComplex.fibMap (KChainMap.id A) j (by apply KChainMap.ext; intro n; rfl))

theorem fiberComparisonOfHomotopy_isQuasiIso {A B C : KComplex K}
    (f : KChainMap A B) (j : KChainMap B C) (g : KChainMap A C)
    (H : KHomotopy (j.comp f) g) (hj : j.IsQuasiIso) :
    (fiberComparisonOfHomotopy f j g H).IsQuasiIso := by
  apply (fiberHomotopyMap_isQuasiIso H).comp
  apply KComplex.fibMap_isQuasiIso _ _ _ _ hj
  intro n
  rw [KChainMap.mapH_id]
  exact Function.bijective_id

/-- The off-diagonal term is the negative prism homotopy. -/
theorem fiberComparisonOfHomotopy_apply {A B C : KComplex K}
    (f : KChainMap A B) (j : KChainMap B C) (g : KChainMap A C)
    (H : KHomotopy (j.comp f) g) (n : ℤ)
    (x : A.obj n × B.obj (n - 1)) :
    (fiberComparisonOfHomotopy f j g H).f n x =
      (x.1, j.f (n - 1) x.2 - H.h n x.1) := rfl

/-- Naturality holds on complexes when the chosen homotopies themselves commute
with restriction. No passage to a homotopy category is involved. -/
theorem fiberComparisonOfHomotopy_natural
    {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex K}
    (f₁ : KChainMap A₁ B₁) (j₁ : KChainMap B₁ C₁) (g₁ : KChainMap A₁ C₁)
    (H₁ : KHomotopy (j₁.comp f₁) g₁)
    (f₂ : KChainMap A₂ B₂) (j₂ : KChainMap B₂ C₂) (g₂ : KChainMap A₂ C₂)
    (H₂ : KHomotopy (j₂.comp f₂) g₂)
    (a : KChainMap A₁ A₂) (b : KChainMap B₁ B₂) (c : KChainMap C₁ C₂)
    (hf : f₂.comp a = b.comp f₁) (hj : j₂.comp b = c.comp j₁)
    (hg : g₂.comp a = c.comp g₁)
    (hH : ∀ n x, c.f (n - 1) (H₁.h n x) = H₂.h n (a.f n x)) :
    (fiberComparisonOfHomotopy f₂ j₂ g₂ H₂).comp (KComplex.fibMap a b hf) =
      (KComplex.fibMap a c hg).comp (fiberComparisonOfHomotopy f₁ j₁ g₁ H₁) := by
  apply KChainMap.ext
  intro n
  refine LinearMap.ext fun (x : A₁.obj n × B₁.obj (n - 1)) ↦ ?_
  change (a.f n x.1, j₂.f (n - 1) (b.f (n - 1) x.2) - H₂.h n (a.f n x.1)) =
    (a.f n x.1, c.f (n - 1) (j₁.f (n - 1) x.2 - H₁.h n x.1))
  have he := LinearMap.congr_fun (congrArg (fun z ↦ z.f (n - 1)) hj) x.2
  change j₂.f (n - 1) (b.f (n - 1) x.2) = c.f (n - 1) (j₁.f (n - 1) x.2) at he
  rw [map_sub, he, hH]

section RestrictionSystems

variable {L : Type} [DistribLattice L]
variable {A B C : KComplexRestrictionSystem K L}
variable (f : A.Map B) (j : B.Map C) (g : A.Map C)
variable (H : ∀ O, KHomotopy ((j.app O).comp (f.app O)) (g.app O))
variable (hH : ∀ {O T} (h : T ≤ O) n x,
  (C.res h).f (n - 1) ((H O).h n x) = (H T).h n ((A.res h).f n x))

/-- A natural prism gives a strict map of supported restriction systems. -/
def homotopyFiberSystemComparison : f.fiber.Map g.fiber where
  app O := fiberComparisonOfHomotopy (f.app O) (j.app O) (g.app O) (H O)
  comm h := fiberComparisonOfHomotopy_natural _ _ _ _ _ _ _ _ _ _ _
    (f.comm h) (j.comm h) (g.comm h) (hH h)

/-- The corrected fiber comparison gives actual maps of Mayer–Vietoris squares. -/
def homotopyFiberSquareComparison (O₀ O₁ : L) :
    (f.fiber.square O₀ O₁).Map (g.fiber.square O₀ O₁) :=
  (homotopyFiberSystemComparison f j g H hH).squareMap O₀ O₁

theorem homotopyFiberComparison_mv (O₀ O₁ : L)
    (hf : (f.fiber.square O₀ O₁).comparison.IsQuasiIso)
    (hg : (g.fiber.square O₀ O₁).comparison.IsQuasiIso)
    (n : ℤ) (x : (f.fiber.square O₀ O₁).D.H n) :
    (homotopyFiberSquareComparison f j g H hH O₀ O₁).a.mapH (n + 1)
        (QcrGysinBTGlobalEnlargeDet.mayerVietorisConnecting _ hf n x) =
      QcrGysinBTGlobalEnlargeDet.mayerVietorisConnecting _ hg n
        ((homotopyFiberSquareComparison f j g H hH O₀ O₁).d.mapH n x) :=
  QcrGysinBTMVImageSeal.mayerVietorisConnecting_natural
    (homotopyFiberSquareComparison f j g H hH O₀ O₁) hf hg n x

end RestrictionSystems

section DoubleCech

variable {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K))

/-- The augmentation into the double complex in the frozen inner/outer order. -/
def doubleAugmentation (W V : FinAffineCover X) :
    KChainMap (cechDeRhamComplex s W) (doubleCechBicomplex s V W).tot :=
  (doubleCechSwap s W V).comp (doubleCechIncl s W V)

/-- Unlike a componentwise `fibMap`, this comparison includes the prism term. -/
def doubleCechFiberComparison (W V : FinAffineCover X)
    (ρ : Fin V.m → Fin W.m) (hρ : ∀ i, V.open_ i ≤ W.open_ (ρ i)) :
    KChainMap (KComplex.fib (refinementMap s W V ρ hρ))
      (KComplex.fib (doubleAugmentation s W V)) :=
  fiberComparisonOfHomotopy _ _ _ (refinementHomotopy s W V ρ hρ)

theorem doubleCechFiberComparison_isQuasiIso [X.IsSeparated] (W V : FinAffineCover X)
    (ρ : Fin V.m → Fin W.m) (hρ : ∀ i, V.open_ i ≤ W.open_ (ρ i)) :
    (doubleCechFiberComparison s W V ρ hρ).IsQuasiIso :=
  fiberComparisonOfHomotopy_isQuasiIso _ _ _ (refinementHomotopy s W V ρ hρ)
    (doubleCechIncl_isQuasiIso s V W)

/-- A strict triangle would force every positive outer Čech component to vanish.
This is why the prism correction cannot be discarded from the fiber map. -/
theorem doubleCech_triangle_degree_one (W V : FinAffineCover X)
    (ρ : Fin V.m → Fin W.m) (hρ : ∀ i, V.open_ i ≤ W.open_ (ρ i))
    (h : (doubleCechIncl s V W).comp (refinementMap s W V ρ hρ) =
      doubleAugmentation s W V)
    (c : (cechDeRhamBicomplex s W).totObj 1)
    (α : Fin 2 → Fin W.m) (β : Fin 1 → Fin V.m) :
    deRhamSecRes s (inf_le_right : V.inter β ⊓ W.inter α ≤ W.inter α) 0
      (c 0 1 ⟨rfl⟩ α) = 0 := by
  have he := LinearMap.congr_fun (congrArg (fun z ↦ z.f 1) h) c
  have hs := congrArg (fun z : (doubleCechBicomplex s V W).totObj 1 ↦
    z 0 1 ⟨rfl⟩ 0 0 ⟨rfl⟩ β α) he
  change 0 = (-1 : ℤ) ^ (1 * 0) •
    deRhamSecRes s (le_of_eq (inf_comm (a := V.inter β) (b := W.inter α))) 0
    (deRhamSecRes s inf_le_left 0 (c 0 1 ⟨rfl⟩ α)) at hs
  simp only [mul_zero, pow_zero, one_zsmul, deRhamSecRes_comp_apply] at hs
  exact hs.symm

end DoubleCech

section NormalMap

variable {X Z : Scheme} {s : X ⟶ Spec (CommRingCat.of K)}
variable {m k : ℕ} {V : Fin m → X.Opens} {W : Fin k → X.Opens}
variable {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}

/-- The frozen normal map, with the degree-six shift removed on cohomology,
followed by the supported-row roof. The codomain here is the augmentation
fiber; identifying it with canonical supported cohomology is a further step. -/
def gysinToAugmentationFiber (D : CoherentNormalData s V iZ hZ W)
    (hW : OuterConcentrated s V W) (n : ℤ) :
    (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot.H n →ₗ[K]
      (KComplex.fib (outerAugmentation s V W)).H (n + 6) :=
  (supportedRowFiberEquiv s V W hW (n + 6)).toLinearMap.comp
    ((shiftCohomologyEquiv (outerSupportedRow s V W) 6 n).toLinearMap.comp
      ((outerNormalChainMap D).mapH n))

/-- The source cover requires affine inverse images and the covering equation;
these are geometric hypotheses, separate from `CoherentNormalData`. -/
def normalSourceCover
    (haff : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W i))
    (hcov : ⨆ i, iZ ⁻¹ᵁ W i = ⊤) : FinAffineCover Z where
  m := k
  open_ i := iZ ⁻¹ᵁ W i
  isAffine := haff
  covers := hcov

/-- The canonical source version of `gysinToAugmentationFiber`. -/
def gysinFromDeRhamToAugmentationFiber [Z.IsSeparated]
    (D : CoherentNormalData s V iZ hZ W) (hW : OuterConcentrated s V W)
    (haff : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W i))
    (hcov : ⨆ i, iZ ⁻¹ᵁ W i = ⊤) (n : ℕ) :
    H_dR (iZ ≫ s) hZ n →ₗ[K]
      (KComplex.fib (outerAugmentation s V W)).H (n + 6) :=
  (gysinToAugmentationFiber D hW n).comp
    (H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haff hcov) n).symm.toLinearMap

/-- The displacement is uniformly six, including source degree zero. -/
theorem gysinToAugmentationFiber_apply (D : CoherentNormalData s V iZ hZ W)
    (hW : OuterConcentrated s V W) (n : ℤ)
    (x : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot.H n) :
    gysinToAugmentationFiber D hW n x =
      supportedRowFiberEquiv s V W hW (n + 6)
        (shiftCohomologyEquiv (outerSupportedRow s V W) 6 n
          ((outerNormalChainMap D).mapH n x)) := rfl

end NormalMap

end QcrGysinBTGlobalOuterSupport

end

end

section

/-!
# Naturality tools for the outer Gysin construction

The shift convention is the unsigned convention of `shiftComplex`.
The results below concern the augmentation fiber. The comparison with the
actual open complement and the global projection formula are still required.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport

namespace QcrGysinBTGlobalOuterGysin

variable {K : Type} [CommRing K]

/-- Transport of a chain map through a degree equality. -/
theorem chainMap_objEq {A B : KComplex K} (f : KChainMap A B)
    {i j : ℤ} (h : i = j) (x : A.obj i) :
    f.f j (A.objEq h x) = B.objEq h (f.f i x) := by
  subst h
  rfl

/-- Shift a chain map using the frozen unsigned differential convention. -/
def shiftChainMap {A B : KComplex K} (f : KChainMap A B) (k : ℕ) :
    KChainMap (shiftComplex A k) (shiftComplex B k) where
  f n := f.f (n + k)
  comm n := LinearMap.ext fun x ↦ by
    change A.obj (n + k) at x
    change B.objEq _ (B.d (n + k) (f.f (n + k) x)) =
      f.f ((n + 1) + k) (A.objEq _ (A.d (n + k) x))
    rw [chainMap_objEq, f.comm_apply]

/-- Removing the shift on cohomology commutes with every chain map. -/
theorem shiftCohomologyEquiv_natural {A B : KComplex K}
    (f : KChainMap A B) (k : ℕ) (n : ℤ) (x : (shiftComplex A k).H n) :
    shiftCohomologyEquiv B k n ((shiftChainMap f k).mapH n x) =
      f.mapH (n + k) (shiftCohomologyEquiv A k n x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

/-- Extension from a truncated row is natural before taking cohomology. -/
theorem shiftRowIncl_natural {B C : KBicomplex K} (f : KBicomplexHom B C) (k : ℕ) :
    (shiftChainMap f.totMap k).comp (shiftRowIncl B k) =
      (shiftRowIncl C k).comp (f.shiftRow k).totMap := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc n =>
    apply LinearMap.ext
    intro x
    change f.totMap.f _ 0 = 0
    exact map_zero _
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change (shiftRow B k).totObj n at x
    change (fun p q h ↦ f.map p q (shiftRowInclFun B k n x p q h)) =
      shiftRowInclFun C k n (fun p q h ↦ f.map (k + p) q (x p q h))
    funext p q h
    by_cases hp : k ≤ p
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
      erw [shiftRowInclFun_add, shiftRowInclFun_add]
    · erw [shiftRowInclFun_of_lt B k n x p q h hp,
        shiftRowInclFun_of_lt C k n _ p q h hp, map_zero]

section NormalNaturality

variable {X Z : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
variable {m : ℕ} (V : Fin m → X.Opens) (iZ : Z ⟶ X)

/-- Indexed restriction on the source family, without an affineness assumption. -/
def sourceFamilyRestriction {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    KBicomplexHom (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))
      (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ T i)) where
  map a b := QcrGysinBTGlobalSupportEnlarge.familyCechRestriction (iZ ≫ s) _ _ ρ
    (fun i ↦ iZ.preimage_mono (hρ i)) a b
  commH a _ x := funext fun α ↦ deRhamMap_diff _ a (x (ρ ∘ α))
  commV a b x := (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction_diff
    (iZ ≫ s) _ _ ρ (fun i ↦ iZ.preimage_mono (hρ i)) a b x).symm

theorem sourceFamilyComparison_natural {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (sourceFamilyComparison s iZ T).totMap.comp
        (sourceFamilyRestriction s iZ W T ρ hρ).totMap =
      ((sourceSectionsComplex s iZ).outerRefinement W T ρ hρ).totMap.comp
        (sourceFamilyComparison s iZ W).totMap := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).totObj n at x
    funext a b h α
    change deRhamSecRes (iZ ≫ s) _ a (deRhamSecRes (iZ ≫ s) _ a (x a b h (ρ ∘ α))) =
      deRhamSecRes (iZ ≫ s) _ a (deRhamSecRes (iZ ≫ s) _ a (x a b h (ρ ∘ α)))
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

theorem normalTargetOuter_natural {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (((((augSections s V).row 3).total.outerRefinement W T ρ hρ).shiftRow 6).totMap).comp
        (normalTargetOuter s V W).totMap =
      (normalTargetOuter s V T).totMap.comp
        ((normalTarget s V).outerRefinement W T ρ hρ).totMap := by
  apply KChainMap.ext
  intro n
  cases n <;> rfl

variable {s V iZ} {hZ : Nonempty (FinAffineCover Z)}
variable {k : ℕ} {W : Fin k → X.Opens} (D : CoherentNormalData s V iZ hZ W)

/-- The degree-six normal map is strictly natural in the outer family. -/
theorem outerNormalChainMap_natural {l : ℕ} (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (shiftChainMap ((((augSections s V).row 3).total.outerRefinement W T ρ hρ).totMap) 6).comp
        (outerNormalChainMap D) =
      (outerNormalChainMap (D.restrict T)).comp
        (sourceFamilyRestriction s iZ W T ρ hρ).totMap := by
  dsimp only [outerNormalChainMap]
  rw [← KChainMap.comp_assoc, ← KChainMap.comp_assoc, ← KChainMap.comp_assoc,
    shiftRowIncl_natural]
  rw [KChainMap.comp_assoc (shiftRowIncl (((augSections s V).row 3).total.outer T) 6),
    normalTargetOuter_natural]
  simp only [KChainMap.comp_assoc]
  apply congrArg (fun f ↦ (shiftRowIncl (((augSections s V).row 3).total.outer T) 6).comp
    ((normalTargetOuter s V T).totMap.comp f))
  rw [← KChainMap.comp_assoc, ← D.outer_natural, KChainMap.comp_assoc,
    ← sourceFamilyComparison_natural]

/-- Naturality of the normal map after the supported-row roof and shift removal. -/
theorem gysinToAugmentationFiber_natural {l : ℕ} (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i))
    (hW : OuterConcentrated s V W) (hT : OuterConcentrated s V T) (n : ℤ)
    (x : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot.H n) :
    (outerFiberRestriction s V W T ρ hρ).mapH (n + 6)
        (gysinToAugmentationFiber D hW n x) =
      gysinToAugmentationFiber (D.restrict T) hT n
        ((sourceFamilyRestriction s iZ W T ρ hρ).totMap.mapH n x) := by
  unfold gysinToAugmentationFiber
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [supportedRowFiberEquiv_natural s V W T ρ hρ hW hT]
  erw [← shiftCohomologyEquiv_natural
    ((((augSections s V).row 3).total.outerRefinement W T ρ hρ).totMap) 6 n]
  apply congrArg (fun y ↦ supportedRowFiberEquiv s V T hT (n + 6)
    (shiftCohomologyEquiv (outerSupportedRow s V T) 6 n y))
  have h := LinearMap.congr_fun
    (congrArg (fun f ↦ f.mapH n) (outerNormalChainMap_natural D T ρ hρ)) x
  simpa only [KChainMap.mapH_comp, LinearMap.comp_apply] using h

/-- The source restriction agrees with ordinary cover refinement when both
families cover the source scheme. -/
theorem sourceFamilyRestriction_eq_refinement {l : ℕ} (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i))
    (haffW : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W i)) (hcovW : ⨆ i, iZ ⁻¹ᵁ W i = ⊤)
    (haffT : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ T i)) (hcovT : ⨆ i, iZ ⁻¹ᵁ T i = ⊤) :
    (sourceFamilyRestriction s iZ W T ρ hρ).totMap =
      refinementMap (iZ ≫ s) (normalSourceCover haffW hcovW) (normalSourceCover haffT hcovT)
        ρ (fun i ↦ iZ.preimage_mono (hρ i)) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).totObj n at x
    funext a b h α
    exact (refinementMap_apply (iZ ≫ s) (normalSourceCover haffW hcovW)
      (normalSourceCover haffT hcovT) ρ (fun i ↦ iZ.preimage_mono (hρ i))
      n a b h x α).symm

end NormalNaturality

end QcrGysinBTGlobalOuterGysin

end

end

section

/-!
# Actual-complement prism and the global degree-six map

The ambient diagonal-insertion prism is restricted to the complement family.
This avoids imposing affineness on intersections of ambient charts with the
whole complement. The convention is `f - g = dH + Hd`, with fiber correction
`-H`. The resulting roof identifies the augmentation fiber with canonical
supported cohomology and defines `globalGysinFromData`.

Open-restriction naturality, Mayer–Vietoris compatibility, and the global
right-cup projection formula are not established in this module.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport QcrGysinBTGlobalOuterGysin
open scoped BigOperators

attribute [local irreducible] Sec Sec.commRing Sec.algebra

namespace QcrGysinBTGlobalOuterPrism

variable {K : Type} [CommRing K] {X : Scheme}

/-- Refine the inner family of the ambient diagonal double complex.
The outer family is retained; the new inner family need not cover `X`. -/
def diagonalToTail (s : X ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover X)
    {m : ℕ} (V : Fin m → X.Opens) (ρ : Fin m → Fin W.m)
    (hρ : ∀ i, V i ≤ W.open_ (ρ i)) :
    KBicomplexHom (HodgeComputer.CechDeRham.doubleCechBicomplex s W W)
      ((tailSections s V).total.outer W.open_) where
  map r b :=
    { toFun x α p a h β := deRhamSecRes s
        ((le_of_eq (opensInter_inf_left (W.inter α) V β)).trans
          (le_inf (inf_le_right.trans (refinementInter W.open_ V ρ hρ β)) inf_le_left)) p
        (x p a h (ρ ∘ β) α)
      map_add' _ _ := by funext α p a h β; exact map_add _ _ _
      map_smul' t x := by funext α p a h β; exact map_smul _ t _ }
  commH r b x := by
    funext α p a h β
    change deRhamSecRes s _ p (doubleCechDH s W W r b x p a h (ρ ∘ β) α) =
      (familyBicomplex s (fixedFamily V (W.inter α))).totD r
        (fun p a h β ↦ deRhamSecRes s _ p (x p a h (ρ ∘ β) α)) p a h β
    cases p with
    | zero =>
      cases a with
      | zero => have := h.down; omega
      | succ a =>
        erw [KBicomplex.totD_zero_succ]
        change deRhamSecRes s _ 0
          (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val • deRhamSecRes s _ 0
            (x 0 a ⟨by have := h.down; omega⟩ (ρ ∘ β ∘ i.succAbove) α)) =
          ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val • deRhamSecRes s _ 0
            (deRhamSecRes s _ 0
              (x 0 a ⟨by have := h.down; omega⟩ (ρ ∘ β ∘ i.succAbove) α))
        simp only [map_sum, map_zsmul]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        exact (deRhamSecRes_comp_apply s _ _ _ _).trans
          (deRhamSecRes_comp_apply s _ _ _ _).symm
    | succ p =>
      cases a with
      | zero =>
        erw [KBicomplex.totD_succ_zero]
        exact deRhamMap_diff _ p _
      | succ a =>
        erw [KBicomplex.totD_succ_succ]
        change deRhamSecRes s _ (p + 1)
          (deRhamDiff K _ p (x p (a + 1) ⟨by have := h.down; omega⟩ (ρ ∘ β) α) +
            (-1 : ℤ) ^ (p + 1) • ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val •
              deRhamSecRes s _ (p + 1)
                (x (p + 1) a ⟨by have := h.down; omega⟩ (ρ ∘ β ∘ i.succAbove) α)) =
          deRhamDiff K _ p (deRhamSecRes s _ p
            (x p (a + 1) ⟨by have := h.down; omega⟩ (ρ ∘ β) α)) +
            (-1 : ℤ) ^ (p + 1) • ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val •
              deRhamSecRes s _ (p + 1) (deRhamSecRes s _ (p + 1)
                (x (p + 1) a ⟨by have := h.down; omega⟩ (ρ ∘ β ∘ i.succAbove) α))
        simp only [map_add, map_zsmul, map_sum, deRhamMap_diff]
        apply congrArg₂ (· + ·)
        · rfl
        · apply congrArg (fun z ↦ (-1 : ℤ) ^ (p + 1) • z)
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          exact (deRhamSecRes_comp_apply s _ _ _ _).trans
            (deRhamSecRes_comp_apply s _ _ _ _).symm
  commV r b x := by
    funext α p a h β
    change deRhamSecRes s _ p (doubleCechDV s W W r b x p a h (ρ ∘ β) α) =
      (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val •
        (fixedBicomplexRes s V (opensInter_le_face W.open_ α i)).totMap.f r
          (fun p a h β ↦ deRhamSecRes s _ p (x p a h (ρ ∘ β) (α ∘ i.succAbove))))
        p a h β
    erw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    change deRhamSecRes s _ p (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val •
      deRhamSecRes s _ p (x p a h (ρ ∘ β) (α ∘ i.succAbove))) = _
    simp only [map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact (deRhamSecRes_comp_apply s _ _ _ _).trans
      (deRhamSecRes_comp_apply s _ _ _ _).symm

/-- Postcompose an explicit homotopy, retaining its degree transports. -/
def postcomposeHomotopy {A B C : KComplex K} {f g : KChainMap A B}
    (H : KHomotopy f g) (j : KChainMap B C) : KHomotopy (j.comp f) (j.comp g) where
  h n := (j.f (n - 1)).comp (H.h n)
  eq n x := by
    change j.f n (f.f n x) - j.f n (g.f n x) = _
    rw [← map_sub, H.eq, map_add, ← j.comm_dEq, chainMap_objEq]
    rfl

/-- Precomposition also retains the explicit cochain homotopy. -/
def precomposeHomotopy {A B C : KComplex K} {f g : KChainMap B C}
    (H : KHomotopy f g) (j : KChainMap A B) : KHomotopy (f.comp j) (g.comp j) where
  h n := (H.h n).comp (j.f n)
  eq n x := by
    change f.f n (j.f n x) - g.f n (j.f n x) = _
    rw [H.eq, j.comm_apply]
    rfl

/-- Indexed restriction between arbitrary finite open families. -/
def familyRestriction (s : X ⟶ Spec (CommRingCat.of K)) {k l : ℕ}
    (W : Fin k → X.Opens) (T : Fin l → X.Opens) (ρ : Fin l → Fin k)
    (hρ : ∀ i, T i ≤ W (ρ i)) :
    KBicomplexHom (familyBicomplex s W) (familyBicomplex s T) where
  map := QcrGysinBTGlobalSupportEnlarge.familyCechRestriction s W T ρ hρ
  commH a _ x := funext fun α ↦ deRhamMap_diff _ a (x (ρ ∘ α))
  commV a b x := (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction_diff
    s W T ρ hρ a b x).symm

variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)

/-- Augment a complement-family cochain in outer degree zero. -/
def verticalAugmentationLin {k : ℕ} (W : Fin k → X.Opens) (r : ℕ) :
    (familyBicomplex s V).totObj r →ₗ[K]
      ((tailSections s V).total.outer W).obj r 0 where
  toFun x α := (familyRestriction s V (fixedFamily V (opensInter W α)) id
    (fun _ ↦ inf_le_right)).totMap.f r x
  map_add' x y := funext fun _ ↦ map_add _ x y
  map_smul' t x := funext fun _ ↦ map_smul _ t x

/-- Vertical inclusion into the double complex of the actual ambient families. -/
def verticalAugmentation {k : ℕ} (W : Fin k → X.Opens) :
    KChainMap (familyBicomplex s V).tot (outerTail s V W) :=
  ((tailSections s V).total.outer W).augToTot
    (fun r ↦ (familyBicomplex s V).totObj r)
    (fun r ↦ (familyBicomplex s V).totD r)
    (fun r ↦ (familyBicomplex s V).totD_comp_totD r)
    (verticalAugmentationLin s V W)
    (fun r ↦ by
      apply LinearMap.ext
      intro x
      funext α
      exact (familyRestriction s V (fixedFamily V (opensInter W α)) id
        (fun _ ↦ inf_le_right)).totMap.comm_apply r x)
    (fun r ↦ by
      apply LinearMap.ext
      intro x
      funext α p a h β
      change (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
        (fixedBicomplexRes s V (opensInter_le_face W α i)).totMap.f r
          ((familyRestriction s V (fixedFamily V (opensInter W (α ∘ i.succAbove)))
            id (fun _ ↦ inf_le_right)).totMap.f r x)) p a h β = 0
      simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one,
        pow_one, neg_smul, one_zsmul]
      repeat' erw [Pi.add_apply]
      repeat' erw [Pi.neg_apply]
      change deRhamSecRes s _ p (deRhamSecRes s _ p (x p a h β)) +
        -(deRhamSecRes s _ p (deRhamSecRes s _ p (x p a h β))) = 0
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, add_neg_cancel])

private theorem mixedInter {k a b : ℕ} (W : Fin k → X.Opens)
    (α : Fin (b + 1) → Fin k) (β : Fin (a + 1) → Fin m) :
    opensInter (fixedFamily W (opensInter V β)) α =
      opensInter (fixedFamily V (opensInter W α)) β := by
  change opensInter (fun i ↦ opensInter V β ⊓ W i) α =
    opensInter (fun i ↦ opensInter W α ⊓ V i) β
  rw [opensInter_inf_left, opensInter_inf_left, inf_comm]

private theorem resEq_injective {U T : X.Opens} (e : U = T) (p : ℕ) :
    Function.Injective (deRhamSecRes s (le_of_eq e) p) := by
  intro x y h
  have he := congrArg (deRhamSecRes s (le_of_eq e.symm) p) h
  simpa only [deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply] using he

/-- One inner coefficient, viewed as an outer Čech cochain on its affine open. -/
def outerComponent {k : ℕ} (W : Fin k → X.Opens) (r b p a : ℕ)
    (h : PLift (p + a = r)) (β : Fin (a + 1) → Fin m) :
    ((tailSections s V).total.outer W).obj r b →ₗ[K]
      cechObj s (fixedFamily W (opensInter V β)) p b where
  toFun y α := deRhamSecRes s (le_of_eq (mixedInter V W α β)) p (y α p a h β)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' t _x := funext fun _ ↦ map_smul _ t _

private theorem outerComponent_delta {k : ℕ} (W : Fin k → X.Opens)
    (r b p a : ℕ) (h : PLift (p + a = r)) (β : Fin (a + 1) → Fin m)
    (y : ((tailSections s V).total.outer W).obj r b) :
    outerComponent s V W r (b + 1) p a h β
        (((tailSections s V).total.outer W).dV r b y) =
      cechDiff s (fixedFamily W (opensInter V β)) p b
        (outerComponent s V W r b p a h β y) := by
  funext α
  change deRhamSecRes s _ p ((∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val •
    (fixedBicomplexRes s V (opensInter_le_face W α i)).totMap.f r
      (y (α ∘ i.succAbove))) p a h β) = _
  erw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  change deRhamSecRes s _ p (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val •
      deRhamSecRes s _ p (y (α ∘ i.succAbove) p a h β)) =
    ∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val • deRhamSecRes s _ p
      (deRhamSecRes s _ p (y (α ∘ i.succAbove) p a h β))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  congr 1
  exact (deRhamSecRes_comp_apply s _ _ _ _).trans
    (deRhamSecRes_comp_apply s _ _ _ _).symm

private theorem outerComponent_aug {k : ℕ} (W : Fin k → X.Opens)
    (r p a : ℕ) (h : PLift (p + a = r)) (β : Fin (a + 1) → Fin m)
    (x : (familyBicomplex s V).totObj r) :
    outerComponent s V W r 0 p a h β (verticalAugmentationLin s V W r x) =
      cechAug s (fixedFamily W (opensInter V β)) (opensInter V β)
        (fun _ ↦ inf_le_left) p (x p a h β) := by
  funext α
  change deRhamSecRes s _ p (deRhamSecRes s _ p (x p a h β)) =
    deRhamSecRes s _ p (x p a h β)
  exact deRhamSecRes_comp_apply s _ _ _ _

private theorem outerComponent_detects {k : ℕ} (W : Fin k → X.Opens) (r b : ℕ)
    (x y : ((tailSections s V).total.outer W).obj r b)
    (h : ∀ p a e β, outerComponent s V W r b p a e β x =
      outerComponent s V W r b p a e β y) : x = y := by
  funext α p a e β
  apply resEq_injective s (mixedInter V W α β) p
  exact congrFun (h p a e β) α

/-- The vertical augmentation is a quasi-isomorphism for affine complement
pieces and an affine ambient cover. The complement is allowed to be proper. -/
theorem verticalAugmentation_isQuasiIso [X.IsSeparated]
    (hV : ∀ i, IsAffineOpen (V i)) (W : FinAffineCover X) :
    (verticalAugmentation s V W.open_).IsQuasiIso := by
  have hex : ∀ p a (β : Fin (a + 1) → Fin m),
      CechAugExact s (fixedFamily W.open_ (opensInter V β))
        (opensInter V β) (fun _ ↦ inf_le_left) p := fun p _ β ↦
    fixedAugExact_of_affine s W.open_ p (IsAffineOpen.iInf fun i ↦ hV (β i))
      W.isAffine W.covers le_top
  refine ((tailSections s V).total.outer W.open_).augToTot_isQuasiIso
    (fun r ↦ (familyBicomplex s V).totObj r)
    (fun r ↦ (familyBicomplex s V).totD r)
    (fun r ↦ (familyBicomplex s V).totD_comp_totD r)
    (verticalAugmentationLin s V W.open_) _ _ ?_ ?_ ?_
  · intro r x y hxy
    funext p a e β
    apply (hex p a β).inj
    have he := congrArg (outerComponent s V W.open_ r 0 p a e β) hxy
    rw [outerComponent_aug, outerComponent_aug] at he
    exact he
  · intro r y hy
    have hpt : ∀ p a (e : PLift (p + a = r)) (β : Fin (a + 1) → Fin m),
        ∃ x : deRhamSec s (opensInter V β) p,
          cechAug s (fixedFamily W.open_ (opensInter V β)) (opensInter V β)
            (fun _ ↦ inf_le_left) p x =
              outerComponent s V W.open_ r 0 p a e β y := by
      intro p a e β
      apply (hex p a β).exact0
      rw [← outerComponent_delta, hy, map_zero]
    choose c hc using hpt
    refine ⟨c, ?_⟩
    apply outerComponent_detects s V W.open_ r 0
    intro p a e β
    exact (outerComponent_aug s V W.open_ r p a e β c).trans (hc p a e β)
  · intro r b y hy
    have hpt : ∀ p a (e : PLift (p + a = r)) (β : Fin (a + 1) → Fin m),
        ∃ z : cechObj s (fixedFamily W.open_ (opensInter V β)) p b,
          cechDiff s (fixedFamily W.open_ (opensInter V β)) p b z =
            outerComponent s V W.open_ r (b + 1) p a e β y := by
      intro p a e β
      apply (hex p a β).exactSucc b
      rw [← outerComponent_delta, hy, map_zero]
    choose z hz using hpt
    let lift : ((tailSections s V).total.outer W.open_).obj r b :=
      fun α p a e β ↦ deRhamSecRes s (le_of_eq (mixedInter V W.open_ α β).symm) p
        (z p a e β α)
    have hl : ∀ p a e β, outerComponent s V W.open_ r b p a e β lift = z p a e β := by
      intro p a e β
      funext α
      change deRhamSecRes s _ p (deRhamSecRes s _ p (z p a e β α)) = z p a e β α
      rw [deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply]
    refine ⟨lift, ?_⟩
    apply outerComponent_detects s V W.open_ r (b + 1)
    intro p a e β
    rw [outerComponent_delta, hl]
    exact hz p a e β

variable (W : FinAffineCover X) (ρ : Fin m → Fin W.m)
variable (hρ : ∀ i, V i ≤ W.open_ (ρ i))

/-- Restriction from the ambient cover to the chosen complement family. -/
def ambientToComplement :
    KChainMap ((ambientSections s).outer W.open_).tot (familyBicomplex s V).tot :=
  (familyRestriction s W.open_ V ρ hρ).totMap.comp (ambientCoverComparison s W).totMap

/-- The vertical endpoint is the complement restriction followed by augmentation. -/
theorem diagonalToTail_vertical :
    (diagonalToTail s W V ρ hρ).totMap.comp
        ((doubleCechIncl s W W).comp (ambientCoverComparison s W).totMap) =
      (verticalAugmentation s V W.open_).comp (ambientToComplement s V W ρ hρ) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change ((ambientSections s).outer W.open_).totObj n at x
    funext r b e α p a h β
    cases b with
    | zero =>
      have hr : r = n := by have := e.down; omega
      subst r
      change deRhamSecRes s _ p (deRhamSecRes s _ p (x p a h (ρ ∘ β))) =
        deRhamSecRes s _ p (deRhamSecRes s _ p (x p a h (ρ ∘ β)))
      exact (deRhamSecRes_comp_apply s _ _ _ _).trans
        (deRhamSecRes_comp_apply s _ _ _ _).symm
    | succ b =>
      change deRhamSecRes s _ p 0 = 0
      exact map_zero _

/-- The horizontal endpoint is precisely the frozen outer augmentation. -/
theorem diagonalToTail_horizontal :
    (diagonalToTail s W V ρ hρ).totMap.comp
        (((doubleCechSwap s W W).comp (doubleCechIncl s W W)).comp
          (ambientCoverComparison s W).totMap) = outerAugmentation s V W.open_ := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change ((ambientSections s).outer W.open_).totObj n at x
    funext r b e α p a h β
    cases a with
    | zero =>
      have hr : r = p := by have := h.down; omega
      subst r
      have hn : p + b = n := e.down
      subst n
      change deRhamSecRes s _ p ((-1 : ℤ) ^ (b * 0) •
        deRhamSecRes s _ p (deRhamSecRes s _ p (x p b e α))) =
          deRhamSecRes s _ p (x p b e α)
      rw [mul_zero, pow_zero, one_zsmul]
      exact (deRhamSecRes_comp_apply s _ _ _ _).trans
        (deRhamSecRes_comp_apply s _ _ _ _)
    | succ a =>
      change deRhamSecRes s _ p ((-1 : ℤ) ^ (b * (a + 1)) •
        deRhamSecRes s _ p 0) = 0
      rw [map_zero, smul_zero, map_zero]

attribute [local irreducible] diagonalToTail verticalAugmentation ambientToComplement

/-- An explicit mixed double-Čech prism from the actual complement family.
It is the ambient diagonal-insertion homotopy restricted in the inner index. -/
def doubleCechPrismHomotopy :
    KHomotopy ((verticalAugmentation s V W.open_).comp
      (ambientToComplement s V W ρ hρ)) (outerAugmentation s V W.open_) where
  h n := ((diagonalToTail s W V ρ hρ).totMap.f (n - 1)).comp
    (((refinementHomotopy s W W id (fun _ ↦ le_refl _)).h n).comp
      ((ambientCoverComparison s W).totMap.f n))
  eq n x := by
    let H := precomposeHomotopy
      (postcomposeHomotopy (refinementHomotopy s W W id (fun _ ↦ le_refl _))
        (diagonalToTail s W V ρ hρ).totMap) (ambientCoverComparison s W).totMap
    have hl : (diagonalToTail s W V ρ hρ).totMap.comp
        (((doubleCechIncl s W W).comp
          (refinementMap s W W id (fun _ ↦ le_refl _))).comp
            (ambientCoverComparison s W).totMap) =
        (verticalAugmentation s V W.open_).comp (ambientToComplement s V W ρ hρ) := by
      erw [refinementMap_id, KChainMap.comp_id, diagonalToTail_vertical]
    have he := congrArg₂
      (fun f g : KChainMap ((ambientSections s).outer W.open_).tot (outerTail s V W.open_) ↦
        f.f n x - g.f n x) hl (diagonalToTail_horizontal s V W ρ hρ)
    exact he.symm.trans (H.eq n x)

end QcrGysinBTGlobalOuterPrism

namespace QcrGysinBTGlobalOuterPrism

variable {K : Type} [CommRing K]

private theorem openPullback_bijective {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) (U W : X.Opens) (hWU : W ≤ U)
    {T : U.toScheme.Opens} (e : T = U.ι ⁻¹ᵁ W) (h : T ≤ U.ι ⁻¹ᵁ W) (p : ℕ) :
    Function.Bijective (deRhamMap (secPullback (f := U.ι) (sY := s) rfl h) p) := by
  subst T
  exact deRhamMap_openImmersion_bijective s U W hWU p

variable {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
variable {m : ℕ} (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U)
variable (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)

/-- The chosen ambient family, realized as a cover of the actual open complement. -/
abbrev complementCover : FinAffineCover U.toScheme :=
  FinAffineCover.ofOpensFamily V hVle hV hcov

/-- Move complement-family forms to forms on the actual open subscheme. -/
def familyComplementPullback :
    KBicomplexHom (familyBicomplex s V)
      (cechDeRhamBicomplex (U.ι ≫ s) (complementCover U V hVle hV hcov)) where
  map p q := LinearMap.pi fun (β : Fin (q + 1) → Fin m) ↦
    (deRhamMap (secPullback (f := U.ι) (sY := s) rfl
      (preimageInter U.ι V β).le) p).comp (LinearMap.proj β)
  commH p _ x := funext fun β ↦ deRhamMap_diff _ p (x β)
  commV p q x := (QcrGysinBTGlobalEnlargeDet.familyCechPullback_diff
    (g := U.ι) rfl V (complementCover U V hVle hV hcov).open_ id
      (fun _ ↦ le_refl _) p q x).symm

include hVle in
private theorem complementCoefficient_bijective (p q : ℕ)
    (β : Fin (q + 1) → Fin m) :
    Function.Bijective (deRhamMap (secPullback (f := U.ι) (sY := s) rfl
      (preimageInter U.ι V β).le) p) :=
  openPullback_bijective s U (opensInter V β)
    ((opensInter_le V β 0).trans (hVle (β 0))) (preimageInter U.ι V β) _ p

/-- Pullback along an open immersion is an isomorphism on these cochains. -/
theorem familyComplementPullback_isQuasiIso :
    (familyComplementPullback s U V hVle hV hcov).totMap.IsQuasiIso := by
  apply isQuasiIso_of_degreewise_bijective
  intro z
  cases z with
  | negSucc _ =>
    exact ⟨fun x y _ ↦ Subsingleton.elim (α := PUnit) x y,
      fun y ↦ ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩
  | ofNat n =>
    constructor
    · intro x y he
      change (familyBicomplex s V).totObj n at x y
      funext p q e β
      apply (complementCoefficient_bijective s U V hVle p q β).1
      exact congrFun (congrFun (congrFun (congrFun he p) q) e) β
    · intro y
      change (cechDeRhamBicomplex (U.ι ≫ s) (complementCover U V hVle hV hcov)).totObj n at y
      have hp : ∀ p q (e : PLift (p + q = n)) β,
          ∃ x : deRhamSec s (opensInter V β) p,
            deRhamMap (secPullback (f := U.ι) (sY := s) rfl
              (preimageInter U.ι V β).le) p x = y p q e β :=
        fun p q e β ↦ (complementCoefficient_bijective s U V hVle p q β).2 (y p q e β)
      choose x hx using hp
      exact ⟨x, funext fun p ↦ funext fun q ↦ funext fun e ↦ funext fun β ↦ hx p q e β⟩

variable (W : FinAffineCover X) (ρ : Fin m → Fin W.m)
variable (hρ : ∀ i, V i ≤ W.open_ (ρ i))

section ComplementSquare

attribute [local semireducible] Sec Sec.commRing Sec.algebra

private theorem complement_pullback_square :
    (pullbackChainMap (f := U.ι) (sY := s) rfl
      (complementCover U V hVle hV hcov) W ρ (fun i ↦ U.ι.preimage_mono (hρ i))).comp
        (ambientCoverComparison s W).totMap =
      (familyComplementPullback s U V hVle hV hcov).totMap.comp
        (ambientToComplement s V W ρ hρ) := by
  unfold ambientToComplement
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change ((ambientSections s).outer W.open_).totObj n at x
    funext p q e β
    change Fin (q + 1) → Fin m at β
    change deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) p
        (x p q e (ρ ∘ β)) =
      deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) p
        (deRhamSecRes s _ p (x p q e (ρ ∘ β)))
    erw [← deRhamMap_comp_apply]
    apply congrArg (fun φ ↦ deRhamMap φ p (x p q e (ρ ∘ β)))
    apply AlgHom.ext
    intro a
    change (U.ι.appLE _ _ _).hom a =
      (X.presheaf.map (homOfLE (refinementInter W.open_ V ρ hρ β)).op ≫
        U.ι.appLE _ _ _).hom a
    erw [Scheme.Hom.map_appLE]

end ComplementSquare

/-- The family mapping fiber maps to the support complex of the actual open. -/
def complementFiberComparison :
    KChainMap (KComplex.fib (ambientToComplement s V W ρ hρ))
      (supportComplex (j := U.ι) (sX := s) rfl W (complementCover U V hVle hV hcov)
        ρ (fun i ↦ U.ι.preimage_mono (hρ i))) :=
  KComplex.fibMap (ambientCoverComparison s W).totMap
    (familyComplementPullback s U V hVle hV hcov).totMap
    (complement_pullback_square s U V hVle hV hcov W ρ hρ)

theorem complementFiberComparison_isQuasiIso :
    (complementFiberComparison s U V hVle hV hcov W ρ hρ).IsQuasiIso :=
  KComplex.fibMap_isQuasiIso _ _ _ (ambientCoverComparison_isQuasiIso s W)
    (familyComplementPullback_isQuasiIso s U V hVle hV hcov)

variable [X.IsSeparated]

/-- The prism-corrected arrow into the outer augmentation fiber. -/
def augmentationPrismComparison :
    KChainMap (KComplex.fib (ambientToComplement s V W ρ hρ))
      (KComplex.fib (outerAugmentation s V W.open_)) :=
  fiberComparisonOfHomotopy _ _ _ (doubleCechPrismHomotopy s V W ρ hρ)

include hV in
theorem augmentationPrismComparison_isQuasiIso :
    (augmentationPrismComparison s V W ρ hρ).IsQuasiIso :=
  fiberComparisonOfHomotopy_isQuasiIso _ _ _
    (doubleCechPrismHomotopy s V W ρ hρ) (verticalAugmentation_isQuasiIso s V hV W)

omit [X.IsSeparated] in
/-- The off-diagonal correction has the negative prism sign. -/
theorem augmentationPrismComparison_apply (n : ℤ)
    (x : ((ambientSections s).outer W.open_).tot.obj n ×
      (familyBicomplex s V).tot.obj (n - 1)) :
    (augmentationPrismComparison s V W ρ hρ).f n x =
      (x.1, (verticalAugmentation s V W.open_).f (n - 1) x.2 -
        (doubleCechPrismHomotopy s V W ρ hρ).h n x.1) := rfl

/-- Identify the frozen augmentation fiber with canonical supported cohomology
for the actual open complement `U`. The inverse prism roof retains `-H`. -/
def augmentationFiberToSupportEquiv
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)) (n : ℤ) :
    (KComplex.fib (outerAugmentation s V W.open_)).H n ≃ₗ[K]
      H_dR_support (j := U.ι) (sX := s) rfl hX hU n :=
  ((augmentationPrismComparison_isQuasiIso s V hV W ρ hρ).equiv n).symm.trans
    (((complementFiberComparison_isQuasiIso s U V hVle hV hcov W ρ hρ).equiv n).trans
      (H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU W
        (complementCover U V hVle hV hcov) ρ (fun i ↦ U.ι.preimage_mono (hρ i)) n))

/-- The degree-six normal map, now landing in actual supported de Rham cohomology. -/
def globalGysinFromData {Z : Scheme} [Z.IsSeparated] {iZ : Z ⟶ X}
    {hZ : Nonempty (FinAffineCover Z)}
    (D : CoherentNormalData s V iZ hZ W.open_)
    (hW : OuterConcentrated s V W.open_)
    (haff : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W.open_ i))
    (hZcov : ⨆ i, iZ ⁻¹ᵁ W.open_ i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)) (n : ℕ) :
    H_dR (iZ ≫ s) hZ n →ₗ[K] H_dR_support (j := U.ι) (sX := s) rfl hX hU (n + 6) :=
  (augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU (n + 6)).toLinearMap.comp
    (gysinFromDeRhamToAugmentationFiber D hW haff hZcov n)

end QcrGysinBTGlobalOuterPrism

end

end
