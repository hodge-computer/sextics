import Proposal.QcrGysinBTGlobalOuterFiber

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

set_option autoImplicit false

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
