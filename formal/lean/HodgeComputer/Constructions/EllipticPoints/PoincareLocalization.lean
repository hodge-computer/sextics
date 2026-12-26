import HodgeComputer.Constructions.EllipticPoints.PoincareMap
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Residue patches from localizations of polynomial algebras

Localizing the module of forms clears one common denominator. Freeness
of the differentials gives injectivity in each degree.
-/

noncomputable section
namespace EllipticPoints.Poincare
open HodgeComputer.CechDeRham Forms KaehlerDifferential

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B]

theorem clear (f : A) [IsLocalization.Away f B] (p : ℕ) (ω : Ω B p) :
    ∃ n : ℕ, ∃ η : Ω A p, algebraMap A B f ^ n • ω =
      deRhamMap (IsScalarTower.toAlgHom ℂ A B) _ η := by
  have := isLocalizedModule_deRhamModule ℂ A B (Submonoid.powers f) p
  obtain ⟨⟨η,s⟩,hs⟩ := IsLocalizedModule.surj (Submonoid.powers f) (deRhamMapA ℂ A B p) ω
  obtain ⟨n,hn⟩ := s.property
  change f^n = (s : A) at hn
  refine ⟨n,η,?_⟩
  rw [← map_pow,hn,algebraMap_smul]
  exact hs

theorem localized_injective [IsDomain A] [Module.Free A (KaehlerDifferential ℂ A)]
    (f : A) (hf : f ≠ 0) [IsLocalization.Away f B] (p : ℕ) :
    Function.Injective (deRhamMap (IsScalarTower.toAlgHom ℂ A B) p) := by
  have := isLocalizedModule_deRhamModule ℂ A B (Submonoid.powers f) p
  intro x y h
  obtain ⟨s,he⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers f)
    (deRhamMapA ℂ A B p)).mp h
  obtain ⟨n,hn⟩ := s.property
  have hne : (s : A) ≠ 0 := hn ▸ pow_ne_zero n hf
  exact smul_right_injective (Ω A p) hne he

def fromLocalization [IsDomain A] [Module.Free A (KaehlerDifferential ℂ A)]
    (f : A) (δ : Derivation ℂ A A) (hδ : δ f = 1)
    (B : Type) [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
    [IsLocalization.Away f B] : Patch A B where
  f := f
  j := IsScalarTower.toAlgHom ℂ A B
  D := δ
  normal := hδ
  unit := IsLocalization.Away.algebraMap_isUnit f
  inj := localized_injective f (fun h => by rw [h,map_zero] at hδ; exact zero_ne_one hδ)
  fraction := clear f

variable {I : Type} (u : MvPolynomial I ℂ)

def basis : Module.Basis I (Localization.Away u) (KaehlerDifferential ℂ (Localization.Away u)) :=
  letI := Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.Away u) (Submonoid.powers u)
  ((mvPolynomialBasis ℂ I).baseChange (Localization.Away u)).map
    (tensorKaehlerEquivOfFormallyEtale ℂ (MvPolynomial I ℂ) (Localization.Away u))

theorem basis_apply (i : I) :
    basis u i = D ℂ (Localization.Away u) (away ℂ u (MvPolynomial.X i)) := by
  rw [basis,Module.Basis.map_apply,Module.Basis.baseChange_apply,
    mvPolynomialBasis_apply,tensorKaehlerEquivOfFormallyEtale_apply,mapBaseChange_tmul,
    one_smul,map_D]
  rfl

def partialD (i : I) : Derivation ℂ (Localization.Away u) (Localization.Away u) :=
  (basis u).coord i |>.compDer (D ℂ _)

theorem partialD_X [DecidableEq I] (i j : I) :
    partialD u i (away ℂ u (MvPolynomial.X j)) = if j = i then 1 else 0 := by
  change (basis u).coord i (D ℂ _ _) = _
  rw [← basis_apply,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]

end EllipticPoints.Poincare
