import Proposal.GeometricMarkedRelativeResidue
import Mathlib.RingTheory.Unramified.Basic

/-! Changing the coefficient ring by a quotient on the actual Čech complex of relative forms. -/

noncomputable section
namespace CycleQ2RelativeCoefficientQuotient
open CycleQ2MarkedRelativeResidue.OverRing (relative)
open HodgeComputer.CechDeRham
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
  [Algebra A B] [Algebra R B] [IsScalarTower R A B]

theorem relative_bijective_of_formallyUnramified [Algebra.FormallyUnramified R A] (n : ℕ) :
    Function.Bijective (relative (A := B) R A n) := by
  have hi : Function.Injective (KaehlerDifferential.map R A B B) := by
    apply LinearMap.ker_eq_bot.mp
    rw [← KaehlerDifferential.range_mapBaseChange]
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  let f := LinearEquiv.ofBijective (KaehlerDifferential.map R A B B)
    ⟨hi, KaehlerDifferential.map_surjective R A B⟩
  exact ⟨exteriorPower.map_injective (n := n) f.symm.toLinearMap (by apply LinearMap.ext; intro a; exact f.symm_apply_apply a),
    exteriorPower.map_surjective (n := n) f.surjective⟩

theorem relative_bijective_of_surjective (h : Function.Surjective (algebraMap R A)) (n : ℕ) :
    Function.Bijective (relative (A := B) R A n) := by
  let : Algebra.FormallyUnramified R A :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId R A) h
  exact relative_bijective_of_formallyUnramified n

private theorem underlying (n : ℕ) (v : deRhamModule R B n) :
    (relative R A n v).val = ExteriorAlgebra.map (KaehlerDifferential.map R A B B) v.val := by
  let f := KaehlerDifferential.map R A B B
  have h : (Submodule.subtype _) ∘ₗ (exteriorPower.map n f) =
      (ExteriorAlgebra.map f).toLinearMap ∘ₗ (Submodule.subtype _) := by
    apply exteriorPower.linearMap_ext
    ext t
    simp [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def]
  exact LinearMap.congr_fun h v

variable {C : Type} [CommRing C] [Algebra R C] [Algebra A C] [IsScalarTower R A C]

/-- Naturality in the algebra of sections when the constants change. -/
theorem relative_map (g : B →ₐ[A] C) (n : ℕ) (v : deRhamModule R B n) :
    relative R A n (deRhamMap (g.restrictScalars R) n v) =
      deRhamMap g n (relative R A n v) := by
  let b := KaehlerDifferential.map R A B B
  let c := KaehlerDifferential.map R A C C
  have h (ω : Ω[B⁄R]) : c (kaehlerMap (g.restrictScalars R) ω) = kaehlerMap g (b ω) := by
    have hm : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨x, rfl⟩
      simp only [b, c, kaehlerMap_D, KaehlerDifferential.map_D]
      rfl
    · simp
    · intro x y _ _ hx hy; simp only [map_add, hx, hy]
    · intro x w _ hw; simp only [kaehlerMap_smul, map_smul, hw]; rfl
  have e (x : DeRhamAlg R B) :
      ExteriorAlgebra.map c (deRhamAlgMap (g.restrictScalars R) x) =
        deRhamAlgMap g (ExteriorAlgebra.map b x) := by
    induction x using ExteriorAlgebra.induction with
    | algebraMap z => simp
    | ι w => simp only [deRhamAlgMap_ι, ExteriorAlgebra.map_apply_ι, h]
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x y hx hy => simp only [map_mul, hx, hy]
  apply Subtype.ext
  rw [underlying]
  change ExteriorAlgebra.map c (deRhamAlgMap (g.restrictScalars R) v.val) =
    deRhamAlgMap g (relative R A n v).val
  rw [underlying]
  exact e v.val

section Sections
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
variable {R A : Type} [CommRing R] [CommRing A] (a : R →+* A)
  {X : Scheme} (s : X ⟶ Spec (CommRingCat.of A)) (W : X.Opens)

theorem section_scalars :
    secStrHom (s ≫ Spec.map (CommRingCat.ofHom a)) W = (secStrHom s W).comp a := by
  apply congrArg CommRingCat.Hom.hom
  change (Scheme.ΓSpecIso _).inv ≫ _ = CommRingCat.ofHom a ≫ (Scheme.ΓSpecIso _).inv ≫ _
  rw [Scheme.ΓSpecIso_inv_naturality_assoc]
  congr 1

/-- Relative forms on each scheme open are unchanged on replacing the
coefficient ring by a quotient through which the structure morphism factors. -/
def quotientForms (ha : Function.Surjective a) (n : ℕ) :
    deRhamSec (s ≫ Spec.map (CommRingCat.ofHom a)) W n ≃+ deRhamSec s W n := by
  letI : Algebra R A := a.toAlgebra
  letI : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let : IsScalarTower R A (Sec s W) := IsScalarTower.of_algebraMap_eq' (section_scalars a s W)
  exact (LinearEquiv.ofBijective _ (relative_bijective_of_surjective (B := Sec s W) (A := A) (R := R) ha n)).toAddEquiv

variable {U V : X.Opens} (h : U ≤ V)
theorem quotientForms_res (ha : Function.Surjective a) (n : ℕ)
    (v : deRhamSec (s ≫ Spec.map (CommRingCat.ofHom a)) V n) :
    quotientForms a s U ha n (deRhamSecRes _ h n v) =
      deRhamSecRes s h n (quotientForms a s V ha n v) := by
  let : Algebra R A := a.toAlgebra
  let : Algebra R (Sec s V) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) V
  let : Algebra R (Sec s U) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) U
  let : IsScalarTower R A (Sec s V) := IsScalarTower.of_algebraMap_eq' (section_scalars a s V)
  let : IsScalarTower R A (Sec s U) := IsScalarTower.of_algebraMap_eq' (section_scalars a s U)
  exact relative_map (R := R) (secRes s h) n v

variable {m : ℕ} (opens : Fin m → X.Opens) (ha : Function.Surjective a)

def quotientRow (p q : ℕ) (v : cechObj (s ≫ Spec.map (CommRingCat.ofHom a)) opens p q) :
    cechObj s opens p q :=
  fun α => quotientForms a s (opensInter opens α) ha p (v α)

theorem quotientRow_differential (p q : ℕ) (v : cechObj (s ≫ Spec.map (CommRingCat.ofHom a)) opens p q) :
    cechDiff s opens p q (quotientRow a s opens ha p q v) =
      quotientRow a s opens ha p (q+1) (cechDiff _ opens p q v) := by
  funext α
  change (∑ k : Fin (q+2), (-1 : ℤ)^k.val • deRhamSecRes s (opensInter_le_face opens α k) p
      (quotientForms a s _ ha p (v (α ∘ k.succAbove)))) =
    quotientForms a s _ ha p (∑ k : Fin (q+2), (-1 : ℤ)^k.val •
      deRhamSecRes _ (opensInter_le_face opens α k) p (v (α ∘ k.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, quotientForms_res]

theorem quotientRow_bijective (p q : ℕ) :
    Function.Bijective (quotientRow a s opens ha p q) := by
  constructor
  · intro x y h
    funext α
    exact (quotientForms a s _ ha p).injective (congrFun h α)
  · intro y
    refine ⟨fun α => (quotientForms a s _ ha p).symm (y α), ?_⟩
    exact funext fun α => (quotientForms a s _ ha p).apply_symm_apply (y α)

/-- Changing to a quotient ring of constants preserves and reflects Čech boundaries. -/
theorem quotientRow_boundary_iff (p q : ℕ)
    (v : cechObj (s ≫ Spec.map (CommRingCat.ofHom a)) opens p (q+1)) :
    (∃ x, cechDiff s opens p q x = quotientRow a s opens ha p (q+1) v) ↔
      ∃ y, cechDiff _ opens p q y = v := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := (quotientRow_bijective a s opens ha p q).surjective x
    rw [quotientRow_differential] at hx
    exact ⟨y, (quotientRow_bijective a s opens ha p (q+1)).injective hx⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, quotientRow_differential a s opens ha p q y⟩

end Sections

end CycleQ2RelativeCoefficientQuotient
#print axioms CycleQ2RelativeCoefficientQuotient.quotientRow_boundary_iff
