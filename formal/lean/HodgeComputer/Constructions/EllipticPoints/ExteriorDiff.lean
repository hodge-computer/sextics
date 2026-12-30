import HodgeComputer.Constructions.EllipticPoints.ExteriorForms

/-!
# Differentiating Euler contractions

The successive signed factors for a list of n entries are n, −(n−1),
n−2. We keep the differences in the coefficient ring so the formulas
also hold on empty or short lists.
-/

noncomputable section
namespace EllipticPoints.Interior
open HodgeComputer.CechDeRham

variable {A I : Type} [CommRing A] [Algebra ℂ A]

theorem d_smul (a : A) (w : E A) :
    deRhamTotalDiff ℂ A (a • w) = dx a * w + a • deRhamTotalDiff ℂ A w := by
  rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap,
    AlgHom.commutes, Algebra.smul_def, dx_eq]

theorem d_dx_mul (a : A) (w : E A) :
    deRhamTotalDiff ℂ A (dx a * w) = -(dx a * deRhamTotalDiff ℂ A w) := by
  rw [dx_eq, deRhamTotalDiff_mul, deRhamTotalDiff_ι_D, zero_mul, zero_add, deRhamParity_ι, neg_mul]

theorem d_one : deRhamTotalDiff ℂ A (1 : E A) = 0 := by
  rw [← map_one (algebraMap A (E A)), deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero,
    map_zero]

variable (x : I → A) {a b : I → A}

theorem d₀ (l : List I) : deRhamTotalDiff ℂ A (w₀ (dx ∘ x) l) = 0 := by
  induction l with
  | nil => exact d_one
  | cons i l ih => rw [w₀, Function.comp_apply, d_dx_mul, ih, mul_zero, neg_zero]

theorem d₁_const (ha : ∀ i, dx (a i) = 0) (l : List I) :
    deRhamTotalDiff ℂ A (w₁ (dx ∘ x) a l) = 0 := by
  induction l with
  | nil => exact map_zero _
  | cons i l ih =>
    rw [w₁, map_sub, d_smul, d₀, ha, Function.comp_apply, d_dx_mul, ih]
    simp

theorem d₂_const (ha : ∀ i, dx (a i) = 0) (hb : ∀ i, dx (b i) = 0) (l : List I) :
    deRhamTotalDiff ℂ A (w₂ (dx ∘ x) a b l) = 0 := by
  induction l with
  | nil => exact map_zero _
  | cons i l ih =>
    rw [w₂, map_add, map_sub, d_smul, d_smul, d₁_const x ha, d₁_const x hb,
      ha, hb, Function.comp_apply, d_dx_mul, ih]
    simp

theorem d₁ (l : List I) : deRhamTotalDiff ℂ A (w₁ (dx ∘ x) x l) =
    (l.length : A) • w₀ (dx ∘ x) l := by
  induction l with
  | nil => simp [w₁]
  | cons i l ih =>
    rw [w₁, map_sub, d_smul, d₀, Function.comp_apply, d_dx_mul, ih, w₀,
      Function.comp_apply, mul_smul_comm, List.length_cons, Nat.cast_add, Nat.cast_one]
    module

theorem d₂ (ha : ∀ i, dx (a i) = 0) (l : List I) :
    deRhamTotalDiff ℂ A (w₂ (dx ∘ x) x a l) = (1 - (l.length : A)) • w₁ (dx ∘ x) a l := by
  induction l with
  | nil => simp [w₂, w₁]
  | cons i l ih =>
    rw [w₂, map_add, map_sub, d_smul, d_smul, d₁_const x ha, d₁, ha,
      Function.comp_apply, d_dx_mul, ih, w₁, Function.comp_apply,
      mul_smul_comm, List.length_cons, Nat.cast_add, Nat.cast_one, zero_mul]
    module

theorem d₃ (ha : ∀ i, dx (a i) = 0) (hb : ∀ i, dx (b i) = 0) (l : List I) :
    deRhamTotalDiff ℂ A (w₃ (dx ∘ x) x a b l) = ((l.length : A) - 2) • w₂ (dx ∘ x) a b l := by
  induction l with
  | nil => simp [w₃, w₂]
  | cons i l ih =>
    rw [w₃, map_sub, map_add, map_sub, d_smul, d_smul, d_smul,
      d₂_const x ha hb, d₂ x ha, d₂ x hb, ha, hb, Function.comp_apply, d_dx_mul, ih,
      w₂, Function.comp_apply, mul_smul_comm, List.length_cons, Nat.cast_add, Nat.cast_one,
      zero_mul, zero_mul]
    module

end EllipticPoints.Interior
