import HodgeComputer.Constructions.CechDeRham.Core

/-! # Rescaling horizontal differential forms on weighted coordinate charts -/

noncomputable section

namespace CycleQ2WeightedHorizontal

universe u

variable {A : Type u} {M I : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- The ordered product of the one-forms with the listed indices. -/
def wedge (v : I → M) : List I → ExteriorAlgebra A M
  | [] => 1
  | i :: l => ExteriorAlgebra.ι A (v i) * wedge v l

/-- Contract an ordered product of coordinate differentials with the Euler
field having coordinate coefficients `a i`. Omitting a coordinate from the
list also gives the contraction with its coordinate vector, up to orientation. -/
def horizontal (a : I → A) (v : I → M) : List I → ExteriorAlgebra A M
  | [] => 0
  | i :: l => a i • wedge v l - ExteriorAlgebra.ι A (v i) * horizontal a v l

/-- Adding a multiple of the Euler row to the differentials leaves their
Euler contraction unchanged. The wedge identity keeps track of the extra
term before contracting. -/
theorem shear (a : I → A) (v : I → M) (θ : M) (l : List I) :
    wedge (fun i => v i + a i • θ) l = wedge v l + ExteriorAlgebra.ι A θ * horizontal a v l ∧
    horizontal a (fun i => v i + a i • θ) l = horizontal a v l := by
  induction l with
  | nil => simp [wedge, horizontal]
  | cons i l ih =>
    let t := ExteriorAlgebra.ι A θ
    let b := ExteriorAlgebra.ι A (v i)
    have swap : b * t = -(t * b) := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ..)
    have sq : t * t = 0 := ExteriorAlgebra.ι_sq_zero _
    simp only [wedge, horizontal, map_add, map_smul, ih.1, ih.2, add_mul, mul_add,
      mul_sub, smul_mul_assoc, mul_smul_comm, smul_add]
    dsimp only [t, b] at swap sq
    rw [← mul_assoc (ExteriorAlgebra.ι A (v i)) (ExteriorAlgebra.ι A θ), swap, neg_mul, mul_assoc,
      ← mul_assoc (ExteriorAlgebra.ι A θ) (ExteriorAlgebra.ι A θ), sq, zero_mul, smul_zero]
    constructor <;> abel

theorem scale (s a : I → A) (v : I → M) (l : List I) :
    wedge (A := A) (fun i => s i • v i) l = (l.map s).prod • wedge (A := A) v l ∧
    horizontal (fun i => s i * a i) (fun i => s i • v i) l =
      (l.map s).prod • horizontal a v l := by
  induction l with
  | nil => simp [wedge, horizontal]
  | cons i l ih =>
    simp only [wedge, horizontal, ih.1, ih.2, List.map_cons, List.prod_cons,
      map_smul, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (l.map s).prod (s i), mul_right_comm (s i) (a i)]
    exact ⟨rfl, rfl⟩

theorem wedge_mem (v : I → M) (l : List I) :
    wedge (A := A) v l ∈ ⋀[A]^l.length M := by
  induction l with
  | nil =>
    have h : (1 : ExteriorAlgebra A M) = ExteriorAlgebra.ιMulti A 0 Fin.elim0 := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [wedge, h]
    exact ExteriorAlgebra.ιMulti_range A 0 (Set.mem_range_self _)
  | cons i l ih =>
    have hv : ExteriorAlgebra.ι A (v i) ∈ ⋀[A]^1 M := by simp
    simpa only [wedge, List.length_cons, Nat.add_comm 1] using SetLike.GradedMul.mul_mem hv ih

theorem horizontal_mem (a : I → A) (v : I → M) (i : I) (l : List I) :
    horizontal a v (i :: l) ∈ ⋀[A]^l.length M := by
  induction l generalizing i with
  | nil =>
    simpa [horizontal] using (⋀[A]^([] : List I).length M).smul_mem (a i) (wedge_mem v [])
  | cons j l ih =>
    apply Submodule.sub_mem
    · exact Submodule.smul_mem _ _ (wedge_mem _ _)
    · have hv : ExteriorAlgebra.ι A (v i) ∈ ⋀[A]^1 M := by simp
      simpa only [List.length_cons, Nat.add_comm 1] using SetLike.GradedMul.mul_mem hv (ih j)

open KaehlerDifferential

variable (k : Type*) [CommRing k] [Algebra k A]

private theorem rescaled_differential (u : Aˣ) (m : ℕ) (x : A) :
    D k A ((u : A) ^ m * x) = (u : A) ^ m •
      (D k A x + ((m : A) * x) • ((↑(u⁻¹) : A) • D k A (u : A))) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.succ_sub_one, smul_add]
    rw [← Nat.cast_smul_eq_nsmul A, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    apply congrArg (fun a : A => a • D k A (u : A))
    rw [pow_succ]
    calc
      _ = ((m + 1 : ℕ) : A) * x * (u : A) ^ m := by ring
      _ = _ := by
        rw [show (↑u ^ m * ↑u) * (↑(m + 1) * x) * ↑(u⁻¹) =
          (↑(m + 1) * x * (u : A) ^ m) * ((u : A) * ↑(u⁻¹)) by ring, u.mul_inv, mul_one]

/-- Euler-contracted forms on every coordinate subtuple transform according
to the sum of their weights, even when the change of homogeneous coordinates
is by a nonconstant unit. -/
theorem rescale (u : Aˣ) (w : I → ℕ) (x : I → A) (l : List I) :
    horizontal (fun i => (w i : A) * ((u : A) ^ w i * x i))
        (fun i => D k A ((u : A) ^ w i * x i)) l =
      (u : A) ^ (l.map w).sum •
        horizontal (fun i => (w i : A) * x i) (fun i => D k A (x i)) l := by
  let a := fun i => (w i : A) * x i
  let v := fun i => D k A (x i)
  let θ := (↑(u⁻¹) : A) • D k A (u : A)
  have hcoef (i) : (w i : A) * ((u : A) ^ w i * x i) = (u : A) ^ w i * a i := by
    simp [a, mul_left_comm]
  simp only [hcoef, rescaled_differential]
  rw [(scale (fun i => (u : A) ^ w i) a (fun i => v i + a i • θ) l).2, (shear a v θ l).2]
  have hprod : (l.map (fun i => (u : A) ^ w i)).prod = (u : A) ^ (l.map w).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih, pow_add]
  rw [hprod]

open HodgeComputer.CechDeRham

/-- The Euler contraction on the listed homogeneous coordinates as a relative
differential form of degree equal to the number of surviving indices minus one. -/
def chartForm (w : I → ℕ) (x : I → A) (i : I) (l : List I) :
    deRhamModule k A l.length :=
  ⟨horizontal (fun j => (w j : A) * x j) (fun j => D k A (x j)) (i :: l),
    horizontal_mem _ _ _ _⟩

theorem chartForm_rescale (u : Aˣ) (w : I → ℕ) (x : I → A) (i : I) (l : List I) :
    chartForm k w (fun j => (u : A) ^ w j * x j) i l =
      (u : A) ^ ((i :: l).map w).sum • chartForm k w x i l := by
  exact Subtype.ext (rescale k u w x (i :: l))

variable {B : Type u} [CommRing B] [Algebra k B]

private theorem wedge_map (φ : A →ₐ[k] B) (x : I → A) (l : List I) :
    deRhamAlgMap φ (wedge (A := A) (fun j => D k A (x j)) l) =
      wedge (A := B) (fun j => D k B (φ (x j))) l := by
  induction l with
  | nil => simp [wedge]
  | cons i l ih => rw [wedge, map_mul, deRhamAlgMap_ι, kaehlerMap_D, ih, wedge]

/-- Restrict the homogeneous coordinates by any map of affine charts. -/
theorem chartForm_map (φ : A →ₐ[k] B) (w : I → ℕ) (x : I → A) (i : I) (l : List I) :
    deRhamMap φ _ (chartForm k w x i l) = chartForm k w (φ ∘ x) i l := by
  suffices h : ∀ t : List I, deRhamAlgMap φ
      (horizontal (fun j => (w j : A) * x j) (fun j => D k A (x j)) t) =
      horizontal (fun j => (w j : B) * φ (x j)) (fun j => D k B (φ (x j))) t by
    exact Subtype.ext (h (i :: l))
  intro t
  induction t with
  | nil => simp [horizontal]
  | cons j t ih =>
    simp only [horizontal, map_sub, Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap,
      map_natCast, wedge_map, deRhamAlgMap_ι, kaehlerMap_D, ih]

end CycleQ2WeightedHorizontal

#print axioms CycleQ2WeightedHorizontal.chartForm_rescale
#print axioms CycleQ2WeightedHorizontal.chartForm_map
