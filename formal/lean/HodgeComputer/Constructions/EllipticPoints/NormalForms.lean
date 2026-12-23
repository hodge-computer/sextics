import HodgeComputer.Constructions.EllipticPoints.LogPole
import HodgeComputer.Constructions.EllipticPoints.LocalClass

/-!
# Contraction and exterior multiplication in individual degrees

We keep the degree in the type so that reductions and primitives give
equalities in the same complexes as the affine comparison maps.
-/

noncomputable section
namespace EllipticPoints.Poincare
open HodgeComputer.CechDeRham Interior

abbrev Ω (A : Type) [CommRing A] [Algebra ℂ A] := deRhamModule ℂ A

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {p : ℕ}

def d (x : Ω A p) : Ω A (p+1) := deRhamDiff ℂ A p x

theorem d_d (x : Ω A p) : d (d x) = 0 := (deRhamComplex ℂ A).d_d p x
theorem d_zero : d (0 : Ω A p) = 0 := map_zero _
theorem d_add (x y : Ω A p) : d (x+y) = d x + d y := map_add _ _ _
theorem d_sub (x y : Ω A p) : d (x-y) = d x - d y := map_sub _ _ _
theorem d_neg (x : Ω A p) : d (-x) = -d x := map_neg _ _
theorem d_c (a : ℂ) (x : Ω A p) : d (a • x) = a • d x := map_smul _ _ _
theorem d_map (j : A →ₐ[ℂ] B) (x : Ω A p) :
    d (deRhamMap j p x) = deRhamMap j (p+1) (d x) :=
  (deRhamMap_diff j p x).symm

theorem contraction_mem (D : Derivation ℂ A A) (p : ℕ)
    (v : Fin (p+1) → KaehlerDifferential ℂ A) :
    contract D (ExteriorAlgebra.ιMulti A (p+1) v) ∈ power A p := by
  induction p with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one,
      contract, CliffordAlgebra.contractLeft_ι]
    simp [power]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, contract, CliffordAlgebra.contractLeft_ι_mul]
    apply Submodule.sub_mem
    · exact Submodule.smul_mem _ _ (ExteriorAlgebra.ιMulti_range A _ (Set.mem_range_self _))
    · have h : ExteriorAlgebra.ι A (v 0) ∈ power A 1 := by simp [power]
      have h' := SetLike.GradedMul.mul_mem h (ih (Matrix.vecTail v))
      rw [Nat.add_comm 1] at h'
      exact h'

def interior (D : Derivation ℂ A A) (x : Ω A (p+1)) : Ω A p :=
  ⟨contract D x.val, by
    rcases x with ⟨x,h⟩
    change contract D x ∈ power A p
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A (p+1)] at h
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h
    · rintro _ ⟨v,rfl⟩
      exact contraction_mem D p v
    · simp
    · intro u v _ _ hu hv
      rw [map_add]
      exact Submodule.add_mem _ hu hv
    · intro a u _ hu
      rw [map_smul]
      exact Submodule.smul_mem _ _ hu⟩

def wedge (f : A) (x : Ω A p) : Ω A (p+1) :=
  ⟨dx f * x.val,by
    have h := SetLike.GradedMul.mul_mem (dx_mem f) x.property
    rw [Nat.add_comm 1] at h
    exact h⟩

theorem split (f : A) (D : Derivation ℂ A A) (hD : D f = 1) (x : Ω A (p+1)) :
    x = wedge f (interior D x) + interior D (wedge f x) := by
  apply Subtype.ext
  change x.val = dx f * contract D x.val + contract D (dx f * x.val)
  rw [contract_dx,hD,one_smul]
  abel

theorem wedge_map (j : A →ₐ[ℂ] B) (f : A) (x : Ω A p) :
    deRhamMap j _ (wedge f x) = wedge (j f) (deRhamMap j _ x) := by
  apply Subtype.ext
  change deRhamAlgMap j (dx f * x.val) = _
  rw [map_mul,map_dx]
  rfl

theorem wedge_mul (f a : A) (x : Ω A p) : wedge f (a • x) = a • wedge f x :=
  Subtype.ext (mul_smul_comm _ _ _)

theorem diff_smul (f : A) (x : Ω A p) : d (f • x) = wedge f x + f • d x :=
  Subtype.ext (d_smul f x.val)

theorem diff_wedge (f : A) (x : Ω A p) : d (wedge f x) = -wedge f (d x) :=
  Subtype.ext (d_dx_mul f x.val)

theorem diff_pow (f : A) (n : ℕ) (x : Ω A p) :
    d (f^(n+1) • x) = (n+1 : ℕ) • f^n • wedge f x + f^(n+1) • d x := by
  rw [diff_smul]
  congr 1
  apply Subtype.ext
  change dx (f^(n+1)) * x.val = (n+1 : ℕ) • f^n • (dx f * x.val)
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel,smul_mul_assoc,smul_mul_assoc]

end EllipticPoints.Poincare
