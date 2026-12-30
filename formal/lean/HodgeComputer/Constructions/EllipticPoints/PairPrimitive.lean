import HodgeComputer.Constructions.EllipticPoints.ChartSupport

/-!
# A primitive constructed directly from a rational pair

The contact field T is ∂c + b∂d + d∂e. In the coordinate order
b,c,d,e the pair u,v thus gives the vector (u,v,bv,dv). After division
by w⁵ its divergence is the coefficient of Φ. This proof retains the
denominators of the input pair.
-/

noncomputable section
namespace EllipticPoints.Explicit
open CyclicCover CyclicCover.Skew Change.Skew Forms HodgeComputer.CechDeRham ResidueCalculus

def Solves (u v : Base) : Prop :=
  6 / 5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

def vector (t : Fin 4 → A) (u v : A) : Fin 4 → A := ![u,v,t 0*v,t 2*v]

omit [Algebra ℂ A] [Algebra ℂ B] in
theorem vector_map (φ : A →+* B) (t : Fin 4 → A) (u v : A) :
    φ ∘ vector t u v = vector (φ ∘ t) (φ u) (φ v) := by
  funext i
  fin_cases i <;> simp [vector]

theorem twists {u v : Base} (h : Solves u v) :
    ∑ i, twist G (deriv i) (vector z u v i) = 5/6 * (z 2)^3 / G := by
  rw [← h,Fin.sum_univ_four]
  simp only [D,T,contact_apply,twist_apply,vector,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num [deriv_z]
  field_simp [G_ne]
  ring

theorem untwist_entry (i : Fin 4) (a : Base) :
    algebraMap Base Cover (twist G (deriv i) a) =
      w^5 * δ i (w⁻¹^5 * algebraMap Base Cover a) := by
  have he := untwist (δ i) w (w⁻¹^5 * algebraMap Base Cover a) w_ne
  rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ w_ne,one_pow,one_mul,w_pow] at he
  rw [← he,twist_apply,twist_apply,δ,extendFiniteDerivation_apply,extendFiniteDerivation_apply]
  simp only [map_add,map_mul,map_neg,map_div₀,map_ofNat]

def components (t : Fin 4 → A) (r u v : A) (i : Fin 4) := r^5 * vector t u v i

theorem divergence {u v : Base} (h : Solves u v) :
    ∑ i, δ i (components x w⁻¹ (algebraMap Base Cover u) (algebraMap Base Cover v) i) =
      phi (x 2) w := by
  have e := congrArg (algebraMap Base Cover) (twists h)
  rw [map_sum] at e
  simp only [untwist_entry,← Finset.mul_sum,map_div₀,map_pow,map_mul,map_ofNat,← w_pow] at e
  have ev : algebraMap Base Cover ∘ vector z u v =
      vector x (algebraMap Base Cover u) (algebraMap Base Cover v) := vector_map _ _ _ _
  apply mul_left_cancel₀ (pow_ne_zero 5 w_ne)
  unfold components
  rw [← ev]
  simp only [Function.comp_apply]
  rw [e,phi,x]
  field_simp [w_ne]

/-- The signed contraction against the ordered coordinate volume. -/
def contraction (t : Fin 4 → A) (c : Fin 4 → A) : deRhamModule ℂ A 3 :=
  ∑ i, ((-1 : A)^i.val * c i) • volume ℂ (i.removeNth t)

def primitive (χ : ℂ) (t : Fin 4 → A) (r u v : A) : deRhamModule ℂ A 3 :=
  (-χ/6 : ℂ) • contraction t (components t r u v)

theorem contraction_generic (c : Fin 4 → Cover) :
    contraction x c = Skew.generic.contract c := by
  simp only [contraction,Forms.Chart.contract,Forms.Chart.faces_apply]
  rfl

theorem primitive_map (φ : A →ₐ[ℂ] B) (χ : ℂ) (t : Fin 4 → A) (r u v : A) :
    deRhamMap φ 3 (primitive χ t r u v) = primitive χ (φ ∘ t) (φ r) (φ u) (φ v) := by
  rw [primitive,primitive,map_smul,contraction,contraction,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : φ (vector t u v i) = vector (φ ∘ t) (φ u) (φ v) i :=
    congrFun (vector_map φ.toRingHom t u v) i
  rw [deRhamMap_smul,map_volume,map_mul,map_pow,map_neg,map_one,components,map_mul,
    map_pow,h]
  rfl

theorem primitive_generic (χ : ℂ) {u v : Base} (h : Solves u v) :
    deRhamDiff ℂ Cover 3
      (primitive χ x w⁻¹ (algebraMap Base Cover u) (algebraMap Base Cover v)) = Skew.residueForm χ := by
  rw [primitive,contraction_generic,map_smul,Forms.Chart.diff_contract]
  have e : ∑ i, Skew.generic.d i
      (components x w⁻¹ (algebraMap Base Cover u) (algebraMap Base Cover v) i) =
      phi (x 2) w := divergence h
  rw [e,← smul_assoc (-χ/6 : ℂ) (phi (x 2) w),Algebra.smul_def,Skew.residueForm,
    Skew.residueScalar,Residue.coefficient_eq]
  have he : algebraMap ℂ Cover (-χ/6) * phi (x 2) w =
      algebraMap ℂ Cover χ * (-phi (x 2) w / 6) := by
    rw [map_div₀,map_neg,map_ofNat]
    ring
  rw [he]
  rfl

end EllipticPoints.Explicit
