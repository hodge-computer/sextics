import HodgeComputer.Constructions.EllipticPoints.Fourfold
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.Topology.Algebra.Projectivization

/-!
# The complex points of the fourfold

We take the subspace of complex projective five-space, with its usual
quotient topology. The associated homogeneous prime is the homogeneous
core of the kernel of evaluation at a representative of the complex line.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry MvPolynomial
open scoped LinearAlgebra.Projectivization

abbrev Vector := Fin 6 → ℂ
abbrev Plane := ℙ ℂ Vector

theorem eval_continuous {T : Type} [TopologicalSpace T] {x : T → Vector}
    (hx : Continuous x) (p : P) : Continuous (fun t => aeval (x t) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using
      (continuous_const (X := T) (y := algebraMap ℂ ℂ a))
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul ((continuous_apply j).comp hx)

theorem eval_rep_ne {d : ℕ} {p : P} (hp : p.IsHomogeneous d) (v : Vector) (hv : v ≠ 0) :
    aeval (Projectivization.mk ℂ v hv).rep p ≠ 0 ↔ aeval v p ≠ 0 := by
  obtain ⟨t,ht⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ht, Units.smul_def, eval_scale hp]
  exact ⟨fun h he => h (by rw [he,mul_zero]), mul_ne_zero (pow_ne_zero _ t.ne_zero)⟩

theorem projective_open {d : ℕ} {p : P} (hp : p.IsHomogeneous d) :
    IsOpen {z : Plane | aeval z.rep p ≠ 0} := by
  rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
  have he : Projectivization.mk' ℂ ⁻¹' {z : Plane | aeval z.rep p ≠ 0} =
      {v : {v : Vector // v ≠ 0} | aeval v.val p ≠ 0} := by
    ext v
    exact eval_rep_ne hp v.val v.property
  rw [he]
  exact isOpen_ne_fun (eval_continuous continuous_subtype_val p) continuous_const

abbrev Points := {z : Plane // equation z.rep = 0}

theorem closed_points : IsClosed {z : Plane | equation z.rep = 0} := by
  rw [← isOpen_compl_iff]
  change IsOpen {z : Plane | equation z.rep ≠ 0}
  simpa only [eval_F] using projective_open homogeneous

def pointOf (z : Points) : X where
  asHomogeneousIdeal := (RingHom.ker (evaluate z.property)).homogeneousCore grade
  isPrime := (RingHom.ker_isPrime (evaluate z.property)).homogeneousCore
  not_irrelevant_le h := by
    apply z.val.rep_ne_zero
    funext i
    have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem grade (by decide : 0 < 1) (c_mem i))
    have hk := Ideal.toIdeal_homogeneousCore_le grade (RingHom.ker (evaluate z.property)) hm
    rw [RingHom.mem_ker, evaluate_c] at hk
    exact hk

theorem pointOf_mem (z : Points) {f : Cone} {n : ℕ} (hf : f ∈ grade n) :
    pointOf z ∈ patch f ↔ evaluate z.property f ≠ 0 := by
  change f ∉ (RingHom.ker (evaluate z.property)).homogeneousCore grade ↔ _
  apply not_congr
  exact ⟨fun h => RingHom.mem_ker.mp
      (Ideal.toIdeal_homogeneousCore_le grade (RingHom.ker (evaluate z.property)) h),
    fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n,hf⟩ (RingHom.mem_ker.mpr h)⟩

def complexOpen (V : X.Opens) : Set Points := pointOf ⁻¹' (V : Set X)

theorem complexOpen_mono {U V : X.Opens} (h : U ≤ V) : complexOpen U ⊆ complexOpen V :=
  Set.preimage_mono h

theorem complex_patch (z : Points) {p : P} {n : ℕ} (hp : p.IsHomogeneous n) :
    z ∈ complexOpen (patch (q p)) ↔ aeval z.val.rep p ≠ 0 := by
  change pointOf z ∈ patch (q p) ↔ _
  rw [pointOf_mem z (show q p ∈ grade n from ⟨p,hp,rfl⟩), evaluate_q]

theorem complex_section (z : Points) (s : Section) :
    z ∈ complexOpen s.complement ↔ aeval z.val.rep s.poly ≠ 0 :=
  complex_patch z s.homogeneous

theorem complex_coord (z : Points) (i : Fin 6) :
    z ∈ complexOpen (patch (c i)) ↔ z.val.rep i ≠ 0 := by
  change pointOf z ∈ patch (c i) ↔ _
  rw [pointOf_mem z (c_mem i), evaluate_c]

end EllipticPoints.Projective
