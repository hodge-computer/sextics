import Proposal.Shapes
import Proposal.ConeTest

/-!
# The logarithmic determinant survives

A skew boundary would express the velocity of X+h, in degree four,
as a multiple of X+h by a polynomial of degree zero. Applying the
logarithmic X-derivative forces this multiple to vanish. The reserved
coefficient rules out zero velocity.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Moving

open MvPolynomial DoubleOctic.Directions DoubleOctic.CliffordMatrix DoubleOctic.Koszul
  DoubleOctic.Differential
open DoubleOctic.Homotopy (jac)

variable {K : Type*} [Field K]

def directions (d : Derivation ℤ K K) : Fin 5 → Derivation ℤ (P K) (P K) :=
  Fin.lastCases (vertical d) (fun i => logD K i.castSucc)

@[simp] theorem directions_spatial (d : Derivation ℤ K K) (i : Fin 4) :
    directions d i.castSucc = logD K i.castSucc := by rw [directions,Fin.lastCases_castSucc]

@[simp] theorem directions_last (d : Derivation ℤ K K) :
    directions d (Fin.last 4) = vertical d := by rw [directions,Fin.lastCases_last]

def witness (x : Axis → K) (d : Derivation ℤ K K) := (jac (directions d) (forms x)).det

theorem homogeneous_det {G : Type*} [AddCommMonoid G] {w : Fin 5 → G}
    (x : Axis → K) (d : Derivation ℤ K K) (v : Fin 5 → G)
    (h : ∀ i, IsWeightedHomogeneous w (forms x i) (v i)) :
    IsWeightedHomogeneous w (witness x d) (∑ i, v i) := by
  rw [witness,Matrix.det_apply']
  apply IsWeightedHomogeneous.sum
  intro σ _
  have hp := IsWeightedHomogeneous.prod Finset.univ
    (fun i => directions d i (forms x (σ i))) (fun i => v (σ i)) (w := w) (by
      intro i _
      cases i using Fin.lastCases with
      | last => rw [directions_last]; exact vertical_preserves d (h _)
      | cast i => rw [directions_spatial]; exact logD_preserves _ (h _))
  rw [Equiv.sum_comp σ v] at hp
  have hc : IsWeightedHomogeneous w (↑(↑(Equiv.Perm.sign σ) : ℤ) : P K) 0 := by
    rw [← map_intCast (C : K →+* P K)]
    exact isWeightedHomogeneous_C _ _
  rw [← zero_add (∑ i, v i)]
  exact hc.mul hp

theorem witness_shape (x : Axis → K) (d : Derivation ℤ K K) :
    Diagonal (witness x d) ∧ Degree 30 (witness x d) ∧
    IsWeightedHomogeneous parity (witness x d) 1 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Finset.sum_const_zero] using homogeneous_det x d (fun _ => (0 : ℤ))
      (fun i => (shape x i).diag)
  · have h := homogeneous_det x d (fun i => (width i : ℤ)) (fun i => (shape x i).degree)
    rwa [show ∑ i, (width i : ℤ) = 30 by simp [Fin.sum_univ_succ,width]] at h
  · have h := homogeneous_det x d (fun i => (sign i : ZMod 2)) (fun i => (shape x i).par)
    rwa [show ∑ i, (sign i : ZMod 2) = 1 by simp [Fin.sum_univ_succ,sign]] at h

theorem below {p : P K} (h : Degree 6 p) (q : P K) : part deg 4 (p*q) = 0 := by
  rw [part_mul h]
  have hz : part deg (4-6) q = 0 := by
    apply weightedHomogeneousComponent_eq_zero'
    intro n _
    have := degree_nonneg n
    change weight deg n ≠ 4-6
    omega
  rw [hz,mul_zero]

theorem log_constant (q : P K) : logD K 3 (part deg 0 q) = 0 := by
  ext n
  rw [logD_coeff,coeff_weightedHomogeneousComponent]
  split
  · next h =>
    rw [deg_exp] at h
    change (n 0 : ℤ) + n 1 + 4*n 3 = 0 at h
    rw [show n 3 = 0 by omega,Nat.cast_zero,zero_mul]
    rfl
  · rw [mul_zero]; rfl

theorem nonboundary (x : Axis → K) (d : Derivation ℤ K K) (hd : d (x none) = 1)
    (q : Fin 5 → P K) (hz : q 3 = 0) :
    vertical d (forms x 3) ≠ ∑ j, DoubleOctic.Homotopy.grad (forms x) j * q j := by
  intro he
  have h₀ : Degree 6 (-2 * forms x 0) := by
    rw [neg_mul,two_mul]
    exact ((shape x 0).degree.add (shape x 0).degree).neg
  have h₃ : Degree 4 (forms x 3) := (shape x 3).degree
  have h := congrArg (part deg 4 (K := K)) he
  rw [(vertical_preserves d h₃).weightedHomogeneousComponent_same,map_sum] at h
  simp only [Fin.sum_univ_succ,Fintype.sum_empty,DoubleOctic.Homotopy.grad,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero] at h
  rw [show (Fin.succ (0 : Fin 2)).succ.succ = 3 from rfl,hz,mul_zero,map_zero,zero_add] at h
  rw [below h₀,below (show Degree 6 (forms x 2) from (shape x 2).degree),
    below (show Degree 6 (forms x 1) from (shape x 1).degree),zero_add,zero_add,zero_add,
    part_mul h₃,sub_self] at h
  have hlog : logD K 3 (vertical d (forms x 3)) = 0 := by
    rw [congrFun (vertical_forms d x) 3,Pi.add_apply,map_add,log_move _ (show bound 3 = 0 from rfl)]
    simp only [extra,Pi.single_eq_same,logD_mono,show pack 4 0 0 0 3 = 0 from rfl,
      Nat.cast_zero,zero_mul,map_zero,zero_add]
  rw [h,Derivation.leibniz,log_h,log_constant,smul_zero,zero_add,smul_eq_mul] at hlog
  rw [(mul_eq_zero.mp hlog).resolve_right (X_ne_zero _),mul_zero] at h
  have hc := vertical_coeff d (forms x 3) (pack 4 0 0 0)
  rw [h,coeff_h,hd] at hc
  exact zero_ne_one hc

/-- The differential of the quadratic form on the diagonal ring. -/
def pairing (x : Axis → K) : Module.Dual (Diag K) (Fin 5 → Diag K) :=
  let y : Fin 5 → Diag K := fun i => ⟨forms x i,(shape x i).diag⟩
  { toFun := fun v => DoubleOctic.Homotopy.grad y ⬝ᵥ v
    map_add' := fun _ _ => dotProduct_add _ _ _
    map_smul' := fun _ _ => dotProduct_smul _ _ _ }

theorem pairing_single (x : Axis → K) (j : Fin 5) :
    (pairing x (Pi.basisFun (Diag K) (Fin 5) j)).val =
      DoubleOctic.Homotopy.grad (forms x) j := by
  let y : Fin 5 → Diag K := fun i => ⟨forms x i,(shape x i).diag⟩
  change (DoubleOctic.Homotopy.grad y ⬝ᵥ Pi.basisFun (Diag K) (Fin 5) j).val = _
  rw [Pi.basisFun_apply,dotProduct_single_one]
  fin_cases j
  · change (diagonal K).val (-2 * y 0) = -2 * forms x 0
    rw [map_mul,map_neg,map_ofNat]
    rfl
  all_goals rfl

theorem pairing_val (x : Axis → K) (v : Fin 5 → Diag K) :
    (pairing x v).val = DoubleOctic.Homotopy.grad (forms x) ⬝ᵥ (fun i => (v i).val) := by
  have h : v = ∑ i, v i • Pi.basisFun (Diag K) (Fin 5) i := by
    simp_rw [Pi.basisFun_apply,← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
  conv_lhs => rw [h,map_sum]
  change (diagonal K).val (∑ i, pairing x (v i • Pi.basisFun (Diag K) (Fin 5) i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,map_mul,mul_comm]
  exact congrArg (· * (v i).val) (pairing_single x i)

def rows (x : Axis → K) (d : Derivation ℤ K K) : Detection.Mat (Diag K) :=
  Matrix.of fun i j => ⟨directions d i (forms x j),by
    cases i using Fin.lastCases with
    | last => rw [directions_last]; exact vertical_preserves d (shape x j).diag
    | cast i => rw [directions_spatial]; exact logD_preserves _ (shape x j).diag⟩

theorem row_eq (x : Axis → K) (d : Derivation ℤ K K) (i : Fin 5) :
    (pairing x (rows x d i)).val = directions d i (family (base x)) := by
  rw [quad_eq,pairing_val]
  exact DoubleOctic.Homotopy.chain _ _

theorem rows_det (x : Axis → K) (d : Derivation ℤ K K) :
    (rows x d).det.val = witness x d := by
  change (diagonal K).val.toRingHom (rows x d).det = _
  rw [RingHom.map_det]
  exact Matrix.det_transpose (jac (directions d) (forms x))

theorem survives [CharZero K] (x : Axis → K) (d : Derivation ℤ K K)
    (hv : Vary (base x)) (hd : d (x none) = 1) (hf : ∀ i, d (base x i) = 0) :
    witness x d ∉ gradient (family (base x)) := by
  intro hn
  rw [← rows_det] at hn
  refine Detection.detect (pairing x) (rows x d) (depth hv) ?_ ?_ ?_
    (in_diagonal_ideal (base x) _ hn)
  · intro i
    apply Subtype.ext
    rw [row_eq,directions_spatial]
    rfl
  · apply Subtype.ext
    rw [row_eq,directions_last,family,assemble_vertical,show d ∘ base x = 0 from funext hf,map_zero]
    rfl
  · intro B hB
    obtain ⟨M,hm,_,he⟩ := boundary_matrix (pairing x) hB
    apply nonboundary x d hd (fun j => (M 3 j).val) (by rw [hm]; rfl)
    have h := congrArg (diagonal K).val (he 3)
    rw [map_sum] at h
    have hl : (diagonal K).val (rows x d (Fin.last 4) 3) = vertical d (forms x 3) := by
      change directions d (Fin.last 4) (forms x 3) = _
      rw [directions_last]
    rw [hl] at h
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_mul]
    exact congrArg (· * (M 3 j).val) (pairing_single x j)

theorem exists_motion (L : Type) [Field L] [CharZero L] [Algebra (MvPolynomial Axis ℚ) L]
    [IsFractionRing (MvPolynomial Axis ℚ) L] :
    ∃ d : Derivation ℤ L L, (∀ j, d (base (variableAt L) j) = 0) ∧
      Seed (base (variableAt L)) (witness (variableAt L) d) := by
  obtain ⟨d,hf,hd⟩ := prescribe (0 : Col → L) 1
  have hv : Vary (base (variableAt L)) := by
    intro j
    obtain ⟨d',h,_⟩ := prescribe (fun i => if j = i then (1 : L) else 0) 0
    exact ⟨d',h⟩
  obtain ⟨ha,hb,hc⟩ := witness_shape (variableAt L) d
  exact ⟨d,hf,ha,hb,hc,survives _ d hv hd hf⟩

end OffPaired.Moving
