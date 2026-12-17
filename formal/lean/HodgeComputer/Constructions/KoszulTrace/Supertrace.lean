import HodgeComputer.Constructions.KoszulTrace.KoszulMatrix
import HodgeComputer.Constructions.DoubleOctic.Trace

/-!
# Six-factor supertrace invariance and scalar restriction

Establishes basis-change invariance, block upper-triangular additivity, and
restriction of scalars for the six-factor supertrace of a graded matrix
factorization `(P, Q)` modulo the derivatives of the factored scalar `f`.
-/

set_option autoImplicit false

namespace KoszulTrace.Supertrace

open Matrix DoubleOctic.CliffordMatrix DoubleOctic.Trace KoszulTrace.KoszulMatrix

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {n m n' m' l : Type*} [Fintype n] [Fintype m] [Fintype n'] [Fintype m'] [Fintype l]

/-- Six-factor supertrace of a graded matrix factorization `(P, Q)` along six derivations. -/
def sval (D : Fin 6 → Derivation ℤ R R) (P : Matrix n m R) (Q : Matrix m n R) : R :=
  sprod (fun j => P.map (D j)) (fun j => Q.map (D j))

theorem sval_upper (D : Fin 6 → Derivation ℤ R R)
    (P₁ : Matrix n m R) (U : Matrix n m' R) (P₂ : Matrix n' m' R)
    (Q₁ : Matrix m n R) (V : Matrix m n' R) (Q₂ : Matrix m' n' R) :
    sval D (fromBlocks P₁ U 0 P₂) (fromBlocks Q₁ V 0 Q₂) =
      sval D P₁ Q₁ + sval D P₂ Q₂ := by
  simp only [sval, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
  exact sprod_upper (fun j => P₁.map (D j)) (fun j => U.map (D j)) (fun j => P₂.map (D j))
    (fun j => Q₁.map (D j)) (fun j => V.map (D j)) (fun j => Q₂.map (D j))

theorem sval_zero (D : Fin 6 → Derivation ℤ R R) (P : Matrix n m R) (Q : Matrix m n R)
    (hP : P.map (D 5) = 0) (hQ : Q.map (D 5) = 0) :
    sval D P Q = 0 := by
  simp only [sval, sprod, hP, hQ, Matrix.mul_zero, trace_zero, sub_self]

section Invariance

variable [DecidableEq n] [DecidableEq m] [DecidableEq n'] [DecidableEq m']

omit [DecidableEq n'] [DecidableEq m'] in
private theorem sprod_transport
    (U : Matrix n n' R) (Uinv : Matrix n' n R) (hU : U * Uinv = 1)
    (V : Matrix m m' R) (Vinv : Matrix m' m R) (hV : V * Vinv = 1)
    (X : Fin 6 → Matrix n m R) (Y : Fin 6 → Matrix m n R) :
    sprod (fun j => Uinv * X j * V) (fun j => Vinv * Y j * U) = sprod X Y := by
  have e1 (A : Matrix m n R) (B : Matrix n m R) :
      (Vinv * A * U) * (Uinv * B * V) = Vinv * (A * B) * V := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ U Uinv, hU,
      Matrix.mul_one, Matrix.mul_assoc Vinv]
  have e2 (A : Matrix n m R) (B : Matrix m n R) :
      (Uinv * A * V) * (Vinv * B * U) = Uinv * (A * B) * U := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ V Vinv, hV,
      Matrix.mul_one, Matrix.mul_assoc Uinv]
  have e3 (A : Matrix m m R) (B : Matrix m n R) :
      (Vinv * A * V) * (Vinv * B * U) = Vinv * (A * B) * U := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ V Vinv, hV,
      Matrix.mul_one, Matrix.mul_assoc Vinv]
  have e4 (A : Matrix n n R) (B : Matrix n m R) :
      (Uinv * A * U) * (Uinv * B * V) = Uinv * (A * B) * V := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ U Uinv, hU,
      Matrix.mul_one, Matrix.mul_assoc Uinv]
  have e5 (A : Matrix m n R) (B : Matrix n m R) :
      (Vinv * A * U) * (Uinv * B * V) = Vinv * (A * B) * V := e1 A B
  simp only [sprod, e1, e2, e3, e4]
  have t1 : (Vinv * (Y 0 * X 1 * Y 2 * X 3 * Y 4 * X 5) * V).trace =
      (Y 0 * X 1 * Y 2 * X 3 * Y 4 * X 5).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc V, hV, Matrix.one_mul]
  have t2 : (Uinv * (X 0 * Y 1 * X 2 * Y 3 * X 4 * Y 5) * U).trace =
      (X 0 * Y 1 * X 2 * Y 3 * X 4 * Y 5).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc U, hU, Matrix.one_mul]
  simp only [Matrix.mul_assoc] at t1 t2 ⊢
  rw [t1, t2]

omit [DecidableEq n] [DecidableEq m'] in
private theorem derivative_transport_P (δ : Derivation ℤ R R)
    (P : Matrix n m R) (P' : Matrix n' m' R)
    (U : Matrix n n' R) (Uinv : Matrix n' n R) (hU' : Uinv * U = 1)
    (V : Matrix m m' R) (Vinv : Matrix m' m R) (hV : V * Vinv = 1)
    (he : P * V = U * P') :
    Uinv * P.map δ * V = adjustP P' (P'.map δ) (Uinv * U.map δ) (Vinv * V.map δ) := by
  have hPV : Uinv * P = P' * Vinv := by
    rw [← Matrix.mul_one (Uinv * P), ← hV, ← Matrix.mul_assoc, Matrix.mul_assoc Uinv P V,
      he, ← Matrix.mul_assoc Uinv, hU', Matrix.one_mul]
  have e := congrArg (fun X => Uinv * X.map δ) he
  rw [matrix_leibniz, matrix_leibniz, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_assoc Uinv P, hPV, Matrix.mul_assoc P',
    ← Matrix.mul_assoc Uinv U, hU', Matrix.one_mul, ← Matrix.mul_assoc Uinv,
    ← Matrix.mul_assoc Uinv (U.map δ)] at e
  rw [adjustP, ← add_sub_assoc, add_comm (P'.map δ), ← e, add_sub_cancel_right]

omit [Fintype n] [DecidableEq m] in
private theorem mapped_prod_PQ (P : Matrix n m R) (Q : Matrix m n R) {f : R}
    (hPQ : P * Q = f • (1 : Matrix n n R)) (φ : R →+* S) :
    P.map φ * Q.map φ = φ f • (1 : Matrix n n S) := by
  rw [← Matrix.map_mul, hPQ]
  ext i j; by_cases h : i = j <;> simp [h]

/-- Gauge-corrected six-factor supertrace agrees with `sval` in any quotient killing `D f`. -/
theorem quotient_sval (D : Fin 6 → Derivation ℤ R R) (φ : R →+* S)
    (P : Matrix n m R) (Q : Matrix m n R) {f : R}
    (hPQ : P * Q = f • (1 : Matrix n n R)) (hQP : Q * P = f • (1 : Matrix m m R))
    (hf : ∀ j, φ (D j f) = 0)
    (C : Fin 6 → Matrix n n R) (E : Fin 6 → Matrix m m R) :
    φ (sprod (fun j => adjustP P (P.map (D j)) (C j) (E j))
             (fun j => adjustQ Q (Q.map (D j)) (C j) (E j))) = φ (sval D P Q) := by
  have hC (j : Fin 6) : P.map φ * Q.map φ * (C j).map φ = (C j).map φ * (P.map φ * Q.map φ) := by
    rw [mapped_prod_PQ P Q hPQ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hE (j : Fin 6) : Q.map φ * P.map φ * (E j).map φ = (E j).map φ * (Q.map φ * P.map φ) := by
    rw [mapped_prod_PQ Q P hQP, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have eq := sprod_adjust (P.map φ) (Q.map φ)
    (fun j => (P.map (D j)).map φ) (fun j => (Q.map (D j)).map φ)
    (fun j => (C j).map φ) (fun j => (E j).map φ)
    (fun j => oddPair_derivative (D j) P Q f hPQ hQP φ (hf j)) hC hE
  simp only [sval, sprod, map_sub, AddMonoidHom.map_trace, Matrix.map_mul, adjustP, adjustQ,
    Matrix.map_add _ (map_add φ), Matrix.map_sub _ (map_sub φ)] at eq ⊢
  exact eq

/-- Basis-change invariance for separate invertible changes of basis on `M₊` and `M₋`. -/
theorem sval_change_basis (D : Fin 6 → Derivation ℤ R R) (φ : R →+* S)
    (P : Matrix n m R) (Q : Matrix m n R)
    (P' : Matrix n' m' R) (Q' : Matrix m' n' R)
    (U : Matrix n n' R) (Uinv : Matrix n' n R) (hU : U * Uinv = 1) (hU' : Uinv * U = 1)
    (V : Matrix m m' R) (Vinv : Matrix m' m R) (hV : V * Vinv = 1) (hV' : Vinv * V = 1)
    (heP : P * V = U * P') (heQ : Q * U = V * Q')
    {f : R} (hPQ : P' * Q' = f • (1 : Matrix n' n' R))
    (hQP : Q' * P' = f • (1 : Matrix m' m' R)) (hf : ∀ j, φ (D j f) = 0) :
    φ (sval D P Q) = φ (sval D P' Q') := by
  have e := sprod_transport U Uinv hU V Vinv hV (fun j => P.map (D j)) (fun j => Q.map (D j))
  simp only [derivative_transport_P _ P P' U Uinv hU' V Vinv hV heP,
    derivative_transport_P _ Q Q' V Vinv hV' U Uinv hU heQ] at e
  have hq := quotient_sval D φ P' Q' hPQ hQP hf
    (fun j => Uinv * U.map (D j)) (fun j => Vinv * V.map (D j))
  exact (congrArg φ e.symm).trans hq

end Invariance

section Restriction

variable [DecidableEq n] [DecidableEq m] [DecidableEq l]

/-- Rectangular block expansion replacing scalar entries by multiplication matrices. -/
def expandRect (ψ : R →+* Matrix l l S) (A : Matrix n m R) : Matrix (n × l) (m × l) S :=
  fun ⟨i, a⟩ ⟨j, b⟩ => ψ (A i j) a b

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
@[simp] theorem expandRect_apply (ψ : R →+* Matrix l l S) (A : Matrix n m R) (i a j b) :
    expandRect ψ A (i, a) (j, b) = ψ (A i j) a b := rfl

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
theorem expandRect_mul {p : Type*} [Fintype p] [DecidableEq p]
    (ψ : R →+* Matrix l l S) (A : Matrix n m R) (B : Matrix m p R) :
    expandRect ψ (A * B) = expandRect ψ A * expandRect ψ B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [expandRect_apply, Matrix.mul_apply, Fintype.sum_prod_type, map_sum, map_mul,
    Matrix.sum_apply]

omit [DecidableEq m] in
theorem expandRect_prod_scalar (ψ : R →+* Matrix l l S)
    (P : Matrix n m R) (Q : Matrix m n R) {a : R} {b : S}
    (he : ψ a = b • (1 : Matrix l l S)) (hPQ : P * Q = a • (1 : Matrix n n R)) :
    expandRect ψ P * expandRect ψ Q = b • (1 : Matrix (n × l) (n × l) S) := by
  rw [← expandRect_mul, hPQ]
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases hij : i = j <;> by_cases hrs : r = s <;> simp [hij, hrs, he]

omit [DecidableEq n] in
theorem trace_expandRect (ψ : R →+* Matrix l l S) (A : Matrix n n R) :
    (expandRect ψ A).trace = (ψ A.trace).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, expandRect_apply,
    map_sum, Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem expandRect_derivative (ψ : R →+* Matrix l l S)
    (δ : Derivation ℤ R R) (d : Derivation ℤ S S) (C : Matrix l l S)
    (h : ∀ a, ψ (δ a) = adjust (ψ a) ((ψ a).map d) C) (A : Matrix n m R) :
    expandRect ψ (A.map δ) =
      adjustP (expandRect ψ A) ((expandRect ψ A).map d)
        (repeatBlock n C) (repeatBlock m C) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have h1 : (repeatBlock n C * expandRect ψ A) (i, a) (j, b) = (C * ψ (A i j)) a b := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, repeatBlock, expandRect_apply,
      Matrix.compRingEquiv_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Matrix.diagonal_apply_ne (fun _ : n => C) hk.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have h2 : (expandRect ψ A * repeatBlock m C) (i, a) (j, b) = (ψ (A i j) * C) a b := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, repeatBlock, expandRect_apply,
      Matrix.compRingEquiv_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Matrix.diagonal_apply_ne (fun _ : m => C) hk]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  change ψ (δ (A i j)) a b = d (ψ (A i j) a b) +
    ((repeatBlock n C * expandRect ψ A) (i, a) (j, b) -
      (expandRect ψ A * repeatBlock m C) (i, a) (j, b))
  rw [h, h1, h2]
  rfl

/-- Scalar restriction intertwines the six-factor supertrace with the matrix trace of `ψ`. -/
theorem sval_restrict (ψ : R →+* Matrix l l S) (φ : S →+* T)
    (D : Fin 6 → Derivation ℤ R R) (d : Fin 6 → Derivation ℤ S S)
    (C : Fin 6 → Matrix l l S)
    (h : ∀ j a, ψ (D j a) = adjust (ψ a) ((ψ a).map (d j)) (C j))
    (P : Matrix n m R) (Q : Matrix m n R) {a : R} {b : S}
    (he : ψ a = b • (1 : Matrix l l S))
    (hPQ : P * Q = a • (1 : Matrix n n R)) (hQP : Q * P = a • (1 : Matrix m m R))
    (hf : ∀ j, φ (d j b) = 0) :
    φ (sval d (expandRect ψ P) (expandRect ψ Q)) = φ (ψ (sval D P Q)).trace := by
  have hq := quotient_sval d φ (expandRect ψ P) (expandRect ψ Q)
    (expandRect_prod_scalar ψ P Q he hPQ) (expandRect_prod_scalar ψ Q P he hQP) hf
    (fun j => repeatBlock n (C j)) (fun j => repeatBlock m (C j))
  rw [← hq]
  have hP (j) : adjustP (expandRect ψ P) ((expandRect ψ P).map (d j))
      (repeatBlock n (C j)) (repeatBlock m (C j)) = expandRect ψ (P.map (D j)) :=
    (expandRect_derivative ψ (D j) (d j) (C j) (h j) P).symm
  have hQ (j) : adjustQ (expandRect ψ Q) ((expandRect ψ Q).map (d j))
      (repeatBlock n (C j)) (repeatBlock m (C j)) = expandRect ψ (Q.map (D j)) :=
    (expandRect_derivative ψ (D j) (d j) (C j) (h j) Q).symm
  simp only [sval, sprod, hP, hQ, ← expandRect_mul, trace_expandRect, map_sub,
    Matrix.trace_sub]

end Restriction

end KoszulTrace.Supertrace
