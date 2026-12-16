import HodgeComputer.Constructions.DoubleOctic.CliffordMatrix

/-!
# The trace class of a scalar-square matrix

Change of basis, exact sequences and restriction of scalars in the
trace argument of Section 5. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Trace

open Matrix DoubleOctic.CliffordMatrix

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {n m l : Type*} [Fintype n] [Fintype m] [Fintype l]

/-- The order of the five factors matters. -/
def product5 (X : Fin 5 → Matrix n n R) := X 0 * X 1 * X 2 * X 3 * X 4

def value (D : Fin 5 → Derivation ℤ R R) (B : Matrix n n R) : R :=
  (product5 fun j => B.map (D j)).trace

theorem value_upper (D : Fin 5 → Derivation ℤ R R)
    (B : Matrix n n R) (U : Matrix n m R) (C : Matrix m m R) :
    value D (fromBlocks B U 0 C) = value D B + value D C := by
  simp only [value, product5, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
  exact trace_upper (fun j => B.map (D j)) (fun j => U.map (D j)) (fun j => C.map (D j))

theorem value_zero (D : Fin 5 → Derivation ℤ R R)
    (B : Matrix n n R) (h : B.map (D 4) = 0) : value D B = 0 := by
  simp only [value, product5, h, Matrix.mul_zero, trace_zero]

variable [DecidableEq n] [DecidableEq m]

omit [DecidableEq m] in
private theorem trace_transport (P : Matrix n m R) (Q : Matrix m n R)
    (h : P * Q = 1) (X : Fin 5 → Matrix n n R) :
    (product5 fun j => Q * X j * P).trace = (product5 X).trace := by
  have e (A B : Matrix n n R) : (Q * A * P) * (Q * B * P) = Q * (A * B) * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ P Q, h, Matrix.mul_one,
      Matrix.mul_assoc Q]
  simp only [product5, e]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc P, h, Matrix.one_mul]

private theorem derivative_transport (δ : Derivation ℤ R R)
    (A : Matrix n n R) (B : Matrix m m R) (P : Matrix n m R) (Q : Matrix m n R)
    (hp : P * Q = 1) (hq : Q * P = 1) (he : A * P = P * B) :
    Q * A.map δ * P = adjust B (B.map δ) (Q * P.map δ) := by
  have h' : Q * A = B * Q := by
    rw [← Matrix.mul_one (Q * A), ← hp, ← Matrix.mul_assoc,
      Matrix.mul_assoc Q A P, he, ← Matrix.mul_assoc Q, hq, Matrix.one_mul]
  have e := congrArg (fun X => Q * X.map δ) he
  rw [matrix_leibniz, matrix_leibniz, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc Q A, h', Matrix.mul_assoc B,
    ← Matrix.mul_assoc Q P, hq, Matrix.one_mul, ← Matrix.mul_assoc Q] at e
  rw [adjust, ← add_sub_assoc, add_comm (B.map δ), ← e, add_sub_cancel_right]

theorem mapped_square (B : Matrix n n R) {f : R} (hsq : B * B = f • (1 : Matrix n n R))
    (φ : R →+* S) : B.map φ * B.map φ = φ f • (1 : Matrix n n S) := by
  rw [← Matrix.map_mul, hsq]
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Corrected factors in the quotient give the original trace, with no
requirement that the five derivations descend to that quotient. -/
theorem quotient_trace (D : Fin 5 → Derivation ℤ R R) (φ : R →+* S)
    (B : Matrix n n R) {f : R} (hsq : B * B = f • (1 : Matrix n n R))
    (hf : ∀ j, φ (D j f) = 0) (C : Fin 5 → Matrix n n R) :
    φ (product5 (fun j => adjust B (B.map (D j)) (C j))).trace = φ (value D B) := by
  have h (j : Fin 5) : B.map φ * B.map φ * (C j).map φ =
      (C j).map φ * (B.map φ * B.map φ) := by
    rw [mapped_square B hsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have eq := trace_adjust (B.map φ) (fun j => (B.map (D j)).map φ)
    (fun j => (C j).map φ) (fun j => odd_derivative (D j) B f hsq φ (hf j)) h
  simp only [value, product5, AddMonoidHom.map_trace, Matrix.map_mul, adjust,
    Matrix.map_add _ (map_add φ), Matrix.map_sub _ (map_sub φ)]
  exact eq

/-- Invariance even when the basic matrices P and Q depend on all five variables. -/
theorem value_change_basis (D : Fin 5 → Derivation ℤ R R) (φ : R →+* S)
    (A : Matrix n n R) (B : Matrix m m R) (P : Matrix n m R) (Q : Matrix m n R)
    (hp : P * Q = 1) (hq : Q * P = 1) (he : A * P = P * B)
    {f : R} (hsq : B * B = f • (1 : Matrix m m R)) (hf : ∀ j, φ (D j f) = 0) :
    φ (value D A) = φ (value D B) := by
  have e := trace_transport P Q hp (fun j => A.map (D j))
  simp only [derivative_transport _ A B P Q hp hq he] at e
  exact (congrArg φ e.symm).trans (quotient_trace D φ B hsq hf fun j => Q * P.map (D j))

section Restriction

/-- Replace scalar coefficients by their multiplication matrices. -/
def expand (ψ : R →+* Matrix m m S) :
    Matrix n n R →+* Matrix (n × m) (n × m) S :=
  (Matrix.compRingEquiv n m S).toRingHom.comp ψ.mapMatrix

@[simp] theorem expand_apply (ψ : R →+* Matrix m m S) (B : Matrix n n R) (i k j l) :
    expand ψ B (i, k) (j, l) = ψ (B i j) k l := rfl

/-- The matrix trace after restriction is the trace of the original trace. -/
theorem trace_expand (ψ : R →+* Matrix m m S) (B : Matrix n n R) :
    (expand ψ B).trace = (ψ B.trace).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, expand_apply,
    map_sum, Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem expand_square (ψ : R →+* Matrix m m S)
    (B : Matrix n n R) {a : R} {b : S}
    (he : ψ a = b • (1 : Matrix m m S)) (hsq : B * B = a • (1 : Matrix n n R)) :
    expand ψ B * expand ψ B = b • (1 : Matrix (n × m) (n × m) S) := by
  rw [← map_mul, hsq]
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl, he]

/-- The same basis connection on each block. -/
def repeatBlock (n : Type*) [Fintype n] [DecidableEq n] (C : Matrix m m S) :
    Matrix (n × m) (n × m) S :=
  Matrix.compRingEquiv n m S (Matrix.diagonal fun _ => C)

theorem expand_derivative (ψ : R →+* Matrix m m S)
    (δ : Derivation ℤ R R) (d : Derivation ℤ S S) (C : Matrix m m S)
    (h : ∀ a, ψ (δ a) = adjust (ψ a) ((ψ a).map d) C) (B : Matrix n n R) :
    expand ψ (B.map δ) =
      adjust (expand ψ B) ((expand ψ B).map d) (repeatBlock n C) := by
  change _ = adjust (Matrix.compRingEquiv n m S (B.map ψ)) _
    (Matrix.compRingEquiv n m S _)
  rw [adjust, ← map_mul, ← map_mul]
  ext ⟨i, k⟩ ⟨j, l⟩
  change ψ (δ (B i j)) k l = d (ψ (B i j) k l) +
    (((Matrix.diagonal fun _ : n => C) * (B.map ψ)) i j k l -
      ((B.map ψ) * Matrix.diagonal fun _ : n => C) i j k l)
  rw [h, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rfl

/-- Change from a scalar derivation to the differentiated multiplication
matrix in the chosen field basis. All five corrections are allowed. -/
theorem value_restrict (ψ : R →+* Matrix m m S) (φ : S →+* T)
    (D : Fin 5 → Derivation ℤ R R) (d : Fin 5 → Derivation ℤ S S)
    (C : Fin 5 → Matrix m m S) (h : ∀ j a, ψ (D j a) = adjust (ψ a) ((ψ a).map (d j)) (C j))
    (B : Matrix n n R) {a : R} {b : S}
    (he : ψ a = b • (1 : Matrix m m S)) (hsq : B * B = a • (1 : Matrix n n R))
    (hf : ∀ j, φ (d j b) = 0) :
    φ (value d (expand ψ B)) = φ (ψ (value D B)).trace := by
  rw [← quotient_trace d φ (expand ψ B) (expand_square ψ B he hsq) hf
    (fun j => repeatBlock n (C j))]
  simp only [value, ← trace_expand, product5, map_mul,
    expand_derivative ψ _ _ _ (h _) B]

end Restriction
end DoubleOctic.Trace
