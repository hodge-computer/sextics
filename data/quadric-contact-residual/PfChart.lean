import Proposal.ChartPrimitive

/-!
# The paired-exchange presentation

We use the 42 parameters in order c, the nine four-vectors for N in row
order, the four-vector for R, and s. The output consists of the twenty
cubics in the z variables, followed by the four coefficients of each of
p₀², p₀p₁, p₀p₂, p₁² and p₁p₂. In particular p₂² contributes to the
first twenty coefficients.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation
open Matrix
noncomputable section

abbrev Input (R : Type*) := Fin 42 → R
abbrev Form (R : Type*) := Fin 4 → R

variable {R S : Type*} [CommRing R] [CommRing S]

def slot (i j : Fin 3) (k : Fin 4) : Fin 42 :=
  ⟨1 + 12*i.val + 4*j.val + k.val, by omega⟩

def n (w : Input R) (i j : Fin 3) (k : Fin 4) : R := w (slot i j k)

def r (w : Input R) (k : Fin 4) : R := w ⟨37 + k.val, by omega⟩

def z0 : Form R := ![1, 0, 0, 0]
def z1 : Form R := ![0, 1, 0, 0]
def z2 : Form R := ![0, 0, 1, 0]
def z3 : Form R := ![0, 0, 0, 1]

def triples : Fin 20 → Fin 4 × Fin 4 × Fin 4 :=
  ![(0,0,0), (0,0,1), (0,0,2), (0,0,3), (0,1,1), (0,1,2), (0,1,3),
    (0,2,2), (0,2,3), (0,3,3), (1,1,1), (1,1,2), (1,1,3), (1,2,2),
    (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)]

/-- Coefficients of the product of three linear forms. -/
def cubic (a b c : Form R) (t : Fin 20) : R :=
  let (i,j,k) := triples t
  a i * b j * c k +
    (if i = j then 0 else a j * b i * c k + a j * b k * c i * (if j = k then 0 else 1)) +
    (if j = k then 0 else a i * b k * c j + a k * b i * c j * (if i = j then 0 else 1)) +
    (if i = k then 0 else a k * b j * c i)

def determinant (w : Input R) (t : Fin 20) : R :=
  let m := n w
  cubic (m 0 0) (m 1 1) (m 2 2) t + cubic (m 0 1) (m 1 2) (m 2 0) t +
  cubic (m 0 2) (m 1 0) (m 2 1) t - cubic (m 0 2) (m 1 1) (m 2 0) t -
  cubic (m 0 1) (m 1 0) (m 2 2) t - cubic (m 0 0) (m 1 2) (m 2 1) t

def purePart (w : Input R) (t : Fin 20) : R :=
  w 0 * determinant w t + cubic z2 z3 (n w 2 2) t +
  cubic z0 z0 (r w) t - w 41 ^ 2 * cubic z1 z1 (r w) t

def mixed (w : Input R) (i : Fin 5) (j : Fin 4) : R :=
  let m := n w
  ![m 0 0 j - 4 * r w j, m 0 1 j + m 1 0 j, m 0 2 j + m 2 0 j,
    m 1 1 j + 4 * w 41 ^ 2 * r w j, m 1 2 j + m 2 1 j] i

def output (w : Input R) : Fin 40 → R :=
  Fin.append (purePart w) (fun i : Fin 20 => mixed w (@Fin.divNat 5 4 i) (@Fin.modNat 5 4 i))

theorem map_cubic (φ : R →+* S) (a b c : Form R) (t : Fin 20) :
    φ (cubic a b c t) = cubic (φ ∘ a) (φ ∘ b) (φ ∘ c) t := by
  simp [cubic, apply_ite φ]

theorem map_mixed (φ : R →+* S) (w : Input R) (i : Fin 5) (j : Fin 4) :
    φ (mixed w i j) = mixed (φ ∘ w) i j := by
  fin_cases i <;> simp [mixed, n, r, map_ofNat]

theorem map_output (φ : R →+* S) (w : Input R) (t : Fin 40) :
    φ (output w t) = output (φ ∘ w) t := by
  have h₀ : φ ∘ z0 = z0 := by funext i; fin_cases i <;> simp [z0]
  have h₁ : φ ∘ z1 = z1 := by funext i; fin_cases i <;> simp [z1]
  have h₂ : φ ∘ z2 = z2 := by funext i; fin_cases i <;> simp [z2]
  have h₃ : φ ∘ z3 = z3 := by funext i; fin_cases i <;> simp [z3]
  refine Fin.addCases (m := 20) (n := 20) (fun j => ?_) (fun j => ?_) t
  · simp only [output, Fin.append_left, purePart, determinant, map_add, map_sub, map_mul,
      map_pow, map_cubic, h₀, h₁, h₂, h₃]
    rfl
  · simp only [output, Fin.append_right, map_mixed]

end
end PfaffianCurrent.Separation.Presentation
