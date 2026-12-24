import Proposal.QcrMonomials
import Proposal.PfChartBlock

/-!
# From exchange orbits to quadratic generators

The integral coordinate change and the orbit expansions come from
QcrPfaffianFamily in the former solution. Here the mixed products are
ordered 00, 01, 02, 11, 12, in agreement with the chart. This module
does not depend on its incidence or support constructions.

Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation
noncomputable section
open MvPolynomial QcrMonomials

/-- Eliminate the fixed coordinate index without constructing an enumeration witness. -/
private theorem fin40_cases {P : Fin 40 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19)
    (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23)
    (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27)
    (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31)
    (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35)
    (h36 : P 36) (h37 : P 37) (h38 : P 38) (h39 : P 39)
    (i : Fin 40) : P i :=
  (Fin.cases (motive := P) h0 <| Fin.cases h1 <| Fin.cases h2 <| Fin.cases h3 <| Fin.cases h4 <|
    Fin.cases h5 <| Fin.cases h6 <| Fin.cases h7 <| Fin.cases h8 <| Fin.cases h9 <|
    Fin.cases h10 <| Fin.cases h11 <| Fin.cases h12 <| Fin.cases h13 <| Fin.cases h14 <|
    Fin.cases h15 <| Fin.cases h16 <| Fin.cases h17 <| Fin.cases h18 <| Fin.cases h19 <|
    Fin.cases h20 <| Fin.cases h21 <| Fin.cases h22 <| Fin.cases h23 <| Fin.cases h24 <|
    Fin.cases h25 <| Fin.cases h26 <| Fin.cases h27 <| Fin.cases h28 <| Fin.cases h29 <|
    Fin.cases h30 <| Fin.cases h31 <| Fin.cases h32 <| Fin.cases h33 <| Fin.cases h34 <|
    Fin.cases h35 <| Fin.cases h36 <| Fin.cases h37 <| Fin.cases h38 <| Fin.cases h39 <|
    fun j => Fin.elim0 j) i

variable {R : Type*} [CommRing R]

def orbitCoordinates (v : Fin 40 → R) : Fin 40 → R :=
  fun i ↦ match i.val with
  | 0 => v 19
  | 1 => v 18
  | 2 => v 17
  | 3 => v 16
  | 4 => v 39
  | 5 => v 38
  | 6 => v 15
  | 7 => 2 * v 12 + v 35
  | 8 => v 14
  | 9 => 2 * v 11 + v 34
  | 10 => v 13
  | 11 => v 37
  | 12 => v 12
  | 13 => 3 * v 10 + v 33
  | 14 => v 11
  | 15 => v 10
  | 16 => v 31
  | 17 => v 30
  | 18 => v 27
  | 19 => v 26
  | 20 => v 29
  | 21 => v 25
  | 22 => v 9
  | 23 => 2 * v 3 + v 23
  | 24 => v 8
  | 25 => 2 * v 2 + v 22
  | 26 => v 7
  | 27 => v 36
  | 28 => v 6
  | 29 => 2 * v 4 + v 32
  | 30 => 2 * v 1 + v 21
  | 31 => v 5
  | 32 => v 4
  | 33 => v 28
  | 34 => v 24
  | 35 => v 3
  | 36 => 3 * v 0 + v 20
  | 37 => v 2
  | 38 => v 1
  | _ => v 0

def seedCoordinates (v : Fin 40 → R) : Fin 40 → R :=
  fun i ↦ match i.val with
  | 0 => v 39
  | 1 => v 38
  | 2 => v 37
  | 3 => v 35
  | 4 => v 32
  | 5 => v 31
  | 6 => v 28
  | 7 => v 26
  | 8 => v 24
  | 9 => v 22
  | 10 => v 15
  | 11 => v 14
  | 12 => v 12
  | 13 => v 10
  | 14 => v 8
  | 15 => v 6
  | 16 => v 3
  | 17 => v 2
  | 18 => v 1
  | 19 => v 0
  | 20 => v 36 - 3 * v 39
  | 21 => v 30 - 2 * v 38
  | 22 => v 25 - 2 * v 37
  | 23 => v 23 - 2 * v 35
  | 24 => v 34
  | 25 => v 21
  | 26 => v 19
  | 27 => v 18
  | 28 => v 33
  | 29 => v 20
  | 30 => v 17
  | 31 => v 16
  | 32 => v 29 - 2 * v 32
  | 33 => v 13 - 3 * v 15
  | 34 => v 9 - 2 * v 14
  | 35 => v 7 - 2 * v 12
  | 36 => v 27
  | 37 => v 11
  | 38 => v 5
  | _ => v 4

theorem seed_orbit (v : Fin 40 → R) : seedCoordinates (orbitCoordinates v) = v := by
  funext i
  fin_cases i <;> simp [seedCoordinates, orbitCoordinates]

theorem map_seed {S : Type*} [CommRing S] (φ : R →+* S) (v : Fin 40 → R) :
    φ ∘ seedCoordinates v = seedCoordinates (φ ∘ v) := by
  funext i
  fin_cases i <;> simp [seedCoordinates, map_ofNat]

private def orbitExpansion (R : Type*) [CommRing R] : Fin 40 → MvPolynomial (Fin 6) R :=
  let x : Fin 6 → MvPolynomial (Fin 6) R := X
  fun i ↦ match i.val with
  | 0 => x 5 ^ 6
  | 1 => x 2 ^ 2 * x 5 ^ 4
  | 2 => x 2 ^ 4 * x 5 ^ 2
  | 3 => x 2 ^ 6
  | 4 => x 1 * x 2 * x 4 * x 5 ^ 3
  | 5 => x 1 * x 2 ^ 3 * x 4 * x 5
  | 6 => x 1 ^ 2 * x 5 ^ 4 + x 4 ^ 2 * x 5 ^ 4
  | 7 => x 1 ^ 2 * x 4 ^ 2 * x 5 ^ 2
  | 8 => x 1 ^ 2 * x 2 ^ 2 * x 5 ^ 2 + x 2 ^ 2 * x 4 ^ 2 * x 5 ^ 2
  | 9 => x 1 ^ 2 * x 2 ^ 2 * x 4 ^ 2
  | 10 => x 1 ^ 2 * x 2 ^ 4 + x 2 ^ 4 * x 4 ^ 2
  | 11 => x 1 ^ 3 * x 2 * x 4 * x 5 + x 1 * x 2 * x 4 ^ 3 * x 5
  | 12 => x 1 ^ 4 * x 5 ^ 2 + x 4 ^ 4 * x 5 ^ 2
  | 13 => x 1 ^ 4 * x 4 ^ 2 + x 1 ^ 2 * x 4 ^ 4
  | 14 => x 1 ^ 4 * x 2 ^ 2 + x 2 ^ 2 * x 4 ^ 4
  | 15 => x 1 ^ 6 + x 4 ^ 6
  | 16 => x 0 * x 2 * x 3 * x 5 ^ 3
  | 17 => x 0 * x 2 ^ 3 * x 3 * x 5
  | 18 => x 0 * x 1 * x 3 * x 4 * x 5 ^ 2
  | 19 => x 0 * x 1 * x 2 ^ 2 * x 3 * x 4
  | 20 => x 0 * x 1 ^ 2 * x 2 * x 3 * x 5 + x 0 * x 2 * x 3 * x 4 ^ 2 * x 5
  | 21 => x 0 * x 1 ^ 3 * x 3 * x 4 + x 0 * x 1 * x 3 * x 4 ^ 3
  | 22 => x 0 ^ 2 * x 5 ^ 4 + x 3 ^ 2 * x 5 ^ 4
  | 23 => x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2
  | 24 => x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2 + x 2 ^ 2 * x 3 ^ 2 * x 5 ^ 2
  | 25 => x 0 ^ 2 * x 2 ^ 2 * x 3 ^ 2
  | 26 => x 0 ^ 2 * x 2 ^ 4 + x 2 ^ 4 * x 3 ^ 2
  | 27 => x 0 ^ 2 * x 1 * x 2 * x 4 * x 5 + x 1 * x 2 * x 3 ^ 2 * x 4 * x 5
  | 28 => x 0 ^ 2 * x 1 ^ 2 * x 5 ^ 2 + x 1 ^ 2 * x 3 ^ 2 * x 5 ^ 2 + x 0 ^ 2 * x 4 ^ 2 * x 5 ^ 2 +
    x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
  | 29 => x 0 ^ 2 * x 1 ^ 2 * x 4 ^ 2 + x 1 ^ 2 * x 3 ^ 2 * x 4 ^ 2
  | 30 => x 0 ^ 2 * x 1 ^ 2 * x 3 ^ 2 + x 0 ^ 2 * x 3 ^ 2 * x 4 ^ 2
  | 31 => x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 + x 0 ^ 2 * x 2 ^ 2 * x 4 ^ 2 +
    x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2
  | 32 => x 0 ^ 2 * x 1 ^ 4 + x 1 ^ 4 * x 3 ^ 2 + x 0 ^ 2 * x 4 ^ 4 + x 3 ^ 2 * x 4 ^ 4
  | 33 => x 0 ^ 3 * x 2 * x 3 * x 5 + x 0 * x 2 * x 3 ^ 3 * x 5
  | 34 => x 0 ^ 3 * x 1 * x 3 * x 4 + x 0 * x 1 * x 3 ^ 3 * x 4
  | 35 => x 0 ^ 4 * x 5 ^ 2 + x 3 ^ 4 * x 5 ^ 2
  | 36 => x 0 ^ 4 * x 3 ^ 2 + x 0 ^ 2 * x 3 ^ 4
  | 37 => x 0 ^ 4 * x 2 ^ 2 + x 2 ^ 2 * x 3 ^ 4
  | 38 => x 0 ^ 4 * x 1 ^ 2 + x 1 ^ 2 * x 3 ^ 4 + x 0 ^ 4 * x 4 ^ 2 + x 3 ^ 4 * x 4 ^ 2
  | _ => x 0 ^ 6 + x 3 ^ 6

private theorem orbitPoly_expansion_0 :
    orbitPoly R (E40 0) = orbitExpansion R 0 := by
  change orbitPoly R (E40 0) = X 5 ^ 6
  have ho : orbitFinset (E40 0) = {![0, 0, 0, 0, 0, 6]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_1 :
    orbitPoly R (E40 1) = orbitExpansion R 1 := by
  change orbitPoly R (E40 1) = X 2 ^ 2 * X 5 ^ 4
  have ho : orbitFinset (E40 1) = {![0, 0, 2, 0, 0, 4]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_2 :
    orbitPoly R (E40 2) = orbitExpansion R 2 := by
  change orbitPoly R (E40 2) = X 2 ^ 4 * X 5 ^ 2
  have ho : orbitFinset (E40 2) = {![0, 0, 4, 0, 0, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_3 :
    orbitPoly R (E40 3) = orbitExpansion R 3 := by
  change orbitPoly R (E40 3) = X 2 ^ 6
  have ho : orbitFinset (E40 3) = {![0, 0, 6, 0, 0, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_4 :
    orbitPoly R (E40 4) = orbitExpansion R 4 := by
  change orbitPoly R (E40 4) = X 1 * X 2 * X 4 * X 5 ^ 3
  have ho : orbitFinset (E40 4) = {![0, 1, 1, 0, 1, 3]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_5 :
    orbitPoly R (E40 5) = orbitExpansion R 5 := by
  change orbitPoly R (E40 5) = X 1 * X 2 ^ 3 * X 4 * X 5
  have ho : orbitFinset (E40 5) = {![0, 1, 3, 0, 1, 1]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_6 :
    orbitPoly R (E40 6) = orbitExpansion R 6 := by
  change orbitPoly R (E40 6) = X 1 ^ 2 * X 5 ^ 4 + X 4 ^ 2 * X 5 ^ 4
  have ho : orbitFinset (E40 6) = {![0, 2, 0, 0, 0, 4], ![0, 0, 0, 0, 2, 4]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_7 :
    orbitPoly R (E40 7) = orbitExpansion R 7 := by
  change orbitPoly R (E40 7) = X 1 ^ 2 * X 4 ^ 2 * X 5 ^ 2
  have ho : orbitFinset (E40 7) = {![0, 2, 0, 0, 2, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_8 :
    orbitPoly R (E40 8) = orbitExpansion R 8 := by
  change orbitPoly R (E40 8) = X 1 ^ 2 * X 2 ^ 2 * X 5 ^ 2 + X 2 ^ 2 * X 4 ^ 2 * X 5 ^ 2
  have ho : orbitFinset (E40 8) = {![0, 2, 2, 0, 0, 2], ![0, 0, 2, 0, 2, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_9 :
    orbitPoly R (E40 9) = orbitExpansion R 9 := by
  change orbitPoly R (E40 9) = X 1 ^ 2 * X 2 ^ 2 * X 4 ^ 2
  have ho : orbitFinset (E40 9) = {![0, 2, 2, 0, 2, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_10 :
    orbitPoly R (E40 10) = orbitExpansion R 10 := by
  change orbitPoly R (E40 10) = X 1 ^ 2 * X 2 ^ 4 + X 2 ^ 4 * X 4 ^ 2
  have ho : orbitFinset (E40 10) = {![0, 2, 4, 0, 0, 0], ![0, 0, 4, 0, 2, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_11 :
    orbitPoly R (E40 11) = orbitExpansion R 11 := by
  change orbitPoly R (E40 11) = X 1 ^ 3 * X 2 * X 4 * X 5 + X 1 * X 2 * X 4 ^ 3 * X 5
  have ho : orbitFinset (E40 11) = {![0, 3, 1, 0, 1, 1], ![0, 1, 1, 0, 3, 1]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_12 :
    orbitPoly R (E40 12) = orbitExpansion R 12 := by
  change orbitPoly R (E40 12) = X 1 ^ 4 * X 5 ^ 2 + X 4 ^ 4 * X 5 ^ 2
  have ho : orbitFinset (E40 12) = {![0, 4, 0, 0, 0, 2], ![0, 0, 0, 0, 4, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_13 :
    orbitPoly R (E40 13) = orbitExpansion R 13 := by
  change orbitPoly R (E40 13) = X 1 ^ 4 * X 4 ^ 2 + X 1 ^ 2 * X 4 ^ 4
  have ho : orbitFinset (E40 13) = {![0, 4, 0, 0, 2, 0], ![0, 2, 0, 0, 4, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_14 :
    orbitPoly R (E40 14) = orbitExpansion R 14 := by
  change orbitPoly R (E40 14) = X 1 ^ 4 * X 2 ^ 2 + X 2 ^ 2 * X 4 ^ 4
  have ho : orbitFinset (E40 14) = {![0, 4, 2, 0, 0, 0], ![0, 0, 2, 0, 4, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_15 :
    orbitPoly R (E40 15) = orbitExpansion R 15 := by
  change orbitPoly R (E40 15) = X 1 ^ 6 + X 4 ^ 6
  have ho : orbitFinset (E40 15) = {![0, 6, 0, 0, 0, 0], ![0, 0, 0, 0, 6, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_16 :
    orbitPoly R (E40 16) = orbitExpansion R 16 := by
  change orbitPoly R (E40 16) = X 0 * X 2 * X 3 * X 5 ^ 3
  have ho : orbitFinset (E40 16) = {![1, 0, 1, 1, 0, 3]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_17 :
    orbitPoly R (E40 17) = orbitExpansion R 17 := by
  change orbitPoly R (E40 17) = X 0 * X 2 ^ 3 * X 3 * X 5
  have ho : orbitFinset (E40 17) = {![1, 0, 3, 1, 0, 1]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_18 :
    orbitPoly R (E40 18) = orbitExpansion R 18 := by
  change orbitPoly R (E40 18) = X 0 * X 1 * X 3 * X 4 * X 5 ^ 2
  have ho : orbitFinset (E40 18) = {![1, 1, 0, 1, 1, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_19 :
    orbitPoly R (E40 19) = orbitExpansion R 19 := by
  change orbitPoly R (E40 19) = X 0 * X 1 * X 2 ^ 2 * X 3 * X 4
  have ho : orbitFinset (E40 19) = {![1, 1, 2, 1, 1, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_20 :
    orbitPoly R (E40 20) = orbitExpansion R 20 := by
  change orbitPoly R (E40 20) = X 0 * X 1 ^ 2 * X 2 * X 3 * X 5 + X 0 * X 2 * X 3 * X 4 ^ 2 * X 5
  have ho : orbitFinset (E40 20) = {![1, 2, 1, 1, 0, 1], ![1, 0, 1, 1, 2, 1]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_21 :
    orbitPoly R (E40 21) = orbitExpansion R 21 := by
  change orbitPoly R (E40 21) = X 0 * X 1 ^ 3 * X 3 * X 4 + X 0 * X 1 * X 3 * X 4 ^ 3
  have ho : orbitFinset (E40 21) = {![1, 3, 0, 1, 1, 0], ![1, 1, 0, 1, 3, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_22 :
    orbitPoly R (E40 22) = orbitExpansion R 22 := by
  change orbitPoly R (E40 22) = X 0 ^ 2 * X 5 ^ 4 + X 3 ^ 2 * X 5 ^ 4
  have ho : orbitFinset (E40 22) = {![2, 0, 0, 0, 0, 4], ![0, 0, 0, 2, 0, 4]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_23 :
    orbitPoly R (E40 23) = orbitExpansion R 23 := by
  change orbitPoly R (E40 23) = X 0 ^ 2 * X 3 ^ 2 * X 5 ^ 2
  have ho : orbitFinset (E40 23) = {![2, 0, 0, 2, 0, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_24 :
    orbitPoly R (E40 24) = orbitExpansion R 24 := by
  change orbitPoly R (E40 24) = X 0 ^ 2 * X 2 ^ 2 * X 5 ^ 2 + X 2 ^ 2 * X 3 ^ 2 * X 5 ^ 2
  have ho : orbitFinset (E40 24) = {![2, 0, 2, 0, 0, 2], ![0, 0, 2, 2, 0, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_25 :
    orbitPoly R (E40 25) = orbitExpansion R 25 := by
  change orbitPoly R (E40 25) = X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 2
  have ho : orbitFinset (E40 25) = {![2, 0, 2, 2, 0, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_26 :
    orbitPoly R (E40 26) = orbitExpansion R 26 := by
  change orbitPoly R (E40 26) = X 0 ^ 2 * X 2 ^ 4 + X 2 ^ 4 * X 3 ^ 2
  have ho : orbitFinset (E40 26) = {![2, 0, 4, 0, 0, 0], ![0, 0, 4, 2, 0, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_27 :
    orbitPoly R (E40 27) = orbitExpansion R 27 := by
  change orbitPoly R (E40 27) = X 0 ^ 2 * X 1 * X 2 * X 4 * X 5 + X 1 * X 2 * X 3 ^ 2 * X 4 * X 5
  have ho : orbitFinset (E40 27) = {![2, 1, 1, 0, 1, 1], ![0, 1, 1, 2, 1, 1]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_28 :
    orbitPoly R (E40 28) = orbitExpansion R 28 := by
  change orbitPoly R (E40 28) = X 0 ^ 2 * X 1 ^ 2 * X 5 ^ 2 + X 1 ^ 2 * X 3 ^ 2 * X 5 ^ 2 + X 0 ^
  2 * X 4 ^ 2 * X 5 ^ 2 + X 3 ^ 2 * X 4 ^ 2 * X 5 ^ 2
  have ho : orbitFinset (E40 28) = {![2, 2, 0, 0, 0, 2], ![0, 2, 0, 2, 0, 2], ![2, 0, 0, 0, 2, 2],
    ![0, 0, 0, 2, 2, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_29 :
    orbitPoly R (E40 29) = orbitExpansion R 29 := by
  change orbitPoly R (E40 29) = X 0 ^ 2 * X 1 ^ 2 * X 4 ^ 2 + X 1 ^ 2 * X 3 ^ 2 * X 4 ^ 2
  have ho : orbitFinset (E40 29) = {![2, 2, 0, 0, 2, 0], ![0, 2, 0, 2, 2, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_30 :
    orbitPoly R (E40 30) = orbitExpansion R 30 := by
  change orbitPoly R (E40 30) = X 0 ^ 2 * X 1 ^ 2 * X 3 ^ 2 + X 0 ^ 2 * X 3 ^ 2 * X 4 ^ 2
  have ho : orbitFinset (E40 30) = {![2, 2, 0, 2, 0, 0], ![2, 0, 0, 2, 2, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_31 :
    orbitPoly R (E40 31) = orbitExpansion R 31 := by
  change orbitPoly R (E40 31) = X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 + X 0 ^
  2 * X 2 ^ 2 * X 4 ^ 2 + X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2
  have ho : orbitFinset (E40 31) = {![2, 2, 2, 0, 0, 0], ![0, 2, 2, 2, 0, 0], ![2, 0, 2, 0, 2, 0],
    ![0, 0, 2, 2, 2, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_32 :
    orbitPoly R (E40 32) = orbitExpansion R 32 := by
  change orbitPoly R (E40 32) = X 0 ^ 2 * X 1 ^ 4 + X 1 ^ 4 * X 3 ^ 2 + X 0 ^ 2 * X 4 ^ 4 + X 3 ^
  2 * X 4 ^ 4
  have ho : orbitFinset (E40 32) = {![2, 4, 0, 0, 0, 0], ![0, 4, 0, 2, 0, 0], ![2, 0, 0, 0, 4, 0],
    ![0, 0, 0, 2, 4, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_33 :
    orbitPoly R (E40 33) = orbitExpansion R 33 := by
  change orbitPoly R (E40 33) = X 0 ^ 3 * X 2 * X 3 * X 5 + X 0 * X 2 * X 3 ^ 3 * X 5
  have ho : orbitFinset (E40 33) = {![3, 0, 1, 1, 0, 1], ![1, 0, 1, 3, 0, 1]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_34 :
    orbitPoly R (E40 34) = orbitExpansion R 34 := by
  change orbitPoly R (E40 34) = X 0 ^ 3 * X 1 * X 3 * X 4 + X 0 * X 1 * X 3 ^ 3 * X 4
  have ho : orbitFinset (E40 34) = {![3, 1, 0, 1, 1, 0], ![1, 1, 0, 3, 1, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_35 :
    orbitPoly R (E40 35) = orbitExpansion R 35 := by
  change orbitPoly R (E40 35) = X 0 ^ 4 * X 5 ^ 2 + X 3 ^ 4 * X 5 ^ 2
  have ho : orbitFinset (E40 35) = {![4, 0, 0, 0, 0, 2], ![0, 0, 0, 4, 0, 2]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_36 :
    orbitPoly R (E40 36) = orbitExpansion R 36 := by
  change orbitPoly R (E40 36) = X 0 ^ 4 * X 3 ^ 2 + X 0 ^ 2 * X 3 ^ 4
  have ho : orbitFinset (E40 36) = {![4, 0, 0, 2, 0, 0], ![2, 0, 0, 4, 0, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_37 :
    orbitPoly R (E40 37) = orbitExpansion R 37 := by
  change orbitPoly R (E40 37) = X 0 ^ 4 * X 2 ^ 2 + X 2 ^ 2 * X 3 ^ 4
  have ho : orbitFinset (E40 37) = {![4, 0, 2, 0, 0, 0], ![0, 0, 2, 4, 0, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion_38 :
    orbitPoly R (E40 38) = orbitExpansion R 38 := by
  change orbitPoly R (E40 38) = X 0 ^ 4 * X 1 ^ 2 + X 1 ^ 2 * X 3 ^ 4 + X 0 ^ 4 * X 4 ^ 2 + X 3 ^
  4 * X 4 ^ 2
  have ho : orbitFinset (E40 38) = {![4, 2, 0, 0, 0, 0], ![0, 2, 0, 4, 0, 0], ![4, 0, 0, 0, 2, 0],
    ![0, 0, 0, 4, 2, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]
  ring

private theorem orbitPoly_expansion_39 :
    orbitPoly R (E40 39) = orbitExpansion R 39 := by
  change orbitPoly R (E40 39) = X 0 ^ 6 + X 3 ^ 6
  have ho : orbitFinset (E40 39) = {![6, 0, 0, 0, 0, 0], ![0, 0, 0, 6, 0, 0]} := by decide +kernel
  rw [orbitPoly, ho]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_expansion (i : Fin 40) :
    orbitPoly R (E40 i) = orbitExpansion R i := by
  apply fin40_cases (i := i)
  · exact orbitPoly_expansion_0
  · exact orbitPoly_expansion_1
  · exact orbitPoly_expansion_2
  · exact orbitPoly_expansion_3
  · exact orbitPoly_expansion_4
  · exact orbitPoly_expansion_5
  · exact orbitPoly_expansion_6
  · exact orbitPoly_expansion_7
  · exact orbitPoly_expansion_8
  · exact orbitPoly_expansion_9
  · exact orbitPoly_expansion_10
  · exact orbitPoly_expansion_11
  · exact orbitPoly_expansion_12
  · exact orbitPoly_expansion_13
  · exact orbitPoly_expansion_14
  · exact orbitPoly_expansion_15
  · exact orbitPoly_expansion_16
  · exact orbitPoly_expansion_17
  · exact orbitPoly_expansion_18
  · exact orbitPoly_expansion_19
  · exact orbitPoly_expansion_20
  · exact orbitPoly_expansion_21
  · exact orbitPoly_expansion_22
  · exact orbitPoly_expansion_23
  · exact orbitPoly_expansion_24
  · exact orbitPoly_expansion_25
  · exact orbitPoly_expansion_26
  · exact orbitPoly_expansion_27
  · exact orbitPoly_expansion_28
  · exact orbitPoly_expansion_29
  · exact orbitPoly_expansion_30
  · exact orbitPoly_expansion_31
  · exact orbitPoly_expansion_32
  · exact orbitPoly_expansion_33
  · exact orbitPoly_expansion_34
  · exact orbitPoly_expansion_35
  · exact orbitPoly_expansion_36
  · exact orbitPoly_expansion_37
  · exact orbitPoly_expansion_38
  · exact orbitPoly_expansion_39

theorem family_seed (v : Fin 40 → R) :
    family (seedCoordinates v) = ∑ i : Fin 40, C (v i) * orbitPoly R (E40 i) := by
  simp only [orbitPoly_expansion]
  simp [family, atForty, atCubic, atMixed, atForm, Fin.sum_univ_succ, triples, z, pairs,
    seedCoordinates, orbitExpansion, map_ofNat]
  ring

end
end PfaffianCurrent.Separation.Presentation
