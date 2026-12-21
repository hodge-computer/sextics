import Proposal.PowerPresentation
import Proposal.PowerNormal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Assembly of the two ternaries

The two contact polynomials are homogeneous sextics. For the second
ternary the third exponent is even. Their coefficients therefore
reconstruct the full forms on the two coordinate planes.
-/

namespace Power.Contact
open Power.Labels Power.Family MvPolynomial
noncomputable section

variable {K : Type*} [CommRing K]

private abbrev W := ℕ × ZMod 2

private def weightA (_ : Fin 3) : W := (1,0)
private def weightB : Fin 3 → W := ![(1,0),(1,0),(1,1)]

private theorem thirty (w : Fin 3 → W) : IsWeightedHomogeneous w (30 : Ternary K) 0 := by
  simpa only [map_ofNat] using isWeightedHomogeneous_C w (30 : K)

private theorem homogeneous_A (v : Params K) : IsWeightedHomogeneous weightA (A v) (6,0) := by
  have x := isWeightedHomogeneous_X K weightA 0
  have y := isWeightedHomogeneous_X K weightA 1
  have z := isWeightedHomogeneous_X K weightA 2
  have c (j : Fin 47) := isWeightedHomogeneous_C weightA (v j)
  have hpsi : IsWeightedHomogeneous weightA (psi (C ∘ v) (X 0) (X 1) (X 2)) (5,0) := by
    unfold psi
    iterate 20 refine IsWeightedHomogeneous.add ?_ ?_
    · exact (c 4).mul (x.pow 5)
    · exact ((c 5).mul (x.pow 4)).mul y
    · exact ((c 6).mul (x.pow 3)).mul (y.pow 2)
    · exact ((c 7).mul (x.pow 2)).mul (y.pow 3)
    · exact ((c 8).mul x).mul (y.pow 4)
    · exact (c 9).mul (y.pow 5)
    · exact ((c 10).mul (x.pow 4)).mul z
    · exact (((c 11).mul (x.pow 3)).mul y).mul z
    · exact (((c 12).mul (x.pow 2)).mul (y.pow 2)).mul z
    · exact (((c 13).mul x).mul (y.pow 3)).mul z
    · exact ((c 14).mul (y.pow 4)).mul z
    · exact ((c 15).mul (x.pow 3)).mul (z.pow 2)
    · exact (((c 16).mul (x.pow 2)).mul y).mul (z.pow 2)
    · exact (((c 17).mul x).mul (y.pow 2)).mul (z.pow 2)
    · exact ((c 18).mul (y.pow 3)).mul (z.pow 2)
    · exact ((c 19).mul (x.pow 2)).mul (z.pow 3)
    · exact (((c 20).mul x).mul y).mul (z.pow 3)
    · exact ((c 21).mul (y.pow 2)).mul (z.pow 3)
    · exact ((c 22).mul x).mul (z.pow 4)
    · exact ((c 23).mul y).mul (z.pow 4)
    · exact (c 24).mul (z.pow 5)
  have hcubic : IsWeightedHomogeneous weightA (cubic (C ∘ v) (X 0) (X 1)) (3,0) := by
    unfold cubic
    iterate 3 refine IsWeightedHomogeneous.add ?_ ?_
    · exact (c 25).mul (x.pow 3)
    · exact ((c 26).mul (x.pow 2)).mul y
    · exact ((c 27).mul x).mul (y.pow 2)
    · exact (c 28).mul (y.pow 3)
  have hl := ((c 0).mul x).add ((c 1).mul y)
  have he := ((c 2).mul x).add ((c 3).mul y)
  have p := (z.sub hl).mul hpsi
  have q := (thirty (K := K) weightA).mul (hcubic.pow 2)
  have r := ((c 45).mul (x.pow 4)).mul (he.pow 2)
  have u := (c 46).mul (z.pow 6)
  have t := ((x.pow 6).add (y.pow 6)).add (z.pow 6)
  exact ((((p.add q).sub (he.pow 6)).sub r).sub u).sub t

private theorem homogeneous_B (v : Params K) : IsWeightedHomogeneous weightB (B v) (6,0) := by
  have x := isWeightedHomogeneous_X K weightB 0
  have y := isWeightedHomogeneous_X K weightB 1
  have z := isWeightedHomogeneous_X K weightB 2
  have c (j : Fin 47) := isWeightedHomogeneous_C weightB (v j)
  have hquad : IsWeightedHomogeneous weightB (quad (C ∘ v) (X 0) (X 1)) (2,0) := by
    unfold quad
    iterate 2 refine IsWeightedHomogeneous.add ?_ ?_
    · exact (c 29).mul (x.pow 2)
    · exact ((c 30).mul x).mul y
    · exact (c 31).mul (y.pow 2)
  have hlow : IsWeightedHomogeneous weightB (low (C ∘ v) (X 0) (X 1)) (4,0) := by
    unfold low
    iterate 4 refine IsWeightedHomogeneous.add ?_ ?_
    · exact (c 32).mul (x.pow 4)
    · exact ((c 33).mul (x.pow 3)).mul y
    · exact ((c 34).mul (x.pow 2)).mul (y.pow 2)
    · exact ((c 35).mul x).mul (y.pow 3)
    · exact (c 36).mul (y.pow 4)
  have hmid : IsWeightedHomogeneous weightB (mid (C ∘ v) (X 0) (X 1)) (2,0) := by
    unfold mid
    iterate 2 refine IsWeightedHomogeneous.add ?_ ?_
    · exact (c 37).mul (x.pow 2)
    · exact ((c 38).mul x).mul y
    · exact (c 39).mul (y.pow 2)
  have hother : IsWeightedHomogeneous weightB (other (C ∘ v) (X 0) (X 1)) (3,0) := by
    unfold other
    iterate 3 refine IsWeightedHomogeneous.add ?_ ?_
    · exact (c 41).mul (x.pow 3)
    · exact ((c 42).mul (x.pow 2)).mul y
    · exact ((c 43).mul x).mul (y.pow 2)
    · exact (c 44).mul (y.pow 3)
  have he := (hlow.add (hmid.mul (z.pow 2))).add ((c 40).mul (z.pow 4))
  have p := ((z.pow 2).sub hquad).mul he
  have q := (thirty (K := K) weightB).mul (hother.pow 2)
  have u := (c 46).mul (z.pow 6)
  exact ((p.sub q).add u).sub ((x.pow 6).add (y.pow 6))

private theorem collect (P : (Fin 3 →₀ ℕ) → Prop) [Fintype {a // P a}] (q : Ternary K)
    (h : ∀ a, q.coeff a ≠ 0 → P a) :
    (∑ i : {a // P a}, monomial i.val (q.coeff i.val)) = q := by
  classical
  ext a
  rw [coeff_sum]
  by_cases ha : P a
  · rw [Finset.sum_eq_single (⟨a, ha⟩ : {a // P a})]
    · simp [coeff_monomial]
    · intro i _ hi
      exact (coeff_monomial _ _ _).trans (ite_eq_right fun e => hi (Subtype.ext e))
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  · have hz : q.coeff a = 0 := by_contra fun h' => ha (h _ h')
    rw [hz]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (coeff_monomial _ _ _).trans (ite_eq_right fun e : i.val = a => ha (e ▸ i.property))

theorem assemble_A (v : Params K) : (∑ i : AIdx, monomial i.val ((A v).coeff i.val)) = A v := by
  refine collect _ _ fun a ha => ?_
  have h := congrArg Prod.fst (homogeneous_A v ha)
  rw [Finsupp.weight_eq_sum] at h
  simpa [Fin.sum_univ_succ, weightA, add_assoc] using h

theorem assemble_B (v : Params K) : (∑ i : BIdx, monomial i.val ((B v).coeff i.val)) = B v := by
  refine collect _ _ fun a ha => ?_
  have h := homogeneous_B v ha
  rw [Finsupp.weight_eq_sum] at h
  constructor
  · simpa [Fin.sum_univ_succ, weightB, add_assoc] using congrArg Prod.fst h
  · have he : (a 2 : ZMod 2) = 0 := by
      simpa [Fin.sum_univ_succ, weightB] using congrArg Prod.snd h
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp he)

private def xyz : Fin 3 → Fin 6 := ![0,1,2]
private def abz : Fin 3 → Fin 6 := ![3,4,2]

private theorem mono {n : ℕ} (a : Fin n →₀ ℕ) (c : K) :
    monomial a c = C c * ∏ i, X i ^ a i := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private theorem push_A (i : AIdx) (c : K) :
    monomial (direction (.inl i)) c = rename xyz (monomial i.val c) := by
  simp only [mono, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    map_mul, map_pow, rename_C, rename_X]
  simp [direction, xyz]

private theorem push_B (i : BIdx) (c : K) :
    monomial (direction (.inr (.inl i))) c = rename abz (monomial i.val c) := by
  simp only [mono, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    map_mul, map_pow, rename_C, rename_X]
  simp [direction, abz]
  ring

private theorem last_direction (c : K) :
    monomial (direction (.inr (.inr ()))) c = C c * X 0 ^ 4 * X 5 ^ 2 := by
  simp [mono, Fin.prod_univ_succ, direction, mul_assoc]

private theorem first_block (v : Params K) :
    (∑ i : AIdx, monomial (direction (.inl i)) ((A v).coeff i.val)) =
      first (C ∘ v) (X 0) (X 1) (X 2) - (X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6) := by
  simp only [push_A, ← map_sum, assemble_A]
  have h : (rename (R := K) xyz).toRingHom ∘ (C ∘ v) = C ∘ v := by
    funext i
    exact rename_C _ _
  rw [A, map_sub, map_add, map_add, map_pow, map_pow, map_pow, rename_X, rename_X, rename_X]
  have he := map_first (C ∘ v) (rename (R := K) xyz).toRingHom (X 0) (X 1) (X 2)
  rw [h] at he
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X] at he
  exact congrArg (· - (X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6)) he

private theorem second_block (v : Params K) :
    (∑ i : BIdx, monomial (direction (.inr (.inl i))) ((B v).coeff i.val)) =
      second (C ∘ v) (X 3) (X 4) (X 2) - (X 3 ^ 6 + X 4 ^ 6) := by
  simp only [push_B, ← map_sum, assemble_B]
  have h : (rename (R := K) abz).toRingHom ∘ (C ∘ v) = C ∘ v := by
    funext i
    exact rename_C _ _
  rw [B, map_sub, map_add, map_pow, map_pow, rename_X, rename_X]
  have he := map_second (C ∘ v) (rename (R := K) abz).toRingHom (X 0) (X 1) (X 2)
  rw [h] at he
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X] at he
  exact congrArg (· - (X 3 ^ 6 + X 4 ^ 6)) he

private theorem balance {R : Type*} [AddCommGroup R] (a b c d e p x y s : R) :
    a + (b + (c + (d + (e + p)))) + (x - (a + b + c) + (y - (d + e) + s)) =
      x + y + p + s := by
  abel

theorem family_params {K : Type} [Field K] (v : Params K) :
    Power.Family.family (params v) = polynomial v := by
  rw [family, perturb, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [show (Finset.univ : Finset Unit) = {()} by decide, Finset.sum_singleton]
  simp only [params]
  rw [first_block, second_block, last_direction, polynomial]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact balance (X 0 ^ 6) (X 1 ^ 6) (X 2 ^ 6) (X 3 ^ 6) (X 4 ^ 6) (X 5 ^ 6)
    (first (C ∘ v) (X 0) (X 1) (X 2)) (second (C ∘ v) (X 3) (X 4) (X 2))
    (C (v 45) * X 0 ^ 4 * X 5 ^ 2)

end
end Power.Contact
