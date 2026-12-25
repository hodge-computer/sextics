import HodgeComputer.Constructions.TwistedDeRham.Specialization

/-! Extract a coefficient of a simple pole even when its primitive is singular
in the parameter. Derivations on the coefficient field are arbitrary. -/
noncomputable section
open TwistedDeRham TwistedDeRham.Specialization Polynomial ResidueCalculus
namespace CycleJet
variable {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K[X] L]
  [IsFractionRing K[X] L] {ι : Type*} [Fintype ι]

/-- The negative derivative of each successive pole term. -/
theorem step {F : Type*} [Field F] (T : Derivation ℤ F F) (a b u : F)
    (ha : T a = 0) (hb : T b = 0) (hu : T u = b) (hne : u ≠ 0) (n : ℕ) :
    -T (a*b^n/u^(n+1)) = ((n+1 : ℕ) : F) * (a*b^(n+1)/u^(n+2)) := by
  rw [Derivation.leibniz_div, Derivation.leibniz, ha, Derivation.leibniz_pow, hb,
      Derivation.leibniz_pow, hu, Nat.add_sub_cancel]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem all_poles {F : Type*} [Field F] [CharZero F]
    (D : ι → Derivation ℤ F F) (T : Derivation ℤ F F)
    (hc : ∀ i, Function.Commute T (D i))
    (a b u : F) (ha : T a = 0) (hb : T b = 0) (hu : T u = b) (hne : u ≠ 0)
    (he : TwistedExact 0 D 1 (a/u)) (n : ℕ) :
    TwistedExact 0 D 1 (a*b^n/u^(n+1)) := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    apply TwistedExact.cancel_nat (Nat.succ_ne_zero n)
    rw [← step T a b u ha hb hu hne n]
    simpa [op_apply] using (ih.apply T hc).neg

abbrev lift (K L : Type*) [Field K] [Field L] [Algebra K[X] L] : K →+* L :=
  (algebraMap K[X] L).comp Polynomial.C

theorem time_lift (K L : Type*) [Field K] [Field L] [Algebra K[X] L]
    [IsFractionRing K[X] L] (x : K) : time K L (lift K L x) = 0 := by
  refine (extendRingDerivation_apply (L := L) (P := K[X])
    (timePolynomialDerivation (E := K)) (C x)).trans ?_
  change algebraMap K[X] L (derivative (C x)) = 0
  rw [derivative_C, map_zero]

omit [CharZero K] [IsFractionRing K[X] L] in
theorem at_lift (x : K) : At (lift K L x) x := by
  simpa [lift, constantCoeff_apply] using At.polynomial L (C x)

/-- Extract every pole from a single rational primitive. -/
theorem extract [CharZero L] (D : ι → Derivation ℤ K K) (a b u : K) (hu : u ≠ 0)
    (he : ∃ w : ι → L, ∑ i, space K L (D i) (w i) =
      lift K L a / (lift K L u + s K L * lift K L b)) (n : ℕ) :
    ∃ w : ι → K, ∑ i, D i (w i) = a*b^n/u^(n+1) := by
  let t := lift K L u + s K L * lift K L b
  have ht : At t u := by
    simpa [t, lift] using (at_lift (L := L) u).add ((at_s K L).mul (at_lift b))
  have hn : t ≠ 0 := fun h => hu (At.zero (h ▸ ht : At (0 : L) u))
  have hd : time K L t = lift K L b := by
    simp only [t, map_add, Derivation.leibniz, time_lift, time_s, mul_zero, smul_eq_mul, mul_one, zero_add]
  have he' : TwistedExact 0 (fun i => space K L (D i)) 1 (lift K L a/t) := by
    simpa [TwistedExact, op_apply, t] using he
  have hall := all_poles (fun i => space K L (D i)) (time K L)
    (fun i => Specialization.commute K L (D i)) _ _ t
    (time_lift K L a) (time_lift K L b) hd hn he' n
  have hone : At (1 : L) (1 : K) := by simpa using At.nat (B := K) (L := L) 1
  have hval := ((at_lift a).mul ((at_lift b).pow n)).div (ht.pow (n+1)) (pow_ne_zero _ hu)
  have hfinal : TwistedExact 0 D 1 (a*b^n/u^(n+1)) :=
    specialize hone one_ne_zero hval hall
  simpa [TwistedExact, op_apply] using hfinal
end CycleJet
