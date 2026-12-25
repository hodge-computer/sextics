import Proposal.Cubic

/-! The actual triple pole on the paired cubic.
The constants subfield follows the coordinate construction in off-paired/Charts. -/
noncomputable section
namespace CycleJet
open ResidueCalculus Polynomial TwistedDeRham.Specialization
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

def constants (D : Fin 5 → Derivation ℤ K K) : Subfield K where
  carrier := {x | ∀ i, D i x = 0}
  add_mem' := fun ha hb i => by rw [map_add,ha i,hb i,add_zero]
  zero_mem' := fun i => map_zero _
  neg_mem' := fun ha i => by rw [map_neg,ha i,neg_zero]
  mul_mem' := fun ha hb i => by rw [Derivation.leibniz,ha i,hb i,smul_zero,smul_zero,add_zero]
  one_mem' := fun i => Derivation.map_one_eq_zero _
  inv_mem' := fun _ ha i => by rw [Derivation.leibniz_inv,ha i,smul_zero]

open MvPolynomial in
theorem independent (D : Fin 5 → Derivation ℤ K K) (v h : constants D)
    (d : Fin 2 → Derivation ℤ K K)
    (hd : ∀ i j, d i (![v.val,h.val] j) = if j = i then 1 else 0) :
    Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom (constants D)) ![v,h]) := by
  have ht := ResidueCoordinateIndependence.injective_of_coordinate_derivations
    (algebraMap ℚ K) ![v.val,h.val] d
    (fun i a => by simp [TwistedDeRham.map_ratCast_eq_zero]) hd
  let ρ : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hi : Function.Injective ρ :=
    MvPolynomial.map_injective _ (fun _ _ h => Int.cast_injective (α := ℚ) h)
  have he :
      (constants D).subtype.comp (eval₂Hom (Int.castRingHom (constants D)) ![v,h]) =
      (eval₂Hom (algebraMap ℚ K) ![v.val,h.val]).comp ρ := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [ρ]
    · intro i
      fin_cases i <;> simp [ρ]
  have hi' : Function.Injective ((constants D).subtype.comp
      (eval₂Hom (Int.castRingHom (constants D)) ![v,h])) := by rw [he]; exact ht.comp hi
  exact fun _ _ hh => hi' (congrArg (constants D).subtype hh)

variable [Algebra K[X] L] [IsFractionRing K[X] L]
omit [CharZero L] [CharZero K] in
theorem space_lift (D : Derivation ℤ K K) (a : K) :
    space K L D (lift K L a) = lift K L (D a) := by
  refine (extendRingDerivation_apply (L := L) (P := K[X])
    (coefficientPolynomialDerivation D) (C a)).trans ?_
  exact congrArg (algebraMap K[X] L) (coefficientPolynomialDerivation_C D a)

omit [CharZero L] [CharZero K] in
theorem Frame.lifted {D : Fin 5 → Derivation ℤ K K} {p q z x y : K}
    (g : Frame D p q z x y) :
    Frame (fun i => space K L (D i)) (lift K L p) (lift K L q) (lift K L z)
      (lift K L x) (lift K L y) := by
  constructor
  · exact fun i j => extendRingDerivation_commute _ _
      (coefficientPolynomialDerivation_commute (D i) (D j) (g.comm i j))
  · intro i; rw [space_lift,g.dp,apply_ite (lift K L),map_one,map_zero]
  · intro i; rw [space_lift,g.dq,apply_ite (lift K L),map_one,map_zero]
  · intro i; rw [← map_pow,space_lift,g.dm,apply_ite (lift K L),map_one,map_zero]
  · intro i; rw [space_lift,g.dx,apply_ite (lift K L),map_one,map_zero]
  · intro i; rw [space_lift,g.dy,apply_ite (lift K L),map_one,map_zero]

/-- The protected numerator after the paired-coordinate substitution. -/
theorem triple (D : Fin 5 → Derivation ℤ K K) (T : Derivation ℤ K K)
    (p q z x y v : K) (g : Frame D p q z x y)
    (hv : ∀ i, D i v = 0) (ht : T v = 1)
    (ha : p^6+(z^3)^2 ≠ 0) (hb : q^6+(z^3)^2 ≠ 0)
    (hΔ : delta (p^6+(z^3)^2) (1+v^6) (z*(p*v/2)) ≠ 0)
    (hu : form p q z v 0 x y ≠ 0) :
    ∃ V : Fin 5 → K, fieldDivergence D V =
      p^2*q^2*z^3*(x*y)^2 / (form p q z v 0 x y)^3 := by
  let M := FractionRing K[X]
  let D' := fun i => space K M (D i)
  let v' : constants D' := ⟨lift K M v, fun i => by
    change space K M (D i) _ = 0
    rw [space_lift, hv, map_zero]⟩
  let h' : constants D' := ⟨s K M, fun i => space_s _ _ _⟩
  let e := MvPolynomial.eval₂Hom (Int.castRingHom (constants D')) ![v',h']
  have hi : Function.Injective e := by
    apply independent D' v' h' ![space K M T,time K M]
    intro i j
    fin_cases i <;> fin_cases j
    · exact (space_lift T v).trans (by rw [ht,map_one]; rfl)
    · exact space_s _ _ _
    · exact time_lift _ _ _
    · exact time_s _ _
  have h₁ := (map_ne_zero_iff (lift K M) (lift K M).injective).mpr ha
  have h₂ := (map_ne_zero_iff (lift K M) (lift K M).injective).mpr hb
  have h₃ := (map_ne_zero_iff (lift K M) (lift K M).injective).mpr hΔ
  simp only [delta,map_pow,map_add,map_mul,map_one,map_div₀,map_ofNat] at h₁ h₂ h₃
  have hs := cubic_exact (constants D').subtype e hi v' h'
    (MvPolynomial.eval₂Hom_X' _ _ _) (MvPolynomial.eval₂Hom_X' _ _ _)
    _ _ _ _ _ _ (g.lifted (L := M)) (fun i a => a.property i) h₁ h₂ h₃
  refine extract (L := M) D (p^2*q^2*z^3) (x*y) _ hu ?_ 2
  have hd : form (lift K M p) (lift K M q) (lift K M z) (lift K M v) (s K M)
      (lift K M x) (lift K M y) =
      lift K M (form p q z v 0 x y) + s K M * lift K M (x*y) := by
    simp only [form, cubic, map_mul, map_add, map_pow, map_one, map_zero, map_div₀, map_ofNat]
    ring
  rw [← hd, map_mul, map_mul, map_pow, map_pow, map_pow]
  exact hs
end CycleJet
