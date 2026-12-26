import Proposal.Cubic

/-! The actual triple pole on the paired cubic.
The constants subfield is shared with `off-paired` via `ResidueCalculus.AmbientFields`. -/
noncomputable section
namespace CycleJet
open AmbientCurve ResidueCalculus Polynomial TwistedDeRham.Specialization
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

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
theorem triple (D : Fin 5 → Derivation ℤ K K)
    (p q z x y v : K) (g : Frame D p q z x y)
    (hv : ∀ i, D i v = 0)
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
  have h₁ := (map_ne_zero_iff (lift K M) (lift K M).injective).mpr ha
  have h₂ := (map_ne_zero_iff (lift K M) (lift K M).injective).mpr hb
  have h₃ := (map_ne_zero_iff (lift K M) (lift K M).injective).mpr hΔ
  simp only [delta,map_pow,map_add,map_mul,map_one,map_div₀,map_ofNat] at h₁ h₂ h₃
  have hs := cubic_exact (constants D').subtype v' h'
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
