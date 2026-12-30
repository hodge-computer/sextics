import HodgeComputer.Constructions.EllipticPoints.Embedding

/-!
# The quadratic numerator on the marked cubic

For the pole calculation, extend the affine numerator of §4 to t².
Subtract the affine Taylor polynomial at r. The remaining term is
x²z⁴/α². Its trace divided by the Jacobian reduces to the sum of the
three roots of the fibre cubic. The extra term has denominator x³+1.
-/

noncomputable section
namespace EllipticPoints.MarkingTrace

variable {K : Type} [Field K] [CharZero K]

section Roots

omit [CharZero K]

private theorem divided (α s g x y a b : K) (hab : a ≠ b)
    (ha : fibre α s g x y a = 0) (hb : fibre α s g x y b = 0) :
    y*(a^2+a*b+b^2) + (g*x/α)*(a+b) = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
  unfold fibre at ha hb
  linear_combination ha - hb

/-- Lagrange interpolation of z³ at three distinct roots. -/
private theorem third (a b c : K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a^3/((a-b)*(a-c)) + b^3/((b-a)*(b-c)) + c^3/((c-a)*(c-b)) = a+b+c := by
  have := sub_ne_zero.mpr hab
  have := sub_ne_zero.mpr hac
  have := sub_ne_zero.mpr hbc
  rw [show b-a = -(a-b) by ring, show c-a = -(a-c) by ring, show c-b = -(b-c) by ring]
  field_simp
  ring

variable [CharZero K]

private theorem square_term (r α s g x y a b c : K) (hs : s ≠ 0)
    (hab : a ≠ b) (ha : fibre α s g x y a = 0) (hb : fibre α s g x y b = 0)
    (hsum : y*(a+b+c) = -(g*x/α)) :
    let t := source r α x a
    let J := jac r α s g t
    t^2/J = (-r^2 + 2*r*t)/J + (-6*x^2/α^3/y) * (a^3/((a-b)*(a-c))) := by
  have ha0 : a ≠ 0 := fun h => hs (by simpa [h, fibre] using ha)
  have hd : 3*y*a^2 + 2*(g*x/α)*a = y*(a-b)*(a-c) := by
    linear_combination divided α s g x y a b hab ha hb + (a-b)*hsum
  dsimp only [jac]
  rw [fibre_derivative _ _ _ _ _ _ _ ha, hd]
  unfold source
  rw [show a^3 = a^4*a⁻¹ by field_simp]
  simp only [div_eq_mul_inv, mul_inv, inv_neg, inv_inv]
  ring

private theorem second_sum (r α s g x y a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hs : s ≠ 0)
    (ha : fibre α s g x y a = 0) (hb : fibre α s g x y b = 0)
    (hc : fibre α s g x y c = 0) :
    (source r α x a)^2 / jac r α s g (source r α x a) +
    (source r α x b)^2 / jac r α s g (source r α x b) +
    (source r α x c)^2 / jac r α s g (source r α x c) =
      -6 * r^2 / (α*s) + 6*g*x^3/(α^4*y^2) := by
  have hsum : y*(a+b+c) = -(g*x/α) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
    linear_combination divided α s g x y a b hab ha hb - divided α s g x y a c hac ha hc
  have hy : y ≠ 0 := by
    intro h
    have h0 : g*x/α = 0 := by simpa [h] using hsum
    exact hs (by simpa [fibre, h, h0] using ha)
  have hcorr : (-6*x^2/α^3/y) * (a^3/((a-b)*(a-c))) +
      (-6*x^2/α^3/y) * (b^3/((b-a)*(b-c))) + (-6*x^2/α^3/y) * (c^3/((c-a)*(c-b))) =
      6*g*x^3/(α^4*y^2) := by
    rw [← mul_add, ← mul_add, third _ _ _ hab hac hbc,
      show a+b+c = -(g*x/α)/y from (eq_div_iff hy).mpr ((mul_comm _ _).trans hsum)]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [square_term _ _ _ _ _ _ a b c hs hab ha hb hsum,
    square_term _ _ _ _ _ _ b a c hs hab.symm hb ha (by linear_combination hsum),
    square_term _ _ _ _ _ _ c a b hs hac.symm hc ha (by linear_combination hsum)]
  linear_combination forward_trace r α s g x y a b c (-r^2) (2*r) hab hac hbc hs ha hb hc + hcorr

end Roots

private theorem second_trace {L : Type} [Field L] [Algebra K L] (pb : PowerBasis K L)
    (hdeg : pb.dim = 3) (r α s g x y : K) (hs : s ≠ 0)
    (hp : fibre (algebraMap K L α) (algebraMap K L s) (algebraMap K L g)
      (algebraMap K L x) (algebraMap K L y) pb.gen = 0) :
    let i := algebraMap K L
    let t := source (i r) (i α) (i x) pb.gen
    Algebra.trace K L (t^2 / jac (i r) (i α) (i s) (i g) t) =
      -6 * r^2 / (α*s) + 6*g*x^3/(α^4*y^2) := by
  have := pb.finite
  let j := algebraMap K (AlgebraicClosure K)
  let e : Fin 3 ≃ (L →ₐ[K] AlgebraicClosure K) :=
    (Fintype.equivFinOfCardEq (by rw [AlgHom.card, pb.finrank, hdeg])).symm
  have root (n : Fin 3) : fibre (j α) (j s) (j g) (j x) (j y) (e n pb.gen) = 0 := by
    simpa [fibre, j] using congrArg (e n) hp
  have hinj : Function.Injective (fun i => e i pb.gen) :=
    fun _ _ h => e.injective (pb.algHom_ext h)
  dsimp only
  apply j.injective
  rw [trace_eq_sum_embeddings, ← e.sum_comp, Fin.sum_univ_three]
  simpa only [map_div₀, map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat,
    AlgHom.commutes, source, jac, j] using
    second_sum (j r) (j α) (j s) (j g) (j x) (j y) _ _ _
      (hinj.ne (by decide : (0 : Fin 3) ≠ 1)) (hinj.ne (by decide : (0 : Fin 3) ≠ 2))
      (hinj.ne (by decide : (1 : Fin 3) ≠ 2)) ((map_ne_zero j).mpr hs) (root 0) (root 1) (root 2)

open Elliptic IntermediateField

variable {Ω : Type} [Field Ω] [Algebra K Ω]
    {A B C D r α s g : K}

/-- Normalized trace of the quadratic numerator. Its only possible
finite poles on E have y = 0. -/
theorem Marking.second_moment (h : Marking A B C D r α s g) (t z : Ω) (hz : z ≠ 0)
    [Algebra (Elliptic K) Ω]
    (hx : algebraMap (Elliptic K) Ω x = xCoord (algebraMap K Ω r) (algebraMap K Ω α) t z)
    (hy : algebraMap (Elliptic K) Ω y =
      yCoord (algebraMap K Ω r) (algebraMap K Ω s) (algebraMap K Ω g) t z)
    (hc : ∀ a, algebraMap (Elliptic K) Ω (scalar a) = algebraMap K Ω a)
    [Algebra.IsAlgebraic (Elliptic K) Ω] :
    let i := algebraMap K Ω
    Algebra.normalizedTrace (Elliptic K) Ω (t^2 / jac (i r) (i α) (i s) (i g) t) =
      -2 * scalar (r^2) / (scalar α * scalar s) +
        2 * scalar g * x^3 / (scalar α^4 * (x^3 + 1)) := by
  let i := algebraMap (Elliptic K) Ω
  have hrec : source (i (scalar r)) (i (scalar α)) (i x) z = t ∧
      fibre (i (scalar α)) (i (scalar s)) (i (scalar g)) (i x) (i y) z = 0 := by
    dsimp only [i]
    rw [hx, hy, hc, hc, hc, hc]
    exact (h.extend (algebraMap K Ω)).fibre_eq t z hz
  obtain ⟨he, hp⟩ := hrec
  let S := IntermediateField.adjoin (Elliptic K) {z}
  have hi : IsIntegral (Elliptic K) z := Algebra.IsIntegral.isIntegral _
  let pb : PowerBasis (Elliptic K) S := IntermediateField.adjoin.powerBasis hi
  have : FiniteDimensional (Elliptic K) S := pb.finite
  let j := algebraMap (Elliptic K) S
  let t₀ := source (j (scalar r)) (j (scalar α)) (j x) pb.gen
  have hgen : S.val pb.gen = z := by
    rw [show pb.gen = AdjoinSimple.gen (Elliptic K) z from
      IntermediateField.adjoin.powerBasis_gen hi]
    rfl
  have htz : S.val t₀ = t := by
    simpa only [i, t₀, j, source, map_sub, map_div₀, map_mul, map_pow, AlgHom.commutes, hgen]
      using he
  have hp' : fibre (j (scalar α)) (j (scalar s)) (j (scalar g)) (j x) (j y) pb.gen = 0 := by
    apply (show Function.Injective (fun w => S.val w) from S.val.injective)
    simpa only [i, j, fibre, map_sub, map_div₀, map_mul, map_pow, map_add, map_zero,
      AlgHom.commutes, hgen] using hp
  let c := t₀^2 / jac (j (scalar r)) (j (scalar α)) (j (scalar s)) (j (scalar g)) t₀
  have hd : Module.finrank (Elliptic K) S = 3 :=
    (IntermediateField.adjoin.finrank hi).trans (degree_three α s g h.unit z hp)
  have hs : scalar s ≠ 0 := by simp [scalar, h.unit]
  have htrace : Algebra.trace (Elliptic K) S c =
      -6 * scalar r^2 / (scalar α * scalar s) + 6*scalar g*x^3/(scalar α^4*y^2) :=
    second_trace pb (pb.finrank.symm.trans hd) (scalar r) (scalar α) (scalar s)
      (scalar g) x y hs hp'
  have hc' : S.val c = t^2 /
      jac (algebraMap K Ω r) (algebraMap K Ω α) (algebraMap K Ω s) (algebraMap K Ω g) t := by
    simp only [c, j, jac, map_sub, map_div₀, map_mul, map_add, map_neg, map_ofNat, map_pow,
      AlgHom.commutes, hc, htz]
  dsimp only
  rw [← hc', Algebra.normalizedTrace_map, Algebra.normalizedTrace_eq_of_finiteDimensional_apply,
    htrace, hd, Nat.cast_ofNat, smul_eq_mul, equation, show scalar (r^2) = scalar r^2 by
      simp [scalar]]
  ring

end EllipticPoints.MarkingTrace
