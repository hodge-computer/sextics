import HodgeComputer.Constructions.EllipticPoints.CubicDegree
import Mathlib.FieldTheory.NormalizedTrace

/-!
# The marked elliptic function field in the common overfield

This is the forward direction of the correspondence in §§3–4. The
coordinates of (11) define an embedding of K(E) into any common overfield
containing the marked curve. The normalized trace from any algebraic
overfield has the coefficient −2, since the ordinary trace on the cubic
extension has coefficient −6.
-/

noncomputable section
namespace EllipticPoints.MarkingTrace

open Elliptic IntermediateField Polynomial

variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω]
variable {A B C D r α s g : K}

omit [CharZero K] [CharZero Ω] [Algebra K Ω] in
theorem Marking.extend (h : Marking A B C D r α s g) (i : K →+* Ω) :
    Marking (i A) (i B) (i C) (i D) (i r) (i α) (i s) (i g) := by
  refine ⟨(_root_.map_ne_zero i).mpr h.top, ?_, ?_, ?_, (_root_.map_ne_zero i).mpr h.unit, ?_⟩
  · simpa [Q, map_ofNat] using congrArg i h.root
  · simpa using congrArg i h.cube
  · simpa [P] using congrArg i h.sq
  · simpa [P', map_ofNat] using congrArg i h.slope

omit [CharZero K] [CharZero Ω] in
private theorem linear_ne (u g r : K) (hu : u ≠ 0) (t : Ω) (ht : Transcendental K t) :
    algebraMap K Ω u + algebraMap K Ω g * (t-algebraMap K Ω r) ≠ 0 := by
  let i := algebraMap K Ω
  intro h
  by_cases hg : g = 0
  · exact hu (by simpa [hg] using h)
  have hg' : i g ≠ 0 := (_root_.map_ne_zero i).mpr hg
  have eq : t = i (r-u/g) := by
    rw [map_sub, map_div₀]
    apply mul_right_cancel₀ hg'
    rw [sub_mul, div_mul_cancel₀ _ hg']
    dsimp only [i]
    linear_combination h
  exact ht (eq.symm ▸ isAlgebraic_algebraMap (A := Ω) (R := K) (r-u/g))

omit [CharZero K] [CharZero Ω] in
private theorem algebraic_fibre (α s g : K) (hs : s ≠ 0) (X₀ Y₀ z : Ω)
    (hx : IsAlgebraic K X₀) (hy : IsAlgebraic K Y₀)
    (hp : fibre (algebraMap K Ω α) (algebraMap K Ω s) (algebraMap K Ω g) X₀ Y₀ z = 0) :
    IsAlgebraic K z := by
  let M := algebraicClosure K Ω
  let u : M := ⟨X₀, mem_algebraicClosure_iff.mpr hx⟩
  let v : M := ⟨Y₀, mem_algebraicClosure_iff.mpr hy⟩
  let j := algebraMap K M
  let p : Polynomial M := Polynomial.C v * X^3 + Polynomial.C (j g * u / j α) * X^2 -
    Polynomial.C (j s)
  have hp0 : p ≠ 0 := by
    intro h
    have h0 := congrArg (eval 0) h
    exact hs (by simpa [p, j] using h0)
  have hpz : aeval z p = 0 := by
    simp only [p, map_add, map_sub, map_mul, map_div₀, map_pow, aeval_X, aeval_C]
    exact hp
  exact IsAlgebraic.restrictScalars K (show IsAlgebraic M z from ⟨p, hp0, hpz⟩)

omit [CharZero K] [CharZero Ω] in
private theorem embed_elliptic (X₀ Y₀ : Ω) (ht : Transcendental K X₀)
    (he : Y₀^2 = X₀^3 + 1) :
    ∃ ψ : Elliptic K →+* Ω, ψ x = X₀ ∧ ψ y = Y₀ ∧ ∀ a, ψ (scalar a) = algebraMap K Ω a := by
  let f : RatFunc K →ₐ[K] Ω := K⟮X₀⟯.val.comp (RatFunc.algEquivOfTranscendental X₀ ht).toAlgHom
  let : Algebra (RatFunc K) Ω := f.toRingHom.toAlgebra
  have hx : algebraMap (RatFunc K) Ω RatFunc.X = X₀ :=
    RatFunc.algEquivOfTranscendental_X X₀ ht
  have hy : Y₀*Y₀ = (RatFunc.X^3+1 : RatFunc K) • (1 : Ω) + (0 : RatFunc K) • Y₀ := by
    rw [← pow_two, he, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, map_add,
      map_pow, hx, map_one]
  let ψ : Elliptic K →ₐ[RatFunc K] Ω := QuadraticAlgebra.lift ⟨Y₀, hy⟩
  refine ⟨ψ.toRingHom, ?_, ?_, fun a => (ψ.commutes _).trans (f.commutes a)⟩
  · change ψ (algebraMap (RatFunc K) (Elliptic K) RatFunc.X) = X₀
    exact (ψ.commutes _).trans hx
  · change ψ y = Y₀
    simp [ψ, y, QuadraticAlgebra.lift_apply_apply]

/-- A transcendental t makes the relative Jacobian and y-coordinate
nonzero. If x were algebraic, so would be y, then z by (12), and then t. -/
theorem Marking.embedding (h : Marking A B C D r α s g)
    (t z : Ω) (ht : Transcendental K t) (hz : z ≠ 0)
    (he : z^6 = P (algebraMap K Ω A) (algebraMap K Ω B) (algebraMap K Ω C)
      (algebraMap K Ω D) t) :
    let i := algebraMap K Ω
    let X₀ := xCoord (i r) (i α) t z
    let Y₀ := yCoord (i r) (i s) (i g) t z
    Transcendental K X₀ ∧ Y₀ ≠ 0 ∧ jac (i r) (i α) (i s) (i g) t ≠ 0 ∧
    ∃ ψ : Elliptic K →+* Ω, ψ x = X₀ ∧ ψ y = Y₀ ∧ ∀ a, ψ (scalar a) = i a := by
  let i := algebraMap K Ω
  let X₀ := xCoord (i r) (i α) t z
  let Y₀ := yCoord (i r) (i s) (i g) t z
  have H := h.extend i
  have curve : Y₀^2 = X₀^3 + 1 := H.map _ _ hz he
  obtain ⟨recover, cubic⟩ := H.fibre_eq t z hz
  have hX : Transcendental K X₀ := by
    intro hx
    have hy : IsAlgebraic K Y₀ :=
      IsAlgebraic.of_pow (n := 2) (by decide) (by rw [curve]; exact (hx.pow 3).add isAlgebraic_one)
    have hZ := algebraic_fibre α s g h.unit _ _ _ hx hy cubic
    apply ht
    change source (i r) (i α) X₀ z = t at recover
    rw [← recover, source, div_eq_mul_inv, ← map_inv₀]
    exact (isAlgebraic_algebraMap r).sub
      ((hx.mul (hZ.pow 2)).mul (isAlgebraic_algebraMap _))
  refine ⟨hX, div_ne_zero (linear_ne s g r h.unit t ht) (pow_ne_zero _ hz), ?_,
    embed_elliptic _ _ hX curve⟩
  have hl := linear_ne (3*s) g r (mul_ne_zero (by norm_num) h.unit) t ht
  rw [map_mul, map_ofNat] at hl
  exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr H.nonzero) (by norm_num)) hl

omit [CharZero K] [CharZero Ω] in
private theorem algebraic_of_parameter {E : Type} [Field E] [Algebra E Ω]
    (t : Ω) [Algebra.IsAlgebraic K⟮t⟯ Ω] (ht : IsAlgebraic E t)
    (hc : ∀ a : K, IsAlgebraic E (algebraMap K Ω a)) : Algebra.IsAlgebraic E Ω := by
  let M := algebraicClosure E Ω
  have hd (w : K⟮t⟯) : algebraMap K⟮t⟯ Ω w ∈ M := by
    refine IntermediateField.adjoin_induction K (motive := fun x _ => x ∈ M)
      ?_ (fun a => mem_algebraicClosure_iff.mpr (hc a))
      (fun _ _ _ _ => M.add_mem) (fun _ _ => M.inv_mem) (fun _ _ _ _ => M.mul_mem) w.property
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact mem_algebraicClosure_iff.mpr ht
  let : Algebra K⟮t⟯ M := ((algebraMap K⟮t⟯ Ω).codRestrict M hd).toAlgebra
  have : IsScalarTower K⟮t⟯ M Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsAlgebraic M Ω := Algebra.IsAlgebraic.tower_top (K := K⟮t⟯) _
  exact Algebra.IsAlgebraic.trans E M Ω

variable (h : Marking A B C D r α s g) (t z : Ω) (hz : z ≠ 0) [Algebra (Elliptic K) Ω]
    (hx : algebraMap (Elliptic K) Ω x = xCoord (algebraMap K Ω r) (algebraMap K Ω α) t z)
    (hy : algebraMap (Elliptic K) Ω y =
      yCoord (algebraMap K Ω r) (algebraMap K Ω s) (algebraMap K Ω g) t z)
    (hc : ∀ a, algebraMap (Elliptic K) Ω (scalar a) = algebraMap K Ω a)

include h hz hx hy hc

omit [CharZero K] [CharZero Ω] in
private theorem Marking.recover :
    let i := algebraMap (Elliptic K) Ω
    source (i (scalar r)) (i (scalar α)) (i x) z = t ∧
    fibre (i (scalar α)) (i (scalar s)) (i (scalar g)) (i x) (i y) z = 0 := by
  dsimp only
  rw [hx, hy, hc, hc, hc, hc]
  exact (h.extend (algebraMap K Ω)).fibre_eq t z hz

omit [CharZero Ω] in
/-- If Ω is algebraic over K(t), it is algebraic over the embedded K(E). -/
theorem Marking.algebraic [Algebra.IsAlgebraic K⟮t⟯ Ω] :
    Algebra.IsAlgebraic (Elliptic K) Ω := by
  obtain ⟨he, hp⟩ := h.recover t z hz hx hy hc
  have hz' := degree_three α s g h.unit z hp
  have hzi : IsIntegral (Elliptic K) z := by
    apply minpoly.ne_zero_iff.mp
    intro h0
    simp [h0] at hz'
  apply algebraic_of_parameter (K := K) t
  · rw [← he, source, div_eq_mul_inv, ← map_inv₀]
    exact (isAlgebraic_algebraMap _).sub (((isAlgebraic_algebraMap _).mul
      (hzi.isAlgebraic.pow 2)).mul (isAlgebraic_algebraMap _))
  · intro a
    rw [← hc]
    exact isAlgebraic_algebraMap _

omit [CharZero Ω] in
/-- Forward normalized trace from any algebraic overfield. Restrict to
the simple extension generated by z, whose degree is three. -/
theorem Marking.normalized [Algebra.IsAlgebraic (Elliptic K) Ω] (u v : K) :
    let i := algebraMap K Ω
    Algebra.normalizedTrace (Elliptic K) Ω
      ((i u + i v * t) / jac (i r) (i α) (i s) (i g) t) =
      -2 * (scalar u + scalar v * scalar r) / (scalar α * scalar s) := by
  obtain ⟨he, hp⟩ := h.recover t z hz hx hy hc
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
    simpa only [t₀, j, source, map_sub, map_div₀, map_mul, map_pow, AlgHom.commutes, hgen]
      using he
  have hp' : fibre (j (scalar α)) (j (scalar s)) (j (scalar g)) (j x) (j y) pb.gen = 0 := by
    apply (show Function.Injective (fun w => S.val w) from S.val.injective)
    simpa only [j, fibre, map_sub, map_div₀, map_mul, map_pow, map_add, map_zero,
      AlgHom.commutes, hgen] using hp
  let c := (j (scalar u) + j (scalar v) * t₀) /
    jac (j (scalar r)) (j (scalar α)) (j (scalar s)) (j (scalar g)) t₀
  have htrace : Algebra.trace (Elliptic K) S c =
      -6 * (scalar u + scalar v * scalar r) / (scalar α * scalar s) :=
    elliptic_trace pb r α s g u v h.unit hp'
  have hd : Module.finrank (Elliptic K) S = 3 :=
    (IntermediateField.adjoin.finrank hi).trans (degree_three α s g h.unit z hp)
  have hc' : S.val c = (algebraMap K Ω u + algebraMap K Ω v * t) /
      jac (algebraMap K Ω r) (algebraMap K Ω α) (algebraMap K Ω s) (algebraMap K Ω g) t := by
    simp only [c, j, jac, map_sub, map_div₀, map_mul, map_add, map_neg, map_ofNat,
      AlgHom.commutes, hc, htz]
  dsimp only
  rw [← hc', Algebra.normalizedTrace_map, Algebra.normalizedTrace_eq_of_finiteDimensional_apply,
    htrace, hd, Nat.cast_ofNat, smul_eq_mul]
  ring

end EllipticPoints.MarkingTrace
