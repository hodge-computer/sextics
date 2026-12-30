import HodgeComputer.Constructions.EllipticPoints.Correspondence

/-!
# Descent from a single marking

The four conjugates all work in the same algebraic closure of the parameter
field. Adding their pullbacks avoids a disjointness assumption between the
marking extension and the cyclic function field.
-/
noncomputable section
namespace EllipticPoints
open MarkingTrace Polynomial

variable {k K Ω : Type} [Field k] [CharZero k] [Field K] [CharZero K]
  [Field Ω] [CharZero Ω] [Algebra k K] [IsAlgClosure k K]
  [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
  {I : Type} [Fintype I]

theorem four_markings (d : I → Derivation ℚ k k) (D : I → Derivation ℚ K K)
    (hd : ∀ i a, D i (algebraMap k K a) = algebraMap k K (d i a))
    (dt : Derivation ℚ Ω Ω) (B : I → Derivation ℚ Ω Ω)
    (dt₀ : ∀ a, dt (algebraMap k Ω a) = 0)
    (ext : ∀ i a, B i (algebraMap k Ω a) = algebraMap k Ω (d i a))
    (comm : ∀ i, Function.Commute (B i) dt)
    (p : Cubic k) (hi : Irreducible (Pencil.Q p)) (hp : p.a ≠ 0)
    {r α s g : K} (hr : aeval r (Pencil.Q p) = 0)
    (m : Marking (algebraMap k K p.a) (algebraMap k K p.b)
      (algebraMap k K p.c) (algebraMap k K p.d) r α s g)
    (t z : Ω) (alg : Algebra.IsAlgebraic (IntermediateField.adjoin k {t}) Ω)
    (ht : dt t = 1) (hz : z ≠ 0) (he : z^6 = aeval t p.toPoly) (u v : k) :
    DivExact dt B ((algebraMap k Ω u + algebraMap k Ω v * t) / z^5) ↔
      Moving D ((algebraMap k K u + algebraMap k K v * r)/(α*s)) := by
  let i := algebraMap K Ω
  let j := algebraMap k K
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K {t}) Ω :=
    tower_algebraic (K := K) t alg
  have hzero (a : K) : dt (i a) = 0 := by
    simpa using tower_compatible (0 : Derivation ℚ k k) (0 : Derivation ℚ K K) dt
      (by simp) (by simp [dt₀]) a
  have hbase (n : I) := tower_compatible (d n) (D n) (B n) (hd n) (ext n)
  have hcurve : z^6 = P (i (j p.a)) (i (j p.b)) (i (j p.c)) (i (j p.d)) t := by
    simpa only [P, Cubic.toPoly, map_add, map_mul, map_pow, aeval_C, aeval_X,
      IsScalarTower.algebraMap_apply k K Ω, i, j] using he
  have transport {a b c e : K} (h : Marking (j p.a) (j p.b) (j p.c) (j p.d) a b c e) :=
    one_marking D dt B hzero hbase comm h t z ht hz hcurve (j u) (j v)
  rw [IsScalarTower.algebraMap_apply k K Ω u, IsScalarTower.algebraMap_apply k K Ω v]
  refine ⟨(transport m).1, ?_⟩
  intro H
  obtain ⟨σ, hσ⟩ := quartic_conjugates p hp hi r hr
  have part (n : Fin 4) := (transport (m.conjugate (σ n))).2 (H.conjugate_marking hd (σ n))
  have M (n : Fin 4) := (m.conjugate (σ n)).mapHom i
  have ne {a b : Fin 4} (hab : a ≠ b) : i (σ a r) ≠ i (σ b r) := i.injective.ne (hσ.ne hab)
  have eq := reverse_trace (M 0) (M 1) (M 2) (M 3)
    (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (i (j u)) (i (j v)) t
  have hh := (((part 0).add (part 1)).add (part 2)).add (part 3)
  simp only [map_div₀, map_add, map_mul, ← add_div] at hh
  have eq' := (div_left_inj₀ (show (4 : Ω) ≠ 0 by norm_num)).mp eq
  rw [eq', neg_div] at hh
  simpa using hh.neg

end EllipticPoints
