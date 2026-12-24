import HodgeComputer.Constructions.DoubleOctic.Dimension
import Proposal.PfProjection

/-!
# A polynomial over the fixed coefficient field in the Pfaffian row ideal

The three independent presentation parameters are c, the z₂ coefficient
of N₂₀ and the z₂ coefficient of N₂₁. Hold all remaining parameters fixed.
Off p₂ = 0 the last three Pfaffians recover the three parameters in order.
The fixed coefficient field need not be contained in the field of the
remaining parameters.
-/

set_option autoImplicit false

namespace PfaffianCurrent
open MvPolynomial
noncomputable section

universe u
variable {B K L : Type u} [Field B] [Field K] [Field L] [Algebra B L] [Algebra K L]

private theorem parameters {A : Type u} [CommRing A] [IsDomain A] [Algebra B A]
    [Algebra L A] [IsScalarTower B L A] (S : Subalgebra B A)
    {c a b : L} (hgen : IntermediateField.adjoin B {c, a, b} = ⊤)
    (hc : IsAlgebraic S (algebraMap L A c))
    (ha : IsAlgebraic S (algebraMap L A a))
    (hb : IsAlgebraic S (algebraMap L A b))
    (z : L) : IsAlgebraic S (algebraMap L A z) := by
  have h : z ∈ IntermediateField.adjoin B {c, a, b} := by rw [hgen]; trivial
  induction h using IntermediateField.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  | algebraMap x =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B S A]
    exact isAlgebraic_algebraMap _
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
  | inv x _ hx =>
    by_cases he : x = 0
    · simp [he, isAlgebraic_zero]
    apply IsAlgebraic.of_mul (mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff (algebraMap L A) (algebraMap L A).injective).mpr he)) hx
    rw [← map_mul, mul_inv_cancel₀ he, map_one]
    exact isAlgebraic_one

private theorem polynomial {J : Ideal (Poly L)} [J.IsPrime]
    (S : Subalgebra B (Poly L ⧸ J))
    (hx : ∀ i : Fin 6, IsAlgebraic S (Ideal.Quotient.mk J (X i)))
    {D : Type u} [Field D] (φ : D →+* L)
    (hm : ∀ x : D, IsAlgebraic S (algebraMap L (Poly L ⧸ J) (φ x)))
    (p : Poly D) : IsAlgebraic S (Ideal.Quotient.mk J (MvPolynomial.map φ p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, ← algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    exact hm a
  | add p q h k => rw [map_add, map_add]; exact h.add k
  | mul_X p i h => rw [map_mul, map_mul, map_X]; exact h.mul (hx i)

private theorem dimension (J : Ideal (Poly L)) [J.IsPrime]
    (hK : Algebra.trdeg K L ≤ 2) (hB : 3 ≤ Algebra.trdeg B L)
    (hi : Function.Injective ((Ideal.Quotient.mkₐ K J).comp
      (MvPolynomial.mapAlgHom (Algebra.ofId K L))))
    (halg : Algebra.IsAlgebraic
      (Algebra.adjoin B (Set.range fun j : Fin 6 => Ideal.Quotient.mk J (X j)))
      (Poly L ⧸ J)) : False := by
  classical
  have upper := Algebra.IsAlgebraic.trdeg_le_cardinalMk B
    (Set.range fun j : Fin 6 => Ideal.Quotient.mk J (X j))
  rw [Cardinal.mk_fintype] at upper
  have hc : Fintype.card (Set.range fun j : Fin 6 => Ideal.Quotient.mk J (X j)) ≤ 6 := by
    simpa only [Fintype.card_fin] using Fintype.card_range_le
      (fun j : Fin 6 => Ideal.Quotient.mk J (X j))
  have ub : Algebra.trdeg B (Poly L ⧸ J) ≤ 6 :=
    upper.trans (by exact_mod_cast hc)
  have lower := trdeg_le_of_injective _ hi
  rw [← trdeg_add_eq (A := Poly L ⧸ J) K L] at lower
  rw [← trdeg_add_eq (A := Poly L ⧸ J) B L] at ub
  have h₂ : (1 : Cardinal.{u}) + Algebra.trdeg K L ≤ Algebra.trdeg B L :=
    (add_le_add le_rfl hK).trans (by norm_num; exact hB)
  have h₃ := add_le_add (le_refl (1 : Cardinal.{u})) lower
  rw [← add_assoc] at h₃
  replace h₃ := h₃.trans ((add_le_add h₂ le_rfl).trans ub)
  norm_num [MvPolynomial.trdeg_of_isDomain] at h₃

section Elimination

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra B A] (S : Subalgebra B A)

private theorem pivot_entry
    {z p q t n m w a : A} (hz : z ≠ 0) (ht : t ≠ 0)
    (h : p*n + q*m + t*(w + a*z) = 0)
    (ez : IsAlgebraic S z) (ep : IsAlgebraic S p)
    (eq : IsAlgebraic S q) (et : IsAlgebraic S t)
    (en : IsAlgebraic S n) (em : IsAlgebraic S m) (ew : IsAlgebraic S w) :
    IsAlgebraic S a := by
  apply IsAlgebraic.of_mul (mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero ht hz))
    (et.mul ez)
  rw [show t*z*a = -(p*n+q*m+t*w) by linear_combination h]
  exact (((ep.mul en).add (eq.mul em)).add (et.mul ew)).neg

private theorem pivot_scalar
    {c t n m v w : A} (ht : t ≠ 0) (h : t*t + c*(n*m - v*w) = 0)
    (et : IsAlgebraic S t) (en : IsAlgebraic S n) (em : IsAlgebraic S m)
    (ev : IsAlgebraic S v) (ew : IsAlgebraic S w) :
    IsAlgebraic S c := by
  have hn : n*m - v*w ≠ 0 := by
    intro he
    rw [he, mul_zero, add_zero] at h
    exact mul_ne_zero ht ht h
  apply IsAlgebraic.of_mul (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
    ((en.mul em).sub (ev.mul ew))
  rw [show (n*m-v*w)*c = -(t*t) by linear_combination h]
  exact (et.mul et).neg

end Elimination

/-- First two right-hand columns of the Pfaffian presentation.
The other entries of these linear forms, collected in n, may be any
spatial polynomials over the field of the remaining parameters. -/
def block (c a b : L) (n : Fin 3 → Fin 2 → Poly B) (u : Fin 5 → Poly L) : Six (Poly L) :=
  let v := fun i j => MvPolynomial.map (algebraMap B L) (n i j)
  let p := fun i : Fin 3 => (X (i.castAdd 3) : Poly L) * X (i.natAdd 3)
  let z := (X 2 : Poly L)^2
  let k := C c
  skew (Matrix.of ![
    ![0, k*p 2, -(k*p 1), k*v 0 0, k*v 0 1, u 0],
    ![0, 0, k*p 0, k*v 1 0, k*v 1 1, u 1],
    ![0, 0, 0, k*(v 2 0 + C a*z), k*(v 2 1 + C b*z), u 2],
    ![0, 0, 0, 0, -p 2, u 3],
    ![0, 0, 0, 0, 0, u 4],
    ![0, 0, 0, 0, 0, 0]])

private def pair (L : Type u) [Field L] (i : Fin 3) : Poly L :=
  X (i.castAdd 3) * X (i.natAdd 3)

private theorem equations (c a b : L) (n : Fin 3 → Fin 2 → Poly B)
    (u : Fin 5 → Poly L) :
    let v := fun i j => MvPolynomial.map (algebraMap B L) (n i j)
    let p := pair L
    let z := (X 2 : Poly L)^2
    let k := C c
    let w := block c a b n u
    cof w 4 = k^2 * (p 0*v 0 0 + p 1*v 1 0 + p 2*(v 2 0 + C a*z)) ∧
    cof w 3 = -(k^2 * (p 0*v 0 1 + p 1*v 1 1 + p 2*(v 2 1 + C b*z))) ∧
    cof w 2 = -(k * (p 2*p 2 + k*(v 0 0*v 1 1 - v 0 1*v 1 0))) := by
  simp [block, cof, pf4, skew, pair]
  constructor
  · ring
  constructor <;> ring

/-- For a dominant coefficient map with two-dimensional generic fiber, the
Pfaffian row ideal meets the spatial polynomial ring over the output field.
Here B is generated by the other 39 presentation parameters and L by all 42. -/
theorem denominator (c a b : L) (n : Fin 3 → Fin 2 → Poly B) (u : Fin 5 → Poly L)
    (hK : Algebra.trdeg K L ≤ 2) (hB : 3 ≤ Algebra.trdeg B L)
    (hgen : IntermediateField.adjoin B {c, a, b} = ⊤) (hc : c ≠ 0) :
    ∃ (p : Poly K) (_ : p ≠ 0) (g : Fin 5 → Poly L),
      ∑ j, g j * cof (block c a b n u) j = MvPolynomial.map (algebraMap K L) p := by
  let w := block c a b n u
  let M := (nonZeroDivisors (Poly K)).map (MvPolynomial.map (algebraMap K L))
  let I := Ideal.span (Set.range (cof w))
  by_contra hn
  have hd : Disjoint (I : Set (Poly L)) (M : Set (Poly L)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hx ⟨p, hp, rfl⟩
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    exact hn ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, g, hg⟩
  obtain ⟨J, hJ, hij, hdis⟩ := Ideal.exists_le_prime_disjoint I M hd
  let i : Poly K →ₐ[K] (Poly L ⧸ J) := (Ideal.Quotient.mkₐ K J).comp
    (MvPolynomial.mapAlgHom (Algebra.ofId K L))
  have hi : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).mpr
    intro p hp
    by_contra hn'
    exact Set.disjoint_left.mp hdis (Ideal.Quotient.eq_zero_iff_mem.mp hp)
      ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hn', rfl⟩
  apply dimension J hK hB hi
  let φ := Ideal.Quotient.mk J
  let S := Algebra.adjoin B (Set.range fun j : Fin 6 => φ (X j))
  have hx (j : Fin 6) : IsAlgebraic S (φ (X j)) :=
    isAlgebraic_algebraMap (A := Poly L ⧸ J)
      (⟨φ (X j), Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S)
  have hnz (j : Fin 6) : φ (X j) ≠ 0 := by
    have he : i (X j) = φ (X j) := congrArg φ (MvPolynomial.map_X (algebraMap K L) j)
    exact he ▸ (map_ne_zero_iff i hi).mpr (X_ne_zero j)
  have hconst (x : L) : φ (C x) = algebraMap L (Poly L ⧸ J) x :=
    Ideal.Quotient.mk_algebraMap L J x
  have hk : φ (C c) ≠ 0 := by rw [hconst]; exact (map_ne_zero_iff _ (algebraMap L _).injective).mpr hc
  have hco (j : Fin 5) : φ (cof w j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hij (Ideal.subset_span ⟨j, rfl⟩))
  have h₄ := hco 4
  have h₃ := hco 3
  have h₂ := hco 2
  obtain ⟨e₄, e₃, e₂⟩ := equations c a b n u
  rw [e₄, map_mul, map_pow] at h₄
  rw [e₃, map_neg, neg_eq_zero, map_mul, map_pow] at h₃
  rw [e₂, map_neg, neg_eq_zero, map_mul] at h₂
  replace h₄ := (mul_eq_zero.mp h₄).resolve_left (pow_ne_zero 2 hk)
  replace h₃ := (mul_eq_zero.mp h₃).resolve_left (pow_ne_zero 2 hk)
  replace h₂ := (mul_eq_zero.mp h₂).resolve_left hk
  simp only [map_add, map_mul, map_sub, map_pow, hconst] at h₄ h₃ h₂
  have hn (j : Fin 3) (k : Fin 2) :
      IsAlgebraic S (φ (MvPolynomial.map (algebraMap B L) (n j k))) := by
    apply polynomial S hx
    intro x
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B S (Poly L ⧸ J)]
    exact isAlgebraic_algebraMap _
  have hp (j : Fin 3) : IsAlgebraic S (φ (pair L j)) := by
    rw [pair, map_mul]
    exact (hx _).mul (hx _)
  have ht : φ (pair L 2) ≠ 0 := by
    rw [pair, map_mul]
    exact mul_ne_zero (hnz _) (hnz _)
  have ha := pivot_entry S (pow_ne_zero 2 (hnz 2)) ht h₄
    ((hx 2).pow 2) (hp 0) (hp 1) (hp 2) (hn 0 0) (hn 1 0) (hn 2 0)
  have hb := pivot_entry S (pow_ne_zero 2 (hnz 2)) ht h₃
    ((hx 2).pow 2) (hp 0) (hp 1) (hp 2) (hn 0 1) (hn 1 1) (hn 2 1)
  have hc' := pivot_scalar S ht h₂ (hp 2) (hn 0 0) (hn 1 1) (hn 0 1) (hn 1 0)
  refine ⟨fun y => ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  have e := polynomial S hx (RingHom.id L) (parameters S hgen hc' ha hb) p
  simpa only [MvPolynomial.map_id] using e

/-- The Pfaffian block supplies its own denominator for the projection
theorem. A common nonzero minor of the forty coefficient derivatives gives
the assumed upper bound on transcendence degree over the output field. -/
theorem block_primitive {F : Type*} [Field F] [Algebra (Poly K) F]
    [IsFractionRing (Poly K) F] [CharZero L]
    (c a b : L) (n : Fin 3 → Fin 2 → Poly B) (u : Fin 5 → Poly L)
    (hK : Algebra.trdeg K L ≤ 2) (hB : 3 ≤ Algebra.trdeg B L)
    (hgen : IntermediateField.adjoin B {c, a, b} = ⊤) (hc : c ≠ 0)
    (d e : Derivation K L L) (hde : Function.Commute d e)
    (m : L →ₗ[K] K) (hd : ∀ x, m (d x) = 0) (he : ∀ x, m (e x) = 0)
    (f : Poly K) (q r : Poly L)
    (hy : pf (block c a b n u) + q*r = MvPolynomial.map (algebraMap K L) f) :
    let Y := block c a b n u
    ∃ w : Fin 6 → F, (∑ i, spatial K F i (w i)) =
      algebraMap (Poly K) F
        (DoubleOctic.Projection.project m
          (theta (eight (d.restrictScalars ℤ) (e.restrictScalars ℤ)) Y (padj Y) q r)) /
        (algebraMap (Poly K) F f)^4 := by
  exact primitive d e hde m hd he f (block c a b n u) q r
    (by unfold block; exact skew_idem _) hy (denominator c a b n u hK hB hgen hc)

end
end PfaffianCurrent
