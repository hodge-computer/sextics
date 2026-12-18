import Proposal.FirstRelation
import HodgeComputer.Constructions.DoubleOctic.Pencil

/-!
# Specialization, including singular cubics

Clear denominators over the polynomial parameter ring. A line through
the desired coefficients avoids the common denominator generically.
Removal of poles on this line specializes the twisted equation even
when the original vector has a pole over the target.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Weierstrass

open MvPolynomial DoubleOctic.ClearDenom DoubleOctic.Twist DoubleOctic.SeedRelation
  DoubleOctic.Differential
open DoubleOctic.Euler (Poly)

abbrev Coeffs := MvPolynomial Col ℚ

def equation : Poly Coeffs :=
  ∑ i : Col, monomial (truncate i.val) (X i)

theorem equation_map {K : Type} [Field K] (f : Coeffs →+* K) :
    MvPolynomial.map f equation = affine (family fun i => f (X i)) := by
  simp only [equation,family,assemble_apply,map_sum,map_monomial,affine_mono]

theorem cleared {n : Exp} (h : weight diff n = 0) (hd : weight deg n = 12)
    (hp : Finsupp.weight parity n = 1) :
    ∃ (D : Poly Coeffs) (N : Fin 4 → Poly Coeffs), D ≠ 0 ∧
      Cleared 1 equation (monomial (truncate n) 1) D N := by
  let K := FractionRing Coeffs
  apply DoubleOctic.ClearDenom.clear K
  · rw [equation_map]
    exact affine_ne (assemble_diag _) (RationalSystem.universal_ne K)
  · intro B _ _ _ _
    let : Algebra K B := ((algebraMap (Poly K) B).comp (algebraMap K (Poly K))).toAlgebra
    have : IsScalarTower K (Poly K) B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [equation_map,map_monomial,map_one,pow_one,← affine_mono]
    exact Moving.universal (K := K) B h hd hp

variable {k : Type} [Field k] [CharZero k] (B : Type*) [Field B] [CharZero B]
    [Algebra (Poly k) B] [IsFractionRing (Poly k) B]

theorem monomial_relation (t : Col → k) (ht : family t ≠ 0)
    {n : Exp} (h : weight diff n = 0) (hd : weight deg n = 12)
    (hp : Finsupp.weight parity n = 1) (c : k) :
    Exact k (den k B t) (-(algebraMap (Poly k) B (affine (monomial n c)) / den k B t)) := by
  obtain ⟨D,N,hD,hc⟩ := cleared h hd hp
  obtain ⟨u,hu⟩ := DoubleOctic.Pencil.avoid k hD
  have he : MvPolynomial.map (aeval t : Coeffs →ₐ[ℚ] k).toRingHom equation =
      affine (family t) := by
    rw [equation_map]
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
  have hh := affine_ne (assemble_diag t) ht
  have ha := DoubleOctic.Pencil.specialize_at (B := B) t u hc hu (he.symm ▸ hh)
  simp only [RingHom.comp_apply,he,map_monomial,map_one,pow_one] at ha
  have hm : monomial (truncate n) c = C c * monomial (truncate n) (1 : k) := by
    rw [C_mul_monomial,mul_one]
  rw [affine_mono,hm,map_mul,mul_div_assoc,← mul_neg]
  exact ha.mul c

/-- No smoothness or genericity hypothesis on the input polynomials. -/
theorem exactness {H G : P k} (hh : Diagonal H) (hd : Degree 12 H)
    (hp : IsWeightedHomogeneous parity H 0) (hn : H ≠ 0)
    (gh : Diagonal G) (gd : Degree 12 G) (gp : IsWeightedHomogeneous parity G 1) :
    let h := algebraMap (Poly k) B (affine H)
    Exact k h (-(algebraMap (Poly k) B (affine G) / h)) := by
  let t := fun i : Col => H.coeff i.val
  have he : family t = H := family_eq hh hd hp
  change Exact k (algebraMap (Poly k) B (affine H))
    (-(algebraMap (Poly k) B (affine G) / algebraMap (Poly k) B (affine H)))
  rw [← he,G.as_sum,map_sum,map_sum,Finset.sum_div,← Finset.sum_neg_distrib]
  apply TwistedDeRham.twistedExact_sum
  intro n h
  have hm := mem_support_iff.mp h
  exact monomial_relation B t (he.symm ▸ hn) (gh hm) (gd hm) (gp hm) _

end OffPaired.Weierstrass
