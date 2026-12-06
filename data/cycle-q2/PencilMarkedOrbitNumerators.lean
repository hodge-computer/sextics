import Proposal.CurveRestrictionBases
import Proposal.GeometricProjectiveCharts

/-! Homogeneous two-chart numerators on the original marked orbit curve. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2PencilMarkedOrbitNumerators
open MvPolynomial CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2SeedCechTheta
open CycleQ2CurveRestriction (quadric cubic normal)
local notation "Q" => curveMap 57 1

private theorem quadric_zero : Q (quadric .left (57:ℂ)) = 0 := curveMap_f1 57 1

private theorem cubic_zero : Q (cubic .left (57:ℂ) Complex.I) = 0 := by
  have eq : cubic .left (57:ℂ) Complex.I = curveH 1 - X 0 * quadric .left (57:ℂ) := by
    simp only [cubic,curveH,h,b,quadric,map_one,map_sub,one_mul]
    ring
  rw [eq,map_sub,map_mul,curveMap_h,quadric_zero,mul_zero,sub_zero]

private theorem divide_monomial (j : Fin 4) (n k : ℕ) (e : Fin 4 →₀ ℕ) (c : ℂ)
    (h : n ≤ e j) (deg : e.degree = n+k) :
    ∃ p : Poly, p.IsHomogeneous k ∧ monomial e c = X j ^ n * p := by
  let a := Finsupp.single j n
  have ha : a ≤ e := Finsupp.single_le_iff.mpr h
  have eq : a + (e-a) = e := add_tsub_cancel_of_le ha
  have de := congrArg Finsupp.degree eq
  simp only [map_add,a,Finsupp.degree_single,deg] at de
  refine ⟨monomial (e-a) c, isHomogeneous_monomial _ (by dsimp only [a]; omega),?_⟩
  rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul]
  exact congrArg (fun q => monomial q c) eq.symm

/-- A homogeneous degree d+2n numerator splits over the two actual
projective coordinates x₁ and x₃, with homogeneous regular numerators. -/
theorem split (d n : ℕ) (hd : 2 ≤ d) (p : Poly) (hp : p.IsHomogeneous (d+2*n)) :
    ∃ a b : Poly, a.IsHomogeneous (d+n) ∧ b.IsHomogeneous (d+n) ∧
      Q p = Q (X 1 ^ n * a + X 3 ^ n * b) := by
  classical
  let f := normal .left (57:ℂ) Complex.I p
  have hf : f.IsHomogeneous (d+2*n) := CycleQ2CurveRestriction.normal_homogeneous _ _ _ hp
  obtain ⟨std,u,v,eq⟩ := CycleQ2CurveRestriction.normal_spec .left (57:ℂ) Complex.I p
  have heq : Q p = Q f := by
    rw [eq,map_add,map_add,map_mul,map_mul,quadric_zero,cubic_zero,mul_zero,mul_zero,zero_add,zero_add]
  let Splits (z : Poly) := ∃ a b : Poly, a.IsHomogeneous (d+n) ∧ b.IsHomogeneous (d+n) ∧
      z = X 1 ^ n * a + X 3 ^ n * b
  have each (e : Fin 4 →₀ ℕ) (he : e ∈ f.support) : Splits (monomial e (f.coeff e)) := by
    have hm := hf (MvPolynomial.mem_support_iff.mp he)
    simp only [Pi.one_def] at hm
    rw [← Finsupp.degree_eq_weight_one] at hm
    have lim := std e he
    change e 0 < 2 ∧ e 2 < 3 at lim
    have total : e 0 + e 1 + e 2 + e 3 = d+2*n := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_succ,add_assoc] using hm
    have deg : e.degree = n + (d+n) := by omega
    by_cases h1 : n ≤ e 1
    · obtain ⟨a,ha,ea⟩ := divide_monomial 1 n (d+n) e (f.coeff e) h1 deg
      exact ⟨a,0,ha,isHomogeneous_zero (Fin 4) ℂ (d+n),by simpa using ea⟩
    · obtain ⟨b,hb,eb⟩ := divide_monomial 3 n (d+n) e (f.coeff e) (by omega) deg
      exact ⟨0,b,isHomogeneous_zero (Fin 4) ℂ (d+n),hb,by simpa using eb⟩
  have sums (s : Finset (Fin 4 →₀ ℕ)) (hs : s ⊆ f.support) : Splits (∑ e ∈ s, monomial e (f.coeff e)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,0,isHomogeneous_zero (Fin 4) ℂ (d+n),isHomogeneous_zero (Fin 4) ℂ (d+n),by simp⟩
    | @insert e s he ih =>
      obtain ⟨a,b,ha,hb,h⟩ := each e (hs (Finset.mem_insert_self _ _))
      obtain ⟨a',b',ha',hb',h'⟩ := ih ((Finset.subset_insert _ _).trans hs)
      refine ⟨a+a',b+b',ha.add ha',hb.add hb',?_⟩
      rw [Finset.sum_insert he,h,h']
      ring
  obtain ⟨a,b,ha,hb,eq⟩ := sums f.support (by rfl)
  exact ⟨a,b,ha,hb,heq.trans (congrArg Q (f.as_sum.trans eq))⟩

end CycleQ2PencilMarkedOrbitNumerators
#print axioms CycleQ2PencilMarkedOrbitNumerators.split
