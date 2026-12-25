import Proposal.Triple
import Proposal.PhysicalJac
import Proposal.Reframe

/-! Pull the paired-cubic primitive back to the original affine cone.
We take the auxiliary variable z to be the homogeneous scale X₂. -/
noncomputable section
namespace CycleJet
open ResidueCalculus
variable {K : Type} [Field K] [CharZero K]

def equation (c : Fin 6 → K) :=
    c 0^6 + c 1^6 + c 2^6 + c 3^6 + c 4^6 + c 5^6 +
    (1/2)*(c 0^3*c 1*c 3*c 4+c 1^3*c 2*c 4*c 5+c 2^3*c 0*c 5*c 3)

def numerator (c : Fin 6 → K) := c 0^2*c 1^2*c 2^3*c 3^2*c 4^2*c 5
def value (c : Fin 6 → K) := form (coords c 0) (coords c 1) (c 2) (coords c 5)
    0 (coords c 3) (coords c 4)
def density (c : Fin 6 → K) :=
    coords c 0 ^ 2 * coords c 1 ^ 2 * (c 2)^3 *
    (coords c 3 * coords c 4)^2 / value c ^ 3

set_option maxHeartbeats 1000000 in
theorem homogenize (c : Fin 6 → K) (hn : ∀ i, c i ≠ 0) :
    equation c = c 2^6 * value c := by
  simp [equation, value, form, cubic, coords]
  field_simp [hn]
  ring

theorem pull_density (c : Fin 6 → K) (hn : ∀ i, c i ≠ 0) (hu : value c ≠ 0) :
    -12/(c 2)^5 * (-(coords c 5)/12 * density c) = numerator c / equation c ^ 3 := by
  rw [homogenize c hn]
  simp [density, numerator, coords]
  field_simp [hn, hu]

open MvPolynomial in
theorem base_good (E : Fin 6 → Derivation ℤ K K) (b : Fin 6 → K)
    (he : ∀ i j, E i (b j) = if j = i then 1 else 0) (z : K) (hz : b 2 = z^3) :
    b 0^6+(z^3)^2 ≠ 0 ∧ b 1^6+(z^3)^2 ≠ 0 ∧
      delta (b 0^6+(z^3)^2) (1+b 5^6) (z*(b 0*b 5/2)) ≠ 0 := by
  let ρ := eval₂Hom (algebraMap ℚ K) b
  have hi : Function.Injective ρ :=
    ResidueCoordinateIndependence.injective_of_coordinate_derivations
      _ _ E (fun i a => by simp [TwistedDeRham.map_ratCast_eq_zero]) he
  let t : Fin 6 → ℚ := ![0,0,1,0,0,0]
  let X' : Fin 6 → MvPolynomial (Fin 6) ℚ := X
  let a := X' 0 ^ 6 + X' 2 ^ 2
  let u := X' 1 ^ 6 + X' 2 ^ 2
  let d := 27*a*(1+X' 5^6)^2+4*X' 2*(X' 0*X' 5*C (1/2))^3
  have hn (p : MvPolynomial (Fin 6) ℚ) (hp : eval t p ≠ 0) : ρ p ≠ 0 :=
    (map_ne_zero_iff ρ hi).mpr fun h => hp (by rw [h,map_zero])
  have hA := hn a (by norm_num [a,X',t])
  have hB := hn u (by norm_num [u,X',t])
  have hD := hn d (by norm_num [d,a,X',t])
  simp only [d,a,u,X',ρ,map_add,map_mul,map_pow,map_one,eval₂Hom_X',eval₂Hom_C,
    map_ofNat,map_div₀,hz] at hA hB hD
  refine ⟨hA,hB,?_⟩
  unfold delta
  convert hD using 1
  ring

theorem physical_primitive (D : Fin 6 → Derivation ℤ K K) (c : Fin 6 → K)
    (hD : ∀ i j, Function.Commute (D i) (D j))
    (hc : ∀ i j, D i (c j) = if j = i then 1 else 0)
    (hf : equation c ≠ 0) :
    ∃ V : Fin 6 → K, fieldDivergence D V = numerator c / equation c ^ 3 := by
  have hn (j) : c j ≠ 0 := by
    intro he
    have h := hc j j
    rw [he,map_zero,ite_eq_left rfl] at h
    exact zero_ne_one h
  have hu : value c ≠ 0 := fun h => hf (by rw [homogenize c hn,h,mul_zero])
  let J := Matrix.of (fun i j => D j (coords c i))
  have hj : J.det = -12/(c 2)^5 := physical_jac D c hc hn
  have hjn : J.det ≠ 0 := hj.symm ▸ div_ne_zero (by norm_num) (pow_ne_zero 5 (hn 2))
  rw [← pull_density c hn hu, ← hj]
  apply reframe D (coords c) hD J (fun _ _ => rfl) hjn
  intro E hE he
  let T := fun (j : Fin 5) => E j.castSucc
  let b := coords c
  have g : Frame T (b 0) (b 1) (c 2) (b 3) (b 4) := by
    refine ⟨fun i j => hE _ _,?_,?_,?_,?_,?_⟩
    · intro i; rw [show T i (b 0) = _ from he i.castSucc 0]; fin_cases i <;> rfl
    · intro i; rw [show T i (b 1) = _ from he i.castSucc 1]; fin_cases i <;> rfl
    · intro i; rw [show T i ((c 2)^3) = _ from he i.castSucc 2]; fin_cases i <;> rfl
    · intro i; rw [show T i (b 3) = _ from he i.castSucc 3]; fin_cases i <;> rfl
    · intro i; rw [show T i (b 4) = _ from he i.castSucc 4]; fin_cases i <;> rfl
  have hv (i : Fin 5) : T i (b 5) = 0 := by
    rw [show T i (b 5) = _ from he i.castSucc 5]
    fin_cases i <;> rfl
  obtain ⟨ha,hb,hd⟩ := base_good E b he (c 2) rfl
  obtain ⟨V,hV⟩ := triple T (E 5) (b 0) (b 1) (c 2) (b 3) (b 4) (b 5)
    g hv (he 5 5) ha hb hd hu
  let t := -(b 5)/12
  have ht (i : Fin 5) : T i t = 0 := by
    simp [t, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, Pencil.dnum, hv]
  have hw : fieldDivergence T (fun i => t * V i) = t * density c := by
    rw [fieldDivergence_smul, hV]
    simp only [ht, mul_zero, Finset.sum_const_zero, zero_add]
    rfl
  refine ⟨Fin.snoc (fun i => t*V i) 0, ?_⟩
  rw [fieldDivergence, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, map_zero, add_zero]
  exact hw

end CycleJet
