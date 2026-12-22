import Proposal.Projective
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

noncomputable section
namespace SymmetricSexticResidual.Ordering
open MvPolynomial HodgeTestbed SymmetricPiola
open scoped Polynomial

/-! Cancellation of the two Vandermondes in the ordered lift.
A mirror remains prime on the cone. Logarithmic tangency to the
denominator therefore implies tangency to each mirror separately,
even when the prescribed section itself contains a mirror. -/

/-- The repeated root and the other root go to X₁ and X₀ respectively. -/
def project : Fin 6 → Fin 6 → Fin 6 :=
  ![![1,1,0,2,3,4], ![1,0,1,2,3,4], ![0,1,1,2,3,4],
    ![2,3,4,1,1,0], ![2,3,4,1,0,1], ![2,3,4,0,1,1]]

def left : Fin 6 → Fin 6 := ![0,0,1,3,3,4]
def right : Fin 6 → Fin 6 := ![1,2,2,4,5,5]
def mirror (i : Fin 6) : Poly6 := X (left i) - X (right i)

private def back : Fin 6 → Fin 6 → Fin 6 :=
  ![![2,1,3,4,5,0], ![1,2,3,4,5,0], ![0,2,3,4,5,0],
    ![5,4,0,1,2,0], ![4,5,0,1,2,0], ![3,5,0,1,2,0]]

private def sectionF (a b : ℂ) : Poly6 :=
  let t := 2 * X 0 * X 1 + X 1 ^ 2
  let q := X 2 * X 3 + X 2 * X 4 + X 3 * X 4
  X 0 ^ 6 + 2 * X 1 ^ 6 + X 2 ^ 6 + X 3 ^ 6 + X 4 ^ 6 +
    C a * t ^ 2 * q + C b * t * q ^ 2

/-- Specializing the double root to zero leaves the Eisenstein test
independent of both coupling constants. -/
private lemma section_prime (a b : ℂ) : Prime (sectionF a b) := by
  let q : MvPolynomial (Fin 5) ℂ := X 1 * X 2 + X 1 * X 3 + X 2 * X 3
  let c := 4 * C a * X 0 ^ 2 * q
  let d := 4 * C a * X 0 ^ 3 * q + 2 * C b * X 0 * q ^ 2
  let e := 2 * X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6 + X 3 ^ 6 +
    C a * X 0 ^ 4 * q + C b * X 0 ^ 2 * q ^ 2
  let g := Polynomial.X ^ 6 + (Polynomial.C c * Polynomial.X ^ 2 +
    (Polynomial.C d * Polynomial.X + Polynomial.C e))
  have hm : g.Monic := by
    apply Polynomial.monic_X_pow_add
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    refine max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 _) (by decide)) ?_
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    exact max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide))
      (lt_of_le_of_lt Polynomial.degree_C_le (by decide))
  have hg : finSuccEquiv ℂ 5 (sectionF a b) = g := by
    have he : (Fin.cases (Polynomial.X : (MvPolynomial (Fin 5) ℂ)[X])
        (fun j => Polynomial.C (MvPolynomial.X j))) =
        ![Polynomial.X, Polynomial.C (X 0), Polynomial.C (X 1),
          Polynomial.C (X 2), Polynomial.C (X 3), Polynomial.C (X 4)] := by
      funext i; fin_cases i <;> rfl
    simp [g,c,d,e,q,sectionF,finSuccEquiv_apply,he,map_ofNat]
    ring
  let φ : MvPolynomial (Fin 5) ℂ →+* ℂ[X] :=
    eval₂Hom Polynomial.C ![0,Polynomial.X + 1,Polynomial.C Complex.I,0,0]
  have hi : (Complex.I : ℂ) ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
    norm_num
  have hφ : g.map φ = (Polynomial.X : (ℂ[X])[X]) ^ 6 +
      Polynomial.C ((Polynomial.X + 1) ^ 6 - 1) := by
    have hi' : (Polynomial.C Complex.I) ^ 6 = (-1 : ℂ[X]) := by
      rw [← map_pow,hi,map_neg,map_one]
    simp [g,c,d,e,φ,sub_eq_add_neg]
    rw [← map_pow,hi',map_neg,map_one]
  apply Irreducible.prime
  apply (MulEquiv.irreducible_iff (finSuccEquiv ℂ 5)).mp
  rw [hg]
  apply hm.irreducible_of_irreducible_map φ
  rw [hφ]
  exact ResidueCalculus.irreducible_power_add_constant ((Polynomial.X + 1) ^ 6 - 1 : ℂ[X])
    (by simp [Polynomial.coeff_X_add_one_pow])
    (by norm_num [Polynomial.coeff_X_add_one_pow,Polynomial.coeff_one]) 6 (by decide)

private lemma mirror_section (i : Fin 6) : Prime (rename (project i) sextic) := by
  suffices ∃ a b : ℂ, rename (project i) sextic = sectionF a b by
    obtain ⟨a,b,h⟩ := this
    rw [h]
    exact section_prime a b
  fin_cases i
  all_goals first | refine ⟨5/7,10/7,?_⟩; simp [sextic,QX,QY,project,sectionF]; ring1
                  | refine ⟨10/7,5/7,?_⟩; simp [sextic,QX,QY,project,sectionF]; ring1

private lemma back_mod (i : Fin 6) (p : Poly6) :
    mirror i ∣ p - rename (back i) (rename (project i) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul,map_mul,rename_X,rename_X]
    have he : back i (project i j) = if j = left i then right i else j := by
      exact (by decide : ∀ i j, back i (project i j) = if j = left i then right i else j) i j
    rw [he]
    split
    · rename_i h
      rw [h]
      refine dvd_iff_exists_eq_mul_left.mpr ?_
      obtain ⟨v,hv⟩ := hp
      refine ⟨p + v * X (right i),?_⟩
      unfold mirror at *
      linear_combination X (right i) * hv
    · rw [← sub_mul]
      exact dvd_mul_of_dvd_left hp _

private lemma mirror_iff (i : Fin 6) (p : Poly6) :
    quotientMap (mirror i) ∣ quotientMap p ↔ rename (project i) sextic ∣ rename (project i) p := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨s,rfl⟩ := quotientMap_surjective q
    obtain ⟨v,hv⟩ := (quotientMap_eq_zero_iff (p - mirror i * s)).mp
      (by rw [map_sub,map_mul,hq,sub_self])
    have he : project i (left i) = project i (right i) := (by decide : ∀ i, project i (left i) = project i (right i)) i
    refine ⟨rename (project i) v,?_⟩
    simpa [mirror,he] using congrArg (rename (project i)) hv
  · rintro ⟨q,hq⟩
    obtain ⟨v,hv⟩ := back_mod i p
    obtain ⟨w,hw⟩ := back_mod i sextic
    let t := rename (back i) q
    have h : p = mirror i * (v - w * t) + sextic * t := by
      rw [hq,map_mul] at hv
      unfold t
      linear_combination hv - rename (back i) q * hw
    refine ⟨quotientMap (v - w * t),?_⟩
    rw [h,map_add,map_mul,map_mul quotientMap sextic,
      (quotientMap_eq_zero_iff sextic).mpr dvd_rfl,zero_mul,add_zero]

private lemma mirror_hom (i : Fin 6) : (mirror i).IsHomogeneous 1 :=
  (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)

theorem mirror_prime (i : Fin 6) : Prime (quotientMap (mirror i)) := by
  refine ⟨?_,?_,?_⟩
  · rw [ne_eq,quotientMap_eq_zero_iff]
    intro h
    have hn : mirror i ≠ 0 := sub_ne_zero.mpr
      (X_injective.ne ((by decide : ∀ i, left i ≠ right i) i))
    have ht := totalDegree_le_of_dvd_of_isDomain h hn
    rw [sextic_isHomogeneous.totalDegree sextic_prime.ne_zero,(mirror_hom i).totalDegree hn] at ht
    omega
  · intro h
    have hh := (mirror_iff i 1).mp (h.dvd)
    rw [map_one] at hh
    exact (mirror_section i).not_isUnit (isUnit_of_dvd_one hh)
  · intro p q hp
    obtain ⟨p,rfl⟩ := quotientMap_surjective p
    obtain ⟨q,rfl⟩ := quotientMap_surjective q
    rw [← map_mul,mirror_iff,map_mul] at hp
    rw [mirror_iff,mirror_iff]
    exact (mirror_section i).dvd_or_dvd hp

private lemma separate (i : Fin 6) (q : Poly6) {k : ℕ} (hk : k < 6)
    (hq : q.IsHomogeneous k)
    (hn : eval ![1,2,3,4,5,6] (rename (project i) q) ≠ 0) :
    ¬quotientMap (mirror i) ∣ quotientMap q := by
  rw [mirror_iff]
  intro h
  have hn' : rename (project i) q ≠ 0 := fun e => hn (by rw [e,map_zero])
  have ht := totalDegree_le_of_dvd_of_isDomain h hn'
  rw [sextic_isHomogeneous.rename_isHomogeneous.totalDegree (mirror_section i).ne_zero,
    hq.rename_isHomogeneous.totalDegree hn'] at ht
  omega

private lemma distinct (i j : Fin 6) (h : i ≠ j) : ¬quotientMap (mirror i) ∣ quotientMap (mirror j) := by
  apply separate i _ (by decide : 1 < 6) (mirror_hom j)
  have e : project i (left j) ≠ project i (right j) := by revert i j; decide
  have hinj : Function.Injective (![1,2,3,4,5,6] : Fin 6 → ℂ) := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num
  simp [mirror,sub_ne_zero,hinj.ne e]

private lemma distinctQ (i : Fin 6) : ¬quotientMap (mirror i) ∣ quotientMap QY := by
  apply separate i _ (by decide : 2 < 6) QY_isHomogeneous
  fin_cases i <;> norm_num [QY,project]

private lemma dalong_add (a b : Poly6) (M : Fin 6 → Poly6) :
    directional (a+b) M = directional a M + directional b M := by
  simp only [directional,map_add,add_mul,Finset.sum_add_distrib]

private lemma dalong_pow (a : Poly6) (M : Fin 6 → Poly6) (n : ℕ) :
    directional (a^(n+1)) M = (n+1 : Poly6) * a^n * directional a M := by
  simp only [directional,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Finset.mul_sum,mul_assoc]

/-- The first-order equation makes the ideal (F,D) invariant under M. -/
private theorem tangent {D R : Poly6} {M : Fin 6 → Poly6}
    (h : HodgeComputer.Verify (n := 5) sextic source 6 1 D M R) :
    quotientMap (directional sextic M) = quotientMap source * quotientMap D ∧
    quotientMap D ∣ quotientMap (directional D M) := by
  have he := h.identity
  simp only [HodgeComputer.defect,Nat.cast_one,one_mul,show 1+1=2 from rfl] at he
  have h0 := (quotientMap_eq_zero_iff sextic).mpr dvd_rfl
  have hd : quotientMap D ≠ 0 := by
    rw [ne_eq,quotientMap_eq_zero_iff]
    exact fun p => sextic_prime.not_isUnit (h.denominator_legal dvd_rfl p)
  have hc : quotientMap (directional sextic M) = quotientMap source * quotientMap D := by
    have hf := congrArg quotientMap he
    simp only [map_add,map_sub,map_mul,map_pow,h0] at hf
    apply mul_left_cancel₀ hd
    linear_combination -hf
  refine ⟨hc,?_⟩
  obtain ⟨u,hu⟩ := (quotientMap_eq_zero_iff (directional sextic M - source*D)).mp
    (by rw [map_sub,map_mul,hc,sub_self])
  have hh : directional D M = D * (divergence M - u) - sextic * R := by
    apply mul_left_cancel₀ sextic_prime.ne_zero
    unfold divergenceNumerator at he
    linear_combination -he - D * hu
  rw [hh,map_sub,map_mul,map_mul quotientMap sextic,h0,zero_mul,sub_zero]
  exact dvd_mul_right _ _

/-- Split off the *full* mirror multiplicity in the cone ring. Differentiating
the lifted factorization is legitimate modulo (F,D) by tangency. -/
theorem mirror_tangent {D R : Poly6} {M : Fin 6 → Poly6}
    (h : HodgeComputer.Verify (n := 5) sextic source 6 1 D M R)
    (i : Fin 6) (hd : quotientMap (mirror i) ∣ quotientMap D) :
    quotientMap (mirror i) ∣ quotientMap (M (left i) - M (right i)) := by
  have hp := mirror_prime i
  have hn : quotientMap D ≠ 0 := by
    rw [ne_eq,quotientMap_eq_zero_iff]
    exact fun p => sextic_prime.not_isUnit (h.denominator_legal dvd_rfl p)
  obtain ⟨q,hq⟩ := hd
  have hnq : q ≠ 0 := fun e => hn (by rw [hq,e,mul_zero])
  obtain ⟨n,g,hg,eq⟩ := WfDvdMonoid.max_power_factor' hnq hp.not_isUnit
  obtain ⟨g,rfl⟩ := quotientMap_surjective g
  have he : quotientMap D = quotientMap (mirror i) ^ (n+1) * quotientMap g := by
    rw [hq,eq,pow_succ',mul_assoc]
  obtain ⟨t,ht⟩ := (quotientMap_eq_zero_iff (D - mirror i ^ (n+1) * g)).mp
    (by rw [map_sub,map_mul,map_pow,he,sub_self])
  obtain ⟨hf,u,hu⟩ := tangent h
  have hu' := congrArg (fun p => quotientMap (directional p M)) (sub_eq_iff_eq_add.mp ht)
  rw [dalong_add,directional_product,directional_product,dalong_pow] at hu'
  simp only [map_add,map_mul,map_pow,map_natCast,map_one,hf,hu,
    (quotientMap_eq_zero_iff sextic).mpr dvd_rfl,he] at hu'
  have hm : quotientMap (mirror i) ∣
      quotientMap g * ((n+1 : QuotientRing) * quotientMap (directional (mirror i) M)) := by
    refine ⟨quotientMap g * (u - quotientMap t * quotientMap source) -
      quotientMap (directional g M),?_⟩
    apply mul_left_cancel₀ (pow_ne_zero n hp.ne_zero)
    rw [pow_succ] at hu'
    linear_combination -hu'
  have hn' : IsUnit (n+1 : QuotientRing) := by
    have hc := (isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n : (n+1 : ℂ) ≠ 0)).map
      (quotientMap.comp (C (σ := Fin 6)))
    simpa using hc
  have hv := (hp.dvd_or_dvd ((hp.dvd_or_dvd hm).resolve_left hg)).resolve_left
    (fun e => hp.not_isUnit (isUnit_of_dvd_unit e hn'))
  have hf' : directional (mirror i) M = M (left i) - M (right i) := by
    simp [directional,mirror,pderiv_X,Pi.single_apply,ite_mul,sub_mul,Finset.sum_sub_distrib]
  rwa [hf'] at hv

def discr : Poly6 := ΔX * ΔY

private lemma discr_product : quotientMap discr = ∏ i : Fin 6, quotientMap (mirror i) := by
  rw [Fin.prod_univ_six]
  simp [mirror,left,right,discr,ΔX,ΔY,mul_assoc]

private lemma mirror_dvd (i : Fin 6) : quotientMap (mirror i) ∣ quotientMap discr := by
  rw [discr_product]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- No unique factorization hypothesis on the cone. -/
private lemma collect {u : QuotientRing} (h : ∀ i, quotientMap (mirror i) ∣ u) :
    quotientMap discr ∣ u := by
  rw [discr_product]
  suffices ∀ s : Finset (Fin 6), (∏ i ∈ s, quotientMap (mirror i)) ∣ u from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨v,hv⟩ := ih
    have hdiv := h a
    rw [hv] at hdiv
    have hp := mirror_prime a
    have hh : ¬quotientMap (mirror a) ∣ ∏ i ∈ s, quotientMap (mirror i) := by
      intro e
      obtain ⟨i,hi,hei⟩ := hp.exists_mem_finset_dvd e
      exact distinct a i (fun eq => ha (eq.symm ▸ hi)) hei
    obtain ⟨w,hw⟩ := (hp.dvd_or_dvd hdiv).resolve_left hh
    exact ⟨w,by rw [hv,hw]; ring⟩

/-- The symmetric velocities are the three moments ∑ xⱼᵏ vⱼ
for k = 0,1,2 on each block. Inverting the two Vandermonde matrices
gives a polynomial numerator with common factor ΔX ΔY downstairs. -/
def adj (u v : Fin 3 → Poly6) : Fin 6 → Poly6 :=
  let row := fun (w : Fin 3 → Poly6) (j k : Fin 6) =>
    (X j - X k) * (w 2 - (X j + X k) * w 1 + X j * X k * w 0)
  ![ΔY * row u 1 2, ΔY * row u 2 0, ΔY * row u 0 1,
    ΔX * row v 4 5, ΔX * row v 5 3, ΔX * row v 3 4]

private lemma adj_opposite (u v : Fin 3 → Poly6) (i : Fin 6) :
    quotientMap (mirror i) ∣ quotientMap (adj u v (left i) + adj u v (right i)) := by
  rw [mirror_iff]
  suffices h : rename (project i) (adj u v (left i) + adj u v (right i)) = 0 by rw [h]; exact dvd_zero _
  fin_cases i <;> simp [adj,left,right,project] <;> ring

private lemma adj_other (u v : Fin 3 → Poly6) (i k : Fin 6)
    (hl : k ≠ left i) (hr : k ≠ right i) :
    quotientMap (mirror i) ∣ quotientMap (adj u v k) := by
  rw [mirror_iff]
  suffices h : rename (project i) (adj u v k) = 0 by rw [h]; exact dvd_zero _
  fin_cases i <;> fin_cases k <;> simp [adj,left,right,project,ΔX,ΔY] at *

theorem cancel_ordering {D R : Poly6} {u v : Fin 3 → Poly6}
    (h : HodgeComputer.Verify (n := 5) sextic source 6 1 D (adj u v) R)
    (hD : quotientMap discr ∣ quotientMap D) (k : Fin 6) :
    quotientMap discr ∣ quotientMap (adj u v k) := by
  apply collect
  intro i
  have ha := adj_opposite u v i
  have hb := mirror_tangent h i ((mirror_dvd i).trans hD)
  have ht : IsUnit (2 : QuotientRing) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map
      (quotientMap.comp (C (σ := Fin 6)))
  by_cases hl : k = left i
  · subst k
    have hc := dvd_add ha hb
    rw [map_add,map_sub,show ∀ a b : QuotientRing, a + b + (a-b) = 2*a by intros; ring] at hc
    exact ((mirror_prime i).dvd_or_dvd hc).resolve_left
      (fun e => (mirror_prime i).not_isUnit (isUnit_of_dvd_unit e ht))
  by_cases hr : k = right i
  · subst k
    have hc := dvd_sub ha hb
    rw [map_add,map_sub,show ∀ a b : QuotientRing, a + b - (a-b) = 2*b by intros; ring] at hc
    exact ((mirror_prime i).dvd_or_dvd hc).resolve_left
      (fun e => (mirror_prime i).not_isUnit (isUnit_of_dvd_unit e ht))
  exact adj_other u v i k hl hr

private lemma Δhom (a b c : Fin 6) :
    ((X a - X b) * (X a - X c) * (X b - X c) : Poly6).IsHomogeneous 3 := by
  have h (i j : Fin 6) := (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)
  exact ((h a b).mul (h a c)).mul (h b c)

private lemma discr_hom : discr.IsHomogeneous 6 :=
  (Δhom 0 1 2).mul (Δhom 3 4 5)

private lemma adj_hom {u v : Fin 3 → Poly6}
    (hu : ∀ i, (u i).IsHomogeneous (345+i.val))
    (hv : ∀ i, (v i).IsHomogeneous (345+i.val)) (k : Fin 6) :
    (adj u v k).IsHomogeneous 351 := by
  have h (w : Fin 3 → Poly6) (hw : ∀ i, (w i).IsHomogeneous (345+i.val))
      (j l : Fin 6) : ((X j - X l) *
        (w 2 - (X j + X l) * w 1 + X j * X l * w 0)).IsHomogeneous 348 := by
    have x := isHomogeneous_X ℂ j
    have y := isHomogeneous_X ℂ l
    exact (x.sub y).mul (((hw 2).sub ((x.add y).mul (hw 1))).add ((x.mul y).mul (hw 0)))
  fin_cases k
  · exact (Δhom 3 4 5).mul (h u hu 1 2)
  · exact (Δhom 3 4 5).mul (h u hu 2 0)
  · exact (Δhom 3 4 5).mul (h u hu 0 1)
  · exact (Δhom 0 1 2).mul (h v hv 4 5)
  · exact (Δhom 0 1 2).mul (h v hv 5 3)
  · exact (Δhom 0 1 2).mul (h v hv 3 4)

private lemma discr_ne : residueMap discr ≠ 0 := by
  rw [discr,map_mul]
  exact mul_ne_zero residueMap_ΔX_ne residueMap_ΔY_ne

private lemma homogeneous_div {p : Poly6} (h : p.IsHomogeneous 351)
    (hd : quotientMap discr ∣ quotientMap p) :
    ∃ L : Poly6, L.IsHomogeneous 345 ∧ quotientMap p = quotientMap (discr * L) := by
  obtain ⟨y,hy⟩ := hd
  obtain ⟨q,rfl⟩ := quotientMap_surjective y
  obtain ⟨v,hv⟩ := (quotientMap_eq_zero_iff (p-discr*q)).mp
    (by rw [map_sub,map_mul,hy,sub_self])
  refine ⟨homogeneousComponent 345 q,homogeneousComponent_isHomogeneous _ _,?_⟩
  have hh := congrArg (homogeneousComponent 351) hv
  have he := ResidueCalculus.component_mul_homogeneous discr_hom 345 q
  have hf := ResidueCalculus.component_mul_homogeneous sextic_isHomogeneous 345 v
  norm_num at he hf
  rw [map_sub,homogeneousComponent_eq_self h,he,hf] at hh
  rw [← sub_eq_zero, ← map_sub,hh,map_mul,
    (quotientMap_eq_zero_iff sextic).mpr dvd_rfl,zero_mul]

/-- A condition on symmetric coordinates only, with values either on
the cone or in its quotient by W. -/
def Moments {R : Type*} [CommRing R] (f : Poly6 →+* R) (U V : Fin 3 → Poly6)
    (w : Fin 6 → R) : Prop :=
  (∀ k : Fin 3, f (U k) =
    f (X 0)^k.val * w 0 + f (X 1)^k.val * w 1 + f (X 2)^k.val * w 2) ∧
  (∀ k : Fin 3, f (V k) =
    f (X 3)^k.val * w 3 + f (X 4)^k.val * w 4 + f (X 5)^k.val * w 5)

theorem adj_moments {R : Type*} [CommRing R] {f : Poly6 →+* R}
    {U V : Fin 3 → Poly6} {w : Fin 6 → R} (h : Moments f U V w) (k : Fin 6) :
    f (adj U V k) = f discr * w k := by
  obtain ⟨hu,hv⟩ := h
  fin_cases k <;> simp [adj,discr,ΔX,ΔY,hu,hv] <;> ring

abbrev AtInfinity := QuotientRing ⧸ Ideal.span {quotientMap QY}

def atInfinity : Poly6 →+* AtInfinity :=
  (Ideal.Quotient.mk _).comp quotientMap

private lemma infinity_iff (p : Poly6) : atInfinity p = 0 ↔ quotientMap QY ∣ quotientMap p := by
  rw [atInfinity,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

private lemma infinity_cancel {p : Poly6} (h : atInfinity (discr*p) = 0) :
    Radial.vanishes sextic p := by
  rw [infinity_iff,map_mul] at h
  obtain ⟨v,hv⟩ := h
  have hd : quotientMap discr ∣ v := by
    apply collect
    intro i
    have hp : quotientMap (mirror i) ∣ quotientMap QY * v := by
      rw [← hv]
      exact dvd_mul_of_dvd_left (mirror_dvd i) _
    exact ((mirror_prime i).dvd_or_dvd hp).resolve_left (distinctQ i)
  obtain ⟨b,hb⟩ := hd
  obtain ⟨q,rfl⟩ := quotientMap_surjective b
  have he : quotientMap p = quotientMap QY * quotientMap q := by
    have hn : quotientMap discr ≠ 0 := by
      rw [ne_eq,quotientMap_eq_zero_iff,← residueMap_eq_zero_iff]
      exact discr_ne
    apply mul_left_cancel₀ hn
    rw [hv,hb]
    ring
  obtain ⟨t,ht⟩ := (quotientMap_eq_zero_iff (p-QY*q)).mp
    (by rw [map_sub,map_mul,he,sub_self])
  exact ⟨q,t,by linear_combination ht⟩

private lemma infinity_minors {U V : Fin 3 → Poly6} {L : Fin 6 → Poly6} {b : AtInfinity}
    (hr : Moments atInfinity U V (fun i => b * atInfinity (X i)))
    (hL : ∀ i, quotientMap (adj U V i) = quotientMap (discr * L i)) (i : Fin 6) :
    Radial.vanishes sextic (X 0 * L i - X i * L 0) := by
  apply infinity_cancel
  have hh (j : Fin 6) : atInfinity (discr * L j) = atInfinity discr * (b * atInfinity (X j)) := by
    rw [← adj_moments hr]
    exact congrArg (Ideal.Quotient.mk _) (hL j).symm
  rw [show discr * (X 0 * L i - X i * L 0) =
    X 0 * (discr * L i) - X i * (discr * L 0) by ring,
    map_sub,map_mul,map_mul atInfinity (X i),hh,hh]
  ring

open K5Field Slope

/-- Section 7 reduced to symmetric velocities. The two blocks of moments
have homogeneous representatives of degrees 345, 346 and 347. At W=0
they are the moments of one radial vector, with arbitrary radial scale. -/
def SymmetricRegular (w : Fin 4 → K5) : Prop :=
  ∃ (d : Poly5) (n : Fin 4 → Poly5) (U V : Fin 3 → Poly6) (b : AtInfinity)
      (hl : ∀ i, IsLegal (piolaFraction d n i)),
    toK5 d ≠ 0 ∧ (∀ i, toK5 (n i) = toK5 d * w i) ∧
    (∀ k, (U k).IsHomogeneous (345+k.val)) ∧
    (∀ k, (V k).IsHomogeneous (345+k.val)) ∧
    Moments residueMap U V
      (fun i => residueMap (QY * P) * specX ⟨piolaFraction d n i, hl i⟩) ∧
    Moments atInfinity U V (fun i => b * atInfinity (X i))

/-- No assumption of regularity at a collision of two ordered roots. -/
theorem regular_of_moments (w : Fin 4 → K5) (heq : srcX + resDivW w = 0)
    (hr : SymmetricRegular w) : Regular w := by
  obtain ⟨d,n,U,V,b,hl,hd,hn,hu,hv,hw,hi⟩ := hr
  obtain ⟨D,N,Q,hD,he,hN⟩ := normalized_of_fraction w heq d hd n hn
  have hA : residueMap (discr * (QY * P)) ≠ 0 := by
    rw [map_mul,map_mul]
    exact mul_ne_zero discr_ne (mul_ne_zero residueMap_QY_ne section_legal)
  obtain ⟨R,hR⟩ := verify_of_restriction hD he _ (adj U V) hA
    (discr_hom.mul (QY_isHomogeneous.mul section_hom)) (adj_hom hu hv) (by
      intro i
      have hs : specX ⟨piolaFraction d n i,hl i⟩ = residueMap (N i) / residueMap D :=
        specXFun_eq _ hD (hN i)
      rw [adj_moments hw,hs,map_mul residueMap discr,mul_assoc])
  have hdiv : quotientMap discr ∣ quotientMap (discr * (QY * P)) := by
    rw [map_mul]
    exact dvd_mul_right _ _
  choose L hL e using fun i => homogeneous_div (adj_hom hu hv i) (cancel_ordering hR hdiv i)
  refine ⟨d,n,L,hd,hn,hL,?_,infinity_minors hi e⟩
  intro i
  refine ⟨hl i,?_⟩
  have hm : residueMap (adj U V i) = residueMap (discr * L i) :=
    congrArg (algebraMap QuotientRing FunctionField) (e i)
  rw [adj_moments hw,map_mul residueMap discr] at hm
  exact mul_left_cancel₀ discr_ne hm.symm

end SymmetricSexticResidual.Ordering
