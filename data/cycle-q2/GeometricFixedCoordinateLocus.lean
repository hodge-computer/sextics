import Proposal.GeometricDiagonalResidue
import Proposal.GeometricFermatPoleReduction
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! The nine fixed homogeneous-coordinate orbits of the generic monic weighted sextic.

The diagonal action has three possible fixed supports. The Fermat specialization
excludes each coordinate axis, and the other two supports cut out polynomials of
degrees six and three. Their resultants with their derivatives remain nonzero
over the generic field. Each root gives one orbit under weighted scaling. A
fixed tangent vector on its normalized affine chart necessarily vanishes.
-/

noncomputable section
namespace CycleQ2FixedCoordinateLocus
open MvPolynomial
open CycleQ2DiagonalResidue (physical)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2FermatSymbolDetector (fermatPolynomial)

variable {k : Type} [Field k]

/-- Equality of the diagonal translate and a weighted rescaling on the affine cone. -/
def FixedCoordinates (z : k) (x : Fin 5 → k) : Prop :=
  ∃ u : k, u ≠ 0 ∧ ∀ i, physical z i * x i = u ^ geometricWeight i * x i

private theorem vanish {a b x : k} (h : a * x = b * x) (hne : a ≠ b) : x = 0 :=
  (mul_eq_zero.mp (show (a-b) * x = 0 by rw [sub_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- The two equal weight-one eigenvalues, the isolated coordinate and the
weight-one/weight-two plane are all the fixed supports. -/
theorem fixed_iff (z : k) (hz : IsPrimitiveRoot z 3) (x : Fin 5 → k) :
    FixedCoordinates z x ↔
      (x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0) ∨
      (x 0 = 0 ∧ x 1 = 0 ∧ x 3 = 0 ∧ x 4 = 0) ∨
      (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
  have hn : z ≠ 0 := hz.ne_zero (by decide)
  have h1 : z ≠ 1 := hz.ne_one (by decide)
  have h2 : z^2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have h21 : z ^ 2 ≠ z := by
    intro e
    apply h1
    exact mul_right_cancel₀ hn (by simpa [pow_two] using e : z * z = 1 * z)
  have h4 : (z^2)^2 = z := by
    calc (z^2)^2 = z^3*z := by ring
         _ = z := by rw [hz.pow_eq_one,one_mul]
  constructor
  · rintro ⟨u, hu, h⟩
    have h0 : z^2 * x 0 = u * x 0 := by simpa [physical,geometricWeight] using h 0
    have h01 : z^2 * x 1 = u * x 1 := by simpa [physical,geometricWeight] using h 1
    have h02 : z * x 2 = u * x 2 := by simpa [physical,geometricWeight] using h 2
    have h03 : 1 * x 3 = u * x 3 := by simpa [physical,geometricWeight] using h 3
    have h04 : 1 * x 4 = u^2 * x 4 := by simpa [physical,geometricWeight] using h 4
    by_cases e : z^2 = u
    · subst u
      exact Or.inl ⟨vanish h02 h21.symm,vanish h03 h2.symm,
        vanish h04 (by rw [h4]; exact h1.symm)⟩
    · have v0 := vanish h0 e
      have v1 := vanish h01 e
      by_cases e' : z = u
      · subst u
        exact Or.inr (Or.inl ⟨v0,v1,vanish h03 h1.symm,vanish h04 h2.symm⟩)
      · exact Or.inr (Or.inr ⟨v0,v1,vanish h02 e'⟩)
  · rintro (⟨h2,h3,h4⟩ | ⟨h0,h1,h3,h4⟩ | ⟨h0,h1,h2⟩)
    · refine ⟨z^2,pow_ne_zero _ hn,?_⟩
      intro i
      fin_cases i <;> simp [physical,geometricWeight,h2,h3,h4]
    · refine ⟨z,hn,?_⟩
      intro i
      fin_cases i <;> simp [physical,geometricWeight,h0,h1,h3,h4]
    · refine ⟨1,one_ne_zero,?_⟩
      intro i
      fin_cases i <;> simp [physical,geometricWeight,h0,h1,h2]

def representative {P Q : k → Prop} : ({a // P a} ⊕ {a // Q a}) → Fin 5 → k
  | .inl a => ![1,a,0,0,0]
  | .inr a => ![0,0,0,1,a]

def rescale (u : k) (x : Fin 5 → k) (i : Fin 5) : k := u ^ geometricWeight i * x i

private theorem label_unique {P Q : k → Prop} {u v : k} (hu : u ≠ 0) (hv : v ≠ 0) (a b : {a // P a} ⊕ {a // Q a})
    (h : rescale u (representative a) = rescale v (representative b)) : a = b := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  cases a <;> cases b <;> simp [rescale,representative,geometricWeight] at h0 h1 h3 h4 ⊢
  · subst v
    exact Subtype.ext (mul_left_cancel₀ hu h1)
  · exact (hu h0).elim
  · exact (hv h0.symm).elim
  · subst v
    exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ hu) h4)

section
variable {R : Type} [CommRing R]

private def lineCoords (u v : Fin 5) (i : Fin 5) : Polynomial R :=
  if i = v then Polynomial.X else if i = u then 1 else 0

def restrictLine (u v : Fin 5) : MvPolynomial (Fin 5) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (lineCoords u v)

theorem restrictLine_map {S : Type} [CommRing S] (σ : R →+* S) (u v : Fin 5)
    (f : MvPolynomial (Fin 5) R) :
    (restrictLine u v f).map σ = restrictLine u v (MvPolynomial.map σ f) := by
  change ((Polynomial.mapRingHom σ).comp (restrictLine u v)) f =
    ((restrictLine u v).comp (MvPolynomial.map σ)) f
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [restrictLine]
  · intro i
    by_cases h : i = v
    · simp [restrictLine,lineCoords,h]
    · by_cases h' : i = u
      · subst i
        simp [restrictLine,lineCoords,h]
      · simp [restrictLine,lineCoords,h,h']

theorem line_degree (u v : Fin 5) (f : MvPolynomial (Fin 5) R)
    (hf : f.IsWeightedHomogeneous geometricWeight 6) :
    geometricWeight v * (restrictLine u v f).natDegree ≤ 6 := by
  classical
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq =>
    rw [map_add]
    exact (Nat.mul_le_mul_left _ (Polynomial.natDegree_add_le _ _)).trans
      (by rcases le_total ((restrictLine u v p).natDegree) ((restrictLine u v q).natDegree) with h | h
          · simpa only [max_eq_right h] using hq
          · simpa only [max_eq_left h] using hp)
  | monomial d c hd =>
    rw [restrictLine,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hnat : (∏ i : Fin 5, (lineCoords (R := R) u v i) ^ d i).natDegree ≤ d v := by
      calc _ ≤ ∑ i : Fin 5, ((lineCoords (R := R) u v i) ^ d i).natDegree :=
             Polynomial.natDegree_prod_le _ _
           _ ≤ ∑ i : Fin 5, (if i = v then d i else 0) := by
             apply Finset.sum_le_sum
             intro i _
             by_cases h : i = v
             · subst i
               simp only [lineCoords,↓reduceIte]
               exact (Polynomial.natDegree_pow_le (p := Polynomial.X) (n := d v)).trans
                 (by grw [Polynomial.natDegree_X_le]; simp)
             · rw [ite_eq_right_iff.mpr (fun hi => (h hi).elim)]
               by_cases hu : i = u
               · subst i
                 simp [lineCoords,h]
               · by_cases h0 : d i = 0 <;> simp [lineCoords,h,hu,h0]
           _ = d v := by simp
    have hsum : ∑ i : Fin 5, d i * geometricWeight i = 6 := by
      rw [Finsupp.weight_apply,Finsupp.sum_fintype d (fun i c => c • geometricWeight i) (fun _ => zero_nsmul _)] at hd
      simpa [smul_eq_mul] using hd
    have hv : d v * geometricWeight v ≤ 6 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun i => d i * geometricWeight i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    grw [Polynomial.natDegree_mul_le,Polynomial.natDegree_C,zero_add,hnat]
    exact (Nat.mul_comm _ _).trans_le hv
end

section Roots
open Polynomial
variable {R K L : Type} [CommRing R]
  [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]

/-- Full degree and separability on a specialized fiber force the same number of
distinct roots over any algebraically closed field containing the coefficient ring. -/
theorem generic_simple_roots (σ : R →+* K) (ι : R →+* L) (hι : Function.Injective ι)
    (p : Polynomial R) (n : ℕ) (hn : 0 < n) (hd : p.natDegree ≤ n)
    (hseed : p.map σ = Polynomial.X ^ n - Polynomial.C (-1)) :
    (p.map ι).Separable ∧ Nat.card {a : L // (p.map ι).IsRoot a} = n := by
  classical
  have hs : (p.map σ).natDegree = n := by rw [hseed,natDegree_X_pow_sub_C]
  have hr : p.natDegree = n := le_antisymm hd (hs ▸ natDegree_map_le)
  have hl : (p.map ι).natDegree = n := (natDegree_map_eq_of_injective hι p).trans hr
  have hs' : (p.derivative.map σ).natDegree = n - 1 := by rw [← derivative_map,natDegree_derivative,hs]
  have hl' : (p.derivative.map ι).natDegree = n - 1 := by rw [← derivative_map,natDegree_derivative,hl]
  have hsep : (p.map σ).Separable := by
    rw [hseed]
    exact separable_X_pow_sub_C (-1) (by exact_mod_cast hn.ne') (by simp)
  have hrn : resultant p p.derivative n (n-1) ≠ 0 := by
    intro h
    have h' := congrArg σ h
    rw [← resultant_map_map,map_zero,← hs',← hs] at h'
    exact (resultant_eq_zero_iff.mp h').2 (by rwa [← derivative_map,← separable_def])
  have hp : p.map ι ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at hl
    omega
  have hsepl : (p.map ι).Separable := by
    change IsCoprime _ _
    by_contra hc
    have h' := resultant_eq_zero_iff.mpr ⟨Or.inl hp,hc⟩
    rw [derivative_map,natDegree_map_eq_of_injective hι,hr,hl',resultant_map_map] at h'
    exact hrn (hι (h'.trans (map_zero ι).symm))
  let e : {a : L // (p.map ι).IsRoot a} ≃ {a : L // a ∈ (p.map ι).roots.toFinset} :=
    Equiv.subtypeEquivRight fun a => by rw [Multiset.mem_toFinset,Polynomial.mem_roots hp]
  refine ⟨hsepl,?_⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (nodup_roots hsepl),IsAlgClosed.card_roots_eq_natDegree,hl]
end Roots

section Family
open MvPolynomial
open CycleQ2FermatSymbolDetector (fermatPolynomial)
variable {R K L : Type} [CommRing R]
  [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]

/-- Over the geometric generic field, the restrictions to the two fixed coordinate
lines have six and three distinct roots in their normalized charts. -/
theorem generic_fixed_line_roots (σ : R →+* K) (ι : R →+* L) (hι : Function.Injective ι)
    (f : MvPolynomial (Fin 5) R) (hf : f.IsWeightedHomogeneous geometricWeight 6)
    (hseed : MvPolynomial.map σ f = fermatPolynomial K) :
    ((restrictLine 0 1 (MvPolynomial.map ι f)).Separable ∧
      Nat.card {a : L // (restrictLine 0 1 (MvPolynomial.map ι f)).IsRoot a} = 6) ∧
    ((restrictLine 3 4 (MvPolynomial.map ι f)).Separable ∧
      Nat.card {a : L // (restrictLine 3 4 (MvPolynomial.map ι f)).IsRoot a} = 3) := by
  rw [← restrictLine_map,← restrictLine_map]
  constructor
  · apply generic_simple_roots σ ι hι _ _ (by decide)
    · simpa [geometricWeight] using line_degree 0 1 f hf
    · rw [restrictLine_map,hseed]
      simp [fermatPolynomial,restrictLine,lineCoords,add_comm]
  · apply generic_simple_roots σ ι hι _ _ (by decide)
    · have h := line_degree 3 4 f hf
      simp [geometricWeight] at h
      omega
    · rw [restrictLine_map,hseed]
      simp [fermatPolynomial,restrictLine,lineCoords,add_comm]
end Family

section Charts
open MvPolynomial
variable {P Q : k → Prop}

private theorem eval_restrictLine (u v : Fin 5) (a : k) (f : MvPolynomial (Fin 5) k) :
    (restrictLine u v f).eval a = eval (fun i => if i = v then a else if i = u then 1 else 0) f := by
  change ((Polynomial.evalRingHom a).comp (restrictLine u v)) f = _
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [restrictLine]
  · intro i
    by_cases h : i = v
    · simp [restrictLine,lineCoords,h]
    · by_cases h' : i = u
      · subst i
        simp [restrictLine,lineCoords,h]
      · simp [restrictLine,lineCoords,h,h']

abbrev RootLabel (f : MvPolynomial (Fin 5) k) :=
  {a : k // (restrictLine 0 1 f).IsRoot a} ⊕ {a : k // (restrictLine 3 4 f).IsRoot a}

private theorem eval_rescale (f : MvPolynomial (Fin 5) k) (hf : f.IsWeightedHomogeneous geometricWeight 6)
    (u : k) (x : Fin 5 → k) : eval (rescale u x) f = u^6 * eval x f := by
  exact CycleQ2DoublePoleWeights.eval_scale hf u x

private theorem eval_representative_left (f : MvPolynomial (Fin 5) k) (a : k) :
    (restrictLine 0 1 f).eval a = eval ![1,a,0,0,0] f := by
  rw [eval_restrictLine]
  congr 2
  funext i
  fin_cases i <;> rfl

private theorem eval_representative_right (f : MvPolynomial (Fin 5) k) (a : k) :
    (restrictLine 3 4 f).eval a = eval ![0,0,0,1,a] f := by
  rw [eval_restrictLine]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem representative_on_sextic (f : MvPolynomial (Fin 5) k) (a : RootLabel f) :
    eval (representative a) f = 0 := by
  cases a with
  | inl a => exact (eval_representative_left f a).symm.trans a.property
  | inr a => exact (eval_representative_right f a).symm.trans a.property

theorem representative_fixed (z : k) (hz : IsPrimitiveRoot z 3) (a : {a // P a} ⊕ {a // Q a}) :
    FixedCoordinates z (representative a) := by
  rw [fixed_iff z hz]
  cases a <;> simp [representative]

private theorem not_axis [IsAlgClosed k] (f : MvPolynomial (Fin 5) k)
    (hf : f.IsWeightedHomogeneous geometricWeight 6) (x : Fin 5 → k)
    (hx : x ≠ 0) (hF : eval x f = 0) (j : Fin 5)
    (hj : eval (Pi.single j 1) f ≠ 0) (h : ∀ i, i ≠ j → x i = 0) : False := by
  have hne : x j ≠ 0 := by
    intro e
    apply hx
    funext i
    rcases eq_or_ne i j with rfl | hi
    · exact e
    · exact h i hi
  have hpos : 0 < geometricWeight j := by fin_cases j <;> decide
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (x j) hpos
  have hu0 : u ≠ 0 := by
    intro e
    exact hne (by simpa [e,zero_pow hpos.ne'] using hu.symm)
  have ex : x = rescale u (Pi.single j 1) := by
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp [rescale,hu]
    · simp [rescale,Pi.single_eq_of_ne hi,h i hi]
  rw [ex,eval_rescale f hf] at hF
  exact (mul_ne_zero (pow_ne_zero _ hu0) hj) hF

/-- Nonzero fixed coordinates on a sextic avoiding the coordinate axes have
a unique representative on one of the two normalized lines. -/
theorem normal_forms [IsAlgClosed k] (z : k) (hz : IsPrimitiveRoot z 3)
    (f : MvPolynomial (Fin 5) k) (hf : f.IsWeightedHomogeneous geometricWeight 6)
    (axis : ∀ j : Fin 5, eval (Pi.single j 1) f ≠ 0)
    (x : Fin 5 → k) (hx : x ≠ 0) (hF : eval x f = 0) :
    FixedCoordinates z x ↔ ∃! a : RootLabel f, ∃ u : k, u ≠ 0 ∧ x = rescale u (representative a) := by
  constructor
  · intro h
    suffices H : ∃ (a : RootLabel f) (u : k), u ≠ 0 ∧ x = rescale u (representative a) by
      obtain ⟨a,u,hu,H⟩ := H
      exact ⟨a,⟨u,hu,H⟩,fun b ⟨v,hv,hv'⟩ => label_unique hv hu b a (hv'.symm.trans H)⟩
    rcases (fixed_iff z hz x).mp h with ⟨h2,h3,h4⟩ | ⟨h0,h1,h3,h4⟩ | ⟨h0,h1,h2⟩
    · have h0 : x 0 ≠ 0 := by
        intro e
        apply not_axis f hf x hx hF 1 (axis 1)
        intro i hi
        fin_cases i <;> first | assumption | exact (hi rfl).elim
      let a := x 1 / x 0
      have ex : x = rescale (x 0) ![1,a,0,0,0] := by
        funext i
        fin_cases i <;> simp [rescale,geometricWeight,h2,h3,h4,a]
        field_simp
      have hr : (restrictLine 0 1 f).IsRoot a := by
        rw [ex,eval_rescale f hf] at hF
        exact (eval_representative_left f a).trans ((mul_eq_zero.mp hF).resolve_left (pow_ne_zero _ h0))
      exact ⟨.inl ⟨a,hr⟩,x 0,h0,ex⟩
    · exfalso
      apply not_axis f hf x hx hF 2 (axis 2)
      intro i hi
      fin_cases i <;> first | assumption | exact (hi rfl).elim
    · have h3 : x 3 ≠ 0 := by
        intro e
        apply not_axis f hf x hx hF 4 (axis 4)
        intro i hi
        fin_cases i <;> first | assumption | exact (hi rfl).elim
      let b := x 4 / (x 3)^2
      have ex : x = rescale (x 3) ![0,0,0,1,b] := by
        funext i
        fin_cases i <;> simp [rescale,geometricWeight,h0,h1,h2,b]
        field_simp
      have hr : (restrictLine 3 4 f).IsRoot b := by
        rw [ex,eval_rescale f hf] at hF
        exact (eval_representative_right f b).trans ((mul_eq_zero.mp hF).resolve_left (pow_ne_zero _ h3))
      exact ⟨.inr ⟨b,hr⟩,x 3,h3,ex⟩
  · rintro ⟨a,⟨u,hu,rfl⟩,_⟩
    rw [fixed_iff z hz]
    cases a <;> simp [rescale,representative,geometricWeight]

/-- The differential of the family equation along its one moving line coordinate. -/
private theorem derivative_restrictLine (u v : Fin 5) (f : MvPolynomial (Fin 5) k) :
    (restrictLine u v f).derivative = restrictLine u v (pderiv v f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp [restrictLine]
  | add p q hp hq => simp [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.derivative_mul,pderiv_mul,map_add,map_mul,map_mul,hp]
    by_cases h : i = v
    · subst i
      simp [restrictLine,lineCoords]
    · by_cases e : i = u
      · subst i
        simp [restrictLine,lineCoords,h]
      · simp [restrictLine,lineCoords,h,e]

private theorem root_derivative_ne_zero {p : Polynomial k} (hsep : p.Separable) {a : k} (ha : p.IsRoot a) :
    p.derivative.eval a ≠ 0 := by
  intro h
  obtain ⟨b,c,hbc⟩ := hsep
  have e := congrArg (Polynomial.eval a) hbc
  change p.eval a = 0 at ha
  simp [Polynomial.eval_add,Polynomial.eval_mul,ha,h] at e

/-- A tangent vector on the anchor chart satisfies the linearized sextic equation.
The second hypothesis says the diagonal action fixes that vector after normalizing
the anchor. For a simple fixed-line root the vector vanishes. -/
theorem fixed_tangent_zero (z : k) (hz : IsPrimitiveRoot z 3) (f : MvPolynomial (Fin 5) k)
    (h6 : (restrictLine 0 1 f).Separable) (h3 : (restrictLine 3 4 f).Separable)
    (a : RootLabel f) (v : Fin 5 → k) :
    let i : Fin 5 := a.elim (fun _ => 0) (fun _ => 3)
    v i = 0 →
      (∀ j, physical z j * v j = physical z i ^ geometricWeight j * v j) →
      ∑ j, eval (representative a) (pderiv j f) * v j = 0 → v = 0 := by
  have h1 : z ≠ 1 := hz.ne_one (by decide)
  have h2 : z^2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have h21 : z^2 ≠ z := by
    intro e
    apply h1
    exact mul_right_cancel₀ (hz.ne_zero (by decide)) (by simpa [pow_two] using e : z * z = 1 * z)
  have h4 : (z^2)^2 = z := by
    calc (z^2)^2 = z^3*z := by ring
         _ = z := by rw [hz.pow_eq_one,one_mul]
  cases a with
  | inl t =>
    dsimp only [Sum.elim]
    intro h0 h hlin
    change v 0 = 0 at h0
    have v2 := vanish (a := z) (b := z^2) (x := v 2) (by simpa [physical,geometricWeight] using h 2) h21.symm
    have v3 := vanish (a := 1) (b := z^2) (x := v 3) (by simpa [physical,geometricWeight] using h 3) h2.symm
    have v4 := vanish (a := 1) (b := z) (x := v 4) (by simpa [physical,geometricWeight,h4] using h 4) h1.symm
    have hn := root_derivative_ne_zero h6 t.property
    rw [derivative_restrictLine,eval_representative_left] at hn
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.reduceSucc,h0,v2,v3,v4,mul_zero,add_zero,zero_add] at hlin
    have v1 : v 1 = 0 := (mul_eq_zero.mp hlin).resolve_left hn
    funext j
    fin_cases j <;> assumption
  | inr t =>
    dsimp only [Sum.elim]
    intro h3v h hlin
    change v 3 = 0 at h3v
    have v0 := vanish (a := z^2) (b := 1) (x := v 0) (by simpa [physical,geometricWeight] using h 0) h2
    have v1 := vanish (a := z^2) (b := 1) (x := v 1) (by simpa [physical,geometricWeight] using h 1) h2
    have v2 := vanish (a := z) (b := 1) (x := v 2) (by simpa [physical,geometricWeight] using h 2) h1
    have hn := root_derivative_ne_zero h3 t.property
    rw [derivative_restrictLine,eval_representative_right] at hn
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.reduceSucc,v0,v1,v2,h3v,mul_zero,add_zero,zero_add] at hlin
    have v4 : v 4 = 0 := (mul_eq_zero.mp hlin).resolve_left hn
    funext j
    fin_cases j <;> assumption

end Charts

section Generic
open MvPolynomial
open CycleQ2FermatSymbolDetector (fermatPolynomial)
variable {R K L : Type} [CommRing R] [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]

private theorem eval_axis_map {S : Type} [CommRing S] (σ : R →+* S) (i : Fin 5)
    (f : MvPolynomial (Fin 5) R) :
    eval (Pi.single i 1) (MvPolynomial.map σ f) = σ (eval (Pi.single i 1) f) := by
  rw [MvPolynomial.map_eval]
  congr 2
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h,Function.comp_apply]

/-- Nine nonzero fixed orbits, indexed by normalized roots on the two lines. -/
def NineFixedOrbits (z : L) (F : MvPolynomial (Fin 5) L) : Prop :=
    Nat.card (RootLabel F) = 9 ∧
      (∀ a : RootLabel F, representative a ≠ 0 ∧ FixedCoordinates z (representative a) ∧
        eval (representative a) F = 0 ∧
        ∀ v : Fin 5 → L,
          let i : Fin 5 := a.elim (fun _ => 0) (fun _ => 3)
          v i = 0 → (∀ j, physical z j * v j = physical z i ^ geometricWeight j * v j) →
          ∑ j, eval (representative a) (pderiv j F) * v j = 0 → v = 0) ∧
      ∀ x : Fin 5 → L, x ≠ 0 → eval x F = 0 → (FixedCoordinates z x ↔
        ∃! a : RootLabel F, ∃ u : L, u ≠ 0 ∧ x = rescale u (representative a))

/-- The labels classify fixed nonzero homogeneous coordinates up to weighted scaling,
including uniqueness, for any geometric fiber obtained by injecting the integral
coefficients of a family with the given Fermat specialization. -/
theorem nine_fixed (σ : R →+* K) (ι : R →+* L) (hι : Function.Injective ι)
    (f : MvPolynomial (Fin 5) R) (hf : f.IsWeightedHomogeneous geometricWeight 6)
    (hseed : MvPolynomial.map σ f = fermatPolynomial K) (z : L) (hz : IsPrimitiveRoot z 3) :
    NineFixedOrbits z (MvPolynomial.map ι f) := by
  let F := MvPolynomial.map ι f
  have hh : F.IsWeightedHomogeneous geometricWeight 6 := by
    intro d hd
    apply hf
    intro h
    apply hd
    simp [F,MvPolynomial.coeff_map,h]
  have ha (j : Fin 5) : eval (Pi.single j 1) F ≠ 0 := by
    have hs : eval (Pi.single j 1) (MvPolynomial.map σ f) = 1 := by
      rw [hseed]
      fin_cases j <;> norm_num [fermatPolynomial,Pi.single_apply,Fin.ext_iff]
    change eval (Pi.single j 1) (MvPolynomial.map ι f) ≠ 0
    rw [eval_axis_map]
    intro h
    have he := hι (h.trans (map_zero ι).symm)
    rw [eval_axis_map,he,map_zero] at hs
    exact zero_ne_one hs
  obtain ⟨⟨s6,h6⟩,s3,h3⟩ := generic_fixed_line_roots σ ι hι f hf hseed
  refine ⟨?_,?_,fun x hx hF => normal_forms z hz F hh ha x hx hF⟩
  · let := Nat.finite_of_card_ne_zero (h6.trans_ne (by decide))
    let := Nat.finite_of_card_ne_zero (h3.trans_ne (by decide))
    change Nat.card (RootLabel (MvPolynomial.map ι f)) = 9
    rw [RootLabel,Nat.card_sum,h6,h3]
  · intro a
    refine ⟨?_,representative_fixed z hz a,representative_on_sextic F a,fixed_tangent_zero z hz F s6 s3 a⟩
    cases a with
    | inl a =>
        intro h
        simpa [representative] using congrFun h 0
    | inr a =>
        intro h
        simpa [representative] using congrFun h 3
end Generic

section Monic
open MvPolynomial
open CycleQ2GenericSexticGradient (universalF universalF_seed)
open CycleQ2MonicFermatCoefficientOpen (Parameters GenericCoefficients rawToMonic fermatPoint
  fermat_factor genericCoefficientMap)
open CycleQ2UniversalPoleFrame (equation)
open CycleQ2FermatSymbolDetector (fermatPolynomial)
open CycleQ2IncidenceNormalForm
open CycleQ2GeometricIncidenceProj (geometricWeight homogeneous_of_character)

/-- Fixed points on the precise generic monic polynomial used by the residue frame. -/
theorem monic_fixed_orbits {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    (ι : GenericCoefficients →+* L) (z : L) (hz : IsPrimitiveRoot z 3) :
    NineFixedOrbits z (MvPolynomial.map ι (equation genericCoefficientMap)) := by
  let f := equation rawToMonic
  have hf : f.IsWeightedHomogeneous geometricWeight 6 := by
    dsimp only [f,equation]
    rw [universalF,map_fullInvariantPolynomial]
    exact homogeneous_of_character (fullInvariantPolynomial_homogeneous 6 _)
  have hseed : MvPolynomial.map fermatPoint f = fermatPolynomial ℂ := by
    rw [show f = MvPolynomial.map rawToMonic universalF from rfl,MvPolynomial.map_map,fermat_factor]
    exact universalF_seed
  have h := nine_fixed fermatPoint (ι.comp (algebraMap Parameters GenericCoefficients))
    (ι.injective.comp (IsFractionRing.injective Parameters GenericCoefficients)) f hf hseed z hz
  have eq : MvPolynomial.map (algebraMap Parameters GenericCoefficients) f = equation genericCoefficientMap := by
    rw [show f = MvPolynomial.map rawToMonic universalF from rfl,MvPolynomial.map_map]
    rfl
  rwa [← MvPolynomial.map_map,eq] at h
end Monic

end CycleQ2FixedCoordinateLocus
end
#print axioms CycleQ2FixedCoordinateLocus.nine_fixed
#print axioms CycleQ2FixedCoordinateLocus.monic_fixed_orbits
#print axioms CycleQ2FixedCoordinateLocus.fixed_tangent_zero
