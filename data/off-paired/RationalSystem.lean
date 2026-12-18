import Proposal.Dehomogenize
import Proposal.ConeTest

/-!
# The parameter system on actual rational forms

Work modulo the sum of the images of the four inverse-square-root
derivatives. This is a space of classes of rational functions.
Commuting the parameter operators with the spatial operators gives
the connection on the quotient.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.RationalSystem

open MvPolynomial DoubleOctic.Euler DoubleOctic.Twist DoubleOctic.SeedRelation
  DoubleOctic.Directions TwistedDeRham Moments

variable (K : Type) {F : Type*} [Field K] [Field F] [Algebra (Poly K) F]
    [IsFractionRing (Poly K) F] [Algebra K F] [IsScalarTower K (Poly K) F]

omit [IsFractionRing (Poly K) F] in
theorem smul (c : K) (y : F) : c • y = inc F c * y := by
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply K (Poly K) F]
  rfl

def images (H : F) : Submodule K F where
  carrier := {y | Exact K H y}
  add_mem' := fun hx hy => hx.add hy
  zero_mem' := twistedExact_zero
  smul_mem' := fun c y hy => by rw [smul]; exact Exact.mul hy _

abbrev Classes (H : F) := F ⧸ images K H

def connection (H : F) (D : Derivation ℤ K K) : Classes K H →+ Classes K H :=
  QuotientAddGroup.map (images K H).toAddSubgroup (images K H).toAddSubgroup
    (op (1 / 2 : ℚ) H (param F D)) (fun _ hx => hx.apply _ (param_dx D))

theorem conn_mk (H : F) (D : Derivation ℤ K K) (y : F) :
    connection K H D ((images K H).mkQ y) = (images K H).mkQ (op (1 / 2 : ℚ) H (param F D) y) := rfl

theorem conn_rule (H : F) (D : Derivation ℤ K K) (c : K) (y : Classes K H) :
    connection K H D (c • y) = D c • y + c • connection K H D y := by
  induction y using Submodule.Quotient.induction_on with
  | _ z =>
    change connection K H D (c • (images K H).mkQ z) =
      D c • (images K H).mkQ z + c • connection K H D ((images K H).mkQ z)
    rw [← map_smul,conn_mk,conn_mk,← map_smul,← map_smul,← map_add]
    apply congrArg
    rw [smul,op_mul,smul,smul]
    simp only [inc,RingHom.comp_apply,param_map,vertical_C]

variable {K} [CharZero F] (F)

def moment (t : Col → K) (e : Lat) : Classes K (den K F t) :=
  (images K (den K F t)).mkQ (Symbol.value (x K F) (den K F t) e)

theorem equation {t : Col → K} (ht : family t ≠ 0) (i : Fin 4) :
    Eqn t (moment F t) (fun e => e i) := by
  intro e _
  let H := den K F t
  let v := Symbol.value (x K F) H
  have hh : H ≠ 0 := den_ne _ _ ht
  have he :
      ((e i : K) • v e + ∑ j, ((col j i : K) * t j) • v (e+col j)) =
      op (1 / 2 : ℚ) H (dx K F i) (x K F i * v e) := by
    unfold v
    rw [Symbol.spatial _ (x_ne K F) i (dx_x K F i) hh]
    rw [smul, map_intCast]
    unfold H
    rw [log_den,Finset.mul_sum,Finset.sum_mul,Finset.sum_div,sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul, map_mul,map_intCast,Symbol.value_shift (x_ne K F) hh]
    ring
  have hq : (images K H).mkQ (op (1 / 2 : ℚ) H (dx K F i) (x K F i * v e)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (twistedExact_one i _)
  rw [← he,map_add,map_smul,map_sum] at hq
  simp only [map_smul] at hq
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right hq

omit [Algebra K F] [IsScalarTower K (Poly K) F] in
theorem monomial_step {t : Parameters Col K} (ht : family t.t ≠ 0) (j : Col) (e : Lat) :
    op (1 / 2 : ℚ) (den K F t.t) (param F (t.D j)) (Symbol.value (x K F) (den K F t.t) e) =
      Symbol.value (x K F) (den K F t.t) (e+col j) := by
  apply Symbol.parameter _ (x_ne K F) (param_x K F _) (den_ne K F ht)
  exact param_den K F _ _ _ (by intro i; rw [t.on_t]; by_cases h : j=i <;> simp [h])

def system (t : Parameters Col K) (ht : family t.t ≠ 0) :
    System columns t (Classes K (den K F t.t)) where
  m := moment F t.t
  euler := (four_eqns (equation F ht)).euler
  nabla j := connection K _ (t.D j)
  leibniz j := conn_rule K _ (t.D j)
  step j e _ := by
    change connection K (den K F t.t) (t.D j) (moment F t.t e) =
      moment F t.t (e + col j)
    rw [moment,conn_mk,monomial_step F ht,moment]

section Seed

variable {t : Parameters Col K} {G : P K}

def volume (K : Type) [Field K] := ∏ i : Fin 4, (X i : Poly K)

theorem volume_ne (K : Type) [Field K] : volume K ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i

theorem seed_sum (hg : Seed t.t G) :
    (∑ n ∈ G.support, G.coeff n • Symbol.value (x K F) (den K F t.t) (lat n)) =
      (Symbol.factor 2 : F) * (algebraMap (Poly K) F (affine G) /
        algebraMap (Poly K) F (volume K) / den K F t.t ^ 2) := by
  conv_rhs => rw [G.as_sum,map_sum,map_sum,Finset.sum_div,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hd : weight deg n = 30 := hg.deg30 (mem_support_iff.mp hn)
  rw [deg_exp] at hd
  have hp : Symbol.pole (lat n) = 2 := by rw [Symbol.pole,hd]; decide
  have hv : algebraMap (Poly K) F (volume K) = Symbol.mon (x K F) 1 := by
    rw [volume,map_prod,Symbol.mon_one]
    rfl
  rw [smul,Symbol.value,hp,Symbol.mon_sub (x_ne K F),mono_image,hv,zpow_neg,
    show (den K F t.t) ^ (2 : ℤ) = (den K F t.t)^2 from zpow_natCast _ 2]
  ring

theorem seed_relation (hg : Seed t.t G)
    (hr : Exact K (den K F t.t) (algebraMap (Poly K) F (affine G) /
      algebraMap (Poly K) F (volume K) / den K F t.t ^ 2)) :
    ∑ n ∈ G.support, G.coeff n • moment F t.t (lat n) = 0 := by
  have h : (images K (den K F t.t)).mkQ
      (∑ n ∈ G.support, G.coeff n • Symbol.value (x K F) (den K F t.t) (lat n)) = 0 := by
    rw [seed_sum F hg]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact hr.scale _ (fun _ => DoubleOctic.Differential.rat_zero _ _)
  simpa only [moment,map_sum,map_smul] using h

theorem shifted {n : Exp} (h : weight diff n = 0) (hd : weight deg n = 12)
    (hp : Finsupp.weight parity n = 1) :
    valid (lat n+1) ∧ interior (lat n+1) ∧ Symbol.pole (lat n+1) = 1 := by
  rw [deg_exp] at hd
  rw [parity_exp] at hp
  have hpar : (n 1+n 2)%2 = 1 := by rw [← ZMod.val_natCast,hp]; rfl
  have he : wt (lat n+1) = 18 := by rw [wt_add,hd]; rfl
  refine ⟨⟨by rw [he]; decide,?_⟩,?_,by rw [Symbol.pole,he]; decide⟩
  · change ((n 1 : ℤ)+1+(n 2+1))%2 = 1
    omega
  · intro i
    rw [facet_add,facet_lat (diff_iff.mp h)]
    have hh : facet 1 i = 1 := by fin_cases i <;> rfl
    rw [hh]
    omega

variable [CharZero K] [Algebra (MvPolynomial Col ℚ) K] [IsFractionRing (MvPolynomial Col ℚ) K]

theorem from_seed (ht : ∀ i, t.t i = algebraMap (MvPolynomial Col ℚ) K (X i))
    (hg : Seed t.t G) (hne : family t.t ≠ 0)
    (hr : Exact K (den K F t.t) (algebraMap (Poly K) F (affine G) /
      algebraMap (Poly K) F (volume K) / den K F t.t ^ 2))
    {n : Exp} (h : weight diff n = 0) (hd : weight deg n = 12)
    (hp : Finsupp.weight parity n = 1) :
    Exact K (den K F t.t) (-(algebraMap (Poly K) F (affine (monomial n 1)) / den K F t.t)) := by
  obtain ⟨hv,hi,hj⟩ := shifted h hd hp
  have hc : moment F t.t (lat n+1) = 0 :=
    hg.force (system F t hne) ht (four_eqns (equation F hne)) (seed_relation F hg hr) _ hv hi
  have hx : Exact K (den K F t.t) (Symbol.value (x K F) (den K F t.t) (lat n+1)) :=
    (Submodule.Quotient.mk_eq_zero _).mp hc
  have h' := hx.scale (2 : F) (fun i => by simpa using (dx K F i).map_natCast 2)
  rw [Symbol.value,hj,add_sub_cancel_right,zpow_neg_one] at h'
  have hf : (Symbol.factor 1 : F) = -(1/2) := by
    norm_num [Symbol.factor, TwistedDeRham.rise]
  rw [mono_image,map_one,one_mul]
  convert h' using 1
  rw [hf]
  ring

open ResidueCalculus DoubleOctic.Differential

/-- The coordinate differential operators on the universal coefficient field. -/
def parameters (K : Type) [Field K] [Algebra (MvPolynomial Col ℚ) K]
    [IsFractionRing (MvPolynomial Col ℚ) K] : Parameters Col K where
  t := variableAt K
  D i := extendRingDerivation (integerPartial i (R := ℚ))
  comm i j := extendRingDerivation_commute _ _ (integerPartials_commute i j)
  on_t i j := by
    refine (extendRingDerivation_apply (L := K) (integerPartial i (R := ℚ)) (X j)).trans ?_
    change algebraMap (MvPolynomial Col ℚ) K (pderiv i (X j)) = _
    by_cases h : i = j
    · subst j; rw [pderiv_X_self,map_one,ite_eq_left rfl]
    · rw [pderiv_X_of_ne (Ne.symm h),map_zero,ite_eq_right h]

omit [CharZero K] in
theorem universal_ne (K : Type) [Field K] [Algebra (MvPolynomial Col ℚ) K]
    [IsFractionRing (MvPolynomial Col ℚ) K] :
    family (variableAt K) ≠ 0 := by
  let i := pivot 0
  intro hz
  have h := assemble_coeff (variableAt (ι := Col) K) i
  rw [show assemble 12 3 0 (variableAt K) = 0 from hz] at h
  exact ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial Col ℚ) K)).mpr
    (X_ne_zero i)) h.symm

theorem generic (hg : Seed (variableAt K) G)
    (hr : Exact K (den K F (variableAt K)) (algebraMap (Poly K) F (affine G) /
      algebraMap (Poly K) F (volume K) / den K F (variableAt K) ^ 2))
    {n : Exp} (h : weight diff n = 0) (hd : weight deg n = 12)
    (hp : Finsupp.weight parity n = 1) :
    Exact K (den K F (variableAt K))
      (-(algebraMap (Poly K) F (affine (monomial n 1)) / den K F (variableAt K))) :=
  from_seed F (t := parameters K) (fun _ => rfl) hg (universal_ne K) hr h hd hp

end Seed

end OffPaired.RationalSystem
