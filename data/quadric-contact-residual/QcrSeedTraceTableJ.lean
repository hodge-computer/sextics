import Proposal.QcrSeedTraceKernelCert

/-!
The Jacobian table is identified using its cyclic column recurrence. A
homogeneous ideal-membership certificate identifies the column at the unit;
the remaining columns follow by induction along the certified monomial basis.
All finite arithmetic certificates are checked by the kernel.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1200

noncomputable section

namespace QcrSeedTraceSealed28
export QcrSeedTraceKernelCert (functionFieldMatrix)
end QcrSeedTraceSealed28

namespace QcrSeedTraceTableJ

open QcrTraceFormInstance QcrSeedSpecialization QcrSeedTraceBinding QcrSeedTraceFinal
open QcrSeedTraceComplete QcrSeedTraceTheorem QcrSeedTraceCert28
open QcrSeedTraceKernelData QcrSeedTraceKernelCert QcrSeedTraceKernelCert.Model
open QcrSeedRegularPair QcrSeedTraceST MvPolynomial
open QcrSeedRegularPair.BinaryPacked
open scoped BigOperators Matrix

-- Match forces the kernel to share a computed natural before reusing it.
private def withNat {α : Sort _} (v : ℕ) (f : ℕ → α) : α :=
  match v with
  | 0 => f 0
  | n + 1 => f (n + 1)

private theorem withNat_eq {α : Sort _} (v : ℕ) (f : ℕ → α) : withNat v f = f v := by
  cases v <;> rfl

-- Compact packed geometry table for the 80 basis monomials.
private def geometryData : ℕ :=
  nat_lit 0x4f0000024f000020cf0000224d000040cd0000424b000060cb0002014f00020248000220c800022246000240c60004014800040243000420c3000440c1000601430006023f000620bf0008013f002001cf0020023b002020bb00202239002040b900204237002060b70022013b00220234002220b400222232002240b2002401340024022f002420af0026012f004001bb0040022b004020ab00402229004040a900404227004060a70042012b00420224004220a400422222004240a2004401240044021f0044209f0046011f006001ab0060021b0060209b00602219006040990062011b0062021600622096006401160080019b00800212008020920080221000804090008201120082020d0082208d0084010d00a0019200a0020900a0208900a2010900c0018900c0020500c0208500c2010500e0018501000181

private def gCode (i : ℕ) : ℕ := (geometryData >>> (32 * i)) &&& 0xffffffff
private def gParent (i : ℕ) : ℕ := gCode i &&& 127
private def gCoord (i : ℕ) : ℕ := (gCode i >>> 7) &&& 3
private def gExp (i j : ℕ) : ℕ := (gCode i >>> (9 + 4 * j)) &&& 15
private def gDeg (i : ℕ) : ℕ := gExp i 0 + gExp i 1 + gExp i 2 + gExp i 3
private def basisCode11 (i : ℕ) : ℕ := 121 * (gExp i 0 + 11 * (gExp i 1 + 11 * gExp i 3))

private theorem geometry_check : ∀ i : Fin 80,
    gParent i.val = (parent i).val ∧ gCoord i.val = (coordinate i).val ∧
      gDeg i.val ≤ 10 ∧ ∀ j : Fin 4, gExp i.val j.val = exponent i j := by
  decide +kernel

private theorem gParent_eq (i : Fin 80) : gParent i.val = (parent i).val := (geometry_check i).1
private theorem gCoord_eq (i : Fin 80) : gCoord i.val = (coordinate i).val := (geometry_check i).2.1
private theorem gDeg_le (i : Fin 80) : gDeg i.val ≤ 10 := (geometry_check i).2.2.1
private theorem gExp_eq (i : Fin 80) (j : Fin 4) : gExp i.val j.val = exponent i j :=
  (geometry_check i).2.2.2 j

/-! ### Kronecker substitution for homogeneous degree-10 identities -/

private def w11 (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 11
  | 2 => 121
  | 3 => 1331
  | 4 => 0
  | _ => 14641

private def exponent11 (e : Fin 6 →₀ ℕ) : ℕ :=
  e 0 + 11 * (e 1 + 11 * (e 2 + 11 * (e 3 + 11 * e 5)))

private def kron11 (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 6) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval (fun i => Polynomial.X ^ w11 i)

private theorem kron11_X {R : Type*} [CommSemiring R] (i : Fin 6) :
    kron11 R (X i) = Polynomial.X ^ w11 i := by
  simp only [kron11, MvPolynomial.aeval_X]

private theorem kron11_C {R : Type*} [CommSemiring R] (c : R) :
    kron11 R (C c) = Polynomial.C c := by
  simp only [kron11, MvPolynomial.aeval_C]; rfl

private theorem w11_0 : w11 0 = 1 := rfl
private theorem w11_1 : w11 1 = 11 := rfl
private theorem w11_2 : w11 2 = 121 := rfl
private theorem w11_3 : w11 3 = 1331 := rfl
private theorem w11_4 : w11 4 = 0 := rfl
private theorem w11_5 : w11 5 = 14641 := rfl

private theorem kron11_monomial {R : Type*} [CommSemiring R]
    (e : Fin 6 →₀ ℕ) (c : R) :
    kron11 R (monomial e c) = Polynomial.monomial (exponent11 e) c := by
  rw [kron11, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Fin.prod_univ_six, w11_0, w11_1, w11_2, w11_3, w11_4, w11_5,
    ← Polynomial.C_mul_X_pow_eq_monomial, ← pow_mul, ← pow_add,
    zero_mul, pow_zero, mul_one]
  congr 2
  dsimp only [exponent11]
  have h1 : ∀ a b c d f : ℕ,
      1 * a + 11 * b + 121 * c + 1331 * d + 14641 * f =
        a + 11 * (b + 11 * (c + 11 * (d + 11 * f))) := by
    intro a b c d f; ring
  exact h1 _ _ _ _ _

private theorem radix11 {a b c d : ℕ} (ha : a < 11) (hb : b < 11)
    (h : a + 11 * c = b + 11 * d) : a = b ∧ c = d := by
  have hm := congrArg (· % 11) h
  have hd := congrArg (· / 11) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_left _ _ (by decide : 0 < 11), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
    Nat.zero_add] at hm hd
  exact ⟨hm, hd⟩

private theorem fin_lt11 {D : ℕ} (hD : D ≤ 10) {a : Fin 6 →₀ ℕ}
    (ha : ∑ i : Fin 6, a i = D) (k : Fin 6) : a k < 11 :=
  Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
      (ha.trans_le hD))

private theorem exponent11_injective {D : ℕ} (hD : D ≤ 10) {a b : Fin 6 →₀ ℕ}
    (ha : ∑ i : Fin 6, a i = D) (hb : ∑ i : Fin 6, b i = D)
    (h : exponent11 a = exponent11 b) : a = b := by
  have la := fun k => fin_lt11 hD ha k
  have lb := fun k => fin_lt11 hD hb k
  obtain ⟨h0, h⟩ := radix11 (la 0) (lb 0) h
  obtain ⟨h1, h⟩ := radix11 (la 1) (lb 1) h
  obtain ⟨h2, h⟩ := radix11 (la 2) (lb 2) h
  obtain ⟨h3, h5⟩ := radix11 (la 3) (lb 3) h
  have hsum : ∑ i : Fin 6, a i = ∑ i : Fin 6, b i := ha.trans hb.symm
  simp only [Fin.sum_univ_six, h0, h1, h2, h3, h5] at hsum
  have h4 : a 4 = b 4 := Nat.add_left_cancel (Nat.add_right_cancel hsum)
  ext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

private theorem kron11_eq_zero {D : ℕ} {p : QcrSeedTraceST.P}
    (hD : D ≤ 10) (hp : p.IsHomogeneous D) (hz : kron11 SeedField p = 0) : p = 0 := by
  classical
  by_contra hne
  obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr hne
  have hsum : kron11 SeedField p =
      ∑ b ∈ p.support, Polynomial.monomial (exponent11 b) (p.coeff b) := by
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, kron11_monomial]
  have hc := congrArg (fun q : Polynomial SeedField => q.coeff (exponent11 a)) hz
  rw [hsum, Polynomial.finsetSum_coeff] at hc
  have hdeg : ∀ b ∈ p.support, (∑ i : Fin 6, b i) = D := fun b hb =>
    (Finsupp.sum_fintype b (fun _ n => n) (fun _ => rfl)).symm.trans
      (hp.degree_eq_sum_deg_support hb).symm
  have he : (∑ b ∈ p.support,
      (Polynomial.monomial (exponent11 b) (p.coeff b)).coeff (exponent11 a)) = p.coeff a := by
    rw [Finset.sum_eq_single a]
    · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
    · intro b hb hba
      have hn : exponent11 b ≠ exponent11 a :=
        fun h => hba (exponent11_injective hD (hdeg b hb) (hdeg a ha) h)
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply, hn, ↓reduceIte]
    · exact fun h => False.elim (h ha)
  rw [he, Polynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp ha) hc

/-! ### Signed Kronecker evaluation for `Expr` and 4×4 determinants -/

private inductive EGrade where
  | zero : EGrade
  | deg : ℕ → EGrade
  | bad : EGrade
  deriving DecidableEq

private def exprGrade : Expr → EGrade
  | .num 0 => .zero
  | .num _ => .deg 0
  | .var _ => .deg 1
  | .neg a => exprGrade a
  | .add a b =>
    match exprGrade a, exprGrade b with
    | .zero, g => g
    | g, .zero => g
    | .deg da, .deg db => if da == db then .deg da else .bad
    | _, _ => .bad
  | .mul a b =>
    match exprGrade a, exprGrade b with
    | .zero, _ => .zero
    | _, .zero => .zero
    | .deg da, .deg db => .deg (da + db)
    | _, _ => .bad
  | .pow a n =>
    if n == 0 then .deg 0
    else match exprGrade a with
    | .zero => .zero
    | .deg d => .deg (d * n)
    | .bad => .bad

private def mulPN (a b : ℕ × ℕ) : ℕ × ℕ :=
  match a, b with
  | (ap, an), (bp, bn) =>
    withNat ap fun ap => withNat an fun an => withNat bp fun bp => withNat bn fun bn =>
    (ap * bp + an * bn, ap * bn + an * bp)

private def subPN (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 + b.2, a.2 + b.1)
private def addPN (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 + b.1, a.2 + b.2)

private def powPN (a : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => mulPN a (powPN a n)

private def evalExprPN (W : ℕ) : Expr → ℕ × ℕ
  | .num n => (n, 0)
  | .var i => (1 <<< (W * w11 i), 0)
  | .add a b => addPN (evalExprPN W a) (evalExprPN W b)
  | .neg a => match evalExprPN W a with | (p, n) => (n, p)
  | .mul a b => mulPN (evalExprPN W a) (evalExprPN W b)
  | .pow a n => powPN (evalExprPN W a) n

private def mulPP (a b : Polynomial ℕ × Polynomial ℕ) : Polynomial ℕ × Polynomial ℕ :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def subPP (a b : Polynomial ℕ × Polynomial ℕ) : Polynomial ℕ × Polynomial ℕ :=
  (a.1 + b.2, a.2 + b.1)

private def addPP (a b : Polynomial ℕ × Polynomial ℕ) : Polynomial ℕ × Polynomial ℕ :=
  (a.1 + b.1, a.2 + b.2)

private def powPP (a : Polynomial ℕ × Polynomial ℕ) : ℕ → Polynomial ℕ × Polynomial ℕ
  | 0 => (1, 0)
  | n + 1 => mulPP a (powPP a n)

private def evalExprPP : Expr → Polynomial ℕ × Polynomial ℕ
  | .num n => (Polynomial.C n, 0)
  | .var i => (Polynomial.X ^ w11 i, 0)
  | .add a b => addPP (evalExprPP a) (evalExprPP b)
  | .neg a => ((evalExprPP a).2, (evalExprPP a).1)
  | .mul a b => mulPP (evalExprPP a) (evalExprPP b)
  | .pow a n => powPP (evalExprPP a) n

private def diffCast (p : Polynomial ℕ × Polynomial ℕ) : Polynomial SeedField :=
  p.1.map (Nat.castRingHom SeedField) - p.2.map (Nat.castRingHom SeedField)

private theorem diffCast_add (a b : Polynomial ℕ × Polynomial ℕ) :
    diffCast (addPP a b) = diffCast a + diffCast b := by
  simp only [diffCast, addPP, Polynomial.map_add]; ring

private theorem diffCast_sub (a b : Polynomial ℕ × Polynomial ℕ) :
    diffCast (subPP a b) = diffCast a - diffCast b := by
  simp only [diffCast, subPP, Polynomial.map_add]; ring

private theorem diffCast_mul (a b : Polynomial ℕ × Polynomial ℕ) :
    diffCast (mulPP a b) = diffCast a * diffCast b := by
  simp only [diffCast, mulPP, Polynomial.map_add, Polynomial.map_mul]; ring

private theorem diffCast_pow (a : Polynomial ℕ × Polynomial ℕ) (n : ℕ) :
    diffCast (powPP a n) = diffCast a ^ n := by
  induction n with
  | zero => simp only [powPP, diffCast, Polynomial.map_one, Polynomial.map_zero, sub_zero, pow_zero]
  | succ n ih => rw [powPP, diffCast_mul, ih, pow_succ']

private theorem evalExprPP_map (e : Expr) :
    diffCast (evalExprPP e) = kron11 SeedField (Expr.denote e) := by
  induction e with
  | num n =>
    simp only [evalExprPP, diffCast, Polynomial.map_C, Polynomial.map_zero, sub_zero,
      Expr.denote, kron11, MvPolynomial.aeval_C]
    rfl
  | var i =>
    simp only [evalExprPP, diffCast, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_zero,
      sub_zero, Expr.denote, kron11_X]
  | add a b ha hb => rw [evalExprPP, diffCast_add, ha, hb, Expr.denote, map_add]
  | neg a ha => simp only [evalExprPP, diffCast, Expr.denote, map_neg, ← ha, neg_sub]
  | mul a b ha hb => rw [evalExprPP, diffCast_mul, ha, hb, Expr.denote, map_mul]
  | pow a n ha => rw [evalExprPP, diffCast_pow, ha, Expr.denote, map_pow]

private theorem eval_addPP (W : ℕ) (a b : Polynomial ℕ × Polynomial ℕ) :
    ((addPP a b).1.eval (2 ^ W), (addPP a b).2.eval (2 ^ W)) =
      addPN (a.1.eval (2 ^ W), a.2.eval (2 ^ W)) (b.1.eval (2 ^ W), b.2.eval (2 ^ W)) := by
  simp only [addPP, addPN, Polynomial.eval_add]

private theorem eval_subPP (W : ℕ) (a b : Polynomial ℕ × Polynomial ℕ) :
    ((subPP a b).1.eval (2 ^ W), (subPP a b).2.eval (2 ^ W)) =
      subPN (a.1.eval (2 ^ W), a.2.eval (2 ^ W)) (b.1.eval (2 ^ W), b.2.eval (2 ^ W)) := by
  simp only [subPP, subPN, Polynomial.eval_add]

private theorem eval_mulPP (W : ℕ) (a b : Polynomial ℕ × Polynomial ℕ) :
    ((mulPP a b).1.eval (2 ^ W), (mulPP a b).2.eval (2 ^ W)) =
      mulPN (a.1.eval (2 ^ W), a.2.eval (2 ^ W)) (b.1.eval (2 ^ W), b.2.eval (2 ^ W)) := by
  simp only [mulPP, mulPN, withNat_eq, Polynomial.eval_add, Polynomial.eval_mul]

private theorem eval_powPP (W : ℕ) (a : Polynomial ℕ × Polynomial ℕ) (n : ℕ) :
    ((powPP a n).1.eval (2 ^ W), (powPP a n).2.eval (2 ^ W)) =
      powPN (a.1.eval (2 ^ W), a.2.eval (2 ^ W)) n := by
  induction n with
  | zero => simp only [powPP, powPN, Polynomial.eval_one, Polynomial.eval_zero]
  | succ n ih => rw [powPP, eval_mulPP, ih, powPN]

private theorem evalExprPP_eval (W : ℕ) (e : Expr) :
    ((evalExprPP e).1.eval (2 ^ W), (evalExprPP e).2.eval (2 ^ W)) = evalExprPN W e := by
  induction e with
  | num n => simp only [evalExprPP, evalExprPN, Polynomial.eval_C, Polynomial.eval_zero]
  | var i =>
    simp only [evalExprPP, evalExprPN, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
      Nat.shiftLeft_eq, one_mul, pow_mul]
  | add a b ha hb =>
    simp only [evalExprPP, addPP, evalExprPN, addPN, Polynomial.eval_add, ← ha, ← hb]
  | neg a ha => simp only [evalExprPP, evalExprPN, ← ha]
  | mul a b ha hb => rw [evalExprPP, eval_mulPP, ha, hb, evalExprPN]
  | pow a n ha => rw [evalExprPP, eval_powPP, ha, evalExprPN]

private theorem w11_le : ∀ i : Fin 6, w11 i ≤ 14641 := by
  decide

private theorem natDegree_add_le {p q : Polynomial ℕ} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) : (p + q).natDegree ≤ d :=
  (Polynomial.natDegree_add_le_of_le hp hq).trans (max_self d).le

private theorem addPP_degree {a b : Polynomial ℕ × Polynomial ℕ} {d : ℕ}
    (ha : a.1.natDegree ≤ d ∧ a.2.natDegree ≤ d)
    (hb : b.1.natDegree ≤ d ∧ b.2.natDegree ≤ d) :
    (addPP a b).1.natDegree ≤ d ∧ (addPP a b).2.natDegree ≤ d :=
  ⟨natDegree_add_le ha.1 hb.1, natDegree_add_le ha.2 hb.2⟩

private theorem subPP_degree {a b : Polynomial ℕ × Polynomial ℕ} {d : ℕ}
    (ha : a.1.natDegree ≤ d ∧ a.2.natDegree ≤ d)
    (hb : b.1.natDegree ≤ d ∧ b.2.natDegree ≤ d) :
    (subPP a b).1.natDegree ≤ d ∧ (subPP a b).2.natDegree ≤ d :=
  ⟨natDegree_add_le ha.1 hb.2, natDegree_add_le ha.2 hb.1⟩

private theorem mulPP_degree {a b : Polynomial ℕ × Polynomial ℕ} {da db : ℕ}
    (ha : a.1.natDegree ≤ da ∧ a.2.natDegree ≤ da)
    (hb : b.1.natDegree ≤ db ∧ b.2.natDegree ≤ db) :
    (mulPP a b).1.natDegree ≤ da + db ∧ (mulPP a b).2.natDegree ≤ da + db :=
  ⟨natDegree_add_le (Polynomial.natDegree_mul_le_of_le ha.1 hb.1)
      (Polynomial.natDegree_mul_le_of_le ha.2 hb.2),
   natDegree_add_le (Polynomial.natDegree_mul_le_of_le ha.1 hb.2)
      (Polynomial.natDegree_mul_le_of_le ha.2 hb.1)⟩

private theorem powPP_degree {a : Polynomial ℕ × Polynomial ℕ} {d : ℕ}
    (ha : a.1.natDegree ≤ d ∧ a.2.natDegree ≤ d) (n : ℕ) :
    (powPP a n).1.natDegree ≤ d * n ∧ (powPP a n).2.natDegree ≤ d * n := by
  induction n with
  | zero => simp only [powPP, Polynomial.natDegree_one, Polynomial.natDegree_zero, Nat.zero_le, and_self]
  | succ n ih =>
    have hm := mulPP_degree ha ih
    rw [show d + d * n = d * (n + 1) by ring] at hm
    exact hm

private theorem exprGrade_sound (e : Expr) :
    match exprGrade e with
    | .zero => Expr.denote e = 0 ∧ evalExprPP e = (0, 0)
    | .deg d => (Expr.denote e).IsHomogeneous d ∧
        (evalExprPP e).1.natDegree ≤ d * 14641 ∧ (evalExprPP e).2.natDegree ≤ d * 14641
    | .bad => True := by
  induction e with
  | num n =>
    cases n with
    | zero => exact ⟨map_zero C, by simp only [evalExprPP, map_zero]⟩
    | succ n =>
      simp only [exprGrade, Expr.denote, evalExprPP, zero_mul, Polynomial.natDegree_C,
        Polynomial.natDegree_zero, le_refl, and_true]
      exact MvPolynomial.isHomogeneous_C _ _
  | var i =>
    simp only [exprGrade, Expr.denote, evalExprPP, one_mul, Polynomial.natDegree_X_pow,
      Polynomial.natDegree_zero, Nat.zero_le, and_true]
    exact ⟨MvPolynomial.isHomogeneous_X _ i, w11_le i⟩
  | neg a ha =>
    simp only [exprGrade]
    cases hg : exprGrade a with
    | zero =>
      rw [hg] at ha
      exact ⟨by simp only [Expr.denote, ha.1, neg_zero], by simp only [evalExprPP, ha.2]⟩
    | deg d =>
      rw [hg] at ha
      exact ⟨ha.1.neg, ha.2.2, ha.2.1⟩
    | bad => trivial
  | add a b ha hb =>
    simp only [exprGrade]
    cases hga : exprGrade a <;> cases hgb : exprGrade b <;> rw [hga] at ha <;> rw [hgb] at hb
    · exact ⟨by simp only [Expr.denote, ha.1, hb.1, zero_add],
        by simp only [evalExprPP, addPP, ha.2, hb.2, zero_add]⟩
    · exact ⟨by simpa only [Expr.denote, ha.1, zero_add] using hb.1,
        by simpa only [evalExprPP, addPP, ha.2, zero_add] using hb.2.1,
        by simpa only [evalExprPP, addPP, ha.2, zero_add] using hb.2.2⟩
    · trivial
    · exact ⟨by simpa only [Expr.denote, hb.1, add_zero] using ha.1,
        by simpa only [evalExprPP, addPP, hb.2, add_zero] using ha.2.1,
        by simpa only [evalExprPP, addPP, hb.2, add_zero] using ha.2.2⟩
    · rename_i da db
      by_cases he : da = db
      · subst he
        simp only [beq_self_eq_true, ↓reduceIte]
        exact ⟨ha.1.add hb.1, (addPP_degree ha.2 hb.2).1, (addPP_degree ha.2 hb.2).2⟩
      · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
    · trivial
    · trivial
    · trivial
    · trivial
  | mul a b ha hb =>
    simp only [exprGrade]
    cases hga : exprGrade a <;> cases hgb : exprGrade b <;> rw [hga] at ha <;> rw [hgb] at hb
    · exact ⟨by simp only [Expr.denote, ha.1, zero_mul],
        by simp only [evalExprPP, mulPP, ha.2, zero_mul, add_zero]⟩
    · exact ⟨by simp only [Expr.denote, ha.1, zero_mul],
        by simp only [evalExprPP, mulPP, ha.2, zero_mul, add_zero]⟩
    · exact ⟨by simp only [Expr.denote, ha.1, zero_mul],
        by simp only [evalExprPP, mulPP, ha.2, zero_mul, add_zero]⟩
    · exact ⟨by simp only [Expr.denote, hb.1, mul_zero],
        by simp only [evalExprPP, mulPP, hb.2, mul_zero, add_zero]⟩
    · have hm := mulPP_degree ha.2 hb.2
      rw [← Nat.add_mul] at hm
      exact ⟨ha.1.mul hb.1, hm.1, hm.2⟩
    · trivial
    · exact ⟨by simp only [Expr.denote, hb.1, mul_zero],
        by simp only [evalExprPP, mulPP, hb.2, mul_zero, add_zero]⟩
    · trivial
    · trivial
  | pow a n ha =>
    simp only [exprGrade]
    cases n with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, Expr.denote, pow_zero, evalExprPP, powPP,
        zero_mul, Polynomial.natDegree_one, Polynomial.natDegree_zero, le_refl, and_true]
      exact MvPolynomial.isHomogeneous_one _ _
    | succ n =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
      cases hga : exprGrade a with
      | zero =>
        rw [hga] at ha
        exact ⟨by simp only [Expr.denote, ha.1, zero_pow (Nat.succ_ne_zero n)],
          by simp only [evalExprPP, powPP, mulPP, ha.2, zero_mul, add_zero]⟩
      | deg d =>
        rw [hga] at ha
        have hp := powPP_degree ha.2 (n + 1)
        rw [show d * 14641 * (n + 1) = d * (n + 1) * 14641 by ring] at hp
        exact ⟨ha.1.pow (n + 1), hp.1, hp.2⟩
      | bad => trivial

private def minor2PN (M : Fin 4 → Fin 4 → ℕ × ℕ) (a b c d : Fin 4) : ℕ × ℕ :=
  subPN (mulPN (M a c) (M b d)) (mulPN (M a d) (M b c))

private def det4PN (M : Fin 4 → Fin 4 → ℕ × ℕ) : ℕ × ℕ :=
  addPN (addPN (subPN (mulPN (minor2PN M 0 1 0 1) (minor2PN M 2 3 2 3))
                       (mulPN (minor2PN M 0 1 0 2) (minor2PN M 2 3 1 3)))
               (addPN (mulPN (minor2PN M 0 1 0 3) (minor2PN M 2 3 1 2))
                       (mulPN (minor2PN M 0 1 1 2) (minor2PN M 2 3 0 3))))
        (subPN (mulPN (minor2PN M 0 1 2 3) (minor2PN M 2 3 0 1))
               (mulPN (minor2PN M 0 1 1 3) (minor2PN M 2 3 0 2)))

private def minor2PP (M : Fin 4 → Fin 4 → Polynomial ℕ × Polynomial ℕ) (a b c d : Fin 4) :
    Polynomial ℕ × Polynomial ℕ :=
  subPP (mulPP (M a c) (M b d)) (mulPP (M a d) (M b c))

private def det4PP (M : Fin 4 → Fin 4 → Polynomial ℕ × Polynomial ℕ) :
    Polynomial ℕ × Polynomial ℕ :=
  addPP (addPP (subPP (mulPP (minor2PP M 0 1 0 1) (minor2PP M 2 3 2 3))
                       (mulPP (minor2PP M 0 1 0 2) (minor2PP M 2 3 1 3)))
               (addPP (mulPP (minor2PP M 0 1 0 3) (minor2PP M 2 3 1 2))
                       (mulPP (minor2PP M 0 1 1 2) (minor2PP M 2 3 0 3))))
        (subPP (mulPP (minor2PP M 0 1 2 3) (minor2PP M 2 3 0 1))
               (mulPP (minor2PP M 0 1 1 3) (minor2PP M 2 3 0 2)))

private theorem det4_ring_id {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      ((M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
       (M 0 0 * M 1 2 - M 0 2 * M 1 0) * (M 2 1 * M 3 3 - M 2 3 * M 3 1)) +
      ((M 0 0 * M 1 3 - M 0 3 * M 1 0) * (M 2 1 * M 3 2 - M 2 2 * M 3 1) +
       (M 0 1 * M 1 2 - M 0 2 * M 1 1) * (M 2 0 * M 3 3 - M 2 3 * M 3 0)) +
      ((M 0 2 * M 1 3 - M 0 3 * M 1 2) * (M 2 0 * M 3 1 - M 2 1 * M 3 0) -
       (M 0 1 * M 1 3 - M 0 3 * M 1 1) * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hval3 : (3 : Fin 4).val = 3 := rfl
  have h3 : (-1 : R) ^ (3 : ℕ) = -1 := by ring
  have h2 : (-1 : R) ^ (2 : ℕ) = 1 := by ring
  have hs : ∀ (i : Fin 4) (j : Fin 3),
      (i.succAbove j) =
        match i.val, j.val with
        | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
        | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3
        | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3
        | _, 0 => 0 | _, 1 => 1 | _, _ => 2 := by decide
  have hsucc0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have hsucc1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
  have hsucc2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    hval3, pow_zero, pow_one, h2, h3, one_mul, neg_one_mul, hs, hsucc0, hsucc1, hsucc2]
  ring

private theorem det4PP_map (M : Fin 4 → Fin 4 → Polynomial ℕ × Polynomial ℕ) :
    diffCast (det4PP M) = (Matrix.of (fun i j => diffCast (M i j))).det := by
  rw [det4_ring_id]
  simp only [det4PP, minor2PP, diffCast_add, diffCast_sub, diffCast_mul, Matrix.of_apply]

private theorem eval_minor2PP (W : ℕ) (M : Fin 4 → Fin 4 → Polynomial ℕ × Polynomial ℕ)
    (a b c d : Fin 4) :
    ((minor2PP M a b c d).1.eval (2 ^ W), (minor2PP M a b c d).2.eval (2 ^ W)) =
      minor2PN (fun i j => ((M i j).1.eval (2 ^ W), (M i j).2.eval (2 ^ W))) a b c d := by
  rw [minor2PP, eval_subPP, eval_mulPP, eval_mulPP, minor2PN]

private theorem eval_det4PP (W : ℕ) (M : Fin 4 → Fin 4 → Polynomial ℕ × Polynomial ℕ) :
    ((det4PP M).1.eval (2 ^ W), (det4PP M).2.eval (2 ^ W)) =
      det4PN (fun i j => ((M i j).1.eval (2 ^ W), (M i j).2.eval (2 ^ W))) := by
  simp only [det4PP, det4PN, eval_addPP, eval_subPP, eval_mulPP, eval_minor2PP]

private def withPN {α : Sort _} (p : ℕ × ℕ) (f : ℕ × ℕ → α) : α :=
  match p with | (a, b) => withNat a fun a => withNat b fun b => f (a, b)

private theorem withPN_eq {α : Sort _} (p : ℕ × ℕ) (f : ℕ × ℕ → α) : withPN p f = f p := by
  rcases p with ⟨a, b⟩; simp only [withPN, withNat_eq]

private def row4 {α : Type*} (a b c d : α) (j : Fin 4) : α :=
  match j.val with | 0 => a | 1 => b | 2 => c | _ => d

private theorem row4_eq {α : Type*} (f : Fin 4 → α) : row4 (f 0) (f 1) (f 2) (f 3) = f := by
  funext ⟨j, hj⟩
  rcases j with _ | _ | _ | _ | j
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 4 j))

private def det4PNCached (e : Fin 4 → Fin 4 → ℕ × ℕ) : ℕ × ℕ :=
  withPN (e 0 0) fun m00 => withPN (e 0 1) fun m01 => withPN (e 0 2) fun m02 => withPN (e 0 3) fun m03 =>
  withPN (e 1 0) fun m10 => withPN (e 1 1) fun m11 => withPN (e 1 2) fun m12 => withPN (e 1 3) fun m13 =>
  withPN (e 2 0) fun m20 => withPN (e 2 1) fun m21 => withPN (e 2 2) fun m22 => withPN (e 2 3) fun m23 =>
  withPN (e 3 0) fun m30 => withPN (e 3 1) fun m31 => withPN (e 3 2) fun m32 => withPN (e 3 3) fun m33 =>
  det4PN (row4 (row4 m00 m01 m02 m03) (row4 m10 m11 m12 m13)
               (row4 m20 m21 m22 m23) (row4 m30 m31 m32 m33))

private theorem det4PNCached_eq (e : Fin 4 → Fin 4 → ℕ × ℕ) : det4PNCached e = det4PN e := by
  simp only [det4PNCached, withPN_eq, row4_eq]

private def evalDet4PN (W : ℕ) : ℕ × ℕ :=
  det4PNCached (fun i j => evalExprPN W (SeedGenerators.shiftExpr (seedJacobianExpr i j)))

private theorem evalDet4PN_eq (W : ℕ) :
    evalDet4PN W = det4PN (fun i j => evalExprPN W (SeedGenerators.shiftExpr (seedJacobianExpr i j))) :=
  det4PNCached_eq _

private def jacEntryPP (i j : Fin 4) : Polynomial ℕ × Polynomial ℕ :=
  evalExprPP (SeedGenerators.shiftExpr (seedJacobianExpr i j))

private theorem jacEntry_grade : ∀ i j : Fin 4,
    exprGrade (SeedGenerators.shiftExpr (seedJacobianExpr i j)) =
      .deg (if i.val = 3 then 1 else 3) := by
  decide +kernel

private theorem det4_isHomogeneous_10 (M : Matrix (Fin 4) (Fin 4) QcrSeedTraceST.P)
    (hM : ∀ i j : Fin 4, (M i j).IsHomogeneous (if i.val = 3 then 1 else 3)) :
    M.det.IsHomogeneous 10 := by
  have h01 (a b : Fin 4) : (M 0 a * M 1 b - M 0 b * M 1 a).IsHomogeneous 6 :=
    ((hM 0 a).mul (hM 1 b)).sub ((hM 0 b).mul (hM 1 a))
  have h23 (a b : Fin 4) : (M 2 a * M 3 b - M 2 b * M 3 a).IsHomogeneous 4 :=
    ((hM 2 a).mul (hM 3 b)).sub ((hM 2 b).mul (hM 3 a))
  rw [det4_ring_id]
  exact ((((h01 0 1).mul (h23 2 3)).sub ((h01 0 2).mul (h23 1 3))).add
    (((h01 0 3).mul (h23 1 2)).add ((h01 1 2).mul (h23 0 3)))).add
    (((h01 2 3).mul (h23 0 1)).sub ((h01 1 3).mul (h23 0 2)))

private theorem det4PP_degree_146410 (M : Fin 4 → Fin 4 → Polynomial ℕ × Polynomial ℕ)
    (hM : ∀ i j : Fin 4,
      (M i j).1.natDegree ≤ (if i.val = 3 then 1 else 3) * 14641 ∧
      (M i j).2.natDegree ≤ (if i.val = 3 then 1 else 3) * 14641) :
    (det4PP M).1.natDegree ≤ 146410 ∧ (det4PP M).2.natDegree ≤ 146410 := by
  have h0 (a : Fin 4) : (M 0 a).1.natDegree ≤ 43923 ∧ (M 0 a).2.natDegree ≤ 43923 := hM 0 a
  have h1 (a : Fin 4) : (M 1 a).1.natDegree ≤ 43923 ∧ (M 1 a).2.natDegree ≤ 43923 := hM 1 a
  have h2 (a : Fin 4) : (M 2 a).1.natDegree ≤ 43923 ∧ (M 2 a).2.natDegree ≤ 43923 := hM 2 a
  have h3 (a : Fin 4) : (M 3 a).1.natDegree ≤ 14641 ∧ (M 3 a).2.natDegree ≤ 14641 := hM 3 a
  have h01 (a b : Fin 4) :
      (minor2PP M 0 1 a b).1.natDegree ≤ 87846 ∧
      (minor2PP M 0 1 a b).2.natDegree ≤ 87846 :=
    subPP_degree (mulPP_degree (h0 a) (h1 b)) (mulPP_degree (h0 b) (h1 a))
  have h23 (a b : Fin 4) :
      (minor2PP M 2 3 a b).1.natDegree ≤ 58564 ∧
      (minor2PP M 2 3 a b).2.natDegree ≤ 58564 :=
    subPP_degree (mulPP_degree (h2 a) (h3 b)) (mulPP_degree (h2 b) (h3 a))
  have hprod (a b c d : Fin 4) :
      (mulPP (minor2PP M 0 1 a b) (minor2PP M 2 3 c d)).1.natDegree ≤ 146410 ∧
      (mulPP (minor2PP M 0 1 a b) (minor2PP M 2 3 c d)).2.natDegree ≤ 146410 :=
    mulPP_degree (h01 a b) (h23 c d)
  exact addPP_degree
    (addPP_degree (subPP_degree (hprod 0 1 2 3) (hprod 0 2 1 3))
      (addPP_degree (hprod 0 3 1 2) (hprod 1 2 0 3)))
    (subPP_degree (hprod 2 3 0 1) (hprod 1 3 0 2))

private theorem jacDet_hom_deg :
    (QcrSeedTraceCert.shiftAlg seedJacobianPolynomialMatrix.det).IsHomogeneous 10 ∧
    (det4PP jacEntryPP).1.natDegree ≤ 146410 ∧ (det4PP jacEntryPP).2.natDegree ≤ 146410 := by
  have he (i j : Fin 4) :
      (QcrSeedTraceCert.shiftAlg (seedJacobianPolynomialMatrix i j)).IsHomogeneous
        (if i.val = 3 then 1 else 3) ∧
      (jacEntryPP i j).1.natDegree ≤ (if i.val = 3 then 1 else 3) * 14641 ∧
      (jacEntryPP i j).2.natDegree ≤ (if i.val = 3 then 1 else 3) * 14641 := by
    have h := exprGrade_sound (SeedGenerators.shiftExpr (seedJacobianExpr i j))
    rw [jacEntry_grade i j] at h
    rwa [SeedGenerators.shiftExpr_sound, seedJacobianExpr_sound] at h
  have hdetHom : (QcrSeedTraceCert.shiftAlg seedJacobianPolynomialMatrix.det).IsHomogeneous 10 := by
    rw [show QcrSeedTraceCert.shiftAlg seedJacobianPolynomialMatrix.det =
        (QcrSeedTraceCert.shiftAlg.toRingHom.mapMatrix seedJacobianPolynomialMatrix).det from
      QcrSeedTraceCert.shiftAlg.toRingHom.map_det seedJacobianPolynomialMatrix]
    apply det4_isHomogeneous_10
    intro i j
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using (he i j).1
  exact ⟨hdetHom, det4PP_degree_146410 jacEntryPP (fun i j => (he i j).2)⟩

/-! ### Flat packed quotients, generators, and normal form -/

private def smallExp (a : ℕ) (i : Fin 6) : ℕ := (a >>> (4 * i.val)) &&& 15
private def smallDegree (a : ℕ) : ℕ :=
  smallExp a 0 + smallExp a 1 + smallExp a 2 + smallExp a 3 + smallExp a 4 + smallExp a 5
private def code11 (a : ℕ) : ℕ :=
  smallExp a 0 + 11 * (smallExp a 1 + 11 * (smallExp a 2 + 11 * (smallExp a 3 + 11 * smallExp a 5)))

private theorem code11_le (a : ℕ) : code11 a ≤ smallDegree a * 14641 := by
  dsimp only [code11, smallDegree]
  have h : ∀ e0 e1 e2 e3 e4 e5 : ℕ,
      e0 + 11 * (e1 + 11 * (e2 + 11 * (e3 + 11 * e5))) ≤
        (e0 + e1 + e2 + e3 + e4 + e5) * 14641 := by
    intro e0 e1 e2 e3 e4 e5
    have : (e0 + e1 + e2 + e3 + e4 + e5) * 14641 =
        (e0 + 11 * (e1 + 11 * (e2 + 11 * (e3 + 11 * e5)))) +
          (14640 * e0 + 14630 * e1 + 14520 * e2 + 13310 * e3 + 14641 * e4) := by ring
    rw [this]
    exact Nat.le_add_right _ _
  exact h _ _ _ _ _ _

private def smallExpVec (a : ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (smallExp a)

private theorem smallExpVec_apply (a : ℕ) (i : Fin 6) : smallExpVec a i = smallExp a i := rfl

private theorem exponent11_smallExpVec (a : ℕ) : exponent11 (smallExpVec a) = code11 a := rfl

private def combineShift (W : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  match a, b with
  | (oa, va), (ob, vb) =>
    withNat oa fun oa => withNat va fun va =>
    withNat ob fun ob => withNat vb fun vb =>
    if va = 0 then (ob, vb)
    else if vb = 0 then (oa, va)
    else if oa ≤ ob then (oa, va + (vb <<< (W * (ob - oa))))
    else (ob, vb + (va <<< (W * (oa - ob))))

private theorem combineShift_sound (W : ℕ) (a b : ℕ × ℕ) :
    (combineShift W a b).2 * 2 ^ (W * (combineShift W a b).1) =
      a.2 * 2 ^ (W * a.1) + b.2 * 2 ^ (W * b.1) := by
  rcases a with ⟨oa, va⟩
  rcases b with ⟨ob, vb⟩
  simp only [combineShift, withNat_eq]
  split_ifs with h1 h2 h3
  · simp only [h1, zero_mul, zero_add]
  · simp only [h2, zero_mul, add_zero]
  · simp only [Nat.shiftLeft_eq, add_mul, mul_assoc, ← pow_add, ← Nat.mul_add,
      Nat.sub_add_cancel h3]
  · have hle : ob ≤ oa := Nat.le_of_not_ge h3
    simp only [Nat.shiftLeft_eq, add_mul, mul_assoc, ← pow_add, ← Nat.mul_add,
      Nat.sub_add_cancel hle]
    rw [Nat.add_comm]

private def flatEvalAux (W : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | d + 1, n, v =>
    withNat v fun v =>
    if n = 0 then (0, 0)
    else if n = 1 then
      withNat (v &&& 0xffffff) fun key =>
      withNat ((v >>> 24) &&& 127) fun c =>
      (code11 key, c)
    else
      let h := n / 2
      combineShift W (flatEvalAux W d h v) (flatEvalAux W d (n - h) (v >>> (32 * h)))

private def flatEval (W n v : ℕ) : ℕ :=
  if W = 0 then (flatEvalAux 0 12 n v).2
  else match flatEvalAux W 12 n v with | (o, val) => val <<< (W * o)

private def flatPoly : ℕ → ℕ → ℕ → QcrSeedTraceST.P
  | 0, _, _ => 0
  | d + 1, n, v =>
    if n = 0 then 0
    else if n = 1 then monomial (smallExpVec (v &&& 0xffffff)) (((v >>> 24) &&& 127 : ℕ) : SeedField)
    else flatPoly d (n / 2) v + flatPoly d (n - n / 2) (v >>> (32 * (n / 2)))

private def flatUni : ℕ → ℕ → ℕ → Polynomial ℕ
  | 0, _, _ => 0
  | d + 1, n, v =>
    if n = 0 then 0
    else if n = 1 then Polynomial.monomial (code11 (v &&& 0xffffff)) ((v >>> 24) &&& 127)
    else flatUni d (n / 2) v + flatUni d (n - n / 2) (v >>> (32 * (n / 2)))

private def flatHomCheck (deg : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, n, _ => n == 0
  | d + 1, n, v =>
    withNat v fun v =>
    if n = 0 then true
    else if n = 1 then Nat.beq (smallDegree (v &&& 0xffffff)) deg
    else
      let h := n / 2
      flatHomCheck deg d h v && flatHomCheck deg d (n - h) (v >>> (32 * h))

private theorem flatUni_map (d n v : ℕ) :
    (flatUni d n v).map (Nat.castRingHom SeedField) = kron11 SeedField (flatPoly d n v) := by
  induction d generalizing n v with
  | zero => simp only [flatUni, flatPoly, Polynomial.map_zero, map_zero]
  | succ d ih =>
    simp only [flatUni, flatPoly]
    split_ifs
    · simp only [Polynomial.map_zero, map_zero]
    · simp only [Polynomial.map_monomial, kron11_monomial, exponent11_smallExpVec]; rfl
    · simp only [Polynomial.map_add, map_add, ih]

private theorem flatUni_eval_aux (W d n v : ℕ) :
    (flatUni d n v).eval (2 ^ W) =
      (flatEvalAux W d n v).2 * 2 ^ (W * (flatEvalAux W d n v).1) := by
  induction d generalizing n v with
  | zero => simp only [flatUni, flatEvalAux, Polynomial.eval_zero, zero_mul]
  | succ d ih =>
    simp only [flatUni, flatEvalAux, withNat_eq]
    split_ifs
    · simp only [Polynomial.eval_zero, zero_mul]
    · simp only [Polynomial.eval_monomial, ← pow_mul]
    · rw [Polynomial.eval_add, ih, ih, combineShift_sound]

private theorem flatUni_eval (W n v : ℕ) : (flatUni 12 n v).eval (2 ^ W) = flatEval W n v := by
  rw [flatUni_eval_aux, flatEval]
  by_cases hW : W = 0
  · subst hW; simp only [↓reduceIte, zero_mul, pow_zero, mul_one]
  · simp only [hW, ↓reduceIte, Nat.shiftLeft_eq]

private theorem flatHomCheck_sound (deg d n v : ℕ) (h : flatHomCheck deg d n v = true) :
    (flatPoly d n v).IsHomogeneous deg ∧ (flatUni d n v).natDegree ≤ deg * 14641 := by
  induction d generalizing n v with
  | zero =>
    exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, by simp only [flatUni, Polynomial.natDegree_zero, Nat.zero_le]⟩
  | succ d ih =>
    simp only [flatHomCheck, withNat_eq] at h
    simp only [flatPoly, flatUni]
    split_ifs at h ⊢
    · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, Nat.zero_le _⟩
    · have hdeg : smallDegree (v &&& 0xffffff) = deg := Nat.eq_of_beq_eq_true h
      refine ⟨MvPolynomial.isHomogeneous_monomial _ ?_,
        (Polynomial.natDegree_monomial_le _).trans ((code11_le _).trans_eq (congrArg (· * 14641) hdeg))⟩
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_six]
      exact hdeg
    · simp only [Bool.and_eq_true] at h
      have h1 := ih _ _ h.1
      have h2 := ih _ _ h.2
      exact ⟨h1.1.add h2.1, natDegree_add_le h1.2 h2.2⟩

private def mergeStepW (W : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [x] => [x]
  | x :: y :: rest => combineShift W x y :: mergeStepW W rest

private def mergeAllW (W : ℕ) : ℕ → List (ℕ × ℕ) → ℕ × ℕ
  | 0, [] => (0, 0)
  | 0, x :: _ => x
  | _ + 1, [] => (0, 0)
  | _ + 1, [x] => x
  | d + 1, x :: y :: rest => mergeAllW W d (mergeStepW W (x :: y :: rest))

private def evalPairs (W : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  (xs.map fun p => p.2 * 2 ^ (W * p.1)).sum

private theorem mergeStepW_sound (W : ℕ) (xs : List (ℕ × ℕ)) :
    evalPairs W (mergeStepW W xs) = evalPairs W xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    have ih := mergeStepW_sound W rest
    simp only [mergeStepW, evalPairs, List.map_cons, List.sum_cons, combineShift_sound, Nat.add_assoc]
    exact congrArg (fun z => x.2 * 2 ^ (W * x.1) + (y.2 * 2 ^ (W * y.1) + z)) ih

private theorem mergeStepW_len (W : ℕ) (xs : List (ℕ × ℕ)) :
    (mergeStepW W xs).length ≤ (xs.length + 1) / 2 := by
  match xs with
  | [] => simp only [mergeStepW, List.length_nil]; decide
  | [_] => simp only [mergeStepW, List.length_singleton]; decide
  | _ :: _ :: rest =>
    simp only [mergeStepW, List.length_cons]
    have ih := mergeStepW_len W rest
    omega

private theorem mergeAllW_sound (W d : ℕ) (xs : List (ℕ × ℕ)) (hlen : xs.length ≤ 2 ^ d) :
    (mergeAllW W d xs).2 * 2 ^ (W * (mergeAllW W d xs).1) = evalPairs W xs := by
  induction d generalizing xs with
  | zero =>
    match xs with
    | [] => simp only [mergeAllW, evalPairs, List.map_nil, List.sum_nil, zero_mul]
    | [x] => simp only [mergeAllW, evalPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    | _ :: _ :: _ => simp only [List.length_cons, pow_zero] at hlen; omega
  | succ d ih =>
    match xs with
    | [] => simp only [mergeAllW, evalPairs, List.map_nil, List.sum_nil, zero_mul]
    | [x] => simp only [mergeAllW, evalPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    | x :: y :: rest =>
      rw [mergeAllW, ih (mergeStepW W (x :: y :: rest))
        ((mergeStepW_len W _).trans (by rw [pow_succ] at hlen; omega)), mergeStepW_sound]

private def termCode11 (t : SeedGenerators.Term) : ℕ :=
  t.a + 11 * (t.b + 11 * (SeedVectors.exponent t.node 0 +
    11 * (SeedVectors.exponent t.node 1 + 11 * SeedVectors.exponent t.node 3)))

private def termsEval (W : ℕ) (ts : List SeedGenerators.Term) : ℕ :=
  match mergeAllW W 8 (ts.map fun t => (termCode11 t, t.c)) with
  | (o, val) => if W = 0 then val else val <<< (W * o)

private def termsUni (ts : List SeedGenerators.Term) : Polynomial ℕ :=
  (ts.map fun t => Polynomial.monomial (termCode11 t) t.c).sum

private theorem termExpr_kron (t : SeedGenerators.Term) :
    (Polynomial.monomial (termCode11 t) t.c).map (Nat.castRingHom SeedField) =
      kron11 SeedField (Expr.denote (SeedGenerators.termExpr t)) := by
  dsimp only [SeedGenerators.termExpr, SeedGenerators.retainedExpr]
  rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Expr.denote, Expr.denote_pow, map_mul, map_pow, kron11_X, kron11_C,
    w11_0, w11_1, w11_2, w11_3, w11_4, w11_5, pow_zero, one_pow, one_mul,
    ← pow_mul, ← pow_add, mul_assoc]
  congr 2
  dsimp only [termCode11]
  have h1 : ∀ a b e0 e1 e3 : ℕ,
      a + 11 * (b + 11 * (e0 + 11 * (e1 + 11 * e3))) =
        a + (11 * b + (121 * e0 + (1331 * e1 + 14641 * e3))) := by
    intro a b e0 e1 e3; ring
  exact h1 _ _ _ _ _

private theorem termsUni_map (ts : List SeedGenerators.Term) :
    (termsUni ts).map (Nat.castRingHom SeedField) =
      kron11 SeedField (Expr.denote (SeedGenerators.listExpr ts)) := by
  induction ts with
  | nil => simp only [termsUni, SeedGenerators.listExpr, List.map_nil, List.sum_nil,
      Polynomial.map_zero, Expr.denote_zero, map_zero]
  | cons t ts ih =>
    simp only [termsUni, SeedGenerators.listExpr, List.map_cons, List.sum_cons,
      Polynomial.map_add, Expr.denote_add, map_add, termExpr_kron]
    exact congrArg (_ + ·) ih

private theorem termsUni_eval (W : ℕ) (ts : List SeedGenerators.Term) (hlen : ts.length ≤ 256) :
    (termsUni ts).eval (2 ^ W) = termsEval W ts := by
  have hsum : (termsUni ts).eval (2 ^ W) = evalPairs W (ts.map fun t => (termCode11 t, t.c)) := by
    clear hlen
    induction ts with
    | nil => simp only [termsUni, evalPairs, List.map_nil, List.sum_nil, Polynomial.eval_zero]
    | cons t ts ih =>
      simp only [termsUni, evalPairs, List.map_cons, List.sum_cons, Polynomial.eval_add,
        Polynomial.eval_monomial, ← pow_mul]
      exact congrArg (_ + ·) ih
  have hlen' : (ts.map fun t => (termCode11 t, t.c)).length ≤ 2 ^ 8 := by
    rw [List.length_map]; exact hlen
  rw [hsum, ← mergeAllW_sound W 8 _ hlen', termsEval]
  by_cases hW : W = 0
  · subst hW; simp only [↓reduceIte, zero_mul, pow_zero, mul_one]
  · simp only [hW, ↓reduceIte, Nat.shiftLeft_eq]

private theorem terms_deg_check : ∀ i : Fin 6,
    (SeedGenerators.terms i).length ≤ 256 ∧
    (SeedGenerators.terms i).all (fun t =>
      t.a + t.b + SeedVectors.exponent t.node 0 + SeedVectors.exponent t.node 1 +
      SeedVectors.exponent t.node 2 + SeedVectors.exponent t.node 3 ==
        (if i.val = 5 then 2 else 4)) = true := by
  decide +kernel

private theorem terms_hom_deg (i : Fin 6) :
    (shiftedGenerators i).IsHomogeneous (if i.val = 5 then 2 else 4) ∧
    (termsUni (SeedGenerators.terms i)).natDegree ≤ (if i.val = 5 then 2 else 4) * 14641 := by
  rw [← SeedGenerators.source_eq i]
  have hall := List.all_eq_true.mp (terms_deg_check i).2
  set d := if i.val = 5 then 2 else 4
  have hgen : ∀ ts : List SeedGenerators.Term,
      (∀ t ∈ ts, t.a + t.b + SeedVectors.exponent t.node 0 + SeedVectors.exponent t.node 1 +
        SeedVectors.exponent t.node 2 + SeedVectors.exponent t.node 3 = d) →
      (Expr.denote (SeedGenerators.listExpr ts)).IsHomogeneous d ∧
      (termsUni ts).natDegree ≤ d * 14641 := by
    intro ts hts
    induction ts with
    | nil =>
      exact ⟨by simpa only [SeedGenerators.listExpr, Expr.denote_zero] using
        MvPolynomial.isHomogeneous_zero (Fin 6) SeedField d,
        by simp only [termsUni, List.map_nil, List.sum_nil, Polynomial.natDegree_zero, Nat.zero_le]⟩
    | cons t ts ih =>
      have ht := hts t (List.mem_cons_self ..)
      have hrest := ih (fun u hu => hts u (List.mem_cons_of_mem t hu))
      have hth : (Expr.denote (SeedGenerators.termExpr t)).IsHomogeneous d := by
        simp only [SeedGenerators.termExpr, SeedGenerators.retainedExpr, Expr.denote,
          Expr.denote_mul, Expr.denote_pow]
        have hmul := (MvPolynomial.isHomogeneous_C (Fin 6) (t.c : SeedField)).mul
          ((((MvPolynomial.isHomogeneous_X SeedField 0).pow t.a).mul
            ((MvPolynomial.isHomogeneous_X SeedField 1).pow t.b)).mul
            (((((MvPolynomial.isHomogeneous_X SeedField 2).pow (SeedVectors.exponent t.node 0)).mul
              ((MvPolynomial.isHomogeneous_X SeedField 3).pow (SeedVectors.exponent t.node 1))).mul
              ((MvPolynomial.isHomogeneous_X SeedField 4).pow (SeedVectors.exponent t.node 2))).mul
              ((MvPolynomial.isHomogeneous_X SeedField 5).pow (SeedVectors.exponent t.node 3))))
        have hdeg : 0 + (1 * t.a + 1 * t.b + (1 * SeedVectors.exponent t.node 0 + 1 * SeedVectors.exponent t.node 1 +
            1 * SeedVectors.exponent t.node 2 + 1 * SeedVectors.exponent t.node 3)) = d := by
          rw [← ht]; ring
        exact hdeg ▸ hmul
      have htd : (Polynomial.monomial (termCode11 t) t.c).natDegree ≤ d * 14641 := by
        refine (Polynomial.natDegree_monomial_le _).trans ?_
        rw [← ht]
        dsimp only [termCode11]
        have h1 : ∀ a b e0 e1 e2 e3 : ℕ,
            a + 11 * (b + 11 * (e0 + 11 * (e1 + 11 * e3))) ≤
              (a + b + e0 + e1 + e2 + e3) * 14641 := by
          intro a b e0 e1 e2 e3
          have : (a + b + e0 + e1 + e2 + e3) * 14641 =
              (a + 11 * (b + 11 * (e0 + 11 * (e1 + 11 * e3)))) +
                (14640 * a + 14630 * b + 14520 * e0 + 13310 * e1 + 14641 * e2) := by ring
          rw [this]
          exact Nat.le_add_right _ _
        exact h1 _ _ _ _ _ _
      exact ⟨hth.add hrest.1, natDegree_add_le htd hrest.2⟩
  exact hgen _ (fun t ht => beq_iff_eq.mp (hall t ht))

-- Normal form at the unit column (col 79) directly from `jac i 79`.
private def digit (i : Fin 80) (j : ℕ) : ℕ :=
  ((jac i 79).large >>> (40 * j)) &&& nat_lit 0xffffffffff

private theorem digit_eq (i : Fin 80) (j : ℕ) :
    digit i j = ((jac i 79).large / 2 ^ (40 * j)) % 2 ^ 40 := by
  dsimp only [digit]
  rw [Nat.shiftRight_eq_div_pow]
  change ((jac i 79).large / 2 ^ (40 * j)) &&& (2 ^ 40 - 1) = _
  exact Nat.and_two_pow_sub_one_eq_mod _ 40

private theorem unit_deg_check : ∀ i : Fin 80,
    (jac i 79).large < 2 ^ (40 * (11 - gDeg i.val)) := by
  decide +kernel

private theorem unit_short (i : Fin 80) : (jac i 79).large < 2 ^ (40 * 11) :=
  (unit_deg_check i).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 40 (Nat.sub_le 11 _)))

private theorem digit_zero_of_gt (i : Fin 80) (j : ℕ) (hj : 10 - gDeg i.val < j) :
    digit i j = 0 := by
  rw [digit_eq]
  have h1 : 11 - gDeg i.val ≤ j := by have := gDeg_le i; omega
  have hlt : (jac i 79).large < 2 ^ (40 * j) :=
    (unit_deg_check i).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 40 h1))
  rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

private def normalRowTerms (i : ℕ) : List (ℕ × ℕ) :=
  withNat (lookup QcrSeedTraceKernelData.data (i * 80 + 79)).large fun v =>
  withNat (gDeg i) fun d =>
  withNat (basisCode11 i) fun bc =>
  (List.range 11).map fun j =>
    (j + 11 * (10 - d - j) + bc, (v >>> (40 * j)) &&& nat_lit 0xffffffffff)

private def normalEval (W : ℕ) : ℕ :=
  let rows := (List.range 80).map fun i => mergeAllW W 4 (normalRowTerms i)
  match mergeAllW W 7 rows with
  | (o, val) => if W = 0 then val else val <<< (W * o)

private def normalPoly : QcrSeedTraceST.P :=
  ∑ i : Fin 80, ∑ j : Fin 11,
    C (digit i j.val : SeedField) * (X 0 ^ j.val * X 1 ^ (10 - gDeg i.val - j.val)) *
      basisPolynomial i

private def normalUni : Polynomial ℕ :=
  ∑ i : Fin 80, ∑ j : Fin 11,
    Polynomial.monomial (j.val + 11 * (10 - gDeg i.val - j.val) + basisCode11 i.val) (digit i j.val)

private theorem list_range_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private theorem retained_fin0 : Fin.ofNat 6 ((0 : Fin 4).val + 2) = 2 := rfl
private theorem retained_fin1 : Fin.ofNat 6 ((1 : Fin 4).val + 2) = 3 := rfl
private theorem retained_fin2 : Fin.ofNat 6 ((2 : Fin 4).val + 2) = 4 := rfl
private theorem retained_fin3 : Fin.ofNat 6 ((3 : Fin 4).val + 2) = 5 := rfl

private theorem normalUni_map :
    normalUni.map (Nat.castRingHom SeedField) = kron11 SeedField normalPoly := by
  simp only [normalUni, normalPoly, Polynomial.map_sum, map_sum, Polynomial.map_monomial]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [basisPolynomial, retainedMonomial, Fin.prod_univ_four,
    retained_fin0, retained_fin1, retained_fin2, retained_fin3,
    map_mul, map_pow, kron11_X, kron11_C,
    w11_0, w11_1, w11_2, w11_3, w11_4, w11_5, pow_zero, one_pow, one_mul,
    ← pow_mul, ← pow_add, mul_assoc, ← gExp_eq]
  congr 2
  dsimp only [basisCode11]
  have h1 : ∀ a b e0 e1 e3 : ℕ,
      a + 11 * b + 121 * (e0 + 11 * (e1 + 11 * e3)) =
        a + (11 * b + (121 * e0 + (1331 * e1 + 14641 * e3))) := by
    intro a b e0 e1 e3; ring
  exact h1 _ _ _ _ _

private theorem normalUni_eval (W : ℕ) : normalUni.eval (2 ^ W) = normalEval W := by
  have hrow (i : Fin 80) :
      (∑ j : Fin 11, (Polynomial.monomial (j.val + 11 * (10 - gDeg i.val - j.val) + basisCode11 i.val)
        (digit i j.val)).eval (2 ^ W)) =
        (mergeAllW W 4 (normalRowTerms i.val)).2 * 2 ^ (W * (mergeAllW W 4 (normalRowTerms i.val)).1) := by
    rw [mergeAllW_sound W 4 _ (by simp only [normalRowTerms, withNat_eq, List.length_map, List.length_range]; decide)]
    simp only [normalRowTerms, withNat_eq, evalPairs, List.map_map, Function.comp_def,
      Polynomial.eval_monomial, ← pow_mul]
    rw [list_range_sum, ← Fin.sum_univ_eq_sum_range _ 11]
    rfl
  have htot : normalUni.eval (2 ^ W) =
      evalPairs W ((List.range 80).map fun i => mergeAllW W 4 (normalRowTerms i)) := by
    simp only [normalUni, Polynomial.eval_finsetSum, hrow]
    rw [evalPairs, List.map_map, Function.comp_def, list_range_sum, ← Fin.sum_univ_eq_sum_range _ 80]
  rw [htot, ← mergeAllW_sound W 7 _ (by simp only [List.length_map, List.length_range]; decide), normalEval]
  by_cases hW : W = 0
  · subst hW; simp only [↓reduceIte, zero_mul, pow_zero, mul_one]
  · simp only [hW, ↓reduceIte, Nat.shiftLeft_eq]

private theorem normal_hom_deg : normalPoly.IsHomogeneous 10 ∧ normalUni.natDegree ≤ 146410 := by
  refine ⟨MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.IsHomogeneous.sum _ _ _ (fun j _ => ?_)),
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_))⟩
  · by_cases hle : j.val ≤ 10 - gDeg i.val
    · have hbasis : (basisPolynomial i).IsHomogeneous (gDeg i.val) := by
        simp only [basisPolynomial, retainedMonomial, Fin.prod_univ_four,
          retained_fin0, retained_fin1, retained_fin2, retained_fin3, gDeg, ← gExp_eq]
        have hmul := ((((MvPolynomial.isHomogeneous_X SeedField (2 : Fin 6)).pow (gExp i.val 0)).mul
          ((MvPolynomial.isHomogeneous_X SeedField (3 : Fin 6)).pow (gExp i.val 1))).mul
          ((MvPolynomial.isHomogeneous_X SeedField (4 : Fin 6)).pow (gExp i.val 2))).mul
          ((MvPolynomial.isHomogeneous_X SeedField (5 : Fin 6)).pow (gExp i.val 3))
        have hdeg : 1 * gExp i.val 0 + 1 * gExp i.val 1 + 1 * gExp i.val 2 + 1 * gExp i.val 3 =
            gExp i.val 0 + gExp i.val 1 + gExp i.val 2 + gExp i.val 3 := by
          simp only [one_mul]
        rwa [hdeg] at hmul
      have hterm := ((MvPolynomial.isHomogeneous_C (Fin 6) (digit i j.val : SeedField)).mul
        (((MvPolynomial.isHomogeneous_X SeedField 0).pow j.val).mul
          ((MvPolynomial.isHomogeneous_X SeedField 1).pow (10 - gDeg i.val - j.val)))).mul hbasis
      have hdeg : 0 + (1 * j.val + 1 * (10 - gDeg i.val - j.val)) + gDeg i.val = 10 := by
        have := gDeg_le i; omega
      rwa [hdeg] at hterm
    · rw [digit_zero_of_gt i j.val (Nat.lt_of_not_ge hle), Nat.cast_zero, map_zero, zero_mul, zero_mul]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · by_cases hle : j.val ≤ 10 - gDeg i.val
    · refine (Polynomial.natDegree_monomial_le _).trans ?_
      have hdeg : j.val + (10 - gDeg i.val - j.val) + gDeg i.val = 10 := by
        have := gDeg_le i; omega
      dsimp only [basisCode11]
      have h1 : ∀ a b e0 e1 e2 e3 : ℕ, a + b + (e0 + e1 + e2 + e3) = 10 →
          a + 11 * b + 121 * (e0 + 11 * (e1 + 11 * e3)) ≤ 146410 := by
        intro a b e0 e1 e2 e3 hs
        have : 146410 = (a + b + (e0 + e1 + e2 + e3)) * 14641 := by rw [hs]
        rw [this]
        have : (a + b + (e0 + e1 + e2 + e3)) * 14641 =
            (a + 11 * b + 121 * (e0 + 11 * (e1 + 11 * e3))) +
              (14640 * a + 14630 * b + 14520 * e0 + 13310 * e1 + 14641 * e2) := by ring
        rw [this]
        exact Nat.le_add_right _ _
      exact h1 _ _ _ _ _ _ hdeg
    · rw [digit_zero_of_gt i j.val (Nat.lt_of_not_ge hle), Polynomial.monomial_zero_right,
        Polynomial.natDegree_zero]
      exact Nat.zero_le _

-- Six flat packed ideal-membership quotients (sorted 32-bit leaf words).
private def qLen0 : ℕ := 408
private def qData0 : ℕ := nat_lit 0x3d600000045010000c5001001b5000100a5000015d5100002b402000124011000140101063401001264110004b400200254001102d400101554101006a4000200c4000112d41001015400002254100013d4200006b30300018302100023020103a302001283120000b3012000b3011101e301101013111002c30102056301011083110102b3010020e3110016a32100047300300313002100c3002016131020060300120353001114b310110153001023a310101043201006c30003003300021373100203e30001238310011113200105930000367310002373200015c33000050204000452031006620301011203001292130002d2022004c2021100c202101292121003020202022202011262120105b2020021c2120014b222000392013004e20121069201201472112003b201120442011116120110216211101562211004a2010305c20102132211020122010120521101156221010162010032621100264221001682310005d2004001f200310142003014f210300422002206a2002110f2102106c2002024e21020156220200592001304d2001216b2101205a2001124521011148220110492001034e210102192201011e230100262000402620003108210030112100211222002022200013432100124f220011012300106721000331220002132300016b2400001b1050000d1041001e104010521040012411400030103200501031103f10310144113100101030200d103011551130101710300224113001641230001110230046102210041022015d112200141021206a102111011121100e1021022f1121011112210064102030491020213611202039102012651120111c12201002102003511120025e1220011b1320005e1014000c1013104f1113003d1012201d101211241112100b1012024d11120118121200111011306110112143111120571011123d1111114112111045101103181111021112110114131100301010400910103116111030201110216c1210203f1010130f1110120e1210114e13101036111003241210021d13100162141000471005001f1004104d1004012a1104002410032013100311401103102a11030165120300051002303c1002213111022068100212261102111c1202105a1102021e120201031001401e1001314a1101304e1101210c120120261001135c1101120e1201111f1301104f110103191201022b1301012a1401000f1000502e1000413b110040581100313012003050120021081300204c110013141200124c130011221400104812000319130002491400016b1500000e006000490051000a005010200050015401500050004200510041105c0041013d01410022004020220040110d01401027004002200140014902400060003300650032106000320120013200490031201a00311107013110650031022e013101590231000c003030310030214a0130204b0030124d0130113f023010660030032101300251023001500330005c0024004c0023101f002301350123005b0022202c00221137012210310022022f0122012c022200610021303b0021215c01212032002112200121114e02211014002103270121022c0221012a0321000c0020400a002031160120301f01202106022020350020136b012012600220113b032010290120034e022002200320010d042000560015004c00141037001401310114004b0013204200131109011310520113011a0213003e0012301000122124011220200012120b011211430212102d0112023a02120131031200440011400a001131550111303f011121610211203e00111366011112650211111f0311105e0111032d021102260311012b041100460010504c001041480110405f0110313602103052021021510310206201101331021012090310113704101015021003180310022d0410014c0510003e000600560005102e000501350105004d0004202f0004112e01041035010401600204000c000330680003211a010320360103113b02031068020301110303000c0002403d0002312b010230010102215b0202205401021243020211140302100702020240030201310402002e000150660001411c0101403501013161020130200201210d030120510101134c0201120a0301113b040110220201034b0301024c0401015e0501000f000060210000513301005061010041400200404402003119030030620300210a040020250200134b030012170400114e050010660300033d040002440500013d060000
private def qLen1 : ℕ := 405
private def qData1 : ℕ := nat_lit 0x20600000335010004f500100555000104f5000011e51000006402000474010104e401001204110003d4002003940011018400101234101003540002066400011194100105c4000025b4100013342000025303000583021000a3020101d302001283120001f301200293011100830110116311100493010201b301011433110103c301002593110013a321000543003005d30021015300201033102004b300120623001113c3101105c3001022a310101023201003930003061300021143100204030001252310011353200100b3000034f310002633200010c3300006820400061203100602030104620300127213000202022003e202110272021015d2121005020202013202011052120106b202002512120016022200046201300182012104b201201162112003f2011204520111119211110222011025a2111010c221100492010304b20102135211020312010125f211011312210105620100331211002282210015e2310000320040001200310432003011821030046200220132002115e2102100620020208210201342202003b2001300f200121062101200520011212210111082201106b2001035921010211220101342301000820004039200031332100301a210021492200200e2000133b2100123a220011592300102421000323220002022300016c1050003f1041002810401042104001531140006b103200571031103410310110113100571030200b1030115d113010461030023f1130012d1230000c102300411022105f1022014e11220045102120481021110c112110071021023d11210154122100361020302d1020211d1120206a1020124f1120113b122010611020034f1120021f1220012a132000411014005410131005101301521113004410122024101211671112102b1012025b1112013a12120062101130171011215e111120331011124d11111122121110161011035c1111020d1211014913110010101040051010313411103027111021281210203a10101336111012091210110d131010031110033c1210024113100109141000481005006710041009100401151104003a10032029100311231103101a1103013f1203000210023018100221691102201e1002122811021141120210051102024d120201041302002510014065100131291101304c1101213412012063100113351101123c12011144130110471101034e1201020213010145140100011000503c10004143110040571100313a120030651200212813002059110013511300110c140010041200032c1300020c140001131500001a006000120051005c00501018005001670150005f0042006b0041101b0041011f0141005e004020200040112d014010130040025801400167024000650033005f00321043003201430132004c0031201100311101013110390031023f013101670231002a003030190030213d0130203000301206013011220230102a0030036c0130020802300124033000220024001e0023106c00230114012300500022201c002211600122102100220240012201440222003f0021212c0021126c0121110902211062002103100121026c022101220321006b0020402b002031040120302501202111022020090020130d0120123b02201116032010510120031f0220024e032001520420004e0015000d00141016001401620114001e001320230013114c01131051011301080213000300123032001221270112201a001212270112112d02121039011202440212014a0312001900114036001131110111210b02112040001113100111122d0211112d0311105a011103010211025f0311010f041100310010502400104134011040440110314d021030450210215f031020420110136a02101257031011420410105c021003660310024104100143051000030006004e0005103e0005012b010500090004206a0004114f0104102b010401260204005c0003306b000321360103202401031153020310150203010c0303005c00024044000231270102302c01022147020220290102121402021101030210430202023c030201140402005b000150310001415001014052010131310201301d0201211a0301203b0101133e020112160301114d0401100e0201030b03010262040101580501001a0000604d0000514a010050600100414d02004028020031560300305d03002104040020690200130a0300125d040011300500102a030003240400024505000107060000
private def qLen2 : ℕ := 409
private def qData2 : ℕ := nat_lit 0xd60000051501000415001003c5000106350000166510000244020002340110035401010154010016b411000494002003d400110564001014241010012400020414000113c41001048400002144100010f4200001c303000653021004130201067302001303120001e3012001230111016301101573111003d301020633010114a3110101a30100227311001183210004230030015300210273002014b310200443001202330011118310110483001025c310101413201002b3000305330002154310020583000123b3100113c320010383000035a310002023200016a3300006720400010203100442030102020300109213000142022004a2021101a202101172121004820202050202011582120106720200247212001362220000420130067201210662012010821120040201120672011115d21111005201102392111010f221100162010305220102166211020132010123e2110115b2010034b211002332210016723100053200400372003104920030105210300042002205c200211392102105a20020213210201212202004c20013025200121122101204b20011224210111112201104f200103122101024d2201012e2301004d2000402d200031062100303b21002164220020652000134c210012242200114323001068210003212200024723000157240000111050006b10410001104010201040011311400006103200411031102b103101531131003610302056103011121130105b1030024c1130012d12300018102210231022015611220039102120571021110c1121106510210252112101141221000b102030551020214e112020671020125f11201154122010261020035a112002191220016b1320001e101400221013102e1013016011130007101220161012111811121064101202341112014a1212000910113026101121081111205d101112471111110f121110031011033b111102291211016413110025101040651010312b11103057111021421210206b101013361110125f121011141310102d11100310121002271310014214100001100500411004102910040169110400161003202b1003114b1103102a1103013c1203006a100230491002216c1102200e1002124c110211121202104b1102024a120201661302005a10014047100131671101302a110121671201204410011360110112371201111213011054110103121201025513010143140100521000500b1000410f11004056110031661200304f1200211d1300201b110013131200120e1300115c1400103c1200031813000268140001601500002c0060006c005100450050105a005001440150005d004200290041104e00410115014100440040203c004011630140106300400236014001570240006a0033005b003210170032013e013200060031200d003111030131105e003102390131014a023100640030302500302108013020680030125c0130113502301055003003500130024a0230014b0330004c0024001900231002002301160123006200222015002211340122103b00220265012201160222003f002130430021215901212022002112500121114102211035002103500121020302210159032100200020401d0020312701203033012021350220201a0020133c012012410220112d0320101001200319022002130320015a04200065001500450014104c001401030114004000132009001311130113101c0113013b0213003200123022001221130112203f001212380112115a0212105c0112024b021201200312000a00114001001131650111300101112127021120580011130201111262021111520311102a0111031f0211025f0311010e0411000800105060001041030110401d0110316b021030460210212803102009011013050210120e0310115e041010480210030e031002620410013c05100032000600650005101000050163010500290004203b0004116b010410630104012702040050000330030003211c01032057010311330203103e020301200303005000024007000231690102302b0102211602022046010212620202110703021018020202430302015e040200450001500a000141140101400b0101314a02013064020121120301200d010113330201124c03011117040110650201030a0301024d0401011e050100380000601f000051540100502e0100411d0200402b0200313d030030140300215104002031020013170300120f0400111b050010550300034b0400025305000127060000
private def qLen3 : ℕ := 408
private def qData3 : ℕ := nat_lit 0x4160000004501000445001001150001007500001645100001e4020001a40110039401010254010015e411000264002001340011003400101684101001a4000203a4000112e41001017400002664100011a4200005a3030001b3021005d3020100b3020010831200057301200043011101c301101023111002c30102047301011593110104730100264311001143210006130030013300210153002014631020063300120503001114831011017300102233101010b32010036300030163000213a31002010300012243100115d3200101e30000360310002203200010e330000142040002f2031006b2030104a203001212130004320220053202110692021011a21210018202020382020110d212010242020022d2120015f2220006c201300512012106620120165211200192011203d20111129211110212011026721110125221100332010305c2010213f211020562010120d211011112210104c2010032e21100269221001542310001b200400112003105020030125210300022002203a2002113e210210382002021f2102012e2202006c2001300d2001212721012053200112372101110e22011036200103692101021e22010155230100472000402f2000314721003032210021642200203a20001323210012462200112e2300100921000312220002242300015024000002105000081041000e10401017104001481140002f1032002410311036103101211131000e1030202c10301153113010011030023b1130013f1230000c102300031022102e10220121112200401021205f102111451121102010210239112101061221000d10203046102021091120204f1020120d112011481220106a102003621120026c122001311320000b1014000810131023101301381113003a1012203410121114111210261012023711120147121200591011305d101121461111206c1011126c111111651211103c1011036011110211121101111311001d101040551010313b11103012111021341210204510101342111012221210113c1310101c111003131210020c1310011f14100037100500451004104b100401681104000b100320151003114f1103101e1103015a120300351002305b100221551102203e1002124811021150120210531102021f12020157130200261001403d100131051101300b110121651201203410011364110112511201114e1301102d1101035d1201026013010152140100241000504f1000415811004028110031091200305c12002120130020681100130a120012471300115d1400100112000309130002601400013915000044006000190051001b0050103800500104015000420042006500411022004101070141005a004020160040115f01401008004002560140012a0240005b00330004003210430032013d013200010031200d003111280031024f0131013702310042003030350030213b013020260030121701301120023010410030031601300231023001420330002800240049002310680023012f012300310022200f0022111d0122105a00220212012201130222004c0021304600212160012120630021123d012111320221104f0021036a01210209022101390321004e002040490020310f012030630120211302202054002013230120124402201121032010660120030c022002200320014d04200069001500080014102600140120001320540013114801131049011301110213001900123011001221280112203d00121218011211050212106001120268021201230312003400114031001131680111302c0111211b021120100011135e0111120c021111050311104d0111031d0211026c0311012b04110044001050650010412e0110406b0110313a0210304d0310204701101361021012380310116c041010170210030a0310022c04100119051000190006006900051008000501680105004b0004205400041112010410680104010c02040028000330380003210e010320290103112c0203106c0203014f030300280002403a0002316b0102304c010221390202205c01021229020211030302102c020202270302012c040200670001505a0001410c0101404f0101312b02013053020121210301202a0101135f02011265030111610401103a020103170301023604010159050100010000605f00005145010050070100411e0200406a0200316c03003021030021220400206c0200133b030012600400114905001041030003610400025105000126060000
private def qLen4 : ℕ := 408
private def qData4 : ℕ := nat_lit 0x426000005e501000355001003d500010065000015c5100002340200052401100364010106b4010012b411000204002002d4001102c4001012241010047400020694000113c4100105540000239410001544200001930300022302100473020103c3020013f3120001f3012003230111014301101613111004d301020383010114a31101023301002523110014a321000423003004b3002100b3002014631020017300120013001115f31011055300102093101012f320100073000305030002116310020073000120c31001152320010363000035b3100023a32000167330000332040002d2031005a2030103d203001182130005e2022001c20211055202101192121002d202020682020110c212010172020025d212001022220005c2013003e20121043201201472112000d20112009201111412111106a2011025d2111011c2211006920103039201021142110200320101209211011112210100620100349211002522210011f2310000c20040034200310012003014c2103000e2002201d2002112b2102104f20020262210201272202004520013023200121412101205420011260210111452201100a2001035121010210220101122301004320004001200031092100306a2100210f22002027200013382100126c22001111230010262100033a220002342400004d1050000410410042104010661040011d11400037103200611031106b103101691131003b10302047103011261130106b103002591130015e1230001310230003102210041022013311220002102120091021110b1121105a1021024d1121015e1221006b1020305a1020214d1120204d1020125f112011251220103c1020033a1120024e122001361320003e10140054101310481013011c1113004f1012205610121118111210031012021211120111121200351011303910112161111120231011125a111111681211106c1011035811110263121101041311002b1010400c101031111110306911102157121020251010136211101255121011091310105e11100367121002261310013f1410003a10050022100410591004015a1104004d1003204d10031118110310351103015f1203002c1002305c1002215111022044100212691102113f12021054110202011202013b1302006110014006100131021101302211012160120120321001134c1101120f1201110c130110511101030c120102561301013d1401003a10005036100041141100403911003127120030201200215a130020641100131c120012241300111a14001059120003241300022e14000124150000390060000100510015005010170050011f01500043004200150041100a0041014f014100370040206a00401136014010680040025f014001570240002a003300350032100d0032016c0132005000312001003111690131102200310265013101670231006100303026003021250130202c003012130130112a023010080030031101300268023001470330000f002400490023106a0023013b012300100022201500221154012210350022025c01220144022200580021300b0021215f012120680021126801211151022110370021035e012102460221013f032100190020406000203125012030690120216c022020400020130e012012030220111e0320101f0120034802200221032001160420005100150034001410300014010801140006001320370013113d0113103301130163021300420012300a0012212601122058001212090112112a011202260212014e03120032001140230011310b0111303d01112169021120070011131001111265021111510311105f011103080211024b0311016904110015001050080010412f011040170110315e0210305e021021170310206a011013680210125203101168041010550210031203100252041001360510004200060051000510380005014a010500590004202b0004113d0104104a0104010f0204003e00033041000321620103202e010311020203105b0203010c0303003e0002404f0002315f01023060010221090202200d010212360202110703021065020202240302014b040200620001502a01014037010131420201303d0201214403012020010113570201124503011158040110270201034e0301022d0401010e050100210000601b0000512b010050650100414a020040440200312d030030070300211604002014020013150300124f0400114405001008030003010400021605000109060000
private def qLen5 : ℕ := 1280
private def qData5 : ℕ := nat_lit 0x49800000047010006670010003700010347000012f71000064602000656011005c6010100e60100146611000076002000b600110226001013c600020076000115a61001034600002466100010162000014503000615021000f50201028502001015120003a5012005e5011104e50110141511100275010205f5010110d511010165010023e5110015c5210002350030056500210045002013e510200125001200450011104510110425001023a51010134520100485000305b5000212b510020405000121f5100110752001013500003415100025e520001545300002d4040001a403100294030102f4030011b4130000b4022001a402110434021012f41210021402020474020112941201035402002134120012b4220003b4013004f4012102940120127411200534011202940111137411110314011026c4111010e4211001a4010302d40102118411020624010122b41101140421010634010035f4110020e421001494310003440040015400310504003016b41030055400220034002115441021027400202554102013b4202006c4001305c4001214441012059400112424101112d4201102d40010314410102174201013d430100474000401840003142410030074000222141002107420020014000135c4100122342001121430010114000044a4100030c4200024c4300013a440000313050003a3041002630401063304001463140000e3032002e303110513031015331310039303020683030115c313010053030020231300129323000433023002b3022100b3022015c3122001a30212019302111203121100a30210254312101273221000b3020300a302021153120202530201262312011353220104f3020033c312002653220014b332000083014002d30131054301301653113005a30122059301211053112106830120268311201053212004a301130293011216b31112050301112173111113a3211100730110357311102653211015f3311002f30104019301031303110301d3010223c3110215e3210203b30101346311012353210110f3310100a30100404311003653210024e331001273410001530050041300410493004010e31040048300320193003112e310310263003021c3103010b32030020300230153002214631022016300212213102115a3202106a300203363102020b320201533302001a30014032300131373101301c30012241310121163201205d300113183101120f32011123330110343001046631010342320102013301012734010036300050203000416a310040083000325831003168320030653000235a310022153200214f33002031300014683100135a3200124b3300115c3400106130000567310004683200032b3300025f3400012d350000392060003720510026205010192050013821500022204200382041103e20410115214100102040200e2040110221401040204002162140012b224000382033001a20321046203201642132003d2031204b203111062131105b2031022e2131014e22310064203030522030215121302027203012262130111c2230105d2030031521300229223001412330006a2024006320231053202301162123006320222013202211662122100e202202362122014222220041202130272021215d212120442021120b21211103222110392021032121210262222101532321002d202040282020312e212030502020224c21202167222020442020134e212012212220113c232010632020041121200353222002282320013e24200037201500572014105e201401102114003b201320432013115f21131019201302392113016b22130047201230362012213e2112206020121244211211452212101220120335211202282212013a2312001d20114003201131192111304e20112219211121182211203c201113242111123422111168231110332011041c2111030a221102192311011924110066201050202010413b21104023201032172110311c2210305520102360211022542210211e23102024201014182110136822101265231011472410100220100529211004192210032b231002612410012125100024200600052005106c20050103210500362004200d200411342104105c2004026721040143220400442003300320032156210320202003121e2103110c2203100d2003031e210302502203014b230300332002405920023128210230332002224621022141220220042002134d21021232220211412302105b20020467210203642202020b2402002f2001500d2001411021014010200132692101310a220130602001231e21012251220121352301206320011402210113572201125e23011119240110662001051b210104292201031f2301021b240101582501005b20006027200051122100500f2000425e210041362200406a2000330a21003223220031682300303b2000246721002350220022692300211324002021200015022100142f22001362230012642400111c2500106c200006692100056922000414230003462400024b25000122260000241070004510610005106010461060016a11600028105200321051103f1051014c115100381050203c10501129115010411050021a115001641250002f10430034104210571042013e1142002410412022104111591141103d1041023911410134124100261040302e104021241140206b1040124b114011411240102b10400305114002411240012f13400055103400381033102d103301071133003610322034103211181132101210320219113201451232005d10313054103121401131204c103112561131113d123110591031036811310242123101461331005d1030315a1130304d103022521130211a1230204b1030136c113012471230112f1330101b10300443113003351230026413300105143000061025000b10241015102401131124001b102320111023110a112310271023025311230139122300281022304b1022213f112220171022122711221127122210031022030c112202071222010713220059102140071021314a1121306c1021226c11212139122120061021136a112112171221111d1321102d102104601121034a12210232132101611421006810205061102041591120403c10203238112031131220303c10202312112022331220210f1320201e102014441120133e1220121b1320116c14201053102005601120044d122003561320024b142001631520004710160039101510601015015e11150009101420381014113811141014101402201114016a121400291013306010132113111320361013122f111311521213105e101303651113020a121301491313005d1012402e101231411112306b10122269111221461212202810121358111212471212113c1312100210120451111203301212024a13120109141200471011505c1011416411114058101132351111315d1211303f101123301111225d121121461311205a101114661111132a12111224131111531411106510110503111104081211035b13110264141101541511000d10106017101051051110504e101042631110411c12104053101033691110324512103167131030131010245d1110230e12102214131021061410203c1010150111101423121013421310125b141011441510101f1010060d1110050e121004241310030f14100260151001091610003d100700291006104910060132110600011005205e1005113e1105101f10050209110501221205005e100430671004211411042059100412391104110c120410121004035d110402181204012a1304000c100340291003312111033033100322641103211a120320411003135d1103122a120311411303105a10030413110303381203026b130301011403004810025040100241641102401510023225120230071002232a1102223a120221011302202f100214691102130c12021268130211161402100410020508110204321202035a1302023114020104150200191001600d100151181101500c1001424c110141541201405310013346110132201201314d1301302b1001240f110123271201221a1301213f1401205d1001154a110114211201134a1301121d140111161501104d1001066311010567120104651301034914010265150101171601005c1000704f100061441100606910005226110051061200506210004312110042341200414c13004003100034471100334912003225130031661400303310002522110024541200231613002235140021181500202710001660110015261200143e13001338140012511500113916001056100007281100060b1200050f1300046b140003411500022716000165170000570080006500710039007010510070016c01700020006200020061103c0061011d01610022006020080060115c0160104e00600252016001640260001700530018005210560052016001520023005120160051114e01511039005102080151010d0251002e00503025005021240150205e0050124a0150111e025010550050035901500203025001030350005d004400070043104100430168014300400042202e0042116501421006004202620142013602420024004130480041211a014120110041126b014111270241103a0041036b01410236024101200341001a00404044004031280140304400402236014021630240205600401344014012520240113d0340104e0040040b014003220240022e03400108044000680035004e0034104c0034016c0134000d00332048003311520133101f0033023c0133016a02330044003230230032214c0132200900321234013211150232100b003203500132025f023201200332004c00314013003131570131300e003122120131216c02312044003113530131124a023111050331102f003104190131034c0231022a033101430431001c00305067003041620130401400303226013031030230302e0030230c0130222902302167033020640030142e0130131f0230120a0330113c04301015003005290130040f0230035f0330020a04300125053000320026002c0025104d002501550125004d00242044002411530124104d002402440124016b0224003a002330460023210201232059002312510123112e022310270023035d01230219022301430323003c002240400022315a0122302f002222460122215402222016002213360122123f0222111d0322100f002204670122036a022202390322010604220019002150170021414a0121405b002132400121311902213059002123260121224c022121370321203e002114030121136602211218032111170421102a002105120121043b0221031e0321026a0421011f0521005e0020600a00205128012050600020423801204150022040240020335901203207022031360320301200202430012023020220223c0320213d042020050020154101201441022013100320120a042011330520102c002006610120050b02200431032003620420022f0520014906200040001610570016015901160044001520160015113d011510040015021e0115013a021500470014300900142107011420040014122301141107021410470014030c0114025c021401460314003f0013405700133163011330680013221601132146021320380013132e01131240021311620313105e011303270213025803130152041300430012501c0012414c0112404a0012326801123128021230390012232f0112226b0212212b0312201f001214470112134c021212480312116004121033001205630112046b0212032d0312020a041201210512001b001160500011510c01115019001142300111411a0211402600113317011132180211311103113039001124650111230e0211221d031121690411200900111551011114190211132a0311124b0411113505111024001106420111051a0211040103110356041102510511015b061100250010703100106115011060300010525501105111021050070010432301104214021041030310402d0010343e0110334302103205031031660410304f0010253601102466021023010310224b0410213405102026001016570110151702101427031013300410124a051011180610103600100745011006610210050f03100419041003240510021f06100150071000500008003f0007103e00070156010700260006204d000611160106104f000602190106014b0206006900053069000521260105201f0005125101051120020510120005036301050235020501640305002a000440180004315901043046000422400104210c020420400004130701041268020411150304103b000404590104033e0204023b0304014c040400620003504c000341640103402d0003322101033151020330320003232801032205020321630303204f0003141a0103131002031234030311230403105d000305040103042e0203032c030302090403011005030026000260170002510801025012000242500102414a0202403d0002331201023231020231430302302c0002245b010223030202226b0302210504022054000215390102144d02021349030212240402114b05021052010205510202045e030203460402021c050201660602004600017030000161390101600f00015208010151390201500b0001435001014247020141040301402a0001345d010133210201324f030131170401303700012545010124400201235303012237040121350501202b0001166b0101154d0201142c030113130401123c0501114b0601101700010745010106380201054d0301040404010347050102230601015b070100570000804800007121010070240000620c0100616902006050000053250100522a0200510e03005055000044690100435a0200424e030041040400404e0000351f0100342802003321030032190400316605003046000026210100250402002426030023530400220e050021070600205e000017680100160a0200156b0300143604001347050012130600111f070010560000085c0100072d020006170300054b04000420050003140600022407000151080000

private def idealEval (W : ℕ) : ℕ :=
  flatEval W qLen0 qData0 * termsEval W (SeedGenerators.terms 0) +
  flatEval W qLen1 qData1 * termsEval W (SeedGenerators.terms 1) +
  flatEval W qLen2 qData2 * termsEval W (SeedGenerators.terms 2) +
  flatEval W qLen3 qData3 * termsEval W (SeedGenerators.terms 3) +
  flatEval W qLen4 qData4 * termsEval W (SeedGenerators.terms 4) +
  flatEval W qLen5 qData5 * termsEval W (SeedGenerators.terms 5)

private def idealPoly : QcrSeedTraceST.P :=
  flatPoly 12 qLen0 qData0 * shiftedGenerators 0 +
  flatPoly 12 qLen1 qData1 * shiftedGenerators 1 +
  flatPoly 12 qLen2 qData2 * shiftedGenerators 2 +
  flatPoly 12 qLen3 qData3 * shiftedGenerators 3 +
  flatPoly 12 qLen4 qData4 * shiftedGenerators 4 +
  flatPoly 12 qLen5 qData5 * shiftedGenerators 5

private def idealUni : Polynomial ℕ :=
  flatUni 12 qLen0 qData0 * termsUni (SeedGenerators.terms 0) +
  flatUni 12 qLen1 qData1 * termsUni (SeedGenerators.terms 1) +
  flatUni 12 qLen2 qData2 * termsUni (SeedGenerators.terms 2) +
  flatUni 12 qLen3 qData3 * termsUni (SeedGenerators.terms 3) +
  flatUni 12 qLen4 qData4 * termsUni (SeedGenerators.terms 4) +
  flatUni 12 qLen5 qData5 * termsUni (SeedGenerators.terms 5)

private def fullPolyCheck : Bool :=
  flatHomCheck 6 12 qLen0 qData0 &&
  flatHomCheck 6 12 qLen1 qData1 &&
  flatHomCheck 6 12 qLen2 qData2 &&
  flatHomCheck 6 12 qLen3 qData3 &&
  flatHomCheck 6 12 qLen4 qData4 &&
  flatHomCheck 8 12 qLen5 qData5 &&
  withPN (evalDet4PN 0) (fun d0 =>
    decide (d0.1 + 108 * (d0.2 + normalEval 0 + idealEval 0) < 2 ^ 60)) &&
  withPN (evalDet4PN 60) (fun d60 =>
    withNat (d60.1 + 108 * (d60.2 + normalEval 60 + idealEval 60))
      (QcrSeedTraceCert.allZeroLand1 (QcrSeedTraceCert.limbMask 60 53 146411)))

attribute [local irreducible] fullPolyCheck

private theorem polynomial_cert : fullPolyCheck = true := by
  decide +kernel

private theorem idealPart_zero : rhoShift idealPoly = 0 := by
  simp only [idealPoly, map_add, map_mul, rhoShift_generators_matrix, mul_zero, add_zero]

private theorem determinant_normal :
    rhoShift (QcrSeedTraceCert.shiftAlg seedJacobianPolynomialMatrix.det) =
      rhoShift normalPoly := by
  have hc := polynomial_cert
  unfold fullPolyCheck at hc
  simp only [Bool.and_eq_true, withPN_eq, decide_eq_true_eq, withNat_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hq0, hq1⟩, hq2⟩, hq3⟩, hq4⟩, hq5⟩, hmass⟩, hzero⟩ := hc
  have h0 := flatHomCheck_sound 6 12 qLen0 qData0 hq0
  have h1 := flatHomCheck_sound 6 12 qLen1 qData1 hq1
  have h2 := flatHomCheck_sound 6 12 qLen2 qData2 hq2
  have h3 := flatHomCheck_sound 6 12 qLen3 qData3 hq3
  have h4 := flatHomCheck_sound 6 12 qLen4 qData4 hq4
  have h5 := flatHomCheck_sound 8 12 qLen5 qData5 hq5
  have hg0 := terms_hom_deg 0
  have hg1 := terms_hom_deg 1
  have hg2 := terms_hom_deg 2
  have hg3 := terms_hom_deg 3
  have hg4 := terms_hom_deg 4
  have hg5 := terms_hom_deg 5
  have hidealHom : idealPoly.IsHomogeneous 10 :=
    (((((h0.1.mul hg0.1).add (h1.1.mul hg1.1)).add (h2.1.mul hg2.1)).add
      (h3.1.mul hg3.1)).add (h4.1.mul hg4.1)).add (h5.1.mul hg5.1)
  have hidealDeg : idealUni.natDegree ≤ 146410 :=
    natDegree_add_le
      (natDegree_add_le
        (natDegree_add_le
          (natDegree_add_le
            (natDegree_add_le
              (Polynomial.natDegree_mul_le_of_le h0.2 hg0.2)
              (Polynomial.natDegree_mul_le_of_le h1.2 hg1.2))
            (Polynomial.natDegree_mul_le_of_le h2.2 hg2.2))
          (Polynomial.natDegree_mul_le_of_le h3.2 hg3.2))
        (Polynomial.natDegree_mul_le_of_le h4.2 hg4.2))
      (Polynomial.natDegree_mul_le_of_le h5.2 hg5.2)
  have hidealMap : idealUni.map (Nat.castRingHom SeedField) = kron11 SeedField idealPoly := by
    simp only [idealUni, idealPoly, Polynomial.map_add, Polynomial.map_mul, map_add, map_mul,
      flatUni_map, termsUni_map, SeedGenerators.source_eq]
  have hidealEval (W : ℕ) : idealUni.eval (2 ^ W) = idealEval W := by
    simp only [idealUni, idealEval, Polynomial.eval_add, Polynomial.eval_mul, flatUni_eval,
      termsUni_eval W _ (terms_deg_check 0).1, termsUni_eval W _ (terms_deg_check 1).1,
      termsUni_eval W _ (terms_deg_check 2).1, termsUni_eval W _ (terms_deg_check 3).1,
      termsUni_eval W _ (terms_deg_check 4).1, termsUni_eval W _ (terms_deg_check 5).1]
  let P : Polynomial ℕ :=
    (det4PP jacEntryPP).1 + Polynomial.C 108 * ((det4PP jacEntryPP).2 + normalUni + idealUni)
  have hPdeg : P.natDegree < 146411 := by
    refine Nat.lt_succ_of_le (natDegree_add_le jacDet_hom_deg.2.1 ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (natDegree_add_le
        (natDegree_add_le jacDet_hom_deg.2.2 normal_hom_deg.2) hidealDeg)
  have hdetEval (W : ℕ) :
      ((det4PP jacEntryPP).1.eval (2 ^ W), (det4PP jacEntryPP).2.eval (2 ^ W)) = evalDet4PN W := by
    rw [evalDet4PN_eq, eval_det4PP]
    exact congrArg det4PN (funext fun i => funext fun j => evalExprPP_eval W _)
  have hPeval (W : ℕ) : P.eval (2 ^ W) =
      (evalDet4PN W).1 + 108 * ((evalDet4PN W).2 + normalEval W + idealEval W) := by
    have h1 : (det4PP jacEntryPP).1.eval (2 ^ W) = (evalDet4PN W).1 := congrArg Prod.fst (hdetEval W)
    have h2 : (det4PP jacEntryPP).2.eval (2 ^ W) = (evalDet4PN W).2 := congrArg Prod.snd (hdetEval W)
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      h1, h2, normalUni_eval, hidealEval]
  have hPmass : P.eval 1 < 2 ^ 60 := by
    simpa only [pow_zero] using (hPeval 0).trans_lt hmass
  have hPz := BinaryPacked.map_zero_of_check 60 53 146411 _ P
    (by decide) (by decide) (by decide) hPdeg hPmass (hPeval 60).symm hzero
  have hdetMap : diffCast (det4PP jacEntryPP) =
      kron11 SeedField (QcrSeedTraceCert.shiftAlg seedJacobianPolynomialMatrix.det) := by
    rw [det4PP_map]
    have hM : Matrix.of (fun i j => diffCast (jacEntryPP i j)) =
        (kron11 SeedField).toRingHom.mapMatrix
          (QcrSeedTraceCert.shiftAlg.toRingHom.mapMatrix seedJacobianPolynomialMatrix) := by
      ext i j
      simp only [Matrix.of_apply, jacEntryPP, evalExprPP_map, SeedGenerators.shiftExpr_sound,
        seedJacobianExpr_sound, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
    rw [hM, ← RingHom.map_det, ← RingHom.map_det]
    rfl
  have hk0 : kron11 SeedField
      (QcrSeedTraceCert.shiftAlg seedJacobianPolynomialMatrix.det - (normalPoly + idealPoly)) = 0 := by
    simp only [map_sub, map_add, ← hdetMap, ← normalUni_map, ← hidealMap, diffCast]
    have h108 : ((Nat.castRingHom SeedField) 108 : SeedField) = -1 := by decide
    simp only [P, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h108, map_neg, map_one,
      neg_one_mul] at hPz
    linear_combination hPz
  have hsub := kron11_eq_zero (le_refl 10)
    (jacDet_hom_deg.1.sub (normal_hom_deg.1.add hidealHom)) hk0
  have heq : QcrSeedTraceCert.shiftAlg seedJacobianPolynomialMatrix.det = normalPoly + idealPoly :=
    sub_eq_zero.mp hsub
  rw [heq, map_add, idealPart_zero, add_zero]

/-! ### Column recurrence checked directly from `QcrSeedTraceKernelData.data` and `SeedData.data` -/

private def mask800 : ℕ :=
  nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def limit800 : ℕ :=
  nat_lit 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem mask800_eq : mask800 = 2 ^ 800 - 1 := by decide +kernel
private theorem limit800_eq : limit800 = 2 ^ 800 := by decide +kernel

private def rebaseDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, v => withNat v fun v => if v = 0 then 0 else
      (v &&& nat_lit 0xffffffff) + ((rebaseDigits n (v >>> 32)) <<< 40)

private theorem rebaseDigits_eq (n v : ℕ) :
    rebaseDigits n v = ∑ j ∈ Finset.range n, v / 2 ^ (32 * j) % 2 ^ 32 * 2 ^ (40 * j) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    by_cases hv : v = 0
    · subst v; simp only [rebaseDigits, withNat_eq, ↓reduceIte, Nat.zero_div, Nat.zero_mod,
        zero_mul, Finset.sum_const_zero]
    · rw [rebaseDigits, withNat_eq, ite_eq_right hv,
        show (nat_lit 0xffffffff : ℕ) = 2 ^ 32 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
        ih, Finset.sum_range_succ', Nat.mul_zero, pow_zero, Nat.div_one, mul_one,
        Nat.add_comm (v % 2 ^ 32), Finset.sum_mul]
      apply congrArg (· + v % 2 ^ 32)
      apply Finset.sum_congr rfl; intro j _
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ 32), ← pow_add, ← Nat.mul_succ,
        mul_assoc, ← pow_add, ← Nat.mul_succ]

private def combineRowPair (a b : ℕ × ℕ) : ℕ × ℕ :=
  match a, b with
  | (ra, va), (rb, vb) =>
    withNat ra fun ra => withNat va fun va =>
    withNat rb fun rb => withNat vb fun vb =>
    if ra ≤ rb then (ra, va + (vb <<< (1160 * (rb - ra))))
    else (rb, vb + (va <<< (1160 * (ra - rb))))

private theorem combineRowPair_sound (a b : ℕ × ℕ) :
    (combineRowPair a b).2 * 2 ^ (1160 * (combineRowPair a b).1) =
      a.2 * 2 ^ (1160 * a.1) + b.2 * 2 ^ (1160 * b.1) := by
  rcases a with ⟨ra, va⟩
  rcases b with ⟨rb, vb⟩
  simp only [combineRowPair, withNat_eq]
  split_ifs with h
  · simp only [Nat.shiftLeft_eq, add_mul, mul_assoc, ← pow_add, ← Nat.mul_add,
      Nat.sub_add_cancel h]
  · have hle : rb ≤ ra := Nat.le_of_not_ge h
    simp only [Nat.shiftLeft_eq, add_mul, mul_assoc, ← pow_add, ← Nat.mul_add,
      Nat.sub_add_cancel hle]
    rw [Nat.add_comm]

private def mergeRowStep : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [x] => [x]
  | x :: y :: rest => combineRowPair x y :: mergeRowStep rest

private def mergeRowAll : ℕ → List (ℕ × ℕ) → ℕ × ℕ
  | 0, [] => (0, 0)
  | 0, x :: _ => x
  | _ + 1, [] => (0, 0)
  | _ + 1, [x] => x
  | d + 1, x :: y :: rest => mergeRowAll d (mergeRowStep (x :: y :: rest))

private def colToPairs : Column → List (ℕ × ℕ)
  | [] => []
  | t :: ts =>
    withNat (t.1 % 80) fun r =>
    withNat (rebaseDigits 10 t.2.1) fun v =>
    (r, v) :: colToPairs ts

private def fastWideCol (ts : Column) : ℕ × ℕ :=
  mergeRowAll 7 (colToPairs ts)

private def widePack {R : Type*} [CommSemiring R]
    (v : Fin 80 → Polynomial R) : Polynomial R :=
  ∑ r, Polynomial.X ^ (29 * r.val) * v r

private theorem widePack_coeff {R : Type*} [CommSemiring R]
    (v : Fin 80 → Polynomial R) (hd : ∀ r, (v r).natDegree < 29)
    (a : Fin 80) (t : ℕ) (ht : t < 29) :
    (widePack v).coeff (29 * a.val + t) = (v a).coeff t := by
  classical
  rw [widePack, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
  · simp only [Polynomial.coeff_X_pow_mul', Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  · intro r _ hra
    have hr : r.val ≠ a.val := fun h => hra (Fin.ext h)
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hlt : r.val < a.val := by
        by_contra hge
        have hgt : a.val + 1 ≤ r.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hge) hr.symm
        have : 29 * a.val + t < 29 * r.val :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _)
            ((Nat.mul_add 29 a.val 1).symm.trans_le (Nat.mul_le_mul_left 29 hgt))
        exact Nat.not_lt_of_ge hle this
      have hidx : 29 ≤ 29 * a.val + t - 29 * r.val := by
        have h1 : 29 * (r.val + 1) ≤ 29 * a.val := Nat.mul_le_mul_left 29 hlt
        exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact h1.trans (Nat.le_add_right _ _))
      exact lt_of_lt_of_le (hd r) hidx
    · rfl
  · exact fun h => False.elim (h (Finset.mem_univ a))

private theorem widePack_zero {R : Type*} [CommSemiring R]
    (v : Fin 80 → Polynomial R) (hd : ∀ r, (v r).natDegree < 29)
    (h : widePack v = 0) : ∀ r, v r = 0 := by
  intro r; ext t
  by_cases ht : t < 29
  · simpa only [widePack_coeff v hd r t ht, Polynomial.coeff_zero] using
      congrArg (fun p : Polynomial R => p.coeff (29 * r.val + t)) h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hd r).trans_le (Nat.le_of_not_lt ht)),
      Polynomial.coeff_zero]

private theorem eval_colToPairs (ts : Column) :
    evalPairs 1160 (colToPairs ts) = (widePack (columnVector ts false)).eval (2 ^ 40) := by
  induction ts with
  | nil => simp only [colToPairs, evalPairs, List.map_nil, List.sum_nil, columnVector,
      widePack, Pi.zero_apply, Polynomial.eval_zero, mul_zero, Finset.sum_const_zero]
  | cons t ts ih =>
    have hs : widePack (columnVector (t :: ts) false) =
        Polynomial.X ^ (29 * (columnRow t).val) * columnScalar t false +
          widePack (columnVector ts false) := by
      simp only [widePack, columnVector_cons, Pi.add_apply, mul_add,
        Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hs, Polynomial.eval_add, ← ih, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have he : (columnScalar t false).eval (2 ^ 40) = rebaseDigits 10 t.2.1 := by
      rw [rebaseDigits_eq]
      simp only [columnScalar, Bool.false_eq_true, ↓reduceIte,
        BinaryPacked.decode, Polynomial.eval_finsetSum, Polynomial.eval_monomial, ← pow_mul]
    rw [he]
    simp only [colToPairs, withNat_eq, evalPairs, List.map_cons, List.sum_cons, columnRow,
      Fin.val_ofNat, ← pow_mul, show 40 * (29 * (t.1 % 80)) = 1160 * (t.1 % 80) by ring,
      Nat.mul_comm (rebaseDigits 10 t.2.1)]

private theorem mergeRowStep_sound (xs : List (ℕ × ℕ)) :
    evalPairs 1160 (mergeRowStep xs) = evalPairs 1160 xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    have ih := mergeRowStep_sound rest
    simp only [mergeRowStep, evalPairs, List.map_cons, List.sum_cons, combineRowPair_sound, Nat.add_assoc]
    exact congrArg (fun z => x.2 * 2 ^ (1160 * x.1) + (y.2 * 2 ^ (1160 * y.1) + z)) ih

private theorem mergeRowStep_len (xs : List (ℕ × ℕ)) :
    (mergeRowStep xs).length ≤ (xs.length + 1) / 2 := by
  match xs with
  | [] => simp only [mergeRowStep, List.length_nil]; decide
  | [_] => simp only [mergeRowStep, List.length_singleton]; decide
  | _ :: _ :: rest =>
    simp only [mergeRowStep, List.length_cons]
    have := mergeRowStep_len rest; omega

private theorem fastWideCol_sound (ts : Column) (hlen : ts.length ≤ 128) :
    (fastWideCol ts).2 * 2 ^ (1160 * (fastWideCol ts).1) =
      (widePack (columnVector ts false)).eval (2 ^ 40) := by
  have hall : ∀ d xs, xs.length ≤ 2 ^ d →
      (mergeRowAll d xs).2 * 2 ^ (1160 * (mergeRowAll d xs).1) = evalPairs 1160 xs := by
    intro d
    induction d with
    | zero =>
      intro xs hx
      match xs with
      | [] => simp only [mergeRowAll, evalPairs, List.map_nil, List.sum_nil, zero_mul]
      | [x] => simp only [mergeRowAll, evalPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      | _ :: _ :: _ => simp only [List.length_cons, pow_zero] at hx; omega
    | succ d ih =>
      intro xs hx
      match xs with
      | [] => simp only [mergeRowAll, evalPairs, List.map_nil, List.sum_nil, zero_mul]
      | [x] => simp only [mergeRowAll, evalPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      | x :: y :: rest =>
        rw [mergeRowAll, ih _ ((mergeRowStep_len _).trans (by rw [pow_succ] at hx; omega)), mergeRowStep_sound]
  have hclen : (colToPairs ts).length = ts.length := by
    clear hlen
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [colToPairs, withNat_eq, List.length_cons, ih]
  rw [fastWideCol, hall 7 _ (hclen.trans_le hlen), eval_colToPairs]

private inductive NTree where
  | zero : NTree
  | leaf : ℕ → NTree
  | node : ℕ → NTree → NTree → NTree → NTree → NTree

private def nLookup : NTree → ℕ → ℕ
  | .zero, _ => 0
  | .leaf v, _ => v
  | .node s a b c d, idx =>
    match idx / s with
    | 0 => nLookup a (idx % s)
    | 1 => nLookup b (idx % s)
    | 2 => nLookup c (idx % s)
    | _ => nLookup d (idx % s)

private def buildNTree (f : ℕ → ℕ) : ℕ → ℕ → NTree
  | 0, base => withNat (f base) .leaf
  | d + 1, base =>
    let s := 4 ^ d
    .node s (buildNTree f d base) (buildNTree f d (base + s))
            (buildNTree f d (base + 2 * s)) (buildNTree f d (base + 3 * s))

private def build80 (f : ℕ → ℕ) : NTree :=
  .node 64 (buildNTree f 3 0) (.node 16 (buildNTree f 2 64) .zero .zero .zero) .zero .zero

private theorem nLookup_buildNTree (f : ℕ → ℕ) (d base k : ℕ) (hk : k < 4 ^ d) :
    nLookup (buildNTree f d base) k = f (base + k) := by
  induction d generalizing base k with
  | zero =>
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0; simp only [buildNTree, withNat_eq, nLookup, Nat.add_zero]
  | succ d ih =>
    simp only [buildNTree, nLookup]
    set s := 4 ^ d
    have hs : 0 < s := Nat.pow_pos (by decide)
    have hq : k / s < 4 := (Nat.div_lt_iff_lt_mul hs).mpr (by rwa [Nat.mul_comm, ← pow_succ])
    have hm : k % s < s := Nat.mod_lt k hs
    have he := Nat.div_add_mod k s
    match h : k / s, hq with
    | 0, _ =>
      rw [h, mul_zero, zero_add] at he
      change nLookup (buildNTree f d base) (k % s) = _
      rw [ih base (k % s) hm, he]
    | 1, _ =>
      rw [h, mul_one] at he
      change nLookup (buildNTree f d (base + s)) (k % s) = _
      rw [ih (base + s) (k % s) hm, Nat.add_assoc, he]
    | 2, _ =>
      rw [h, Nat.mul_comm s 2] at he
      change nLookup (buildNTree f d (base + 2 * s)) (k % s) = _
      rw [ih (base + 2 * s) (k % s) hm, Nat.add_assoc, he]
    | 3, _ =>
      rw [h, Nat.mul_comm s 3] at he
      change nLookup (buildNTree f d (base + 3 * s)) (k % s) = _
      rw [ih (base + 3 * s) (k % s) hm, Nat.add_assoc, he]

private theorem nLookup_build80 (f : ℕ → ℕ) (k : ℕ) (hk : k < 80) :
    nLookup (build80 f) k = f k := by
  by_cases h64 : k < 64
  · simp only [build80, nLookup, Nat.div_eq_of_lt h64, Nat.mod_eq_of_lt h64]
    simpa only [Nat.zero_add] using nLookup_buildNTree f 3 0 k h64
  · have hdiv : k / 64 = 1 := by omega
    have hmod : k % 64 < 16 := by omega
    simp only [build80, nLookup, hdiv, Nat.div_eq_of_lt hmod, Nat.mod_eq_of_lt hmod]
    rw [nLookup_buildNTree f 2 64 (k % 64) hmod]
    congr 1; omega

private def buildJacColAux : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, c, base, _ =>
    withNat (lookup QcrSeedTraceKernelData.data (base * 80 + c)).large fun v =>
    if Nat.blt v limit800 then some v else none
  | d + 1, c, base, len =>
    if len ≤ 1 then
      withNat (lookup QcrSeedTraceKernelData.data (base * 80 + c)).large fun v =>
      if Nat.blt v limit800 then some v else none
    else
      let half := len / 2
      match buildJacColAux d c base half with
      | none => none
      | some va =>
        match buildJacColAux d c (base + half) (len - half) with
        | none => none
        | some vb => some (va + (vb <<< (1160 * half)))

private theorem buildJacColAux_sound (d c base len v : ℕ)
    (hlen : 1 ≤ len) (hpow : len ≤ 2 ^ d)
    (h : buildJacColAux d c base len = some v) :
    (∀ k < len, (lookup QcrSeedTraceKernelData.data ((base + k) * 80 + c)).large < 2 ^ 800) ∧
    v = ∑ k ∈ Finset.range len,
      (lookup QcrSeedTraceKernelData.data ((base + k) * 80 + c)).large * 2 ^ (1160 * k) := by
  induction d generalizing base len v with
  | zero =>
    have h1 : len = 1 := le_antisymm hpow hlen
    subst h1
    simp only [buildJacColAux, withNat_eq, Nat.blt_eq, limit800_eq] at h
    split_ifs at h with hlt
    cases h
    refine ⟨fun k hk => ?_, ?_⟩
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0; simpa only [Nat.add_zero] using hlt
    · simp only [Finset.sum_range_one, Nat.add_zero, Nat.mul_zero, pow_zero, mul_one]
  | succ d ih =>
    simp only [buildJacColAux] at h
    split_ifs at h with hle
    · have h1 : len = 1 := le_antisymm hle hlen
      subst h1
      simp only [withNat_eq, Nat.blt_eq, limit800_eq] at h
      split_ifs at h with hlt
      cases h
      refine ⟨fun k hk => ?_, ?_⟩
      · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
        subst hk0; simpa only [Nat.add_zero] using hlt
      · simp only [Finset.sum_range_one, Nat.add_zero, Nat.mul_zero, pow_zero, mul_one]
    · set half := len / 2
      cases ha : buildJacColAux d c base half with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h
        cases hb : buildJacColAux d c (base + half) (len - half) with
        | none => rw [hb] at h; cases h
        | some vb =>
          rw [hb] at h; cases h
          have h1 : 1 ≤ half := by omega
          have h2 : 1 ≤ len - half := by omega
          have hp1 : half ≤ 2 ^ d := by rw [pow_succ] at hpow; omega
          have hp2 : len - half ≤ 2 ^ d := by rw [pow_succ] at hpow; omega
          obtain ⟨hsa, hva⟩ := ih base half va h1 hp1 ha
          obtain ⟨hsb, hvb⟩ := ih (base + half) (len - half) vb h2 hp2 hb
          refine ⟨fun k hk => ?_, ?_⟩
          · by_cases hkh : k < half
            · exact hsa k hkh
            · have hk' : k - half < len - half := by omega
              have he : base + half + (k - half) = base + k := by omega
              simpa only [he] using hsb (k - half) hk'
          · rw [show len = half + (len - half) by omega, Finset.sum_range_add, ← hva,
              Nat.shiftLeft_eq, hvb, Finset.sum_mul]
            congr 1
            apply Finset.sum_congr rfl; intro k _
            rw [Nat.add_assoc, mul_assoc, ← pow_add, ← Nat.mul_add, Nat.add_comm k half]

private def buildOptTree (f : ℕ → Option ℕ) : ℕ → ℕ → Option NTree
  | 0, base =>
    match f base with
    | none => none
    | some v => withNat v fun v => some (.leaf v)
  | d + 1, base =>
    let s := 4 ^ d
    match buildOptTree f d base with
    | none => none
    | some a =>
      match buildOptTree f d (base + s) with
      | none => none
      | some b =>
        match buildOptTree f d (base + 2 * s) with
        | none => none
        | some c =>
          match buildOptTree f d (base + 3 * s) with
          | none => none
          | some e => some (.node s a b c e)

private theorem buildOptTree_sound (f : ℕ → Option ℕ) (d base : ℕ) (t : NTree)
    (h : buildOptTree f d base = some t) :
    ∀ k < 4 ^ d, f (base + k) = some (nLookup t k) := by
  induction d generalizing base t with
  | zero =>
    simp only [buildOptTree] at h
    cases hf : f base with
    | none => rw [hf] at h; cases h
    | some v =>
      rw [hf] at h; dsimp only at h; rw [withNat_eq] at h; cases h
      intro k hk
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0; simpa only [Nat.add_zero, nLookup] using hf
  | succ d ih =>
    simp only [buildOptTree] at h
    set s := 4 ^ d
    cases ha : buildOptTree f d base with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      cases hb : buildOptTree f d (base + s) with
      | none => rw [hb] at h; cases h
      | some b =>
        rw [hb] at h
        cases hc : buildOptTree f d (base + 2 * s) with
        | none => rw [hc] at h; cases h
        | some c =>
          rw [hc] at h
          cases he : buildOptTree f d (base + 3 * s) with
          | none => rw [he] at h; cases h
          | some e =>
            rw [he] at h; cases h
            intro k hk
            have hs : 0 < s := Nat.pow_pos (by decide)
            have hq : k / s < 4 := (Nat.div_lt_iff_lt_mul hs).mpr (by rwa [Nat.mul_comm, ← pow_succ])
            have hm : k % s < s := Nat.mod_lt k hs
            have hdiv := Nat.div_add_mod k s
            simp only [nLookup]
            match hd : k / s, hq with
            | 0, _ =>
              rw [hd, mul_zero, zero_add] at hdiv
              change f (base + k) = some (nLookup a (k % s))
              conv_lhs => rw [← hdiv]
              exact ih _ _ ha _ hm
            | 1, _ =>
              rw [hd, mul_one] at hdiv
              change f (base + k) = some (nLookup b (k % s))
              conv_lhs => rw [← hdiv, ← Nat.add_assoc]
              exact ih _ _ hb _ hm
            | 2, _ =>
              rw [hd, Nat.mul_comm s 2] at hdiv
              change f (base + k) = some (nLookup c (k % s))
              conv_lhs => rw [← hdiv, ← Nat.add_assoc]
              exact ih _ _ hc _ hm
            | 3, _ =>
              rw [hd, Nat.mul_comm s 3] at hdiv
              change f (base + k) = some (nLookup e (k % s))
              conv_lhs => rw [← hdiv, ← Nat.add_assoc]
              exact ih _ _ he _ hm

private def buildOpt80 (f : ℕ → Option ℕ) : Option NTree :=
  match buildOptTree f 3 0 with
  | none => none
  | some a =>
    match buildOptTree f 2 64 with
    | none => none
    | some b => some (.node 64 a (.node 16 b .zero .zero .zero) .zero .zero)

private theorem buildOpt80_sound (f : ℕ → Option ℕ) (jt : NTree) (h : buildOpt80 f = some jt)
    (c : ℕ) (hc : c < 80) :
    f c = some (nLookup jt c) := by
  simp only [buildOpt80] at h
  cases ha : buildOptTree f 3 0 with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    cases hb : buildOptTree f 2 64 with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h; cases h
      by_cases h64 : c < 64
      · simp only [nLookup, Nat.div_eq_of_lt h64, Nat.mod_eq_of_lt h64]
        simpa only [Nat.zero_add] using buildOptTree_sound f 3 0 a ha c h64
      · have hdiv : c / 64 = 1 := by omega
        have hmod : c % 64 < 16 := by omega
        simp only [nLookup, hdiv, Nat.div_eq_of_lt hmod, Nat.mod_eq_of_lt hmod]
        have he := buildOptTree_sound f 2 64 b hb (c % 64) hmod
        rwa [show 64 + c % 64 = c by omega] at he

private def buildJac80 : Option NTree :=
  buildOpt80 (fun c => buildJacColAux 7 c 0 80)

private theorem buildJac80_sound (jt : NTree) (h : buildJac80 = some jt) (c : ℕ) (hc : c < 80) :
    buildJacColAux 7 c 0 80 = some (nLookup jt c) :=
  buildOpt80_sound _ jt h c hc

private def forceNTree {α : Sort _} : NTree → (NTree → α) → α
  | .zero, f => f .zero
  | .leaf v, f => withNat v fun v => f (.leaf v)
  | .node s a b c d, f =>
    forceNTree a fun a => forceNTree b fun b => forceNTree c fun c => forceNTree d fun d =>
    f (.node s a b c d)

private theorem forceNTree_eq {α : Sort _} (t : NTree) (f : NTree → α) : forceNTree t f = f t := by
  induction t generalizing f with
  | zero => rfl
  | leaf v => simp only [forceNTree, withNat_eq]
  | node s a b c d ha hb hc hd => simp only [forceNTree, ha, hb, hc, hd]

private def packPair (p : ℕ × ℕ) : ℕ :=
  match p with
  | (r, v) => withNat r fun r => withNat v fun v => r + (v <<< 8)

private theorem unpackPair_eq (p : ℕ × ℕ) (hp : p.1 < 256) :
    (packPair p &&& 255) = p.1 ∧ (packPair p >>> 8) = p.2 := by
  rcases p with ⟨r, v⟩
  change r < 2 ^ 8 at hp
  simp only [packPair, withNat_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ?_⟩
  · change (r + v * 2 ^ 8) &&& (2 ^ 8 - 1) = r
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  · rw [Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 8), Nat.div_eq_of_lt hp, Nat.zero_add]

private theorem mergeRowStep_fst_lt (xs : List (ℕ × ℕ)) (hxs : ∀ p ∈ xs, p.1 < 256) :
    ∀ p ∈ mergeRowStep xs, p.1 < 256 := by
  match xs with
  | [] => intro p hp; cases hp
  | [x] => exact hxs
  | x :: y :: rest =>
    intro p hp
    simp only [mergeRowStep, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rcases x with ⟨ra, va⟩; rcases y with ⟨rb, vb⟩
      have ha := hxs (ra, va) (List.mem_cons_self ..)
      have hb := hxs (rb, vb) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [combineRowPair, withNat_eq]
      split_ifs <;> assumption
    · exact mergeRowStep_fst_lt rest
        (fun q hq => hxs q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))) p hp

private theorem fastWideCol_fst_lt (ts : Column) : (fastWideCol ts).1 < 256 := by
  have hall : ∀ d xs, (∀ p ∈ xs, p.1 < 256) → (mergeRowAll d xs).1 < 256 := by
    intro d
    induction d with
    | zero =>
      intro xs hxs
      match xs with
      | [] => simp only [mergeRowAll]; decide
      | x :: _ => exact hxs x (List.mem_cons_self ..)
    | succ d ih =>
      intro xs hxs
      match xs with
      | [] => simp only [mergeRowAll]; decide
      | [x] => exact hxs x (List.mem_cons_self ..)
      | x :: y :: rest => exact ih _ (mergeRowStep_fst_lt _ hxs)
  have hpairs : ∀ p ∈ colToPairs ts, p.1 < 256 := by
    induction ts with
    | nil => intro p hp; cases hp
    | cons t ts ih =>
      intro p hp
      simp only [colToPairs, withNat_eq, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact (Nat.mod_lt t.1 (by decide)).trans (by decide)
      · exact ih p hp
  exact hall 7 _ hpairs

private def matVecWalk (wt : NTree) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, idx, colVal =>
    withNat colVal fun cv =>
    if cv = 0 then 0
    else
      withNat (cv &&& mask800) fun q =>
      withNat (nLookup wt idx) fun wp =>
      withNat (wp &&& 255) fun off =>
      withNat (wp >>> 8) fun body =>
      let term := if q = 0 then 0 else if body = 1 then (q <<< (1160 * off)) else ((body * q) <<< (1160 * off))
      term + matVecWalk wt n (idx + 1) (cv >>> 1160)

private theorem matVecWalk_sound (wt : NTree) (f : ℕ → ℕ)
    (hwt : ∀ k < 80, (nLookup wt k >>> 8) * 2 ^ (1160 * (nLookup wt k &&& 255)) = f k)
    (g : ℕ → ℕ) (hg : ∀ k < 80, g k < 2 ^ 800) :
    ∀ n idx, idx + n ≤ 80 →
      matVecWalk wt n idx (∑ k ∈ Finset.range n, g (idx + k) * 2 ^ (1160 * k)) =
        ∑ k ∈ Finset.range n, f (idx + k) * g (idx + k) := by
  intro n
  induction n with
  | zero => intro idx _; simp only [matVecWalk, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    intro idx hle
    set cv := ∑ k ∈ Finset.range (n + 1), g (idx + k) * 2 ^ (1160 * k)
    have hsplit : cv = g idx + (∑ k ∈ Finset.range n, g (idx + 1 + k) * 2 ^ (1160 * k)) * 2 ^ 1160 := by
      simp only [cv, Finset.sum_range_succ', Nat.add_zero, Nat.mul_zero, pow_zero, mul_one,
        Finset.sum_mul]
      rw [Nat.add_comm]
      apply congrArg (g idx + ·)
      apply Finset.sum_congr rfl; intro k _
      rw [Nat.add_assoc, Nat.add_comm 1 k, mul_assoc, ← pow_add, ← Nat.mul_succ]
    have hgi : g idx < 2 ^ 800 := hg idx (by omega)
    have hgi1160 : g idx < 2 ^ 1160 := hgi.trans_le (Nat.pow_le_pow_right (by decide) (by decide))
    rw [matVecWalk, withNat_eq]
    split_ifs with h0
    · rw [h0] at hsplit
      have hg0 : g idx = 0 := Nat.eq_zero_of_add_eq_zero_right hsplit.symm
      have hrest0 : ∑ k ∈ Finset.range n, g (idx + 1 + k) * 2 ^ (1160 * k) = 0 := by
        have := Nat.eq_zero_of_add_eq_zero_left hsplit.symm
        exact (Nat.mul_eq_zero.mp this).resolve_right (by positivity)
      have hall0 : ∀ k ∈ Finset.range n, g (idx + 1 + k) = 0 := fun k hk => by
        have hterm := (Finset.sum_eq_zero_iff.mp hrest0) k hk
        exact (Nat.mul_eq_zero.mp hterm).resolve_right (by positivity)
      symm
      rw [Finset.sum_range_succ', Nat.add_zero, hg0, mul_zero, add_zero]
      exact Finset.sum_eq_zero (fun k hk => by
        rw [show idx + (k + 1) = idx + 1 + k by omega, hall0 k hk, mul_zero])
    · have hlow : cv &&& mask800 = g idx := by
        rw [mask800_eq, Nat.and_two_pow_sub_one_eq_mod, hsplit,
          show 2 ^ 1160 = 2 ^ 360 * 2 ^ 800 by rw [← pow_add], ← mul_assoc,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgi]
      have hhigh : cv >>> 1160 = ∑ k ∈ Finset.range n, g (idx + 1 + k) * 2 ^ (1160 * k) := by
        rw [Nat.shiftRight_eq_div_pow, hsplit,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos 1160), Nat.div_eq_of_lt hgi1160, Nat.zero_add]
      simp only [withNat_eq, hlow, hhigh]
      rw [ih (idx + 1) (by omega), Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [Nat.add_comm _ (f idx * g idx)]
      apply congrArg₂ Nat.add
      · split_ifs with hq hb
        · rw [hq, mul_zero]
        · rw [Nat.shiftLeft_eq, ← hwt idx (by omega), hb, one_mul, Nat.mul_comm]
        · rw [Nat.shiftLeft_eq, ← hwt idx (by omega), Nat.mul_assoc, Nat.mul_comm (g idx), ← Nat.mul_assoc]
      · apply Finset.sum_congr rfl; intro k _
        rw [show idx + (k + 1) = idx + 1 + k by omega]

private def checkBatch (mask : ℕ) (jt : NTree) (i : Fin 4) : Bool :=
  forceNTree (build80 (fun kk => packPair (fastWideCol (SeedData.cols i (Fin.ofNat 80 kk))))) fun wt =>
  (List.range 79).all fun c =>
    if gCoord c != i.val then true
    else
      withNat (matVecWalk wt 80 0 (nLookup jt (gParent c)) + 108 * nLookup jt c)
        (QcrSeedTraceCert.allZeroLand1 mask)

private def optionBindForce (o : Option NTree) (g : NTree → Bool) : Bool :=
  match o with
  | none => false
  | some jt => forceNTree jt g

private theorem optionBindForce_unpack {o : Option NTree} {g : NTree → Bool}
    (h : optionBindForce o g = true) :
    ∃ jt, o = some jt ∧ g jt = true := by
  cases o with
  | none => cases h
  | some jt => simp only [optionBindForce, forceNTree_eq] at h; exact ⟨jt, rfl, h⟩

private def columnsAndShortCheck : Bool :=
  withNat (QcrSeedTraceCert.limbMask 40 33 2320) fun mask =>
  optionBindForce buildJac80 fun jt =>
    checkBatch mask jt 0 && checkBatch mask jt 1 && checkBatch mask jt 2 && checkBatch mask jt 3

attribute [local irreducible] columnsAndShortCheck

private theorem columns_and_short_cert : columnsAndShortCheck = true := by
  decide +kernel

private theorem jac_short_and_columns :
    (∀ r c : Fin 80, (jac r c).large < 2 ^ 800) ∧
    (∀ c : Fin 80, c ≠ 79 →
      QcrSeedTraceCert.allZeroLand1 (QcrSeedTraceCert.limbMask 40 33 2320)
        ((∑ k : Fin 80, (widePack (columnVector (SeedData.cols (coordinate c) k) false)).eval (2 ^ 40) *
            (jac k (parent c)).large) +
          108 * (∑ r : Fin 80, (jac r c).large * 2 ^ (1160 * r.val))) = true) := by
  have hc := columns_and_short_cert
  unfold columnsAndShortCheck at hc
  rw [withNat_eq] at hc
  obtain ⟨jt, hjt, hc⟩ := optionBindForce_unpack hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hc
  have hcol (col : ℕ) (hcol : col < 80) :=
    buildJacColAux_sound 7 col 0 80 (nLookup jt col) (by decide) (by decide)
      (buildJac80_sound jt hjt col hcol)
  have hshort : ∀ r c : Fin 80, (jac r c).large < 2 ^ 800 := fun r c => by
    simpa only [Nat.zero_add, jac] using (hcol c.val c.isLt).1 r.val r.isLt
  refine ⟨hshort, fun c hc79 => ?_⟩
  have hc79' : c.val < 79 := by
    have hlt := c.isLt
    have hne : c.val ≠ 79 := fun h => hc79 (Fin.ext h)
    omega
  have hbatch : checkBatch (QcrSeedTraceCert.limbMask 40 33 2320) jt (coordinate c) = true := by
    rcases coordinate c with ⟨ci, hci⟩
    match ci, hci with
    | 0, _ => exact hb0
    | 1, _ => exact hb1
    | 2, _ => exact hb2
    | 3, _ => exact hb3
  simp only [checkBatch, forceNTree_eq] at hbatch
  have hall := List.all_eq_true.mp hbatch c.val (List.mem_range.mpr hc79')
  rw [gCoord_eq c] at hall
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, withNat_eq, gParent_eq c] at hall
  have hwt : ∀ k < 80,
      (nLookup (build80 (fun kk => packPair (fastWideCol (SeedData.cols (coordinate c) (Fin.ofNat 80 kk))))) k >>> 8) *
        2 ^ (1160 * (nLookup (build80 (fun kk => packPair (fastWideCol (SeedData.cols (coordinate c) (Fin.ofNat 80 kk))))) k &&& 255)) =
      (widePack (columnVector (SeedData.cols (coordinate c) (Fin.ofNat 80 k)) false)).eval (2 ^ 40) := by
    intro k hk
    rw [nLookup_build80 _ k hk]
    have hup := unpackPair_eq (fastWideCol (SeedData.cols (coordinate c) (Fin.ofNat 80 k)))
      (fastWideCol_fst_lt (SeedData.cols (coordinate c) (Fin.ofNat 80 k)))
    rw [hup.1, hup.2]
    exact fastWideCol_sound _ ((SeedData.bounds (coordinate c) (Fin.ofNat 80 k)).length_le.trans (by decide))
  have hjp := (hcol (parent c).val (parent c).isLt).2
  have hjc := (hcol c.val c.isLt).2
  rw [hjp, matVecWalk_sound _ _ hwt (fun k => (lookup QcrSeedTraceKernelData.data (k * 80 + (parent c).val)).large)
    (fun k hk => by simpa only [Nat.zero_add] using (hcol (parent c).val (parent c).isLt).1 k hk) 80 0 (le_refl 80)] at hall
  rw [hjc] at hall
  have hsum1 :
      (∑ k ∈ Finset.range 80,
        (widePack (columnVector (SeedData.cols (coordinate c) (Fin.ofNat 80 (0 + k))) false)).eval (2 ^ 40) *
          (lookup QcrSeedTraceKernelData.data ((0 + k) * 80 + (parent c).val)).large) =
      ∑ k : Fin 80, (widePack (columnVector (SeedData.cols (coordinate c) k) false)).eval (2 ^ 40) *
        (jac k (parent c)).large := by
    rw [← Fin.sum_univ_eq_sum_range _ 80]
    apply Finset.sum_congr rfl; intro k _
    have hfk : Fin.ofNat 80 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simp only [Nat.zero_add, hfk, jac]
  have hsum2 :
      (∑ k ∈ Finset.range 80, (lookup QcrSeedTraceKernelData.data ((0 + k) * 80 + c.val)).large * 2 ^ (1160 * k)) =
      ∑ r : Fin 80, (jac r c).large * 2 ^ (1160 * r.val) := by
    rw [← Fin.sum_univ_eq_sum_range _ 80]
    apply Finset.sum_congr rfl; intro r _
    simp only [Nat.zero_add, jac]
  simpa only [hsum1, hsum2] using hall

private theorem jac_short (i j : Fin 80) : (jac i j).large < 2 ^ (40 * 20) :=
  jac_short_and_columns.1 i j

private theorem jac_valid (i j : Fin 80) : (jac i j).valid = true :=
  List.all_eq_true.mp (List.all_eq_true.mp matrix_valid i (List.mem_finRange i))
    j (List.mem_finRange j)

private theorem mask_bits : ∀ j : Fin 20, ∀ b : Fin 40, 7 ≤ b.val →
    validMask.testBit (40 * j.val + b.val) = true := by
  decide +kernel

private theorem decode_truncate (v n m : ℕ) (hnm : n ≤ m) (hv : v < 2 ^ (40 * n)) :
    BinaryPacked.decode 40 m v = BinaryPacked.decode 40 n v := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro j
  simp only [BinaryPacked.coeff_decode]
  by_cases hj : j < n
  · simp only [hj, lt_of_lt_of_le hj hnm, ↓reduceIte]
  · have hdiv : v / 2 ^ (40 * j) = 0 := Nat.div_eq_of_lt
      (hv.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 40 (Nat.le_of_not_lt hj))))
    simp only [hj, ↓reduceIte, hdiv, Nat.zero_mod, ite_self]

private theorem raw_mass (r : Raw) (hr : r.large < 2 ^ (40 * 20)) (hv : r.valid = true) :
    (rawNatural r).eval 1 ≤ 2540 := by
  rw [rawNatural, decode_truncate r.large 20 200 (by decide) hr]
  apply BinaryPacked.mass_decode 40 20 r.large 127
  intro j hj
  have hmask : Nat.land r.large validMask = 0 := by
    simp only [Raw.valid, Bool.and_eq_true] at hv
    exact Nat.eq_of_beq_eq_true hv.2
  set c := (r.large / 2 ^ (40 * j)) % 2 ^ 40
  have hc : c < 2 ^ 40 := Nat.mod_lt _ (by positivity)
  have hu : c < 2 ^ 7 := by
    apply Nat.lt_pow_two_of_testBit; intro b hb
    by_cases hbw : b < 40
    · have hm := mask_bits ⟨j, hj⟩ ⟨b, hbw⟩ hb
      have hz : (r.large &&& validMask).testBit (40 * j + b) = false := by
        change (Nat.land r.large validMask).testBit (40 * j + b) = false
        rw [hmask]; exact Nat.zero_testBit _
      rw [Nat.testBit_and, hm, Bool.and_true] at hz
      have he : c.testBit b = r.large.testBit (40 * j + b) := by
        simp only [c, Nat.testBit_mod_two_pow, hbw, decide_true, Bool.true_and,
          Nat.testBit_div_two_pow, add_comm]
      rw [he, hz]
    · exact Nat.testBit_lt_two_pow
        (hc.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hbw)))
  exact Nat.le_of_lt_succ hu

private theorem raw_eval (r : Raw) (hr : r.large < 2 ^ (40 * 20)) :
    (rawNatural r).eval (2 ^ 40) = r.large :=
  (congrArg (fun p : Polynomial ℕ => p.eval (2 ^ 40))
    (decode_truncate r.large 20 200 (by decide) hr)).trans
      (BinaryPacked.eval_decode 40 20 r.large hr)

private theorem raw_degree (r : Raw) (hr : r.large < 2 ^ (40 * 20)) :
    (rawNatural r).natDegree ≤ 19 := by
  rw [rawNatural, decode_truncate r.large 20 200 (by decide) hr]
  exact Nat.lt_succ_iff.mp (BinaryPacked.degree_decode 40 20 _ (by decide))

private theorem naturalU_degree (i : Fin 4) (r c : Fin 80) :
    (columnVector (SeedData.cols i c) false r).natDegree ≤ 9 :=
  (BinaryPacked.VectorBounds.row_degree (SeedData.bounds i c) false r).trans
    ((Nat.sub_le _ _).trans (Nat.add_le_add_right (SeedData.degrees_le c) 1))

private def recurrenceVector (c : Fin 80) (r : Fin 80) : Polynomial ℕ :=
  (∑ k : Fin 80, columnVector (SeedData.cols (coordinate c) k) false r *
    rawNatural (jac k (parent c))) + Polynomial.C 108 * rawNatural (jac r c)

private theorem recurrence_degree (c r : Fin 80) :
    (recurrenceVector c r).natDegree ≤ 28 := by
  apply natDegree_add_le
  · apply Polynomial.natDegree_sum_le_of_forall_le; intro k _
    exact Polynomial.natDegree_mul_le_of_le (naturalU_degree _ _ _) (raw_degree _ (jac_short k (parent c)))
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((raw_degree _ (jac_short r c)).trans (by decide))

private theorem wide_sum_eval (A : Fin 80 → Fin 80 → Polynomial ℕ)
    (v w : Fin 80 → Polynomial ℕ) (b : ℕ) :
    (widePack (fun r => (∑ k, A r k * v k) + Polynomial.C 108 * w r)).eval b =
      (∑ k, (widePack (fun r => A r k)).eval b * (v k).eval b) +
        108 * (widePack w).eval b := by
  simp only [widePack, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  apply congrArg₂ Nat.add
  · rw [Finset.sum_comm]; simp only [mul_assoc]
  · apply Finset.sum_congr rfl; intro r _; exact mul_left_comm _ _ _

private theorem wide_recurrence_eval (c : Fin 80) :
    (widePack (recurrenceVector c)).eval (2 ^ 40) =
      (∑ k : Fin 80, (widePack (columnVector (SeedData.cols (coordinate c) k) false)).eval (2 ^ 40) *
          (jac k (parent c)).large) +
        108 * (∑ r : Fin 80, (jac r c).large * 2 ^ (1160 * r.val)) := by
  rw [show recurrenceVector c = (fun r =>
      (∑ k : Fin 80, columnVector (SeedData.cols (coordinate c) k) false r *
        rawNatural (jac k (parent c))) + Polynomial.C 108 * rawNatural (jac r c)) from rfl,
    wide_sum_eval]
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl; intro k _
    rw [raw_eval _ (jac_short k (parent c))]
  · apply congrArg (108 * ·)
    simp only [widePack, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X]
    apply Finset.sum_congr rfl; intro r _
    rw [raw_eval _ (jac_short r c), ← pow_mul,
      show 40 * (29 * r.val) = 1160 * r.val by ring, Nat.mul_comm]

private theorem column_recurrence_entry (c r : Fin 80) (hc : c ≠ 79) :
    (SeedData.U (coordinate c) *ᵥ (fun k => jacobianMatrix k (parent c))) r =
      jacobianMatrix r c := by
  let p := widePack (recurrenceVector c)
  have hd : p.natDegree < 2320 := by
    apply Nat.lt_succ_of_le
    apply Polynomial.natDegree_sum_le_of_forall_le; intro r _
    exact (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X_pow_le _)
      (recurrence_degree c r)).trans
        (Nat.add_le_add (Nat.mul_le_mul_left 29 (Nat.le_of_lt_succ r.isLt)) (le_refl 28))
  have hm : p.eval 1 < 2 ^ 40 := by
    have hrow (r : Fin 80) : (recurrenceVector c r).eval 1 ≤
        80 * (1270 * 2540) + 108 * 2540 := by
      have hsum : (∑ k : Fin 80,
          (columnVector (SeedData.cols (coordinate c) k) false r).eval 1 *
            (rawNatural (jac k (parent c))).eval 1) ≤ 80 * (1270 * 2540) :=
        (Finset.sum_le_sum fun k _ =>
          Nat.mul_le_mul (BinaryPacked.VectorBounds.row_mass (SeedData.bounds _ k) false r)
            (raw_mass _ (jac_short k (parent c)) (jac_valid k (parent c)))).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
      simp only [recurrenceVector, Polynomial.eval_add, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C]
      exact Nat.add_le_add hsum (Nat.mul_le_mul_left 108 (raw_mass _ (jac_short r c) (jac_valid r c)))
    calc
      p.eval 1 = ∑ r : Fin 80, (recurrenceVector c r).eval 1 := by
        simp only [p, widePack, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul]
      _ ≤ ∑ _r : Fin 80, (80 * (1270 * 2540) + 108 * 2540) :=
        Finset.sum_le_sum fun r _ => hrow r
      _ < 2 ^ 40 := by decide +kernel
  have hz := BinaryPacked.map_zero_of_check 40 33 2320 _ p
    (by decide) (by decide) (by decide) hd hm (wide_recurrence_eval c).symm
    (jac_short_and_columns.2 c hc)
  have hp : widePack (fun r => (recurrenceVector c r).map (Nat.castRingHom SeedField)) = 0 := by
    simpa only [p, widePack, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X] using hz
  have he := widePack_zero _ (fun r =>
    Polynomial.natDegree_map_le.trans_lt (lt_of_le_of_lt (recurrence_degree c r) (by decide))) hp r
  simp only [recurrenceVector, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C] at he
  change (∑ k : Fin 80, SeedData.U (coordinate c) r k * jacobianMatrix k (parent c)) +
    Polynomial.C (108 : SeedField) * jacobianMatrix r c = 0 at he
  have h108 : (108 : SeedField) = -1 := by decide
  rw [h108, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

private theorem column_recurrence (c : Fin 80) (hc : c ≠ 79) :
    jacobianMatrix *ᵥ Pi.single c 1 =
      SeedData.U (coordinate c) *ᵥ (jacobianMatrix *ᵥ Pi.single (parent c) 1) := by
  funext r
  simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
    (column_recurrence_entry c r hc).symm

private theorem cyclic_ext (p : QcrSeedTraceST.P)
    (hunit : jacobianMatrix *ᵥ Pi.single 79 1 = rhoShift p *ᵥ Pi.single 79 1) :
    jacobianMatrix = rhoShift p := by
  have hcols : ∀ n, ∀ i : Fin 80, degree i = n →
      jacobianMatrix *ᵥ Pi.single i 1 = rhoShift p *ᵥ Pi.single i 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hdegree
      by_cases hi : i = 79
      · subst i; exact hunit
      · obtain ⟨hd, _, hs⟩ := basis_step i hi
        rw [column_recurrence i hi, ih (degree (parent i)) (hdegree ▸ hd) (parent i) rfl]
        have hcomm : SeedData.U (coordinate i) * rhoShift p =
            rhoShift p * SeedData.U (coordinate i) := by
          rw [← rhoShift_retained, ← map_mul, ← map_mul, mul_comm]
        rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hs]
  funext r c
  simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using congrFun (hcols (degree c) c rfl) r

private theorem decode_map_sum (v : ℕ) (hv : v < 2 ^ (40 * 11)) :
    (∑ j : Fin 11, Polynomial.C ((v / 2 ^ (40 * j.val) % 2 ^ 40 : ℕ) : SeedField) *
      Polynomial.X ^ j.val) =
        (BinaryPacked.decode 40 200 v).map (Nat.castRingHom SeedField) := by
  rw [decode_truncate v 11 200 (by decide) hv]
  simp only [BinaryPacked.decode, Polynomial.map_sum, Polynomial.map_monomial]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    Polynomial.C ((v / 2 ^ (40 * j) % 2 ^ 40 : ℕ) : SeedField) * Polynomial.X ^ j) 11]
  apply Finset.sum_congr rfl; intro j _
  rw [Polynomial.C_mul_X_pow_eq_monomial]; rfl

private theorem unit_polynomial (i : Fin 80) :
    (∑ j : Fin 11, Polynomial.C (digit i j.val : SeedField) * Polynomial.X ^ j.val) =
      rawPoly (jac i 79) := by
  simpa only [digit_eq, rawPoly, rawNatural] using decode_map_sum (jac i 79).large (unit_short i)

private theorem rhoShift_scalar_mul (c : SeedField) (a b : ℕ) (p : QcrSeedTraceST.P) :
    rhoShift (C c * (X 0 ^ a * X 1 ^ b) * p) =
      (Polynomial.C c * Polynomial.X ^ a) • rhoShift p := by
  rw [map_mul, map_mul, map_mul, map_pow, map_pow,
    rhoShift_C, rhoShift_X0, rhoShift_X1, one_pow,
    smul_pow, one_pow, mul_one, smul_mul_assoc, one_mul, smul_smul,
    smul_mul_assoc, one_mul]

private theorem normal_unit : rhoShift normalPoly *ᵥ Pi.single 79 1 =
    jacobianMatrix *ᵥ Pi.single 79 1 := by
  calc
    _ = ∑ i : Fin 80, ∑ j : Fin 11,
        (Polynomial.C (digit i j.val : SeedField) * Polynomial.X ^ j.val) •
          (Pi.single i 1 : Fin 80 → Poly) := by
      simp only [normalPoly, map_sum, Matrix.sum_mulVec, rhoShift_scalar_mul,
        Matrix.smul_mulVec, rhoShift_basis]
    _ = ∑ i : Fin 80, rawPoly (jac i 79) • (Pi.single i 1 : Fin 80 → Poly) := by
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_smul, unit_polynomial]
    _ = _ := by
      funext r
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', jacobianMatrix]

private theorem polynomial_identification : jacobianMatrix = affineRepresentation
    (seedAffineMap (QcrSeedTraceST.curveMap seedJacobianPolynomialMatrix.det)) := by
  change jacobianMatrix = rhoShift (QcrSeedTraceCert.shiftAlg seedJacobianPolynomialMatrix.det)
  apply cyclic_ext
  exact normal_unit.symm.trans
    (congrArg (fun M => M *ᵥ Pi.single 79 1) determinant_normal.symm)

theorem jacobian_identification :
    QcrSeedTraceSealed28.functionFieldMatrix =
      QcrSeedTraceSealed28.genericRepresentation QcrSeedTraceCert28.seedChartJacobian.det :=
  QcrSeedTraceSealed28.jacobian_identification_to_functionField polynomial_identification

end QcrSeedTraceTableJ
