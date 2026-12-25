import Proposal.PfCartSample

/-!
# An integer mass bound for the first jets
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Pivot.Sample
open Matrix Polynomial PfaffianCurrent.Separation.Presentation Digit
noncomputable section

def JetBound (u : JetAt ℤ[X]) (m : ℕ) : Prop := Bound u.fst m ∧ Bound u.snd m

namespace JetBound
variable {a b : JetAt ℤ[X]} {m n : ℕ}

theorem mono (ha : JetBound a m) (h : m ≤ n) : JetBound a n :=
  ⟨ha.1.mono h, ha.2.mono h⟩

theorem add (ha : JetBound a m) (hb : JetBound b n) : JetBound (a+b) (m+n) :=
  ⟨ha.1.add hb.1,ha.2.add hb.2⟩

theorem sub (ha : JetBound a m) (hb : JetBound b n) : JetBound (a-b) (m+n) :=
  ⟨ha.1.sub hb.1,ha.2.sub hb.2⟩

theorem neg (ha : JetBound a m) : JetBound (-a) m := ⟨ha.1.neg,ha.2.neg⟩

theorem mul (ha : JetBound a m) (hb : JetBound b n) : JetBound (a*b) (2*m*n) := by
  rw [show 2*m*n=m*n+m*n by ring]
  exact ⟨(ha.1.mul hb.1).mono (Nat.le_add_right ..), (ha.1.mul hb.2).add (ha.2.mul hb.1)⟩

theorem pow (ha : JetBound a m) (k : ℕ) : JetBound (a^k) ((2*m)^k) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ⟨Digit.one,Digit.zero.mono (by decide : 0 ≤ 1)⟩
  | succ k ih =>
    rw [pow_succ',pow_succ']
    exact ha.mul ih

theorem form (z a : Form (JetAt ℤ[X])) (hz : ∀ i, JetBound (z i) 16)
    (ha : ∀ i, JetBound (a i) 6) : JetBound (atForm z a) 768 :=
  ((((ha 0).mul (hz 0)).add ((ha 1).mul (hz 1))).add ((ha 2).mul (hz 2))).add
    ((ha 3).mul (hz 3))

set_option maxHeartbeats 800000 in
theorem block (p : Fin 3 → JetAt ℤ[X]) (N : Fin 3 → Fin 3 → JetAt ℤ[X])
    (ha : JetBound a 6) (hb : JetBound b 6) (hp : ∀ i, JetBound (p i) 2)
    (hN : ∀ i j, JetBound (N i j) 768) (i j : Fin 6) :
    JetBound (skewBlock a b p N i j) 10000 := by
  have h0 : JetBound 0 10000 :=
    ⟨Digit.zero.mono (by decide : 0 ≤ 10000), Digit.zero.mono (by decide : 0 ≤ 10000)⟩
  have h1 (k) := ((ha.mul (hp k)).mono (by decide : 24 ≤ 10000))
  have h2 (k l) := (ha.mul (hN k l)).mono (by decide : 9216 ≤ 10000)
  have h4 (k) := ((hb.pow 2).mul (hp k)).mono (by decide : 576 ≤ 10000)
  have h6 (k) := (hp k).mono (by decide : 2 ≤ 10000)
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h1 2
  · exact (h1 1).neg
  · exact h2 0 0
  · exact h2 0 1
  · exact (hb.neg.mul (hN 0 2)).mono (by decide)
  · exact (h1 2).neg
  · exact h0
  · exact h1 0
  · exact h2 1 0
  · exact h2 1 1
  · exact (hb.neg.mul (hN 1 2)).mono (by decide)
  · exact ((h1 1).neg).neg
  · exact (h1 0).neg
  · exact h0
  · exact h2 2 0
  · exact h2 2 1
  · exact (hb.neg.mul (hN 2 2)).mono (by decide)
  · exact (h2 0 0).neg
  · exact (h2 1 0).neg
  · exact (h2 2 0).neg
  · exact h0
  · exact (h6 2).neg
  · exact ((hb.pow 2).neg.mul (hp 1)).mono (by decide)
  · exact (h2 0 1).neg
  · exact (h2 1 1).neg
  · exact (h2 2 1).neg
  · exact ((h6 2).neg).neg
  · exact h0
  · exact h4 0
  · exact ((hb.neg.mul (hN 0 2)).mono (by decide)).neg
  · exact ((hb.neg.mul (hN 1 2)).mono (by decide)).neg
  · exact ((hb.neg.mul (hN 2 2)).mono (by decide)).neg
  · exact (((hb.pow 2).neg.mul (hp 1)).mono (by decide)).neg
  · exact (h4 0).neg
  · exact h0

theorem eval_value (x : Fin 6 → JetAt ℤ[X]) (w : Input (JetAt ℤ[X])) (t : JetAt ℤ[X])
    (hx : ∀ i, JetBound (x i) 1) (hw : ∀ i, JetBound (w i) 6)
    (ht : JetBound t 6) (i : Fin 8) : JetBound (value x w t i) (2^48) := by
  let z := ![x 0^2 + x 3^2, x 1^2 + x 4^2, x 2^2, x 5^2]
  let p := ![x 0*x 3, x 1*x 4, x 2*x 5]
  let M := skewBlock (w 0) t p (atN z w)
  have hz (i) : JetBound (z i) 16 := by
    fin_cases i
    · exact (((hx 0).pow 2).add ((hx 3).pow 2)).mono (by decide)
    · exact (((hx 1).pow 2).add ((hx 4).pow 2)).mono (by decide)
    · exact ((hx 2).pow 2).mono (by decide)
    · exact ((hx 5).pow 2).mono (by decide)
  have hp (i) : JetBound (p i) 2 := by
    fin_cases i
    · exact (hx 0).mul (hx 3)
    · exact (hx 1).mul (hx 4)
    · exact (hx 2).mul (hx 5)
  have hM (i j) : JetBound (M i j) 10000 :=
    block p _ (hw 0) ht hp (fun k l => form z _ hz (fun _ => hw _)) i j
  have hd (i j) : JetBound (minor M i j) 600000000 :=
    (((hM 0 2).mul (hM i j)).sub ((hM 0 i).mul (hM 2 j))).add ((hM 0 j).mul (hM 2 i))
  have he (i j) : JetBound (t*(p 1)^6*minor M i j) (2^48) :=
    ((ht.mul ((hp 1).pow 6)).mul (hd i j)).mono (by decide)
  have hu := ((hx 0).pow 2).sub ((hx 3).pow 2)
  have hv := (hw 41).mul (((hx 1).pow 2).sub ((hx 4).pow 2))
  have hr := (hu.sub hv).mul (form z (r w) hz (fun _ => hw _))
  fin_cases i
  · exact (hd 1 3).mono (by decide)
  · exact he 4 5
  · exact (hd 1 4).mono (by decide)
  · exact (he 3 5).neg
  · exact (hd 1 5).mono (by decide)
  · exact he 3 4
  · exact (hu.add hv).mono (by decide)
  · exact (((hp 1).pow 7).mul hr).mono (by decide)
end JetBound

theorem small : Bound (sample Z).det (40320*(2^48)^8) := by
  apply Bound.det
  intro i j
  have hx (k) : JetBound (gx Z j k) 1 := by
    refine ⟨by simpa [gx,Z] using (Digit.var.pow (weight k)), ?_⟩
    change Bound (if j=k.castSucc.castSucc then 1 else 0) 1
    split
    · exact Digit.one
    · exact Digit.zero.mono (by decide)
  have hw (k) : JetBound (raw ℤ[X] j k) 6 := by
    have hc : ∀ i, (center i).natAbs ≤ 6 := by decide +kernel
    have hd : ∀ j k, (direction j k).natAbs ≤ 6 := by decide +kernel
    exact ⟨(integer _).mono (hc k), (integer _).mono (hd j k)⟩
  have ht : JetBound (inverse ℤ[X] j) 6 :=
    ⟨Digit.one.mono (by decide), (hw 0).2.neg⟩
  exact (JetBound.eval_value _ _ _ hx hw ht i).2

end
end PfaffianCurrent.Pivot.Sample
