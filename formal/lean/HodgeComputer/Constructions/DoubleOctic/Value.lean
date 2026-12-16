import HodgeComputer.Constructions.DoubleOctic.Jets

/-!
# A nonzero relation at the Fermat point

Select a shortest list of derivatives with nonzero value on a coefficient
of a polynomial relation. Every nontrivial exponent shift in the iterated
connection uses fewer coefficient derivatives, so it vanishes. This
bypasses a rank calculation for an integral lattice of relations.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Value

open MvPolynomial DoubleOctic.Grading DoubleOctic.OddFrame DoubleOctic.Kernel DoubleOctic.Slice DoubleOctic.Euler DoubleOctic.Jets
noncomputable section

theorem vanish {q : Params} (hc : q = C (q.coeff 0)) (ha : atF q = 0) : q = 0 := by
  rw [hc, atF, aeval_C] at ha
  change q.coeff 0 = 0 at ha
  rw [hc, ha, map_zero]

theorem detects (p : Params) (h : ∀ s : List Base, atF (jet s p) = 0) : p = 0 := by
  suffices hc : ∀ n (q : Params), q.totalDegree ≤ n →
      (∀ s : List Base, atF (jet s q) = 0) → q = 0 from hc _ _ le_rfl h
  intro n
  induction n with
  | zero =>
    intro q hq he
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hq)
    exact vanish hc (he [])
  | succ n ih =>
    intro q hq he
    have hz (i : Base) : pderiv i q = 0 :=
      ih _ (DoubleOctic.Differential.drop hq i) (fun s => he (i :: s))
    have hc := DoubleOctic.Differential.constant q hz
    exact vanish hc (he [])

theorem shortest (v : Vec Params) (hv : v ≠ 0) :
    ∃ (s : List Base) (a : Frame), atF (jet s (v a)) ≠ 0 ∧
      ∀ (r : List Base), r.length < s.length → ∀ b, atF (jet r (v b)) = 0 := by
  classical
  have hn : ∃ n : ℕ, ∃ (s : List Base) (a : Frame), s.length = n ∧ atF (jet s (v a)) ≠ 0 := by
    by_contra! hz
    exact hv (funext fun a => detects _ (fun s => hz _ s a rfl))
  obtain ⟨s, a, he, h⟩ := Nat.find_spec hn
  refine ⟨s, a, h, fun r hr b => ?_⟩
  rw [he] at hr
  by_contra hh
  exact Nat.find_min hn hr ⟨r, b, rfl, hh⟩

theorem leading (s : List Base) (p : Params) (a : Exp)
    (h : ∀ r : List Base, r.length < s.length → atF (jet r p) = 0) :
    moment s a p = atF (jet s p) • hit a := by
  induction s generalizing a p with
  | nil => rfl
  | cons i s ih =>
    have hd (r : List Base) (hr : r.length < s.length) :
        atF (jet r (pderiv i p)) = 0 := h (i :: r) (by simpa)
    cases i with
    | inr i => exact ih _ _ hd
    | inl e =>
      have hp (r : List Base) (hr : r.length ≤ s.length) : atF (jet r p) = 0 :=
        h r (by simpa)
      rw [moment, ih _ _ hd, ih p (a + e.val) (fun r hr => hp r hr.le), hp s le_rfl,
        zero_smul, sub_zero]
      rfl

variable (K : Type) [Field K] [CharZero K] [Algebra Params K] [IsFractionRing Params K]
  (F : Type*) [Field F] [CharZero F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

theorem exists_value : ∃ y ∈ space K F, y ≠ 0 := by
  obtain ⟨v, hv, he⟩ := nonzero K F
  obtain ⟨s, a, hn, hs⟩ := shortest v hv
  refine ⟨_, moments_mem K F v he s, ?_⟩
  intro h
  have hm (b : Frame) :
      moment s b.val (v b) = atF (jet s (v b)) • (Pi.single b 1 : Vec ℚ) := by
    rw [leading s _ _ (fun r hr => hs r hr b), reduced]
  have ha := congrFun h a
  simp [hm, Finset.sum_apply, Pi.single_apply] at ha
  exact hn ha

theorem ne_bot : space K F ≠ ⊥ := by
  obtain ⟨v, hv, hn⟩ := exists_value K F
  intro he
  rw [he, Submodule.mem_bot] at hv
  exact hn hv

end
end DoubleOctic.Value
