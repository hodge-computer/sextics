import Proposal.CurveAndSeedCechCoordinates

/-! Coordinate Čech vanishing for the twists entering the residue sequence
on the marked surface and on its orbit curves. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CycleQ2PencilMarkedTwistVanishing
section Surface
open CycleQ2SegreTangentLocal CycleQ2SeedQuotientFiniteFree CycleQ2SeedCechThreeOpen
  CycleQ2SeedCechLocalization CycleQ2SeedCechLocalizedBasis CycleQ2SeedCechRestrictions

abbrev RingAt (s : Finset (Fin 3)) := SeedLocal ℂ 57 Complex.I s
abbrev coords (s : Finset (Fin 3)) := localizedCoordinates ℂ 57 Complex.I s
abbrev res {s u : Finset (Fin 3)} := @restriction ℂ _ 57 Complex.I s u

/-- Only the total degree is fixed. Different cyclic characters can occur
in the same Laurent coordinate or in different summands. -/
def Weight (d : ℤ) {s : Finset (Fin 3)} (p : RingAt s) : Prop :=
  ∀ ab e, (shiftedGrade ab e).1 ≠ d → (coords s p ab).coeff e = 0

private def Supported (P : ℤ → Prop) {s : Finset (Fin 3)} (p : RingAt s) : Prop :=
  ∀ ab e, P (shiftedGrade ab e).1 → (coords s p ab).coeff e = 0

private theorem supported_primitives (P : ℤ → Prop) (p01 : RingAt {0,1}) (p02 : RingAt {0,2}) (p12 : RingAt {1,2})
    (h01 : Supported P p01) (h12 : Supported P p12)
    (hc : res (u:=Finset.univ) (by decide) p01 - res (by decide) p02 + res (by decide) p12 = 0) :
    ∃ (q0 : RingAt {0}) (q1 : RingAt {1}) (q2 : RingAt {2}),
      Supported P q0 ∧ Supported P q1 ∧ Supported P q2 ∧
      p01 = res (by decide) q1 - res (by decide) q0 ∧
      p02 = res (by decide) q2 - res (by decide) q0 ∧
      p12 = res (by decide) q2 - res (by decide) q1 := by
  let c := coords {0,1} p01
  let b := coords {0,2} p02
  let a := coords {1,2} p12
  let n := fun ab => nonnegativePart (c ab)
  have hz ab : c ab - b ab + a ab = 0 := by
    have z := congrArg (fun x => coords Finset.univ x ab) hc
    simpa only [c,b,a,res,coords,map_add,map_sub,map_zero,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,
      coordinates_restriction] using z
  have H ab := threeOpen_kernel (c ab) (b ab) (a ab)
    (localizedCoordinates_hasPoles ℂ 57 Complex.I _ p01 ab)
    (localizedCoordinates_hasPoles ℂ 57 Complex.I _ p02 ab)
    (localizedCoordinates_hasPoles ℂ 57 Complex.I _ p12 ab) (hz ab)
  obtain ⟨q0,hq0⟩ := (mem_range_localizedCoordinates ℂ 57 Complex.I {0} (fun ab => n ab - c ab)).2 (fun ab => (H ab).1)
  obtain ⟨q1,hq1⟩ := (mem_range_localizedCoordinates ℂ 57 Complex.I {1} n).2 (fun ab => (H ab).2.1)
  obtain ⟨q2,hq2⟩ := (mem_range_localizedCoordinates ℂ 57 Complex.I {2} (fun ab => a ab + n ab)).2 (fun ab => (H ab).2.2.1)
  have hn ab e (he : P (shiftedGrade ab e).1) : (n ab).coeff e = 0 := by
    simp [n,nonnegativePart_apply,c,h01 ab e he]
  refine ⟨q0,q1,q2,?_,?_,?_,?_,?_,?_⟩
  · intro ab e he
    simp only [coords,hq0,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hn ab e he]
    exact sub_eq_zero.mpr (h01 ab e he).symm
  · intro ab e he
    simpa only [coords,hq1] using hn ab e he
  · intro ab e he
    simp only [coords,hq2,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hn ab e he,add_zero]
    exact h12 ab e he
  · apply localizedCoordinates_injective ℂ 57 Complex.I {0,1}
    funext ab
    simpa only [res,map_sub,Pi.sub_apply,coordinates_restriction,hq0,hq1] using (H ab).2.2.2.1
  · apply localizedCoordinates_injective ℂ 57 Complex.I {0,2}
    funext ab
    simpa only [res,map_sub,Pi.sub_apply,coordinates_restriction,hq0,hq2] using (H ab).2.2.2.2.1
  · apply localizedCoordinates_injective ℂ 57 Complex.I {1,2}
    funext ab
    simpa only [res,map_sub,Pi.sub_apply,coordinates_restriction,hq1,hq2] using (H ab).2.2.2.2.2

theorem surface_primitives (d : ℤ) (p01 : RingAt {0,1}) (p02 : RingAt {0,2}) (p12 : RingAt {1,2})
    (h01 : Weight d p01) (h12 : Weight d p12)
    (hc : res (u:=Finset.univ) (by decide) p01 - res (by decide) p02 + res (by decide) p12 = 0) :
    ∃ (q0 : RingAt {0}) (q1 : RingAt {1}) (q2 : RingAt {2}),
      Weight d q0 ∧ Weight d q1 ∧ Weight d q2 ∧
      p01 = res (by decide) q1 - res (by decide) q0 ∧
      p02 = res (by decide) q2 - res (by decide) q0 ∧
      p12 = res (by decide) q2 - res (by decide) q1 :=
  supported_primitives (· ≠ d) p01 p02 p12 h01 h12 hc

/-- Exactness before projecting to the degree of a projective frame. -/
theorem ungraded_primitives (p01 : RingAt {0,1}) (p02 : RingAt {0,2}) (p12 : RingAt {1,2})
    (hc : res (u:=Finset.univ) (by decide) p01 - res (by decide) p02 + res (by decide) p12 = 0) :
    ∃ (q0 : RingAt {0}) (q1 : RingAt {1}) (q2 : RingAt {2}),
      p01 = res (by decide) q1 - res (by decide) q0 ∧
      p02 = res (by decide) q2 - res (by decide) q0 ∧
      p12 = res (by decide) q2 - res (by decide) q1 := by
  obtain ⟨a,b,c,_,_,_,edges⟩ := supported_primitives (fun _ => False) p01 p02 p12
    (fun _ _ h => h.elim) (fun _ _ h => h.elim) hc
  exact ⟨a,b,c,edges⟩

end Surface

section Orbit
open CycleQ2CurveRestriction CycleQ2CurveQuotientFiniteFree CycleQ2CurveCechTwoOpen
  CycleQ2CurveCechLocalization CycleQ2CurveCechLocalizedBasis CycleQ2CurveCechRestrictions

/-- Every overlap section of degree five on the original orbit component is
a difference of degree-five regular chart sections. -/
theorem orbit_primitives (p : CurveLocal ℂ .left 57 Complex.I {0,1})
    (hp : ∀ ab, HasDegree ab 5 (localizedCoordinates ℂ .left 57 Complex.I {0,1} p ab)) :
    ∃ (q0 : CurveLocal ℂ .left 57 Complex.I {0}) (q1 : CurveLocal ℂ .left 57 Complex.I {1}),
      (∀ ab, HasDegree ab 5 (localizedCoordinates ℂ .left 57 Complex.I {0} q0 ab)) ∧
      (∀ ab, HasDegree ab 5 (localizedCoordinates ℂ .left 57 Complex.I {1} q1 ab)) ∧
      p = restriction ℂ .left 57 Complex.I (by decide) q1 -
        restriction ℂ .left 57 Complex.I (by decide) q0 :=
  coordinateCech_exact ℂ .left 57 Complex.I 5 (by decide) p hp
end Orbit
end CycleQ2PencilMarkedTwistVanishing
#print axioms CycleQ2PencilMarkedTwistVanishing.surface_primitives
#print axioms CycleQ2PencilMarkedTwistVanishing.orbit_primitives
