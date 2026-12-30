import HodgeComputer.Constructions.EllipticPoints.PoleOrder

/-!
# Reduction to logarithmic representatives and primitives

Reduction applies to any form whose differential has at most a simple
pole. In particular closed forms admit logarithmic representatives and
logarithmic boundaries admit logarithmic primitives.
-/

noncomputable section
namespace EllipticPoints.Poincare.Patch
open HodgeComputer.CechDeRham

variable {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing C] [Algebra ℂ C] (T : Patch A B) {p : ℕ}

theorem reduce_order {ω : Ω B (p+1)} (n : ℕ)
    (ho : T.Order n ω) (hd : T.Simple (d ω)) :
    ∃ ζ : Ω B p, ∃ a : Ω A p, ∃ b : Ω A (p+1), Log T.j T.f (ω - d ζ) a b := by
  induction n generalizing ω with
  | zero =>
    obtain ⟨b,hb⟩ := ho
    rw [pow_zero,one_smul] at hb
    exact ⟨0,0,b,by rw [d_zero,sub_zero,hb]; exact Log.regular _ _ _⟩
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨γ,hγ⟩ := ho
      obtain ⟨a,b,rfl⟩ := T.split_numerator hγ hd
      exact ⟨0,a,b,by rw [d_zero,sub_zero]; simpa only [Log,Nat.zero_add,pow_one] using hγ⟩
    | succ k =>
      obtain ⟨η,hη⟩ := T.lower ho hd
      obtain ⟨ζ,a,b,hζ⟩ := ih hη (by rw [d_sub,d_d,sub_zero]; exact hd)
      exact ⟨η+ζ,a,b,by rw [d_add,← sub_sub]; exact hζ⟩

theorem reduce {ω : Ω B (p+1)} (hd : T.Simple (d ω)) :
    ∃ ζ : Ω B p, ∃ a : Ω A p, ∃ b : Ω A (p+1), Log T.j T.f (ω - d ζ) a b := by
  obtain ⟨n,hn⟩ := T.fraction _ ω
  exact T.reduce_order n hn hd

/-- No bound on the order of the original closed representative is needed. -/
theorem reduce_closed {ω : Ω B (p+1)} (h : d ω = 0) :
    ∃ ζ : Ω B p, ∃ a : Ω A p, ∃ b : Ω A (p+1), Log T.j T.f (ω - d ζ) a b :=
  T.reduce ⟨0,by rw [h,smul_zero,map_zero]⟩

theorem reduce_primitive {ω : Ω B (p+1+1)} (h : T.Simple ω)
    (he : Forms.HasPrimitive ω) :
    ∃ η : Ω B (p+1), ∃ a : Ω A p, ∃ b : Ω A (p+1), Log T.j T.f η a b ∧ d η = ω := by
  obtain ⟨θ,hθ⟩ := he
  change d θ = ω at hθ
  obtain ⟨ζ,a,b,hζ⟩ := T.reduce (ω := θ) (by rw [hθ]; exact h)
  exact ⟨θ - d ζ,a,b,hζ,by rw [d_sub,d_d,sub_zero,hθ]⟩

variable (r : A →ₐ[ℂ] C) (hr : r T.f = 0)
include hr

theorem residue_closed {ω : Ω B (p+1)} {a : Ω A p} {b : Ω A (p+1)}
    (h : Log T.j T.f ω a b) (hω : d ω = 0) : d (deRhamMap r _ a) = 0 := by
  have h' := h.diff T.unit
  rw [hω] at h'
  have e := h'.unique (Log.zero _ _ _) (T.inj _) r hr T.D T.normal
  rw [map_neg,map_zero,neg_eq_zero] at e
  rw [d_map,e]

/-- If the ambient logarithmic form is exact, its coefficient on f = 0
has a regular primitive. The sign agrees with df/f on the left. -/
theorem residue_exact {ω : Ω B (p+1+1)} {a : Ω A (p+1)} {b : Ω A (p+1+1)}
    (h : Log T.j T.f ω a b) (he : Forms.HasPrimitive ω) :
    Forms.HasPrimitive (deRhamMap r _ a) := by
  obtain ⟨η,u,v,hu,hη⟩ := T.reduce_primitive ⟨_,h⟩ he
  have h' := hu.diff T.unit
  rw [hη] at h'
  have e := h.unique h' (T.inj _) r hr T.D T.normal
  refine ⟨-deRhamMap r _ u,?_⟩
  change d _ = _
  rw [d_neg,d_map,e,map_neg]

end EllipticPoints.Poincare.Patch
