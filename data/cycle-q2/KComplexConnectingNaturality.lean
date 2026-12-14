import Proposal.KComplexNormalConnecting

/-!
# Naturality of the specified positive connecting maps

The two connecting maps are the existing mapping-fiber constructions, with
their already proved positive lifted-cocycle formulas. A commutative diagram
of the actual short exact complexes makes these very maps commute on
cohomology. The proof transports a lift, rather than making compatible
choices of inverses to the two mapping-fiber comparisons.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2KComplexShortExactConnecting

open HodgeComputer.CechDeRham

universe u v
variable {K : Type u} [CommRing K] {A B C A' B' C' : KComplex.{u,v} K}
  (i : KChainMap A B) (g : KChainMap B C)
  (hi : ∀ n, Function.Injective (i.f n))
  (hg : ∀ n, Function.Surjective (g.f n))
  (he : ∀ n, Function.Exact (i.f n) (g.f n))
  (i' : KChainMap A' B') (g' : KChainMap B' C')
  (hi' : ∀ n, Function.Injective (i'.f n))
  (hg' : ∀ n, Function.Surjective (g'.f n))
  (he' : ∀ n, Function.Exact (i'.f n) (g'.f n))
  (α : KChainMap A A') (β : KChainMap B B') (γ : KChainMap C C')
  (hleft : i'.comp α = β.comp i) (hright : g'.comp β = γ.comp g)

include hleft hright in
/-- The positive degree-two connecting map commutes with the given
diagram of the original complexes. -/
theorem connecting_natural (x : C.H 2) :
    connecting i' g' hi' hg' he' (γ.mapH 2 x) =
      α.mapH 3 (connecting i g hi hg he x) := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : C.d 2 c.val = 0 := c.property
    obtain ⟨b, hb⟩ := hg 2 c.val
    have hgb : g.f 3 (B.d 2 b) = 0 := by
      change g.f (2 + 1) (B.d 2 b) = 0
      rw [← g.comm_apply 2 b, hb]
      exact hc
    obtain ⟨a, ha⟩ := (he 3 _).mp hgb
    have hc' : C'.d 2 (γ.f 2 c.val) = 0 := by
      rw [γ.comm_apply, hc, map_zero]
    have hb' : g'.f 2 (β.f 2 b) = γ.f 2 c.val := by
      calc
        _ = γ.f 2 (g.f 2 b) :=
          congrArg (fun f : KChainMap B C' => f.f 2 b) hright
        _ = _ := congrArg (γ.f 2) hb
    have ha' : i'.f 3 (α.f 3 a) = B'.d 2 (β.f 2 b) := by
      calc
        _ = β.f 3 (i.f 3 a) :=
          congrArg (fun f : KChainMap A B' => f.f 3 a) hleft
        _ = β.f 3 (B.d 2 b) := congrArg (β.f 3) ha
        _ = _ := (β.comm_apply 2 b).symm
    change connecting i' g' hi' hg' he' (γ.mapH 2 (C.mkH 2 c.val hc)) =
      α.mapH 3 (connecting i g hi hg he (C.mkH 2 c.val hc))
    rw [KChainMap.mapH_mkH,
      connecting_on_lift i' g' hi' hg' he' (γ.f 2 c.val) hc' (β.f 2 b) hb'
        (α.f 3 a) ha',
      connecting_on_lift i g hi hg he c.val hc b hb a ha,
      KChainMap.mapH_mkH]

end CycleQ2KComplexShortExactConnecting

namespace CycleQ2KComplexNormalConnecting

open HodgeComputer.CechDeRham

universe u v
variable {K : Type u} [CommRing K] {A B C A' B' C' : KComplex.{u,v} K}
  (i : KChainMap A B) (g : KChainMap B C)
  (hi : ∀ n, Function.Injective (i.f n))
  (hg : ∀ n, Function.Surjective (g.f n))
  (he : ∀ n, Function.Exact (i.f n) (g.f n))
  (i' : KChainMap A' B') (g' : KChainMap B' C')
  (hi' : ∀ n, Function.Injective (i'.f n))
  (hg' : ∀ n, Function.Surjective (g'.f n))
  (he' : ∀ n, Function.Exact (i'.f n) (g'.f n))
  (α : KChainMap A A') (β : KChainMap B B') (γ : KChainMap C C')
  (hleft : i'.comp α = β.comp i) (hright : g'.comp β = γ.comp g)

include hleft hright in
/-- The positive degree-zero normal connecting map commutes with the
given diagram of the original complexes. -/
theorem connecting_natural (x : C.H 0) :
    connecting i' g' hi' hg' he' (γ.mapH 0 x) =
      α.mapH 1 (connecting i g hi hg he x) := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : C.d 0 c.val = 0 := c.property
    obtain ⟨b, hb⟩ := hg 0 c.val
    have hgb : g.f 1 (B.d 0 b) = 0 := by
      change g.f (0 + 1) (B.d 0 b) = 0
      rw [← g.comm_apply 0 b, hb]
      exact hc
    obtain ⟨a, ha⟩ := (he 1 _).mp hgb
    have hc' : C'.d 0 (γ.f 0 c.val) = 0 := by
      rw [γ.comm_apply, hc, map_zero]
    have hb' : g'.f 0 (β.f 0 b) = γ.f 0 c.val := by
      calc
        _ = γ.f 0 (g.f 0 b) :=
          congrArg (fun f : KChainMap B C' => f.f 0 b) hright
        _ = _ := congrArg (γ.f 0) hb
    have ha' : i'.f 1 (α.f 1 a) = B'.d 0 (β.f 0 b) := by
      calc
        _ = β.f 1 (i.f 1 a) :=
          congrArg (fun f : KChainMap A B' => f.f 1 a) hleft
        _ = β.f 1 (B.d 0 b) := congrArg (β.f 1) ha
        _ = _ := (β.comm_apply 0 b).symm
    change connecting i' g' hi' hg' he' (γ.mapH 0 (C.mkH 0 c.val hc)) =
      α.mapH 1 (connecting i g hi hg he (C.mkH 0 c.val hc))
    rw [KChainMap.mapH_mkH,
      connecting_on_lift i' g' hi' hg' he' (γ.f 0 c.val) hc' (β.f 0 b) hb'
        (α.f 1 a) ha',
      connecting_on_lift i g hi hg he c.val hc b hb a ha,
      KChainMap.mapH_mkH]

end CycleQ2KComplexNormalConnecting
end

#print axioms CycleQ2KComplexShortExactConnecting.connecting_natural
#print axioms CycleQ2KComplexNormalConnecting.connecting_natural
