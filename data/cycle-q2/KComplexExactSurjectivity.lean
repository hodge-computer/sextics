import Proposal.KComplexShortExactConnecting

/-!
# Surjectivity after a vanishing kernel cohomology group

Verification status and exact-source receipts are recorded in the checkpoint manifest.

A cocycle in the quotient has an actual cochain lift. Its derivative lies
in the original kernel complex; vanishing in the next cohomological degree
gives a primitive there. Subtracting that primitive corrects the lift to
an actual cocycle. This applies to the radial sequence after its native
section maps and exactness have been supplied.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2KComplexExactSurjectivity

open HodgeComputer.CechDeRham
open CycleQ2KComplexShortExactConnecting (composition_zero)

universe u v
variable {K : Type u} [CommRing K] {A B C : KComplex.{u,v} K}
    (i : KChainMap A B) (g : KChainMap B C)
    (hi : ∀ n, Function.Injective (i.f n))
    (hg : ∀ n, Function.Surjective (g.f n))
    (hexact : ∀ n, Function.Exact (i.f n) (g.f n))

include hi hg hexact in
/-- The original quotient map is surjective in cohomology when the next
cohomology group of its original kernel complex vanishes. -/
theorem mapH_surjective (n : ℤ) [Subsingleton (A.H (n + 1))] :
    Function.Surjective (g.mapH n) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : C.d n c.val = 0 := c.property
    obtain ⟨b, hb⟩ := hg n c.val
    have hgb : g.f (n + 1) (B.d n b) = 0 := by
      rw [← g.comm_apply n b, hb, hc]
    obtain ⟨a, ha⟩ := (hexact (n + 1) (B.d n b)).mp hgb
    have hda : A.d (n + 1) a = 0 := by
      apply hi (n + 1 + 1)
      rw [map_zero, ← i.comm_apply (n + 1) a, ha, B.d_d]
    have hclass : A.mkH (n + 1) a hda = 0 := Subsingleton.elim _ _
    obtain ⟨w, hw⟩ := (A.mem_boundaries_succ_iff n a).mp
      ((A.mkH_eq_zero_iff (n + 1) a hda).mp hclass)
    have hdb : B.d n (b - i.f n w) = 0 := by
      rw [map_sub, i.comm_apply n w, hw, ha, sub_self]
    have hgc : g.f n (b - i.f n w) = c.val := by
      rw [map_sub, composition_zero i g hexact, hb, sub_zero]
    refine ⟨B.mkH n (b - i.f n w) hdb, ?_⟩
    rw [KChainMap.mapH_mkH]
    change C.mkH n (g.f n (b - i.f n w)) _ = C.mkH n c.val hc
    apply congrArg (C.boundariesInCycles n).mkQ
    exact Subtype.ext hgc

end CycleQ2KComplexExactSurjectivity

#print axioms CycleQ2KComplexExactSurjectivity.mapH_surjective
