import Proposal.GeometricIncidenceFirstOrder
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Section-ring identities shared by the marked surface and its relative Cartier curve.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2DualFiberSections
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CycleQ2IncidenceFirstOrder
open scoped DualNumber

private abbrev residue := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

theorem ring_square {S C : Type} [CommRing S] [CommRing C] (a : ℂ[ε] →+* S)
    (b : ℂ →+* C) (u : S →+* C)
    (h : IsPullback (Spec.map (CommRingCat.ofHom u)) (Spec.map (CommRingCat.ofHom b))
      (Spec.map (CommRingCat.ofHom a)) firstOrderClosedPoint) :
    u.comp a = b.comp residue := by
  have e := h.w
  rw [firstOrderClosedPoint, ← Spec.map_comp, ← Spec.map_comp] at e
  exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp e)

theorem kernel_of_dual_fiber {S C : Type} [CommRing S] [CommRing C]
    (a : ℂ[ε] →+* S) (b : ℂ →+* C) (u : S →+* C)
    (h : IsPullback (Spec.map (CommRingCat.ofHom u)) (Spec.map (CommRingCat.ofHom b))
      (Spec.map (CommRingCat.ofHom a)) firstOrderClosedPoint) :
    RingHom.ker u = Ideal.span {a ε} := by
  let J : Ideal S := Ideal.span {a ε}
  let q := Ideal.Quotient.mk J
  let c := q.comp (a.comp (algebraMap ℂ ℂ[ε]))
  have hq : q.comp a = c.comp residue := by
    apply RingHom.ext
    intro x
    have he : x = algebraMap ℂ ℂ[ε] x.fst + algebraMap ℂ ℂ[ε] x.snd * ε := by
      apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    change q (a x) = q (a (algebraMap ℂ ℂ[ε] x.fst))
    conv_lhs => rw [he]
    rw [map_add, map_mul, map_add, map_mul, show q (a ε) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), mul_zero, add_zero]
  have hs : Spec.map (CommRingCat.ofHom q) ≫ Spec.map (CommRingCat.ofHom a) =
      Spec.map (CommRingCat.ofHom c) ≫ firstOrderClosedPoint := by
    rw [firstOrderClosedPoint, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hq)
  obtain ⟨l,hl⟩ := Spec.map_surjective (h.lift _ _ hs)
  have hx := h.lift_fst _ _ hs
  rw [← hl, ← Spec.map_comp] at hx
  have hlq : l.hom.comp u = q := congrArg CommRingCat.Hom.hom (Spec.map_inj.mp hx)
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (RingHom.congr_fun hlq x).symm.trans ((congrArg l.hom hx).trans (map_zero _))
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact (RingHom.congr_fun (ring_square a b u h) ε).trans (map_zero b)

end CycleQ2DualFiberSections
end
