import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Localization.Cardinality

/-! Transport from a geometric generic member of a complex polynomial family
to a complex member. The isomorphism need not fix the original complex scalars. -/

namespace CycleQ2ComplexGenericCoefficientField
open Cardinal
open scoped Cardinal

/-- Algebraically closed uncountable fields of the same cardinality admit an
isomorphism preserving the chosen maps from any countable base field. -/
private theorem exists_algEquiv_of_card (k K L : Type) [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed K] [IsAlgClosed L]
    [Countable k] (hK : ℵ₀ < #K) (hKL : #K = #L) : Nonempty (K ≃ₐ[k] L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k L
  have hcount : #k ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hsK := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hcount hK
  have htL := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hcount (hK.trans_eq hKL)
  obtain ⟨e⟩ := Cardinal.eq.mp (hsK.symm.trans (hKL.trans htL))
  let A := Algebra.adjoin k (Set.range ((↑) : s → K))
  let B := Algebra.adjoin k (Set.range ((↑) : t → L))
  let : IsAlgClosure A K := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let : IsAlgClosure B L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let rename : MvPolynomial s k ≃ₐ[k] MvPolynomial t k :=
    AlgEquiv.ofAlgHom (MvPolynomial.rename e) (MvPolynomial.rename e.symm) (by ext; simp) (by ext; simp)
  let ab : A ≃ₐ[k] B := (hs.1.aevalEquiv.symm.trans rename).trans ht.1.aevalEquiv
  let E := IsAlgClosure.equivOfEquiv K L ab.toRingEquiv
  refine ⟨{ E with commutes' := ?_ }⟩
  intro x
  change IsAlgClosure.equivOfEquiv K L ab.toRingEquiv
    (algebraMap A K (algebraMap k A x)) = algebraMap B L (algebraMap k B x)
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  exact congrArg (algebraMap B L) (ab.commutes x)

/-- The geometric generic coefficient field of a finite-parameter complex
family can be identified with the complex numbers preserving a specified
countable field of definition. -/
theorem exists_algEquiv (ι k : Type) [Finite ι] [Field k] [Countable k]
    [Algebra k (AlgebraicClosure (FractionRing (MvPolynomial ι ℂ)))] [Algebra k ℂ] :
    Nonempty (AlgebraicClosure (FractionRing (MvPolynomial ι ℂ)) ≃ₐ[k] ℂ) := by
  let P := MvPolynomial ι ℂ
  let K := FractionRing P
  let C := AlgebraicClosure K
  have hp : #P = #ℂ := by
    apply le_antisymm
    · refine MvPolynomial.cardinalMk_le_max.trans ?_
      exact sup_le (sup_le le_rfl ((lt_aleph0_of_finite ι).le.trans (aleph0_le_mk ℂ))) (aleph0_le_mk ℂ)
    · exact mk_le_of_injective (MvPolynomial.C_injective ι ℂ)
  have hk : #K = #ℂ := (mk_fractionRing P).trans hp
  have hc : #C = #ℂ := by
    apply le_antisymm
    · refine (Algebra.IsAlgebraic.cardinalMk_le_max K C).trans ?_
      rw [hk]
      exact max_le le_rfl (aleph0_le_mk ℂ)
    · rw [← hk]
      exact mk_le_of_injective (algebraMap K C).injective
  refine exists_algEquiv_of_card k C ℂ ?_ hc
  rw [hc, mk_complex]
  exact aleph0_lt_continuum

end CycleQ2ComplexGenericCoefficientField

#print axioms CycleQ2ComplexGenericCoefficientField.exists_algEquiv
