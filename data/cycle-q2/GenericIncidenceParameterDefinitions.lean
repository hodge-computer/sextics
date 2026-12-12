import Proposal.GenericSexticCoefficientRing

/-!
# The original parameter aliases and sextic coefficient evaluation

These are exact foundational declarations from the pinned aa6b96f sources.
The full parameter index, coefficient selection, raw sextic ring, and
`sexticEval` retain their original definitions and public names. This file
separates those definitions from the incidence calculations that later use
them. Extraction provenance is recorded in continuation-evidence.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceMonomials

open MvPolynomial

abbrev RawIndex (d xBound wBound : ℕ) :=
  (Fin xBound × Fin wBound) × (Fin (d + 1) × Fin (d + 1))

def Allowed (d xBound wBound : ℕ) (q : RawIndex d xBound wBound) : Prop :=
  q.1.1.val + q.2.1.val + q.2.2.val + 2 * q.1.2.val ≤ d ∧
    (2 * q.1.1.val + 2 * q.2.1.val + q.2.2.val) % 3 = 0

instance (d xBound wBound : ℕ) (q : RawIndex d xBound wBound) :
    Decidable (Allowed d xBound wBound q) := inferInstanceAs (Decidable (_ ∧ _))

abbrev Index (d xBound wBound : ℕ) :=
  {q : RawIndex d xBound wBound // Allowed d xBound wBound q}
abbrev StandardIndex (d : ℕ) := Index d 3 3

end CycleQ2IncidenceMonomials

namespace CycleQ2IncidenceUniversalChart
open CycleQ2IncidenceNormalForm CycleQ2IncidenceMonomials

abbrev MatrixParameter := (Fin 3 × Fin 3) × StandardIndex 14
abbrev ParameterIndex := FullInvariantIndex 3 ⊕ (FullInvariantIndex 6 ⊕ MatrixParameter)

end CycleQ2IncidenceUniversalChart

namespace CycleQ2IncidenceGenericPointSemantics
open CycleQ2IncidenceNormalForm CycleQ2IncidenceUniversalChart
variable {S : Type*} [CommRing S]

def pointSextic (y : ParameterIndex → S) : FullInvariantIndex 6 → S :=
  fun j => y (Sum.inr (Sum.inl j))

end CycleQ2IncidenceGenericPointSemantics

namespace CycleQ2IncidenceTimeCurve
open MvPolynomial CycleQ2IncidenceNormalForm

abbrev SexticRing := MvPolynomial (FullInvariantIndex 6) ℂ

end CycleQ2IncidenceTimeCurve

namespace CycleQ2GeometricHodgeThreefoldIncidence
open MvPolynomial CycleQ2IncidenceUniversalChart CycleQ2IncidenceGenericPointSemantics
open CycleQ2GenericSexticGradient (CoeffRing)
variable {R : Type} [CommRing R] [Algebra ℂ R] (y : ParameterIndex → R)

def sexticEval : CoeffRing →+* R := (aeval (pointSextic y)).toRingHom

end CycleQ2GeometricHodgeThreefoldIncidence
end
