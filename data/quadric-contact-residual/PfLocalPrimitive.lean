import Proposal.PfLocalDegree
import Proposal.PfLocalSector

/-!
# A non-Jacobian relation in the paired-exchange sector

Apply the detected-primitive theorem with the coefficient row composed
with the sector projector, then project the rational primitive itself.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation
open MvPolynomial Power.Place
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra

variable {B K L : Type} [Field B] [Field K] [Field L] [Algebra B L] [Algebra K L]

/-- The numerators to which the degree-eighteen Jacobian frame applies. -/
def Relation (f g : Poly K) : Prop :=
  g ∉ gradient f ∧ g.IsWeightedHomogeneous Sector.weight (Sector.grade 18 1) ∧
    rename Sector.perm0 g = g ∧ rename Sector.perm1 g = g ∧ Exact f g

variable [CharZero L] [Algebra (MvPolynomial Parameters ℚ) L]
  [IsFractionRing (MvPolynomial Parameters ℚ) L]

variable [CharZero K] [Algebra (MvPolynomial (Fin 40) ℚ) K]
  [IsFractionRing (MvPolynomial (Fin 40) ℚ) K]

theorem detected_sector
    {y : Parameters → localAt Parameters L} (hy : Chart y)
    (hmap : ∀ p, algebraMap K L (algebraMap (MvPolynomial (Fin 40) ℚ) K p) =
      aeval (ground y) p)
    (c a b : L) (n : Fin 3 → Fin 2 → Poly B) (u : Fin 5 → Poly L)
    (hB : 3 ≤ Algebra.trdeg B L) (hgen : IntermediateField.adjoin B {c, a, b} = ⊤)
    (hc : c ≠ 0) (f : Poly K) (q r : Poly L)
    (hn : ∀ i j, (n i j).IsHomogeneous 2) (hu : ∀ i, (u i).IsHomogeneous 2)
    (hq : q.IsHomogeneous 2) (hr : r.IsHomogeneous 4)
    (hf : f.IsWeightedHomogeneous Sector.weight (Sector.grade 6 0))
    (hs : rename Sector.perm0 f = f) (ht : rename Sector.perm1 f = f)
    (heq : pf (block c a b n u) + q*r = MvPolynomial.map (algebraMap K L) f)
    (ρ : Poly K →ₗ[K] K) (hρ : ∀ p ∈ gradient f, ρ p = 0)
    (β : localAt Parameters L)
    (hβ : liftRow (ρ.comp Sector.project) (current y (block c a b n u) q r) = β.val)
    (hrec : Recurs (expansion hy β)) (h0 : π Parameters L β ≠ 0) :
    ∃ g : Poly K, ρ g = 1 ∧ Relation f g := by
  have hrow : ∀ p ∈ gradient f, (ρ.comp Sector.project) p = 0 :=
    fun _ hp => hρ _ (Sector.project_jacobian hp hf hs ht)
  obtain ⟨g, hg, _, hg', hw⟩ := detected_primitive (F := RatFunc K) hy hmap c a b n u
    hB hgen hc f q r heq (ρ.comp Sector.project) hrow β hβ hrec h0
  have hdeg : (current y (block c a b n u) q r).IsHomogeneous 18 :=
    degree_theta _ _ (degree_block c a b hn hu) hq hr
  refine ⟨Sector.project g, hg, ?_, Sector.project_grade (degree_of_support hdeg hg'),
    Sector.project_perm0 g, Sector.project_perm1 g, Sector.project_exact hw hf hs ht⟩
  exact fun hp => one_ne_zero (hg.symm.trans (hρ _ hp))

end
end PfaffianCurrent.Separation
