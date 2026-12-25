import Proposal.CyclicDomain
import Proposal.JetLift
import Proposal.JetField
import Proposal.JetDescent

/-! Apply the weighted direction construction and descend to the given sextic.
Prepared with OpenAI Codex assistance. -/

noncomputable section
namespace CyclicTriple
open MvPolynomial ResidueCalculus

def coupling : ℂ := 5/7
def physicalSource : HodgeComputer.Sextic.Poly := X 2*X 5^2*X 0^3

theorem physical_homogeneous (k : ℂ) : (hypersurface k 6 3).IsHomogeneous 6 := by
  have hx (i : Fin 6) := MvPolynomial.isHomogeneous_X ℂ i
  have hp (i : Fin 6) (a : ℕ) := MvPolynomial.isHomogeneous_X_pow (R := ℂ) i a
  have h1 := (((hp 2 3).mul (hx 3)).mul (hx 0)).mul (hx 1)
  have h2 := (hp 2 3).mul (hp 5 3)
  have h3 := (((hp 2 2).mul (hx 0)).mul (hx 1)).mul (hp 4 2)
  have h4 := (((hx 2).mul (hx 3)).mul (hp 1 3)).mul (hx 4)
  have h5 := (((hx 2).mul (hp 5 3)).mul (hx 1)).mul (hx 4)
  have h6 := (((hx 3).mul (hp 5 3)).mul (hx 0)).mul (hx 1)
  exact ((((((hp 0 6).add (hp 1 6)).add (hp 2 6)).add (hp 3 6)).add
    (hp 4 6)).add (hp 5 6)).add ((((((h1.add h2).add h3).add h4).add h5).add h6).C_mul k)

theorem source_homogeneous : physicalSource.IsHomogeneous 6 :=
  (((isHomogeneous_X ℂ (2 : Fin 6)).mul (isHomogeneous_X_pow (5 : Fin 6) 2)).mul
    (isHomogeneous_X_pow (0 : Fin 6) 3))

namespace Directions

theorem rational_primitive :
    ∃ v : I → K,
      (algebraMap Base K (MvPolynomial.map C (hypersurface CyclicTriple.coupling 6 3)))^2 *
        fieldDivergence partials v = algebraMap Base K (MvPolynomial.map C physicalSource) := by
  apply lifted
  intro L _ _ _ _ _ u f x h hj
  let D := fun i => extendFiniteDerivation (L := L) (partials i)
  have diff (i : I) (p : Base) : D i (f p) = f (pderiv i p) := by
    unfold D f
    rw [RingHom.comp_apply, extendFiniteDerivation_apply, partials_map, RingHom.comp_apply]
  have hx (i j : I) : D i (x j) = if j = i then 1 else 0 := by
    simp [x, diff, pderiv_X, Pi.single_apply]
  have hk (i : I) : D i (f coupling) = 0 := by simp [coupling, diff]
  have hp (i j : I) : D i ((path (f coupling) x u).coeff (j.val+1)) = 0 := by
    rw [eq_neg_of_add_eq_zero_left (h j), map_neg, diff]
    simp [param, apply_ite (pderiv i)]
  have h1 : (path (f coupling) x u).coeff 1 = 0 := by simpa [param] using h 0
  have hinj : Function.Injective f :=
    (algebraMap K L).injective.comp (IsFractionRing.injective Base K)
  have h0 : x 0 ≠ 0 := (map_ne_zero_iff f hinj).mpr (X_ne_zero 0)
  obtain ⟨w, hw⟩ := primitive D _ x u hx hk hp h1 hj h0
  apply descend _ _ w
  change f (MvPolynomial.map C (hypersurface _ _ _)) ^ 2 * fieldDivergence D w =
    f (MvPolynomial.map C physicalSource)
  have hf : f (MvPolynomial.map C (hypersurface CyclicTriple.coupling 6 3)) =
      form (f coupling) x (x 2) 1 (x 5^3) 0 := by
    simp only [form, hypersurface, x, CyclicTriple.coupling, coupling, map_add,
      map_mul, map_pow, map_C, map_X]
    ring
  rw [hf, hw]
  simp only [physicalSource, x, map_mul, map_pow, map_X]

end Directions

theorem physical_certificate :
    HodgeComputer.HasCertificate (hypersurface coupling 6 3) 1 physicalSource := by
  obtain ⟨v, hv⟩ := Directions.rational_primitive
  have hp := (physical_irreducible coupling).prime
  obtain ⟨w, hw⟩ := Directions.specialize _ _ hp.ne_zero v hv
  exact DoubleOctic.PoleReduction.certificate (physical_homogeneous coupling)
    source_homogeneous hp w hw

end CyclicTriple
