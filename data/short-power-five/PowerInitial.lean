import Proposal.PowerCentre
import Proposal.PowerSurface

/-!
# The determinant under specialization

Mapping the determinant amounts to specializing six polynomial derivatives
and two tangents. At the marked point the latter are dual-number evaluations
of the two auxiliary columns of the affine family.
-/

namespace Power.Contact
open MvPolynomial DoubleOctic.Directions DoubleOctic.Homotopy Power.Sample Power.Eight
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

def determinant (v : Params R) (d e : Derivation ℤ R R) : Ambient R :=
  (jac (eight d e) (presentation v)).det

theorem map_det (f : R →+* S) (v : Params R) (d e : Derivation ℤ R R) :
    MvPolynomial.map f (determinant v d e) =
    (jacobian (presentation (f ∘ v))
      (fun i => MvPolynomial.map f (vertical d (presentation v i)))
      (fun i => MvPolynomial.map f (vertical e (presentation v i)))).det := by
  rw [determinant, Power.Sample.jacobian_eq, RingHom.map_det]
  congr 1
  ext i j : 1
  cases j using Fin.lastCases
  · rfl
  · rename_i j
    cases j using Fin.lastCases
    · rfl
    · rename_i j
      change MvPolynomial.map f (Fin.lastCases _ (Fin.lastCases _ _) j.castSucc.castSucc) =
        Fin.lastCases _ (Fin.lastCases _ _) j.castSucc.castSucc
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc,
        Fin.lastCases_castSucc]
      rw [← map_presentation]
      exact pderiv_map.symm

theorem inter (f : R →+* S) (d : Derivation ℤ R R) (d' : Derivation ℤ S S)
    (hd : ∀ x : R, f (d x) = d' (f x)) (p : Ambient R) :
    MvPolynomial.map f (vertical d p) = vertical d' (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [hd]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [Derivation.leibniz, hp]

theorem transport (f : R →+* S) (v : Params R) (d e : Derivation ℤ R R)
    (d' e' : Derivation ℤ S S) (hd : ∀ x : R, f (d x) = d' (f x))
    (he : ∀ x : R, f (e x) = e' (f x)) :
    MvPolynomial.map f (determinant v d e) = determinant (f ∘ v) d' e' := by
  rw [map_det, determinant, Power.Sample.jacobian_eq]
  simp only [inter f d d' hd, inter f e e' he, map_presentation]

open DoubleOctic.LocalCalculus TrivSqZeroExt in
theorem mapped_jet (f : R →+* ZMod 7) (v : Params R) (d : Derivation ℤ R R)
    (c : Params ℤ) (hv : ∀ i, f (v i) = (center i : ZMod 7))
    (hd : ∀ i, f (d (v i)) = (c i : ZMod 7)) (i : Fin 8) :
    MvPolynomial.map f (vertical d (presentation v i)) = jet c i := by
  let g : Ambient R →+* D := tangent (MvPolynomial.map f) (vertical d)
  have hg : g ∘ C ∘ v = directionValue c := by
    funext a
    apply TrivSqZeroExt.ext
    · change MvPolynomial.map f (C (v a)) = (center a : P (ZMod 7))
      rw [map_C, hv, map_intCast]
    · change MvPolynomial.map f (vertical d (C (v a))) = (c a : P (ZMod 7))
      rw [vertical_C, map_C, hd, map_intCast]
  have hx (j : Fin 6) : g (X j) = inl (X j) := by
    apply TrivSqZeroExt.ext
    · exact map_X _ _
    · change MvPolynomial.map f (vertical d (X j)) = 0
      rw [vertical_X, map_zero]
  change (g (presentation v i)).snd = _
  rw [presentation, map_entries, hg]
  simp only [hx, jet]

namespace Directions
open Power.Place

variable (w : Directions) (L : Type) [Field L] [CharZero L]
    [Algebra (MvPolynomial Axis ℚ) L] [IsFractionRing (MvPolynomial Axis ℚ) L]

def verticalD (i : Fin 2) := (w.chart L).deriv (.inr i)

def initial := determinant (w.sectionAt L) (w.verticalD L 0) (w.verticalD L 1)

theorem initial_eq :
    MvPolynomial.map (π Axis L) (w.initial L) = (jacobian Y V W).det := by
  have he : π Axis L ∘ w.sectionAt L = value := funext (w.at_zero L)
  have ht (a : Fin 47) : π Axis L (w.verticalD L 0 (w.sectionAt L a)) = (tvec a : ZMod 7) :=
    (w.deriv_section L (.inr 0) a).trans (by rw [w.first])
  have hk (a : Fin 47) : π Axis L (w.verticalD L 1 (w.sectionAt L a)) = (kvec a : ZMod 7) :=
    (w.deriv_section L (.inr 1) a).trans (by rw [w.second])
  rw [initial, map_det, he, presentation_value]
  simp only [mapped_jet _ _ _ tvec (w.at_zero L) ht, mapped_jet _ _ _ kvec (w.at_zero L) hk,
    jet_t, jet_k]

end Directions
end
end Power.Contact
