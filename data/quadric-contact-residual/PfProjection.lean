import Proposal.PfDescent
import HodgeComputer.Constructions.DoubleOctic.Projection

/-!
# The Pfaffian primitive in six spatial variables

Adapted from the directions and transfer in PowerEight and PowerCurrent.
-/

set_option autoImplicit false

namespace PfaffianCurrent

open MvPolynomial DoubleOctic.Directions DoubleOctic.Projection DoubleOctic.Homotopy
noncomputable section

universe u

abbrev Poly (K : Type*) [CommRing K] := MvPolynomial (Fin 6) K

section
variable {L : Type*} [CommRing L]

/-- Six spatial derivatives followed by two coefficient derivatives. -/
def eight (d e : Derivation ℤ L L) :
    Fin 8 → Derivation ℤ (MvPolynomial (Fin 6) L) (MvPolynomial (Fin 6) L) :=
  Fin.lastCases (vertical e) (Fin.lastCases (vertical d) (partialD L))

@[simp] theorem eight_spatial (d e : Derivation ℤ L L) (i : Fin 6) :
    eight d e i.castSucc.castSucc = partialD L i := by
  simp [eight]

@[simp] theorem eight_first (d e : Derivation ℤ L L) :
    eight d e (Fin.last 6).castSucc = vertical d := by
  rw [eight, Fin.lastCases_castSucc, Fin.lastCases_last]

@[simp] theorem eight_second (d e : Derivation ℤ L L) :
    eight d e (Fin.last 7) = vertical e :=
  Fin.lastCases_last

theorem eight_commute {d e : Derivation ℤ L L} (h : Function.Commute d e)
    (i j : Fin 8) : Function.Commute (eight d e i) (eight d e j) := by
  have hv : Function.Commute (vertical (σ := Fin 6) d) (vertical e) := by
    apply commute_of_generators
    · intro c
      simp only [vertical_C, h c]
    · simp
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact Function.Commute.refl _
  · rename_i j
    cases j using Fin.lastCases
    · simpa only [eight_second, eight_first] using hv.symm
    · simpa only [eight_second, eight_spatial] using vertical_commute e _
  · rename_i i
    cases i using Fin.lastCases
    · simpa only [eight_second, eight_first] using hv
    · simpa only [eight_second, eight_spatial] using (vertical_commute e _).symm
  rename_i i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact Function.Commute.refl _
  · simpa only [eight_first, eight_spatial] using vertical_commute d _
  · simpa only [eight_first, eight_spatial] using (vertical_commute d _).symm
  · simpa only [eight_spatial] using (partials_commute (L := L) _ _)

end

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {F : Type*} [Field F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

def spatial (K F : Type*) [Field K] [Field F]
    [Algebra (Poly K) F] [IsFractionRing (Poly K) F] (i : Fin 6) : Diff F :=
  DoubleOctic.LocalCalculus.extend (nonZeroDivisors (Poly K)) F (partialD K i)

/-- The projected form divided by the fourth power of the fixed sextic is a
spatial divergence. A single base polynomial in the row ideal suffices. -/
theorem primitive [CharZero L]
    (d e : Derivation K L L) (hde : Function.Commute d e)
    (m : L →ₗ[K] K) (hd : ∀ x, m (d x) = 0) (he : ∀ x, m (e x) = 0)
    (f : Poly K) (Y : Six (Poly L)) (q r : Poly L)
    (hs : skew Y = Y) (hy : pf Y + q*r = MvPolynomial.map (algebraMap K L) f)
    (hc : ∃ (p : Poly K) (_ : p ≠ 0) (u : Fin 5 → Poly L),
      ∑ j, u j * cof Y j = MvPolynomial.map (algebraMap K L) p) :
    ∃ w : Fin 6 → F, (∑ i, spatial K F i (w i)) =
      algebraMap (Poly K) F
        (project m (theta (eight (d.restrictScalars ℤ) (e.restrictScalars ℤ)) Y (padj Y) q r)) /
        (algebraMap (Poly K) F f)^4 := by
  let : Algebra (Poly K) (Poly L) := (MvPolynomial.map (algebraMap K L)).toAlgebra
  let M := nonZeroDivisors (Poly K)
  let T := Localization (Algebra.algebraMapSubmonoid (Poly L) M)
  let pr : Poly L →ₗ[Poly K] Poly K := {
    toFun := project m
    map_add' := map_add _
    map_smul' := fun p q => project_mul m p q }
  let D := eight (d.restrictScalars ℤ) (e.restrictScalars ℤ)
  have hsp (i : Fin 6) (p : Poly K) :
      D i.castSucc.castSucc (algebraMap (Poly K) (Poly L) p) =
        algebraMap (Poly K) (Poly L) (partialD K i p) :=
    (congrArg (fun δ : Derivation ℤ (Poly L) (Poly L) =>
      δ (algebraMap (Poly K) (Poly L) p)) (eight_spatial _ _ i)).trans pderiv_map
  have hv (p : Poly K) : D (Fin.last 6).castSucc (algebraMap (Poly K) (Poly L) p) = 0 := by
    simpa only [D, eight_first] using!
      vertical_map_zero (d.restrictScalars ℤ) (fun x => d.map_algebraMap x) p
  have hu (p : Poly K) : D (Fin.last 7) (algebraMap (Poly K) (Poly L) p) = 0 := by
    simpa only [D, eight_second] using!
      vertical_map_zero (e.restrictScalars ℤ) (fun x => e.map_algebraMap x) p
  have hp (i : Fin 6) (a : Poly L) :
      pr (D i.castSucc.castSucc a) = partialD K i (pr a) := by
    simpa only [D, eight_spatial] using! project_partial m i a
  have hk (a : Poly L) : pr (D (Fin.last 6).castSucc a) = 0 := by
    simpa only [D, eight_first] using! project_vertical (d.restrictScalars ℤ) m hd a
  have hj (a : Poly L) : pr (D (Fin.last 7) a) = 0 := by
    simpa only [D, eight_second] using! project_vertical (e.restrictScalars ℤ) m he a
  obtain ⟨p, hp₀, u, hu'⟩ := hc
  obtain ⟨w, hw, ht⟩ := descend (F := F) M T D (partialD K)
    (eight_commute (d := d.restrictScalars ℤ) (e := e.restrictScalars ℤ) hde)
    hsp hv hu pr hp hk hj Y q r hs
    ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp₀, u, hu'⟩ f hy
  refine ⟨fun i => w i / (algebraMap (Poly K) F f)^4, ?_⟩
  simpa only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, ht, zero_mul, sub_zero, hw,
    spatial, D, pr, M] using! divide_tangent (spatial K F) _ w ht 4

end
end PfaffianCurrent
