import Proposal.PfHomotopy
import HodgeComputer.Constructions.DoubleOctic.Movement

/-!
# Descent through a coefficient functional

Adapt the localization argument of the eight-power proof to the five
Pfaffians. The base multiplicative set may consist just of powers of a
chosen spatial polynomial.
-/

set_option autoImplicit false

namespace PfaffianCurrent
open DoubleOctic.Transfer
noncomputable section

theorem descend {P A F : Type*} [CommRing P] [CommRing A] [CommRing F]
    (M : Submonoid P) [Algebra P A] [Algebra P F] [IsLocalization M F]
    (T : Type*) [CommRing T] [Algebra P T] [Algebra A T] [IsScalarTower P A T]
    [IsLocalization (Algebra.algebraMapSubmonoid A M) T] [Algebra ℚ T]
    (D : Fin 8 → Diff A) (d : Fin 6 → Diff P)
    (hD : ∀ i j, Function.Commute (D i) (D j))
    (hsp : ∀ (i : Fin 6) p, D i.castSucc.castSucc (algebraMap P A p) = algebraMap P A (d i p))
    (hv : ∀ p, D (Fin.last 6).castSucc (algebraMap P A p) = 0)
    (hu : ∀ p, D (Fin.last 7) (algebraMap P A p) = 0)
    (m : A →ₗ[P] P) (hm : ∀ (i : Fin 6) a, m (D i.castSucc.castSucc a) = d i (m a))
    (hk : ∀ a, m (D (Fin.last 6).castSucc a) = 0)
    (hj : ∀ a, m (D (Fin.last 7) a) = 0)
    (Y : Six A) (q r : A) (hY : skew Y = Y)
    (hden : ∃ (p : P) (_ : p ∈ M) (u : Fin 5 → A),
      ∑ k, u k * cof Y k = algebraMap P A p)
    (f : P) (hf : pf Y + q*r = algebraMap P A f) :
    let δ := fun i => DoubleOctic.LocalCalculus.extend M F (d i)
    ∃ w : Fin 6 → F, (∑ j, δ j (w j)) = algebraMap P F (m (theta D Y (padj Y) q r)) ∧
      ∑ j, δ j (algebraMap P F f) * w j = 0 := by
  intro δ
  let N := Algebra.algebraMapSubmonoid A M
  let E := fun j => DoubleOctic.LocalCalculus.extend N T (D j)
  let i := algebraMap A T
  let φ := transfer M T F m
  have hi (j : Fin 8) (x : A) : E j (i x) = i (D j x) :=
    DoubleOctic.LocalCalculus.extend_map N T _ _
  have e : pf (Y.map i) + i q * i r = i (algebraMap P A f) := by
    rw [← map_pf, ← map_mul, ← map_add, hf]
  obtain ⟨p, hp, u, h⟩ := hden
  let p' : N := ⟨algebraMap P A p, Algebra.mem_algebraMapSubmonoid_of_mem (⟨p, hp⟩ : M)⟩
  obtain ⟨t, ht⟩ := (IsLocalization.map_units T p').exists_right_inv
  have inv : ∑ k, t * i (u k) * cof (Y.map i) k = 1 := by
    simp only [mul_assoc, ← map_cof, ← map_mul, ← Finset.mul_sum, ← map_sum, h]
    rw [mul_comm]
    exact ht
  have hsk : skew (Y.map i) = Y.map i := by rw [← map_skew, hY]
  have ht₁ : E (Fin.last 6).castSucc (i (algebraMap P A f)) = 0 := by rw [hi, hv, map_zero]
  have ht₂ : E (Fin.last 7) (i (algebraMap P A f)) = 0 := by rw [hi, hu, map_zero]
  have hg (j : Fin 6) (a : T) :
      φ (E j.castSucc.castSucc (i (algebraMap P A f)) * a) = δ j (algebraMap P F f) * φ a := by
    rw [hi, hsp]
    exact (transfer_mul M m (d j f) a).trans
      (congrArg (· * φ a) (DoubleOctic.LocalCalculus.extend_map M F (d j) f).symm)
  obtain ⟨W, hd, ht'⟩ := contract_pf (Y.map i) (i q) (i r) hsk E
    (fun j k => commute N (D j) (D k) (hD j k)) (fun k => t * i (u k)) inv
  refine ⟨fun j => φ (W j.castSucc.castSucc), ?_, ?_⟩
  · have hJ : theta E (Y.map i) (padj (Y.map i)) (i q) (i r) =
        i (theta D Y (padj Y) q r) := by
      rw [map_theta Y (padj Y) q r D E i (fun j a => (hi j a).symm), map_padj]
    have hsp' (j : Fin 6) (a : T) : φ (E j.castSucc.castSucc a) = δ j (φ a) :=
      transfer_derivative M m _ _ (hsp j) (hm j) a
    have hk' (a : T) : φ (E (Fin.last 6).castSucc a) = 0 := transfer_vertical M m _ hv hk a
    have hj' (a : T) : φ (E (Fin.last 7) a) = 0 := transfer_vertical M m _ hu hj a
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hJ] at hd
    simpa only [map_add, map_sum, hk', hj', add_zero, hsp', φ, i, transfer_apply]
      using congrArg φ hd
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, e, ht₁, ht₂, zero_mul, zero_mul,
      add_zero, add_zero] at ht'
    simpa only [map_sum, hg, map_zero] using congrArg φ ht'

end
end PfaffianCurrent
