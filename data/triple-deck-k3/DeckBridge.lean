import HodgeComputer.Constructions.DoubleOctic.PoleReduction
import Proposal.DeckChart
import Proposal.DeckData
import Proposal.DeckSextic
import HodgeComputer.Constructions.DoubleOctic.Embedding
import HodgeComputer.Constructions.ResidueTransport.CoordinateIndependence

/-!
# Pullback to the original cubic decks

The chart gives an inclusion of the weighted rational function field
and pulls the pole-two density back to the specified numerator.
The pole reduction theorem then recovers legal homogeneous data.
Prepared with OpenAI Codex.
-/

namespace DeckBridge

open DeckChart DoubleOctic.Legal DoubleOctic.Pullback DoubleOctic.Embedding
  ResidueCalculus ResidueCoordinateIndependence MvPolynomial HodgeSubmission

noncomputable section

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

def z (j : I) := algebraMap R K (X j)
def ground := (algebraMap R K).comp (C : ℂ →+* R)

theorem ne (j : I) : z K j ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (X_ne_zero _)

theorem coords (i j : I) : dz K i (z K j) = if j = i then 1 else 0 := by
  simp [z, dz_map, pderiv_X, Pi.single_apply, apply_ite]

theorem constants (j : I) (c : ℂ) : dz K j (ground K c) = 0 := by
  simp [ground, dz_map]

variable [CharZero K]

theorem parameter_field :
    ∃ φ : DeckData.k →+* K, φ DeckData.h = parameter (z K) ∧
      ∀ i c, horizontal (z K) (dz K) i (φ c) = 0 := by
  let x : Unit → K := fun _ => parameter (z K)
  let D : Unit → Derivation ℤ K K := fun _ => (z K 2 ^ 2 / z K 4) • dz K 5
  have hC (i : Unit) (c : ℂ) : D i (ground K c) = 0 := by
    simp [D, _root_.smul_apply, constants]
  have hx (i j : Unit) : D i (x j) = if j = i then 1 else 0 := by
    have hp := ne K 2
    have hq := ne K 4
    simp [D, x, _root_.smul_apply, parameter, Derivation.leibniz_div, Derivation.leibniz,
      Derivation.leibniz_pow, coords]
    field_simp
  have inj := injective_of_coordinate_derivations (ground K) x D hC hx
  let φ : DeckData.k →+* K := IsFractionRing.lift inj
  have hφ (p : DeckData.Line) : φ (algebraMap _ DeckData.k p) = eval₂Hom (ground K) x p :=
    IsFractionRing.lift_algebraMap inj p
  refine ⟨φ, ?_, ?_⟩
  · rw [DeckData.h, hφ, eval₂Hom_X']
  · intro i c
    refine fixed hφ _ ?_ (fun _ => base _ _ (coords K) (ne K 2) (ne K 4) i) c
    intro a
    simp [apply_horizontal, act, constants]

theorem function_field :
    ∃ (φ : DeckData.k →+* K) (ψ : DeckData.B →+* K),
      φ DeckData.h = parameter (z K) ∧
      (∀ p, ψ (algebraMap DeckData.P DeckData.B p) = eval₂Hom φ (point (z K)) p) ∧
      ∀ i p, horizontal (z K) (dz K) i (ψ p) = ψ (DeckData.dx i p) := by
  obtain ⟨φ, he, hc⟩ := parameter_field K
  have hx := DeckChart.unit (z K) (dz K) (coords K) (ne K 2) (ne K 4)
  have inj := injective_of_coordinate_derivations φ (point (z K)) (horizontal (z K) (dz K)) hc hx
  let ψ : DeckData.B →+* K := IsFractionRing.lift inj
  have hψ (p : DeckData.P) : ψ (algebraMap _ DeckData.B p) = eval₂Hom φ (point (z K)) p :=
    IsFractionRing.lift_algebraMap inj p
  exact ⟨φ, ψ, he, hψ, fun i => partial_rule hψ _ (hc i) i (hx i)⟩

omit [CharZero K] [IsFractionRing R K] in
theorem numerator (φ : DeckData.k →+* K) :
    eval₂Hom φ (point (z K)) DeckData.A = density (z K) * algebraMap R K A := by
  simp [DeckData.A, point, density, A, z]
  ring

theorem polynomial (φ : DeckData.k →+* K) (he : φ DeckData.h = parameter (z K)) :
    eval₂Hom φ (point (z K)) DeckData.H = density (z K) * algebraMap R K F := by
  have h₇ : algebraMap R K (C (1 / 7 : ℂ)) = (1 : K) / 7 := by
    change ground K (1 / 7) = _
    rw [map_div₀, map_one, map_ofNat]
  have hp := ne K 2
  simp only [DeckData.H, map_pow, map_mul, map_add, eval₂Hom_C, eval₂Hom_X',
    he, map_div₀, map_ofNat, parameter, density, F, h₇]
  simp [point, z] at hp ⊢
  field_simp
  ring

theorem pullback (e : DeckData.Exact) :
    ∃ v : I → K, fieldDivergence (dz K) v =
      algebraMap R K A / (algebraMap R K F)^2 := by
  obtain ⟨w, hw⟩ := e
  obtain ⟨φ, ψ, he, hp, hx⟩ := function_field K
  let v := fun j => ∑ i, fields (z K) i j * ψ (w i)
  refine ⟨v, ?_⟩
  have hr := transport (z K) (dz K) (coords K) (ne K 2) (ne K 4) (fun i => ψ (w i))
  simp only [hx, ← map_sum, hw, map_div₀, map_pow, hp, polynomial K φ he, numerator K φ] at hr
  have hd : density (z K) ≠ 0 := pow_ne_zero 6 (ne K 4)
  rw [show fieldDivergence (dz K) v = _ from hr, mul_pow, mul_div_assoc', ← mul_assoc, ← sq]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hd)

theorem certificate (he : DeckData.Exact) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨v, hv⟩ := pullback (FractionRing R) he
  exact DoubleOctic.PoleReduction.certificate DeckInput.degree_F DeckInput.degree_A
    DeckInput.prime_F v hv

end
end DeckBridge
