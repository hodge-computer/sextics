import HodgeComputer.Constructions.FermatCover.AmbientChart
import HodgeComputer.Constructions.FermatCover.DeckCharacter
import HodgeComputer.Constructions.FermatCover.FermatBase
import HodgeComputer.Constructions.DoubleOctic.PoleReduction

/-!
# Descent from an ambient Fermat quotient

For each sixth root, the quotient gives a primitive with one unwanted character.
Two choices cancel that character before trace, so the argument requires no
irreducibility of the cover. Pole reduction then supplies a legal certificate.

Based on the Fermat-cover construction by `fqlx` with OpenAI ChatGPT assistance
and the ternary deformation of `hodgepodgeconjecture` with OpenAI Codex assistance.
The ambient argument was prepared with OpenAI Codex assistance.
-/

noncomputable section

namespace FermatCover.Ambient
open MvPolynomial ResidueCalculus DoubleOctic.Legal

/-- A quotient equation pulling back to F and admitting the relative primitive. -/
def IntegratedQuotient (F : R) : Prop :=
  ∀ {L : Type} [Field L] [CharZero L] (p : Chart L) (φ : ℂ →+* L),
    (∀ i c, p.D i (φ c) = 0) →
    ∃ G : Poly p.constants, p.eval G = eval₂Hom φ p.x F ∧
      Exact G (C (1 / (2 * p.α^2)) * X 0^3 * X 3)

section Physical

variable (K L : Type) [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  [Field L] [CharZero L] [Algebra K L] [FiniteDimensional K L]

def image : R →+* L := (algebraMap K L).comp (algebraMap R K)
def z (i : Fin 6) := image K L (X i)
def ground := (image K L).comp (C : ℂ →+* R)
def D (i : Fin 6) : Derivation ℤ L L := extendFiniteDerivation (dz K i)

omit [CharZero L] in
theorem act (i : Fin 6) (q : R) : D K L i (image K L q) = image K L (pderiv i q) := by
  rw [D, image, RingHom.comp_apply, extendFiniteDerivation_apply, dz_map, RingHom.comp_apply]

theorem coords (i j : Fin 6) : D K L i (z K L j) = if j = i then 1 else 0 := by
  simp [z, act, pderiv_X, Pi.single_apply, apply_ite]

omit [CharZero L] in
theorem fixed (i : Fin 6) (c : ℂ) : D K L i (ground K L c) = 0 := by
  simp [ground, act]

theorem coord_ne (i : Fin 6) : z K L i ≠ 0 := by
  intro h
  have h1 := coords K L i i
  simp [h] at h1

theorem chart_exists (T : L) (ht : T^6 = z K L 3^6 + z K L 5^6) :
    ∃ p : Chart L, p.D = D K L ∧ p.x = z K L ∧ p.T = T := by
  have ht' : T^6 ≠ z K L 4^6 := by
    rw [ht]
    intro he
    have h := congrArg (D K L 3) he
    simp [Derivation.leibniz_pow, coords, coord_ne] at h
  have ht0 : T ≠ 0 := by
    intro he
    have h := congrArg (D K L 3) ht
    simp [he, Derivation.leibniz_pow, coords, coord_ne] at h
  have hδ : T^2 - z K L 4^2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact ht' (by change T ^ (2 * 3 : ℕ) = z K L 4 ^ (2 * 3 : ℕ); rw [pow_mul, h, pow_mul])
  exact ⟨⟨D K L, z K L, T, coords K L, ht, ht0, hδ, coord_ne K L 3⟩, rfl, rfl, rfl⟩

def target : R := X 0^3 * X 3^3

theorem upstairs {F : R} (hf : IntegratedQuotient F) (T : L)
    (ht : T^6 = z K L 3^6 + z K L 5^6) :
    ∃ w, fieldDivergence (D K L) w =
      (image K L target / image K L F^2) * (1 - z K L 4^4 / T^4) := by
  obtain ⟨p, hd, hx, hT⟩ := chart_exists K L T ht
  obtain ⟨G, hG, hV⟩ := hf p (ground K L) (by rw [hd]; exact fixed K L)
  have hmap : eval₂Hom (ground K L) p.x = image K L := by
    rw [hx]
    ext <;> simp [ground, z]
  obtain ⟨w, hw⟩ := p.pullback G _ hV
  rw [← mul_div_assoc, p.source, hG, hmap, hd, hx, hT] at hw
  refine ⟨w, ?_⟩
  rw [hw, target, map_mul, map_pow, map_pow]
  unfold z
  ring

/-- The two pulled-back solutions combine in a single extension before descent. -/
theorem descend {F : R} (hf : IntegratedQuotient F) (T : L)
    (ht : T^6 = z K L 3^6 + z K L 5^6) :
    ∃ w, fieldDivergence (dz K) w = algebraMap R K target / algebraMap R K F ^ 2 := by
  obtain ⟨ζ, hz, hz0, hz4, _⟩ := exists_nontrivial_sixth_root
  have h6 : ground K L ζ ^ 6 = 1 := by rw [← map_pow, hz, map_one]
  have h0 : ground K L ζ ≠ 0 := (map_ne_zero_iff _ (ground K L).injective).mpr hz0
  have h4 : ground K L ζ ^ 4 ≠ 1 := by
    rw [← map_pow, ← map_one (ground K L)]
    exact (ground K L).injective.ne hz4
  obtain ⟨w, hw⟩ := cancel (D K L) T (z K L 4) (image K L target / image K L F ^ 2)
    _ h6 h0 h4 (fun i => fixed K L i ζ)
    (fun s hs => upstairs K L hf s (hs.trans ht))
  obtain ⟨v, _, hv⟩ := AmbientCurve.descend (dz K) (D K L)
    (fun i => extendFiniteDerivation_apply (dz K i)) (fun _ : Empty => (0 : K))
    (algebraMap R K target / algebraMap R K F ^ 2) w (fun i => i.elim)
    (by rw [map_div₀, map_pow]; exact hw)
  exact ⟨v, hv⟩

theorem physical {F : R} (hf : IntegratedQuotient F) :
    ∃ w, fieldDivergence (dz K) w = algebraMap R K target / algebraMap R K F ^ 2 := by
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq
    (φ (algebraMap R K (X 3))^6 + φ (algebraMap R K (X 5))^6) (show 0 < 6 by decide)
  let E := IntermediateField.adjoin K {t}
  let T : E := ⟨t, IntermediateField.mem_adjoin_simple_self _ _⟩
  let : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral t)
  apply descend K E hf T
  exact Subtype.ext ht

end Physical

theorem certificate {F : R} (hF : F.IsHomogeneous 6) (hf : Prime F)
    (h : IntegratedQuotient F) : HodgeComputer.HasCertificate F 1 target := by
  obtain ⟨v, hv⟩ := physical (FractionRing R) h
  have hA : target.IsHomogeneous 6 :=
    (isHomogeneous_X_pow (0 : Fin 6) 3).mul (isHomogeneous_X_pow (3 : Fin 6) 3)
  exact DoubleOctic.PoleReduction.certificate hF hA hf v hv

end FermatCover.Ambient
