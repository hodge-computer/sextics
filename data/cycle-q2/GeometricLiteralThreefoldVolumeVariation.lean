import Proposal.GeometricLiteralThreefoldLiftDifference
import Proposal.GeometricLocalizedDerivations
import Proposal.FormalNormalChartResidue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Infinitesimal coordinate coefficients of the canonical lift on the full fixed chart.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralThreefoldVolumeVariation

open MvPolynomial CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralThreefoldKodairaSpencer CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldLiftDifference

abbrev canonicalPoint (i : Fin 4) := canonical i (AlgHom.id ℂ (T i))

/-- Polynomial representatives of all four velocities of the fixed canonical lift. -/
def Represents (i : Fin 4) (V : Index → P) : Prop :=
  ∀ j, q i (V j) = ((canonicalPoint i).x j).snd

theorem exists_representatives (i : Fin 4) : ∃ V, Represents i V := by
  classical
  choose V h using fun j : Index => Ideal.Quotient.mk_surjective (((canonicalPoint i).x j).snd)
  exact ⟨V, h⟩

def action (V : Index → P) (p : P) : P := ∑ j, V j * pderiv j p

def divergence (V : Index → P) : P := ∑ j, pderiv j (V j)

private theorem action_sum (V : Index → P) (p : P) :
    (∑ j, V j • pderiv j : Derivation ℂ P P) p = action V p := by
  simpa only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply,
    smul_eq_mul, action] using
      congrFun (map_sum Derivation.coeFnAddMonoidHom (fun j => V j • pderiv j) Finset.univ) p

private theorem action_X (V : Index → P) (j : Index) : action V (X j) = V j := by
  classical
  simp [action, pderiv_X, Pi.single_apply, apply_ite]

private theorem canonical_eval_fst (i : Fin 4) (p : P) :
    (aeval (canonicalPoint i).x p).fst = q i p :=
  eval_fst _ _ (canonical_liesOver i (AlgHom.id ℂ (T i))) p

/-- The actual infinitesimal value of every polynomial is its derivative along
any polynomial representative of the four canonical velocities. -/
theorem canonical_eval_snd {i : Fin 4} {V : Index → P} (hV : Represents i V) (p : P) :
    (aeval (canonicalPoint i).x p).snd = q i (action V p) := by
  let D : Derivation ℂ P (T i) := jetDerivation (aeval (canonicalPoint i).x)
    (fun p => canonical_eval_fst i p)
  let E : Derivation ℂ P (T i) := (Algebra.ofId P (T i)).toLinearMap.compDer
    (∑ j, V j • pderiv j)
  have eq : D = E := by
    apply MvPolynomial.derivation_ext
    intro j
    change (aeval (canonicalPoint i).x (X j)).snd = q i ((∑ j, V j • pderiv j : Derivation ℂ P P) (X j))
    rw [aeval_X, action_sum, action_X, hV j]
  change D p = _
  rw [eq]
  change q i ((∑ j, V j • pderiv j : Derivation ℂ P P) p) = _
  rw [action_sum]

/-- The multiplier records the change in the chosen defining equation. -/
def IsMultiplier (i : Fin 4) (V : Index → P) (H : P) : Prop :=
  action V (seedF i) - test i = seedF i * H

theorem exists_multiplier {i : Fin 4} {V : Index → P} (hV : Represents i V) :
    ∃ H, IsMultiplier i V H := by
  have he := congrArg TrivSqZeroExt.snd (canonicalPoint i).equation
  change (aeval (canonicalPoint i).x (seedF i)).snd =
    0 * (aeval (canonicalPoint i).x (test i)).snd + 1 * (aeval (canonicalPoint i).x (test i)).fst at he
  rw [canonical_eval_snd hV, canonical_eval_fst, zero_mul, one_mul, zero_add] at he
  have hz : q i (action V (seedF i) - test i) = 0 := by rw [map_sub, he, sub_self]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

/-- The coefficient after dividing the ambient volume by the defining equation. -/
def residueCoefficient (i : Fin 4) (V : Index → P) (H : P) : T i :=
  q i (divergence V - H)

private theorem mixed_partials (j l : Index) (p : P) :
    pderiv j (pderiv l p) = pderiv l (pderiv j p) := by
  classical
  by_cases h : j = l
  · subst l; rfl
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply,
    if_neg h, if_neg (Ne.symm h), add_zero]
  rw [show m + Finsupp.single j 1 + Finsupp.single l 1 =
    m + Finsupp.single l 1 + Finsupp.single j 1 by abel]
  ring

private theorem pderiv_action (j : Index) (V : Index → P) (p : P) :
    pderiv j (action V p) = action V (pderiv j p) + ∑ l, pderiv j (V l) * pderiv l p := by
  simp only [action, map_sum, pderiv_mul, Finset.sum_add_distrib]
  have hc : (∑ l, V l * pderiv j (pderiv l p)) = ∑ l, V l * pderiv l (pderiv j p) :=
    Finset.sum_congr rfl fun l _ => congrArg (V l * ·) (mixed_partials j l p)
  rw [hc, add_comm]

private theorem equation_zero (i : Fin 4) : q i (seedF i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- The actual jet of a partial derivative of the deformed equation `F − ε B`. -/
def gradientJet (i : Fin 4) (j : Index) : Jet (T i) :=
  aeval (canonicalPoint i).x (pderiv j (seedF i)) -
    (TrivSqZeroExt.inr 1 : Jet (T i)) * aeval (canonicalPoint i).x (pderiv j (test i))

theorem gradientJet_snd {i : Fin 4} {V : Index → P} (hV : Represents i V) (j : Index) :
    (gradientJet i j).snd = q i (action V (pderiv j (seedF i)) - pderiv j (test i)) := by
  change (aeval (canonicalPoint i).x (pderiv j (seedF i))).snd -
    (0 * (aeval (canonicalPoint i).x (pderiv j (test i))).snd +
     1 * (aeval (canonicalPoint i).x (pderiv j (test i))).fst) = _
  rw [canonical_eval_snd hV, canonical_eval_fst, zero_mul, one_mul, zero_add, map_sub]

/-- First-order cofactor formula on the full chart. On the left the
deformed gradient multiplies the residue coefficient to first order.
The right side is the sum of the four coordinate-minor variations. -/
theorem cofactor_variation {i : Fin 4} {V : Index → P} {H : P}
    (hV : Represents i V) (hH : IsMultiplier i V H) (j : Index) :
    q i (pderiv j (seedF i)) * residueCoefficient i V H + (gradientJet i j).snd =
      q i (∑ l, (pderiv j (seedF i) * pderiv l (V l) -
        pderiv j (V l) * pderiv l (seedF i))) := by
  have hd := congrArg (fun p : P => q i (pderiv j p)) hH
  change q i (pderiv j (action V (seedF i) - test i)) =
    q i (pderiv j (seedF i * H)) at hd
  rw [map_sub, pderiv_action, pderiv_mul, map_sub, map_add, map_add, map_mul, map_mul,
    equation_zero, zero_mul, add_zero] at hd
  rw [gradientJet_snd hV, residueCoefficient, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← divergence, map_sub, map_sub, map_sub, map_mul]
  linear_combination hd

/-- Multiplication by the normalized residue jet recovers the entire first-order
coordinate cofactor, including its ordinary gradient as constant term. -/
theorem gradientJet_mul_residueJet {i : Fin 4} {V : Index → P} {H : P}
    (hV : Represents i V) (hH : IsMultiplier i V H) (j : Index) :
    gradientJet i j * (1 + TrivSqZeroExt.inr (residueCoefficient i V H) : Jet (T i)) =
      (TrivSqZeroExt.inl (q i (pderiv j (seedF i))) +
       TrivSqZeroExt.inr (q i (∑ l, (pderiv j (seedF i) * pderiv l (V l) -
        pderiv j (V l) * pderiv l (seedF i)))) : Jet (T i)) := by
  have hf : (gradientJet i j).fst = q i (pderiv j (seedF i)) := by
    change (aeval (canonicalPoint i).x (pderiv j (seedF i))).fst -
      0 * (aeval (canonicalPoint i).x (pderiv j (test i))).fst = _
    rw [canonical_eval_fst, zero_mul, sub_zero]
  apply TrivSqZeroExt.ext
  · simp [TrivSqZeroExt.fst_mul, hf]
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inl, add_zero, zero_add,
      hf, mul_one]
    exact cofactor_variation hV hH j

private theorem equation_ne_zero (i : Fin 4) : seedF i ≠ 0 := by
  intro hf
  let : Nontrivial (T i) := Ideal.Quotient.nontrivial_iff.mpr (by
    simp [fixedIdeal, hf])
  have hn (j : Index) : CycleQ2LiteralAmbientChartJacobian.derivative i j = 0 := by
    change q i (pderiv j (seedF i)) = 0
    rw [hf, map_zero, map_zero]
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    ((Ideal.eq_top_iff_one _).mp (CycleQ2LiteralAmbientChartJacobian.derivatives_span_top i))
  simp [hn] at hc

/-- The corrected coefficient depends only on the canonical velocities and
is unchanged by any polynomial lifts or defining-equation multipliers. -/
theorem residueCoefficient_independent {i : Fin 4} {V W : Index → P} {H J : P}
    (hV : Represents i V) (hW : Represents i W) (hH : IsMultiplier i V H)
    (hJ : IsMultiplier i W J) : residueCoefficient i V H = residueCoefficient i W J := by
  have hz (l : Index) : ∃ z : P, W l = V l + seedF i * z := by
    have hq : q i (W l - V l) = 0 := by rw [map_sub, hW l, hV l, sub_self]
    obtain ⟨z, h⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    exact ⟨z, by linear_combination h⟩
  choose z hz using hz
  let Z := ∑ l, z l * pderiv l (seedF i)
  have ha : action W (seedF i) = action V (seedF i) + seedF i * Z := by
    change (∑ l, W l * _) = (∑ l, V l * _) + seedF i * ∑ l, z l * _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hz]; ring
  have hh : J = H + Z := by
    apply mul_left_cancel₀ (equation_ne_zero i)
    unfold IsMultiplier at hH hJ
    linear_combination -hJ + hH + ha
  have hdiv : divergence W = divergence V + Z + seedF i * divergence z := by
    unfold divergence Z
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hz, map_add, pderiv_mul]; ring
  simp only [residueCoefficient, hdiv, hh, map_add, map_sub, map_mul, equation_zero,
    zero_mul, add_zero]
  ring

/-- The canonical chart coefficient with no choice of ambient representatives in its statement. -/
theorem existsUnique_residueCoefficient (i : Fin 4) :
    ∃! c : T i, ∀ (V : Index → P) (H : P), Represents i V → IsMultiplier i V H →
      residueCoefficient i V H = c := by
  obtain ⟨V, hV⟩ := exists_representatives i
  obtain ⟨H, hH⟩ := exists_multiplier hV
  exact ⟨residueCoefficient i V H, fun _ _ hW hJ => residueCoefficient_independent hW hV hJ hH,
    fun c hc => (hc V H hV hH).symm⟩

namespace PrincipalVariation
open MvPolynomial CycleQ2GeometricLocalizedDerivations
abbrev I := Option (Fin 3)
abbrev Pol (R : Type) [CommRing R] := MvPolynomial I R
variable {R : Type} [CommRing R] (h : Pol R)

def divergence (N : I → Pol R) : Localization.Away h :=
  ∑ a, localizedBaseDerivation (Submonoid.powers h) (Localization.Away h) (pderiv a)
    (algebraMap _ (Localization.Away h) (N a) * IsLocalization.Away.invSelf h)

variable {C : Type} [CommRing C] (σ : R →+* C) (f : Pol C)
abbrev Q := Pol C ⧸ Ideal.span ({f} : Set (Pol C))
abbrev mk := Ideal.Quotient.mk (Ideal.span ({f} : Set (Pol C)))
abbrev seed := (mk f).comp (MvPolynomial.map σ)

variable (hh : seed σ f h = 1)
def specialize : Localization.Away h →+* Q f :=
  IsLocalization.Away.lift h (show IsUnit (seed σ f h) by rw [hh]; exact isUnit_one)

private theorem inverse_seed :
    specialize h σ f hh (IsLocalization.Away.invSelf h) = 1 := by
  have ht := congrArg (specialize h σ f hh) (IsLocalization.Away.mul_invSelf (S := Localization.Away h) h)
  rw [map_mul, map_one] at ht
  change specialize h σ f hh (algebraMap _ (Localization.Away h) h) * _ = 1 at ht
  have he : specialize h σ f hh (algebraMap _ (Localization.Away h) h) = seed σ f h :=
    IsLocalization.Away.lift_eq _ _ _
  rwa [he, hh, one_mul] at ht

private theorem divergence_seed (N : I → Pol R) :
    specialize h σ f hh (divergence h N) =
      mk f (∑ a, pderiv a (map σ (N a))) -
      mk f (∑ a, map σ (N a) * pderiv a (map σ h)) := by
  unfold divergence
  rw [map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  let d := localizedBaseDerivation (Submonoid.powers h) (Localization.Away h) (pderiv a)
  have ht : IsLocalization.Away.invSelf (S := Localization.Away h) h *
      algebraMap _ (Localization.Away h) h = 1 :=
    (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf h)
  have hi := d.leibniz_of_mul_eq_one ht
  have he (p : Pol R) : specialize h σ f hh (algebraMap _ (Localization.Away h) p) = mk f (map σ p) :=
    IsLocalization.Away.lift_eq _ _ _
  change specialize h σ f hh (d (_ * _)) = _
  rw [d.leibniz, hi]
  simp only [d, localizedBaseDerivation_algebraMap, smul_eq_mul, map_add, map_mul, map_neg, map_pow,
    he, inverse_seed h σ f hh, ← pderiv_map, one_pow, one_mul]
  ring

/-- The divergence of the localized vector specializes to the corrected
hypersurface coefficient. The multiplier records the transverse derivative
of the denominator, whose value on the marked hypersurface is one. -/
theorem exists_seed_multiplier (N : I → Pol R) (B : Pol C)
    (hN : ∑ a, map σ (N a) * pderiv a f = B * map σ h) :
    ∃ H : Pol C, (∑ a, map σ (N a) * pderiv a f) - B = f * H ∧
      specialize h σ f hh (divergence h N) =
        mk f ((∑ a, pderiv a (map σ (N a))) - H) := by
  have hzero : mk f (map σ h - 1) = 0 := by
    rw [map_sub, map_one]
    exact sub_eq_zero.mpr hh
  obtain ⟨l,hl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  have he : map σ h = 1 + f * l := by linear_combination hl
  refine ⟨B * l, ?_, ?_⟩
  · rw [hN, he]
    ring
  · rw [divergence_seed, map_sub]
    apply congrArg (mk f (∑ a, pderiv a (map σ (N a))) - ·)
    have hf : mk f f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    calc
      mk f (∑ a, map σ (N a) * pderiv a (map σ h)) =
          mk f (∑ a, map σ (N a) * pderiv a f) * mk f l := by
        rw [map_sum, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [he, map_add, Derivation.map_one_eq_zero, zero_add, pderiv_mul]
        simp only [map_mul, map_add, hf, zero_mul, add_zero]
        ring
      _ = mk f (B * l) := by
        rw [hN, map_mul, show mk f (map σ h) = 1 from hh, mul_one, map_mul]

section Relative
open CycleQ2LiteralThreefoldChartLift

variable {A : Type} [CommRing A] [Algebra ℂ A] (σ : A →ₐ[ℂ] ℂ)
  (F : Pol A) (f B : Pol ℂ) (c : I → RelativeLift.T f)
  (hf : map σ.toRingHom F = f)
  (hc : ∑ a, c a * RelativeLift.q f (pderiv a f) = 1)

/-- The localized test velocity recovers a polynomial representative and
multiplier for the marked residue variation. -/
theorem localized_velocity_seed :
    let h := RelativeLift.denominator F f c
    let N := RelativeLift.numerator (R := A) f B c
    let W := fun a => map σ.toRingHom (N a)
    let φ := RelativeLift.evalLoc σ F f c hf hc
    (∀ a, mk f (W a) = φ (RelativeLift.liftD F f B c (X a))) ∧
      ∃ H : Pol ℂ, (∑ a, W a * pderiv a f) - B = f * H ∧
        φ (divergence h N) = mk f ((∑ a, pderiv a (W a)) - H) := by
  dsimp only
  let h := RelativeLift.denominator F f c
  let N := RelativeLift.numerator (R := A) f B c
  have hh : seed σ.toRingHom f h = 1 := RelativeLift.denominator_seed σ F f c hf hc
  constructor
  · intro a
    rw [RelativeLift.liftD_coordinate, map_mul]
    change _ = specialize h σ.toRingHom f hh (algebraMap _ (Localization.Away h) (N a)) *
      specialize h σ.toRingHom f hh (IsLocalization.Away.invSelf h)
    rw [inverse_seed, mul_one]
    exact (IsLocalization.Away.lift_eq (S := Localization.Away h) (g := seed σ.toRingHom f) h
      (show IsUnit (seed σ.toRingHom f h) by rw [hh]; exact isUnit_one) (N a)).symm
  · have hp := congrArg (MvPolynomial.map σ.toRingHom) (RelativeLift.numerator_pairing F f B c)
    have hb : σ.toRingHom.comp (algebraMap ℂ A) = RingHom.id ℂ := RingHom.ext fun x => σ.commutes x
    simp only [map_sum, map_mul, ← pderiv_map, hf, map_map, hb, map_id] at hp
    exact exists_seed_multiplier h σ.toRingHom f hh N B hp

end Relative

end PrincipalVariation

namespace Cofactor
open MvPolynomial CycleQ2GeometricLocalizedDerivations PrincipalVariation
variable {R : Type} [CommRing R] (h : Pol R)
abbrev L := Localization.Away h
abbrev ι := algebraMap (Pol R) (L h)
abbrev chartPartial (a : I) := localizedBaseDerivation (Submonoid.powers h) (L h) (pderiv a)

private theorem chain (d : Derivation R (Pol R) (L h)) (p : Pol R) :
    d p = ∑ a, d (X a) * ι h (pderiv a p) := by
  simpa only [AlgHom.id_apply, Algebra.smul_def, mul_comm] using
    CycleQ2PolynomialChainRule.apply (AlgHom.id R (Pol R)) d p

/-- First-order variation of every signed coordinate minor. Differentiating
the identity d(F)=B in the ambient localization supplies the correction to
the varying gradient. -/
theorem gradient_variation (d : Derivation R (Pol R) (L h)) (F B : Pol R)
    (hF : d F = ι h B) (j : I) :
    ι h (pderiv j F) * (∑ a, chartPartial h a (d (X a))) +
        (d (pderiv j F) - ι h (pderiv j B)) =
      ∑ a, (ι h (pderiv j F) * chartPartial h a (d (X a)) -
        chartPartial h j (d (X a)) * ι h (pderiv a F)) := by
  have he := congrArg (chartPartial h j) ((chain h d F).symm.trans hF)
  have hmap (p : Pol R) : chartPartial h j (ι h p) = ι h (pderiv j p) :=
    localizedBaseDerivation_algebraMap _ _ _ _
  rw [map_sum, hmap] at he
  simp only [Derivation.leibniz, smul_eq_mul, hmap, Finset.sum_add_distrib] at he
  have hmix : (∑ a, d (X a) * ι h (pderiv j (pderiv a F))) = d (pderiv j F) := by
    rw [chain h d (pderiv j F)]
    exact Finset.sum_congr rfl fun a _ => congrArg (fun z => d (X a) * ι h z) (pderiv_comm j a F)
  rw [hmix] at he
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcomm : (∑ a, ι h (pderiv a F) * chartPartial h j (d (X a))) =
      ∑ a, chartPartial h j (d (X a)) * ι h (pderiv a F) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm] at he
  linear_combination he

section Relative
open CycleQ2LiteralThreefoldChartLift RelativeLift RelativeTaylor
variable {A : Type} [CommRing A] [Algebra ℂ A] (F : Pol A) (f B : Pol ℂ) (c : I → T f)
local notation "h₀" => RelativeLift.denominator F f c
local notation "ψ" => quotientMap F f c
local notation "D" => liftD F f B c
local notation "τ" => chartTaylor F f B c

/-- The first jet of a partial of the varying equation F − ε B. -/
def gradientJet (j : I) : TrivSqZeroExt (ClosedChart F f c) (ClosedChart F f c) :=
  τ (pderiv j F) - TrivSqZeroExt.inr 1 * τ (pderiv j (MvPolynomial.map (algebraMap ℂ A) B))

/-- The normalized residue jet has the required first-order cofactors on
the varying hypersurface, before passing to the marked fiber. -/
theorem gradientJet_cofactor (j : I) :
    gradientJet F f B c j *
      (1 + TrivSqZeroExt.inr (ψ (PrincipalVariation.divergence h₀ (numerator (R := A) f B c)))) =
    TrivSqZeroExt.inl (ψ (ι h₀ (pderiv j F))) +
      TrivSqZeroExt.inr (ψ (∑ a, (ι h₀ (pderiv j F) * chartPartial h₀ a (D (X a)) -
        chartPartial h₀ j (D (X a)) * ι h₀ (pderiv a F)))) := by
  have hd : (∑ a, chartPartial h₀ a (D (X a))) = PrincipalVariation.divergence h₀ (numerator (R := A) f B c) :=
    Finset.sum_congr rfl fun a _ => congrArg (chartPartial h₀ a) (liftD_coordinate F f B c a)
  have hc := gradient_variation h₀ D F (MvPolynomial.map (algebraMap ℂ A) B) (liftD_on_F F f B c) j
  rw [hd] at hc
  have he := congrArg ψ hc
  rw [map_add, map_mul, map_sub] at he
  apply TrivSqZeroExt.ext
  · change (_ - 0 * _) * (1 + 0) = _ + 0
    rw [zero_mul, sub_zero, add_zero, mul_one, add_zero]
    rfl
  · simp only [gradientJet, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one,
      zero_mul, sub_zero, zero_add, one_mul, add_zero, mul_one]
    exact he

end Relative

end Cofactor

namespace WeightedTransition

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open CycleQ2GeometricIncidenceProj CycleQ2IncidenceDehomogenizedChart
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldLiftTransition
open CycleQ2GeometricSurfaceFirstOrder (dualMap)

variable {R : Type} [CommRing R]

/-- Jacobian of a first-order velocity field in an ordered source frame. -/
def flowMatrix {n : Type} [DecidableEq n] [Fintype n] (A : Matrix n n R) :
    Matrix n n (DualNumber R) :=
  1 + (TrivSqZeroExt.inr 1 : DualNumber R) • A.map (algebraMap R (DualNumber R))

theorem det_flowMatrix {n : Type} [DecidableEq n] [Fintype n] (A : Matrix n n R) :
    (flowMatrix A).det = 1 + TrivSqZeroExt.inr A.trace := by
  let e : DualNumber R := TrivSqZeroExt.inr 1
  let f : Polynomial R →ₐ[R] DualNumber R := Polynomial.aeval e
  let M := (1 : Matrix n n (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C
  have hm : f.mapMatrix M = flowMatrix A := by
    apply Matrix.ext
    intro i j
    change f ((1 : Matrix n n (Polynomial R)) i j + Polynomial.X * Polynomial.C (A i j)) =
      (1 : Matrix n n (DualNumber R)) i j + e * algebraMap R (DualNumber R) (A i j)
    simp [Matrix.one_apply, apply_ite, f]
    exact mul_comm _ _
  have he : e ^ 2 = 0 := by rw [pow_two]; exact TrivSqZeroExt.inr_mul_inr R 1 1
  rw [← hm, ← f.map_det, Matrix.det_one_add_X_smul]
  simp only [map_add, map_one, map_smul, map_mul, map_pow, show f Polynomial.X = e from Polynomial.aeval_X e, he,
    mul_zero, add_zero]
  congr 1
  change A.trace • (TrivSqZeroExt.inr 1 : DualNumber R) = _
  rw [← TrivSqZeroExt.inr_smul, smul_eq_mul, mul_one]

/-- Evaluate a source coordinate and its directional derivative simultaneously. -/
def withDirection (x : Option (Fin 3) → R) (d : Fin 4 → R) (a : Option (Fin 3)) :
    DualNumber R := (x a, d ((finSuccEquiv 3).symm a))

/-- Apply one source tangent row to a coordinate differential. -/
def rowFunctional (d : Fin 4 → R) : (Fin 4 → R) →ₗ[R] R :=
  (Pi.basisFun R (Fin 4)).constr R d

private theorem functional_basis (d : Fin 4 → R) (l : Fin 4) :
    rowFunctional d (Pi.basisFun R (Fin 4) l) = d l :=
  Module.Basis.constr_basis _ _ _ _

private theorem linear_direction (i : Fin 4) (x : Option (Fin 3) → R) (d : Fin 4 → R) (l : Fin 4) :
    linearValues i (withDirection x d) l =
      (linearValues i x l, rowFunctional d (linearDirections i l)) := by
  refine Fin.succAboveCases i ?_ (fun a => ?_) l
  · apply TrivSqZeroExt.ext <;> simp [linearValues, linearDirections]
  · simp only [linearValues, linearDirections, Fin.insertNth_apply_succAbove, functional_basis]
    rfl

/-- A source tangent row evaluated on each normalized target coordinate. -/
theorem directional_change (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → R) (t : R)
    (d : Fin 4 → R) (l : Fin 4) :
    (changedCoordinate i (i.succAbove k) (withDirection x d)
      (inverseJet (withDirection x d (some k)) t) (finSuccEquiv 3 l)).snd =
      rowFunctional d (jacobianColumns i k x t l) := by
  induction l using Fin.cases with
  | zero =>
    simp only [finSuccEquiv_zero, changedCoordinate, pow_two, DualNumber.snd_mul,
      TrivSqZeroExt.fst_mul, jacobianColumns, Fin.cons_zero, map_sub, map_smul,
      functional_basis, smul_eq_mul]
    change x none * (t * -(t^2 * d k.succ) + -(t^2 * d k.succ) * t) + d 0 * (t*t) = _
    ring
  | succ a =>
    change (linearValues i (withDirection x d) ((i.succAbove k).succAbove a) *
      inverseJet (withDirection x d (some k)) t).snd = _
    rw [DualNumber.snd_mul, linear_direction]
    simp only [jacobianColumns, Fin.cons_succ, map_sub, map_smul, functional_basis, smul_eq_mul]
    change linearValues i x ((i.succAbove k).succAbove a) * -(t^2 * d k.succ) +
      rowFunctional d (linearDirections i ((i.succAbove k).succAbove a)) * t = _
    ring

/-- All four directional derivatives of the normalized coordinates. -/
theorem directional_matrix (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → R) (t : R)
    (M : Matrix (Fin 4) (Fin 4) R) :
    (fun r l : Fin 4 => (changedCoordinate i (i.succAbove k) (withDirection x (M r))
      (inverseJet (withDirection x (M r) (some k)) t) (finSuccEquiv 3 l)).snd) =
    M * (Pi.basisFun R (Fin 4)).toMatrix (jacobianColumns i k x t) := by
  funext r l
  rw [directional_change, Matrix.mul_apply]
  simp only [Module.Basis.toMatrix_apply, rowFunctional, Module.Basis.constr_apply_fintype,
    Module.Basis.equivFun_apply, Pi.basisFun_repr, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The four derivatives of the normalized moving coordinates. The outer
dual number records a coordinate derivative and the inner one records time. -/
def normalizedJacobian (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → DualNumber R)
    (t : R) (A : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) (DualNumber R) :=
  fun r l => (changedCoordinate i (i.succAbove k) (withDirection x (flowMatrix A r))
    (inverseJet (withDirection x (flowMatrix A r) (some k)) (inverseJet (x (some k)) t))
    (finSuccEquiv 3 l)).snd

theorem det_normalizedJacobian (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → DualNumber R)
    (t : R) (A : Matrix (Fin 4) (Fin 4) R) :
    (normalizedJacobian i k x t A).det =
      (1 + TrivSqZeroExt.inr A.trace) *
      ((-1)^(i.val+(i.succAbove k).val) * (inverseJet (x (some k)) t)^6) := by
  unfold normalizedJacobian
  rw [directional_matrix, Matrix.det_mul, det_flowMatrix, jacobianColumns_det]

private theorem inl_add_velocity (a b : R) :
    (1 + TrivSqZeroExt.inr a : DualNumber R) * (1 + TrivSqZeroExt.inr b) =
      1 + TrivSqZeroExt.inr (a+b) := by
  rw [add_mul, one_mul, mul_add, mul_one, TrivSqZeroExt.inr_mul_inr, add_zero,
    add_assoc, add_comm (TrivSqZeroExt.inr b), TrivSqZeroExt.inr_add]

/-- The logarithmic variation of the equation's chart factor t⁶. -/
def weightCorrection (z : DualNumber R) (t : R) : R := -(6 * t * z.snd)

private theorem scale_inverse_six (z : DualNumber R) (t : R) (ht : t * z.fst = 1) :
    (TrivSqZeroExt.inl z.fst * inverseJet z t : DualNumber R)^6 =
      1 + TrivSqZeroExt.inr (weightCorrection z t) := by
  have h : (TrivSqZeroExt.inl z.fst * inverseJet z t : DualNumber R) =
      1 + TrivSqZeroExt.inr (-(t*z.snd)) := by
    apply TrivSqZeroExt.ext
    · change z.fst * t = 1 + 0
      rw [add_zero, mul_comm, ht]
    · change z.fst * -(t^2 * z.snd) + 0*t = 0 + -(t*z.snd)
      linear_combination -(t*z.snd)*ht
  rw [h]
  simp only [pow_succ, pow_zero, one_mul, inl_add_velocity]
  unfold weightCorrection
  congr 2
  ring

/-- The moving Jacobian relative to the undeformed target volume frame. -/
def normalizedVolumeVelocity (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → DualNumber R)
    (t : R) (A : Matrix (Fin 4) (Fin 4) R) : R :=
  (((-1 : DualNumber R)^(i.val+(i.succAbove k).val) * (TrivSqZeroExt.inl (x (some k)).fst)^6 *
    (normalizedJacobian i k x t A).det)).snd

/-- The Jacobian is measured relative to the ordinary target coordinates.
Its infinitesimal trace changes by precisely the variation of the chart
factor of a sextic. Subtracting that variation recovers the source trace. -/
theorem corrected_normalized_trace (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → DualNumber R)
    (t : R) (ht : t * (x (some k)).fst = 1) (A : Matrix (Fin 4) (Fin 4) R) :
    normalizedVolumeVelocity i k x t A - weightCorrection (x (some k)) t = A.trace := by
  unfold normalizedVolumeVelocity
  let s := (-1 : DualNumber R)^(i.val+(i.succAbove k).val)
  have hs : s*s = 1 := by rw [← mul_pow]; simp
  rw [det_normalizedJacobian]
  change (s * _ * ((1 + TrivSqZeroExt.inr A.trace) * (s * _))).snd - _ = _
  have ha (p u v : DualNumber R) : s * p^6 * (v * (s * u^6)) = v * (p*u)^6 := by
    calc
      _ = (s*s) * (v * (p*u)^6) := by ring
      _ = _ := by rw [hs, one_mul]
  rw [ha, scale_inverse_six _ _ ht, inl_add_velocity]
  simp

private theorem inverse_six (z : DualNumber R) (t : R) (ht : t * z.fst = 1) :
    inverseJet z t ^ 6 = TrivSqZeroExt.inl (t^6) *
      (1 + TrivSqZeroExt.inr (weightCorrection z t)) := by
  rw [← scale_inverse_six _ _ ht, mul_pow, ← mul_assoc, ← TrivSqZeroExt.inl_pow,
    ← mul_pow, ← TrivSqZeroExt.inl_mul, ht, TrivSqZeroExt.inl_one, one_pow, one_mul]

/-- The same correction is the multiple of the target equation introduced
by changing charts. This identity holds in the ambient algebra, before the
equation is set to zero. -/
theorem normalized_equation_velocity {K : Type} [CommRing K] [Algebra ℂ K] [Algebra K R]
    (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → DualNumber R) (t : R)
    (ht : t * (x (some k)).fst = 1) (F B : MvPolynomial (Fin 5) K)
    (hF : F.IsWeightedHomogeneous geometricWeight 6)
    (hB : B.IsWeightedHomogeneous geometricWeight 6)
    (hv : (MvPolynomial.aeval x (dehomogenize i F)).snd =
      (MvPolynomial.aeval x (dehomogenize i B)).fst) :
    let y := normalizedCoordinates i k x t
    (MvPolynomial.aeval y (dehomogenize (i.succAbove k) F)).snd =
      (MvPolynomial.aeval y (dehomogenize (i.succAbove k) B)).fst +
      weightCorrection (x (some k)) t * (MvPolynomial.aeval y (dehomogenize (i.succAbove k) F)).fst := by
  letI : Algebra ℂ (DualNumber R) :=
    ((algebraMap K (DualNumber R)).comp (algebraMap ℂ K)).toAlgebra
  let u := inverseJet (x (some k)) t
  have hu : u * linearValues i x (i.succAbove k) = 1 := by
    rw [linearValues, Fin.insertNth_apply_succAbove]
    exact inverseJet_mul _ _ ht
  dsimp only [normalizedCoordinates]
  rw [homogeneous_change_over i _ x u hu F hF, homogeneous_change_over i _ x u hu B hB,
    inverse_six _ _ ht]
  simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
    zero_add, add_zero, mul_one, hv]
  ring

section Ambient
open MvPolynomial PrincipalVariation CycleQ2LiteralThreefoldChartLift
variable {K S : Type} [CommRing K] [Algebra ℂ K] [CommRing S] [Algebra K S]
variable (F : Pol K) (f B : Pol ℂ) (c : I → RelativeLift.T f)
local notation "L₀" => RelativeLift.Loc F f c
local notation "D" => RelativeLift.liftD F f B c

/-- Evaluate the chart Taylor lift on the ambient algebra. -/
def ambientTaylor (φ : L₀ →+* S)
    (hφ : ∀ u : K, φ (algebraMap (Pol K) L₀ (algebraMap K (Pol K) u)) = algebraMap K S u) :
    Pol K →ₐ[K] DualNumber S where
  toFun p := (φ (algebraMap (Pol K) L₀ p), φ (D p))
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero (φ.comp (algebraMap (Pol K) L₀))
    · change φ (D 0) = 0
      rw [map_zero, map_zero]
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one (φ.comp (algebraMap (Pol K) L₀))
    · change φ (D 1) = 0
      rw [Derivation.map_one_eq_zero, map_zero]
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · exact map_add (φ.comp (algebraMap (Pol K) L₀)) p q
    · change φ (D (p+q)) = φ (D p) + φ (D q)
      rw [map_add, map_add]
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · exact map_mul (φ.comp (algebraMap (Pol K) L₀)) p q
    · change φ (D (p*q)) = _ * _ + _ * _
      rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def, map_add, map_mul, map_mul]
      change _ + φ (algebraMap (Pol K) L₀ q) * φ (D p) = _ + φ (D p) * φ (algebraMap (Pol K) L₀ q)
      rw [mul_comm (φ (D p))]
  commutes' r := by
    apply TrivSqZeroExt.ext
    · exact hφ r
    · change φ (D (algebraMap K (Pol K) r)) = 0
      rw [Derivation.map_algebraMap, map_zero]

private theorem ambientTaylor_aeval (φ : L₀ →+* S)
    (hφ : ∀ u : K, φ (algebraMap (Pol K) L₀ (algebraMap K (Pol K) u)) = algebraMap K S u) :
    aeval (fun a => ambientTaylor F f B c φ hφ (X a)) = ambientTaylor F f B c φ hφ := by
  apply MvPolynomial.algHom_ext
  intro a
  rw [aeval_X]

/-- When the source ambient velocity sends F to B, the normalized ambient
velocity sends the target F to B plus its computed multiple of F. -/
theorem ambient_target_equation (φ : L₀ →+* S)
    (hφ : ∀ u : K, φ (algebraMap (Pol K) L₀ (algebraMap K (Pol K) u)) = algebraMap K S u)
    (i : Fin 4) (k : Fin 3) (t : S)
    (ht : t * (ambientTaylor F f B c φ hφ (X (some k))).fst = 1)
    (G Q : MvPolynomial (Fin 5) K) (hG : G.IsWeightedHomogeneous geometricWeight 6)
    (hQ : Q.IsWeightedHomogeneous geometricWeight 6) (hF : dehomogenize i G = F)
    (hB : dehomogenize i Q = MvPolynomial.map (algebraMap ℂ K) B) :
    let x := fun a => ambientTaylor F f B c φ hφ (X a)
    let y := normalizedCoordinates i k x t
    (aeval y (dehomogenize (i.succAbove k) G)).snd =
      (aeval y (dehomogenize (i.succAbove k) Q)).fst +
      weightCorrection (x (some k)) t * (aeval y (dehomogenize (i.succAbove k) G)).fst := by
  apply normalized_equation_velocity (ht := ht) (hF := hG) (hB := hQ)
  rw [ambientTaylor_aeval, hF, hB]
  exact congrArg φ (RelativeLift.liftD_on_F F f B c)

end Ambient

section Relative
open MvPolynomial PrincipalVariation CycleQ2LiteralThreefoldChartLift
variable {K : Type} [CommRing K] [Algebra ℂ K]
variable (F : Pol K) (f B : Pol ℂ) (c : I → RelativeLift.T f)

local notation "h₀" => RelativeLift.denominator F f c
local notation "τ" => RelativeTaylor.chartTaylor F f B c
local notation "A₀" => RelativeTaylor.ClosedChart F f c
local notation "L₀" => Localization.Away h₀

/-- The source first derivative and its spatial derivatives use the
ambient localization, where coordinate partials can still be applied. -/
def velocityJacobian {S : Type} [CommRing S] (φ : L₀ →+* S) : Matrix (Fin 4) (Fin 4) S :=
  fun r l => φ (Cofactor.chartPartial h₀ (finSuccEquiv 3 r)
    (RelativeLift.liftD F f B c (X (finSuccEquiv 3 l))))

theorem trace_velocityJacobian {S : Type} [CommRing S] (φ : L₀ →+* S) :
    (velocityJacobian F f B c φ).trace =
      φ (PrincipalVariation.divergence h₀ (RelativeLift.numerator (R := K) f B c)) := by
  unfold Matrix.trace velocityJacobian PrincipalVariation.divergence
  rw [map_sum, ← (finSuccEquiv 3).sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  simp only [RelativeLift.liftD_coordinate]
  rfl

variable (i : Fin 4) (k : Fin 3)
local notation "P₀" => PivotOverlap (fun a : I => τ (X a)) k

abbrev sourceCoordinates (a : I) : DualNumber P₀ :=
  dualMap (algebraMap A₀ P₀) (τ (X a))

abbrev sourcePivotInverse : P₀ := IsLocalization.Away.invSelf (τ (X (some k))).fst

abbrev ambientRestriction : L₀ →+* P₀ := (algebraMap A₀ P₀).comp (RelativeTaylor.quotientMap F f c)

/-- Measure the transported velocity in the ordinary target volume frame. -/
def targetVolumeVelocity : P₀ :=
  let x := sourceCoordinates F f B c k
  let A := velocityJacobian F f B c (ambientRestriction F f B c k)
  normalizedVolumeVelocity i k x (sourcePivotInverse F f B c k) A

theorem targetVolumeVelocity_corrected :
    targetVolumeVelocity F f B c i k -
      weightCorrection (sourceCoordinates F f B c k (some k)) (sourcePivotInverse F f B c k) =
      ambientRestriction F f B c k
        (PrincipalVariation.divergence h₀ (RelativeLift.numerator (R := K) f B c)) := by
  unfold targetVolumeVelocity
  rw [corrected_normalized_trace, trace_velocityJacobian]
  exact (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf (τ (X (some k))).fst)
end Relative

/-- Chain rule through an arbitrary coefficient-preserving evaluation of an
ambient polynomial localization. Both sides differentiate in the target. -/
theorem localization_chain {K S L I : Type} [CommRing K] [CommRing L] [CommRing S]
    [Fintype I] [DecidableEq I] [Algebra K L] [Algebra K S]
    [Algebra (MvPolynomial I K) L] (N : Submonoid (MvPolynomial I K)) [IsLocalization N L]
    (δ : I → Derivation K L L)
    (hδ : ∀ a p, δ a (algebraMap (MvPolynomial I K) L p) = algebraMap _ L (MvPolynomial.pderiv a p))
    (φ : L →+* S) (hφ : ∀ u : K, φ (algebraMap (MvPolynomial I K) L (MvPolynomial.C u)) = algebraMap K S u)
    (D : Derivation K S S) (z : L) :
    D (φ z) = ∑ a, D (φ (algebraMap (MvPolynomial I K) L (MvPolynomial.X a))) * φ (δ a z) := by
  let f : MvPolynomial I K →ₐ[K] S :=
    { toRingHom := φ.comp (algebraMap _ L), commutes' := hφ }
  let v := fun a => D (f (MvPolynomial.X a))
  let E := fun w : L => ∑ a, v a * φ (δ a w)
  have hp (p : MvPolynomial I K) : D (φ (algebraMap _ L p)) = E (algebraMap _ L p) := by
    change D (f p) = ∑ a, v a * φ (δ a (algebraMap _ L p))
    rw [CycleQ2PolynomialChainRule.apply f D p]
    exact Finset.sum_congr rfl fun a _ => by rw [hδ]; exact mul_comm _ _
  have he (b c : L) : E (b*c) = φ b * E c + φ c * E b := by
    unfold E
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  obtain ⟨⟨p,n⟩,hz⟩ := IsLocalization.surj N z
  change D (φ z) = E z
  apply ((IsLocalization.map_units L n).map φ).mul_left_cancel
  have hD := congrArg (fun b => D (φ b)) hz
  have hE := congrArg E hz
  dsimp only at hD hE
  rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hp] at hD
  rw [he] at hE
  linear_combination hD - hE

section
open MvPolynomial PrincipalVariation CycleQ2LiteralThreefoldChartLift
variable {K S : Type} [CommRing K] [Algebra ℂ K] [CommRing S] [Algebra K S]
variable (F : Pol K) (f B : Pol ℂ) (c : I → RelativeLift.T f)
local notation "h₀" => RelativeLift.denominator F f c
local notation "L₀" => Localization.Away h₀

/-- Spatial derivatives of the marked ambient Taylor point in an arbitrary
target frame are obtained by multiplying the source velocity Jacobian on
the left by the matrix of spatial derivatives of its source coordinates. -/
theorem ambientTaylor_spatial (φ : L₀ →+* S)
    (hφ : ∀ u : K, φ (algebraMap (Pol K) L₀ (C u)) = algebraMap K S u)
    (D : Fin 4 → Derivation K S S) (r l : Fin 4) :
    let x := fun a => ambientTaylor F f B c φ hφ (X a)
    D r (x (finSuccEquiv 3 l)).snd =
      ∑ b : Fin 4, D r (x (finSuccEquiv 3 b)).fst * velocityJacobian F f B c φ b l := by
  change D r (φ (RelativeLift.liftD F f B c (X _))) = _
  rw [localization_chain (Submonoid.powers h₀) (Cofactor.chartPartial h₀)
    (fun a p => CycleQ2GeometricLocalizedDerivations.localizedBaseDerivation_algebraMap _ _ _ _) φ hφ (D r)]
  exact ((finSuccEquiv 3).sum_comp _).symm

end

end WeightedTransition

namespace WeightedCoordinateTrace
open WeightedTransition CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldResidueCoordinates
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]

/-- A target partial differentiates both coefficients of a moving coordinate. -/
def jetDirection (D : Derivation K R R) (z : DualNumber R) : DualNumber R :=
  ⟨D z.fst, D z.snd⟩

private def tangentHom (D : Derivation K R R) : DualNumber R →+* DualNumber (DualNumber R) where
  toFun z := ⟨z, jetDirection D z⟩
  map_zero' := TrivSqZeroExt.ext rfl (TrivSqZeroExt.ext (map_zero D) (map_zero D))
  map_one' := TrivSqZeroExt.ext rfl (TrivSqZeroExt.ext D.map_one_eq_zero (map_zero D))
  map_add' x y := TrivSqZeroExt.ext rfl (TrivSqZeroExt.ext (map_add D _ _) (map_add D _ _))
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change jetDirection D (x*y) = x * jetDirection D y + jetDirection D x * y
      apply TrivSqZeroExt.ext
      · change D (x.fst * y.fst) = x.fst * D y.fst + D x.fst * y.fst
        rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y.fst]
      · change D (x.fst*y.snd + x.snd*y.fst) =
          x.fst * D y.snd + x.snd * D y.fst + (D x.fst * y.snd + D x.snd * y.fst)
        simp only [map_add, Derivation.leibniz, smul_eq_mul]
        ring

private theorem tangent_inverse (D : Derivation K R R) (z : DualNumber R) (t : R) (ht : t*z.fst = 1) :
    tangentHom D (inverseJet z t) = inverseJet (tangentHom D z) (inverseJet z t) := by
  have hu := inverseJet_mul z t ht
  apply left_inv_eq_right_inv (a := tangentHom D z)
  · rw [← map_mul, hu, map_one]
  · exact (mul_comm (tangentHom D z) (inverseJet (tangentHom D z) (inverseJet z t))).trans (inverseJet_mul (tangentHom D z) (inverseJet z t) hu)

abbrev spatial (D : Fin 4 → Derivation K R R) (x : Option (Fin 3) → R) : Matrix (Fin 4) (Fin 4) R :=
  fun r l => D r (x (finSuccEquiv 3 l))

private abbrev jetSpatial (D : Fin 4 → Derivation K R R) (x : Option (Fin 3) → DualNumber R) :
    Matrix (Fin 4) (Fin 4) (DualNumber R) := fun r l => jetDirection (D r) (x (finSuccEquiv 3 l))

private theorem spatial_jet (D : Fin 4 → Derivation K R R)
    (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → DualNumber R) (t : R)
    (ht : t * (x (some k)).fst = 1) :
    jetSpatial D (normalizedCoordinates i k x t) =
    jetSpatial D x *
      (Pi.basisFun (DualNumber R) (Fin 4)).toMatrix (jacobianColumns i k x (inverseJet (x (some k)) t)) := by
  let M : Matrix (Fin 4) (Fin 4) (DualNumber R) := fun r l => jetDirection (D r) (x (finSuccEquiv 3 l))
  change _ = M * _
  rw [← directional_matrix i k x (inverseJet (x (some k)) t) M]
  funext r l
  have hmap := map_changedCoordinate (R := DualNumber R) (S := DualNumber (DualNumber R)) (tangentHom (D r)) i (i.succAbove k) x (inverseJet (x (some k)) t) (finSuccEquiv 3 l)
  have he : (fun a => tangentHom (D r) (x a)) = withDirection x (M r) := by
    funext a
    change (x a, jetDirection (D r) (x a)) = (x a, jetDirection (D r) (x ((finSuccEquiv 3) ((finSuccEquiv 3).symm a))))
    rw [Equiv.apply_symm_apply]
  rw [he, tangent_inverse _ _ _ ht] at hmap
  have hz := congrFun he (some k)
  rw [hz] at hmap
  exact congrArg TrivSqZeroExt.snd hmap

private theorem flow_entry (A : Matrix (Fin 4) (Fin 4) R) (r l : Fin 4) :
    flowMatrix A r l = ((1 : Matrix (Fin 4) (Fin 4) R) r l, A r l) := by
  by_cases h : r = l <;> apply TrivSqZeroExt.ext <;>
    simp [flowMatrix, Matrix.one_apply, h, smul_eq_mul, TrivSqZeroExt.algebraMap_eq_inl]

private theorem source_flow (D : Fin 4 → Derivation K R R)
    (x : Option (Fin 3) → DualNumber R) (A : Matrix (Fin 4) (Fin 4) R)
    (hchain : ∀ r l, D r (x (finSuccEquiv 3 l)).snd = ∑ a,
      D r (x (finSuccEquiv 3 a)).fst * A a l) :
    jetSpatial D x =
      (algebraMap R (DualNumber R)).mapMatrix (spatial D (fun a => (x a).fst)) * flowMatrix A := by
  apply Matrix.ext
  intro r l
  rw [Matrix.mul_apply]
  simp only [flow_entry, RingHom.mapMatrix_apply, Matrix.map_apply]
  have mf (z : R) (p : DualNumber R) : ((TrivSqZeroExt.inl z : DualNumber R) * p).fst = z*p.fst := rfl
  have ms (z : R) (p : DualNumber R) : ((TrivSqZeroExt.inl z : DualNumber R) * p).snd = z*p.snd := by
    change z*p.snd + 0*p.fst = z*p.snd
    rw [zero_mul, add_zero]
  apply TrivSqZeroExt.ext
  · simp [jetSpatial, spatial, jetDirection, TrivSqZeroExt.fst_sum, TrivSqZeroExt.algebraMap_eq_inl, mf,
      Matrix.one_apply, mul_ite]
  · simpa only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.algebraMap_eq_inl, ms, TrivSqZeroExt.snd_mk, spatial, jetDirection, jetSpatial] using hchain r l

/-- Measured in ordinary target coordinates, the signed normalized determinant
is the divergence of the transported ambient velocity. -/
theorem normalized_divergence (D : Fin 4 → Derivation K R R)
    (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → DualNumber R) (t : R)
    (ht : t * (x (some k)).fst = 1) (A : Matrix (Fin 4) (Fin 4) R)
    (hchain : ∀ r l, D r (x (finSuccEquiv 3 l)).snd = ∑ a, D r (x (finSuccEquiv 3 a)).fst * A a l)
    (htarget : ∀ r l : Fin 4, D r (normalizedCoordinates i k x t (finSuccEquiv 3 l)).fst =
      (1 : Matrix (Fin 4) (Fin 4) R) r l) :
    (∑ l : Fin 4, D l (normalizedCoordinates i k x t (finSuccEquiv 3 l)).snd) =
      normalizedVolumeVelocity i k x t A := by
  let y := normalizedCoordinates i k x t
  let Y := spatial D (fun a => (y a).snd)
  let C := spatial D (fun a => (x a).fst)
  let ι := algebraMap R (DualNumber R)
  have hy : jetSpatial D y = flowMatrix Y := by
    apply Matrix.ext
    intro r l
    rw [flow_entry]
    exact TrivSqZeroExt.ext (htarget r l) rfl
  have he : flowMatrix Y = ι.mapMatrix C * normalizedJacobian i k x t A := by
    have hJ : normalizedJacobian i k x t A = flowMatrix A *
        (Pi.basisFun (DualNumber R) (Fin 4)).toMatrix (jacobianColumns i k x (inverseJet (x (some k)) t)) :=
      directional_matrix i k x (inverseJet (x (some k)) t) (flowMatrix A)
    rw [← hy, spatial_jet D i k x t ht, source_flow D x A hchain, Matrix.mul_assoc, hJ]
  have hd := congrArg Matrix.det he
  rw [det_flowMatrix, Matrix.det_mul, ← RingHom.map_det] at hd
  let n := i.val+(i.succAbove k).val
  let p := (x (some k)).fst
  have hbase := congrArg TrivSqZeroExt.fst hd
  rw [det_normalizedJacobian] at hbase
  have hb : 1 = C.det * ((-1 : R)^n * t^6) := by
    simpa only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_neg, ι,
      TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl, one_mul, n, inverseJet, TrivSqZeroExt.fst_mk] using hbase
  have hu : ((-1 : R)^n * t^6) * ((-1 : R)^n * p^6) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, show t * p = 1 from ht]
    simp
  have hC := left_inv_eq_right_inv hb.symm hu
  have hsign : ι (C.det) = (-1 : DualNumber R)^n * (TrivSqZeroExt.inl p)^6 := by
    rw [hC, map_mul, map_pow, map_pow, map_neg, map_one]
    rfl
  rw [hsign] at hd
  have htime := congrArg TrivSqZeroExt.snd hd
  simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inr,
    zero_add, Y, y, Matrix.trace, Matrix.diag_apply, spatial, normalizedVolumeVelocity, n, p] using htime

theorem corrected_divergence (D : Fin 4 → Derivation K R R)
    (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → DualNumber R) (t : R)
    (ht : t * (x (some k)).fst = 1) (A : Matrix (Fin 4) (Fin 4) R)
    (hchain : ∀ r l, D r (x (finSuccEquiv 3 l)).snd = ∑ a, D r (x (finSuccEquiv 3 a)).fst * A a l)
    (htarget : ∀ r l : Fin 4, D r (normalizedCoordinates i k x t (finSuccEquiv 3 l)).fst =
      (1 : Matrix (Fin 4) (Fin 4) R) r l) :
    (∑ l : Fin 4, D l (normalizedCoordinates i k x t (finSuccEquiv 3 l)).snd) -
      weightCorrection (x (some k)) t = A.trace := by
  rw [normalized_divergence D i k x t ht A hchain htarget, corrected_normalized_trace i k x t ht A]

section Ambient
open MvPolynomial PrincipalVariation CycleQ2LiteralThreefoldChartLift
variable {K S : Type} [CommRing K] [Algebra ℂ K] [CommRing S] [Algebra K S]
variable (F : Pol K) (f B : Pol ℂ) (c : I → RelativeLift.T f)
local notation "h₀" => RelativeLift.denominator F f c
local notation "L₀" => Localization.Away h₀

/-- The divergence in ordinary target coordinates of the normalized ambient
Taylor lift, less the sextic multiplier, is the actual source divergence. -/
theorem ambient_corrected_divergence (φ : L₀ →+* S)
    (hφ : ∀ u : K, φ (algebraMap (Pol K) L₀ (C u)) = algebraMap K S u)
    (D : Fin 4 → Derivation K S S) (i : Fin 4) (k : Fin 3) (t : S) :
    let x := fun a => ambientTaylor F f B c φ hφ (X a)
    let y := normalizedCoordinates i k x t
    t * (x (some k)).fst = 1 →
    (∀ r l : Fin 4, D r (y (finSuccEquiv 3 l)).fst = (1 : Matrix (Fin 4) (Fin 4) S) r l) →
    (∑ l : Fin 4, D l (y (finSuccEquiv 3 l)).snd) - weightCorrection (x (some k)) t =
      φ (PrincipalVariation.divergence h₀ (RelativeLift.numerator (R := K) f B c)) := by
  intro x y ht hy
  exact (corrected_divergence D i k x t ht (velocityJacobian F f B c φ)
    (ambientTaylor_spatial F f B c φ hφ D) hy).trans (trace_velocityJacobian F f B c φ)
end Ambient

end WeightedCoordinateTrace

section Marked
open MarkedSpread CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiber

/-- The divergence of the actual family velocity on the marked principal open. -/
def familyDivergence (i : Fin 4) : Localization.Away (denominator i) :=
  PrincipalVariation.divergence (denominator i) (velocityNumerator i)

/-- The moving ambient vector sends the family equation exactly to the test.
Its divergence specializes to the fixed chart's residue variation for every
choice of polynomial representatives. -/
theorem familyDivergence_seed (i : Fin 4) (V : Index → P) (H : P)
    (hV : Represents i V) (hH : IsMultiplier i V H) :
    seedRestriction i (familyDivergence i) = residueCoefficient i V H := by
  obtain ⟨hv, J, hJ, he⟩ := PrincipalVariation.localized_velocity_seed seedAlgHom
    (familyEquation i) (seedF i) (test i) (seedWeights i) (equation_seed i) (seedWeights_identity i)
  let W : Index → P := fun a => MvPolynomial.map seedMap (velocityNumerator i a)
  have hW : Represents i W := fun a => (hv a).trans (testLift_seed_coordinate i a)
  exact he.trans (residueCoefficient_independent hW hV hJ hH)

/-- The gradient of the actual deformed sextic along the varying marked point. -/
abbrev familyGradientJet (i : Fin 4) :=
  Cofactor.gradientJet (familyEquation i) (seedF i) (test i) (seedWeights i)

/-- The relative residue multiplier reproduces all four first-order cofactors
on the original varying hypersurface. -/
theorem familyGradientJet_cofactor (i : Fin 4) (j : Index) :
    let h := denominator i
    let ψ := RelativeTaylor.quotientMap (familyEquation i) (seedF i) (seedWeights i)
    let g := fun a => Cofactor.ι h (pderiv a (familyEquation i))
    familyGradientJet i j * (1 + TrivSqZeroExt.inr (ψ (familyDivergence i))) =
      TrivSqZeroExt.inl (ψ (g j)) + TrivSqZeroExt.inr (ψ (∑ a,
        (g j * Cofactor.chartPartial h a (testLift i (X a)) -
         Cofactor.chartPartial h j (testLift i (X a)) * g a))) :=
  Cofactor.gradientJet_cofactor (familyEquation i) (seedF i) (test i) (seedWeights i) j

section
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

/-- Divergence of the marked relative lift read in the undeformed target
volume frame, on the actual source pivot localization. -/
abbrev familyTargetVolumeVelocity (i : Fin 4) (k : Fin 3) :=
  WeightedTransition.targetVolumeVelocity (familyEquation i) (seedF i) (test i) (seedWeights i) i k

theorem familyTargetVolumeVelocity_corrected (i : Fin 4) (k : Fin 3) :
    let x := WeightedTransition.sourceCoordinates (familyEquation i) (seedF i) (test i) (seedWeights i) k
    let t := WeightedTransition.sourcePivotInverse (familyEquation i) (seedF i) (test i) (seedWeights i) k
    familyTargetVolumeVelocity i k - WeightedTransition.weightCorrection (x (some k)) t =
      WeightedTransition.ambientRestriction (familyEquation i) (seedF i) (test i) (seedWeights i) k
        (familyDivergence i) :=
  WeightedTransition.targetVolumeVelocity_corrected (familyEquation i) (seedF i) (test i) (seedWeights i) i k

open CycleQ2GeometricIncidenceProj CycleQ2GeometricLiteralDirection
  CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartSeedFiber
  CycleQ2LiteralThreefoldLiftTransition

/-- The two ambient velocities on the moving sextic differ by the explicit
multiple of the defining polynomial introduced by the chart change. -/
theorem familyNormalizedEquationVelocity {S : Type} [CommRing S] [Algebra ParameterAlgebra S]
    (i : Fin 4) (k : Fin 3) (φ : Localization.Away (denominator i) →+* S)
    (hφ : ∀ u : ParameterAlgebra, φ (algebraMap _ (Localization.Away (denominator i))
      (MvPolynomial.C u : ChartPolynomial ParameterAlgebra)) = algebraMap ParameterAlgebra S u)
    (t : S) (ht : t * (WeightedTransition.ambientTaylor (familyEquation i) (seedF i) (test i)
      (seedWeights i) φ hφ (X (some k))).fst = 1) :
    let x := fun a => WeightedTransition.ambientTaylor (familyEquation i) (seedF i) (test i)
      (seedWeights i) φ hφ (X a)
    let y := normalizedCoordinates i k x t
    (aeval y (familyEquation (i.succAbove k))).snd =
      (aeval y (MvPolynomial.map (algebraMap ℂ ParameterAlgebra) (test (i.succAbove k)))).fst +
      WeightedTransition.weightCorrection (x (some k)) t * (aeval y (familyEquation (i.succAbove k))).fst := by
  let ι := algebraMap ℂ ParameterAlgebra
  let Q := MvPolynomial.map ι ambientTest
  have hQ : Q.IsWeightedHomogeneous geometricWeight 6 := by
    intro d hd
    apply test_homogeneous
    intro h
    exact hd (by rw [show Q = MvPolynomial.map ι ambientTest from rfl, MvPolynomial.coeff_map, h, map_zero])
  have hmap (j : Fin 4) : dehomogenize j Q = MvPolynomial.map ι (test j) :=
    (map_dehomogenize ι j ambientTest).symm
  have he := WeightedTransition.ambient_target_equation (familyEquation i) (seedF i) (test i)
    (seedWeights i) φ hφ i k t ht (pointEquationF incidencePoint) Q (pointEquationF_homogeneous _) hQ rfl (hmap i)
  rw [hmap (i.succAbove k)] at he
  exact he
end

end Marked

end CycleQ2LiteralThreefoldVolumeVariation
end

#print axioms CycleQ2LiteralThreefoldVolumeVariation.familyDivergence_seed

#print axioms CycleQ2LiteralThreefoldVolumeVariation.familyGradientJet_cofactor

#print axioms CycleQ2LiteralThreefoldVolumeVariation.familyTargetVolumeVelocity_corrected

#print axioms CycleQ2LiteralThreefoldVolumeVariation.familyNormalizedEquationVelocity

#print axioms CycleQ2LiteralThreefoldVolumeVariation.WeightedCoordinateTrace.ambient_corrected_divergence
