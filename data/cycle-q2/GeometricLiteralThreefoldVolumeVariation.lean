import Proposal.GeometricLiteralThreefoldLiftDifference
import Proposal.GeometricLocalizedDerivations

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
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    change d (algebraMap R (Pol R) c) = _
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [d.leibniz, hp]
    simp only [pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, pderiv_X]
    simp [Algebra.smul_def, Pi.single_apply, apply_ite, ι, mul_comm]
    simp only [mul_add, Finset.mul_sum]
    ring_nf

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
      (1 + TrivSqZeroExt.inr (ψ (divergence h₀ (numerator (R := A) f B c)))) =
    TrivSqZeroExt.inl (ψ (ι h₀ (pderiv j F))) +
      TrivSqZeroExt.inr (ψ (∑ a, (ι h₀ (pderiv j F) * chartPartial h₀ a (D (X a)) -
        chartPartial h₀ j (D (X a)) * ι h₀ (pderiv a F)))) := by
  have hd : (∑ a, chartPartial h₀ a (D (X a))) = divergence h₀ (numerator (R := A) f B c) :=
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

end Marked

end CycleQ2LiteralThreefoldVolumeVariation
end

#print axioms CycleQ2LiteralThreefoldVolumeVariation.familyDivergence_seed

#print axioms CycleQ2LiteralThreefoldVolumeVariation.familyGradientJet_cofactor
