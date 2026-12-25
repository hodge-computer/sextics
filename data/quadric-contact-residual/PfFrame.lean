import Proposal.PfLocalPrimitive
import Proposal.QcrJacobianFrame

/-!
# Keeping the leading Jacobian class during pole reduction

Augment each ordinary pole symbol by its numerator modulo the gradient
ideal at pole four, and by zero at lower poles. Every nonstandard column
is already a gradient combination, so all reduction steps of the
paired-exchange frame lift to these pairs. A nonzero second component
guarantees that the resulting frame coordinate vector is nonzero. No
injectivity theorem for the residue realization is required.

Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Frame
open MvPolynomial QcrMonomials QcrSymbols QcrJacobianFrame QcrJacobianFrame.Sector
noncomputable section

variable {K : Type} [Field K]

abbrev Pair (F : Poly K) := Symbols K F × (Poly K ⧸ Jacobian F)

def tagged (F : Poly K) (k : ℕ) : Poly K →ₗ[K] Pair F :=
  let first : Poly K →ₗ[K] Symbols K F := {
    toFun := symbol K F k
    map_add' := symbol_add K F k
    map_smul' := symbol_smul K F k }
  first.prod (if k = 3 then (Ideal.Quotient.mkₐ K (Jacobian F)).toLinearMap else 0)

theorem tagged_fst (F : Poly K) (k : ℕ) (P : Poly K) :
    (tagged F k P).1 = symbol K F k P := rfl

theorem tagged_snd (F : Poly K) (k : ℕ) (P : Poly K) :
    (tagged F k P).2 = if k = 3 then Ideal.Quotient.mk (Jacobian F) P else 0 := by
  unfold tagged
  split <;> rfl

def element (F : Poly K) (s : Label) : Pair F :=
  tagged F (labelPole s - 1) (orbitPoly K (labelTuple s))

def frame (F : Poly K) : Submodule K (Pair F) := Submodule.span K (Set.range (element F))

variable (φ : MvPolynomial (Fin 40) ℤ →+* K)

def Captures (k n : ℕ) : Prop := ∀ P : Poly K,
  HG P (grade n 1) → rename perm0 P = P → rename perm1 P = P →
  tagged (equation φ) k P ∈ frame (equation φ)

theorem standard {n k : ℕ} (e : Index n) (hs : Standard e)
    (s : Label) (ht : labelTuple s = tuple e) (hk : labelPole s - 1 = k) :
    tagged (equation φ) k (MvPolynomial.map φ (column ℤ e)) ∈ frame (equation φ) := by
  rw [standard_column φ e hs, map_smul, ← ht, ← hk]
  exact (frame _).smul_mem _ (Submodule.subset_span ⟨s, rfl⟩)

theorem nonstandard {n : ℕ} (e : Index n) (hs : ¬ Standard e) :
    MvPolynomial.map φ (column ℤ e) ∈ Jacobian (equation φ) := by
  rw [column_jacobian ℤ e hs, map_sum]
  apply Ideal.mem_span_range_iff_exists_fun.mpr
  refine ⟨fun i => MvPolynomial.map φ (jacobianMultiplier ℤ e i), ?_⟩
  simp only [equation, map_mul, pderiv_map]

theorem lower {n k : ℕ} (e : Index n) (hs : ¬ Standard e) (hk : k < 3) :
    tagged (equation φ) (k + 1) (MvPolynomial.map φ (column ℤ e)) =
      tagged (equation φ) k
        (MvPolynomial.map φ (∑ i : Fin 6, pderiv i (jacobianMultiplier ℤ e i))) := by
  apply Prod.ext
  · exact integral_column_lower φ e hs k
  · rw [tagged_snd, tagged_snd, ite_eq_right hk.ne,
      (Ideal.Quotient.eq_zero_iff_mem).mpr (nonstandard φ e hs), ite_self]

theorem step (k n : ℕ) (hk : k < 3) (hd : IsUnit (φ (frameDet ℤ (n + 6))))
    (hstandard : ∀ e : Index (n + 6), Standard e →
      tagged (equation φ) (k + 1) (MvPolynomial.map φ (column ℤ e)) ∈ frame (equation φ))
    (hlower : Captures φ k n) : Captures φ (k + 1) (n + 6) := by
  classical
  intro P hP hP0 hP1
  obtain ⟨c, hc⟩ := exists_integral_column_expansion φ (n + 6) hd P hP hP0 hP1
  rw [← hc, map_sum]
  apply (frame _).sum_mem
  intro e _
  rw [map_smul]
  apply (frame _).smul_mem
  by_cases hs : Standard e
  · exact hstandard e hs
  · rw [lower φ e hs hk]
    apply hlower
    · exact map_hg φ (lower_hg ℤ e)
    · rw [← map_rename, rename_lower ℤ e perm0 (orbit_image_perm0 _)]
    · rw [← map_rename, rename_lower ℤ e perm1 (orbit_image_perm1 _)]

theorem captures (h6 : IsUnit (φ (frameDet ℤ 6))) (h12 : IsUnit (φ (frameDet ℤ 12)))
    (h18 : IsUnit (φ (frameDet ℤ 18))) : Captures φ 3 18 := by
  have h0 : Captures φ 0 0 := by
    intro P hP _ _
    rw [degree_zero_vanish P hP, map_zero]
    exact (frame _).zero_mem
  have hr6 : Captures φ 1 6 := step φ 0 0 (by decide) h6 (fun e hs => by
    obtain ⟨a, ha⟩ := bounded6_complete e hs
    exact standard φ e hs (.inl a) ha rfl) h0
  have hr12 : Captures φ 2 12 := step φ 1 6 (by decide) h12 (fun e hs => by
    obtain ⟨a, ha⟩ := bounded12_complete e hs
    exact standard φ e hs (.inr (.inl a)) ha rfl) hr6
  exact step φ 2 12 (by decide) h18 (fun e hs => by
    obtain ⟨a, ha⟩ := bounded18_complete e hs
    exact standard φ e hs (.inr (.inr a)) ha rfl) hr12

end
end PfaffianCurrent.Frame

/-!
## A nonzero element of the arithmetic frame kernel

Use the tagged frame at the complex generic point. A rational divergence
gives a zero under rational realization, including the factorial in the
normalized fourth pole.
-/

namespace PfaffianCurrent.Frame
open MvPolynomial QcrMonomials QcrSymbols QcrJacobianFrame QcrJacobianFrame.Sector
noncomputable section

def integral : MvPolynomial (Fin 40) ℤ →+* GenericField :=
  (algebraMap ParamPoly GenericField).comp (MvPolynomial.map (Int.castRingHom ℂ))

theorem equation_generic : equation integral = genericF := by
  rw [equation, integral, ← map_map, universal_map]
  rfl

theorem frame_unit (n : ℕ) : IsUnit (integral (frameDet ℤ n)) := by
  apply isUnit_iff_ne_zero.mpr
  have hd : frameDet ℂ n ≠ 0 := by
    intro h
    exact fermat_frameDet_ne_zero n (by rw [h, map_zero])
  change algebraMap ParamPoly GenericField
    (MvPolynomial.map (Int.castRingHom ℂ) (frameDet ℤ n)) ≠ 0
  rw [frameDet_map]
  exact fun h => hd (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))

theorem coordinates {P : GenericSpatialPoly} (hp : Separation.Relation genericF P) :
    ∃ v : Label → GenericField, v ≠ 0 ∧
      vectorRealize genericF v = symbol GenericField genericF 3 P := by
  obtain ⟨hn, hd, hs, ht, _⟩ := hp
  have h := captures integral (frame_unit 6) (frame_unit 12) (frame_unit 18) P hd hs ht
  rw [equation_generic] at h
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun GenericField).mp h
  refine ⟨v, ?_, ?_⟩
  · intro hz
    subst v
    have h := congrArg Prod.snd hv
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Prod.snd_zero,
      tagged_snd, ite_true] at h
    exact hn (Ideal.Quotient.eq_zero_iff_mem.mp h.symm)
  · have h := congrArg Prod.fst hv
    simp only [Prod.fst_sum, Prod.smul_fst, element, tagged_fst] at h
    exact h

variable {K : Type} [Field K]

private theorem partial_eq (i : Fin 6) (x : RatFunc K) :
    spatialPartial K i x = spatial K (RatFunc K) i x := by
  let D := retagIntDeriv (i2 := Ring.toIntAlgebra _) (spatialPartial K i)
  refine DoubleOctic.LocalCalculus.intertwine (nonZeroDivisors (Poly K))
    (RingHom.id (RatFunc K)) (spatial K (RatFunc K) i) D ?_ x
  intro p
  rw [RingHom.id_apply, RingHom.id_apply, spatial_poly]
  exact spatialPartial_algebraMap K i p

theorem exact_zero {f p : Poly K} (hf : f ≠ 0) (h : Exact f p) :
    rationalRealize f hf (symbol K f 3 p) = 0 := by
  obtain ⟨w, hw⟩ := h
  have hdiv : QcrSymbols.div w =
      algebraMap (Poly K) (RatFunc K) p / (algebraMap (Poly K) (RatFunc K) f)^4 := by
    simpa only [QcrSymbols.div, partial_eq] using hw
  rw [rationalRealize_symbol, Submodule.Quotient.mk_eq_zero]
  apply (show divRange K ≤ divRange K ⊔ regularSubmodule f from le_sup_left)
  rw [mul_div_assoc, show 3 + 1 = (4 : ℕ) by decide, ← hdiv, ← nsmul_eq_mul]
  exact (divRange K).toAddSubmonoid.nsmul_mem ⟨w, rfl⟩ _

theorem kernel_ne_bot (h : ∃ g : GenericSpatialPoly, Separation.Relation genericF g) :
    genericFrameKernel ≠ ⊥ := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨v, hv, hvec⟩ := coordinates hp
  have hm : v ∈ genericFrameKernel := by
    change rationalRealize genericF genericF_ne_zero (vectorRealize genericF v) = 0
    rw [hvec]
    exact exact_zero genericF_ne_zero hp.2.2.2.2
  intro he
  rw [he, Submodule.mem_bot] at hm
  exact hv hm

end
end PfaffianCurrent.Frame
