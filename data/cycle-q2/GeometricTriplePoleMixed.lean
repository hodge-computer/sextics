import Proposal.GeometricTriplePoleTriangles
import Proposal.GeometricHomogeneousDoublePolePair
import Proposal.GeometricWeightedCechEdges

/-! # The conormal calculation for the edge-to-triangle equation of the triple-pole residue -/

noncomputable section
namespace CycleQ2TriplePoleMixed
open MvPolynomial CycleQ2WeightedHorizontal HodgeComputer.CechDeRham
variable {A I : Type} [CommRing A]

/-- The local coefficient of the oriented two-form on the (i,j) gradient overlap.
Here F₂ is the Hessian of F and dB the gradient of the numerator. -/
def edgeCoefficient (b : A) (dB u : I → A) (F₂ : I → I → A) (i j : I) : A :=
  u i * u j * ((u i * dB i - b * u i^2 * F₂ i i) +
    (u j * dB j - b * u j^2 * F₂ j j) - b * u i * u j * F₂ i j)

/-- Coefficient of dx_a in the differential of B/(F_i F_j F_k). -/
def trianglePartial (b : A) (dB u : I → A) (F₂ : I → I → A) (i j k a : I) : A :=
  u i * u j * u k * (dB a - b * (u i * F₂ a i + u j * F₂ a j + u k * F₂ a k))

/-- Common multiplier of the three components of the conormal of F. -/
def conormalCoefficient (b : A) (dB u : I → A) (F₂ : I → I → A) (i j k : I) : A :=
  u i * u j * u k *
    ((u i * dB i - b * u i^2 * F₂ i i) + (u j * dB j - b * u j^2 * F₂ j j) +
      (u k * dB k - b * u k^2 * F₂ k k) -
      b * (u i * u j * F₂ i j + u i * u k * F₂ i k + u j * u k * F₂ j k))

/-- The three normal coefficients of the mixed Čech/de Rham differential are one
multiple of the gradient, with no hypothesis on B. -/
theorem coefficient_identity (b : A) (dB u F₁ : I → A) (F₂ : I → I → A)
    (hsym : ∀ s t, F₂ s t = F₂ t s) (i j k : I)
    (hi : u i * F₁ i = 1) (hj : u j * F₁ j = 1) (hk : u k * F₁ k = 1) :
    let d := trianglePartial b dB u F₂ i j k
    let q := edgeCoefficient b dB u F₂
    let c := conormalCoefficient b dB u F₂ i j k
    d i + q j k = c * F₁ i ∧ d j + q i k = c * F₁ j ∧ d k + q i j = c * F₁ k := by
  dsimp only
  let e := (u i * dB i - b * u i^2 * F₂ i i) + (u j * dB j - b * u j^2 * F₂ j j) +
    (u k * dB k - b * u k^2 * F₂ k k) -
    b * (u i * u j * F₂ i j + u i * u k * F₂ i k + u j * u k * F₂ j k)
  change _ = u i * u j * u k * e * F₁ i ∧ _ = u i * u j * u k * e * F₁ j ∧
    _ = u i * u j * u k * e * F₁ k
  have h₀ : u i * u j * u k * e * F₁ i = u j * u k * e := by
    calc
      _ = (u j * u k * e) * (u i * F₁ i) := by ring
      _ = _ := by rw [hi, mul_one]
  have h₁ : u i * u j * u k * e * F₁ j = u i * u k * e := by
    calc
      _ = (u i * u k * e) * (u j * F₁ j) := by ring
      _ = _ := by rw [hj, mul_one]
  have h₂ : u i * u j * u k * e * F₁ k = u i * u j * e := by
    calc
      _ = (u i * u j * e) * (u k * F₁ k) := by ring
      _ = _ := by rw [hk, mul_one]
  rw [h₀,h₁,h₂]
  unfold trianglePartial edgeCoefficient e
  rw [hsym j i, hsym k i, hsym k j]
  exact ⟨by ring, by ring, by ring⟩

variable {K : Type} [Field K] [Algebra K A] [Fintype I]

/-- In the ordered homogeneous coordinate frame, the alternating Čech edge sum
plus the triple-section derivative's coordinate sum vanishes. This uses the
actual homogeneous evaluation and Kähler forms on the hypersurface ring. -/
theorem conormal_sum (w : I → ℕ) {d : ℕ} (e : Fin 5 ≃ I)
    (φ : MvPolynomial I K →ₐ[K] A) (f p : MvPolynomial I K)
    (hf : f.IsWeightedHomogeneous w d) (hf₀ : φ f = 0) (u : I → A)
    (hi : u (e 0) * φ (pderiv (e 0) f) = 1)
    (hj : u (e 1) * φ (pderiv (e 1) f) = 1)
    (hk : u (e 2) * φ (pderiv (e 2) f) = 1) :
    let H := fun a => chartForm K w (fun n => φ (X n)) a [e 3,e 4]
    let B₁ := fun a => φ (pderiv a p)
    let F₂ := fun a b => φ (pderiv a (pderiv b f))
    let c := trianglePartial (φ p) B₁ u F₂ (e 0) (e 1) (e 2)
    let q := edgeCoefficient (φ p) B₁ u F₂
    (∑ a, c a • H a) + q (e 1) (e 2) • H (e 0) +
      q (e 0) (e 2) • H (e 1) + q (e 0) (e 1) • H (e 2) = 0 := by
  classical
  intro H B₁ F₂ c q
  let F₁ := fun a => φ (pderiv a f)
  let l := conormalCoefficient (φ p) B₁ u F₂ (e 0) (e 1) (e 2)
  obtain ⟨h₀,h₁,h₂⟩ := coefficient_identity (φ p) B₁ u F₁ F₂
    (fun a b => congrArg φ (pderiv_comm a b f)) (e 0) (e 1) (e 2) hi hj hk
  change c (e 0) + q (e 1) (e 2) = l * F₁ (e 0) at h₀
  change c (e 1) + q (e 0) (e 2) = l * F₁ (e 1) at h₁
  change c (e 2) + q (e 0) (e 1) = l * F₁ (e 2) at h₂
  have hz : ∑ t : Fin 5, F₁ (e t) • H (e t) = 0 :=
    (e.sum_comp (fun a => F₁ a • H a)).trans (polynomial_conormal_sum w φ f hf hf₀ _)
  have hr : H (e 3) = 0 ∧ H (e 4) = 0 := chartForm_repeat K w _ _ _
  have h := congrArg (fun ω => l • ω) hz
  rw [← e.sum_comp (fun a => c a • H a)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hr.1, hr.2, smul_zero, add_zero] at h ⊢
  simp only [smul_add, smul_smul, ← h₀, ← h₁, ← h₂, add_smul] at h
  convert h using 1
  abel

end CycleQ2TriplePoleMixed
#print axioms CycleQ2TriplePoleMixed.coefficient_identity
#print axioms CycleQ2TriplePoleMixed.conormal_sum

end

noncomputable section
namespace CycleQ2TriplePoleMixed
open MvPolynomial HodgeComputer.CechDeRham KaehlerDifferential

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A] [Fintype I]

private theorem partial_sum {M : Type} [AddCommGroup M] [Module A M]
    (b : A) (dB u : I → A) (F₂ : I → I → A) (i j k : I) (v : I → M) :
    ∑ a, trianglePartial b dB u F₂ i j k a • v a =
      (u i * u j * u k) • ((∑ a, dB a • v a) - b •
        (u i • (∑ a, F₂ a i • v a) + u j • (∑ a, F₂ a j • v a) +
          u k • (∑ a, F₂ a k • v a))) := by
  simp only [trianglePartial, smul_sub, sub_smul, smul_add, add_smul, mul_smul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum]

private theorem polynomialDifferential (φ : MvPolynomial I K →ₐ[K] A) (p : MvPolynomial I K) :
    (∑ a, φ (pderiv a p) • D K A (φ (X a))) = D K A (φ p) := by
  have h := (mvPolynomialBasis K I).sum_repr (D K _ p)
  simpa only [mvPolynomialBasis_repr_apply, mvPolynomialBasis_apply, map_sum, kaehlerMap_smul,
    kaehlerMap_D] using congrArg (kaehlerMap φ) h

/-- The displayed triangle partials are the actual Kähler differential of the
normalized coefficient on any algebra carrying the three inverse gradients. -/
theorem trianglePartial_differential (φ : MvPolynomial I K →ₐ[K] A) (f p : MvPolynomial I K)
    (u : I → A) (i j k : I) (hi : u i * φ (pderiv i f) = 1)
    (hj : u j * φ (pderiv j f) = 1) (hk : u k * φ (pderiv k f) = 1) :
    D K A (φ p * u i * u j * u k) = ∑ a, trianglePartial (φ p)
      (fun a => φ (pderiv a p)) u (fun a b => φ (pderiv a (pderiv b f))) i j k a • D K A (φ (X a)) := by
  rw [partial_sum, polynomialDifferential φ p, polynomialDifferential φ (pderiv i f),
    polynomialDifferential φ (pderiv j f), polynomialDifferential φ (pderiv k f)]
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
    (D K A).leibniz_of_mul_eq_one hi, (D K A).leibniz_of_mul_eq_one hj,
    (D K A).leibniz_of_mul_eq_one hk]
  module

private theorem polynomialEuler (w : I → ℕ) (φ : MvPolynomial I K →ₐ[K] A)
    (p : MvPolynomial I K) {d : ℕ} (hp : p.IsWeightedHomogeneous w d) :
    (∑ a, φ (pderiv a p) • ((w a : A) * φ (X a))) = d * φ p := by
  have h := congrArg φ hp.sum_weight_X_mul_pderiv
  simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm, nsmul_eq_mul] using h

/-- A weight-twelve numerator divided by three normal derivatives has
weight minus the sum of the two complementary weights. -/
theorem trianglePartial_euler (w : I → ℕ) (φ : MvPolynomial I K →ₐ[K] A)
    (f p : MvPolynomial I K) (hf : f.IsWeightedHomogeneous w 6)
    (hp : p.IsWeightedHomogeneous w 12) (e : Fin 5 ≃ I)
    (hw : w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) = 6) (u : I → A)
    (hi : u (e 0) * φ (pderiv (e 0) f) = 1) (hj : u (e 1) * φ (pderiv (e 1) f) = 1)
    (hk : u (e 2) * φ (pderiv (e 2) f) = 1) :
    (∑ a, trianglePartial (φ p) (fun a => φ (pderiv a p)) u (fun a b => φ (pderiv a (pderiv b f)))
      (e 0) (e 1) (e 2) a * ((w a : A) * φ (X a))) =
      -((w (e 3) : A) + w (e 4)) * (φ p * u (e 0) * u (e 1) * u (e 2)) := by
  have deg (t : Fin 5) (ht : w (e t) ≤ 6) : 6 - w (e t) + w (e t) = 6 := Nat.sub_add_cancel ht
  have h₀ := hf.pderiv (i := e 0) (deg 0 (by omega))
  have h₁ := hf.pderiv (i := e 1) (deg 1 (by omega))
  have h₂ := hf.pderiv (i := e 2) (deg 2 (by omega))
  have hs : (12 : A) + ((w (e 3) : A) + w (e 4)) =
      ((6-w (e 0) : ℕ) : A) + ((6-w (e 1) : ℕ) : A) + ((6-w (e 2) : ℕ) : A) := by
    have hn : 12 + (w (e 3) + w (e 4)) =
        (6-w (e 0)) + (6-w (e 1)) + (6-w (e 2)) := by omega
    simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : A)) hn
  change (∑ a, trianglePartial (φ p) (fun a => φ (pderiv a p)) u
    (fun a b => φ (pderiv a (pderiv b f))) (e 0) (e 1) (e 2) a • ((w a : A) * φ (X a))) = _
  rw [partial_sum, polynomialEuler w φ p hp, polynomialEuler w φ _ h₀, polynomialEuler w φ _ h₁,
    polynomialEuler w φ _ h₂]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  have uv (z y m : A) (hz : z*y=1) : z * (m * y) = m := by rw [mul_left_comm,hz,mul_one]
  rw [uv _ _ _ hi,uv _ _ _ hj,uv _ _ _ hk]
  linear_combination (φ p * u (e 0) * u (e 1) * u (e 2)) * hs

end CycleQ2TriplePoleMixed
#print axioms CycleQ2TriplePoleMixed.trianglePartial_differential
#print axioms CycleQ2TriplePoleMixed.trianglePartial_euler

end

noncomputable section
namespace CycleQ2TriplePoleMixed
open HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2WeightedHorizontal (chartForm horizontal wedge)

universe u
variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {I : Type*} [Fintype I]

private theorem d_smul (a : A) (v : DeRhamAlg k A) :
    deRhamTotalDiff k A (a • v) =
      ExteriorAlgebra.ι A (D k A a) * v + a • deRhamTotalDiff k A v := by
  simp only [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes]

/-- A coefficient derivative expressed in the coordinate differentials becomes a
sum of Euler-contracted two-forms when its scalar has the opposite complementary
weight. The negative sign is the sign of three contractions through the Euler field. -/
theorem differential_triangle (w : I → ℕ) (x c : I → A) (C : A) (l m : I)
    (hd : D k A C = ∑ i, c i • D k A (x i))
    (he : ∑ i, c i * ((w i : A) * x i) = -((w l : A) + w m) * C) :
    deRhamDiff k A 1 (-(C • chartForm k w x l [m])) =
      ∑ i, c i • chartForm k w x i [l,m] := by
  let E := fun i => (w i : A) * x i
  let d := fun i => D k A (x i)
  let v := wedge (A := A) d [l,m]
  let h := horizontal E d [l,m]
  have dh : deRhamTotalDiff k A h = ((w l : A) + w m) • v := by
    simpa only [h,v,E,d,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_add]
      using CycleQ2HomogeneousDoublePolePair.d_horizontal (k := k) w x [l,m]
  have hc : (∑ i, c i * E i) = -((w l : A) + w m) * C := he
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
  change deRhamTotalDiff k A (-(C • h)) = ∑ i, c i • (E i • v - ExteriorAlgebra.ι A (d i) * h)
  rw [map_neg, d_smul, dh]
  simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, hc,
    ← smul_mul_assoc, ← map_smul, ← Finset.sum_mul, ← map_sum]
  rw [← hd]
  rw [neg_mul, mul_comm ((w l : A) + w m) C, neg_smul]
  abel

end CycleQ2TriplePoleMixed

#print axioms CycleQ2TriplePoleMixed.differential_triangle

end

noncomputable section
namespace CycleQ2TriplePoleMixed
open MvPolynomial CycleQ2WeightedHorizontal HodgeComputer.CechDeRham
variable {I A K : Type} [Field K] [CommRing A] [Algebra K A] [Fintype I]

/-- The mixed equation in ordered homogeneous coordinates on the hypersurface:
the three oriented edge terms plus the differential of the triangle vanish. -/
theorem ordered_mixed (w : I → ℕ) (φ : MvPolynomial I K →ₐ[K] A)
    (f p : MvPolynomial I K) (hf : f.IsWeightedHomogeneous w 6) (hp : p.IsWeightedHomogeneous w 12)
    (hf₀ : φ f = 0) (e : Fin 5 ≃ I)
    (hw : w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) = 6) (u : I → A)
    (hi : u (e 0) * φ (pderiv (e 0) f) = 1) (hj : u (e 1) * φ (pderiv (e 1) f) = 1)
    (hk : u (e 2) * φ (pderiv (e 2) f) = 1) :
    let x := fun n => φ (X n)
    let H := fun t => chartForm K w x (e t) [e 3, e 4]
    let q := edgeCoefficient (φ p) (fun a => φ (pderiv a p)) u (fun a b => φ (pderiv a (pderiv b f)))
    q (e 1) (e 2) • H 0 + q (e 0) (e 2) • H 1 + q (e 0) (e 1) • H 2 +
      deRhamDiff K A 1 (-( (φ p * u (e 0) * u (e 1) * u (e 2)) • chartForm K w x (e 3) [e 4])) = 0 := by
  intro x H q
  let c := trianglePartial (φ p) (fun a => φ (pderiv a p)) u
    (fun a b => φ (pderiv a (pderiv b f))) (e 0) (e 1) (e 2)
  let C := φ p * u (e 0) * u (e 1) * u (e 2)
  let S := ∑ a, c a • chartForm K w x a [e 3,e 4]
  have hd : deRhamDiff K A 1 (-(C • chartForm K w x (e 3) [e 4])) = S :=
    differential_triangle (k := K) w x c C (e 3) (e 4)
      (trianglePartial_differential φ f p u (e 0) (e 1) (e 2) hi hj hk)
      (trianglePartial_euler w φ f p hf hp e hw u hi hj hk)
  rw [hd]
  have h : S + q (e 1) (e 2) • H 0 + q (e 0) (e 2) • H 1 + q (e 0) (e 1) • H 2 = 0 :=
    conormal_sum w e φ f p hf hf₀ u hi hj hk
  rw [add_comm _ S, ← add_assoc, ← add_assoc]
  exact h

end CycleQ2TriplePoleMixed
#print axioms CycleQ2TriplePoleMixed.ordered_mixed
end

noncomputable section
namespace CycleQ2TriplePoleMixed
open MvPolynomial CycleQ2WeightedHorizontal HodgeComputer.CechDeRham
open CycleQ2WeightedCechEdges (bracket)
open CycleQ2WeightedEdgeOrientation (I edge signed tripleOrder tripleOdd triangle_on_order)
open CycleQ2TriplePoleTriangles (triangleForm triangleForm_repeat triangleForm_on_order)
variable (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]

/-- The normalized triple-pole two-form on the ordered pair of gradient opens. -/
def poleThreeEdge (w : I → ℕ) (φ : MvPolynomial I K →ₐ[K] A) (f p : MvPolynomial I K)
    (u : I → A) (i j : I) : deRhamModule K A 2 :=
  edgeCoefficient (φ p) (fun a => φ (pderiv a p)) u (fun a b => φ (pderiv a (pderiv b f))) i j •
    edge (bracket K w (fun t => φ (X t))) i j

theorem poleThreeEdge_swap (w : I → ℕ) (φ : MvPolynomial I K →ₐ[K] A)
    (f p : MvPolynomial I K) (u : I → A) (i j : I) :
    poleThreeEdge K w φ f p u i j = -poleThreeEdge K w φ f p u j i := by
  rw [poleThreeEdge,poleThreeEdge,CycleQ2WeightedEdgeOrientation.edge_swap _ i j, smul_neg]
  congr 2
  simp only [edgeCoefficient,pderiv_comm j i f]
  ring

/-- On any ordered triple of homogeneous gradient opens, the Čech differential of the
actual triple-pole edges plus the de Rham differential of the actual triangle is zero. -/
theorem mixed (w : I → ℕ) (φ : MvPolynomial I K →ₐ[K] A) (f p : MvPolynomial I K)
    (hf : f.IsWeightedHomogeneous w 6) (hp : p.IsWeightedHomogeneous w 12)
    (hf₀ : φ f = 0) (hw : ∑ a, w a = 6) (u : I → A) (i j k : I)
    (hi : u i * φ (pderiv i f) = 1) (hj : u j * φ (pderiv j f) = 1)
    (hk : u k * φ (pderiv k f) = 1) :
    poleThreeEdge K w φ f p u j k - poleThreeEdge K w φ f p u i k + poleThreeEdge K w φ f p u i j +
      deRhamDiff K A 1 (triangleForm K w (fun t => φ (X t)) u (φ p) i j k) = 0 := by
  let x := fun t => φ (X t)
  change _ - _ + _ + deRhamDiff K A 1 (triangleForm K w x u (φ p) i j k) = 0
  have deg (a : I) : poleThreeEdge K w φ f p u a a = 0 := by simp [poleThreeEdge]
  by_cases hij : i = j
  · subst j
    simp [(triangleForm_repeat K w x u (φ p) i k).1,deg]
  by_cases hjk : j = k
  · subst k
    simp [(triangleForm_repeat K w x u (φ p) j i).2.2,deg]
  by_cases hik : i = k
  · subst k
    rw [(triangleForm_repeat K w x u (φ p) i j).2.1, deg, map_zero, sub_zero, add_zero,
      poleThreeEdge_swap K w φ f p u j i, neg_add_cancel]
  let H := bracket K w x
  obtain ⟨he,h₀,h₁,h₂⟩ := triangle_on_order H (fun a b c => (edge_swap K w x a b c).1)
    (fun a b c => (edge_swap K w x a b c).2) i j k hij hik hjk
  let e := Equiv.ofBijective (tripleOrder i j k) he
  have wt : w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) = 6 := by
    simpa only [Fin.sum_univ_succ,Fin.reduceSucc,Fin.sum_univ_zero,add_zero,add_assoc] using
      (e.sum_comp w).trans hw
  have h := ordered_mixed w φ f p hf hp hf₀ e wt u hi hj hk
  let q := edgeCoefficient (φ p) (fun a => φ (pderiv a p)) u (fun a b => φ (pderiv a (pderiv b f)))
  change q j k • H i (e 3) (e 4) + q i k • H j (e 3) (e 4) + q i j • H k (e 3) (e 4) +
    deRhamDiff K A 1 (-((φ p * u i * u j * u k) • chartForm K w x (e 3) [e 4])) = 0 at h
  have he₃ : e 3 = tripleOrder i j k 3 := rfl
  have he₄ : e 4 = tripleOrder i j k 4 := rfl
  rw [he₃,he₄] at h
  change q j k • edge H j k - q i k • edge H i k + q i j • edge H i j + _ = 0
  have hneg := congrArg (fun z : deRhamModule K A 2 => q i k • z) h₁
  simp only [smul_neg] at hneg
  rw [sub_eq_add_neg, h₀,hneg,h₂,triangleForm_on_order K w x u (φ p) i j k hij hik hjk]
  cases hs : tripleOdd i j k
  · simpa only [signed, Bool.false_eq_true, ite_false, smul_neg] using h
  · simpa only [signed, ite_true, neg_neg, smul_neg, map_neg, neg_add, neg_zero] using congrArg Neg.neg h

end CycleQ2TriplePoleMixed
#print axioms CycleQ2TriplePoleMixed.mixed
end

/-! # Weighted chart transport for triple-pole edge two-forms -/

noncomputable section
namespace CycleQ2TriplePoleMixed
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2DoublePoleWeights (sexticWeight scale scaleInverse eval_scale)
open CycleQ2WeightedCechEdges (edgeForm edgeForm_map gradientInverse_changeFrame)
open CycleQ2WeightedEdgeOrientation (edge signed edgeOdd complement)
open CycleQ2WeightedHorizontal (chartForm chartForm_rescale)

variable {A : Type} [CommRing A]

private theorem cancelPower (z : Aˣ) {p n m : ℕ} (h : p = n + m) :
    (z : A)^p * (↑z⁻¹ : A)^n = (z : A)^m := by
  rw [h, pow_add, mul_right_comm, ← mul_pow, z.mul_inv, one_pow, one_mul]

variable {K : Type} [Field K] [Algebra K A]

/-- The effective weight-six numerator of the normalized triple-pole edge. -/
def edgeNumerator (x u : Fin 5 → A) (f p : MvPolynomial (Fin 5) K) (i j : Fin 5) : A :=
  let t := fun a => u a * aeval x (pderiv a p) -
    aeval x p * (u a)^2 * aeval x (pderiv a (pderiv a f))
  t i + t j - aeval x p * u i * u j * aeval x (pderiv i (pderiv j f))

private theorem eval_first (z : Aˣ) (x u : Fin 5 → A) (p : MvPolynomial (Fin 5) K)
    (hp : p.IsWeightedHomogeneous sexticWeight 12) (i : Fin 5) :
    scaleInverse z (6 - sexticWeight i) (u i) *
        aeval (scale sexticWeight (z : A) x) (pderiv i p) =
      (z : A)^6 * (u i * aeval x (pderiv i p)) := by
  have h : ∀ a, sexticWeight a ≤ 6 := by decide
  have h₁ : 12 - sexticWeight i + sexticWeight i = 12 := by have := h i; omega
  have hz := cancelPower z (show 12 - sexticWeight i = (6 - sexticWeight i) + 6 by have := h i; omega)
  rw [eval_scale (hp.pderiv h₁)]
  unfold scaleInverse
  calc
    _ = ((z : A)^(12 - sexticWeight i) * (↑z⁻¹ : A)^(6 - sexticWeight i)) *
        (u i * aeval x (pderiv i p)) := by ring
    _ = _ := by rw [hz]

private theorem eval_second (z : Aˣ) (x u : Fin 5 → A) (f p : MvPolynomial (Fin 5) K)
    (hf : f.IsWeightedHomogeneous sexticWeight 6) (hp : p.IsWeightedHomogeneous sexticWeight 12)
    (i j : Fin 5) :
    aeval (scale sexticWeight (z : A) x) p * scaleInverse z (6 - sexticWeight i) (u i) *
        scaleInverse z (6 - sexticWeight j) (u j) *
        aeval (scale sexticWeight (z : A) x) (pderiv i (pderiv j f)) =
      (z : A)^6 * (aeval x p * u i * u j * aeval x (pderiv i (pderiv j f))) := by
  have hw : ∀ a b, sexticWeight a + sexticWeight b ≤ 6 := by decide
  have hij := hw i j
  have hj : 6 - sexticWeight j + sexticWeight j = 6 := by omega
  have h₂ : 6 - sexticWeight j - sexticWeight i + sexticWeight i = 6 - sexticWeight j := by omega
  let m := 6 - sexticWeight i
  let n := 6 - sexticWeight j
  let d := 6 - sexticWeight j - sexticWeight i
  have hd : 12+d = (m+n)+6 := by dsimp [d,m,n]; omega
  have h := cancelPower z hd
  rw [pow_add, pow_add (↑z⁻¹ : A)] at h
  rw [eval_scale hp, eval_scale ((hf.pderiv hj).pderiv h₂)]
  unfold scaleInverse
  calc
    _ = (((z : A)^12 * (z : A)^d) * ((↑z⁻¹ : A)^m * (↑z⁻¹ : A)^n)) *
        (aeval x p * u i * u j * aeval x (pderiv i (pderiv j f))) := by dsimp [d,m,n]; ring
    _ = _ := by rw [h]

/-- The numerator in the pair (i,j) has weight six in any normal frame. -/
theorem edgeNumerator_rescale (z : Aˣ) (x u : Fin 5 → A) (f p : MvPolynomial (Fin 5) K)
    (hf : f.IsWeightedHomogeneous sexticWeight 6) (hp : p.IsWeightedHomogeneous sexticWeight 12)
    (i j : Fin 5) :
    edgeNumerator (scale sexticWeight (z : A) x)
      (fun a => scaleInverse z (6 - sexticWeight a) (u a)) f p i j =
      (z : A)^6 * edgeNumerator x u f p i j := by
  have diag (a : Fin 5) :
      aeval (scale sexticWeight (z : A) x) p * (scaleInverse z (6 - sexticWeight a) (u a))^2 *
        aeval (scale sexticWeight (z : A) x) (pderiv a (pderiv a f)) =
        (z : A)^6 * (aeval x p * (u a)^2 * aeval x (pderiv a (pderiv a f))) := by
    simpa only [pow_two, ← mul_assoc] using eval_second z x u f p hf hp a a
  unfold edgeNumerator
  simp only [eval_first z x u p hp, diag, eval_second z x u f p hf hp]
  ring

/-- The ordinary oriented two-form on an ordered pair of normal charts. -/
def weightedEdge (K : Type) [Field K] [Algebra K A] (x u : Fin 5 → A)
    (f p : MvPolynomial (Fin 5) K) (i j : Fin 5) : deRhamModule K A 2 :=
  edgeForm K sexticWeight x u (edgeNumerator x u f p i j) i j

private theorem oriented_weight (z : Aˣ) (x u : Fin 5 → A) (q : A) (i j : Fin 5) :
    edgeForm K sexticWeight (scale sexticWeight (z : A) x)
      (fun a => scaleInverse z (6 - sexticWeight a) (u a)) ((z : A)^6 * q) i j =
      edgeForm K sexticWeight x u q i j := by
  by_cases hij : i = j
  · subst j; simp
  let v := complement i j
  have hc : ∀ a b : Fin 5, a ≠ b → let s := complement a b
      ([s 0,s 1,s 2].map sexticWeight).sum = 6 - sexticWeight a - sexticWeight b := by decide
  have hw : ∀ a b, sexticWeight a + sexticWeight b ≤ 6 := by decide
  have hij' := hw i j
  have hdeg : 6 + (6 - sexticWeight i - sexticWeight j) = ((6-sexticWeight i)+(6-sexticWeight j))+0 := by omega
  have hz := cancelPower z hdeg
  rw [pow_add, pow_add (↑z⁻¹ : A), pow_zero] at hz
  have h : (((z : A)^6 * q) * scaleInverse z (6-sexticWeight i) (u i) *
      scaleInverse z (6-sexticWeight j) (u j)) •
        chartForm K sexticWeight (scale sexticWeight (z : A) x) (v 0) [v 1,v 2] =
      (q * u i * u j) • chartForm K sexticWeight x (v 0) [v 1,v 2] := by
    unfold scale
    rw [chartForm_rescale,hc i j hij,smul_smul]
    apply congrArg (· • _)
    unfold scaleInverse
    calc
      _ = (((z : A)^6 * (z : A)^(6-sexticWeight i-sexticWeight j)) *
        ((↑z⁻¹ : A)^(6-sexticWeight i) * (↑z⁻¹ : A)^(6-sexticWeight j))) * (q*u i*u j) := by ring
      _ = _ := by rw [hz,one_mul]
  simp only [edgeForm, edge, ite_eq_right hij]
  change _ • signed (edgeOdd i j) (chartForm K _ _ (v 0) [v 1,v 2]) =
    _ • signed (edgeOdd i j) (chartForm K _ _ (v 0) [v 1,v 2])
  cases edgeOdd i j with
  | false => exact h
  | true => simpa only [signed,ite_true,smul_neg] using congrArg Neg.neg h

/-- The signed homogeneous edge form descends through arbitrary nonconstant chart changes. -/
theorem weightedEdge_changeFrame {B : Type} [CommRing B] [Algebra K B]
    (g : A →ₐ[K] B) (z : Bˣ) (x u : Fin 5 → A) (y v : Fin 5 → B)
    (hxy : g ∘ x = scale sexticWeight (z : B) y) (f p : MvPolynomial (Fin 5) K)
    (hf : f.IsWeightedHomogeneous sexticWeight 6) (hp : p.IsWeightedHomogeneous sexticWeight 12)
    (i j : Fin 5) (hi : u i * aeval x (pderiv i f) = 1) (hj : u j * aeval x (pderiv j f) = 1)
    (hi' : v i * aeval y (pderiv i f) = 1) (hj' : v j * aeval y (pderiv j f) = 1) :
    deRhamMap g 2 (weightedEdge K x u f p i j) = weightedEdge K y v f p i j := by
  let u' := fun a => scaleInverse z (6-sexticWeight a) (v a)
  have ui : g (u i) = u' i := gradientInverse_changeFrame K g z x y hxy f hf i _ _ hi hi'
  have uj : g (u j) = u' j := gradientInverse_changeFrame K g z x y hxy f hf j _ _ hj hj'
  have hcoord : (fun a => g (x a)) = scale sexticWeight (z : B) y := hxy
  have hq : g (edgeNumerator x u f p i j) = (z : B)^6 * edgeNumerator y v f p i j := by
    rw [← edgeNumerator_rescale z y v f p hf hp i j]
    simp only [edgeNumerator,map_mul,map_add,map_sub,map_pow,comp_aeval_apply,hcoord,ui,uj,u']
  unfold weightedEdge
  rw [edgeForm_map,hq,hxy,← oriented_weight (K := K) z y v (edgeNumerator y v f p i j) i j]
  simp only [edgeForm,Function.comp_apply,ui,uj,u']

end CycleQ2TriplePoleMixed
#print axioms CycleQ2TriplePoleMixed.edgeNumerator_rescale
#print axioms CycleQ2TriplePoleMixed.weightedEdge_changeFrame
end
