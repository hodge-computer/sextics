import HodgeComputer.Constructions.DoubleOctic.PoleReduction

/-!
# From unrestricted rational divergence at a triple pole to a certificate

This adapts the local argument from DoubleOctic/PoleReduction (prepared
with OpenAI Codex) and the finite homogeneous extraction in
ResidueCalculus/HomogeneousField (prepared with OpenAI ChatGPT assistance
for a contribution through GitHub account `fqlx`).

Keep the whole cleared defect through the calculation. After reducing
the primitive to a double pole, its defect vanishes exactly. Replace the
denominator first modulo F³ and then up to terms of sufficiently high
degree. Neither replacement needs a normalized representative.
-/

noncomputable section
namespace CycleJet

open MvPolynomial ResidueCalculus DoubleOctic.Legal DoubleOctic.PoleReduction

namespace Endgame
variable {F A : R}

/-- Curl correction reduces the order until the primitive has only a double pole. -/
theorem double_pole {K : Type*} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (hf : Prime F) (u : I → K)
    (hu : normal (dz K) u (algebraMap R K F) = 1)
    (hreg : ∀ i, u i ∈ localRing K hf) (a : K) (ha : a ∈ localRing K hf)
    (m : ℕ) (w : I → K) (hw : ∀ i, (algebraMap R K F)^(m+2) * w i ∈ localRing K hf)
    (he : fieldDivergence (dz K) w = a / (algebraMap R K F)^3) :
    ∃ v : I → K, (∀ i, (algebraMap R K F)^2 * v i ∈ localRing K hf) ∧
      fieldDivergence (dz K) v = a / (algebraMap R K F)^3 := by
  let S := localRing K hf
  let f := algebraMap R K F
  have h0 : f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hf.ne_zero
  induction m generalizing w with
  | zero => exact ⟨w, hw, he⟩
  | succ m ih =>
    let v := fun i => f^(m+3)*w i
    let r := (fieldDivergence (dz K) v - f^m*a) / (↑(m+3 : ℕ) : K)
    have hr : r ∈ S := by
      rw [show r = _ from div_eq_mul_inv _ _]
      exact S.mul_mem (S.sub_mem (div_regular hf v hw)
        (S.mul_mem (S.pow_mem (S.algebraMap_mem _) _) ha)) (regular_inverse hf _)
    have hv : normal (dz K) v f = f * r := by
      have hm : (↑(m+3 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h₁ : fieldDivergence (dz K) v =
          f^m * a + (↑(m+3 : ℕ) : K) * f^(m+2) * normal (dz K) w f := by
        rw [power_rule (dz K) w f (m+2), he]
        change f^(m+3) * (a / f^3) + _ = _
        rw [pow_add, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ h0)]
      unfold r
      rw [h₁, add_sub_cancel_left, mul_assoc (↑(m+3 : ℕ) : K), mul_div_cancel_left₀ _ hm]
      unfold v normal
      simp only [mul_assoc, ← Finset.mul_sum, pow_succ' f (m+2)]
    refine ih (lower (dz K) w u f (m+1)) (fun i => ?_)
      ((lower_div _ (mixed K) _ _ _ _).trans he)
    rw [lower_value (dz K) w u f (m+1) hu h0 r hv, div_eq_mul_inv]
    exact S.add_mem (S.mul_mem (hreg i) hr) (S.mul_mem
      (div_regular hf _ fun j => S.sub_mem (S.mul_mem (hw i) (hreg j))
        (S.mul_mem (hreg i) (hw j))) (regular_inverse hf _))

def defect (F A D : R) (N : I → R) : R :=
  A * D^2 - 2 * (D * polynomialDirectional F N) + F * polynomialDivNum D N

/-- Clear the common denominator of minus the regular numerator of the primitive. -/
theorem clear {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (hf : Prime F) (w : I → K) (hw : ∀ i, (algebraMap R K F)^2 * w i ∈ localRing K hf)
    (he : fieldDivergence (dz K) w = algebraMap R K A / (algebraMap R K F)^3) :
    ∃ (D : R) (N : I → R), ¬ F ∣ D ∧ defect F A D N = 0 := by
  let φ := algebraMap R K
  let f := φ F
  let v := fun i => -(f^2 * w i)
  have hv (i : I) : v i ∈ localRing K hf := (localRing K hf).neg_mem (hw i)
  obtain ⟨D, N, _, hd, hc, _⟩ := common hf v 0 hv (localRing K hf).zero_mem
  refine ⟨D, N, hd, ?_⟩
  have ht (i : I) :
      φ D * φ (pderiv i (N i)) - φ (N i) * φ (pderiv i D) = φ D ^ 2 * dz K i (v i) := by
    unfold φ
    rw [← dz_map, ← dz_map, hc, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hdv : φ (polynomialDivNum D N) = φ D ^ 2 * fieldDivergence (dz K) v := by
    simp only [polynomialDivNum, polynomialDivergence, polynomialDirectional, map_mul, map_sub,
      map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [ht]
    rw [← Finset.mul_sum]
    rfl
  have hdn : φ (polynomialDirectional F N) = φ D * normal (dz K) v f := by
    unfold φ f
    simp only [polynomialDirectional, map_sum, map_mul, hc, ← dz_map, mul_assoc,
      ← Finset.mul_sum]
    rfl
  have h0 : f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hf.ne_zero
  have hdiv := div_pole (dz K) v f 1
  have hneg (i : I) : v i / f^(1+1) = -w i := by
    unfold v
    rw [neg_div, mul_div_cancel_left₀ _ (pow_ne_zero _ h0)]
  simp_rw [hneg] at hdiv
  norm_num at hdiv
  have he' : fieldDivergence (dz K) (fun i => -w i) = -(φ A / f^3) := by
    rw [← show fieldDivergence (dz K) w = φ A / f^3 from he]
    simp only [fieldDivergence, map_neg, Finset.sum_neg_distrib]
  rw [he', mul_neg, mul_div_cancel₀ _ (pow_ne_zero _ h0)] at hdiv
  apply IsFractionRing.injective R K
  change φ (defect F A D N) = φ 0
  rw [defect, map_add, map_sub, map_mul, map_pow, map_mul, map_ofNat, map_mul,
    map_mul, hdv, hdn, map_zero]
  change _ + f * _ = _
  linear_combination -(φ D)^2 * hdiv

/-- Change of denominator, keeping track of the exact error. -/
theorem replacement (D H S U : R) (N : I → R) (h : D*S = H-U) :
    defect F A H (fun i => S * N i) =
      S^2 * defect F A D N +
        (U * (A * (H + D*S) - 2 * polynomialDirectional F (fun i => S * N i)) +
          F * polynomialDivNum U (fun i => S * N i)) := by
  unfold defect
  rw [denominator_replacement_divergence D S H U N h, polynomialDirectional_scale,
    show H = D*S+U from (eq_sub_iff_add_eq.mp h).symm]
  ring

/-- Replacing a denominator modulo F³ preserves the verified congruence. -/
theorem replace_mod_cube (D H S U : R) (N : I → R) (h : D*S = H-U)
    (hU : F^3 ∣ U) (hdef : F^3 ∣ defect F A D N) :
    F^3 ∣ defect F A H (fun i => S * N i) := by
  rw [replacement D H S U N h]
  refine dvd_add (dvd_mul_of_dvd_right hdef _) (dvd_add (dvd_mul_of_dvd_left hU _) ?_)
  obtain ⟨T, rfl⟩ := hU
  let M := fun i => S * N i
  refine ⟨F*T*polynomialDivergence M - F*polynomialDirectional T M -
    3*T*polynomialDirectional F M, ?_⟩
  change F * polynomialDivNum (F^3*T) M = _
  rw [show F^3 = F*F*F by ring]
  simp only [polynomialDivNum, polynomialDirectional_mul]
  ring

/-- The initial homogeneous component commutes with taking a cube. -/
theorem cube_initial {D : R} {d : ℕ} (hD : HasOrder d D) :
    homogeneousComponent (3*d) (D^3) = (homogeneousComponent d D)^3 := by
  let h := homogeneousComponent d D
  have hh : h.IsHomogeneous d := homogeneousComponent_isHomogeneous d D
  have ho := isHomogeneous_hasOrder hh
  have h₂ : HasOrder (d+d) (h*h + h*D + D*D) :=
    ((ho.mul ho).add (ho.mul hD)).add (hD.mul hD)
  have he : homogeneousComponent (3*d) (h^3-D^3) = 0 := by
    rw [show h^3-D^3 = (h-D)*(h*h+h*D+D*D) by ring]
    exact ((order_sub_initial hD).mul h₂).component_eq_zero (by omega)
  have hh₃ : (h^3).IsHomogeneous (3*d) := by simpa only [Nat.mul_comm] using hh.pow 3
  rw [map_sub, homogeneousComponent_eq_self hh₃, sub_eq_zero] at he
  exact he.symm

/-- Choose a denominator with a legal initial term by discarding lower components
divisible by F. A three-term geometric sum makes the error divisible by F³. -/
theorem legal_initial (hF : F.IsHomogeneous 6) (hf : Prime F)
    (D : R) (N : I → R) (hd : ¬ F ∣ D) (hdef : defect F A D N = 0) :
    ∃ (d : ℕ) (H : R) (M : I → R), 0 < d ∧ HasOrder d H ∧
      ¬ F ∣ homogeneousComponent d H ∧ F^3 ∣ defect F A H M := by
  obtain ⟨i, hi⟩ := transverse hF hf.ne_zero
  obtain ⟨d, q, hdifference, horder, hlegal⟩ :=
    exists_legal_initial_representative F D hd
  let g := pderiv i F
  let S := g * finiteInverse D q 3
  let U := g * (q-D)^3
  have hS : D*S = g*q^3-U := by
    unfold S U
    rw [mul_left_comm D, finiteInverse_identity, mul_sub]
  have hU : F^3 ∣ U := by
    apply dvd_mul_of_dvd_right
    apply pow_dvd_pow_of_dvd
    simpa only [neg_sub] using (dvd_neg.mpr hdifference)
  have hlegal' : ¬ F ∣ homogeneousComponent (3*d) (q^3) := by
    rw [cube_initial horder]
    exact fun h => hlegal (hf.dvd_of_dvd_pow h)
  have hg : g.IsHomogeneous 5 := pderiv_isHomogeneous hF i
  have hH := legal_initial_mul_homogeneous hf hg hi (horder.pow 3) hlegal'
  refine ⟨5+3*d, g*q^3, fun i => S*N i, by omega, hH.1, hH.2, ?_⟩
  exact replace_mod_cube _ _ S U N hS hU (by rw [hdef]; exact dvd_zero _)

theorem component_div {d : ℕ} {H : R} (hd : 0 < d) (hH : H.IsHomogeneous d)
    (N : I → R) :
    homogeneousComponent (2*d+6) (polynomialDivNum H N) =
      polynomialDivNum H (fun i => homogeneousComponent (d+7) (N i)) := by
  have hderiv (i : I) : (pderiv i H).IsHomogeneous (d-1) := by
    apply pderiv_isHomogeneous
    have he : d-1+1 = d := by omega
    simpa only [he] using hH
  simp only [polynomialDivNum, polynomialDivergence, polynomialDirectional, map_sub, map_sum]
  rw [show 2*d+6 = d+(d+6) by omega, component_mul_homogeneous hH]
  simp only [map_sum, ← pderiv_component]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (N i), show d+(d+6) = (d-1)+(d+7) by omega,
    component_mul_homogeneous (hderiv i)]
  ring

theorem component_defect (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 12)
    {d : ℕ} {H : R} (hd : 0 < d) (hH : H.IsHomogeneous d) (M : I → R) :
    homogeneousComponent (2*d+12) (defect F A H M) =
      defect F A H (fun i => homogeneousComponent (d+7) (M i)) := by
  have hAH : (A * H^2).IsHomogeneous (2*d+12) := by
    convert hA.mul (hH.pow 2) using 1
    omega
  have hnormal : homogeneousComponent (2*d+12) (H * polynomialDirectional F M) =
      H * polynomialDirectional F (fun i => homogeneousComponent (d+7) (M i)) := by
    rw [show 2*d+12 = d+(5+(d+7)) by omega, component_mul_homogeneous hH,
      component_polynomialDirectional (show F.IsHomogeneous (5+1) from hF)]
  have hdiv : homogeneousComponent (2*d+12) (F * polynomialDivNum H M) =
      F * polynomialDivNum H (fun i => homogeneousComponent (d+7) (M i)) := by
    rw [show 2*d+12 = 6+(2*d+6) by omega, component_mul_homogeneous hF, component_div hd hH]
  simp only [defect, two_mul (H * _), map_add, map_sub, homogeneousComponent_eq_self hAH,
    hnormal, hdiv]

/-- Extract degree `deg H + 7` in the numerator. The geometric inverse has
enough terms that its error contributes only above defect degree `2*deg H + 12`. -/
theorem homogeneous (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 12) (hf : Prime F)
    (D : R) (N : I → R) (d : ℕ) (hd : 0 < d) (hD : HasOrder d D)
    (hlegal : ¬ F ∣ homogeneousComponent d D) (hdef : F^3 ∣ defect F A D N) :
    HodgeComputer.HasCertificate F 2 A := by
  let p := d+8
  let h := homogeneousComponent d D
  let H := h^p
  let U := (h-D)^p
  let S := finiteInverse D h p
  let M := fun i => S*N i
  let M' := fun i => homogeneousComponent (p*d+7) (M i)
  have hp : d+7 < p := by unfold p; omega
  have hpd : 0 < p*d := Nat.mul_pos (by omega) hd
  have hh : h.IsHomogeneous d := homogeneousComponent_isHomogeneous d D
  have hH : H.IsHomogeneous (p*d) := by
    simpa only [H, Nat.mul_comm] using hh.pow p
  have hHlegal : ¬ F ∣ H := fun hv => hlegal (hf.dvd_of_dvd_pow hv)
  have hH0 : H ≠ 0 := fun hz => hHlegal (by rw [hz]; exact dvd_zero _)
  have hU : HasOrder (p*(d+1)) U := (order_sub_initial hD).pow p
  have hDS : D*S = H-U := finiteInverse_identity D h p
  have hS : HasOrder ((p-1)*d) S := by
    have hgap : HasOrder d (h-D) := (order_sub_initial hD).mono (by omega)
    apply HasOrder.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have he : i*d + (p-1-i)*d = (p-1)*d := by
      rw [← Nat.add_mul, show i+(p-1-i) = p-1 by omega]
    rw [← he]
    exact ((isHomogeneous_hasOrder hh).pow i).mul (hgap.pow (p-1-i))
  have hM (i : I) : HasOrder ((p-1)*d) (M i) := by
    simpa only [Nat.add_zero] using hS.mul (hasOrder_zero_degree (N i))
  have hdir : HasOrder ((p-1)*d + 5) (polynomialDirectional F M) := by
    apply HasOrder.sum
    intro i _
    exact (hM i).mul (isHomogeneous_hasOrder (pderiv_isHomogeneous (n := 5) hF i))
  have hsum : HasOrder (p*d) (H+D*S) := by
    rw [hDS]
    have ho := isHomogeneous_hasOrder hH
    exact ho.add (ho.sub (hU.mono (Nat.mul_le_mul_left _ (by omega))))
  have ha : HasOrder ((p-1)*d+5)
      (A*(H+D*S)-2*polynomialDirectional F M) := by
    rw [two_mul]
    exact (((isHomogeneous_hasOrder hA).mul hsum).mono (by
      rw [Nat.sub_mul, Nat.one_mul]; omega)).sub (hdir.add hdir)
  have herror : homogeneousComponent (2*(p*d)+12)
      (U * (A * (H + D*S) - 2 * polynomialDirectional F M) +
        F * polynomialDivNum U M) = 0 := by
    rw [map_add, (hU.mul ha).component_eq_zero (by
      simp only [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]; omega),
      ((isHomogeneous_hasOrder hF).mul (order_polynomialDivNum hU hM)).component_eq_zero
        (by simp only [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]; omega), add_zero]
  have hB : F^3 ∣ homogeneousComponent (2*(p*d)+12) (defect F A H M) := by
    rw [replacement D H S U N hDS, map_add, herror, add_zero]
    exact component_dvd_of_dvd (hF.pow 3) (dvd_mul_of_dvd_right hdef _) _
  rw [component_defect hF hA hpd hH] at hB
  obtain ⟨Q, hQ⟩ := hB
  rw [HodgeComputer.HasCertificate, hF.totalDegree hf.ne_zero]
  refine ⟨H, M', Q, ⟨hf.ne_zero, hF, ?_, hH0, ?_, ?_,
    hf.irreducible.isRelPrime_iff_not_dvd.mpr hHlegal, ?_⟩⟩
  · simpa using HodgeComputer.Homogeneous.of_isHomogeneous hA
  · rw [hH.totalDegree hH0]
    exact hH
  · intro j
    rw [hH.totalDegree hH0]
    convert HodgeComputer.Homogeneous.of_isHomogeneous
      (homogeneousComponent_isHomogeneous (p*d+7) (M j)) using 1
    push_cast
    omega
  · change defect F A H M' = F^3 * Q at hQ
    simp only [defect, polynomialDirectional_eq_directional,
      polynomialDivNum_eq_divergenceNumerator] at hQ
    simpa only [HodgeComputer.defect, Nat.cast_ofNat, mul_assoc] using hQ

end Endgame

/-- A rational primitive of the triple-pole form suffices for a legal
degree-twelve certificate, with no condition on the primitive's denominator. -/
theorem certificate {F A : R} (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 12)
    (hf : Prime F) (hw : ∃ V : Fin 6 → FractionRing R,
      fieldDivergence (dz _) V =
        algebraMap R (FractionRing R) A / (algebraMap R (FractionRing R) F)^3) :
    HodgeComputer.HasCertificate F 2 A := by
  let K := FractionRing R
  obtain ⟨w, he⟩ := hw
  obtain ⟨i, hi⟩ := transverse hF hf.ne_zero
  let S := localRing K hf
  let g := algebraMap R K (pderiv i F)
  have hg : g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
    (fun h => hi (h.symm ▸ dvd_zero _))
  have hinv : g⁻¹ ∈ S :=
    ⟨1, pderiv i F, (away_iff hf _).mpr hi, by rw [map_one, one_mul]⟩
  let u := fun j => if j = i then g⁻¹ else 0
  have hu : normal (dz K) u (algebraMap R K F) = 1 := by
    simp only [normal, u, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, dz_map]
    exact inv_mul_cancel₀ hg
  have hreg (j : I) : u j ∈ S := by
    unfold u
    split
    · exact hinv
    · exact S.zero_mem
  obtain ⟨n, hn⟩ := bounded hf w
  have hn' (j : I) : (algebraMap R K F)^(n+2) * w j ∈ S := by
    rw [pow_succ', mul_assoc]
    exact S.mul_mem (S.algebraMap_mem _) (hn j)
  obtain ⟨v, hv, he'⟩ := Endgame.double_pole hf u hu hreg _ (S.algebraMap_mem A) n w hn' he
  obtain ⟨D, N, hD, hdef⟩ := Endgame.clear hf v hv he'
  obtain ⟨d, H, M, hd, hH, hlegal, hdv⟩ := Endgame.legal_initial hF hf D N hD hdef
  exact Endgame.homogeneous hF hA hf H M d hd hH hlegal hdv

end CycleJet
end
