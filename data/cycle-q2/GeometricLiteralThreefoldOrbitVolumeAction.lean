import Proposal.GeometricLiteralThreefoldTestEdges
import Proposal.GeometricLiteralThreefoldOrbitActionCharts
import Proposal.GeometricLiteralThreefoldOrbitLiftJet

/-!
# The cyclic character of the threefold residue volume

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The determinant in the shifted coordinate of the fixed threefold

The first affine coordinate is the shifted weight-two variable. Its differential
can have off-diagonal entries, while each of the three remaining coordinate
differentials is scaled. Expansion along the first row computes the determinant.
The equation differential then identifies the change in the hypersurface
residue, using all four Jacobian pivots.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldOrbitVolume

open Module MvPolynomial CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralThreefoldResidueFrame
  CycleQ2LiteralThreefoldResidueMinors CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldResidueGluing CycleQ2LiteralThreefoldChartVolume
  CycleQ2ExteriorSectionNaturality
open scoped TensorProduct

private def basis (i : Fin 4) : Basis (Fin 4) (T i) (T i ⊗[P] KaehlerDifferential ℂ P) :=
  ((KaehlerDifferential.mvPolynomialBasis ℂ (Option (Fin 3))).baseChange (T i)).reindex coordIndex.symm

private def column (i : Fin 4) (p : P) : T i ⊗[P] KaehlerDifferential ℂ P :=
  (1 : T i) ⊗ₜ[P] KaehlerDifferential.D ℂ P p

private theorem basis_apply (i j : Fin 4) : basis i j = column i (X (coordIndex j)) := by
  simp only [basis, Basis.reindex_apply, Equiv.symm_symm, Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, column]

private theorem column_repr (i j : Fin 4) (p : P) :
    (basis i).repr (column i p) j = algebraMap P (T i) (pderiv (coordIndex j) p) := by
  simp only [basis, column, Basis.repr_reindex_apply, Equiv.symm_symm,
    Basis.baseChange_repr_tmul, KaehlerDifferential.mvPolynomialBasis_repr_apply,
    Algebra.smul_def, mul_one]

private theorem column_det (i : Fin 4) (y : Option (Fin 3) → P) (d : ℂ) (s : Fin 3 → ℂ)
    (h₀ : pderiv none (y none) = C d) (h : ∀ k, y (some k) = C (s k) * X (some k)) :
    (basis i).det (fun j => column i (y (coordIndex j))) =
      algebraMap ℂ (T i) (d * ∏ k, s k) := by
  let m := (basis i).toMatrix (fun j => column i (y (coordIndex j)))
  have hz (j : Fin 3) : m 0 j.succ = 0 := by
    simp [m, Basis.toMatrix_apply, column_repr, coordIndex, h, pderiv_X]
  have h00 : m 0 0 = algebraMap ℂ (T i) d := by
    change (basis i).repr (column i (y none)) 0 = _
    rw [column_repr]
    exact congrArg (algebraMap P (T i)) h₀
  have hdiag (j k : Fin 3) :
      m j.succ k.succ = if j = k then algebraMap ℂ (T i) (s k) else 0 := by
    by_cases he : j = k
    · subst k
      simp [m, Basis.toMatrix_apply, column_repr, coordIndex, h, pderiv_X]
      rfl
    · simp [m, Basis.toMatrix_apply, column_repr, coordIndex, h, pderiv_X, he, Ne.symm he]
  change m.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, hz, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, h00, Matrix.submatrix_apply,
    Fin.succAbove_zero, Matrix.det_fin_three, hdiag, Fin.prod_univ_three, map_mul]
  simp

private abbrev mk (i : Fin 4) := Ideal.Quotient.mkₐ ℂ (fixedIdeal i)

theorem chartVolume_triangular (i : Fin 4) (a : P →ₐ[ℂ] P) (f : T i →ₐ[ℂ] T i)
    (hf : ∀ p, f (mk i p) = mk i (a p)) (heq : a (seedF i) = seedF i)
    (d : ℂ) (s : Fin 3 → ℂ) (h₀ : pderiv none (a (X none)) = C d)
    (h : ∀ k, a (X (some k)) = C (s k) * X (some k)) :
    exteriorDifferentialMap f 3 (chartVolume i) =
      algebraMap ℂ (T i) (d * ∏ k, s k) • chartVolume i := by
  let y := fun k => a (X k)
  let x := fun k : Option (Fin 3) => (X k : P)
  have hy : aeval y = a := by
    apply MvPolynomial.algHom_ext
    intro k
    exact aeval_X y k
  have hx : aeval x = AlgHom.id ℂ P := by
    apply MvPolynomial.algHom_ext
    intro k
    exact aeval_X x k
  have hzero : mk i (seedF i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hzy : algebraMap P (T i) (aeval y (seedF i)) = 0 := by rw [hy, heq]; exact hzero
  have hzx : algebraMap P (T i) (aeval x (seedF i)) = 0 := by rw [hx]; exact hzero
  have hfy : chartMapAlgHom (T i) i y hzy = f := by
    ext t
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective t
    change mk i (aeval y p) = f (mk i p)
    rw [hy, hf]
  have hfx : chartMapAlgHom (T i) i x hzx = AlgHom.id ℂ (T i) := by
    ext t
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective t
    change mk i (aeval x p) = mk i p
    rw [hx]
    rfl
  let b := basis i
  let v := fun j => column i (y (coordIndex j))
  let q := KaehlerDifferential.mapBaseChange ℂ P (T i)
  have hxq : q ∘ b = coordinateForm i (AlgHom.id ℂ (T i)) := by
    rw [← hfx]
    funext j
    dsimp only [Function.comp_apply, b, q]
    rw [basis_apply]
    exact map_restrictedDifferentials _ i x hzx j
  have hyq : q ∘ v = coordinateForm i f := by
    rw [← hfy]
    exact funext (map_restrictedDifferentials _ i y hzy)
  have hc : ∑ j, f (gradient i j) • v j = ∑ j, gradient i j • b j := by
    have A := chartConormal_gradient (T i) i x hzx
    have B := chartConormal_gradient (T i) i y hzy
    change _ = ∑ j, chartMapAlgHom _ i x hzx (gradient i j) • column i (x (coordIndex j)) at A
    change _ = ∑ j, chartMapAlgHom _ i y hzy (gradient i j) • v j at B
    rw [hfx, hx] at A
    rw [hfy, hy, heq] at B
    simpa only [b, x, AlgHom.id_apply, basis_apply] using B.symm.trans A
  have hqs : ∑ j, gradient i j • q (b j) = 0 := by
    change ∑ j, gradient i j • (q ∘ b) j = 0
    rw [hxq]
    exact gradient_relation i (AlgHom.id ℂ (T i))
  have hid : exteriorDifferentialMap (AlgHom.id ℂ (T i)) 3 (chartVolume i) = chartVolume i :=
    CycleQ2GeometricExteriorSheaf.exteriorMap_identity (AlgHom.id ℂ (T i)).toRingHom
      (differentialSemilinearMap (AlgHom.id ℂ (T i)))
      (fun _ => rfl) (fun ω => CycleQ2GeometricAffineOverlap.differentialMap_id ω) 3 (chartVolume i)
  obtain ⟨c, hc₁⟩ := chartBezout i
  have hc₂ : ∑ j, f (c j) * f (gradient i j) = 1 := by
    simpa only [map_one, map_sum, map_mul] using congrArg f hc₁
  have e := bezout_residue_change b q (gradient i) (fun j => f (gradient i j)) c (fun j => f (c j))
    hc₁ hc₂ v 1 (algebraMap ℂ (T i) (d * ∏ k, s k)) 1 isUnit_one
    (by simpa only [one_mul] using column_det i y d s h₀ h) (by simpa only [one_smul] using hc) hqs
    (chartVolume i) (exteriorDifferentialMap f 3 (chartVolume i))
    (fun j => by rw [hxq, ← hid]; exact gradient_smul_chartVolume i (AlgHom.id ℂ (T i)) j)
    (fun j => by rw [hyq]; exact gradient_smul_chartVolume i f j)
  simpa only [one_smul] using e

end CycleQ2LiteralThreefoldOrbitVolume
end

/-!
## The cyclic character of the ambient hypersurface residue

The chart denominators contribute six copies of their inverse character.
The homogeneous sextic and this sixth power are fixed. The product of
the diagonal coordinate characters is therefore the character of the
residue on every chart. Scaling the tangent parameter by the generator
cancels this character after contraction.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldOrbitVolume

open MvPolynomial CycleQ2IncidenceDehomogenizedChart CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiEquations
  CycleQ2LiteralThreefoldChartVolume CycleQ2LiteralThreefoldOrbitAction
  CycleQ2LiteralThreefoldChartEvaluation CycleQ2LiteralThreefoldTestEdges
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldChartLift CycleQ2ThreefoldContractionAlongMap
  CycleQ2TangentPointDifferential CycleQ2ExteriorSectionNaturality
  CycleQ2LiteralThreefoldOrbitLift

theorem chart_determinant (z : ℂ) (hz : z ^ 3 = 1) (i : Fin 4) :
    baseScale z i ^ 2 * ∏ k : Fin 3, linearScale z i (i.succAbove k) = z ^ 2 := by
  have h := Fin.prod_univ_succAbove (fun j : Fin 4 => char z j.castSucc) i
  have full : ∏ j : Fin 4, char z j.castSucc = z^2 := by
    simp only [Fin.prod_univ_four, char]
    change z^2 * z^2 * z * 1 = z^2
    linear_combination z^2 * hz
  have h' : ∏ k : Fin 3, char z (i.succAbove k).castSucc =
      (∏ j : Fin 4, char z j.castSucc) * baseScale z i := by
    rw [h, baseScale, mul_right_comm, mul_inv_cancel₀ (char_ne_zero z hz _), one_mul]
  simp only [linearScale, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, h', full]
  have hs := baseScale_six z hz i
  linear_combination z^2 * hs

private theorem pderiv_none_linear (i j : Fin 4) :
    pderiv none (linearCoordinate (S := ℂ) i j) = 0 := by
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  · simp
  · simp [pderiv_X, Pi.single_apply]

theorem chartVolume_action (z : ℂ) (hz : z ^ 3 = 1) (i : Fin 4) :
    exteriorDifferentialMap (chartAction z hz i) 3 (chartVolume i) =
      algebraMap ℂ (T i) (z ^ 2) • chartVolume i := by
  rw [← chart_determinant z hz i]
  apply chartVolume_triangular i (chartPolynomialAction z i) (chartAction z hz i)
    (chartAction_mk z hz i) (chartPolynomialAction_seedF z hz i)
  · rw [chartPolynomialAction_normal, map_add, pderiv_C_mul, pderiv_C_mul, pderiv_X_self]
    simp [Derivation.leibniz_pow, pderiv_none_linear]
  · intro k
    exact (by simpa only [linearCoordinate_succAbove] using chartPolynomialAction_linear z hz i (i.succAbove k))

theorem orientedVolume_action (z : ℂ) (hz : z ^ 3 = 1) (i : Fin 4) :
    exteriorDifferentialMap (chartAction z hz i) 3 ((-1 : T i)^i.val • chartVolume i) =
      algebraMap ℂ (T i) (z ^ 2) • ((-1 : T i)^i.val • chartVolume i) := by
  rw [map_smulₛₗ, chartVolume_action]
  simp only [map_pow, map_neg, map_one]
  exact smul_comm _ _ _

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem jetValue_action (z : ℂ) (hz : z ^ 3 = 1) (i : Fin 4) (v : T i →ₐ[ℂ] Jet S) :
    jetValue i (v.comp (chartAction z hz i)) =
      algebraMap ℂ S (z ^ 2) • jetValue i v := by
  let f := (TrivSqZeroExt.fstHom ℂ S S).comp v
  change evaluate i (f.comp (chartAction z hz i)) (v.comp (chartAction z hz i)) _ =
    algebraMap ℂ S (z^2) • evaluate i f v (fun _ => rfl)
  rw [evaluate_precomp, orientedVolume_action, map_smulₛₗ]
  exact congrArg (fun c : S => c • evaluate i f v (fun _ => rfl)) (f.commutes (z^2))

private theorem along_smul {R : Type} [CommRing R] [Algebra ℂ R] (n : ℕ)
    (f : R →ₐ[ℂ] S) (u : KaehlerDifferential ℂ R →ₛₗ[f.toRingHom] S) (c : S) :
    along n f (c • u) = c • along n f u := by
  apply LinearMap.ext_on (exteriorPower.ιMulti_span R (n+1) (KaehlerDifferential ℂ R))
  rintro _ ⟨m,rfl⟩
  simp only [LinearMap.smul_apply, along_wedge, Finset.smul_sum, smul_eq_mul, mul_smul]
  exact Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)

theorem jetValue_scaled (z : ℂ) (i : Fin 4) (v : T i →ₐ[ℂ] Jet S) :
    jetValue i ((scaleJet z).comp v) = algebraMap ℂ S z • jetValue i v := by
  let f := (TrivSqZeroExt.fstHom ℂ S S).comp v
  have e : covector f ((scaleJet z).comp v) (fun _ => rfl) =
      algebraMap ℂ S z • covector f v (fun _ => rfl) := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation ℂ (T i))
    intro r
    rw [LinearMap.smul_apply, covector_D, covector_D]
    rfl
  change along 2 f (covector f _ _) _ = _
  rw [e, along_smul]
  rfl

theorem jetValue_scaled_action (z : ℂ) (hz : z ^ 3 = 1) (i : Fin 4) (v : T i →ₐ[ℂ] Jet S) :
    jetValue i ((scaleJet z).comp (v.comp (chartAction z hz i))) = jetValue i v := by
  rw [jetValue_scaled, jetValue_action, ← mul_smul, ← map_mul]
  rw [show z * z^2 = 1 from (by linear_combination hz), map_one, one_smul]

end CycleQ2LiteralThreefoldOrbitVolume
end
