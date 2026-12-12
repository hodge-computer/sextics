import Proposal.NativePositiveNormalExact
import Proposal.NativeRelativeConormalExact
import Proposal.NativeHypersurfaceContraction
import Proposal.GenericNormalChartSectionMap
import Proposal.GenericCanonicalVolumeOverlap

/-!
# Cotangent duality and contraction on chart intersections

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The actual positive normal kernel acts on ordinary relative one-forms

The five positive coefficients pair with the five negative Euler
coefficients. This is the actual twist product in each frame. The normal
kernel annihilates the original conormal image, so the pairing descends
through the actual ordinary Ω¹ presentation. It is independent of anchor,
commutes with genuine restrictions, kills the original radial map, and is
surjective on the actual localized chart sections. Its full kernel is the
image of that original radial map.
No global free basis, tangent/Ω² comparison, or cohomological conclusion is
assumed here.
-/

noncomputable section

namespace CycleQ2NativePositiveCotangentDual

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped KaehlerDifferential
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold)
open CycleQ2HodgeTwistRatios (U)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2HodgeThreefoldTwist (twist cocycle chartFrame product product_frame
  chartFrame_transition)
open CycleQ2HodgeEulerSheaf (normalMap)
open CycleQ2HodgeCotangentEulerSheaf (ambient conormalMap pieceMap)
open CycleQ2NativePositiveNormalExact (normalKernel radialToKernel)
open CycleQ2NativeRelativeCotangentFrames (Form nativeForm nativeLinear)
open CycleQ2NativeRelativeConormalExact (chartAlgebra nativeForm_exact nativeForm_surjective)
open CycleQ2SeedSectionSheafLimits
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_app)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

abbrev normalSection (V : (threefold φ).Opens) (v : Γ(normalKernel φ,V)) :=
  (kernel.ι (normalMap φ)).app V v

abbrev positiveCoefficient (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (v : Γ(normalKernel φ,V)) (j : Fin 5) :=
  CycleQ2NativePositiveNormalExact.coefficient φ i V hi (normalSection φ V v) j

/-- The actual product between opposite twist coefficients. -/
def pair (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (v : Γ(normalKernel φ,V)) (a : Γ(ambient φ,V)) : Γ(threefold φ,V) :=
  ∑ j : Fin 5, positiveCoefficient φ i V hi v j *
    CycleQ2HodgeCotangentEulerSheaf.coefficient φ i V hi a j

theorem positiveCoefficient_add (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (v w : Γ(normalKernel φ,V)) (j : Fin 5) :
    positiveCoefficient φ i V hi (v + w) j =
      positiveCoefficient φ i V hi v j + positiveCoefficient φ i V hi w j := by
  unfold positiveCoefficient normalSection CycleQ2NativePositiveNormalExact.coefficient
  rw [map_add, map_add, map_add]

theorem positiveCoefficient_smul (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (c : Γ(threefold φ,V)) (v : Γ(normalKernel φ,V)) (j : Fin 5) :
    positiveCoefficient φ i V hi (c • v) j = c * positiveCoefficient φ i V hi v j := by
  unfold positiveCoefficient normalSection CycleQ2NativePositiveNormalExact.coefficient
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, map_smul]
  rfl

theorem pair_add_left (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (v w : Γ(normalKernel φ,V)) (a : Γ(ambient φ,V)) :
    pair φ i V hi (v + w) a = pair φ i V hi v a + pair φ i V hi w a := by
  simp only [pair, positiveCoefficient_add, add_mul, Finset.sum_add_distrib]

theorem pair_smul_left (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (c : Γ(threefold φ,V)) (v : Γ(normalKernel φ,V)) (a : Γ(ambient φ,V)) :
    pair φ i V hi (c • v) a = c * pair φ i V hi v a := by
  simp only [pair, positiveCoefficient_smul, mul_assoc, Finset.mul_sum]

def ambientPair (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (v : Γ(normalKernel φ,V)) : Γ(ambient φ,V) →ₗ[Γ(threefold φ,V)] Γ(threefold φ,V) where
  toFun := pair φ i V hi v
  map_add' a b := by
    simp only [pair, CycleQ2NativeRelativeCotangentFrames.coefficient_add,
      mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [pair, CycleQ2NativeRelativeCotangentFrames.coefficient_smul]
    change (∑ j : Fin 5, _ * (c * _)) = c * ∑ j : Fin 5, _ * _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem positiveCoefficient_restrict (i : Fin 4) {V W : (threefold φ).Opens}
    (hi : V ≤ U φ i) (hW : W ≤ V) (v : Γ(normalKernel φ,V)) (j : Fin 5) :
    positiveCoefficient φ i W (hW.trans hi) (moduleRes (normalKernel φ) hW v) j =
      (threefold φ).presheaf.map (homOfLE hW).op (positiveCoefficient φ i V hi v j) := by
  unfold positiveCoefficient normalSection CycleQ2NativePositiveNormalExact.coefficient
  rw [← moduleRes_app, ← moduleRes_app]
  exact CycleQ2HodgeAtlasLine.coordinate_restrict
    (cocycle φ (geometricWeight j)) i hi hW _

theorem pair_restrict (i : Fin 4) {V W : (threefold φ).Opens}
    (hi : V ≤ U φ i) (hW : W ≤ V)
    (v : Γ(normalKernel φ,V)) (a : Γ(ambient φ,V)) :
    pair φ i W (hW.trans hi) (moduleRes (normalKernel φ) hW v)
      (moduleRes (ambient φ) hW a) =
      (threefold φ).presheaf.map (homOfLE hW).op (pair φ i V hi v a) := by
  unfold pair
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [positiveCoefficient_restrict,
    CycleQ2NativeRelativeCotangentFrames.coefficient_restrict, map_mul]

/-- The opposite powers cancel in the original twist product. -/
theorem pair_change (i k : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (hk : V ≤ U φ k)
    (v : Γ(normalKernel φ,V)) (a : Γ(ambient φ,V)) :
    pair φ i V hi v a = pair φ k V hk v a := by
  unfold pair
  apply Finset.sum_congr rfl
  intro j _
  let p := (Pi.π (CycleQ2HodgeEulerSheaf.pieces φ) j).app V (normalSection φ V v)
  let m := (pieceMap φ j).app V a
  have he := chartFrame_transition φ 0 i k V hi hk
    (product φ (geometricWeight j) (-(geometricWeight j : ℤ)) 0 (by omega) V p m)
  simp only [zpow_zero, Units.val_one, one_mul] at he
  rw [product_frame, product_frame] at he
  exact he

theorem pair_conormal (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (v : Γ(normalKernel φ,V)) (s : Γ(twist φ (-6),V)) :
    pair φ i V hi v ((conormalMap φ).app V s) = 0 := by
  have hn : (normalMap φ).app V (normalSection φ V v) = 0 := by
    change (kernel.ι (normalMap φ) ≫ normalMap φ).app V v = 0
    rw [kernel.condition]
    rfl
  have hf := CycleQ2HodgeEulerSheaf.normal_frame φ i V hi (normalSection φ V v)
  rw [hn, map_zero] at hf
  unfold pair
  simp_rw [CycleQ2NativeRelativeCotangentFrames.coefficient_conormal]
  calc
    _ = (∑ j : Fin 5,
        CycleQ2HodgeTwistRatios.normalized φ i
          (CycleQ2HodgeEulerSheaf.partialValue φ j)
          (CycleQ2HodgeEulerSheaf.partial_mem φ j) V hi *
          positiveCoefficient φ i V hi v j) * chartFrame φ (-6) i V hi s := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by
      have hf' : (∑ j : Fin 5,
          CycleQ2HodgeTwistRatios.normalized φ i
            (CycleQ2HodgeEulerSheaf.partialValue φ j)
            (CycleQ2HodgeEulerSheaf.partial_mem φ j) V hi *
            positiveCoefficient φ i V hi v j) = 0 := hf.symm
      rw [hf', zero_mul]

variable (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (S : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hS : letI := chartAlgebra φ i V hi; IsLocalization S Γ(threefold φ,V))

include S hS in
theorem native_ker_pair (v : Γ(normalKernel φ,V)) :
    (nativeLinear φ i V hi).ker ≤ (ambientPair φ i V hi v).ker := by
  intro a ha
  obtain ⟨s, rfl⟩ := (nativeForm_exact φ i V hi S hS a).mp ha
  exact pair_conormal φ i V hi v s

/-- The actual normal-kernel section gives an ordinary K-relative cotangent
functional by descent through the proved original conormal presentation. -/
def toCotangentDual (v : Γ(normalKernel φ,V)) : Form φ V →ₗ[Γ(threefold φ,V)] Γ(threefold φ,V) :=
  (nativeLinear φ i V hi).liftOfSurjective (nativeForm_surjective φ i V hi S hS)
    ⟨ambientPair φ i V hi v, native_ker_pair φ i V hi S hS v⟩

theorem toCotangentDual_nativeForm (v : Γ(normalKernel φ,V)) (a : Γ(ambient φ,V)) :
    toCotangentDual φ i V hi S hS v (nativeForm φ i V hi a) = pair φ i V hi v a :=
  LinearMap.equivOfSurjective_apply _ _

def cotangentDualLinear :
    Γ(normalKernel φ,V) →ₗ[Γ(threefold φ,V)]
      (Form φ V →ₗ[Γ(threefold φ,V)] Γ(threefold φ,V)) where
  toFun := toCotangentDual φ i V hi S hS
  map_add' v w := by
    apply LinearMap.ext
    intro ω
    obtain ⟨a, rfl⟩ := nativeForm_surjective φ i V hi S hS ω
    simp only [LinearMap.add_apply, toCotangentDual_nativeForm, pair_add_left]
  map_smul' c v := by
    apply LinearMap.ext
    intro ω
    obtain ⟨a, rfl⟩ := nativeForm_surjective φ i V hi S hS ω
    simp only [LinearMap.smul_apply, toCotangentDual_nativeForm, pair_smul_left, smul_eq_mul]
    rfl

private def dualLiftCoefficients
    (ℓ : Form φ V →ₗ[Γ(threefold φ,V)] Γ(threefold φ,V)) (j : Fin 4) : Γ(threefold φ,V) :=
  ℓ (nativeForm φ i V hi
    ((CycleQ2NativeRelativeCotangentFrames.drop φ i V hi).symm
      (Pi.single j (1 : Γ(threefold φ,V)))))

private theorem slotLift_pair
    (ℓ : Form φ V →ₗ[Γ(threefold φ,V)] Γ(threefold φ,V)) (a : Γ(ambient φ,V)) :
    (∑ j : Fin 5,
      CycleQ2NativePositiveNormalExact.coefficient φ i V hi
        (CycleQ2NativePositiveNormalExact.slotLift φ i V hi
          (dualLiftCoefficients φ i V hi ℓ)) j *
      CycleQ2HodgeCotangentEulerSheaf.coefficient φ i V hi a j) =
      ℓ (nativeForm φ i V hi a) := by
  classical
  simp_rw [CycleQ2NativePositiveNormalExact.slotLift_coefficient]
  rw [Fin.sum_univ_succAbove _ i.castSucc]
  simp only [Fin.insertNth_apply_same, zero_mul, zero_add, Fin.insertNth_apply_succAbove]
  let E := CycleQ2NativeRelativeCotangentFrames.drop φ i V hi
  have hd : (∑ j : Fin 4, E a j • (Pi.single j (1 : Γ(threefold φ,V)))) = E a := by
    funext k
    simp [Pi.single_apply]
  have ha : (∑ j : Fin 4, E a j • E.symm (Pi.single j (1 : Γ(threefold φ,V)))) = a := by
    apply E.injective
    rw [map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    exact hd
  have he := congrArg (ℓ.comp (nativeLinear φ i V hi)) ha
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply] at he
  calc
    _ = ∑ j : Fin 4, E a j * ℓ (nativeForm φ i V hi
        (E.symm (Pi.single j (1 : Γ(threefold φ,V))))) := by
      apply Finset.sum_congr rfl
      intro j _
      change dualLiftCoefficients φ i V hi ℓ j * E a j =
        E a j * dualLiftCoefficients φ i V hi ℓ j
      exact mul_comm _ _
    _ = _ := he

/-- Every actual ordinary cotangent functional comes from a section of the
original positive normal kernel. No freeness of the cotangent module is used. -/
theorem toCotangentDual_surjective :
    Function.Surjective (toCotangentDual φ i V hi S hS) := by
  intro ℓ
  let b := CycleQ2NativePositiveNormalExact.slotLift φ i V hi
    (dualLiftCoefficients φ i V hi ℓ)
  let s := (chartFrame φ (-6) i V hi).symm (1 : Γ(threefold φ,V))
  have hz : nativeForm φ i V hi ((conormalMap φ).app V s) = 0 :=
    (nativeForm_exact φ i V hi S hS _).mpr ⟨s,rfl⟩
  have hb : (normalMap φ).app V b = 0 := by
    apply (chartFrame φ 6 i V hi).injective
    rw [CycleQ2HodgeEulerSheaf.normal_frame, map_zero]
    have he := slotLift_pair φ i V hi ℓ ((conormalMap φ).app V s)
    rw [hz, map_zero] at he
    simp_rw [CycleQ2NativeRelativeCotangentFrames.coefficient_conormal] at he
    have hs : chartFrame φ (-6) i V hi s = 1 :=
      (chartFrame φ (-6) i V hi).apply_symm_apply 1
    rw [hs] at he
    simpa only [b, CycleQ2NativePositiveNormalExact.coefficient, mul_one, mul_comm] using he
  let v : Γ(normalKernel φ,V) :=
    (sectionKernelEquiv (normalMap φ) V).symm ⟨b,hb⟩
  have hv : normalSection φ V v = b :=
    sectionKernelEquiv_symm_val (normalMap φ) V ⟨b,hb⟩
  refine ⟨v, ?_⟩
  apply LinearMap.ext
  intro ω
  obtain ⟨a,rfl⟩ := nativeForm_surjective φ i V hi S hS ω
  rw [toCotangentDual_nativeForm]
  unfold pair positiveCoefficient
  rw [hv]
  exact slotLift_pair φ i V hi ℓ a

/-- Anchor independence is proved on actual ordinary one-forms. -/
theorem toCotangentDual_change (k : Fin 4) (hk : V ≤ U φ k)
    (T : Submonoid (CycleQ2HodgeEuler.chart φ k))
    (hT : letI := chartAlgebra φ k V hk; IsLocalization T Γ(threefold φ,V))
    (v : Γ(normalKernel φ,V)) :
    toCotangentDual φ i V hi S hS v = toCotangentDual φ k V hk T hT v := by
  apply LinearMap.ext
  intro ω
  obtain ⟨a, rfl⟩ := nativeForm_surjective φ i V hi S hS ω
  rw [toCotangentDual_nativeForm, CycleQ2NativeRelativeCotangentFrames.nativeForm_change φ i k V hi hk,
    toCotangentDual_nativeForm, pair_change]

/-- The descended functional respects the original relative differential
pullback on every genuine localized chart subopen. -/
theorem toCotangentDual_restrict {W : (threefold φ).Opens} (hW : W ≤ V)
    (T : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hT : letI := chartAlgebra φ i W (hW.trans hi);
      IsLocalization T Γ(threefold φ,W))
    (v : Γ(normalKernel φ,V)) (ω : Form φ V) :
    toCotangentDual φ i W (hW.trans hi) T hT (moduleRes (normalKernel φ) hW v)
        (CycleQ2ExactFrameThreeDeRham.onePullback
          (CycleQ2RelativeAffineOverlap.restrict
            (CycleQ2GeometricHodgeThreefold.toBase φ) hW) ω) =
      (threefold φ).presheaf.map (homOfLE hW).op
        (toCotangentDual φ i V hi S hS v ω) := by
  obtain ⟨a, rfl⟩ := nativeForm_surjective φ i V hi S hS ω
  rw [CycleQ2NativeRelativeCotangentFrames.nativeForm_restrict,
    toCotangentDual_nativeForm, toCotangentDual_nativeForm, pair_restrict]

/-- The actual radial map acts as zero on the Euler-kernel cotangent presentation. -/
theorem pair_radial (s : Γ(twist φ 0,V)) (a : Γ(ambient φ,V)) :
    pair φ i V hi ((radialToKernel φ).app V s) a = 0 := by
  have he : normalSection φ V ((radialToKernel φ).app V s) =
      (CycleQ2HodgeEulerSheaf.radialMap φ).app V s := by
    change (radialToKernel φ ≫ kernel.ι (normalMap φ)).app V s = _
    rw [CycleQ2NativePositiveNormalExact.radialToKernel_inclusion]
  unfold pair positiveCoefficient
  rw [he]
  simp_rw [CycleQ2NativePositiveNormalExact.radial_frame]
  calc
    _ = chartFrame φ 0 i V hi s *
        (∑ j : Fin 5, (geometricWeight j : Γ(threefold φ,V)) *
          CycleQ2HodgeTwistRatios.normalized φ i
            (CycleQ2GeometricHodgeThreefold.coord φ j)
            (CycleQ2GeometricHodgeThreefold.coord_mem_grade φ j) V hi *
          CycleQ2HodgeCotangentEulerSheaf.coefficient φ i V hi a j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [CycleQ2HodgeCotangentEulerSheaf.coefficient_radial_zero, mul_zero]

theorem toCotangentDual_radial (s : Γ(twist φ 0,V)) :
    toCotangentDual φ i V hi S hS ((radialToKernel φ).app V s) = 0 := by
  apply LinearMap.ext
  intro ω
  obtain ⟨a, rfl⟩ := nativeForm_surjective φ i V hi S hS ω
  rw [toCotangentDual_nativeForm, pair_radial]
  rfl

private def negativeBasis (j : Fin 4) : Γ(ambient φ,V) :=
  (CycleQ2NativeRelativeCotangentFrames.drop φ i V hi).symm
    (Pi.single j (1 : Γ(threefold φ,V)))

private theorem negativeBasis_succ (j k : Fin 4) :
    CycleQ2HodgeCotangentEulerSheaf.coefficient φ i V hi
      (negativeBasis φ i V hi j) (i.castSucc.succAbove k) =
      (Pi.single j (1 : Γ(threefold φ,V)) : Fin 4 → Γ(threefold φ,V)) k := by
  exact congrFun
    ((CycleQ2NativeRelativeCotangentFrames.drop φ i V hi).apply_symm_apply
      (Pi.single j (1 : Γ(threefold φ,V)))) k

private theorem negativeBasis_anchor (j : Fin 4) :
    CycleQ2HodgeCotangentEulerSheaf.coefficient φ i V hi
      (negativeBasis φ i V hi j) i.castSucc =
      -CycleQ2NativeRelativeCotangentFrames.radial φ i V hi (i.castSucc.succAbove j) := by
  classical
  have he := CycleQ2HodgeCotangentEulerSheaf.coefficient_radial_zero φ i V hi
    (negativeBasis φ i V hi j)
  change (∑ k : Fin 5, CycleQ2NativeRelativeCotangentFrames.radial φ i V hi k *
    CycleQ2HodgeCotangentEulerSheaf.coefficient φ i V hi
      (negativeBasis φ i V hi j) k) = 0 at he
  rw [Fin.sum_univ_succAbove _ i.castSucc] at he
  have hr : CycleQ2NativeRelativeCotangentFrames.radial φ i V hi i.castSucc = 1 :=
    CycleQ2HodgeCotangentEulerExact.normalized_radial_self φ i V hi
  rw [hr, one_mul] at he
  simp_rw [negativeBasis_succ] at he
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at he
  exact eq_neg_of_add_eq_zero_left he

private theorem pair_negativeBasis (v : Γ(normalKernel φ,V)) (j : Fin 4) :
    pair φ i V hi v (negativeBasis φ i V hi j) =
      positiveCoefficient φ i V hi v (i.castSucc.succAbove j) -
        positiveCoefficient φ i V hi v i.castSucc *
          CycleQ2NativeRelativeCotangentFrames.radial φ i V hi (i.castSucc.succAbove j) := by
  classical
  unfold pair
  rw [Fin.sum_univ_succAbove _ i.castSucc, negativeBasis_anchor]
  simp_rw [negativeBasis_succ]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- On actual localized sections, the complete kernel of the ordinary
cotangent-dual map is exactly the image of the original radial morphism. -/
theorem normalDual_exact :
    Function.Exact ((radialToKernel φ).app V) (cotangentDualLinear φ i V hi S hS) := by
  intro v
  constructor
  · intro hv
    have hpair (a : Γ(ambient φ,V)) : pair φ i V hi v a = 0 := by
      have he := LinearMap.congr_fun hv (nativeForm φ i V hi a)
      change toCotangentDual φ i V hi S hS v (nativeForm φ i V hi a) = 0 at he
      rwa [toCotangentDual_nativeForm] at he
    have hc (j : Fin 5) : positiveCoefficient φ i V hi v j =
        CycleQ2NativeRelativeCotangentFrames.radial φ i V hi j *
          positiveCoefficient φ i V hi v i.castSucc := by
      refine Fin.succAboveCases i.castSucc ?_ (fun k => ?_) j
      · have hr : CycleQ2NativeRelativeCotangentFrames.radial φ i V hi i.castSucc = 1 :=
          CycleQ2HodgeCotangentEulerExact.normalized_radial_self φ i V hi
        rw [hr, one_mul]
      · have he := hpair (negativeBasis φ i V hi k)
        rw [pair_negativeBasis] at he
        simpa only [mul_comm] using (sub_eq_zero.mp he)
    let s := (chartFrame φ 0 i V hi).symm (positiveCoefficient φ i V hi v i.castSucc)
    have hs : chartFrame φ 0 i V hi s = positiveCoefficient φ i V hi v i.castSucc :=
      (chartFrame φ 0 i V hi).apply_symm_apply _
    refine ⟨s, ?_⟩
    apply (sectionKernelEquiv (normalMap φ) V).injective
    apply Subtype.ext
    rw [sectionKernelEquiv_val, sectionKernelEquiv_val]
    apply (CycleQ2NativePositiveNormalExact.rawEquiv φ i V hi).injective
    funext j
    have hr : normalSection φ V ((radialToKernel φ).app V s) =
        (CycleQ2HodgeEulerSheaf.radialMap φ).app V s := by
      change (radialToKernel φ ≫ kernel.ι (normalMap φ)).app V s = _
      rw [CycleQ2NativePositiveNormalExact.radialToKernel_inclusion]
    change CycleQ2NativePositiveNormalExact.coefficient φ i V hi
      (normalSection φ V ((radialToKernel φ).app V s)) j = positiveCoefficient φ i V hi v j
    rw [hr, CycleQ2NativePositiveNormalExact.radial_frame, hs]
    exact (hc j).symm
  · rintro ⟨s,rfl⟩
    exact toCotangentDual_radial φ i V hi S hS s

end CycleQ2NativePositiveCotangentDual

end

/-!
## The actual normal kernel contracts to ordinary two-forms on chart faces

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The original affine chart permutation transports the original localization
certificate. The original positive normal kernel then acts on the original
cotangent module, and contraction by the original regular residue gives
the ordinary two-form. The canonical projective orientation is retained.
The resulting section map is surjective and its kernel is exactly the
original radial image. No global free differential basis is assumed.
-/

noncomputable section

namespace CycleQ2NativeCanonicalContractionFaces

open AlgebraicGeometry CategoryTheory Opposite
open scoped KaehlerDifferential
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial chartEquiv)
open CycleQ2HodgeCanonicalChartVolumes (sectionMap)
open CycleQ2HodgeHypersurfaceVolume (volume)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2NativeRelativeCotangentFrames (Form)
open CycleQ2NativeRelativeConormalExact (affineMap chartAlgebra)
open CycleQ2NativePositiveNormalExact (normalKernel radialToKernel)
open CycleQ2NativePositiveCotangentDual (cotangentDualLinear)
open CycleQ2NativeHypersurfaceContraction (contract localizedVolumeContractionEquiv)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

/-- The actual normal-first section map agrees with the original Euler
chart section map after precisely the published permutation. -/
theorem sectionMap_chartEquiv (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ coordinateOpen φ i) (a : CycleQ2HodgeEuler.chart φ i) :
    sectionMap φ i V hi (chartEquiv φ i a) = affineMap φ i V hi a := by
  change CycleQ2GeometricAffineChartSections.chartSection
      (CycleQ2HodgeNormalFirstChart.affineChart φ i) (Over.mk (homOfLE hi))
      (chartEquiv φ i a) = _
  rw [← CycleQ2HodgeMonicFaceTrace.normalSection_raw φ i]
  have he := CycleQ2HodgeCubicSectionComparison.affineChartSection φ i V hi
    ((CycleQ2HodgeEulerChartBinding.chartEquiv φ i).symm a)
  rw [AlgEquiv.apply_symm_apply] at he
  exact he

theorem sectionMap_restrict (i : Fin 4) {V W : (threefold φ).Opens}
    (hi : V ≤ coordinateOpen φ i) (hW : W ≤ V) (a : Hyp (polynomial φ i)) :
    CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW (sectionMap φ i V hi a) =
      sectionMap φ i W (hW.trans hi) a :=
  CycleQ2GeometricAffineChartSections.chartSection_naturality
    (CycleQ2HodgeNormalFirstChart.affineChart φ i)
    (Over.homMk (homOfLE hW) : Over.mk (homOfLE (hW.trans hi)) ⟶ Over.mk (homOfLE hi)) a

@[instance_reducible] def normalChartAlgebra (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ coordinateOpen φ i) : Algebra (Hyp (polynomial φ i)) Γ(threefold φ,V) :=
  (sectionMap φ i V hi).toRingHom.toAlgebra

theorem normalChartTower (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ coordinateOpen φ i) :
    letI := normalChartAlgebra φ i V hi
    IsScalarTower K (Hyp (polynomial φ i)) Γ(threefold φ,V) :=
  IsScalarTower.of_algHom (sectionMap φ i V hi)

/-- The same denominators, expressed in the actual normal-first chart. -/
def normalSubmonoid (i : Fin 4) (T : Submonoid (CycleQ2HodgeEuler.chart φ i)) :
    Submonoid (Hyp (polynomial φ i)) :=
  T.comap (chartEquiv φ i).symm.toMonoidHom

/-- An original chart localization remains that localization after the
published coordinate permutation, with its actual section-algebra map. -/
theorem normal_isLocalization (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ coordinateOpen φ i) (T : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hT : letI := chartAlgebra φ i V hi; IsLocalization T Γ(threefold φ,V)) :
    letI := normalChartAlgebra φ i V hi
    IsLocalization (normalSubmonoid φ i T) Γ(threefold φ,V) := by
  letI := chartAlgebra φ i V hi
  let : IsLocalization T Γ(threefold φ,V) := hT
  letI := normalChartAlgebra φ i V hi
  apply IsLocalization.of_ringEquiv_left (chartEquiv φ i).symm.toRingEquiv
    (M₁ := T) (M₂ := normalSubmonoid φ i T)
  · ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro ha
      refine ⟨chartEquiv φ i a, ?_, (chartEquiv φ i).symm_apply_apply a⟩
      change (chartEquiv φ i).symm (chartEquiv φ i a) ∈ T
      simpa only [AlgEquiv.symm_apply_apply] using ha
  · intro a
    change sectionMap φ i V hi a = affineMap φ i V hi ((chartEquiv φ i).symm a)
    rw [← sectionMap_chartEquiv, AlgEquiv.apply_symm_apply]

variable (hg : ∀ i : Fin 4,
    Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)

/-- The original affine residue with its canonical projective orientation. -/
def orientedVolume (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i) :
    ⋀[Γ(threefold φ,V)]^3 (Form φ V) :=
  (-1 : Γ(threefold φ,V))^i.val •
    exteriorPullback (sectionMap φ i V hi) 3 (volume (polynomial φ i) (hg i))

theorem orientedVolume_restrict (i : Fin 4) {V W : (threefold φ).Opens}
    (hi : V ≤ coordinateOpen φ i) (hW : W ≤ V) :
    exteriorPullback (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW) 3
        (orientedVolume φ hg i V hi) = orientedVolume φ hg i W (hW.trans hi) := by
  rw [orientedVolume, map_smulₛₗ, map_pow, map_neg, map_one,
    ← CycleQ2AffineDeRhamFunctorial.exteriorPullback_comp]
  have he : (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW).comp
      (sectionMap φ i V hi) = sectionMap φ i W (hW.trans hi) := by
    ext a
    exact sectionMap_restrict φ i hi hW a
  rw [he]
  rfl

/-- The original projective orientation makes the actual ordinary residue
independent of the anchor on every common chart subopen. -/
theorem orientedVolume_change (i j : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ coordinateOpen φ i) (hj : V ≤ coordinateOpen φ j) :
    orientedVolume φ hg i V hi = orientedVolume φ hg j V hj := by
  obtain rfl | ⟨k, rfl⟩ := i.eq_self_or_eq_succAbove j
  · rfl
  · exact (CycleQ2HodgeCanonicalChartVolumes.volume_overlap
      φ i k V hi hj (hg i) (hg (i.succAbove k))).symm

variable (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i)
    (T : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hT : letI := chartAlgebra φ i V hi; IsLocalization T Γ(threefold φ,V))

/-- The actual ordinary cotangent dual is identified with actual ordinary
two-forms on the same genuine localized face. -/
def orientedContractionEquiv :
    (Form φ V →ₗ[Γ(threefold φ,V)] Γ(threefold φ,V)) ≃ₗ[Γ(threefold φ,V)]
      (⋀[Γ(threefold φ,V)]^2 (Form φ V)) := by
  letI := normalChartAlgebra φ i V hi
  letI := normalChartTower φ i V hi
  letI := normal_isLocalization φ i V hi T hT
  exact (localizedVolumeContractionEquiv (S := Γ(threefold φ,V))
    (polynomial φ i) (hg i) (normalSubmonoid φ i T)).trans
      (LinearEquiv.smulOfUnit ((-1 : Γ(threefold φ,V)ˣ)^i.val))

theorem orientedContractionEquiv_apply
    (v : Form φ V →ₗ[Γ(threefold φ,V)] Γ(threefold φ,V)) :
    orientedContractionEquiv φ hg i V hi T hT v = contract (orientedVolume φ hg i V hi) v := by
  letI := normalChartAlgebra φ i V hi
  letI := normalChartTower φ i V hi
  letI := normal_isLocalization φ i V hi T hT
  change (↑((-1 : Γ(threefold φ,V)ˣ)^i.val) : Γ(threefold φ,V)) •
    localizedVolumeContractionEquiv (S := Γ(threefold φ,V)) (polynomial φ i) (hg i)
      (normalSubmonoid φ i T) v = _
  rw [CycleQ2NativeHypersurfaceContraction.localizedVolumeContractionEquiv_apply]
  have hmap : IsScalarTower.toAlgHom K (Hyp (polynomial φ i)) Γ(threefold φ,V) =
      sectionMap φ i V hi := by
    ext a
    rfl
  rw [hmap]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    orientedVolume, CycleQ2NativeHypersurfaceContraction.contract_apply, map_smul]

/-- The actual positive normal-kernel section produces the ordinary two-form
by its original cotangent functional and the original oriented residue. -/
def toTwo : Γ(normalKernel φ,V) →ₗ[Γ(threefold φ,V)]
    (⋀[Γ(threefold φ,V)]^2 (Form φ V)) :=
  (orientedContractionEquiv φ hg i V hi T hT).toLinearMap.comp
    (cotangentDualLinear φ i V hi T hT)

theorem toTwo_apply (v : Γ(normalKernel φ,V)) :
    toTwo φ hg i V hi T hT v =
      CycleQ2LiteralThreefoldResidueContraction.interior 2
        (CycleQ2NativePositiveCotangentDual.toCotangentDual φ i V hi T hT v)
        (orientedVolume φ hg i V hi) :=
  orientedContractionEquiv_apply φ hg i V hi T hT _

/-- Both the ordinary cotangent functional and the oriented residue are
independent of anchor, so their contraction is the same actual two-form. -/
theorem toTwo_change (j : Fin 4) (hj : V ≤ coordinateOpen φ j)
    (U : Submonoid (CycleQ2HodgeEuler.chart φ j))
    (hU : letI := chartAlgebra φ j V hj; IsLocalization U Γ(threefold φ,V))
    (v : Γ(normalKernel φ,V)) :
    toTwo φ hg i V hi T hT v = toTwo φ hg j V hj U hU v := by
  rw [toTwo_apply, toTwo_apply,
    CycleQ2NativePositiveCotangentDual.toCotangentDual_change
      φ i V hi T hT j hj U hU v,
    orientedVolume_change φ hg i j V hi hj]

theorem toTwo_surjective : Function.Surjective (toTwo φ hg i V hi T hT) :=
  (orientedContractionEquiv φ hg i V hi T hT).surjective.comp
    (CycleQ2NativePositiveCotangentDual.toCotangentDual_surjective φ i V hi T hT)

/-- The full kernel on the actual face is precisely the original radial
image, after contracting with the actual ordinary residue. -/
theorem toTwo_exact : Function.Exact ((radialToKernel φ).app V) (toTwo φ hg i V hi T hT) := by
  intro v
  have he := CycleQ2NativePositiveCotangentDual.normalDual_exact φ i V hi T hT v
  constructor
  · intro hv
    apply he.mp
    apply (orientedContractionEquiv φ hg i V hi T hT).injective
    exact hv.trans (map_zero _).symm
  · intro hv
    change orientedContractionEquiv φ hg i V hi T hT (cotangentDualLinear φ i V hi T hT v) = 0
    rw [he.mpr hv, map_zero]

/-- The actual two-form map commutes with ordinary differential restriction
on every genuine pair of localized chart subopens. -/
theorem toTwo_restrict {W : (threefold φ).Opens} (hW : W ≤ V)
    (U : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hU : letI := chartAlgebra φ i W (hW.trans hi); IsLocalization U Γ(threefold φ,W))
    (v : Γ(normalKernel φ,V)) :
    exteriorPullback (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW) 2
        (toTwo φ hg i V hi T hT v) =
      toTwo φ hg i W (hW.trans hi) U hU
        (CycleQ2SeedSectionSheafLocal.moduleRes (normalKernel φ) hW v) := by
  rw [toTwo_apply, toTwo_apply, ← orientedVolume_restrict φ hg i hi hW]
  exact (CycleQ2LiteralThreefoldResidueContraction.interior_natural
    (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW).toRingHom
    (CycleQ2ExactFrameThreeDeRham.onePullback
      (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW))
    (CycleQ2NativePositiveCotangentDual.toCotangentDual φ i V hi T hT v)
    (CycleQ2NativePositiveCotangentDual.toCotangentDual φ i W (hW.trans hi) U hU
      (CycleQ2SeedSectionSheafLocal.moduleRes (normalKernel φ) hW v))
    (fun ω => CycleQ2NativePositiveCotangentDual.toCotangentDual_restrict
      φ i V hi T hT hW U hU v ω) 2 (orientedVolume φ hg i V hi)).symm

/-- An actual face restriction may change its chosen coordinate anchor,
as happens when the first vertex is deleted in the ordered Čech complex.
Only the original source and target localization certificates are used. -/
theorem toTwo_restrict_change {W : (threefold φ).Opens} (hW : W ≤ V)
    (j : Fin 4) (hj : W ≤ coordinateOpen φ j)
    (U : Submonoid (CycleQ2HodgeEuler.chart φ j))
    (hU : letI := chartAlgebra φ j W hj; IsLocalization U Γ(threefold φ,W))
    (v : Γ(normalKernel φ,V)) :
    exteriorPullback (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW) 2
        (toTwo φ hg i V hi T hT v) =
      toTwo φ hg j W hj U hU
        (CycleQ2SeedSectionSheafLocal.moduleRes (normalKernel φ) hW v) := by
  have hdual (ω : Form φ V) :
      CycleQ2NativePositiveCotangentDual.toCotangentDual φ j W hj U hU
          (CycleQ2SeedSectionSheafLocal.moduleRes (normalKernel φ) hW v)
          (CycleQ2ExactFrameThreeDeRham.onePullback
            (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW) ω) =
        (threefold φ).presheaf.map (homOfLE hW).op
          (CycleQ2NativePositiveCotangentDual.toCotangentDual φ i V hi T hT v ω) := by
    obtain ⟨a, rfl⟩ :=
      CycleQ2NativeRelativeConormalExact.nativeForm_surjective φ i V hi T hT ω
    rw [CycleQ2NativeRelativeCotangentFrames.nativeForm_restrict,
      CycleQ2NativeRelativeCotangentFrames.nativeForm_change
        φ i j W (hW.trans hi) hj,
      CycleQ2NativePositiveCotangentDual.toCotangentDual_nativeForm,
      CycleQ2NativePositiveCotangentDual.toCotangentDual_nativeForm,
      CycleQ2NativePositiveCotangentDual.pair_change φ j i W hj (hW.trans hi)]
    exact CycleQ2NativePositiveCotangentDual.pair_restrict φ i hi hW v a
  rw [toTwo_apply, toTwo_apply,
    ← orientedVolume_change φ hg i j W (hW.trans hi) hj,
    ← orientedVolume_restrict φ hg i hi hW]
  exact (CycleQ2LiteralThreefoldResidueContraction.interior_natural
    (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW).toRingHom
    (CycleQ2ExactFrameThreeDeRham.onePullback
      (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW))
    (CycleQ2NativePositiveCotangentDual.toCotangentDual φ i V hi T hT v)
    (CycleQ2NativePositiveCotangentDual.toCotangentDual φ j W hj U hU
      (CycleQ2SeedSectionSheafLocal.moduleRes (normalKernel φ) hW v))
    hdual 2 (orientedVolume φ hg i V hi)).symm

end CycleQ2NativeCanonicalContractionFaces

end
