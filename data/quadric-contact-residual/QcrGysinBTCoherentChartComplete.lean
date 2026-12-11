import Proposal.QcrGysinBTCoherentChartSeal
import Proposal.QcrGysinBTGluedOverlapClose
import Proposal.QcrGysinBTOverlapChartClose

/-!
# Coherent divisor boundary pullback and overlap chart/complement laws

Fixed-degree pullback for a morphism of smooth divisor data, scalar linearity
of `coherentEnlarge`, and the chart and complement restriction laws sealing
`coherentEnlarge (gluedOverlapNormalImage θ) = overlapTopFraction θ`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrCurveSmooth
open QcrGysinBTFourNormal QcrGysinBTFourNormalClose QcrGysinBTMVSource
open QcrHypersurfaceResidue QcrGysinBTSealed QcrGysinBTHodge
open QcrGysinClass QcrGysinClassClosing QcrGysinClassFinal
open QcrGysinBT QcrGysinBTFinal QcrGysinBTGlobalEnlargeDet QcrGysinBTGlobalSupportEnlarge
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTGlobalCurveGysinBridge QcrGysinBTGlobalCurveGysinQuasiIso
open QcrGysinBTMonicFractions QcrGysinBTCoherentRow QcrGysinBTCoherentRowSeal
open QcrGysinBTCoherentGysinClose QcrGysinBTRegularNumerator QcrGysinBTRegularNumeratorSeal
open QcrGysinBTMonicCover QcrGysinBTMVImage QcrGysinBTMVImageClose QcrGysinBTMVSourceGlue
open QcrGysinBTCurveCoverMV QcrGysinBTDivisorRoof QcrGysinBTDivisorNormClose
open QcrGysinBTOverlapDivisorBridge QcrGysinBTOverlapChartInst QcrGysinBTOverlapChartClose
open QcrGysinBTCoherentEnlarge QcrGysinBTCoherentEnlargeClose QcrGysinBTCoherentEnlargeFinal
open QcrGysinBTCoherentChartLaws QcrGysinBTCoherentChartLawsClose
open QcrGysinBTCoherentDivisorRepClose (principalFractionEquiv)
open QcrGysinBTCoherentChartSeal QcrGysinBTGluedOverlapNormal QcrGysinBTGluedOverlapClose
open QcrGysinBTGlobalOuterNormal QcrGysinBTGlobalOuterConcentrated QcrGysinBTGlobalNormalInst
open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTCoherentDescent
open scoped TensorProduct

namespace QcrGysinBTCoherentChartComplete

@[instance_reducible] private def formsGroup {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommGroup (deRhamModule K A p) := inferInstance

@[instance_reducible] private def formsModule {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : Module A (deRhamModule K A p) := inferInstance

@[instance_reducible] private def formsKModule {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : Module K (deRhamModule K A p) := inferInstance

@[instance_reducible] private def cohomGroup {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommGroup (C.H n) := inferInstance

@[instance_reducible] private def cohomMonoid {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommMonoid (C.H n) :=
  (cohomGroup C n).toAddCommMonoid

@[instance_reducible] private def cohomModule {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : Module K (C.H n) := inferInstance

section ColumnPullback

variable {K : Type} [Field K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : X ⟶ Y} (hf : f ≫ sY = sX)
variable {m n : ℕ} (V : Fin m → Y.Opens) (W : Fin n → X.Opens)
variable (ρ : Fin n → Fin m) (hρ : ∀ k, W k ≤ f ⁻¹ᵁ V (ρ k))

/-- Pullback on the fixed differential-form column. -/
def coefficientColumnPullback (p : ℕ) :
    KChainMap (cechCohomComplex sY V p) (cechCohomComplex sX W p) where
  f d := match d with
    | Int.ofNat q => familyCechPullback hf V W ρ hρ p q
    | Int.negSucc _ => 0
  comm d := match d with
    | Int.ofNat q => LinearMap.ext (familyCechPullback_diff hf V W ρ hρ p q)
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

end ColumnPullback

section CoreUtilities

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing
attribute [local instance 2000] formsGroup formsModule formsKModule
  cohomGroup cohomMonoid cohomModule

private theorem map_altSum {K M N : Type} [CommRing K] [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] {n : ℕ} (L : M →ₗ[K] N) (f : Fin n → M) (g : Fin n → N)
    (h : ∀ i, L (f i) = g i) :
    L (∑ i : Fin n, (-1 : ℤ) ^ i.val • f i) = ∑ i : Fin n, (-1 : ℤ) ^ i.val • g i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, h i]

private theorem iSup_finProd_inf {X : Scheme} {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens) (hle : (⨆ j, D j) ≤ ⨆ i, V i) :
    (⨆ i : Fin (m * k), V (finProdFinEquiv.symm i).1 ⊓ D (finProdFinEquiv.symm i).2) =
      ⨆ j, D j := by
  apply le_antisymm
  · exact iSup_le fun i ↦ inf_le_right.trans (le_iSup D _)
  · intro z hz
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hle hz)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨finProdFinEquiv (i, j), by
      change z ∈ V (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 ⊓
        D (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
      simpa only [Equiv.symm_apply_apply] using (show z ∈ V i ⊓ D j from ⟨hi, hj⟩)⟩

private theorem familyCechRestrictionMap_id {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) :
    familyCechRestrictionMap s V V id (fun _ ↦ le_rfl) p = KChainMap.id _ := by
  apply KChainMap.ext; intro q
  cases q with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext; intro z; funext α
    exact LinearMap.congr_fun (deRhamSecRes_id s (opensInter V α) p) (z α)

private theorem secToΓ_pullback {K : Type} [CommRing K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX) {V : Y.Opens} {U : X.Opens} (h : U ≤ f ⁻¹ᵁ V)
    (a : Sec sY V) :
    secToΓ sX U (secPullback hf h a) = (f.appLE V U h).hom (secToΓ sY V a) := rfl

private theorem secToΓ_res {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (h : U ≤ V) (a : Sec s V) :
    secToΓ s U (secRes s h a) = (X.presheaf.map (homOfLE h).op).hom (secToΓ s V a) := rfl

private theorem appTop_eq_appLE {X Y : Scheme} (f : X ⟶ Y) :
    f.appTop = f.appLE ⊤ ⊤ (le_preimage_top f ⊤) :=
  (Scheme.Hom.appLE_eq_app f (U := ⊤)).symm

private theorem appLE_map_map {X Y : Scheme} (f : X ⟶ Y) {U : Y.Opens} {V₁ V₂ V' W : X.Opens}
    (h₁ : V₁ ≤ f ⁻¹ᵁ U) (h₂ : V₂ ≤ f ⁻¹ᵁ U) (hV' : V' ≤ V₁) (hWV' : W ≤ V') (hW₂ : W ≤ V₂) :
    (f.appLE U V₁ h₁ ≫ X.presheaf.map (homOfLE hV').op) ≫ X.presheaf.map (homOfLE hWV').op =
      f.appLE U V₂ h₂ ≫ X.presheaf.map (homOfLE hW₂).op := by
  rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]

private theorem appLE_comp_ΓIsoTop {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
    {U : Y.Opens} (hU : U = f.opensRange) (hle : ⊤ ≤ f ⁻¹ᵁ U) :
    ((IsOpenImmersion.ΓIsoTop f).hom ≫ Y.presheaf.map (eqToHom hU).op) ≫
        f.appLE U ⊤ hle = 𝟙 _ := by
  subst hU
  change ((f.appIso ⊤).inv ≫ Y.presheaf.map (eqToHom (Scheme.Hom.image_top_eq_opensRange f).symm).op) ≫
      Y.presheaf.map (eqToHom rfl).op ≫ f.appLE f.opensRange ⊤ hle = 𝟙 _
  rw [Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.map_appLE, ← Scheme.Hom.appIso_hom']
  exact (f.appIso ⊤).inv_hom_id

private theorem secPullback_comp_secRes {K : Type} [CommRing K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX) {U₁ U₂ : Y.Opens} {V : X.Opens}
    (hU : U₂ ≤ U₁) (hV : V ≤ f ⁻¹ᵁ U₂) (hV₁ : V ≤ f ⁻¹ᵁ U₁) :
    (secPullback hf hV).comp (secRes sY hU) = secPullback hf hV₁ := by
  apply AlgHom.ext; intro r
  apply (secToΓ sX V).injective
  rw [AlgHom.comp_apply, secToΓ_pullback, secToΓ_res, secToΓ_pullback]
  change (Y.presheaf.map (homOfLE hU).op ≫ f.appLE U₂ V hV).hom (secToΓ sY U₁ r) = _
  rw [Scheme.Hom.map_appLE]

private theorem secRes_comp_secPullback' {K : Type} [CommRing K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX) {U : Y.Opens} {V₁ V₂ : X.Opens}
    (hV : V₂ ≤ V₁) (h₁ : V₁ ≤ f ⁻¹ᵁ U) (h₂ : V₂ ≤ f ⁻¹ᵁ U) :
    (secRes sX hV).comp (secPullback hf h₁) = secPullback hf h₂ := by
  apply AlgHom.ext; intro r
  apply (secToΓ sX V₂).injective
  rw [AlgHom.comp_apply, secToΓ_res, secToΓ_pullback, secToΓ_pullback]
  change (f.appLE U V₁ h₁ ≫ X.presheaf.map (homOfLE hV).op).hom (secToΓ sY U r) = _
  rw [Scheme.Hom.appLE_map]

private theorem secPullback_comp_of_eq {K : Type} [CommRing K] {X Y Z W : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {sW : W ⟶ Spec (CommRingCat.of K)}
    {f₁ : X ⟶ Y} {g₁ : Y ⟶ W} {f₂ : X ⟶ Z} {g₂ : Z ⟶ W}
    (hf₁ : f₁ ≫ sY = sX) (hg₁ : g₁ ≫ sW = sY) (hf₂ : f₂ ≫ sZ = sX) (hg₂ : g₂ ≫ sW = sZ)
    (hsq : f₁ ≫ g₁ = f₂ ≫ g₂) {U : W.Opens} {V₁ : Y.Opens} {V₂ : Z.Opens} {T : X.Opens}
    (h1 : V₁ ≤ g₁ ⁻¹ᵁ U) (h2 : T ≤ f₁ ⁻¹ᵁ V₁) (h3 : V₂ ≤ g₂ ⁻¹ᵁ U) (h4 : T ≤ f₂ ⁻¹ᵁ V₂)
    (x : Sec sW U) :
    secPullback hf₁ h2 (secPullback hg₁ h1 x) = secPullback hf₂ h4 (secPullback hg₂ h3 x) := by
  apply (secToΓ sX T).injective
  rw [secToΓ_pullback, secToΓ_pullback, secToΓ_pullback, secToΓ_pullback]
  change (g₁.appLE U V₁ h1 ≫ f₁.appLE V₁ T h2).hom (secToΓ sW U x) =
    (g₂.appLE U V₂ h3 ≫ f₂.appLE V₂ T h4).hom (secToΓ sW U x)
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ : Γ(W, U) ⟶ Γ(X, T) ↦ φ.hom (secToΓ sW U x))
    (KunnethPullbackAux.appLE_eq_of_eq hsq U T _)

private theorem secRes_pullback_comp {K : Type} [CommRing K] {X Y Z : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : Z.Opens} {V : Y.Opens} {T₁ T₂ : X.Opens}
    (h1 : V ≤ g ⁻¹ᵁ U) (h2 : T₁ ≤ f ⁻¹ᵁ V) (hT : T₂ ≤ T₁)
    (hfg : T₂ ≤ (f ≫ g) ⁻¹ᵁ U) (x : Sec sZ U) :
    secPullback ((Category.assoc f g sZ).trans ((congrArg (f ≫ ·) hg).trans hf)) hfg x =
      secRes sX hT (secPullback hf h2 (secPullback hg h1 x)) := by
  apply (secToΓ sX T₂).injective
  rw [secToΓ_pullback, secToΓ_res, secToΓ_pullback, secToΓ_pullback]
  change _ = ((g.appLE U V h1 ≫ f.appLE V T₁ h2) ≫ X.presheaf.map (homOfLE hT).op).hom (secToΓ sZ U x)
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_map]

private theorem bijective_secPullback_of_image {K : Type} [CommRing K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ sY = sX)
    {U : X.Opens} {V : Y.Opens} (himg : f ''ᵁ U = V) (h : U ≤ f ⁻¹ᵁ V) :
    Function.Bijective (secPullback hf h) := by
  have hcomp : (secToΓ sX U) ∘ (secPullback hf h) = (f.appLE V U h).hom ∘ (secToΓ sY V) :=
    funext fun x ↦ secToΓ_pullback hf h x
  exact ((secToΓ sX U).bijective.of_comp_iff' _).mp
    (hcomp ▸ (KunnethPullbackAux.bijective_appLE_of_eq f himg h).comp (secToΓ sY V).bijective)

private theorem bijective_deRhamMap_of_bijective {K A B : Type} [CommRing K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (φ : A →ₐ[K] B) (hφ : Function.Bijective φ) (p : ℕ) :
    Function.Bijective (deRhamMap φ p) :=
  (formsEquiv (AlgEquiv.ofBijective φ hφ) p).bijective

private theorem image_inter_eq {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
    {m q : ℕ} (V : Fin m → X.Opens) (α : Fin (q + 1) → Fin m) :
    f ''ᵁ opensInter V α = opensInter (fun i ↦ f ''ᵁ V i) α := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_opensInter _ _ _).mpr fun i ↦ ⟨x, (mem_opensInter V α x).mp hx i, rfl⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_opensInter _ _ y).mp hy 0
    refine ⟨x, (mem_opensInter V α x).mpr fun i ↦ ?_, rfl⟩
    obtain ⟨z, hz, hzx⟩ := (mem_opensInter _ _ _).mp hy i
    exact f.isOpenEmbedding.injective hzx ▸ hz

private theorem imagePullback_isQuasiIso {K : Type} [Field K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ sY = sX)
    {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) :
    (coefficientColumnPullback hf (fun i ↦ f ''ᵁ V i) V id
      (fun i ↦ (f.preimage_image_eq (V i)).ge) p).IsQuasiIso := by
  apply KChainMap.isQuasiIso_of_bijective
  intro n
  cases n with
  | negSucc _ =>
    change Function.Bijective (0 : PUnit →ₗ[K] PUnit)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | ofNat q =>
    have hα (α : Fin (q + 1) → Fin m) : Function.Bijective
        (deRhamMap (secPullback hf
          (show opensInter V α ≤ f ⁻¹ᵁ opensInter (fun i ↦ f ''ᵁ V i) (id ∘ α) from
            fun x hx ↦ (mem_opensInter (fun i ↦ f ''ᵁ V i) (id ∘ α) (f x)).mpr fun i ↦
              ⟨x, (mem_opensInter V α x).mp hx i, rfl⟩)) p) :=
      bijective_deRhamMap_of_bijective (secPullback hf _)
        (bijective_secPullback_of_image f hf (image_inter_eq f V α) _) p
    exact ⟨fun x y hxy ↦ funext fun α ↦ (hα α).injective (congrFun hxy α),
      fun y ↦ ⟨fun α ↦ ((hα α).surjective (y α)).choose,
        funext fun α ↦ ((hα α).surjective (y α)).choose_spec⟩⟩

private theorem secEquivOfAffineChart_top_id {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (sX : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of K))
    (hg : 𝟙 _ ≫ sX = affineStructure K A)
    (hU : Scheme.Hom.opensRange (𝟙 (Spec (CommRingCat.of A))) = ⊤) (x : Sec sX ⊤) :
    secEquivOfAffineChart sX (𝟙 _) hg ⊤ hU x =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom (secToΓ sX ⊤ x) := by
  have hgen : ∀ (U : (Spec (CommRingCat.of A)).Opens)
      (hU : Scheme.Hom.opensRange (𝟙 (Spec (CommRingCat.of A))) = U) (x : Sec sX U),
      secEquivOfAffineChart sX (𝟙 _) hg U hU x =
        (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
          ((Scheme.Hom.appLE (𝟙 (Spec (CommRingCat.of A))) U ⊤
            (fun z _ ↦ hU ▸ ⟨z, rfl⟩)).hom (secToΓ sX U x)) := by
    intro U hU; subst hU; intro _; rfl
  rw [hgen ⊤ hU x]
  have hid : Scheme.Hom.appLE (𝟙 (Spec (CommRingCat.of A))) ⊤ ⊤ (fun z _ ↦ hU ▸ ⟨z, rfl⟩) = 𝟙 _ := by
    rw [← appTop_eq_appLE]
    rfl
  rw [hid]; rfl

private theorem secEquivOfAffineChart_apply {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (g : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion g]
    (hg : g ≫ sX = affineStructure K A) (s : Sec sX g.opensRange) :
    secEquivOfAffineChart sX g hg g.opensRange rfl s =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
        ((g.appLE g.opensRange ⊤ (fun x _ ↦ ⟨x, rfl⟩)).hom (secToΓ sX g.opensRange s)) := rfl

private theorem deRhamMap_comp3_eq {K A B C D E F : Type}
    [CommRing K] [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E] [CommRing F]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D] [Algebra K E] [Algebra K F]
    (f₁ : A →ₐ[K] B) (f₂ : B →ₐ[K] C) (f₃ : C →ₐ[K] F)
    (g₁ : A →ₐ[K] D) (g₂ : D →ₐ[K] E) (g₃ : E →ₐ[K] F)
    (h : (f₃.comp f₂).comp f₁ = (g₃.comp g₂).comp g₁) (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap f₃ p (deRhamMap f₂ p (deRhamMap f₁ p ω)) =
      deRhamMap g₃ p (deRhamMap g₂ p (deRhamMap g₁ p ω)) := by
  rw [← deRhamMap_comp_apply f₃ f₂, ← deRhamMap_comp_apply (f₃.comp f₂) f₁,
    ← deRhamMap_comp_apply g₃ g₂, ← deRhamMap_comp_apply (g₃.comp g₂) g₁, h]

private theorem deRhamMap_eq_of_comp5 {K R A B C D E F : Type}
    [CommRing K] [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [CommRing E] [CommRing F]
    [Algebra K R] [Algebra K A] [Algebra K B] [Algebra K C]
    [Algebra K D] [Algebra K E] [Algebra K F]
    (f₁ : R →ₐ[K] A) (f₂ : A →ₐ[K] F)
    (g₁ : R →ₐ[K] B) (g₂ : B →ₐ[K] C) (g₃ : C →ₐ[K] D) (g₄ : D →ₐ[K] E) (g₅ : E →ₐ[K] F)
    (h : f₂.comp f₁ = g₅.comp (g₄.comp (g₃.comp (g₂.comp g₁)))) (p : ℕ)
    (η : deRhamModule K R p) :
    deRhamMap f₂ p (deRhamMap f₁ p η) =
      deRhamMap g₅ p (deRhamMap g₄ p (deRhamMap g₃ p (deRhamMap g₂ p (deRhamMap g₁ p η)))) := by
  rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply, ← deRhamMap_comp_apply,
    ← deRhamMap_comp_apply, ← deRhamMap_comp_apply, h]
  simp only [AlgHom.comp_assoc]

private theorem localizationToIntersection_symm_secRes {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} (hW : IsAffineOpen W)
    {c k : ℕ} (t : Fin (c + 1) → Sec s W) (α : Fin (k + 1) ↪o Fin (c + 1)) (a : Sec s W) :
    locSubMapK (K := K) t (Finset.subset_univ (ordFinset α))
      ((localizationToIntersection s hW t α).symm
        (secRes s (opensInter_le_of_le (basicOpenFam_le s t) α) a)) =
      algebraMap (Sec s W) (LocFull (Sec s W) t) a := by
  change locSubMap t (Finset.subset_univ (ordFinset α))
    ((localizationToIntersection s hW t α).symm _) = _
  rw [← localizationToIntersection_algebraMap s hW t α a, AlgEquiv.symm_apply_apply,
    locSubMap_algebraMap]

private theorem isUnit_secRes_opensInter_basicOpen {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m n : ℕ}
    (t : Fin m → Sec s W) (α : Fin (n + 1) → Fin m) (j : Fin (n + 1)) :
    IsUnit (secRes s (opensInter_le_of_le (basicOpenFam_le s t) α) (t (α j))) := by
  have h : IsUnit (secRes s (basicOpenFam_le s t (α j)) (t (α j))) := by
    have h0 := (X.toRingedSpace.isUnit_res_basicOpen (secToΓ s W (t (α j)))).map
      (secToΓ s (basicOpenFam s t (α j))).symm.toRingHom
    change IsUnit ((secToΓ s (basicOpenFam s t (α j))).symm
      ((X.presheaf.map (homOfLE (basicOpenFam_le s t (α j))).op).hom (secToΓ s W (t (α j))))) at h0
    rw [← secToΓ_res, RingEquiv.symm_apply_apply] at h0
    exact h0
  have hi := opensInter_le (basicOpenFam s t) α j
  have h' := h.map (secRes s hi).toRingHom
  change IsUnit ((secRes s hi).comp (secRes s (basicOpenFam_le s t (α j))) (t (α j))) at h'
  rw [secRes_comp] at h'
  exact h'

private theorem locFullAlgHom_isUnit {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {r : ℕ} (φ : A →ₐ[K] B) (t : Fin r → A) :
    IsUnit (((IsScalarTower.toAlgHom K B (LocFull B (φ ∘ t))).comp φ).toRingHom
      (prodSub t Finset.univ)) := by
  change IsUnit (algebraMap B (LocFull B (φ ∘ t)) (φ (prodSub t Finset.univ)))
  have h : φ (prodSub t Finset.univ) = prodSub (φ ∘ t) Finset.univ := by
    simp only [prodSub_eq, map_prod, Function.comp_apply]
  rw [h]
  exact IsLocalization.Away.algebraMap_isUnit _

private def locFullAlgHom {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {r : ℕ} (φ : A →ₐ[K] B) (t : Fin r → A) :
    LocFull A t →ₐ[K] LocFull B (φ ∘ t) :=
  IsLocalization.Away.liftAlgHom (prodSub t Finset.univ)
    (f := (IsScalarTower.toAlgHom K B (LocFull B (φ ∘ t))).comp φ)
    (locFullAlgHom_isUnit φ t)

private theorem locFullAlgHom_algebraMap {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {r : ℕ} (φ : A →ₐ[K] B) (t : Fin r → A) (a : A) :
    locFullAlgHom φ t (algebraMap A (LocFull A t) a) =
      algebraMap B (LocFull B (φ ∘ t)) (φ a) :=
  IsLocalization.Away.lift_eq (prodSub t Finset.univ) (locFullAlgHom_isUnit φ t) a

private theorem locFullAlgHom_comp {K A B C : Type} [Field K] [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] {r : ℕ}
    (f₁ : A →ₐ[K] B) (f₂ : B →ₐ[K] C) (t : Fin r → A) :
    (locFullAlgHom f₂ (f₁ ∘ t)).comp (locFullAlgHom f₁ t) =
      locFullAlgHom (f₂.comp f₁) t := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t Finset.univ))
  apply RingHom.ext; intro a
  change locFullAlgHom f₂ (f₁ ∘ t) (locFullAlgHom f₁ t (algebraMap A (LocFull A t) a)) =
    locFullAlgHom (f₂.comp f₁) t (algebraMap A (LocFull A t) a)
  rw [locFullAlgHom_algebraMap, locFullAlgHom_algebraMap, locFullAlgHom_algebraMap]
  rfl

private theorem locFullAlgHom_id {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {r : ℕ} (t : Fin r → A) :
    locFullAlgHom (AlgHom.id K A) t = AlgHom.id K (LocFull A t) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t Finset.univ))
  apply RingHom.ext; intro a
  exact locFullAlgHom_algebraMap (AlgHom.id K A) t a

private theorem coherentFractionEquiv_genFracMap_mkQ {K A B : Type} [Field K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] {r : ℕ}
    (φ : A →ₐ[K] B) (t : Fin r → A) (p : ℕ) (ω : deRhamModule K (LocFull A t) p) :
    coherentFractionEquiv (φ ∘ t) p
        (genFracMap φ t p ((coherentFractionEquiv t p).symm ((localDeRhamSub K A t p).mkQ ω))) =
      (localDeRhamSub K B (φ ∘ t) p).mkQ (deRhamMap (locFullAlgHom φ t) p ω) := by
  unfold QcrGysinBTCoherentRowSeal.genFracMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

private theorem coherentQuotient_smul {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {r : ℕ} (t : Fin r → A) (p : ℕ) (a : A) (ω : deRhamModule K (LocFull A t) p) :
    coherentQuotient (K := K) t p (algebraMap A (LocFull A t) a • ω) =
      a • coherentQuotient (K := K) t p ω := by
  rw [algebraMap_smul (LocFull A t) a ω]
  change ((fractionBoundaries (deRhamModule K A p) t).mkQ.comp
    ((deRhamModuleBaseChange K A (LocFull A t) p).symm.restrictScalars A).toLinearMap) (a • ω) = _
  exact map_smul _ a ω

private theorem genFracMap_coherentQuotient {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {r : ℕ} (φ : A →ₐ[K] B) (t : Fin r → A) (p : ℕ)
    (ω : deRhamModule K (LocFull A t) p) :
    genFracMap φ t p (coherentQuotient (K := K) t p ω) =
      coherentQuotient (K := K) (φ ∘ t) p (deRhamMap (locFullAlgHom φ t) p ω) :=
  (coherentFractionEquiv (φ ∘ t) p).injective
    ((coherentFractionEquiv_genFracMap_mkQ φ t p ω).trans
      ((coherentFractionEquiv (φ ∘ t) p).apply_symm_apply _).symm)

private theorem coherentQuotient_surjective {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {r : ℕ} (t : Fin r → A) (p : ℕ) :
    Function.Surjective (coherentQuotient (K := K) t p) :=
  (coherentFractionEquiv t p).symm.surjective.comp (localDeRhamSub K A t p).mkQ_surjective

private theorem genFracMap_smul {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {r : ℕ} (φ : A →ₐ[K] B) (t : Fin r → A) (p : ℕ)
    (a : A) (x : GenFrac (deRhamModule K A p) t) :
    genFracMap φ t p (a • x) = φ a • genFracMap φ t p x := by
  obtain ⟨ω, rfl⟩ := coherentQuotient_surjective t p x
  rw [← coherentQuotient_smul, genFracMap_coherentQuotient, genFracMap_coherentQuotient,
    deRhamMap_smul, locFullAlgHom_algebraMap, coherentQuotient_smul]

private theorem genFracMap_id {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {r : ℕ} (t : Fin r → A) (p : ℕ) (z : GenFrac (deRhamModule K A p) t) :
    genFracMap (AlgHom.id K A) t p z = z := by
  obtain ⟨ω, rfl⟩ := coherentQuotient_surjective t p z
  rw [genFracMap_coherentQuotient]
  have hid : deRhamMap (locFullAlgHom (AlgHom.id K A) t) p ω = ω :=
    (congrArg (fun (φ : LocFull A t →ₐ[K] LocFull A t) ↦ deRhamMap φ p ω)
      (locFullAlgHom_id t)).trans (by rw [deRhamMap_id, LinearMap.id_apply])
  exact congrArg (coherentQuotient (K := K) t p) hid

private theorem genFracMap_comp {K A B C : Type} [Field K] [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] {r : ℕ}
    (f₁ : A →ₐ[K] B) (f₂ : B →ₐ[K] C) (t : Fin r → A) (p : ℕ)
    (z : GenFrac (deRhamModule K A p) t) :
    genFracMap f₂ (f₁ ∘ t) p (genFracMap f₁ t p z) =
      genFracMap (f₂.comp f₁) t p z := by
  obtain ⟨ω, rfl⟩ := coherentQuotient_surjective t p z
  rw [genFracMap_coherentQuotient, genFracMap_coherentQuotient, genFracMap_coherentQuotient,
    ← deRhamMap_comp_apply, locFullAlgHom_comp]
  rfl

private def chartFractionCast {K A : Type} [Field K] [CommRing A] [Algebra K A] {r : ℕ}
    {t u : Fin r → A} (h : t = u) (p : ℕ) :
    GenFrac (deRhamModule K A p) t →ₗ[K] GenFrac (deRhamModule K A p) u := by
  subst u; exact LinearMap.id

private def chartFractionPullback {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {r : ℕ} (e : A ≃ₐ[K] B) (t : Fin r → A) (p : ℕ) :
    GenFrac (deRhamModule K B p) (e ∘ t) →ₗ[K] GenFrac (deRhamModule K A p) t := by
  have h : e.symm.toAlgHom ∘ (e ∘ t) = t := funext fun i ↦ e.symm_apply_apply (t i)
  exact (chartFractionCast h p).comp (genFracMap e.symm.toAlgHom (e ∘ t) p)

private theorem genFracMap_comp_cast {K A B C : Type} [Field K] [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] {r : ℕ}
    (f₁ : A →ₐ[K] B) (f₂ : B →ₐ[K] C) (g : A →ₐ[K] C) (hfg : f₂.comp f₁ = g)
    (t : Fin r → A) (u : Fin r → B) (hu : f₁ ∘ t = u) (v : Fin r → C)
    (hv₁ : f₂ ∘ u = v) (hv₂ : g ∘ t = v) (p : ℕ) (z : GenFrac (deRhamModule K A p) t) :
    chartFractionCast hv₁ p (genFracMap f₂ u p (chartFractionCast hu p (genFracMap f₁ t p z))) =
      chartFractionCast hv₂ p (genFracMap g t p z) := by
  subst hfg; subst hu; subst hv₁
  exact genFracMap_comp f₁ f₂ t p z

private theorem chartFractionPullback_comp_genFracMap {K A B : Type} [Field K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] {r : ℕ}
    (e : A ≃ₐ[K] B) (t : Fin r → A) (p : ℕ) (x : GenFrac (deRhamModule K B p) (e ∘ t)) :
    genFracMap e.toAlgHom t p (chartFractionPullback e t p x) = x := by
  have hcomp : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K B :=
    AlgHom.ext e.apply_symm_apply
  have h := genFracMap_comp_cast e.symm.toAlgHom e.toAlgHom (AlgHom.id K B) hcomp
    (e ∘ t) t (funext fun i ↦ e.symm_apply_apply (t i)) (e ∘ t) rfl rfl p x
  exact h.trans (genFracMap_id (e ∘ t) p x)

private theorem chartFractionPullback_genFrac {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {r : ℕ} (e : A ≃ₐ[K] B) (t : Fin r → A) (p : ℕ)
    (ω : deRhamModule K B p) :
    chartFractionPullback e t p (genFrac ω (e ∘ t)) =
      genFrac (deRhamMap e.symm.toAlgHom p ω) t := by
  have hgen : ∀ (u : Fin r → A) (hu : e.symm.toAlgHom ∘ (e ∘ t) = u),
      chartFractionCast hu p (genFracMap e.symm.toAlgHom (e ∘ t) p (genFrac ω (e ∘ t))) =
        genFrac (deRhamMap e.symm.toAlgHom p ω) u := by
    intro u hu; subst hu
    exact genFracMap_genFrac e.symm.toAlgHom (e ∘ t) p ω
  exact hgen t (funext fun i ↦ e.symm_apply_apply (t i))

private theorem comp3_linearEquiv_apply {K : Type} [Field K]
    {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module K A] [Module K B] [Module K C] [Module K D]
    (e1 : A ≃ₗ[K] B) (r : A →ₗ[K] C) (e2 : C ≃ₗ[K] D) (y : A) :
    (e2.toLinearMap.comp (r.comp e1.symm.toLinearMap)) (e1 y) = e2 (r y) :=
  congrArg (fun z ↦ e2 (r z)) (e1.symm_apply_apply y)

private theorem equiv_comp_symm_apply {K : Type} [Field K]
    {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module K A] [Module K B] [Module K C]
    (e : B ≃ₗ[K] C) (f : A →ₗ[K] C) (x : A) :
    e ((e.symm.toLinearMap.comp f) x) = f x :=
  e.apply_symm_apply (f x)

private theorem comp3_toAddMonoidHom_apply {R : Type} [Semiring R]
    {A B C D : Type} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] [AddCommMonoid D]
    [Module R A] [Module R B] [Module R C] [Module R D]
    (f : C →ₗ[R] D) (g : B →ₗ[R] C) (h : A →ₗ[R] B) (x : A) :
    (f.comp (g.comp h)).toAddMonoidHom x = f (g (h x)) := rfl

private theorem principalFractionEquiv_apply_3 {K : Type} [Field K] [CharZero K]
    {X : Scheme} [X.IsSeparated] (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
    (hW : IsAffineOpen W) (t : Fin 4 → Sec s W) (p : ℕ)
    (y : (cechCohomComplex s (basicOpenFam s t) p).H 3) :
    principalFractionEquiv (c := 2) s hW t p y =
      principalCechToFraction (c := 3) s hW t p y :=
  LinearEquiv.ofBijective_apply (principalCechToFraction (c := 3) s hW t p) y

private theorem principalCoherentEnlarge_cech_3 {K : Type} [Field K] [CharZero K]
    {X : Scheme} [X.IsSeparated] (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
    (hW : IsAffineOpen W) (t u : Fin 4 → Sec s W) (p : ℕ)
    (hle : (⨆ i, basicOpenFam s u i) ≤ ⨆ i, basicOpenFam s t i)
    (y : (cechCohomComplex s (basicOpenFam s t) p).H 3) :
    principalCoherentEnlarge (c := 2) s hW t p u hle
        (principalCechToFraction (c := 3) s hW t p y) =
      principalCechToFraction (c := 3) s hW u p
        (coherentOpenRestriction s (basicOpenFam s t) (basicOpenFam s u)
          (fun _ ↦ hW.basicOpen _) (fun _ ↦ hW.basicOpen _) hle p 3 y) := by
  rw [← principalFractionEquiv_apply_3 s hW t p y,
      ← principalFractionEquiv_apply_3 s hW u p _]
  exact comp3_linearEquiv_apply (principalFractionEquiv (c := 2) s hW t p)
    (coherentOpenRestriction s (basicOpenFam s t) (basicOpenFam s u)
      (fun _ ↦ hW.basicOpen _) (fun _ ↦ hW.basicOpen _) hle p 3)
    (principalFractionEquiv (c := 2) s hW u p) y

private theorem chartFractionCast_pullback_eq {K : Type} [Field K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (hTopX : IsAffineOpen (⊤ : X.Opens))
    {c : ℕ} (t : Fin (c + 1) → Sec sY ⊤) (u v : Fin (c + 1) → Sec sX ⊤) (hu : u = v)
    (hle : ∀ k, basicOpenFam sX u k ≤ f ⁻¹ᵁ basicOpenFam sY t k)
    (hle' : ∀ k, basicOpenFam sX v k ≤ f ⁻¹ᵁ basicOpenFam sY t k)
    (p : ℕ) (w : (cechCohomComplex sY (basicOpenFam sY t) p).H (Int.ofNat c)) :
    chartFractionCast hu p (principalCechToFraction sX hTopX u p
      ((coefficientColumnPullback hf (basicOpenFam sY t) (basicOpenFam sX u) id hle p).mapH
        (Int.ofNat c) w)) =
    principalCechToFraction sX hTopX v p
      ((coefficientColumnPullback hf (basicOpenFam sY t) (basicOpenFam sX v) id hle' p).mapH
        (Int.ofNat c) w) := by
  subst hu; rfl

private def ovFractionCast (w' : GenFrac (deRhamSec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ 7)
    (overlapCoordinates ∘ monicOverlapFour)) : OverlapFractions := by
  let F := genFracMap overlapCoordinates.symm.toAlgHom (overlapCoordinates ∘ monicOverlapFour) 7
  have h : overlapCoordinates.symm.toAlgHom ∘ (overlapCoordinates ∘ monicOverlapFour) = monicOverlapFour :=
    funext fun i ↦ overlapCoordinates.symm_apply_apply (monicOverlapFour i)
  change GenFrac (deRhamModule GenericField S 7) monicOverlapFour
  exact (h ▸ F) w'

private theorem ovFractionCast_eq_cast (z : GenFrac (deRhamSec overlapStructure ⊤ 7)
    (overlapCoordinates ∘ monicOverlapFour)) :
    ovFractionCast z = chartFractionCast
      (funext fun i ↦ overlapCoordinates.symm_apply_apply (monicOverlapFour i)) 7
      (genFracMap overlapCoordinates.symm.toAlgHom (overlapCoordinates ∘ monicOverlapFour) 7 z) := by
  have hgen : ∀ (u : Fin 4 → S) (hu : overlapCoordinates.symm.toAlgHom ∘ (overlapCoordinates ∘ monicOverlapFour) = u),
      (hu ▸ genFracMap overlapCoordinates.symm.toAlgHom (overlapCoordinates ∘ monicOverlapFour) 7) z =
        chartFractionCast hu 7 (genFracMap overlapCoordinates.symm.toAlgHom (overlapCoordinates ∘ monicOverlapFour) 7 z) := by
    intro u hu; subst hu; rfl
  exact hgen monicOverlapFour (funext fun i ↦ overlapCoordinates.symm_apply_apply (monicOverlapFour i))

private theorem firstPower_pullback_closed {K : Type} [Field K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX) {W : Y.Opens} {c m : ℕ}
    (t : Fin (c + 2) → Sec sY W) (U : Fin m → X.Opens)
    (ρ : Fin m → Fin (c + 2)) (hρ : ∀ k, U k ≤ f ⁻¹ᵁ basicOpenFam sY t (ρ k))
    {p : ℕ} (ω : deRhamSec sY W p) (z : cechObj sX U p (c + 1))
    (hz : familyCechPullback hf (basicOpenFam sY t) U ρ hρ p (c + 1)
        (QcrGysinBTMatrixUnionDet.firstPowerCechCochain sY t ω) = z) :
    cechDiff sX U p (c + 1) z = 0 := by
  subst hz
  exact (LinearMap.congr_fun ((coefficientColumnPullback hf (basicOpenFam sY t) U ρ hρ p).comm
      (Int.ofNat (c + 1))) (QcrGysinBTMatrixUnionDet.firstPowerCechCochain sY t ω)).trans
    ((congrArg (familyCechPullback hf (basicOpenFam sY t) U ρ hρ p (c + 2))
      (QcrGysinBTMatrixUnionDet.firstPowerCechCochain_closed sY t ω)).trans (map_zero _))

end CoreUtilities

section DivisorPullback

variable {K : Type} [Field K] [CharZero K]
variable {M₁ U₁ Z₁ M₂ U₂ Z₂ : Scheme}
variable [M₁.IsSeparated] [U₁.IsSeparated] [Z₁.IsSeparated]
variable [M₂.IsSeparated] [U₂.IsSeparated] [Z₂.IsSeparated]
variable {sM₁ : M₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
variable {sZ₁ : Z₁ ⟶ Spec (CommRingCat.of K)}
variable {sM₂ : M₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
variable {sZ₂ : Z₂ ⟶ Spec (CommRingCat.of K)}
variable {j₁ : U₁ ⟶ M₁} {i₁ : Z₁ ⟶ M₁} {j₂ : U₂ ⟶ M₂} {i₂ : Z₂ ⟶ M₂}
variable {hj₁ : j₁ ≫ sM₁ = sU₁} {hi₁ : i₁ ≫ sM₁ = sZ₁}
variable {hj₂ : j₂ ≫ sM₂ = sU₂} {hi₂ : i₂ ≫ sM₂ = sZ₂}
variable {D₁ : SmoothDivisorData (K := K) hj₁ hi₁}
variable {D₂ : SmoothDivisorData (K := K) hj₂ hi₂}
variable {fM : M₂ ⟶ M₁} {fU : U₂ ⟶ U₁} {fZ : Z₂ ⟶ Z₁}
variable {hfM : fM ≫ sM₁ = sM₂} {hfU : fU ≫ sU₁ = sU₂} {hfZ : fZ ≫ sZ₁ = sZ₂}
variable (F : SmoothDivisorHom D₁ D₂ hfM hfU hfZ)

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing
attribute [local instance 2000] formsGroup formsModule formsKModule

private def logCoefficientPullback (p q : ℕ) :
    D₁.logBicomplex.obj p q →ₗ[K] D₂.logBicomplex.obj p q where
  toFun c := ⟨fun α ↦ deRhamMap (secPullback hfU (F.interU_le α)) p (c.val (F.ρ ∘ α)),
    fun α ↦ by
      obtain ⟨u, hu⟩ := F.hUnit α
      exact deRhamMap_mem_logForms_of_unit_mul (F.sqU_alg α) u hu p (c.property (F.ρ ∘ α))⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' a c := Subtype.ext (funext fun α ↦
    map_smul (deRhamMap (secPullback hfU (F.interU_le α)) p) a (c.val (F.ρ ∘ α)))

omit [CharZero K] in
private theorem logCoefficientPullback_diff (p q : ℕ) (c : D₁.logBicomplex.obj p q) :
    D₂.logBicomplex.dV p q (logCoefficientPullback F p q c) =
      logCoefficientPullback F p (q + 1) (D₁.logBicomplex.dV p q c) :=
  Subtype.ext (familyCechPullback_diff hfU D₁.covU.open_ D₂.covU.open_ F.ρ F.hρU p q c.val)

/-- Pullback of logarithmic forms at fixed form degree. -/
def logarithmicColumnPullback (p : ℕ) :
    KChainMap (KBicomplexHom.colComplex D₁.logBicomplex p)
      (KBicomplexHom.colComplex D₂.logBicomplex p) where
  f d := match d with
    | Int.ofNat q => logCoefficientPullback F p q
    | Int.negSucc _ => 0
  comm d := match d with
    | Int.ofNat q => LinearMap.ext (logCoefficientPullback_diff F p q)
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

omit [CharZero K] in
private theorem regularLogColumn_natural (p : ℕ) :
    (regularLogColumn D₂ p).comp
        (coefficientColumnPullback hfM D₁.covM.open_ D₂.covM.open_ F.ρ F.hρM p) =
      (logarithmicColumnPullback F p).comp (regularLogColumn D₁ p) := by
  apply KChainMap.ext; intro d
  cases d with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext; intro c; apply Subtype.ext; funext α
    change deRhamMap (D₂.mapU α) p
        (deRhamMap (secPullback hfM (F.interM_le α)) p (c (F.ρ ∘ α))) =
      deRhamMap (secPullback hfU (F.interU_le α)) p
        (deRhamMap (D₁.mapU (F.ρ ∘ α)) p (c (F.ρ ∘ α)))
    rw [← deRhamMap_comp_apply, F.sqU_alg α, deRhamMap_comp_apply]

private theorem logResidueColumn_natural (p : ℕ) :
    (logResidueColumn D₂ p).comp (logarithmicColumnPullback F (p + 1)) =
      (coefficientColumnPullback hfZ D₁.covZ.open_ D₂.covZ.open_ F.ρ F.hρZ p).comp
        (logResidueColumn D₁ p) := by
  apply KChainMap.ext; intro d
  cases d with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext; intro c; funext α
    obtain ⟨u, hu⟩ := F.hUnit α
    exact localRes_natural
      (D₁.hLoc (F.ρ ∘ α)) (D₁.hQuot (F.ρ ∘ α)) (D₁.hSmooth (F.ρ ∘ α))
      (D₂.hLoc α) (D₂.hQuot α) (D₂.hSmooth α)
      (F.sqU_alg α) (F.sqZ_alg α) u hu p ⟨c.val (F.ρ ∘ α), c.property (F.ρ ∘ α)⟩

/-- The fixed-degree divisor residue boundary is natural under every morphism of smooth divisor data. -/
theorem coherentDivisorBoundary_natural (p : ℕ) (x : H_cech sZ₁ D₁.covZ p 2) :
    (coefficientColumnPullback hfM D₁.covM.open_ D₂.covM.open_ F.ρ F.hρM (p + 1)).mapH 3
        (coherentDivisorBoundary D₁ p x) =
      coherentDivisorBoundary D₂ p
        ((coefficientColumnPullback hfZ D₁.covZ.open_ D₂.covZ.open_ F.ρ F.hρZ p).mapH 2 x) :=
  coherentBoundary_natural
    (regularLogColumn D₁ (p + 1)) (logResidueColumn D₁ p)
    (regularLogColumn_injective D₁ (p + 1)) (logResidueColumn_surjective D₁ p)
    (logResidueColumn_exact D₁ p)
    (regularLogColumn D₂ (p + 1)) (logResidueColumn D₂ p)
    (regularLogColumn_injective D₂ (p + 1)) (logResidueColumn_surjective D₂ p)
    (logResidueColumn_exact D₂ p)
    (coefficientColumnPullback hfM D₁.covM.open_ D₂.covM.open_ F.ρ F.hρM (p + 1))
    (logarithmicColumnPullback F (p + 1))
    (coefficientColumnPullback hfZ D₁.covZ.open_ D₂.covZ.open_ F.ρ F.hρZ p)
    (regularLogColumn_natural F (p + 1))
    (logResidueColumn_natural F p) x

end DivisorPullback

section ScalarAction

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing
attribute [local instance 2000] formsGroup formsModule formsKModule

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}

/-- Pointwise multiplication by a section on `W` is a natural coefficient operator. -/
private def smulOperator (p : ℕ) (f : Sec s W) : SectionOperator s W p p where
  map T hT :=
    { toFun := fun ω ↦ secRes s hT f • ω
      map_add' := smul_add _
      map_smul' := fun c ω ↦ by
        rw [RingHom.id_apply, smul_comm] }
  natural T U hT hTU ω := by
    change secRes s (hTU.trans hT) f • deRhamSecRes s hTU p ω =
      deRhamSecRes s hTU p (secRes s hT f • ω)
    rw [deRhamSecRes_smul, ← AlgHom.comp_apply, secRes_comp]

private theorem familyOperatorMap_smul_eq_pullback {Y : Scheme}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {fM : X ⟶ Y} (hfM : fM ≫ sY = s)
    {W' : Y.Opens} (hW : W ≤ fM ⁻¹ᵁ W') {m n : ℕ}
    (V : Fin m → Y.Opens) (U : Fin n → X.Opens) (ρ : Fin n → Fin m)
    (hρ : ∀ k, U k ≤ fM ⁻¹ᵁ V (ρ k)) (hV : ∀ i, V i ≤ W') (hU : ∀ k, U k ≤ W)
    (p : ℕ) (g : Sec sY W') :
    (familyOperatorMap U hU (smulOperator s p (secPullback hfM hW g))).comp
        (coefficientColumnPullback hfM V U ρ hρ p) =
      (coefficientColumnPullback hfM V U ρ hρ p).comp
        (familyOperatorMap V hV (smulOperator sY p g)) := by
  apply KChainMap.ext; intro d
  cases d with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext; intro c; funext α
    have hUα : opensInter U α ≤ W := (opensInter_le U α 0).trans (hU (α 0))
    have hVα : opensInter V (ρ ∘ α) ≤ W' := (opensInter_le V (ρ ∘ α) 0).trans (hV (ρ (α 0)))
    have hpull : opensInter U α ≤ fM ⁻¹ᵁ opensInter V (ρ ∘ α) :=
      fun x hx ↦ (mem_opensInter V (ρ ∘ α) (fM x)).mpr fun k ↦
        hρ (α k) ((mem_opensInter U α x).mp hx k)
    change secRes s hUα (secPullback hfM hW g) •
        deRhamMap (secPullback hfM hpull) p (c (ρ ∘ α)) =
      deRhamMap (secPullback hfM hpull) p (secRes sY hVα g • c (ρ ∘ α))
    rw [deRhamMap_smul]
    congr 1
    exact AlgHom.congr_fun (secRes_comp_secPullback hfM hVα hUα hpull hW) g

private theorem coherentOpenRestriction_smul [X.IsSeparated] {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ j, IsAffineOpen (D j))
    (hle : (⨆ j, D j) ≤ ⨆ i, V i)
    (hVW : ∀ i, V i ≤ W) (hDW : ∀ j, D j ≤ W) (p : ℕ) (n : ℤ)
    (f : Sec s W) (x : (cechCohomComplex s V p).H n) :
    coherentOpenRestriction s V D hV hD hle p n
        ((familyOperatorMap V hVW (smulOperator s p f)).mapH n x) =
      (familyOperatorMap D hDW (smulOperator s p f)).mapH n
        (coherentOpenRestriction s V D hV hD hle p n x) := by
  let I : Fin (m * k) → X.Opens := fun i ↦
    V (finProdFinEquiv.symm i).1 ⊓ D (finProdFinEquiv.symm i).2
  have hIW : ∀ i, I i ≤ W := fun i ↦ inf_le_left.trans (hVW _)
  have hIaff : ∀ i, IsAffineOpen (I i) := fun i ↦ (hV _).inf (hD _)
  have hres :
      (familyCechRestrictionMap s V I (fun i ↦ (finProdFinEquiv.symm i).1)
        (fun _ ↦ inf_le_left) p).comp (familyOperatorMap V hVW (smulOperator s p f)) =
      (familyOperatorMap I hIW (smulOperator s p f)).comp
        (familyCechRestrictionMap s V I (fun i ↦ (finProdFinEquiv.symm i).1)
          (fun _ ↦ inf_le_left) p) := by
    apply KChainMap.ext; intro d
    cases d with
    | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
    | ofNat q =>
      apply LinearMap.ext; intro c; funext α
      let ρ : Fin (m * k) → Fin m := fun i ↦ (finProdFinEquiv.symm i).1
      have hIα : opensInter I α ≤ W := (opensInter_le I α 0).trans (hIW (α 0))
      have hVα : opensInter V (ρ ∘ α) ≤ W := (opensInter_le V (ρ ∘ α) 0).trans (hVW (ρ (α 0)))
      have hleα : opensInter I α ≤ opensInter V (ρ ∘ α) :=
        le_iInf fun j ↦ (opensInter_le I α j).trans inf_le_left
      change deRhamSecRes s hleα p (secRes s hVα f • c (ρ ∘ α)) =
        secRes s hIα f • deRhamSecRes s hleα p (c (ρ ∘ α))
      rw [deRhamSecRes_smul, ← AlgHom.comp_apply, secRes_comp]
  unfold coherentOpenRestriction
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have h1 := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH n) hres) x
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at h1
  change (coefficientCoverEquiv s I D hIaff hD _ p n)
      (((familyCechRestrictionMap s V I (fun i ↦ (finProdFinEquiv.symm i).1)
        (fun _ ↦ inf_le_left) p).mapH n)
        (((familyOperatorMap V hVW (smulOperator s p f)).mapH n) x)) = _
  rw [h1]
  exact coefficientCoverEquiv_operator I D hIaff hD _ hIW hDW (smulOperator s p f) n _

private theorem principalCechToFraction_smul (hW : IsAffineOpen W)
    {c : ℕ} (t : Fin (c + 1) → Sec s W) (p : ℕ) (f : Sec s W)
    (x : (cechCohomComplex s (basicOpenFam s t) p).H c) :
    principalCechToFraction s hW t p
        ((familyOperatorMap (basicOpenFam s t) (basicOpenFam_le s t)
          (smulOperator s p f)).mapH c x) =
      f • principalCechToFraction s hW t p x := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    change coherentQuotient t p (algCechDeRhamTopEval t p
      (principalCoefficientRestriction s hW t p c
        (fun α ↦ secRes s (opensInter_le_of_le (basicOpenFam_le s t) α) f • z.val α))) =
      f • coherentQuotient t p (algCechDeRhamTopEval t p
        (principalCoefficientRestriction s hW t p c z.val))
    have hcoeff :
        algCechDeRhamTopEval t p
            (principalCoefficientRestriction s hW t p c
              (fun α ↦ secRes s (opensInter_le_of_le (basicOpenFam_le s t) α) f • z.val α)) =
          algebraMap (Sec s W) (LocFull (Sec s W) t) f •
            algCechDeRhamTopEval t p (principalCoefficientRestriction s hW t p c z.val) := by
      change deRhamMap (locSubMapK t (Finset.subset_univ _)) p
          (deRhamMap (localizationToIntersection s hW t (ordRefl (c + 1))).symm.toAlgHom p
            (secRes s (opensInter_le_of_le (basicOpenFam_le s t) (ordRefl (c + 1))) f •
              z.val (ordRefl (c + 1)))) = _
      rw [deRhamMap_smul, deRhamMap_smul]
      exact congrArg (· • _) (localizationToIntersection_symm_secRes s hW t (ordRefl (c + 1)) f)
    rw [hcoeff]
    exact coherentQuotient_smul t p f _

end ScalarAction

section DivisorScalar

variable {K : Type} [Field K] [CharZero K]
variable {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
variable {sZ : Z ⟶ Spec (CommRingCat.of K)} {j : U ⟶ M} {i : Z ⟶ M}
variable {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
variable (D : SmoothDivisorData (K := K) hj hi)

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing
attribute [local instance 2000] formsGroup formsModule formsKModule

omit [CharZero K] in
private theorem logForms_smul {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (t : A) (p : ℕ) (a : A)
    {ω : deRhamModule K B p} (hω : ω ∈ logForms (K := K) f t p) :
    f a • ω ∈ logForms (K := K) f t p := by
  obtain ⟨⟨γ, hγ⟩, ⟨δ, hδ⟩⟩ := hω
  refine ⟨⟨a • γ, ?_⟩, ?_⟩
  · rw [deRhamMap_smul, hγ, smul_comm]
  · refine ⟨dtWedge (K := K) a p γ + a • δ, ?_⟩
    have hprod : deRhamDiff K B p (f a • ω) =
        dtWedge (K := K) (f a) p ω + f a • deRhamDiff K B p ω := by
      apply Subtype.ext
      change deRhamTotalDiff K B (algebraMap B (DeRhamAlg K B) (f a) * ω.val) =
        ExteriorAlgebra.ι B (KaehlerDifferential.D K B (f a)) * ω.val +
          algebraMap B (DeRhamAlg K B) (f a) * deRhamTotalDiff K B ω.val
      rw [deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes]
    rw [map_add, deRhamMap_dtWedge, deRhamMap_smul, hγ, hδ, hprod, smul_add,
      smul_comm (f t) (f a)]
    congr 1
    apply Subtype.ext
    change ExteriorAlgebra.ι B (KaehlerDifferential.D K B (f a)) * (f t • ω.val) =
      f t • (ExteriorAlgebra.ι B (KaehlerDifferential.D K B (f a)) * ω.val)
    rw [mul_smul_comm]

private theorem localRes_smul {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    {f : A →ₐ[K] B} {g : A →ₐ[K] C} {t : A}
    (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t) (hs : IsSmoothPrincipal K t) (p : ℕ)
    (a : A) (ω : logForms (K := K) f t (p + 1)) :
    localRes f g t hf hg hs p ⟨f a • ω.val, logForms_smul f t (p + 1) a ω.property⟩ =
      g a • localRes f g t hf hg hs p ω := by
  obtain ⟨η, γ, hω⟩ := logForm_decomposition hf hg hs p ω
  have h1 : localRes f g t hf hg hs p ω = deRhamMap g p η :=
    localRes_spec hf hg hs p ω η γ hω
  have h2 : f t • (f a • ω.val) =
      deRhamMap f (p + 1) (dtWedge (K := K) t p (a • η) + t • (a • γ)) := by
    rw [smul_comm, hω, ← deRhamMap_smul]
    congr 1
    rw [smul_add, smul_comm a t γ]
    congr 1
    apply Subtype.ext
    change a • (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * η.val) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * (a • η.val)
    rw [mul_smul_comm]
  rw [localRes_spec hf hg hs p ⟨f a • ω.val, logForms_smul f t (p + 1) a ω.property⟩
    (a • η) (a • γ) h2, deRhamMap_smul, h1]

omit [CharZero K] in
private theorem mapU_secRes_eq {q : ℕ} (α : Fin (q + 1) → Fin D.covM.m) (f : Sec sM ⊤) :
    D.mapU α (secRes sM (show D.covM.inter α ≤ ⊤ from le_top) f) =
      secRes sU (show D.covU.inter α ≤ ⊤ from le_top)
        (secPullback hj (le_preimage_top j ⊤) f) :=
  (AlgHom.congr_fun (secRes_comp_secPullback hj
    (show D.covM.inter α ≤ ⊤ from le_top)
    (show D.covU.inter α ≤ ⊤ from le_top)
    (D.interU_le α) (le_preimage_top j ⊤)) f).symm

omit [CharZero K] in
private theorem mapZ_secRes_eq {q : ℕ} (α : Fin (q + 1) → Fin D.covM.m) (f : Sec sM ⊤) :
    D.mapZ α (secRes sM (show D.covM.inter α ≤ ⊤ from le_top) f) =
      secRes sZ (show D.covZ.inter α ≤ ⊤ from le_top)
        (secPullback hi (le_preimage_top i ⊤) f) :=
  (AlgHom.congr_fun (secRes_comp_secPullback hi
    (show D.covM.inter α ≤ ⊤ from le_top)
    (show D.covZ.inter α ≤ ⊤ from le_top)
    (D.interZ_le α) (le_preimage_top i ⊤)) f).symm

private def logSmulColumn (p : ℕ) (f : Sec sM ⊤) :
    KChainMap (KBicomplexHom.colComplex D.logBicomplex p)
      (KBicomplexHom.colComplex D.logBicomplex p) where
  f d := match d with
    | Int.ofNat q =>
      { toFun := fun c ↦
          ⟨fun α ↦ secRes sU (show D.covU.inter α ≤ ⊤ from le_top)
              (secPullback hj (le_preimage_top j ⊤) f) • c.val α,
           fun α ↦ by
             change secRes sU (show D.covU.inter α ≤ ⊤ from le_top)
               (secPullback hj (le_preimage_top j ⊤) f) • c.val α ∈ logForms (D.mapU α) (D.t α) p
             rw [← mapU_secRes_eq D α f]
             exact logForms_smul (D.mapU α) (D.t α) p
               (secRes sM (show D.covM.inter α ≤ ⊤ from le_top) f) (c.property α)⟩
        map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ smul_add _ _ _)
        map_smul' := fun r c ↦ Subtype.ext (funext fun α ↦ by
          change secRes sU (show D.covU.inter α ≤ ⊤ from le_top)
              (secPullback hj (le_preimage_top j ⊤) f) • (r • c.val α) =
            (RingHom.id K) r • (secRes sU (show D.covU.inter α ≤ ⊤ from le_top)
              (secPullback hj (le_preimage_top j ⊤) f) • c.val α)
          rw [RingHom.id_apply, smul_comm]) }
    | Int.negSucc _ => 0
  comm d := match d with
    | Int.ofNat q => LinearMap.ext fun c ↦ Subtype.ext
        (familyOperator_diff D.covU.open_ (fun _ ↦ le_top)
          (smulOperator sU p (secPullback hj (le_preimage_top j ⊤) f)) q c.val).symm
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

private theorem coherentDivisorBoundary_smul (p : ℕ) (f : Sec sM ⊤)
    (x : H_cech sZ D.covZ p 2) :
    (familyOperatorMap D.covM.open_ (fun _ ↦ le_top) (smulOperator sM (p + 1) f)).mapH 3
        (coherentDivisorBoundary D p x) =
      coherentDivisorBoundary D p
        ((familyOperatorMap D.covZ.open_ (fun _ ↦ le_top)
          (smulOperator sZ p (secPullback hi (le_preimage_top i ⊤) f))).mapH 2 x) := by
  refine coherentBoundary_natural
    (regularLogColumn D (p + 1)) (logResidueColumn D p)
    (regularLogColumn_injective D (p + 1)) (logResidueColumn_surjective D p)
    (logResidueColumn_exact D p)
    (regularLogColumn D (p + 1)) (logResidueColumn D p)
    (regularLogColumn_injective D (p + 1)) (logResidueColumn_surjective D p)
    (logResidueColumn_exact D p)
    (familyOperatorMap D.covM.open_ (fun _ ↦ le_top) (smulOperator sM (p + 1) f))
    (logSmulColumn D (p + 1) f)
    (familyOperatorMap D.covZ.open_ (fun _ ↦ le_top)
      (smulOperator sZ p (secPullback hi (le_preimage_top i ⊤) f)))
    ?_ ?_ x
  · apply KChainMap.ext; intro d
    cases d with
    | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
    | ofNat q =>
      apply LinearMap.ext; intro c; apply Subtype.ext; funext α
      change deRhamMap (D.mapU α) (p + 1)
          (secRes sM (show D.covM.inter α ≤ ⊤ from le_top) f • c α) =
        secRes sU (show D.covU.inter α ≤ ⊤ from le_top)
          (secPullback hj (le_preimage_top j ⊤) f) •
          deRhamMap (D.mapU α) (p + 1) (c α)
      rw [deRhamMap_smul, mapU_secRes_eq D α f]
  · apply KChainMap.ext; intro d
    cases d with
    | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
    | ofNat q =>
      apply LinearMap.ext; intro c; funext α
      let α' : Fin (q + 1) → Fin D.covM.m := α
      have harg :
          (⟨secRes sU (show D.covU.inter α' ≤ ⊤ from le_top)
              (secPullback hj (le_preimage_top j ⊤) f) • c.val α',
            ((logSmulColumn D (p + 1) f).f (Int.ofNat q) c).property α'⟩ :
            logForms (K := K) (D.mapU α') (D.t α') (p + 1)) =
          ⟨D.mapU α' (secRes sM (show D.covM.inter α' ≤ ⊤ from le_top) f) • c.val α',
            logForms_smul (D.mapU α') (D.t α') (p + 1)
              (secRes sM (show D.covM.inter α' ≤ ⊤ from le_top) f) (c.property α')⟩ :=
        Subtype.ext (congrArg (· • c.val α') (mapU_secRes_eq D α' f).symm)
      exact (congrArg (localRes (D.mapU α') (D.mapZ α') (D.t α')
          (D.hLoc α') (D.hQuot α') (D.hSmooth α') p) harg).trans
        ((localRes_smul (D.hLoc α') (D.hQuot α') (D.hSmooth α') p
          (secRes sM (show D.covM.inter α' ≤ ⊤ from le_top) f)
          ⟨c.val α', c.property α'⟩).trans (congrArg (· • _) (mapZ_secRes_eq D α' f)))

end DivisorScalar

section OverlapCoordinates

private theorem projectivePrP_structure : projectivePrP ≫ sP = sAmbientP5L := rfl

attribute [local implicit_reducible] projectiveProductCover projStdCover QcrHypersurfaceResidue.sP5
attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing

private theorem normalizationMap_appIso_inv_appLE :
    (normalizationMap.appIso normalizationOverlap).inv ≫
      normalizationMap.appLE (normalizationMap ''ᵁ normalizationOverlap) normalizationOverlap
        (normalizationMap.preimage_image_eq normalizationOverlap).ge = 𝟙 _ := by
  rw [← Scheme.Hom.appIso_hom']
  exact (normalizationMap.appIso normalizationOverlap).inv_hom_id

private theorem normalizationOverlap_image_eq :
    normalizationMap ''ᵁ normalizationOverlap = X₀₁ := by
  have hrange : normalizationMap.opensRange = X₀ := by
    rw [Scheme.Hom.opensRange_pullbackFst, Proj.opensRange_awayι]
    rfl
  have hparam : normalizationOverlap = normalizationMap ⁻¹ᵁ X₁ := by
    have he : overlapParameterSection = projectiveToAmbientSections 0
        (projectivePolynomialMap 0 (projectionForms (R := GenericField) 1)) := by
      change relativeToAmbientSections 0 (normalizedPolynomialMap 0 (projectionForms 1)) = _
      rw [← projectionForms_map 1, normalizedPolynomialMap_map]
      exact RingHom.congr_fun (relativeToAmbientSections_includeRight 0) _
    change (ambientProjectionChart 0).basicOpen overlapParameterSection = _
    rw [he]
    change (ambientProjectionChart 0).basicOpen
      ((ambientChartToProjectiveSpec 0).appTop
        ((Scheme.ΓSpecIso _).inv (projectivePolynomialMap 0 (projectionForms 1)))) = _
    rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
    have hp : projectionChartι 0 ⁻¹ᵁ projectionOpen 1 =
        PrimeSpectrum.basicOpen (projectivePolynomialMap 0 (projectionForms 1)) := by
      rw [projectionOpen, Proj.awayι_preimage_basicOpen projectiveGrading
        (projectionForms_mem_grading 0) Nat.zero_lt_one (projectionForms_mem_grading 1)
        Nat.zero_lt_one]
      congr 1
      apply HomogeneousLocalization.val_injective
      rw [projectivePolynomialMap_homogeneousFraction 0 1 _ (projectionForms_mem_grading 1)]
      simp only [HomogeneousLocalization.Away.isLocalizationElem,
        HomogeneousLocalization.Away.val_mk, pow_one]
    calc
      _ = ambientChartToProjectiveSpec 0 ⁻¹ᵁ (projectionChartι 0 ⁻¹ᵁ projectionOpen 1) :=
        congrArg (fun U ↦ ambientChartToProjectiveSpec 0 ⁻¹ᵁ U) hp.symm
      _ = (ambientChartToProjectiveSpec 0 ≫ projectionChartι 0) ⁻¹ᵁ projectionOpen 1 :=
        (Scheme.Hom.comp_preimage _ _ _).symm
      _ = _ := congrArg (fun f ↦ f ⁻¹ᵁ projectionOpen 1)
        (CategoryTheory.Limits.pullback.condition).symm
  rw [hparam, Scheme.Hom.image_preimage_eq_opensRange_inf, hrange]

private theorem normalizationOverlap_le_overlap :
    normalizationOverlap ≤
      (normalizationMap ≫ ambientToProjective) ⁻¹ᵁ monicOverlapOpen := by
  rw [Scheme.Hom.comp_preimage, QcrGysinBTCoherentEnlarge.overlap_hypersurface,
    ← normalizationOverlap_image_eq]
  exact (normalizationMap.preimage_image_eq normalizationOverlap).ge

private def normToOverlap : normalizationOverlap.toScheme ⟶ monicOverlapOpen.toScheme :=
  (normalizationMap ≫ ambientToProjective).resLE monicOverlapOpen normalizationOverlap
    normalizationOverlap_le_overlap

private theorem normToOverlap_comp_ι :
    normToOverlap ≫ monicOverlapOpen.ι =
      normalizationOverlap.ι ≫ (normalizationMap ≫ ambientToProjective) :=
  Scheme.Hom.resLE_comp_ι _ _

private theorem normToOverlap_comp_prP :
    normToOverlap ≫ (monicOverlapOpen.ι ≫ projectivePrP) =
      normalizationOverlap.ι ≫ (ambientChartToRelative 0 ≫
        Limits.pullback.fst (affineStructure GenericField PfaffianField)
          (affineStructure GenericField (projectionChartRing 0))) := by
  rw [← Category.assoc, normToOverlap_comp_ι, Category.assoc, Category.assoc,
    ambientToProjective_comp_prP, ← ambientChartToRelative_comp_fst 0]

private theorem normToOverlap_comp_pr5 :
    normToOverlap ≫ (monicOverlapOpen.ι ≫ projectivePr5) =
      normalizationOverlap.ι ≫ (ambientChartToProjectiveSpec 0 ≫ projectionChartι 0) := by
  rw [← Category.assoc, normToOverlap_comp_ι, Category.assoc, Category.assoc,
    ambientToProjective_comp_pr5, ← Category.assoc]
  exact congrArg (normalizationOverlap.ι ≫ ·) Limits.pullback.condition

private theorem overlapChartMorphism_comp_prP :
    overlapChartMorphism ≫ projectivePrP = monicOverlapOpen.ι ≫ projectivePrP := by
  simp only [overlapChartMorphism, productForwardChange, Category.assoc, Limits.pullback.lift_fst]

private theorem overlapChartMorphism_comp_pr5 :
    overlapChartMorphism ≫ projectivePr5 = (monicOverlapOpen.ι ≫ projectivePr5) ≫ projChange.hom := by
  simp only [overlapChartMorphism, productForwardChange, Category.assoc, Limits.pullback.lift_snd]

private theorem normToOverlap_appTop_field (c : PfaffianField) :
    (normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom (secToΓ overlapStructure ⊤
        (overlapCoordinates (MvPolynomial.C (algebraMap PfaffianField R c)))) =
      ((normalizationOverlap.ι.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom)
        (ambientPolynomialMap 0 (MvPolynomial.C c)) := by
  change (normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom (secToΓ overlapStructure ⊤
    (overlapRingHom (MvPolynomial.C (algebraMap PfaffianField R c)))) = _
  rw [QcrGysinBTMVImageClose.overlapRingHom_field]
  have hC : productChartPolynomialEquiv 0 (MvPolynomial.C c) =
      secPullback projectivePrP_structure (le_preimage_top _ _)
        (QcrGysinBinding.coefficientSectionsEquiv.symm c) := by
    have ht : (MvPolynomial.C c : MvPolynomial (Fin 5) PfaffianField) =
        MvPolynomial.algebraTensorAlgEquiv GenericField PfaffianField
          (c ⊗ₜ[GenericField] 1) := by
      simp only [MvPolynomial.algebraTensorAlgEquiv_tmul, map_one, Algebra.smul_def, mul_one]
      rfl
    rw [ht]
    simp only [productChartPolynomialEquiv, AlgEquiv.trans_apply,
      AlgEquiv.symm_restrictScalars, AlgEquiv.coe_restrictScalars,
      AlgEquiv.symm_apply_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, map_one]
    change affineProductSectionsEquiv QcrGysinBTTheorem.projectiveProductData
      ((projStdCover GenericField 5).isAffine (0 : Fin 6))
      (QcrGysinBinding.coefficientSectionsEquiv.symm c ⊗ₜ[GenericField] 1) = _
    rw [affineProductSectionsEquiv_tmul, map_one, mul_one]
    rfl
  change (normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
    ((overlapChartMorphism.appLE _ ⊤ _).hom
      (secToΓ sAmbientP5L _ (productChartPolynomialEquiv 0 (MvPolynomial.C c)))) = _
  rw [hC]
  change ((projectivePrP.appLE ⊤ _ (le_preimage_top _ _) ≫
      overlapChartMorphism.appLE _ ⊤ _) ≫ normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
      (secToΓ _ ⊤ (QcrGysinBinding.coefficientSectionsEquiv.symm c)) = _
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  let fPrP := ambientChartToRelative 0 ≫
    Limits.pullback.fst (affineStructure GenericField PfaffianField)
      (affineStructure GenericField (projectionChartRing 0))
  have hcomp : normToOverlap ≫ (overlapChartMorphism ≫ projectivePrP) =
      normalizationOverlap.ι ≫ fPrP := by
    rw [overlapChartMorphism_comp_prP, normToOverlap_comp_prP]
  rw [KunnethPullbackAux.appLE_eq_of_eq hcomp ⊤ ⊤ (le_preimage_top _ ⊤)]
  have hrel : ambientPolynomialMap 0 (MvPolynomial.C c) =
      (fPrP.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
      (secToΓ _ ⊤ (QcrGysinBinding.coefficientSectionsEquiv.symm c)) := by
    have hnormC : normalizedPolynomialMap 0 (MvPolynomial.C c) =
        (Algebra.TensorProduct.includeLeft : PfaffianField →ₐ[GenericField]
          RelativeProjectionRing 0) c := by
      simp only [normalizedPolynomialMap, MvPolynomial.aeval_C]
      rfl
    change relativeToAmbientSections 0 (normalizedPolynomialMap 0 (MvPolynomial.C c)) = _
    rw [hnormC]
    have hfst : ambientChartToRelativeSpec 0 ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft : PfaffianField →ₐ[GenericField]
          RelativeProjectionRing 0).toRingHom) = fPrP := by
      have h : (pullbackSpecIso GenericField PfaffianField (projectionChartRing 0)).hom ≫
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
            PfaffianField →ₐ[GenericField] RelativeProjectionRing 0).toRingHom) =
          Limits.pullback.fst (affineStructure GenericField PfaffianField)
            (affineStructure GenericField (projectionChartRing 0)) := by
        apply (cancel_epi
          (pullbackSpecIso GenericField PfaffianField (projectionChartRing 0)).inv).mp
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, pullbackSpecIso_inv_fst]
        rfl
      exact (Category.assoc _ _ _).trans
        (congrArg (ambientChartToRelative 0 ≫ ·) h)
    change (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
        PfaffianField →ₐ[GenericField] RelativeProjectionRing 0).toRingHom ≫
      ((Scheme.ΓSpecIso (CommRingCat.of (RelativeProjectionRing 0))).inv ≫
        (ambientChartToRelativeSpec 0).appTop)).hom c = _
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Scheme.Hom.comp_appTop, hfst]
    have hcoeff : secToΓ sP ⊤ (QcrGysinBinding.coefficientSectionsEquiv.symm c) =
        (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).inv.hom c := by
      have h := QcrGysinBinding.coefficientSectionsEquiv.apply_symm_apply c
      have h' : secEquivOfAffineChart sP (𝟙 (Spec (CommRingCat.of PfaffianField)))
          (show 𝟙 (Spec (CommRingCat.of PfaffianField)) ≫ sP = affineStructure GenericField PfaffianField from
            Category.id_comp sP) ⊤
          (top_unique fun x _ ↦ ⟨x, rfl⟩)
          (QcrGysinBinding.coefficientSectionsEquiv.symm c) =
          (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).hom.hom
            (secToΓ sP ⊤ (QcrGysinBinding.coefficientSectionsEquiv.symm c)) :=
        secEquivOfAffineChart_top_id sP _ _ _
      have h'' : (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).hom.hom
          (secToΓ sP ⊤ (QcrGysinBinding.coefficientSectionsEquiv.symm c)) = c :=
        h'.symm.trans h
      have hinv := congrArg (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).inv.hom h''
      change ((Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).hom ≫
        (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).inv).hom
          (secToΓ sP ⊤ (QcrGysinBinding.coefficientSectionsEquiv.symm c)) = _ at hinv
      rw [Iso.hom_inv_id] at hinv
      exact hinv
    rw [hcoeff]
    exact congrArg (fun φ : Γ(P, ⊤) ⟶ Γ(ambientProjectionChart 0, ⊤) ↦
      φ.hom ((Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).inv.hom c)) (appTop_eq_appLE fPrP)
  rw [hrel]
  change ((normalizationOverlap.ι ≫ fPrP).appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom _ =
    (fPrP.appLE ⊤ ⊤ (le_preimage_top _ ⊤) ≫ normalizationOverlap.ι.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom _
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem overlapPolynomialMap_eq_numeratorDehomog0 (p₀ : GenericSpatialPoly) :
    overlapPolynomialMap (MvPolynomial.map genericToPfaffian p₀) =
      QcrGysinBTNumeratorBridge.numeratorDehomog0
        (MvPolynomial.map genericToPfaffian ((projectionPolynomialEquiv GenericField).symm p₀)) := by
  have h1 : overlapPolynomialMap (MvPolynomial.map genericToPfaffian p₀) =
      QcrGysinBTNumeratorBridge.numeratorDehomog0
        ((projectionPolynomialEquiv PfaffianField).symm (MvPolynomial.map genericToPfaffian p₀)) := by
    suffices overlapPolynomialMap = QcrGysinBTNumeratorBridge.numeratorDehomog0.comp
        (projectionPolynomialEquiv PfaffianField).symm.toRingHom from RingHom.congr_fun this _
    apply MvPolynomial.ringHom_ext
    · intro c; simp [overlapPolynomialMap, splitProjectionPolynomialMap, projectionPolynomialEquiv]
    · intro k
      fin_cases k <;>
        simp [overlapPolynomialMap, splitProjectionPolynomialMap, splitProjectionCoordinates,
          projectionPolynomialEquiv, inverseProjectionCoordinates,
          QcrGysinBTNumeratorBridge.numeratorDehomog0,
          QcrGysinBTNumeratorBridge.regularParameterUnit_val, overlapParameter,
          Fin.append, Fin.addCases]
  have h2 : (projectionPolynomialEquiv PfaffianField).symm (MvPolynomial.map genericToPfaffian p₀) =
      MvPolynomial.map genericToPfaffian ((projectionPolynomialEquiv GenericField).symm p₀) := by
    suffices ((projectionPolynomialEquiv PfaffianField).symm.toRingHom.comp
        (MvPolynomial.map genericToPfaffian)) =
        (MvPolynomial.map genericToPfaffian).comp
          (projectionPolynomialEquiv GenericField).symm.toRingHom from RingHom.congr_fun this p₀
    apply MvPolynomial.ringHom_ext
    · intro c; simp [projectionPolynomialEquiv]
    · intro k; fin_cases k <;> simp [projectionPolynomialEquiv, inverseProjectionCoordinates]
  rw [h1, h2]

private theorem dehomogPoly_map_genericToPfaffian (q₀ : GenericSpatialPoly) :
    dehomogPoly PfaffianField 5 0 (MvPolynomial.map genericToPfaffian q₀) =
      MvPolynomial.map genericToPfaffian (dehomogPoly GenericField 5 0 q₀) := by
  suffices ((dehomogPoly PfaffianField 5 0).toRingHom.comp
      (MvPolynomial.map genericToPfaffian)) =
      (MvPolynomial.map genericToPfaffian).comp
        (dehomogPoly GenericField 5 0).toRingHom from RingHom.congr_fun this q₀
  apply MvPolynomial.ringHom_ext
  · intro c; simp [dehomogPoly]
  · intro k; fin_cases k <;> simp [dehomogPoly, chartVar]

private theorem normToOverlap_appTop_genericLinear (p₀ : GenericSpatialPoly)
    (hp₀ : p₀.IsHomogeneous 1) :
    (normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom (secToΓ overlapStructure ⊤
        (overlapCoordinates (overlapPolynomialMap (MvPolynomial.map genericToPfaffian p₀)))) =
      ((normalizationOverlap.ι.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom)
        (ambientPolynomialMap 0 (MvPolynomial.map genericToPfaffian p₀)) := by
  change (normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom (secToΓ overlapStructure ⊤
    (overlapRingHom (overlapPolynomialMap (MvPolynomial.map genericToPfaffian p₀)))) = _
  have hinv := overlapPolynomialMap_eq_numeratorDehomog0 p₀
  let q₀ := (projectionPolynomialEquiv GenericField).symm p₀
  have hq₀ : q₀.IsHomogeneous 1 := inverseProjectionGraded.map_mem hp₀
  let gPoly : Sec QcrHypersurfaceResidue.sP5 ((projStdCover GenericField 5).open_ (0 : Fin 6)) :=
    (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
      (mem_ProjGrad_X GenericField 5 0) Nat.zero_lt_one)
        ((projAwayEquivPoly GenericField 5 0).symm (dehomogPoly GenericField 5 0 q₀))
  have hprod : productChartPolynomial 0 (MvPolynomial.map genericToPfaffian q₀) =
      secPullback projectivePr5_comp_structure le_rfl gPoly := by
    have hm := dehomogPoly_map_genericToPfaffian q₀
    change productChartPolynomialEquiv 0
      (dehomogPoly PfaffianField 5 0 (MvPolynomial.map genericToPfaffian q₀)) = _
    rw [hm]
    have ht : MvPolynomial.map genericToPfaffian (dehomogPoly GenericField 5 0 q₀) =
        MvPolynomial.algebraTensorAlgEquiv GenericField PfaffianField
          (1 ⊗ₜ[GenericField] dehomogPoly GenericField 5 0 q₀) := by
      simp only [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]; rfl
    rw [ht]
    simp only [productChartPolynomialEquiv, AlgEquiv.trans_apply,
      AlgEquiv.symm_restrictScalars, AlgEquiv.coe_restrictScalars,
      AlgEquiv.symm_apply_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, map_one]
    change affineProductSectionsEquiv QcrGysinBTTheorem.projectiveProductData
      ((projStdCover GenericField 5).isAffine (0 : Fin 6))
      ((Algebra.TensorProduct.congr QcrGysinBinding.coefficientSectionsEquiv.symm AlgEquiv.refl)
        (1 ⊗ₜ[GenericField] gPoly)) = _
    simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
    rw [affineProductSectionsEquiv_tmul, map_one, one_mul]
    rfl
  rw [hinv, overlapRingHom_numeratorDehomog0]
  change (normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
    ((overlapChartMorphism.appLE _ ⊤ _).hom
      (secToΓ sAmbientP5L _ (productChartPolynomial 0 (MvPolynomial.map genericToPfaffian q₀)))) = _
  rw [hprod]
  change ((projectivePr5.appLE _ _ le_rfl ≫ overlapChartMorphism.appLE _ ⊤ _) ≫
      normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom (secToΓ _ _ gPoly) = _
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  have hcomp : normToOverlap ≫ (overlapChartMorphism ≫ projectivePr5) =
      (normalizationOverlap.ι ≫ (ambientChartToProjectiveSpec 0 ≫ projectionChartι 0)) ≫
        projChange.hom := by
    rw [overlapChartMorphism_comp_pr5, ← Category.assoc, normToOverlap_comp_pr5]
  have hle_chart : projectionOpen 0 ≤ projChange.hom ⁻¹ᵁ (projStdCover GenericField 5).open_ (0 : Fin 6) :=
    (projChange_preimage_first (0 : Fin 2)).ge
  have hle_top : (⊤ : (Spec (CommRingCat.of (projectionChartRing 0))).Opens) ≤
      projectionChartι 0 ⁻¹ᵁ projectionOpen 0 := by
    intro x _
    have hrange : (projectionChartι 0).opensRange = projectionOpen 0 :=
      Proj.opensRange_awayι projectiveGrading (projectionForms 0)
        (projectionForms_mem_grading 0) Nat.zero_lt_one
    exact hrange ▸ ⟨x, rfl⟩
  have hle_all : (⊤ : normalizationOverlap.toScheme.Opens) ≤
      (normToOverlap ≫ (overlapChartMorphism ≫ projectivePr5)) ⁻¹ᵁ
        (projStdCover GenericField 5).open_ (0 : Fin 6) := by
    rw [hcomp]
    intro x _
    exact hle_chart (hle_top (show (normalizationOverlap.ι ≫ ambientChartToProjectiveSpec 0) x ∈ ⊤ from trivial))
  rw [KunnethPullbackAux.appLE_eq_of_eq hcomp _ ⊤ hle_all,
    ← Scheme.Hom.appLE_comp_appLE
      (normalizationOverlap.ι ≫ (ambientChartToProjectiveSpec 0 ≫ projectionChartι 0))
      projChange.hom _ (projectionOpen 0) ⊤ hle_chart
      (fun x _ ↦ hle_top (show (normalizationOverlap.ι ≫ ambientChartToProjectiveSpec 0) x ∈ ⊤ from trivial))]
  have hq₀' : q₀ ∈ ProjGrad GenericField 5 (1 • 1) := by
    change q₀.IsHomogeneous (1 • 1)
    simpa only [one_smul] using hq₀
  have hmk : (projAwayEquivPoly GenericField 5 0).symm (dehomogPoly GenericField 5 0 q₀) =
      ProjSecAway.mk (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 0) 1 q₀ hq₀' := by
    apply (projAwayEquivPoly GenericField 5 0).injective
    rw [AlgEquiv.apply_symm_apply, projAwayEquivPoly_mk]
  have hx0_eq : projectionGraded (MvPolynomial.X 0) = projectionForms 0 :=
    projectionPolynomialEquiv_first GenericField 0
  have hq_eq : projectionGraded q₀ = p₀ :=
    (projectionPolynomialEquiv GenericField).apply_symm_apply p₀
  have hg_pull' : (projChange.hom.appLE _ (projectionOpen 0) hle_chart).hom (secToΓ _ _ gPoly) =
      secToΓ (sProj (projZeroEquiv GenericField 5)) (projectionOpen 0)
        (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
          (projectionForms_mem_grading 0) Nat.zero_lt_one (projectivePolynomialMap 0 p₀)) := by
    have hsurj : Function.Surjective projectionGraded :=
      (projectionPolynomialEquiv GenericField).surjective
    have hle_chart' : Proj.basicOpen (ProjGrad GenericField 5) (projectionGraded (MvPolynomial.X 0)) ≤
        Proj.map projectionGraded (irrelevant_le_map_of_graded_surj projectionGraded hsurj) ⁻¹ᵁ
            Proj.basicOpen (ProjGrad GenericField 5) (MvPolynomial.X 0) := by
      rw [hx0_eq]; exact hle_chart
    have hmap := projBasicOpenSecEquiv_map (projZeroEquiv GenericField 5) (projZeroEquiv GenericField 5)
      projectionGraded (irrelevant_le_map_of_graded_surj projectionGraded hsurj)
      (fun r ↦ by
        change MvPolynomial.aeval (projectionCoordinates GenericField) (MvPolynomial.C r) = MvPolynomial.C r
        exact MvPolynomial.aeval_C _ r)
      projChange_comp_sP5 (mem_ProjGrad_X GenericField 5 0) Nat.zero_lt_one hle_chart'
      (ProjSecAway.mk (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 0) 1 q₀ hq₀')
    have hmapΓ := congrArg (secToΓ (sProj (projZeroEquiv GenericField 5)) _) hmap
    change (projChange.hom.appLE _ (Proj.basicOpen (ProjGrad GenericField 5)
        (projectionGraded (MvPolynomial.X 0))) hle_chart').hom
          (secToΓ (sProj (projZeroEquiv GenericField 5)) _
            (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
              (mem_ProjGrad_X GenericField 5 0) Nat.zero_lt_one
                (ProjSecAway.mk (projZeroEquiv GenericField 5)
                  (mem_ProjGrad_X GenericField 5 0) 1 q₀ hq₀'))) = _ at hmapΓ
    rw [← hmk] at hmapΓ
    have hval : ∀ (f : MvPolynomial (Fin 6) GenericField) (hf : f = projectionForms 0)
        (hf1 : f ∈ ProjGrad GenericField 5 1)
        (hle : Proj.basicOpen (ProjGrad GenericField 5) f ≤
          projChange.hom ⁻¹ᵁ (projStdCover GenericField 5).open_ (0 : Fin 6))
        (a : HomogeneousLocalization.Away (ProjGrad GenericField 5) f),
        (projChange.hom.appLE _ (Proj.basicOpen (ProjGrad GenericField 5) f) hle).hom (secToΓ _ _ gPoly) =
          secToΓ (sProj (projZeroEquiv GenericField 5)) (Proj.basicOpen (ProjGrad GenericField 5) f)
            (projBasicOpenSecEquiv (projZeroEquiv GenericField 5) hf1 Nat.zero_lt_one a) →
        (hf ▸ a : HomogeneousLocalization.Away (ProjGrad GenericField 5) (projectionForms 0)) =
          projectivePolynomialMap 0 p₀ →
        (projChange.hom.appLE _ (projectionOpen 0) hle_chart).hom (secToΓ _ _ gPoly) =
          secToΓ (sProj (projZeroEquiv GenericField 5)) (projectionOpen 0)
            (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
              (projectionForms_mem_grading 0) Nat.zero_lt_one (projectivePolynomialMap 0 p₀)) := by
      intro f hf hf1 hle a heq ha
      subst hf; subst ha; exact heq
    refine hval (projectionGraded (MvPolynomial.X 0)) hx0_eq _ hle_chart' _ hmapΓ ?_
    have hcast_mk : ∀ (f : MvPolynomial (Fin 6) GenericField) (hf : f = projectionForms 0)
        (hf1 : f ∈ ProjGrad GenericField 5 1)
        (num : MvPolynomial (Fin 6) GenericField) (hnum : num = p₀)
        (hnum1 : num ∈ ProjGrad GenericField 5 1),
        (hf ▸ (HomogeneousLocalization.mk ⟨1, ⟨num, hnum1⟩, ⟨f ^ 1, by simpa only [pow_one] using hf1⟩, ⟨1, rfl⟩⟩ :
          HomogeneousLocalization.Away (ProjGrad GenericField 5) f) :
          HomogeneousLocalization.Away (ProjGrad GenericField 5) (projectionForms 0)) =
        projectivePolynomialMap 0 p₀ := by
      intro f hf hf1 num hnum hnum1
      subst hf; subst hnum
      apply HomogeneousLocalization.val_injective
      rw [projectivePolynomialMap_homogeneousFraction 0 1 num hp₀]
      rfl
    have haway_map : HomogeneousLocalization.Away.map projectionGraded (MvPolynomial.X 0)
          (ProjSecAway.mk (projZeroEquiv GenericField 5)
            (mem_ProjGrad_X GenericField 5 0) 1 q₀ hq₀') =
        (HomogeneousLocalization.mk ⟨1, ⟨projectionGraded q₀, by rw [hq_eq]; exact hp₀⟩,
          ⟨(projectionGraded (MvPolynomial.X 0)) ^ 1, by
            rw [pow_one, hx0_eq]; exact projectionForms_mem_grading 0⟩, ⟨1, rfl⟩⟩ :
          HomogeneousLocalization.Away (ProjGrad GenericField 5) (projectionGraded (MvPolynomial.X 0))) := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.Away.map projectionGraded (MvPolynomial.X 0)
        (HomogeneousLocalization.Away.mk (ProjGrad GenericField 5)
          (mem_ProjGrad_X GenericField 5 0) 1 q₀ hq₀')).val = _
      rw [HomogeneousLocalization.Away.map_mk]
      rfl
    rw [hmk]
    change (hx0_eq ▸ HomogeneousLocalization.Away.map projectionGraded (MvPolynomial.X 0)
      (ProjSecAway.mk (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 0) 1 q₀ hq₀') :
        HomogeneousLocalization.Away (ProjGrad GenericField 5) (projectionForms 0)) =
      (projectivePolynomialMap 0 p₀ :
        HomogeneousLocalization.Away (ProjGrad GenericField 5) (projectionForms 0))
    rw [haway_map]
    exact hcast_mk (projectionGraded (MvPolynomial.X 0)) hx0_eq
      (by rw [hx0_eq]; exact projectionForms_mem_grading 0)
      (projectionGraded q₀) hq_eq (by rw [hq_eq]; exact hp₀)
  change ((normalizationOverlap.ι ≫ (ambientChartToProjectiveSpec 0 ≫ projectionChartι 0)).appLE
    (projectionOpen 0) ⊤ _).hom ((projChange.hom.appLE _ (projectionOpen 0) hle_chart).hom
      (secToΓ _ _ gPoly)) = _
  rw [hg_pull']
  let fSpec : normalizationOverlap.toScheme ⟶
      Spec (CommRingCat.of (HomogeneousLocalization.Away projectiveGrading (projectionForms 0))) :=
    normalizationOverlap.ι ≫ ambientChartToProjectiveSpec 0
  have hassoc : normalizationOverlap.ι ≫ (ambientChartToProjectiveSpec 0 ≫ projectionChartι 0) =
      fSpec ≫ projectionChartι 0 := (Category.assoc _ _ _).symm
  have hle_top' : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away projectiveGrading (projectionForms 0)))).Opens) ≤
      projectionChartι 0 ⁻¹ᵁ projectionOpen 0 := hle_top
  have hfac_spec : (normalizationOverlap.ι ≫ (ambientChartToProjectiveSpec 0 ≫ projectionChartι 0)).appLE
        (projectionOpen 0) ⊤ (fun x _ ↦ hle_top (show (normalizationOverlap.ι ≫ ambientChartToProjectiveSpec 0) x ∈ ⊤ from trivial)) =
      (projectionChartι 0).appLE (projectionOpen 0) ⊤ hle_top' ≫ fSpec.appLE ⊤ ⊤ (le_preimage_top _ ⊤) := by
    erw [KunnethPullbackAux.appLE_eq_of_eq hassoc (projectionOpen 0) ⊤ _,
      ← Scheme.Hom.appLE_comp_appLE fSpec (projectionChartι 0) (projectionOpen 0) ⊤ ⊤
        hle_top' (le_preimage_top _ ⊤)]
  rw [hfac_spec]
  have haway : ((projectionChartι 0).appLE (projectionOpen 0) ⊤ hle_top').hom
      (secToΓ (sProj (projZeroEquiv GenericField 5)) (projectionOpen 0)
        (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
          (projectionForms_mem_grading 0) Nat.zero_lt_one (projectivePolynomialMap 0 p₀))) =
      (Scheme.ΓSpecIso (CommRingCat.of (projectionChartRing 0))).inv.hom
        (projectivePolynomialMap 0 p₀) := by
    change (Proj.awayToSection projectiveGrading (projectionForms 0) ≫
      (projectionChartι 0).appLE (projectionOpen 0) ⊤ hle_top').hom
        (projectivePolynomialMap 0 p₀) = _
    have hcomp_away : Proj.awayToSection projectiveGrading (projectionForms 0) ≫
        (projectionChartι 0).appLE (projectionOpen 0) ⊤ hle_top' =
        (Scheme.ΓSpecIso (CommRingCat.of (projectionChartRing 0))).inv := by
      let iso := Proj.basicOpenIsoSpec projectiveGrading (projectionForms 0)
        (projectionForms_mem_grading 0) Nat.zero_lt_one
      have h1 : iso.hom.appTop =
          (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection projectiveGrading (projectionForms 0) ≫
            (Proj.basicOpen projectiveGrading (projectionForms 0)).topIso.inv :=
        Proj.basicOpenToSpec_app_top projectiveGrading (projectionForms 0)
      have h2 : (projectionChartι 0).appLE (projectionOpen 0) ⊤ hle_top' =
          (Proj.basicOpen projectiveGrading (projectionForms 0)).topIso.inv ≫ iso.inv.appTop := by
        change (iso.inv ≫ (Proj.basicOpen projectiveGrading (projectionForms 0)).ι).appLE
          (projectionOpen 0) ⊤ hle_top' = _
        rw [← Scheme.Hom.appLE_comp_appLE iso.inv
          (Proj.basicOpen projectiveGrading (projectionForms 0)).ι (projectionOpen 0) ⊤ ⊤
          (fun x _ ↦ x.property) (le_preimage_top _ ⊤), ← appTop_eq_appLE iso.inv]
        rfl
      rw [h2, ← Category.assoc]
      have h3 : (Scheme.ΓSpecIso _).hom ≫
          ((Proj.awayToSection projectiveGrading (projectionForms 0) ≫
            (Proj.basicOpen projectiveGrading (projectionForms 0)).topIso.inv) ≫
            iso.inv.appTop) = 𝟙 _ := by
        rw [← Category.assoc, ← h1, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
        rfl
      have h4 := congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) h3
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id] at h4
      exact h4
    exact congrArg (fun f ↦ f.hom (projectivePolynomialMap 0 p₀)) hcomp_away
  change (fSpec.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
    (((projectionChartι 0).appLE (projectionOpen 0) ⊤ hle_top').hom _) = _
  rw [haway]
  change ((normalizationOverlap.ι ≫ ambientChartToProjectiveSpec 0).appLE ⊤ ⊤
    (le_preimage_top _ ⊤)).hom _ = _
  rw [← Scheme.Hom.appLE_comp_appLE normalizationOverlap.ι (ambientChartToProjectiveSpec 0)
    ⊤ ⊤ ⊤ (le_preimage_top _ ⊤) (le_preimage_top _ ⊤), ← appTop_eq_appLE]
  change (normalizationOverlap.ι.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
    (projectiveToAmbientSections 0 (projectivePolynomialMap 0 p₀)) = _
  congr 1
  change _ = relativeToAmbientSections 0 (normalizedPolynomialMap 0 (MvPolynomial.map genericToPfaffian p₀))
  rw [normalizedPolynomialMap_map]
  exact (RingHom.congr_fun (relativeToAmbientSections_includeRight 0) _).symm

private theorem normToOverlap_appTop_eq_overlapChartSections (r : S) :
    (normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom (secToΓ overlapStructure ⊤ (overlapCoordinates r)) =
      (normalizationOverlap.ι.appLE normalizationOverlap ⊤ (fun x _ ↦ x.property)).hom
        (overlapChartSections r) := by
  let hι_le : (⊤ : normalizationOverlap.toScheme.Opens) ≤
      normalizationOverlap.ι ⁻¹ᵁ normalizationOverlap := fun x _ ↦ x.property
  let L : S →+* Γ(normalizationOverlap.toScheme, ⊤) :=
    (normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom.comp
      ((secToΓ overlapStructure ⊤).toRingHom.comp overlapCoordinates.toRingHom)
  let R' : S →+* Γ(normalizationOverlap.toScheme, ⊤) :=
    (normalizationOverlap.ι.appLE normalizationOverlap ⊤ hι_le).hom.comp
      overlapChartSections
  suffices h : L = R' from RingHom.congr_fun h r
  apply MvPolynomial.ringHom_ext
  · intro u
    have hu : L.comp MvPolynomial.C = R'.comp MvPolynomial.C := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial PfaffianField))
      apply Polynomial.ringHom_ext
      · intro c
        change (normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom (secToΓ overlapStructure ⊤
            (overlapCoordinates (MvPolynomial.C (algebraMap PfaffianField R c)))) =
          (normalizationOverlap.ι.appLE normalizationOverlap ⊤ hι_le).hom
            (overlapChartSections (MvPolynomial.C (algebraMap PfaffianField R c)))
        rw [normToOverlap_appTop_field c]
        have hcs : overlapChartSections (MvPolynomial.C (algebraMap PfaffianField R c)) =
            overlapPolynomialSections (MvPolynomial.C c) := by
          rw [IsScalarTower.algebraMap_apply PfaffianField (Polynomial PfaffianField) R]
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (algebraMap (Polynomial PfaffianField) R
            (Polynomial.C c))) = _
          rw [MvPolynomial.eval₂Hom_C]
          exact (IsLocalization.Away.lift_eq _ _ _).trans (Polynomial.eval₂_C _ _)
        rw [hcs]
        exact (congrArg (fun φ ↦ φ.hom (ambientPolynomialMap 0 (MvPolynomial.C c)))
          (Scheme.Hom.map_appLE normalizationOverlap.ι hι_le
            (homOfLE (le_top : normalizationOverlap ≤ ⊤)).op)).symm
      · change (normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom (secToΓ overlapStructure ⊤
            (overlapCoordinates (MvPolynomial.C overlapParameter))) =
          (normalizationOverlap.ι.appLE normalizationOverlap ⊤ hι_le).hom
            (overlapChartSections (MvPolynomial.C overlapParameter))
        have hpar : overlapPolynomialMap (MvPolynomial.map genericToPfaffian
            (projectionForms (R := GenericField) 1)) = MvPolynomial.C overlapParameter := by
          rw [projectionForms_map 1, overlapPolynomialMap_projection]
        rw [← hpar, normToOverlap_appTop_genericLinear _ (projectionForms_mem_grading 1),
          overlapChartSections_polynomial]
        exact (congrArg (fun φ ↦ φ.hom (ambientPolynomialMap 0
            (MvPolynomial.map genericToPfaffian (projectionForms (R := GenericField) 1))))
          (Scheme.Hom.map_appLE normalizationOverlap.ι hι_le
            (homOfLE (le_top : normalizationOverlap ≤ ⊤)).op)).symm
    exact RingHom.congr_fun hu u
  · intro k
    change (normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom (secToΓ overlapStructure ⊤
        (overlapCoordinates (MvPolynomial.X k))) =
      (normalizationOverlap.ι.appLE normalizationOverlap ⊤ hι_le).hom
        (overlapChartSections (MvPolynomial.X k))
    have hX : overlapPolynomialMap (MvPolynomial.map genericToPfaffian
        (MvPolynomial.X (Fin.natAdd 2 k))) = MvPolynomial.X k := by
      rw [MvPolynomial.map_X, overlapPolynomialMap_normalCoordinate]
    rw [← hX, normToOverlap_appTop_genericLinear _ (MvPolynomial.isHomogeneous_X _ _),
      overlapChartSections_polynomial]
    exact (congrArg (fun φ ↦ φ.hom (ambientPolynomialMap 0
        (MvPolynomial.map genericToPfaffian (MvPolynomial.X (Fin.natAdd 2 k)))))
      (Scheme.Hom.map_appLE normalizationOverlap.ι hι_le
        (homOfLE (le_top : normalizationOverlap ≤ ⊤)).op)).symm

/-- Pulling back the affine overlap presentation along the hypersurface immersion recovers `overlapOn`. -/
theorem overlapCoordinates_pullback_eq_overlapOn (r : S) :
    secPullback (f := openHypersurfaceMap monicOverlapOpen)
      (openHypersurfaceMap_structure monicOverlapOpen)
      (le_preimage_top _ ⊤) (overlapCoordinates r) =
    secPullback (f := (ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι) rfl
      (fun x _ ↦ QcrGysinBTCoherentEnlarge.overlap_hypersurface ▸ x.property)
      (overlapOn le_rfl r) := by
  let hle : normalizationOverlap ≤ normalizationMap ⁻¹ᵁ (ambientToProjective ⁻¹ᵁ monicOverlapOpen) := by
    rw [QcrGysinBTCoherentEnlarge.overlap_hypersurface, ← normalizationOverlap_image_eq]
    exact (normalizationMap.preimage_image_eq normalizationOverlap).ge
  let jNorm : normalizationOverlap.toScheme ⟶ (ambientToProjective ⁻¹ᵁ monicOverlapOpen).toScheme :=
    normalizationMap.resLE (ambientToProjective ⁻¹ᵁ monicOverlapOpen) normalizationOverlap hle
  have hj_ι : jNorm ≫ (ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι =
      normalizationOverlap.ι ≫ normalizationMap := Scheme.Hom.resLE_comp_ι _ _
  have : IsOpenImmersion (jNorm ≫ (ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι) :=
    hj_ι.symm ▸ inferInstance
  have : IsOpenImmersion jNorm :=
    IsOpenImmersion.of_comp jNorm (ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι
  have hjNorm_img : jNorm ''ᵁ ⊤ = ⊤ := by
    apply TopologicalSpace.Opens.ext
    apply Set.eq_univ_of_forall
    intro y
    have hy : (ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι y ∈ normalizationMap ''ᵁ normalizationOverlap := by
      rw [normalizationOverlap_image_eq, ← QcrGysinBTCoherentEnlarge.overlap_hypersurface]
      exact y.property
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨⟨x, hx⟩, trivial, (ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι.isOpenEmbedding.injective ?_⟩
    change (jNorm ≫ (ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι) ⟨x, hx⟩ = _
    rw [hj_ι]
    exact hxy
  have hinj : Function.Injective (jNorm.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom :=
    (KunnethPullbackAux.bijective_appLE_of_eq jNorm hjNorm_img (le_preimage_top _ ⊤)).1
  apply (secToΓ ((ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι ≫ sAmbientXL) ⊤).injective
  apply hinj
  have hj_comp : jNorm ≫ openHypersurfaceMap monicOverlapOpen = normToOverlap := by
    apply (cancel_mono monicOverlapOpen.ι).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hj_ι,
      Category.assoc, normToOverlap_comp_ι]
  have hLHS : (jNorm.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
      (((openHypersurfaceMap monicOverlapOpen).appLE ⊤ ⊤
        (le_preimage_top _ ⊤)).hom (secToΓ overlapStructure ⊤ (overlapCoordinates r))) =
      (normToOverlap.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
        (secToΓ overlapStructure ⊤ (overlapCoordinates r)) := by
    change ((openHypersurfaceMap monicOverlapOpen).appLE ⊤ ⊤ (le_preimage_top _ ⊤) ≫
      jNorm.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom _ = _
    rw [Scheme.Hom.appLE_comp_appLE, KunnethPullbackAux.appLE_eq_of_eq hj_comp ⊤ ⊤ (le_preimage_top _ ⊤)]
  have hRHS : (jNorm.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
      (((ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι.appLE X₀₁ ⊤
        (fun x _ ↦ QcrGysinBTCoherentEnlarge.overlap_hypersurface ▸ x.property)).hom
        (secToΓ sAmbientXL X₀₁ (overlapOn le_rfl r))) =
      (normalizationOverlap.ι.appLE normalizationOverlap ⊤ (fun x _ ↦ x.property)).hom
        (overlapChartSections r) := by
    change (((ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι.appLE X₀₁ ⊤ _) ≫
      jNorm.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom _ = _
    rw [Scheme.Hom.appLE_comp_appLE]
    rw [KunnethPullbackAux.appLE_eq_of_eq hj_ι X₀₁ ⊤
      (fun x _ ↦ QcrGysinBTCoherentEnlarge.overlap_hypersurface ▸ (jNorm x).property)]
    change ((ambientXL.presheaf.map _ ≫
        (normalizationOverlap.ι ≫ normalizationMap).appLE X₀₁ ⊤ _)).hom
        (((normalizationMap.appIso normalizationOverlap).inv).hom (overlapChartSections r)) = _
    rw [Scheme.Hom.map_appLE,
      ← Scheme.Hom.appLE_comp_appLE normalizationOverlap.ι normalizationMap
        (normalizationMap ''ᵁ normalizationOverlap) normalizationOverlap ⊤
        (normalizationMap.preimage_image_eq normalizationOverlap).ge (fun x _ ↦ x.property)]
    change (normalizationOverlap.ι.appLE normalizationOverlap ⊤ (fun x _ ↦ x.property)).hom
      (((normalizationMap.appIso normalizationOverlap).inv ≫
        normalizationMap.appLE (normalizationMap ''ᵁ normalizationOverlap) normalizationOverlap _).hom
        (overlapChartSections r)) = _
    rw [normalizationMap_appIso_inv_appLE]
    rfl
  exact hLHS.trans ((normToOverlap_appTop_eq_overlapChartSections r).trans hRHS.symm)

end OverlapCoordinates

section ComplementRestriction

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing
attribute [local instance 2000] formsGroup formsModule formsKModule
  cohomGroup cohomMonoid cohomModule

private theorem curveAmbient_le_monic :
    divisorMVOpen 3 ⊓ projectiveCurveComplement ≤ monicOverlapOpen := inf_le_left

private abbrev overlapStructure' := monicOverlapOpen.ι ≫ sAmbientP5L
private abbrev curveAmbientOpen' := divisorMVOpen 3 ⊓ projectiveCurveComplement
private abbrev curveHypersurfaceOpen' := ambientToProjective ⁻¹ᵁ curveAmbientOpen'
private abbrev overlapDivisor' := divisorMVComplementData 3

private def crInc : curveAmbientOpen'.toScheme ⟶ monicOverlapOpen.toScheme :=
  ambientP5L.homOfLE curveAmbient_le_monic

private instance crInc_isOpenImmersion : IsOpenImmersion crInc :=
  inferInstanceAs (IsOpenImmersion (ambientP5L.homOfLE curveAmbient_le_monic))

private theorem crInc_structure :
    crInc ≫ overlapStructure' = curveAmbientOpen'.ι ≫ sAmbientP5L :=
  openAmbient_structure curveAmbient_le_monic

private def crAmbFam : Fin overlapDivisor'.covM.m → monicOverlapOpen.toScheme.Opens :=
  fun i ↦ crInc ''ᵁ overlapDivisor'.covM.open_ i

private theorem crAmbFam_affine (i : Fin overlapDivisor'.covM.m) :
    IsAffineOpen (crAmbFam i) :=
  (overlapDivisor'.covM.isAffine i).image_of_isOpenImmersion crInc

private def crOvMonics : Fin 4 → Sec overlapStructure' ⊤ :=
  overlapCoordinates ∘ monicOverlapFour

private abbrev overlapSModule : Module S OverlapNormalRow :=
  letI := coherentTwoModule sAmbientXL CW.toAmbient (le_refl X₀₁) 6
  Module.compHom OverlapNormalRow (overlapOn le_rfl)

private abbrev W_SModule (g : S) : Module S (coherentTwo sAmbientXL CW.toAmbient 6 (W g)) :=
  letI := coherentTwoModule sAmbientXL CW.toAmbient (W_le_overlap g) 6
  Module.compHom (coherentTwo sAmbientXL CW.toAmbient 6 (W g)) (overlapOn le_rfl)

private theorem coherentTwoModule_smul_eq {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (U : Fin m → X.Opens) {V W : X.Opens}
    (hVW : V ≤ W) (p : ℕ) (f : Sec s W) (x : coherentTwo s U p V) :
    letI := coherentTwoModule s U hVW p
    f • x = (familyOperatorMap (fixedFamily U V) (fun _ ↦ inf_le_left.trans hVW)
      (smulOperator s p f)).mapH 2 x := by
  let := coherentTwoModule s U hVW p
  induction x using Submodule.Quotient.induction_on with
  | H z => rfl

private theorem overlapSModule_smul_eq (r : S) (x : OverlapNormalRow) :
    letI := overlapSModule
    (r • x : OverlapNormalRow) =
      (familyOperatorMap (fixedFamily CW.toAmbient X₀₁) (fun _ ↦ inf_le_left)
        (smulOperator sAmbientXL 6 (overlapOn le_rfl r))).mapH 2 x :=
  coherentTwoModule_smul_eq sAmbientXL CW.toAmbient (le_refl X₀₁) 6 (overlapOn le_rfl r) x

attribute [local irreducible] KChainMap.mapH coefficientCoverEquiv coherentOpenRestriction
  principalCechToFraction coherentDivisorBoundary

private def cr_fZ (r : S) : Sec (curveHypersurfaceOpen'.ι ≫ sAmbientXL) ⊤ :=
  secPullback (f := curveHypersurfaceOpen'.ι) rfl
    (show (⊤ : curveHypersurfaceOpen'.toScheme.Opens) ≤ curveHypersurfaceOpen'.ι ⁻¹ᵁ X₀₁ from
      fun z _ ↦ (QcrGysinBTCoherentEnlarge.overlap_hypersurface_complement.le.trans inf_le_left) z.property)
    (overlapOn le_rfl r)

private def cr_fM (r : S) : Sec (curveAmbientOpen'.ι ≫ sAmbientP5L) ⊤ :=
  secPullback (f := crInc) crInc_structure (le_preimage_top _ ⊤) (overlapCoordinates r)

private theorem coherentEnlarge_smul_hfMZ (r : S) :
    secPullback (f := openHypersurfaceMap curveAmbientOpen')
      (openHypersurfaceMap_structure curveAmbientOpen') (le_preimage_top _ ⊤) (cr_fM r) = cr_fZ r := by
  let fX : Sec sAmbientXL X₀₁ := overlapOn le_rfl r
  let hinc : ambientToProjective ⁻¹ᵁ curveAmbientOpen' ≤ ambientToProjective ⁻¹ᵁ monicOverlapOpen :=
    ambientToProjective.preimage_mono curveAmbient_le_monic
  have hsq : openHypersurfaceMap curveAmbientOpen' ≫ crInc =
      ambientXL.homOfLE hinc ≫ openHypersurfaceMap monicOverlapOpen :=
    (openHypersurfaceMap_square curveAmbient_le_monic).symm
  have hL : secPullback (f := openHypersurfaceMap curveAmbientOpen')
      (openHypersurfaceMap_structure curveAmbientOpen') (le_preimage_top _ ⊤) (cr_fM r) =
      secPullback (f := ambientXL.homOfLE hinc)
        (openHypersurface_structure curveAmbient_le_monic) (le_preimage_top _ ⊤)
        (secPullback (f := openHypersurfaceMap monicOverlapOpen)
          (openHypersurfaceMap_structure monicOverlapOpen) (le_preimage_top _ ⊤)
          (overlapCoordinates r)) :=
    secPullback_comp_of_eq (openHypersurfaceMap_structure curveAmbientOpen') crInc_structure
      (openHypersurface_structure curveAmbient_le_monic)
      (openHypersurfaceMap_structure monicOverlapOpen) hsq
      (le_preimage_top _ ⊤) (le_preimage_top _ ⊤) (le_preimage_top _ ⊤) (le_preimage_top _ ⊤)
      (overlapCoordinates r)
  rw [hL, overlapCoordinates_pullback_eq_overlapOn r]
  apply (secToΓ _ ⊤).injective
  dsimp only [cr_fZ]
  rw [secToΓ_pullback, secToΓ_pullback, secToΓ_pullback]
  change (((ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι.appLE X₀₁ ⊤ _) ≫
      (ambientXL.homOfLE hinc).appLE ⊤ ⊤ _).hom _ = _
  rw [Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ ↦ φ.hom (secToΓ sAmbientXL X₀₁ fX))
    (KunnethPullbackAux.appLE_eq_of_eq (Scheme.homOfLE_ι ambientXL hinc) X₀₁ ⊤ _)

private theorem coherentEnlarge_smul_step1 (r : S) (x : OverlapNormalRow) :
    letI := overlapSModule
    normalToDivisorColumn (r • x) =
      (familyOperatorMap overlapDivisor'.covZ.open_ (fun _ ↦ le_top)
        (smulOperator (curveHypersurfaceOpen'.ι ≫ sAmbientXL) 6 (cr_fZ r))).mapH 2
          (normalToDivisorColumn x) := by
  let := coherentTwoModule sAmbientXL CW.toAmbient (le_refl X₀₁) 6
  let := overlapSModule
  let fX : Sec sAmbientXL X₀₁ := overlapOn le_rfl r
  let hZ_le_X : curveHypersurfaceOpen' ≤ X₀₁ :=
    QcrGysinBTCoherentEnlarge.overlap_hypersurface_complement.le.trans inf_le_left
  have : IsOpenImmersion curveHypersurfaceOpen'.ι :=
    inferInstanceAs (IsOpenImmersion (ambientToProjective ⁻¹ᵁ curveAmbientOpen').ι)
  let normFam : Fin overlapDivisor'.covZ.m → ambientXL.Opens :=
    fun i ↦ curveHypersurfaceOpen'.ι ''ᵁ overlapDivisor'.covZ.open_ i
  have hnormFam_le : ∀ i, normFam i ≤ X₀₁ := fun i ↦
    (Scheme.Hom.image_le_opensRange _ _).trans
      ((Scheme.Opens.opensRange_ι _).le.trans hZ_le_X)
  have hnormFam_aff : ∀ i, IsAffineOpen (normFam i) := fun i ↦
    (overlapDivisor'.covZ.isAffine i).image_of_isOpenImmersion curveHypersurfaceOpen'.ι
  have hnormFam_union : ⨆ i, fixedFamily CW.toAmbient X₀₁ i = ⨆ j, normFam j := by
    have hR : ⨆ j, normFam j = X₀₁ ⊓ U_C := by
      change (⨆ j, curveHypersurfaceOpen'.ι ''ᵁ overlapDivisor'.covZ.open_ j) = _
      rw [← Scheme.Hom.image_iSup, overlapDivisor'.covZ.covers, Scheme.Hom.image_top_eq_opensRange,
        Scheme.Opens.opensRange_ι]
      exact QcrGysinBTCoherentEnlarge.overlap_hypersurface_complement
    rw [hR]
    exact fixedFamily_union CW.toAmbient CW.toAmbient_iSup
  rw [overlapSModule_smul_eq r x]
  have hcov := coefficientCoverEquiv_operator (fixedFamily CW.toAmbient X₀₁) normFam
    (fun i ↦ X₀₁_isAffine.inf (CW.toAmbient_isAffine i)) hnormFam_aff hnormFam_union
    (fun _ ↦ inf_le_left) hnormFam_le (smulOperator sAmbientXL 6 fX) 2 x
  change ((coefficientColumnPullback (f := curveHypersurfaceOpen'.ι) rfl normFam
    overlapDivisor'.covZ.open_ id (fun i ↦ (curveHypersurfaceOpen'.ι.preimage_image_eq _).ge) 6).mapH 2)
    (coefficientCoverEquiv sAmbientXL (fixedFamily CW.toAmbient X₀₁) normFam
      (fun i ↦ X₀₁_isAffine.inf (CW.toAmbient_isAffine i)) hnormFam_aff _ 6 2
      ((familyOperatorMap (fixedFamily CW.toAmbient X₀₁) (fun _ ↦ inf_le_left)
        (smulOperator sAmbientXL 6 fX)).mapH 2 x)) = _
  rw [hcov]
  have hpb := familyOperatorMap_smul_eq_pullback
    (s := curveHypersurfaceOpen'.ι ≫ sAmbientXL) (sY := sAmbientXL)
    (fM := curveHypersurfaceOpen'.ι) rfl
    (W := ⊤) (W' := X₀₁)
    (show (⊤ : curveHypersurfaceOpen'.toScheme.Opens) ≤ curveHypersurfaceOpen'.ι ⁻¹ᵁ X₀₁ from
      fun z _ ↦ hZ_le_X z.property)
    normFam overlapDivisor'.covZ.open_ id
    (fun i ↦ (curveHypersurfaceOpen'.ι.preimage_image_eq _).ge)
    hnormFam_le (fun _ ↦ le_top) 6 fX
  have hpbH := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH 2) hpb)
    (coefficientCoverEquiv sAmbientXL (fixedFamily CW.toAmbient X₀₁) normFam
      (fun i ↦ X₀₁_isAffine.inf (CW.toAmbient_isAffine i)) hnormFam_aff hnormFam_union 6 2 x)
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hpbH
  exact hpbH.symm

private theorem cr_pImg_isQuasiIso :
    (coefficientColumnPullback (f := crInc) crInc_structure
      crAmbFam overlapDivisor'.covM.open_ id (fun _ ↦ (crInc.preimage_image_eq _).ge) 7).IsQuasiIso :=
  imagePullback_isQuasiIso crInc crInc_structure overlapDivisor'.covM.open_ 7

private theorem ovFractionCast_smul (r : S)
    (z : GenFrac (deRhamSec overlapStructure' ⊤ 7) crOvMonics) :
    ovFractionCast (overlapCoordinates r • z) = r • ovFractionCast z := by
  have hcast : ∀ (u : Fin 4 → S)
      (hu : overlapCoordinates.symm.toAlgHom ∘ crOvMonics = u)
      (w : GenFrac (deRhamSec overlapStructure' ⊤ 7) crOvMonics),
      (hu ▸ genFracMap overlapCoordinates.symm.toAlgHom crOvMonics 7)
          (overlapCoordinates r • w) =
        r • (hu ▸ genFracMap overlapCoordinates.symm.toAlgHom crOvMonics 7) w := by
    intro u hu w; subst hu
    exact (genFracMap_smul overlapCoordinates.symm.toAlgHom crOvMonics 7 (overlapCoordinates r) w).trans
      (congrArg (· • _) (overlapCoordinates.symm_apply_apply r))
  exact hcast monicOverlapFour (funext fun i ↦ overlapCoordinates.symm_apply_apply _) z

private theorem cr_divisorColumnToFractions_apply
    (hmon_le : (⨆ i, basicOpenFam overlapStructure' crOvMonics i) ≤ ⨆ i, crAmbFam i)
    (z : (cechCohomComplex overlapStructure' crAmbFam 7).H 3) :
    divisorColumnToFractions
        ((coefficientColumnPullback (f := crInc) crInc_structure
          crAmbFam overlapDivisor'.covM.open_ id (fun _ ↦ (crInc.preimage_image_eq _).ge) 7).mapH 3 z) =
      ovFractionCast
        (principalCechToFraction overlapStructure' QcrGysinBTMVImageClose.monicOverlap_top_isAffine
          crOvMonics 7
          (coherentOpenRestriction overlapStructure' crAmbFam
            (basicOpenFam overlapStructure' crOvMonics)
            crAmbFam_affine
            (fun _ ↦ QcrGysinBTMVImageClose.monicOverlap_top_isAffine.basicOpen _)
            hmon_le 7 3 z)) := by
  unfold divisorColumnToFractions
  simp only [LinearMap.comp_apply]
  exact congrArg (fun w ↦ ovFractionCast
    (principalCechToFraction overlapStructure' QcrGysinBTMVImageClose.monicOverlap_top_isAffine
      crOvMonics 7
      (coherentOpenRestriction overlapStructure' crAmbFam
        (basicOpenFam overlapStructure' crOvMonics) crAmbFam_affine
        (fun _ ↦ QcrGysinBTMVImageClose.monicOverlap_top_isAffine.basicOpen _) hmon_le 7 3 w)))
    (LinearEquiv.symm_apply_apply _ z)

private theorem cr_hmon_le :
    (⨆ i, basicOpenFam overlapStructure' crOvMonics i) ≤ ⨆ i, crAmbFam i := by
  have hr : crInc.opensRange = monicOverlapOpen.ι ⁻¹ᵁ curveAmbientOpen' :=
    Scheme.opensRange_homOfLE curveAmbient_le_monic
  have hu : ⨆ i, crAmbFam i = crInc.opensRange := by
    change (⨆ i, crInc ''ᵁ overlapDivisor'.covM.open_ i) = _
    rw [← Scheme.Hom.image_iSup, overlapDivisor'.covM.covers, Scheme.Hom.image_top_eq_opensRange]
  rw [hu, hr]
  change basicOpenSup overlapStructure' crOvMonics ≤ _
  rw [show basicOpenSup overlapStructure' crOvMonics =
      QcrGysinBTMVImageClose.monicOverlapComplement from
    QcrGysinBTMVImageClose.basicOpenSup_mappedOverlapMonics]
  exact fun u hu ↦ ⟨u.property, monicComplementUnion_le_curveComplement hu⟩

attribute [local irreducible] divisorColumnToFractions ovFractionCast

private theorem familyOperatorMap_smul_mapH_pullback {K : Type} [Field K] {X Y : Scheme}
    {s : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {fM : X ⟶ Y} (hfM : fM ≫ sY = s) {W : Y.Opens} {W' : X.Opens} (hW : W' ≤ fM ⁻¹ᵁ W)
    {m n : ℕ} (U : Fin m → Y.Opens) (V : Fin n → X.Opens)
    (ρ : Fin n → Fin m) (hρ : ∀ k, V k ≤ fM ⁻¹ᵁ U (ρ k))
    (hUW : ∀ i, U i ≤ W) (hVW' : ∀ k, V k ≤ W') (p : ℕ) (f : Sec sY W) (q : ℤ)
    (w : (cechCohomComplex sY U p).H q) :
    (familyOperatorMap V hVW' (smulOperator s p (secPullback hfM hW f))).mapH q
        ((coefficientColumnPullback hfM U V ρ hρ p).mapH q w) =
      (coefficientColumnPullback hfM U V ρ hρ p).mapH q
        ((familyOperatorMap U hUW (smulOperator sY p f)).mapH q w) := by
  have hpb := familyOperatorMap_smul_eq_pullback
    (s := s) (sY := sY) (fM := fM) hfM hW U V ρ hρ hUW hVW' p f
  have h := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH q) hpb) w
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at h
  exact h

private theorem cr_step3_hpbH (r : S)
    (w : (cechCohomComplex overlapStructure' crAmbFam 7).H 3) :
    (familyOperatorMap overlapDivisor'.covM.open_ (fun _ ↦ le_top)
      (smulOperator (curveAmbientOpen'.ι ≫ sAmbientP5L) 7 (cr_fM r))).mapH 3
        ((coefficientColumnPullback (f := crInc) crInc_structure
          crAmbFam overlapDivisor'.covM.open_ id (fun _ ↦ (crInc.preimage_image_eq _).ge) 7).mapH 3 w) =
      (coefficientColumnPullback (f := crInc) crInc_structure
        crAmbFam overlapDivisor'.covM.open_ id (fun _ ↦ (crInc.preimage_image_eq _).ge) 7).mapH 3
        ((familyOperatorMap crAmbFam (fun _ ↦ le_top)
          (smulOperator overlapStructure' 7 (overlapCoordinates r))).mapH 3 w) :=
  familyOperatorMap_smul_mapH_pullback crInc_structure (le_preimage_top _ ⊤)
    crAmbFam overlapDivisor'.covM.open_ id (fun _ ↦ (crInc.preimage_image_eq _).ge)
    (fun _ ↦ le_top) (fun _ ↦ le_top) 7 (overlapCoordinates r) 3 w

private theorem coherentEnlarge_smul_step3 (r : S)
    (y : H_cech (curveAmbientOpen'.ι ≫ sAmbientP5L) overlapDivisor'.covM 7 3) :
    divisorColumnToFractions
        ((familyOperatorMap overlapDivisor'.covM.open_ (fun _ ↦ le_top)
          (smulOperator (curveAmbientOpen'.ι ≫ sAmbientP5L) 7 (cr_fM r))).mapH 3 y) =
      r • divisorColumnToFractions y := by
  let w := (cr_pImg_isQuasiIso.equiv 3).symm y
  have hw : (coefficientColumnPullback (f := crInc) crInc_structure
      crAmbFam overlapDivisor'.covM.open_ id (fun _ ↦ (crInc.preimage_image_eq _).ge) 7).mapH 3 w = y :=
    (cr_pImg_isQuasiIso.equiv 3).apply_symm_apply y
  rw [← hw]
  have hmon_aff : ∀ i : Fin 4, IsAffineOpen (basicOpenFam overlapStructure' crOvMonics i) :=
    fun _ ↦ QcrGysinBTMVImageClose.monicOverlap_top_isAffine.basicOpen _
  refine (congrArg divisorColumnToFractions (cr_step3_hpbH r w)).trans ?_
  refine (cr_divisorColumnToFractions_apply cr_hmon_le _).trans ?_
  refine (congrArg (fun u ↦ ovFractionCast
    (principalCechToFraction overlapStructure' QcrGysinBTMVImageClose.monicOverlap_top_isAffine crOvMonics 7 u))
    (coherentOpenRestriction_smul overlapStructure' crAmbFam (basicOpenFam overlapStructure' crOvMonics)
      crAmbFam_affine hmon_aff cr_hmon_le (fun _ ↦ le_top) (basicOpenFam_le _ _) 7 3
      (overlapCoordinates r) w)).trans ?_
  refine (congrArg ovFractionCast
    (principalCechToFraction_smul overlapStructure' QcrGysinBTMVImageClose.monicOverlap_top_isAffine
      crOvMonics 7 (overlapCoordinates r) _)).trans ?_
  exact (ovFractionCast_smul r _).trans
    (congrArg (r • ·) (cr_divisorColumnToFractions_apply cr_hmon_le w).symm)

private theorem coherentEnlarge_smul (r : S) (x : OverlapNormalRow) :
    letI := overlapSModule
    coherentEnlarge (r • x) = r • coherentEnlarge x := by
  let := overlapSModule
  change divisorColumnToFractions (coherentDivisorBoundary overlapDivisor' 6
      (normalToDivisorColumn (r • x))) =
    r • divisorColumnToFractions (coherentDivisorBoundary overlapDivisor' 6 (normalToDivisorColumn x))
  have h1 := coherentEnlarge_smul_step1 r x
  have h2 := coherentDivisorBoundary_smul overlapDivisor' 6 (cr_fM r) (normalToDivisorColumn x)
  rw [coherentEnlarge_smul_hfMZ r] at h2
  have h3 := coherentEnlarge_smul_step3 r (coherentDivisorBoundary overlapDivisor' 6 (normalToDivisorColumn x))
  exact (congrArg (fun u ↦ divisorColumnToFractions (coherentDivisorBoundary overlapDivisor' 6 u)) h1).trans
    ((congrArg divisorColumnToFractions h2.symm).trans h3)

private theorem coherentResA_isLocalized_of_eq (T : ambientXL.Opens) (hT : T ≤ X₀₁)
    (f : Sec sAmbientXL X₀₁) (heq : T = ambientXL.basicOpen (secToΓ sAmbientXL X₀₁ f)) :
    letI := coherentTwoModule sAmbientXL CW.toAmbient (le_refl X₀₁) 6
    letI := coherentTwoModule sAmbientXL CW.toAmbient hT 6
    IsLocalizedModule (Submonoid.powers f)
      (coherentResA sAmbientXL CW.toAmbient (le_refl X₀₁) 6 hT) := by
  subst T
  exact coherentRes_basicOpen_isLocalizedModule sAmbientXL CW.toAmbient 6
    X₀₁_isAffine CW.toAmbient_isAffine f

private def coherentResS (g : S) :
    letI := overlapSModule
    letI := W_SModule g
    OverlapNormalRow →ₗ[S] coherentTwo sAmbientXL CW.toAmbient 6 (W g) :=
  letI := overlapSModule
  letI := W_SModule g
  letI := coherentTwoModule sAmbientXL CW.toAmbient (le_refl X₀₁) 6
  letI := coherentTwoModule sAmbientXL CW.toAmbient (W_le_overlap g) 6
  { toFun := coherentResA sAmbientXL CW.toAmbient (le_refl X₀₁) 6 (W_le_overlap g)
    map_add' := map_add _
    map_smul' := fun r x ↦ map_smul
      (coherentResA sAmbientXL CW.toAmbient (le_refl X₀₁) 6 (W_le_overlap g))
      (overlapOn le_rfl r) x }

private theorem coherentResS_isLocalized (g : S) :
    letI := overlapSModule
    letI := W_SModule g
    IsLocalizedModule (Submonoid.powers g) (coherentResS g) := by
  let := coherentTwoModule sAmbientXL CW.toAmbient (le_refl X₀₁) 6
  let := coherentTwoModule sAmbientXL CW.toAmbient (W_le_overlap g) 6
  let := overlapSModule
  let := W_SModule g
  have hlocA : IsLocalizedModule (Submonoid.powers (overlapOn le_rfl g))
      (coherentResA sAmbientXL CW.toAmbient (le_refl X₀₁) 6 (W_le_overlap g)) :=
    coherentResA_isLocalized_of_eq (W g) (W_le_overlap g) (overlapOn le_rfl g) (W_eq_basicOpen g)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    have hu := (Module.End.isUnit_iff _).mp (hlocA.map_units ⟨(overlapOn le_rfl g) ^ n, n, rfl⟩)
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun y : coherentTwo sAmbientXL CW.toAmbient 6 (W g) ↦
      overlapOn le_rfl (g ^ n) • y)
    rw [map_pow]; exact hu
  · intro y
    obtain ⟨⟨a, ⟨u, n, rfl⟩⟩, ha⟩ := hlocA.surj y
    refine ⟨⟨a, ⟨g ^ n, n, rfl⟩⟩, ?_⟩
    change overlapOn le_rfl (g ^ n) • y =
      coherentResA sAmbientXL CW.toAmbient (le_refl X₀₁) 6 (W_le_overlap g) a
    rw [map_pow]; exact ha
  · intro x y hxy
    obtain ⟨⟨u, n, rfl⟩, hxy'⟩ := hlocA.exists_of_eq hxy
    refine ⟨⟨g ^ n, n, rfl⟩, ?_⟩
    change overlapOn le_rfl (g ^ n) • x = overlapOn le_rfl (g ^ n) • y
    rw [map_pow]; exact hxy'

attribute [local irreducible] coherentEnlarge

private def coherentEnlargeLocS (g : S) :
    letI := overlapSModule
    OverlapNormalRow →ₗ[S] LocalizedOverlapFractions g :=
  letI := overlapSModule
  { toFun := fun x ↦ overlapFractionLocalization g (coherentEnlarge x)
    map_add' := fun x y ↦
      (congrArg (overlapFractionLocalization g) (LinearMap.map_add coherentEnlarge x y)).trans
        (LinearMap.map_add (overlapFractionLocalization g) (coherentEnlarge x) (coherentEnlarge y))
    map_smul' := fun r x ↦
      (congrArg (overlapFractionLocalization g) (coherentEnlarge_smul r x)).trans
        (LinearMap.map_smul (overlapFractionLocalization g) r (coherentEnlarge x)) }

/-- Complement enlargement on any principal open `W g`, obtained by universal localization. -/
def complementEnlarge (g : S) :
    coherentTwo sAmbientXL CW.toAmbient 6 (W g) →+ LocalizedOverlapFractions g :=
  letI := overlapSModule
  letI := W_SModule g
  letI := coherentResS_isLocalized g
  (IsLocalizedModule.lift (Submonoid.powers g) (coherentResS g) (coherentEnlargeLocS g)
    (IsLocalizedModule.map_units (overlapFractionLocalization g))).toAddMonoidHom

/-- Coherent enlargement factors through the coherent normal row on every principal open `W g`. -/
theorem complement_restriction (g : S) (x : OverlapNormalRow) :
    overlapFractionLocalization g (coherentEnlarge x) =
      complementEnlarge g (coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap g) x) := by
  let := overlapSModule
  let := W_SModule g
  let := coherentResS_isLocalized g
  let lift := IsLocalizedModule.lift (Submonoid.powers g) (coherentResS g) (coherentEnlargeLocS g)
    (IsLocalizedModule.map_units (overlapFractionLocalization g))
  have h1 := (IsLocalizedModule.lift_apply (Submonoid.powers g) (coherentResS g)
    (coherentEnlargeLocS g) (IsLocalizedModule.map_units (overlapFractionLocalization g)) x).symm
  have h2 : coherentResS g x = coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap g) x :=
    coherentResA_apply sAmbientXL CW.toAmbient (le_refl X₀₁) 6 (W_le_overlap g) x
  exact h1.trans (congrArg lift h2)

end ComplementRestriction

section ChartGeometry

open QcrTraceForm QcrTraceFormInstance QcrGysinBTDivisorNormClose.PrincipalGeometry

private theorem iCP5_eq_comp : iCP5 = iC ≫ ambientToProjective :=
  iC_comp_ambientToProjective.symm

private theorem mem_projectiveHypersurfaceComplement_iff (x : ambientP5L) :
    x ∈ projectiveHypersurfaceComplement ↔ x ∉ Set.range ambientToProjective := by
  have hrange : Set.range ambientToProjective =
      projectivePr5 ⁻¹' Set.range QcrHypersurfaceBridge.iX := by
    rw [← ambientToProjective_isPullback.isoPullback_hom_fst]
    change Set.range ((Limits.pullback.fst projectivePr5 QcrHypersurfaceBridge.iX) ∘
      ambientToProjective_isPullback.isoPullback.hom) = _
    have hsurj : Function.Surjective ambientToProjective_isPullback.isoPullback.hom := fun z ↦ by
      obtain ⟨w, hw⟩ := ambientToProjective_isPullback.isoPullback.hom.homeomorph.surjective z
      exact ⟨w, by simpa only [Scheme.Hom.homeomorph_apply] using hw⟩
    rw [Set.range_comp, Set.range_eq_univ.mpr hsurj, Set.image_univ, Scheme.Pullback.range_fst]
  rw [hrange, QcrHypersurfaceBridge.range_iX]
  change projectivePr5 x ∈ QcrHypersurfaceBridge.complementOpen ↔
    ¬ (projectivePr5 x ∉ (QcrHypersurfaceBridge.complementOpen : Set P5_K))
  exact not_not.symm

attribute [local implicit_reducible] normalBase
attribute [local irreducible] Sec.algebra deRhamMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] chartNormals chartDenominator chartMatrix
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing
attribute [local instance 2000] formsGroup formsKModule

private def chartZ_to_XL (a : SmoothIncidenceChart) : Z a ⟶ ambientXL :=
  Limits.pullback.snd (chartToAmbient a) ambientToProjective

private instance chartZ_to_XL_isOpenImmersion (a : SmoothIncidenceChart) :
    IsOpenImmersion (chartZ_to_XL a) := by
  unfold chartZ_to_XL; infer_instance

private theorem chartZ_to_XL_structure (a : SmoothIncidenceChart) :
    chartZ_to_XL a ≫ sAmbientXL = sZ a := by
  unfold chartZ_to_XL
  rw [← ambientToProjective_comp_structure, ← Category.assoc,
    ← Limits.pullback.condition, Category.assoc]
  rfl

private theorem chartZ_to_XL_opensRange (a : SmoothIncidenceChart) :
    (chartZ_to_XL a).opensRange = W (chartDenominator a) := by
  apply TopologicalSpace.Opens.ext
  ext y
  change y ∈ Set.range (Limits.pullback.snd (chartToAmbient a) ambientToProjective) ↔
    y ∈ (W (chartDenominator a) : Set ambientXL)
  rw [Scheme.Pullback.range_snd]
  have hrange : Set.range (chartToAmbient a) =
      monicOverlapOpen.ι '' (chartPrincipalOpen a : Set monicOverlapOpen.toScheme) := by
    change Set.range ((chartPrincipalOpen a).ι ≫ monicOverlapOpen.ι) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      show Set.range (chartPrincipalOpen a).ι = (chartPrincipalOpen a : Set _) from by
        rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι]]
  rw [Set.mem_preimage, hrange]
  have hbasic_ov : openHypersurfaceMap monicOverlapOpen ⁻¹ᵁ chartPrincipalOpen a =
      (ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι ⁻¹ᵁ W (chartDenominator a) := by
    have hpull := congrArg (secToΓ ((ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι ≫ sAmbientXL) ⊤)
      (overlapCoordinates_pullback_eq_overlapOn (chartDenominator a))
    rw [secToΓ_pullback, secToΓ_pullback] at hpull
    have hL : openHypersurfaceMap monicOverlapOpen ⁻¹ᵁ chartPrincipalOpen a =
        (ambientToProjective ⁻¹ᵁ monicOverlapOpen).toScheme.basicOpen
          (((openHypersurfaceMap monicOverlapOpen).appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
            (secToΓ overlapStructure ⊤ (overlapCoordinates (chartDenominator a)))) := by
      rw [Scheme.basicOpen_appLE, top_inf_eq]; rfl
    have hR : (ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι ⁻¹ᵁ W (chartDenominator a) =
        (ambientToProjective ⁻¹ᵁ monicOverlapOpen).toScheme.basicOpen
          (((ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι.appLE X₀₁ ⊤
            (fun x _ ↦ QcrGysinBTCoherentEnlarge.overlap_hypersurface ▸ x.property)).hom
            (secToΓ sAmbientXL X₀₁ (overlapOn le_rfl (chartDenominator a)))) := by
      rw [Scheme.basicOpen_appLE, top_inf_eq, W_eq_basicOpen]
    rw [hL, hR]
    exact congrArg (ambientToProjective ⁻¹ᵁ monicOverlapOpen).toScheme.basicOpen hpull
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hyOv : y ∈ ambientToProjective ⁻¹ᵁ monicOverlapOpen := by
      change ambientToProjective y ∈ monicOverlapOpen
      rw [← hxy]; exact x.property
    let y' : (ambientToProjective ⁻¹ᵁ monicOverlapOpen).toScheme := ⟨y, hyOv⟩
    have hy'_eq : openHypersurfaceMap monicOverlapOpen y' = x := by
      apply monicOverlapOpen.ι.isOpenEmbedding.injective
      change (openHypersurfaceMap monicOverlapOpen ≫ monicOverlapOpen.ι) y' = monicOverlapOpen.ι x
      rw [Scheme.Hom.resLE_comp_ι, hxy]; rfl
    have hy'_mem : y' ∈ openHypersurfaceMap monicOverlapOpen ⁻¹ᵁ chartPrincipalOpen a := by
      change openHypersurfaceMap monicOverlapOpen y' ∈ chartPrincipalOpen a
      rw [hy'_eq]; exact hx
    rw [hbasic_ov] at hy'_mem; exact hy'_mem
  · intro hyW
    have hyOv : y ∈ ambientToProjective ⁻¹ᵁ monicOverlapOpen :=
      QcrGysinBTCoherentEnlarge.overlap_hypersurface ▸ W_le_overlap (chartDenominator a) hyW
    let y' : (ambientToProjective ⁻¹ᵁ monicOverlapOpen).toScheme := ⟨y, hyOv⟩
    have hy'_mem : y' ∈ openHypersurfaceMap monicOverlapOpen ⁻¹ᵁ chartPrincipalOpen a := by
      rw [hbasic_ov]; exact hyW
    refine ⟨openHypersurfaceMap monicOverlapOpen y', hy'_mem, ?_⟩
    change (openHypersurfaceMap monicOverlapOpen ≫ monicOverlapOpen.ι) y' = ambientToProjective y
    rw [Scheme.Hom.resLE_comp_ι]; rfl

private theorem chartZ_to_XL_le_W (a : SmoothIncidenceChart) :
    (⊤ : (Z a).Opens) ≤ chartZ_to_XL a ⁻¹ᵁ W (chartDenominator a) :=
  fun z _ ↦ (chartZ_to_XL_opensRange a) ▸ ⟨z, rfl⟩

private theorem chartZ_to_XL_image_top (a : SmoothIncidenceChart) :
    chartZ_to_XL a ''ᵁ ⊤ = W (chartDenominator a) :=
  (Scheme.Hom.image_top_eq_opensRange _).trans (chartZ_to_XL_opensRange a)

private theorem chartZ_to_XL_pullback_bijective (a : SmoothIncidenceChart) :
    Function.Bijective
      (secPullback (f := chartZ_to_XL a) (chartZ_to_XL_structure a) (chartZ_to_XL_le_W a)) :=
  bijective_secPullback_of_image (chartZ_to_XL a) (chartZ_to_XL_structure a)
    (chartZ_to_XL_image_top a) (chartZ_to_XL_le_W a)

private theorem chartCoordinates_pullback_eq_chartToSections (a : SmoothIncidenceChart)
    (r : SmoothIncidenceRing a) :
    secPullback (f := i a) rfl (le_preimage_top (i a) ⊤) (coordinates a r) =
      secPullback (f := chartZ_to_XL a) (chartZ_to_XL_structure a) (chartZ_to_XL_le_W a)
        (chartToSections a le_rfl r) := by
  let L : SmoothIncidenceRing a →+* Sec (sZ a) ⊤ :=
    (secPullback (f := i a) rfl (le_preimage_top (i a) ⊤)).toRingHom.comp (coordinates a).toRingHom
  let R' : SmoothIncidenceRing a →+* Sec (sZ a) ⊤ :=
    (secPullback (f := chartZ_to_XL a) (chartZ_to_XL_structure a) (chartZ_to_XL_le_W a)).toRingHom.comp
      (chartToSections a le_rfl)
  suffices h : L = R' from RingHom.congr_fun h r
  apply IsLocalization.ringHom_ext (Submonoid.powers (chartDenominator a))
  apply RingHom.ext; intro g
  change secPullback (f := i a) rfl (le_preimage_top (i a) ⊤)
      (coordinates a (algebraMap S (SmoothIncidenceRing a) g)) =
    secPullback (f := chartZ_to_XL a) (chartZ_to_XL_structure a) (chartZ_to_XL_le_W a)
      (chartToSections a le_rfl (algebraMap S (SmoothIncidenceRing a) g))
  rw [coordinates_algebraMap, chartToSections_algebraMap]
  let zToOv : (⊤ : (Z a).Opens).toScheme ⟶ (ambientToProjective ⁻¹ᵁ monicOverlapOpen).toScheme :=
    (chartZ_to_XL a).resLE (ambientToProjective ⁻¹ᵁ monicOverlapOpen) ⊤ (fun z _ ↦
      QcrGysinBTCoherentEnlarge.overlap_hypersurface ▸
        W_le_overlap (chartDenominator a) (chartZ_to_XL_le_W a (show z ∈ ⊤ from trivial)))
  have hzToOv_ι : zToOv ≫ (ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι =
      (⊤ : (Z a).Opens).ι ≫ chartZ_to_XL a := Scheme.Hom.resLE_comp_ι _ _
  have hzToOv_ov : zToOv ≫ openHypersurfaceMap monicOverlapOpen =
      (⊤ : (Z a).Opens).ι ≫ (i a ≫ (chartPrincipalOpen a).ι) := by
    apply (cancel_mono monicOverlapOpen.ι).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hzToOv_ι,
      Category.assoc, Category.assoc, Category.assoc]
    exact congrArg ((⊤ : (Z a).Opens).ι ≫ ·) Limits.pullback.condition.symm
  have htop_inj : Function.Injective (((⊤ : (Z a).Opens).ι).appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom := by
    have himg : (⊤ : (Z a).Opens).ι ''ᵁ ⊤ = ⊤ := Scheme.Opens.ι_image_top _
    exact (KunnethPullbackAux.bijective_appLE_of_eq _ himg _).1
  apply (secToΓ (sZ a) ⊤).injective; apply htop_inj
  have hLHS : (((⊤ : (Z a).Opens).ι).appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
      (((i a).appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
        (((chartPrincipalOpen a).ι.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
          (secToΓ overlapStructure ⊤ (overlapCoordinates g)))) =
      (zToOv.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
        (((openHypersurfaceMap monicOverlapOpen).appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
          (secToΓ overlapStructure ⊤ (overlapCoordinates g))) := by
    change ((((chartPrincipalOpen a).ι.appLE ⊤ ⊤ _ ≫ (i a).appLE ⊤ ⊤ _) ≫
        (⊤ : (Z a).Opens).ι.appLE ⊤ ⊤ _)).hom _ =
      ((openHypersurfaceMap monicOverlapOpen).appLE ⊤ ⊤ _ ≫ zToOv.appLE ⊤ ⊤ _).hom _
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun φ ↦ φ.hom (secToΓ overlapStructure ⊤ (overlapCoordinates g)))
      (KunnethPullbackAux.appLE_eq_of_eq hzToOv_ov.symm ⊤ ⊤ (le_preimage_top _ ⊤))
  have hpull := congrArg (secToΓ ((ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι ≫ sAmbientXL) ⊤)
    (overlapCoordinates_pullback_eq_overlapOn g)
  have hRHS : (((⊤ : (Z a).Opens).ι).appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
      (((chartZ_to_XL a).appLE (W (chartDenominator a)) ⊤ (chartZ_to_XL_le_W a)).hom
        (secToΓ sAmbientXL (W (chartDenominator a)) (overlapOn (W_le_overlap (chartDenominator a)) g))) =
      (zToOv.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
        (((ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι.appLE X₀₁ ⊤
          (fun x _ ↦ QcrGysinBTCoherentEnlarge.overlap_hypersurface ▸ x.property)).hom
          (secToΓ sAmbientXL X₀₁ (overlapOn le_rfl g))) := by
    have hon : overlapOn (W_le_overlap (chartDenominator a)) g =
        secRes sAmbientXL (W_le_overlap (chartDenominator a)) (overlapOn le_rfl g) := by
      let ovSec : Sec sAmbientXL (normalizationMap ''ᵁ normalizationOverlap) :=
        (secToΓ sAmbientXL _).symm (overlapSections g)
      change secRes sAmbientXL _ ovSec =
        secRes sAmbientXL (W_le_overlap (chartDenominator a)) (secRes sAmbientXL _ ovSec)
      rw [← AlgHom.comp_apply, secRes_comp]
    rw [hon, secToΓ_res]
    change ((ambientXL.presheaf.map (homOfLE (W_le_overlap (chartDenominator a))).op ≫
        (chartZ_to_XL a).appLE (W (chartDenominator a)) ⊤ (chartZ_to_XL_le_W a)) ≫
        (⊤ : (Z a).Opens).ι.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom _ =
      (((ambientToProjective ⁻¹ᵁ monicOverlapOpen).ι.appLE X₀₁ ⊤ _) ≫
        zToOv.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom _
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun φ ↦ φ.hom (secToΓ sAmbientXL X₀₁ (overlapOn le_rfl g)))
      (KunnethPullbackAux.appLE_eq_of_eq hzToOv_ι.symm X₀₁ ⊤ _)
  rw [secToΓ_pullback, secToΓ_pullback]
  change (((⊤ : (Z a).Opens).ι).appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
      (((i a).appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
        (((chartPrincipalOpen a).ι.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
          (secToΓ overlapStructure ⊤ (overlapCoordinates g)))) = _
  rw [hLHS, hRHS]
  rw [secToΓ_pullback, secToΓ_pullback] at hpull
  exact congrArg (zToOv.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom hpull

private theorem chartZ_pulledGenerators (a : SmoothIncidenceChart) (k : Fin 3) :
    regularImmersionPulledGenerators (show i a ≫ sM a = sZ a from rfl)
        (smoothChartThree (sM a) a (coordinates a)) k =
      secPullback (f := chartZ_to_XL a) (chartZ_to_XL_structure a) (chartZ_to_XL_le_W a)
        (chartThree a le_rfl k) :=
  chartCoordinates_pullback_eq_chartToSections a (chartNormals a k.succ)

private theorem chartNormals_cons_eq (a : SmoothIncidenceChart) :
    normals a = Fin.cons (smoothChartEquation (sM a) a (coordinates a))
      (smoothChartThree (sM a) a (coordinates a)) := by
  funext k; exact Fin.cases rfl (fun _ ↦ rfl) k

private abbrev chartW4 (a : SmoothIncidenceChart) : (M a).Opens :=
  basicOpenSup (sM a) (Fin.cons (smoothChartEquation (sM a) a (coordinates a))
    (smoothChartThree (sM a) a (coordinates a)))

private abbrev chartV3 (a : SmoothIncidenceChart) : (Z a).Opens :=
  basicOpenSup (sZ a) (regularImmersionPulledGenerators (show i a ≫ sM a = sZ a from rfl)
    (smoothChartThree (sM a) a (coordinates a)))

private def chartD4 (a : SmoothIncidenceChart) :=
  principalFourOpenDivisorData (sM a) (j a) (i a) rfl rfl (hTop a)
    (smoothChartEquation (sM a) a (coordinates a)) (QcrGysinBTOverlapChartClose.hf a)
    (QcrGysinBTOverlapChartClose.hideal a) (hopen a) (smoothChartThree (sM a) a (coordinates a))

private theorem chartW4_eq_basicOpenSup_normals (a : SmoothIncidenceChart) :
    chartW4 a = ⨆ k, basicOpenFam (sM a) (normals a) k := by
  unfold chartW4
  change (⨆ k, basicOpenFam (sM a) (Fin.cons (smoothChartEquation (sM a) a (coordinates a))
    (smoothChartThree (sM a) a (coordinates a))) k) = _
  rw [← chartNormals_cons_eq]

private theorem range_i_eq_compl_basicOpen (a : SmoothIncidenceChart) :
    Set.range (i a) =
      ((M a).basicOpen (secToΓ (sM a) ⊤ (smoothChartEquation (sM a) a (coordinates a))) : Set (M a))ᶜ := by
  have hs := (i a).ker.coe_support_inter ⟨⊤, hTop a⟩
  have hz : (M a).zeroLocus (U := ⊤) (↑((i a).ker.ideal ⟨⊤, hTop a⟩)) = Set.range (i a) := by
    simpa only [Scheme.Hom.support_ker, TopologicalSpace.Closeds.coe_closure,
      TopologicalSpace.Opens.coe_top, Set.inter_univ,
      (i a).isClosedEmbedding.isClosed_range.closure_eq] using hs.symm
  rw [← hz, QcrGysinBTOverlapChartClose.hideal a, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]

private theorem chartV3_eq_preimage_UC (a : SmoothIncidenceChart) :
    chartV3 a = chartZ_to_XL a ⁻¹ᵁ U_C := by
  have hsup : U_C ⊓ W (chartDenominator a) =
      ⨆ k : Fin 3, ambientXL.basicOpen
        (secToΓ sAmbientXL (W (chartDenominator a)) (chartThree a le_rfl k)) :=
    curveComplement_eq_basicOpenSup_of_span (W (chartDenominator a)) (W_isAffine _)
      (chartThree a le_rfl) (chartThree_ideal a le_rfl (W_isAffine _)).symm
  have hpre_inf : chartZ_to_XL a ⁻¹ᵁ U_C = chartZ_to_XL a ⁻¹ᵁ (U_C ⊓ W (chartDenominator a)) := by
    rw [Scheme.Hom.preimage_inf, inf_eq_left.mpr (le_top.trans (chartZ_to_XL_le_W a))]
  rw [hpre_inf, hsup, Scheme.Hom.preimage_iSup]
  refine iSup_congr fun k ↦ ?_
  change (Z a).basicOpen (secToΓ (sZ a) ⊤
      (regularImmersionPulledGenerators (show i a ≫ sM a = sZ a from rfl)
        (smoothChartThree (sM a) a (coordinates a)) k)) = _
  rw [chartZ_pulledGenerators a k, secToΓ_pullback, Scheme.basicOpen_appLE, top_inf_eq]

private theorem chartToAmbient_preimage_curveComplement (a : SmoothIncidenceChart) :
    chartToAmbient a ⁻¹ᵁ projectiveCurveComplement = chartW4 a := by
  apply TopologicalSpace.Opens.ext; ext x
  by_cases hx : x ∈ Set.range (i a)
  · obtain ⟨z, rfl⟩ := hx
    have hZ : i a z ∈ chartW4 a ↔ z ∈ chartV3 a := by
      change z ∈ i a ⁻¹ᵁ chartW4 a ↔ z ∈ chartV3 a
      exact Iff.of_eq (congrArg (z ∈ ·) (principalFourOpen_divisorOpen (sM a) (i a) rfl (hTop a)
        (smoothChartEquation (sM a) a (coordinates a)) (QcrGysinBTOverlapChartClose.hideal a)
        (smoothChartThree (sM a) a (coordinates a))))
    have hC : chartToAmbient a (i a z) ∈ projectiveCurveComplement ↔ chartZ_to_XL a z ∈ U_C := by
      rw [← ambientToProjective_preimage_curveComplement]
      change (i a ≫ chartToAmbient a) z ∈ projectiveCurveComplement ↔
        (chartZ_to_XL a ≫ ambientToProjective) z ∈ projectiveCurveComplement
      rw [chartZ_to_XL, Limits.pullback.condition]
    exact hC.trans ((by rw [chartV3_eq_preimage_UC a]; rfl : chartZ_to_XL a z ∈ U_C ↔ z ∈ chartV3 a).trans hZ.symm)
  · have hmemW : x ∈ chartW4 a := by
      have h0 : x ∈ (M a).basicOpen (secToΓ (sM a) ⊤ (smoothChartEquation (sM a) a (coordinates a))) := by
        by_contra hnot
        exact hx ((range_i_eq_compl_basicOpen a).symm ▸ hnot)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(0 : Fin 4), h0⟩
    have hmemC : chartToAmbient a x ∈ projectiveCurveComplement := by
      rintro ⟨c, hc⟩
      have hmemA : chartToAmbient a x ∈ Set.range ambientToProjective := by
        refine ⟨iC c, ?_⟩
        change (iC ≫ ambientToProjective) c = chartToAmbient a x
        rw [← iCP5_eq_comp]; exact hc
      exact hx (by rw [i, Scheme.Pullback.range_fst]; exact hmemA)
    exact ⟨fun _ ↦ hmemW, fun _ ↦ hmemC⟩

private theorem chartW4_le_curveAmbient (a : SmoothIncidenceChart) :
    chartW4 a ≤ chartToAmbient a ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement) := by
  intro x hx
  refine ⟨?_, (chartToAmbient_preimage_curveComplement a).ge hx⟩
  change ((chartPrincipalOpen a).ι ≫ monicOverlapOpen.ι) x ∈ monicOverlapOpen
  exact ((chartPrincipalOpen a).ι x).property

private def chartW4_to_curveAmbient (a : SmoothIncidenceChart) :
    (chartW4 a).toScheme ⟶ (divisorMVOpen 3 ⊓ projectiveCurveComplement).toScheme :=
  (chartToAmbient a).resLE (divisorMVOpen 3 ⊓ projectiveCurveComplement) (chartW4 a)
    (chartW4_le_curveAmbient a)

private theorem chartW4_to_curveAmbient_comp_ι (a : SmoothIncidenceChart) :
    chartW4_to_curveAmbient a ≫ (divisorMVOpen 3 ⊓ projectiveCurveComplement).ι =
      (chartW4 a).ι ≫ chartToAmbient a :=
  Scheme.Hom.resLE_comp_ι _ _

private theorem chartW4_to_curveAmbient_comp_inc (a : SmoothIncidenceChart) :
    chartW4_to_curveAmbient a ≫ crInc = (chartW4 a).ι ≫ (chartPrincipalOpen a).ι := by
  apply (cancel_mono monicOverlapOpen.ι).mp
  change chartW4_to_curveAmbient a ≫ ambientP5L.homOfLE curveAmbient_le_monic ≫ monicOverlapOpen.ι = _
  rw [Scheme.homOfLE_ι, chartW4_to_curveAmbient_comp_ι, Category.assoc]

private theorem chartW4_to_curveAmbient_structure (a : SmoothIncidenceChart) :
    chartW4_to_curveAmbient a ≫ ((divisorMVOpen 3 ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L) =
      (chartW4 a).ι ≫ sM a := by
  rw [← Category.assoc, chartW4_to_curveAmbient_comp_ι, Category.assoc]; rfl

private instance chartW4_to_curveAmbient_isOpenImmersion (a : SmoothIncidenceChart) :
    IsOpenImmersion (chartW4_to_curveAmbient a) := by
  have : IsOpenImmersion (chartW4_to_curveAmbient a ≫
      (divisorMVOpen 3 ⊓ projectiveCurveComplement).ι) :=
    (chartW4_to_curveAmbient_comp_ι a).symm ▸ inferInstance
  exact IsOpenImmersion.of_comp (chartW4_to_curveAmbient a)
    (divisorMVOpen 3 ⊓ projectiveCurveComplement).ι

private theorem chartV3_le_curveHypersurface (a : SmoothIncidenceChart) :
    chartV3 a ≤ chartZ_to_XL a ⁻¹ᵁ (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)) := by
  intro z hz
  have hzM : i a z ∈ chartW4 a := by
    change z ∈ i a ⁻¹ᵁ chartW4 a
    rw [chartW4, principalFourOpen_divisorOpen (sM a) (i a) rfl (hTop a)
      (smoothChartEquation (sM a) a (coordinates a)) (QcrGysinBTOverlapChartClose.hideal a)]
    exact hz
  have h := chartW4_le_curveAmbient a hzM
  change (i a ≫ chartToAmbient a) z ∈ divisorMVOpen 3 ⊓ projectiveCurveComplement at h
  rw [Limits.pullback.condition] at h
  exact h

private abbrev chartV3_to_curveHypersurface (a : SmoothIncidenceChart) :
    (chartV3 a).toScheme ⟶
      (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).toScheme :=
  (chartZ_to_XL a).resLE (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement))
    (chartV3 a) (chartV3_le_curveHypersurface a)

private theorem chartV3_to_curveHypersurface_comp_ι (a : SmoothIncidenceChart) :
    chartV3_to_curveHypersurface a ≫
        (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).ι =
      (chartV3 a).ι ≫ chartZ_to_XL a :=
  Scheme.Hom.resLE_comp_ι _ _

private theorem chartV3_to_curveHypersurface_structure (a : SmoothIncidenceChart) :
    chartV3_to_curveHypersurface a ≫
        ((ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).ι ≫ sAmbientXL) =
      (chartV3 a).ι ≫ sZ a := by
  rw [← Category.assoc, chartV3_to_curveHypersurface_comp_ι, Category.assoc, chartZ_to_XL_structure]

private abbrev chartD4_i (a : SmoothIncidenceChart) : (chartV3 a).toScheme ⟶ (chartW4 a).toScheme :=
  principalRestrictionAtOpen (i a) (chartW4 a) (chartV3 a)
    (principalFourOpen_divisorOpen (sM a) (i a) rfl (hTop a)
      (smoothChartEquation (sM a) a (coordinates a)) (QcrGysinBTOverlapChartClose.hideal a)
      (smoothChartThree (sM a) a (coordinates a))).symm

private abbrev chartD4_j (a : SmoothIncidenceChart) :
    (j a ⁻¹ᵁ chartW4 a).toScheme ⟶ (chartW4 a).toScheme :=
  morphismRestrict (j a) (chartW4 a)

private theorem chartV3_square (a : SmoothIncidenceChart) :
    chartV3_to_curveHypersurface a ≫ openHypersurfaceMap (divisorMVOpen 3 ⊓ projectiveCurveComplement) =
      chartD4_i a ≫ chartW4_to_curveAmbient a := by
  apply (cancel_mono (divisorMVOpen 3 ⊓ projectiveCurveComplement).ι).mp
  rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
    chartV3_to_curveHypersurface_comp_ι, Category.assoc,
    Category.assoc, chartW4_to_curveAmbient_comp_ι, ← Category.assoc]
  change (chartV3 a).ι ≫ (chartZ_to_XL a ≫ ambientToProjective) =
    ((i a).resLE (chartW4 a) (chartV3 a) _ ≫ (chartW4 a).ι) ≫ chartToAmbient a
  rw [Scheme.Hom.resLE_comp_ι, Category.assoc, chartZ_to_XL, Limits.pullback.condition]

private theorem chartU4_le_curveU (a : SmoothIncidenceChart) :
    j a ⁻¹ᵁ chartW4 a ≤ (j a ≫ chartToAmbient a) ⁻¹ᵁ
      ((divisorMVOpen 3 ⊓ projectiveCurveComplement) ⊓ projectiveHypersurfaceComplement) := by
  intro u hu
  refine ⟨chartW4_le_curveAmbient a hu, ?_⟩
  apply (mem_projectiveHypersurfaceComplement_iff (chartToAmbient a (j a u))).mpr
  intro hmem
  have hmemI : j a u ∈ Set.range (i a) := by
    rw [i, Scheme.Pullback.range_fst]; exact hmem
  rw [range_i_eq_compl_basicOpen a] at hmemI
  have hj : j a u ∈ (M a).basicOpen (secToΓ (sM a) ⊤ (smoothChartEquation (sM a) a (coordinates a))) := by
    rw [hopen a]; exact ⟨u, rfl⟩
  exact hmemI hj

private def chartU4_to_curveU (a : SmoothIncidenceChart) :
    (j a ⁻¹ᵁ chartW4 a).toScheme ⟶
      ((divisorMVOpen 3 ⊓ projectiveCurveComplement).ι ⁻¹ᵁ projectiveHypersurfaceComplement).toScheme :=
  ((j a ≫ chartToAmbient a).resLE _ (j a ⁻¹ᵁ chartW4 a) (chartU4_le_curveU a)) ≫
    (IsOpenImmersion.isoOfRangeEq
      ((divisorMVOpen 3 ⊓ projectiveCurveComplement) ⊓ projectiveHypersurfaceComplement).ι
      (((divisorMVOpen 3 ⊓ projectiveCurveComplement).ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫
        (divisorMVOpen 3 ⊓ projectiveCurveComplement).ι)
      (by
        rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι,
          Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm])).hom

private theorem chartU4_square (a : SmoothIncidenceChart) :
    chartU4_to_curveU a ≫
        ((divisorMVOpen 3 ⊓ projectiveCurveComplement).ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι =
      chartD4_j a ≫ chartW4_to_curveAmbient a := by
  apply (cancel_mono (divisorMVOpen 3 ⊓ projectiveCurveComplement).ι).mp
  rw [Category.assoc, chartU4_to_curveU, Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, Scheme.Hom.resLE_comp_ι,
    Category.assoc, chartW4_to_curveAmbient_comp_ι, ← Category.assoc]
  change (j a ⁻¹ᵁ chartW4 a).ι ≫ j a ≫ chartToAmbient a =
    (morphismRestrict (j a) (chartW4 a) ≫ (chartW4 a).ι) ≫ chartToAmbient a
  rw [morphismRestrict_ι, Category.assoc]

private theorem chartU4_structure (a : SmoothIncidenceChart) :
    chartU4_to_curveU a ≫
        (((divisorMVOpen 3 ⊓ projectiveCurveComplement).ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫
          ((divisorMVOpen 3 ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L)) =
      (j a ⁻¹ᵁ chartW4 a).ι ≫ sU a := by
  rw [← Category.assoc, chartU4_square, Category.assoc, chartW4_to_curveAmbient_structure,
    ← Category.assoc]
  change (morphismRestrict (j a) (chartW4 a) ≫ (chartW4 a).ι) ≫ sM a = _
  rw [morphismRestrict_ι, Category.assoc]

/-- The `GenericField`-algebra version of `chartToSections a le_rfl`. -/
private def chartToSectionsAlg (a : SmoothIncidenceChart) :
    SmoothIncidenceRing a →ₐ[GenericField] Sec sAmbientXL (W (chartDenominator a)) where
  toRingHom := chartToSections a le_rfl
  commutes' k := by
    apply (chartZ_to_XL_pullback_bijective a).1
    change secPullback (chartZ_to_XL_structure a) (chartZ_to_XL_le_W a)
      (chartToSections a le_rfl (algebraMap GenericField (SmoothIncidenceRing a) k)) = _
    rw [← chartCoordinates_pullback_eq_chartToSections a
      (algebraMap GenericField (SmoothIncidenceRing a) k),
      AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]

private def chartQuotientToCurve (a : SmoothIncidenceChart) :
    ChartCurveRing a →ₐ[GenericField] Sec (iC ≫ normalBase) (iC ⁻¹ᵁ W (chartDenominator a)) :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range (chartNormals a)))
    ((secPullback (f := iC) rfl (le_refl (iC ⁻¹ᵁ W (chartDenominator a)))).comp
      (chartToSectionsAlg a))
    (by
      intro x hx
      have hx' : chartToSections a le_rfl x ∈ iC.ker.ideal ⟨W (chartDenominator a), W_isAffine _⟩ := by
        rw [← chartToSections_ideal a le_rfl (W_isAffine _), Set.range_comp, ← Ideal.map_span]
        exact Ideal.mem_map_of_mem _ hx
      rw [Scheme.Hom.ker_apply] at hx'
      apply (secToΓ (iC ≫ normalBase) (iC ⁻¹ᵁ W (chartDenominator a))).injective
      dsimp only [AlgHom.comp_apply]
      rw [secToΓ_pullback, map_zero, Scheme.Hom.appLE_eq_app]
      exact hx')

private theorem chartQuotientToCurve_mk (a : SmoothIncidenceChart) (r : SmoothIncidenceRing a) :
    chartQuotientToCurve a (Ideal.Quotient.mk (Ideal.span (Set.range (chartNormals a))) r) =
      secPullback (f := iC) rfl (le_refl (iC ⁻¹ᵁ W (chartDenominator a)))
        (chartToSectionsAlg a r) := rfl

private theorem mpr_heq {α β : Type} (e : α = β) (f : β) : HEq (Eq.mpr e f) f := by
  cases e; rfl

private theorem deRhamSec_commRing_eq {K : Type} {X : Scheme} {p : ℕ}
    {rK₁ rK₂ : CommRing K} (hrK : rK₁ = rK₂)
    {s₁ : X ⟶ Spec (@CommRingCat.of K rK₁)} {s₂ : X ⟶ Spec (@CommRingCat.of K rK₂)}
    (hs : HEq s₁ s₂) {O₁ O₂ : X.Opens} (hO : O₁ = O₂) :
    @deRhamSec K rK₁ X s₁ O₁ p = @deRhamSec K rK₂ X s₂ O₂ p := by
  subst hrK; cases hs; subst hO; rfl

private theorem sec_heq_of_eq {K : Type} {X : Scheme}
    {rK₁ rK₂ : CommRing K} (hrK : rK₁ = rK₂)
    {s₁ : X ⟶ Spec (@CommRingCat.of K rK₁)} {s₂ : X ⟶ Spec (@CommRingCat.of K rK₂)}
    (hs : HEq s₁ s₂) {O₁ O₂ : X.Opens} (hO : O₁ = O₂) :
    @Sec K rK₁ X s₁ O₁ = @Sec K rK₂ X s₂ O₂ := by
  subst hrK; cases hs; subst hO; rfl

private theorem sec_commRing_heq {K : Type} {X : Scheme}
    {rK₁ rK₂ : CommRing K} (hrK : rK₁ = rK₂)
    {s₁ : X ⟶ Spec (@CommRingCat.of K rK₁)} {s₂ : X ⟶ Spec (@CommRingCat.of K rK₂)}
    (hs : HEq s₁ s₂) {O₁ O₂ : X.Opens} (hO : O₁ = O₂) :
    HEq (@Sec.commRing K rK₁ X s₁ O₁) (@Sec.commRing K rK₂ X s₂ O₂) := by
  subst hrK; cases hs; subst hO; rfl

private theorem sec_algebra_heq {K : Type} {X : Scheme}
    {rK₁ rK₂ : CommRing K} (hrK : rK₁ = rK₂)
    {s₁ : X ⟶ Spec (@CommRingCat.of K rK₁)} {s₂ : X ⟶ Spec (@CommRingCat.of K rK₂)}
    (hs : HEq s₁ s₂) {O₁ O₂ : X.Opens} (hO : O₁ = O₂) :
    HEq (@Sec.algebra K rK₁ X s₁ O₁) (@Sec.algebra K rK₂ X s₂ O₂) := by
  subst hrK; cases hs; subst hO; rfl

private theorem inspect_mB_mA
    {K : Type} {sK : Semiring K}
    {A : Type} {mA : AddCommMonoid A} {MA : @Module K A sK mA}
    {B : Type} {mB : AddCommMonoid B} {MB : @Module K B sK mB}
    (f : @LinearMap K K sK sK (@RingHom.id K sK.toNonAssocSemiring) A B mA mB MA MB)
    (hf : HEq f (@LinearMap.id K A sK mA MA))
    (hB : B = A) (hm : HEq mB mA) (hM : HEq MB MA) (a : A) :
    HEq (f a) a := by
  subst hB; cases hm; cases hM; cases hf; rfl

private theorem linearMap_comp_apply_any {K A B C : Type} {sK : Semiring K}
    {mA : AddCommMonoid A} {mB : AddCommMonoid B} {mC : AddCommMonoid C}
    {MA : @Module K A sK mA} {MB : @Module K B sK mB} {MC : @Module K C sK mC}
    (f : @LinearMap K K sK sK (@RingHom.id K sK.toNonAssocSemiring) B C mB mC MB MC)
    (g : @LinearMap K K sK sK (@RingHom.id K sK.toNonAssocSemiring) A B mA mB MA MB) (x : A) :
    (f.comp g) x = f (g x) := rfl

private theorem deRhamMap_cast_heq
    (s' : genericCurveScheme ⟶ Spec (CommRingCat.of GenericField)) (hs : s' = curveToK)
    (O' : genericCurveScheme.Opens) (hO : O' = curveOpen0 ⊓ curveOpen1)
    (θ : OverlapSource) :
    HEq (deRhamMap ((hs.symm ▸ hO.symm ▸ (AlgEquiv.refl : Sec curveToK (curveOpen0 ⊓ curveOpen1) ≃ₐ[GenericField]
      Sec curveToK (curveOpen0 ⊓ curveOpen1)) :
      Sec curveToK (curveOpen0 ⊓ curveOpen1) ≃ₐ[GenericField] Sec s' O').toAlgHom) 3 θ) θ := by
  subst hs; subst hO
  change HEq (deRhamMap (AlgHom.id GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1))) 3 θ) θ
  rw [deRhamMap_id, LinearMap.id_apply]

private theorem secToΓ_cast_equiv
    (s' : genericCurveScheme ⟶ Spec (CommRingCat.of GenericField)) (hs : curveToK = s')
    (O' : genericCurveScheme.Opens) (hO : curveOpen0 ⊓ curveOpen1 = O')
    (z : Sec curveToK (curveOpen0 ⊓ curveOpen1)) :
    secToΓ s' O' ((hs ▸ hO ▸ (AlgEquiv.refl : Sec curveToK (curveOpen0 ⊓ curveOpen1) ≃ₐ[GenericField]
      Sec curveToK (curveOpen0 ⊓ curveOpen1)) :
      Sec curveToK (curveOpen0 ⊓ curveOpen1) ≃ₐ[GenericField] Sec s' O') z) =
    (genericCurveScheme.presheaf.map (eqToHom hO.symm).op).hom
      (secToΓ curveToK (curveOpen0 ⊓ curveOpen1) z) := by
  subst hs; subst hO
  change secToΓ curveToK (curveOpen0 ⊓ curveOpen1) z =
    (genericCurveScheme.presheaf.map (𝟙 _)).hom (secToΓ curveToK (curveOpen0 ⊓ curveOpen1) z)
  rw [CategoryTheory.Functor.map_id]; rfl

private theorem chartQuotientToCurve_hcurv_eq (p : MvPolynomial (Fin 6) PfaffianField) :
    (iC.appLE (normalizationMap ''ᵁ normalizationOverlap)
        (iC ⁻¹ᵁ (normalizationMap ''ᵁ normalizationOverlap)) le_rfl).hom
        (overlapSections (overlapPolynomialMap p)) =
      (genericCurveScheme.presheaf.map (homOfLE
        (show iC ⁻¹ᵁ (normalizationMap ''ᵁ normalizationOverlap) ≤ curveOpen0 from by
          rw [normalizationOverlap_image_eq, overlap_preimage]; exact inf_le_left)).op).hom
        (secToΓ curveToK curveOpen0 (curveChartSecEquiv 0 (curveAffineQuotient 0 p))) := by
  have hcomp_eval : ambientCurveSectionEval 0 (ambientPolynomialMap 0 p) =
      curveAffineQuotient 0 p :=
    RingHom.congr_fun (ambientCurveSectionEval_comp_polynomial 0) p
  have hle_chart : (genericCurveChart 0) ⁻¹ᵁ (iC ⁻¹ᵁ (normalizationMap ''ᵁ normalizationOverlap)) ≤
      (curveIntoAmbientChart 0) ⁻¹ᵁ normalizationOverlap := by
    intro x hx
    have hx' : (curveIntoAmbientChart 0 ≫ normalizationMap) x ∈
        normalizationMap ''ᵁ normalizationOverlap := by
      rw [curveIntoAmbientChart_comp_fst 0]; exact hx
    obtain ⟨y, hy, hyx⟩ := hx'
    have hy_eq : y = curveIntoAmbientChart 0 x := normalizationMap.isOpenEmbedding.injective hyx
    change curveIntoAmbientChart 0 x ∈ normalizationOverlap
    rw [← hy_eq]; exact hy
  have hchart_inj : Function.Injective
      ((genericCurveChart 0).appLE
        (iC ⁻¹ᵁ (normalizationMap ''ᵁ normalizationOverlap))
        ((genericCurveChart 0) ⁻¹ᵁ (iC ⁻¹ᵁ (normalizationMap ''ᵁ normalizationOverlap)))
        le_rfl).hom := by
    have himg : genericCurveChart 0 ''ᵁ
        (genericCurveChart 0 ⁻¹ᵁ (iC ⁻¹ᵁ (normalizationMap ''ᵁ normalizationOverlap))) =
        iC ⁻¹ᵁ (normalizationMap ''ᵁ normalizationOverlap) := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
      exact inf_eq_right.mpr (by rw [normalizationOverlap_image_eq, overlap_preimage]; exact inf_le_left)
    exact (KunnethPullbackAux.bijective_appLE_of_eq (genericCurveChart 0) himg le_rfl).1
  apply hchart_inj
  have hL : ((genericCurveChart 0).appLE _ _ le_rfl).hom
      ((iC.appLE (normalizationMap ''ᵁ normalizationOverlap) _ le_rfl).hom
        (overlapSections (overlapPolynomialMap p))) =
      ((Spec (CommRingCat.of (curveAffineRing 0))).presheaf.map
        (homOfLE (le_top : (genericCurveChart 0) ⁻¹ᵁ _ ≤ ⊤)).op).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing 0))).inv.hom (curveAffineQuotient 0 p)) := by
    change ((iC.appLE (normalizationMap ''ᵁ normalizationOverlap) _ le_rfl) ≫
        (genericCurveChart 0).appLE _ _ le_rfl).hom
        (((normalizationMap.appIso normalizationOverlap).inv).hom
          (overlapChartSections (overlapPolynomialMap p))) = _
    rw [overlapChartSections_polynomial, Scheme.Hom.appLE_comp_appLE,
      KunnethPullbackAux.appLE_eq_of_eq (curveIntoAmbientChart_comp_fst 0).symm _ _ _,
      ← Scheme.Hom.appLE_comp_appLE (curveIntoAmbientChart 0) normalizationMap
        (normalizationMap ''ᵁ normalizationOverlap) normalizationOverlap _
        (normalizationMap.preimage_image_eq normalizationOverlap).ge hle_chart]
    change ((curveIntoAmbientChart 0).appLE normalizationOverlap _ hle_chart).hom
      ((((normalizationMap.appIso normalizationOverlap).inv ≫
        normalizationMap.appLE (normalizationMap ''ᵁ normalizationOverlap) normalizationOverlap _)).hom
        (overlapPolynomialSections p)) = _
    rw [normalizationMap_appIso_inv_appLE]
    change (((ambientProjectionChart 0).presheaf.map (homOfLE (le_top : normalizationOverlap ≤ ⊤)).op ≫
        (curveIntoAmbientChart 0).appLE normalizationOverlap _ hle_chart)).hom
        (ambientPolynomialMap 0 p) = _
    rw [Scheme.Hom.map_appLE]
    have htop_res : (curveIntoAmbientChart 0).appLE ⊤
        (genericCurveChart 0 ⁻¹ᵁ iC ⁻¹ᵁ normalizationMap ''ᵁ normalizationOverlap)
        (le_preimage_top _ _) =
        (curveIntoAmbientChart 0).appTop ≫
          (Spec (CommRingCat.of (curveAffineRing 0))).presheaf.map
            (homOfLE (le_top : genericCurveChart 0 ⁻¹ᵁ iC ⁻¹ᵁ normalizationMap ''ᵁ normalizationOverlap ≤ ⊤)).op := by
      rw [appTop_eq_appLE, Scheme.Hom.appLE_map]
    rw [htop_res]
    change ((Spec (CommRingCat.of (curveAffineRing 0))).presheaf.map (homOfLE le_top).op).hom
      (((curveIntoAmbientChart 0).appTop).hom (ambientPolynomialMap 0 p)) = _
    congr 1
    rw [← hcomp_eval]
    change _ = (((curveIntoAmbientChart 0).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing 0))).hom) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing 0))).inv).hom (ambientPolynomialMap 0 p)
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hR : ((genericCurveChart 0).appLE _ _ le_rfl).hom
      ((genericCurveScheme.presheaf.map (homOfLE
        (show iC ⁻¹ᵁ (normalizationMap ''ᵁ normalizationOverlap) ≤ curveOpen0 from by
          rw [normalizationOverlap_image_eq, overlap_preimage]; exact inf_le_left)).op).hom
        (secToΓ curveToK curveOpen0 (curveChartSecEquiv 0 (curveAffineQuotient 0 p)))) =
      ((Spec (CommRingCat.of (curveAffineRing 0))).presheaf.map
        (homOfLE (le_top : (genericCurveChart 0) ⁻¹ᵁ _ ≤ ⊤)).op).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing 0))).inv.hom (curveAffineQuotient 0 p)) := by
    change (genericCurveScheme.presheaf.map _ ≫ (genericCurveChart 0).appLE _ _ le_rfl).hom
      (secToΓ curveToK curveOpen0 (curveChartSecEquiv 0 (curveAffineQuotient 0 p))) = _
    rw [Scheme.Hom.map_appLE]
    have hfac : (genericCurveChart 0).appLE curveOpen0
          (genericCurveChart 0 ⁻¹ᵁ iC ⁻¹ᵁ normalizationMap ''ᵁ normalizationOverlap)
          ((genericCurveChart 0).preimage_mono
            (show iC ⁻¹ᵁ (normalizationMap ''ᵁ normalizationOverlap) ≤ curveOpen0 from by
              rw [normalizationOverlap_image_eq, overlap_preimage]; exact inf_le_left)) =
        (genericCurveChart 0).appLE curveOpen0 ⊤ (by
          change (⊤ : (Spec (CommRingCat.of (curveAffineRing 0))).Opens) ≤
            genericCurveChart 0 ⁻¹ᵁ (genericCurveChart 0).opensRange
          exact fun x _ ↦ ⟨x, rfl⟩) ≫
          (Spec (CommRingCat.of (curveAffineRing 0))).presheaf.map (homOfLE le_top).op := by
      rw [Scheme.Hom.appLE_map]
    rw [hfac]
    change ((Spec (CommRingCat.of (curveAffineRing 0))).presheaf.map (homOfLE le_top).op).hom
      (((genericCurveChart 0).appLE curveOpen0 ⊤ _).hom
        (secToΓ curveToK curveOpen0 (curveChartSecEquiv 0 (curveAffineQuotient 0 p)))) = _
    congr 1
    change (((Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing 0))).inv ≫
      ((IsOpenImmersion.ΓIsoTop (genericCurveChart 0)).hom ≫
      genericCurveScheme.presheaf.map (eqToHom (rfl : curveOpen0 = (genericCurveChart 0).opensRange)).op)) ≫
      (genericCurveChart 0).appLE curveOpen0 ⊤ (fun x _ ↦ ⟨x, rfl⟩)).hom
        (curveAffineQuotient 0 p) = _
    have hmor : ((Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing 0))).inv ≫
        ((IsOpenImmersion.ΓIsoTop (genericCurveChart 0)).hom ≫
          genericCurveScheme.presheaf.map (eqToHom (rfl : curveOpen0 = (genericCurveChart 0).opensRange)).op)) ≫
        (genericCurveChart 0).appLE curveOpen0 ⊤ (fun x _ ↦ ⟨x, rfl⟩) =
        (Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing 0))).inv :=
      (Category.assoc _ _ _).trans
        ((congrArg ((Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing 0))).inv ≫ ·)
          (appLE_comp_ΓIsoTop (genericCurveChart 0) rfl (fun x _ ↦ ⟨x, rfl⟩))).trans
          (Category.comp_id _))
    exact congrArg (fun φ : CommRingCat.of (curveAffineRing 0) ⟶ Γ(curveAffineScheme 0, ⊤) ↦
      φ.hom (curveAffineQuotient 0 p)) hmor
  exact hL.trans hR.symm

private def overlapSourceCastEquiv :
    Sec curveToK (curveOpen0 ⊓ curveOpen1) ≃ₐ[GenericField]
      Sec (iC ≫ normalBase) (iC ⁻¹ᵁ X₀₁) :=
  (show curveToK = iC ≫ normalBase from iC_comp_sAmbientXL.symm) ▸
    (show curveOpen0 ⊓ curveOpen1 = iC ⁻¹ᵁ X₀₁ from overlap_preimage.symm) ▸
      (AlgEquiv.refl : Sec curveToK (curveOpen0 ⊓ curveOpen1) ≃ₐ[GenericField]
        Sec curveToK (curveOpen0 ⊓ curveOpen1))

private theorem chartQuotientToCurve_comp_restriction_alg (a : SmoothIncidenceChart) :
    (chartQuotientToCurve a).comp (chartCurveRestriction a) =
      (secRes (iC ≫ normalBase)
        (iC.preimage_mono (W_le_overlap (chartDenominator a)))).comp
        overlapSourceCastEquiv.toAlgHom := by
  apply AlgHom.toRingHom_injective
  let eRing := @AlgEquiv.toRingEquiv GenericField curveOverlapRing
      (Sec curveToK (curveOpen0 ⊓ curveOpen1)) _ _ _ curveOverlapAlgK _ curveOverlapSecEquiv
  apply RingHom.ext; intro sec
  obtain ⟨u, rfl⟩ := eRing.surjective sec
  let L : curveOverlapRing →+* Sec (iC ≫ normalBase) (iC ⁻¹ᵁ W (chartDenominator a)) :=
    ((chartQuotientToCurve a).comp (chartCurveRestriction a)).toRingHom.comp eRing.toRingHom
  let R' : curveOverlapRing →+* Sec (iC ≫ normalBase) (iC ⁻¹ᵁ W (chartDenominator a)) :=
    ((secRes (iC ≫ normalBase) (iC.preimage_mono (W_le_overlap (chartDenominator a)))).comp
      overlapSourceCastEquiv.toAlgHom).toRingHom.comp eRing.toRingHom
  suffices h : L = R' from RingHom.congr_fun h u
  apply IsLocalization.ringHom_ext (Submonoid.powers curveAffineCoordinate0)
  apply Ideal.Quotient.ringHom_ext; apply RingHom.ext; intro p
  change chartQuotientToCurve a (chartCurveRestriction a (eRing (curveOverlapMap0 (curveAffineQuotient 0 p)))) =
    secRes (iC ≫ normalBase) (iC.preimage_mono (W_le_overlap (chartDenominator a)))
      (overlapSourceCastEquiv (eRing (curveOverlapMap0 (curveAffineQuotient 0 p))))
  have h1 : chartCurveRestriction a (eRing (curveOverlapMap0 (curveAffineQuotient 0 p))) =
      Ideal.Quotient.mk (Ideal.span (Set.range (chartNormals a)))
        (algebraMap S (SmoothIncidenceRing a) (overlapPolynomialMap p)) := by
    change chartCurveOverlapMap a (eRing.symm (eRing (curveOverlapMap0 (curveAffineQuotient 0 p)))) = _
    rw [RingEquiv.symm_apply_apply]
    exact IsLocalization.Away.lift_eq (S := curveOverlapRing) curveAffineCoordinate0
      (chartCurveAffineMap_parameter_isUnit a) (curveAffineQuotient 0 p)
  have hLHS : chartQuotientToCurve a
      (chartCurveRestriction a (eRing (curveOverlapMap0 (curveAffineQuotient 0 p)))) =
      secPullback (f := iC) rfl (le_refl (iC ⁻¹ᵁ W (chartDenominator a)))
        (overlapOn (W_le_overlap (chartDenominator a)) (overlapPolynomialMap p)) := by
    rw [h1, chartQuotientToCurve_mk]
    change secPullback (f := iC) rfl _ (chartToSections a le_rfl (algebraMap S _ (overlapPolynomialMap p))) = _
    rw [chartToSections_algebraMap]
  rw [hLHS]
  change _ = secRes (iC ≫ normalBase) (iC.preimage_mono (W_le_overlap (chartDenominator a)))
    (overlapSourceCastEquiv (curveOverlapSecEquiv (curveOverlapMap0 (curveAffineQuotient 0 p))))
  rw [(curveOverlapSecEquiv_res0 (curveAffineQuotient 0 p)).symm]
  have hRHS_eq : secToΓ (iC ≫ normalBase) (iC ⁻¹ᵁ W (chartDenominator a))
        (secRes (iC ≫ normalBase) (iC.preimage_mono (W_le_overlap (chartDenominator a)))
          (overlapSourceCastEquiv (secRes curveToK (inf_le_left : curveOpen0 ⊓ curveOpen1 ≤ curveOpen0)
            (curveChartSecEquiv 0 (curveAffineQuotient 0 p))))) =
      (genericCurveScheme.presheaf.map (homOfLE
        (show iC ⁻¹ᵁ W (chartDenominator a) ≤ curveOpen0 from
          (iC.preimage_mono (W_le_overlap (chartDenominator a))).trans
            (overlap_preimage.le.trans inf_le_left))).op).hom
        (secToΓ curveToK curveOpen0 (curveChartSecEquiv 0 (curveAffineQuotient 0 p))) := by
    unfold overlapSourceCastEquiv
    rw [secToΓ_res, secToΓ_cast_equiv (iC ≫ normalBase) iC_comp_sAmbientXL.symm (iC ⁻¹ᵁ X₀₁) overlap_preimage.symm]
    change (((genericCurveScheme.presheaf.map (homOfLE inf_le_left).op ≫
        genericCurveScheme.presheaf.map (eqToHom overlap_preimage).op) ≫
        genericCurveScheme.presheaf.map _)).hom _ = _
    rw [← Functor.map_comp, ← Functor.map_comp]; rfl
  apply (secToΓ (iC ≫ normalBase) (iC ⁻¹ᵁ W (chartDenominator a))).injective
  rw [hRHS_eq]
  have hsub : W (chartDenominator a) ≤ normalizationMap ''ᵁ normalizationOverlap :=
    (W_le_overlap (chartDenominator a)).trans normalizationOverlap_image_eq.ge
  rw [secToΓ_pullback]
  have hon_eq : secToΓ sAmbientXL (W (chartDenominator a))
      (overlapOn (W_le_overlap (chartDenominator a)) (overlapPolynomialMap p)) =
      (ambientXL.presheaf.map (homOfLE hsub).op).hom (overlapSections (overlapPolynomialMap p)) :=
    secToΓ_res sAmbientXL hsub (overlapSections (overlapPolynomialMap p))
  rw [hon_eq]
  have hcomm_res : (ambientXL.presheaf.map (homOfLE hsub).op ≫
      iC.appLE (W (chartDenominator a)) (iC ⁻¹ᵁ W (chartDenominator a)) le_rfl) =
      iC.appLE (normalizationMap ''ᵁ normalizationOverlap)
        (iC ⁻¹ᵁ (normalizationMap ''ᵁ normalizationOverlap)) le_rfl ≫
      genericCurveScheme.presheaf.map (homOfLE (iC.preimage_mono hsub)).op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  change (ambientXL.presheaf.map (homOfLE hsub).op ≫
      iC.appLE (W (chartDenominator a)) (iC ⁻¹ᵁ W (chartDenominator a)) le_rfl).hom
      (overlapSections (overlapPolynomialMap p)) = _
  rw [hcomm_res]
  change (genericCurveScheme.presheaf.map (homOfLE (iC.preimage_mono hsub)).op).hom
      ((iC.appLE (normalizationMap ''ᵁ normalizationOverlap) _ le_rfl).hom
        (overlapSections (overlapPolynomialMap p))) = _
  rw [chartQuotientToCurve_hcurv_eq p]
  change (genericCurveScheme.presheaf.map _ ≫ genericCurveScheme.presheaf.map _).hom _ = _
  rw [← Functor.map_comp]; rfl

end ChartGeometry

section ChartTransport

attribute [local implicit_reducible] normalBase
attribute [local irreducible] Sec.algebra deRhamMap

private theorem overlapSourceTransport_eq_cast (θ : OverlapSource) :
    overlapSourceTransport θ = deRhamMap overlapSourceCastEquiv.toAlgHom 3 θ := by
  have h1 : HEq (overlapSourceTransport θ) θ := by
    refine inspect_mB_mA overlapSourceTransport ?_ ?_ ?_ ?_ θ
    · unfold overlapSourceTransport
      exact (mpr_heq _ _).trans (mpr_heq _ _)
    · exact deRhamSec_commRing_eq rfl (heq_of_eq iC_comp_sAmbientXL) overlap_preimage
    · congr 1
      · exact sec_heq_of_eq rfl (heq_of_eq iC_comp_sAmbientXL) overlap_preimage
      · exact sec_commRing_heq rfl (heq_of_eq iC_comp_sAmbientXL) overlap_preimage
      · exact sec_algebra_heq rfl (heq_of_eq iC_comp_sAmbientXL) overlap_preimage
    · congr 1
      · exact sec_heq_of_eq rfl (heq_of_eq iC_comp_sAmbientXL) overlap_preimage
      · exact sec_commRing_heq rfl (heq_of_eq iC_comp_sAmbientXL) overlap_preimage
      · exact sec_algebra_heq rfl (heq_of_eq iC_comp_sAmbientXL) overlap_preimage
  exact eq_of_heq (h1.trans (deRhamMap_cast_heq (iC ≫ normalBase) iC_comp_sAmbientXL
    (iC ⁻¹ᵁ X₀₁) overlap_preimage θ).symm)

private theorem overlapSourceRestrict_eq_deRhamMap {T : ambientXL.Opens} (hT : T ≤ X₀₁)
    (θ : OverlapSource) :
    overlapSourceRestrict hT θ =
      deRhamMap ((secRes (iC ≫ normalBase) (iC.preimage_mono hT)).comp
        overlapSourceCastEquiv.toAlgHom) 3 θ := by
  unfold overlapSourceRestrict
  rw [linearMap_comp_apply_any]
  have hst : ∀ {sK : Semiring GenericField}
      {mA : AddCommMonoid OverlapSource} {MA : @Module GenericField OverlapSource sK mA}
      {mB : AddCommMonoid (deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ X₀₁) 3)}
      {MB : @Module GenericField (deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ X₀₁) 3) sK mB}
      (g : @LinearMap GenericField GenericField sK sK (@RingHom.id GenericField sK.toNonAssocSemiring)
        OverlapSource (deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ X₀₁) 3) mA mB MA MB)
      (s : {F : @LinearMap GenericField GenericField sK sK (@RingHom.id GenericField sK.toNonAssocSemiring)
        OverlapSource (deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ X₀₁) 3) mA mB MA MB // F = g}),
      s.val θ = g θ := fun _ s ↦ congrFun (congrArg DFunLike.coe s.property) θ
  rw [hst overlapSourceTransport _, overlapSourceTransport_eq_cast θ]
  exact (deRhamMap_comp_apply (secRes (iC ≫ normalBase) (iC.preimage_mono hT))
    overlapSourceCastEquiv.toAlgHom 3 θ).symm

private theorem chartQuotientToCurve_comp_restriction (a : SmoothIncidenceChart)
    (θ : OverlapSource) :
    deRhamMap (chartQuotientToCurve a) 3 (deRhamMap (chartCurveRestriction a) 3 θ) =
      overlapSourceRestrict (W_le_overlap (chartDenominator a)) θ :=
  (deRhamMap_comp_apply (chartQuotientToCurve a) (chartCurveRestriction a) 3 θ).symm.trans
    ((congrArg (fun φ ↦ deRhamMap φ 3 θ) (chartQuotientToCurve_comp_restriction_alg a)).trans
      (overlapSourceRestrict_eq_deRhamMap (W_le_overlap (chartDenominator a)) θ).symm)

end ChartTransport

section ChartNormalAndRestriction

open QcrGysinBTDivisorNormClose.PrincipalGeometry

attribute [local implicit_reducible] normalBase
attribute [local irreducible] Sec.algebra deRhamMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] chartNormals chartDenominator chartMatrix
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing
attribute [local instance 2000] formsGroup formsModule formsKModule
  cohomGroup cohomMonoid cohomModule

private theorem exists_unit_mul_of_span_eq_of_isSmoothPrincipal
    {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {s t : A} (hspan : Ideal.span ({s} : Set A) = Ideal.span ({t} : Set A))
    (ht : IsSmoothPrincipal K t) :
    ∃ u : Aˣ, s = (u : A) * t := by
  obtain ⟨u₁, hu₁⟩ := Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span (Set.mem_singleton s))
  obtain ⟨u₂, hu₂⟩ := Ideal.mem_span_singleton.mp (hspan.symm ▸ Ideal.subset_span (Set.mem_singleton t))
  have hmul : t * (u₁ * u₂) = t * 1 := by
    calc t * (u₁ * u₂) = (t * u₁) * u₂ := (mul_assoc _ _ _).symm
      _ = s * u₂ := congrArg (· * u₂) hu₁.symm
      _ = t := hu₂.symm
      _ = t * 1 := (mul_one t).symm
  have h1 : u₁ * u₂ = 1 := by
    rcases ht.isUnit_or_basis with hu | ⟨hreg, _, _, _⟩
    · exact hu.mul_left_cancel hmul
    · exact hreg hmul
  exact ⟨Units.mkOfMulEqOne u₁ u₂ h1, hu₁.trans (mul_comm t u₁)⟩

private theorem smoothDivisorData_ker_mapZ {K : Type} [Field K] [CharZero K]
    {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
    {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {j : U ⟶ M} {i : Z ⟶ M} [IsClosedImmersion i]
    {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
    (D : SmoothDivisorData (K := K) hj hi)
    (hopenZ : ∀ k, D.openZ k = i ⁻¹ᵁ D.covM.open_ k)
    {q : ℕ} (α : Fin (q + 1) → Fin D.covM.m) :
    RingHom.ker (D.mapZ α).toRingHom =
      (i.ker.ideal ⟨D.covM.inter α, D.covM.inter_isAffine α⟩).comap
        (secToΓ sM (D.covM.inter α)).toRingHom := by
  ext x
  change D.mapZ α x = 0 ↔ secToΓ sM (D.covM.inter α) x ∈ i.ker.ideal ⟨D.covM.inter α, D.covM.inter_isAffine α⟩
  rw [Scheme.Hom.ker_apply]
  have hiff : D.mapZ α x = 0 ↔ secToΓ sZ (D.covZ.inter α) (D.mapZ α x) = 0 :=
    ⟨fun h ↦ by rw [h, map_zero], fun h ↦ (secToΓ sZ (D.covZ.inter α)).injective (h.trans (map_zero _).symm)⟩
  rw [hiff]
  dsimp only [SmoothDivisorData.mapZ]
  rw [secToΓ_pullback]
  have heq_open : D.covZ.inter α = i ⁻¹ᵁ D.covM.inter α := by
    apply TopologicalSpace.Opens.ext; ext z
    exact ((mem_opensInter D.covZ.open_ α z).trans
      (forall_congr' fun k ↦ by change z ∈ D.openZ (α k) ↔ _; rw [hopenZ (α k)]; rfl)).trans
      (mem_opensInter D.covM.open_ α (i z)).symm
  have hbij : Function.Bijective (Z.presheaf.map (eqToHom heq_open).op).hom :=
    ConcreteCategory.bijective_of_isIso _
  have hfac : i.appLE (D.covM.inter α) (D.covZ.inter α) (D.interZ_le α) =
      i.app (D.covM.inter α) ≫ Z.presheaf.map (eqToHom heq_open).op := by
    rw [← Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_map]
  rw [hfac]
  change (Z.presheaf.map (eqToHom heq_open).op).hom
    ((i.app (D.covM.inter α)).hom (secToΓ sM (D.covM.inter α) x)) = 0 ↔ _
  exact ⟨fun h ↦ hbij.1 (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩

private theorem ideal_map_comap_of_ringEquiv {R₁ R₂ R₃ R₄ : Type}
    [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing R₄]
    (e₁ : R₁ ≃+* R₂) (e₂ : R₃ ≃+* R₄) (φ : R₁ →+* R₃) (ψ : R₂ →+* R₄)
    (hsq : e₂.toRingHom.comp φ = ψ.comp e₁.toRingHom) (I : Ideal R₂) :
    (I.comap e₁.toRingHom).map φ = (I.map ψ).comap e₂.toRingHom := by
  apply Ideal.comap_injective_of_surjective e₂.symm.toRingHom e₂.symm.surjective
  have hid : e₂.toRingHom.comp e₂.symm.toRingHom = RingHom.id _ :=
    RingHom.ext fun x ↦ e₂.apply_symm_apply x
  have hcomap_symm : ∀ (J : Ideal R₃), J.comap e₂.symm.toRingHom = J.map e₂.toRingHom := by
    intro J; ext x
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e₂.toRingHom e₂.surjective]
    exact ⟨fun h ↦ ⟨e₂.symm x, h, e₂.apply_symm_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by
        change e₂.symm x ∈ J
        rw [← hyx]; change e₂.symm (e₂ y) ∈ J; rw [e₂.symm_apply_apply]; exact hy⟩
  rw [Ideal.comap_comap, hid, Ideal.comap_id, hcomap_symm, Ideal.map_map, hsq,
    ← Ideal.map_map, Ideal.map_comap_of_surjective e₁.toRingHom e₁.surjective I]

private theorem openImmersion_ker_map_ideal {M₁ M₂ Z₁ Z₂ : Scheme}
    (i₁ : Z₁ ⟶ M₁) (i₂ : Z₂ ⟶ M₂) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (fM : M₂ ⟶ M₁) (fZ : Z₂ ⟶ Z₁) [IsOpenImmersion fM] [IsOpenImmersion fZ]
    (hsq : fZ ≫ i₁ = i₂ ≫ fM)
    {V : M₁.Opens} {O : M₂.Opens} (hV : IsAffineOpen V) (hO : IsAffineOpen O)
    (hOV : O ≤ fM ⁻¹ᵁ V) (hZ_img : fZ ''ᵁ (i₂ ⁻¹ᵁ O) = i₁ ⁻¹ᵁ (fM ''ᵁ O)) :
    (i₁.ker.ideal ⟨V, hV⟩).map (fM.appLE V O hOV).hom = i₂.ker.ideal ⟨O, hO⟩ := by
  have himg_le : fM ''ᵁ O ≤ V := (fM.image_mono hOV).trans (Scheme.Hom.image_preimage_le _ _)
  have himg_aff : IsAffineOpen (fM ''ᵁ O) := hO.image_of_isOpenImmersion fM
  have hfacM : fM.appLE V O hOV =
      M₁.presheaf.map (homOfLE himg_le).op ≫ fM.appLE (fM ''ᵁ O) O (fM.preimage_image_eq O).ge := by
    rw [Scheme.Hom.map_appLE]
  have hmap_ker : (i₁.ker.ideal ⟨V, hV⟩).map (M₁.presheaf.map (homOfLE himg_le).op).hom =
      i₁.ker.ideal ⟨fM ''ᵁ O, himg_aff⟩ :=
    i₁.ker.map_ideal (U := ⟨fM ''ᵁ O, himg_aff⟩) (V := ⟨V, hV⟩) himg_le
  rw [hfacM, CommRingCat.hom_comp, ← Ideal.map_map, hmap_ker]
  have hbijM : Function.Bijective (fM.appLE (fM ''ᵁ O) O (fM.preimage_image_eq O).ge).hom :=
    KunnethPullbackAux.bijective_appLE_of_eq fM rfl _
  have hbijZ : Function.Bijective (fZ.appLE (i₁ ⁻¹ᵁ (fM ''ᵁ O)) (i₂ ⁻¹ᵁ O)
      (by rw [← hZ_img]; exact (fZ.preimage_image_eq _).ge)).hom :=
    KunnethPullbackAux.bijective_appLE_of_eq fZ hZ_img _
  have hcomm_i : i₁.app (fM ''ᵁ O) ≫
        fZ.appLE (i₁ ⁻¹ᵁ (fM ''ᵁ O)) (i₂ ⁻¹ᵁ O)
          (by rw [← hZ_img]; exact (fZ.preimage_image_eq _).ge) =
      fM.appLE (fM ''ᵁ O) O (fM.preimage_image_eq O).ge ≫ i₂.app O := by
    rw [← Scheme.Hom.appLE_eq_app, ← Scheme.Hom.appLE_eq_app,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact KunnethPullbackAux.appLE_eq_of_eq hsq (fM ''ᵁ O) (i₂ ⁻¹ᵁ O) _
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro s hs
    rw [Scheme.Hom.ker_apply] at hs
    change (fM.appLE (fM ''ᵁ O) O _).hom s ∈ i₂.ker.ideal ⟨O, hO⟩
    rw [Scheme.Hom.ker_apply]
    have h := congrArg (fun φ ↦ φ.hom s) hcomm_i
    change (fZ.appLE _ _ _).hom ((i₁.app (fM ''ᵁ O)).hom s) =
      (i₂.app O).hom ((fM.appLE (fM ''ᵁ O) O _).hom s) at h
    change (i₂.app O).hom ((fM.appLE (fM ''ᵁ O) O _).hom s) = 0
    rw [← h, hs, map_zero]
  · intro t ht
    obtain ⟨s, rfl⟩ := hbijM.2 t
    apply Ideal.mem_map_of_mem
    rw [Scheme.Hom.ker_apply] at ht ⊢
    have h := congrArg (fun φ ↦ φ.hom s) hcomm_i
    change (fZ.appLE _ _ _).hom ((i₁.app (fM ''ᵁ O)).hom s) =
      (i₂.app O).hom ((fM.appLE (fM ''ᵁ O) O _).hom s) at h
    exact hbijZ.1 (h.trans (ht.trans (map_zero _).symm))

private def pureDoubleCechPullback {K : Type} [Field K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ sY = sX)
    {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p : ℕ) :
    KBicomplexHom (pureDoubleCech sY (fun i ↦ f ''ᵁ V i) (fun j ↦ f ''ᵁ D j) p)
      (pureDoubleCech sX V D p) where
  map a b :=
    { toFun := fun z α β ↦
        let hle : opensInter V α ⊓ opensInter D β ≤
            f ⁻¹ᵁ (opensInter (fun i ↦ f ''ᵁ V i) α ⊓ opensInter (fun j ↦ f ''ᵁ D j) β) :=
          fun x hx ↦ ⟨(image_inter_eq f V α) ▸ ⟨x, hx.1, rfl⟩,
            (image_inter_eq f D β) ▸ ⟨x, hx.2, rfl⟩⟩
        deRhamMap (secPullback hf hle) p (z α β)
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun c _ ↦ funext fun _ ↦ funext fun _ ↦ map_smul _ c _ }
  commH a b z := by
    funext α β
    exact map_altSum (deRhamMap (secPullback hf _) p) _ _ fun i ↦
      (deRhamSecRes_secPullback hf _ _ _ _ p _).symm
  commV a b z := by
    funext α β
    exact map_altSum (deRhamMap (secPullback hf _) p) _ _ fun j ↦
      (deRhamSecRes_secPullback hf _ _ _ _ p _).symm

private theorem coefficientCoverEquiv_image {K : Type} [Field K] {X Y : Scheme}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ sY = sX)
    {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ j, IsAffineOpen (D j))
    (hcov : ⨆ i, V i = ⨆ j, D j) (p : ℕ) (n : ℤ)
    (x : (cechCohomComplex sY (fun i ↦ f ''ᵁ V i) p).H n) :
    (coefficientColumnPullback hf (fun j ↦ f ''ᵁ D j) D id
        (fun j ↦ (f.preimage_image_eq (D j)).ge) p).mapH n
      (coefficientCoverEquiv sY (fun i ↦ f ''ᵁ V i) (fun j ↦ f ''ᵁ D j)
        (fun i ↦ (hV i).image_of_isOpenImmersion f) (fun j ↦ (hD j).image_of_isOpenImmersion f)
        (by rw [← Scheme.Hom.image_iSup, ← Scheme.Hom.image_iSup, hcov]) p n x) =
      coefficientCoverEquiv sX V D hV hD hcov p n
        ((coefficientColumnPullback hf (fun i ↦ f ''ᵁ V i) V id
          (fun i ↦ (f.preimage_image_eq (V i)).ge) p).mapH n x) := by
  let P_V := coefficientColumnPullback hf (fun i ↦ f ''ᵁ V i) V id
    (fun i ↦ (f.preimage_image_eq (V i)).ge) p
  let P_D := coefficientColumnPullback hf (fun j ↦ f ''ᵁ D j) D id
    (fun j ↦ (f.preimage_image_eq (D j)).ge) p
  let P_dbl := pureDoubleCechPullback f hf V D p
  have hcol : P_dbl.totMap.comp (pureDoubleCechColMap sY (fun i ↦ f ''ᵁ V i) (fun j ↦ f ''ᵁ D j) p) =
      (pureDoubleCechColMap sX V D p).comp P_V := by
    apply KChainMap.ext; intro q
    cases q with
    | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
    | ofNat q =>
      apply LinearMap.ext; intro z; funext a b h
      cases b with
      | zero =>
        have ha : q = a := by have := h.down; omega
        subst ha; funext α β
        exact (deRhamSecRes_secPullback hf _ _ _ _ p _).symm
      | succ b =>
        funext α β
        change deRhamMap (secPullback hf _) p 0 = 0
        exact map_zero _
  have hrow : P_dbl.totMap.comp (pureDoubleCechRowMap sY (fun i ↦ f ''ᵁ V i) (fun j ↦ f ''ᵁ D j) p) =
      (pureDoubleCechRowMap sX V D p).comp P_D := by
    apply KChainMap.ext; intro q
    cases q with
    | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
    | ofNat q =>
      apply LinearMap.ext; intro z; funext a b h
      cases a with
      | zero =>
        have hb : q = b := by have := h.down; omega
        subst hb; funext α β
        change deRhamMap (secPullback hf _) p ((-1 : ℤ) ^ (0 * q) • deRhamSecRes sY _ p (z β)) =
          (-1 : ℤ) ^ (0 * q) • deRhamSecRes sX _ p (deRhamMap (secPullback hf _) p (z β))
        rw [map_zsmul]
        exact congrArg ((-1 : ℤ) ^ (0 * q) • ·) (deRhamSecRes_secPullback hf _ _ _ _ p _).symm
      | succ a =>
        funext α β
        change deRhamMap (secPullback hf _) p ((-1 : ℤ) ^ ((a + 1) * b) • 0) =
          (-1 : ℤ) ^ ((a + 1) * b) • 0
        simp only [smul_zero, map_zero]
  apply (commonCoverRow_isQuasiIso sX V D hV hD hcov p n).injective
  rw [coefficientCoverEquiv_common]
  have hc := congrArg (fun F ↦ F.mapH n) hcol
  have hr := congrArg (fun F ↦ F.mapH n) hrow
  simp only [KChainMap.mapH_comp] at hc hr
  exact ((LinearMap.congr_fun hr _).symm.trans
    (congrArg (P_dbl.totMap.mapH n) (coefficientCoverEquiv_common sY _ _ _ _ _ p n x))).trans
    (LinearMap.congr_fun hc x)

private theorem coherentOpenRestriction_comp_refinement {K : Type} [Field K] {X : Scheme}
    [X.IsSeparated] (s : X ⟶ Spec (CommRingCat.of K)) {m m' k : ℕ}
    (V : Fin m → X.Opens) (V' : Fin m' → X.Opens) (D : Fin k → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hV' : ∀ i, IsAffineOpen (V' i)) (hD : ∀ j, IsAffineOpen (D j))
    (ρ : Fin m' → Fin m) (hρ : ∀ i, V' i ≤ V (ρ i))
    (hVV' : ⨆ i, V' i = ⨆ i, V i) (hle : (⨆ j, D j) ≤ ⨆ i, V i)
    (p : ℕ) (n : ℤ) (x : (cechCohomComplex s V p).H n) :
    coherentOpenRestriction s V' D hV' hD (hle.trans hVV'.ge) p n
        ((familyCechRestrictionMap s V V' ρ hρ p).mapH n x) =
      coherentOpenRestriction s V D hV hD hle p n x := by
  unfold coherentOpenRestriction
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  let RV : Fin (m * k) → X.Opens := fun i ↦ V (finProdFinEquiv.symm i).1 ⊓ D (finProdFinEquiv.symm i).2
  let RV' : Fin (m' * k) → X.Opens := fun i ↦ V' (finProdFinEquiv.symm i).1 ⊓ D (finProdFinEquiv.symm i).2
  let σ : Fin (m' * k) → Fin (m * k) :=
    fun i ↦ finProdFinEquiv (ρ (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2)
  have hσ : ∀ i, RV' i ≤ RV (σ i) := fun i ↦ by
    change V' (finProdFinEquiv.symm i).1 ⊓ D (finProdFinEquiv.symm i).2 ≤
      V (finProdFinEquiv.symm (σ i)).1 ⊓ D (finProdFinEquiv.symm (σ i)).2
    simp only [σ, Equiv.symm_apply_apply]
    exact inf_le_inf_right _ (hρ _)
  have hcomp : (familyCechRestrictionMap s V' RV' (fun i ↦ (finProdFinEquiv.symm i).1)
        (fun _ ↦ inf_le_left) p).comp (familyCechRestrictionMap s V V' ρ hρ p) =
      (familyCechRestrictionMap s RV RV' σ hσ p).comp
        (familyCechRestrictionMap s V RV (fun i ↦ (finProdFinEquiv.symm i).1)
          (fun _ ↦ inf_le_left) p) := by
    apply KChainMap.ext; intro q
    cases q with
    | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
    | ofNat q =>
      apply LinearMap.ext; intro z; funext α
      change deRhamSecRes s _ p (deRhamSecRes s _ p (z _)) =
        deRhamSecRes s _ p (deRhamSecRes s _ p (z _))
      have hind : (fun i ↦ (finProdFinEquiv.symm i).1) ∘ (σ ∘ α) =
          ρ ∘ ((fun i ↦ (finProdFinEquiv.symm i).1) ∘ α) := by
        funext j; simp only [Function.comp_apply, σ, Equiv.symm_apply_apply]
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
      have hgen : ∀ (β₁ β₂ : Fin (q + 1) → Fin m) (hβ : β₁ = β₂)
          (h₁ : opensInter RV' α ≤ opensInter V β₁) (h₂ : opensInter RV' α ≤ opensInter V β₂),
          deRhamSecRes s h₁ p (z β₁) = deRhamSecRes s h₂ p (z β₂) := by
        intro β₁ β₂ hβ; subst hβ; intro _ _; rfl
      exact hgen _ _ hind.symm _ _
  have hcompH := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH n) hcomp) x
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hcompH
  have hU_RV : ⨆ i, RV i = ⨆ j, D j := iSup_finProd_inf V D hle
  have hU_RV' : ⨆ i, RV' i = ⨆ j, D j := iSup_finProd_inf V' D (hle.trans hVV'.ge)
  change coefficientCoverEquiv s RV' D (fun _ ↦ (hV' _).inf (hD _)) hD hU_RV' p n
      ((familyCechRestrictionMap s V' RV' (fun i ↦ (finProdFinEquiv.symm i).1)
        (fun _ ↦ inf_le_left) p).mapH n ((familyCechRestrictionMap s V V' ρ hρ p).mapH n x)) =
    coefficientCoverEquiv s RV D (fun _ ↦ (hV _).inf (hD _)) hD hU_RV p n _
  rw [hcompH]
  have hnat := coefficientCoverEquiv_familyMap s RV D RV' D σ id hσ (fun _ ↦ le_rfl)
    (fun _ ↦ (hV _).inf (hD _)) hD (fun _ ↦ (hV' _).inf (hD _)) hD hU_RV hU_RV' p n
    ((familyCechRestrictionMap s V RV (fun i ↦ (finProdFinEquiv.symm i).1)
      (fun _ ↦ inf_le_left) p).mapH n x)
  rw [hnat, familyCechRestrictionMap_id, KChainMap.mapH_id, LinearMap.id_apply]
  rfl

private theorem principalCechToFraction_pullback_alg {K : Type} [Field K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX)
    (hX : IsAffineOpen (⊤ : X.Opens)) (hY : IsAffineOpen (⊤ : Y.Opens))
    {c : ℕ} (t : Fin (c + 1) → Sec sY ⊤)
    (hleα : opensInter (basicOpenFam sX (secPullback hf (le_preimage_top f ⊤) ∘ t)) (ordRefl (c + 1)) ≤
      f ⁻¹ᵁ opensInter (basicOpenFam sY t) (ordRefl (c + 1))) :
    let φ := secPullback hf (le_preimage_top f ⊤)
    let u := φ ∘ t
    let α := ordRefl (c + 1)
    ((locSubMapK (K := K) u (Finset.subset_univ (ordFinset α))).comp
        (localizationToIntersection sX hX u α).symm.toAlgHom).comp
        (secPullback hf hleα) =
      ((locFullAlgHom φ t).comp
        (locSubMapK (K := K) t (Finset.subset_univ (ordFinset α)))).comp
        (localizationToIntersection sY hY t α).symm.toAlgHom := by
  dsimp only
  let φ := secPullback hf (le_preimage_top f ⊤)
  let u := φ ∘ t
  let α := ordRefl (c + 1)
  apply AlgHom.ext; intro s'
  obtain ⟨w, rfl⟩ := (localizationToIntersection sY hY t α).surjective s'
  change (locSubMapK (K := K) u (Finset.subset_univ (ordFinset α)))
      ((localizationToIntersection sX hX u α).symm
        (secPullback hf hleα (localizationToIntersection sY hY t α w))) =
    (locFullAlgHom φ t) (locSubMapK (K := K) t (Finset.subset_univ (ordFinset α))
      ((localizationToIntersection sY hY t α).symm (localizationToIntersection sY hY t α w)))
  rw [AlgEquiv.symm_apply_apply]
  let A : LocSub (Sec sY ⊤) t (ordFinset α) →+* LocFull (Sec sX ⊤) u :=
    (((locSubMapK (K := K) u (Finset.subset_univ (ordFinset α))).comp
      (localizationToIntersection sX hX u α).symm.toAlgHom).comp
      ((secPullback hf hleα).comp (localizationToIntersection sY hY t α).toAlgHom)).toRingHom
  let B : LocSub (Sec sY ⊤) t (ordFinset α) →+* LocFull (Sec sX ⊤) u :=
    ((locFullAlgHom φ t).comp
      (locSubMapK (K := K) t (Finset.subset_univ (ordFinset α)))).toRingHom
  suffices hAB : A = B from RingHom.congr_fun hAB w
  apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (ordFinset α)))
  apply RingHom.ext; intro a
  change locSubMapK (K := K) u (Finset.subset_univ (ordFinset α))
      ((localizationToIntersection sX hX u α).symm
        (secPullback hf hleα (localizationToIntersection sY hY t α (algebraMap (Sec sY ⊤) _ a)))) =
    locFullAlgHom φ t
      (locSubMapK (K := K) t (Finset.subset_univ (ordFinset α)) (algebraMap (Sec sY ⊤) _ a))
  rw [localizationToIntersection_algebraMap]
  have hsec : secPullback hf hleα (secRes sY le_top a) = secRes sX le_top (φ a) :=
    (AlgHom.congr_fun (secPullback_comp_secRes hf le_top hleα (le_preimage_top f _)) a).trans
      (AlgHom.congr_fun (secRes_comp_secPullback' hf le_top (le_preimage_top f ⊤) (le_preimage_top f _)) a).symm
  rw [hsec, localizationToIntersection_symm_secRes sX hX u α (φ a)]
  change _ = locFullAlgHom φ t
    (locSubMap t (Finset.subset_univ (ordFinset α)) (algebraMap (Sec sY ⊤) _ a))
  rw [locSubMap_algebraMap, locFullAlgHom_algebraMap]

private theorem principalCechToFraction_pullback {K : Type} [Field K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX)
    (hX : IsAffineOpen (⊤ : X.Opens)) (hY : IsAffineOpen (⊤ : Y.Opens))
    {c : ℕ} (t : Fin (c + 1) → Sec sY ⊤)
    (hle : ∀ i, basicOpenFam sX (secPullback hf (le_preimage_top f ⊤) ∘ t) i ≤
      f ⁻¹ᵁ basicOpenFam sY t i)
    (p : ℕ) (z : (cechCohomComplex sY (basicOpenFam sY t) p).H c) :
    principalCechToFraction sX hX (secPullback hf (le_preimage_top f ⊤) ∘ t) p
        ((coefficientColumnPullback hf (basicOpenFam sY t)
          (basicOpenFam sX (secPullback hf (le_preimage_top f ⊤) ∘ t)) id hle p).mapH c z) =
      genFracMap (secPullback hf (le_preimage_top f ⊤)) t p
        (principalCechToFraction sY hY t p z) := by
  let φ := secPullback hf (le_preimage_top f ⊤)
  let u : Fin (c + 1) → Sec sX ⊤ := φ ∘ t
  induction z using Submodule.Quotient.induction_on with
  | H y =>
    apply (coherentFractionEquiv u p).injective
    have hL : coherentFractionEquiv u p (principalCechToFraction sX hX u p
        ((coefficientColumnPullback hf (basicOpenFam sY t) (basicOpenFam sX u) id hle p).mapH c
          (Submodule.Quotient.mk y))) =
        (localDeRhamSub K (Sec sX ⊤) u p).mkQ
          (algCechDeRhamTopEval u p (principalCoefficientRestriction sX hX u p c
            (familyCechPullback hf (basicOpenFam sY t) (basicOpenFam sX u) id hle p c y.val))) :=
      (coherentFractionEquiv u p).apply_symm_apply
        ((localDeRhamSub K (Sec sX ⊤) u p).mkQ
          (algCechDeRhamTopEval u p (principalCoefficientRestriction sX hX u p c
            (familyCechPullback hf (basicOpenFam sY t) (basicOpenFam sX u) id hle p c y.val))))
    have hR : coherentFractionEquiv u p (genFracMap φ t p
        (principalCechToFraction sY hY t p (Submodule.Quotient.mk y))) =
        (localDeRhamSub K (Sec sX ⊤) u p).mkQ
          (deRhamMap (locFullAlgHom φ t) p
            (algCechDeRhamTopEval t p (principalCoefficientRestriction sY hY t p c y.val))) :=
      coherentFractionEquiv_genFracMap_mkQ φ t p _
    refine hL.trans (Eq.trans ?_ hR.symm)
    congr 1
    let α := ordRefl (c + 1)
    let hleα : opensInter (basicOpenFam sX u) α ≤ f ⁻¹ᵁ opensInter (basicOpenFam sY t) α :=
      fun z hz ↦ (mem_opensInter (basicOpenFam sY t) α (f z)).mpr fun k ↦
        hle (α k) ((mem_opensInter (basicOpenFam sX u) α z).mp hz k)
    exact deRhamMap_comp3_eq
      (secPullback hf hleα)
      (localizationToIntersection sX hX u α).symm.toAlgHom
      (locSubMapK (K := K) u (Finset.subset_univ (ordFinset α)))
      (localizationToIntersection sY hY t α).symm.toAlgHom
      (locSubMapK (K := K) t (Finset.subset_univ (ordFinset α)))
      (locFullAlgHom φ t)
      (principalCechToFraction_pullback_alg f hf hX hY t hleα) p (y.val α)

private theorem coefficientColumnPullback_comp {K : Type} [Field K] {X Y Z : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hfg : f ≫ g = h)
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY) (hh : h ≫ sZ = sX)
    {m₁ m₂ m₃ : ℕ} (U : Fin m₁ → Z.Opens) (V : Fin m₂ → Y.Opens) (W : Fin m₃ → X.Opens)
    (ρ₁ : Fin m₂ → Fin m₁) (ρ₂ : Fin m₃ → Fin m₂)
    (h₁ : ∀ i, V i ≤ g ⁻¹ᵁ U (ρ₁ i)) (h₂ : ∀ j, W j ≤ f ⁻¹ᵁ V (ρ₂ j))
    (h₃ : ∀ j, W j ≤ h ⁻¹ᵁ U (ρ₁ (ρ₂ j))) (p : ℕ) :
    (coefficientColumnPullback hf V W ρ₂ h₂ p).comp
        (coefficientColumnPullback hg U V ρ₁ h₁ p) =
      coefficientColumnPullback hh U W (ρ₁ ∘ ρ₂) h₃ p := by
  apply KChainMap.ext; intro q
  cases q with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext; intro c; funext α
    change deRhamMap (secPullback hf _) p (deRhamMap (secPullback hg _) p (c (ρ₁ ∘ ρ₂ ∘ α))) =
      deRhamMap (secPullback hh _) p (c (ρ₁ ∘ ρ₂ ∘ α))
    rw [← deRhamMap_comp_apply]
    refine congrArg (fun ψ ↦ deRhamMap ψ p (c (ρ₁ ∘ ρ₂ ∘ α))) ?_
    apply AlgHom.ext; intro s'
    apply (secToΓ sX _).injective
    rw [AlgHom.comp_apply, secToΓ_pullback, secToΓ_pullback, secToΓ_pullback]
    change (g.appLE _ _ _ ≫ f.appLE _ _ _).hom _ = _
    rw [Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun φ ↦ φ.hom (secToΓ sZ _ s'))
      (KunnethPullbackAux.appLE_eq_of_eq hfg (opensInter U (ρ₁ ∘ ρ₂ ∘ α)) (opensInter W α) _)

private theorem coefficientColumnPullback_comp_res {K : Type} [Field K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX)
    {m₁ m₂ m₃ : ℕ} (U : Fin m₁ → Y.Opens) (V : Fin m₂ → Y.Opens) (W : Fin m₃ → X.Opens)
    (ρ₁ : Fin m₂ → Fin m₁) (ρ₂ : Fin m₃ → Fin m₂)
    (h₁ : ∀ i, V i ≤ U (ρ₁ i)) (h₂ : ∀ j, W j ≤ f ⁻¹ᵁ V (ρ₂ j))
    (h₃ : ∀ j, W j ≤ f ⁻¹ᵁ U (ρ₁ (ρ₂ j))) (p : ℕ) :
    (coefficientColumnPullback hf V W ρ₂ h₂ p).comp
        (familyCechRestrictionMap sY U V ρ₁ h₁ p) =
      coefficientColumnPullback hf U W (ρ₁ ∘ ρ₂) h₃ p := by
  apply KChainMap.ext; intro q
  cases q with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext; intro c; funext α
    change deRhamMap (secPullback hf _) p (deRhamSecRes sY _ p (c (ρ₁ ∘ ρ₂ ∘ α))) =
      deRhamMap (secPullback hf _) p (c (ρ₁ ∘ ρ₂ ∘ α))
    rw [← deRhamMap_comp_apply]
    exact congrArg (fun ψ ↦ deRhamMap ψ p (c (ρ₁ ∘ ρ₂ ∘ α)))
      (secPullback_comp_secRes hf _ _ _)

private theorem res_comp_coefficientColumnPullback {K : Type} [Field K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX)
    {m₁ m₂ m₃ : ℕ} (U : Fin m₁ → Y.Opens) (V : Fin m₂ → X.Opens) (W : Fin m₃ → X.Opens)
    (ρ₁ : Fin m₂ → Fin m₁) (ρ₂ : Fin m₃ → Fin m₂)
    (h₁ : ∀ i, V i ≤ f ⁻¹ᵁ U (ρ₁ i)) (h₂ : ∀ j, W j ≤ V (ρ₂ j))
    (h₃ : ∀ j, W j ≤ f ⁻¹ᵁ U (ρ₁ (ρ₂ j))) (p : ℕ) :
    (familyCechRestrictionMap sX V W ρ₂ h₂ p).comp
        (coefficientColumnPullback hf U V ρ₁ h₁ p) =
      coefficientColumnPullback hf U W (ρ₁ ∘ ρ₂) h₃ p := by
  apply KChainMap.ext; intro q
  cases q with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext; intro c; funext α
    change deRhamSecRes sX _ p (deRhamMap (secPullback hf _) p (c (ρ₁ ∘ ρ₂ ∘ α))) =
      deRhamMap (secPullback hf _) p (c (ρ₁ ∘ ρ₂ ∘ α))
    rw [← deRhamMap_comp_apply]
    exact congrArg (fun ψ ↦ deRhamMap ψ p (c (ρ₁ ∘ ρ₂ ∘ α)))
      (secRes_comp_secPullback' hf _ _ _)

private theorem coherentOpenRestriction_pullback {K : Type} [Field K] {X Y : Scheme}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ sY = sX)
    {m k : ℕ} (V_Y : Fin m → Y.Opens) (V_X : Fin m → X.Opens)
    (D_Y : Fin k → Y.Opens) (D_X : Fin k → X.Opens)
    (hVY : ∀ i, IsAffineOpen (V_Y i)) (hVX : ∀ i, IsAffineOpen (V_X i))
    (hDY : ∀ j, IsAffineOpen (D_Y j)) (hDX : ∀ j, IsAffineOpen (D_X j))
    (hle_V : ∀ i, V_X i ≤ f ⁻¹ᵁ V_Y i) (hle_D : ∀ j, D_X j ≤ f ⁻¹ᵁ D_Y j)
    (hDY_le : (⨆ j, D_Y j) ≤ ⨆ i, V_Y i) (hDX_le : (⨆ j, D_X j) ≤ ⨆ i, V_X i)
    (p : ℕ) (n : ℤ) (y : (cechCohomComplex sY V_Y p).H n) :
    (coefficientColumnPullback hf D_Y D_X id hle_D p).mapH n
        (coherentOpenRestriction sY V_Y D_Y hVY hDY hDY_le p n y) =
      coherentOpenRestriction sX V_X D_X hVX hDX hDX_le p n
        ((coefficientColumnPullback hf V_Y V_X id hle_V p).mapH n y) := by
  let imgD : Fin k → Y.Opens := fun j ↦ f ''ᵁ D_X j
  have himgD_le : ∀ j, imgD j ≤ D_Y j := fun j ↦
    (f.image_mono (hle_D j)).trans (Scheme.Hom.image_preimage_le f _)
  let R_Y : Fin (m * k) → Y.Opens :=
    fun i ↦ V_Y (finProdFinEquiv.symm i).1 ⊓ D_Y (finProdFinEquiv.symm i).2
  let R_X : Fin (m * k) → X.Opens :=
    fun i ↦ V_X (finProdFinEquiv.symm i).1 ⊓ D_X (finProdFinEquiv.symm i).2
  let imgR : Fin (m * k) → Y.Opens := fun i ↦ f ''ᵁ R_X i
  have himgR_le : ∀ i, imgR i ≤ R_Y i := fun i ↦ by
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    exact ⟨hle_V _ hz1, hle_D _ hz2⟩
  have hU_RY : ⨆ i, R_Y i = ⨆ j, D_Y j := iSup_finProd_inf V_Y D_Y hDY_le
  have hU_RX : ⨆ i, R_X i = ⨆ j, D_X j := iSup_finProd_inf V_X D_X hDX_le
  have hU_imgR : ⨆ i, imgR i = ⨆ j, imgD j := by
    change (⨆ i, f ''ᵁ R_X i) = ⨆ j, f ''ᵁ D_X j
    rw [← Scheme.Hom.image_iSup, ← Scheme.Hom.image_iSup, hU_RX]
  unfold coherentOpenRestriction
  change (coefficientColumnPullback hf D_Y D_X id hle_D p).mapH n
      (coefficientCoverEquiv sY R_Y D_Y (fun _ ↦ (hVY _).inf (hDY _)) hDY hU_RY p n
        ((familyCechRestrictionMap sY V_Y R_Y
          (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ ↦ inf_le_left) p).mapH n y)) =
    coefficientCoverEquiv sX R_X D_X (fun _ ↦ (hVX _).inf (hDX _)) hDX hU_RX p n
      ((familyCechRestrictionMap sX V_X R_X
        (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ ↦ inf_le_left) p).mapH n
        ((coefficientColumnPullback hf V_Y V_X id hle_V p).mapH n y))
  have hfac_D : coefficientColumnPullback hf D_Y D_X id hle_D p =
      (coefficientColumnPullback hf imgD D_X id (fun _ ↦ (f.preimage_image_eq _).ge) p).comp
        (familyCechRestrictionMap sY D_Y imgD id himgD_le p) :=
    (coefficientColumnPullback_comp_res f hf D_Y imgD D_X id id himgD_le _ hle_D p).symm
  have hfac_R : (coefficientColumnPullback hf imgR R_X id
        (fun _ ↦ (f.preimage_image_eq _).ge) p).comp
        ((familyCechRestrictionMap sY R_Y imgR id himgR_le p).comp
          (familyCechRestrictionMap sY V_Y R_Y
            (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ ↦ inf_le_left) p)) =
      (familyCechRestrictionMap sX V_X R_X
        (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ ↦ inf_le_left) p).comp
        (coefficientColumnPullback hf V_Y V_X id hle_V p) := by
    have hstep1 := coefficientColumnPullback_comp_res f hf R_Y imgR R_X id id himgR_le
      (fun _ ↦ (f.preimage_image_eq _).ge)
      (fun i ↦ (f.preimage_image_eq _).ge.trans (f.preimage_mono (himgR_le i))) p
    have hstep2 := coefficientColumnPullback_comp_res f hf V_Y R_Y R_X
      (fun i ↦ (finProdFinEquiv.symm i).1) id (fun _ ↦ inf_le_left)
      (fun i ↦ (f.preimage_image_eq _).ge.trans (f.preimage_mono (himgR_le i)))
      (fun i ↦ inf_le_left.trans (hle_V _)) p
    have hstep3 := res_comp_coefficientColumnPullback f hf V_Y V_X R_X id
      (fun i ↦ (finProdFinEquiv.symm i).1) hle_V (fun _ ↦ inf_le_left)
      (fun i ↦ inf_le_left.trans (hle_V _)) p
    exact ((KChainMap.comp_assoc _ _ _).symm.trans
      ((congrArg (fun F ↦ F.comp (familyCechRestrictionMap sY V_Y R_Y
        (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ ↦ inf_le_left) p)) hstep1).trans
        hstep2)).trans hstep3.symm
  have h1 := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH n) hfac_D)
    (coefficientCoverEquiv sY R_Y D_Y (fun _ ↦ (hVY _).inf (hDY _)) hDY hU_RY p n
      ((familyCechRestrictionMap sY V_Y R_Y
        (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ ↦ inf_le_left) p).mapH n y))
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at h1
  rw [h1]
  have h2 := coefficientCoverEquiv_familyMap sY R_Y D_Y imgR imgD id id himgR_le himgD_le
    (fun _ ↦ (hVY _).inf (hDY _)) hDY
    (fun _ ↦ ((hVX _).inf (hDX _)).image_of_isOpenImmersion f)
    (fun _ ↦ (hDX _).image_of_isOpenImmersion f)
    hU_RY hU_imgR p n
    ((familyCechRestrictionMap sY V_Y R_Y
      (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ ↦ inf_le_left) p).mapH n y)
  rw [← h2]
  rw [coefficientCoverEquiv_image f hf R_X D_X (fun _ ↦ (hVX _).inf (hDX _)) hDX hU_RX p n _]
  have h4 := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH n) hfac_R) y
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at h4
  exact congrArg (coefficientCoverEquiv sX R_X D_X (fun _ ↦ (hVX _).inf (hDX _)) hDX hU_RX p n) h4

-- Now build `chartNormal` (Deliverable 1)

attribute [local irreducible] KChainMap.mapH coefficientCoverEquiv coherentOpenRestriction
  principalCechToFraction coherentDivisorBoundary

private abbrev chartZMap (a : SmoothIncidenceChart) : (chartV3 a).toScheme ⟶ ambientXL :=
  (chartV3 a).ι ≫ chartZ_to_XL a

private theorem chartZMap_structure (a : SmoothIncidenceChart) :
    chartZMap a ≫ sAmbientXL = (chartV3 a).ι ≫ sZ a :=
  (Category.assoc _ _ _).trans (congrArg ((chartV3 a).ι ≫ ·) (chartZ_to_XL_structure a))

private def chartZBoundaryFam (a : SmoothIncidenceChart) (k : Fin 4) : ambientXL.Opens :=
  chartZMap a ''ᵁ (chartD4 a).covZ.open_ k

private theorem chartZBoundaryFam_affine (a : SmoothIncidenceChart) (k : Fin 4) :
    IsAffineOpen (chartZBoundaryFam a k) :=
  ((chartD4 a).covZ.isAffine k).image_of_isOpenImmersion (chartZMap a)

private theorem chartV3_image_eq (a : SmoothIncidenceChart) :
    chartZMap a ''ᵁ ⊤ = W (chartDenominator a) ⊓ U_C := by
  change ((chartV3 a).ι ≫ chartZ_to_XL a) ''ᵁ ⊤ = _
  rw [Scheme.Hom.comp_image, Scheme.Opens.ι_image_top, chartV3_eq_preimage_UC a,
    Scheme.Hom.image_preimage_eq_opensRange_inf, chartZ_to_XL_opensRange]

private theorem chartZBoundaryFam_union (a : SmoothIncidenceChart) :
    ⨆ i, fixedFamily CW.toAmbient (W (chartDenominator a)) i = ⨆ k, chartZBoundaryFam a k := by
  have hR : ⨆ k, chartZBoundaryFam a k = W (chartDenominator a) ⊓ U_C := by
    change (⨆ k, chartZMap a ''ᵁ (chartD4 a).covZ.open_ k) = _
    rw [← Scheme.Hom.image_iSup, (chartD4 a).covZ.covers, chartV3_image_eq]
  rw [hR]
  exact fixedFamily_union CW.toAmbient CW.toAmbient_iSup

private def overlapToChartDivisorZ (a : SmoothIncidenceChart) :
    OverlapNormalRow →ₗ[GenericField]
      H_cech ((chartV3 a).ι ≫ sZ a) (chartD4 a).covZ 6 2 :=
  ((coefficientColumnPullback (chartZMap_structure a) (chartZBoundaryFam a) (chartD4 a).covZ.open_ id
      (fun _ ↦ ((chartZMap a).preimage_image_eq _).ge) 6).mapH 2).comp
    ((coefficientCoverEquiv sAmbientXL (fixedFamily CW.toAmbient (W (chartDenominator a)))
        (chartZBoundaryFam a)
        (fun i ↦ (W_isAffine _).inf (CW.toAmbient_isAffine i))
        (chartZBoundaryFam_affine a) (chartZBoundaryFam_union a) 6 2).toLinearMap.comp
      (coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap (chartDenominator a))))

private theorem chartW4_open_image (a : SmoothIncidenceChart) (k : Fin 4) :
    (chartW4 a).ι ''ᵁ (chartD4 a).covM.open_ k = basicOpenFam (sM a) (normals a) k := by
  change (chartW4 a).ι ''ᵁ ((chartW4 a).ι ⁻¹ᵁ basicOpenFam (sM a)
    (Fin.cons (smoothChartEquation (sM a) a (coordinates a))
      (smoothChartThree (sM a) a (coordinates a))) k) = _
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr (le_iSup _ k), chartNormals_cons_eq]

private theorem chartW4_pullback_isQuasiIso (a : SmoothIncidenceChart) :
    (coefficientColumnPullback (K := GenericField) (sY := sM a) (f := (chartW4 a).ι) rfl
      (basicOpenFam (sM a) (normals a)) (chartD4 a).covM.open_ id
      (fun k ↦ (chartW4_open_image a k ▸ ((chartW4 a).ι.preimage_image_eq _).ge)) 7).IsQuasiIso := by
  have hfam : (fun k ↦ (chartW4 a).ι ''ᵁ (chartD4 a).covM.open_ k) = basicOpenFam (sM a) (normals a) :=
    funext (chartW4_open_image a)
  have hqi := imagePullback_isQuasiIso (K := GenericField) (sY := sM a) (chartW4 a).ι rfl (chartD4 a).covM.open_ 7
  have hcast : ∀ (V : Fin 4 → (M a).Opens) (hV : V = basicOpenFam (sM a) (normals a))
      (hle : ∀ k, (chartD4 a).covM.open_ k ≤ (chartW4 a).ι ⁻¹ᵁ V k),
      (coefficientColumnPullback (K := GenericField) (sY := sM a) (f := (chartW4 a).ι) rfl V
        (chartD4 a).covM.open_ id hle 7).IsQuasiIso →
      (coefficientColumnPullback (K := GenericField) (sY := sM a) (f := (chartW4 a).ι) rfl
        (basicOpenFam (sM a) (normals a)) (chartD4 a).covM.open_ id
        (fun k ↦ (chartW4_open_image a k ▸ ((chartW4 a).ι.preimage_image_eq _).ge)) 7).IsQuasiIso := by
    intro V hV _ h; subst hV; exact h
  exact hcast _ hfam _ hqi

private def chartNormalCech (a : SmoothIncidenceChart) :
    OverlapNormalRow →ₗ[GenericField]
      (cechCohomComplex (sM a) (basicOpenFam (sM a) (normals a)) 7).H 3 :=
  ((chartW4_pullback_isQuasiIso a).equiv 3).symm.toLinearMap.comp
    ((coherentDivisorBoundary (chartD4 a) 6).comp (overlapToChartDivisorZ a))

private theorem chartNormalCech_apply_equiv (a : SmoothIncidenceChart) (x : OverlapNormalRow) :
    ((chartW4_pullback_isQuasiIso a).equiv 3) (chartNormalCech a x) =
      coherentDivisorBoundary (chartD4 a) 6 (overlapToChartDivisorZ a x) :=
  equiv_comp_symm_apply ((chartW4_pullback_isQuasiIso a).equiv 3)
    ((coherentDivisorBoundary (chartD4 a) 6).comp (overlapToChartDivisorZ a)) x

/-- The local four-normal fraction class obtained by restricting to the smooth chart `a`
and applying the fixed-degree divisor residue boundary. -/
def chartNormal (a : SmoothIncidenceChart) : OverlapNormalRow →+ ChartNormalFractions a :=
  ((chartFractionPullback (coordinatesEquiv a) (chartNormals a) 7).comp
    ((principalCechToFraction (sM a) (hTop a) (normals a) 7).comp
      (chartNormalCech a))).toAddMonoidHom

private theorem chartNormal_apply (a : SmoothIncidenceChart) (x : OverlapNormalRow) :
    chartNormal a x =
      chartFractionPullback (coordinatesEquiv a) (chartNormals a) 7
        (principalCechToFraction (sM a) (hTop a) (normals a) 7 (chartNormalCech a x)) :=
  comp3_toAddMonoidHom_apply (chartFractionPullback (coordinatesEquiv a) (chartNormals a) 7)
    (principalCechToFraction (sM a) (hTop a) (normals a) 7) (chartNormalCech a) x

-- Common affine cover on `chartW4 a` for comparing `overlapDivisor` and `chartD4 a`

private def chartOvInM (a : SmoothIncidenceChart)
    (j : Fin overlapDivisor'.covM.m) : (M a).Opens :=
  (chartPrincipalOpen a).ι ⁻¹ᵁ crAmbFam j

private theorem chartOvInM_eq (a : SmoothIncidenceChart) (j : Fin overlapDivisor'.covM.m) :
    chartOvInM a j = (chartW4 a).ι ''ᵁ (chartW4_to_curveAmbient a ⁻¹ᵁ overlapDivisor'.covM.open_ j) := by
  have hcomp := chartW4_to_curveAmbient_comp_inc a
  apply TopologicalSpace.Opens.ext; ext x
  constructor
  · rintro ⟨u, hu, hux⟩
    have hxW : x ∈ chartW4 a := by
      rw [← chartToAmbient_preimage_curveComplement a]
      change monicOverlapOpen.ι ((chartPrincipalOpen a).ι x) ∈ projectiveCurveComplement
      rw [← hux]
      have hu' : (crInc ≫ monicOverlapOpen.ι) u ∈ curveAmbientOpen' := by
        change (ambientP5L.homOfLE curveAmbient_le_monic ≫ monicOverlapOpen.ι) u ∈ _
        rw [Scheme.homOfLE_ι]; exact u.property
      exact hu'.2
    refine ⟨(⟨x, hxW⟩ : (chartW4 a).toScheme), ?_, rfl⟩
    change chartW4_to_curveAmbient a (⟨x, hxW⟩ : (chartW4 a).toScheme) ∈ overlapDivisor'.covM.open_ j
    have heq : chartW4_to_curveAmbient a (⟨x, hxW⟩ : (chartW4 a).toScheme) = u := by
      apply crInc.isOpenEmbedding.injective
      change (chartW4_to_curveAmbient a ≫ crInc) (⟨x, hxW⟩ : (chartW4 a).toScheme) = crInc u
      rw [hcomp]; exact hux.symm
    rw [heq]; exact hu
  · rintro ⟨w, hw, rfl⟩
    refine ⟨chartW4_to_curveAmbient a w, hw, ?_⟩
    change (chartW4_to_curveAmbient a ≫ crInc) w = ((chartW4 a).ι ≫ (chartPrincipalOpen a).ι) w
    rw [hcomp]

private theorem chartW4_preimage_ovOpen_isAffine (a : SmoothIncidenceChart)
    (j : Fin overlapDivisor'.covM.m) :
    IsAffineOpen (chartW4_to_curveAmbient a ⁻¹ᵁ overlapDivisor'.covM.open_ j) := by
  have himg : ((chartW4 a).ι ≫ (chartPrincipalOpen a).ι) ''ᵁ
      (chartW4_to_curveAmbient a ⁻¹ᵁ overlapDivisor'.covM.open_ j) =
      chartPrincipalOpen a ⊓ crAmbFam j := by
    rw [Scheme.Hom.comp_image, ← chartOvInM_eq a j]
    change (chartPrincipalOpen a).ι ''ᵁ ((chartPrincipalOpen a).ι ⁻¹ᵁ crAmbFam j) = _
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  apply ((chartW4 a).ι ≫ (chartPrincipalOpen a).ι).isAffineOpen_iff_of_isOpenImmersion.mp
  rw [himg]
  exact (chartPrincipalOpen_isAffine a).inf (crAmbFam_affine j)

private theorem chartOvInM_affine (a : SmoothIncidenceChart) (j : Fin overlapDivisor'.covM.m) :
    IsAffineOpen (chartOvInM a j) := by
  rw [chartOvInM_eq a j]
  exact (chartW4_preimage_ovOpen_isAffine a j).image_of_isOpenImmersion (chartW4 a).ι

private theorem chartOvInM_union (a : SmoothIncidenceChart) :
    ⨆ j, chartOvInM a j = chartW4 a := by
  have h1 : ⨆ j, chartOvInM a j = (chartPrincipalOpen a).ι ⁻¹ᵁ (⨆ j, crAmbFam j) :=
    (Scheme.Hom.preimage_iSup _ _).symm
  rw [h1]
  have hu : (⨆ j, crAmbFam j) = monicOverlapOpen.ι ⁻¹ᵁ curveAmbientOpen' := by
    change (⨆ j, crInc ''ᵁ overlapDivisor'.covM.open_ j) = _
    rw [← Scheme.Hom.image_iSup, overlapDivisor'.covM.covers, Scheme.Hom.image_top_eq_opensRange]
    exact Scheme.opensRange_homOfLE curveAmbient_le_monic
  rw [hu, ← Scheme.Hom.comp_preimage]
  change chartToAmbient a ⁻¹ᵁ (monicOverlapOpen ⊓ projectiveCurveComplement) = chartW4 a
  rw [Scheme.Hom.preimage_inf, chartToAmbient_preimage_curveComplement a,
    inf_eq_right.mpr (le_top.trans (fun x _ ↦ ((chartPrincipalOpen a).ι x).property))]

private def chartCommonCover (a : SmoothIncidenceChart) : FinAffineCover (chartW4 a).toScheme where
  m := 4 * overlapDivisor'.covM.m
  open_ k :=
    (chartD4 a).covM.open_ (finProdFinEquiv.symm k).1 ⊓
      (chartW4_to_curveAmbient a ⁻¹ᵁ overlapDivisor'.covM.open_ (finProdFinEquiv.symm k).2)
  isAffine k := ((chartD4 a).covM.isAffine _).inf (chartW4_preimage_ovOpen_isAffine a _)
  covers := by
    have hV : (⨆ j, chartW4_to_curveAmbient a ⁻¹ᵁ overlapDivisor'.covM.open_ j) = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, overlapDivisor'.covM.covers]; exact rfl
    exact (iSup_finProd_inf (chartD4 a).covM.open_
      (fun j ↦ chartW4_to_curveAmbient a ⁻¹ᵁ overlapDivisor'.covM.open_ j)
      (by rw [(chartD4 a).covM.covers]; exact le_top)).trans hV

private theorem chart_hideal (a : SmoothIncidenceChart) :
    (i a).ker.ideal ⟨⊤, hTop a⟩ = Ideal.span {smoothChartEquation (sM a) a (coordinates a)} :=
  QcrGysinBTOverlapChartClose.hideal a

private def chartCommonDivisor (a : SmoothIncidenceChart) :=
  restrictedPrincipalDivisorDataAtOpen (sM a) (j a) (i a) rfl rfl (hTop a)
    (smoothChartEquation (sM a) a (coordinates a)) (QcrGysinBTOverlapChartClose.hf a)
    (chart_hideal a) (hopen a) (chartW4 a) (chartV3 a)
    (principalFourOpen_divisorOpen (sM a) (i a) rfl (hTop a)
      (smoothChartEquation (sM a) a (coordinates a)) (chart_hideal a)
      (smoothChartThree (sM a) a (coordinates a))).symm
    (chartCommonCover a)

private def chartCommonHomRight (a : SmoothIncidenceChart) :
    SmoothDivisorHom (chartD4 a) (chartCommonDivisor a)
      (fM := 𝟙 _) (Category.id_comp _) (fU := 𝟙 _) (Category.id_comp _)
      (fZ := 𝟙 _) (Category.id_comp _) where
  hsqU := (Category.id_comp _).trans (Category.comp_id _).symm
  hsqZ := (Category.id_comp _).trans (Category.comp_id _).symm
  ρ k := (finProdFinEquiv.symm k).1
  hρM k := inf_le_left
  hρU k := fun _ hx ↦ hx.1
  hρZ k := fun _ hz ↦ hz.1
  hUnit {q} α := by
    refine ⟨1, Eq.trans ?_ (one_mul _).symm⟩
    apply (secToΓ ((chartW4 a).ι ≫ sM a) _).injective
    rw [secToΓ_pullback]
    have hle : (chartCommonDivisor a).covM.inter α ≤
        (chartD4 a).covM.inter ((fun k ↦ (finProdFinEquiv.symm k).1) ∘ α) :=
      le_iInf fun k ↦ (opensInter_le (chartCommonDivisor a).covM.open_ α k).trans inf_le_left
    have hid : Scheme.Hom.appLE (𝟙 (chartW4 a).toScheme)
        ((chartD4 a).covM.inter ((fun k ↦ (finProdFinEquiv.symm k).1) ∘ α))
        ((chartCommonDivisor a).covM.inter α) hle =
        (chartW4 a).toScheme.presheaf.map (homOfLE hle).op :=
      Category.id_comp _
    change (((chartW4 a).ι.appLE ⊤ _ _ ≫ (chartW4 a).toScheme.presheaf.map _) ≫
        Scheme.Hom.appLE (𝟙 (chartW4 a).toScheme)
          ((chartD4 a).covM.inter ((fun k ↦ (finProdFinEquiv.symm k).1) ∘ α))
          ((chartCommonDivisor a).covM.inter α) hle).hom _ =
      ((chartW4 a).ι.appLE ⊤ _ _ ≫ (chartW4 a).toScheme.presheaf.map _).hom _
    refine congrArg (fun (φ : Γ(M a, ⊤) ⟶ Γ((chartW4 a).toScheme, (chartCommonDivisor a).covM.inter α)) ↦
      φ.hom (smoothChartEquation (sM a) a (coordinates a))) ?_
    exact (congrArg (((chartW4 a).ι.appLE ⊤ _ _ ≫ (chartW4 a).toScheme.presheaf.map _) ≫ ·) hid).trans
      (appLE_map_map (chartW4 a).ι _ _ _ _ _)

private instance chartV3_to_curveHypersurface_isOpenImmersion (a : SmoothIncidenceChart) :
    IsOpenImmersion (chartV3_to_curveHypersurface a) := by
  have : IsOpenImmersion (chartV3_to_curveHypersurface a ≫ curveHypersurfaceOpen'.ι) :=
    (chartV3_to_curveHypersurface_comp_ι a).symm ▸ inferInstance
  exact IsOpenImmersion.of_comp (chartV3_to_curveHypersurface a) curveHypersurfaceOpen'.ι

private theorem chartCommonHomLeft_Z_img (a : SmoothIncidenceChart) (O : (chartW4 a).toScheme.Opens) :
    chartV3_to_curveHypersurface a ''ᵁ (chartD4_i a ⁻¹ᵁ O) =
      openHypersurfaceMap curveAmbientOpen' ⁻¹ᵁ (chartW4_to_curveAmbient a ''ᵁ O) := by
  let i₁ := openHypersurfaceMap curveAmbientOpen'
  let i₂ := chartD4_i a
  let fM := chartW4_to_curveAmbient a
  let fZ := chartV3_to_curveHypersurface a
  apply TopologicalSpace.Opens.ext; ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change i₁ (fZ w) ∈ fM ''ᵁ O
    have hsq : i₁ (fZ w) = fM (i₂ w) := by
      change (fZ ≫ i₁) w = (i₂ ≫ fM) w; rw [chartV3_square a]
    rw [hsq]; exact ⟨i₂ w, hw, rfl⟩
  · rintro ⟨x, hx, hxz⟩
    have hpts : chartToAmbient a ((chartW4 a).ι x) =
        ambientToProjective (curveHypersurfaceOpen'.ι z) := by
      change ((chartW4 a).ι ≫ chartToAmbient a) x = _
      rw [← chartW4_to_curveAmbient_comp_ι a]
      have hxz' : fM x = i₁ z := hxz
      change curveAmbientOpen'.ι (fM x) = _
      rw [hxz']
      change (i₁ ≫ curveAmbientOpen'.ι) z = _
      rw [Scheme.Hom.resLE_comp_ι]; rfl
    have hz_mem : curveHypersurfaceOpen'.ι z ∈ (chartZ_to_XL a).opensRange := by
      rw [chartZ_to_XL_opensRange a]
      have hmem_range : curveHypersurfaceOpen'.ι z ∈ Set.range (chartZ_to_XL a) := by
        rw [chartZ_to_XL, Scheme.Pullback.range_snd]; exact ⟨(chartW4 a).ι x, hpts⟩
      exact (chartZ_to_XL_opensRange a) ▸ hmem_range
    obtain ⟨y, hy⟩ := hz_mem
    have hy_i : i a y = (chartW4 a).ι x := by
      apply (chartToAmbient a).isOpenEmbedding.injective
      change (i a ≫ chartToAmbient a) y = chartToAmbient a ((chartW4 a).ι x)
      rw [Limits.pullback.condition, hpts]
      exact congrArg ambientToProjective hy
    have hy_V3 : y ∈ chartV3 a := by
      change y ∈ basicOpenSup (sZ a) (regularImmersionPulledGenerators
        (show i a ≫ sM a = sZ a from rfl) (smoothChartThree (sM a) a (coordinates a)))
      rw [← principalFourOpen_divisorOpen (sM a) (i a) rfl (hTop a)
        (smoothChartEquation (sM a) a (coordinates a)) (chart_hideal a)]
      change i a y ∈ chartW4 a
      rw [hy_i]; exact x.property
    refine ⟨⟨y, hy_V3⟩, ?_, ?_⟩
    · change i₂ ⟨y, hy_V3⟩ ∈ O
      have : i₂ ⟨y, hy_V3⟩ = x := by
        apply (chartW4 a).ι.isOpenEmbedding.injective
        change ((i a).resLE (chartW4 a) (chartV3 a) _ ≫ (chartW4 a).ι) ⟨y, hy_V3⟩ = (chartW4 a).ι x
        rw [Scheme.Hom.resLE_comp_ι]; exact hy_i
      rw [this]; exact hx
    · apply curveHypersurfaceOpen'.ι.isOpenEmbedding.injective
      change (fZ ≫ curveHypersurfaceOpen'.ι) ⟨y, hy_V3⟩ = _
      rw [chartV3_to_curveHypersurface_comp_ι a]; exact hy

private def chartCommonHomLeft (a : SmoothIncidenceChart) :
    SmoothDivisorHom overlapDivisor' (chartCommonDivisor a)
      (fM := chartW4_to_curveAmbient a) (chartW4_to_curveAmbient_structure a)
      (fU := chartU4_to_curveU a) (chartU4_structure a)
      (fZ := chartV3_to_curveHypersurface a) (chartV3_to_curveHypersurface_structure a) where
  hsqU := chartU4_square a
  hsqZ := chartV3_square a
  ρ k := (finProdFinEquiv.symm k).2
  hρM k := inf_le_right
  hρU k := fun u hu ↦ by
    have hu' : (chartD4_j a ≫ chartW4_to_curveAmbient a) u ∈ overlapDivisor'.covM.open_ (finProdFinEquiv.symm k).2 := hu.2
    rw [← chartU4_square a] at hu'; exact hu'
  hρZ k := fun z hz ↦ by
    have hz' : (chartD4_i a ≫ chartW4_to_curveAmbient a) z ∈ overlapDivisor'.covM.open_ (finProdFinEquiv.symm k).2 := hz.2
    rw [← chartV3_square a] at hz'; exact hz'
  hUnit {q} α := by
    let D₁ := overlapDivisor'
    let D₂ := chartCommonDivisor a
    let i₁ := openHypersurfaceMap curveAmbientOpen'
    let i₂ := chartD4_i a
    let ρ : Fin D₂.covM.m → Fin D₁.covM.m := fun k ↦ (finProdFinEquiv.symm k).2
    let O := D₂.covM.inter α
    let V := D₁.covM.inter (ρ ∘ α)
    have hOV : O ≤ chartW4_to_curveAmbient a ⁻¹ᵁ V := fun z hz ↦
      (mem_opensInter D₁.covM.open_ (ρ ∘ α) _).mpr fun k ↦
        ((mem_opensInter D₂.covM.open_ α z).mp hz k).2
    apply exists_unit_mul_of_span_eq_of_isSmoothPrincipal (K := GenericField) _ (D₂.hSmooth α)
    have hspan_map : Ideal.span ({secPullback (chartW4_to_curveAmbient_structure a) hOV (D₁.t (ρ ∘ α))} : Set _) =
        (Ideal.span ({D₁.t (ρ ∘ α)} : Set _)).map
          (secPullback (chartW4_to_curveAmbient_structure a) hOV).toRingHom := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    have hker1 : Ideal.span ({D₁.t (ρ ∘ α)} : Set _) =
        (i₁.ker.ideal ⟨V, D₁.covM.inter_isAffine (ρ ∘ α)⟩).comap (secToΓ _ V).toRingHom :=
      (D₁.hQuot (ρ ∘ α)).ker_eq.symm.trans (smoothDivisorData_ker_mapZ D₁ (fun _ ↦ rfl) (ρ ∘ α))
    have hker2 : Ideal.span ({D₂.t α} : Set _) =
        (i₂.ker.ideal ⟨O, D₂.covM.inter_isAffine α⟩).comap (secToΓ _ O).toRingHom :=
      (D₂.hQuot α).ker_eq.symm.trans (smoothDivisorData_ker_mapZ D₂ (fun _ ↦ rfl) α)
    rw [hspan_map, hker1, hker2]
    have hcomm_sec : (secToΓ _ O).toRingHom.comp (secPullback (chartW4_to_curveAmbient_structure a) hOV).toRingHom =
        ((chartW4_to_curveAmbient a).appLE V O hOV).hom.comp (secToΓ _ V).toRingHom :=
      RingHom.ext fun s ↦ secToΓ_pullback (chartW4_to_curveAmbient_structure a) hOV s
    rw [ideal_map_comap_of_ringEquiv (secToΓ _ V) (secToΓ _ O) _ _ hcomm_sec _,
      openImmersion_ker_map_ideal i₁ i₂ (chartW4_to_curveAmbient a) (chartV3_to_curveHypersurface a)
        (chartV3_square a) (D₁.covM.inter_isAffine (ρ ∘ α)) (D₂.covM.inter_isAffine α)
        hOV (chartCommonHomLeft_Z_img a O)]

private theorem chart_restriction_Z (a : SmoothIncidenceChart) (x : OverlapNormalRow) :
    (coefficientColumnPullback (chartV3_to_curveHypersurface_structure a)
        overlapDivisor'.covZ.open_ (chartCommonDivisor a).covZ.open_
        (chartCommonHomLeft a).ρ (chartCommonHomLeft a).hρZ 6).mapH 2 (normalToDivisorColumn x) =
      (coefficientColumnPullback (Category.id_comp _)
        (chartD4 a).covZ.open_ (chartCommonDivisor a).covZ.open_
        (chartCommonHomRight a).ρ (chartCommonHomRight a).hρZ 6).mapH 2 (overlapToChartDivisorZ a x) := by
  let D_ov := overlapDivisor'
  let D_ch := chartD4 a
  let D_cm := chartCommonDivisor a
  let F_L := chartCommonHomLeft a
  let F_R := chartCommonHomRight a
  let gZ := chartZMap a
  let commZFam : Fin D_cm.covZ.m → ambientXL.Opens := fun k ↦ gZ ''ᵁ D_cm.covZ.open_ k
  have hcommZFam_aff : ∀ k, IsAffineOpen (commZFam k) := fun k ↦
    (D_cm.covZ.isAffine k).image_of_isOpenImmersion gZ
  have hcommZFam_union : ⨆ k, commZFam k = W (chartDenominator a) ⊓ U_C := by
    change (⨆ k, gZ ''ᵁ D_cm.covZ.open_ k) = _
    rw [← Scheme.Hom.image_iSup, D_cm.covZ.covers, chartV3_image_eq]
  let normFam : Fin D_ov.covZ.m → ambientXL.Opens :=
    fun j ↦ curveHypersurfaceOpen'.ι ''ᵁ D_ov.covZ.open_ j
  have hnormFam_aff : ∀ j, IsAffineOpen (normFam j) := fun j ↦
    (D_ov.covZ.isAffine j).image_of_isOpenImmersion _
  have hnormFam_union : ⨆ i, fixedFamily CW.toAmbient X₀₁ i = ⨆ j, normFam j := by
    have hR : ⨆ j, normFam j = X₀₁ ⊓ U_C := by
      change (⨆ j, curveHypersurfaceOpen'.ι ''ᵁ D_ov.covZ.open_ j) = _
      rw [← Scheme.Hom.image_iSup, D_ov.covZ.covers, Scheme.Hom.image_top_eq_opensRange,
        Scheme.Opens.opensRange_ι]
      exact QcrGysinBTCoherentEnlarge.overlap_hypersurface_complement
    rw [hR]; exact fixedFamily_union CW.toAmbient CW.toAmbient_iSup
  have hcomm_le_norm : ∀ k, commZFam k ≤ normFam (F_L.ρ k) := by
    intro k; rintro _ ⟨z, hz, rfl⟩
    refine ⟨chartV3_to_curveHypersurface a z, F_L.hρZ k hz, ?_⟩
    change (chartV3_to_curveHypersurface a ≫ curveHypersurfaceOpen'.ι) z = gZ z
    rw [chartV3_to_curveHypersurface_comp_ι a]
  have hcomm_le_ch : ∀ k, commZFam k ≤ chartZBoundaryFam a (F_R.ρ k) := fun k ↦
    gZ.image_mono (F_R.hρZ k)
  let P_cm := coefficientColumnPullback (chartZMap_structure a) commZFam D_cm.covZ.open_ id
    (fun _ ↦ (gZ.preimage_image_eq _).ge) 6
  have hL_fac : (coefficientColumnPullback (chartV3_to_curveHypersurface_structure a)
        D_ov.covZ.open_ D_cm.covZ.open_ F_L.ρ F_L.hρZ 6).comp
      (coefficientColumnPullback (f := curveHypersurfaceOpen'.ι)
        rfl normFam D_ov.covZ.open_ id
        (fun _ ↦ (curveHypersurfaceOpen'.ι.preimage_image_eq _).ge) 6) =
      P_cm.comp (familyCechRestrictionMap sAmbientXL normFam commZFam F_L.ρ hcomm_le_norm 6) :=
    (coefficientColumnPullback_comp (chartV3_to_curveHypersurface a)
        curveHypersurfaceOpen'.ι gZ
        (chartV3_to_curveHypersurface_comp_ι a) (chartV3_to_curveHypersurface_structure a)
        rfl (chartZMap_structure a) normFam D_ov.covZ.open_ D_cm.covZ.open_ id F_L.ρ _ _
        (fun k ↦ (gZ.preimage_image_eq _).ge.trans (gZ.preimage_mono (hcomm_le_norm k))) 6).trans
      (coefficientColumnPullback_comp_res gZ (chartZMap_structure a) normFam commZFam
        D_cm.covZ.open_ F_L.ρ id hcomm_le_norm _ _ 6).symm
  have hR_fac : (coefficientColumnPullback (Category.id_comp _)
        D_ch.covZ.open_ D_cm.covZ.open_ F_R.ρ F_R.hρZ 6).comp
      (coefficientColumnPullback (chartZMap_structure a) (chartZBoundaryFam a) D_ch.covZ.open_ id
        (fun _ ↦ (gZ.preimage_image_eq _).ge) 6) =
      P_cm.comp (familyCechRestrictionMap sAmbientXL (chartZBoundaryFam a) commZFam F_R.ρ hcomm_le_ch 6) :=
    (coefficientColumnPullback_comp (𝟙 _) gZ gZ (Category.id_comp gZ) (Category.id_comp _)
        (chartZMap_structure a) (chartZMap_structure a) (chartZBoundaryFam a) D_ch.covZ.open_
        D_cm.covZ.open_ id F_R.ρ _ _
        (fun k ↦ (gZ.preimage_image_eq _).ge.trans (gZ.preimage_mono (hcomm_le_ch k))) 6).trans
      (coefficientColumnPullback_comp_res gZ (chartZMap_structure a) (chartZBoundaryFam a) commZFam
        D_cm.covZ.open_ F_R.ρ id hcomm_le_ch _ _ 6).symm
  have hL_eval := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH 2) hL_fac)
    (coefficientCoverEquiv sAmbientXL (fixedFamily CW.toAmbient X₀₁) normFam
      (fun i ↦ X₀₁_isAffine.inf (CW.toAmbient_isAffine i)) hnormFam_aff hnormFam_union 6 2 x)
  have hR_eval := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH 2) hR_fac)
    (coefficientCoverEquiv sAmbientXL (fixedFamily CW.toAmbient (W (chartDenominator a)))
      (chartZBoundaryFam a)
      (fun i ↦ (W_isAffine _).inf (CW.toAmbient_isAffine i))
      (chartZBoundaryFam_affine a) (chartZBoundaryFam_union a) 6 2
      (coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap (chartDenominator a)) x))
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hL_eval hR_eval
  have hnatL := coefficientCoverEquiv_familyMap sAmbientXL
    (fixedFamily CW.toAmbient X₀₁) normFam
    (fixedFamily CW.toAmbient (W (chartDenominator a))) commZFam
    id F_L.ρ (fun _ ↦ inf_le_inf_right _ (W_le_overlap (chartDenominator a))) hcomm_le_norm
    (fun i ↦ X₀₁_isAffine.inf (CW.toAmbient_isAffine i)) hnormFam_aff
    (fun i ↦ (W_isAffine _).inf (CW.toAmbient_isAffine i)) hcommZFam_aff
    hnormFam_union ((fixedFamily_union CW.toAmbient CW.toAmbient_iSup).trans hcommZFam_union.symm)
    6 2 x
  have hnatR := coefficientCoverEquiv_familyMap sAmbientXL
    (fixedFamily CW.toAmbient (W (chartDenominator a))) (chartZBoundaryFam a)
    (fixedFamily CW.toAmbient (W (chartDenominator a))) commZFam
    id F_R.ρ (fun _ ↦ le_rfl) hcomm_le_ch
    (fun i ↦ (W_isAffine _).inf (CW.toAmbient_isAffine i)) (chartZBoundaryFam_affine a)
    (fun i ↦ (W_isAffine _).inf (CW.toAmbient_isAffine i)) hcommZFam_aff
    (chartZBoundaryFam_union a) ((fixedFamily_union CW.toAmbient CW.toAmbient_iSup).trans hcommZFam_union.symm)
    6 2 (coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap (chartDenominator a)) x)
  rw [familyCechRestrictionMap_id, KChainMap.mapH_id] at hnatR
  exact hL_eval.trans ((congrArg (P_cm.mapH 2) (hnatL.symm.trans hnatR)).trans hR_eval.symm)

private def crCommMFam (a : SmoothIncidenceChart)
    (k : Fin (chartCommonDivisor a).covM.m) : (M a).Opens :=
  (chartW4 a).ι ''ᵁ (chartCommonDivisor a).covM.open_ k

private theorem crCommMFam_affine (a : SmoothIncidenceChart)
    (k : Fin (chartCommonDivisor a).covM.m) : IsAffineOpen (crCommMFam a k) :=
  ((chartCommonDivisor a).covM.isAffine k).image_of_isOpenImmersion (chartW4 a).ι

private theorem crCommMFam_union (a : SmoothIncidenceChart) :
    ⨆ k, crCommMFam a k = chartW4 a := by
  change (⨆ k, (chartW4 a).ι ''ᵁ (chartCommonDivisor a).covM.open_ k) = _
  rw [← Scheme.Hom.image_iSup, (chartCommonDivisor a).covM.covers, Scheme.Opens.ι_image_top]

private theorem cr_hcomm_le_ovM (a : SmoothIncidenceChart) (k : Fin (chartCommonDivisor a).covM.m) :
    crCommMFam a k ≤ chartOvInM a ((chartCommonHomLeft a).ρ k) := by
  rw [chartOvInM_eq a ((chartCommonHomLeft a).ρ k)]
  exact (chartW4 a).ι.image_mono ((chartCommonHomLeft a).hρM k)

private theorem cr_hcomm_le_normM (a : SmoothIncidenceChart) (k : Fin (chartCommonDivisor a).covM.m) :
    crCommMFam a k ≤ basicOpenFam (sM a) (normals a) ((chartCommonHomRight a).ρ k) :=
  ((chartW4 a).ι.image_mono ((chartCommonHomRight a).hρM k)).trans
    (chartW4_open_image a ((chartCommonHomRight a).ρ k)).le

private theorem cr_hle_mon (a : SmoothIncidenceChart) (k : Fin 4) :
    basicOpenFam (sM a) (monics a) k ≤
      (chartPrincipalOpen a).ι ⁻¹ᵁ basicOpenFam overlapStructure' crOvMonics k := by
  change (M a).basicOpen (secToΓ (sM a) ⊤ (coordinates a (chartMonics a k))) ≤
    (chartPrincipalOpen a).ι ⁻¹ᵁ monicOverlapOpen.toScheme.basicOpen
      (secToΓ overlapStructure ⊤ (overlapCoordinates (monicOverlapFour k)))
  have hm : coordinates a (chartMonics a k) =
      overlapRestriction a (overlapCoordinates (monicOverlapFour k)) :=
    coordinates_algebraMap a (monicOverlapFour k)
  rw [hm, overlapRestriction, secToΓ_pullback, Scheme.basicOpen_appLE, top_inf_eq]

private theorem cr_hmon_le_W4 (a : SmoothIncidenceChart) :
    (⨆ k, basicOpenFam (sM a) (monics a) k) ≤ ⨆ k, crCommMFam a k := by
  rw [crCommMFam_union a, chartW4_eq_basicOpenSup_normals a]
  exact monicComplement_le_normalComplement a

private theorem cr_hmon_le_ov (a : SmoothIncidenceChart) :
    (⨆ k, basicOpenFam (sM a) (monics a) k) ≤ ⨆ j, chartOvInM a j :=
  (cr_hmon_le_W4 a).trans ((crCommMFam_union a).trans (chartOvInM_union a).symm).le

private theorem chart_restriction_M_L (a : SmoothIncidenceChart) :
    (coefficientColumnPullback (K := GenericField) (sY := sM a) (f := (chartW4 a).ι) rfl
        (crCommMFam a) (chartCommonDivisor a).covM.open_ id
        (fun _ ↦ ((chartW4 a).ι.preimage_image_eq _).ge) 7).comp
      ((familyCechRestrictionMap (sM a) (chartOvInM a) (crCommMFam a)
          (chartCommonHomLeft a).ρ (cr_hcomm_le_ovM a) 7).comp
        (coefficientColumnPullback (K := GenericField) (sY := overlapStructure)
          (f := (chartPrincipalOpen a).ι) rfl crAmbFam (chartOvInM a) id (fun _ ↦ le_rfl) 7)) =
      (coefficientColumnPullback (chartW4_to_curveAmbient_structure a)
        overlapDivisor'.covM.open_ (chartCommonDivisor a).covM.open_
        (chartCommonHomLeft a).ρ (chartCommonHomLeft a).hρM 7).comp
        (coefficientColumnPullback crInc_structure crAmbFam overlapDivisor'.covM.open_ id
          (fun _ ↦ (crInc.preimage_image_eq _).ge) 7) := by
  have hcomp_M := chartW4_to_curveAmbient_comp_inc a
  have hL1 := res_comp_coefficientColumnPullback (K := GenericField) (sY := overlapStructure)
    (chartPrincipalOpen a).ι rfl crAmbFam (chartOvInM a) (crCommMFam a) id (chartCommonHomLeft a).ρ
    (fun _ ↦ le_rfl) (cr_hcomm_le_ovM a) (cr_hcomm_le_ovM a) 7
  have hle_comp : ∀ k, (chartCommonDivisor a).covM.open_ k ≤
      ((chartW4 a).ι ≫ (chartPrincipalOpen a).ι) ⁻¹ᵁ crAmbFam ((chartCommonHomLeft a).ρ k) :=
    fun k ↦ ((chartCommonHomLeft a).hρM k).trans (by
      rw [← hcomp_M, Scheme.Hom.comp_preimage]
      exact (chartW4_to_curveAmbient a).preimage_mono (crInc.preimage_image_eq _).ge)
  have hL2 := coefficientColumnPullback_comp (K := GenericField) (sZ := overlapStructure)
    (chartW4 a).ι (chartPrincipalOpen a).ι ((chartW4 a).ι ≫ (chartPrincipalOpen a).ι)
    rfl rfl rfl rfl crAmbFam (crCommMFam a) (chartCommonDivisor a).covM.open_
    (chartCommonHomLeft a).ρ id (cr_hcomm_le_ovM a)
    (fun _ ↦ ((chartW4 a).ι.preimage_image_eq _).ge) hle_comp 7
  have hL3 := coefficientColumnPullback_comp (K := GenericField) (sZ := overlapStructure)
    (chartW4_to_curveAmbient a) crInc ((chartW4 a).ι ≫ (chartPrincipalOpen a).ι)
    hcomp_M (chartW4_to_curveAmbient_structure a) crInc_structure rfl
    crAmbFam overlapDivisor'.covM.open_ (chartCommonDivisor a).covM.open_
    id (chartCommonHomLeft a).ρ (fun _ ↦ (crInc.preimage_image_eq _).ge)
    (chartCommonHomLeft a).hρM hle_comp 7
  exact ((congrArg ((coefficientColumnPullback (K := GenericField) (sY := sM a) (f := (chartW4 a).ι) rfl
    (crCommMFam a) (chartCommonDivisor a).covM.open_ id
    (fun _ ↦ ((chartW4 a).ι.preimage_image_eq _).ge) 7).comp ·) hL1).trans hL2).trans hL3.symm

private theorem chart_restriction_M_R (a : SmoothIncidenceChart) :
    (coefficientColumnPullback (K := GenericField) (sY := sM a) (f := (chartW4 a).ι) rfl
        (crCommMFam a) (chartCommonDivisor a).covM.open_ id
        (fun _ ↦ ((chartW4 a).ι.preimage_image_eq _).ge) 7).comp
      (familyCechRestrictionMap (sM a) (basicOpenFam (sM a) (normals a))
        (crCommMFam a) (chartCommonHomRight a).ρ (cr_hcomm_le_normM a) 7) =
      (coefficientColumnPullback (Category.id_comp _)
        (chartD4 a).covM.open_ (chartCommonDivisor a).covM.open_
        (chartCommonHomRight a).ρ (chartCommonHomRight a).hρM 7).comp
        (coefficientColumnPullback (K := GenericField) (sY := sM a) (f := (chartW4 a).ι) rfl
          (basicOpenFam (sM a) (normals a)) (chartD4 a).covM.open_ id
          (fun k ↦ (chartW4_open_image a k ▸ ((chartW4 a).ι.preimage_image_eq _).ge)) 7) :=
  (coefficientColumnPullback_comp_res (chartW4 a).ι rfl (basicOpenFam (sM a) (normals a))
      (crCommMFam a) (chartCommonDivisor a).covM.open_ (chartCommonHomRight a).ρ id _ _
      (fun k ↦ ((chartCommonHomRight a).hρM k).trans
        (chartW4_open_image a ((chartCommonHomRight a).ρ k) ▸ ((chartW4 a).ι.preimage_image_eq _).ge)) 7).trans
    (coefficientColumnPullback_comp (𝟙 _) (chartW4 a).ι (chartW4 a).ι (Category.id_comp _)
      (Category.id_comp _) rfl rfl (basicOpenFam (sM a) (normals a)) (chartD4 a).covM.open_
      (chartCommonDivisor a).covM.open_ id (chartCommonHomRight a).ρ _ _ _ 7).symm

private theorem mapH_square_eq {K : Type} [CommRing K]
    {C_amb C_ov C_norm C_cm C_ovM C_chM C_cmM : KComplex K}
    (P_cmM : KChainMap C_cm C_cmM) (hP : P_cmM.IsQuasiIso)
    (R_L : KChainMap C_ov C_cm) (P_ov : KChainMap C_amb C_ov)
    (P_ovM : KChainMap C_ovM C_cmM) (P_inc : KChainMap C_amb C_ovM)
    (R_R : KChainMap C_norm C_cm)
    (P_chM : KChainMap C_chM C_cmM) (P_W4 : KChainMap C_norm C_chM)
    (hL : P_cmM.comp (R_L.comp P_ov) = P_ovM.comp P_inc)
    (hR : P_cmM.comp R_R = P_chM.comp P_W4)
    {n : ℤ} {y_amb : C_amb.H n} {y_ov : C_ovM.H n} {y_norm : C_norm.H n} {y_ch : C_chM.H n}
    (hy_amb : P_inc.mapH n y_amb = y_ov)
    (hy_ch : P_W4.mapH n y_norm = y_ch)
    (hbdry : P_ovM.mapH n y_ov = P_chM.mapH n y_ch) :
    R_L.mapH n (P_ov.mapH n y_amb) = R_R.mapH n y_norm := by
  apply (hP.equiv n).injective
  have h1 := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH n) hL) y_amb
  have h2 := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH n) hR) y_norm
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at h1 h2
  rw [hy_amb] at h1; rw [hy_ch] at h2
  exact h1.trans (hbdry.trans h2.symm)

private theorem chart_restriction_M (a : SmoothIncidenceChart) (x : OverlapNormalRow)
    (y_amb : (cechCohomComplex overlapStructure' crAmbFam 7).H 3)
    (hy_amb : (coefficientColumnPullback (f := crInc) crInc_structure
        crAmbFam overlapDivisor'.covM.open_ id
        (fun _ ↦ (crInc.preimage_image_eq _).ge) 7).mapH 3 y_amb =
      coherentDivisorBoundary overlapDivisor' 6 (normalToDivisorColumn x)) :
    (familyCechRestrictionMap (sM a) (chartOvInM a) (crCommMFam a)
        (chartCommonHomLeft a).ρ (cr_hcomm_le_ovM a) 7).mapH 3
        ((coefficientColumnPullback (K := GenericField) (sY := overlapStructure)
          (f := (chartPrincipalOpen a).ι) rfl
          crAmbFam (chartOvInM a) id (fun _ ↦ le_rfl) 7).mapH 3 y_amb) =
      (familyCechRestrictionMap (sM a) (basicOpenFam (sM a) (normals a))
        (crCommMFam a) (chartCommonHomRight a).ρ (cr_hcomm_le_normM a) 7).mapH 3
        (chartNormalCech a x) := by
  have hP_cmM_qi := imagePullback_isQuasiIso (K := GenericField) (sY := sM a)
    (chartW4 a).ι rfl (chartCommonDivisor a).covM.open_ 7
  have hbdry_eq :
      (coefficientColumnPullback (chartW4_to_curveAmbient_structure a)
          overlapDivisor'.covM.open_ (chartCommonDivisor a).covM.open_
          (chartCommonHomLeft a).ρ (chartCommonHomLeft a).hρM 7).mapH 3
          (coherentDivisorBoundary overlapDivisor' 6 (normalToDivisorColumn x)) =
        (coefficientColumnPullback (Category.id_comp _)
          (chartD4 a).covM.open_ (chartCommonDivisor a).covM.open_
          (chartCommonHomRight a).ρ (chartCommonHomRight a).hρM 7).mapH 3
          (coherentDivisorBoundary (chartD4 a) 6 (overlapToChartDivisorZ a x)) :=
    (coherentDivisorBoundary_natural (chartCommonHomLeft a) 6 (normalToDivisorColumn x)).trans
      ((congrArg (coherentDivisorBoundary (chartCommonDivisor a) 6) (chart_restriction_Z a x)).trans
        (coherentDivisorBoundary_natural (chartCommonHomRight a) 6 (overlapToChartDivisorZ a x)).symm)
  exact mapH_square_eq _ hP_cmM_qi _ _ _ _ _ _ _
    (chart_restriction_M_L a) (chart_restriction_M_R a) hy_amb
    (chartNormalCech_apply_equiv a x) hbdry_eq

private theorem chart_restriction_cech (a : SmoothIncidenceChart) (x : OverlapNormalRow)
    (e_amb : (cechCohomComplex overlapStructure' crAmbFam 7).H 3 ≃ₗ[GenericField]
      H_cech (curveAmbientOpen'.ι ≫ sAmbientP5L) overlapDivisor'.covM 7 3)
    (he_amb : ∀ w, e_amb w = (coefficientColumnPullback (f := crInc) crInc_structure
      crAmbFam overlapDivisor'.covM.open_ id (fun _ ↦ (crInc.preimage_image_eq _).ge) 7).mapH 3 w) :
    (coefficientColumnPullback (K := GenericField) (sY := overlapStructure)
        (f := (chartPrincipalOpen a).ι) rfl
        (basicOpenFam overlapStructure' crOvMonics)
        (basicOpenFam (sM a) (monics a)) id (cr_hle_mon a) 7).mapH 3
        (coherentOpenRestriction overlapStructure' crAmbFam
          (basicOpenFam overlapStructure' crOvMonics)
          crAmbFam_affine
          (fun _ ↦ QcrGysinBTMVImageClose.monicOverlap_top_isAffine.basicOpen _)
          cr_hmon_le 7 3
          (e_amb.symm (coherentDivisorBoundary overlapDivisor' 6 (normalToDivisorColumn x)))) =
      coherentOpenRestriction (sM a) (basicOpenFam (sM a) (normals a))
        (basicOpenFam (sM a) (monics a))
        (fun _ ↦ (hTop a).basicOpen _) (fun _ ↦ (hTop a).basicOpen _)
        (monicComplement_le_normalComplement a) 7 3 (chartNormalCech a x) := by
  let y_amb := e_amb.symm (coherentDivisorBoundary overlapDivisor' 6 (normalToDivisorColumn x))
  have hy_amb := (he_amb y_amb).symm.trans (e_amb.apply_symm_apply _)
  have hmon_eq := congrArg (coherentOpenRestriction (sM a) (crCommMFam a)
    (basicOpenFam (sM a) (monics a)) (crCommMFam_affine a) (fun _ ↦ (hTop a).basicOpen _)
    (cr_hmon_le_W4 a) 7 3) (chart_restriction_M a x y_amb hy_amb)
  have hRHS_simp := coherentOpenRestriction_comp_refinement (sM a)
    (basicOpenFam (sM a) (normals a)) (crCommMFam a) (basicOpenFam (sM a) (monics a))
    (fun _ ↦ (hTop a).basicOpen _) (crCommMFam_affine a) (fun _ ↦ (hTop a).basicOpen _)
    (chartCommonHomRight a).ρ (cr_hcomm_le_normM a)
    ((crCommMFam_union a).trans (chartW4_eq_basicOpenSup_normals a))
    (monicComplement_le_normalComplement a) 7 3 (chartNormalCech a x)
  have hLHS_1 := coherentOpenRestriction_comp_refinement (sM a)
    (chartOvInM a) (crCommMFam a) (basicOpenFam (sM a) (monics a))
    (chartOvInM_affine a) (crCommMFam_affine a) (fun _ ↦ (hTop a).basicOpen _)
    (chartCommonHomLeft a).ρ (cr_hcomm_le_ovM a)
    ((crCommMFam_union a).trans (chartOvInM_union a).symm)
    (cr_hmon_le_ov a) 7 3
    ((coefficientColumnPullback (K := GenericField) (sY := overlapStructure)
      (f := (chartPrincipalOpen a).ι) rfl crAmbFam (chartOvInM a) id (fun _ ↦ le_rfl) 7).mapH 3 y_amb)
  have hLHS_2 := coherentOpenRestriction_pullback (K := GenericField) (sY := overlapStructure)
    (chartPrincipalOpen a).ι rfl crAmbFam (chartOvInM a)
    (basicOpenFam overlapStructure' crOvMonics) (basicOpenFam (sM a) (monics a))
    crAmbFam_affine (chartOvInM_affine a)
    (fun _ ↦ QcrGysinBTMVImageClose.monicOverlap_top_isAffine.basicOpen _)
    (fun _ ↦ (hTop a).basicOpen _) (fun _ ↦ le_rfl) (cr_hle_mon a)
    cr_hmon_le (cr_hmon_le_ov a) 7 3 y_amb
  exact hLHS_2.trans (hLHS_1.symm.trans (hmon_eq.trans hRHS_simp))

attribute [local irreducible] genFracMap

private theorem chart_restriction_map_compat (a : SmoothIncidenceChart)
    (hmon_eq : overlapRestriction a ∘ crOvMonics = monics a)
    (z : GenFrac (deRhamSec overlapStructure ⊤ 7) crOvMonics) :
    genFracMap (IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)) monicOverlapFour 7
        (ovFractionCast z) =
      chartFractionPullback (coordinatesEquiv a) (chartMonics a) 7
        (chartFractionCast hmon_eq 7
          (genFracMap (overlapRestriction a) crOvMonics 7 z)) := by
  let φS := IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)
  have halg_eq : φS.comp overlapCoordinates.symm.toAlgHom =
      (coordinatesEquiv a).symm.toAlgHom.comp (overlapRestriction a) := by
    apply AlgHom.ext; intro s'
    apply (coordinatesEquiv a).injective
    change coordinates a (algebraMap S (SmoothIncidenceRing a) (overlapCoordinates.symm s')) =
      coordinatesEquiv a ((coordinatesEquiv a).symm (overlapRestriction a s'))
    rw [coordinates_algebraMap, AlgEquiv.apply_symm_apply]
    change overlapRestriction a (overlapCoordinates (overlapCoordinates.symm s')) = _
    rw [AlgEquiv.apply_symm_apply]
  have hmon_S : φS ∘ monicOverlapFour = chartMonics a := rfl
  have hmon_comp : (φS.comp overlapCoordinates.symm.toAlgHom) ∘ crOvMonics = chartMonics a :=
    funext fun i ↦ by
      change algebraMap S (SmoothIncidenceRing a) (overlapCoordinates.symm (overlapCoordinates (monicOverlapFour i))) = _
      rw [AlgEquiv.symm_apply_apply]; rfl
  have hL := genFracMap_comp_cast overlapCoordinates.symm.toAlgHom φS
    (φS.comp overlapCoordinates.symm.toAlgHom) rfl crOvMonics monicOverlapFour
    (funext fun i ↦ overlapCoordinates.symm_apply_apply _) (chartMonics a) hmon_S hmon_comp 7 z
  have hR := genFracMap_comp_cast (overlapRestriction a) (coordinatesEquiv a).symm.toAlgHom
    (φS.comp overlapCoordinates.symm.toAlgHom) halg_eq.symm crOvMonics (monics a) hmon_eq
    (chartMonics a) (funext fun i ↦ (coordinatesEquiv a).symm_apply_apply _) hmon_comp 7 z
  unfold chartFractionPullback
  exact (congrArg (genFracMap φS monicOverlapFour 7) (ovFractionCast_eq_cast z)).trans
    (hL.trans hR.symm)

attribute [local irreducible] principalCoherentEnlarge fractionLocalizationBack

private def chartBack (a : SmoothIncidenceChart) :
    GenFrac (deRhamModule GenericField (SmoothIncidenceRing a) 7) (chartMonics a) →ₗ[GenericField]
      LocalizedOverlapFractions (chartDenominator a) := by
  unfold chartMonics
  exact fractionLocalizationBack (K := GenericField) (B := SmoothIncidenceRing a)
    (mPoly m_R) 7 (chartDenominator a)

private theorem chartBack_map (a : SmoothIncidenceChart) (z : OverlapFractions) :
    overlapFractionLocalization (chartDenominator a) z =
      chartBack a (genFracMap (IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a))
        monicOverlapFour 7 z) :=
  (fractionLocalizationBack_map (K := GenericField) (B := SmoothIncidenceRing a)
    (mPoly m_R) 7 (chartDenominator a) z).symm

private theorem chartEnlarge_eq_chartBack (a : SmoothIncidenceChart) (x : ChartNormalFractions a) :
    chartEnlarge a x = chartBack a (chartFractionPullback (coordinatesEquiv a) (chartMonics a) 7
      (principalCoherentEnlarge (sM a) (hTop a) (normals a) 7 (monics a)
        (monicComplement_le_normalComplement a)
        (genFracMap (coordinatesEquiv a).toAlgHom (chartNormals a) 7 x))) := rfl

private theorem chartNormal_genFracMap (a : SmoothIncidenceChart) (x : OverlapNormalRow) :
    genFracMap (coordinatesEquiv a).toAlgHom (chartNormals a) 7 (chartNormal a x) =
      principalCechToFraction (sM a) (hTop a) (normals a) 7 (chartNormalCech a x) :=
  chartFractionPullback_comp_genFracMap (coordinatesEquiv a) (chartNormals a) 7 _

attribute [local irreducible] chartEnlarge chartBack chartFractionPullback chartNormal chartNormalCech

/-- Coherent enlargement commutes with localization to every smooth incidence chart. -/
theorem chart_restriction (a : SmoothIncidenceChart) (x : OverlapNormalRow) :
    overlapFractionLocalization (chartDenominator a) (coherentEnlarge x) =
      chartEnlarge a (chartNormal a x) := by
  have hRHS : chartEnlarge a (chartNormal a x) =
      chartBack a (chartFractionPullback (coordinatesEquiv a) (chartMonics a) 7
        (principalCechToFraction (sM a) (hTop a) (monics a) 7
          (coherentOpenRestriction (sM a) (basicOpenFam (sM a) (normals a))
            (basicOpenFam (sM a) (monics a))
            (fun _ ↦ (hTop a).basicOpen _) (fun _ ↦ (hTop a).basicOpen _)
            (monicComplement_le_normalComplement a) 7 3 (chartNormalCech a x)))) :=
    (chartEnlarge_eq_chartBack a (chartNormal a x)).trans
      (congrArg (chartBack a)
        (congrArg (chartFractionPullback (coordinatesEquiv a) (chartMonics a) 7)
          ((congrArg (principalCoherentEnlarge (sM a) (hTop a) (normals a) 7 (monics a)
              (monicComplement_le_normalComplement a)) (chartNormal_genFracMap a x)).trans
            (principalCoherentEnlarge_cech_3 (sM a) (hTop a) (normals a) (monics a) 7
              (monicComplement_le_normalComplement a) (chartNormalCech a x)))))
  refine (chartBack_map a (coherentEnlarge x)).trans (Eq.trans ?_ hRHS.symm)
  apply congrArg (chartBack a)
  let e_amb := cr_pImg_isQuasiIso.equiv 3
  have hcech := chart_restriction_cech a x e_amb (fun _ ↦ rfl)
  let w := coherentOpenRestriction overlapStructure' crAmbFam
    (basicOpenFam overlapStructure' crOvMonics) crAmbFam_affine
    (fun _ ↦ QcrGysinBTMVImageClose.monicOverlap_top_isAffine.basicOpen _) cr_hmon_le 7 3
    (e_amb.symm (coherentDivisorBoundary overlapDivisor' 6 (normalToDivisorColumn x)))
  have hcoh_eq : coherentEnlarge x =
      ovFractionCast
        (principalCechToFraction overlapStructure' QcrGysinBTMVImageClose.monicOverlap_top_isAffine
          crOvMonics 7 w) :=
    (congrArg divisorColumnToFractions
      (e_amb.apply_symm_apply
        (coherentDivisorBoundary overlapDivisor' 6 (normalToDivisorColumn x))).symm).trans
      (cr_divisorColumnToFractions_apply cr_hmon_le
        (e_amb.symm (coherentDivisorBoundary overlapDivisor' 6 (normalToDivisorColumn x))))
  have hmon_eq : overlapRestriction a ∘ crOvMonics = monics a :=
    funext fun k ↦ (coordinates_algebraMap a (monicOverlapFour k)).symm
  have hle_pull : ∀ k, basicOpenFam (sM a) (overlapRestriction a ∘ crOvMonics) k ≤
      (chartPrincipalOpen a).ι ⁻¹ᵁ basicOpenFam overlapStructure' crOvMonics k := fun k ↦ by
    change (M a).basicOpen (secToΓ (sM a) ⊤ (secPullback (f := (chartPrincipalOpen a).ι) rfl
      (le_preimage_top _ ⊤) (crOvMonics k))) ≤
      (chartPrincipalOpen a).ι ⁻¹ᵁ monicOverlapOpen.toScheme.basicOpen
        (secToΓ overlapStructure' ⊤ (crOvMonics k))
    rw [secToΓ_pullback, Scheme.basicOpen_appLE, top_inf_eq]
  have hpull := principalCechToFraction_pullback (chartPrincipalOpen a).ι rfl
    (hTop a) QcrGysinBTMVImageClose.monicOverlap_top_isAffine crOvMonics hle_pull 7 w
  refine (congrArg (genFracMap (IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a))
    monicOverlapFour 7) hcoh_eq).trans ?_
  refine (chart_restriction_map_compat a hmon_eq _).trans ?_
  refine congrArg (chartFractionPullback (coordinatesEquiv a) (chartMonics a) 7) ?_
  refine (congrArg (chartFractionCast hmon_eq 7) hpull.symm).trans ?_
  exact (chartFractionCast_pullback_eq (chartPrincipalOpen a).ι rfl (hTop a)
    crOvMonics (overlapRestriction a ∘ crOvMonics) (monics a) hmon_eq hle_pull (cr_hle_mon a) 7 w).trans
    (congrArg (principalCechToFraction (sM a) (hTop a) (monics a) 7) hcech)

end ChartNormalAndRestriction

section CurveChartLift

open QcrTraceForm QcrTraceFormInstance

private def threeNormalWedge {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
    (t : Fin 3 → Sec s W) (η : deRhamSec s W 3) : deRhamSec s W 6 :=
  deRhamWedge K (Sec s W) 3 3 (QcrGysinBTCoherentRow.normalWedge t) η

private def threeFirstPowerClass {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
    (t : Fin 3 → Sec s W) (η : deRhamSec s W 3) :
    (cechCohomComplex s (basicOpenFam s t) 6).H 2 :=
  QcrGysinBTMatrixUnionDet.firstPowerCechClass s t (threeNormalWedge s t η)

private theorem positiveCoherentChartMap_eq_firstPower {K : Type} [Field K] [CharZero K]
    {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) {U W : X.Opens} (hW : IsAffineOpen W)
    (hcov : ⨆ i, V i = U) (t : Fin 3 → Sec s W)
    (ht : W ⊓ U = ⨆ i, basicOpenFam s t i) (η : deRhamSec s W 3) :
    positiveCoherentChartMap s V hV hW hcov t ht 3
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) 3 η) =
      principalToCoherentTwo s V hV hW hcov t ht 6 (threeFirstPowerClass s t η) := by
  have hpos : positiveNormalRowMap t 3
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) 3 η) =
      genFrac (threeNormalWedge s t η) t := by
    change -((-1 : ℤ) ^ (3 * 3) • QcrGysinBTCoherentRowClose.normalRowMap t 3
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) 3 η)) = _
    rw [show (-1 : ℤ) ^ (3 * 3) = -1 from by decide, neg_one_zsmul, neg_neg]
    exact QcrGysinBTCoherentRowClose.normalRowMap_map t 3 η
  refine (congrArg (QcrGysinBTGlobalCurveGysinQuasiIso.genFracToCoherentTwo s V hV hW hcov t ht 6) hpos).trans ?_
  refine (QcrGysinBTGlobalNormalInst.genFracToCoherentTwo_eq s hW t 6 V hV hcov ht _).symm.trans ?_
  exact congrArg (principalToCoherentTwo s V hV hW hcov t ht 6)
    (QcrGysinBTMatrixUnionDet.genFracToPrincipalCech_genFrac s hW t 6 _)

attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing
attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap positiveCoherentChartMap

private theorem quotientFormsLift {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (I : Ideal A)
    (hI : I = RingHom.ker φ.toRingHom) (hφ : Function.Surjective φ)
    (a : ℕ) (ω : deRhamModule K A a) :
    deRhamMap ((Ideal.quotientEquivAlgOfEq K hI).trans
      (Ideal.quotientKerAlgEquivOfSurjective hφ)).symm.toAlgHom a (deRhamMap φ a ω) =
      deRhamMap (Ideal.Quotient.mkₐ K I) a ω := by
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun f ↦ deRhamMap f a ω)
  ext x
  apply ((Ideal.quotientEquivAlgOfEq K hI).trans
      (Ideal.quotientKerAlgEquivOfSurjective hφ)).injective
  exact ((Ideal.quotientEquivAlgOfEq K hI).trans
      (Ideal.quotientKerAlgEquivOfSurjective hφ)).apply_symm_apply _

private theorem quotientFormsLift_map {K A B M : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (I : Ideal A)
    (hI : I = RingHom.ker φ.toRingHom) (hφ : Function.Surjective φ)
    (a : ℕ) (ω : deRhamModule K A a) (F : deRhamModule K (A ⧸ I) a → M) :
    F (deRhamMap ((Ideal.quotientEquivAlgOfEq K hI).trans
      (Ideal.quotientKerAlgEquivOfSurjective hφ)).symm.toAlgHom a (deRhamMap φ a ω)) =
      F (deRhamMap (Ideal.Quotient.mkₐ K I) a ω) :=
  congrArg F (quotientFormsLift φ I hI hφ a ω)

private theorem chartLift_firstPower {W : ambientXL.Opens} (c : CurveDifferentialChart W)
    (t : Fin 3 → Sec normalBase W) (hgen : c.generators = t)
    (ht : W ⊓ U_C = ⨆ i, basicOpenFam normalBase t i)
    (ω : deRhamSec normalBase W 3) :
    curveChartNormalMap c 3 (deRhamMap (secPullback (f := iC) rfl le_rfl) 3 ω) =
      principalToCoherentTwo normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
        CW.toAmbient_iSup t ht 6 (threeFirstPowerClass normalBase t ω) := by
  have h1 : curveChartNormalMap c 3 (deRhamMap (secPullback (f := iC) rfl le_rfl) 3 ω) =
      positiveCoherentChartMap normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
        CW.toAmbient_iSup c.generators
        ((inf_comm W U_C).trans (curveComplement_eq_basicOpenSup_of_span W c.isAffine c.generators c.ideal_eq)) 3
          (deRhamMap (Ideal.Quotient.mkₐ GenericField (Ideal.span (Set.range c.generators))) 3 ω) := by
    unfold curveChartNormalMap
    exact quotientFormsLift_map _ _ _ _ 3 ω _
  have h2 := h1.trans (positiveCoherentChartMap_eq_firstPower normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
    CW.toAmbient_iSup c.generators _ ω)
  have htr : ∀ (u : Fin 3 → Sec normalBase W) (hu : u = t)
      (hu_sup : W ⊓ U_C = ⨆ i, basicOpenFam normalBase u i),
      principalToCoherentTwo normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
        CW.toAmbient_iSup u hu_sup 6 (threeFirstPowerClass normalBase u ω) =
      principalToCoherentTwo normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
        CW.toAmbient_iSup t ht 6 (threeFirstPowerClass normalBase t ω) := by
    intro u hu; subst hu; intro _; rfl
  exact h2.trans (htr c.generators hgen _)

end CurveChartLift

section GluedOverlapAndSeal

open QcrTraceForm QcrTraceFormInstance QcrGysinBTDivisorNormClose.PrincipalGeometry

attribute [local implicit_reducible] normalBase
attribute [local irreducible] Sec.algebra deRhamMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing
attribute [local instance 2000] formsGroup formsModule formsKModule
  cohomGroup cohomMonoid cohomModule

private theorem regularImmersionTheta_comp_eq_det {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] {r : ℕ} (f : Fin r → A) (α : Fin r → Fin r) (u : Fin r → Aˣ)
    (hu : ∀ i, (u i : A) = f (α i)) :
    regularImmersionTheta (K := K) u =
      ((((1 : Matrix (Fin r) (Fin r) A).submatrix α id).det) *
        ∏ i, Ring.inverse (f (α i))) • QcrGysinBTCoherentRow.normalWedge f := by
  rw [regularImmersionTheta_eq]
  have hinv : ∀ i, (↑((u i)⁻¹) : A) = Ring.inverse (f (α i)) := fun i ↦ by
    rw [← hu i, Ring.inverse_unit]
  by_cases h : Function.Injective α
  · let σ : Equiv.Perm (Fin r) := Equiv.ofBijective α (Finite.injective_iff_bijective.mp h)
    have hdet : ((1 : Matrix (Fin r) (Fin r) A).submatrix α id).det = (Equiv.Perm.sign σ : A) := by
      change ((1 : Matrix (Fin r) (Fin r) A).submatrix σ id).det = _
      rw [Matrix.det_permute σ (1 : Matrix (Fin r) (Fin r) A), Matrix.det_one, mul_one]
    have hD : (fun i ↦ KaehlerDifferential.D K A (u i : A)) =
        (fun i ↦ KaehlerDifferential.D K A (f i)) ∘ σ :=
      funext fun i ↦ congrArg (KaehlerDifferential.D K A) (hu i)
    have hprod : (∏ i : Fin r, (↑((u i)⁻¹) : A)) = ∏ i : Fin r, Ring.inverse (f (α i)) :=
      Finset.prod_congr rfl fun i _ ↦ hinv i
    rw [hD, hprod, hdet]
    have hperm : exteriorPower.ιMulti A r ((fun i ↦ KaehlerDifferential.D K A (f i)) ∘ σ) =
        (Equiv.Perm.sign σ : ℤ) • QcrGysinBTCoherentRow.normalWedge f :=
      AlternatingMap.map_perm (exteriorPower.ιMulti A r)
        (fun i ↦ KaehlerDifferential.D K A (f i)) σ
    rw [hperm, smul_comm, ← Int.cast_smul_eq_zsmul A (Equiv.Perm.sign σ), smul_smul]
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp h
    have hLHS : exteriorPower.ιMulti A r (fun k ↦ KaehlerDifferential.D K A (u k : A)) = 0 :=
      AlternatingMap.map_eq_zero_of_eq (exteriorPower.ιMulti A r) _
        (congrArg (KaehlerDifferential.D K A) (by rw [hu i, hu j, hij])) hne
    have hRHS : ((1 : Matrix (Fin r) (Fin r) A).submatrix α id).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun k ↦ by
        rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hij])
    rw [hLHS, hRHS, smul_zero, zero_mul, zero_smul]

private theorem principalCechToFraction_firstPower {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} (hW : IsAffineOpen W)
    {c : ℕ} (t : Fin (c + 2) → Sec s W) (p : ℕ) (ω : deRhamSec s W p) :
    principalCechToFraction s hW t p
        ((cechCohomComplex s (basicOpenFam s t) p).mkH (Int.ofNat (c + 1))
          (QcrGysinBTMatrixUnionDet.firstPowerCechCochain s t ω)
          (QcrGysinBTMatrixUnionDet.firstPowerCechCochain_closed s t ω)) =
      genFrac ω t := by
  let hI := opensInter_le_of_le (basicOpenFam_le s t) (ordRefl (c + 2))
  let F := (locSubMapK (K := K) t
    (Finset.subset_univ (ordFinset (ordRefl (c + 2))))).comp
      (localizationToIntersection s hW t (ordRefl (c + 2))).symm.toAlgHom
  have hbase (a : Sec s W) : F (secRes s hI a) = algebraMap (Sec s W) _ a :=
    localizationToIntersection_symm_secRes s hW t (ordRefl (c + 2)) a
  have hinv : F (∏ i, Ring.inverse (secRes s hI (t i))) =
      IsLocalization.Away.invSelf (∏ i, t i) (S := LocFull (Sec s W) t) := by
    apply (IsLocalization.Away.algebraMap_isUnit (∏ i, t i) (S := LocFull (Sec s W) t)).mul_left_cancel
    rw [IsLocalization.Away.mul_invSelf, ← hbase, ← map_mul, map_prod, ← Finset.prod_mul_distrib]
    exact (congrArg F (Finset.prod_eq_one fun i _ ↦
      Ring.mul_inverse_cancel _ (isUnit_secRes_opensInter_basicOpen s t (ordRefl (c + 2)) i))).trans
      (map_one F)
  have hfid : QcrGysinBTMatrixUnionDet.firstPowerCechCochain s t ω (ordRefl (c + 2)) =
      (∏ i, Ring.inverse (secRes s hI (t i))) • deRhamSecRes s hI p ω := by
    change (secRes s hI (((1 : Matrix (Fin (c + 2)) (Fin (c + 2)) (Sec s W)).submatrix id id).det) *
        ∏ i, Ring.inverse (secRes s hI (t i))) • deRhamSecRes s hI p ω = _
    rw [Matrix.submatrix_id_id, Matrix.det_one, map_one, one_mul]
  change coherentQuotient t p
    (deRhamMap (locSubMapK t (Finset.subset_univ (ordFinset (ordRefl (c + 2))))) p
      (deRhamMap (localizationToIntersection s hW t (ordRefl (c + 2))).symm.toAlgHom p
        (QcrGysinBTMatrixUnionDet.firstPowerCechCochain s t ω (ordRefl (c + 2))))) = _
  rw [← deRhamMap_comp_apply]
  change coherentQuotient t p
    (deRhamMap F p (QcrGysinBTMatrixUnionDet.firstPowerCechCochain s t ω (ordRefl (c + 2)))) = _
  rw [hfid, deRhamMap_smul, hinv]
  have hcomp : F.comp (secRes s hI) = IsScalarTower.toAlgHom K (Sec s W) (LocFull (Sec s W) t) :=
    AlgHom.ext hbase
  change coherentQuotient t p (IsLocalization.Away.invSelf (∏ i, t i) •
    deRhamMap F p (deRhamMap (secRes s hI) p ω)) = _
  rw [← deRhamMap_comp_apply, hcomp, ← deRhamModuleBaseChange_tmul]
  change (coherentFractionEquiv t p).symm ((coherentFractionEquiv t p) (genFrac ω t)) = _
  exact (coherentFractionEquiv t p).symm_apply_apply _

private def pureDoubleCechTransposeIso {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p : ℕ) :
    KBicomplexHom (pureDoubleCech s V D p) (pureDoubleCech s D V p).transpose where
  map a b :=
    { toFun := fun c β α ↦ deRhamSecRes s (inf_comm (opensInter D β) (opensInter V α)).le p (c α β)
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun r _ ↦ funext fun _ ↦ funext fun _ ↦ map_smul (deRhamSecRes s _ p) r _ }
  commH a b c := by
    funext β α
    exact map_altSum (deRhamSecRes s _ p) _ _ fun j ↦ by
      change deRhamSecRes s _ p (deRhamSecRes s _ p (c _ _)) =
        deRhamSecRes s _ p (deRhamSecRes s _ p (c _ _))
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  commV a b c := by
    funext β α
    exact map_altSum (deRhamSecRes s _ p) _ _ fun i ↦ by
      change deRhamSecRes s _ p (deRhamSecRes s _ p (c _ _)) =
        deRhamSecRes s _ p (deRhamSecRes s _ p (c _ _))
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

private def pureDoubleCechSwap {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p : ℕ) :
    KChainMap (pureDoubleCech s V D p).tot (pureDoubleCech s D V p).tot :=
  (pureDoubleCech s D V p).transpose.totTransposeMap.comp
    (pureDoubleCechTransposeIso s V D p).totMap

private theorem pureDoubleCechSwap_comp_col {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p : ℕ) :
    (pureDoubleCechSwap s V D p).comp (pureDoubleCechColMap s V D p) =
      pureDoubleCechRowMap s D V p := by
  apply KChainMap.ext; intro d
  cases d with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat n =>
    apply LinearMap.ext; intro c; funext a b h β α
    cases a with
    | zero =>
      have hb : b = n := by have := h.down; omega
      subst hb
      change (-1 : ℤ) ^ (0 * b) • deRhamSecRes s _ p (deRhamSecRes s inf_le_left p (c α)) =
        (-1 : ℤ) ^ (0 * b) • deRhamSecRes s inf_le_right p (c α)
      rw [deRhamSecRes_comp_apply]
    | succ a' =>
      change (-1 : ℤ) ^ ((a' + 1) * b) • deRhamSecRes s _ p 0 =
        (-1 : ℤ) ^ ((a' + 1) * b) • (0 : deRhamSec s _ p)
      rw [map_zero]

private theorem pureDoubleCechSwap_comp_row {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p : ℕ) :
    (pureDoubleCechSwap s V D p).comp (pureDoubleCechRowMap s V D p) =
      pureDoubleCechColMap s D V p := by
  apply KChainMap.ext; intro d
  cases d with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat n =>
    apply LinearMap.ext; intro c; funext a b h β α
    cases b with
    | zero =>
      have ha : a = n := by have := h.down; omega
      subst ha
      change (-1 : ℤ) ^ (a * 0) • deRhamSecRes s _ p ((-1 : ℤ) ^ (0 * a) • deRhamSecRes s inf_le_right p (c β)) =
        deRhamSecRes s inf_le_left p (c β)
      rw [Nat.zero_mul, Nat.mul_zero, pow_zero, one_zsmul, one_zsmul, deRhamSecRes_comp_apply]
    | succ b' =>
      change (-1 : ℤ) ^ (a * (b' + 1)) • deRhamSecRes s _ p ((-1 : ℤ) ^ ((b' + 1) * a) • 0) =
        (0 : deRhamSec s _ p)
      rw [smul_zero, map_zero, smul_zero]

private theorem coefficientCoverEquiv_inv_apply {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ j, IsAffineOpen (D j))
    (hcov : ⨆ i, V i = ⨆ j, D j) (p : ℕ) (n : ℤ)
    (x : (cechCohomComplex s V p).H n) :
    coefficientCoverEquiv s D V hD hV hcov.symm p n
        (coefficientCoverEquiv s V D hV hD hcov p n x) = x := by
  apply (commonCoverRow_isQuasiIso s D V hD hV hcov.symm p n).1
  rw [coefficientCoverEquiv_common]
  have hrow := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH n) (pureDoubleCechSwap_comp_row s V D p))
    (coefficientCoverEquiv s V D hV hD hcov p n x)
  have hcol := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH n) (pureDoubleCechSwap_comp_col s V D p)) x
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hrow hcol
  rw [← hrow, coefficientCoverEquiv_common, hcol]

attribute [local irreducible] KChainMap.mapH coefficientCoverEquiv coherentOpenRestriction
  principalCechToFraction coherentDivisorBoundary genFracMap chartEnlarge chartBack
  chartFractionPullback chartNormal chartNormalCech
attribute [local irreducible] formalRefinementDenominator refinementPolynomialGenerators

private theorem chart_W_le_smooth (a : SmoothIncidenceChart) :
    W (chartDenominator a) ≤ smoothAmbientOpen 0 a.i a.j a.hij a.r a.hr a.v := by
  have hW : W (chartDenominator a) =
      normalizationMap ''ᵁ (ambientProjectionChart 0).basicOpen
        (overlapPolynomialSections
          (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)) := by
    rw [Scheme.image_basicOpen]
    exact congrArg ambientXL.basicOpen
      (congrArg ((normalizationMap.appIso normalizationOverlap).inv.hom)
        (overlapChartSections_polynomial
          (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)))
  have hb : (ambientProjectionChart 0).basicOpen
      (overlapPolynomialSections (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)) =
        normalizationOverlap ⊓ (ambientProjectionChart 0).basicOpen
          (ambientPolynomialMap 0 (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)) :=
    (ambientProjectionChart 0).basicOpen_res _ (homOfLE le_top).op
  have hrange : (smoothAmbientToNormalization 0 a.i a.j a.hij a.r a.hr a.v).opensRange =
      (ambientProjectionChart 0).basicOpen
        (ambientPolynomialMap 0 (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)) := by
    let A := AmbientChartRing 0
    let B := SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v
    let d := ambientPolynomialMap 0 (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)
    let : IsLocalization.Away d B := smoothAmbient_isLocalization 0 a.i a.j a.hij a.r a.hr a.v
    let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
      IsOpenImmersion.of_isLocalization (R := A) (S := B) d
    have hr : (Spec.map (CommRingCat.ofHom (algebraMap A B))).opensRange =
        PrimeSpectrum.basicOpen d := by
      apply TopologicalSpace.Opens.ext
      exact PrimeSpectrum.localization_away_comap_range B d
    simp only [smoothAmbientToNormalization, Scheme.Hom.opensRange_comp, hr]
    exact (Scheme.Hom.inv_image (Scheme.isoSpec (ambientProjectionChart 0))
      (PrimeSpectrum.basicOpen d)).trans
        (Scheme.toSpecΓ_preimage_basicOpen (ambientProjectionChart 0) d)
  rw [hW, hb]
  change normalizationMap ''ᵁ _ ≤
    (smoothAmbientChart 0 a.i a.j a.hij a.r a.hr a.v).opensRange
  simp only [smoothAmbientChart_eq_normalization, Scheme.Hom.opensRange_comp, hrange]
  exact normalizationMap.image_mono inf_le_right

private theorem overlapDenominatorChart_gen_pullback (a : SmoothIncidenceChart) (k : Fin 3) :
    ((smoothAmbientChart 0 a.i a.j a.hij a.r a.hr a.v).appLE
        (W (chartDenominator a))
        ((smoothAmbientChart 0 a.i a.j a.hij a.r a.hr a.v) ⁻¹ᵁ W (chartDenominator a)) le_rfl).hom
      (secToΓ sAmbientXL (W (chartDenominator a)) ((overlapDenominatorChart a).generators k)) =
      ((Spec (CommRingCat.of (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v))).presheaf.map
        (homOfLE (le_top : (smoothAmbientChart 0 a.i a.j a.hij a.r a.hr a.v) ⁻¹ᵁ W (chartDenominator a) ≤ ⊤)).op).hom
        ((Scheme.ΓSpecIso _).inv.hom
          (algebraMap (AmbientChartRing 0) (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v)
            (ambientPolynomialMap 0 (refinementPolynomialGenerators a.i a.j a.hij a.r a.hr k)))) := by
  let g := smoothAmbientChart 0 a.i a.j a.hij a.r a.hr a.v
  let p := refinementPolynomialGenerators a.i a.j a.hij a.r a.hr k
  have hW_le : W (chartDenominator a) ≤ g.opensRange := chart_W_le_smooth a
  change (ambientXL.presheaf.map (homOfLE hW_le).op ≫
      g.appLE (W (chartDenominator a)) (g ⁻¹ᵁ W (chartDenominator a)) le_rfl).hom
      (secToΓ sAmbientXL (smoothAmbientOpen 0 a.i a.j a.hij a.r a.hr a.v)
        (smoothAmbientSecGenerators 0 a.i a.j a.hij a.r a.hr a.v k)) = _
  rw [Scheme.Hom.map_appLE]
  have hfac : g.appLE g.opensRange (g ⁻¹ᵁ W (chartDenominator a)) (g.preimage_mono hW_le) =
      g.appLE g.opensRange ⊤ (fun x _ ↦ ⟨x, rfl⟩) ≫
        (Spec (CommRingCat.of (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v))).presheaf.map
          (homOfLE le_top).op :=
    (Scheme.Hom.appLE_map g (show (⊤ : (Spec _).Opens) ≤ g ⁻¹ᵁ g.opensRange from fun x _ ↦ ⟨x, rfl⟩)
      (homOfLE (le_top : g ⁻¹ᵁ W (chartDenominator a) ≤ ⊤)).op).symm
  rw [hfac]
  change ((Spec _).presheaf.map (homOfLE le_top).op).hom
    ((g.appLE g.opensRange ⊤ (fun x _ ↦ ⟨x, rfl⟩)).hom
      (secToΓ sAmbientXL (smoothAmbientOpen 0 a.i a.j a.hij a.r a.hr a.v)
        ((smoothAmbientSecEquiv 0 a.i a.j a.hij a.r a.hr a.v).symm
          (smoothAmbientGenerators 0 a.i a.j a.hij a.r a.hr a.v k)))) = _
  congr 1
  have hev : (g.appLE g.opensRange ⊤ (fun x _ ↦ ⟨x, rfl⟩)).hom
      (secToΓ sAmbientXL (smoothAmbientOpen 0 a.i a.j a.hij a.r a.hr a.v)
        ((smoothAmbientSecEquiv 0 a.i a.j a.hij a.r a.hr a.v).symm
          (smoothAmbientGenerators 0 a.i a.j a.hij a.r a.hr a.v k))) =
      (Scheme.ΓSpecIso _).inv.hom (smoothAmbientGenerators 0 a.i a.j a.hij a.r a.hr a.v k) := by
    have h := (secEquivOfAffineChart_apply sAmbientXL g
      (smoothAmbientChart_comp_structure 0 a.i a.j a.hij a.r a.hr a.v) _).symm.trans
      ((smoothAmbientSecEquiv 0 a.i a.j a.hij a.r a.hr a.v).apply_symm_apply
        (smoothAmbientGenerators 0 a.i a.j a.hij a.r a.hr a.v k))
    have h' := congrArg (Scheme.ΓSpecIso _).inv.hom h
    exact (congrArg (fun φ : Γ(Spec (CommRingCat.of (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v)), ⊤) ⟶ _ ↦
      φ.hom ((g.appLE g.opensRange ⊤ (fun x _ ↦ ⟨x, rfl⟩)).hom _))
      (Scheme.ΓSpecIso _).hom_inv_id).symm.trans h'
  rw [hev]
  congr 1
  change algebraMap (AmbientRefinementRing 0 a.i a.j a.r)
      (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v)
      (ambientRefinementGenerators 0 a.i a.j a.hij a.r a.hr k) = _
  rw [← refinementPolynomialGenerators_map 0 a.i a.j a.hij a.r a.hr k]
  exact (IsScalarTower.algebraMap_apply (AmbientChartRing 0)
    (AmbientRefinementRing 0 a.i a.j a.r)
    (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v) (ambientPolynomialMap 0 p)).symm

private theorem chartThree_pullback (a : SmoothIncidenceChart) (k : Fin 3) :
    ((smoothAmbientChart 0 a.i a.j a.hij a.r a.hr a.v).appLE
        (W (chartDenominator a))
        ((smoothAmbientChart 0 a.i a.j a.hij a.r a.hr a.v) ⁻¹ᵁ W (chartDenominator a)) le_rfl).hom
      (secToΓ sAmbientXL (W (chartDenominator a))
        (overlapOn (W_le_overlap (chartDenominator a))
          (overlapPolynomialMap (refinementPolynomialGenerators a.i a.j a.hij a.r a.hr k)))) =
      ((Spec (CommRingCat.of (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v))).presheaf.map
        (homOfLE (le_top : (smoothAmbientChart 0 a.i a.j a.hij a.r a.hr a.v) ⁻¹ᵁ W (chartDenominator a) ≤ ⊤)).op).hom
        ((Scheme.ΓSpecIso _).inv.hom
          (algebraMap (AmbientChartRing 0) (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v)
            (ambientPolynomialMap 0 (refinementPolynomialGenerators a.i a.j a.hij a.r a.hr k)))) := by
  let g := smoothAmbientChart 0 a.i a.j a.hij a.r a.hr a.v
  let p := refinementPolynomialGenerators a.i a.j a.hij a.r a.hr k
  have hsub : W (chartDenominator a) ≤ normalizationMap ''ᵁ normalizationOverlap :=
    (W_le_overlap (chartDenominator a)).trans normalizationOverlap_image_eq.ge
  have hle_norm : g ⁻¹ᵁ W (chartDenominator a) ≤
      (smoothAmbientToNormalization 0 a.i a.j a.hij a.r a.hr a.v) ⁻¹ᵁ normalizationOverlap := by
    intro x hx
    have hx' : (smoothAmbientToNormalization 0 a.i a.j a.hij a.r a.hr a.v ≫ normalizationMap) x ∈
        normalizationMap ''ᵁ normalizationOverlap := by
      rw [← smoothAmbientChart_eq_normalization]; exact hsub hx
    obtain ⟨y, hy, hyx⟩ := hx'
    have hy_eq : y = smoothAmbientToNormalization 0 a.i a.j a.hij a.r a.hr a.v x :=
      normalizationMap.isOpenEmbedding.injective hyx
    change smoothAmbientToNormalization 0 a.i a.j a.hij a.r a.hr a.v x ∈ normalizationOverlap
    rw [← hy_eq]; exact hy
  change (ambientXL.presheaf.map (homOfLE hsub).op ≫
      g.appLE (W (chartDenominator a)) (g ⁻¹ᵁ W (chartDenominator a)) le_rfl).hom
      (((normalizationMap.appIso normalizationOverlap).inv).hom
        (overlapChartSections (overlapPolynomialMap p))) = _
  rw [overlapChartSections_polynomial, Scheme.Hom.map_appLE,
    KunnethPullbackAux.appLE_eq_of_eq (smoothAmbientChart_eq_normalization 0 a.i a.j a.hij a.r a.hr a.v) _ _ _,
    ← Scheme.Hom.appLE_comp_appLE (smoothAmbientToNormalization 0 a.i a.j a.hij a.r a.hr a.v)
      normalizationMap (normalizationMap ''ᵁ normalizationOverlap) normalizationOverlap _
      (normalizationMap.preimage_image_eq normalizationOverlap).ge hle_norm]
  change ((smoothAmbientToNormalization 0 a.i a.j a.hij a.r a.hr a.v).appLE normalizationOverlap _ hle_norm).hom
    (((normalizationMap.appIso normalizationOverlap).inv ≫
      normalizationMap.appLE (normalizationMap ''ᵁ normalizationOverlap) normalizationOverlap _).hom
      (overlapPolynomialSections p)) = _
  rw [normalizationMap_appIso_inv_appLE]
  change (((ambientProjectionChart 0).presheaf.map (homOfLE (le_top : normalizationOverlap ≤ ⊤)).op ≫
      (smoothAmbientToNormalization 0 a.i a.j a.hij a.r a.hr a.v).appLE normalizationOverlap _ hle_norm)).hom
      (ambientPolynomialMap 0 p) = _
  rw [Scheme.Hom.map_appLE]
  have htop : (smoothAmbientToNormalization 0 a.i a.j a.hij a.r a.hr a.v).appLE ⊤
        (g ⁻¹ᵁ W (chartDenominator a)) (le_preimage_top _ _) =
      (smoothAmbientToNormalization 0 a.i a.j a.hij a.r a.hr a.v).appTop ≫
        (Spec (CommRingCat.of (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v))).presheaf.map
          (homOfLE (le_top : g ⁻¹ᵁ W (chartDenominator a) ≤ ⊤)).op := by
    rw [appTop_eq_appLE, Scheme.Hom.appLE_map]
  rw [htop]
  change ((Spec _).presheaf.map (homOfLE le_top).op).hom
    (((smoothAmbientToNormalization 0 a.i a.j a.hij a.r a.hr a.v).appTop).hom
      (ambientPolynomialMap 0 p)) = _
  congr 1
  change ((Scheme.isoSpec (ambientProjectionChart 0)).inv.appTop ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (AmbientChartRing 0)
        (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v)))).appTop).hom
      (ambientPolynomialMap 0 p) = _
  have hiso_inv : (Scheme.isoSpec (ambientProjectionChart 0)).inv.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (AmbientChartRing 0))).inv := by
    apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (AmbientChartRing 0))).hom).mp
    rw [Iso.hom_inv_id]
    change (Scheme.ΓSpecIso Γ(ambientProjectionChart 0, ⊤)).hom ≫
        (Scheme.isoSpec (ambientProjectionChart 0)).inv.appTop = _
    rw [← Scheme.toSpecΓ_appTop]
    exact (Scheme.Hom.comp_appTop (Scheme.isoSpec (ambientProjectionChart 0)).inv
      (Scheme.isoSpec (ambientProjectionChart 0)).hom).symm.trans (by rw [Iso.inv_hom_id]; rfl)
  have hnat : (Scheme.ΓSpecIso (CommRingCat.of (AmbientChartRing 0))).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (AmbientChartRing 0)
        (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v)))).appTop =
      CommRingCat.ofHom (algebraMap (AmbientChartRing 0)
        (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (SmoothAmbientRefinementRing 0 a.i a.j a.hij a.r a.hr a.v))).inv := by
    apply (cancel_mono (Scheme.ΓSpecIso _).hom).mp
    rw [Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hiso_inv, hnat]; rfl

private theorem overlapDenominatorChart_generators_eq_chartThree (a : SmoothIncidenceChart) :
    (overlapDenominatorChart a).generators = chartThree a le_rfl := by
  funext k
  let g := smoothAmbientChart 0 a.i a.j a.hij a.r a.hr a.v
  let p := refinementPolynomialGenerators a.i a.j a.hij a.r a.hr k
  have hchart_poly : chartNormalPolynomial a k.succ = overlapPolynomialMap p := rfl
  have hthree_eq : chartThree a le_rfl k =
      overlapOn (W_le_overlap (chartDenominator a)) (overlapPolynomialMap p) := by
    change chartToSections a le_rfl (chartNormals a k.succ) = _
    rw [chartNormals, chartToSections_algebraMap, hchart_poly]
  rw [hthree_eq]
  have hW_le : W (chartDenominator a) ≤ g.opensRange := chart_W_le_smooth a
  have hinj : Function.Injective (g.appLE (W (chartDenominator a)) (g ⁻¹ᵁ W (chartDenominator a)) le_rfl).hom := by
    have himg : g ''ᵁ (g ⁻¹ᵁ W (chartDenominator a)) = W (chartDenominator a) := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hW_le]
    exact (KunnethPullbackAux.bijective_appLE_of_eq g himg le_rfl).1
  apply (secToΓ sAmbientXL (W (chartDenominator a))).injective
  apply hinj
  exact (overlapDenominatorChart_gen_pullback a k).trans (chartThree_pullback a k).symm

attribute [local irreducible] chartNormals chartDenominator chartMatrix

private theorem gluedOverlap_restrict_firstPower (a : SmoothIncidenceChart)
    (θ : OverlapSource) (η : deRhamModule GenericField (SmoothIncidenceRing a) 3)
    (hη : deRhamMap (Ideal.Quotient.mkₐ GenericField
        (Ideal.span (Set.range (chartNormals a)))) 3 η =
      deRhamMap (chartCurveRestriction a) 3 θ) :
    coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap (chartDenominator a))
        (gluedOverlapNormalImage θ) =
      principalToCoherentTwo sAmbientXL CW.toAmbient CW.toAmbient_isAffine (W_isAffine _)
        CW.toAmbient_iSup (chartThree a le_rfl)
        ((inf_comm (W (chartDenominator a)) U_C).trans
          (curveComplement_eq_basicOpenSup_of_span (W (chartDenominator a)) (W_isAffine _)
            (chartThree a le_rfl) (chartThree_ideal a le_rfl (W_isAffine _)).symm)) 6
        (threeFirstPowerClass sAmbientXL (chartThree a le_rfl)
          (deRhamMap (chartToSectionsAlg a) 3 η)) := by
  let ηW := deRhamMap (chartToSectionsAlg a) 3 η
  let tW := chartThree a le_rfl
  let c := overlapDenominatorChart a
  have hgen : c.generators = tW := overlapDenominatorChart_generators_eq_chartThree a
  have halg_eq : (chartQuotientToCurve a).comp
        (Ideal.Quotient.mkₐ GenericField (Ideal.span (Set.range (chartNormals a)))) =
      (secPullback (f := iC) rfl (le_refl (iC ⁻¹ᵁ W (chartDenominator a)))).comp
        (chartToSectionsAlg a) :=
    AlgHom.ext fun _ ↦ rfl
  have hsrc : overlapSourceRestrict (W_le_overlap (chartDenominator a)) θ =
      deRhamMap (secPullback (f := iC) rfl (le_refl (iC ⁻¹ᵁ W (chartDenominator a)))) 3 ηW :=
    (chartQuotientToCurve_comp_restriction a θ).symm.trans
      ((congrArg (deRhamMap (chartQuotientToCurve a) 3) hη.symm).trans
        ((deRhamMap_comp_apply (chartQuotientToCurve a)
          (Ideal.Quotient.mkₐ GenericField (Ideal.span (Set.range (chartNormals a)))) 3 η).symm.trans
          ((congrArg (fun ψ ↦ deRhamMap ψ 3 η) halg_eq).trans
            (deRhamMap_comp_apply (secPullback (f := iC) rfl (le_refl _))
              (chartToSectionsAlg a) 3 η))))
  exact (gluedOverlapNormalImage_restrict_chart_map a θ).trans
    ((congrArg (curveChartNormalMap c 3) hsrc).trans
      (chartLift_firstPower c tW hgen _ ηW))

private theorem firstPowerEntry_pullback_eq_wedge {K A B E : Type}
    [CommRing K] [CommRing A] [CommRing B] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra K E]
    {r q : ℕ} (t : Fin r → A) (α : Fin r → Fin r)
    (res : A →ₐ[K] B) (pull : B →ₐ[K] E) (φ : A →ₐ[K] E) (hcomp : pull.comp res = φ)
    (hu : ∀ j : Fin r, IsUnit (res (t (α j))))
    (u : Fin r → Eˣ) (hu_eq : ∀ j : Fin r, (u j : E) = φ (t (α j)))
    (η : deRhamModule K A q) (ηE : deRhamModule K E q) (hη : deRhamMap φ q η = ηE) :
    deRhamMap pull (r + q)
        (((res (((1 : Matrix (Fin r) (Fin r) A).submatrix α id).det) *
          ∏ j, Ring.inverse (res (t (α j)))) •
          deRhamMap res (r + q)
            (deRhamWedge K A r q (QcrGysinBTCoherentRow.normalWedge t) η))) =
      deRhamWedge K E r q (regularImmersionTheta (K := K) u) ηE := by
  rw [deRhamMap_smul, map_mul, map_prod, ← deRhamMap_comp_apply]
  simp_rw [(hu _).map_ringInverse pull]
  have hφ : ∀ x, pull (res x) = φ x := fun x ↦ AlgHom.congr_fun hcomp x
  rw [hcomp, hφ, deRhamMap_wedge]
  simp_rw [hφ]
  have hdet : φ (((1 : Matrix (Fin r) (Fin r) A).submatrix α id).det) =
      ((1 : Matrix (Fin r) (Fin r) E).submatrix α id).det := by
    change φ.toRingHom (((1 : Matrix (Fin r) (Fin r) A).submatrix α id).det) = _
    rw [RingHom.map_det]
    congr 1; ext j l; simp [Matrix.submatrix_apply, Matrix.one_apply]
  have hnw : deRhamMap φ r (QcrGysinBTCoherentRow.normalWedge t) =
      QcrGysinBTCoherentRow.normalWedge (φ ∘ t) := by
    unfold QcrGysinBTCoherentRow.normalWedge
    rw [deRhamMap_ιMulti]
    congr 1; funext j; exact kaehlerMap_D φ (t j)
  rw [hdet, hnw, hη, ← LinearMap.smul_apply, ← LinearMap.map_smul]
  exact congrArg (fun x ↦ deRhamWedge K E r q x ηE)
    (regularImmersionTheta_comp_eq_det (φ ∘ t) α u hu_eq).symm

private theorem firstPowerEntry_pullback_eq_map_wedge {K A B C E : Type}
    [CommRing K] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K E]
    {r q : ℕ} (t : Fin r → A) (α : Fin r → Fin r)
    (res : A →ₐ[K] B) (pull : B →ₐ[K] E) (φ : A →ₐ[K] E) (hcomp : pull.comp res = φ)
    (hu : ∀ j : Fin r, IsUnit (res (t (α j))))
    (ψ : C →ₐ[K] E) (u' : Fin r → Cˣ) (hu_eq : ∀ j : Fin r, ψ (u' j : C) = φ (t (α j)))
    (η : deRhamModule K A q) (ηC : deRhamModule K C q) (hη : deRhamMap φ q η = deRhamMap ψ q ηC) :
    deRhamMap pull (r + q)
        (((res (((1 : Matrix (Fin r) (Fin r) A).submatrix α id).det) *
          ∏ j, Ring.inverse (res (t (α j)))) •
          deRhamMap res (r + q)
            (deRhamWedge K A r q (QcrGysinBTCoherentRow.normalWedge t) η))) =
      deRhamMap ψ (r + q)
        (deRhamWedge K C r q (regularImmersionTheta (K := K) u') ηC) := by
  refine Eq.trans ?_ (deRhamMap_wedge ψ r q (regularImmersionTheta (K := K) u') ηC).symm
  rw [regularImmersionTheta_map ψ u']
  exact firstPowerEntry_pullback_eq_wedge t α res pull φ hcomp hu
    (fun j ↦ Units.map ψ.toMonoidHom (u' j)) hu_eq η (deRhamMap ψ q ηC) hη

private theorem principalThreeNormalLogLift_dV {K : Type} [Field K] [CharZero K] {M U Z : Scheme}
    [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
    {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ M} {i : Z ⟶ M} {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
    (D : SmoothDivisorData hj hi) (a : Fin D.covM.m → Sec sM ⊤)
    (ha : ∀ k, IsUnit (secRes sM (le_top : D.covM.open_ k ≤ ⊤) (a k)))
    (e : Fin 4 ≃ Fin D.covM.m) (θ : deRhamSec sM ⊤ 3)
    (u : (Sec sU ⊤)ˣ)
    (heq : ∀ {q : ℕ} (α : Fin (q + 1) → Fin D.covM.m), D.t α = secRes sM le_top (a (e 0)))
    (hu : (u : Sec sU ⊤) = secPullback hj (le_preimage_top j ⊤) (a (e 0))) :
    (regularLogColumn D 7).f 3 (principalNormalCupCochain D a ha θ) =
      D.logBicomplex.dV 7 2 (principalThreeNormalLogLift D a ha e θ) := by
  apply Subtype.ext
  have hl_val := principalThreeNormalLogLift_val D a ha e θ u heq hu
  have hdV := QcrGysinBTDivisorNorm.principalLogCupPrimitive_dV sU D.covU
    (fun k ↦ secPullback hj (le_preimage_top j ⊤) (a k))
    (principalOpenGenerators_isUnit D a ha) e u hu
    (formPullback (secPullback hj (le_preimage_top j ⊤)) 3 θ)
  exact (funext fun α ↦ principalNormalCupCochain_pullback D a ha θ α).trans
    (hdV.symm.trans (congrArg (cechDiff sU D.covU.open_ 7 2) hl_val).symm)

private theorem deRhamMap_normalWedge_wedge_comm {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (t : Fin 4 → A)
    (η : deRhamModule K A 3) :
    deRhamMap e.symm.toAlgHom 7
        (deRhamWedge K B 4 3 (QcrGysinBTCoherentRow.normalWedge (e ∘ t))
          (deRhamMap e.toAlgHom 3 η)) =
      deRhamWedge K A 3 4 η (QcrGysinBTCoherentGysin.normalWedge t) := by
  have hw := deRhamMap_wedge e.symm.toAlgHom 4 3 (QcrGysinBTCoherentRow.normalWedge (e ∘ t))
    (deRhamMap e.toAlgHom 3 η)
  have hη : deRhamMap e.symm.toAlgHom 3 (deRhamMap e.toAlgHom 3 η) = η := by
    rw [← deRhamMap_comp_apply]
    have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := AlgHom.ext e.symm_apply_apply
    rw [hid]
    exact LinearMap.congr_fun (deRhamMap_id 3) η
  have hnw : deRhamMap e.symm.toAlgHom 4 (QcrGysinBTCoherentRow.normalWedge (e ∘ t)) =
      exteriorPower.ιMulti A 4 (fun k ↦ KaehlerDifferential.D K A (t k)) := by
    unfold QcrGysinBTCoherentRow.normalWedge
    rw [deRhamMap_ιMulti]
    congr 1; funext k
    rw [kaehlerMap_D]
    exact congrArg (KaehlerDifferential.D K A) (e.symm_apply_apply (t k))
  refine hw.trans ?_
  rw [hη, hnw]
  exact QcrGysinBTCoherentGysin.four_wedge_three_comm
    (fun k ↦ KaehlerDifferential.D K A (t k)) η

-- Compact private definitions for the chart four-open divisor data on `a`
private abbrev chartThreeZ (a : SmoothIncidenceChart) : Fin 3 → Sec (sZ a) ⊤ :=
  regularImmersionPulledGenerators (show i a ≫ sM a = sZ a from rfl)
    (smoothChartThree (sM a) a (coordinates a))

private def chartFourGens (a : SmoothIncidenceChart) : Fin 4 → Sec ((chartW4 a).ι ≫ sM a) ⊤ :=
  principalComplementGenerators (sM a)
    (Fin.cons (smoothChartEquation (sM a) a (coordinates a))
      (smoothChartThree (sM a) a (coordinates a)))

private theorem chartFourGens_isUnit (a : SmoothIncidenceChart) (k : Fin 4) :
    IsUnit (secRes ((chartW4 a).ι ≫ sM a) (le_top : (chartD4 a).covM.open_ k ≤ ⊤)
      (chartFourGens a k)) :=
  principalComplementGenerators_isUnit (sM a) (hTop a)
    (Fin.cons (smoothChartEquation (sM a) a (coordinates a))
      (smoothChartThree (sM a) a (coordinates a))) k

private def chartFourLogLift (a : SmoothIncidenceChart) (ηM : deRhamSec (sM a) ⊤ 3) :
    (chartD4 a).logBicomplex.obj 7 2 :=
  principalFourOpenLogLift (sM a) (j a) (i a) rfl rfl (hTop a)
    (smoothChartEquation (sM a) a (coordinates a)) (QcrGysinBTOverlapChartClose.hf a)
    (QcrGysinBTOverlapChartClose.hideal a) (hopen a) (smoothChartThree (sM a) a (coordinates a)) ηM

private theorem chartD4InterLe (a : SmoothIncidenceChart) (α : Fin 3 → Fin 4) :
    (chartD4 a).covZ.inter α ≤
      (basicOpenCover (sZ a) (hTopZ a) (chartThreeZ a)).inter (threeNormalIndex ∘ α) :=
  principalFourOpenDivisorData_inter_le (sM a) (j a) (i a) rfl rfl (hTop a)
    (smoothChartEquation (sM a) a (coordinates a)) (QcrGysinBTOverlapChartClose.hf a)
    (QcrGysinBTOverlapChartClose.hideal a) (hopen a) (smoothChartThree (sM a) a (coordinates a))
    (hTopZ a) α

private def chartZCupCochain (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :
    cechObj ((chartV3 a).ι ≫ sZ a) (chartD4 a).covZ.open_ 6 2 :=
  fun α ↦ formRestriction ((chartV3 a).ι ≫ sZ a) (chartD4InterLe a α) 6
    (QcrGysinBTDivisorNorm.localThreeNormalCupCochain (sZ a) (hTopZ a) (chartThreeZ a)
      (formPullback (secPullback (f := i a) rfl (le_preimage_top (i a) ⊤)) 3
        (deRhamMap (coordinates a) 3 η))
      (threeNormalIndex ∘ α))

private def chartNormalWedgeM (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) : deRhamSec (sM a) ⊤ 7 :=
  deRhamWedge GenericField (Sec (sM a) ⊤) 4 3
    (QcrGysinBTCoherentRow.normalWedge (normals a)) (deRhamMap (coordinates a) 3 η)

private theorem chartW4_hle (a : SmoothIncidenceChart) (k : Fin 4) :
    (chartD4 a).covM.open_ k ≤ (chartW4 a).ι ⁻¹ᵁ basicOpenFam (sM a) (normals a) k :=
  chartW4_open_image a k ▸ ((chartW4 a).ι.preimage_image_eq _).ge

private theorem overlapToChartDivisorZ_gluedOverlap_cochain (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3)
    (hle_pull : ∀ k : Fin 4, (chartD4 a).covZ.open_ k ≤
      chartZMap a ⁻¹ᵁ basicOpenFam sAmbientXL (chartThree a le_rfl) (threeNormalIndex k)) :
    familyCechPullback (chartZMap_structure a) (basicOpenFam sAmbientXL (chartThree a le_rfl))
        (chartD4 a).covZ.open_ threeNormalIndex hle_pull 6 2
        (QcrGysinBTMatrixUnionDet.firstPowerCechCochain sAmbientXL (chartThree a le_rfl)
          (threeNormalWedge sAmbientXL (chartThree a le_rfl)
            (deRhamMap (chartToSectionsAlg a) 3 η))) =
      chartZCupCochain a η := by
  let ηM := deRhamMap (coordinates a) 3 η
  let ηZ := formPullback (secPullback (f := i a) rfl (le_preimage_top (i a) ⊤)) 3 ηM
  let ηW := deRhamMap (chartToSectionsAlg a) 3 η
  let tW := chartThree a le_rfl
  funext α
  let O := (chartD4 a).covZ.inter α
  let hO_le : O ≤ chartZMap a ⁻¹ᵁ W (chartDenominator a) :=
    opensInter_le_of_le
      (fun k ↦ (hle_pull k).trans ((chartZMap a).preimage_mono (basicOpenFam_le sAmbientXL tW (threeNormalIndex k)))) α
  let φ : Sec sAmbientXL (W (chartDenominator a)) →ₐ[GenericField] Sec ((chartV3 a).ι ≫ sZ a) O :=
    secPullback (chartZMap_structure a) hO_le
  have hη_eq : deRhamMap φ 3 ηW =
      formRestriction ((chartV3 a).ι ≫ sZ a) (chartD4InterLe a α) 3
        (deRhamSecRes ((chartV3 a).ι ≫ sZ a) le_top 3
          (deRhamMap (secPullback (f := (chartV3 a).ι) rfl (le_preimage_top _ ⊤)) 3 ηZ)) := by
    have hφ_comp : φ.comp (chartToSectionsAlg a) =
        (secRes ((chartV3 a).ι ≫ sZ a) (chartD4InterLe a α)).comp
          ((secRes ((chartV3 a).ι ≫ sZ a) le_top).comp
            ((secPullback (f := (chartV3 a).ι) rfl (le_preimage_top _ ⊤)).comp
              ((secPullback (f := i a) rfl (le_preimage_top (i a) ⊤)).comp (coordinates a)))) := by
      apply AlgHom.ext; intro r
      have hr : secPullback (chartZ_to_XL_structure a) (chartZ_to_XL_le_W a) (chartToSectionsAlg a r) =
          secPullback (f := i a) rfl (le_preimage_top (i a) ⊤) (coordinates a r) :=
        (chartCoordinates_pullback_eq_chartToSections a r).symm
      have hres2 : secRes ((chartV3 a).ι ≫ sZ a) (chartD4InterLe a α)
            (secRes ((chartV3 a).ι ≫ sZ a) le_top
              (secPullback (f := (chartV3 a).ι) rfl (le_preimage_top _ ⊤)
                (secPullback (f := i a) rfl (le_preimage_top (i a) ⊤) (coordinates a r)))) =
          secRes ((chartV3 a).ι ≫ sZ a) le_top
            (secPullback (f := (chartV3 a).ι) rfl (le_preimage_top _ ⊤)
              (secPullback (f := i a) rfl (le_preimage_top (i a) ⊤) (coordinates a r))) :=
        AlgHom.congr_fun (secRes_comp ((chartV3 a).ι ≫ sZ a) _ le_top) _
      exact (secRes_pullback_comp (f := (chartV3 a).ι) (g := chartZ_to_XL a)
          rfl (chartZ_to_XL_structure a) (chartZ_to_XL_le_W a) (le_preimage_top _ ⊤)
          le_top hO_le (chartToSectionsAlg a r)).trans
        ((congrArg (fun z ↦ secRes ((chartV3 a).ι ≫ sZ a) le_top
            (secPullback (f := (chartV3 a).ι) rfl (le_preimage_top _ ⊤) z)) hr).trans hres2.symm)
    exact deRhamMap_eq_of_comp5 _ _ _ _ _ _ _ hφ_comp 3 η
  have ht_eq : ∀ k : Fin 3,
      secRes ((chartV3 a).ι ≫ sZ a) (chartD4InterLe a α)
        (secRes ((chartV3 a).ι ≫ sZ a) le_top
          (secPullback (f := (chartV3 a).ι) rfl (le_preimage_top _ ⊤) (chartThreeZ a k))) = φ (tW k) := by
    intro k
    have hres2 : secRes ((chartV3 a).ι ≫ sZ a) (chartD4InterLe a α)
          (secRes ((chartV3 a).ι ≫ sZ a) le_top
            (secPullback (f := (chartV3 a).ι) rfl (le_preimage_top _ ⊤) (chartThreeZ a k))) =
        secRes ((chartV3 a).ι ≫ sZ a) le_top
          (secPullback (f := (chartV3 a).ι) rfl (le_preimage_top _ ⊤) (chartThreeZ a k)) :=
      AlgHom.congr_fun (secRes_comp ((chartV3 a).ι ≫ sZ a) _ le_top) _
    exact hres2.trans
      ((congrArg (fun z ↦ secRes ((chartV3 a).ι ≫ sZ a) le_top
          (secPullback (f := (chartV3 a).ι) rfl (le_preimage_top _ ⊤) z))
          (chartZ_pulledGenerators a k)).trans
        (secRes_pullback_comp (f := (chartV3 a).ι) (g := chartZ_to_XL a)
          rfl (chartZ_to_XL_structure a) (chartZ_to_XL_le_W a) (le_preimage_top _ ⊤)
          le_top hO_le (tW k)).symm)
  have hle_int : O ≤ chartZMap a ⁻¹ᵁ opensInter (basicOpenFam sAmbientXL tW) (threeNormalIndex ∘ α) :=
    fun z hz ↦ (mem_opensInter (basicOpenFam sAmbientXL tW) (threeNormalIndex ∘ α) (chartZMap a z)).mpr fun k ↦
      hle_pull (α k) ((mem_opensInter (chartD4 a).covZ.open_ α z).mp hz k)
  have hcomp_φ : (secPullback (chartZMap_structure a) hle_int).comp
      (secRes sAmbientXL (opensInter_le_of_le (basicOpenFam_le sAmbientXL tW) (threeNormalIndex ∘ α))) = φ :=
    secPullback_comp_secRes (chartZMap_structure a)
      (opensInter_le_of_le (basicOpenFam_le sAmbientXL tW) (threeNormalIndex ∘ α)) hle_int hO_le
  exact firstPowerEntry_pullback_eq_map_wedge tW (threeNormalIndex ∘ α)
    (secRes sAmbientXL (opensInter_le_of_le (basicOpenFam_le sAmbientXL tW) (threeNormalIndex ∘ α)))
    (secPullback (chartZMap_structure a) hle_int) φ hcomp_φ
    (fun j ↦ isUnit_secRes_opensInter_basicOpen sAmbientXL tW (threeNormalIndex ∘ α) j)
    (secRes ((chartV3 a).ι ≫ sZ a) (chartD4InterLe a α))
    (logarithmicCechUnit ((chartV3 a).ι ≫ sZ a) (basicOpenCover (sZ a) (hTopZ a) (chartThreeZ a))
      (principalComplementGenerators (sZ a) (chartThreeZ a))
      (principalComplementGenerators_isUnit (sZ a) (hTopZ a) (chartThreeZ a)) (threeNormalIndex ∘ α))
    (fun j ↦ (congrArg (secRes ((chartV3 a).ι ≫ sZ a) _) (logarithmicCechUnit_val _ _ _ _ _ j)).trans
      (ht_eq (threeNormalIndex (α j))))
    ηW
    (deRhamSecRes ((chartV3 a).ι ≫ sZ a) le_top 3
      (deRhamMap (secPullback (f := (chartV3 a).ι) rfl (le_preimage_top _ ⊤)) 3 ηZ))
    hη_eq

private theorem overlapToChartDivisorZ_gluedOverlap (a : SmoothIncidenceChart)
    (θ : OverlapSource) (η : deRhamModule GenericField (SmoothIncidenceRing a) 3)
    (hη : deRhamMap (Ideal.Quotient.mkₐ GenericField
        (Ideal.span (Set.range (chartNormals a)))) 3 η =
      deRhamMap (chartCurveRestriction a) 3 θ) :
    ∃ hz : cechDiff ((chartV3 a).ι ≫ sZ a) (chartD4 a).covZ.open_ 6 2 (chartZCupCochain a η) = 0,
      overlapToChartDivisorZ a (gluedOverlapNormalImage θ) =
        (cechFormComplex ((chartV3 a).ι ≫ sZ a) (chartD4 a).covZ 6).mkH 2
          (chartZCupCochain a η) hz := by
  let ηW := deRhamMap (chartToSectionsAlg a) 3 η
  let tW := chartThree a le_rfl
  have hres := gluedOverlap_restrict_firstPower a θ η hη
  have href_Z : ∀ k : Fin 4, chartZBoundaryFam a k ≤ basicOpenFam sAmbientXL tW (threeNormalIndex k) := by
    intro k
    have hV3_ref := principalFourOpenDivisorData_refines (sM a) (j a) (i a) rfl rfl (hTop a)
      (smoothChartEquation (sM a) a (coordinates a)) (QcrGysinBTOverlapChartClose.hf a)
      (QcrGysinBTOverlapChartClose.hideal a) (hopen a) (smoothChartThree (sM a) a (coordinates a)) (hTopZ a) k
    refine ((chartZMap a).image_mono hV3_ref).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' : (chartV3 a).ι z ∈ (Z a).basicOpen (secToΓ (sZ a) ⊤ (chartThreeZ a (threeNormalIndex k))) := hz
    rw [chartThreeZ, chartZ_pulledGenerators a (threeNormalIndex k), secToΓ_pullback,
      Scheme.basicOpen_appLE, top_inf_eq] at hz'
    exact hz'
  have hW_sup : W (chartDenominator a) ⊓ U_C = ⨆ i, basicOpenFam sAmbientXL tW i :=
    (inf_comm (W (chartDenominator a)) U_C).trans
      (curveComplement_eq_basicOpenSup_of_span (W (chartDenominator a)) (W_isAffine _) tW
        (chartThree_ideal a le_rfl (W_isAffine _)).symm)
  have hU_tW : ⨆ i, fixedFamily CW.toAmbient (W (chartDenominator a)) i = ⨆ j, basicOpenFam sAmbientXL tW j :=
    (fixedFamily_union CW.toAmbient CW.toAmbient_iSup).trans hW_sup
  have hcomp_cov :
      (coefficientCoverEquiv sAmbientXL (fixedFamily CW.toAmbient (W (chartDenominator a)))
        (chartZBoundaryFam a) (fun i ↦ (W_isAffine _).inf (CW.toAmbient_isAffine i))
        (chartZBoundaryFam_affine a) (chartZBoundaryFam_union a) 6 2)
        (principalToCoherentTwo sAmbientXL CW.toAmbient CW.toAmbient_isAffine (W_isAffine _)
          CW.toAmbient_iSup tW hW_sup 6 (threeFirstPowerClass sAmbientXL tW ηW)) =
      (familyCechRestrictionMap sAmbientXL (basicOpenFam sAmbientXL tW) (chartZBoundaryFam a)
        threeNormalIndex href_Z 6).mapH 2 (threeFirstPowerClass sAmbientXL tW ηW) := by
    have hnat := coefficientCoverEquiv_familyMap sAmbientXL
      (fixedFamily CW.toAmbient (W (chartDenominator a))) (basicOpenFam sAmbientXL tW)
      (fixedFamily CW.toAmbient (W (chartDenominator a))) (chartZBoundaryFam a)
      id threeNormalIndex (fun _ ↦ le_rfl) href_Z
      (fun i ↦ (W_isAffine _).inf (CW.toAmbient_isAffine i)) (fun _ ↦ (W_isAffine _).basicOpen _)
      (fun i ↦ (W_isAffine _).inf (CW.toAmbient_isAffine i)) (chartZBoundaryFam_affine a)
      hU_tW (chartZBoundaryFam_union a) 6 2
      (principalToCoherentTwo sAmbientXL CW.toAmbient CW.toAmbient_isAffine (W_isAffine _)
        CW.toAmbient_iSup tW hW_sup 6 (threeFirstPowerClass sAmbientXL tW ηW))
    rw [familyCechRestrictionMap_id, KChainMap.mapH_id] at hnat
    exact hnat.trans (congrArg _ (coefficientCoverEquiv_inv_apply sAmbientXL (basicOpenFam sAmbientXL tW)
      (fixedFamily CW.toAmbient (W (chartDenominator a)))
      (fun _ ↦ (W_isAffine _).basicOpen _) (fun i ↦ (W_isAffine _).inf (CW.toAmbient_isAffine i))
      hU_tW.symm 6 2 (threeFirstPowerClass sAmbientXL tW ηW)))
  have hle_pull : ∀ k : Fin 4, (chartD4 a).covZ.open_ k ≤
      chartZMap a ⁻¹ᵁ basicOpenFam sAmbientXL tW (threeNormalIndex k) := fun k ↦
    ((chartZMap a).preimage_image_eq _).ge.trans ((chartZMap a).preimage_mono (href_Z k))
  have hP_comp := coefficientColumnPullback_comp_res (chartZMap a) (chartZMap_structure a)
    (basicOpenFam sAmbientXL tW) (chartZBoundaryFam a) (chartD4 a).covZ.open_
    threeNormalIndex id href_Z (fun _ ↦ ((chartZMap a).preimage_image_eq _).ge) hle_pull 6
  have hcochain := overlapToChartDivisorZ_gluedOverlap_cochain a η hle_pull
  have hz_closed : cechDiff ((chartV3 a).ι ≫ sZ a) (chartD4 a).covZ.open_ 6 2 (chartZCupCochain a η) = 0 :=
    firstPower_pullback_closed (chartZMap_structure a) tW (chartD4 a).covZ.open_
      threeNormalIndex hle_pull (threeNormalWedge sAmbientXL tW ηW) (chartZCupCochain a η) hcochain
  refine ⟨hz_closed, ?_⟩
  have hP_eval := LinearMap.congr_fun (congrArg (fun F ↦ F.mapH 2) hP_comp)
    (threeFirstPowerClass sAmbientXL tW ηW)
  have hP_step : (coefficientColumnPullback (chartZMap_structure a) (chartZBoundaryFam a)
        (chartD4 a).covZ.open_ id (fun _ ↦ ((chartZMap a).preimage_image_eq _).ge) 6).mapH 2
        ((familyCechRestrictionMap sAmbientXL (basicOpenFam sAmbientXL tW) (chartZBoundaryFam a)
          threeNormalIndex href_Z 6).mapH 2 (threeFirstPowerClass sAmbientXL tW ηW)) =
      (cechFormComplex ((chartV3 a).ι ≫ sZ a) (chartD4 a).covZ 6).mkH 2
        (chartZCupCochain a η) hz_closed :=
    ((LinearMap.congr_fun (KChainMap.mapH_comp _ _ 2) _).symm.trans hP_eval).trans
      (QcrGysinBTDivisorNormClose.mapH_mkH_of_eq
        (coefficientColumnPullback (chartZMap_structure a) (basicOpenFam sAmbientXL tW)
          (chartD4 a).covZ.open_ threeNormalIndex hle_pull 6) 2 _ _ _ hz_closed hcochain)
  exact (congrArg ((coefficientColumnPullback (chartZMap_structure a) (chartZBoundaryFam a)
        (chartD4 a).covZ.open_ id (fun _ ↦ ((chartZMap a).preimage_image_eq _).ge) 6).mapH 2)
      ((congrArg (coefficientCoverEquiv sAmbientXL (fixedFamily CW.toAmbient (W (chartDenominator a)))
          (chartZBoundaryFam a) (fun i ↦ (W_isAffine _).inf (CW.toAmbient_isAffine i))
          (chartZBoundaryFam_affine a) (chartZBoundaryFam_union a) 6 2) hres).trans hcomp_cov)).trans
    hP_step

private theorem gluedOverlap_chart_a_pull (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :
    familyCechPullback (K := GenericField) (sY := sM a) (g := (chartW4 a).ι) rfl
        (basicOpenFam (sM a) (normals a)) (chartD4 a).covM.open_ id (chartW4_hle a) 7 3
        (QcrGysinBTMatrixUnionDet.firstPowerCechCochain (sM a) (normals a) (chartNormalWedgeM a η)) =
      principalNormalCupCochain (chartD4 a) (chartFourGens a) (chartFourGens_isUnit a)
        (globalThreePullback (g := (chartW4 a).ι) rfl (deRhamMap (coordinates a) 3 η)) := by
  let ηM : deRhamSec (sM a) ⊤ 3 := deRhamMap (coordinates a) 3 η
  funext (α : Fin 4 → Fin 4)
  let O := (chartD4 a).covM.inter α
  let hleα : O ≤ (chartW4 a).ι ⁻¹ᵁ opensInter (basicOpenFam (sM a) (normals a)) α :=
    fun z hz ↦ (mem_opensInter (basicOpenFam (sM a) (normals a)) α ((chartW4 a).ι z)).mpr fun k ↦
      chartW4_hle a (α k) ((mem_opensInter (chartD4 a).covM.open_ α z).mp hz k)
  let φ : Sec (sM a) ⊤ →ₐ[GenericField] Sec ((chartW4 a).ι ≫ sM a) O :=
    secPullback (f := (chartW4 a).ι) rfl (le_preimage_top (chartW4 a).ι O)
  have hcomp_φ : (secPullback (f := (chartW4 a).ι) rfl hleα).comp
      (secRes (sM a) (opensInter_le_of_le (basicOpenFam_le (sM a) (normals a)) α)) = φ :=
    secPullback_comp_secRes (f := (chartW4 a).ι) rfl
      (opensInter_le_of_le (basicOpenFam_le (sM a) (normals a)) α) hleα (le_preimage_top _ O)
  have hres_φ : (secRes ((chartW4 a).ι ≫ sM a) le_top).comp
      (secPullback (f := (chartW4 a).ι) rfl (le_preimage_top (chartW4 a).ι ⊤)) = φ :=
    secRes_comp_secPullback' (f := (chartW4 a).ι) rfl le_top
      (le_preimage_top _ ⊤) (le_preimage_top _ O)
  have hη_res : deRhamMap φ 3 ηM =
      deRhamSecRes ((chartW4 a).ι ≫ sM a) le_top 3
        (deRhamMap (secPullback (f := (chartW4 a).ι) rfl (le_preimage_top _ ⊤)) 3 ηM) :=
    (congrArg (fun ψ ↦ deRhamMap ψ 3 ηM) hres_φ.symm).trans
      (deRhamMap_comp_apply (secRes ((chartW4 a).ι ≫ sM a) le_top)
        (secPullback (f := (chartW4 a).ι) rfl (le_preimage_top _ ⊤)) 3 ηM)
  exact firstPowerEntry_pullback_eq_wedge (normals a) α
    (secRes (sM a) (opensInter_le_of_le (basicOpenFam_le (sM a) (normals a)) α))
    (secPullback (f := (chartW4 a).ι) rfl hleα) φ hcomp_φ
    (fun k ↦ isUnit_secRes_opensInter_basicOpen (sM a) (normals a) α k)
    (logarithmicCechUnit ((chartW4 a).ι ≫ sM a) (chartD4 a).covM (chartFourGens a)
      (chartFourGens_isUnit a) α)
    (fun k ↦ (logarithmicCechUnit_val _ _ _ _ _ k).trans
      ((AlgHom.congr_fun hres_φ _).trans
        (congrArg φ (congrFun (chartNormals_cons_eq a).symm (α k)))))
    ηM _ hη_res

private theorem gluedOverlap_chart_hu_top (a : SmoothIncidenceChart) :
    IsUnit (secPullback (f := chartD4_j a) rfl (le_preimage_top _ ⊤) (chartFourGens a 0)) := by
  have hunit : IsUnit (secPullback (f := j a) rfl (le_preimage_top (j a) ⊤)
      (smoothChartEquation (sM a) a (coordinates a))) := by
    have hb : IsUnit (secRes (sM a) ((M a).basicOpen_le _)
        (smoothChartEquation (sM a) a (coordinates a))) :=
      (M a).toRingedSpace.isUnit_res_basicOpen _
    have hle : (⊤ : (U a).Opens) ≤ (j a) ⁻¹ᵁ (M a).basicOpen (secToΓ (sM a) ⊤
        (smoothChartEquation (sM a) a (coordinates a))) :=
      fun u _ ↦ (hopen a).symm ▸ ⟨u, rfl⟩
    have h1 := AlgHom.congr_fun (secPullback_comp_secRes (K := GenericField) (sY := sM a)
      (f := j a) rfl ((M a).basicOpen_le _) hle (le_preimage_top _ ⊤))
      (smoothChartEquation (sM a) a (coordinates a))
    rw [← h1, AlgHom.comp_apply]
    exact hb.map (secPullback (f := j a) rfl hle).toRingHom
  have hstr_U : (j a ⁻¹ᵁ chartW4 a).ι ≫ sU a = chartD4_j a ≫ (chartW4 a).ι ≫ sM a :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sM a) (morphismRestrict_ι (j a) (chartW4 a)).symm).trans (Category.assoc _ _ _))
  have hpull_eq : secPullback (f := chartD4_j a) rfl (le_preimage_top _ ⊤) (chartFourGens a 0) =
      secPullback (f := (j a ⁻¹ᵁ chartW4 a).ι) hstr_U (le_preimage_top _ ⊤)
        (secPullback (f := j a) rfl (le_preimage_top (j a) ⊤)
          (smoothChartEquation (sM a) a (coordinates a))) :=
    secPullback_comp_of_eq (f₁ := chartD4_j a) (g₁ := (chartW4 a).ι)
      (f₂ := (j a ⁻¹ᵁ chartW4 a).ι) (g₂ := j a)
      rfl rfl hstr_U rfl (morphismRestrict_ι (j a) (chartW4 a))
      (le_preimage_top _ ⊤) (le_preimage_top _ ⊤) (le_preimage_top _ ⊤) (le_preimage_top _ ⊤)
      (smoothChartEquation (sM a) a (coordinates a))
  rw [hpull_eq]
  exact hunit.map (secPullback (f := (j a ⁻¹ᵁ chartW4 a).ι) hstr_U (le_preimage_top _ ⊤)).toRingHom

private theorem principalFourOpenLogLift_dV {K : Type} [Field K] [CharZero K]
    {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
    (sM : M ⟶ Spec (CommRingCat.of K))
    {sU : U ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    (j : U ⟶ M) (i : Z ⟶ M) [IsOpenImmersion j] [IsClosedImmersion i]
    (hj : j ≫ sM = sU) (hi : i ≫ sM = sZ)
    (hTop : IsAffineOpen (⊤ : M.Opens)) (f : Sec sM ⊤)
    (hf : IsSmoothPrincipal K f)
    (hideal : i.ker.ideal ⟨⊤, hTop⟩ = Ideal.span {secToΓ sM ⊤ f})
    (hopen : M.basicOpen (secToΓ sM ⊤ f) = j.opensRange)
    (t : Fin 3 → Sec sM ⊤) (θ : deRhamSec sM ⊤ 3)
    (hunit : IsUnit (secPullback
      (f := morphismRestrict j (basicOpenSup sM (Fin.cons f t)))
      (principalRestriction_comp_structure sM j hj (basicOpenSup sM (Fin.cons f t)))
      (le_preimage_top _ ⊤) (principalComplementGenerators sM (Fin.cons f t) 0))) :
    let D₄ := principalFourOpenDivisorData sM j i hj hi hTop f hf hideal hopen t
    let a₄ := principalComplementGenerators sM (Fin.cons f t)
    let ha₄ := principalComplementGenerators_isUnit sM hTop (Fin.cons f t)
    (regularLogColumn D₄ 7).f 3
        (principalNormalCupCochain D₄ a₄ ha₄
          (globalThreePullback (g := (basicOpenSup sM (Fin.cons f t)).ι) rfl θ)) =
      D₄.logBicomplex.dV 7 2
        (principalFourOpenLogLift sM j i hj hi hTop f hf hideal hopen t θ) :=
  principalThreeNormalLogLift_dV
    (principalFourOpenDivisorData sM j i hj hi hTop f hf hideal hopen t)
    (principalComplementGenerators sM (Fin.cons f t))
    (principalComplementGenerators_isUnit sM hTop (Fin.cons f t))
    (Equiv.refl (Fin 4))
    (globalThreePullback (g := (basicOpenSup sM (Fin.cons f t)).ι) rfl θ)
    hunit.unit
    (fun α ↦ principalFourOpenDivisorData_equation sM j i hj hi hTop f hf hideal hopen t α)
    hunit.unit_spec

private theorem gluedOverlap_chart_ha_dV (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :
    (regularLogColumn (chartD4 a) 7).f 3
        (principalNormalCupCochain (chartD4 a) (chartFourGens a) (chartFourGens_isUnit a)
          (globalThreePullback (g := (chartW4 a).ι) rfl (deRhamMap (coordinates a) 3 η))) =
      (chartD4 a).logBicomplex.dV 7 2 (chartFourLogLift a (deRhamMap (coordinates a) 3 η)) :=
  principalFourOpenLogLift_dV (sM a) (j a) (i a) rfl rfl (hTop a)
    (smoothChartEquation (sM a) a (coordinates a)) (QcrGysinBTOverlapChartClose.hf a)
    (QcrGysinBTOverlapChartClose.hideal a) (hopen a) (smoothChartThree (sM a) a (coordinates a))
    (deRhamMap (coordinates a) 3 η) (gluedOverlap_chart_hu_top a)

private theorem gluedOverlap_chart_cech (θ : OverlapSource) (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3)
    (hη : deRhamMap (Ideal.Quotient.mkₐ GenericField
        (Ideal.span (Set.range (chartNormals a)))) 3 η =
      deRhamMap (chartCurveRestriction a) 3 θ) :
    chartNormalCech a (gluedOverlapNormalImage θ) =
      (cechCohomComplex (sM a) (basicOpenFam (sM a) (normals a)) 7).mkH (Int.ofNat 3)
        (QcrGysinBTMatrixUnionDet.firstPowerCechCochain (sM a) (normals a) (chartNormalWedgeM a η))
        (QcrGysinBTMatrixUnionDet.firstPowerCechCochain_closed (sM a) (normals a) (chartNormalWedgeM a η)) := by
  let ηM : deRhamSec (sM a) ⊤ 3 := deRhamMap (coordinates a) 3 η
  let a_cyc := principalNormalCupCochain (chartD4 a) (chartFourGens a) (chartFourGens_isUnit a)
    (globalThreePullback (g := (chartW4 a).ι) rfl ηM)
  have ha_pull := gluedOverlap_chart_a_pull a η
  have ha_closed : cechDiff ((chartW4 a).ι ≫ sM a) (chartD4 a).covM.open_ 7 3 a_cyc = 0 :=
    firstPower_pullback_closed (K := GenericField) (sY := sM a) (f := (chartW4 a).ι) rfl
      (normals a) (chartD4 a).covM.open_ id (chartW4_hle a) (chartNormalWedgeM a η) a_cyc ha_pull
  refine (overlapToChartDivisorZ_gluedOverlap a θ η hη).elim fun hz hZ_eq ↦ ?_
  have hl_res := principalFourOpenLogLift_residue (sM a) (j a) (i a) rfl rfl (hTop a)
    (smoothChartEquation (sM a) a (coordinates a)) (QcrGysinBTOverlapChartClose.hf a)
    (QcrGysinBTOverlapChartClose.hideal a) (hopen a) (smoothChartThree (sM a) a (coordinates a)) (hTopZ a) ηM
  have hbdry : coherentDivisorBoundary (chartD4 a) 6 (overlapToChartDivisorZ a (gluedOverlapNormalImage θ)) =
      (cechFormComplex ((chartW4 a).ι ≫ sM a) (chartD4 a).covM 7).mkH 3 a_cyc ha_closed :=
    (congrArg (coherentDivisorBoundary (chartD4 a) 6) hZ_eq).trans
      (coherentDivisorBoundary_mkH (chartD4 a) 6 _ hz (chartFourLogLift a ηM) ⟨a_cyc, ha_closed⟩
        hl_res (gluedOverlap_chart_ha_dV a η))
  apply ((chartW4_pullback_isQuasiIso a).equiv 3).injective
  exact (chartNormalCech_apply_equiv a (gluedOverlapNormalImage θ)).trans (hbdry.trans
    (QcrGysinBTDivisorNormClose.mapH_mkH_of_eq
      (coefficientColumnPullback (K := GenericField) (sY := sM a) (f := (chartW4 a).ι) rfl
        (basicOpenFam (sM a) (normals a)) (chartD4 a).covM.open_ id (chartW4_hle a) 7)
      3 _ _ a_cyc ha_closed ha_pull).symm)

/-- Deliverable 4: On every smooth incidence chart `a`, `chartNormal a (gluedOverlapNormalImage θ)`
equals the quotient-form coherent local Gysin class of `deRhamMap (chartCurveRestriction a) 3 θ`. -/
theorem gluedOverlap_chart_normal (θ : OverlapSource) (a : SmoothIncidenceChart) :
    chartNormal a (gluedOverlapNormalImage θ) =
      coherentLocalGysinOnQuotient (chartNormals a)
        (deRhamMap (chartCurveRestriction a) 3 θ) := by
  refine (exists_chart_coherent_lift a θ).elim fun η hη ↦ ?_
  have hval : chartNormal a (gluedOverlapNormalImage θ) =
      genFrac (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η
        (QcrGysinBTCoherentGysin.normalWedge (chartNormals a))) (chartNormals a) :=
    (chartNormal_apply a (gluedOverlapNormalImage θ)).trans
      ((congrArg (chartFractionPullback (coordinatesEquiv a) (chartNormals a) 7)
          ((congrArg (principalCechToFraction (sM a) (hTop a) (normals a) 7)
              (gluedOverlap_chart_cech θ a η hη)).trans
            (principalCechToFraction_firstPower (sM a) (hTop a) (normals a) 7 (chartNormalWedgeM a η)))).trans
        ((chartFractionPullback_genFrac (coordinatesEquiv a) (chartNormals a) 7 (chartNormalWedgeM a η)).trans
          (congrArg (fun ω ↦ genFrac ω (chartNormals a))
            (deRhamMap_normalWedge_wedge_comm (coordinatesEquiv a) (chartNormals a) η))))
  exact hval.trans (chart_coherent_transition a θ η hη).1.symm

/-- On every smooth incidence chart `a`, `coherentEnlarge (gluedOverlapNormalImage θ)` agrees
with `overlapTopFraction θ` after localizing at `chartDenominator a`. -/
theorem hchart (θ : OverlapSource) (a : SmoothIncidenceChart) :
    overlapFractionLocalization (chartDenominator a) (coherentEnlarge (gluedOverlapNormalImage θ)) =
      overlapFractionLocalization (chartDenominator a) (overlapTopFraction θ) :=
  QcrGysinBTCoherentOverlapLift.overlapCoherentImage_chart_of_local_fourNormal
    (coherentEnlarge.comp gluedOverlapNormalImage) θ a fun η hη ↦
      (chart_restriction a (gluedOverlapNormalImage θ)).trans
        ((congrArg (chartEnlarge a)
          ((gluedOverlap_chart_normal θ a).trans (chart_coherent_transition a θ η hη).1)).trans
          (QcrGysinBTCoherentChartSeal.chart_first_fraction a η))

/-- Off the curve (on every principal open `W g` with `g ∈ overlapCurveIdeal`),
`coherentEnlarge (gluedOverlapNormalImage θ)` localizes to `0`. -/
theorem hcomp (θ : OverlapSource) (g : S) (hg : g ∈ overlapCurveIdeal) :
    overlapFractionLocalization g (coherentEnlarge (gluedOverlapNormalImage θ)) = 0 :=
  (complement_restriction g (gluedOverlapNormalImage θ)).trans
    ((congrArg (complementEnlarge g) (gluedOverlapNormalImage_restrict_complement g hg θ)).trans
      (map_zero (complementEnlarge g)))

/-- The coherent enlargement of the glued overlap normal image equals the overlap top fraction. -/
theorem coherentEnlarge_gluedOverlapNormalImage_eq (θ : OverlapSource) :
    coherentEnlarge (gluedOverlapNormalImage θ) = overlapTopFraction θ :=
  (master_coherent_overlap_gluing θ (coherentEnlarge (gluedOverlapNormalImage θ))
    (hchart θ) (hcomp θ)).1

end GluedOverlapAndSeal

end QcrGysinBTCoherentChartComplete
