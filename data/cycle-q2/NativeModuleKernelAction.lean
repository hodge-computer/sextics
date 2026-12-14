import Proposal.NativeModuleCech
import Proposal.KComplexOfNatChainMap

/-!
# Actions on the original categorical module-sheaf kernel

An action square on actual sections preserves the actual categorical
kernel, and restriction compatibility gives the action on the full ordered
Čech row. The inclusion square is proved on the original section maps.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeModuleKernelAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen)
open CycleQ2SeedSectionSheafLimits
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_app)
open CycleQ2NativeConormalCech

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] (φ : CoeffRing →+* K)
  {M N : (threefold φ).Modules} (f : M ⟶ N)

theorem inclusion_injective (W : (threefold φ).Opens) :
    Function.Injective (moduleHomLinear φ (kernel.ι f) W) := by
  intro a b hab
  apply (sectionKernelEquiv f W).injective
  apply Subtype.ext
  exact (sectionKernelEquiv_val f W a).trans
    (hab.trans (sectionKernelEquiv_val f W b).symm)

private def kernelFunction (W : (threefold φ).Opens)
    (A : Module.End K Γ(M,W)) (B : Module.End K Γ(N,W))
    (h : ∀ s, moduleHomLinear φ f W (A s) = B (moduleHomLinear φ f W s))
    (s : Γ(kernel f,W)) : Γ(kernel f,W) :=
  (sectionKernelEquiv f W).symm ⟨A ((kernel.ι f).app W s), by
    have hk : moduleHomLinear φ f W ((kernel.ι f).app W s) = 0 := by
      change (kernel.ι f ≫ f).app W s = 0
      rw [kernel.condition]
      rfl
    change moduleHomLinear φ f W (A ((kernel.ι f).app W s)) = 0
    rw [h, hk, map_zero]⟩

private theorem kernelFunction_inclusion (W : (threefold φ).Opens)
    (A : Module.End K Γ(M,W)) (B : Module.End K Γ(N,W))
    (h : ∀ s, moduleHomLinear φ f W (A s) = B (moduleHomLinear φ f W s))
    (s : Γ(kernel f,W)) :
    moduleHomLinear φ (kernel.ι f) W (kernelFunction φ f W A B h s) =
      A (moduleHomLinear φ (kernel.ι f) W s) :=
  sectionKernelEquiv_symm_val f W _

/-- Lift the actual section action through the original kernel inclusion. -/
def kernelLinear (W : (threefold φ).Opens)
    (A : Module.End K Γ(M,W)) (B : Module.End K Γ(N,W))
    (h : ∀ s, moduleHomLinear φ f W (A s) = B (moduleHomLinear φ f W s)) :
    Module.End K Γ(kernel f,W) where
  toFun := kernelFunction φ f W A B h
  map_add' a b := by
    apply inclusion_injective φ f W
    simp only [kernelFunction_inclusion, map_add]
  map_smul' c s := by
    apply inclusion_injective φ f W
    simp only [kernelFunction_inclusion, map_smul, RingHom.id_apply]

@[simp] theorem kernelLinear_inclusion (W : (threefold φ).Opens)
    (A : Module.End K Γ(M,W)) (B : Module.End K Γ(N,W))
    (h : ∀ s, moduleHomLinear φ f W (A s) = B (moduleHomLinear φ f W s))
    (s : Γ(kernel f,W)) :
    moduleHomLinear φ (kernel.ι f) W (kernelLinear φ f W A B h s) =
      A (moduleHomLinear φ (kernel.ι f) W s) :=
  kernelFunction_inclusion φ f W A B h s

theorem kernelLinear_restrict {V W : (threefold φ).Opens} (hWV : W ≤ V)
    (AV : Module.End K Γ(M,V)) (AW : Module.End K Γ(M,W))
    (BV : Module.End K Γ(N,V)) (BW : Module.End K Γ(N,W))
    (hV : ∀ s, moduleHomLinear φ f V (AV s) = BV (moduleHomLinear φ f V s))
    (hW : ∀ s, moduleHomLinear φ f W (AW s) = BW (moduleHomLinear φ f W s))
    (hA : ∀ s, moduleRes M hWV (AV s) = AW (moduleRes M hWV s))
    (s : Γ(kernel f,V)) :
    moduleRes (kernel f) hWV (kernelLinear φ f V AV BV hV s) =
      kernelLinear φ f W AW BW hW (moduleRes (kernel f) hWV s) := by
  apply inclusion_injective φ f W
  change (kernel.ι f).app W
    (moduleRes (kernel f) hWV (kernelLinear φ f V AV BV hV s)) = _
  rw [← moduleRes_app]
  change moduleRes M hWV
    (moduleHomLinear φ (kernel.ι f) V (kernelLinear φ f V AV BV hV s)) = _
  rw [kernelLinear_inclusion, kernelLinear_inclusion, hA]
  exact congrArg AW (moduleRes_app (kernel.ι f) hWV s)

variable
  (A : ∀ {q : ℕ} (α : Fin (q + 1) → Fin 4),
    Module.End K Γ(M,opensInter (coordinateOpen φ) α))
  (B : ∀ {q : ℕ} (α : Fin (q + 1) → Fin 4),
    Module.End K Γ(N,opensInter (coordinateOpen φ) α))
  (h : ∀ {q : ℕ} (α : Fin (q + 1) → Fin 4) s,
    moduleHomLinear φ f (opensInter (coordinateOpen φ) α) (A α s) =
      B α (moduleHomLinear φ f (opensInter (coordinateOpen φ) α) s))
  (hA : ∀ {q : ℕ} (α : Fin (q + 2) → Fin 4) (j : Fin (q + 2)) s,
    moduleRes M (opensInter_le_face (coordinateOpen φ) α j)
      (A (α ∘ j.succAbove) s) =
      A α (moduleRes M (opensInter_le_face (coordinateOpen φ) α j) s))

def kernelTuple {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Module.End K Γ(kernel f,opensInter (coordinateOpen φ) α) :=
  kernelLinear φ f _ (A α) (B α) (h α)

include hA in
theorem kernelTuple_face {q : ℕ} (α : Fin (q + 2) → Fin 4) (j : Fin (q + 2))
    (s : Γ(kernel f,opensInter (coordinateOpen φ) (α ∘ j.succAbove))) :
    moduleRes (kernel f) (opensInter_le_face (coordinateOpen φ) α j)
      (kernelTuple φ f A B h (α ∘ j.succAbove) s) =
      kernelTuple φ f A B h α
        (moduleRes (kernel f) (opensInter_le_face (coordinateOpen φ) α j) s) :=
  kernelLinear_restrict φ f _ _ _ _ _ _ _ (hA α j) s

def kernelCochain (q : ℕ) : Module.End K (moduleCochains φ (kernel f) q) :=
  LinearMap.pi fun α => (kernelTuple φ f A B h α).comp (LinearMap.proj α)

include hA in
theorem kernelCochain_comm (q : ℕ) (s : moduleCochains φ (kernel f) q) :
    moduleDiff φ (kernel f) q (kernelCochain φ f A B h q s) =
      kernelCochain φ f A B h (q + 1) (moduleDiff φ (kernel f) q s) := by
  funext α
  change (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
      moduleRes (kernel f) (opensInter_le_face (coordinateOpen φ) α j)
        (kernelTuple φ f A B h (α ∘ j.succAbove) (s (α ∘ j.succAbove)))) =
    kernelTuple φ f A B h α
      (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
        moduleRes (kernel f) (opensInter_le_face (coordinateOpen φ) α j)
          (s (α ∘ j.succAbove)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg (fun v => (-1 : ℤ)^j.val • v)
    (kernelTuple_face φ f A B h hA α j (s (α ∘ j.succAbove)))

def kernelChain : KChainMap (moduleComplex φ (kernel f)) (moduleComplex φ (kernel f)) :=
  CycleQ2KComplexOfNatChainMap.ofNat
    (moduleDiff φ (kernel f)) (moduleDiff φ (kernel f))
    ((moduleData φ (kernel f)).faceDiff_comp_faceDiff (coordinateOpen φ) 0)
    ((moduleData φ (kernel f)).faceDiff_comp_faceDiff (coordinateOpen φ) 0)
    (kernelCochain φ f A B h) (fun q => LinearMap.ext (kernelCochain_comm φ f A B h hA q))

end CycleQ2NativeModuleKernelAction

#print axioms CycleQ2NativeModuleKernelAction.kernelLinear
#print axioms CycleQ2NativeModuleKernelAction.kernelLinear_restrict
#print axioms CycleQ2NativeModuleKernelAction.kernelChain
