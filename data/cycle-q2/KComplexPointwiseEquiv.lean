import HodgeComputer.Constructions.CechDeRham.Core

/-!
# Pointwise equivalences of the original lightweight complexes

The inverse is constructed from the given cochain map's degreewise
linear inverses. The cohomology equivalence has the original `mapH` as
its forward map. Equivariant linear equivalences restrict to the actual
kernels defining fixed vectors, with no finiteness assumption.

Checked with pinned Lean 4.36.0 and independent leanchecker replay.
The actual geometric pointwise equivalences are separate inputs to its application.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2KComplexPointwiseEquiv

open HodgeComputer.CechDeRham

universe u v w
variable {K : Type u} [CommRing K]

section Complex

variable {A B : KComplex.{u,v} K} (φ : KChainMap A B)
  (h : ∀ n, Function.Bijective (φ.f n))

/-- The original component map, with its proved linear inverse. -/
def componentEquiv (n : ℤ) : A.obj n ≃ₗ[K] B.obj n :=
  LinearEquiv.ofBijective (φ.f n) (h n)

@[simp] theorem componentEquiv_apply (n : ℤ) (x : A.obj n) :
    componentEquiv φ h n x = φ.f n x := rfl

/-- The pointwise inverse commutes with the actual differentials. -/
def inverse : KChainMap B A where
  f n := (componentEquiv φ h n).symm.toLinearMap
  comm n := by
    apply LinearMap.ext
    intro x
    apply (h (n + 1)).injective
    change φ.f (n + 1) (A.d n ((componentEquiv φ h n).symm x)) =
      φ.f (n + 1) ((componentEquiv φ h (n + 1)).symm (B.d n x))
    rw [← φ.comm_apply]
    change B.d n (componentEquiv φ h n ((componentEquiv φ h n).symm x)) =
      componentEquiv φ h (n + 1) ((componentEquiv φ h (n + 1)).symm (B.d n x))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

@[simp] theorem inverse_apply (n : ℤ) (x : B.obj n) :
    (inverse φ h).f n x = (componentEquiv φ h n).symm x := rfl

theorem inverse_comp : (inverse φ h).comp φ = KChainMap.id A := by
  apply KChainMap.ext
  intro n
  apply LinearMap.ext
  intro x
  change (componentEquiv φ h n).symm (componentEquiv φ h n x) = x
  exact (componentEquiv φ h n).symm_apply_apply x

theorem comp_inverse : φ.comp (inverse φ h) = KChainMap.id B := by
  apply KChainMap.ext
  intro n
  apply LinearMap.ext
  intro x
  change componentEquiv φ h n ((componentEquiv φ h n).symm x) = x
  exact (componentEquiv φ h n).apply_symm_apply x

theorem inverse_mapH_apply (n : ℤ) (x : A.H n) :
    (inverse φ h).mapH n (φ.mapH n x) = x := by
  have hc := congrArg (fun ψ : KChainMap A A => ψ.mapH n) (inverse_comp φ h)
  rw [KChainMap.mapH_comp, KChainMap.mapH_id] at hc
  exact LinearMap.congr_fun hc x

theorem mapH_inverse_apply (n : ℤ) (x : B.H n) :
    φ.mapH n ((inverse φ h).mapH n x) = x := by
  have hc := congrArg (fun ψ : KChainMap B B => ψ.mapH n) (comp_inverse φ h)
  rw [KChainMap.mapH_comp, KChainMap.mapH_id] at hc
  exact LinearMap.congr_fun hc x

/-- Cohomology equivalence with the unchanged original induced map. -/
def cohomologyEquiv (n : ℤ) : A.H n ≃ₗ[K] B.H n :=
  { φ.mapH n with
    invFun := (inverse φ h).mapH n
    left_inv := inverse_mapH_apply φ h n
    right_inv := mapH_inverse_apply φ h n }

@[simp] theorem cohomologyEquiv_apply (n : ℤ) (x : A.H n) :
    cohomologyEquiv φ h n x = φ.mapH n x := rfl

@[simp] theorem cohomologyEquiv_symm_apply (n : ℤ) (x : B.H n) :
    (cohomologyEquiv φ h n).symm x = (inverse φ h).mapH n x := rfl

include h in
theorem isQuasiIso : φ.IsQuasiIso := fun n => (cohomologyEquiv φ h n).bijective

end Complex

section FixedKernels

variable {V : Type v} {W : Type w} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  (e : V ≃ₗ[K] W) (a : V →ₗ[K] V) (b : W →ₗ[K] W)
  (he : ∀ x, e (a x) = b (e x))

/-- An equivariant equivalence restricts to the literal fixed kernels. -/
def fixedKernelEquiv : LinearMap.ker (a - LinearMap.id) ≃ₗ[K]
    LinearMap.ker (b - LinearMap.id) where
  toFun x := ⟨e x.val, by
    change b (e x.val) - e x.val = 0
    have hx : a x.val = x.val := sub_eq_zero.mp x.property
    rw [← he, hx, sub_self]⟩
  invFun y := ⟨e.symm y.val, by
    change a (e.symm y.val) - e.symm y.val = 0
    apply sub_eq_zero.mpr
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply]
    exact sub_eq_zero.mp y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)
  map_smul' z x := Subtype.ext (e.map_smul z x.val)

@[simp] theorem fixedKernelEquiv_apply (x : LinearMap.ker (a - LinearMap.id)) :
    (fixedKernelEquiv e a b he x).val = e x.val := rfl

@[simp] theorem fixedKernelEquiv_symm_apply (x : LinearMap.ker (b - LinearMap.id)) :
    ((fixedKernelEquiv e a b he).symm x).val = e.symm x.val := rfl

end FixedKernels

section EquivariantComplex

variable {A B : KComplex.{u,v} K} (φ : KChainMap A B)
  (τA : KChainMap A A) (τB : KChainMap B B)
  (hτ : ∀ n x, φ.f n (τA.f n x) = τB.f n (φ.f n x))

include hτ in
theorem mapH_equivariant (n : ℤ) (x : A.H n) :
    φ.mapH n (τA.mapH n x) = τB.mapH n (φ.mapH n x) := by
  have hc : φ.comp τA = τB.comp φ := by
    apply KChainMap.ext
    intro m
    exact LinearMap.ext (hτ m)
  have hh := congrArg (fun ψ : KChainMap A B => ψ.mapH n) hc
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at hh
  exact LinearMap.congr_fun hh x

/-- Fixed cohomology transports through the actual equivariant cochain map. -/
def fixedCohomologyEquiv (h : ∀ n, Function.Bijective (φ.f n)) (n : ℤ) :
    LinearMap.ker (τA.mapH n - LinearMap.id) ≃ₗ[K]
      LinearMap.ker (τB.mapH n - LinearMap.id) :=
  fixedKernelEquiv (cohomologyEquiv φ h n) (τA.mapH n) (τB.mapH n)
    (mapH_equivariant φ τA τB hτ n)

@[simp] theorem fixedCohomologyEquiv_apply
    (h : ∀ n, Function.Bijective (φ.f n)) (n : ℤ)
    (x : LinearMap.ker (τA.mapH n - LinearMap.id)) :
    (fixedCohomologyEquiv φ τA τB hτ h n x).val = φ.mapH n x.val := rfl

end EquivariantComplex

end CycleQ2KComplexPointwiseEquiv
end

#print axioms CycleQ2KComplexPointwiseEquiv.inverse
#print axioms CycleQ2KComplexPointwiseEquiv.cohomologyEquiv
#print axioms CycleQ2KComplexPointwiseEquiv.fixedKernelEquiv
#print axioms CycleQ2KComplexPointwiseEquiv.fixedCohomologyEquiv
