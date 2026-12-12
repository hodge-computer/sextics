import HodgeComputer.Constructions.CechDeRham.CornerFunctional
import HodgeComputer.Constructions.CechDeRham.KunnethPushforward

/-!
# Slant products along corner functionals

Let `C` be the tensor product of two `K`-algebras `A` and `B`, presented by algebra maps
`f : A → C` and `g : B → C`. Every form on `C` decomposes uniquely into a sum of wedge products
of forms on `A` and on `B` (`deRhamTensorMap_bijective`). Given a linear functional `τ` on the
`b`-forms of `B`, the *slant functional* sends an `(a + b)`-form on `C` to the class, modulo
exact forms, of the `a`-form on `A` obtained by applying `τ` to the `(a, b)` summand.

If `τ` kills exact forms, so does the slant functional. If `τ` kills the forms restricted
from a larger open, the slant functional kills the forms restricted along the corresponding
map of tensor products.

On a product `P` of `X` and `Y` with the product cover, a corner functional `τ` on a cover of
`Y` and a chart `i` of a cover of `X` give the corner functional `KProdData.cornerSlant` on the
product cover. Its corner is the intersection over the chart `i` and the tuple of `τ`, and its
values are forms on the chart `i` modulo exact forms. The main result,
`chartClass_kunnethPushforward`, describes the Künneth pushforward `kunnethPushforward` along
`τ.onH_dR` on cochains: restricted to the chart `i` (`chartClass`, the Čech-degree-zero
component modulo exact forms), it is `cornerSlant` evaluated on a representative. In the
Alexander–Whitney cup product of a cross product only the summand with Čech degree `0` on the
left reaches the corner; the other summands are killed by the bidegree of the slant or by the
faces of `τ`. On an affine scheme the class at a chart that is the whole scheme determines the
cohomology class (`chartClass_injective`, by the augmentation quasi-isomorphism).

Prepared for `fqlx` with AI assistance (Claude).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section Forms

variable (K : Type u) [CommRing K] (A : Type u) [CommRing A] [Algebra K A]

/-- The exact `a`-forms of `A`. -/
def exactForms : (a : ℕ) → Submodule K (deRhamModule K A a)
  | 0 => ⊥
  | a + 1 => LinearMap.range (deRhamDiff K A a)

/-- The `a`-forms of `A` modulo exact forms. -/
abbrev FormsModExact (a : ℕ) : Type u := deRhamModule K A a ⧸ exactForms K A a

theorem deRhamDiff_mem_exactForms (a : ℕ) (η : deRhamModule K A a) :
    deRhamDiff K A a η ∈ exactForms K A (a + 1) :=
  ⟨η, rfl⟩

end Forms

section Slant

variable {K : Type u} [CommRing K] {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]

/-- The `(a, b)` summand of a total cochain of the tensor product of two de Rham complexes. -/
def tensorComponent (a b : ℕ) :
    (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj (a + b) →ₗ[K]
      deRhamModule K A a ⊗[K] deRhamModule K B b where
  toFun t := t a b ⟨rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tensorComponent_apply (a b : ℕ)
    (t : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj (a + b)) :
    tensorComponent a b t = t a b ⟨rfl⟩ := rfl

/-- The decomposition of the `n`-forms of `C ≅ A ⊗_K B` into tensor products of forms. -/
def formsTensorEquiv (f : A →ₐ[K] C) (g : B →ₐ[K] C)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)))
    (n : ℕ) :
    (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n ≃ₗ[K]
      deRhamModule K C n :=
  LinearEquiv.ofBijective (deRhamTensorMapFun K f g n) (deRhamTensorMap_bijective K f g hbij n)

theorem formsTensorEquiv_apply (f : A →ₐ[K] C) (g : B →ₐ[K] C)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)))
    (n : ℕ) (t : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n) :
    formsTensorEquiv f g hbij n t = deRhamTensorMapFun K f g n t := rfl

/-- The wedge decomposition commutes with the exterior derivative. -/
theorem deRhamTensorMapFun_diff (f : A →ₐ[K] C) (g : B →ₐ[K] C) (m : ℕ)
    (t : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj m) :
    deRhamDiff K C m (deRhamTensorMapFun K f g m t) =
      deRhamTensorMapFun K f g (m + 1)
        ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m t) :=
  LinearMap.congr_fun ((deRhamTensorMap K f g).comm (Int.ofNat m)) t

/-- The slant functional along `τ`: an `(a + b)`-form on `C` goes to the class modulo exact
forms of the `a`-form obtained by applying `τ` to its `(a, b)` summand. -/
def slantForms (f : A →ₐ[K] C) (g : B →ₐ[K] C)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)))
    {b : ℕ} (τ : deRhamModule K B b →ₗ[K] K) (a : ℕ) :
    deRhamModule K C (a + b) →ₗ[K] FormsModExact K A a :=
  (exactForms K A a).mkQ ∘ₗ (TensorProduct.rid K (deRhamModule K A a)).toLinearMap ∘ₗ
    τ.lTensor (deRhamModule K A a) ∘ₗ tensorComponent a b ∘ₗ
    (formsTensorEquiv f g hbij (a + b)).symm.toLinearMap

theorem slantForms_tensor (f : A →ₐ[K] C) (g : B →ₐ[K] C)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)))
    {b : ℕ} (τ : deRhamModule K B b →ₗ[K] K) (a : ℕ)
    (t : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj (a + b)) :
    slantForms f g hbij τ a (deRhamTensorMapFun K f g (a + b) t) =
      (exactForms K A a).mkQ
        (TensorProduct.rid K (deRhamModule K A a) (τ.lTensor (deRhamModule K A a) (t a b ⟨rfl⟩))) := by
  have h : (formsTensorEquiv f g hbij (a + b)).symm (deRhamTensorMapFun K f g (a + b) t) = t :=
    (formsTensorEquiv f g hbij (a + b)).symm_apply_apply t
  simp only [slantForms, LinearMap.comp_apply, LinearEquiv.coe_coe, h, tensorComponent_apply]

/-- `rid ∘ (τ ⊗ id)` turns the derivative in the first factor into the derivative of the
result. -/
private theorem rid_lTensor_rTensor {b : ℕ} (τ : deRhamModule K B b →ₗ[K] K) (a : ℕ)
    (s : deRhamModule K A a ⊗[K] deRhamModule K B b) :
    TensorProduct.rid K (deRhamModule K A (a + 1))
        (τ.lTensor (deRhamModule K A (a + 1))
          ((deRhamDiff K A a).rTensor (deRhamModule K B b) s)) =
      deRhamDiff K A a (TensorProduct.rid K (deRhamModule K A a)
        (τ.lTensor (deRhamModule K A a) s)) := by
  induction s using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem lTensor_diff_eq_zero {M : Type u} [AddCommMonoid M] [Module K M] {b : ℕ}
    (τ : deRhamModule K B (b + 1) →ₗ[K] K) (hτ : τ ∘ₗ deRhamDiff K B b = 0)
    (s : M ⊗[K] deRhamModule K B b) :
    τ.lTensor M ((deRhamDiff K B b).lTensor M s) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hτ, LinearMap.lTensor_zero,
    LinearMap.zero_apply]

/-- If `τ` kills exact forms, the slant functional kills exact forms. -/
theorem slantForms_diff (f : A →ₐ[K] C) (g : B →ₐ[K] C)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)))
    {b : ℕ} (τ : deRhamModule K B (b + 1) →ₗ[K] K)
    (hτ : ∀ η : deRhamModule K B b, τ (deRhamDiff K B b η) = 0) (a : ℕ)
    (η : deRhamModule K C (a + b)) :
    slantForms f g hbij τ a (deRhamDiff K C (a + b) η) = 0 := by
  obtain ⟨t, rfl⟩ := (formsTensorEquiv f g hbij (a + b)).surjective η
  rw [formsTensorEquiv_apply, deRhamTensorMapFun_diff]
  refine (slantForms_tensor f g hbij τ a
    ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD (a + b) t)).trans ?_
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hτ' : τ ∘ₗ deRhamDiff K B b = 0 := LinearMap.ext hτ
  cases a with
  | zero =>
    have hcomp : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD (0 + b) t 0 (b + 1)
        ⟨rfl⟩ = (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).dV 0 b
          (t 0 b ⟨by omega⟩) := KBicomplex.totD_zero_succ _ _ _ _ _
    rw [hcomp]
    change TensorProduct.rid K (deRhamModule K A 0) (τ.lTensor (deRhamModule K A 0)
      ((deRhamDiff K B b).lTensor (deRhamModule K A 0) (t 0 b ⟨by omega⟩))) ∈ exactForms K A 0
    have h0 : τ.lTensor (deRhamModule K A 0) ((deRhamDiff K B b).lTensor (deRhamModule K A 0)
        (t 0 b ⟨by omega⟩)) = 0 := lTensor_diff_eq_zero τ hτ' _
    rw [h0, LinearEquiv.map_zero]
    exact Submodule.zero_mem _
  | succ a =>
    have hcomp : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD (a + 1 + b) t
        (a + 1) (b + 1) ⟨by omega⟩ =
        (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).dH a (b + 1)
            (t a (b + 1) ⟨by omega⟩) +
          (-1 : ℤ) ^ (a + 1) • (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).dV
            (a + 1) b (t (a + 1) b ⟨by omega⟩) := KBicomplex.totD_succ_succ _ _ _ _ _ _
    rw [hcomp]
    change TensorProduct.rid K (deRhamModule K A (a + 1)) (τ.lTensor (deRhamModule K A (a + 1))
      ((deRhamDiff K A a).rTensor (deRhamModule K B (b + 1)) (t a (b + 1) ⟨by omega⟩) +
        (-1 : ℤ) ^ (a + 1) • (deRhamDiff K B b).lTensor (deRhamModule K A (a + 1))
          (t (a + 1) b ⟨by omega⟩))) ∈ exactForms K A (a + 1)
    have h0 : τ.lTensor (deRhamModule K A (a + 1)) ((deRhamDiff K B b).lTensor
        (deRhamModule K A (a + 1)) (t (a + 1) b ⟨by omega⟩)) = 0 := lTensor_diff_eq_zero τ hτ' _
    rw [map_add, map_zsmul, h0, smul_zero, add_zero]
    exact ⟨_, (rid_lTensor_rTensor τ a (t a (b + 1) ⟨by omega⟩)).symm⟩

/-- Applying an algebra map `h : C' → C` after the wedge decomposition over `C'` gives the wedge
decomposition over `C` along the composed maps. -/
theorem deRhamMap_deRhamTensorMapFun {C' : Type u} [CommRing C'] [Algebra K C']
    (h : C' →ₐ[K] C) (f' : A →ₐ[K] C') (g' : B →ₐ[K] C') (n : ℕ)
    (t : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n) :
    deRhamMap h n (deRhamTensorMapFun K f' g' n t) =
      deRhamTensorMapFun K (h.comp f') (h.comp g') n t := by
  simp only [deRhamTensorMapFun, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨s, hs⟩ : ∃ s : deRhamModule K A p.1 ⊗[K] deRhamModule K B (n - p.1),
      t p.1 (n - p.1) ⟨by omega⟩ = s := ⟨_, rfl⟩
  rw [hs]
  clear hs
  induction s using TensorProduct.inductionOn with
  | tmul α β =>
    simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    apply Subtype.ext
    change deRhamAlgMap h ((deRhamMap f' p.1 α).1 * (deRhamMap g' (n - p.1) β).1) =
      (deRhamMap (h.comp f') p.1 α).1 * (deRhamMap (h.comp g') (n - p.1) β).1
    rw [map_mul, deRhamMap_coe, deRhamMap_coe, deRhamMap_coe, deRhamMap_coe,
      deRhamAlgMap_comp, deRhamAlgMap_comp, AlgHom.comp_apply, AlgHom.comp_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The map of total tensor cochains induced by an algebra map on the second factor. -/
def tensorMapRight {B' : Type u} [CommRing B'] [Algebra K B'] (ρ : B' →ₐ[K] B) (n : ℕ) :
    (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B')).totObj n →ₗ[K]
      (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n where
  toFun t p q h := (deRhamMap ρ q).lTensor (deRhamModule K A p) (t p q h)
  map_add' _ _ := by funext p q h; exact LinearMap.map_add _ _ _
  map_smul' _ _ := by funext p q h; exact LinearMap.map_smul _ _ _

/-- Precomposing the second algebra map with `ρ` is the same as applying `ρ` to the second
tensor factor first. -/
theorem deRhamTensorMapFun_comp_right {B' : Type u} [CommRing B'] [Algebra K B']
    (f : A →ₐ[K] C) (g : B →ₐ[K] C) (ρ : B' →ₐ[K] B) (n : ℕ)
    (t : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B')).totObj n) :
    deRhamTensorMapFun K f (g.comp ρ) n t =
      deRhamTensorMapFun K f g n (tensorMapRight ρ n t) := by
  simp only [deRhamTensorMapFun, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = TensorProduct.lift _ ((deRhamMap ρ (n - p.1)).lTensor (deRhamModule K A p.1)
    (t p.1 (n - p.1) ⟨by omega⟩))
  obtain ⟨s, hs⟩ : ∃ s : deRhamModule K A p.1 ⊗[K] deRhamModule K B' (n - p.1),
      t p.1 (n - p.1) ⟨by omega⟩ = s := ⟨_, rfl⟩
  rw [hs]
  clear hs
  induction s using TensorProduct.inductionOn with
  | tmul α β =>
    simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.lTensor_tmul]
    apply Subtype.ext
    change (deRhamMap f p.1 α).1 * (deRhamMap (g.comp ρ) (n - p.1) β).1 =
      (deRhamMap f p.1 α).1 * (deRhamMap g (n - p.1) (deRhamMap ρ (n - p.1) β)).1
    rw [deRhamMap_comp, LinearMap.comp_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- If `τ` kills the forms coming from `B'`, the slant functional kills the forms coming from
`C'`, for compatible presentations of `C'` and `C` as tensor products. -/
theorem slantForms_map_eq_zero {B' C' : Type u} [CommRing B'] [CommRing C'] [Algebra K B']
    [Algebra K C'] (f : A →ₐ[K] C) (g : B →ₐ[K] C)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)))
    (f' : A →ₐ[K] C') (g' : B' →ₐ[K] C')
    (hbij' : Function.Bijective (Algebra.TensorProduct.lift f' g' (fun _ _ => Commute.all _ _)))
    (ρB : B' →ₐ[K] B) (ρC : C' →ₐ[K] C) (hf : ρC.comp f' = f) (hg : ρC.comp g' = g.comp ρB)
    {b : ℕ} (τ : deRhamModule K B b →ₗ[K] K) (hτ : ∀ θ, τ (deRhamMap ρB b θ) = 0) (a : ℕ)
    (θ : deRhamModule K C' (a + b)) :
    slantForms f g hbij τ a (deRhamMap ρC (a + b) θ) = 0 := by
  obtain ⟨t, rfl⟩ := (formsTensorEquiv f' g' hbij' (a + b)).surjective θ
  rw [formsTensorEquiv_apply, deRhamMap_deRhamTensorMapFun, hf, hg, deRhamTensorMapFun_comp_right,
    slantForms_tensor, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hτ' : τ ∘ₗ deRhamMap ρB b = 0 := LinearMap.ext hτ
  obtain ⟨s, hs⟩ : ∃ s : deRhamModule K A a ⊗[K] deRhamModule K B' b, t a b ⟨rfl⟩ = s :=
    ⟨_, rfl⟩
  have h0 : τ.lTensor (deRhamModule K A a) ((deRhamMap ρB b).lTensor (deRhamModule K A a) s) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hτ', LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  change TensorProduct.rid K (deRhamModule K A a) (τ.lTensor (deRhamModule K A a)
    ((deRhamMap ρB b).lTensor (deRhamModule K A a) (t a b ⟨rfl⟩))) ∈ exactForms K A a
  rw [hs, h0, LinearEquiv.map_zero]
  exact Submodule.zero_mem _

/-- Degree transport of forms does not change the underlying element. -/
theorem castForm'_val {D : Type u} [CommRing D] [Algebra K D] {p₁ p₂ : ℕ} (h : p₁ = p₂)
    (ω : deRhamModule K D p₁) : (castForm' (K := K) h ω).1 = ω.1 := by
  subst h; rfl

theorem deRhamMap_castForm' {D E : Type u} [CommRing D] [CommRing E] [Algebra K D] [Algebra K E]
    (φ : D →ₐ[K] E) {p₁ p₂ : ℕ} (h : p₁ = p₂) (ω : deRhamModule K D p₁) :
    deRhamMap φ p₂ (castForm' (K := K) h ω) = castForm' (K := K) h (deRhamMap φ p₁ ω) := by
  subst h; rfl

/-- The total tensor cochain with a single summand, placed in bidegree `(p, r)`. -/
def tensorIns (p r n : ℕ) (hn : p + r = n) :
    deRhamModule K A p ⊗[K] deRhamModule K B r →ₗ[K]
      (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n where
  toFun v p' r' h :=
    (if hp : p = p' then
      TensorProduct.map (castForm' (K := K) hp)
        (castForm' (K := K) (show r = r' by have := h.down; omega))
    else 0 : deRhamModule K A p ⊗[K] deRhamModule K B r →ₗ[K]
      deRhamModule K A p' ⊗[K] deRhamModule K B r') v
  map_add' v w := by
    funext p' r' h
    exact LinearMap.map_add _ v w
  map_smul' c v := by
    funext p' r' h
    exact LinearMap.map_smul _ c v

theorem tensorIns_apply_of_ne (p r n : ℕ) (hn : p + r = n)
    (v : deRhamModule K A p ⊗[K] deRhamModule K B r) {p' r' : ℕ} (h : PLift (p' + r' = n))
    (hp : p ≠ p') :
    tensorIns (K := K) p r n hn v p' r' h = (0 : deRhamModule K A p' ⊗[K] deRhamModule K B r') := by
  change (if hp : p = p' then _ else 0 : deRhamModule K A p ⊗[K] deRhamModule K B r →ₗ[K]
      deRhamModule K A p' ⊗[K] deRhamModule K B r') v = 0
  rw [dite_eq_right hp]
  rfl

theorem tensorIns_apply_self (p r n : ℕ) (hn : p + r = n) (α : deRhamModule K A p)
    (β : deRhamModule K B r) {r' : ℕ} (h : PLift (p + r' = n)) :
    tensorIns (K := K) p r n hn (α ⊗ₜ[K] β) p r' h =
      (α ⊗ₜ[K] castForm' (K := K) (show r = r' by have := h.down; omega) β :
        deRhamModule K A p ⊗[K] deRhamModule K B r') := by
  change (if hp : p = p then _ else 0 : deRhamModule K A p ⊗[K] deRhamModule K B r →ₗ[K]
      deRhamModule K A p ⊗[K] deRhamModule K B r') (α ⊗ₜ[K] β) = _
  rw [dite_eq_left rfl, TensorProduct.map_tmul, castForm'_rfl]

/-- The wedge decomposition of a single summand is the wedge product of its two factors. -/
theorem deRhamTensorMapFun_tensorIns (f : A →ₐ[K] C) (g : B →ₐ[K] C) (p r n : ℕ)
    (hn : p + r = n) (α : deRhamModule K A p) (β : deRhamModule K B r) :
    deRhamTensorMapFun K f g n (tensorIns p r n hn (α ⊗ₜ[K] β)) =
      castForm' (K := K) hn (deRhamWedge K C p r (deRhamMap f p α) (deRhamMap g r β)) := by
  simp only [deRhamTensorMapFun, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
  · apply Subtype.ext
    rw [castForm'_val]
    erw [tensorIns_apply_self]
    rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    change (deRhamMap f p α).1 *
        (deRhamMap g (n - p) (castForm' (K := K) (show r = n - p by omega) β)).1 =
      (deRhamMap f p α).1 * (deRhamMap g r β).1
    rw [deRhamMap_castForm', castForm'_val]
  · intro e _ he
    have hp : p ≠ e.1 := fun h => he (Fin.ext h.symm)
    rw [tensorIns_apply_of_ne p r n hn _ _ hp]
    exact LinearMap.map_zero _
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The slant functional on a wedge product of forms from the two factors. -/
theorem slantForms_castForm_wedge (f : A →ₐ[K] C) (g : B →ₐ[K] C)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)))
    {b : ℕ} (τ : deRhamModule K B b →ₗ[K] K) (a : ℕ) {p r : ℕ} (hn : p + r = a + b)
    (α : deRhamModule K A p) (β : deRhamModule K B r) :
    slantForms f g hbij τ a
        (castForm' (K := K) hn (deRhamWedge K C p r (deRhamMap f p α) (deRhamMap g r β))) =
      if hp : p = a then
        τ (castForm' (K := K) (show r = b by omega) β) •
          (exactForms K A a).mkQ (castForm' (K := K) hp α)
      else 0 := by
  rw [← deRhamTensorMapFun_tensorIns f g p r (a + b) hn α β, slantForms_tensor]
  by_cases hp : p = a
  · subst hp
    rw [dite_eq_left rfl, tensorIns_apply_self, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
      castForm'_rfl]
  · rw [dite_eq_right hp, tensorIns_apply_of_ne p r (a + b) hn _ _ hp, LinearMap.map_zero,
      LinearEquiv.map_zero, map_zero]

end Slant

section ProductCover

variable {K : Type u} [CommRing K] {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}

private lemma secRes_comp_secPullback' {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX') {U₁ U₂ : X.Opens} {V₁ V₂ : X'.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ f ⁻¹ᵁ U₂) :
    (secRes sX' hV).comp (secPullback hf h₂) = (secPullback hf h₁).comp (secRes sX hU) := by
  ext x
  change (f.appLE U₂ V₂ h₂ ≫ X'.presheaf.map (homOfLE hV).op).hom x =
    (X.presheaf.map (homOfLE hU).op ≫ f.appLE U₁ V₁ h₁).hom x
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

namespace KProdData

/-- The tuple of the product cover that lies over the chart `i` of `U` and the tuple `β` of
`V`. -/
def leftTuple (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y)
    (i : Fin U.m) {q : ℕ} (β : Fin (q + 1) → Fin V.m) : Fin (q + 1) → Fin (D.cover U V).m :=
  fun k => finProdFinEquiv (i, β k)

theorem inter_leftTuple (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y)
    (i : Fin U.m) {q : ℕ} (β : Fin (q + 1) → Fin V.m) :
    (D.cover U V).inter (D.leftTuple U V i β) = prodRect D.π₁ D.π₂ (U.open_ i) (V.inter β) := by
  apply TopologicalSpace.Opens.ext; ext x
  change x ∈ opensInter _ _ ↔ x ∈ prodRect D.π₁ D.π₂ (U.open_ i) (opensInter V.open_ β)
  have hfst : ∀ k, coverFst (D.leftTuple U V i β k) = i := fun k => by
    simp [coverFst, leftTuple]
  have hsnd : ∀ k, coverSnd (D.leftTuple U V i β k) = β k := fun k => by
    simp [coverSnd, leftTuple]
  rw [mem_opensInter]
  constructor
  · intro hx
    have h0 := hx 0
    change x ∈ prodRect D.π₁ D.π₂ (U.open_ (coverFst _)) (V.open_ (coverSnd _)) at h0
    rw [hfst] at h0
    refine ⟨h0.1, ?_⟩
    change D.π₂ x ∈ opensInter V.open_ β
    rw [mem_opensInter]
    intro k
    have hk := hx k
    change x ∈ prodRect D.π₁ D.π₂ (U.open_ (coverFst _)) (V.open_ (coverSnd _)) at hk
    rw [hsnd] at hk
    exact hk.2
  · rintro ⟨h1, h2⟩ k
    change x ∈ prodRect D.π₁ D.π₂ (U.open_ (coverFst _)) (V.open_ (coverSnd _))
    rw [hfst, hsnd]
    refine ⟨h1, ?_⟩
    change D.π₂ x ∈ opensInter V.open_ β at h2
    rw [mem_opensInter] at h2
    exact h2 k

theorem inter_leftTuple_le_fst (D : KProdData sX sY sP) (U : FinAffineCover X)
    (V : FinAffineCover Y) (i : Fin U.m) {q : ℕ} (β : Fin (q + 1) → Fin V.m) :
    (D.cover U V).inter (D.leftTuple U V i β) ≤ D.π₁ ⁻¹ᵁ U.open_ i :=
  (D.inter_leftTuple U V i β).le.trans (prodRect_le_fst _ _ _ _)

theorem inter_leftTuple_le_snd (D : KProdData sX sY sP) (U : FinAffineCover X)
    (V : FinAffineCover Y) (i : Fin U.m) {q : ℕ} (β : Fin (q + 1) → Fin V.m) :
    (D.cover U V).inter (D.leftTuple U V i β) ≤ D.π₂ ⁻¹ᵁ V.inter β :=
  (D.inter_leftTuple U V i β).le.trans (prodRect_le_snd _ _ _ _)

/-- Pullback of sections of the chart `i` of `X` to the intersection over `(i, β)`. -/
def leftAlg (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y)
    (i : Fin U.m) {q : ℕ} (β : Fin (q + 1) → Fin V.m) :
    Sec sX (U.open_ i) →ₐ[K] Sec sP ((D.cover U V).inter (D.leftTuple U V i β)) :=
  secPullback D.h₁ (D.inter_leftTuple_le_fst U V i β)

/-- Pullback of sections of the intersection over `β` of `Y` to the intersection over
`(i, β)`. -/
def rightAlg (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y)
    (i : Fin U.m) {q : ℕ} (β : Fin (q + 1) → Fin V.m) :
    Sec sY (V.inter β) →ₐ[K] Sec sP ((D.cover U V).inter (D.leftTuple U V i β)) :=
  secPullback D.h₂ (D.inter_leftTuple_le_snd U V i β)

private theorem lift_bijective_of_eq (D : KProdData sX sY sP) {A : X.Opens} {B : Y.Opens}
    (hA : IsAffineOpen A) (hB : IsAffineOpen B) {O : P.Opens}
    (hO : O = prodRect D.π₁ D.π₂ A B) :
    Function.Bijective (Algebra.TensorProduct.lift
      (secPullback D.h₁ (hO.le.trans (prodRect_le_fst _ _ _ _)))
      (secPullback D.h₂ (hO.le.trans (prodRect_le_snd _ _ _ _)))
      (fun _ _ => Commute.all _ _)) := by
  subst hO
  exact D.rect_bij hA hB

/-- The sections over the intersection over `(i, β)` are the tensor product of the sections of
the chart `i` and of the intersection over `β`. -/
theorem leftRight_bijective [Y.IsSeparated] (D : KProdData sX sY sP) (U : FinAffineCover X)
    (V : FinAffineCover Y) (i : Fin U.m) {q : ℕ} (β : Fin (q + 1) → Fin V.m) :
    Function.Bijective (Algebra.TensorProduct.lift (D.leftAlg U V i β) (D.rightAlg U V i β)
      (fun _ _ => Commute.all _ _)) :=
  lift_bijective_of_eq D (U.isAffine i) (V.inter_isAffine β) (D.inter_leftTuple U V i β)

end KProdData

end ProductCover

section SchemeSlant

variable {K : Type u} [CommRing K] {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}

theorem le_inter_const (U : FinAffineCover X) (i : Fin U.m) (q : ℕ) :
    U.open_ i ≤ U.inter (fun _ : Fin (q + 1) => i) :=
  le_iInf fun _ => le_rfl

theorem inter_le_comp (V : FinAffineCover Y) {q q' : ℕ} (β : Fin (q + 1) → Fin V.m)
    (φ : Fin (q' + 1) → Fin (q + 1)) : V.inter β ≤ V.inter (β ∘ φ) :=
  le_iInf fun k => opensInter_le V.open_ β (φ k)

private lemma deRhamSecRes_secPullback {X' X₀ : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX₀ : X₀ ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X₀} (hf : f ≫ sX₀ = sX') {U₁ U₂ : X₀.Opens} {V₁ V₂ : X'.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ f ⁻¹ᵁ U₂) (n : ℕ)
    (θ : deRhamSec sX₀ U₂ n) :
    deRhamSecRes sX' hV n (deRhamMap (secPullback hf h₂) n θ) =
      deRhamMap (secPullback hf h₁) n (deRhamSecRes sX₀ hU n θ) := by
  rw [deRhamSecRes, deRhamSecRes, ← LinearMap.comp_apply, ← deRhamMap_comp,
    secRes_comp_secPullback' hf hU hV h₁ h₂, deRhamMap_comp, LinearMap.comp_apply]

namespace KProdData

/-- The slant functional along `τ` as a corner functional on the product cover: the corner is
the intersection over the chart `i` of `U` and the tuple of `τ`, and the values are `a`-forms
on the chart `i` modulo exact forms. -/
def cornerSlant [Y.IsSeparated] (D : KProdData sX sY sP) (U : FinAffineCover X)
    (V : FinAffineCover Y) (i : Fin U.m) {p q : ℕ} (τ : CornerFunctional sY V p q K) (a : ℕ) :
    CornerFunctional sP (D.cover U V) (a + p) q (FormsModExact K (Sec sX (U.open_ i)) a) where
  index := D.leftTuple U V i τ.index
  toLinearMap := slantForms (D.leftAlg U V i τ.index) (D.rightAlg U V i τ.index)
    (D.leftRight_bijective U V i τ.index) τ.toLinearMap a
  exact η := slantForms_diff _ _ _ τ.toLinearMap τ.exact a η
  face k θ := by
    refine slantForms_map_eq_zero (D.leftAlg U V i τ.index) (D.rightAlg U V i τ.index)
      (D.leftRight_bijective U V i τ.index) (D.leftAlg U V i (τ.index ∘ k.succAbove))
      (D.rightAlg U V i (τ.index ∘ k.succAbove))
      (D.leftRight_bijective U V i (τ.index ∘ k.succAbove))
      (secRes sY (opensInter_le_face V.open_ τ.index k))
      (secRes sP (opensInter_le_face (D.cover U V).open_ (D.leftTuple U V i τ.index) k))
      ?_ ?_ τ.toLinearMap (τ.face k) a θ
    · refine (secRes_comp_secPullback' D.h₁ (le_refl (U.open_ i))
        (opensInter_le_face (D.cover U V).open_ (D.leftTuple U V i τ.index) k)
        (D.inter_leftTuple_le_fst U V i τ.index)
        (D.inter_leftTuple_le_fst U V i (τ.index ∘ k.succAbove))).trans ?_
      rw [secRes_id, AlgHom.comp_id]
      rfl
    · exact secRes_comp_secPullback' D.h₂ _ _ _ _

theorem cornerSlant_toLinearMap [Y.IsSeparated] (D : KProdData sX sY sP) (U : FinAffineCover X)
    (V : FinAffineCover Y) (i : Fin U.m) {p q : ℕ} (τ : CornerFunctional sY V p q K) (a : ℕ) :
    (D.cornerSlant U V i τ a).toLinearMap =
      slantForms (D.leftAlg U V i τ.index) (D.rightAlg U V i τ.index)
        (D.leftRight_bijective U V i τ.index) τ.toLinearMap a :=
  rfl

end KProdData

/-- The component of a total cochain in Čech degree `0` at the chart `i`, as an `a`-form on the
chart modulo exact forms. -/
def chartForm (U : FinAffineCover X) (i : Fin U.m) (a : ℕ) :
    (cechDeRhamBicomplex sX U).totObj a →ₗ[K] FormsModExact K (Sec sX (U.open_ i)) a :=
  (exactForms K (Sec sX (U.open_ i)) a).mkQ ∘ₗ deRhamSecRes sX (le_inter_const U i 0) a ∘ₗ
    { toFun := fun x => x a 0 ⟨rfl⟩ (fun _ => i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem chartForm_apply (U : FinAffineCover X) (i : Fin U.m) (a : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj a) :
    chartForm U i a x = (exactForms K (Sec sX (U.open_ i)) a).mkQ
      (deRhamSecRes sX (le_inter_const U i 0) a (x a 0 ⟨rfl⟩ (fun _ => i))) :=
  rfl

theorem chartForm_boundary (U : FinAffineCover X) (i : Fin U.m) (a : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj a)
    (hx : x ∈ (cechDeRhamComplex sX U).boundaries (Int.ofNat a)) : chartForm U i a x = 0 := by
  cases a with
  | zero =>
    obtain ⟨η, hη⟩ := hx
    have hη0 : η = 0 := Subsingleton.elim (α := PUnit) _ _
    rw [hη0, map_zero] at hη
    rw [← hη]
    exact (chartForm U i 0).map_zero
  | succ k =>
    obtain ⟨y, rfl⟩ := ((cechDeRhamComplex sX U).mem_boundaries_succ_iff (Int.ofNat k) x).mp hx
    suffices key : ∀ z : (cechDeRhamBicomplex sX U).totObj k,
        chartForm U i (k + 1) ((cechDeRhamBicomplex sX U).totD k z) = 0 from key y
    intro y
    change (exactForms K _ (k + 1)).mkQ (deRhamSecRes sX _ (k + 1)
      ((cechDeRhamBicomplex sX U).totD k y (k + 1) 0 ⟨rfl⟩ (fun _ => i))) = 0
    rw [KBicomplex.totD_succ_zero]
    change (exactForms K _ (k + 1)).mkQ (deRhamSecRes sX _ (k + 1)
      (deRhamDiff K _ k (y k 0 ⟨rfl⟩ (fun _ => i)))) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, deRhamMap_diff]
    exact deRhamDiff_mem_exactForms K _ k _

/-- The class of a total cocycle at the chart `i`: its component in Čech degree `0`, modulo
exact forms. -/
def chartClass (U : FinAffineCover X) (i : Fin U.m) (a : ℕ) :
    (cechDeRhamComplex sX U).H (Int.ofNat a) →ₗ[K] FormsModExact K (Sec sX (U.open_ i)) a :=
  Submodule.liftQ _ ((chartForm U i a).comp ((cechDeRhamComplex sX U).cycles (Int.ofNat a)).subtype)
    (by
      rintro ⟨x, hx⟩ hb
      exact chartForm_boundary U i a x hb)

theorem chartClass_mkH (U : FinAffineCover X) (i : Fin U.m) (a : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj a)
    (hx : (cechDeRhamComplex sX U).d (Int.ofNat a) x = 0) :
    chartClass U i a ((cechDeRhamComplex sX U).mkH (Int.ofNat a) x hx) = chartForm U i a x :=
  rfl

/-- The cup piece of two pulled back cochains at the corner over the chart `i` and the tuple
`β`, as a wedge product of forms from the two factors. -/
theorem cupPiece'_leftTuple (D : KProdData sX sY sP) (U : FinAffineCover X)
    (V : FinAffineCover Y) (i : Fin U.m) {b c p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p)
    (hq : q₁ + q₂ = q) (x : (cechDeRhamBicomplex sX U).totObj b)
    (y : (cechDeRhamBicomplex sY V).totObj c) (hx : PLift (p₁ + q₁ = b))
    (hy : PLift (p₂ + q₂ = c)) (β : Fin (q + 1) → Fin V.m) :
    cupPiece' sP (D.cover U V) hp hq (((D.pr₁ U V).f (Int.ofNat b) x) p₁ q₁ hx)
        (((D.pr₂ U V).f (Int.ofNat c) y) p₂ q₂ hy) (D.leftTuple U V i β) =
      (-1 : ℤ) ^ (q₁ * p₂) • castForm' (K := K) hp
        (deRhamWedge K (Sec sP ((D.cover U V).inter (D.leftTuple U V i β))) p₁ p₂
          (deRhamMap (D.leftAlg U V i β) p₁
            (deRhamSecRes sX (le_inter_const U i q₁) p₁ (x p₁ q₁ hx (fun _ => i))))
          (deRhamMap (D.rightAlg U V i β) p₂
            (deRhamSecRes sY (inter_le_comp V β (finCongr (by omega) ∘ awBack q₁ q₂)) p₂
              (y p₂ q₂ hy (β ∘ (finCongr (by omega) ∘ awBack q₁ q₂)))))) := by
  simp only [cupPiece']
  congr 2
  rw [deRhamMap_wedge, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  refine congrArg₂ (fun s t => deRhamWedge K _ p₁ p₂ s t) ?_ ?_
  · have htx : KProdData.coverFst ∘ (D.leftTuple U V i β ∘ ⇑(finCongr (by omega)) ∘
        awFront q₁ q₂) = fun _ => i := by
      funext k
      simp [KProdData.coverFst, KProdData.leftTuple]
    change deRhamSecRes sP _ p₁ (deRhamMap (secPullback D.h₁ _) p₁ (x p₁ q₁ hx
      (KProdData.coverFst ∘ (D.leftTuple U V i β ∘ ⇑(finCongr (by omega)) ∘ awFront q₁ q₂)))) = _
    rw [deRhamSecRes_secPullback D.h₁ (htx ▸ le_inter_const U i q₁) _
      (D.inter_leftTuple_le_fst U V i β)]
    rw [deRhamSecRes_cech_congr sX U.open_ (x p₁ q₁ hx) htx _ (le_inter_const U i q₁)]
    rfl
  · have hty : KProdData.coverSnd ∘ (D.leftTuple U V i β ∘ ⇑(finCongr (by omega)) ∘
        awBack q₁ q₂) = β ∘ (finCongr (by omega) ∘ awBack q₁ q₂) := by
      funext k
      simp [KProdData.coverSnd, KProdData.leftTuple]
    change deRhamSecRes sP _ p₂ (deRhamMap (secPullback D.h₂ _) p₂ (y p₂ q₂ hy
      (KProdData.coverSnd ∘ (D.leftTuple U V i β ∘ ⇑(finCongr (by omega)) ∘ awBack q₁ q₂)))) = _
    rw [deRhamSecRes_secPullback D.h₂ (hty ▸ inter_le_comp V β (finCongr (by omega) ∘ awBack q₁ q₂))
      _ (D.inter_leftTuple_le_snd U V i β)]
    rw [deRhamSecRes_cech_congr sY V.open_ (y p₂ q₂ hy) hty _
      (inter_le_comp V β (finCongr (by omega) ∘ awBack q₁ q₂))]
    rfl

/-- A component of a total cochain, restricted along an inclusion and transported in degree,
is the component at an equal index. -/
theorem castForm'_deRhamSecRes_component {Z : Scheme.{u}} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    (W : FinAffineCover Z) {n p₂ q₂ p' q' : ℕ} (z : (cechDeRhamBicomplex sZ W).totObj n)
    (hp : p₂ = p') (hq : q₂ = q') (hz : PLift (p₂ + q₂ = n)) (hz' : PLift (p' + q' = n))
    {O : Z.Opens} (α : Fin (q₂ + 1) → Fin W.m) (α' : Fin (q' + 1) → Fin W.m)
    (hα : ∀ k : Fin (q₂ + 1), α k = α' (Fin.cast (by omega) k)) (hle : O ≤ W.inter α)
    (hle' : O ≤ W.inter α') :
    castForm' (K := K) hp (deRhamSecRes sZ hle p₂ (z p₂ q₂ hz α)) =
      deRhamSecRes sZ hle' p' (z p' q' hz' α') := by
  rcases hz with ⟨hz⟩
  rcases hz' with ⟨hz'⟩
  subst hp
  subst hq
  have hαα : α = α' := funext fun k => hα k
  subst hαα
  rw [castForm'_rfl]

/-- A corner functional kills a form restricted from an intersection over charts that all
belong to one face of its corner, whatever the degree transport. -/
theorem CornerFunctional.apply_castForm'_res_face {Z : Scheme.{u}}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {W : FinAffineCover Z} {p q : ℕ} {N : Type u}
    [AddCommGroup N] [Module K N] (τ : CornerFunctional sZ W p q N) {r q₂ : ℕ}
    (hr : r = p + 1) (β' : Fin (q₂ + 1) → Fin W.m) (k₀ : Fin (q + 2))
    (hβ : ∀ k, ∃ j, β' k = τ.index (k₀.succAbove j)) (hle : W.inter τ.index ≤ W.inter β')
    (θ : deRhamSec sZ (W.inter β') r) :
    τ.toLinearMap (castForm' (K := K) hr (deRhamSecRes sZ hle r θ)) = 0 := by
  subst hr
  have hle2 : W.inter (τ.index ∘ k₀.succAbove) ≤ W.inter β' := le_iInf fun k => by
    obtain ⟨j, hj⟩ := hβ k
    rw [hj]
    exact opensInter_le W.open_ (τ.index ∘ k₀.succAbove) j
  rw [castForm'_rfl, ← deRhamSecRes_comp_apply sZ (opensInter_le_face W.open_ τ.index k₀) hle2]
  exact τ.face k₀ _

/-- **The slant corner functional on a cross product of cochains.** At the corner over the
chart `i` and the tuple of `τ`, only the summand of the Alexander–Whitney cup product with
Čech degree `0` on the left survives: the others are killed either by the bidegree of the slant
or by the faces of `τ`. -/
theorem cornerSlant_cechCup [Y.IsSeparated] (D : KProdData sX sY sP) (U : FinAffineCover X)
    (V : FinAffineCover Y) (i : Fin U.m) {p q : ℕ} (τ : CornerFunctional sY V p q K)
    (a b c : ℕ) (x : (cechDeRhamBicomplex sX U).totObj b)
    (y : (cechDeRhamBicomplex sY V).totObj c) (h : PLift (a + p + 1 + (q + 1) = b + c)) :
    slantForms (D.leftAlg U V i τ.index) (D.rightAlg U V i τ.index)
        (D.leftRight_bijective U V i τ.index) τ.toLinearMap a
        (cechCup sP (D.cover U V) b c ((D.pr₁ U V).f (Int.ofNat b) x)
          ((D.pr₂ U V).f (Int.ofNat c) y) (a + p + 1) (q + 1) h (D.leftTuple U V i τ.index)) =
      if hb : b = a then
        τ.toLinearMap (y (p + 1) (q + 1) ⟨by have := h.down; omega⟩ τ.index) •
          (exactForms K (Sec sX (U.open_ i)) a).mkQ
            (deRhamSecRes sX (le_inter_const U i 0) a (x a 0 ⟨by omega⟩ (fun _ => i)))
      else 0 := by
  refine (congrArg (slantForms (D.leftAlg U V i τ.index) (D.rightAlg U V i τ.index)
    (D.leftRight_bijective U V i τ.index) τ.toLinearMap a)
    (cechCup_apply' sP (D.cover U V) b c _ _ _ _ h _)).trans ?_
  refine (map_sum _ _ _).trans ?_
  have hterm : ∀ (p₁ : Fin (a + p + 1 + 1)) (hc : p₁.1 ≤ b ∧ b - p₁.1 ≤ q + 1),
      slantForms (D.leftAlg U V i τ.index) (D.rightAlg U V i τ.index)
          (D.leftRight_bijective U V i τ.index) τ.toLinearMap a
          (cupPiece' sP (D.cover U V) (p₁ := p₁.1) (q₁ := b - p₁.1) (p₂ := a + p + 1 - p₁.1)
            (q₂ := q + 1 - (b - p₁.1)) (by omega) (by omega)
            (((D.pr₁ U V).f (Int.ofNat b) x) p₁.1 (b - p₁.1) ⟨by omega⟩)
            (((D.pr₂ U V).f (Int.ofNat c) y) (a + p + 1 - p₁.1) (q + 1 - (b - p₁.1))
              ⟨by have := h.down; omega⟩) (D.leftTuple U V i τ.index)) =
        (-1 : ℤ) ^ ((b - p₁.1) * (a + p + 1 - p₁.1)) •
          if hp : p₁.1 = a then
            τ.toLinearMap (castForm' (K := K) (show a + p + 1 - p₁.1 = p + 1 by omega)
              (deRhamSecRes sY (inter_le_comp V τ.index
                  (finCongr (by omega) ∘ awBack (b - p₁.1) (q + 1 - (b - p₁.1))))
                (a + p + 1 - p₁.1)
                (y (a + p + 1 - p₁.1) (q + 1 - (b - p₁.1)) ⟨by have := h.down; omega⟩
                  (τ.index ∘ (finCongr (by omega) ∘ awBack (b - p₁.1) (q + 1 - (b - p₁.1))))))) •
              (exactForms K (Sec sX (U.open_ i)) a).mkQ (castForm' (K := K) hp
                (deRhamSecRes sX (le_inter_const U i (b - p₁.1)) p₁.1
                  (x p₁.1 (b - p₁.1) ⟨by omega⟩ (fun _ => i))))
          else 0 := by
    intro p₁ hc
    rw [cupPiece'_leftTuple, map_zsmul, slantForms_castForm_wedge]
  rw [Finset.sum_eq_single (⟨a, by omega⟩ : Fin (a + p + 1 + 1))]
  · by_cases hb : b = a
    · subst hb
      rw [dite_eq_left (show b ≤ b ∧ b - b ≤ q + 1 by omega), hterm _ (by simp), dite_eq_left rfl,
        dite_eq_left rfl]
      rw [show (-1 : ℤ) ^ ((b - b) * (b + p + 1 - b)) = 1 by simp, one_smul]
      refine congrArg₂ (fun s t => s • (exactForms K (Sec sX (U.open_ i)) b).mkQ t) ?_ ?_
      · refine congrArg τ.toLinearMap ((castForm'_deRhamSecRes_component (K := K) V y
          (p₂ := b + p + 1 - b) (q₂ := q + 1 - (b - b)) (p' := p + 1) (q' := q + 1) (by omega)
          (by omega) ⟨by have := h.down; omega⟩ ⟨by have := h.down; omega⟩
          (τ.index ∘ (finCongr (by omega) ∘ awBack (b - b) (q + 1 - (b - b)))) τ.index
          (fun k => congrArg τ.index (Fin.ext (by simp [awBack])))
          (inter_le_comp V τ.index (finCongr (by omega) ∘ awBack (b - b) (q + 1 - (b - b))))
          le_rfl).trans ?_)
        exact LinearMap.congr_fun (deRhamSecRes_id sY (V.inter τ.index) (p + 1)) _
      · exact castForm'_deRhamSecRes_component (K := K) U x (p₂ := b) (q₂ := b - b) (p' := b)
          (q' := 0) rfl (Nat.sub_self b) ⟨by omega⟩ ⟨by omega⟩ (fun _ => i) (fun _ => i)
          (fun _ => rfl) (le_inter_const U i (b - b)) (le_inter_const U i 0)
    · rw [dite_eq_right hb]
      by_cases hc : a ≤ b ∧ b - a ≤ q + 1
      · rw [dite_eq_left hc, hterm _ hc, dite_eq_left rfl]
        have hlt : 1 ≤ b - a := by omega
        rw [CornerFunctional.apply_castForm'_res_face τ _ _ 0 (fun k => ⟨⟨b - a - 1 + k.1,
          by have := k.isLt; simp only [Fin.val_mk] at this; omega⟩,
          congrArg τ.index (Fin.ext (by simp [awBack]; omega))⟩), zero_smul,
          smul_zero]
      · rw [dite_eq_right hc, map_zero]
  · intro e _ he
    have hne : e.1 ≠ a := fun h => he (Fin.ext h)
    by_cases hc : e.1 ≤ b ∧ b - e.1 ≤ q + 1
    · rw [dite_eq_left hc, hterm e hc, dite_eq_right hne, smul_zero]
    · rw [dite_eq_right hc, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem deRhamMap_mem_exactForms {A B : Type u} [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →ₐ[K] B) (a : ℕ) {ω : deRhamModule K A a}
    (hω : ω ∈ exactForms K A a) : deRhamMap φ a ω ∈ exactForms K B a := by
  cases a with
  | zero =>
    have h0 : ω = 0 := hω
    rw [h0, map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨η, rfl⟩ := hω
    rw [deRhamMap_diff]
    exact deRhamDiff_mem_exactForms K B k _

private lemma mem_exactForms_of_chart (U : FinAffineCover X) (i : Fin U.m)
    (hi : U.open_ i = ⊤) (a : ℕ) (ω : deRhamSec sX ⊤ a)
    (h : (exactForms K (Sec sX (U.open_ i)) a).mkQ (deRhamSecRes sX (le_inter_const U i 0) a
      (deRhamSecRes sX (opensInter_le_of_le (fun _ => le_top) (fun _ : Fin 1 => i)) a ω)) = 0) :
    ω ∈ exactForms K (Sec sX ⊤) a := by
  rw [deRhamSecRes_comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  have h4 := deRhamMap_mem_exactForms (secRes sX (show (⊤ : X.Opens) ≤ U.open_ i from hi.ge)) a h
  rwa [← deRhamSecRes, deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply] at h4

/-- On an affine scheme, the class at a chart that is the whole scheme determines the
cohomology class: by the augmentation quasi-isomorphism every class comes from a closed global
form, and a global form that is exact on the chart is exact. -/
theorem chartClass_injective [IsAffine X] (U : FinAffineCover X) (i : Fin U.m)
    (hi : U.open_ i = ⊤) (a : ℕ) : Function.Injective (chartClass (sX := sX) U i a) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨w, rfl⟩ := ((cechDeRhamAug_isQuasiIso sX U) (Int.ofNat a)).2 z
  induction w using Submodule.Quotient.induction_on with | H w => ?_
  obtain ⟨ω, hω⟩ := w
  have h3 : ω ∈ exactForms K (Sec sX ⊤) a := mem_exactForms_of_chart U i hi a ω hz
  have h5 : (⟨ω, hω⟩ : (deRhamComplex K (Sec sX ⊤)).cycles (Int.ofNat a)) ∈
      (deRhamComplex K (Sec sX ⊤)).boundariesInCycles (Int.ofNat a) := by
    cases a with
    | zero =>
      have h0 : ω = 0 := h3
      change ω ∈ (deRhamComplex K (Sec sX ⊤)).boundaries (Int.ofNat 0)
      rw [h0]
      exact Submodule.zero_mem _
    | succ k =>
      obtain ⟨η, hη⟩ := h3
      exact ((deRhamComplex K (Sec sX ⊤)).mem_boundaries_succ_iff (Int.ofNat k) ω).mpr ⟨η, hη⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr h5, map_zero]

/-- On an affine scheme, two classes with the same class at a chart that is the whole scheme
are equal. -/
theorem H_dR_eq_of_chartClass_eq [IsAffine X] [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (U : FinAffineCover X) (i : Fin U.m) (hi : U.open_ i = ⊤) (a : ℕ)
    {θ θ' : H_dR sX hX (Int.ofNat a)}
    (h : chartClass U i a ((H_dR_equiv sX hX U (Int.ofNat a)).symm θ) =
      chartClass U i a ((H_dR_equiv sX hX U (Int.ofNat a)).symm θ')) : θ = θ' :=
  (H_dR_equiv sX hX U (Int.ofNat a)).symm.injective (chartClass_injective U i hi a h)

end SchemeSlant

section PushforwardCorner

variable {K : Type u} [Field K] {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}

theorem CornerFunctional.onH_H_equiv_mkH {Z : Scheme.{u}} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {W : FinAffineCover Z} {p q : ℕ} {N : Type u} [AddCommGroup N] [Module K N]
    (F : CornerFunctional sZ W p q N) (n : ℕ) (h : p + 1 + (q + 1) = n + 1) (m : ℕ)
    (e : Int.ofNat m = Int.ofNat (n + 1)) (x : (cechDeRhamComplex sZ W).obj (Int.ofNat m))
    (hx : (cechDeRhamComplex sZ W).d (Int.ofNat m) x = 0) :
    F.onH n h ((cechDeRhamComplex sZ W).H_equiv e
        ((cechDeRhamComplex sZ W).mkH (Int.ofNat m) x hx)) =
      F.toLinearMap (x (p + 1) (q + 1) ⟨by have := Int.ofNat.inj e; omega⟩ F.index) := by
  obtain rfl : m = n + 1 := Int.ofNat.inj e
  rfl

theorem H_dR_cast_H_dR_equiv {Z : Scheme.{u}} [Z.IsSeparated]
    (sZ : Z ⟶ Spec (CommRingCat.of K)) (hZ : Nonempty (FinAffineCover Z))
    (W : FinAffineCover Z) {m m' : ℤ} (e : m = m') (z : (cechDeRhamComplex sZ W).H m) :
    H_dR_cast sZ hZ e (H_dR_equiv sZ hZ W m z) =
      H_dR_equiv sZ hZ W m' ((cechDeRhamComplex sZ W).H_equiv e z) := by
  subst e
  rfl

theorem H_dR_equiv_symm_pullback_fst [X.IsSeparated] [P.IsSeparated] (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hP : Nonempty (FinAffineCover P))
    (U : FinAffineCover X) (V : FinAffineCover Y) (n : ℕ) (u : H_dR sX hX (Int.ofNat n)) :
    (H_dR_equiv sP hP (D.cover U V) (Int.ofNat n)).symm
        (H_dR_pullback D.h₁ hP hX (Int.ofNat n) u) =
      (D.pr₁ U V).mapH (Int.ofNat n) ((H_dR_equiv sX hX U (Int.ofNat n)).symm u) := by
  rw [H_dR_pullback_eq_pullbackChainMap D.h₁ hP hX (D.cover U V) U KProdData.coverFst
    (D.cover_le_fst U V)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

theorem H_dR_equiv_symm_pullback_snd [Y.IsSeparated] [P.IsSeparated] (D : KProdData sX sY sP)
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U : FinAffineCover X) (V : FinAffineCover Y) (n : ℕ) (v : H_dR sY hY (Int.ofNat n)) :
    (H_dR_equiv sP hP (D.cover U V) (Int.ofNat n)).symm
        (H_dR_pullback D.h₂ hP hY (Int.ofNat n) v) =
      (D.pr₂ U V).mapH (Int.ofNat n) ((H_dR_equiv sY hY V (Int.ofNat n)).symm v) := by
  rw [H_dR_pullback_eq_pullbackChainMap D.h₂ hP hY (D.cover U V) V KProdData.coverSnd
    (D.cover_le_snd U V)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- The chart class of the slant along `tr` of the `(a, d)` Künneth summand. -/
private def pushChart [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (U : FinAffineCover X) (i : Fin U.m) (a d : ℕ)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K) :
    HdRTensor sX hX sY hY (a + d) →ₗ[K] FormsModExact K (Sec sX (U.open_ i)) a :=
  chartClass U i a ∘ₗ (H_dR_equiv sX hX U (Int.ofNat a)).symm.toLinearMap ∘ₗ
    (TensorProduct.rid K (H_dR sX hX (Int.ofNat a))).toLinearMap ∘ₗ
    tr.lTensor (H_dR sX hX (Int.ofNat a)) ∘ₗ HdRTensor.proj sX hX sY hY a d rfl

private theorem pushChart_single [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U : FinAffineCover X) (V : FinAffineCover Y) (i : Fin U.m) {p q : ℕ}
    (τ : CornerFunctional sY V p q K) (a n : ℕ) (h : p + 1 + (q + 1) = n + 1) (b c : ℕ)
    (hbc : b + c = a + (n + 1)) (u : H_dR sX hX (Int.ofNat b)) (v : H_dR sY hY (Int.ofNat c)) :
    pushChart hX hY U i a (n + 1) (τ.onH_dR hY n h)
        (HdRTensor.cast sX hX sY hY hbc (HdRTensor.single sX hX sY hY b c (u ⊗ₜ[K] v))) =
      (D.cornerSlant U V i τ a).onH_dR hP (a + n) (by omega)
        (H_dR_kunnethMap D hX hY hP (a + (n + 1))
          (HdRTensor.cast sX hX sY hY hbc (HdRTensor.single sX hX sY hY b c (u ⊗ₜ[K] v)))) := by
  obtain ⟨u', rfl⟩ := (H_dR_equiv sX hX U (Int.ofNat b)).surjective u
  obtain ⟨v', rfl⟩ := (H_dR_equiv sY hY V (Int.ofNat c)).surjective v
  induction u' using Submodule.Quotient.induction_on with | H x' => ?_
  induction v' using Submodule.Quotient.induction_on with | H y' => ?_
  obtain ⟨x, hx⟩ := x'
  obtain ⟨y, hy⟩ := y'
  symm
  rw [H_dR_kunnethMap_cast, H_dR_kunnethMap_single_tmul,
    H_dR_cup_eq_cechCupH sP hP (D.cover U V) b c, H_dR_equiv_symm_pullback_fst,
    H_dR_equiv_symm_pullback_snd, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    H_dR_cast_H_dR_equiv]
  refine ((D.cornerSlant U V i τ a).onH_dR_equiv hP (a + n) _ _).trans ?_
  refine ((D.cornerSlant U V i τ a).onH_H_equiv_mkH (a + n) _ (b + c) _
    (cechCup sP (D.cover U V) b c ((D.pr₁ U V).f (Int.ofNat b) x)
      ((D.pr₂ U V).f (Int.ofNat c) y)) _).trans ?_
  refine (cornerSlant_cechCup D U V i τ a b c x y _).trans ?_
  by_cases hb : b = a
  · subst hb
    obtain rfl : c = n + 1 := by omega
    rw [dite_eq_left rfl]
    have hproj : HdRTensor.proj sX hX sY hY b (n + 1) rfl
        (HdRTensor.cast sX hX sY hY hbc (HdRTensor.single sX hX sY hY b (n + 1)
          (H_dR_equiv sX hX U (Int.ofNat b) (Submodule.Quotient.mk ⟨x, hx⟩) ⊗ₜ[K]
            H_dR_equiv sY hY V (Int.ofNat (n + 1)) (Submodule.Quotient.mk ⟨y, hy⟩)))) =
        H_dR_equiv sX hX U (Int.ofNat b) (Submodule.Quotient.mk ⟨x, hx⟩) ⊗ₜ[K]
          H_dR_equiv sY hY V (Int.ofNat (n + 1)) (Submodule.Quotient.mk ⟨y, hy⟩) :=
      HdRTensor.proj_single_self sX hX sY hY b (n + 1) _
    simp only [pushChart, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hproj, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, map_smul,
      LinearEquiv.symm_apply_apply, CornerFunctional.onH_dR_equiv]
    rfl
  · rw [dite_eq_right hb]
    have hproj : HdRTensor.proj sX hX sY hY a (n + 1) rfl
        (HdRTensor.cast sX hX sY hY hbc (HdRTensor.single sX hX sY hY b c
          (H_dR_equiv sX hX U (Int.ofNat b) (Submodule.Quotient.mk ⟨x, hx⟩) ⊗ₜ[K]
            H_dR_equiv sY hY V (Int.ofNat c) (Submodule.Quotient.mk ⟨y, hy⟩)))) = 0 :=
      HdRTensor.proj_single_ne sX hX sY hY (by omega) (Ne.symm hb) _
    simp only [pushChart, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hproj, map_zero, map_zero, map_zero, map_zero]

/-- **The Künneth pushforward along a corner functional, chart by chart.** Let `τ` be a corner
functional on `Y`, so that `τ.onH_dR` is a linear map on `H^{n+1}_dR(Y)`. Restricted to the
chart `i` of a cover of `X` and taken modulo exact forms, the pushforward of a class on the
product is the slant corner functional `cornerSlant` evaluated on that class: one applies `τ`
to the `(a, p + 1)` summand of the corner component of a representative on the product cover. -/
theorem chartClass_kunnethPushforward [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U : FinAffineCover X) (V : FinAffineCover Y) (i : Fin U.m) {p q : ℕ}
    (τ : CornerFunctional sY V p q K) (a n : ℕ) (h : p + 1 + (q + 1) = n + 1)
    (z : H_dR sP hP (Int.ofNat (a + (n + 1)))) :
    chartClass U i a ((H_dR_equiv sX hX U (Int.ofNat a)).symm
        (kunnethPushforward D hX hY hP a (n + 1) (τ.onH_dR hY n h) z)) =
      (D.cornerSlant U V i τ a).onH_dR hP (a + n) (by omega) z := by
  obtain ⟨t, rfl⟩ := (H_dR_kunnethEquiv D hX hY hP (a + (n + 1))).surjective z
  change chartClass U i a ((H_dR_equiv sX hX U (Int.ofNat a)).symm
      (kunnethPushforward D hX hY hP a (n + 1) (τ.onH_dR hY n h)
        (H_dR_kunnethMap D hX hY hP (a + (n + 1)) t))) =
    (D.cornerSlant U V i τ a).onH_dR hP (a + n) (by omega)
      (H_dR_kunnethMap D hX hY hP (a + (n + 1)) t)
  rw [kunnethPushforward_kunnethMap]
  change pushChart hX hY U i a (n + 1) (τ.onH_dR hY n h) t = _
  rw [HdRTensor.eq_sum_single sX hX sY hY (a + (n + 1)) t, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨w, hw⟩ : ∃ w, t e.1 (a + (n + 1) - e.1) ⟨by omega⟩ = w := ⟨_, rfl⟩
  rw [hw]
  clear hw
  induction w using TensorProduct.inductionOn with
  | tmul u v => exact pushChart_single D hX hY hP U V i τ a n h _ _ _ u v
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end PushforwardCorner

end HodgeComputer.CechDeRham
