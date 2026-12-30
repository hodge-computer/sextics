import HodgeComputer.Constructions.EllipticPoints.LogFunction

/-!
# Change of chart for logarithmic forms

Multiplying the equation of the hypersurface by a unit changes dlog(f)
by a regular form. This gives compatibility of the residue with changes
of projective frame as well as with restriction to smaller opens.
-/

noncomputable section
namespace EllipticPoints.Poincare
open HodgeComputer.CechDeRham Interior
variable {A B C A' B' C' : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing C] [Algebra ℂ C] [CommRing A'] [Algebra ℂ A'] [CommRing B'] [Algebra ℂ B']
  [CommRing C'] [Algebra ℂ C'] {p : ℕ}

theorem wedge_product (u f : A) (a : Ω A p) :
    wedge (u*f) a = u • wedge f a + f • wedge u a := by
  apply Subtype.ext
  change dx (u*f) * a.val = u • (dx f * a.val) + f • (dx u * a.val)
  rw [Derivation.leibniz,add_mul,smul_mul_assoc,smul_mul_assoc]

theorem num_product {u v : A} (hu : u*v = 1) (f : A) (a : Ω A p) (b : Ω A (p+1)) :
    num (u*f) a b = u • num f a (v • wedge u a + b) := by
  rw [num,num,wedge_product,smul_add,smul_add,smul_add,smul_comm f v,
    smul_smul u v,hu,one_smul,smul_smul,add_assoc]

theorem num_map (φ : A →ₐ[ℂ] A') (f : A) (a : Ω A p) (b : Ω A (p+1)) :
    deRhamMap φ _ (num f a b) = num (φ f) (deRhamMap φ _ a) (deRhamMap φ _ b) := by
  rw [num,map_add,wedge_map,deRhamMap_smul,num]

theorem map_square {j : A →ₐ[ℂ] B} {j' : A' →ₐ[ℂ] B'}
    {φ : A →ₐ[ℂ] A'} {ψ : B →ₐ[ℂ] B'}
    (e : ψ.comp j = j'.comp φ) (x : Ω A p) :
    deRhamMap ψ _ (deRhamMap j _ x) = deRhamMap j' _ (deRhamMap φ _ x) := by
  rw [← LinearMap.comp_apply,← deRhamMap_comp,e,deRhamMap_comp,LinearMap.comp_apply]

theorem Log.change {j : A →ₐ[ℂ] B} {j' : A' →ₐ[ℂ] B'}
    {φ : A →ₐ[ℂ] A'} {ψ : B →ₐ[ℂ] B'} {f : A} {f' : A'}
    {ω : Ω B (p+1)} {a : Ω A p} {b : Ω A (p+1)} (h : Log j f ω a b)
    (e : ψ.comp j = j'.comp φ) {u : A'} (hu : IsUnit u) (hf : φ f = u * f') :
    ∃ b', Log j' f' (deRhamMap ψ _ ω) (deRhamMap φ _ a) b' := by
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  have g := congrArg (deRhamMap ψ (p+1)) (show j f • ω = _ from h)
  have ef : ψ (j f) = j' (φ f) := AlgHom.congr_fun e f
  rw [deRhamMap_smul,ef,map_square e,num_map,hf,num_product hv,map_mul,
    deRhamMap_smul] at g
  refine ⟨v • wedge u (deRhamMap φ _ a) + deRhamMap φ _ b,?_⟩
  rw [mul_smul] at g
  exact (hu.map j').smul_left_cancel.mp g

namespace Patch
variable (T : Patch A B) (r : A →ₐ[ℂ] C)

/-- The graph on individual forms, before taking cohomology. -/
def Coeff (ω : Ω B (p+1)) (η : Ω C p) : Prop :=
  ∃ (a : Ω A p) (b : Ω A (p+1)), Log T.j T.f ω a b ∧ deRhamMap r _ a = η

variable {T r} {x x' : Ω B (p+1)} {y y' : Ω C p}

theorem coeff_zero (T : Patch A B) (r : A →ₐ[ℂ] C) (p : ℕ) :
    T.Coeff r (0 : Ω B (p+1)) 0 := ⟨_,_,Log.zero _ _ _,map_zero _⟩

theorem Coeff.add (h : T.Coeff r x y) (g : T.Coeff r x' y') :
    T.Coeff r (x+x') (y+y') := by
  obtain ⟨_,_,h,rfl⟩ := h
  obtain ⟨_,_,g,rfl⟩ := g
  exact ⟨_,_,h.add g,map_add _ _ _⟩

theorem Coeff.sub (h : T.Coeff r x y) (g : T.Coeff r x' y') :
    T.Coeff r (x-x') (y-y') := by
  obtain ⟨_,_,h,rfl⟩ := h
  obtain ⟨_,_,g,rfl⟩ := g
  exact ⟨_,_,h.sub g,map_sub _ _ _⟩

theorem Coeff.smul (h : T.Coeff r x y) (k : ℂ) : T.Coeff r (k • x) (k • y) := by
  obtain ⟨_,_,h,rfl⟩ := h
  exact ⟨_,_,h.smul k,map_smul _ _ _⟩

theorem Coeff.zsmul (h : T.Coeff r x y) (k : ℤ) : T.Coeff r (k • x) (k • y) := by
  rw [← Int.cast_smul_eq_zsmul ℂ k x,← Int.cast_smul_eq_zsmul ℂ k y]
  exact h.smul _

theorem coeff_sum {ι : Type} (s : Finset ι) (x : ι → Ω B (p+1)) (y : ι → Ω C p)
    (h : ∀ i, T.Coeff r (x i) (y i)) : T.Coeff r (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact coeff_zero _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

theorem Coeff.unique (h : T.Coeff r x y) (g : T.Coeff r x y') (hr : r T.f = 0) :
    y = y' := by
  obtain ⟨_,_,h,rfl⟩ := h
  obtain ⟨_,_,g,rfl⟩ := g
  exact h.unique g (T.inj _) r hr T.D T.normal

theorem Coeff.diff (h : T.Coeff r x y) : T.Coeff r (d x) (-d y) := by
  obtain ⟨_,_,h,rfl⟩ := h
  exact ⟨_,_,h.diff T.unit,by rw [map_neg,d_map]⟩

theorem Coeff.bottom {z : Ω B 0} {u : Ω C 0}
    (h : T.Coeff r (d z) u) (hr : r T.f = 0) : u = 0 := by
  obtain ⟨_,_,h,rfl⟩ := h
  exact T.log_function r hr h

theorem Coeff.reduce {u : Ω C (p+1)} (h : T.Coeff r (d x) u) :
    ∃ z : Ω B p, ∃ v : Ω C p, T.Coeff r (x - d z) v := by
  obtain ⟨a,b,h,_⟩ := h
  obtain ⟨z,a,b,hz⟩ := T.reduce (ω := x) ⟨_,h⟩
  exact ⟨z,_,a,b,hz,rfl⟩

theorem Coeff.change {T' : Patch A' B'} {r' : A' →ₐ[ℂ] C'}
    {φ : A →ₐ[ℂ] A'} {ψ : B →ₐ[ℂ] B'} {ρ : C →ₐ[ℂ] C'}
    (h : T.Coeff r x y) (e : ψ.comp T.j = T'.j.comp φ) (e' : ρ.comp r = r'.comp φ)
    {u : A'} (hu : IsUnit u) (hf : φ T.f = u * T'.f) :
    T'.Coeff r' (deRhamMap ψ _ x) (deRhamMap ρ _ y) := by
  obtain ⟨_,_,h,rfl⟩ := h
  obtain ⟨b,hb⟩ := h.change e hu hf
  exact ⟨_,b,hb,(map_square e' _).symm⟩

end Patch
end EllipticPoints.Poincare
