import HodgeComputer.Constructions.EllipticPoints.TotalResidue
import HodgeComputer.Constructions.EllipticPoints.LogChange
import HodgeComputer.Constructions.CechDeRham.Complex

/-!
# Čech forms in affine coordinates

The rings in the construction below have restriction maps for every
inclusion of tuples of indices. Only the composition law is used. This
allows restriction to normalize a homogeneous coordinate even on a repeated
index. The alternating signs agree with CechDeRham.Local.
-/

noncomputable section
namespace EllipticPoints.Poincare
open HodgeComputer.CechDeRham

abbrev Tuple (ι : Type) (q : ℕ) := Fin (q+1) → ι

variable {ι : Type} {p q k m : ℕ}

def Subtuple (α : Tuple ι q) (β : Tuple ι k) : Prop :=
  ∀ i, ∃ j, β j = α i

theorem Subtuple.trans {α : Tuple ι q} {β : Tuple ι k} {γ : Tuple ι m}
    (h : Subtuple α β) (g : Subtuple β γ) : Subtuple α γ := by
  intro i
  obtain ⟨j,hj⟩ := h i
  obtain ⟨l,hl⟩ := g j
  exact ⟨l,hl.trans hj⟩

theorem drop (α : Tuple ι (q+1)) (j : Fin (q+2)) : Subtuple (α ∘ j.succAbove) α :=
  fun _ => ⟨_,rfl⟩

structure RingAtlas (ι : Type) where
  A : ∀ {q : ℕ}, Tuple ι q → Type
  [ring : ∀ {q} (α : Tuple ι q), CommRing (A α)]
  [alg : ∀ {q} (α : Tuple ι q), Algebra ℂ (A α)]
  res : ∀ {q k} {α : Tuple ι q} {β : Tuple ι k}, Subtuple α β → A α →ₐ[ℂ] A β
  comp : ∀ {q k m} {α : Tuple ι q} {β : Tuple ι k} {γ : Tuple ι m}
    (h : Subtuple α β) (g : Subtuple β γ), (res g).comp (res h) = res (h.trans g)

attribute [instance] RingAtlas.ring RingAtlas.alg

namespace RingAtlas

variable (U : RingAtlas ι)
abbrev Obj (p q : ℕ) := (α : Tuple ι q) → Ω (U.A α) p

def dh (p q : ℕ) : U.Obj p q →ₗ[ℂ] U.Obj (p+1) q where
  toFun x α := d (x α)
  map_add' _ _ := funext fun _ => d_add _ _
  map_smul' _ _ := funext fun _ => d_c _ _

def dv (p q : ℕ) : U.Obj p q →ₗ[ℂ] U.Obj p (q+1) where
  toFun x α := ∑ j : Fin (q+2), (-1 : ℤ)^j.val •
    deRhamMap (U.res (drop α j)) p (x (α ∘ j.succAbove))
  map_add' x y := by
    funext α
    simp only [Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    funext α
    simp only [Pi.smul_apply,RingHom.id_apply,map_smul,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem restrict_trans {α : Tuple ι q} {β : Tuple ι k} {γ : Tuple ι m}
    (h : Subtuple α β) (g : Subtuple β γ) (x : Ω (U.A α) p) :
    deRhamMap (U.res g) _ (deRhamMap (U.res h) _ x) =
      deRhamMap (U.res (h.trans g)) _ x := by
  rw [← LinearMap.comp_apply,← deRhamMap_comp,U.comp]

theorem restrict_congr (x : U.Obj p q) {α α' : Tuple ι q} {γ : Tuple ι m}
    (e : α = α') (h : Subtuple α γ) (h' : Subtuple α' γ) :
    deRhamMap (U.res h) p (x α) = deRhamMap (U.res h') p (x α') := by subst e; rfl

theorem dv_square (p q : ℕ) : (U.dv p (q+1)).comp (U.dv p q) = 0 := by
  refine LinearMap.ext fun x => ?_
  funext α
  change ∑ j : Fin (q+3), (-1 : ℤ)^j.val • deRhamMap (U.res (drop α j)) p
      (∑ i : Fin (q+2), (-1 : ℤ)^i.val • deRhamMap (U.res (drop (α ∘ j.succAbove) i)) p
        (x ((α ∘ j.succAbove) ∘ i.succAbove))) = 0
  simp_rw [map_sum,Finset.smul_sum,map_zsmul,smul_smul,← pow_add,restrict_trans]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun ji _ => (ji.1.succAbove ji.2,ji.2.predAbove ji.1))
    ?_ ?_ (by intros; exact Finset.mem_univ _) ?_
  · rintro ⟨j,i⟩ _
    dsimp only
    have eq : (α ∘ (j.succAbove i).succAbove) ∘ (i.predAbove j).succAbove =
        (α ∘ j.succAbove) ∘ i.succAbove := by
      funext l
      exact congrArg α (Fin.succAbove_succAbove_succAbove_predAbove j i l)
    rw [U.restrict_congr x eq _ ((drop (α ∘ j.succAbove) i).trans (drop α j)),
      parity_swap_succAbove_predAbove,neg_smul,add_neg_cancel]
  · intro ji _ _ he
    exact Fin.succAbove_ne _ _ (congrArg Prod.fst he)
  · intro ji _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove _ _) (predAbove_succAbove_swap _ _)

def bicomp : KBicomplex.{0,0} ℂ where
  obj := U.Obj
  dH := U.dh
  dV := U.dv
  dH_dH p q := LinearMap.ext fun x => funext fun α => d_d (x α)
  dV_dV := U.dv_square
  comm p q := by
    refine LinearMap.ext fun x => ?_
    funext α
    change ∑ j : Fin (q+2), (-1 : ℤ)^j.val • deRhamMap (U.res (drop α j)) (p+1)
      (d (x (α ∘ j.succAbove))) = deRhamDiff ℂ _ p
        (∑ j : Fin (q+2), (-1 : ℤ)^j.val • deRhamMap (U.res (drop α j)) p
          (x (α ∘ j.succAbove)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [map_zsmul,← d_map]
    rfl

end RingAtlas
end EllipticPoints.Poincare
