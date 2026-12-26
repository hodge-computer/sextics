import HodgeComputer.Constructions.EllipticPoints.CechRings

/-!
# Assemble a total residue law from patchwise normal derivatives

The local equation may change by a unit along any face. The target
is the Čech complex of the actual hypersurface in the application.
-/

noncomputable section
namespace EllipticPoints.Poincare
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

variable {ι : Type} {p q k : ℕ}

structure AtlasLaw (A B C : RingAtlas ι) where
  T : ∀ {q} (α : Tuple ι q), Patch (A.A α) (B.A α)
  r : ∀ {q} (α : Tuple ι q), A.A α →ₐ[ℂ] C.A α
  cut : ∀ {q} (α : Tuple ι q), r α (T α).f = 0
  open_square : ∀ {q k} {α : Tuple ι q} {β : Tuple ι k} (h : Subtuple α β),
    (B.res h).comp (T α).j = (T β).j.comp (A.res h)
  cut_square : ∀ {q k} {α : Tuple ι q} {β : Tuple ι k} (h : Subtuple α β),
    (C.res h).comp (r α) = (r β).comp (A.res h)
  associate : ∀ {q k} {α : Tuple ι q} {β : Tuple ι k} (h : Subtuple α β),
    ∃ u, IsUnit u ∧ A.res h (T α).f = u * (T β).f

namespace AtlasLaw
variable {A B C : RingAtlas ι} (W : AtlasLaw A B C)

def L (x : B.Obj (p+1) q) (y : C.Obj p q) :=
  ∀ α, (W.T α).Coeff (W.r α) (x α) (y α)

theorem res {x : B.Obj (p+1) q} {y : C.Obj p q} (hx : W.L x y)
    {α : Tuple ι q} {β : Tuple ι k} (h : Subtuple α β) :
    (W.T β).Coeff (W.r β) (deRhamMap (B.res h) _ (x α)) (deRhamMap (C.res h) _ (y α)) := by
  obtain ⟨u,hu,he⟩ := W.associate h
  exact (hx α).change (W.open_square h) (W.cut_square h) hu he

theorem face_sum {x : B.Obj (p+1) q} {y : C.Obj p q} (hx : W.L x y) :
    W.L (B.dv _ _ x) (C.dv _ _ y) := by
  intro α
  exact Patch.coeff_sum Finset.univ
    (fun j : Fin (q+2) => (-1 : ℤ)^j.val • deRhamMap (B.res (drop α j)) _ (x _))
    (fun j : Fin (q+2) => (-1 : ℤ)^j.val • deRhamMap (C.res (drop α j)) _ (y _))
    fun j => (W.res hx (drop α j)).zsmul _

theorem reduce {x : B.Obj (p+1) q} {y : C.Obj (p+1) q} (h : W.L (B.dh _ _ x) y) :
    ∃ z : B.Obj p q, ∃ u, W.L (x - B.dh _ _ z) u := by
  have h' (α : Tuple ι q) := Patch.Coeff.reduce (x := x α) (h α)
  choose z u hu using h'
  exact ⟨z,u,hu⟩

def law : ResidueLaw B.bicomp C.bicomp where
  L := W.L
  zero := fun _ => Patch.coeff_zero _ _ _
  sub h g := fun α => (h α).sub (g α)
  smul a h := fun α => (h α).smul a
  unique h g := funext fun α => (h α).unique (g α) (W.cut α)
  dh h := fun α => (h α).diff
  dv := W.face_sum
  reduce := W.reduce
  bottom h := funext fun α => (h α).bottom (W.cut α)

end AtlasLaw

namespace RingAtlas

variable {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ)) (V : FinAffineCover X)

theorem inter_le {α : Tuple (Fin V.m) q} {β : Tuple (Fin V.m) k} (h : Subtuple α β) :
    V.inter β ≤ V.inter α := by
  refine le_iInf fun i => ?_
  obtain ⟨j,hj⟩ := h i
  rw [← hj]
  exact opensInter_le _ _ j

def scheme : RingAtlas (Fin V.m) where
  A α := Sec s (V.inter α)
  res h := secRes s (inter_le V h)
  comp _ _ := secRes_comp _ _ _

theorem scheme_bicomp : (scheme s V).bicomp = cechDeRhamBicomplex s V := rfl

end RingAtlas
end EllipticPoints.Poincare
