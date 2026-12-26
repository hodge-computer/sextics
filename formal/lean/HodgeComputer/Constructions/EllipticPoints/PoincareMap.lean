import HodgeComputer.Constructions.EllipticPoints.LogReduction

/-!
# The cohomological Poincaré residue on a smooth affine patch

For every q ≥ 2 we descend the coefficient of df/f to a complex-linear
map H^q(B) → H^(q-1)(C). Here B is the complement and C is any algebra
on f = 0. This works on the full cohomology, with no bound on pole orders.
-/

noncomputable section
namespace EllipticPoints.Poincare
open HodgeComputer.CechDeRham Forms

abbrev H (A : Type) [CommRing A] [Algebra ℂ A] (n : ℕ) := (deRhamComplex ℂ A).H n

variable {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing C] [Algebra ℂ C] {p : ℕ}

theorem class_eq_iff {x y : Ω A (p+1)} (hx : d x = 0) (hy : d y = 0) :
    classOf x hx = classOf y hy ↔ HasPrimitive (x-y) :=
  ((deRhamComplex ℂ A).mkH_eq_mkH_iff (Int.ofNat (p+1)) x y hx hy).trans
    ((deRhamComplex ℂ A).mem_boundaries_succ_iff (Int.ofNat p) _)

namespace Patch
variable (T : Patch A B) (r : A →ₐ[ℂ] C) (hr : r T.f = 0)

/-- The graph of the residue, using arbitrary logarithmic representatives. -/
def Graph (p : ℕ) (x : H B (p+2)) (y : H C (p+1)) : Prop :=
  ∃ (ω : Ω B (p+2)) (a : Ω A (p+1)) (b : Ω A (p+2))
    (_ : Log T.j T.f ω a b) (hw : d ω = 0) (ha : d (deRhamMap r _ a) = 0),
    x = classOf ω hw ∧ y = classOf (deRhamMap r _ a) ha

variable {T r} {x x' : H B (p+2)} {y y' : H C (p+1)}

theorem Graph.add (h : T.Graph r p x y) (g : T.Graph r p x' y') :
    T.Graph r p (x+x') (y+y') := by
  obtain ⟨ω,a,b,h,hw,ha,rfl,rfl⟩ := h
  obtain ⟨ω',a',b',g,hw',ha',rfl,rfl⟩ := g
  have hω : d (ω+ω') = 0 := by rw [d_add,hw,hw',add_zero]
  have he : d (deRhamMap r _ (a+a')) = 0 := by rw [map_add,d_add,ha,ha',add_zero]
  refine ⟨_,_,_,h.add g,hω,he,rfl,?_⟩
  simp only [map_add] at *
  rfl

theorem Graph.smul (h : T.Graph r p x y) (k : ℂ) :
    T.Graph r p (k • x) (k • y) := by
  obtain ⟨ω,a,b,h,hw,ha,rfl,rfl⟩ := h
  have hω : d (k • ω) = 0 := by rw [d_c,hw,smul_zero]
  have he : d (deRhamMap r _ (k • a)) = 0 := by rw [map_smul,d_c,ha,smul_zero]
  refine ⟨_,_,_,h.smul k,hω,he,rfl,?_⟩
  simp only [map_smul] at *
  rfl

include hr in
theorem Graph.unique (h : T.Graph r p x y) (g : T.Graph r p x y') : y = y' := by
  obtain ⟨ω,a,b,h,hw,ha,ex,rfl⟩ := h
  obtain ⟨ω',a',b',g,hw',ha',ex',rfl⟩ := g
  apply (class_eq_iff ha ha').mpr
  rw [← map_sub]
  exact T.residue_exact r hr (h.sub g) ((class_eq_iff hw hw').mp (ex.symm.trans ex'))

variable (T r)
include hr in
theorem total (p : ℕ) (x : H B (p+2)) : ∃ y, T.Graph r p x y := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    obtain ⟨ω,hw⟩ := x
    change Ω B (p+2) at ω
    change d ω = 0 at hw
    obtain ⟨ζ,a,b,h⟩ := T.reduce_closed hw
    have hc : d (ω - d ζ) = 0 := by rw [d_sub,hw,d_d,sub_zero]
    have he := T.residue_closed r hr h hc
    refine ⟨_,_,_,_,h,hc,he,?_,rfl⟩
    exact (class_eq_iff hw hc).mpr ⟨ζ,by rw [sub_sub_cancel]; rfl⟩

def residue (p : ℕ) : H B (p+2) →ₗ[ℂ] H C (p+1) where
  toFun x := (T.total r hr p x).choose
  map_add' x y := Graph.unique hr (T.total r hr p (x+y)).choose_spec
    ((T.total r hr p x).choose_spec.add (T.total r hr p y).choose_spec)
  map_smul' k x := Graph.unique hr (T.total r hr p (k • x)).choose_spec
    ((T.total r hr p x).choose_spec.smul k)

theorem residue_spec (p : ℕ) (x : H B (p+2)) :
    T.Graph r p x (T.residue r hr p x) := (T.total r hr p x).choose_spec

theorem residue_log {ω : Ω B (p+2)} {a : Ω A (p+1)} {b : Ω A (p+2)}
    (h : Log T.j T.f ω a b) (hw : d ω = 0) :
    T.residue r hr p (classOf ω hw) = classOf (deRhamMap r _ a) (T.residue_closed r hr h hw) :=
  Graph.unique hr (T.residue_spec r hr p _) ⟨_,_,_,h,hw,_,rfl,rfl⟩

theorem residue_regular (b : Ω A (p+2)) (hb : d b = 0) :
    T.residue r hr p ((deRhamComplexMap T.j).mapH _ (classOf b hb)) = 0 := by
  have h : d (deRhamMap T.j _ b) = 0 := by rw [d_map,hb,map_zero]
  refine (T.residue_log r hr (p := p) (Log.regular _ _ b) h).trans ?_
  apply (classOf_zero_iff _ _).mpr
  exact ⟨0,by rw [map_zero,map_zero]⟩

end Patch
end EllipticPoints.Poincare
