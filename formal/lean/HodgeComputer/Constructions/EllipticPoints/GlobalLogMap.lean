import HodgeComputer.Constructions.EllipticPoints.AtlasLaw
import HodgeComputer.Constructions.EllipticPoints.CechAugment
import HodgeComputer.Constructions.EllipticPoints.ResidueCech

/-!
# A residue morphism to the cohomology of a scheme

Send every class of the affine complement to the total complex of the
ambient charts, take the total logarithmic residue, and use the canonical
change of cover on the target. The computation theorem takes the local
corrections as inputs, including the resulting residues on overlaps.
-/

noncomputable section
namespace EllipticPoints.Poincare
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham Forms EllipticPoints.Cech

namespace RingAtlas

variable {X : Scheme.{0}} [X.IsSeparated] (s : X ⟶ Spec (CommRingCat.of ℂ))
  (hX : Nonempty (FinAffineCover X)) (V : FinAffineCover X)

/-- Pass from the atlas of section rings to the scheme's de Rham cohomology. -/
def publish (n : ℕ) : ResidueLaw.Coh (scheme s V).bicomp n ≃ₗ[ℂ] H_dR s hX n :=
  H_dR_equiv s hX V n

end RingAtlas

namespace AtlasLaw
variable {X : Scheme.{0}} [X.IsSeparated] {s : X ⟶ Spec (CommRingCat.of ℂ)}
  {V : FinAffineCover X} {A B : RingAtlas (Fin V.m)}
  (W : AtlasLaw A B (RingAtlas.scheme s V))
  (hX : Nonempty (FinAffineCover X))
  {R : Type} [CommRing R] [Algebra ℂ R]
  (v : ∀ {q} (α : Tuple (Fin V.m) q), R →ₐ[ℂ] B.A α)
  (hv : ∀ {q k} {α : Tuple (Fin V.m) q} {β : Tuple (Fin V.m) k} (h : Subtuple α β),
    (B.res h).comp (v α) = v β)

def global (n : ℕ) :
    (deRhamComplex ℂ R).H (Int.ofNat (n+2)) →ₗ[ℂ] H_dR s hX (Int.ofNat (n+1)) :=
  (RingAtlas.publish s hX V (n+1)).toLinearMap.comp
    ((W.law.residue n).comp ((B.augment v hv).mapH _))

variable (ω : Ω R 5) (c : B.Obj 4 0) (E : ResidueSections s V)

def placed : B.bicomp.totObj 5 := (B.augment v hv).f 5 ω

omit [X.IsSeparated] in
theorem placed_closed (hω : d ω = 0) : B.bicomp.totD 5 (placed v hv ω) = 0 := by
  have hd : (deRhamComplex ℂ R).d 5 ω = 0 := hω
  exact ((B.augment v hv).comm_apply 5 ω).trans
    ((congrArg ((B.augment v hv).f 6) hd).trans (map_zero _))

def changed : B.bicomp.totObj 5 :=
  placed v hv ω + B.bicomp.totD 4 (B.bicomp.totSingle (rfl : 4+0=4) c)

omit [X.IsSeparated] in
theorem changed_closed (hω : d ω = 0) :
    B.bicomp.totD 5 (changed v hv ω c) = 0 := by
  rw [changed,map_add,ResidueLaw.square,add_zero]
  exact placed_closed v hv ω hω

omit [X.IsSeparated] in
theorem same_class (hω : d ω = 0) :
    (B.augment v hv).mapH 5 (classOf ω hω) =
      ResidueLaw.cl (changed v hv ω c) (changed_closed v hv ω c hω) := by
  have h := placed_closed v hv ω hω
  apply (ResidueLaw.cl_eq h (changed_closed v hv ω c hω)).mpr
  refine ⟨-B.bicomp.totSingle (rfl : 4+0=4) c,?_⟩
  rw [map_neg,changed,sub_add_cancel_left]

variable (hV : W.L (B.onVertices v 5 ω + B.dh 4 0 c) E.vertices)
  (hE : W.L (B.dv 4 0 c) E.edges)
include hV hE

omit [X.IsSeparated] in
theorem changed_total :
    W.law.Total (changed v hv ω c) (cochain s V E.vertices E.edges) := by
  intro p q e
  have cases : (p = 4 ∧ q = 0) ∨ (p = 3 ∧ q = 1) ∨
      (p = 2 ∧ q = 2) ∨ (p = 1 ∧ q = 3) ∨ (p = 0 ∧ q = 4) := by omega
  unfold changed cochain
  simp only [Pi.add_apply]
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [KBicomplex.totD_succ_zero]
    have hv' : W.L (p := 4) (q := 0) (B.onVertices v 5 ω + B.dh 4 0 c)
        (show cechObj s V.open_ 4 0 from E.vertices + 0) := by
      simpa only [add_zero] using hV
    exact hv'
  · rw [KBicomplex.totD_succ_succ]
    have he' : W.L (p := 3) (q := 1)
        (0 + (B.dh 3 1 0 + (-1 : ℤ)^4 • B.dv 4 0 c))
        (show cechObj s V.open_ 3 1 from 0 + E.edges) := by
      simpa only [map_zero,zero_add,show (-1 : ℤ)^4 = 1 by decide,one_smul] using hE
    exact he'
  · rw [KBicomplex.totD_succ_succ]
    have hz : W.L (p := 2) (q := 2)
        (0 + (B.dh 2 2 0 + (-1 : ℤ)^3 • B.dv 3 1 0)) (0 + 0) := by
      rw [map_zero,map_zero,smul_zero,zero_add,zero_add,zero_add]
      exact W.law.zero
    exact hz
  · rw [KBicomplex.totD_succ_succ]
    have hz : W.L (p := 1) (q := 3)
        (0 + (B.dh 1 3 0 + (-1 : ℤ)^2 • B.dv 2 2 0)) (0 + 0) := by
      rw [map_zero,map_zero,smul_zero,zero_add,zero_add,zero_add]
      exact W.law.zero
    exact hz
  · rw [KBicomplex.totD_succ_succ]
    have hz : W.L (p := 0) (q := 4)
        (0 + (B.dh 0 4 0 + (-1 : ℤ)^1 • B.dv 1 3 0)) (0 + 0) := by
      rw [map_zero,map_zero,smul_zero,zero_add,zero_add,zero_add]
      exact W.law.zero
    exact hz

theorem global_of_correction (hω : d ω = 0) :
    W.global hX v hv 3 (classOf ω hω) = E.cohomologyClass hX := by
  have h := W.changed_total v hv ω c E hV hE
  have hc := changed_closed v hv ω c hω
  have t := W.law.residue_of_total h hc (W.law.closed h hc)
  change RingAtlas.publish s hX V 4
    (W.law.residue 3 ((B.augment v hv).mapH 5 (classOf ω hω))) = _
  rw [same_class v hv ω c hω,t]
  rfl

end AtlasLaw
end EllipticPoints.Poincare
