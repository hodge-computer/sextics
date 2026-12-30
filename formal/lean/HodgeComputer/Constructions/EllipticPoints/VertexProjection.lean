import HodgeComputer.Constructions.EllipticPoints.GlobalLogMap
import HodgeComputer.Constructions.EllipticPoints.AffineComparison
import HodgeComputer.Constructions.EllipticPoints.PoincareMap

/-!
# Evaluation on a vertex of the covering complex

Projection to Čech degree zero is a chain map. On a single affine
chart its action on cohomology is inverse to the augmentation.
-/

noncomputable section
namespace EllipticPoints.Poincare.RingAtlas
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham Forms

variable {ι : Type} (U : RingAtlas ι) (a : Tuple ι 0)

def project (n : ℕ) : U.bicomp.totObj n →ₗ[ℂ] Ω (U.A a) n where
  toFun x := x n 0 ⟨rfl⟩ a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def proj : KChainMap U.bicomp.tot (deRhamComplex ℂ (U.A a)) where
  f n := match n with
    | Int.ofNat m => U.project a m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat _ => LinearMap.ext fun _ => (add_zero _).symm
    | Int.negSucc 0 => LinearMap.ext fun _ => (map_zero (U.project a 0)).symm
    | Int.negSucc (_+1) => LinearMap.ext fun _ => rfl

theorem proj_aug {R : Type} [CommRing R] [Algebra ℂ R]
    (v : ∀ {q} (α : Tuple ι q), R →ₐ[ℂ] U.A α)
    (hv : ∀ {q k} {α : Tuple ι q} {β : Tuple ι k} (h : Subtuple α β),
      (U.res h).comp (v α) = v β) :
    (U.proj a).comp (U.augment v hv) = deRhamComplexMap (v a) := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat m => exact LinearMap.ext fun _ => rfl
  | negSucc m => exact LinearMap.ext fun _ => rfl

variable {A B C : RingAtlas ι} (W : AtlasLaw A B C)

theorem proj_residue (n : ℕ) (z : ResidueLaw.Coh B.bicomp (n+2)) :
    (C.proj a).mapH (Int.ofNat (n+1)) (W.law.residue n z) =
      (W.T a).residue (W.r a) (W.cut a) n ((B.proj a).mapH (Int.ofNat (n+2)) z) := by
  obtain ⟨x,y,h,hx,hy,hz,he⟩ := W.law.residue_spec n z
  rw [he,hz]
  have hv : (W.T a).Coeff (W.r a) (B.project a (n+2) x) (C.project a (n+1) y) :=
    h (n+1) 0 rfl a
  obtain ⟨b,c,hl,hb⟩ := hv
  have hd : d (B.project a (n+2) x) = 0 := by
    have h' := congrFun (congrFun (congrFun (congrFun hx (n+3)) 0) ⟨rfl⟩) a
    rw [KBicomplex.totD_succ_zero] at h'
    exact h'
  refine Eq.symm ((Patch.residue_log (W.T a) (W.r a) (W.cut a) hl hd).trans ?_)
  have hd' : d (C.project a (n+1) y) = 0 := by
    have h' := congrFun (congrFun (congrFun (congrFun hy (n+2)) 0) ⟨rfl⟩) a
    rw [KBicomplex.totD_succ_zero] at h'
    exact h'
  exact (show ∀ (u v : Ω (C.A a) (n+1)) (hu : d u = 0) (hv : d v = 0),
    u = v → classOf u hu = classOf v hv from by rintro _ _ _ _ rfl; rfl) _ _ _ hd' hb

end EllipticPoints.Poincare.RingAtlas
