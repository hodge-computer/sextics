import HodgeComputer.Constructions.EllipticPoints.ReflectionPolynomial
import HodgeComputer.Constructions.EllipticPoints.GradientCover
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# The projective involution

The sign changes give a graded automorphism of the homogeneous
coordinate ring and hence an involution on Proj over the complex numbers.
Every open in the gradient cover is stable.
-/

noncomputable section
namespace EllipticPoints.Projective.Reflection
open AlgebraicGeometry CategoryTheory HomogeneousLocalization HomogeneousIdeal

theorem signed_homogeneous {p : P} {n : ℕ} (hp : p.IsHomogeneous n) :
    (reflect p).IsHomogeneous n := by
  let x : Index → P := changeSign MvPolynomial.X
  have h (i : Index) : (x i).IsHomogeneous 1 := by
    dsimp [x,changeSign,ε]
    split
    · rw [one_mul]; exact MvPolynomial.isHomogeneous_X _ _
    · rw [neg_one_mul]; exact (MvPolynomial.isHomogeneous_X _ _).neg
  have e := hp.aeval x h
  rw [one_mul] at e
  exact e

def τ : Cone →ₐ[ℂ] Cone := evaluate ((fixed_F c).trans equation_zero)

theorem τ_c (i : Index) : τ (c i) = ε i * c i := evaluate_c _ _

theorem τ_q (p : P) : τ (q p) = q (reflect p) := by
  rw [τ,evaluate_q,← eval_reflect,q_eq]

theorem τ_involutive (x : Cone) : τ (τ x) = x := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change τ (τ (q p)) = q p
  rw [τ_q,τ_q,← q_eq,eval_reflect,eval_reflect,twice]

def g : grade →+*ᵍ grade where
  toRingHom := τ.toRingHom
  map_mem := by
    rintro n _ ⟨p,hp,rfl⟩
    exact ⟨reflect p,signed_homogeneous hp,(τ_q p).symm⟩

theorem gg : g.comp g = GradedRingHom.id grade := GradedRingHom.ext τ_involutive

theorem hg : irrelevant grade ≤ HomogeneousIdeal.map g (irrelevant grade) := by
  refine toIdeal_le_toIdeal_iff.mp ((toIdeal_irrelevant_le grade).mpr ?_)
  intro n hn x hx
  have h := mem_irrelevant_of_mem grade hn (g.map_mem (show x ∈ grade n from hx))
  have h' : g (g x) ∈ (HomogeneousIdeal.map g (irrelevant grade)).toIdeal :=
    Ideal.mem_map_of_mem g.toRingHom h
  exact (show g (g x) = x from τ_involutive x) ▸ h'

def ι : X ⟶ X := Proj.map g hg

theorem involution : ι ≫ ι = 𝟙 X := by
  rw [ι,← Proj.map_comp]
  have h (f : grade →+*ᵍ grade) (hf : irrelevant grade ≤ HomogeneousIdeal.map f (irrelevant grade))
      (e : f = GradedRingHom.id grade) : Proj.map f hf = 𝟙 X := by
    subst f
    exact Proj.map_id
  exact h _ _ gg

instance : IsIso ι := ⟨ι,involution,involution⟩

theorem g_c (i : Index) : g (c i) = ε i * c i := τ_c i

theorem g_partialF (i : Index) : g (partialF i) = ε i * partialF i := by
  change τ (q _) = _
  rw [τ_q,reflect_derivative,reflect_F,map_mul,map_ε]
  rfl

theorem patch_ε (i : Index) : Proj.basicOpen grade (ε i) = ⊤ := by
  have h := Proj.basicOpen_mul grade (ε i) (ε i)
  rw [ε_sq,Proj.basicOpen_one,inf_idem] at h
  exact h.symm

theorem stable_frame (i : Index) : ι ⁻¹ᵁ patch (c i) = patch (c i) := by
  rw [ι,patch,Proj.map_preimage_basicOpen,g_c,Proj.basicOpen_mul,patch_ε,top_inf_eq]

theorem stable_normal (i : Index) : ι ⁻¹ᵁ patch (partialF i) = patch (partialF i) := by
  rw [ι,patch,Proj.map_preimage_basicOpen,g_partialF,Proj.basicOpen_mul,patch_ε,top_inf_eq]

theorem stable_atlas (u : Slot) : ι ⁻¹ᵁ atlas.open_ u = atlas.open_ u := by
  change ι ⁻¹ᵁ atlasOpen u = atlasOpen u
  rw [atlasOpen,Scheme.Hom.preimage_inf,stable_frame,stable_normal]

theorem g_coeff (f : Cone) (t : ℂ) :
    Away.map g f (coeffPart f t) = coeffPart (g f) t := by
  change Away.map g f (fromZeroRingHom _ _ (coefficient t)) =
    fromZeroRingHom _ _ (coefficient t)
  apply valPart_inj
  have hc : g (algebraMap ℂ Cone t) = algebraMap ℂ Cone t := τ.commutes t
  change Localization.mk (g (algebraMap ℂ Cone t))
    (⟨g 1,by simp⟩ : Submonoid.powers (g f)) =
      Localization.mk (algebraMap ℂ Cone t) 1
  rw [hc]
  congr 1
  exact Subtype.ext (map_one g)

theorem incl_overBase {d : ℕ} {b : Cone} (hb : b ∈ grade d) (hd : 0 < d) :
    incl (g.map_mem hb) hd ≫ ι ≫ base = incl (g.map_mem hb) hd ≫ base := by
  refine (Proj.awayι_comp_map_assoc g hg hd b hb base).trans ?_
  change Spec.map (CommRingCat.ofHom (Away.map g b)) ≫ incl hb hd ≫ base =
    incl (g.map_mem hb) hd ≫ base
  rw [incl_over hb hd, incl_over (g.map_mem hb) hd]
  have he : CommRingCat.ofHom (coeffPart b) ≫ CommRingCat.ofHom (Away.map g b) =
      CommRingCat.ofHom (coeffPart (g b)) := by
    ext t : 2
    exact g_coeff b t
  exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map he)

theorem overBase : ι ≫ base = base :=
  (Proj.mapAffineOpenCover _ hg).openCover.hom_ext _ _ fun s => incl_overBase s.2.2 s.1.2

end EllipticPoints.Projective.Reflection
