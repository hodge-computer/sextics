import HodgeComputer.Constructions.EllipticPoints.AmbientFrame

/-!
# The local pair is the pullback of the global pair

In the same ambient open, J = 0 is the preimage of X and D(J) is the
preimage of its projective complement. Both squares are cartesian as
squares of schemes.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace.Frame
open AlgebraicGeometry CategoryTheory Forms MvPolynomial HomogeneousLocalization
open EllipticPoints.Affine (U coord j W)
attribute [local instance] MvPolynomial.gradedAlgebra

variable (χ : ℂ) (hχ : χ^6 = -1)

def pass : R →+* Part (c 0) := Away.map quotient a

theorem pass_mk (n : ℕ) (p : P) (hp : p ∈ polyGrade (n • 1)) :
    pass (Away.mk polyGrade ha n p hp) =
      Away.mk grade (c_mem 0) n (q p) (quotient.map_mem hp) :=
  Away.map_mk quotient a ha n p hp

theorem chart_aeval :
    (chartAlgebraMap χ hχ).toRingHom.comp pass =
      value (p := a) (atOne χ Affine.coord (j W)) (unit χ Affine.coord (j W)) := by
  apply RingHom.ext
  intro b
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective polyGrade ha b
  have h : aeval (atOne χ Affine.coord (j W)) a * (1 : U) = 1 := by rw [a,aeval_X,mul_one]; rfl
  rw [RingHom.comp_apply,pass_mk,value_mk _ ha _ _ h,one_pow,mul_one]
  have hp' : q p ∈ grade (n • 1) := quotient.map_mem hp
  change j (toChart χ hχ (Away.mk grade (c_mem 0) n (q p) hp')) = aeval (chartCoord χ) p
  rw [toChart_fraction,← chart_origin,← eval_map]
  rfl

theorem cut_square :
    specMap Chart.Ambient.cut ≫ chart χ = embedding χ hχ ≫ AmbientSpace.cut := by
  rw [chart,point_atOne,Chart.Ambient.cut_x,Chart.Ambient.cut_w,embedding_eq,Category.assoc]
  have he : incl (c_mem 0) (by decide) ≫ AmbientSpace.cut =
      Spec.map (CommRingCat.ofHom pass) ≫
        Proj.awayι polyGrade a ha (by decide) :=
    Proj.awayι_comp_map quotient irrelevant_le (by decide) _ ha
  rw [he,specMap,← Category.assoc,← Spec.map_comp,point]
  exact congrArg (fun u : Away polyGrade a →+* U =>
    Spec.map (CommRingCat.ofHom u) ≫ Proj.awayι polyGrade a ha (by decide))
      (chart_aeval χ hχ).symm

theorem cut_pullback : IsPullback (specMap Chart.Ambient.cut)
    (embedding χ hχ) (chart χ) AmbientSpace.cut := by
  have := chart_open χ hχ
  apply IsOpenImmersion.isPullback _ _ _ _ (cut_square χ hχ).symm
  rw [chart_range χ hχ,Scheme.Hom.preimage_inf,basic,basic,cut_patch,cut_patch,
    Explicit.image_chart]
  rfl

theorem complement_pullback : IsPullback (specMap Chart.Ambient.restrict)
    (specMap (toOpen χ hχ)) (chart χ) inclusion := by
  have := chart_open χ hχ
  apply IsOpenImmersion.isPullback _ _ _ _ (complement_square χ hχ).symm
  rw [chart_range χ hχ,Scheme.Hom.preimage_inf,preimage,preimage,open_range,AmbientSpace.t,
    PrimeSpectrum.basicOpen_mul]
  rfl

theorem closed_map : IsClosedImmersion (specMap Chart.Ambient.cut) :=
  IsClosedImmersion.spec_of_surjective _ Chart.Ambient.cut_surjective

end EllipticPoints.Projective.AmbientSpace.Frame
