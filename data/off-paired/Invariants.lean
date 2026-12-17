import Proposal.BiForms

/-!
# Invariants and the bounds on their homogeneous degrees

After the two fractional coordinate substitutions, s²J, s²Jb and
s²Jbk are all polynomials in s. Expressing the invariants through
these three blocks clears the poles and keeps the two degrees at
most twelve, including the first variation.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Weierstrass

variable {F K : Type} [Field F] [Field K]

def invI (A D E H k b : K) : K := 216*A*E*b*k + 48*D*H^2*k + E^4

def invK (A D E H k b : K) : K :=
  -5832*A^2*b^2*k^2 - 540*A*E^3*b*k - 864*A*H^3*k^2 + 864*D^3*b^2*k -
    864*D^2*E*H*b*k + 72*D*E^2*H^2*k + E^6

def dotI (D E H k b : K) : K := -24*k*(6*D*b + E*H)

def dotK (A D E H k b : K) : K := 36*k*(108*A*H*b*k + 18*D*E^2*b - E^3*H)

def linear (J I R ξ : K) : K := -432*J^2*I*ξ + 3456*J^3*R

def cubic (J I R ξ : K) : K := ξ^3 + linear J I R ξ

/-- The basic representatives, with the three bounds in the
order first degree, second degree, parity. -/
structure Blocks (φ : F →+* K) (x : Fin 5 → K) (s a A D E k J b : K) : Prop where
  coord : Rep φ x 0 1 1 s
  ratio : Rep φ x 1 0 1 a
  base : Rep φ x 6 0 0 A
  odd : Rep φ x 3 0 1 D
  even : Rep φ x 2 0 0 E
  slope : Rep φ x 0 2 0 (s*k)
  disc : Rep φ x 0 4 0 (s^2*J)
  product : Rep φ x 0 3 1 (s^2*J*b)
  mix : Rep φ x 0 4 0 (s^2*J*b*k)

namespace Blocks

variable {φ : F →+* K} {x : Fin 5 → K} {s a A D E k J b H ξ : K}

theorem build (h₁ : x 1 = x 0*a) (h₂ : x 2 = s) {l i : K}
    (hl : Rep φ x 0 0 0 l) (hi : Rep φ x 0 0 0 i)
    (hk : s*k = l*s^2 + (2-l)) (hJ : J = k^2-4)
    (hb : (s^2-1)*b = 4*i*s) :
    Blocks φ x s a (1+a^6) (a^3/2) (a^2/3) k J b := by
  have ha : Rep φ x 1 0 1 a := Rep.ratio h₁
  have hs : Rep φ x 0 1 1 s := h₂ ▸ Rep.second
  have hc : Rep φ x 0 0 0 (2-l) := (Rep.num 2).sub hl
  have hn : Rep φ x 0 2 0 (s*k) :=
    ((hl.mul (hs.pow 2)).add (hc.grow 0 2)).congr hk.symm
  let T := l^2*s^2-(2-l)^2
  have ht : Rep φ x 0 2 0 T := ((hl.pow 2).mul (hs.pow 2)).sub ((hc.pow 2).grow 0 2)
  have hv : Rep φ x 0 2 0 (s^2-1) := (hs.pow 2).sub (Rep.one.grow 0 2)
  have he : s^2*J = (s^2-1)*T := by
    rw [hJ,mul_sub,← mul_pow,hk]
    unfold T; ring
  refine ⟨hs,ha,(Rep.one.grow 6 0).add (ha.pow 6),(ha.pow 3).divNat 2,
    (ha.pow 2).divNat 3,hn,(hv.mul ht).congr he.symm,?_,?_⟩
  · refine (((hi.scale 4).mul hs).mul ht).congr ?_
    rw [he]
    linear_combination -T*hb
  · refine (((hi.scale 4).mul ht).mul hn).congr ?_
    rw [he]
    linear_combination -T*k*hb

variable [CharZero K] (u : Blocks φ x s a A D E k J b) (hJ : J ≠ 0) (hH : H = 1/(4*J))
include u hJ hH

theorem first :
    Rep φ x 8 8 0 (s^4 * J^2 * invI A D E H k b) := by
  have p := (((u.base.mul u.even).mul u.mix).mul u.disc).scale 216
  have q := (((u.odd.mul (u.coord.pow 3)).mul u.slope).scale 3).grow 5 3
  have r := (u.even.pow 4).mul (u.disc.pow 2)
  refine ((p.add q).add r).congr ?_
  rw [invI,hH]
  field_simp
  ring

theorem second :
    Rep φ x 12 12 0 (s^6 * J^3 * invK A D E H k b) := by
  have p := (((u.base.pow 2).mul (u.mix.pow 2)).mul u.disc).scale 5832
  have q := (((u.base.mul (u.even.pow 3)).mul u.mix).mul (u.disc.pow 2)).scale 540
  have r := ((((u.base.mul (u.coord.pow 4)).mul (u.slope.pow 2)).scale 27).divNat 2).grow 6 4
  have t := ((((u.odd.pow 3).mul u.disc).mul u.mix).mul u.product).scale 864
  have v := (((((u.odd.pow 2).mul u.even).mul (u.coord.pow 2)).mul u.mix).mul u.disc).scale 216
  have w := (((((u.odd.mul (u.even.pow 2)).mul (u.coord.pow 3)).mul u.disc).mul u.slope).scale
    9).divNat 2
  have z := (u.even.pow 6).mul (u.disc.pow 3)
  refine ((((((p.neg.sub q).sub r).add (t.grow 3 1)).sub (v.grow 4 2)).add (w.grow 5 3)).add
    z).congr ?_
  rw [invK,hH]
  field_simp
  ring

theorem first_var :
    Rep φ x 8 8 1 (s^4 * a^3 * k * J * dotI D E H k b) := by
  have p := (((u.odd.mul u.coord).mul u.slope).mul u.mix).scale 6
  have q := ((u.even.mul (u.coord.pow 2)).mul (u.slope.pow 2)).divNat 4
  refine (((u.ratio.pow 3).mul ((p.grow 2 1).add (q.grow 3 2))).scale 24).neg.congr ?_
  rw [dotI,hH]
  field_simp
  ring

theorem second_var :
    Rep φ x 12 12 1 (s^6 * a^3 * k * J^2 * dotK A D E H k b) := by
  have p := (((u.base.mul (u.coord.pow 2)).mul u.mix).mul (u.slope.pow 2)).scale 27
  have q := (((((u.odd.mul (u.even.pow 2)).mul u.coord).mul u.disc).mul u.mix).mul u.slope).scale 18
  have r := ((((u.even.pow 3).mul (u.coord.pow 2)).mul u.disc).mul (u.slope.pow 2)).divNat 4
  have z := ((p.grow 3 2).add (q.grow 2 1)).sub (r.grow 3 2)
  refine (((u.ratio.pow 3).mul z).scale 36).congr ?_
  rw [dotK,hH]
  field_simp
  ring

theorem equation (hz : Rep φ x 4 4 0 (s^2*ξ)) :
    Rep φ x 12 12 0 (s^6 * cubic J (invI A D E H k b) (invK A D E H k b) ξ) := by
  have p := (((u.first hJ hH).mul hz).scale 432).neg
  have q := (u.second hJ hH).scale 3456
  refine ((hz.pow 3).add (p.add q)).congr ?_
  unfold cubic linear
  ring

theorem variation (hz : Rep φ x 4 4 0 (s^2*ξ)) :
    Rep φ x 12 12 1
      (s^6 * a^3 * k / J * linear J (dotI D E H k b) (dotK A D E H k b) ξ) := by
  have p := (((u.first_var hJ hH).mul hz).scale 432).neg
  have q := (u.second_var hJ hH).scale 3456
  refine (p.add q).congr ?_
  unfold linear
  field_simp
  ring

end Blocks
end OffPaired.Weierstrass
