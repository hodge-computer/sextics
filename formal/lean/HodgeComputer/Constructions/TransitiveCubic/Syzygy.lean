import HodgeComputer.Constructions.TransitiveCubic.Covariants
import HodgeComputer.Constructions.TransitiveCubic.Functorial
import HodgeComputer.Constructions.PolynomialEncoding.KroneckerCheck
import Mathlib.Tactic.IntervalCases

/-! Exact polynomial proof of the classical cubic syzygy
`27 * J^2 = 108 * Theta^3 + 36 * s4Num * Theta * H^4 - s6Num * H^6 + U * (...)`
for every six-coefficient plane cubic `U = a*x^3 + b*y^3 + c*z^3 + d*x^2*y + e*y^2*z + f*x^2*z`
on the affine chart `z = 1`, over any commutative ring `K`.

Proof architecture:
1. Evaluate the syzygy difference at the optimal torus gauge `f = x = y = z = 1` as a
   shared straight-line program in `(a, b, c, d, e)` over any `PolyOps` backend.
2. Certify vanishing in `MvPolynomial (Fin 5) ℤ` by `PolynomialEncoding.KroneckerCheck`:
   2D Kronecker in `(c, a)` at `(2^110, 2^1210)` × 3D grid `(b, d, e) ∈ [-5, 5] × [-9, 9]^2`,
   split across 19 independent `e`-slices checked directly by the kernel.
3. Lift from `(A, B, C, D, E, 1, 1, 1)` to generic `(a, b, c, d, e, f, x, y)` in
   `MvPolynomial (Fin 8) ℤ` via the unimodular torus-scaling endomorphism, then specialize to `K`.

Original cyclic proof and encoding by hodgepodgeconjecture; transitive adaptation for fqlx
with OpenAI Codex assistance; compact torus-scaling + Kronecker proof preserving the exact
theorem signature. -/

noncomputable section
namespace TransitiveCovariants.IdentityData
open PolynomialEncoding.KroneckerCheck MvPolynomial

/-! ### 1. Straight-Line Syzygy Program at `f = x = y = z = 1` -/

/-- Shared straight-line evaluation of `syzygyDiff a b c d e 1 1 1` given precomputed
`(a, c)`-constants `(a3, c3, k1, k2, k3, k4, k5)` over any `PolyOps` backend. -/
def syzygyDiffAt {α : Type*} (o : PolyOps α) (bind : α → (α → α) → α)
    (a c a3 c3 k1 k2 k3 k4 k5 b d e : α) : α :=
  bind (o.add a (o.add b (o.add c (o.add d (o.add e (o.ofInt 1)))))) fun u =>
  bind (o.add a3 (o.add d (o.ofInt 1))) fun m11 =>
  bind (o.add (o.mul (o.ofInt 3) b) e) fun m22 =>
  bind (o.mul d d) fun d2 =>
  bind (o.mul e e) fun e2 =>
  bind (o.sub (o.mul m22 c3) e2) fun c11 =>
  bind (o.sub e (o.mul d c3)) fun c12 =>
  bind (o.sub (o.mul d e) m22) fun c13 =>
  bind (o.sub (o.mul m11 c3) (o.ofInt 1)) fun c22 =>
  bind (o.sub d (o.mul m11 e)) fun c23 =>
  bind (o.sub (o.mul m11 m22) d2) fun c33 =>
  bind (o.add (o.add (o.mul m11 c11) (o.mul d c12)) c13) fun h0 =>
  bind (o.mul (o.ofInt 3) h0) fun h =>
  bind (o.add (o.add (o.mul a3 c11) (o.mul (o.mul (o.ofInt 2) d) c12)) (o.mul (o.ofInt 2) c13)) fun h0x =>
  bind (o.add (o.add (o.mul d c11) (o.mul (o.mul (o.ofInt 3) b) c22)) (o.mul (o.mul (o.ofInt 2) e) c23)) fun h0y =>
  bind (o.add (o.add c11 (o.mul e c22)) (o.mul c3 c33)) fun h0z =>
  bind (o.mul h0x h0x) fun xx =>
  bind (o.mul h0y h0y) fun yy =>
  bind (o.mul h0z h0z) fun zz =>
  bind (o.mul (o.ofInt 2) (o.mul h0x h0y)) fun xy2 =>
  bind (o.mul (o.ofInt 2) (o.mul h0x h0z)) fun xz2 =>
  bind (o.mul (o.ofInt 2) (o.mul h0y h0z)) fun yz2 =>
  bind (o.neg (o.add (o.add (o.add (o.mul c11 xx) (o.mul c22 yy)) (o.mul c33 zz))
    (o.add (o.add (o.mul c12 xy2) (o.mul c13 xz2)) (o.mul c23 yz2)))) fun B1 =>
  bind (o.sub (o.mul c (o.add (o.mul (o.ofInt (-9)) (o.mul b d)) (o.mul (o.ofInt 3) (o.mul d2 e)))) e2) fun s =>
  bind (o.mul b b) fun b2 =>
  bind (o.mul e2 e) fun e3 =>
  bind (o.add (o.mul k1 b2)
    (o.add (o.mul k2 e3)
    (o.add (o.mul k3 (o.sub b2 (o.mul b (o.mul d e))))
    (o.add (o.mul k4 (o.mul b (o.mul d2 d)))
    (o.add (o.mul k5 (o.mul d2 e2))
      (o.mul (o.ofInt 8) e3)))))) fun t =>
  bind (o.sub B1 (o.mul (o.mul (o.ofInt 3) s) (o.mul u h))) fun q =>
  bind (o.add a3 (o.add (o.mul (o.ofInt 2) d) (o.ofInt 2))) fun ux =>
  bind (o.add (o.mul (o.ofInt 3) b) (o.add d (o.mul (o.ofInt 2) e))) fun uy =>
  bind (o.add (o.add (o.mul c11 h0x) (o.mul c12 h0y)) (o.mul c13 h0z)) fun p1 =>
  bind (o.add (o.add (o.mul c12 h0x) (o.mul c22 h0y)) (o.mul c23 h0z)) fun p2 =>
  bind (o.add (o.add (o.mul c13 h0x) (o.mul c23 h0y)) (o.mul c33 h0z)) fun p3 =>
  bind (o.sub e (o.mul d c3)) fun xdc12 =>
  bind (o.sub (o.mul d e) m22) fun xdc13 =>
  bind (o.sub (o.mul a3 c3) (o.ofInt 2)) fun xdc22 =>
  bind (o.sub (o.mul (o.ofInt 2) d) (o.mul a3 e)) fun xdc23 =>
  bind (o.sub (o.mul a3 m22) (o.mul (o.ofInt 2) d2)) fun xdc33 =>
  bind (o.add (o.mul (o.mul (o.ofInt 2) d) xdc12) (o.mul (o.ofInt 2) xdc13)) fun xdh0x =>
  bind (o.add (o.mul (o.mul (o.ofInt 3) b) xdc22) (o.mul (o.mul (o.ofInt 2) e) xdc23)) fun xdh0y =>
  bind (o.add (o.mul e xdc22) (o.mul c3 xdc33)) fun xdh0z =>
  bind (o.sub
    (o.neg (o.add (o.add (o.mul xdc22 yy) (o.mul xdc33 zz))
      (o.add (o.add (o.mul xdc12 xy2) (o.mul xdc13 xz2)) (o.mul xdc23 yz2))))
    (o.mul (o.ofInt 2) (o.add (o.add (o.mul p1 xdh0x) (o.mul p2 xdh0y)) (o.mul p3 xdh0z)))) fun xdB =>
  bind (o.add (o.add (o.mul a3 c11) (o.mul d (o.add xdc12 c12))) (o.add xdc13 c13)) fun xdh0 =>
  bind (o.sub xdB (o.mul (o.mul (o.ofInt 9) s) (o.add (o.mul ux h0) (o.mul u xdh0)))) fun tx =>
  bind (o.sub (o.mul (o.mul (o.ofInt 3) b) c3) (o.mul (o.ofInt 2) e2)) fun ydc11 =>
  bind (o.sub (o.mul d e) (o.mul (o.ofInt 3) b)) fun ydc13 =>
  bind (o.mul d c3) fun ydc22 =>
  bind (o.neg (o.add (o.mul d e) (o.mul m11 e))) fun ydc23 =>
  bind (o.add (o.mul d m22) (o.mul m11 (o.mul (o.ofInt 3) b))) fun ydc33 =>
  bind (o.add (o.add (o.mul a3 ydc11) (o.mul (o.mul (o.ofInt 2) d) e)) (o.mul (o.ofInt 2) ydc13)) fun ydh0x =>
  bind (o.add (o.add (o.mul d ydc11) (o.mul (o.mul (o.ofInt 3) b) ydc22)) (o.mul (o.mul (o.ofInt 2) e) ydc23)) fun ydh0y =>
  bind (o.add (o.add ydc11 (o.mul e ydc22)) (o.mul c3 ydc33)) fun ydh0z =>
  bind (o.sub
    (o.neg (o.add (o.add (o.add (o.mul ydc11 xx) (o.mul ydc22 yy)) (o.mul ydc33 zz))
      (o.add (o.add (o.mul e xy2) (o.mul ydc13 xz2)) (o.mul ydc23 yz2))))
    (o.mul (o.ofInt 2) (o.add (o.add (o.mul p1 ydh0x) (o.mul p2 ydh0y)) (o.mul p3 ydh0z)))) fun ydB =>
  bind (o.add (o.add (o.mul m11 ydc11) (o.mul d c11)) (o.add (o.mul d e) ydc13)) fun ydh0 =>
  bind (o.sub ydB (o.mul (o.mul (o.ofInt 9) s) (o.add (o.mul uy h0) (o.mul u ydh0)))) fun ty =>
  bind (o.add
    (o.sub (o.mul u (o.sub (o.mul h0x ty) (o.mul h0y tx)))
      (o.mul h0 (o.sub (o.mul ux ty) (o.mul uy tx))))
    (o.mul (o.mul (o.ofInt 2) q) (o.sub (o.mul ux h0y) (o.mul uy h0x)))) fun j =>
  bind (o.mul h h) fun h2 =>
  bind (o.mul h2 h) fun h3 =>
  bind (o.mul h2 h2) fun h4 =>
  bind (o.mul s s) fun s2 =>
  bind (o.mul s t) fun st =>
  bind (o.mul q q) fun q2 =>
  bind (o.mul (o.ofInt 27) (o.mul j j)) fun lhs =>
  bind (o.sub (o.add (o.mul (o.ofInt 108) (o.mul q2 q))
    (o.mul (o.mul (o.ofInt 36) s) (o.mul q h4))) (o.mul t (o.mul h3 h3))) fun rhs0 =>
  bind (o.mul (o.ofInt (-34992)) (o.mul (o.mul s2 s2) h)) fun i4 =>
  bind (o.sub (o.mul (o.ofInt (-8748)) (o.mul (o.mul s2 s) q))
    (o.mul (o.ofInt 2673) (o.mul (o.mul s2 t) h2))) fun i3 =>
  bind (o.sub (o.mul (o.ofInt 486) (o.mul st (o.mul q h)))
    (o.mul (o.ofInt 108) (o.mul (o.mul t t) h3))) fun i2 =>
  bind (o.add (o.sub (o.mul (o.ofInt 243) (o.mul t q2))
    (o.mul (o.ofInt 1944) (o.mul s2 (o.mul q h2))))
    (o.mul (o.ofInt 162) (o.mul st h4))) fun i1 =>
  bind (o.sub (o.mul (o.ofInt (-54)) (o.mul t (o.mul q h3)))
    (o.mul (o.ofInt 144) (o.mul s2 (o.mul h4 h)))) fun i0 =>
  bind (o.add i0 (o.mul u (o.add i1 (o.mul u (o.add i2 (o.mul u (o.add i3 (o.mul u i4)))))))) fun inner =>
  o.sub lhs (o.add rhs0 (o.mul u inner))

private lemma syzygyDiffAt_rel {α β : Type*} {o1 : PolyOps α} {o2 : PolyOps β} {R : α → β → Prop}
    {b1 : α → (α → α) → α} {b2 : β → (β → β) → β}
    (hR : PolyOpsRel o1 o2 R) (hb1 : ∀ x f, b1 x f = f x) (hb2 : ∀ x f, b2 x f = f x)
    {a1 c1 a31 c31 k11 k21 k31 k41 k51 b1v d1 e1 : α}
    {a2 c2 a32 c32 k12 k22 k32 k42 k52 b2v d2 e2 : β}
    (ha : R a1 a2) (hc : R c1 c2) (ha3 : R a31 a32) (hc3 : R c31 c32)
    (hk1 : R k11 k12) (hk2 : R k21 k22) (hk3 : R k31 k32) (hk4 : R k41 k42) (hk5 : R k51 k52)
    (hb : R b1v b2v) (hd : R d1 d2) (he : R e1 e2) :
    R (syzygyDiffAt o1 b1 a1 c1 a31 c31 k11 k21 k31 k41 k51 b1v d1 e1)
      (syzygyDiffAt o2 b2 a2 c2 a32 c32 k12 k22 k32 k42 k52 b2v d2 e2) := by
  unfold syzygyDiffAt
  have h1 := hR.rel_ofInt 1; have h2 := hR.rel_ofInt 2; have h3 := hR.rel_ofInt 3
  refine bind_rel hb1 hb2 (hR.rel_add ha (hR.rel_add hb (hR.rel_add hc (hR.rel_add hd (hR.rel_add he h1))))) fun hu => ?_
  refine bind_rel hb1 hb2 (hR.rel_add ha3 (hR.rel_add hd h1)) fun hm11 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_mul h3 hb) he) fun hm22 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hd hd) fun hd2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul he he) fun he2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul hm22 hc3) he2) fun hc11 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub he (hR.rel_mul hd hc3)) fun hc12 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul hd he) hm22) fun hc13 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul hm11 hc3) h1) fun hc22 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub hd (hR.rel_mul hm11 he)) fun hc23 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul hm11 hm22) hd2) fun hc33 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul hm11 hc11) (hR.rel_mul hd hc12)) hc13) fun hh0 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h3 hh0) fun hh => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul ha3 hc11) (hR.rel_mul (hR.rel_mul h2 hd) hc12)) (hR.rel_mul h2 hc13)) fun hh0x => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul hd hc11) (hR.rel_mul (hR.rel_mul h3 hb) hc22)) (hR.rel_mul (hR.rel_mul h2 he) hc23)) fun hh0y => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add hc11 (hR.rel_mul he hc22)) (hR.rel_mul hc3 hc33)) fun hh0z => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hh0x hh0x) fun hxx => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hh0y hh0y) fun hyy => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hh0z hh0z) fun hzz => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h2 (hR.rel_mul hh0x hh0y)) fun hxy2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h2 (hR.rel_mul hh0x hh0z)) fun hxz2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h2 (hR.rel_mul hh0y hh0z)) fun hyz2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_neg (hR.rel_add (hR.rel_add (hR.rel_add (hR.rel_mul hc11 hxx) (hR.rel_mul hc22 hyy)) (hR.rel_mul hc33 hzz))
    (hR.rel_add (hR.rel_add (hR.rel_mul hc12 hxy2) (hR.rel_mul hc13 hxz2)) (hR.rel_mul hc23 hyz2)))) fun hB1 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul hc (hR.rel_add (hR.rel_mul (hR.rel_ofInt (-9)) (hR.rel_mul hb hd)) (hR.rel_mul h3 (hR.rel_mul hd2 he)))) he2) fun hs => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hb hb) fun hb2v => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul he2 he) fun he3 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_mul hk1 hb2v) (hR.rel_add (hR.rel_mul hk2 he3)
    (hR.rel_add (hR.rel_mul hk3 (hR.rel_sub hb2v (hR.rel_mul hb (hR.rel_mul hd he))))
    (hR.rel_add (hR.rel_mul hk4 (hR.rel_mul hb (hR.rel_mul hd2 hd)))
    (hR.rel_add (hR.rel_mul hk5 (hR.rel_mul hd2 he2)) (hR.rel_mul (hR.rel_ofInt 8) he3)))))) fun ht => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub hB1 (hR.rel_mul (hR.rel_mul h3 hs) (hR.rel_mul hu hh))) fun hq => ?_
  refine bind_rel hb1 hb2 (hR.rel_add ha3 (hR.rel_add (hR.rel_mul h2 hd) h2)) fun hux => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_mul h3 hb) (hR.rel_add hd (hR.rel_mul h2 he))) fun huy => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul hc11 hh0x) (hR.rel_mul hc12 hh0y)) (hR.rel_mul hc13 hh0z)) fun hp1 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul hc12 hh0x) (hR.rel_mul hc22 hh0y)) (hR.rel_mul hc23 hh0z)) fun hp2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul hc13 hh0x) (hR.rel_mul hc23 hh0y)) (hR.rel_mul hc33 hh0z)) fun hp3 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub he (hR.rel_mul hd hc3)) fun hxdc12 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul hd he) hm22) fun hxdc13 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul ha3 hc3) h2) fun hxdc22 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul h2 hd) (hR.rel_mul ha3 he)) fun hxdc23 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul ha3 hm22) (hR.rel_mul h2 hd2)) fun hxdc33 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_mul (hR.rel_mul h2 hd) hxdc12) (hR.rel_mul h2 hxdc13)) fun hxdh0x => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_mul (hR.rel_mul h3 hb) hxdc22) (hR.rel_mul (hR.rel_mul h2 he) hxdc23)) fun hxdh0y => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_mul he hxdc22) (hR.rel_mul hc3 hxdc33)) fun hxdh0z => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_neg (hR.rel_add (hR.rel_add (hR.rel_mul hxdc22 hyy) (hR.rel_mul hxdc33 hzz))
    (hR.rel_add (hR.rel_add (hR.rel_mul hxdc12 hxy2) (hR.rel_mul hxdc13 hxz2)) (hR.rel_mul hxdc23 hyz2))))
    (hR.rel_mul h2 (hR.rel_add (hR.rel_add (hR.rel_mul hp1 hxdh0x) (hR.rel_mul hp2 hxdh0y)) (hR.rel_mul hp3 hxdh0z)))) fun hxdB => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul ha3 hc11) (hR.rel_mul hd (hR.rel_add hxdc12 hc12))) (hR.rel_add hxdc13 hc13)) fun hxdh0 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub hxdB (hR.rel_mul (hR.rel_mul (hR.rel_ofInt 9) hs) (hR.rel_add (hR.rel_mul hux hh0) (hR.rel_mul hu hxdh0)))) fun htx => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul (hR.rel_mul h3 hb) hc3) (hR.rel_mul h2 he2)) fun hydc11 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul hd he) (hR.rel_mul h3 hb)) fun hydc13 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hd hc3) fun hydc22 => ?_
  refine bind_rel hb1 hb2 (hR.rel_neg (hR.rel_add (hR.rel_mul hd he) (hR.rel_mul hm11 he))) fun hydc23 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_mul hd hm22) (hR.rel_mul hm11 (hR.rel_mul h3 hb))) fun hydc33 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul ha3 hydc11) (hR.rel_mul (hR.rel_mul h2 hd) he)) (hR.rel_mul h2 hydc13)) fun hydh0x => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul hd hydc11) (hR.rel_mul (hR.rel_mul h3 hb) hydc22)) (hR.rel_mul (hR.rel_mul h2 he) hydc23)) fun hydh0y => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add hydc11 (hR.rel_mul he hydc22)) (hR.rel_mul hc3 hydc33)) fun hydh0z => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_neg (hR.rel_add (hR.rel_add (hR.rel_add (hR.rel_mul hydc11 hxx) (hR.rel_mul hydc22 hyy)) (hR.rel_mul hydc33 hzz))
    (hR.rel_add (hR.rel_add (hR.rel_mul he hxy2) (hR.rel_mul hydc13 hxz2)) (hR.rel_mul hydc23 hyz2))))
    (hR.rel_mul h2 (hR.rel_add (hR.rel_add (hR.rel_mul hp1 hydh0x) (hR.rel_mul hp2 hydh0y)) (hR.rel_mul hp3 hydh0z)))) fun hydB => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul hm11 hydc11) (hR.rel_mul hd hc11)) (hR.rel_add (hR.rel_mul hd he) hydc13)) fun hydh0 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub hydB (hR.rel_mul (hR.rel_mul (hR.rel_ofInt 9) hs) (hR.rel_add (hR.rel_mul huy hh0) (hR.rel_mul hu hydh0)))) fun hty => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_sub (hR.rel_mul hu (hR.rel_sub (hR.rel_mul hh0x hty) (hR.rel_mul hh0y htx)))
    (hR.rel_mul hh0 (hR.rel_sub (hR.rel_mul hux hty) (hR.rel_mul huy htx))))
    (hR.rel_mul (hR.rel_mul h2 hq) (hR.rel_sub (hR.rel_mul hux hh0y) (hR.rel_mul huy hh0x)))) fun hj => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hh hh) fun hh2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hh2 hh) fun hh3 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hh2 hh2) fun hh4 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hs hs) fun hs2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hs ht) fun hst => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hq hq) fun hq2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul (hR.rel_ofInt 27) (hR.rel_mul hj hj)) fun hlhs => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_add (hR.rel_mul (hR.rel_ofInt 108) (hR.rel_mul hq2 hq))
    (hR.rel_mul (hR.rel_mul (hR.rel_ofInt 36) hs) (hR.rel_mul hq hh4))) (hR.rel_mul ht (hR.rel_mul hh3 hh3))) fun hrhs0 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul (hR.rel_ofInt (-34992)) (hR.rel_mul (hR.rel_mul hs2 hs2) hh)) fun hi4 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul (hR.rel_ofInt (-8748)) (hR.rel_mul (hR.rel_mul hs2 hs) hq))
    (hR.rel_mul (hR.rel_ofInt 2673) (hR.rel_mul (hR.rel_mul hs2 ht) hh2))) fun hi3 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul (hR.rel_ofInt 486) (hR.rel_mul hst (hR.rel_mul hq hh)))
    (hR.rel_mul (hR.rel_ofInt 108) (hR.rel_mul (hR.rel_mul ht ht) hh3))) fun hi2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_sub (hR.rel_mul (hR.rel_ofInt 243) (hR.rel_mul ht hq2))
    (hR.rel_mul (hR.rel_ofInt 1944) (hR.rel_mul hs2 (hR.rel_mul hq hh2))))
    (hR.rel_mul (hR.rel_ofInt 162) (hR.rel_mul hst hh4))) fun hi1 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul (hR.rel_ofInt (-54)) (hR.rel_mul ht (hR.rel_mul hq hh3)))
    (hR.rel_mul (hR.rel_ofInt 144) (hR.rel_mul hs2 (hR.rel_mul hh4 hh)))) fun hi0 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add hi0 (hR.rel_mul hu (hR.rel_add hi1 (hR.rel_mul hu (hR.rel_add hi2 (hR.rel_mul hu (hR.rel_add hi3 (hR.rel_mul hu hi4)))))))) fun hinner => ?_
  exact hR.rel_sub hlhs (hR.rel_add hrhs0 (hR.rel_mul hu hinner))

/-! ### 2. Kernel-Verified 2D Kronecker × 3D Grid Vanishing in `P5Z` -/

/-- Direct `ℤ` specialization of `syzygyDiffAt intOps bindI` (definitionally equal, avoiding
`PolyOps` record projections during kernel reduction). -/
private def evalF1Int (a c a3 c3 k1 k2 k3 k4 k5 b d e : ℤ) : ℤ :=
  bindI (Int.add a (Int.add b (Int.add c (Int.add d (Int.add e 1))))) fun u =>
  bindI (Int.add a3 (Int.add d 1)) fun m11 =>
  bindI (Int.add (Int.mul 3 b) e) fun m22 =>
  bindI (Int.mul d d) fun d2 =>
  bindI (Int.mul e e) fun e2 =>
  bindI (Int.sub (Int.mul m22 c3) e2) fun c11 =>
  bindI (Int.sub e (Int.mul d c3)) fun c12 =>
  bindI (Int.sub (Int.mul d e) m22) fun c13 =>
  bindI (Int.sub (Int.mul m11 c3) 1) fun c22 =>
  bindI (Int.sub d (Int.mul m11 e)) fun c23 =>
  bindI (Int.sub (Int.mul m11 m22) d2) fun c33 =>
  bindI (Int.add (Int.add (Int.mul m11 c11) (Int.mul d c12)) c13) fun h0 =>
  bindI (Int.mul 3 h0) fun h =>
  bindI (Int.add (Int.add (Int.mul a3 c11) (Int.mul (Int.mul 2 d) c12)) (Int.mul 2 c13)) fun h0x =>
  bindI (Int.add (Int.add (Int.mul d c11) (Int.mul (Int.mul 3 b) c22)) (Int.mul (Int.mul 2 e) c23)) fun h0y =>
  bindI (Int.add (Int.add c11 (Int.mul e c22)) (Int.mul c3 c33)) fun h0z =>
  bindI (Int.mul h0x h0x) fun xx =>
  bindI (Int.mul h0y h0y) fun yy =>
  bindI (Int.mul h0z h0z) fun zz =>
  bindI (Int.mul 2 (Int.mul h0x h0y)) fun xy2 =>
  bindI (Int.mul 2 (Int.mul h0x h0z)) fun xz2 =>
  bindI (Int.mul 2 (Int.mul h0y h0z)) fun yz2 =>
  bindI (Int.neg (Int.add (Int.add (Int.add (Int.mul c11 xx) (Int.mul c22 yy)) (Int.mul c33 zz))
    (Int.add (Int.add (Int.mul c12 xy2) (Int.mul c13 xz2)) (Int.mul c23 yz2)))) fun B1 =>
  bindI (Int.sub (Int.mul c (Int.add (Int.mul (-9) (Int.mul b d)) (Int.mul 3 (Int.mul d2 e)))) e2) fun s =>
  bindI (Int.mul b b) fun b2 =>
  bindI (Int.mul e2 e) fun e3 =>
  bindI (Int.add (Int.mul k1 b2)
    (Int.add (Int.mul k2 e3)
    (Int.add (Int.mul k3 (Int.sub b2 (Int.mul b (Int.mul d e))))
    (Int.add (Int.mul k4 (Int.mul b (Int.mul d2 d)))
    (Int.add (Int.mul k5 (Int.mul d2 e2))
      (Int.mul 8 e3)))))) fun t =>
  bindI (Int.sub B1 (Int.mul (Int.mul 3 s) (Int.mul u h))) fun q =>
  bindI (Int.add a3 (Int.add (Int.mul 2 d) 2)) fun ux =>
  bindI (Int.add (Int.mul 3 b) (Int.add d (Int.mul 2 e))) fun uy =>
  bindI (Int.add (Int.add (Int.mul c11 h0x) (Int.mul c12 h0y)) (Int.mul c13 h0z)) fun p1 =>
  bindI (Int.add (Int.add (Int.mul c12 h0x) (Int.mul c22 h0y)) (Int.mul c23 h0z)) fun p2 =>
  bindI (Int.add (Int.add (Int.mul c13 h0x) (Int.mul c23 h0y)) (Int.mul c33 h0z)) fun p3 =>
  bindI (Int.sub e (Int.mul d c3)) fun xdc12 =>
  bindI (Int.sub (Int.mul d e) m22) fun xdc13 =>
  bindI (Int.sub (Int.mul a3 c3) 2) fun xdc22 =>
  bindI (Int.sub (Int.mul 2 d) (Int.mul a3 e)) fun xdc23 =>
  bindI (Int.sub (Int.mul a3 m22) (Int.mul 2 d2)) fun xdc33 =>
  bindI (Int.add (Int.mul (Int.mul 2 d) xdc12) (Int.mul 2 xdc13)) fun xdh0x =>
  bindI (Int.add (Int.mul (Int.mul 3 b) xdc22) (Int.mul (Int.mul 2 e) xdc23)) fun xdh0y =>
  bindI (Int.add (Int.mul e xdc22) (Int.mul c3 xdc33)) fun xdh0z =>
  bindI (Int.sub
    (Int.neg (Int.add (Int.add (Int.mul xdc22 yy) (Int.mul xdc33 zz))
      (Int.add (Int.add (Int.mul xdc12 xy2) (Int.mul xdc13 xz2)) (Int.mul xdc23 yz2))))
    (Int.mul 2 (Int.add (Int.add (Int.mul p1 xdh0x) (Int.mul p2 xdh0y)) (Int.mul p3 xdh0z)))) fun xdB =>
  bindI (Int.add (Int.add (Int.mul a3 c11) (Int.mul d (Int.add xdc12 c12))) (Int.add xdc13 c13)) fun xdh0 =>
  bindI (Int.sub xdB (Int.mul (Int.mul 9 s) (Int.add (Int.mul ux h0) (Int.mul u xdh0)))) fun tx =>
  bindI (Int.sub (Int.mul (Int.mul 3 b) c3) (Int.mul 2 e2)) fun ydc11 =>
  bindI (Int.sub (Int.mul d e) (Int.mul 3 b)) fun ydc13 =>
  bindI (Int.mul d c3) fun ydc22 =>
  bindI (Int.neg (Int.add (Int.mul d e) (Int.mul m11 e))) fun ydc23 =>
  bindI (Int.add (Int.mul d m22) (Int.mul m11 (Int.mul 3 b))) fun ydc33 =>
  bindI (Int.add (Int.add (Int.mul a3 ydc11) (Int.mul (Int.mul 2 d) e)) (Int.mul 2 ydc13)) fun ydh0x =>
  bindI (Int.add (Int.add (Int.mul d ydc11) (Int.mul (Int.mul 3 b) ydc22)) (Int.mul (Int.mul 2 e) ydc23)) fun ydh0y =>
  bindI (Int.add (Int.add ydc11 (Int.mul e ydc22)) (Int.mul c3 ydc33)) fun ydh0z =>
  bindI (Int.sub
    (Int.neg (Int.add (Int.add (Int.add (Int.mul ydc11 xx) (Int.mul ydc22 yy)) (Int.mul ydc33 zz))
      (Int.add (Int.add (Int.mul e xy2) (Int.mul ydc13 xz2)) (Int.mul ydc23 yz2))))
    (Int.mul 2 (Int.add (Int.add (Int.mul p1 ydh0x) (Int.mul p2 ydh0y)) (Int.mul p3 ydh0z)))) fun ydB =>
  bindI (Int.add (Int.add (Int.mul m11 ydc11) (Int.mul d c11)) (Int.add (Int.mul d e) ydc13)) fun ydh0 =>
  bindI (Int.sub ydB (Int.mul (Int.mul 9 s) (Int.add (Int.mul uy h0) (Int.mul u ydh0)))) fun ty =>
  bindI (Int.add
    (Int.sub (Int.mul u (Int.sub (Int.mul h0x ty) (Int.mul h0y tx)))
      (Int.mul h0 (Int.sub (Int.mul ux ty) (Int.mul uy tx))))
    (Int.mul (Int.mul 2 q) (Int.sub (Int.mul ux h0y) (Int.mul uy h0x)))) fun j =>
  bindI (Int.mul h h) fun h2 =>
  bindI (Int.mul h2 h) fun h3 =>
  bindI (Int.mul h2 h2) fun h4 =>
  bindI (Int.mul s s) fun s2 =>
  bindI (Int.mul s t) fun st =>
  bindI (Int.mul q q) fun q2 =>
  bindI (Int.mul 27 (Int.mul j j)) fun lhs =>
  bindI (Int.sub (Int.add (Int.mul 108 (Int.mul q2 q)) (Int.mul (Int.mul 36 s) (Int.mul q h4)))
    (Int.mul t (Int.mul h3 h3))) fun rhs0 =>
  bindI (Int.mul (-34992) (Int.mul (Int.mul s2 s2) h)) fun i4 =>
  bindI (Int.sub (Int.mul (-8748) (Int.mul (Int.mul s2 s) q)) (Int.mul 2673 (Int.mul (Int.mul s2 t) h2))) fun i3 =>
  bindI (Int.sub (Int.mul 486 (Int.mul st (Int.mul q h))) (Int.mul 108 (Int.mul (Int.mul t t) h3))) fun i2 =>
  bindI (Int.add (Int.sub (Int.mul 243 (Int.mul t q2)) (Int.mul 1944 (Int.mul s2 (Int.mul q h2))))
    (Int.mul 162 (Int.mul st h4))) fun i1 =>
  bindI (Int.sub (Int.mul (-54) (Int.mul t (Int.mul q h3))) (Int.mul 144 (Int.mul s2 (Int.mul h4 h)))) fun i0 =>
  bindI (Int.add i0 (Int.mul u (Int.add i1 (Int.mul u (Int.add i2 (Int.mul u (Int.add i3 (Int.mul u i4)))))))) fun inner =>
  Int.sub lhs (Int.add rhs0 (Int.mul u inner))

private lemma evalF1Int_eq (a c a3 c3 k1 k2 k3 k4 k5 b d e : ℤ) :
    evalF1Int a c a3 c3 k1 k2 k3 k4 k5 b d e =
      syzygyDiffAt intOps bindI a c a3 c3 k1 k2 k3 k4 k5 b d e := rfl

private def syzygyBase : ℕ := 1 <<< 110
private def syzygyBase11 : ℕ := 1 <<< 1210

private lemma syzygyBase11_eq : syzygyBase ^ 11 = syzygyBase11 := by
  simp only [syzygyBase, syzygyBase11, Nat.shiftLeft_eq, one_mul, ← pow_mul]

private def pbC : PB5 := ⟨1, 0, 0, 0, 0, 1⟩
private def pbA : PB5 := ⟨0, 1, 0, 0, 0, 1⟩
private def pbB : PB5 := ⟨0, 0, 1, 0, 0, 5⟩
private def pbD : PB5 := ⟨0, 0, 0, 1, 0, 9⟩
private def pbE : PB5 := ⟨0, 0, 0, 0, 1, 9⟩

private def bindPB {β : Type} (x : PB5) (f : PB5 → β) : β :=
  match x with
  | ⟨d0, d1, d2, d3, d4, M⟩ => f ⟨d0, d1, d2, d3, d4, M⟩

private lemma bindPB_eq {β : Type} (x : PB5) (f : PB5 → β) : bindPB x f = f x := by
  cases x; rfl

private def pbRes : PB5 :=
  syzygyDiffAt pb5Ops bindPB pbA pbC
    (pb5Ops.mul (pb5Ops.ofInt 3) pbA) (pb5Ops.mul (pb5Ops.ofInt 3) pbC)
    (pb5Ops.mul (pb5Ops.ofInt 729) (pb5Ops.mul (pb5Ops.mul pbA pbA) (pb5Ops.mul pbC pbC)))
    (pb5Ops.mul (pb5Ops.ofInt 108) (pb5Ops.mul (pb5Ops.mul pbA pbA) pbC))
    (pb5Ops.mul (pb5Ops.ofInt 108) pbC)
    (pb5Ops.mul (pb5Ops.ofInt 108) (pb5Ops.mul pbC pbC))
    (pb5Ops.mul (pb5Ops.ofInt 72) pbC)
    pbB pbD pbE

private lemma syzygy_bounds_ok :
    (pbRes.d0 < 11 ∧ pbRes.d2 < 11 ∧ pbRes.d3 < 19 ∧ pbRes.d4 < 19 ∧ pbRes.M < syzygyBase) := by
  decide +kernel

private def kC1 : ℤ := Int.ofNat syzygyBase
private def kA2 : ℤ := Int.ofNat syzygyBase11
private def kA3 : ℤ := Int.mul 3 kA2
private def kC3 : ℤ := Int.mul 3 kC1
private def kK1 : ℤ := Int.mul 729 (Int.mul (Int.mul kA2 kA2) (Int.mul kC1 kC1))
private def kK2 : ℤ := Int.mul 108 (Int.mul (Int.mul kA2 kA2) kC1)
private def kK3 : ℤ := Int.mul 108 kC1
private def kK4 : ℤ := Int.mul 108 (Int.mul kC1 kC1)
private def kK5 : ℤ := Int.mul 72 kC1

private def checkSlice (e : ℤ) : Bool :=
  allRange (-5) 11 fun b => allRange (-9) 19 fun d =>
    evalF1Int kA2 kC1 kA3 kC3 kK1 kK2 kK3 kK4 kK5 b d e == 0

private lemma slice_m9 : checkSlice (-9) = true := by decide +kernel
private lemma slice_m8 : checkSlice (-8) = true := by decide +kernel
private lemma slice_m7 : checkSlice (-7) = true := by decide +kernel
private lemma slice_m6 : checkSlice (-6) = true := by decide +kernel
private lemma slice_m5 : checkSlice (-5) = true := by decide +kernel
private lemma slice_m4 : checkSlice (-4) = true := by decide +kernel
private lemma slice_m3 : checkSlice (-3) = true := by decide +kernel
private lemma slice_m2 : checkSlice (-2) = true := by decide +kernel
private lemma slice_m1 : checkSlice (-1) = true := by decide +kernel
private lemma slice_0  : checkSlice 0    = true := by decide +kernel
private lemma slice_p1 : checkSlice 1    = true := by decide +kernel
private lemma slice_p2 : checkSlice 2    = true := by decide +kernel
private lemma slice_p3 : checkSlice 3    = true := by decide +kernel
private lemma slice_p4 : checkSlice 4    = true := by decide +kernel
private lemma slice_p5 : checkSlice 5    = true := by decide +kernel
private lemma slice_p6 : checkSlice 6    = true := by decide +kernel
private lemma slice_p7 : checkSlice 7    = true := by decide +kernel
private lemma slice_p8 : checkSlice 8    = true := by decide +kernel
private lemma slice_p9 : checkSlice 9    = true := by decide +kernel

private lemma syzygy_grid_all (b d e : ℤ)
    (hb : b ∈ rangeInt (-5) 11) (hd : d ∈ rangeInt (-9) 19) (he : e ∈ rangeInt (-9) 19) :
    evalF1Int kA2 kC1 kA3 kC3 kK1 kK2 kK3 kK4 kK5 b d e = 0 := by
  have hslice (e0 : ℤ) (hs : checkSlice e0 = true) :
      evalF1Int kA2 kC1 kA3 kC3 kK1 kK2 kK3 kK4 kK5 b d e0 = 0 :=
    beq_iff_eq.mp (allRange_spec (-9) 19 _ (allRange_spec (-5) 11 _ hs b hb) d hd)
  rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
  rw [Finset.mem_range] at hk
  interval_cases k
  · exact hslice (-9) slice_m9
  · exact hslice (-8) slice_m8
  · exact hslice (-7) slice_m7
  · exact hslice (-6) slice_m6
  · exact hslice (-5) slice_m5
  · exact hslice (-4) slice_m4
  · exact hslice (-3) slice_m3
  · exact hslice (-2) slice_m2
  · exact hslice (-1) slice_m1
  · exact hslice 0 slice_0
  · exact hslice 1 slice_p1
  · exact hslice 2 slice_p2
  · exact hslice 3 slice_p3
  · exact hslice 4 slice_p4
  · exact hslice 5 slice_p5
  · exact hslice 6 slice_p6
  · exact hslice 7 slice_p7
  · exact hslice 8 slice_p8
  · exact hslice 9 slice_p9

private def syzygyDiffP5Z : P5Z :=
  let c : P5Z := MvPolynomial.X 0
  let a : P5Z := MvPolynomial.X 1
  let b : P5Z := MvPolynomial.X 2
  let d : P5Z := MvPolynomial.X 3
  let e : P5Z := MvPolynomial.X 4
  syzygyDiffAt poly5Ops letB a c
    (poly5Ops.mul (poly5Ops.ofInt 3) a) (poly5Ops.mul (poly5Ops.ofInt 3) c)
    (poly5Ops.mul (poly5Ops.ofInt 729) (poly5Ops.mul (poly5Ops.mul a a) (poly5Ops.mul c c)))
    (poly5Ops.mul (poly5Ops.ofInt 108) (poly5Ops.mul (poly5Ops.mul a a) c))
    (poly5Ops.mul (poly5Ops.ofInt 108) c)
    (poly5Ops.mul (poly5Ops.ofInt 108) (poly5Ops.mul c c))
    (poly5Ops.mul (poly5Ops.ofInt 72) c)
    b d e

private lemma syzygyDiffP5Z_zero : syzygyDiffP5Z = 0 := by
  have hrb : RespectsBound5 11 5 9 9 syzygyDiffP5Z pbRes := by
    have hR := respectsBound5Rel 11 5 9 9
    have hc := respectsBound5_X0 11 5 9 9
    have ha := respectsBound5_X1 11 5 9 9
    have hb := respectsBound5_X2 11 5 9 9
    have hd := respectsBound5_X3 11 5 9 9
    have he := respectsBound5_X4 11 5 9 9
    exact syzygyDiffAt_rel hR (fun _ _ => rfl) bindPB_eq ha hc
      (hR.rel_mul (hR.rel_ofInt 3) ha) (hR.rel_mul (hR.rel_ofInt 3) hc)
      (hR.rel_mul (hR.rel_ofInt 729) (hR.rel_mul (hR.rel_mul ha ha) (hR.rel_mul hc hc)))
      (hR.rel_mul (hR.rel_ofInt 108) (hR.rel_mul (hR.rel_mul ha ha) hc))
      (hR.rel_mul (hR.rel_ofInt 108) hc)
      (hR.rel_mul (hR.rel_ofInt 108) (hR.rel_mul hc hc))
      (hR.rel_mul (hR.rel_ofInt 72) hc)
      hb hd he
  obtain ⟨hd0, hd2, hd3, hd4, hM⟩ := syzygy_bounds_ok
  let pts : Fin 3 → Finset ℤ := ![rangeInt (-5) 11, rangeInt (-9) 19, rangeInt (-9) 19]
  refine mvPoly_eq_zero_of_kronecker2D_grid syzygyDiffP5Z 11 syzygyBase pts
    (fun m hm => lt_of_le_of_lt (hrb.1 m hm).1 hd0)
    (fun m hm j => by
      fin_cases j
      · simpa [pts, rangeInt_card] using lt_of_le_of_lt (hrb.1 m hm).2.2.1 hd2
      · simpa [pts, rangeInt_card] using lt_of_le_of_lt (hrb.1 m hm).2.2.2.1 hd3
      · simpa [pts, rangeInt_card] using lt_of_le_of_lt (hrb.1 m hm).2.2.2.2 hd4)
    (fun g hg => by
      have hg0 : (g 0).natAbs ≤ 5 := rangeInt_natAbs_le (-5) 11 5 (by omega) (by omega) _ (hg 0)
      have hg1 : (g 1).natAbs ≤ 9 := rangeInt_natAbs_le (-9) 19 9 (by omega) (by omega) _ (hg 1)
      have hg2 : (g 2).natAbs ≤ 9 := rangeInt_natAbs_le (-9) 19 9 (by omega) (by omega) _ (hg 2)
      exact lt_of_le_of_lt (hrb.2 g hg0 hg1 hg2) hM)
    (fun g hg => by
      rw [syzygyBase11_eq]
      have hR := poly5ToIntRel kC1 kA2 g
      have hc : MvPolynomial.eval (v2DK kC1 kA2 g) (MvPolynomial.X 0) = kC1 := by simp [v2DK]
      have ha : MvPolynomial.eval (v2DK kC1 kA2 g) (MvPolynomial.X 1) = kA2 := by simp [v2DK]
      have hb : MvPolynomial.eval (v2DK kC1 kA2 g) (MvPolynomial.X 2) = g 0 := by simp [v2DK]
      have hd : MvPolynomial.eval (v2DK kC1 kA2 g) (MvPolynomial.X 3) = g 1 := by simp [v2DK]
      have he : MvPolynomial.eval (v2DK kC1 kA2 g) (MvPolynomial.X 4) = g 2 := by simp [v2DK]
      have ha3 : MvPolynomial.eval (v2DK kC1 kA2 g) (poly5Ops.mul (poly5Ops.ofInt 3) (MvPolynomial.X 1)) = kA3 :=
        hR.rel_mul (hR.rel_ofInt 3) ha
      have hc3 : MvPolynomial.eval (v2DK kC1 kA2 g) (poly5Ops.mul (poly5Ops.ofInt 3) (MvPolynomial.X 0)) = kC3 :=
        hR.rel_mul (hR.rel_ofInt 3) hc
      have hk1 : MvPolynomial.eval (v2DK kC1 kA2 g)
          (poly5Ops.mul (poly5Ops.ofInt 729)
            (poly5Ops.mul (poly5Ops.mul (MvPolynomial.X 1) (MvPolynomial.X 1))
              (poly5Ops.mul (MvPolynomial.X 0) (MvPolynomial.X 0)))) = kK1 :=
        hR.rel_mul (hR.rel_ofInt 729) (hR.rel_mul (hR.rel_mul ha ha) (hR.rel_mul hc hc))
      have hk2 : MvPolynomial.eval (v2DK kC1 kA2 g)
          (poly5Ops.mul (poly5Ops.ofInt 108)
            (poly5Ops.mul (poly5Ops.mul (MvPolynomial.X 1) (MvPolynomial.X 1)) (MvPolynomial.X 0))) = kK2 :=
        hR.rel_mul (hR.rel_ofInt 108) (hR.rel_mul (hR.rel_mul ha ha) hc)
      have hk3 : MvPolynomial.eval (v2DK kC1 kA2 g) (poly5Ops.mul (poly5Ops.ofInt 108) (MvPolynomial.X 0)) = kK3 :=
        hR.rel_mul (hR.rel_ofInt 108) hc
      have hk4 : MvPolynomial.eval (v2DK kC1 kA2 g)
          (poly5Ops.mul (poly5Ops.ofInt 108) (poly5Ops.mul (MvPolynomial.X 0) (MvPolynomial.X 0))) = kK4 :=
        hR.rel_mul (hR.rel_ofInt 108) (hR.rel_mul hc hc)
      have hk5 : MvPolynomial.eval (v2DK kC1 kA2 g) (poly5Ops.mul (poly5Ops.ofInt 72) (MvPolynomial.X 0)) = kK5 :=
        hR.rel_mul (hR.rel_ofInt 72) hc
      have hev : MvPolynomial.eval (v2DK kC1 kA2 g) syzygyDiffP5Z =
          syzygyDiffAt intOps bindI kA2 kC1 kA3 kC3 kK1 kK2 kK3 kK4 kK5 (g 0) (g 1) (g 2) :=
        syzygyDiffAt_rel hR (fun _ _ => rfl) bindI_eq ha hc ha3 hc3 hk1 hk2 hk3 hk4 hk5 hb hd he
      have h0 : evalF1Int kA2 kC1 kA3 kC3 kK1 kK2 kK3 kK4 kK5 (g 0) (g 1) (g 2) = 0 :=
        syzygy_grid_all (g 0) (g 1) (g 2) (hg 0) (hg 1) (hg 2)
      change MvPolynomial.eval (v2DK kC1 kA2 g) syzygyDiffP5Z = 0
      rw [hev, ← evalF1Int_eq]
      exact h0)

/-! ### 3. Semantic Interpretation of `syzygyDiffAt` -/

/-- The syzygy difference polynomial `27*J^2 - RHS` on the affine chart `z = 1`. -/
def syzygyDiff {K : Type*} [CommRing K] (a b c d e f x y : K) : K :=
  let u := TransitiveCubic.cubic a b c d e f x y 1
  let h := H a b c d e f x y 1
  let q := Theta a b c d e f x y 1
  let j := J a b c d e f x y 1
  let s := TransitiveCubic.s4Numerator a b c d e f
  let t := TransitiveCubic.s6Numerator a b c d e f
  27 * j ^ 2 - (108 * q ^ 3 + 36 * s * q * h ^ 4 - t * h ^ 6 +
    u * (243 * t * u * q ^ 2 - 8748 * s ^ 3 * q * u ^ 3 + 486 * s * t * q * u ^ 2 * h -
      1944 * s ^ 2 * q * u * h ^ 2 - 54 * t * q * h ^ 3 - 34992 * s ^ 4 * u ^ 4 * h -
      2673 * s ^ 2 * t * u ^ 3 * h ^ 2 - 108 * t ^ 2 * u ^ 2 * h ^ 3 +
      162 * s * t * u * h ^ 4 - 144 * s ^ 2 * h ^ 5))

private lemma letB_eq {α β : Type*} {x : α} {f : α → β} {rhs : β}
    (h : ∀ a, a = x → f a = rhs) : letB x f = rhs := h x rfl

private lemma syzygyDiffAt_ring {R : Type*} [CommRing R] (a b c d e : R) :
    syzygyDiffAt (ringOps R) letB a c
      (3 * a) (3 * c) (729 * (a * a * (c * c))) (108 * (a * a * c))
      (108 * c) (108 * (c * c)) (72 * c) b d e =
      syzygyDiff a b c d e 1 1 1 := by
  unfold syzygyDiffAt
  dsimp only [ringOps]
  simp only [Int.cast_one, Int.cast_ofNat, Int.cast_neg]
  refine letB_eq fun u hu_def => ?_
  refine letB_eq fun m11v hm11_def => ?_
  refine letB_eq fun m22v hm22_def => ?_
  refine letB_eq fun d2 hd2_def => ?_
  refine letB_eq fun e2 he2_def => ?_
  refine letB_eq fun c11v hc11_def => ?_
  refine letB_eq fun c12v hc12_def => ?_
  refine letB_eq fun c13v hc13_def => ?_
  refine letB_eq fun c22v hc22_def => ?_
  refine letB_eq fun c23v hc23_def => ?_
  refine letB_eq fun c33v hc33_def => ?_
  refine letB_eq fun h0v hh0_def => ?_
  refine letB_eq fun hv hh_def => ?_
  refine letB_eq fun h0xv hh0x_def => ?_
  refine letB_eq fun h0yv hh0y_def => ?_
  refine letB_eq fun h0zv hh0z_def => ?_
  refine letB_eq fun xx hxx_def => ?_
  refine letB_eq fun yy hyy_def => ?_
  refine letB_eq fun zz hzz_def => ?_
  refine letB_eq fun xy2 hxy2_def => ?_
  refine letB_eq fun xz2 hxz2_def => ?_
  refine letB_eq fun yz2 hyz2_def => ?_
  refine letB_eq fun B1v hB1_def => ?_
  refine letB_eq fun sv hs_def => ?_
  refine letB_eq fun b2 hb2_def => ?_
  refine letB_eq fun e3 he3_def => ?_
  refine letB_eq fun tv ht_def => ?_
  refine letB_eq fun qv hq_def => ?_
  refine letB_eq fun uxv hux_def => ?_
  refine letB_eq fun uyv huy_def => ?_
  refine letB_eq fun p1 hp1_def => ?_
  refine letB_eq fun p2 hp2_def => ?_
  refine letB_eq fun p3 hp3_def => ?_
  refine letB_eq fun xdc12 hxdc12_def => ?_
  refine letB_eq fun xdc13 hxdc13_def => ?_
  refine letB_eq fun xdc22 hxdc22_def => ?_
  refine letB_eq fun xdc23 hxdc23_def => ?_
  refine letB_eq fun xdc33 hxdc33_def => ?_
  refine letB_eq fun xdh0x hxdh0x_def => ?_
  refine letB_eq fun xdh0y hxdh0y_def => ?_
  refine letB_eq fun xdh0z hxdh0z_def => ?_
  refine letB_eq fun xdB hxdB_def => ?_
  refine letB_eq fun xdh0 hxdh0_def => ?_
  refine letB_eq fun txv htx_def => ?_
  refine letB_eq fun ydc11 hydc11_def => ?_
  refine letB_eq fun ydc13 hydc13_def => ?_
  refine letB_eq fun ydc22 hydc22_def => ?_
  refine letB_eq fun ydc23 hydc23_def => ?_
  refine letB_eq fun ydc33 hydc33_def => ?_
  refine letB_eq fun ydh0x hydh0x_def => ?_
  refine letB_eq fun ydh0y hydh0y_def => ?_
  refine letB_eq fun ydh0z hydh0z_def => ?_
  refine letB_eq fun ydB hydB_def => ?_
  refine letB_eq fun ydh0 hydh0_def => ?_
  refine letB_eq fun tyv hty_def => ?_
  refine letB_eq fun jv hj_def => ?_
  refine letB_eq fun h2 hh2_def => ?_
  refine letB_eq fun h3 hh3_def => ?_
  refine letB_eq fun h4 hh4_def => ?_
  refine letB_eq fun s2 hs2_def => ?_
  refine letB_eq fun st hst_def => ?_
  refine letB_eq fun q2 hq2_def => ?_
  refine letB_eq fun lhs hlhs_def => ?_
  refine letB_eq fun rhs0 hrhs0_def => ?_
  refine letB_eq fun i4 hi4_def => ?_
  refine letB_eq fun i3 hi3_def => ?_
  refine letB_eq fun i2 hi2_def => ?_
  refine letB_eq fun i1 hi1_def => ?_
  refine letB_eq fun i0 hi0_def => ?_
  refine letB_eq fun inner hinner_def => ?_
  have hu : u = TransitiveCubic.cubic a b c d e 1 1 1 1 := by
    rw [hu_def]; simp only [TransitiveCubic.cubic]; ring
  have hm11 : m11v = m11 a b c d e 1 1 1 1 := by
    rw [hm11_def]; simp only [m11]; ring
  have hm22 : m22v = m22 a b c d e 1 1 1 1 := by
    rw [hm22_def]; simp only [m22]; ring
  have hc11 : c11v = cof11 a b c d e 1 1 1 1 := by
    rw [hc11_def, he2_def, hm22]; simp only [cof11, m23, m33]; ring
  have hc12 : c12v = cof12 a b c d e 1 1 1 1 := by
    rw [hc12_def]; simp only [cof12, m12, m13, m23, m33]; ring
  have hc13 : c13v = cof13 a b c d e 1 1 1 1 := by
    rw [hc13_def, hm22]; simp only [cof13, m12, m13, m23]; ring
  have hc22 : c22v = cof22 a b c d e 1 1 1 1 := by
    rw [hc22_def, hm11]; simp only [cof22, m13, m33]; ring
  have hc23 : c23v = cof23 a b c d e 1 1 1 1 := by
    rw [hc23_def, hm11]; simp only [cof23, m12, m13, m23]; ring
  have hc33 : c33v = cof33 a b c d e 1 1 1 1 := by
    rw [hc33_def, hd2_def, hm11, hm22]; simp only [cof33, m12]; ring
  have hh0 : h0v = H0 a b c d e 1 1 1 1 := by
    rw [hh0_def, hm11, hc11, hc12, hc13]; simp only [H0, m12, m13]; ring
  have hh : hv = H a b c d e 1 1 1 1 := by rw [hh_def, hh0]; rfl
  have hh0x : h0xv = H0x a b c d e 1 1 1 1 := by
    rw [hh0x_def, hc11, hc12, hc13]; simp only [H0x]; ring
  have hh0y : h0yv = H0y a b c d e 1 1 1 1 := by
    rw [hh0y_def, hc11, hc22, hc23]; simp only [H0y]
  have hh0z : h0zv = H0z a b c d e 1 1 1 1 := by
    rw [hh0z_def, hc11, hc22, hc33]; simp only [H0z]; ring
  have hB1 : B1v = borderedHessian a b c d e 1 1 1 1 := by
    rw [hB1_def, hxx_def, hyy_def, hzz_def, hxy2_def, hxz2_def, hyz2_def,
      hc11, hc12, hc13, hc22, hc23, hc33, hh0x, hh0y, hh0z]
    simp only [borderedHessian, symQuad]; ring
  have hs : sv = TransitiveCubic.s4Numerator a b c d e 1 := by
    rw [hs_def, hd2_def, he2_def]; simp only [TransitiveCubic.s4Numerator]; ring
  have ht : tv = TransitiveCubic.s6Numerator a b c d e 1 := by
    rw [ht_def, hb2_def, hd2_def, he3_def, he2_def]; simp only [TransitiveCubic.s6Numerator]; ring
  have hq : qv = Theta a b c d e 1 1 1 1 := by
    rw [hq_def, hB1, hs, hu, hh]; simp only [Theta]; ring
  have hux : uxv = Ux a b c d e 1 1 1 1 := by rw [hux_def]; simp only [Ux]; ring
  have huy : uyv = Uy a b c d e 1 1 1 1 := by rw [huy_def]; simp only [Uy]; ring
  have htx : txv = ThetaX a b c d e 1 1 1 1 := by
    simp only [ThetaX, dThetaDir,
      ← hm11, ← hm22, ← hc11, ← hc12, ← hc13, ← hc22, ← hc23, ← hc33, ← hh0, ← hh0x, ← hh0y, ← hh0z,
      ← hs, ← hu, ← hux, m12, m13, m23, m33]
    have h12 : xdc12 = 1 * (e * 1) + 1 * 1 * 0 - d * (3 * c * 1) - d * 1 * 0 := by rw [hxdc12_def]; ring
    have h13 : xdc13 = d * (e * 1) + d * 1 * 0 - 1 * m22v - 1 * 1 * 0 := by rw [hxdc13_def]; ring
    have h22 : xdc22 = 3 * a * (3 * c * 1) + m11v * 0 - 2 * (1 * 1) * 1 := by rw [hxdc22_def]; ring
    have h23 : xdc23 = d * (1 * 1) + d * 1 * 1 - 3 * a * (e * 1) - m11v * 0 := by rw [hxdc23_def]; ring
    have h33 : xdc33 = 3 * a * m22v + m11v * 0 - 2 * (d * 1) * d := by rw [hxdc33_def, hd2_def]; ring
    have hgx : xdh0x = 3 * a * (0 * (3 * c * 1) + m22v * 0 - 2 * (e * 1) * 0) + 2 * d * xdc12 + 2 * 1 * xdc13 := by
      rw [hxdh0x_def]; ring
    have hgy : xdh0y = d * (0 * (3 * c * 1) + m22v * 0 - 2 * (e * 1) * 0) + 3 * b * xdc22 + 2 * e * xdc23 := by
      rw [hxdh0y_def]; ring
    have hgz : xdh0z = 1 * (0 * (3 * c * 1) + m22v * 0 - 2 * (e * 1) * 0) + e * xdc22 + 3 * c * xdc33 := by
      rw [hxdh0z_def]; ring
    have hdH : xdh0 = 3 * a * c11v + m11v * (0 * (3 * c * 1) + m22v * 0 - 2 * (e * 1) * 0) +
        d * c12v + d * 1 * xdc12 + 1 * c13v + 1 * 1 * xdc13 := by rw [hxdh0_def]; ring
    rw [← h12, ← h13, ← h22, ← h23, ← h33, ← hgx, ← hgy, ← hgz, ← hdH,
      htx_def, hxdB_def, hp1_def, hp2_def, hp3_def, hyy_def, hzz_def, hxy2_def, hxz2_def, hyz2_def]
    simp only [symQuad, symBilin]
    ring
  have hty : tyv = ThetaY a b c d e 1 1 1 1 := by
    simp only [ThetaY, dThetaDir,
      ← hm11, ← hm22, ← hc11, ← hc12, ← hc13, ← hc22, ← hc23, ← hc33, ← hh0, ← hh0x, ← hh0y, ← hh0z,
      ← hs, ← hu, ← huy, m12, m13, m23, m33]
    have h11 : ydc11 = 3 * b * (3 * c * 1) + m22v * 0 - 2 * (e * 1) * e := by rw [hydc11_def, he2_def]; ring
    have h12 : e = 0 * (e * 1) + 1 * 1 * e - 0 * (3 * c * 1) - d * 1 * 0 := by ring
    have h13 : ydc13 = 0 * (e * 1) + d * 1 * e - 0 * m22v - 1 * 1 * (3 * b) := by rw [hydc13_def]; ring
    have h22 : ydc22 = d * (3 * c * 1) + m11v * 0 - 2 * (1 * 1) * 0 := by rw [hydc22_def]; ring
    have h23 : ydc23 = 0 * (1 * 1) + d * 1 * 0 - d * (e * 1) - m11v * e := by rw [hydc23_def]; ring
    have h33 : ydc33 = d * m22v + m11v * (3 * b) - 2 * (d * 1) * 0 := by rw [hydc33_def]; ring
    have hgx : ydh0x = 3 * a * ydc11 + 2 * d * e + 2 * 1 * ydc13 := by rw [hydh0x_def]; ring
    have hgy : ydh0y = d * ydc11 + 3 * b * ydc22 + 2 * e * ydc23 := by rw [hydh0y_def]
    have hgz : ydh0z = 1 * ydc11 + e * ydc22 + 3 * c * ydc33 := by rw [hydh0z_def]; ring
    have hdH : ydh0 = d * c11v + m11v * ydc11 + 0 * c12v + d * 1 * e + 0 * c13v + 1 * 1 * ydc13 := by
      rw [hydh0_def]; ring
    rw [← h11, ← h12, ← h13, ← h22, ← h23, ← h33, ← hgx, ← hgy, ← hgz, ← hdH,
      hty_def, hydB_def, hp1_def, hp2_def, hp3_def, hxx_def, hyy_def, hzz_def, hxy2_def, hxz2_def, hyz2_def]
    simp only [symQuad, symBilin]
    ring
  have hj : jv = J a b c d e 1 1 1 1 := by
    have hJz := J_z_mul a b c d e 1 1 1 1
    simp only [one_mul, det3] at hJz
    rw [hJz, hj_def, hu, hh0, hh0x, hh0y, hux, huy, htx, hty, hq]
    ring
  rw [hlhs_def, hrhs0_def, hinner_def, hi0_def, hi1_def, hi2_def, hi3_def, hi4_def,
    hh4_def, hh3_def, hh2_def, hs2_def, hst_def, hq2_def]
  simp only [syzygyDiff, ← hu, ← hh, ← hq, ← hj, ← hs, ← ht]
  ring

private lemma map_syzygyDiff {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (a b c d e f x y : K) :
    φ (syzygyDiff a b c d e f x y) =
      syzygyDiff (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ x) (φ y) := by
  simp only [syzygyDiff, map_add, map_sub, map_mul, map_pow, map_ofNat,
    TransitiveCovariants.map_H, TransitiveCovariants.map_Theta, TransitiveCovariants.map_J,
    map_one]
  have hu : φ (TransitiveCubic.cubic a b c d e f x y 1) =
      TransitiveCubic.cubic (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ x) (φ y) 1 := by
    simp only [TransitiveCubic.cubic, map_add, map_mul, map_pow, map_one]
  have hs : φ (TransitiveCubic.s4Numerator a b c d e f) =
      TransitiveCubic.s4Numerator (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
    simp only [TransitiveCubic.s4Numerator, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]
  have ht : φ (TransitiveCubic.s6Numerator a b c d e f) =
      TransitiveCubic.s6Numerator (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
    simp only [TransitiveCubic.s6Numerator, map_add, map_mul, map_pow, map_neg, map_ofNat]
  rw [hu, hs, ht]

private lemma syzygyDiff_unit {R : Type*} [CommRing R] (A B C D E : R) :
    syzygyDiff A B C D E 1 1 1 = 0 := by
  have h0 : syzygyDiff (X (R := ℤ) (1 : Fin 5)) (X 2) (X 0) (X 3) (X 4) 1 1 1 = 0 := by
    have hr := syzygyDiffAt_ring (X (R := ℤ) (1 : Fin 5)) (X 2) (X 0) (X 3) (X 4)
    have hp : syzygyDiffP5Z =
        syzygyDiffAt (ringOps P5Z) letB (X 1) (X 0)
          (3 * X 1) (3 * X 0) (729 * (X 1 * X 1 * (X 0 * X 0))) (108 * (X 1 * X 1 * X 0))
          (108 * X 0) (108 * (X 0 * X 0)) (72 * X 0) (X 2) (X 3) (X 4) := by
      unfold syzygyDiffP5Z
      congr 1
    rw [← hr, ← hp]
    exact syzygyDiffP5Z_zero
  let ψ : P5Z →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![C, A, B, D, E]
  have h1 := congrArg ψ h0
  rw [map_syzygyDiff, map_zero] at h1
  simpa only [ψ, map_one, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h1

/-! ### 4. Unimodular Torus-Scaling Lift from `f = x = y = 1` to `(a, b, c, d, e, f, x, y)` -/

private lemma syzygyDiff_scaled {R : Type*} [CommRing R] (al be ga A B C D E : R) :
    syzygyDiff (ga * al ^ 3 * A) (ga * be ^ 3 * B) (ga * al ^ 3 * be ^ 3 * C)
      (ga * al ^ 2 * be * D) (ga * al * be ^ 3 * E) (ga * al ^ 3 * be) be al =
    ga ^ 24 * al ^ 54 * be ^ 54 * syzygyDiff A B C D E 1 1 1 := by
  set a := ga * al ^ 3 * A; set b := ga * be ^ 3 * B; set c := ga * al ^ 3 * be ^ 3 * C
  set d := ga * al ^ 2 * be * D; set e := ga * al * be ^ 3 * E; set f := ga * al ^ 3 * be
  have hm11 : m11 a b c d e f be al 1 = ga * al ^ 3 * be * m11 A B C D E 1 1 1 1 := by
    simp only [m11, a, d, f]; ring
  have hm12 : m12 a b c d e f be al 1 = ga * al ^ 2 * be ^ 2 * m12 A B C D E 1 1 1 1 := by
    simp only [m12, d]; ring
  have hm13 : m13 a b c d e f be al 1 = ga * al ^ 3 * be ^ 2 * m13 A B C D E 1 1 1 1 := by
    simp only [m13, f]; ring
  have hm22 : m22 a b c d e f be al 1 = ga * al * be ^ 3 * m22 A B C D E 1 1 1 1 := by
    simp only [m22, b, e]; ring
  have hm23 : m23 a b c d e f be al 1 = ga * al ^ 2 * be ^ 3 * m23 A B C D E 1 1 1 1 := by
    simp only [m23, e]; ring
  have hm33 : m33 a b c d e f be al 1 = ga * al ^ 3 * be ^ 3 * m33 A B C D E 1 1 1 1 := by
    simp only [m33, c]; ring
  have hc11 : cof11 a b c d e f be al 1 = ga ^ 2 * al ^ 4 * be ^ 6 * cof11 A B C D E 1 1 1 1 := by
    simp only [cof11, hm22, hm33, hm23]; ring
  have hc12 : cof12 a b c d e f be al 1 = ga ^ 2 * al ^ 5 * be ^ 5 * cof12 A B C D E 1 1 1 1 := by
    simp only [cof12, hm13, hm23, hm12, hm33]; ring
  have hc13 : cof13 a b c d e f be al 1 = ga ^ 2 * al ^ 4 * be ^ 5 * cof13 A B C D E 1 1 1 1 := by
    simp only [cof13, hm12, hm23, hm13, hm22]; ring
  have hc22 : cof22 a b c d e f be al 1 = ga ^ 2 * al ^ 6 * be ^ 4 * cof22 A B C D E 1 1 1 1 := by
    simp only [cof22, hm11, hm33, hm13]; ring
  have hc23 : cof23 a b c d e f be al 1 = ga ^ 2 * al ^ 5 * be ^ 4 * cof23 A B C D E 1 1 1 1 := by
    simp only [cof23, hm12, hm13, hm11, hm23]; ring
  have hc33 : cof33 a b c d e f be al 1 = ga ^ 2 * al ^ 4 * be ^ 4 * cof33 A B C D E 1 1 1 1 := by
    simp only [cof33, hm11, hm22, hm12]; ring
  have hH0 : H0 a b c d e f be al 1 = ga ^ 3 * al ^ 7 * be ^ 7 * H0 A B C D E 1 1 1 1 := by
    simp only [H0, hm11, hm12, hm13, hc11, hc12, hc13]; ring
  have hH : H a b c d e f be al 1 = ga ^ 3 * al ^ 7 * be ^ 7 * H A B C D E 1 1 1 1 := by
    simp only [H, hH0]; ring
  have hH0x : H0x a b c d e f be al 1 = ga ^ 3 * al ^ 7 * be ^ 6 * H0x A B C D E 1 1 1 1 := by
    simp only [H0x, hc11, hc12, hc13, a, d, f]; ring
  have hH0y : H0y a b c d e f be al 1 = ga ^ 3 * al ^ 6 * be ^ 7 * H0y A B C D E 1 1 1 1 := by
    simp only [H0y, hc11, hc22, hc23, b, d, e]; ring
  have hH0z : H0z a b c d e f be al 1 = ga ^ 3 * al ^ 7 * be ^ 7 * H0z A B C D E 1 1 1 1 := by
    simp only [H0z, hc11, hc22, hc33, c, e, f]; ring
  have hU : TransitiveCubic.cubic a b c d e f be al 1 =
      ga * al ^ 3 * be ^ 3 * TransitiveCubic.cubic A B C D E 1 1 1 1 := by
    simp only [TransitiveCubic.cubic, a, b, c, d, e, f]; ring
  have hUx : Ux a b c d e f be al 1 = ga * al ^ 3 * be ^ 2 * Ux A B C D E 1 1 1 1 := by
    simp only [Ux, a, d, f]; ring
  have hUy : Uy a b c d e f be al 1 = ga * al ^ 2 * be ^ 3 * Uy A B C D E 1 1 1 1 := by
    simp only [Uy, b, d, e]; ring
  have hs4 : TransitiveCubic.s4Numerator a b c d e f =
      ga ^ 4 * al ^ 8 * be ^ 8 * TransitiveCubic.s4Numerator A B C D E 1 := by
    simp only [TransitiveCubic.s4Numerator, b, c, d, e, f]; ring
  have hs6 : TransitiveCubic.s6Numerator a b c d e f =
      ga ^ 6 * al ^ 12 * be ^ 12 * TransitiveCubic.s6Numerator A B C D E 1 := by
    simp only [TransitiveCubic.s6Numerator, a, b, c, d, e, f]; ring
  have hQ : Theta a b c d e f be al 1 = ga ^ 8 * al ^ 18 * be ^ 18 * Theta A B C D E 1 1 1 1 := by
    simp only [Theta, borderedHessian, symQuad, hc11, hc12, hc13, hc22, hc23, hc33,
      hH0x, hH0y, hH0z, hs4, hU, hH]; ring
  have hTx : ThetaX a b c d e f be al 1 = ga ^ 8 * al ^ 18 * be ^ 17 * ThetaX A B C D E 1 1 1 1 := by
    simp only [ThetaX, dThetaDir, symQuad, symBilin, hm11, hm12, hm13, hm22, hm23, hm33,
      hc11, hc12, hc13, hc22, hc23, hc33, hH0, hH0x, hH0y, hH0z, hs4, hU, hUx, a, b, c, d, e, f]
    ring
  have hTy : ThetaY a b c d e f be al 1 = ga ^ 8 * al ^ 17 * be ^ 18 * ThetaY A B C D E 1 1 1 1 := by
    simp only [ThetaY, dThetaDir, symQuad, symBilin, hm11, hm12, hm13, hm22, hm23, hm33,
      hc11, hc12, hc13, hc22, hc23, hc33, hH0, hH0x, hH0y, hH0z, hs4, hU, hUy, a, b, c, d, e, f]
    ring
  have hJ : J a b c d e f be al 1 = ga ^ 12 * al ^ 27 * be ^ 27 * J A B C D E 1 1 1 1 := by
    have h1 := J_z_mul a b c d e f be al 1
    have h0 := J_z_mul A B C D E 1 1 1 1
    simp only [one_mul, det3] at h1 h0
    rw [h1, h0, hUx, hUy, hU, hH0x, hH0y, hH0, hTx, hTy, hQ]
    ring
  simp only [syzygyDiff, hU, hH, hQ, hJ, hs4, hs6]
  ring

private def scaleExp (m : Fin 8 →₀ ℕ) : Fin 8 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![
    m 0, m 1, m 2, m 3, m 4,
    m 0 + m 1 + m 2 + m 3 + m 4 + m 5,
    3 * m 1 + 3 * m 2 + m 3 + 3 * m 4 + m 5 + m 6,
    3 * m 0 + 3 * m 2 + 2 * m 3 + m 4 + 3 * m 5 + m 7]

private lemma scaleExp_injective : Function.Injective scaleExp := by
  intro m₁ m₂ h
  have hval : ∀ i : Fin 8, (scaleExp m₁) i = (scaleExp m₂) i := fun i => congrArg (fun f => f i) h
  have h0 : m₁ 0 = m₂ 0 := hval 0
  have h1 : m₁ 1 = m₂ 1 := hval 1
  have h2 : m₁ 2 = m₂ 2 := hval 2
  have h3 : m₁ 3 = m₂ 3 := hval 3
  have h4 : m₁ 4 = m₂ 4 := hval 4
  have h5 : m₁ 0 + m₁ 1 + m₁ 2 + m₁ 3 + m₁ 4 + m₁ 5 = m₂ 0 + m₂ 1 + m₂ 2 + m₂ 3 + m₂ 4 + m₂ 5 := hval 5
  have h6 : 3 * m₁ 1 + 3 * m₁ 2 + m₁ 3 + 3 * m₁ 4 + m₁ 5 + m₁ 6 =
      3 * m₂ 1 + 3 * m₂ 2 + m₂ 3 + 3 * m₂ 4 + m₂ 5 + m₂ 6 := hval 6
  have h7 : 3 * m₁ 0 + 3 * m₁ 2 + 2 * m₁ 3 + m₁ 4 + 3 * m₁ 5 + m₁ 7 =
      3 * m₂ 0 + 3 * m₂ 2 + 2 * m₂ 3 + m₂ 4 + 3 * m₂ 5 + m₂ 7 := hval 7
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · change m₁ 5 = m₂ 5; omega
  · change m₁ 6 = m₂ 6; omega
  · change m₁ 7 = m₂ 7; omega

private def scaleHom : MvPolynomial (Fin 8) ℤ →+* MvPolynomial (Fin 8) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![
    X 5 * X 7 ^ 3 * X 0,
    X 5 * X 6 ^ 3 * X 1,
    X 5 * X 7 ^ 3 * X 6 ^ 3 * X 2,
    X 5 * X 7 ^ 2 * X 6 * X 3,
    X 5 * X 7 * X 6 ^ 3 * X 4,
    X 5 * X 7 ^ 3 * X 6,
    X 6,
    X 7]

private lemma scaleHom_monomial (m : Fin 8 →₀ ℕ) (c : ℤ) :
    scaleHom (monomial m c) = monomial (scaleExp m) c := by
  rw [scaleHom, eval₂Hom_monomial, MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Finsupp.prod_of_support_subset (scaleExp m) (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  refine congrArg (C c * ·) ?_
  simp only [Fin.prod_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change (X 5 * X 7 ^ 3 * X 0) ^ m 0 * (X 5 * X 6 ^ 3 * X 1) ^ m 1 *
      (X 5 * X 7 ^ 3 * X 6 ^ 3 * X 2) ^ m 2 * (X 5 * X 7 ^ 2 * X 6 * X 3) ^ m 3 *
      (X 5 * X 7 * X 6 ^ 3 * X 4) ^ m 4 * (X 5 * X 7 ^ 3 * X 6) ^ m 5 *
      X 6 ^ m 6 * X 7 ^ m 7 =
    X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3 * X 4 ^ m 4 *
      X 5 ^ (m 0 + m 1 + m 2 + m 3 + m 4 + m 5) *
      X 6 ^ (3 * m 1 + 3 * m 2 + m 3 + 3 * m 4 + m 5 + m 6) *
      X 7 ^ (3 * m 0 + 3 * m 2 + 2 * m 3 + m 4 + 3 * m 5 + m 7)
  simp only [mul_pow, ← pow_mul, pow_add]
  ring

private lemma scaleHom_injective : Function.Injective scaleHom := by
  intro p q hpq
  ext m
  have hcoeff : ∀ r : MvPolynomial (Fin 8) ℤ, (scaleHom r).coeff (scaleExp m) = r.coeff m := by
    intro r
    conv_lhs => rw [r.as_sum, map_sum]
    rw [MvPolynomial.coeff_sum]
    simp_rw [scaleHom_monomial, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ r.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne
        exact ite_eq_right (fun h => hne (scaleExp_injective h))
      · intro h; exact (h hm).elim
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hm).symm
      · intro m' hm'
        have hne : m' ≠ m := fun h => hm (h ▸ hm')
        exact ite_eq_right (fun h => hne (scaleExp_injective h))
  rw [← hcoeff p, ← hcoeff q, hpq]

theorem full_syzygy {K : Type*} [CommRing K] (a b c d e f x y : K) :
    let u := TransitiveCubic.cubic a b c d e f x y 1
    let h := H a b c d e f x y 1
    let q := Theta a b c d e f x y 1
    let j := J a b c d e f x y 1
    let s := TransitiveCubic.s4Numerator a b c d e f
    let t := TransitiveCubic.s6Numerator a b c d e f
    27 * j ^ 2 = 108 * q ^ 3 + 36 * s * q * h ^ 4 - t * h ^ 6 +
      u * (243 * t * u * q ^ 2 - 8748 * s ^ 3 * q * u ^ 3 + 486 * s * t * q * u ^ 2 * h -
        1944 * s ^ 2 * q * u * h ^ 2 - 54 * t * q * h ^ 3 - 34992 * s ^ 4 * u ^ 4 * h -
        2673 * s ^ 2 * t * u ^ 3 * h ^ 2 - 108 * t ^ 2 * u ^ 2 * h ^ 3 +
        162 * s * t * u * h ^ 4 - 144 * s ^ 2 * h ^ 5) := by
  have huniv : syzygyDiff (X (R := ℤ) (0 : Fin 8)) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7) = 0 := by
    apply scaleHom_injective
    rw [map_zero, map_syzygyDiff]
    simp only [scaleHom, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [syzygyDiff_scaled, syzygyDiff_unit, mul_zero]
  let ev : MvPolynomial (Fin 8) ℤ →+* K :=
    MvPolynomial.eval₂Hom (Int.castRingHom K) ![a, b, c, d, e, f, x, y]
  have hK := congrArg ev huniv
  rw [map_syzygyDiff, map_zero] at hK
  simp only [ev, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, syzygyDiff] at hK
  exact sub_eq_zero.mp hK

end TransitiveCovariants.IdentityData
