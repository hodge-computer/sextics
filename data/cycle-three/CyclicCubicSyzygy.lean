import Proposal.CyclicCubicCovariants
import Proposal.CyclicCubicFunctorial
import HodgeComputer.Constructions.PolynomialEncoding.KroneckerCheck
import Mathlib.Tactic.IntervalCases

/-! Exact polynomial proof of the classical cyclic cubic syzygy
`J^2 = 4*Theta^3 + 4*s4*Theta*H^4 - s6*H^6 + U * (...)`
for every six-coefficient cyclic cubic `U = a*x^3 + b*y^3 + c*z^3 + d*x^2*y + e*y^2*z + f*z^2*x`
on the affine chart `z = 1`, over any commutative ring `K`.

Proof architecture:
1. Evaluate `9 * (J^2 - RHS)` at the torus gauge `d = x = y = z = 1` as a shared
   straight-line program in `(a, b, c, e, f)` over any `PolyOps` backend, using
   `three_z_mul_J` to compute `3 * J` directly.
2. Certify vanishing in `MvPolynomial (Fin 5) ℤ` by `PolynomialEncoding.KroneckerCheck`:
   2D Kronecker in `(a, b)` at `(2^97, 2^1067)` × 3D grid `(c, e, f) ∈ [-5, 5] × [-9, 9]^2`,
   split across 19 independent `f`-slices checked directly by the kernel.
3. Lift from `(A, B, C, 1, E, F, 1, 1)` to generic `(a, b, c, d, e, f, x, y)` in
   `MvPolynomial (Fin 8) ℤ` via the unimodular torus-scaling endomorphism, cancel `9 ≠ 0`
   in the integral domain `MvPolynomial (Fin 8) ℤ`, and specialize to any `[CommRing K]`.

Original cyclic proof and normalization by `hodgepodgeconjecture` (with OpenAI Codex
assistance); compact torus-scaling + Kronecker proof preserving the exact theorem signature. -/

noncomputable section
namespace CycleCovariants.IdentityData
open PolynomialEncoding.KroneckerCheck MvPolynomial

/-! ### 1. Straight-Line Syzygy Program at `d = x = y = z = 1` -/

def syzygyDiffAt {α : Type*} (o : PolyOps α) (bind : α → (α → α) → α)
    (a b a3 b3 ab k27 k4a k4b k6 k9 c e f : α) : α :=
  bind (o.add a (o.add b (o.add c (o.add (o.ofInt 1) (o.add e f))))) fun u =>
  bind (o.mul (o.ofInt 3) c) fun c3 =>
  bind (o.add a3 (o.ofInt 1)) fun m11 =>
  bind (o.add b3 e) fun m22 =>
  bind (o.add c3 f) fun m33 =>
  bind (o.mul e e) fun e2 =>
  bind (o.mul f f) fun f2 =>
  bind (o.sub (o.mul m22 m33) e2) fun c11 =>
  bind (o.sub (o.mul f e) m33) fun c12 =>
  bind (o.sub e (o.mul f m22)) fun c13 =>
  bind (o.sub (o.mul m11 m33) f2) fun c22 =>
  bind (o.sub f (o.mul m11 e)) fun c23 =>
  bind (o.sub (o.mul m11 m22) (o.ofInt 1)) fun c33 =>
  bind (o.add (o.add (o.mul m11 c11) c12) (o.mul f c13)) fun h =>
  bind (o.mul b c) fun bc =>
  bind (o.mul c a) fun ca =>
  bind (o.mul e f) fun ef =>
  bind (o.mul k9 c) fun abc9 =>
  bind (o.mul k6 f) fun ab6f =>
  bind (o.mul a e2) fun ae2 =>
  bind (o.mul b f2) fun bf2 =>
  bind (o.mul a ef) fun aef =>
  bind (o.mul b f) fun bf =>
  bind (o.mul c e) fun ce =>
  bind (o.mul ca e) fun cae =>
  bind (o.add (o.sub (o.sub (o.add (o.add (o.sub (o.add (o.add abc9 ab6f) (o.mul (o.ofInt 3) cae)) ae2) (o.mul (o.ofInt 2) aef)) bf) (o.mul (o.ofInt 2) c)) f) ef) fun ghx =>
  bind (o.add (o.sub (o.sub (o.add (o.add (o.sub (o.add (o.add abc9 (o.mul (o.ofInt 6) bc)) (o.mul (o.ofInt 3) (o.mul ab f))) bf2) (o.mul (o.ofInt 2) bf)) ce) (o.mul (o.ofInt 2) ae2)) e2) ef) fun ghy =>
  bind (o.add (o.sub (o.sub (o.add (o.add (o.sub (o.add (o.add abc9 (o.mul (o.ofInt 6) cae)) (o.mul (o.ofInt 3) bc)) c) (o.mul (o.ofInt 2) ce)) aef) (o.mul (o.ofInt 2) bf2)) (o.mul e f2)) ef) fun ghz =>
  bind (o.mul ghx ghx) fun xx =>
  bind (o.mul ghy ghy) fun yy =>
  bind (o.mul ghz ghz) fun zz =>
  bind (o.mul (o.ofInt 2) (o.mul ghx ghy)) fun xy2 =>
  bind (o.mul (o.ofInt 2) (o.mul ghx ghz)) fun xz2 =>
  bind (o.mul (o.ofInt 2) (o.mul ghy ghz)) fun yz2 =>
  bind (o.neg (o.add (o.add (o.add (o.mul c11 xx) (o.mul c22 yy)) (o.mul c33 zz)) (o.add (o.add (o.mul c12 xy2) (o.mul c13 xz2)) (o.mul c23 yz2)))) fun B1 =>
  bind (o.add (o.add (o.mul ae2 f) bf2) ce) fun s =>
  bind (o.mul c c) fun c2 =>
  bind (o.sub (o.add (o.add (o.add (o.add (o.mul k27 c2) (o.mul k4a (o.mul c (o.mul e2 e)))) (o.mul k4b (o.mul f2 f))) (o.mul k6 (o.mul c ef))) (o.mul (o.ofInt 4) (o.mul b c2))) (o.mul e2 f2)) fun t =>
  bind (o.sub B1 (o.mul (o.mul (o.ofInt 3) s) (o.mul u h))) fun q =>
  bind (o.add a3 (o.add (o.ofInt 2) f)) fun ux =>
  bind (o.add b3 (o.add (o.ofInt 1) (o.mul (o.ofInt 2) e))) fun uy =>
  bind (o.add (o.add (o.mul c11 ghx) (o.mul c12 ghy)) (o.mul c13 ghz)) fun p1 =>
  bind (o.add (o.add (o.mul c12 ghx) (o.mul c22 ghy)) (o.mul c23 ghz)) fun p2 =>
  bind (o.add (o.add (o.mul c13 ghx) (o.mul c23 ghy)) (o.mul c33 ghz)) fun p3 =>
  bind (o.mul m22 f) fun xdc11 =>
  bind (o.neg (o.add m33 f)) fun xdc12 =>
  bind (o.add (o.mul a3 m33) (o.mul m11 f)) fun xdc22 =>
  bind (o.sub f (o.mul a3 e)) fun xdc23 =>
  bind (o.sub (o.mul a3 m22) (o.ofInt 2)) fun xdc33 =>
  bind (o.sub (o.sub (o.add ab6f (o.mul (o.ofInt 2) aef)) (o.mul (o.ofInt 2) c)) (o.mul (o.ofInt 2) f)) fun xdghx =>
  bind (o.add (o.add (o.sub (o.add abc9 ab6f) (o.mul (o.ofInt 2) ae2)) (o.mul (o.ofInt 2) bf)) ef) fun xdghy =>
  bind (o.add (o.sub (o.add (o.add abc9 (o.mul (o.ofInt 6) cae)) (o.mul (o.ofInt 2) aef)) (o.mul (o.ofInt 2) c)) ef) fun xdghz =>
  bind (o.sub (o.neg (o.add (o.add (o.add (o.mul xdc11 xx) (o.mul xdc22 yy)) (o.mul xdc33 zz)) (o.add (o.add (o.mul xdc12 xy2) (o.mul e xz2)) (o.mul xdc23 yz2)))) (o.mul (o.ofInt 2) (o.add (o.add (o.mul p1 xdghx) (o.mul p2 xdghy)) (o.mul p3 xdghz)))) fun xdB =>
  bind (o.sub xdB (o.mul (o.mul (o.ofInt 3) s) (o.add (o.mul ux h) (o.mul (o.ofInt 3) (o.mul u ghx))))) fun tx =>
  bind (o.sub (o.mul b3 m33) (o.mul (o.ofInt 2) e2)) fun ydc11 =>
  bind (o.sub e (o.mul f b3)) fun ydc13 =>
  bind (o.neg (o.add e (o.mul m11 e))) fun ydc23 =>
  bind (o.add m22 (o.mul m11 b3)) fun ydc33 =>
  bind (o.sub (o.add (o.sub (o.mul (o.ofInt 6) bc) (o.mul (o.ofInt 2) ae2)) (o.mul (o.ofInt 2) bf)) (o.mul (o.ofInt 2) e2)) fun ydghy =>
  bind (o.add (o.add (o.sub (o.add abc9 (o.mul (o.ofInt 6) bc)) (o.mul (o.ofInt 2) bf2)) (o.mul (o.ofInt 2) ce)) ef) fun ydghz =>
  bind (o.sub (o.neg (o.add (o.add (o.add (o.mul ydc11 xx) (o.mul m33 yy)) (o.mul ydc33 zz)) (o.add (o.add (o.mul ef xy2) (o.mul ydc13 xz2)) (o.mul ydc23 yz2)))) (o.mul (o.ofInt 2) (o.add (o.add (o.mul p1 xdghy) (o.mul p2 ydghy)) (o.mul p3 ydghz)))) fun ydB =>
  bind (o.sub ydB (o.mul (o.mul (o.ofInt 3) s) (o.add (o.mul uy h) (o.mul (o.ofInt 3) (o.mul u ghy))))) fun ty =>
  bind (o.add (o.sub (o.mul (o.mul (o.ofInt 3) u) (o.sub (o.mul ghx ty) (o.mul ghy tx))) (o.mul h (o.sub (o.mul ux ty) (o.mul uy tx)))) (o.mul (o.mul (o.ofInt 6) q) (o.sub (o.mul ux ghy) (o.mul uy ghx)))) fun j3 =>
  bind (o.mul h h) fun h2 =>
  bind (o.mul h2 h) fun h3 =>
  bind (o.mul h2 h2) fun h4 =>
  bind (o.mul s s) fun s2 =>
  bind (o.mul s t) fun st =>
  bind (o.mul q q) fun q2 =>
  bind (o.mul j3 j3) fun lhs =>
  bind (o.sub (o.add (o.mul (o.ofInt 4) (o.mul q2 q)) (o.mul (o.mul (o.ofInt 4) s) (o.mul q h4))) (o.mul t (o.mul h3 h3))) fun rhs0 =>
  bind (o.mul (o.ofInt (-432)) (o.mul (o.mul s2 s2) h)) fun i4 =>
  bind (o.sub (o.mul (o.ofInt (-108)) (o.mul (o.mul s2 s) q)) (o.mul (o.ofInt 297) (o.mul (o.mul s2 t) h2))) fun i3 =>
  bind (o.sub (o.mul (o.ofInt 54) (o.mul st (o.mul q h))) (o.mul (o.ofInt 108) (o.mul (o.mul t t) h3))) fun i2 =>
  bind (o.add (o.sub (o.mul (o.ofInt 27) (o.mul t q2)) (o.mul (o.ofInt 72) (o.mul s2 (o.mul q h2)))) (o.mul (o.ofInt 54) (o.mul st h4))) fun i1 =>
  bind (o.sub (o.mul (o.ofInt (-18)) (o.mul t (o.mul q h3))) (o.mul (o.ofInt 16) (o.mul s2 (o.mul h4 h)))) fun i0 =>
  bind (o.add i0 (o.mul u (o.add i1 (o.mul u (o.add i2 (o.mul u (o.add i3 (o.mul u i4)))))))) fun inner =>
  (o.sub lhs (o.mul (o.ofInt 9) (o.add rhs0 (o.mul u inner))))

private lemma syzygyDiffAt_rel {α β : Type*} {o1 : PolyOps α} {o2 : PolyOps β} {R : α → β → Prop}
    {b1 : α → (α → α) → α} {b2 : β → (β → β) → β}
    (hR : PolyOpsRel o1 o2 R) (hb1 : ∀ x f, b1 x f = f x) (hb2 : ∀ x f, b2 x f = f x)
    {a1 b1v a31 b31 ab1 k271 k4a1 k4b1 k61 k91 c1 e1 f1 : α}
    {a2 b2v a32 b32 ab2 k272 k4a2 k4b2 k62 k92 c2 e2 f2 : β}
    (ha : R a1 a2) (hb : R b1v b2v) (ha3 : R a31 a32) (hb3 : R b31 b32) (hab : R ab1 ab2)
    (hk27 : R k271 k272) (hk4a : R k4a1 k4a2) (hk4b : R k4b1 k4b2) (hk6 : R k61 k62) (hk9 : R k91 k92)
    (hc : R c1 c2) (he : R e1 e2) (hf : R f1 f2) :
    R (syzygyDiffAt o1 b1 a1 b1v a31 b31 ab1 k271 k4a1 k4b1 k61 k91 c1 e1 f1)
      (syzygyDiffAt o2 b2 a2 b2v a32 b32 ab2 k272 k4a2 k4b2 k62 k92 c2 e2 f2) := by
  unfold syzygyDiffAt
  have hi1 := hR.rel_ofInt 1; have hi2 := hR.rel_ofInt 2; have hi3 := hR.rel_ofInt 3
  have hi4 := hR.rel_ofInt 4; have hi6 := hR.rel_ofInt 6
  refine bind_rel hb1 hb2 (hR.rel_add ha (hR.rel_add hb (hR.rel_add hc (hR.rel_add hi1 (hR.rel_add he hf))))) fun h_u => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hi3 hc) fun h_c3 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add ha3 hi1) fun h_m11 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add hb3 he) fun h_m22 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add h_c3 hf) fun h_m33 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul he he) fun h_e2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hf hf) fun h_f2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul h_m22 h_m33) h_e2) fun h_c11 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul hf he) h_m33) fun h_c12 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub he (hR.rel_mul hf h_m22)) fun h_c13 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul h_m11 h_m33) h_f2) fun h_c22 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub hf (hR.rel_mul h_m11 he)) fun h_c23 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul h_m11 h_m22) hi1) fun h_c33 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul h_m11 h_c11) h_c12) (hR.rel_mul hf h_c13)) fun h_h => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hb hc) fun h_bc => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hc ha) fun h_ca => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul he hf) fun h_ef => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hk9 hc) fun h_abc9 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hk6 hf) fun h_ab6f => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul ha h_e2) fun h_ae2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hb h_f2) fun h_bf2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul ha h_ef) fun h_aef => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hb hf) fun h_bf => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hc he) fun h_ce => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h_ca he) fun h_cae => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_sub (hR.rel_sub (hR.rel_add (hR.rel_add (hR.rel_sub (hR.rel_add (hR.rel_add h_abc9 h_ab6f) (hR.rel_mul hi3 h_cae)) h_ae2) (hR.rel_mul hi2 h_aef)) h_bf) (hR.rel_mul hi2 hc)) hf) h_ef) fun h_ghx => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_sub (hR.rel_sub (hR.rel_add (hR.rel_add (hR.rel_sub (hR.rel_add (hR.rel_add h_abc9 (hR.rel_mul hi6 h_bc)) (hR.rel_mul hi3 (hR.rel_mul hab hf))) h_bf2) (hR.rel_mul hi2 h_bf)) h_ce) (hR.rel_mul hi2 h_ae2)) h_e2) h_ef) fun h_ghy => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_sub (hR.rel_sub (hR.rel_add (hR.rel_add (hR.rel_sub (hR.rel_add (hR.rel_add h_abc9 (hR.rel_mul hi6 h_cae)) (hR.rel_mul hi3 h_bc)) hc) (hR.rel_mul hi2 h_ce)) h_aef) (hR.rel_mul hi2 h_bf2)) (hR.rel_mul he h_f2)) h_ef) fun h_ghz => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h_ghx h_ghx) fun h_xx => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h_ghy h_ghy) fun h_yy => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h_ghz h_ghz) fun h_zz => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hi2 (hR.rel_mul h_ghx h_ghy)) fun h_xy2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hi2 (hR.rel_mul h_ghx h_ghz)) fun h_xz2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hi2 (hR.rel_mul h_ghy h_ghz)) fun h_yz2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_neg (hR.rel_add (hR.rel_add (hR.rel_add (hR.rel_mul h_c11 h_xx) (hR.rel_mul h_c22 h_yy)) (hR.rel_mul h_c33 h_zz)) (hR.rel_add (hR.rel_add (hR.rel_mul h_c12 h_xy2) (hR.rel_mul h_c13 h_xz2)) (hR.rel_mul h_c23 h_yz2)))) fun h_B1 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul h_ae2 hf) h_bf2) h_ce) fun h_s => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul hc hc) fun h_c2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_add (hR.rel_add (hR.rel_add (hR.rel_add (hR.rel_mul hk27 h_c2) (hR.rel_mul hk4a (hR.rel_mul hc (hR.rel_mul h_e2 he)))) (hR.rel_mul hk4b (hR.rel_mul h_f2 hf))) (hR.rel_mul hk6 (hR.rel_mul hc h_ef))) (hR.rel_mul hi4 (hR.rel_mul hb h_c2))) (hR.rel_mul h_e2 h_f2)) fun h_t => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub h_B1 (hR.rel_mul (hR.rel_mul hi3 h_s) (hR.rel_mul h_u h_h))) fun h_q => ?_
  refine bind_rel hb1 hb2 (hR.rel_add ha3 (hR.rel_add hi2 hf)) fun h_ux => ?_
  refine bind_rel hb1 hb2 (hR.rel_add hb3 (hR.rel_add hi1 (hR.rel_mul hi2 he))) fun h_uy => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul h_c11 h_ghx) (hR.rel_mul h_c12 h_ghy)) (hR.rel_mul h_c13 h_ghz)) fun h_p1 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul h_c12 h_ghx) (hR.rel_mul h_c22 h_ghy)) (hR.rel_mul h_c23 h_ghz)) fun h_p2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_mul h_c13 h_ghx) (hR.rel_mul h_c23 h_ghy)) (hR.rel_mul h_c33 h_ghz)) fun h_p3 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h_m22 hf) fun h_xdc11 => ?_
  refine bind_rel hb1 hb2 (hR.rel_neg (hR.rel_add h_m33 hf)) fun h_xdc12 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_mul ha3 h_m33) (hR.rel_mul h_m11 hf)) fun h_xdc22 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub hf (hR.rel_mul ha3 he)) fun h_xdc23 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul ha3 h_m22) hi2) fun h_xdc33 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_sub (hR.rel_add h_ab6f (hR.rel_mul hi2 h_aef)) (hR.rel_mul hi2 hc)) (hR.rel_mul hi2 hf)) fun h_xdghx => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_sub (hR.rel_add h_abc9 h_ab6f) (hR.rel_mul hi2 h_ae2)) (hR.rel_mul hi2 h_bf)) h_ef) fun h_xdghy => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_sub (hR.rel_add (hR.rel_add h_abc9 (hR.rel_mul hi6 h_cae)) (hR.rel_mul hi2 h_aef)) (hR.rel_mul hi2 hc)) h_ef) fun h_xdghz => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_neg (hR.rel_add (hR.rel_add (hR.rel_add (hR.rel_mul h_xdc11 h_xx) (hR.rel_mul h_xdc22 h_yy)) (hR.rel_mul h_xdc33 h_zz)) (hR.rel_add (hR.rel_add (hR.rel_mul h_xdc12 h_xy2) (hR.rel_mul he h_xz2)) (hR.rel_mul h_xdc23 h_yz2)))) (hR.rel_mul hi2 (hR.rel_add (hR.rel_add (hR.rel_mul h_p1 h_xdghx) (hR.rel_mul h_p2 h_xdghy)) (hR.rel_mul h_p3 h_xdghz)))) fun h_xdB => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub h_xdB (hR.rel_mul (hR.rel_mul hi3 h_s) (hR.rel_add (hR.rel_mul h_ux h_h) (hR.rel_mul hi3 (hR.rel_mul h_u h_ghx))))) fun h_tx => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul hb3 h_m33) (hR.rel_mul hi2 h_e2)) fun h_ydc11 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub he (hR.rel_mul hf hb3)) fun h_ydc13 => ?_
  refine bind_rel hb1 hb2 (hR.rel_neg (hR.rel_add he (hR.rel_mul h_m11 he))) fun h_ydc23 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add h_m22 (hR.rel_mul h_m11 hb3)) fun h_ydc33 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_add (hR.rel_sub (hR.rel_mul hi6 h_bc) (hR.rel_mul hi2 h_ae2)) (hR.rel_mul hi2 h_bf)) (hR.rel_mul hi2 h_e2)) fun h_ydghy => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_add (hR.rel_sub (hR.rel_add h_abc9 (hR.rel_mul hi6 h_bc)) (hR.rel_mul hi2 h_bf2)) (hR.rel_mul hi2 h_ce)) h_ef) fun h_ydghz => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_neg (hR.rel_add (hR.rel_add (hR.rel_add (hR.rel_mul h_ydc11 h_xx) (hR.rel_mul h_m33 h_yy)) (hR.rel_mul h_ydc33 h_zz)) (hR.rel_add (hR.rel_add (hR.rel_mul h_ef h_xy2) (hR.rel_mul h_ydc13 h_xz2)) (hR.rel_mul h_ydc23 h_yz2)))) (hR.rel_mul hi2 (hR.rel_add (hR.rel_add (hR.rel_mul h_p1 h_xdghy) (hR.rel_mul h_p2 h_ydghy)) (hR.rel_mul h_p3 h_ydghz)))) fun h_ydB => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub h_ydB (hR.rel_mul (hR.rel_mul hi3 h_s) (hR.rel_add (hR.rel_mul h_uy h_h) (hR.rel_mul hi3 (hR.rel_mul h_u h_ghy))))) fun h_ty => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_sub (hR.rel_mul (hR.rel_mul hi3 h_u) (hR.rel_sub (hR.rel_mul h_ghx h_ty) (hR.rel_mul h_ghy h_tx))) (hR.rel_mul h_h (hR.rel_sub (hR.rel_mul h_ux h_ty) (hR.rel_mul h_uy h_tx)))) (hR.rel_mul (hR.rel_mul hi6 h_q) (hR.rel_sub (hR.rel_mul h_ux h_ghy) (hR.rel_mul h_uy h_ghx)))) fun h_j3 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h_h h_h) fun h_h2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h_h2 h_h) fun h_h3 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h_h2 h_h2) fun h_h4 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h_s h_s) fun h_s2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h_s h_t) fun h_st => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h_q h_q) fun h_q2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul h_j3 h_j3) fun h_lhs => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_add (hR.rel_mul hi4 (hR.rel_mul h_q2 h_q)) (hR.rel_mul (hR.rel_mul hi4 h_s) (hR.rel_mul h_q h_h4))) (hR.rel_mul h_t (hR.rel_mul h_h3 h_h3))) fun h_rhs0 => ?_
  refine bind_rel hb1 hb2 (hR.rel_mul (hR.rel_ofInt (-432)) (hR.rel_mul (hR.rel_mul h_s2 h_s2) h_h)) fun h_i4 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul (hR.rel_ofInt (-108)) (hR.rel_mul (hR.rel_mul h_s2 h_s) h_q)) (hR.rel_mul (hR.rel_ofInt 297) (hR.rel_mul (hR.rel_mul h_s2 h_t) h_h2))) fun h_i3 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul (hR.rel_ofInt 54) (hR.rel_mul h_st (hR.rel_mul h_q h_h))) (hR.rel_mul (hR.rel_ofInt 108) (hR.rel_mul (hR.rel_mul h_t h_t) h_h3))) fun h_i2 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add (hR.rel_sub (hR.rel_mul (hR.rel_ofInt 27) (hR.rel_mul h_t h_q2)) (hR.rel_mul (hR.rel_ofInt 72) (hR.rel_mul h_s2 (hR.rel_mul h_q h_h2)))) (hR.rel_mul (hR.rel_ofInt 54) (hR.rel_mul h_st h_h4))) fun h_i1 => ?_
  refine bind_rel hb1 hb2 (hR.rel_sub (hR.rel_mul (hR.rel_ofInt (-18)) (hR.rel_mul h_t (hR.rel_mul h_q h_h3))) (hR.rel_mul (hR.rel_ofInt 16) (hR.rel_mul h_s2 (hR.rel_mul h_h4 h_h)))) fun h_i0 => ?_
  refine bind_rel hb1 hb2 (hR.rel_add h_i0 (hR.rel_mul h_u (hR.rel_add h_i1 (hR.rel_mul h_u (hR.rel_add h_i2 (hR.rel_mul h_u (hR.rel_add h_i3 (hR.rel_mul h_u h_i4)))))))) fun h_inner => ?_
  exact (hR.rel_sub h_lhs (hR.rel_mul (hR.rel_ofInt 9) (hR.rel_add h_rhs0 (hR.rel_mul h_u h_inner))))

/-! ### 2. Kernel-Verified 2D Kronecker × 3D Grid Vanishing in `P5Z` -/

private def evalF1Int (a b a3 b3 ab k27 k4a k4b k6 k9 c e f : ℤ) : ℤ :=
  bindI (Int.add a (Int.add b (Int.add c (Int.add 1 (Int.add e f))))) fun u =>
  bindI (Int.mul 3 c) fun c3 =>
  bindI (Int.add a3 1) fun m11 =>
  bindI (Int.add b3 e) fun m22 =>
  bindI (Int.add c3 f) fun m33 =>
  bindI (Int.mul e e) fun e2 =>
  bindI (Int.mul f f) fun f2 =>
  bindI (Int.sub (Int.mul m22 m33) e2) fun c11 =>
  bindI (Int.sub (Int.mul f e) m33) fun c12 =>
  bindI (Int.sub e (Int.mul f m22)) fun c13 =>
  bindI (Int.sub (Int.mul m11 m33) f2) fun c22 =>
  bindI (Int.sub f (Int.mul m11 e)) fun c23 =>
  bindI (Int.sub (Int.mul m11 m22) 1) fun c33 =>
  bindI (Int.add (Int.add (Int.mul m11 c11) c12) (Int.mul f c13)) fun h =>
  bindI (Int.mul b c) fun bc =>
  bindI (Int.mul c a) fun ca =>
  bindI (Int.mul e f) fun ef =>
  bindI (Int.mul k9 c) fun abc9 =>
  bindI (Int.mul k6 f) fun ab6f =>
  bindI (Int.mul a e2) fun ae2 =>
  bindI (Int.mul b f2) fun bf2 =>
  bindI (Int.mul a ef) fun aef =>
  bindI (Int.mul b f) fun bf =>
  bindI (Int.mul c e) fun ce =>
  bindI (Int.mul ca e) fun cae =>
  bindI (Int.add (Int.sub (Int.sub (Int.add (Int.add (Int.sub (Int.add (Int.add abc9 ab6f) (Int.mul 3 cae)) ae2) (Int.mul 2 aef)) bf) (Int.mul 2 c)) f) ef) fun ghx =>
  bindI (Int.add (Int.sub (Int.sub (Int.add (Int.add (Int.sub (Int.add (Int.add abc9 (Int.mul 6 bc)) (Int.mul 3 (Int.mul ab f))) bf2) (Int.mul 2 bf)) ce) (Int.mul 2 ae2)) e2) ef) fun ghy =>
  bindI (Int.add (Int.sub (Int.sub (Int.add (Int.add (Int.sub (Int.add (Int.add abc9 (Int.mul 6 cae)) (Int.mul 3 bc)) c) (Int.mul 2 ce)) aef) (Int.mul 2 bf2)) (Int.mul e f2)) ef) fun ghz =>
  bindI (Int.mul ghx ghx) fun xx =>
  bindI (Int.mul ghy ghy) fun yy =>
  bindI (Int.mul ghz ghz) fun zz =>
  bindI (Int.mul 2 (Int.mul ghx ghy)) fun xy2 =>
  bindI (Int.mul 2 (Int.mul ghx ghz)) fun xz2 =>
  bindI (Int.mul 2 (Int.mul ghy ghz)) fun yz2 =>
  bindI (Int.neg (Int.add (Int.add (Int.add (Int.mul c11 xx) (Int.mul c22 yy)) (Int.mul c33 zz)) (Int.add (Int.add (Int.mul c12 xy2) (Int.mul c13 xz2)) (Int.mul c23 yz2)))) fun B1 =>
  bindI (Int.add (Int.add (Int.mul ae2 f) bf2) ce) fun s =>
  bindI (Int.mul c c) fun c2 =>
  bindI (Int.sub (Int.add (Int.add (Int.add (Int.add (Int.mul k27 c2) (Int.mul k4a (Int.mul c (Int.mul e2 e)))) (Int.mul k4b (Int.mul f2 f))) (Int.mul k6 (Int.mul c ef))) (Int.mul 4 (Int.mul b c2))) (Int.mul e2 f2)) fun t =>
  bindI (Int.sub B1 (Int.mul (Int.mul 3 s) (Int.mul u h))) fun q =>
  bindI (Int.add a3 (Int.add 2 f)) fun ux =>
  bindI (Int.add b3 (Int.add 1 (Int.mul 2 e))) fun uy =>
  bindI (Int.add (Int.add (Int.mul c11 ghx) (Int.mul c12 ghy)) (Int.mul c13 ghz)) fun p1 =>
  bindI (Int.add (Int.add (Int.mul c12 ghx) (Int.mul c22 ghy)) (Int.mul c23 ghz)) fun p2 =>
  bindI (Int.add (Int.add (Int.mul c13 ghx) (Int.mul c23 ghy)) (Int.mul c33 ghz)) fun p3 =>
  bindI (Int.mul m22 f) fun xdc11 =>
  bindI (Int.neg (Int.add m33 f)) fun xdc12 =>
  bindI (Int.add (Int.mul a3 m33) (Int.mul m11 f)) fun xdc22 =>
  bindI (Int.sub f (Int.mul a3 e)) fun xdc23 =>
  bindI (Int.sub (Int.mul a3 m22) 2) fun xdc33 =>
  bindI (Int.sub (Int.sub (Int.add ab6f (Int.mul 2 aef)) (Int.mul 2 c)) (Int.mul 2 f)) fun xdghx =>
  bindI (Int.add (Int.add (Int.sub (Int.add abc9 ab6f) (Int.mul 2 ae2)) (Int.mul 2 bf)) ef) fun xdghy =>
  bindI (Int.add (Int.sub (Int.add (Int.add abc9 (Int.mul 6 cae)) (Int.mul 2 aef)) (Int.mul 2 c)) ef) fun xdghz =>
  bindI (Int.sub (Int.neg (Int.add (Int.add (Int.add (Int.mul xdc11 xx) (Int.mul xdc22 yy)) (Int.mul xdc33 zz)) (Int.add (Int.add (Int.mul xdc12 xy2) (Int.mul e xz2)) (Int.mul xdc23 yz2)))) (Int.mul 2 (Int.add (Int.add (Int.mul p1 xdghx) (Int.mul p2 xdghy)) (Int.mul p3 xdghz)))) fun xdB =>
  bindI (Int.sub xdB (Int.mul (Int.mul 3 s) (Int.add (Int.mul ux h) (Int.mul 3 (Int.mul u ghx))))) fun tx =>
  bindI (Int.sub (Int.mul b3 m33) (Int.mul 2 e2)) fun ydc11 =>
  bindI (Int.sub e (Int.mul f b3)) fun ydc13 =>
  bindI (Int.neg (Int.add e (Int.mul m11 e))) fun ydc23 =>
  bindI (Int.add m22 (Int.mul m11 b3)) fun ydc33 =>
  bindI (Int.sub (Int.add (Int.sub (Int.mul 6 bc) (Int.mul 2 ae2)) (Int.mul 2 bf)) (Int.mul 2 e2)) fun ydghy =>
  bindI (Int.add (Int.add (Int.sub (Int.add abc9 (Int.mul 6 bc)) (Int.mul 2 bf2)) (Int.mul 2 ce)) ef) fun ydghz =>
  bindI (Int.sub (Int.neg (Int.add (Int.add (Int.add (Int.mul ydc11 xx) (Int.mul m33 yy)) (Int.mul ydc33 zz)) (Int.add (Int.add (Int.mul ef xy2) (Int.mul ydc13 xz2)) (Int.mul ydc23 yz2)))) (Int.mul 2 (Int.add (Int.add (Int.mul p1 xdghy) (Int.mul p2 ydghy)) (Int.mul p3 ydghz)))) fun ydB =>
  bindI (Int.sub ydB (Int.mul (Int.mul 3 s) (Int.add (Int.mul uy h) (Int.mul 3 (Int.mul u ghy))))) fun ty =>
  bindI (Int.add (Int.sub (Int.mul (Int.mul 3 u) (Int.sub (Int.mul ghx ty) (Int.mul ghy tx))) (Int.mul h (Int.sub (Int.mul ux ty) (Int.mul uy tx)))) (Int.mul (Int.mul 6 q) (Int.sub (Int.mul ux ghy) (Int.mul uy ghx)))) fun j3 =>
  bindI (Int.mul h h) fun h2 =>
  bindI (Int.mul h2 h) fun h3 =>
  bindI (Int.mul h2 h2) fun h4 =>
  bindI (Int.mul s s) fun s2 =>
  bindI (Int.mul s t) fun st =>
  bindI (Int.mul q q) fun q2 =>
  bindI (Int.mul j3 j3) fun lhs =>
  bindI (Int.sub (Int.add (Int.mul 4 (Int.mul q2 q)) (Int.mul (Int.mul 4 s) (Int.mul q h4))) (Int.mul t (Int.mul h3 h3))) fun rhs0 =>
  bindI (Int.mul (-432) (Int.mul (Int.mul s2 s2) h)) fun i4 =>
  bindI (Int.sub (Int.mul (-108) (Int.mul (Int.mul s2 s) q)) (Int.mul 297 (Int.mul (Int.mul s2 t) h2))) fun i3 =>
  bindI (Int.sub (Int.mul 54 (Int.mul st (Int.mul q h))) (Int.mul 108 (Int.mul (Int.mul t t) h3))) fun i2 =>
  bindI (Int.add (Int.sub (Int.mul 27 (Int.mul t q2)) (Int.mul 72 (Int.mul s2 (Int.mul q h2)))) (Int.mul 54 (Int.mul st h4))) fun i1 =>
  bindI (Int.sub (Int.mul (-18) (Int.mul t (Int.mul q h3))) (Int.mul 16 (Int.mul s2 (Int.mul h4 h)))) fun i0 =>
  bindI (Int.add i0 (Int.mul u (Int.add i1 (Int.mul u (Int.add i2 (Int.mul u (Int.add i3 (Int.mul u i4)))))))) fun inner =>
  (Int.sub lhs (Int.mul 9 (Int.add rhs0 (Int.mul u inner))))

private lemma evalF1Int_eq (a b a3 b3 ab k27 k4a k4b k6 k9 c e f : ℤ) :
    evalF1Int a b a3 b3 ab k27 k4a k4b k6 k9 c e f =
      syzygyDiffAt intOps bindI a b a3 b3 ab k27 k4a k4b k6 k9 c e f := rfl

private def syzygyBase : ℕ := 2 ^ 97
private def syzygyBase11 : ℕ := 2 ^ 1067

private lemma syzygyBase11_eq : syzygyBase ^ 11 = syzygyBase11 := by
  simp only [syzygyBase, syzygyBase11, ← pow_mul]

private def pbA : PB5 := ⟨1, 0, 0, 0, 0, 1⟩
private def pbB : PB5 := ⟨0, 1, 0, 0, 0, 1⟩
private def pbC : PB5 := ⟨0, 0, 1, 0, 0, 5⟩
private def pbE : PB5 := ⟨0, 0, 0, 1, 0, 9⟩
private def pbF : PB5 := ⟨0, 0, 0, 0, 1, 9⟩

private def bindPB {β : Type} (x : PB5) (f : PB5 → β) : β :=
  match x with | ⟨d0, d1, d2, d3, d4, M⟩ => f ⟨d0, d1, d2, d3, d4, M⟩

private lemma bindPB_eq {β : Type} (x : PB5) (f : PB5 → β) : bindPB x f = f x := by
  cases x; rfl

private def pbRes : PB5 :=
  let o := pb5Ops
  let ab := o.mul pbA pbB
  syzygyDiffAt o bindPB pbA pbB
    (o.mul (o.ofInt 3) pbA) (o.mul (o.ofInt 3) pbB) ab
    (o.mul (o.ofInt 27) (o.mul ab ab))
    (o.mul (o.ofInt 4) (o.mul pbA pbA))
    (o.mul (o.ofInt 4) (o.mul ab pbB))
    (o.mul (o.ofInt 6) ab)
    (o.mul (o.ofInt 9) ab)
    pbC pbE pbF

private lemma syzygy_bounds_ok :
    (pbRes.d0 < 11 ∧ pbRes.d2 < 11 ∧ pbRes.d3 < 19 ∧ pbRes.d4 < 19 ∧ pbRes.M < syzygyBase) := by
  decide +kernel

private def kA1 : ℤ := Int.ofNat syzygyBase
private def kB2 : ℤ := Int.ofNat syzygyBase11
private def kA3 : ℤ := Int.mul 3 kA1
private def kB3 : ℤ := Int.mul 3 kB2
private def kAB : ℤ := Int.mul kA1 kB2
private def kK27 : ℤ := Int.mul 27 (Int.mul kAB kAB)
private def kK4a : ℤ := Int.mul 4 (Int.mul kA1 kA1)
private def kK4b : ℤ := Int.mul 4 (Int.mul kAB kB2)
private def kK6 : ℤ := Int.mul 6 kAB
private def kK9 : ℤ := Int.mul 9 kAB

private def checkSlice (f : ℤ) : Bool :=
  allRange (-5) 11 fun c => allRange (-9) 19 fun e =>
    evalF1Int kA1 kB2 kA3 kB3 kAB kK27 kK4a kK4b kK6 kK9 c e f == 0

private lemma slice_m9 : checkSlice (-9) = true := by decide +kernel
private lemma slice_m8 : checkSlice (-8) = true := by decide +kernel
private lemma slice_m7 : checkSlice (-7) = true := by decide +kernel
private lemma slice_m6 : checkSlice (-6) = true := by decide +kernel
private lemma slice_m5 : checkSlice (-5) = true := by decide +kernel
private lemma slice_m4 : checkSlice (-4) = true := by decide +kernel
private lemma slice_m3 : checkSlice (-3) = true := by decide +kernel
private lemma slice_m2 : checkSlice (-2) = true := by decide +kernel
private lemma slice_m1 : checkSlice (-1) = true := by decide +kernel
private lemma slice_0 : checkSlice 0 = true := by decide +kernel
private lemma slice_p1 : checkSlice 1 = true := by decide +kernel
private lemma slice_p2 : checkSlice 2 = true := by decide +kernel
private lemma slice_p3 : checkSlice 3 = true := by decide +kernel
private lemma slice_p4 : checkSlice 4 = true := by decide +kernel
private lemma slice_p5 : checkSlice 5 = true := by decide +kernel
private lemma slice_p6 : checkSlice 6 = true := by decide +kernel
private lemma slice_p7 : checkSlice 7 = true := by decide +kernel
private lemma slice_p8 : checkSlice 8 = true := by decide +kernel
private lemma slice_p9 : checkSlice 9 = true := by decide +kernel

private lemma syzygy_grid_all (c e f : ℤ)
    (hc : c ∈ rangeInt (-5) 11) (he : e ∈ rangeInt (-9) 19) (hf : f ∈ rangeInt (-9) 19) :
    evalF1Int kA1 kB2 kA3 kB3 kAB kK27 kK4a kK4b kK6 kK9 c e f = 0 := by
  have hslice (f0 : ℤ) (hs : checkSlice f0 = true) :
      evalF1Int kA1 kB2 kA3 kB3 kAB kK27 kK4a kK4b kK6 kK9 c e f0 = 0 :=
    beq_iff_eq.mp (allRange_spec (-9) 19 _ (allRange_spec (-5) 11 _ hs c hc) e he)
  rcases Finset.mem_image.mp hf with ⟨k, hk, rfl⟩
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
  let o := poly5Ops
  let a : P5Z := MvPolynomial.X 0
  let b : P5Z := MvPolynomial.X 1
  let c : P5Z := MvPolynomial.X 2
  let e : P5Z := MvPolynomial.X 3
  let f : P5Z := MvPolynomial.X 4
  let ab := o.mul a b
  syzygyDiffAt o letB a b
    (o.mul (o.ofInt 3) a) (o.mul (o.ofInt 3) b) ab
    (o.mul (o.ofInt 27) (o.mul ab ab))
    (o.mul (o.ofInt 4) (o.mul a a))
    (o.mul (o.ofInt 4) (o.mul ab b))
    (o.mul (o.ofInt 6) ab)
    (o.mul (o.ofInt 9) ab)
    c e f

private lemma syzygyDiffP5Z_zero : syzygyDiffP5Z = 0 := by
  have hrb : RespectsBound5 11 5 9 9 syzygyDiffP5Z pbRes := by
    have hR := respectsBound5Rel 11 5 9 9
    have ha := respectsBound5_X0 11 5 9 9
    have hb := respectsBound5_X1 11 5 9 9
    have hc := respectsBound5_X2 11 5 9 9
    have he := respectsBound5_X3 11 5 9 9
    have hf := respectsBound5_X4 11 5 9 9
    have hab := hR.rel_mul ha hb
    exact syzygyDiffAt_rel hR (fun _ _ => rfl) bindPB_eq ha hb
      (hR.rel_mul (hR.rel_ofInt 3) ha) (hR.rel_mul (hR.rel_ofInt 3) hb) hab
      (hR.rel_mul (hR.rel_ofInt 27) (hR.rel_mul hab hab))
      (hR.rel_mul (hR.rel_ofInt 4) (hR.rel_mul ha ha))
      (hR.rel_mul (hR.rel_ofInt 4) (hR.rel_mul hab hb))
      (hR.rel_mul (hR.rel_ofInt 6) hab)
      (hR.rel_mul (hR.rel_ofInt 9) hab)
      hc he hf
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
      have hR := poly5ToIntRel kA1 kB2 g
      have ha : MvPolynomial.eval (v2DK kA1 kB2 g) (MvPolynomial.X 0) = kA1 := by simp [v2DK]
      have hb : MvPolynomial.eval (v2DK kA1 kB2 g) (MvPolynomial.X 1) = kB2 := by simp [v2DK]
      have hc : MvPolynomial.eval (v2DK kA1 kB2 g) (MvPolynomial.X 2) = g 0 := by simp [v2DK]
      have he : MvPolynomial.eval (v2DK kA1 kB2 g) (MvPolynomial.X 3) = g 1 := by simp [v2DK]
      have hf : MvPolynomial.eval (v2DK kA1 kB2 g) (MvPolynomial.X 4) = g 2 := by simp [v2DK]
      have ha3 := hR.rel_mul (hR.rel_ofInt 3) ha
      have hb3 := hR.rel_mul (hR.rel_ofInt 3) hb
      have hab := hR.rel_mul ha hb
      have hk27 := hR.rel_mul (hR.rel_ofInt 27) (hR.rel_mul hab hab)
      have hk4a := hR.rel_mul (hR.rel_ofInt 4) (hR.rel_mul ha ha)
      have hk4b := hR.rel_mul (hR.rel_ofInt 4) (hR.rel_mul hab hb)
      have hk6 := hR.rel_mul (hR.rel_ofInt 6) hab
      have hk9 := hR.rel_mul (hR.rel_ofInt 9) hab
      have hev : MvPolynomial.eval (v2DK kA1 kB2 g) syzygyDiffP5Z =
          syzygyDiffAt intOps bindI kA1 kB2 kA3 kB3 kAB kK27 kK4a kK4b kK6 kK9 (g 0) (g 1) (g 2) :=
        syzygyDiffAt_rel hR (fun _ _ => rfl) bindI_eq ha hb ha3 hb3 hab hk27 hk4a hk4b hk6 hk9 hc he hf
      have h0 : evalF1Int kA1 kB2 kA3 kB3 kAB kK27 kK4a kK4b kK6 kK9 (g 0) (g 1) (g 2) = 0 :=
        syzygy_grid_all (g 0) (g 1) (g 2) (hg 0) (hg 1) (hg 2)
      change MvPolynomial.eval (v2DK kA1 kB2 g) syzygyDiffP5Z = 0
      rw [hev, ← evalF1Int_eq]
      exact h0)

/-! ### 3. Semantic Interpretation of `syzygyDiffAt` -/

/-- The raw syzygy difference `J^2 - RHS` on the affine chart `z = 1`. -/
def syzygyDiffRaw {K : Type*} [CommRing K] (a b c d e f x y : K) : K :=
  let u := CycleCubic.cubic a b c d e f x y 1
  let h := H a b c d e f x y 1
  let q := Theta a b c d e f x y 1
  let j := J a b c d e f x y 1
  let s := CycleCubic.s4 a b c d e f
  let t := CycleCubic.s6 a b c d e f
  j ^ 2 - (4 * q ^ 3 + 4 * s * q * h ^ 4 - t * h ^ 6 +
    u * (27 * t * u * q ^ 2 - 108 * s ^ 3 * q * u ^ 3 + 54 * s * t * q * u ^ 2 * h -
      72 * s ^ 2 * q * u * h ^ 2 - 18 * t * q * h ^ 3 - 432 * s ^ 4 * u ^ 4 * h -
      297 * s ^ 2 * t * u ^ 3 * h ^ 2 - 108 * t ^ 2 * u ^ 2 * h ^ 3 +
      54 * s * t * u * h ^ 4 - 16 * s ^ 2 * h ^ 5))

/-- `9 * syzygyDiffRaw`, matching `(3 * J)^2 - 9 * RHS`. -/
def syzygyDiff {K : Type*} [CommRing K] (a b c d e f x y : K) : K :=
  9 * syzygyDiffRaw a b c d e f x y

private lemma letB_eq {α β : Type*} {x : α} {f : α → β} {rhs : β}
    (h : ∀ a, a = x → f a = rhs) : letB x f = rhs := h x rfl

private lemma syzygyDiffAt_ring {R : Type*} [CommRing R] (a b c e f : R) :
    syzygyDiffAt (ringOps R) letB a b (3 * a) (3 * b) (a * b)
      (27 * ((a * b) * (a * b))) (4 * (a * a)) (4 * ((a * b) * b)) (6 * (a * b)) (9 * (a * b)) c e f =
      syzygyDiff a b c 1 e f 1 1 := by
  unfold syzygyDiffAt
  dsimp only [ringOps, Int.cast_ofNat, Int.cast_neg]
  refine letB_eq fun uv hu_def => ?_
  refine letB_eq fun c3v hc3_def => ?_
  refine letB_eq fun m11v hm11_def => ?_
  refine letB_eq fun m22v hm22_def => ?_
  refine letB_eq fun m33v hm33_def => ?_
  refine letB_eq fun e2v he2_def => ?_
  refine letB_eq fun f2v hf2_def => ?_
  refine letB_eq fun c11v hc11_def => ?_
  refine letB_eq fun c12v hc12_def => ?_
  refine letB_eq fun c13v hc13_def => ?_
  refine letB_eq fun c22v hc22_def => ?_
  refine letB_eq fun c23v hc23_def => ?_
  refine letB_eq fun c33v hc33_def => ?_
  refine letB_eq fun hv hh_def => ?_
  refine letB_eq fun bcv hbc_def => ?_
  refine letB_eq fun cav hca_def => ?_
  refine letB_eq fun efv hef_def => ?_
  refine letB_eq fun abc9v habc9_def => ?_
  refine letB_eq fun ab6fv hab6f_def => ?_
  refine letB_eq fun ae2v hae2_def => ?_
  refine letB_eq fun bf2v hbf2_def => ?_
  refine letB_eq fun aefv haef_def => ?_
  refine letB_eq fun bfv hbf_def => ?_
  refine letB_eq fun cev hce_def => ?_
  refine letB_eq fun caev hcae_def => ?_
  refine letB_eq fun ghxv hghx_def => ?_
  refine letB_eq fun ghyv hghy_def => ?_
  refine letB_eq fun ghzv hghz_def => ?_
  refine letB_eq fun xxv hxx_def => ?_
  refine letB_eq fun yyv hyy_def => ?_
  refine letB_eq fun zzv hzz_def => ?_
  refine letB_eq fun xy2v hxy2_def => ?_
  refine letB_eq fun xz2v hxz2_def => ?_
  refine letB_eq fun yz2v hyz2_def => ?_
  refine letB_eq fun B1v hB1_def => ?_
  refine letB_eq fun sv hs_def => ?_
  refine letB_eq fun c2v hc2_def => ?_
  refine letB_eq fun tv ht_def => ?_
  refine letB_eq fun qv hq_def => ?_
  refine letB_eq fun uxv hux_def => ?_
  refine letB_eq fun uyv huy_def => ?_
  refine letB_eq fun p1v hp1_def => ?_
  refine letB_eq fun p2v hp2_def => ?_
  refine letB_eq fun p3v hp3_def => ?_
  refine letB_eq fun xdc11v hxdc11_def => ?_
  refine letB_eq fun xdc12v hxdc12_def => ?_
  refine letB_eq fun xdc22v hxdc22_def => ?_
  refine letB_eq fun xdc23v hxdc23_def => ?_
  refine letB_eq fun xdc33v hxdc33_def => ?_
  refine letB_eq fun xdghxv hxdghx_def => ?_
  refine letB_eq fun xdghyv hxdghy_def => ?_
  refine letB_eq fun xdghzv hxdghz_def => ?_
  refine letB_eq fun xdBv hxdB_def => ?_
  refine letB_eq fun txv htx_def => ?_
  refine letB_eq fun ydc11v hydc11_def => ?_
  refine letB_eq fun ydc13v hydc13_def => ?_
  refine letB_eq fun ydc23v hydc23_def => ?_
  refine letB_eq fun ydc33v hydc33_def => ?_
  refine letB_eq fun ydghyv hydghy_def => ?_
  refine letB_eq fun ydghzv hydghz_def => ?_
  refine letB_eq fun ydBv hydB_def => ?_
  refine letB_eq fun tyv hty_def => ?_
  refine letB_eq fun j3v hj3_def => ?_
  refine letB_eq fun h2v hh2_def => ?_
  refine letB_eq fun h3v hh3_def => ?_
  refine letB_eq fun h4v hh4_def => ?_
  refine letB_eq fun s2v hs2_def => ?_
  refine letB_eq fun stv hst_def => ?_
  refine letB_eq fun q2v hq2_def => ?_
  refine letB_eq fun lhsv hlhs_def => ?_
  refine letB_eq fun rhs0v hrhs0_def => ?_
  refine letB_eq fun i4v hi4_def => ?_
  refine letB_eq fun i3v hi3_def => ?_
  refine letB_eq fun i2v hi2_def => ?_
  refine letB_eq fun i1v hi1_def => ?_
  refine letB_eq fun i0v hi0_def => ?_
  refine letB_eq fun innerv hinner_def => ?_
  have hu : uv = CycleCubic.cubic a b c 1 e f 1 1 1 := by rw [hu_def]; simp only [CycleCubic.cubic]; ring
  have hm11 : m11v = m11 a b c 1 e f 1 1 1 := by rw [hm11_def]; simp only [m11]; ring
  have hm22 : m22v = m22 a b c 1 e f 1 1 1 := by rw [hm22_def]; simp only [m22]; ring
  have hm33 : m33v = m33 a b c 1 e f 1 1 1 := by rw [hm33_def, hc3_def]; simp only [m33]; ring
  have hc11 : c11v = cof11 a b c 1 e f 1 1 1 := by
    rw [hc11_def, he2_def, hm22, hm33]; simp only [cof11, m23]; ring
  have hc12 : c12v = cof12 a b c 1 e f 1 1 1 := by
    rw [hc12_def, hm33]; simp only [cof12, m12, m13, m23]; ring
  have hc13 : c13v = cof13 a b c 1 e f 1 1 1 := by
    rw [hc13_def, hm22]; simp only [cof13, m12, m13, m23]; ring
  have hc22 : c22v = cof22 a b c 1 e f 1 1 1 := by
    rw [hc22_def, hf2_def, hm11, hm33]; simp only [cof22, m13]; ring
  have hc23 : c23v = cof23 a b c 1 e f 1 1 1 := by
    rw [hc23_def, hm11]; simp only [cof23, m12, m13, m23]; ring
  have hc33 : c33v = cof33 a b c 1 e f 1 1 1 := by
    rw [hc33_def, hm11, hm22]; simp only [cof33, m12]; ring
  have hh : hv = H a b c 1 e f 1 1 1 := by
    rw [hh_def, hm11, hc11, hc12, hc13]; simp only [H, m12, m13]; ring
  have hghx : ghxv = gHx a b c 1 e f 1 1 1 := by
    rw [hghx_def, habc9_def, hab6f_def, hcae_def, hca_def, hae2_def, he2_def, haef_def, hef_def, hbf_def]
    simp only [gHx]; ring
  have hghy : ghyv = gHy a b c 1 e f 1 1 1 := by
    rw [hghy_def, habc9_def, hbc_def, hbf2_def, hf2_def, hbf_def, hce_def, hae2_def, he2_def, hef_def]
    simp only [gHy, gHx]; ring
  have hghz : ghzv = gHz a b c 1 e f 1 1 1 := by
    rw [hghz_def, habc9_def, hcae_def, hca_def, hbc_def, hce_def, haef_def, hef_def, hbf2_def, hf2_def]
    simp only [gHz, gHx]; ring
  have hB1 : B1v = borderedHessian a b c 1 e f 1 1 1 := by
    rw [hB1_def, hxx_def, hyy_def, hzz_def, hxy2_def, hxz2_def, hyz2_def,
      hc11, hc12, hc13, hc22, hc23, hc33, hghx, hghy, hghz]
    simp only [borderedHessian, symQuad]; ring
  have hs : sv = CycleCubic.s4 a b c 1 e f := by
    rw [hs_def, hae2_def, he2_def, hbf2_def, hf2_def, hce_def]; simp only [CycleCubic.s4]; ring
  have ht : tv = CycleCubic.s6 a b c 1 e f := by
    rw [ht_def, hc2_def, he2_def, hf2_def, hef_def]; simp only [CycleCubic.s6]; ring
  have hq : qv = Theta a b c 1 e f 1 1 1 := by
    rw [hq_def, hB1, hs, hu, hh]; simp only [Theta]; ring
  have hux : uxv = Ux a b c 1 e f 1 1 1 := by rw [hux_def]; simp only [Ux]; ring
  have huy : uyv = Uy a b c 1 e f 1 1 1 := by rw [huy_def]; simp only [Uy, Ux]; ring
  have htx : txv = ThetaX a b c 1 e f 1 1 1 := by
    simp only [ThetaX, dThetaDir, ← hm11, ← hm22, ← hm33,
      ← hc11, ← hc12, ← hc13, ← hc22, ← hc23, ← hc33,
      ← hghx, ← hghy, ← hghz, ← hs, ← hu, ← hh, ← hux, m12, m13, m23]
    have h11 : xdc11v = 0 * m33v + m22v * f - 2 * (e * 1) * 0 := by rw [hxdc11_def]; ring
    have h12 : xdc12v = 0 * (e * 1) + f * 1 * 0 - 1 * m33v - 1 * 1 * f := by rw [hxdc12_def]; ring
    have h13 : e = 1 * (e * 1) + 1 * 1 * 0 - 0 * m22v - f * 1 * 0 := by ring
    have h22 : xdc22v = 3 * a * m33v + m11v * f - 2 * (f * 1) * 0 := by rw [hxdc22_def]; ring
    have h23 : xdc23v = 1 * (f * 1) + 1 * 1 * 0 - 3 * a * (e * 1) - m11v * 0 := by rw [hxdc23_def]; ring
    have h33 : xdc33v = 3 * a * m22v + m11v * 0 - 2 * (1 * 1) * 1 := by rw [hxdc33_def]; ring
    have hgx : xdghxv = dgHxX a b c 1 e f 1 1 1 := by
      rw [hxdghx_def, hab6f_def, haef_def, hef_def]; simp only [dgHxX]; ring
    have hgy : xdghyv = dgHyX a b c 1 e f 1 1 1 := by
      rw [hxdghy_def, habc9_def, hab6f_def, hae2_def, he2_def, hbf_def, hef_def]; simp only [dgHyX]; ring
    have hgz : xdghzv = dgHzX a b c 1 e f 1 1 1 := by
      rw [hxdghz_def, habc9_def, hcae_def, hca_def, haef_def, hef_def]; simp only [dgHzX]; ring
    rw [← h11, ← h12, ← h13, ← h22, ← h23, ← h33, ← hgx, ← hgy, ← hgz,
      htx_def, hxdB_def, hp1_def, hp2_def, hp3_def, hxx_def, hyy_def, hzz_def, hxy2_def, hxz2_def, hyz2_def]
    simp only [symQuad, symBilin]; ring
  have hty : tyv = ThetaY a b c 1 e f 1 1 1 := by
    simp only [ThetaY, ThetaX, dThetaDir]
    have hm11' : m11 b c a e f 1 1 1 1 = m22v := by rw [hm22]; rfl
    have hm12' : m12 b c a e f 1 1 1 1 = e := by simp only [m12]; ring
    have hm13' : m13 b c a e f 1 1 1 1 = 1 := by simp only [m13]; ring
    have hm22' : m22 b c a e f 1 1 1 1 = m33v := by rw [hm33]; rfl
    have hm23' : m23 b c a e f 1 1 1 1 = f := by simp only [m23]; ring
    have hm33' : m33 b c a e f 1 1 1 1 = m11v := by rw [hm11]; rfl
    have hc11' : cof11 b c a e f 1 1 1 1 = c22v := by rw [hc22]; simp only [cof11, cof22, m11, m13, m22, m23, m33]; ring
    have hc12' : cof12 b c a e f 1 1 1 1 = c23v := by rw [hc23]; simp only [cof12, cof23, m11, m12, m13, m23, m33]; ring
    have hc13' : cof13 b c a e f 1 1 1 1 = c12v := by rw [hc12]; simp only [cof13, cof12, m12, m13, m22, m23, m33]; ring
    have hc22' : cof22 b c a e f 1 1 1 1 = c33v := by rw [hc33]; simp only [cof22, cof33, m11, m12, m13, m22, m33]; ring
    have hc23' : cof23 b c a e f 1 1 1 1 = c13v := by rw [hc13]; simp only [cof23, cof13, m11, m12, m13, m22, m23]; ring
    have hc33' : cof33 b c a e f 1 1 1 1 = c11v := by rw [hc11]; simp only [cof33, cof11, m11, m12, m22, m23, m33]
    have hgx' : gHx b c a e f 1 1 1 1 = ghyv := hghy.symm
    have hgy' : gHy b c a e f 1 1 1 1 = ghzv := hghz.symm
    have hgz' : gHz b c a e f 1 1 1 1 = ghxv := hghx.symm
    have hs4' : CycleCubic.s4 b c a e f 1 = sv := by rw [hs]; simp only [CycleCubic.s4]; ring
    have hU' : CycleCubic.cubic b c a e f 1 1 1 1 = uv := by rw [hu]; simp only [CycleCubic.cubic]; ring
    have hH' : H b c a e f 1 1 1 1 = hv := by rw [hh]; simp only [H, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33]; ring
    have hUx' : Ux b c a e f 1 1 1 1 = uyv := huy.symm
    have hdgx' : dgHxX b c a e f 1 1 1 1 = ydghyv := by
      rw [hydghy_def, hbc_def, hae2_def, he2_def, hbf_def]; simp only [dgHxX]; ring
    have hdgy' : dgHyX b c a e f 1 1 1 1 = ydghzv := by
      rw [hydghz_def, habc9_def, hbc_def, hbf2_def, hf2_def, hce_def, hef_def]; simp only [dgHyX]; ring
    have hdgz' : dgHzX b c a e f 1 1 1 1 = xdghyv := by
      rw [hxdghy_def, habc9_def, hab6f_def, hae2_def, he2_def, hbf_def, hef_def]; simp only [dgHzX]; ring
    rw [hm11', hm12', hm13', hm22', hm23', hm33',
      hc11', hc12', hc13', hc22', hc23', hc33',
      hgx', hgy', hgz', hs4', hU', hH', hUx', hdgx', hdgy', hdgz',
      hty_def, hydB_def, hydc11_def, hydc13_def, hydc23_def, hydc33_def,
      hp1_def, hp2_def, hp3_def, hxx_def, hyy_def, hzz_def, hxy2_def, hxz2_def, hyz2_def,
      he2_def, hef_def]
    simp only [symQuad, symBilin]; ring
  have hj3 : j3v = 3 * J a b c 1 e f 1 1 1 := by
    have hJ := three_z_mul_J a b c 1 e f 1 1 1
    simp only [mul_one] at hJ
    rw [hJ, hj3_def, hu, hh, hq, hghx, hghy, hux, huy, htx, hty]
    ring
  rw [hlhs_def, hrhs0_def, hinner_def, hi0_def, hi1_def, hi2_def, hi3_def, hi4_def,
    hh4_def, hh3_def, hh2_def, hs2_def, hst_def, hq2_def, hj3]
  simp only [syzygyDiff, syzygyDiffRaw, ← hu, ← hh, ← hq, ← hs, ← ht]
  ring

private lemma map_syzygyDiffRaw {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (a b c d e f x y : K) :
    φ (syzygyDiffRaw a b c d e f x y) =
      syzygyDiffRaw (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ x) (φ y) := by
  simp only [syzygyDiffRaw, map_add, map_sub, map_mul, map_pow, map_ofNat,
    CycleCovariants.map_H, CycleCovariants.map_Theta, CycleCovariants.map_J, map_one]
  have hu : φ (CycleCubic.cubic a b c d e f x y 1) =
      CycleCubic.cubic (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ x) (φ y) 1 := by
    simp only [CycleCubic.cubic, map_add, map_mul, map_pow, map_one]
  have hs : φ (CycleCubic.s4 a b c d e f) = CycleCubic.s4 (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
    simp only [CycleCubic.s4, map_add, map_mul, map_pow]
  have ht : φ (CycleCubic.s6 a b c d e f) = CycleCubic.s6 (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
    simp only [CycleCubic.s6, map_add, map_sub, map_mul, map_pow, map_ofNat]
  rw [hu, hs, ht]

private lemma map_syzygyDiff {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (a b c d e f x y : K) :
    φ (syzygyDiff a b c d e f x y) =
      syzygyDiff (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ x) (φ y) := by
  simp only [syzygyDiff, map_mul, map_ofNat, map_syzygyDiffRaw]

private lemma syzygyDiff_unit {R : Type*} [CommRing R] (A B C E F : R) :
    syzygyDiff A B C 1 E F 1 1 = 0 := by
  have h0 : syzygyDiff (X (R := ℤ) (0 : Fin 5)) (X 1) (X 2) 1 (X 3) (X 4) 1 1 = 0 := by
    have hr := syzygyDiffAt_ring (X (R := ℤ) (0 : Fin 5)) (X 1) (X 2) (X 3) (X 4)
    have hp : syzygyDiffP5Z =
        syzygyDiffAt (ringOps P5Z) letB (X 0) (X 1) (3 * X 0) (3 * X 1) (X 0 * X 1)
          (27 * ((X 0 * X 1) * (X 0 * X 1))) (4 * (X 0 * X 0)) (4 * ((X 0 * X 1) * X 1))
          (6 * (X 0 * X 1)) (9 * (X 0 * X 1)) (X 2) (X 3) (X 4) := by
      unfold syzygyDiffP5Z; rfl
    rw [← hr, ← hp]
    exact syzygyDiffP5Z_zero
  let ψ : P5Z →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![A, B, C, E, F]
  have h1 := congrArg ψ h0
  rw [map_syzygyDiff, map_zero] at h1
  simpa only [ψ, map_one, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h1

/-! ### 4. Unimodular Torus-Scaling Lift from `d = x = y = 1` to `(a, b, c, d, e, f, x, y)` -/

private lemma syzygyDiff_scaled {R : Type*} [CommRing R] (al be ga A B C E F : R) :
    syzygyDiff (ga * al ^ 3 * A) (ga * be ^ 3 * B) (ga * al ^ 3 * be ^ 3 * C)
      (ga * al ^ 2 * be) (ga * al * be ^ 3 * E) (ga * al ^ 3 * be ^ 2 * F) be al =
    ga ^ 24 * al ^ 54 * be ^ 54 * syzygyDiff A B C 1 E F 1 1 := by
  set a := ga * al ^ 3 * A; set b := ga * be ^ 3 * B; set c := ga * al ^ 3 * be ^ 3 * C
  set d := ga * al ^ 2 * be; set e := ga * al * be ^ 3 * E; set f := ga * al ^ 3 * be ^ 2 * F
  have hm11 : m11 a b c d e f be al 1 = ga * al ^ 3 * be * m11 A B C 1 E F 1 1 1 := by
    simp only [m11, a, d]; ring
  have hm12 : m12 a b c d e f be al 1 = ga * al ^ 2 * be ^ 2 * m12 A B C 1 E F 1 1 1 := by
    simp only [m12, d]; ring
  have hm13 : m13 a b c d e f be al 1 = ga * al ^ 3 * be ^ 2 * m13 A B C 1 E F 1 1 1 := by
    simp only [m13, f]; ring
  have hm22 : m22 a b c d e f be al 1 = ga * al * be ^ 3 * m22 A B C 1 E F 1 1 1 := by
    simp only [m22, b, e]; ring
  have hm23 : m23 a b c d e f be al 1 = ga * al ^ 2 * be ^ 3 * m23 A B C 1 E F 1 1 1 := by
    simp only [m23, e]; ring
  have hm33 : m33 a b c d e f be al 1 = ga * al ^ 3 * be ^ 3 * m33 A B C 1 E F 1 1 1 := by
    simp only [m33, c, f]; ring
  have hc11 : cof11 a b c d e f be al 1 = ga ^ 2 * al ^ 4 * be ^ 6 * cof11 A B C 1 E F 1 1 1 := by
    simp only [cof11, hm22, hm33, hm23]; ring
  have hc12 : cof12 a b c d e f be al 1 = ga ^ 2 * al ^ 5 * be ^ 5 * cof12 A B C 1 E F 1 1 1 := by
    simp only [cof12, hm13, hm23, hm12, hm33]; ring
  have hc13 : cof13 a b c d e f be al 1 = ga ^ 2 * al ^ 4 * be ^ 5 * cof13 A B C 1 E F 1 1 1 := by
    simp only [cof13, hm12, hm23, hm13, hm22]; ring
  have hc22 : cof22 a b c d e f be al 1 = ga ^ 2 * al ^ 6 * be ^ 4 * cof22 A B C 1 E F 1 1 1 := by
    simp only [cof22, hm11, hm33, hm13]; ring
  have hc23 : cof23 a b c d e f be al 1 = ga ^ 2 * al ^ 5 * be ^ 4 * cof23 A B C 1 E F 1 1 1 := by
    simp only [cof23, hm12, hm13, hm11, hm23]; ring
  have hc33 : cof33 a b c d e f be al 1 = ga ^ 2 * al ^ 4 * be ^ 4 * cof33 A B C 1 E F 1 1 1 := by
    simp only [cof33, hm11, hm22, hm12]; ring
  have hH : H a b c d e f be al 1 = ga ^ 3 * al ^ 7 * be ^ 7 * H A B C 1 E F 1 1 1 := by
    simp only [H, hm11, hm12, hm13, hc11, hc12, hc13]; ring
  have hghx : gHx a b c d e f be al 1 = ga ^ 3 * al ^ 7 * be ^ 6 * gHx A B C 1 E F 1 1 1 := by
    simp only [gHx, a, b, c, d, e, f]; ring
  have hghy : gHy a b c d e f be al 1 = ga ^ 3 * al ^ 6 * be ^ 7 * gHy A B C 1 E F 1 1 1 := by
    simp only [gHy, gHx, a, b, c, d, e, f]; ring
  have hghz : gHz a b c d e f be al 1 = ga ^ 3 * al ^ 7 * be ^ 7 * gHz A B C 1 E F 1 1 1 := by
    simp only [gHz, gHx, a, b, c, d, e, f]; ring
  have hU : CycleCubic.cubic a b c d e f be al 1 =
      ga * al ^ 3 * be ^ 3 * CycleCubic.cubic A B C 1 E F 1 1 1 := by
    simp only [CycleCubic.cubic, a, b, c, d, e, f]; ring
  have hUx : Ux a b c d e f be al 1 = ga * al ^ 3 * be ^ 2 * Ux A B C 1 E F 1 1 1 := by
    simp only [Ux, a, d, f]; ring
  have hUy : Uy a b c d e f be al 1 = ga * al ^ 2 * be ^ 3 * Uy A B C 1 E F 1 1 1 := by
    simp only [Uy, Ux, b, d, e]; ring
  have hs4 : CycleCubic.s4 a b c d e f = ga ^ 4 * al ^ 8 * be ^ 8 * CycleCubic.s4 A B C 1 E F := by
    simp only [CycleCubic.s4, a, b, c, d, e, f]; ring
  have hs6 : CycleCubic.s6 a b c d e f = ga ^ 6 * al ^ 12 * be ^ 12 * CycleCubic.s6 A B C 1 E F := by
    simp only [CycleCubic.s6, a, b, c, d, e, f]; ring
  have hQ : Theta a b c d e f be al 1 = ga ^ 8 * al ^ 18 * be ^ 18 * Theta A B C 1 E F 1 1 1 := by
    simp only [Theta, borderedHessian, symQuad, hc11, hc12, hc13, hc22, hc23, hc33,
      hghx, hghy, hghz, hs4, hU, hH]; ring
  have hdgxx : dgHxX a b c d e f be al 1 = ga ^ 3 * al ^ 7 * be ^ 5 * dgHxX A B C 1 E F 1 1 1 := by
    simp only [dgHxX, a, b, c, d, e, f]; ring
  have hdgyx : dgHyX a b c d e f be al 1 = ga ^ 3 * al ^ 6 * be ^ 6 * dgHyX A B C 1 E F 1 1 1 := by
    simp only [dgHyX, a, b, c, d, e, f]; ring
  have hdgzx : dgHzX a b c d e f be al 1 = ga ^ 3 * al ^ 7 * be ^ 6 * dgHzX A B C 1 E F 1 1 1 := by
    simp only [dgHzX, a, b, c, d, e, f]; ring
  have hTx : ThetaX a b c d e f be al 1 = ga ^ 8 * al ^ 18 * be ^ 17 * ThetaX A B C 1 E F 1 1 1 := by
    simp only [ThetaX, dThetaDir, symQuad, symBilin, hm11, hm12, hm13, hm22, hm23, hm33,
      hc11, hc12, hc13, hc22, hc23, hc33, hH, hghx, hghy, hghz, hdgxx, hdgyx, hdgzx, hs4, hU, hUx, a, d, f]
    ring
  have hTy : ThetaY a b c d e f be al 1 = ga ^ 8 * al ^ 17 * be ^ 18 * ThetaY A B C 1 E F 1 1 1 := by
    have hm11' : m11 b c a e f d al 1 be = ga * al * be ^ 3 * m11 B C A E F 1 1 1 1 := by
      simp only [m11, b, e]; ring
    have hm12' : m12 b c a e f d al 1 be = ga * al ^ 2 * be ^ 3 * m12 B C A E F 1 1 1 1 := by
      simp only [m12, e]; ring
    have hm13' : m13 b c a e f d al 1 be = ga * al ^ 2 * be ^ 2 * m13 B C A E F 1 1 1 1 := by
      simp only [m13, d]; ring
    have hm22' : m22 b c a e f d al 1 be = ga * al ^ 3 * be ^ 3 * m22 B C A E F 1 1 1 1 := by
      simp only [m22, c, f]; ring
    have hm23' : m23 b c a e f d al 1 be = ga * al ^ 3 * be ^ 2 * m23 B C A E F 1 1 1 1 := by
      simp only [m23, f]; ring
    have hm33' : m33 b c a e f d al 1 be = ga * al ^ 3 * be * m33 B C A E F 1 1 1 1 := by
      simp only [m33, a, d]; ring
    have hc11' : cof11 b c a e f d al 1 be = ga ^ 2 * al ^ 6 * be ^ 4 * cof11 B C A E F 1 1 1 1 := by
      simp only [cof11, hm22', hm33', hm23']; ring
    have hc12' : cof12 b c a e f d al 1 be = ga ^ 2 * al ^ 5 * be ^ 4 * cof12 B C A E F 1 1 1 1 := by
      simp only [cof12, hm13', hm23', hm12', hm33']; ring
    have hc13' : cof13 b c a e f d al 1 be = ga ^ 2 * al ^ 5 * be ^ 5 * cof13 B C A E F 1 1 1 1 := by
      simp only [cof13, hm12', hm23', hm13', hm22']; ring
    have hc22' : cof22 b c a e f d al 1 be = ga ^ 2 * al ^ 4 * be ^ 4 * cof22 B C A E F 1 1 1 1 := by
      simp only [cof22, hm11', hm33', hm13']; ring
    have hc23' : cof23 b c a e f d al 1 be = ga ^ 2 * al ^ 4 * be ^ 5 * cof23 B C A E F 1 1 1 1 := by
      simp only [cof23, hm12', hm13', hm11', hm23']; ring
    have hc33' : cof33 b c a e f d al 1 be = ga ^ 2 * al ^ 4 * be ^ 6 * cof33 B C A E F 1 1 1 1 := by
      simp only [cof33, hm11', hm22', hm12']; ring
    have hH' : H b c a e f d al 1 be = ga ^ 3 * al ^ 7 * be ^ 7 * H B C A E F 1 1 1 1 := by
      simp only [H, hm11', hm12', hm13', hc11', hc12', hc13']; ring
    have hgx' : gHx b c a e f d al 1 be = ga ^ 3 * al ^ 6 * be ^ 7 * gHx B C A E F 1 1 1 1 := hghy
    have hgy' : gHy b c a e f d al 1 be = ga ^ 3 * al ^ 7 * be ^ 7 * gHy B C A E F 1 1 1 1 := hghz
    have hgz' : gHz b c a e f d al 1 be = ga ^ 3 * al ^ 7 * be ^ 6 * gHz B C A E F 1 1 1 1 := hghx
    have hdg1' : dgHxX b c a e f d al 1 be = ga ^ 3 * al ^ 5 * be ^ 7 * dgHxX B C A E F 1 1 1 1 := by
      simp only [dgHxX, a, b, c, d, e, f]; ring
    have hdg2' : dgHyX b c a e f d al 1 be = ga ^ 3 * al ^ 6 * be ^ 7 * dgHyX B C A E F 1 1 1 1 := by
      simp only [dgHyX, a, b, c, d, e, f]; ring
    have hdg3' : dgHzX b c a e f d al 1 be = ga ^ 3 * al ^ 6 * be ^ 6 * dgHzX B C A E F 1 1 1 1 := by
      simp only [dgHzX, a, b, c, d, e, f]; ring
    have hs4' : CycleCubic.s4 b c a e f d = ga ^ 4 * al ^ 8 * be ^ 8 * CycleCubic.s4 B C A E F 1 := by
      simp only [CycleCubic.s4, a, b, c, d, e, f]; ring
    have hU' : CycleCubic.cubic b c a e f d al 1 be =
        ga * al ^ 3 * be ^ 3 * CycleCubic.cubic B C A E F 1 1 1 1 := by
      simp only [CycleCubic.cubic, a, b, c, d, e, f]; ring
    have hUx' : Ux b c a e f d al 1 be = ga * al ^ 2 * be ^ 3 * Ux B C A E F 1 1 1 1 := hUy
    simp only [ThetaY, ThetaX, dThetaDir, symQuad, symBilin, hm11', hm12', hm13', hm22', hm23', hm33',
      hc11', hc12', hc13', hc22', hc23', hc33', hH', hgx', hgy', hgz', hdg1', hdg2', hdg3',
      hs4', hU', hUx', b, e, d]
    ring
  have h3J : 3 * J a b c d e f be al 1 = ga ^ 12 * al ^ 27 * be ^ 27 * (3 * J A B C 1 E F 1 1 1) := by
    have h1 := three_z_mul_J a b c d e f be al 1
    have h0 := three_z_mul_J A B C 1 E F 1 1 1
    simp only [mul_one] at h1 h0
    rw [h1, h0, hU, hH, hQ, hUx, hUy, hghx, hghy, hTx, hTy]
    ring
  have h9J2 : 9 * (J a b c d e f be al 1) ^ 2 =
      ga ^ 24 * al ^ 54 * be ^ 54 * (9 * (J A B C 1 E F 1 1 1) ^ 2) := by
    calc 9 * (J a b c d e f be al 1) ^ 2
        = (3 * J a b c d e f be al 1) ^ 2 := by ring
      _ = (ga ^ 12 * al ^ 27 * be ^ 27 * (3 * J A B C 1 E F 1 1 1)) ^ 2 := by rw [h3J]
      _ = ga ^ 24 * al ^ 54 * be ^ 54 * (9 * (J A B C 1 E F 1 1 1) ^ 2) := by ring
  dsimp only [syzygyDiff, syzygyDiffRaw]
  rw [hU, hH, hQ, hs4, hs6]
  linear_combination h9J2

private def scaleExp (m : Fin 8 →₀ ℕ) : Fin 8 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![
    m 0, m 1, m 2,
    m 0 + m 1 + m 2 + m 3 + m 4 + m 5,
    m 4, m 5,
    3 * m 1 + 3 * m 2 + m 3 + 3 * m 4 + 2 * m 5 + m 6,
    3 * m 0 + 3 * m 2 + 2 * m 3 + m 4 + 3 * m 5 + m 7]

private lemma scaleExp_injective : Function.Injective scaleExp := by
  intro m₁ m₂ h
  have hval : ∀ i : Fin 8, (scaleExp m₁) i = (scaleExp m₂) i := fun i => congrArg (fun f => f i) h
  have h0 : m₁ 0 = m₂ 0 := hval 0
  have h1 : m₁ 1 = m₂ 1 := hval 1
  have h2 : m₁ 2 = m₂ 2 := hval 2
  have h3 : m₁ 0 + m₁ 1 + m₁ 2 + m₁ 3 + m₁ 4 + m₁ 5 = m₂ 0 + m₂ 1 + m₂ 2 + m₂ 3 + m₂ 4 + m₂ 5 := hval 3
  have h4 : m₁ 4 = m₂ 4 := hval 4
  have h5 : m₁ 5 = m₂ 5 := hval 5
  have h6 : 3 * m₁ 1 + 3 * m₁ 2 + m₁ 3 + 3 * m₁ 4 + 2 * m₁ 5 + m₁ 6 =
      3 * m₂ 1 + 3 * m₂ 2 + m₂ 3 + 3 * m₂ 4 + 2 * m₂ 5 + m₂ 6 := hval 6
  have h7 : 3 * m₁ 0 + 3 * m₁ 2 + 2 * m₁ 3 + m₁ 4 + 3 * m₁ 5 + m₁ 7 =
      3 * m₂ 0 + 3 * m₂ 2 + 2 * m₂ 3 + m₂ 4 + 3 * m₂ 5 + m₂ 7 := hval 7
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · change m₁ 3 = m₂ 3; omega
  · exact h4
  · exact h5
  · change m₁ 6 = m₂ 6; omega
  · change m₁ 7 = m₂ 7; omega

private def scaleHom : MvPolynomial (Fin 8) ℤ →+* MvPolynomial (Fin 8) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![
    X 3 * X 7 ^ 3 * X 0,
    X 3 * X 6 ^ 3 * X 1,
    X 3 * X 7 ^ 3 * X 6 ^ 3 * X 2,
    X 3 * X 7 ^ 2 * X 6,
    X 3 * X 7 * X 6 ^ 3 * X 4,
    X 3 * X 7 ^ 3 * X 6 ^ 2 * X 5,
    X 6,
    X 7]

private lemma scaleHom_monomial (m : Fin 8 →₀ ℕ) (c : ℤ) :
    scaleHom (monomial m c) = monomial (scaleExp m) c := by
  rw [scaleHom, eval₂Hom_monomial, MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Finsupp.prod_of_support_subset (scaleExp m) (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  refine congrArg (C c * ·) ?_
  simp only [Fin.prod_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change (X 3 * X 7 ^ 3 * X 0) ^ m 0 * (X 3 * X 6 ^ 3 * X 1) ^ m 1 *
      (X 3 * X 7 ^ 3 * X 6 ^ 3 * X 2) ^ m 2 * (X 3 * X 7 ^ 2 * X 6) ^ m 3 *
      (X 3 * X 7 * X 6 ^ 3 * X 4) ^ m 4 * (X 3 * X 7 ^ 3 * X 6 ^ 2 * X 5) ^ m 5 *
      X 6 ^ m 6 * X 7 ^ m 7 =
    X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 *
      X 3 ^ (m 0 + m 1 + m 2 + m 3 + m 4 + m 5) * X 4 ^ m 4 * X 5 ^ m 5 *
      X 6 ^ (3 * m 1 + 3 * m 2 + m 3 + 3 * m 4 + 2 * m 5 + m 6) *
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
    let u := CycleCubic.cubic a b c d e f x y 1
    let h := H a b c d e f x y 1
    let q := Theta a b c d e f x y 1
    let j := J a b c d e f x y 1
    let s := CycleCubic.s4 a b c d e f
    let t := CycleCubic.s6 a b c d e f
    j ^ 2 = 4 * q ^ 3 + 4 * s * q * h ^ 4 - t * h ^ 6 +
      u * (27 * t * u * q ^ 2 - 108 * s ^ 3 * q * u ^ 3 + 54 * s * t * q * u ^ 2 * h -
        72 * s ^ 2 * q * u * h ^ 2 - 18 * t * q * h ^ 3 - 432 * s ^ 4 * u ^ 4 * h -
        297 * s ^ 2 * t * u ^ 3 * h ^ 2 - 108 * t ^ 2 * u ^ 2 * h ^ 3 +
        54 * s * t * u * h ^ 4 - 16 * s ^ 2 * h ^ 5) := by
  have huniv9 : syzygyDiff (X (R := ℤ) (0 : Fin 8)) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7) = 0 := by
    apply scaleHom_injective
    rw [map_zero, map_syzygyDiff]
    simp only [scaleHom, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [syzygyDiff_scaled, syzygyDiff_unit, mul_zero]
  have huniv : syzygyDiffRaw (X (R := ℤ) (0 : Fin 8)) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7) = 0 :=
    (mul_eq_zero.mp huniv9).resolve_left (by norm_num)
  let ev : MvPolynomial (Fin 8) ℤ →+* K :=
    MvPolynomial.eval₂Hom (Int.castRingHom K) ![a, b, c, d, e, f, x, y]
  have hK := congrArg ev huniv
  rw [map_syzygyDiffRaw, map_zero] at hK
  simp only [ev, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, syzygyDiffRaw] at hK
  exact sub_eq_zero.mp hK

end CycleCovariants.IdentityData
