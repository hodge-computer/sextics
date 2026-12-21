import HodgeComputer.Constructions.DoubleOctic.Grading

/-!
# Octics for the complementary pencil

Use the sum ratio ℓ = y/x, keeping the differences L, W and
the cross terms u, v as coordinates. In this ring r = x² becomes
u² + 4L². The scalar t specializes to 1/8. The last two variables
have negative sign, so D and B are even and T is odd.
The parity method follows the first Klein pencil of fqlx.
Prepared with OpenAI Codex.
-/

namespace KleinBranch

open DoubleOctic.Grading DoubleOctic.Euler MvPolynomial
noncomputable section

section
variable {R : Type*} [CommRing R] (ℓ t : R) (p : Fin 4 → R)

def r := p 2 ^ 2 + 4 * p 0 ^ 2

def d := 2*p 3^2 - ℓ^2*r p + p 1^2

def T := p 2 + 4*p 3

def P :=
  (8 - 200*ℓ + 540*ℓ^2 + 520*ℓ^3)*r p - 26*p 2^2 + 320*p 2*p 3 - 1600*p 3^2
    + 180*ℓ*p 2^2 - 320*ℓ*p 2*p 3 - 640*ℓ*p 3^2
    + 4*p 1*(p 0*(60 + 220*ℓ) - p 1*(225 + 90*ℓ))

def κ := 7*(3*p 1+5*p 0)

def a₁ := 20*ℓ*p 2+(5-2*ℓ)*p 3

def c₂ := 20*p 1*p 2-(19*p 1+5*p 0)*p 3

def b₃ :=
  20*p 1*(ℓ*r p+8*p 2*p 3)+(20*p 0+68*p 1)*(ℓ^2*r p)
    -320*(p 0+p 1)*p 3^2-4*κ p*p 1^2

def E := 7*(4*b₃ ℓ p^2 + 128*d ℓ p*(4*κ p*p 3*c₂ p-r p*a₁ ℓ p^2))

def quintic (i j u v l w : R) : R :=
  let i₃ := 304*l^3 + 88*l^2*w + 1920*l*w^2 - 740*w^3 + v^2*(5120*l-1440*w)
    + u*v*(960*w-800*l) + u^2*(64*l+3*w)
  let j₃ := 1320*l^3 - 7080*l^2*w + 1980*l*w^2 - 596*w^3 + v^2*(2480*l-1968*w)
    + u*v*(960*l+1200*w) - u^2*(210*l+840*w)
  let z₅ := 360*l^3*w^2 + 5400*l^2*w^3 - 64*l^5 - 672*l^4*w - 490*l*w^4 - 294*w^5
    + v^2*(3200*l^3+9600*l^2*w-2800*l*w^2-1232*w^3) - v^4*(3360*l+224*w)
    - u*v*(640*l^3+1920*l^2*w+2240*v^2*w+560*w^3)
    + u^2*(20*l^3-60*l^2*w+90*l*w^2+1350*w^3) + u^2*(l+3*w)*(800*v^2-160*u*v+9*u^2)
  i*(i₃ + j*(100*w-1880*l)) + j*(j₃ + j*(1018*w-1490*l)) + z₅

def B := quintic (ℓ*r p) (ℓ^2*r p) (p 2) (p 3) (p 0) (p 1)

def H := 2*t^2*d ℓ p * (r p*P ℓ p ^ 2 + E ℓ p)

def G := 4*t*d ℓ p*T p*B ℓ p

theorem maps {S : Type*} [CommRing S] (f : R →+* S) :
    f (H ℓ t p) = H (f ℓ) (f t) (f ∘ p) ∧
    f (G ℓ t p) = G (f ℓ) (f t) (f ∘ p) := by
  simp only [H, G, d, r, T, P, E, κ, b₃, a₁, c₂, B, quintic, map_mul, map_pow,
    map_sub, map_add, map_ofNat, Function.comp_apply, and_self]

end

variable {k : Type*} [Field k]

theorem constant (a : k) : Pure 0 (C a : Poly k) := by
  simpa [monomial_zero'] using pure_monomial (0 : Exp) a

theorem numeral (n : ℕ) : Pure 0 (n : Poly k) := by
  simpa only [map_natCast] using constant (n : k)

theorem quintic_grade {i j u v l w : Poly k} (a : Pure (2,0) i) (b : Pure (2,0) j)
    (c : Pure (1,1) u) (d : Pure (1,1) v) (x : Pure (1,0) l) (y : Pure (1,0) w) :
    Pure (5,0) (quintic i j u v l w) := by
  have n (t : ℕ) : Pure 0 (t : Poly k) := numeral _
  have hi : Pure (3,0) (304*l^3 + 88*l^2*w + 1920*l*w^2 - 740*w^3 + v^2*(5120*l-1440*w)
      + u*v*(960*w-800*l) + u^2*(64*l+3*w)) := by
    have h := (((n 304).mul (x.pow 3)).add (((n 88).mul (x.pow 2)).mul y)).add
      (((n 1920).mul x).mul (y.pow 2))
    have e := (h.sub ((n 740).mul (y.pow 3))).add
      ((d.pow 2).mul (((n 5120).mul x).sub ((n 1440).mul y)))
    exact (e.add ((c.mul d).mul (((n 960).mul y).sub ((n 800).mul x)))).add
      ((c.pow 2).mul (((n 64).mul x).add ((n 3).mul y)))
  have hj : Pure (3,0) (1320*l^3 - 7080*l^2*w + 1980*l*w^2 - 596*w^3 + v^2*(2480*l-1968*w)
      + u*v*(960*l+1200*w) - u^2*(210*l+840*w)) := by
    have h := (((n 1320).mul (x.pow 3)).sub (((n 7080).mul (x.pow 2)).mul y)).add
      (((n 1980).mul x).mul (y.pow 2))
    have e := (h.sub ((n 596).mul (y.pow 3))).add
      ((d.pow 2).mul (((n 2480).mul x).sub ((n 1968).mul y)))
    exact (e.add ((c.mul d).mul (((n 960).mul x).add ((n 1200).mul y)))).sub
      ((c.pow 2).mul (((n 210).mul x).add ((n 840).mul y)))
  have h₁ := ((((n 360).mul (x.pow 3)).mul (y.pow 2)).add
    (((n 5400).mul (x.pow 2)).mul (y.pow 3))).sub ((n 64).mul (x.pow 5))
  have h₂ := ((h₁.sub (((n 672).mul (x.pow 4)).mul y)).sub
    (((n 490).mul x).mul (y.pow 4))).sub ((n 294).mul (y.pow 5))
  have h₃ := h₂.add ((d.pow 2).mul (((((n 3200).mul (x.pow 3)).add
    (((n 9600).mul (x.pow 2)).mul y)).sub (((n 2800).mul x).mul (y.pow 2))).sub
    ((n 1232).mul (y.pow 3))))
  have h₄ := (h₃.sub ((d.pow 4).mul (((n 3360).mul x).add ((n 224).mul y)))).sub
    ((c.mul d).mul (((((n 640).mul (x.pow 3)).add (((n 1920).mul (x.pow 2)).mul y)).add
      (((n 2240).mul (d.pow 2)).mul y)).add ((n 560).mul (y.pow 3))))
  have h₅ := h₄.add ((c.pow 2).mul (((((n 20).mul (x.pow 3)).sub
    (((n 60).mul (x.pow 2)).mul y)).add (((n 90).mul x).mul (y.pow 2))).add
    ((n 1350).mul (y.pow 3))))
  have h₆ := h₅.add (((c.pow 2).mul (x.add ((n 3).mul y))).mul
    ((((n 800).mul (d.pow 2)).sub (((n 160).mul c).mul d)).add ((n 9).mul (c.pow 2))))
  exact ((a.mul (hi.add (b.mul (((n 100).mul y).sub ((n 1880).mul x))))).add
    (b.mul (hj.add (b.mul (((n 1018).mul y).sub ((n 1490).mul x)))))).add h₆

theorem parity (ℓ₀ t₀ : k) :
    Pure (8,0) (H (C ℓ₀) (C t₀) (X : Fin 4 → Poly k)) ∧
    Pure (8,1) (G (C ℓ₀) (C t₀) (X : Fin 4 → Poly k)) := by
  let ℓ : Poly k := C ℓ₀
  let t : Poly k := C t₀
  let p : Fin 4 → Poly k := X
  have l : Pure 0 ℓ := constant _
  have w : Pure 0 t := constant _
  have n (j : ℕ) : Pure 0 (j : Poly k) := numeral _
  have x : Pure (1,0) (p 0) := by simpa [varWt, wt, p] using (pure_X (K := k) 0)
  have y : Pure (1,0) (p 1) := by simpa [varWt, wt, p] using (pure_X (K := k) 1)
  have u : Pure (1,1) (p 2) := by simpa [varWt, wt, p] using (pure_X (K := k) 2)
  have v : Pure (1,1) (p 3) := by simpa [varWt, wt, p] using (pure_X (K := k) 3)
  have hr : Pure (2,0) (r p) := (u.pow 2).add ((n 4).mul (x.pow 2))
  have hd : Pure (2,0) (d ℓ p) :=
    (((n 2).mul (v.pow 2)).sub ((l.pow 2).mul hr)).add (y.pow 2)
  have ht : Pure (1,1) (T p) := u.add ((n 4).mul v)
  have hk : Pure (1,0) (κ p) := (n 7).mul (((n 3).mul y).add ((n 5).mul x))
  have ha : Pure (1,1) (a₁ ℓ p) :=
    (((n 20).mul l).mul u).add (((n 5).sub ((n 2).mul l)).mul v)
  have hc : Pure (2,1) (c₂ p) :=
    (((n 20).mul y).mul u).sub ((((n 19).mul y).add ((n 5).mul x)).mul v)
  have hb : Pure (3,0) (b₃ ℓ p) :=
    (((((n 20).mul y).mul ((l.mul hr).add (((n 8).mul u).mul v))).add
      ((((n 20).mul x).add ((n 68).mul y)).mul ((l.pow 2).mul hr))).sub
      (((n 320).mul (x.add y)).mul (v.pow 2))).sub (((n 4).mul hk).mul (y.pow 2))
  have he : Pure (6,0) (E ℓ p) :=
    (n 7).mul (((n 4).mul (hb.pow 2)).add (((n 128).mul hd).mul
      (((((n 4).mul hk).mul v).mul hc).sub (hr.mul (ha.pow 2)))))
  have hp : Pure (2,0) (P ℓ p) := by
    have h₁ := ((((n 8).sub ((n 200).mul l)).add ((n 540).mul (l.pow 2))).add
      ((n 520).mul (l.pow 3))).mul hr
    have h₂ := ((h₁.sub ((n 26).mul (u.pow 2))).add (((n 320).mul u).mul v)).sub
      ((n 1600).mul (v.pow 2))
    have h₃ := ((h₂.add (((n 180).mul l).mul (u.pow 2))).sub
      ((((n 320).mul l).mul u).mul v)).sub (((n 640).mul l).mul (v.pow 2))
    exact h₃.add (((n 4).mul y).mul ((x.mul ((n 60).add ((n 220).mul l))).sub
      (y.mul ((n 225).add ((n 90).mul l)))))
  have hq : Pure (5,0) (B ℓ p) := quintic_grade (l.mul hr) ((l.pow 2).mul hr) u v x y
  exact ⟨(((n 2).mul (w.pow 2)).mul hd).mul ((hr.mul (hp.pow 2)).add he),
    ((((n 4).mul w).mul hd).mul ht).mul hq⟩

end
end KleinBranch

/-!
## Evaluating the base forms

The pencil ratio ℓ = y/x only appears in combinations whose
denominators cancel by x² = u² + 4L².
-/

namespace KleinBranchValue

open KleinBranch

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def base (l w u v : K) : Fin 4 → K := ![l, w, u, v]

def dc (y v w : K) := 2*v^2-y^2+w^2

def pc (x y u v l w : K) :=
  8*x^3-200*x^2*y+540*x*y^2+520*y^3-26*x*u^2+320*x*u*v-1600*x*v^2
    + 180*y*u^2-320*y*u*v-640*y*v^2 + 4*w*(l*(60*x+220*y)-w*(225*x+90*y))

def kc (l w : K) := 7*(3*w+5*l)

def ac (x y u v : K) := 20*y*u+(5*x-2*y)*v

def cc (u v l w : K) := 20*w*u-(19*w+5*l)*v

def bc (x y u v l w : K) :=
  20*w*(x*y+8*u*v)+(20*l+68*w)*y^2-320*(l+w)*v^2-4*kc l w*w^2

def ec (x y u v l w : K) :=
  7*(4*bc x y u v l w^2 + 128*dc y v w*(4*kc l w*v*cc u v l w-ac x y u v^2))

variable {x u l : K} (y v w : K) (hr : x^2 - u^2 = 4*l^2) (hx : x ≠ 0)

include hr in
omit [CharZero K] in
theorem r_base : r (base l w u v) = x^2 := by
  simp [r, base]
  linear_combination -hr

include hr hx

omit [CharZero K] in
theorem d_base : d (y/x) (base l w u v) = dc y v w := by
  rw [d, r_base v w hr, dc, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hx)]
  rfl

omit [CharZero K] in
theorem p_base : x * P (y/x) (base l w u v) = pc x y u v l w := by
  rw [P, r_base v w hr, pc]
  simp [base]
  field_simp

omit [CharZero K] in
theorem b_base : b₃ (y/x) (base l w u v) = bc x y u v l w := by
  rw [b₃, r_base v w hr, bc, κ, kc]
  simp [base]
  field_simp

omit [CharZero K] in
theorem e_base : E (y/x) (base l w u v) = ec x y u v l w := by
  have ha : x * a₁ (y/x) (base l w u v) = ac x y u v := by
    simp [a₁, ac, base]
    field_simp
  rw [E, ec, r_base v w hr, ← mul_pow x, ha, b_base y v w hr hx, d_base y v w hr hx]
  rfl

theorem h_base : H (y/x) 8⁻¹ (base l w u v) =
    dc y v w / 32 * (pc x y u v l w^2 + ec x y u v l w) := by
  rw [H, r_base v w hr, ← mul_pow x, p_base y v w hr hx, d_base y v w hr hx,
    e_base y v w hr hx]
  ring

theorem g_base : G (y/x) 8⁻¹ (base l w u v) =
    dc y v w * (u+4*v) * quintic (x*y) (y^2) u v l w / 2 := by
  have e : y/x*x^2 = x*y := by field_simp
  rw [G, d_base y v w hr hx, T, B, r_base v w hr, e, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero _ hx)]
  change 4 * (8 : K)⁻¹ * dc y v w * (u+4*v) * quintic (x*y) (y^2) u v l w = _
  ring

end
end KleinBranchValue
