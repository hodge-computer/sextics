import HodgeComputer.Constructions.DoubleOctic.Grading

/-!
# The branch polynomials over the pencil

The parameter ℓ is the value of λ. The constant t will be 1/8, so the
formulas work both in a coefficient field and in its polynomial ring.
The four entries of p have signs +,+,-,- in that order.
Prepared with OpenAI Codex.
-/

namespace KleinBranch

open DoubleOctic.Grading DoubleOctic.Euler MvPolynomial
noncomputable section

section
variable {R : Type*} [CommRing R] (ℓ t : R) (p : Fin 4 → R)

def r := p 0 ^ 2 - p 2 ^ 2

def d := p 3 ^ 2 - 4 * t * p 1 ^ 2 + t * ℓ ^ 2 * r p

def T := p 3 + 2 * t * p 2

def P :=
  8*p 0^3 - 200*p 0^2*p 1 + 540*p 0*p 1^2 + 520*p 1^3 - 26*p 0*p 2^2
    + 320*p 0*p 2*p 3 - 1600*p 0*p 3^2 + 180*p 1*p 2^2 - 320*p 1*p 2*p 3
    - 640*p 1*p 3^2 + r p*ℓ*(60*p 0+220*p 1-ℓ*(225*p 0+90*p 1))

def κ := 7*(3*ℓ+5)

def a₂ := 20*p 1*p 2+(5*p 0-2*p 1)*p 3

def c₁ := 20*ℓ*p 2-(19*ℓ+5)*p 3

def b₂ :=
  20*ℓ*(p 0*p 1+8*p 2*p 3)+(20+68*ℓ)*p 1^2-320*(1+ℓ)*p 3^2-κ ℓ*ℓ^2*r p

def E := 7*(r p*b₂ ℓ p^2 + 256*d ℓ t p*(κ ℓ*r p*p 3*c₁ ℓ p - a₂ p^2))

def H := d ℓ t p * (P ℓ p ^ 2 + E ℓ t p)

def G := 256 * d ℓ t p * T t p ^ 3 * P ℓ p

theorem maps {S : Type*} [CommRing S] (f : R →+* S) :
    f (H ℓ t p) = H (f ℓ) (f t) (f ∘ p) ∧
    f (G ℓ t p) = G (f ℓ) (f t) (f ∘ p) ∧
    f (d ℓ t p) = d (f ℓ) (f t) (f ∘ p) ∧
    f (P ℓ p) = P (f ℓ) (f ∘ p) ∧ f (T t p) = T (f t) (f ∘ p) := by
  simp only [H, G, d, r, T, P, E, κ, b₂, a₂, c₁, map_mul, map_pow, map_sub, map_add,
    map_one, map_ofNat, Function.comp_apply, and_self]

end

variable {k : Type*} [Field k]

theorem constant (a : k) : Pure 0 (C a : Poly k) := by
  simpa [monomial_zero'] using pure_monomial (0 : Exp) a

theorem numeral (n : ℕ) : Pure 0 (n : Poly k) := by
  simpa only [map_natCast] using constant (n : k)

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
  have hr : Pure (2,0) (r p) := (x.pow 2).sub (u.pow 2)
  have hd : Pure (2,0) (d ℓ t p) :=
    ((v.pow 2).sub (((n 4).mul w).mul (y.pow 2))).add ((w.mul (l.pow 2)).mul hr)
  have ht : Pure (1,1) (T t p) := v.add (((n 2).mul w).mul u)
  have hk : Pure 0 (κ ℓ) := (n 7).mul (((n 3).mul l).add (n 5))
  have ha : Pure (2,1) (a₂ p) :=
    (((n 20).mul y).mul u).add ((((n 5).mul x).sub ((n 2).mul y)).mul v)
  have hc : Pure (1,1) (c₁ ℓ p) :=
    (((n 20).mul l).mul u).sub ((((n 19).mul l).add (n 5)).mul v)
  have hb : Pure (2,0) (b₂ ℓ p) :=
    (((((n 20).mul l).mul ((x.mul y).add (((n 8).mul u).mul v))).add
      (((n 20).add ((n 68).mul l)).mul (y.pow 2))).sub
      (((n 320).mul (pure_one.add l)).mul (v.pow 2))).sub ((hk.mul (l.pow 2)).mul hr)
  have he : Pure (6,0) (E ℓ t p) :=
    (n 7).mul ((hr.mul (hb.pow 2)).add (((n 256).mul hd).mul
      ((((hk.mul hr).mul v).mul hc).sub (ha.pow 2))))
  have hp : Pure (3,0) (P ℓ p) := by
    have h₁ := (((n 8).mul (x.pow 3)).sub (((n 200).mul (x.pow 2)).mul y)).add
      (((n 540).mul x).mul (y.pow 2))
    have h₂ := ((h₁.add ((n 520).mul (y.pow 3))).sub (((n 26).mul x).mul (u.pow 2))).add
      ((((n 320).mul x).mul u).mul v)
    have h₃ := ((h₂.sub (((n 1600).mul x).mul (v.pow 2))).add
      (((n 180).mul y).mul (u.pow 2))).sub ((((n 320).mul y).mul u).mul v)
    exact (h₃.sub (((n 640).mul y).mul (v.pow 2))).add ((hr.mul l).mul
      ((((n 60).mul x).add ((n 220).mul y)).sub
        (l.mul (((n 225).mul x).add ((n 90).mul y)))))
  exact ⟨hd.mul ((hp.pow 2).add he), (((n 256).mul hd).mul (ht.pow 3)).mul hp⟩

end
end KleinBranch
