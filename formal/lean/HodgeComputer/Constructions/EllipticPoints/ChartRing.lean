import HodgeComputer.Constructions.EllipticPoints.MarkingDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The affine sextic and its function field

On a = 1 put v = χw with χ⁶ = −1. We use the monic presentation
ℂ[b,c,d,e][w] / (w⁶ − G). To check that this is the whole affine chart,
we prove that w has degree six over the rational function field. Any
rational square or cube root of G would already be a polynomial and give
a square or cube root of 1 + b⁶ on the line c = d = e = 0.
-/

noncomputable section
namespace EllipticPoints.Affine
open Polynomial IntermediateField Module CyclicCover.Skew Change.Skew

def g : Poly :=
  let y : Fin 4 → Poly := MvPolynomial.X
  1 + y 0^6 + y 1^6 + y 2^6 + y 3^6 +
    y 0*y 2*y 3 * (1 + y 0^2*y 1 + MvPolynomial.C (7:ℂ)⁻¹ * (y 2^2 - y 3^2))

theorem g_eq : algebraMap Poly Base g = G := by
  have hc (a : ℂ) : algebraMap Poly Base (MvPolynomial.C a) = algebraMap ℂ Base a :=
    (IsScalarTower.algebraMap_apply ℂ Poly Base a).symm
  simp only [g, G, z, map_add, map_mul, map_one, map_pow, map_sub, hc, map_inv₀, map_ofNat]
  ring

theorem no_power {n : ℕ} (hn : 1 < n) (u : Base) : u^n ≠ G := by
  intro hu
  rw [← g_eq] at hu
  have hi : IsIntegral Poly (u^n) := hu.symm ▸ isIntegral_algebraMap
  obtain ⟨v,hv⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (Nat.zero_lt_of_lt hn) hi
  have he : v^n = g := by
    apply IsFractionRing.injective Poly Base
    rw [map_pow, hv, hu]
  let φ : Poly →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval fun i => if i = 0 then X else 0
  let p : ℂ[X] := X^6 - C (-1)
  have hs : p.Separable :=
    (X_pow_sub_C_separable_iff (by decide : 0 < 6) (neg_ne_zero.mpr one_ne_zero)).mpr (by norm_num)
  have hp : 0 < p.natDegree := by rw [show p = _ from rfl, natDegree_X_pow_sub_C]; decide
  have hφ : φ g = p := by
    norm_num [φ, g, p]
    ring
  apply Noncube.no_power hs.squarefree hp hn (algebraMap ℂ[X] (RatFunc ℂ) (φ v))
  rw [← map_pow, ← map_pow, he, hφ]

theorem equation : aeval w (X^6 - C G) = 0 := by
  rw [map_sub, aeval_X_pow, aeval_C, w_pow, sub_self]

theorem degree_six : finrank Base Cover = 6 := by
  have h2 : finrank Base Base⟮w^3⟯ = 2 :=
    MarkingDegree.radical_degree (by decide : Nat.Prime 2) G (no_power (by decide))
      (by rw [← pow_mul]; exact w_pow)
  have h3 : finrank Base Base⟮w^2⟯ = 3 :=
    MarkingDegree.radical_degree (by decide : Nat.Prime 3) G (no_power (by decide))
      (by rw [← pow_mul]; exact w_pow)
  have e2 := finrank_mul_finrank Base Base⟮w^3⟯ Cover
  have e3 := finrank_mul_finrank Base Base⟮w^2⟯ Cover
  rw [h2] at e2
  rw [h3] at e3
  have hpos := finrank_pos (R := Base) (M := Cover)
  have hle : finrank Base Cover ≤ 6 := by
    have he : aeval selected (X^6 - C G) = 0 := by
      rw [map_sub, aeval_X_pow, aeval_C, sub_eq_zero]
      exact (IsAlgClosed.exists_pow_nat_eq (algebraMap Base (AlgebraicClosure Base) G)
        (n := 6) (by decide)).choose_spec
    rw [show Cover = Base⟮selected⟯ from rfl, adjoin.finrank (Algebra.IsIntegral.isIntegral selected)]
    simpa only [natDegree_X_pow_sub_C] using
      natDegree_le_of_dvd (minpoly.dvd Base selected he) (X_pow_sub_C_ne_zero (by decide) G)
  omega

theorem minimal : X^6 - C G = minpoly Base w := by
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral w))
    (monic_X_pow_sub_C G (by decide)) (minpoly.dvd Base w equation)
  have h : minpoly Base w = minpoly Base selected := IntermediateField.minpoly_gen Base selected
  rw [natDegree_X_pow_sub_C, h, ← adjoin.finrank (Algebra.IsIntegral.isIntegral selected)]
  exact degree_six.ge

def J : Poly[X] := X^6 - C g
abbrev R := AdjoinRoot J
def y (i : Fin 4) : R := AdjoinRoot.of J (MvPolynomial.X i)
def W : R := AdjoinRoot.root J

def includePoly : Poly →ₐ[ℂ] Cover :=
  (IsScalarTower.toAlgHom ℂ Base Cover).comp (IsScalarTower.toAlgHom ℂ Poly Base)

theorem eval_map (p : Poly[X]) :
    p.eval₂ (includePoly : Poly →+* Cover) w = aeval w (p.map (algebraMap Poly Base)) := by
  rw [aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, Polynomial.map_map]
  rfl

theorem map_J : J.map (algebraMap Poly Base) = X^6 - C G := by
  rw [J, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, g_eq]

def embed : R →ₐ[ℂ] Cover :=
  AdjoinRoot.liftAlgHom J includePoly w (by rw [eval_map, map_J, equation])

theorem embed_W : embed W = w := AdjoinRoot.liftAlgHom_root _ _ _ _
theorem embed_y (i : Fin 4) : embed (y i) = x i := AdjoinRoot.liftAlgHom_of _ _ _ _ _

theorem embed_injective : Function.Injective embed := by
  apply (injective_iff_map_eq_zero embed).mpr
  intro a
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
  rw [embed, AdjoinRoot.liftAlgHom_mk, eval_map, AdjoinRoot.mk_eq_zero,
    ← Polynomial.map_dvd_map (algebraMap Poly Base) (IsFractionRing.injective Poly Base)
      (show J.Monic from monic_X_pow_sub_C g (by decide)), map_J, minimal]
  exact minpoly.dvd Base w

end EllipticPoints.Affine
