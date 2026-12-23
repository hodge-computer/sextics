import HodgeComputer.Constructions.EllipticPoints.Volume
import HodgeComputer.Constructions.EllipticPoints.Residue
import HodgeComputer.Constructions.EllipticPoints.Change

/-!
# Restricted Poincaré residue in the de Rham complex of the function field

On a = 1, v = χw, the coefficient of the reduced pole on the chart w ≠ 0
is χ times the coefficient in Residue.on_cover. The equality below is a
vanishing statement about an actual class in degree four.
-/

noncomputable section
namespace EllipticPoints.Forms
open HodgeComputer.CechDeRham

section
variable {k K L : Type} [Field k] [Field K] [Field L] [CharZero K]
  [Algebra k L] [Algebra K L] {M : Type} [AddCommGroup M] [Module L M]
  [Module k M]

/-- A derivation into a module which kills the base kills all elements
separable algebraic over the base. -/
theorem kills_algebraic (D : Derivation k L M) (h : ∀ a, D (algebraMap K L a) = 0)
    (t : L) (ht : IsAlgebraic K t) : D t = 0 := by
  let : Module K M := Module.compHom M (algebraMap K L)
  have : IsScalarTower K L M := ⟨fun a x m => by
    change (a • x) • m = (algebraMap K L a) • x • m
    rw [Algebra.smul_def, mul_smul]⟩
  let d : Derivation K L M := Derivation.mk'
    { toFun := D
      map_add' := map_add D
      map_smul' := by
        intro a x
        rw [RingHom.id_apply, Algebra.smul_def, D.leibniz, h, smul_zero, add_zero]
        rfl }
    (fun a b => D.leibniz a b)
  have hp := (minpoly.irreducible ht.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K t)
  have he := d.map_aeval (minpoly K t) t
  rw [minpoly.aeval, map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left hp

end

end EllipticPoints.Forms

namespace EllipticPoints.Skew
open Forms Change.Skew CyclicCover.Skew HodgeComputer.CechDeRham

abbrev Ω₁ := Ω[Cover⁄ℂ]

private theorem kills_x (J : Derivation ℂ Cover Ω₁) (hx : ∀ i, J (x i) = 0)
    (t : Cover) : J t = 0 := by
  have hp (p : Poly) : J (algebraMap Base Cover (algebraMap Poly Base p)) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      change J (algebraMap Base Cover (algebraMap Poly Base (algebraMap ℂ Poly a))) = 0
      rw [← IsScalarTower.algebraMap_apply ℂ Poly Base, ← IsScalarTower.algebraMap_apply ℂ Base Cover]
      exact J.map_algebraMap a
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, map_mul, J.leibniz, hp, show J (algebraMap Base Cover (algebraMap Poly Base
        (MvPolynomial.X i))) = 0 from hx i, smul_zero, smul_zero, add_zero]
  refine kills_algebraic (K := Base) J ?_ t (Algebra.IsAlgebraic.isAlgebraic t)
  intro a
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective Poly a
  rw [map_div₀, J.leibniz_div, hp, hp, smul_zero, smul_zero, sub_zero, smul_zero]

def complexD (i : Fin 4) : Derivation ℂ Cover Cover :=
  Change.relative (δ i) (dx_const i)

/-- The ordered differential coordinates b,c,d,e of the cyclic cover. -/
def generic : Chart ℂ Cover 4 where
  x := x
  d := complexD
  action := dx
  expansion := by
    let D := KaehlerDifferential.D ℂ Cover
    let B : Fin 4 → Derivation ℂ Cover Ω₁ :=
      fun i => (LinearMap.toSpanSingleton Cover Ω₁ (D (x i))).compDer (complexD i)
    have he (a : Cover) : (D - ∑ i, B i) a =
        D a - ∑ i, complexD i a • D (x i) := by
      have e : (∑ i, B i) a = ∑ i, B i a := by
        simp [Fin.sum_univ_four]
      rw [sub_apply, e]
      rfl
    have h (j : Fin 4) : (D - ∑ i, B i) (x j) = 0 := by
      rw [he]
      simp [show ∀ i, complexD i (x j) = if j = i then 1 else 0 from fun i => dx i j]
    intro a
    exact sub_eq_zero.mp ((he a).symm.trans (kills_x _ h a))

def residueScalar (χ : ℂ) : Cover :=
  algebraMap ℂ Cover χ * Residue.coefficient (x 2) w

def residueForm (χ : ℂ) := residueScalar χ • volume ℂ x

def residueClass (χ : ℂ) : (deRhamComplex ℂ Cover).H 4 :=
  (deRhamComplex ℂ Cover).mkH 4 (residueForm χ) (generic.closed _)

theorem generic_support (χ : ℂ) (hχ : χ^6 = -1) :
    (∃ u v : Base, 6/5*G*(D u + T v) - D G*u - T G*v = z 2^3) ↔
      residueClass χ = 0 := by
  have hne : χ ≠ 0 := by
    intro h
    rw [h] at hχ
    norm_num at hχ
  have hc : (-χ / 6 : ℂ) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hne) (by norm_num)
  have hm : residueScalar χ = algebraMap ℂ Cover (-χ / 6) * CyclicCover.phi (x 2) w := by
    rw [residueScalar, Residue.coefficient_eq, map_div₀, map_ofNat, map_neg]
    ring
  have hz : residueClass χ = 0 ↔ (∃ η : deRhamModule ℂ Cover 3,
      deRhamDiff ℂ Cover 3 η = residueScalar χ • volume ℂ generic.x) :=
    ((deRhamComplex ℂ Cover).mkH_eq_zero_iff 4 _ (generic.closed _)).trans
      ((deRhamComplex ℂ Cover).mem_boundaries_iff 4 _)
  rw [lemma1, hz]
  change (∃ v : Fin 4 → Cover, ∑ i, complexD i (v i) = CyclicCover.phi (x 2) w) ↔
    (∃ η : deRhamModule ℂ Cover 3, deRhamDiff ℂ Cover 3 η = residueScalar χ • volume ℂ generic.x)
  rw [generic.exact_iff, hm, ← Algebra.smul_def]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i => (-χ / 6 : ℂ) • v i, ?_⟩
    change ∑ i, complexD i _ = _
    rw [← hv, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (complexD i).map_smul _ _
  · rintro ⟨v,hv⟩
    refine ⟨fun i => (-χ / 6 : ℂ)⁻¹ • v i, ?_⟩
    simp only [Derivation.map_smul, ← Finset.smul_sum]
    exact (congrArg ((-χ / 6 : ℂ)⁻¹ • ·) hv).trans (inv_smul_smul₀ hc _)

end EllipticPoints.Skew
