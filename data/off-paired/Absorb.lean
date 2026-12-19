import Proposal.Charts
import Proposal.Specialization

/-!
# Evaluating a rational primitive on a double cover

The fifth coordinate is held fixed. Independent coordinate
derivations embed the four-variable function field in the given
chart. Dividing the rational primitive by the square root untwists
the differential.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Weierstrass

open MvPolynomial DoubleOctic.Twist DoubleOctic.SeedRelation
open DoubleOctic.Euler (Poly)

variable {k K : Type} [Field k] [Field K]
  {x : Fin 5 → K} (c : Chart K x) (φ : k →+* K)

def value (φ : k →+* K) (x : Fin 5 → K) : P k →+* K :=
  (eval₂Hom φ fun i : Fin 4 => x i.castSucc).comp affine.toRingHom

@[simp] theorem value_C (a : k) : value φ x (C a) = φ a := by
  rw [value,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,affine_C]
  exact eval₂_C _ _ _

theorem value_X (i : Fin 4) : value φ x (X i.castSucc) = x i.castSucc := by
  rw [value,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,affine_X]
  exact eval₂_X _ _ _

theorem value_last : value φ x (X (Fin.last 4)) = 1 := by
  rw [value,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,affine_last,map_one]

variable [CharZero K]

theorem untwist {B : Type} [Field B] (ι : B →+* K) (d : Diff B) (D : Diff K)
    (hd : ∀ z, D (ι z) = ι (d z)) {H : B} {Y : K}
    (hy : Y ≠ 0) (he : ι H = Y^2) (v : B) :
    ι (TwistedDeRham.op (1 / 2 : ℚ) H d v) / Y = D (ι v / Y) := by
  have hhalf : ((1 / 2 : ℚ) : B) = 1 / 2 := by rw [Rat.cast_def]; norm_num
  rw [TwistedDeRham.op_apply, hhalf, map_sub, map_div₀, map_mul, map_mul, map_div₀, map_one,
    map_ofNat, ← hd, ← hd, he, Derivation.leibniz_div, sq, Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

variable [CharZero k]

theorem absorb (hc : ∀ i : Fin 4, ∀ a, c.D i.castSucc (φ a) = 0)
    {H G : P k} (hh : Diagonal H) (hd : Degree 12 H)
    (hp : IsWeightedHomogeneous parity H 0)
    (gh : Diagonal G) (gd : Degree 12 G) (gp : IsWeightedHomogeneous parity G 1)
    {Y : K} (hy : Y ≠ 0) (he : value φ x H = Y^2) :
    Diverges c.D (value φ x G / Y^3) := by
  let B := FractionRing (Poly k)
  let y := fun i : Fin 4 => x i.castSucc
  have hxy (i j : Fin 4) : c.D i.castSucc (y j) = if j=i then 1 else 0 := by
    simp [y,c.coord]
  have hi := ResidueCoordinateIndependence.injective_of_coordinate_derivations φ y
    (fun i => c.D i.castSucc) hc hxy
  let ι : B →+* K := IsFractionRing.lift hi
  have hm (p : Poly k) : ι (algebraMap (Poly k) B p) = eval₂Hom φ y p :=
    IsFractionRing.lift_algebraMap hi p
  have hdι (i : Fin 4) (z : B) : c.D i.castSucc (ι z) = ι (dx k B i z) := by
    refine DoubleOctic.LocalCalculus.intertwine (nonZeroDivisors (Poly k)) ι _ _ ?_ z
    intro p
    rw [dx_map,hm,hm,ResidueCalculus.derivation_eval₂_chain _ _ _ (hc i)]
    simp [hxy,DoubleOctic.Directions.partialD]
  have hn : H ≠ 0 := fun h => pow_ne_zero 2 hy (he.symm.trans (by rw [h,map_zero]))
  have h := (exactness B hh hd hp hn gh gd gp).neg
  obtain ⟨w,hw⟩ := h
  rw [neg_neg] at hw
  have hm' (p : P k) : ι (algebraMap (Poly k) B (affine p)) = value φ x p := hm _
  have hY := (hm' H).trans he
  have hv := congrArg ι hw
  rw [map_sum,map_div₀,hY,hm'] at hv
  rw [show Y^3 = Y^2 * Y from pow_succ _ _,← div_div,
    ← hv,Finset.sum_div]
  apply Diverges.sum
  intro i _
  rw [untwist ι _ _ (hdι i) hy hY]
  exact Diverges.single _ _ _

end OffPaired.Weierstrass
