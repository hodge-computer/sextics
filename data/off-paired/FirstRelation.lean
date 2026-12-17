import Proposal.Origin
import Proposal.Motion
import Proposal.RationalSystem
import HodgeComputer.Constructions.DoubleOctic.Seed

/-!
# A first rational relation for the universal even cubic

The trace at infinity separates the logarithmic determinant over
the coefficient field. On the affine chart, dividing by the four
coordinates leaves the ordinary Jacobian. The quadratic deformation
then gives a rational twisted divergence.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Moving

open MvPolynomial DoubleOctic.Directions DoubleOctic.Projection DoubleOctic.CliffordMatrix
  DoubleOctic.SeedRelation DoubleOctic.Twist DoubleOctic.Differential
open DoubleOctic.Euler (Poly Fields)
open DoubleOctic.Homotopy (jac divide_tangent)
open RationalSystem (volume volume_ne)

variable {K L : Type} [Field K] [Field L]

def fields (K : Type) [Field K] : Fields K (Fin 5) where
  act i := logD K i.castSucc
  constants i c := by rw [logD_apply,pderiv_C,mul_zero]

theorem compatible [Algebra K L] : (fields K).Compatible (fields L) := by
  intro i j
  change logD L i.castSucc (X j) = MvPolynomial.map _ (logD K i.castSucc (X j))
  rw [Origin.log_map,map_X]

def ordinary (x : Axis → L) (d : Derivation ℤ L L) :=
  (jac (five d) (affine ∘ forms x)).det

theorem affine_witness (x : Axis → L) (d : Derivation ℤ L L) :
    affine (witness x d) = volume L * ordinary x d := by
  let v : Fin 5 → Poly L := Fin.lastCases 1 (fun i => X i)
  have h : ∏ i, v i = volume L := by
    rw [Fin.prod_univ_castSucc]
    simp only [v,Fin.lastCases_castSucc,Fin.lastCases_last,mul_one,volume]
  change affine.toRingHom (jac (directions d) (forms x)).det = _
  rw [RingHom.map_det,← h,ordinary,← Matrix.det_mul_row]
  congr 1
  ext i j : 1
  change affine (directions d j (forms x i)) = v j * five d j (affine (forms x i))
  cases j using Fin.lastCases with
  | last => rw [directions_last,five_last,affine_vertical,show v (Fin.last 4) = 1
      from Fin.lastCases_last,one_mul]
  | cast j =>
    rw [directions_spatial,five_spatial,affine_log,
      show v j.castSucc = X j from Fin.lastCases_castSucc j]

variable [Algebra K L]

theorem project_affine (m : L →ₗ[K] K) (p : P L) :
    affine (project m p) = project m (affine p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial n c => rw [project_monomial,affine_mono,affine_mono,project_monomial]
  | add p q hp hq => simp only [map_add,hp,hq]

theorem project_witness (x : Axis → L) (d : Derivation ℤ L L) (m : L →ₗ[K] K) :
    affine (project m (witness x d)) = volume K * project m (ordinary x d) := by
  have hv : MvPolynomial.map (algebraMap K L) (volume K) = volume L := by
    simp only [volume,map_prod,map_X]
  rw [project_affine,affine_witness,← hv,project_mul]

theorem quad_base {x : Axis → L} {t : Col → K} (ht : algebraMap K L ∘ t = base x) :
    quad (forms x) = MvPolynomial.map (algebraMap K L) (family t) := by
  rw [← quad_eq,family,family,assemble_map,ht]

theorem affine_quad {x : Axis → L} {t : Col → K} (ht : algebraMap K L ∘ t = base x) :
    quad (affine ∘ forms x) = MvPolynomial.map (algebraMap K L) (affine (family t)) := by
  rw [← affine_map,← quad_base ht]
  simp only [quad,Function.comp_apply,map_add,map_neg,map_mul]

theorem projected [CharZero K] [Algebra.EssFiniteType K L] (hL : Algebra.trdeg K L ≤ 1)
    {x : Axis → L} {t : Col → K} (ht : algebraMap K L ∘ t = base x)
    (d : Derivation K L L) (hs : Seed (base x) (witness x (d.restrictScalars ℤ))) :
    ∃ m : L →ₗ[K] K, (∀ a, m (d a) = 0) ∧
      Seed t (project m (witness x (d.restrictScalars ℤ))) := by
  have hn : witness x (d.restrictScalars ℤ) ∉
      Ideal.map (MvPolynomial.map (algebraMap K L)) (Origin.cut (family t)) := by
    rw [Origin.cut_map,← quad_base ht,← quad_eq]
    exact Origin.survives hs
  obtain ⟨m,hm,hg⟩ := DoubleOctic.Separation.separate_fields compatible hL d (family t)
    (Origin.cut (family t)) (Origin.radical _) (fun i =>
      (show gradient (family t) ≤ Origin.cut (family t) from le_sup_left) (grad_mem _ i))
    (forms x) (quad_base ht) hn
  exact ⟨m,hm,project_preserves m hs.diag,project_preserves m hs.deg30,project_preserves m hs.odd,
    fun h => hg ((show gradient (family t) ≤ Origin.cut (family t) from le_sup_left) h)⟩

variable (F : Type*) [Field F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

theorem first [CharZero K] [CharZero L] [Algebra.EssFiniteType K L] (hL : Algebra.trdeg K L ≤ 1)
    {x : Axis → L} {t : Col → K} (ht : algebraMap K L ∘ t = base x)
    (d : Derivation K L L) (hs : Seed (base x) (witness x (d.restrictScalars ℤ))) :
    ∃ G : P K, Seed t G ∧ Exact K (den K F t) (algebraMap (Poly K) F (affine G) /
      algebraMap (Poly K) F (volume K) / den K F t ^ 2) := by
  obtain ⟨m,hm,hg⟩ := projected hL ht d hs
  have hn : affine (forms x 3) ≠ 0 := by
    intro h
    have h' := affine_h x
    rw [h,map_zero] at h'
    exact zero_ne_one h'
  have hb := DoubleOctic.Bezout.bezout hL hn (affine_coprime x)
  obtain ⟨T,hT,hf⟩ := DoubleOctic.SeedRelation.current (F := F) d m hm _ _ (affine_quad ht) hb
  refine ⟨_,hg,exact_iff.mpr ⟨_,(divide_tangent (dx K F) _ T hf 2).trans ?_⟩⟩
  have hv := (map_ne_zero_iff _ (IsFractionRing.injective (Poly K) F)).mpr (volume_ne K)
  rw [hT,project_witness,map_mul,mul_div_cancel_left₀ _ hv]
  rfl

theorem relative_trdeg [CharZero K] [CharZero L] [Algebra (MvPolynomial Col ℚ) K]
    [IsFractionRing (MvPolynomial Col ℚ) K] [Algebra (MvPolynomial Axis ℚ) L]
    [IsFractionRing (MvPolynomial Axis ℚ) L] : Algebra.trdeg K L ≤ 1 := by
  have h := trdeg_add_eq ℚ K (A := L)
  rw [DoubleOctic.Seed.dimension Col,DoubleOctic.Seed.dimension Axis,card_col,card_axis] at h
  by_contra! hn
  have he : (140 : Cardinal) + 2 ≤ 141 := by
    norm_num at h
    exact (add_le_add le_rfl (Cardinal.two_le_iff_one_lt.mpr hn)).trans_eq h
  have h' : ¬ (140 : Cardinal) + 2 ≤ 141 := by
    exact_mod_cast (by decide : ¬ (140 : ℕ) + 2 ≤ 141)
  exact h' he

variable [CharZero K] [Algebra (MvPolynomial Col ℚ) K] [IsFractionRing (MvPolynomial Col ℚ) K]

/-- Produce the seed over the actual rational function field of coefficients. -/
theorem first_relation :
    ∃ G : P K, Seed (variableAt K) G ∧
      Exact K (den K F (variableAt K)) (algebraMap (Poly K) F (affine G) /
        algebraMap (Poly K) F (volume K) / den K F (variableAt K) ^ 2) := by
  let M := FractionRing (MvPolynomial Axis ℚ)
  obtain ⟨d,hd,hs⟩ := exists_motion M
  have hi := algebraicIndependent_iff_injective_aeval.mp (independent_base (L := M))
  let i : K →ₐ[ℚ] M := IsFractionRing.liftAlgHom hi
  let : Algebra K M := i.toRingHom.toAlgebra
  have he (p : MvPolynomial Col ℚ) :
      algebraMap K M (algebraMap (MvPolynomial Col ℚ) K p) = aeval (base (variableAt M)) p :=
    IsFractionRing.lift_algebraMap hi p
  have : Algebra.EssFiniteType ℚ M := DoubleOctic.Seed.finite_type Axis
  have : Algebra.EssFiniteType K M := Algebra.EssFiniteType.of_comp ℚ K M
  have ht : algebraMap K M ∘ variableAt K = base (variableAt M) :=
    funext fun j => (he (X j)).trans (aeval_X _ _)
  have hf := DoubleOctic.Seed.fixed d hd he
  exact first F relative_trdeg ht (DoubleOctic.Seed.relative d hf) hs

/-- Universal exactness in the odd sector, with no presentation hypothesis. -/
theorem universal [CharZero F] [Algebra K F] [IsScalarTower K (Poly K) F] {n : Exp}
    (h : weight diff n = 0) (hd : weight deg n = 12) (hp : Finsupp.weight parity n = 1) :
    Exact K (den K F (variableAt K))
      (-(algebraMap (Poly K) F (affine (monomial n 1)) / den K F (variableAt K))) := by
  obtain ⟨G,hg,hr⟩ := first_relation (K := K) F
  exact RationalSystem.generic F hg hr h hd hp

end OffPaired.Moving
