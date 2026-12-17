import Proposal.Laurent
import Proposal.Obstruction

/-!
# The scalar test for a moving relation

A logarithmic numerator in diagonal degree 30 with odd parity gives
a relation at pole two. If its polynomial is nonzero modulo the log
gradient, all the interior symbols in the signed sector vanish.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired

open MvPolynomial Moments

def expOf (a : Lat) : Exp :=
  Finsupp.equivFunOnFinite.symm (fun i => (facet a i).toNat)

theorem exp_diag (a : Lat) (ha : closed a) : weight diff (expOf a) = 0 := by
  rw [diff_iff]
  have h0 : 0 ≤ a 0 := ha 0
  have h1 : 0 ≤ a 1 := ha 1
  have h2 : 0 ≤ a 2 := ha 2
  have h4 : 0 ≤ a 0+a 1-a 2 := ha 4
  change (a 0).toNat + (a 1).toNat = (a 2).toNat + (a 0+a 1-a 2).toNat
  omega

theorem exp_lat {n : Exp} (hn : weight diff n = 0) : expOf (lat n) = n := by
  ext i
  change (facet (lat n) i).toNat = n i
  rw [facet_lat (diff_iff.mp hn),Int.toNat_natCast]

theorem exp_shift (a : Lat) (ha : closed a) (j : Col) :
    expOf (a + col j) = expOf a + j.val := by
  ext i
  change (facet (a + col j) i).toNat = (facet a i).toNat + j.val i
  rw [facet_add,col,label_facet]
  have := ha i
  omega

theorem closed_lat {n : Exp} (h : weight diff n = 0) : closed (lat n) := by
  intro i
  rw [facet_lat (diff_iff.mp h)]
  exact Nat.cast_nonneg _

theorem valid_lat {n : Exp} (hd : weight deg n % 12 = 6)
    (hp : Finsupp.weight parity n = 1) : valid (lat n) := by
  rw [deg_exp] at hd
  rw [parity_exp] at hp
  have h : (n 1 + n 2) % 2 = 1 := by
    rw [← ZMod.val_natCast,hp]
    rfl
  refine ⟨hd,?_⟩
  change ((n 1 : ℤ) + n 2) % 2 = 1
  omega

namespace ConeTest

open Obstruction
variable {K : Type*} [Field K]

theorem fifth {t : Col → K} {l : P K →ₗ[K] K} (hl : ∀ i p, l (T (family t) i p) = 0)
    {p : P K} (hp : Diagonal p) (i : Fin 5) :
    l (logD K i p + logD K i (family t) * p) = 0 := by
  cases i using Fin.lastCases with
  | cast i => exact hl i p
  | last =>
    have h : logD K (Fin.last 4) p + logD K (Fin.last 4) (family t) * p =
        T (family t) 0 p + T (family t) 1 p - T (family t) 2 p := by
      rw [show Fin.last 4 = 4 by rfl,diag_relation hp,diag_relation (assemble_diag t)]
      simp only [T_apply,D,show Fin.castSucc (0 : Fin 4) = 0 by rfl,
        show Fin.castSucc (1 : Fin 4) = 1 by rfl,show Fin.castSucc (2 : Fin 4) = 2 by rfl]
      unfold family
      ring
    rw [h,map_sub,map_add,hl,hl,hl,zero_add,sub_zero]

def scalar (l : P K →ₗ[K] K) (a : Lat) := l (monomial (expOf a) 1)

theorem equations {t : Col → K} {l : P K →ₗ[K] K}
    (hl : ∀ i p, l (T (family t) i p) = 0) (a : Lat) (ha : closed a) (i : Fin 5) :
    Laurent.R t i (scalar l) a = 0 := by
  have h := fifth hl (isWeightedHomogeneous_monomial _ _ 1 (exp_diag _ ha)) i
  rw [map_add,logD_mono,family,assemble_apply,map_sum,Finset.sum_mul,map_sum] at h
  refine Eq.trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)) h
  · unfold scalar
    rw [← smul_eq_mul,← map_smul, smul_monomial, smul_eq_mul]
    have he : (expOf a i : K) = (facet a i : K) := by
      change ((facet a i).toNat : K) = _
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (ha i)]
    rw [he]
  · intro j _
    rw [scalar,exp_shift _ ha,col,label_facet,logD_mono,monomial_mul_monomial,
      add_comm j.val,← smul_eq_mul,← map_smul,smul_monomial,smul_eq_mul,Int.cast_natCast]

theorem evaluation (l : P K →ₗ[K] K) {G : P K} (hg : Diagonal G) :
    ∑ n ∈ G.support, G.coeff n * scalar l (lat n) = l G := by
  calc
    _ = ∑ n ∈ G.support, l (monomial n (G.coeff n)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [scalar,exp_lat (hg (mem_support_iff.mp hn)),← smul_eq_mul,← map_smul,
        smul_monomial,smul_eq_mul,mul_one]
    _ = l G := by rw [← map_sum,← G.as_sum]

end ConeTest

/-- Shape and nonvanishing required of the first logarithmic relation. -/
structure Seed {K : Type*} [Field K] (t : Col → K) (G : P K) : Prop where
  diag : Diagonal G
  deg30 : Degree 30 G
  odd : IsWeightedHomogeneous parity G 1
  survives : G ∉ gradient (family t)

variable {K V : Type*} [Field K] [CharZero K] [Algebra (MvPolynomial Col ℚ) K]
    [IsFractionRing (MvPolynomial Col ℚ) K] [AddCommGroup V] [Module K V]

theorem Seed.force {t : Parameters Col K} {G : P K} (hg : Seed t.t G)
    (M : System columns t V) (ht : ∀ i, t.t i = algebraMap (MvPolynomial Col ℚ) K (X i))
    (he : Balanced t.t M.m)
    (hz : ∑ n ∈ G.support, G.coeff n • M.m (lat n) = 0)
    (a : Lat) (ha : valid a) (hi : interior a) : M.m a = 0 := by
  have hv : Vary t.t := by
    intro j
    refine ⟨t.D j,fun i => ?_⟩
    rw [t.on_t]; by_cases h : j = i <;> simp [h]
  obtain ⟨l,hl,h0⟩ := Obstruction.functional hv hg.deg30 hg.diag hg.survives
  refine Laurent.force M ht he (ConeTest.scalar l) (ConeTest.equations h0)
    G.support lat G.coeff ?_ ?_ hz ?_ a ha hi
  · intro n hn
    have h := mem_support_iff.mp hn
    exact valid_lat (by rw [show weight deg n = 30 from hg.deg30 h]; decide) (hg.odd h)
  · exact fun _ h => closed_lat (hg.diag (mem_support_iff.mp h))
  · rw [ConeTest.evaluation l hg.diag,hl]
    exact one_ne_zero

end OffPaired
