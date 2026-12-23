import HodgeComputer.Constructions.CechDeRham.Core
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Divergence in the algebraic de Rham complex

The coordinate volume and the signed basis with one factor omitted are
actual exterior powers of Kähler differentials. This generalizes the wedge
basis argument of the cycle-q2 contribution, AffineChartResiduePrimitive.lean,
to arbitrary positive dimension. We use the exterior derivative from the
shared Čech–de Rham library throughout.
-/

noncomputable section
namespace EllipticPoints.Forms
open HodgeComputer.CechDeRham

variable (k : Type) [CommRing k] {A : Type} [CommRing A] [Algebra k A] {n : ℕ}

/-- Wedge of the differentials of an ordered list of functions. -/
def volume (x : Fin n → A) : deRhamModule k A n :=
  exteriorPower.ιMulti A n (KaehlerDifferential.D k A ∘ x)

theorem diff_volume (x : Fin n → A) : deRhamDiff k A n (volume k x) = 0 := by
  apply Subtype.ext
  rw [deRhamDiff_coe]
  change deRhamTotalDiff k A (ExteriorAlgebra.ιMulti A n (KaehlerDifferential.D k A ∘ x)) = 0
  induction n with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, ← map_one (algebraMap A (DeRhamAlg k A)),
      deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, deRhamTotalDiff_mul, Function.comp_apply,
      deRhamTotalDiff_ι_D, zero_mul, zero_add]
    exact (congrArg (_ * ·) (ih (Matrix.vecTail x))).trans (mul_zero _)

theorem diff_smul_volume (x : Fin n → A) (a : A) :
    deRhamDiff k A n (a • volume k x) = volume k (Matrix.vecCons a x) := by
  apply Subtype.ext
  rw [deRhamDiff_coe, Submodule.coe_smul_of_tower, Algebra.smul_def, deRhamTotalDiff_mul,
    deRhamTotalDiff_algebraMap, ← deRhamDiff_coe, diff_volume, Submodule.coe_zero, mul_zero, add_zero]
  change _ = ExteriorAlgebra.ιMulti A (n+1) (KaehlerDifferential.D k A ∘ Matrix.vecCons a x)
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  rfl

/-- Exact coordinates for the module of one-forms. -/
structure Chart (A : Type) [CommRing A] [Algebra k A] (m : ℕ) where
  x : Fin m → A
  d : Fin m → Derivation k A A
  action : ∀ i j, d i (x j) = if j = i then 1 else 0
  expansion : ∀ a : A, KaehlerDifferential.D k A a =
    ∑ i, d i a • KaehlerDifferential.D k A (x i)

namespace Chart
variable {k} (U : Chart k A n)

def coeff : Ω[A⁄k] →ₗ[A] (Fin n → A) :=
  LinearMap.pi fun i => (U.d i).liftKaehlerDifferential

theorem coeff_D (a : A) (i : Fin n) :
    U.coeff (KaehlerDifferential.D k A a) i = U.d i a :=
  Derivation.liftKaehlerDifferential_comp_D _ a

def basis : Module.Basis (Fin n) A Ω[A⁄k] := by
  let E := Fintype.linearCombination A (KaehlerDifferential.D k A ∘ U.x)
  have hl : E.comp U.coeff = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change ∑ i, U.coeff (KaehlerDifferential.D k A a) i •
      KaehlerDifferential.D k A (U.x i) = KaehlerDifferential.D k A a
    simp only [coeff_D, ← U.expansion]
  have hr : U.coeff.comp E = LinearMap.id := by
    ext v i
    simp [E, Fintype.linearCombination_apply, Pi.single_apply, coeff_D,
      U.action, eq_comm]
  exact Module.Basis.ofEquivFun (LinearEquiv.ofLinearMap U.coeff E hr hl)

theorem basis_apply (j : Fin n) : U.basis j = KaehlerDifferential.D k A (U.x j) := by
  rw [basis, Module.Basis.coe_ofEquivFun]
  change Fintype.linearCombination A (KaehlerDifferential.D k A ∘ U.x)
    (Pi.single j 1) = _
  simp

theorem volume_ne [Nontrivial A] : volume k U.x ≠ 0 := by
  let s : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp⟩
  have hv : U.basis.exteriorPower n s = volume k U.x := by
    rw [exteriorPower.basis_apply]
    unfold exteriorPower.ιMulti_family volume
    congr 1
    funext j
    rw [Function.comp_apply, basis_apply, Function.comp_apply]
    have ho : (fun i : Fin n => i) = (Finset.univ : Finset (Fin n)).orderEmbOfFin (by simp) :=
      Finset.orderEmbOfFin_unique _ (fun _ => Finset.mem_univ _) strictMono_id
    exact congrArg (fun i => KaehlerDifferential.D k A (U.x i)) (congrFun ho j).symm
  rw [← hv]
  exact Module.Basis.ne_zero _ s

variable (V : Chart k A (n+1))

private def omitIndex (i : Fin (n+1)) : Set.powersetCard (Fin (n+1)) n :=
  ⟨{i}ᶜ, by simp [Finset.card_compl]⟩

private theorem bijective_omit : Function.Bijective (omitIndex (n := n)) := by
  constructor
  · intro i j hij
    have he := congrArg (fun s : Set.powersetCard (Fin (n+1)) n =>
      (s : Finset (Fin (n+1)))ᶜ) hij
    simpa only [omitIndex, compl_compl, Finset.singleton_inj] using he
  · intro s
    have hc : ((s : Finset (Fin (n+1)))ᶜ).card = 1 := by
      simp [Finset.card_compl]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    refine ⟨i, Subtype.ext ?_⟩
    change {i}ᶜ = (s : Finset (Fin (n+1)))
    rw [← hi, compl_compl]

def faces : Module.Basis (Fin (n+1)) A (deRhamModule k A n) :=
  (V.basis.exteriorPower n).reindex (Equiv.ofBijective omitIndex bijective_omit).symm

theorem faces_apply (i : Fin (n+1)) :
    V.faces i = volume k (i.removeNth V.x) := by
  rw [faces, Module.Basis.reindex_apply, Equiv.symm_symm]
  change V.basis.exteriorPower n (omitIndex i) = _
  rw [exteriorPower.basis_apply]
  unfold exteriorPower.ιMulti_family volume
  congr 1
  funext j
  simp only [Function.comp_apply, basis_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply, omitIndex,
    Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb, Fin.removeNth]
  rfl

theorem diff_face (a : A) (i : Fin (n+1)) :
    deRhamDiff k A n (a • V.faces i) = ((-1 : A)^i.val * V.d i a) • volume k V.x := by
  rw [faces_apply, diff_smul_volume]
  let e := KaehlerDifferential.D k A ∘ V.x
  let f := (exteriorPower.ιMulti (M := Ω[A⁄k]) A (n+1)).curryLeft
  let L : Ω[A⁄k] →ₗ[A] deRhamModule k A (n+1) :=
    { toFun := fun a => f a (i.removeNth e)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have h (j : Fin (n+1)) : L (e j) =
      (if j = i then (-1 : A) ^ i.val else 0) • volume k V.x := by
    change exteriorPower.ιMulti (M := Ω[A⁄k]) A (n+1) (Matrix.vecCons (e j) (i.removeNth e)) = _
    by_cases eq : j = i
    · subst j
      rw [ite_eq_left rfl]
      have hh := (exteriorPower.ιMulti (M := Ω[A⁄k]) A (n+1)).neg_one_pow_smul_map_insertNth i
        (e i) (i.removeNth e)
      rw [Fin.insertNth_self_removeNth] at hh
      simpa only [volume, ← Int.cast_smul_eq_zsmul A, Int.cast_pow,
        Int.cast_neg, Int.cast_one] using hh.symm
    · rw [ite_eq_right eq, zero_smul]
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq eq
      apply (exteriorPower.ιMulti (M := Ω[A⁄k]) A (n+1)).map_eq_zero_of_eq (i := 0) (j := l.succ)
      · simp [Fin.removeNth, hl]
      · exact (Fin.succ_ne_zero l).symm
  have hw : volume k (Matrix.vecCons a (i.removeNth V.x)) =
      L (KaehlerDifferential.D k A a) := by
    change exteriorPower.ιMulti (M := Ω[A⁄k]) A (n+1) _ =
      exteriorPower.ιMulti (M := Ω[A⁄k]) A (n+1) (Matrix.vecCons _ _)
    congr 1
    funext j
    cases j using Fin.cases <;> rfl
  rw [hw, V.expansion, map_sum]
  change ∑ j, L (V.d j a • e j) = _
  simp [h, smul_smul, mul_comm]

/-- Contraction by the vector field with components v. -/
def contract (v : Fin (n+1) → A) : deRhamModule k A n :=
  ∑ i, ((-1 : A)^i.val * v i) • V.faces i

private theorem sign_cancel (i : Fin (n+1)) (a : A) :
    (-1 : A)^i.val * ((-1 : A)^i.val * a) = a := by
  rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

theorem contract_surjective : Function.Surjective V.contract := by
  intro η
  refine ⟨fun i => (-1 : A)^i.val * V.faces.repr η i, ?_⟩
  simp only [contract, sign_cancel]
  exact V.faces.sum_repr η

theorem diff_contract (v : Fin (n+1) → A) :
    deRhamDiff k A n (V.contract v) = (∑ i, V.d i (v i)) • volume k V.x := by
  rw [contract, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsign : V.d i ((-1 : A)^i.val) = 0 := by
    simp [Derivation.leibniz_pow]
  rw [V.diff_face, Derivation.leibniz, hsign, smul_zero, add_zero, smul_eq_mul, sign_cancel]

theorem exact_iff [IsDomain A] (a : A) :
    (∃ η : deRhamModule k A n, deRhamDiff k A n η = a • volume k V.x) ↔
      ∃ v : Fin (n+1) → A, ∑ i, V.d i (v i) = a := by
  constructor
  · rintro ⟨η,h⟩
    obtain ⟨v,rfl⟩ := V.contract_surjective η
    rw [V.diff_contract] at h
    have : Module.Free A (deRhamModule k A (n+1)) :=
      Module.Free.of_basis (V.basis.exteriorPower (n+1))
    exact ⟨v, smul_left_injective A V.volume_ne h⟩
  · rintro ⟨v,rfl⟩
    exact ⟨V.contract v, V.diff_contract _⟩

theorem closed (a : A) :
    deRhamDiff k A (n+1) (a • volume k V.x) = 0 := by
  have : IsEmpty (Set.powersetCard (Fin (n+1)) (n+1+1)) :=
    ⟨fun s => by
      have h := Finset.card_le_univ (s : Finset (Fin (n+1)))
      rw [s.property, Fintype.card_fin] at h
      omega⟩
  exact (V.basis.exteriorPower (n+1+1)).repr.injective (by ext i; exact isEmptyElim i)

end Chart
end EllipticPoints.Forms
