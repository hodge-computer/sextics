import HodgeComputer.Constructions.Cartier.PowerStable
import HodgeComputer.Constructions.Cartier.PowerTaylor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coordinates with identity differential at a point modulo seven

Invert the Jacobian in the smaller of the two local rings. The dual
derivations commute and their Taylor series are integral in both rings.
-/

namespace Power.Place

open DoubleOctic.Differential Power.Hasse MvPolynomial Matrix
noncomputable section

variable (σ L : Type*) [Field L] [Algebra (MvPolynomial σ ℚ) L]

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev localAt := ringAt (fromInt σ L) (point σ)

abbrev gauss := ringAt (fromInt σ L) (reduce σ)

variable [IsFractionRing (MvPolynomial σ ℚ) L]

def π : localAt σ L →+* ZMod 7 := residue (point σ) (fromInt_injective σ L)

variable {σ L}

omit [IsFractionRing (MvPolynomial σ ℚ) L] in
theorem inclusion : localAt σ L ≤ gauss σ L :=
  larger (f := fromInt σ L) (v := reduce σ) (eval (fun _ => (0 : ZMod 7)))

theorem π_div (x : localAt σ L) (z : L) (hz : z ∈ gauss σ L) (hx : x.val = 7 * z) :
    π σ L x = 0 :=
  vanish (v := reduce σ) (fromInt_injective σ L) (eval (fun _ => (0 : ZMod 7))) x z hz hx

variable (L)

def raw (i : σ) : localAt σ L := ⟨variableAt L i, var_mem (point σ) i⟩

omit [IsFractionRing (MvPolynomial σ ℚ) L] in
@[simp] theorem raw_val (i : σ) : (raw L i).val = variableAt L i := rfl

@[simp] theorem raw_zero (i : σ) : π σ L (raw L i) = 0 := by
  have hi : raw L i = into (fromInt σ L) (point σ) (X i) := Subtype.ext (fromInt_X i).symm
  rw [hi, π, residue_into]
  simp [point, reduce]

variable {L}

def onRing {A : Subring L} (d : Derivation ℤ L L) (hd : ∀ x ∈ A, d x ∈ A) :
    Derivation ℤ A A where
  toFun x := ⟨d x,hd _ x.property⟩
  map_add' _ _ := Subtype.ext (map_add d _ _)
  map_smul' _ _ := by
    apply Subtype.ext
    simp
  map_one_eq_zero' := Subtype.ext d.map_one_eq_zero
  leibniz' _ _ := Subtype.ext (d.leibniz _ _)

@[simp] theorem onRing_val {A : Subring L} {d : Derivation ℤ L L}
    {hd : ∀ x ∈ A, d x ∈ A} (x : A) : (onRing d hd x).val = d x.val := rfl

variable [CharZero L] [DecidableEq σ] (L)

def basic (i : σ) : Derivation ℤ L L := along (Pi.single i 1)

@[simp] theorem basic_var (i j : σ) :
    basic L i (variableAt L j) = if j = i then 1 else 0 := by
  rw [basic, along_X, Pi.single_apply]

def pd (i : σ) : Derivation ℤ (localAt σ L) (localAt σ L) :=
  onRing (basic L i) (stable_first _ _ fun j => by
    rw [basic_var]
    split
    · exact (localAt σ L).one_mem
    · exact (localAt σ L).zero_mem)

@[simp] theorem pd_raw (i j : σ) :
    pd L i (raw L j) = if j = i then 1 else 0 := by
  apply Subtype.ext
  simp only [pd, onRing_val, raw_val, basic_var]
  split <;> rfl

variable {L} [Fintype σ]

theorem linear (δ : Derivation ℤ L L) (x : L) :
    δ x = ∑ i : σ, δ (variableAt L i) * basic L i x := by
  let D (i : σ) := δ (variableAt L i) • basic L i
  have he (s : Finset σ) (z : L) :
      (∑ i ∈ s, D i) z = ∑ i ∈ s, δ (variableAt L i) * basic L i z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, _root_.add_apply, ih]
      rfl
  have hz (j : σ) : (δ - ∑ i, D i) (variableAt L j) = 0 := by
    rw [_root_.sub_apply, he]
    simp
  have h := unique _ hz x
  rwa [_root_.sub_apply, he, sub_eq_zero] at h

variable (y : σ → localAt σ L)

def tangent : Matrix σ σ (localAt σ L) := Matrix.of fun i j => pd L i (y j)

def Chart : Prop := ∀ i j, π σ L (pd L i (y j)) = if j = i then 1 else 0

variable {y}

theorem Chart.map_tangent (hy : Chart y) : (π σ L).mapMatrix (tangent y) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change π σ L (pd L i (y j)) = _
  rw [hy i j]
  split_ifs with h₁ h₂ h₃ <;> first | rfl | exact (h₂ h₁.symm).elim | exact (h₁ h₃.symm).elim

theorem Chart.unit (hy : Chart y) : IsUnit (tangent y).det := by
  apply unit_of_residue (fromInt_injective σ L)
  change π σ L _ ≠ 0
  rw [RingHom.map_det, hy.map_tangent, Matrix.det_one]
  exact one_ne_zero

theorem Chart.map_inverse (hy : Chart y) : (π σ L).mapMatrix (tangent y)⁻¹ = 1 := by
  have he := congrArg (π σ L).mapMatrix (Matrix.mul_nonsing_inv _ hy.unit)
  rwa [map_mul, hy.map_tangent, one_mul, map_one] at he

theorem Chart.invert (hy : Chart y) (δ : Derivation ℤ L L) (j : σ) :
    δ (variableAt L j) = ∑ i, δ (y i).val * ((tangent y)⁻¹ i j).val := by
  let ι := (localAt σ L).subtype.mapMatrix (m := σ)
  let a (i : σ) := δ (variableAt L i)
  have he : a ᵥ* ι (tangent y) = fun i => δ (y i).val := by
    funext i
    exact (linear (σ := σ) δ _).symm
  have hm : ι (tangent y) * ι (tangent y)⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hy.unit, map_one]
  have hf := congrArg (fun z => z ᵥ* ι (tangent y)⁻¹) he
  rw [vecMul_vecMul, hm, vecMul_one] at hf
  exact congrFun hf j

def dual (y : σ → localAt σ L) (i : σ) : Derivation ℤ L L :=
  along (fun j => ((tangent y)⁻¹ i j).val)

@[simp] theorem dual_var (i j : σ) :
    dual y i (variableAt L j) = ((tangent y)⁻¹ i j).val :=
  along_X _ _

theorem Chart.dual_apply (hy : Chart y) (i j : σ) :
    dual y i (y j).val = if j = i then 1 else 0 := by
  rw [linear (σ := σ) (dual y i)]
  simp only [dual_var]
  have hm := congrArg (fun M : Matrix σ σ (localAt σ L) =>
    (localAt σ L).subtype (M i j)) (Matrix.nonsing_inv_mul _ hy.unit)
  rw [Matrix.mul_apply, map_sum, Matrix.one_apply] at hm
  simp only [map_mul, apply_ite (localAt σ L).subtype, map_one, map_zero] at hm
  refine hm.trans ?_
  split_ifs with h₁ h₂ h₃ <;> first | rfl | exact (h₂ h₁.symm).elim | exact (h₁ h₃.symm).elim

theorem Chart.commute (hy : Chart y) (i j : σ) :
    Function.Commute (dual y i) (dual y j) := by
  intro x
  have hz (k : σ) : ⁅dual y i, dual y j⁆ (variableAt L k) = 0 := by
    rw [hy.invert]
    apply Finset.sum_eq_zero
    intro a _
    rw [Derivation.commutator_apply, hy.dual_apply, hy.dual_apply]
    split_ifs <;> simp
  exact sub_eq_zero.mp (unique _ hz x)

theorem Chart.stability {S : Type*} [CommRing S] [IsDomain S]
    (hy : Chart y) (v : MvPolynomial σ ℤ →+* S)
    (h : localAt σ L ≤ ringAt (fromInt σ L) v) (i : σ) :
    Stable (dual y i) (ringAt (fromInt σ L) v) := by
  refine stable v (fun j => (y j).val) (fun j => h (y j).property) ?_ _ ?_
  · intro δ hδ j
    rw [hy.invert]
    exact Subring.sum_mem _ fun k _ =>
      Subring.mul_mem _ (hδ k) (h ((tangent y)⁻¹ k j).property)
  · intro j
    rw [hy.dual_apply]
    split <;> simp

theorem Chart.small (hy : Chart y) (i : σ) :
    Stable (dual y i) (localAt σ L) := hy.stability (point σ) le_rfl i

theorem Chart.big (hy : Chart y) (i : σ) :
    Stable (dual y i) (gauss σ L) := hy.stability (reduce σ) inclusion i

end
end Power.Place
