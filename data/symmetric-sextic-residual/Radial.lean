import Proposal.SymmetricPiola
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Lifting a radial vector modulo (F, W). Only the minors involving X₀
are needed. X₀ and X₁ form a regular sequence by direct elimination. -/

noncomputable section
namespace SymmetricSexticResidual.Radial
open MvPolynomial SymmetricPiola

def cut (i : Fin 6) : Poly6 →ₐ[ℂ] Poly6 :=
  bind₁ (fun j => if j = i then 0 else X j)

lemma cut_div (i : Fin 6) (p : Poly6) : X i ∣ p - cut i p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [cut]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul]
    by_cases e : j = i
    · simp [e, cut, dvd_mul_left]
    · rw [show cut i (X j) = X j by simp [cut,e], ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

private lemma wn : QY ≠ 0 := fun h => residueMap_QY_ne (by rw [h,map_zero])

private lemma gcd_aux (p : Poly6)
    (h : (pderiv (2 : Fin 6)) ((pderiv 2) ((pderiv 2) ((pderiv 2)
      ((pderiv 2) ((pderiv 2) p))))) = 720) : IsRelPrime QY p := by
  intro d hd hp
  have he : pderiv 2 d = 0 := by
    obtain ⟨q,hq⟩ := hd
    have hz : d*q ≠ 0 := hq ▸ wn
    have ht : degreeOf 2 QY = 0 := by
      apply Nat.eq_zero_of_le_zero
      unfold QY
      refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
        all_goals apply (degreeOf_mul_le _ _ _).trans; simp [degreeOf_X]
      · apply (degreeOf_mul_le _ _ _).trans; simp [degreeOf_X]
    rw [hq,degreeOf_mul_eq (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)] at ht
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    omega
  have step {u : Poly6} (hu : d ∣ u) : d ∣ pderiv 2 u := by
    obtain ⟨v,rfl⟩ := hu
    simp [Derivation.leibniz,he,smul_eq_mul]
  have hd' := step (step (step (step (step (step hp)))))
  rw [h] at hd'
  exact isUnit_of_dvd_unit hd' (show IsUnit (720 : Poly6) from (isUnit_iff_ne_zero.mpr (by norm_num : (720 : ℂ) ≠ 0)).map C)

lemma gcd_zero : IsRelPrime QY (cut 0 sextic) := by
  apply gcd_aux
  simp [cut,sextic,QX,QY,K5Field.pderiv_ofNat,Derivation.leibniz,smul_eq_mul]
  ring

lemma gcd_one : IsRelPrime QY (cut 1 (cut 0 sextic)) := by
  apply gcd_aux
  simp [cut,sextic,QX,QY,K5Field.pderiv_ofNat,Derivation.leibniz,smul_eq_mul]
  ring

def vanishes (f p : Poly6) := ∃ u v, p = QY*u + f*v

lemma cancel (i : Fin 6) (f p : Poly6) (hw : cut i QY = QY)
    (hg : IsRelPrime QY (cut i f)) (h : vanishes f (X i * p)) :
    vanishes f p := by
  obtain ⟨u,v,e⟩ := h
  have ez := congrArg (cut i) e
  simp only [map_add,map_mul,hw,show cut i (X i) = 0 by simp [cut],zero_mul] at ez
  obtain ⟨b,hb⟩ := hg.dvd_of_dvd_mul_left (z := cut i v)
    ⟨-cut i u, by linear_combination -ez⟩
  have hu : cut i u = -cut i f * b := by
    rw [hb] at ez
    apply mul_left_cancel₀ wn
    linear_combination -ez
  obtain ⟨r,hr⟩ := cut_div i u
  obtain ⟨s,hs⟩ := cut_div i v
  obtain ⟨t,ht⟩ := cut_div i f
  rw [hu] at hr
  rw [hb] at hs
  refine ⟨r+t*b,s,?_⟩
  apply mul_left_cancel₀ (X_ne_zero (R := ℂ) i)
  linear_combination e + QY*hr + f*hs + QY*b*ht

/-- A radial vector on W=0 has a single polynomial multiplier. -/
theorem lift (L : Fin 6 → Poly6)
    (h : ∀ i, vanishes sextic (X 0 * L i - X i * L 0)) :
    ∃ B, ∀ i, vanishes sextic (L i - B * X i) := by
  have w₀ : cut 0 QY = QY := by simp [cut,QY]
  have w₁ : cut 1 QY = QY := by simp [cut,QY]
  obtain ⟨u,v,e⟩ := h 1
  have ez := congrArg (cut 0) e
  simp only [map_sub,map_mul,map_add,w₀,show cut 0 (X 0) = 0 by simp [cut],
    show cut 0 (X 1) = X 1 by simp [cut],zero_mul] at ez
  obtain ⟨p,q,hq⟩ := cancel 1 (cut 0 sextic) (cut 0 (L 0)) w₁ gcd_one
    ⟨-cut 0 u,-cut 0 v,by linear_combination -ez⟩
  obtain ⟨m,hm⟩ := cut_div 0 (L 0)
  obtain ⟨r,hr⟩ := cut_div 0 sextic
  let B := m - r*q
  have hb : L 0 - B * X 0 = QY*p + sextic*q := by
    unfold B
    linear_combination hm + hq - q*hr
  refine ⟨B,fun i => cancel 0 sextic _ w₀ gcd_zero ?_⟩
  obtain ⟨s,t,ht⟩ := h i
  refine ⟨s+X i*p,t+X i*q,?_⟩
  linear_combination ht + X i*hb

/-- The degree-345 part of the relation supplies a degree-343 representative. -/
theorem homogeneous_lift (L : Fin 6 → Poly6)
    (hl : ∀ i, (L i).IsHomogeneous 345)
    (h : ∀ i, vanishes sextic (X 0 * L i - X i * L 0)) :
    ∃ (B : Poly6) (M : Fin 6 → Poly6), B.IsHomogeneous 344 ∧
      (∀ i, (M i).IsHomogeneous 343) ∧
      ∀ i, residueMap (L i - B * X i) = residueMap (QY * M i) := by
  obtain ⟨b,hb⟩ := lift L h
  unfold vanishes at hb
  choose p q he using hb
  refine ⟨homogeneousComponent 344 b, fun i => homogeneousComponent 343 (p i),
    homogeneousComponent_isHomogeneous _ _, fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
  intro i
  have hp := congrArg (homogeneousComponent 345) (he i)
  rw [map_sub,homogeneousComponent_eq_self (hl i),mul_comm b,map_add] at hp
  have eq := ResidueCalculus.component_mul_homogeneous (isHomogeneous_X ℂ i) 344 b
  have er := ResidueCalculus.component_mul_homogeneous QY_isHomogeneous 343 (p i)
  have ef := ResidueCalculus.component_mul_homogeneous sextic_isHomogeneous 339 (q i)
  norm_num at eq er ef
  rw [eq,er,ef,mul_comm (X i)] at hp
  rw [hp,map_add,map_mul residueMap sextic,
    (residueMap_eq_zero_iff sextic).mpr (dvd_refl _),zero_mul,add_zero]

end SymmetricSexticResidual.Radial
