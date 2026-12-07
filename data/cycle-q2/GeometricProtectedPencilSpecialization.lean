import Proposal.GeometricProtectedPencilVertex

/-! Polynomial relations of the protected function-field point specialize to all points
of the weighted pencil chart with nonzero w. A specialized denominator is inverted only
when its value at the chosen point is nonzero. -/
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace CycleQ2ProtectedPencilSpecialization
section Place
variable {R K L : Type} [CommRing R] [Field K] [Field L] (i : R →+* K) (j : R →+* L)

/-- The same fraction represents the two values at the generic and specialized points. -/
private def regular (x : K) (y : L) : Prop :=
  ∃ a b : R, j b ≠ 0 ∧ x * i b = i a ∧ y * j b = j a

private theorem of_ring (a : R) : regular i j (i a) (j a) :=
  ⟨a,1,by simp,by simp,by simp⟩

private theorem add {x y x' y'} (h : regular i j x y) (h' : regular i j x' y') :
    regular i j (x+x') (y+y') := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  obtain ⟨a',b',hb',hx',hy'⟩ := h'
  refine ⟨a*b'+a'*b,b*b',by simpa using mul_ne_zero hb hb',?_,?_⟩
  · simp only [map_add,map_mul]; linear_combination i b' * hx + i b * hx'
  · simp only [map_add,map_mul]; linear_combination j b' * hy + j b * hy'

private theorem mul {x y x' y'} (h : regular i j x y) (h' : regular i j x' y') :
    regular i j (x*x') (y*y') := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  obtain ⟨a',b',hb',hx',hy'⟩ := h'
  refine ⟨a*a',b*b',by simpa using mul_ne_zero hb hb',?_,?_⟩
  · simpa only [map_mul,mul_mul_mul_comm] using congrArg₂ (· * ·) hx hx'
  · simpa only [map_mul,mul_mul_mul_comm] using congrArg₂ (· * ·) hy hy'

private theorem zero_of_left (hi : Function.Injective i) {x y} (h : regular i j x y)
    (hx : x = 0) : y = 0 := by
  obtain ⟨a,b,hb,ha,hy⟩ := h
  have ea : a = 0 := hi (by rw [← ha,hx,zero_mul,map_zero])
  rw [ea,map_zero] at hy
  exact (mul_eq_zero.mp hy).resolve_right hb

private theorem inv (hi : Function.Injective i) {x y} (h : regular i j x y) (hy : y ≠ 0) :
    regular i j x⁻¹ y⁻¹ := by
  have hx : x ≠ 0 := fun hz => hy (zero_of_left i j hi h hz)
  obtain ⟨a,b,hb,ha,he⟩ := h
  refine ⟨b,a,he ▸ mul_ne_zero hy hb,?_,?_⟩
  · rw [← ha,inv_mul_cancel_left₀ hx]
  · rw [← he,inv_mul_cancel_left₀ hy]

end Place

open HodgeComputer MvPolynomial CycleQ2ProtectedWeightedResidue
open CycleQ2AffineHypersurface CycleQ2AffineClearing
open CycleQ2AffineWeightedTransfer (z u v)
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedPencilSmooth (parameter)
open CycleQ2ProtectedPencilVertex (value homogeneousCoords)
abbrev K := AffineFunctionField
private abbrev i : AffineCoordinateRing →+* K := algebraMap _ _
private theorem inj : Function.Injective i := IsFractionRing.injective _ _

section Specialization
variable {L : Type} [Field L] [Algebra ℂ L] (j : F →ₐ[ℂ] L)
    (a y b s : L)
private def homogeneousPoint : Fin 5 → L := ![1,a,y,b,s^2]
private abbrev spatialValue : MvPolynomial (Fin 5) F →+* L :=
  eval₂Hom j.toRingHom (homogeneousPoint a y b s)
private abbrev upstairs : AmbientPoly 4 →ₐ[ℂ] L := aeval ![a,s,y,b,j parameter * s]

private theorem upstairs_equation :
    upstairs j a y b s affineF =
      spatialValue j a y b s (CycleQ2ProtectedPencilQuotient.equation parameter) := by
  conv_lhs => arg 2; rw [CycleQ2AffineGeometry.affineF_formula]
  simp [upstairs,spatialValue,homogeneousPoint,CycleQ2ProtectedPencilQuotient.equation, AlgHom.commutes]
  ring

variable (h : spatialValue j a y b s (CycleQ2ProtectedPencilQuotient.equation parameter) = 0)
include h

private def specialize : AffineCoordinateRing →ₐ[ℂ] L :=
  Ideal.Quotient.liftₐ _ (upstairs j a y b s) (fun _ hz =>
    ((Ideal.span_singleton_le_iff_mem _).mpr
      (show _ ∈ RingHom.ker (upstairs j a y b s).toRingHom from
        (upstairs_equation j a y b s).trans h)) hz)

private abbrev reg := regular i (specialize j a y b s h).toRingHom

private theorem reg_coord (k : Fin 5) : reg j a y b s h (z k) (![a,s,y,b,j parameter*s] k) := by
  have H := of_ring i (specialize j a y b s h).toRingHom (affineProjection (X k))
  exact (show (specialize j a y b s h) (affineProjection (X k)) = _ from aeval_X _ k) ▸ H

private theorem reg_c (c : ℂ) : reg j a y b s h (algebraMap ℂ K c) (algebraMap ℂ L c) := by
  have H := of_ring i (specialize j a y b s h).toRingHom (algebraMap ℂ AffineCoordinateRing c)
  unfold reg
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply ℂ AffineCoordinateRing K] using H

private theorem reg_parameter (hs : s ≠ 0) :
    reg j a y b s h CycleQ2AffineWeightedTransfer.parameter (j parameter) := by
  have hv := reg_coord j a y b s h 4
  have hu := reg_coord j a y b s h 1
  change reg j a y b s h v (j parameter*s) at hv
  change reg j a y b s h u s at hu
  have H := mul _ _ hv (inv _ _ inj hu hs)
  simpa only [CycleQ2AffineWeightedTransfer.parameter,div_eq_mul_inv,mul_inv_cancel_right₀ hs] using H

private theorem reg_coeff (hs : s ≠ 0) (r : F) :
    reg j a y b s h (includeE r.val) (j r) := by
  refine IntermediateField.adjoin_induction (F := ℂ) (s := {t 4})
    (motive := fun x hx => reg j a y b s h (includeE x) (j ⟨x,hx⟩)) ?_ ?_ ?_ ?_ ?_ r.property
  · rintro x hx; obtain rfl := Set.mem_singleton_iff.mp hx; exact reg_parameter j a y b s h hs
  · intro c
    change reg j a y b s h (includeE (algebraMap ℂ E c)) (j (algebraMap ℂ F c))
    rw [AlgHom.commutes,AlgHom.commutes]; exact reg_c j a y b s h c
  · intro x z hx hz ha hb
    change reg j a y b s h (includeE (x+z)) (j ((⟨x,hx⟩ : F)+(⟨z,hz⟩ : F)))
    rw [map_add,map_add]; exact add _ _ ha hb
  · intro x hx ha
    by_cases ex : x = 0
    · subst x; change reg j a y b s h (includeE 0⁻¹) (j ((0 : F)⁻¹)); simpa using reg_c j a y b s h 0
    · have hn : j (⟨x,hx⟩ : F) ≠ 0 := (map_ne_zero j).mpr (fun hz => ex (congrArg Subtype.val hz))
      change reg j a y b s h (includeE x⁻¹) (j ((⟨x,hx⟩ : F)⁻¹))
      rw [map_inv₀,map_inv₀]; exact inv _ _ inj ha hn
  · intro x z hx hz ha hb
    change reg j a y b s h (includeE (x*z)) (j ((⟨x,hx⟩ : F)*(⟨z,hz⟩ : F)))
    rw [map_mul,map_mul]; exact mul _ _ ha hb

/-- A homogeneous-chart polynomial that vanishes at the protected rational point vanishes
at every field point of that chart with X₀=1 and w=s²≠0. -/
theorem zero_at_every_point (hs : s ≠ 0) (q : MvPolynomial (Fin 5) F) (hq : value q = 0) :
    spatialValue j a y b s q = 0 := by
  apply zero_of_left i (specialize j a y b s h).toRingHom inj (x := includeE (value q)) ?_ (by rw [hq,map_zero])
  change reg j a y b s h (includeE (value q)) (spatialValue j a y b s q)
  clear hq
  induction q using MvPolynomial.induction_on with
  | C c => simpa [value,spatialValue] using reg_coeff j a y b s h hs c
  | add u v hu hv => simp only [map_add]; exact add _ _ hu hv
  | mul_X q k hq =>
    simp only [map_mul, value, aeval_X, eval₂Hom_X']
    apply mul _ _ hq
    fin_cases k
    · simpa [homogeneousCoords,homogeneousPoint] using (of_ring i (specialize j a y b s h).toRingHom 1)
    · exact reg_coord j a y b s h 0
    · exact reg_coord j a y b s h 2
    · exact reg_coord j a y b s h 3
    · have H := reg_coord j a y b s h 1
      change reg j a y b s h u s at H
      simpa [homogeneousCoords,homogeneousPoint,t,coordinates,pow_two] using mul _ _ H H

end Specialization

/-- Relations of the protected chart point hold throughout the open w≠0 in every
algebraically closed field, with the coefficient map determined by the point. -/
theorem vanishes_on_chart {L : Type} [Field L] [IsAlgClosed L]
    (φ : MvPolynomial (Fin 5) F →+* L) (h₀ : φ (X 0) = 1) (hw : φ (X 4) ≠ 0)
    (hf : φ (CycleQ2ProtectedPencilQuotient.equation parameter) = 0)
    (q : MvPolynomial (Fin 5) F) (hq : value q = 0) : φ q = 0 := by
  let c := φ.comp (C : F →+* MvPolynomial (Fin 5) F)
  let : Algebra F L := c.toAlgebra
  let : Algebra ℂ L := (c.comp (algebraMap ℂ F)).toAlgebra
  let : IsScalarTower ℂ F L := IsScalarTower.of_algebraMap_eq' rfl
  let j₀ := IsScalarTower.toAlgHom ℂ F L
  obtain ⟨s,he⟩ := IsAlgClosed.exists_pow_nat_eq (φ (X 4)) (by decide : 0 < 2)
  have hs : s ≠ 0 := fun hz => hw (he.symm.trans (by simp [hz]))
  let ψ := spatialValue j₀ (φ (X 1)) (φ (X 2)) (φ (X 3)) s
  have eqφ : ψ = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c; change eval₂Hom _ _ (C c) = _; rw [eval₂Hom_C]; rfl
    · intro i; change eval₂Hom _ _ (X i) = _; rw [eval₂Hom_X']
      fin_cases i
      · exact h₀.symm
      · rfl
      · rfl
      · rfl
      · exact he
  have e : ψ (CycleQ2ProtectedPencilQuotient.equation parameter) = 0 := eqφ ▸ hf
  exact (congrArg (fun f : MvPolynomial (Fin 5) F →+* L => f q) eqφ.symm).trans
    (zero_at_every_point j₀ _ _ _ s e hs q hq)

end CycleQ2ProtectedPencilSpecialization
#print axioms CycleQ2ProtectedPencilSpecialization.zero_at_every_point
