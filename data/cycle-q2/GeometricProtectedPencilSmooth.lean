import Proposal.GeometricProtectedPencilQuotient
import Proposal.GeometricProtectedPencilParameter
import Proposal.GeometricPencilFiberBoundary
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The weighted generic pencil in the fixed instance is quasismooth. Specialize at λ=0
in a valuation ring containing the coordinates of a putative projective singular point. -/
noncomputable section
namespace CycleQ2ProtectedPencilSmooth

private def grad {R : Type} [CommRing R] (l : R) (z : Fin 5 → R) : Fin 5 → R :=
  let a := z 0
  let b := z 1
  let y := z 2
  let c := z 3
  let u := z 4
  ![12*a^5 + 3*a^2*b*y*c + l*y*u^4,
    12*b^5 + a^3*y*c + 3*l*b^2*c*u^2,
    12*y^5 + a^3*b*c + l*a*u^4,
    12*c^5 + a^3*b*y + l*b^3*u^2,
    12*(1+l^6)*u^5 + 2*l*b^3*c*u + 4*l*a*y*u^3]

private theorem grad_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (l : R) (z : Fin 5 → R) (i : Fin 5) :
    f (grad l z i) = grad (f l) (f ∘ z) i := by fin_cases i <;> simp [grad, map_ofNat]

private theorem grad_scale {R : Type} [CommRing R] (l s : R) (z : Fin 5 → R) (i : Fin 5) :
    grad l (fun j => s * z j) i = s ^ 5 * grad l z i := by
  fin_cases i <;> simp [grad] <;> ring

private theorem special {R : Type} [Field R] [CharZero R] (z : Fin 5 → R)
    (h : ∀ i, grad 0 z i = 0) : ∀ i, z i = 0 := by
  let m := (z 0)^3 * z 1 * z 2 * z 3
  have ha : 12 * (z 0)^6 = -3*m := by
    have e := h 0; simp [grad] at e; dsimp [m]; linear_combination z 0 * e
  have hb : 12 * (z 1)^6 = -m := by
    have e := h 1; simp [grad] at e; dsimp [m]; linear_combination z 1 * e
  have hy : 12 * (z 2)^6 = -m := by
    have e := h 2; simp [grad] at e; dsimp [m]; linear_combination z 2 * e
  have hc : 12 * (z 3)^6 = -m := by
    have e := h 3; simp [grad] at e; dsimp [m]; linear_combination z 3 * e
  have hu : z 4 = 0 := by simpa [grad] using h 4
  have hm : (12^6 - 27 : R) * m^6 = 0 := by
    have e : (12:R)^6*m^6 = (12 * (z 0)^6)^3 * (12 * (z 1)^6) * (12 * (z 2)^6) * (12 * (z 3)^6) := by
      dsimp [m]; ring
    rw [ha,hb,hy,hc] at e
    linear_combination e
  have hm0 : m = 0 := (pow_eq_zero_iff (by decide : 6 ≠ 0)).mp
    ((mul_eq_zero.mp hm).resolve_left (by norm_num))
  simp [hm0] at ha hb hy hc
  intro i
  fin_cases i <;> assumption

/-- A valuation at λ=0 with residue characteristic zero exists even if the spatial
coordinates require an extension of the parameter field. -/
private theorem valuation_at_zero {L : Type} [Field L] [Algebra ℂ L] (l : L)
    (hl : Transcendental ℂ l) :
    ∃ (V : ValuationSubring L) (l₀ : V), l₀.val = l ∧
      IsLocalRing.residue V l₀ = 0 ∧ CharZero (IsLocalRing.ResidueField V) := by
  let f := (Polynomial.aeval l : Polynomial ℂ →ₐ[ℂ] L).toRingHom
  let A := f.range
  let e : Polynomial ℂ ≃+* A := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => (transcendental_iff_injective.mp hl) (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let g := (Polynomial.evalRingHom (0 : ℂ)).comp e.symm.toRingHom
  obtain ⟨V,hV,hm⟩ := (RingHom.ker g).image_subset_nonunits_valuationSubring (RingHom.ker_ne_top _)
  let r := e Polynomial.X
  have hr : r.val = l := Polynomial.aeval_X _
  have hmr : r ∈ RingHom.ker g := by simp [g,r, RingHom.mem_ker]
  let l₀ : V := ⟨r.val, hV r.property⟩
  let ψ : ℂ →+* V := (Subring.inclusion hV).comp (e.toRingHom.comp Polynomial.C)
  refine ⟨V,l₀,hr,(IsLocalRing.residue_eq_zero_iff _).mpr
    (ValuationSubring.coe_mem_nonunits_iff.mp (hm ⟨r,hmr,rfl⟩)), ?_⟩
  let φ := (IsLocalRing.residue V).comp ψ
  let := φ.toAlgebra
  exact charZero_of_injective_algebraMap φ.injective

private theorem generic {L : Type} [Field L] [Algebra ℂ L] (l : L)
    (hl : Transcendental ℂ l) (z : Fin 5 → L) (h : ∀ i, grad l z i = 0) :
    ∀ i, z i = 0 := by
  classical
  by_contra! hn
  obtain ⟨j,hj⟩ := hn
  obtain ⟨V,l₀,hl₀,hr,hchar⟩ := valuation_at_zero l hl
  let := hchar
  obtain ⟨n,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (z i)) Finset.univ_nonempty
  have hzn : z n ≠ 0 := by
    intro hz
    have e := hmax j (Finset.mem_univ j)
    rw [hz,map_zero] at e
    exact hj (V.valuation.zero_iff.mp (le_antisymm e zero_le))
  have hm (i : Fin 5) : z i / z n ∈ V := by
    rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (V.valuation.pos_iff.mpr hzn)]
    exact hmax i (Finset.mem_univ i)
  let y (i : Fin 5) : V := ⟨_,hm i⟩
  have hg (i : Fin 5) : grad l₀ y i = 0 := by
    apply Subtype.ext
    change V.subtype (grad l₀ y i) = 0
    rw [grad_map, show V.subtype l₀ = l from hl₀]
    change grad l (fun i => z i / z n) i = 0
    simp_rw [div_eq_inv_mul]
    rw [grad_scale, h i, mul_zero]
  have hg' (i : Fin 5) : grad 0 ((IsLocalRing.residue V) ∘ y) i = 0 := by
    simpa only [grad_map,hr,map_zero] using congrArg (IsLocalRing.residue V) (hg i)
  have hy : y n = 1 := Subtype.ext (div_self hzn)
  have e := special _ hg' n
  simp [Function.comp_apply,hy] at e

open MvPolynomial CycleQ2ProtectedPencilQuotient
/-- Jacobian criterion on the punctured weighted cone. It applies after arbitrary
algebraically closed field extension of the generic pencil parameter. -/
theorem generic_weighted_gradient {L : Type} [Field L] [IsAlgClosed L] [Algebra ℂ L]
    (l : L) (hl : Transcendental ℂ l) (x : Fin 5 → L)
    (hx : ∀ i, eval x (pderiv i (equation l)) = 0) : ∀ i, x i = 0 := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (x 4) (by decide : 0 < 2)
  let z := ![x 0,x 1,x 2,x 3,u]
  have hg (i : Fin 5) : grad l z i = 0 := by
    have e := hx i
    fin_cases i <;>
      simp [equation, Derivation.leibniz, smul_eq_mul, pderiv_X,
        map_ofNat, ← hu] at e <;> simp [grad,z] <;>
      first | linear_combination 2 * e | linear_combination 4 * u * e
  have hz := generic l hl z hg
  intro i
  fin_cases i
  · exact hz 0
  · exact hz 1
  · exact hz 2
  · exact hz 3
  · change x 4 = 0
    rw [← hu, show u = 0 from hz 4]; norm_num

open CycleQ2ProtectedWeightedResidue CycleQ2PencilFiberBoundary

/-- The parameter in the actual weighted subfield, viewed in its pencil field. -/
def parameter : F := ⟨t 4, IntermediateField.mem_adjoin_simple_self ℂ (t 4)⟩

theorem parameter_transcendental : Transcendental ℂ parameter := by
  intro h
  exact CycleQ2ProtectedPencilParameter.parameter_transcendental
    ((h.algHom (pencilField (k := ℂ) (t 4)).val).algHom includeE)

theorem protected_generic_quasismooth {L : Type} [Field L] [IsAlgClosed L] [Algebra ℂ L]
    (j : F →ₐ[ℂ] L) (x : Fin 5 → L)
    (hx : ∀ i, eval x (pderiv i (equation (j parameter))) = 0) : ∀ i, x i = 0 :=
  generic_weighted_gradient _ (fun h => parameter_transcendental
    ((isAlgebraic_algHom_iff j j.injective).mp h)) x hx

end CycleQ2ProtectedPencilSmooth
#print axioms CycleQ2ProtectedPencilSmooth.generic_weighted_gradient
#print axioms CycleQ2ProtectedPencilSmooth.protected_generic_quasismooth
