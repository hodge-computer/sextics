import Proposal.CurveGenericSections
import HodgeComputer.Constructions.CechDeRham.Complex

/-!
# Gluing the actual degree-zero primitives in the ordered curve Čech complex

The cochains, restrictions, exterior derivatives, and signs are those of
the original shared Čech de Rham complex. Generic values are the actual
sheaf germs. No global cohomological restriction injection is assumed.

Prepared with OpenAI ChatGPT assistance. Development elaboration and independent
kernel replay are recorded separately from full certificate verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2CurveCechPrimitiveGluing

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections
open scoped KaehlerDifferential

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  (s : X ⟶ Spec (CommRingCat.of k)) (U : FinAffineCover X)
  [∀ i, Nonempty (U.open_ i)]

instance faceNonempty {q : ℕ} (α : Fin (q + 1) → Fin U.m) : Nonempty (U.inter α) := by
  refine ⟨⟨genericPoint X, ?_⟩⟩
  apply (mem_opensInter U.open_ α (genericPoint X)).mpr
  intro i
  exact generic_mem (U.open_ (α i))

/-- The original germ of each ordered face value. -/
def atGeneric (p q : ℕ) (c : cechObj s U.open_ p q)
    (α : Fin (q + 1) → Fin U.m) : deRhamModule k (GenericField s) p :=
  formsToField s (U.inter α) p (c α)

theorem atGeneric_cechDiff (p q : ℕ) (c : cechObj s U.open_ p q)
    (α : Fin (q + 2) → Fin U.m) :
    atGeneric s U p (q + 1) (cechDiff s U.open_ p q c) α =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val •
        atGeneric s U p q c (α ∘ j.succAbove) := by
  change formsToField s (U.inter α) p
    (∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val •
      deRhamSecRes s (opensInter_le_face U.open_ α j) p (c (α ∘ j.succAbove))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, formsToField_restrict]
  rfl

theorem atGeneric_derivative (p q : ℕ) (c : cechObj s U.open_ p q)
    (α : Fin (q + 1) → Fin U.m) :
    atGeneric s U (p + 1) q (cechDeRhamDH s U p q c) α =
      deRhamDiff k (GenericField s) p (atGeneric s U p q c α) :=
  formsToField_diff s (U.inter α) p (c α)

private theorem pair_drop_zero (i j : Fin U.m) :
    (![i,j] : Fin 2 → Fin U.m) ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 => j := by
  funext a
  fin_cases a
  rfl

private theorem pair_drop_one (i j : Fin U.m) :
    (![i,j] : Fin 2 → Fin U.m) ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 => i := by
  funext a
  fin_cases a
  rfl

theorem atGeneric_cechDiff_zero (p : ℕ) (c : cechObj s U.open_ p 0) (i j : Fin U.m) :
    atGeneric s U p 1 (cechDiff s U.open_ p 0 c) ![i,j] =
      atGeneric s U p 0 c (fun _ => j) - atGeneric s U p 0 c (fun _ => i) := by
  rw [atGeneric_cechDiff]
  simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, Nat.zero_add, pow_one, neg_smul, one_smul,
    Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
    pair_drop_zero U i j, pair_drop_one U i j, sub_eq_add_neg]

theorem atGeneric_cocycle_relation (g : cechObj s U.open_ 0 1)
    (hg : cechDiff s U.open_ 0 1 g = 0) (i₀ i j : Fin U.m) :
    atGeneric s U 0 1 g ![i,j] =
      atGeneric s U 0 1 g ![i₀,j] - atGeneric s U 0 1 g ![i₀,i] := by
  have h := atGeneric_cechDiff s U 0 1 g (![i₀,i,j] : Fin 3 → Fin U.m)
  rw [hg] at h
  have h0 : (![i₀,i,j] : Fin 3 → Fin U.m) ∘ (0 : Fin 3).succAbove = ![i,j] := by
    funext a
    fin_cases a <;> rfl
  have h1 : (![i₀,i,j] : Fin 3 → Fin U.m) ∘ (1 : Fin 3).succAbove = ![i₀,j] := by
    funext a
    fin_cases a <;> rfl
  have h2 : (![i₀,i,j] : Fin 3 → Fin U.m) ∘ (2 : Fin 3).succAbove = ![i₀,i] := by
    funext a
    fin_cases a <;> rfl
  have hz : atGeneric s U 0 2 0 (![i₀,i,j] : Fin 3 → Fin U.m) = 0 := map_zero _
  rw [hz] at h
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.zero_add,
    pow_zero, one_smul, pow_one, neg_smul, Fin.sum_univ_zero, add_zero,
    Fin.succ_zero_eq_one, h0, h1, h2] at h
  norm_num only [neg_one_sq, one_smul] at h
  have h2' : (![i₀,i,j] : Fin 3 → Fin U.m) ∘ ((1 : Fin 2).succ).succAbove = ![i₀,i] := h2
  rw [h2'] at h
  apply eq_sub_iff_add_eq.mpr
  apply sub_eq_zero.mp
  calc
    (atGeneric s U 0 1 g ![i,j] + atGeneric s U 0 1 g ![i₀,i]) -
        atGeneric s U 0 1 g ![i₀,j] =
      atGeneric s U 0 1 g ![i,j] + -atGeneric s U 0 1 g ![i₀,j] +
        atGeneric s U 0 1 g ![i₀,i] := by abel
    _ = 0 := by simpa only [add_assoc] using h.symm

section Primitives
variable [CharZero k] [X.IsSeparated]
  [∀ α : Fin 1 → Fin U.m, IsDedekindDomain (Sec s (U.inter α))]
  [∀ α : Fin 1 → Fin U.m, Algebra.FiniteType k (Sec s (U.inter α))]

/-- The closedness equations give a primitive on every chart with the
same specified rational values; the Čech cocycle equation glues them. -/
theorem primitives_glue
    (hA : ∀ α : Fin 1 → Fin U.m, ¬ IsField (Sec s (U.inter α)))
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1)
    (g : cechObj s U.open_ 0 1) (ω : cechObj s U.open_ 1 0)
    (hg : cechDiff s U.open_ 0 1 g = 0)
    (hcompat : cechDeRhamDH s U 0 1 g = cechDiff s U.open_ 1 0 ω)
    (i₀ : Fin U.m) (b : deRhamModule k (GenericField s) 0)
    (hb : deRhamDiff k (GenericField s) 0 b = atGeneric s U 1 0 ω (fun _ => i₀)) :
    ∃ a : cechObj s U.open_ 0 0,
      cechDiff s U.open_ 0 0 a = g ∧ cechDeRhamDH s U 0 0 a = ω := by
  let z (α : Fin 1 → Fin U.m) := b + atGeneric s U 0 1 g ![i₀,α 0]
  have hz (α : Fin 1 → Fin U.m) :
      deRhamDiff k (GenericField s) 0 (z α) = atGeneric s U 1 0 ω α := by
    have h := congrArg (fun c : cechObj s U.open_ 1 1 =>
      atGeneric s U 1 1 c ![i₀,α 0]) hcompat
    rw [atGeneric_derivative, atGeneric_cechDiff_zero] at h
    have hα : (fun _ : Fin 1 => α 0) = α := by
      funext a
      fin_cases a
      rfl
    rw [hα] at h
    dsimp only [z]
    rw [map_add, hb, h]
    abel
  have lifts (α : Fin 1 → Fin U.m) :
      ∃ a : deRhamSec s (U.inter α) 0,
        formsToField s (U.inter α) 0 a = z α ∧
          deRhamDiff k (Sec s (U.inter α)) 0 a = ω α :=
    CycleQ2CurveGenericSections.primitive_lifts s (U.inter α) (U.inter_isAffine α)
      (hA α) hrank (ω α) (z α) (hz α)
  choose a ha hda using lifts
  change cechObj s U.open_ 0 0 at a
  refine ⟨a, ?_, funext hda⟩
  funext α
  apply zeroFormsToField_injective s (U.inter α)
  change atGeneric s U 0 1 (cechDiff s U.open_ 0 0 a) α = atGeneric s U 0 1 g α
  have hα : α = ![α 0,α 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hα, atGeneric_cechDiff_zero]
  have hi : atGeneric s U 0 0 a (fun _ => α 0) = z (fun _ => α 0) := ha _
  have hj : atGeneric s U 0 0 a (fun _ => α 1) = z (fun _ => α 1) := ha _
  rw [hi, hj, atGeneric_cocycle_relation s U g hg i₀ (α 0) (α 1)]
  dsimp only [z]
  abel

/-- A degree-one class in the original total Čech de Rham complex is zero
if its one-form on one chart has a primitive at the actual generic point. -/
theorem class_zero_of_vertex_primitive
    (hA : ∀ α : Fin 1 → Fin U.m, ¬ IsField (Sec s (U.inter α)))
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1)
    (c : (cechDeRhamComplex s U).obj 1)
    (hc : (cechDeRhamComplex s U).d 1 c = 0)
    (i₀ : Fin U.m) (b : deRhamModule k (GenericField s) 0)
    (hb : deRhamDiff k (GenericField s) 0 b =
      atGeneric s U 1 0 (c 1 0 ⟨rfl⟩) (fun _ => i₀)) :
    (cechDeRhamComplex s U).mkH 1 c hc = 0 := by
  let B := cechDeRhamBicomplex s U
  let c' : B.totObj 1 := c
  have hc' : B.totD 1 c' = 0 := hc
  let g : cechObj s U.open_ 0 1 := c' 0 1 ⟨rfl⟩
  let ω : cechObj s U.open_ 1 0 := c' 1 0 ⟨rfl⟩
  have hg : cechDiff s U.open_ 0 1 g = 0 := by
    have h := congrArg (fun z : B.totObj 2 => z 0 2 ⟨rfl⟩) hc'
    change B.totD 1 c' 0 (1 + 1) ⟨rfl⟩ = 0 at h
    rw [KBicomplex.totD_zero_succ] at h
    exact h
  have hcompat : cechDeRhamDH s U 0 1 g = cechDiff s U.open_ 1 0 ω := by
    have h := congrArg (fun z : B.totObj 2 => z 1 1 ⟨rfl⟩) hc'
    change B.totD 1 c' (0 + 1) (0 + 1) ⟨rfl⟩ = 0 at h
    rw [KBicomplex.totD_succ_succ] at h
    change cechDeRhamDH s U 0 1 g + (-1 : ℤ) • cechDiff s U.open_ 1 0 ω = 0 at h
    have hs : cechDeRhamDH s U 0 1 g - cechDiff s U.open_ 1 0 ω = 0 := by
      simpa only [neg_smul, one_smul, sub_eq_add_neg] using h
    exact sub_eq_zero.mp hs
  obtain ⟨a, hδa, hda⟩ := primitives_glue s U hA hrank g ω hg hcompat i₀ b hb
  apply ((cechDeRhamComplex s U).mkH_eq_zero_iff 1 c hc).mpr
  apply ((cechDeRhamComplex s U).mem_boundaries_succ_iff 0 c).mpr
  refine ⟨B.totSingle (by rfl : 0 + 0 = 0) a, ?_⟩
  change B.totD 0 (B.totSingle (by rfl : 0 + 0 = 0) a) = c'
  funext p q h
  have hpq : p + q = 1 := h.down
  have hcases : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [KBicomplex.totD_zero_succ]
    exact hδa
  · rw [KBicomplex.totD_succ_zero]
    exact hda

end Primitives
end CycleQ2CurveCechPrimitiveGluing
end

#print axioms CycleQ2CurveCechPrimitiveGluing.atGeneric_cechDiff
#print axioms CycleQ2CurveCechPrimitiveGluing.primitives_glue
#print axioms CycleQ2CurveCechPrimitiveGluing.class_zero_of_vertex_primitive
