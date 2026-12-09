import Proposal.SmoothSurfaceCoefficientProduct
import Proposal.NativeRelativeCarrier

/-! Apply the actual globally normalized supported product to the
unchanged shared Čech row of ordinary two-forms. The carrier change is
the original secToΓ, and the differential retains the original signed
face restrictions.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2SharedSupportedCoefficientCech

open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2FramedCechFormRow (term)
open CycleQ2ClosedGraphSupport (support)
open CycleQ2SmoothSurfaceGysin (Chart)
open CycleQ2SmoothSurfaceCoefficientDescent (res)
open CycleQ2SmoothSurfaceCoefficientProduct
  (product productAddHom product_restrict product_on_chart chartValue restrictForm)
open CycleQ2NativeRelativeCarrier (lift lift_restrict)

variable {k : Type} [Field k] [CharZero k] {X Z : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (i : Z ⟶ X) [IsClosedImmersion i] [SmoothOfRelativeDimension 2 (i ≫ p)]
  [NoetherianSpace X]

local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

/-- The original shared ordinary carrier, transported through secToΓ to
the actual normalized coefficient product. -/
def sharedProduct (O : X.Opens) : deRhamSec p O 2 →+
    Ext (support i O) (term p 4 4) 2 :=
  (productAddHom p i O).comp (lift p 2 O).toAddMonoidHom

theorem sharedProduct_restrict {V W : X.Opens} (e : V ≤ W)
    (ω : deRhamSec p W 2) :
    res p i e 2 (sharedProduct p i W ω) =
      sharedProduct p i V (deRhamSecRes p e 2 ω) := by
  change res p i e 2 (product p i W (lift p 2 W ω)) =
    product p i V (lift p 2 V (deRhamSecRes p e 2 ω))
  rw [product_restrict]
  exact congrArg (product p i V) (lift_restrict p e 2 ω)

variable {m : ℕ} (V : Fin m → X.Opens)

/-- The coefficient target on the same ordered tuples of opens as the
original shared Čech row. -/
abbrev Cochain (q : ℕ) :=
  ∀ α : Fin (q+1) → Fin m,
    Ext (support i (opensInter V α)) (term p 4 4) 2

/-- The same signed face differential, applied to actual supported
coefficient restrictions. -/
def differential (q : ℕ) : Cochain p i V q →+ Cochain p i V (q+1) where
  toFun c α := ∑ j : Fin (q+2), (-1 : ℤ)^j.val •
    res p i (opensInter_le_face V α j) 2 (c (α ∘ j.succAbove))
  map_zero' := by
    funext α
    simp
  map_add' c d := by
    funext α
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

/-- Apply the actual product to every component of the original shared
two-form Čech cochain. -/
def onCech (q : ℕ) : cechObj p V 2 q →+ Cochain p i V q where
  toFun c α := sharedProduct p i (opensInter V α) (c α)
  map_zero' := by
    funext α
    exact map_zero (sharedProduct p i (opensInter V α))
  map_add' c d := by
    funext α
    exact map_add (sharedProduct p i (opensInter V α)) (c α) (d α)

/-- Naturality of the actual product identifies the full signed Čech
differentials, not merely the cohomology classes of individual faces. -/
theorem onCech_differential (q : ℕ) (c : cechObj p V 2 q) :
    onCech p i V (q+1) (cechDiff p V 2 q c) =
      differential p i V q (onCech p i V q c) := by
  funext α
  change sharedProduct p i (opensInter V α)
      (∑ j : Fin (q+2), (-1 : ℤ)^j.val •
        deRhamSecRes p (opensInter_le_face V α j) 2 (c (α ∘ j.succAbove))) =
    ∑ j : Fin (q+2), (-1 : ℤ)^j.val •
      res p i (opensInter_le_face V α j) 2
        (sharedProduct p i (opensInter V (α ∘ j.succAbove)) (c (α ∘ j.succAbove)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, ← sharedProduct_restrict]

theorem onCech_closed (q : ℕ) (c : cechObj p V 2 q)
    (hc : cechDiff p V 2 q c = 0) :
    differential p i V q (onCech p i V q c) = 0 := by
  rw [← onCech_differential, hc, map_zero]

/-- On every actual equation chart in a tuple intersection, the newly
assembled cochain is exactly the original logarithmic graph product of
the corresponding unchanged shared cochain component. -/
theorem onCech_on_chart (q : ℕ) (c : cechObj p V 2 q)
    (α : Fin (q+1) → Fin m) (C : Chart p i) (e : C.U.1 ≤ opensInter V α) :
    res p i e 2 (onCech p i V q c α) =
      chartValue p i C e (lift p 2 (opensInter V α) (c α)) :=
  product_on_chart p i (opensInter V α) (lift p 2 (opensInter V α) (c α)) C e

end CycleQ2SharedSupportedCoefficientCech
end

#print axioms CycleQ2SharedSupportedCoefficientCech.sharedProduct_restrict
#print axioms CycleQ2SharedSupportedCoefficientCech.onCech_differential
#print axioms CycleQ2SharedSupportedCoefficientCech.onCech_closed
#print axioms CycleQ2SharedSupportedCoefficientCech.onCech_on_chart
