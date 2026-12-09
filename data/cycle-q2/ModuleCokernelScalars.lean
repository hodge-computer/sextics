import Proposal.GeometricSheafCohomologyScalar

/-!
# Structural complex scalars on an actual additive-sheaf cokernel

The scalar action is induced by multiplication on the original module
sheaves. It is not transported through a trace or an arbitrary additive
embedding. This supplies the action needed for scalar-compatible residue
connecting maps even when the published quotient was formed in additive
sheaves.

Elaborated with Lean 4.36.0 and independently replayed with leanchecker.
This supporting result does not discharge the proposal's geometric gap.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2ModuleCokernelScalars

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
  TopologicalSpace
open CycleQ2GeometricDifferentialSheaf CycleQ2GeometricSheafCohomologyScalar

variable {X : TopCat.{0}} (R : X.Sheaf CommRingCat.{0})
  (c : ℂ →+* R.obj.obj (op ⊤))
  {M N : SheafOfModules.{0} (ringSheaf R)} (f : M ⟶ N)

local instance : HasExt.{1}
    (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

abbrev additiveMap := (SheafOfModules.toSheaf (ringSheaf R)).map f
abbrev quotient := cokernel (additiveMap R f)

/-- Multiplication descends through the original additive cokernel. -/
def scalarEnd (z : ℂ) : quotient R f ⟶ quotient R f :=
  cokernel.map (additiveMap R f) (additiveMap R f)
    (CycleQ2GeometricSheafCohomologyScalar.scalarEnd R c M z)
    (CycleQ2GeometricSheafCohomologyScalar.scalarEnd R c N z)
    (scalarEnd_naturality R c M f z).symm

@[reassoc] theorem projection_scalar (z : ℂ) :
    cokernel.π (additiveMap R f) ≫ scalarEnd R c f z =
      CycleQ2GeometricSheafCohomologyScalar.scalarEnd R c N z ≫
        cokernel.π (additiveMap R f) := cokernel.π_desc _ _ _

theorem scalarEnd_one : scalarEnd R c f 1 = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (additiveMap R f))).mp
  rw [projection_scalar, CycleQ2GeometricSheafCohomologyScalar.scalarEnd_one,
    Category.id_comp, Category.comp_id]

theorem scalarEnd_mul (a b : ℂ) :
    scalarEnd R c f (a * b) = scalarEnd R c f b ≫ scalarEnd R c f a := by
  apply (cancel_epi (cokernel.π (additiveMap R f))).mp
  calc
    _ = (CycleQ2GeometricSheafCohomologyScalar.scalarEnd R c N b ≫
        CycleQ2GeometricSheafCohomologyScalar.scalarEnd R c N a) ≫
        cokernel.π (additiveMap R f) := by
          rw [projection_scalar, CycleQ2GeometricSheafCohomologyScalar.scalarEnd_mul]
    _ = _ := by
      rw [Category.assoc, ← projection_scalar, ← Category.assoc,
        ← projection_scalar, Category.assoc]

theorem scalarEnd_add (a b : ℂ) :
    scalarEnd R c f (a + b) = scalarEnd R c f a + scalarEnd R c f b := by
  apply (cancel_epi (cokernel.π (additiveMap R f))).mp
  rw [Preadditive.comp_add, projection_scalar, projection_scalar, projection_scalar,
    CycleQ2GeometricSheafCohomologyScalar.scalarEnd_add, Preadditive.add_comp]

theorem scalarEnd_zero : scalarEnd R c f 0 = 0 := by
  apply (cancel_epi (cokernel.π (additiveMap R f))).mp
  rw [projection_scalar, CycleQ2GeometricSheafCohomologyScalar.scalarEnd_zero,
    zero_comp, comp_zero]

/-- The existing derived cohomology functor applied to actual scalar endomorphisms. -/
def cohomologyScalar (n : ℕ) (U : Opens X) (z : ℂ) :
    (quotient R f).H' n U →+ (quotient R f).H' n U :=
  (((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n).map
    (scalarEnd R c f z)).app (op U)).hom

theorem cohomologyScalar_one (n : ℕ) (U : Opens X)
    (x : (quotient R f).H' n U) : cohomologyScalar R c f n U 1 x = x := by
  change x.comp (Ext.mk₀ (scalarEnd R c f 1)) (add_zero n) = x
  rw [scalarEnd_one]
  exact Ext.comp_mk₀_id x

theorem cohomologyScalar_mul (n : ℕ) (U : Opens X) (a b : ℂ)
    (x : (quotient R f).H' n U) :
    cohomologyScalar R c f n U (a * b) x =
      cohomologyScalar R c f n U a (cohomologyScalar R c f n U b x) := by
  change x.comp (Ext.mk₀ (scalarEnd R c f (a * b))) (add_zero n) =
    (x.comp (Ext.mk₀ (scalarEnd R c f b)) (add_zero n)).comp
      (Ext.mk₀ (scalarEnd R c f a)) (add_zero n)
  rw [scalarEnd_mul, ← Ext.mk₀_comp_mk₀]
  symm
  exact Ext.comp_assoc _ _ _ (add_zero n) rfl (by omega)

theorem cohomologyScalar_add (n : ℕ) (U : Opens X) (a b : ℂ)
    (x : (quotient R f).H' n U) :
    cohomologyScalar R c f n U (a + b) x =
      cohomologyScalar R c f n U a x + cohomologyScalar R c f n U b x := by
  change x.comp (Ext.mk₀ (scalarEnd R c f (a + b))) (add_zero n) =
    x.comp (Ext.mk₀ (scalarEnd R c f a)) (add_zero n) +
      x.comp (Ext.mk₀ (scalarEnd R c f b)) (add_zero n)
  rw [scalarEnd_add, Ext.mk₀_add]
  exact Ext.comp_add x _ _ _

/-- Structural complex multiplication on the actual cokernel cohomology. -/
@[instance_reducible] def cohomologyModule (n : ℕ) (U : Opens X) :
    Module ℂ ((quotient R f).H' n U) := by
  letI : SMul ℂ ((quotient R f).H' n U) :=
    ⟨fun z x => cohomologyScalar R c f n U z x⟩
  exact
    { smul_add := fun z x y => (cohomologyScalar R c f n U z).map_add x y
      smul_zero := fun z => (cohomologyScalar R c f n U z).map_zero
      add_smul := cohomologyScalar_add R c f n U
      zero_smul := fun x => by
        change x.comp (Ext.mk₀ (scalarEnd R c f 0)) (add_zero n) = 0
        rw [scalarEnd_zero, Ext.mk₀_zero]
        exact Ext.comp_zero x _ 0 n (add_zero n)
      mul_smul := cohomologyScalar_mul R c f n U
      one_smul := cohomologyScalar_one R c f n U }

/-- The exact cokernel complex uses the original module-sheaf map. -/
def complex : ShortComplex (X.Sheaf AddCommGrpCat.{0}) :=
  ShortComplex.mk (additiveMap R f) (cokernel.π _) (cokernel.condition _)

/-- Simultaneous structural multiplication on all three terms. -/
def scalarComplexEnd (z : ℂ) : complex R f ⟶ complex R f where
  τ₁ := CycleQ2GeometricSheafCohomologyScalar.scalarEnd R c M z
  τ₂ := CycleQ2GeometricSheafCohomologyScalar.scalarEnd R c N z
  τ₃ := scalarEnd R c f z
  comm₁₂ := scalarEnd_naturality R c M f z
  comm₂₃ := (projection_scalar R c f z).symm

end CycleQ2ModuleCokernelScalars
end

#print axioms CycleQ2ModuleCokernelScalars.projection_scalar
#print axioms CycleQ2ModuleCokernelScalars.cohomologyModule
#print axioms CycleQ2ModuleCokernelScalars.scalarComplexEnd
