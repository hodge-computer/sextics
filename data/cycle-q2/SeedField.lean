import Proposal.SeedDominance

/-!
# The parameter field

Regroup the polynomial parameters as four moving variables over the two
passive parameters v − 1 and h. Use the lifted finite field factor without
imposing a preferred choice of a maximal ideal.
-/

noncomputable section
namespace CycleWeierstrass

open MvPolynomial ReflectionCoupledFano

abbrev Passive := MvPolynomial (Fin 2) ℤ
abbrev Inputs (R : Type) [CommRing R] := MvPolynomial (Fin 4) R
abbrev InputField (R : Type) [Field R] := FractionRing (Inputs R)

def splitParameters : Base →+* Inputs Passive :=
  eval₂Hom (C.comp C) ![X 0,X 1,X 2,C (X 0),X 3,C (X 1)]

def joinParameters : Inputs Passive →+* Base :=
  eval₂Hom (eval₂Hom C ![X 3,X 5]) ![X 0,X 1,X 2,X 4]

theorem split_injective : Function.Injective splitParameters := by
  have h : joinParameters.comp splitParameters = RingHom.id Base := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int
        ((joinParameters.comp splitParameters).comp C) C) r
    · intro i
      fin_cases i <;> simp [joinParameters, splitParameters]
  exact Function.LeftInverse.injective (f := splitParameters) (g := joinParameters)
    (fun x => RingHom.congr_fun h x)

variable {R : Type} [Field R]

def inputs (e : Passive →+* R) : Base →+* InputField R :=
  (algebraMap (Inputs R) (InputField R)).comp ((MvPolynomial.map e).comp splitParameters)

theorem inputs_injective (e : Passive →+* R) (he : Function.Injective e) :
    Function.Injective (inputs e) :=
  (IsFractionRing.injective (Inputs R) (InputField R)).comp
    ((MvPolynomial.map_injective e he).comp split_injective)

def variableAt (R : Type) [Field R] (j : Fin 4) : InputField R :=
  algebraMap (Inputs R) (InputField R) (X j)

/-- The four independent coordinates of the integration parameters. -/
def moving : Fin 4 → System := ![parameter 0,parameter 1,parameter 2,level]

private theorem inputs_X (e : Passive →+* R) (i : Fin 6) :
    inputs e (X i) = ![variableAt R 0, variableAt R 1, variableAt R 2,
      algebraMap R (InputField R) (e (X 0)), variableAt R 3,
      algebraMap R (InputField R) (e (X 1))] i := by
  fin_cases i <;> simp [inputs, splitParameters, variableAt,
    IsScalarTower.algebraMap_apply R (Inputs R) (InputField R), MvPolynomial.algebraMap_eq]

variable [CharZero R]

theorem with_lift (e : Passive →+* R) (he : Function.Injective e) {P : Prop}
    (use : ∀ (E : Type) [Field E] [CharZero E] [Algebra R E] [Algebra (InputField R) E]
      [IsScalarTower R (InputField R) E] [Module.Finite (InputField R) E]
      (g : System →+* E), (∀ i, g (equations i) = 0) → IsUnit (g (X 4)) →
        (∀ i, g (moving i) = algebraMap (InputField R) E (variableAt R i)) →
        g vParam = algebraMap R E (1 + e (X 0)) →
        g hParam = algebraMap R E (e (X 1)) → P) : P := by
  let F := InputField R
  let : Algebra Base F := (inputs e).toAlgebra
  have hi : Function.Injective (algebraMap Base F) := inputs_injective e he
  obtain ⟨J,hJ,hfin,_,hsol,_,hslope⟩ := open_lift hi
  let E := (OpenSquareGeneric F equations 4) ⧸ J
  let : J.IsMaximal := hJ
  let : Field E := Ideal.Quotient.field J
  let : Module.Finite F E := hfin
  let : IsScalarTower R F E := inferInstance
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap R E).injective
  let g : System →+* E := (MvPolynomial.aeval (openGenericCoordinates equations 4 J)).toRingHom
  have hp (i : Fin 6) : g (parameter i) = algebraMap F E (inputs e (X i)) := by
    change MvPolynomial.aeval _ (C (X i)) = _
    rw [aeval_C, IsScalarTower.algebraMap_apply Base F E]
    rfl
  apply use E g hsol
  · change IsUnit (MvPolynomial.aeval _ (X 4))
    rw [aeval_X]
    exact hslope
  · intro i
    fin_cases i <;> simp [moving, level, hp, inputs_X] <;> rfl
  · rw [vParam, map_add, map_one, hp, inputs_X, map_add, map_one,
      IsScalarTower.algebraMap_apply R F E]
    rfl
  · rw [hParam, hp, inputs_X, IsScalarTower.algebraMap_apply R F E]
    rfl

end CycleWeierstrass
