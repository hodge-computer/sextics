import Proposal.GeometricSheafLocalIso

/-! Exact original sheaf and ordered Cech section carriers, without injective or derived comparisons. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2InjectiveCech
open CategoryTheory Opposite TopologicalSpace
variable {X : TopCat.{0}}
abbrev AbSheaf (X : TopCat.{0}) :=
  Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

abbrev Sections (F : AbSheaf X) (U : Opens X) := F.obj.obj (op U)

end CycleQ2InjectiveCech

namespace CycleQ2FiniteInjectiveCech
open CategoryTheory Opposite TopologicalSpace
open CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso
variable {X : TopCat.{0}} {ι : Type}
variable (F : AbSheaf X) (U : ι → Opens X)
/-- Ordered pair sections of the actual sheaf. -/
abbrev One := ∀ i j, Sections F (U i ⊓ U j)

/-- The additive one-cocycle identity, with every value restricted by the
actual sheaf maps to the same common open. -/
def IsOneCocycle (c : One F U) : Prop :=
  ∀ i j k (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k),
    res F (le_inf hi hk) (c i k) =
      res F (le_inf hi hj) (c i j) + res F (le_inf hj hk) (c j k)

abbrev Two := ∀ i j k, Sections F ((U i ⊓ U j) ⊓ U k)

def edgeValue (b : One F U) (i j : ι) (W : Opens X)
    (hi : W ≤ U i) (hj : W ≤ U j) : Sections F W :=
  res F (le_inf hi hj) (b i j)

def faceValue (c : Two F U) (i j k : ι) (W : Opens X)
    (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) : Sections F W :=
  res F (le_inf (le_inf hi hj) hk) (c i j k)

def boundaryValue (b : One F U) (i j k : ι) (W : Opens X)
    (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) : Sections F W :=
  edgeValue F U b j k W hj hk - edgeValue F U b i k W hi hk +
    edgeValue F U b i j W hi hj

/-- Alternation and the zero values on repeated vertices are explicit identities
of actual restricted sections, as in the normalized Cech complex. -/
structure NormalizedTwo (c : Two F U) : Prop where
  repeat12 : ∀ i k W hi hk, faceValue F U c i i k W hi hi hk = 0
  repeat23 : ∀ i j W hi hj, faceValue F U c i j j W hi hj hj = 0
  swap12 : ∀ i j k W hi hj hk,
    faceValue F U c i j k W hi hj hk = -faceValue F U c j i k W hj hi hk
  swap23 : ∀ i j k W hi hj hk,
    faceValue F U c i j k W hi hj hk = -faceValue F U c i k j W hi hk hj

def IsTwoCocycle (c : Two F U) : Prop :=
  ∀ i j k l (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j)
      (hk : W ≤ U k) (hl : W ≤ U l),
    faceValue F U c j k l W hj hk hl - faceValue F U c i k l W hi hk hl +
      faceValue F U c i j l W hi hj hl - faceValue F U c i j k W hi hj hk = 0

end CycleQ2FiniteInjectiveCech

namespace CycleQ2FiniteCechDescent
open CategoryTheory Opposite TopologicalSpace
open CycleQ2InjectiveCech
variable {X : TopCat.{0}} {ι : Type}
abbrev Zero (F : AbSheaf X) (U : ι → Opens X) := ∀ i, Sections F (U i)

end CycleQ2FiniteCechDescent
end
