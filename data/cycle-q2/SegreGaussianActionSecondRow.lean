import Proposal.SegreGaussianActionFirstRow

/-!
# The second block row of the Gaussian action

The three action blocks in this row, with their sparse towers.
-/

set_option Elab.async false

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action10_0_0 : Towers :=
  precomputeCoefficients (normalizedProduct m10 (monomialTower oneLayers 0 0))

def action10_0_1 : Towers :=
  precomputeCoefficients (normalizedProduct m10 (monomialTower oneLayers 0 1))

def action10_0_2 : Towers :=
  precomputeCoefficients (normalizedProduct m10 (monomialTower oneLayers 0 2))

def action10_1_0 : Towers :=
  precomputeCoefficients (normalizedProduct m10 (monomialTower oneLayers 1 0))

def action10_1_1 : Towers :=
  precomputeCoefficients (normalizedProduct m10 (monomialTower oneLayers 1 1))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action10_1_2 : Towers :=
  precomputeCoefficients (normalizedProduct m10 (monomialTower oneLayers 1 2))

def action10_2_0 : Towers :=
  precomputeCoefficients (normalizedProduct m10 (monomialTower oneLayers 2 0))

def action10_2_1 : Towers :=
  precomputeCoefficients (normalizedProduct m10 (monomialTower oneLayers 2 1))

def action10_2_2 : Towers :=
  precomputeCoefficients (normalizedProduct m10 (monomialTower oneLayers 2 2))

def action10 : ℕ → ℕ → Towers
  | 0, 0 => action10_0_0
  | 0, 1 => action10_0_1
  | 0, 2 => action10_0_2
  | 1, 0 => action10_1_0
  | 1, 1 => action10_1_1
  | 1, 2 => action10_1_2
  | 2, 0 => action10_2_0
  | 2, 1 => action10_2_1
  | 2, 2 => action10_2_2
  | a, b => normalizeTower CycleQ2SegreGaussianTangentData.a0
      CycleQ2SegreGaussianTangentData.a1 CycleQ2SegreGaussianTangentData.b0 32
      (mulTowers CycleQ2SegreGaussianTangentData.m10 (monomialTower oneLayers a b))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action11_0_0 : Towers :=
  precomputeCoefficients (normalizedProduct m11 (monomialTower oneLayers 0 0))

def action11_0_1 : Towers :=
  precomputeCoefficients (normalizedProduct m11 (monomialTower oneLayers 0 1))

def action11_0_2 : Towers :=
  precomputeCoefficients (normalizedProduct m11 (monomialTower oneLayers 0 2))

def action11_1_0 : Towers :=
  precomputeCoefficients (normalizedProduct m11 (monomialTower oneLayers 1 0))

def action11_1_1 : Towers :=
  precomputeCoefficients (normalizedProduct m11 (monomialTower oneLayers 1 1))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action11_1_2 : Towers :=
  precomputeCoefficients (normalizedProduct m11 (monomialTower oneLayers 1 2))

def action11_2_0 : Towers :=
  precomputeCoefficients (normalizedProduct m11 (monomialTower oneLayers 2 0))

def action11_2_1 : Towers :=
  precomputeCoefficients (normalizedProduct m11 (monomialTower oneLayers 2 1))

def action11_2_2 : Towers :=
  precomputeCoefficients (normalizedProduct m11 (monomialTower oneLayers 2 2))

def action11 : ℕ → ℕ → Towers
  | 0, 0 => action11_0_0
  | 0, 1 => action11_0_1
  | 0, 2 => action11_0_2
  | 1, 0 => action11_1_0
  | 1, 1 => action11_1_1
  | 1, 2 => action11_1_2
  | 2, 0 => action11_2_0
  | 2, 1 => action11_2_1
  | 2, 2 => action11_2_2
  | a, b => normalizeTower CycleQ2SegreGaussianTangentData.a0
      CycleQ2SegreGaussianTangentData.a1 CycleQ2SegreGaussianTangentData.b0 32
      (mulTowers CycleQ2SegreGaussianTangentData.m11 (monomialTower oneLayers a b))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action12_0_0 : Towers :=
  precomputeCoefficients (normalizedProduct m12 (monomialTower oneLayers 0 0))

def action12_0_1 : Towers :=
  precomputeCoefficients (normalizedProduct m12 (monomialTower oneLayers 0 1))

def action12_0_2 : Towers :=
  precomputeCoefficients (normalizedProduct m12 (monomialTower oneLayers 0 2))

def action12_1_0 : Towers :=
  precomputeCoefficients (normalizedProduct m12 (monomialTower oneLayers 1 0))

def action12_1_1 : Towers :=
  precomputeCoefficients (normalizedProduct m12 (monomialTower oneLayers 1 1))

def action12_1_2 : Towers :=
  precomputeCoefficients (normalizedProduct m12 (monomialTower oneLayers 1 2))

def action12_2_0 : Towers :=
  precomputeCoefficients (normalizedProduct m12 (monomialTower oneLayers 2 0))

def action12_2_1 : Towers :=
  precomputeCoefficients (normalizedProduct m12 (monomialTower oneLayers 2 1))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action12_2_2 : Towers :=
  precomputeCoefficients (normalizedProduct m12 (monomialTower oneLayers 2 2))

def action12 : ℕ → ℕ → Towers
  | 0, 0 => action12_0_0
  | 0, 1 => action12_0_1
  | 0, 2 => action12_0_2
  | 1, 0 => action12_1_0
  | 1, 1 => action12_1_1
  | 1, 2 => action12_1_2
  | 2, 0 => action12_2_0
  | 2, 1 => action12_2_1
  | 2, 2 => action12_2_2
  | a, b => normalizeTower CycleQ2SegreGaussianTangentData.a0
      CycleQ2SegreGaussianTangentData.a1 CycleQ2SegreGaussianTangentData.b0 32
      (mulTowers CycleQ2SegreGaussianTangentData.m12 (monomialTower oneLayers a b))

end CycleQ2SegreGaussianActionData
end
