import Proposal.SegreGaussianActionSecondRow

/-!
# The third block row of the Gaussian action

The three action blocks in this row, with their sparse towers.
-/

set_option Elab.async false

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action20_0_0 : Towers :=
  precomputeCoefficients (normalizedProduct m20 (monomialTower oneLayers 0 0))

def action20_0_1 : Towers :=
  precomputeCoefficients (normalizedProduct m20 (monomialTower oneLayers 0 1))

def action20_0_2 : Towers :=
  precomputeCoefficients (normalizedProduct m20 (monomialTower oneLayers 0 2))

def action20_1_0 : Towers :=
  precomputeCoefficients (normalizedProduct m20 (monomialTower oneLayers 1 0))

def action20_1_1 : Towers :=
  precomputeCoefficients (normalizedProduct m20 (monomialTower oneLayers 1 1))

def action20_1_2 : Towers :=
  precomputeCoefficients (normalizedProduct m20 (monomialTower oneLayers 1 2))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action20_2_0 : Towers :=
  precomputeCoefficients (normalizedProduct m20 (monomialTower oneLayers 2 0))

def action20_2_1 : Towers :=
  precomputeCoefficients (normalizedProduct m20 (monomialTower oneLayers 2 1))

def action20_2_2 : Towers :=
  precomputeCoefficients (normalizedProduct m20 (monomialTower oneLayers 2 2))

def action20 : ℕ → ℕ → Towers
  | 0, 0 => action20_0_0
  | 0, 1 => action20_0_1
  | 0, 2 => action20_0_2
  | 1, 0 => action20_1_0
  | 1, 1 => action20_1_1
  | 1, 2 => action20_1_2
  | 2, 0 => action20_2_0
  | 2, 1 => action20_2_1
  | 2, 2 => action20_2_2
  | a, b => normalizeTower CycleQ2SegreGaussianTangentData.a0
      CycleQ2SegreGaussianTangentData.a1 CycleQ2SegreGaussianTangentData.b0 32
      (mulTowers CycleQ2SegreGaussianTangentData.m20 (monomialTower oneLayers a b))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action21_0_0 : Towers :=
  precomputeCoefficients (normalizedProduct m21 (monomialTower oneLayers 0 0))

def action21_0_1 : Towers :=
  precomputeCoefficients (normalizedProduct m21 (monomialTower oneLayers 0 1))

def action21_0_2 : Towers :=
  precomputeCoefficients (normalizedProduct m21 (monomialTower oneLayers 0 2))

def action21_1_0 : Towers :=
  precomputeCoefficients (normalizedProduct m21 (monomialTower oneLayers 1 0))

def action21_1_1 : Towers :=
  precomputeCoefficients (normalizedProduct m21 (monomialTower oneLayers 1 1))

def action21_1_2 : Towers :=
  precomputeCoefficients (normalizedProduct m21 (monomialTower oneLayers 1 2))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action21_2_0 : Towers :=
  precomputeCoefficients (normalizedProduct m21 (monomialTower oneLayers 2 0))

def action21_2_1 : Towers :=
  precomputeCoefficients (normalizedProduct m21 (monomialTower oneLayers 2 1))

def action21_2_2 : Towers :=
  precomputeCoefficients (normalizedProduct m21 (monomialTower oneLayers 2 2))

def action21 : ℕ → ℕ → Towers
  | 0, 0 => action21_0_0
  | 0, 1 => action21_0_1
  | 0, 2 => action21_0_2
  | 1, 0 => action21_1_0
  | 1, 1 => action21_1_1
  | 1, 2 => action21_1_2
  | 2, 0 => action21_2_0
  | 2, 1 => action21_2_1
  | 2, 2 => action21_2_2
  | a, b => normalizeTower CycleQ2SegreGaussianTangentData.a0
      CycleQ2SegreGaussianTangentData.a1 CycleQ2SegreGaussianTangentData.b0 32
      (mulTowers CycleQ2SegreGaussianTangentData.m21 (monomialTower oneLayers a b))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action22_0_0 : Towers :=
  precomputeCoefficients (normalizedProduct m22 (monomialTower oneLayers 0 0))

def action22_0_1 : Towers :=
  precomputeCoefficients (normalizedProduct m22 (monomialTower oneLayers 0 1))

def action22_0_2 : Towers :=
  precomputeCoefficients (normalizedProduct m22 (monomialTower oneLayers 0 2))

def action22_1_0 : Towers :=
  precomputeCoefficients (normalizedProduct m22 (monomialTower oneLayers 1 0))

def action22_1_1 : Towers :=
  precomputeCoefficients (normalizedProduct m22 (monomialTower oneLayers 1 1))

def action22_1_2 : Towers :=
  precomputeCoefficients (normalizedProduct m22 (monomialTower oneLayers 1 2))

def action22_2_0 : Towers :=
  precomputeCoefficients (normalizedProduct m22 (monomialTower oneLayers 2 0))

def action22_2_1 : Towers :=
  precomputeCoefficients (normalizedProduct m22 (monomialTower oneLayers 2 1))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action22_2_2 : Towers :=
  precomputeCoefficients (normalizedProduct m22 (monomialTower oneLayers 2 2))

def action22 : ℕ → ℕ → Towers
  | 0, 0 => action22_0_0
  | 0, 1 => action22_0_1
  | 0, 2 => action22_0_2
  | 1, 0 => action22_1_0
  | 1, 1 => action22_1_1
  | 1, 2 => action22_1_2
  | 2, 0 => action22_2_0
  | 2, 1 => action22_2_1
  | 2, 2 => action22_2_2
  | a, b => normalizeTower CycleQ2SegreGaussianTangentData.a0
      CycleQ2SegreGaussianTangentData.a1 CycleQ2SegreGaussianTangentData.b0 32
      (mulTowers CycleQ2SegreGaussianTangentData.m22 (monomialTower oneLayers a b))

end CycleQ2SegreGaussianActionData
end
