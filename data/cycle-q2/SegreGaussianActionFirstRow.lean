import Proposal.SeedResidualLinkage
import Proposal.SegreTangentCoefficients

/-!
# The first block row of the Gaussian action

The three action blocks in this row, with their sparse towers.
-/

set_option Elab.async false

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action00_0_0 : Towers :=
  precomputeCoefficients (normalizedProduct m00 (monomialTower oneLayers 0 0))

def action00_0_1 : Towers :=
  precomputeCoefficients (normalizedProduct m00 (monomialTower oneLayers 0 1))

def action00_0_2 : Towers :=
  precomputeCoefficients (normalizedProduct m00 (monomialTower oneLayers 0 2))

def action00_1_0 : Towers :=
  precomputeCoefficients (normalizedProduct m00 (monomialTower oneLayers 1 0))

def action00_1_1 : Towers :=
  precomputeCoefficients (normalizedProduct m00 (monomialTower oneLayers 1 1))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action00_1_2 : Towers :=
  precomputeCoefficients (normalizedProduct m00 (monomialTower oneLayers 1 2))

def action00_2_0 : Towers :=
  precomputeCoefficients (normalizedProduct m00 (monomialTower oneLayers 2 0))

def action00_2_1 : Towers :=
  precomputeCoefficients (normalizedProduct m00 (monomialTower oneLayers 2 1))

def action00_2_2 : Towers :=
  precomputeCoefficients (normalizedProduct m00 (monomialTower oneLayers 2 2))

def action00 : ℕ → ℕ → Towers
  | 0, 0 => action00_0_0
  | 0, 1 => action00_0_1
  | 0, 2 => action00_0_2
  | 1, 0 => action00_1_0
  | 1, 1 => action00_1_1
  | 1, 2 => action00_1_2
  | 2, 0 => action00_2_0
  | 2, 1 => action00_2_1
  | 2, 2 => action00_2_2
  | a, b => normalizeTower CycleQ2SegreGaussianTangentData.a0
      CycleQ2SegreGaussianTangentData.a1 CycleQ2SegreGaussianTangentData.b0 32
      (mulTowers CycleQ2SegreGaussianTangentData.m00 (monomialTower oneLayers a b))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action01_0_0 : Towers :=
  precomputeCoefficients (normalizedProduct m01 (monomialTower oneLayers 0 0))

def action01_0_1 : Towers :=
  precomputeCoefficients (normalizedProduct m01 (monomialTower oneLayers 0 1))

def action01_0_2 : Towers :=
  precomputeCoefficients (normalizedProduct m01 (monomialTower oneLayers 0 2))

def action01_1_0 : Towers :=
  precomputeCoefficients (normalizedProduct m01 (monomialTower oneLayers 1 0))

def action01_1_1 : Towers :=
  precomputeCoefficients (normalizedProduct m01 (monomialTower oneLayers 1 1))

def action01_1_2 : Towers :=
  precomputeCoefficients (normalizedProduct m01 (monomialTower oneLayers 1 2))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action01_2_0 : Towers :=
  precomputeCoefficients (normalizedProduct m01 (monomialTower oneLayers 2 0))

def action01_2_1 : Towers :=
  precomputeCoefficients (normalizedProduct m01 (monomialTower oneLayers 2 1))

def action01_2_2 : Towers :=
  precomputeCoefficients (normalizedProduct m01 (monomialTower oneLayers 2 2))

def action01 : ℕ → ℕ → Towers
  | 0, 0 => action01_0_0
  | 0, 1 => action01_0_1
  | 0, 2 => action01_0_2
  | 1, 0 => action01_1_0
  | 1, 1 => action01_1_1
  | 1, 2 => action01_1_2
  | 2, 0 => action01_2_0
  | 2, 1 => action01_2_1
  | 2, 2 => action01_2_2
  | a, b => normalizeTower CycleQ2SegreGaussianTangentData.a0
      CycleQ2SegreGaussianTangentData.a1 CycleQ2SegreGaussianTangentData.b0 32
      (mulTowers CycleQ2SegreGaussianTangentData.m01 (monomialTower oneLayers a b))

end CycleQ2SegreGaussianActionData
end

/- Component: continuation_3/SegreGaussianActionData.lean -/
section
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreGaussianActionData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData
def action02_0_0 : Towers :=
  precomputeCoefficients (normalizedProduct m02 (monomialTower oneLayers 0 0))

def action02_0_1 : Towers :=
  precomputeCoefficients (normalizedProduct m02 (monomialTower oneLayers 0 1))

def action02_0_2 : Towers :=
  precomputeCoefficients (normalizedProduct m02 (monomialTower oneLayers 0 2))

def action02_1_0 : Towers :=
  precomputeCoefficients (normalizedProduct m02 (monomialTower oneLayers 1 0))

def action02_1_1 : Towers :=
  precomputeCoefficients (normalizedProduct m02 (monomialTower oneLayers 1 1))

def action02_1_2 : Towers :=
  precomputeCoefficients (normalizedProduct m02 (monomialTower oneLayers 1 2))

def action02_2_0 : Towers :=
  precomputeCoefficients (normalizedProduct m02 (monomialTower oneLayers 2 0))

def action02_2_1 : Towers :=
  precomputeCoefficients (normalizedProduct m02 (monomialTower oneLayers 2 1))

def action02_2_2 : Towers :=
  precomputeCoefficients (normalizedProduct m02 (monomialTower oneLayers 2 2))

def action02 : ℕ → ℕ → Towers
  | 0, 0 => action02_0_0
  | 0, 1 => action02_0_1
  | 0, 2 => action02_0_2
  | 1, 0 => action02_1_0
  | 1, 1 => action02_1_1
  | 1, 2 => action02_1_2
  | 2, 0 => action02_2_0
  | 2, 1 => action02_2_1
  | 2, 2 => action02_2_2
  | a, b => normalizeTower CycleQ2SegreGaussianTangentData.a0
      CycleQ2SegreGaussianTangentData.a1 CycleQ2SegreGaussianTangentData.b0 32
      (mulTowers CycleQ2SegreGaussianTangentData.m02 (monomialTower oneLayers a b))

end CycleQ2SegreGaussianActionData
end
