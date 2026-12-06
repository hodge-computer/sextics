import Proposal.SegreModularBasepoint

/-!
# The first row of the modular cubic data

The cubic coefficient towers for this row of the incidence calculation.
-/

set_option Elab.async false

/- Component: continuation_3/SegreModularCubicData0.lean -/
section
namespace CycleQ2SegreModularCubicData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData

def kq0 : Towers :=
  precomputeCoefficients (normalizedProduct k q00)

def cubic0_0 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic0 kq0)

def cubic0_1 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic1 kq0)

def cubic0_2 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic2 kq0)

def cubic0_3 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic3 kq0)

end CycleQ2SegreModularCubicData
end

/- Component: continuation_3/SegreModularCubicData0.lean -/
section
namespace CycleQ2SegreModularCubicData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData

def cubic0_4 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic4 kq0)

def cubic0_5 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic5 kq0)

def cubic0_6 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic6 kq0)

def cubic0_7 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic7 kq0)

end CycleQ2SegreModularCubicData
end

/- Component: continuation_3/SegreModularCubicData0.lean -/
section
namespace CycleQ2SegreModularCubicData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData

def cubic0_8 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic8 kq0)

end CycleQ2SegreModularCubicData
end
