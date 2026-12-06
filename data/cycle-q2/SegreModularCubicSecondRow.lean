import Proposal.SegreModularCubicFirstRow

/-!
# The second row of the modular cubic data

The cubic coefficient towers for this row of the incidence calculation.
-/

set_option Elab.async false

/- Component: continuation_3/SegreModularCubicData1.lean -/
section
namespace CycleQ2SegreModularCubicData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData

def kq1 : Towers :=
  precomputeCoefficients (normalizedProduct k q01)

def cubic1_0 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic0 kq1)

def cubic1_1 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic1 kq1)

def cubic1_2 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic2 kq1)

end CycleQ2SegreModularCubicData
end

/- Component: continuation_3/SegreModularCubicData1.lean -/
section
namespace CycleQ2SegreModularCubicData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData

def cubic1_3 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic3 kq1)

def cubic1_4 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic4 kq1)

def cubic1_5 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic5 kq1)

def cubic1_6 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic6 kq1)

end CycleQ2SegreModularCubicData
end

/- Component: continuation_3/SegreModularCubicData1.lean -/
section
namespace CycleQ2SegreModularCubicData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData

def cubic1_7 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic7 kq1)

def cubic1_8 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic8 kq1)

end CycleQ2SegreModularCubicData
end
