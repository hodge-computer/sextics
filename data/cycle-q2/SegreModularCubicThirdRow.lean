import Proposal.SegreModularCubicSecondRow

/-!
# The third row of the modular cubic data

The cubic coefficient towers for this row of the incidence calculation.
-/

set_option Elab.async false

/- Component: continuation_3/SegreModularCubicData2.lean -/
section
namespace CycleQ2SegreModularCubicData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData

def kq2 : Towers :=
  precomputeCoefficients (normalizedProduct k q02)

def cubic2_0 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic0 kq2)

def cubic2_1 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic1 kq2)

end CycleQ2SegreModularCubicData
end

/- Component: continuation_3/SegreModularCubicData2.lean -/
section
namespace CycleQ2SegreModularCubicData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData

def cubic2_2 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic2 kq2)

def cubic2_3 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic3 kq2)

end CycleQ2SegreModularCubicData
end

/- End of continuation partition. -/

/- Component: continuation_3/SegreModularCubicData2.lean -/
section
namespace CycleQ2SegreModularCubicData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData

def cubic2_4 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic4 kq2)

def cubic2_5 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic5 kq2)

def cubic2_6 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic6 kq2)

end CycleQ2SegreModularCubicData
end

/- Component: continuation_3/SegreModularCubicData2.lean -/
section
namespace CycleQ2SegreModularCubicData
open CycleQ2SparseGaussianPolynomial CycleQ2SegreGaussianTangentData

def cubic2_7 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic7 kq2)

def cubic2_8 : Towers :=
  precomputeCoefficients (normalizedProduct monomialCubic8 kq2)

end CycleQ2SegreModularCubicData
end

/- End of continuation partition. -/
