import Proposal.ModularPolynomialBlocks

/-! Coefficients of the homogeneous three-variable polynomials in the
characteristic-109 basepoint witnesses. -/

namespace CycleQ2SegreModularBasepointData
open CycleQ2SparseModularPolynomial

/-- In total degree n and character k, write the exponents as
(0, n−c−d, c, d, 0), with c−d congruent to k modulo three.
The sparse checker orders these monomials first by d and then by c. -/
private def monomials (n k : ℕ) : List Exponent :=
  (List.range (n + 1)).flatMap fun d =>
    ((List.range (n - d + 1)).filter (fun c => c % 3 == (k + d) % 3)).map
      (fun c => (0, n - d - c, c, d, 0))

/-- Read a coefficient vector in this monomial basis, dropping zero coefficients. -/
def homogeneousCoefficients (n k : ℕ) (coeffs : List ℕ)
    (_ : coeffs.length = (monomials n k).length := by decide) : Sparse :=
  ((monomials n k).zip coeffs).filter (fun term => term.2 != 0)

end CycleQ2SegreModularBasepointData
