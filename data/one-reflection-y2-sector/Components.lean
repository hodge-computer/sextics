import Proposal.TableWeights
import Proposal.Descent

/-!
The four cleared frame coefficients. The radial coefficient is
−vI/(R²L) = vI/(gL), with the extra g removed after taking the trace.

Prepared with OpenAI ChatGPT assistance.
-/
noncomputable section
namespace Reflection408
open HodgeComputer MvPolynomial

def scaled (v : K → K) (r : K) : K := -(φ (X 5)*φ (X 0)^6)/24 * v r
def vJ := scaled (vNC φ)
def vB := scaled (vNB φ)
def vT := scaled (vND φ)

def vI (r : K) : K :=
  let x := φ (X 0)
  let y := φ (X 1)
  let A := φ (X 3)*φ (X 4)
  let t := φ (X 5);
  -(-t*x^3*A*vH φ r/2 - t*x^6*vNA φ r/24 + (3*r*y^2+x^3*A/2)*vJ r +
    x^3*A*y/2*vB r + (r^2 - r*y^3 - x^3*A*y/4)*vT r)/3

end Reflection408
