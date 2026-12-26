import Proposal.DeformedEquation

noncomputable section
namespace DeformedConic
open Polynomial

abbrev K := ZMod 5
local instance conicSeed_local_1 : Fact (Nat.Prime 5) := ⟨by decide⟩
def seed : Fin 13 → K := ![1,0,2,2,2,1,1,3,3,1,4,4,3]
def parameters : Fin 3 → K := ![4,4,4]
def seedCurve : Fin 5 → Polynomial K := ![(1) + (2)*X^2,
(1)*X^1,
(4) + (2)*X^1 + (2)*X^2,
(4) + (1)*X^1 + (1)*X^2 + (3)*X^3 + (3)*X^4,
(4) + (1)*X^1 + (4)*X^2 + (4)*X^3 + (3)*X^4]
lemma curveEval_seed : curveEval parameters (RingHom.id K) seed = seedCurve := by
  funext i
  fin_cases i <;> simp [curveEval,curve,cv,cp,seed,parameters,seedCurve,map_ofNat]
lemma seed_incidence : H 1 0 seedCurve = 0 := by
  dsimp [H,seedCurve]
  ring_nf
  unfold K
  reduce_mod_char
lemma seed_equations (i : Fin 13) :
    MvPolynomial.eval₂Hom (RingHom.id K) seed (equations 1 0 parameters i)=0 := by
  rw [equations_eval,curveEval_seed]
  simpa using congrArg (fun p : Polynomial K => p.coeff i.val) seed_incidence

def expandedGradient : Fin 5 → Polynomial K := ![(3) + (3)*X^1 + (2)*X^2 + (1)*X^4 + (2)*X^5 + (1)*X^7 + (2)*X^8 + (4)*X^9,
(2) + (4)*X^1 + (2)*X^2 + (3)*X^5 + (2)*X^6 + (4)*X^7 + (2)*X^8 + (3)*X^9 + (3)*X^10,
(1) + (3)*X^10,
(2)*X^2 + (2)*X^3 + (1)*X^4 + (3)*X^5 + (3)*X^7,
(1) + (2)*X^1 + (1)*X^2 + (2)*X^3 + (2)*X^6 + (3)*X^7 + (4)*X^8]
lemma seed_gradient : gradient (1 : Polynomial K) 0 seedCurve = expandedGradient := by
  funext i
  fin_cases i <;> dsimp [gradient,seedCurve,expandedGradient]
  all_goals unfold K
  all_goals (ring_nf; reduce_mod_char)
  all_goals (ring_nf; reduce_mod_char)

#print axioms seed_incidence
#print axioms seed_gradient
end DeformedConic
