import Proposal.Projection

/-!
# The plane cubic of a pair of roots

Use k as transverse parameter. The coefficients H and T on the
double cover j² = k² − 4 occur in the equation and in the residue.
Primes on these functions denote differentiation with respect to k.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Plane

variable {K : Type} [Field K]

def base (a q Q p : K) := 1+a^6 + a^3/2*p + a^2/3*p*Q + (q+1/q)*Q^3
def base₁ (a Q p : K) := 6*a^5 + 3*a^2/2*p + 2*a/3*p*Q

def H (j : K) := 1/(4*j^2)
def H' (k j : K) := -k/(2*j^4)
def H'' (k j : K) := -1/(2*j^4) + 2*k^2/j^6
def T (k j : K) := k/j^3
def T' (k j : K) := 1/j^3 - 3*k^2/j^5

def curve (a q Q p k j : K) := base a q Q p - k*p^3 + H j*Q^2
def alongQ (a q Q p j : K) := a^2/3*p + 3*(q+1/q)*Q^2 + 2*H j*Q
def alongP (a Q p k : K) := a^3/2 + a^2/3*Q - 3*k*p^2
def normal (Q p k j : K) := -p^3 + H' k j*Q^2

def source (Q p k j : K) :=
  (Q*T' k j*normal Q p k j - Q*T k j*(H'' k j*Q^2)) / (normal Q p k j)^3

variable [CharZero K] {y a q Q p k j : K}

theorem dj (d : Diff K) (h : j^2 = k^2-4) (hj : j ≠ 0) : d j = k/j*d k := by
  have he := congrArg d h
  simp [Derivation.leibniz_pow,dnum _ 4] at he
  field_simp
  linear_combination he

theorem dH (d : Diff K) (h : j^2 = k^2-4) (hj : j ≠ 0) : d (H j) = H' k j*d k := by
  rw [H,H',Derivation.leibniz_div,Derivation.map_one_eq_zero,Derivation.leibniz,
    Derivation.leibniz_pow,dj d h hj,dnum _ 4]
  simp only [smul_eq_mul,nsmul_eq_mul]
  field_simp
  ring

theorem dH' (d : Diff K) (h : j^2 = k^2-4) (hj : j ≠ 0) : d (H' k j) = H'' k j*d k := by
  simp [H',H'',Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,
    dj d h hj,dnum _ 2]
  field_simp
  ring

theorem dT (d : Diff K) (h : j^2 = k^2-4) (hj : j ≠ 0) : d (T k j) = T' k j*d k := by
  simp [T,T',Derivation.leibniz_div,Derivation.leibniz_pow,dj d h hj]
  field_simp

theorem dbase (c : Chart K ![y,a,q,Q,p]) : c.D 1 (base a q Q p) = base₁ a Q p := by
  simp [base,base₁,Derivation.leibniz,Derivation.leibniz_div,Derivation.leibniz_inv,
    Derivation.leibniz_pow,dnum _ 2,dnum _ 3,c.d₁,c.d₂,c.d₃,c.d₄]
  ring

theorem dbase_ne (c : Chart K ![y,a,q,Q,p]) : base₁ a Q p ≠ 0 := by
  have ha : a ≠ 0 := c.ne 1
  have hp : p ≠ 0 := c.ne 4
  apply c.diff_ne 3
  simp [base₁,Derivation.leibniz,Derivation.leibniz_div,Derivation.leibniz_pow,
    dnum _ 2,dnum _ 3,dnum _ 6,c.d₁,c.d₃,c.d₄,ha,hp]

theorem equation (d : Diff K) (h : j^2 = k^2-4) (hj : j ≠ 0)
    (hc : curve a q Q p k j = 0) :
    base₁ a Q p*d a + Q^3*d (q+1/q) + alongQ a q Q p j*d Q +
      alongP a Q p k*d p + normal Q p k j*d k = 0 := by
  have he := congrArg d hc
  simp only [curve,base,map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,dH d h hj,dnum _ 2,dnum _ 3,Derivation.map_one_eq_zero,
    map_zero,smul_eq_mul,nsmul_eq_mul] at he
  unfold base₁ alongQ alongP normal
  simp only [map_add,Derivation.leibniz_div,Derivation.map_one_eq_zero,smul_eq_mul]
  linear_combination he

section Chart

variable (c : Chart K ![y,a,q,Q,p]) (h : j^2 = k^2-4) (hj : j ≠ 0)
  (hc : curve a q Q p k j = 0)

include c h hj hc

theorem da : base₁ a Q p + normal Q p k j * c.D 1 k = 0 := by
  have he := equation (c.D 1) h hj hc
  simpa [c.d₁,c.d₂,c.d₃,c.d₄,Derivation.leibniz_inv] using he

theorem normal_ne : normal Q p k j ≠ 0 := by
  intro hn
  apply dbase_ne c
  simpa [hn] using da c h hj hc

theorem k_ne : k ≠ 0 := by
  apply c.diff_ne 1
  intro hn
  apply dbase_ne c
  simpa [hn] using da c h hj hc

theorem dQ : c.D 3 k = -alongQ a q Q p j / normal Q p k j := by
  have he := equation (c.D 3) h hj hc
  simp [c.d₁,c.d₂,c.d₃,c.d₄,Derivation.leibniz_inv] at he
  apply (eq_div_iff (normal_ne c h hj hc)).mpr
  linear_combination he

theorem dP : c.D 4 k = -alongP a Q p k / normal Q p k j := by
  have he := equation (c.D 4) h hj hc
  simp [c.d₁,c.d₂,c.d₃,c.d₄,Derivation.leibniz_inv] at he
  apply (eq_div_iff (normal_ne c h hj hc)).mpr
  linear_combination he

theorem dq_ne : c.D 2 k ≠ 0 := by
  have he := equation (c.D 2) h hj hc
  intro e
  have h₁ : Q^3 * c.D 2 (q+1/q) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (c.ne 3)) (db_ne _ (c.self 2))
  apply h₁
  rw [c.d₁,c.d₃,c.d₄,e] at he
  simpa only [show (1 : Fin 5) ≠ 2 by decide,show (3 : Fin 5) ≠ 2 by decide,
    show (4 : Fin 5) ≠ 2 by decide,↓reduceIte,mul_zero,add_zero,zero_add] using he

theorem alongP_ne : alongP a Q p k ≠ 0 := by
  have hp : p ≠ 0 := c.ne 4
  apply c.diff_ne 2
  simp [alongP,Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_div,
    dnum _ 2,dnum _ 3,c.d₁,c.d₃,c.d₄,dq_ne c h hj hc,hp]

end Chart
end OffPaired.Plane
