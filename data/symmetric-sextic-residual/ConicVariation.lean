import Proposal.ThreeConics

/-! Vary the marked point on the conic while keeping the ratio of
the discriminants fixed as an independent parameter. This computes the
sum of the three horizontal divergences without a double-pole formula. -/
noncomputable section
namespace SymmetricSexticResidual.ThreeConics.Data
open TrivSqZeroExt

variable {K : Type*} [Field K]

private def jet (a b : K) : DualNumber K := ⟨a,b⟩
private def fix (a : K) := jet a 0

private theorem jet_mul (a b c d : K) :
    jet a b * jet c d = jet (a*c) (a*d+b*c) := by
  apply TrivSqZeroExt.ext
  · rfl
  · rw [DualNumber.snd_mul]; rfl

omit [Field K] in
private theorem jet_fst (x y : K) : (jet x y).fst = x := rfl
omit [Field K] in
private theorem jet_snd (x y : K) : (jet x y).snd = y := rfl

private theorem jet_unit (a : DualNumber K) (h : a.fst ≠ 0) : IsUnit a :=
  isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)

variable (p : Data K)

/-- Motion with velocity δ = Sx ∂y − Ty ∂x. -/
private def motion : Data (DualNumber K) :=
  ⟨fix p.S,fix p.T,jet p.x (-p.T*p.y),jet p.y (p.S*p.x),fix p.R₀,fix p.N,fix p.k⟩

def dd := p.k*(-p.T*p.y*p.β+p.S*p.x^2) - p.S*p.x*p.α + p.T*p.y^2
def dγ := p.S*p.T*(p.k*p.x*(p.β+p.y)-p.y*(p.α+p.x))
def speed (t : K) := 2*p.S*p.T*p.d*t*(1+t)*p.V t/p.g' t
def logUV (t : K) := (p.V t+p.k*(1+t))/(2*((1+t)*p.V t))
def B (X Y : K) := p.target X Y (p.k-1)⁻¹ (p.γ/p.P)
def dB (X Y : K) := -p.T*p.y*(Y-p.y)-p.α*p.S*p.x+p.k*p.S*p.x*X -
    p.dγ/p.P*X*Y + p.dd*(p.k-1)⁻¹
def term (X Y t : K) := p.j t * p.m X Y t / (t^2*(1+t)*p.V t*p.g' t)
def horizontal (X Y t : K) := -(4*p.S*p.T*p.j t/t)/(p.g' t)^2 *
  (p.m' X Y t+p.m X Y t*(p.logUV t - p.g'' t / p.g' t))

theorem gram {R : Type*} [CommRing R] (q : Data R) (t : R) :
    q.j t * q.j t = (q.V t*q.S*q.x^2+(1+t)*q.T*q.y^2)*q.h t -
      q.S*q.T*(1+t)*q.V t*t^2*q.d^2 := by
  unfold j h d l n
  ring

private theorem motion_d : p.motion.d = jet p.d p.dd := by
  apply TrivSqZeroExt.ext <;>
    simp only [motion,fix,d,dd,α,β,sq,fst_sub,fst_mul,jet_fst,snd_sub,DualNumber.snd_mul,
      jet_snd]
  ring

private theorem motion_h (t z : K) :
    p.motion.h (jet t z) =
      jet (p.h t) (2*p.S*p.T*p.d*t*(1+t)*p.V t - p.g' t*z) := by
  apply TrivSqZeroExt.ext <;>
    simp only [motion,fix,h,l,n,V,g',h₁,h₂,h₃,γ,d,α,β,sq,jet_fst,jet_snd,
      fst_add,fst_sub,fst_mul,fst_one,snd_add,snd_sub,DualNumber.snd_mul,snd_one]
  ring

private theorem motion_g' (t z : K) :
    p.motion.g' (jet t z) = jet (p.g' t)
      (p.g'' t*z-2*p.S*p.T*p.d*((1+t)*p.V t + t*(p.V t+p.k*(1+t)))) := by
  apply TrivSqZeroExt.ext <;>
    simp only [motion,fix,V,g',g'',h₁,h₂,h₃,γ,d,α,β,sq,jet_fst,jet_snd,
      fst_add,fst_sub,fst_neg,fst_mul,fst_one,snd_add,snd_sub,snd_neg,
      DualNumber.snd_mul,snd_one,show (2 : DualNumber K) = 1+1 by norm_num,
      show (3 : DualNumber K) = 1+1+1 by norm_num] <;> ring

private theorem motion_m (X Y t z : K) :
    p.motion.m (fix X) (fix Y) (jet t z) = jet (p.m X Y t) (p.m' X Y t*z) := by
  apply TrivSqZeroExt.ext <;>
    simp only [motion,fix,m,m',V,jet_fst,jet_snd,fst_add,fst_sub,fst_mul,
      fst_one,snd_add,snd_sub,DualNumber.snd_mul,snd_one]
  ring

private theorem moving_root (t : K) (hh : p.h t = 0) (hg : p.g' t ≠ 0) :
    p.motion.h (jet t (p.speed t)) = 0 := by
  rw [motion_h,hh,speed, mul_div_cancel₀ _ hg,sub_self]
  rfl

theorem j_ne (t : K) (hh : p.h t = 0)
    (hs : p.S ≠ 0) (hT : p.T ≠ 0) (hd : p.d ≠ 0)
    (ht : t ≠ 0) (hu : 1+t ≠ 0) (hv : p.V t ≠ 0) : p.j t ≠ 0 := by
  have h := gram p t
  rw [hh,mul_zero,zero_sub] at h
  apply left_ne_zero_of_mul (b := p.j t)
  rw [h]
  exact neg_ne_zero.mpr (by repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption)

variable [CharZero K]

private theorem motion_j (t : K) (hh : p.h t = 0) (hg : p.g' t ≠ 0)
    (hd : p.d ≠ 0) (ht : t ≠ 0) (hu : 1+t ≠ 0) (hv : p.V t ≠ 0) (hj : p.j t ≠ 0) :
    p.motion.j (jet t (p.speed t)) = jet (p.j t)
      (p.j t*(p.speed t/t+p.dd/p.d+p.speed t*p.logUV t)) := by
  have h := gram p t
  rw [hh,mul_zero,zero_sub] at h
  have h' := gram p.motion (jet t (p.speed t))
  rw [moving_root _ _ hh hg,mul_zero,zero_sub,motion_d] at h'
  have hf : (p.motion.j (jet t (p.speed t))).fst = p.j t := by
    simp only [motion,fix,j,l,n,V,α,β,fst_add,fst_sub,fst_mul,fst_one,jet_fst]
  apply TrivSqZeroExt.ext hf
  have eq := congrArg TrivSqZeroExt.snd h'
  have hm : p.motion.V (jet t (p.speed t)) = jet (p.V t) (p.k*p.speed t) := by
    apply TrivSqZeroExt.ext <;> simp [V,motion,fix,jet_fst,jet_snd]
  rw [hm] at eq
  have hs : p.motion.S = fix p.S := rfl
  have hT : p.motion.T = fix p.T := rfl
  simp only [hs,hT,fix, sq,snd_neg,DualNumber.snd_mul,hf,fst_mul,snd_add,fst_add,
    jet_snd,jet_fst,fst_one,snd_one] at eq
  rw [jet_snd]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) hj)
  generalize p.speed t = z at *
  rw [show 2*p.j t*(p.j t*(z/t+p.dd/p.d+z*p.logUV t)) =
      2*(p.j t*p.j t)*(z/t+p.dd/p.d+z*p.logUV t) by ring, h]
  unfold logUV
  convert eq using 1
  · ring
  · field_simp
    ring

private theorem rate (r u v k f g z m n j d a b : K)
    (hr : r ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hf : f ≠ 0) (hd : d ≠ 0)
    (hz : z = 2*a*d*r*u*v/f) :
    jet j (j*(z/r+b/d+z*((v+k*u)/(2*(u*v))))) * jet m (n*z) =
      (jet r z)^2*jet u z*jet v (k*z)*
        jet f (g*z-2*a*d*(u*v+r*(v+k*u))) *
        jet (j*m/(r^2*u*v*f))
          (j*m/(r^2*u*v*f)*(b/d) -
            d/2*(-(4*a*j/r)/f^2*(n+m*((v+k*u)/(2*(u*v))-g/f)))) := by
  subst z
  apply TrivSqZeroExt.ext <;>
    simp only [sq,jet_mul,jet_fst,jet_snd] <;> field_simp
  ring

private theorem term_jet (X Y t : K) (hh : p.h t = 0) (hg : p.g' t ≠ 0)
    (hd : p.d ≠ 0) (ht : t ≠ 0) (hu : 1+t ≠ 0) (hv : p.V t ≠ 0) (hj : p.j t ≠ 0) :
    let z := jet t (p.speed t)
    p.motion.j z * p.motion.m (fix X) (fix Y) z =
      z^2 * (1+z)*p.motion.V z*p.motion.g' z*
        jet (p.term X Y t) (p.term X Y t*(p.dd/p.d) - p.d/2*p.horizontal X Y t) := by
  let z := p.speed t
  have e₁ : 1+jet t z = jet (1+t) z := by
    apply TrivSqZeroExt.ext <;> simp [jet_fst,jet_snd]
  have e₂ : p.motion.V (jet t z) = jet (p.V t) (p.k*z) := by
    apply TrivSqZeroExt.ext <;> simp [V,motion,fix,jet_fst,jet_snd]
  dsimp only
  rw [motion_j _ _ hh hg hd ht hu hv hj,motion_m,motion_g',e₁,e₂]
  unfold term horizontal logUV
  rw [show 4*p.S*p.T = 4*(p.S*p.T) by ring, show 2*p.S*p.T = 2*(p.S*p.T) by ring]
  apply rate _ _ _ _ _ _ _ _ _ _ _ _ _ ht hu hv hg hd
  unfold speed
  ring

private theorem vary_target (X Y : K) :
    p.motion.target (fix X) (fix Y) (fix (p.k-1)⁻¹) (jet (p.γ/p.P) (p.dγ/p.P)) =
      jet (p.B X Y) (p.dB X Y) := by
  unfold B target
  rw [motion_d]
  apply TrivSqZeroExt.ext <;>
    simp only [motion,fix,α,β,dB,fst_add,fst_sub,fst_mul,jet_fst,snd_add,snd_sub,
      DualNumber.snd_mul,jet_snd]
  ring

omit [CharZero K] in
private theorem vary_ratio (hp : p.P ≠ 0) :
    p.motion.P*jet (p.γ/p.P) (p.dγ/p.P) = p.motion.γ := by
  have e : p.motion.P = fix p.P := by
    apply TrivSqZeroExt.ext <;>
      simp only [motion,fix,P,sq,fst_add,fst_mul,jet_fst,snd_add,DualNumber.snd_mul,jet_snd]
    ring
  rw [e,fix,jet_mul,mul_div_cancel₀ _ hp,mul_div_cancel₀ _ hp,zero_mul,add_zero]
  apply TrivSqZeroExt.ext <;>
    simp only [motion,fix,γ,dγ,α,β,fst_add,fst_sub,fst_mul,jet_fst,snd_add,snd_sub,
      DualNumber.snd_mul,jet_snd]
  ring

/-- The ordinary sum gives the k-component, and the infinitesimal one
gives exactly the horizontal part of the divergence in (Z,k) coordinates. -/
theorem variation (X Y : K) (r : Fin 3 → K)
    (hs : p.S ≠ 0) (hT : p.T ≠ 0) (hd : p.d ≠ 0) (hp : p.P ≠ 0) (hk : p.k ≠ 1)
    (hr : ∀ i, p.h (r i) = 0) (hdis : Function.Injective r)
    (hg : ∀ i, p.g' (r i) ≠ 0) (ht : ∀ i, r i ≠ 0)
    (hu : ∀ i, 1+r i ≠ 0) (hv : ∀ i, p.V (r i) ≠ 0) :
    (∑ i, p.term X Y (r i)) = p.B X Y ∧
    (∑ i, p.horizontal X Y (r i)) =
      -2 * (p.dB X Y / p.d - p.B X Y * p.dd / p.d^2) := by
  have he : (p.motion.k-1)*fix (p.k-1)⁻¹ = 1 := by
    apply TrivSqZeroExt.ext <;>
      simp [motion,fix,jet_snd,jet_fst,sub_ne_zero.mpr hk]
  let z (i : Fin 3) := jet (r i) (p.speed (r i))
  let b (i : Fin 3) := jet (p.term X Y (r i))
      (p.term X Y (r i)*(p.dd/p.d) - p.d/2*p.horizontal X Y (r i))
  have h := p.motion.residues (fix X) (fix Y) _ _ he (p.vary_ratio hp) z b
    (fun i => p.moving_root _ (hr i) (hg i))
    (fun i j h => jet_unit _ (by
      rw [fst_sub]; exact sub_ne_zero.mpr (hdis.ne h)))
    (fun i => jet_unit _ (by unfold z; rw [motion_g']; exact hg i))
    (fun i => jet_unit _ (by
      simp only [motion,fix,V,sq,fst_mul,fst_add,fst_one,jet_fst,z]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ht i) (ht i)) (hu i)) (hv i)))
    (fun i => p.term_jet X Y _ (hr i) (hg i) hd (ht i) (hu i) (hv i)
      (p.j_ne _ (hr i) hs hT hd (ht i) (hu i) (hv i)))
  rw [vary_target] at h
  have h₁ := congrArg TrivSqZeroExt.fst h
  have h₂ := congrArg TrivSqZeroExt.snd h
  simp only [fst_sum,jet_fst,b] at h₁
  simp only [snd_sum,b,jet_snd,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,h₁] at h₂
  refine ⟨h₁,?_⟩
  rw [← h₂]
  field_simp
  ring

end SymmetricSexticResidual.ThreeConics.Data
