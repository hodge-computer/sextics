import Proposal.Primitive
import Mathlib.RingTheory.ReesAlgebra

/-! Extract L^52 and d^34 from the regularized directional norm using the
ideals (t,L) and (t−L,d) of the monic cubic algebra. -/

noncomputable section
namespace SymmetricSexticResidual.Slope
open Polynomial Matrix PolynomialEncoding.SignedExpressions
variable {R : Type*} [CommRing R]

section
private abbrev Vec (R : Type*) := Fin 3 → R
private def vol (x y z : Vec R) := (Matrix.of ![x,y,z]).det

variable (L a b c : R)

-- Replace the first basis vector by L times that vector. In this lattice
-- U is the companion endomorphism and L B is its adjugate.
private def U : Matrix (Fin 3) (Fin 3) R := !![0,0,a*L; L,0,b*L; 0,1,c]
private def B : Matrix (Fin 3) (Fin 3) R := !![-b,a,0; -c,0,a*L; 1,0,0]

private def filt (T : Matrix (Fin 3) (Fin 3) R) : ℕ → Vec R → Prop
  | 0, _ => True
  | n+1, x => ∃ y z, filt T n y ∧ filt T n z ∧ x = T *ᵥ y + L • z

private lemma filt_stable (T M : Matrix (Fin 3) (Fin 3) R) (h : M*T = T*M)
    {n : ℕ} {x : Vec R} (hx : filt L T n x) : filt L T n (M *ᵥ x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y,z,hy,hz,rfl⟩ := hx
    exact ⟨_,_,ih hy,ih hz, by rw [mulVec_add,mulVec_smul,mulVec_mulVec,h,mulVec_mulVec]⟩

private lemma vol_sum (x y z p q r : Vec R) :
    vol (x + L • p) (y + L • q) (z + L • r) =
    vol x y z + L*vol x y r + L*vol y z p + L*vol z x q +
    L^2*(vol x q r + vol y r p + vol z p q + L*vol p q r) := by
  simp [vol,det_fin_three]
  ring

private lemma vol_pair (x y z : Vec R) :
    vol (U L a b c *ᵥ x) (U L a b c *ᵥ y) z = L * vol x y (B L a b c *ᵥ z) := by
  simp [vol,det_fin_three,U,B,dotProduct,Fin.sum_univ_succ]
  ring

private lemma vol_all (x y z : Vec R) :
    vol (U L a b c *ᵥ x) (U L a b c *ᵥ y) (U L a b c *ᵥ z) = L^2 * (a * vol x y z) := by
  simp [vol,det_fin_three,U,dotProduct,Fin.sum_univ_succ]
  ring

private theorem vol_filt (n : ℕ) (x y z : Vec R)
    (hx : filt L (U L a b c) n x) (hy : filt L (U L a b c) n y)
    (hz : filt L (U L a b c) n z) : L^(2*n) ∣ vol x y z := by
  induction n generalizing x y z with
  | zero => simp
  | succ n ih =>
    obtain ⟨x,p,hx,hp,rfl⟩ := hx
    obtain ⟨y,q,hy,hq,rfl⟩ := hy
    obtain ⟨z,r,hz,hr,rfl⟩ := hz
    have hb : B L a b c * U L a b c = U L a b c * B L a b c := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U,B,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
    have hu {v : Vec R} := filt_stable L (U L a b c) (U L a b c) rfl (n := n) (x := v)
    have hv {v : Vec R} := filt_stable L (U L a b c) (B L a b c) hb (n := n) (x := v)
    rw [vol_sum,vol_all,vol_pair,vol_pair,vol_pair,Nat.mul_succ,pow_add,mul_comm (L^(2*n))]
    simp only [← mul_assoc L L,← sq,← mul_add (L^2)]
    refine mul_dvd_mul_left _ ?_
    exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (ih _ _ _ hx hy hz) _)
      (ih _ _ _ hx hy (hv hr))) (ih _ _ _ hy hz (hv hp))) (ih _ _ _ hz hx (hv hq)))
      (dvd_add (dvd_add (dvd_add (ih _ _ _ (hu hx) hq hr) (ih _ _ _ (hu hy) hr hp))
        (ih _ _ _ (hu hz) hp hq)) (dvd_mul_of_dvd_right (ih _ _ _ hp hq hr) _))
end

section
variable (z : ℕ → R) (r : Tri)
lemma rep_of (d : R) :
    rep z r (AdjoinRoot.of (rel z r) d) = d • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [← AdjoinRoot.mk_C]
  change aeval (compMat z r) (C d) = _
  rw [aeval_C,Algebra.algebraMap_eq_smul_one]

lemma rep_root :
    rep z r (AdjoinRoot.root (rel z r)) = compMat z r := by
  rw [← AdjoinRoot.mk_X]
  change aeval (compMat z r) X = _
  rw [aeval_X]

-- Coordinates of L, t−e, (t−e)² in the initial basis.
private def shiftBasis (e L : R) : Matrix (Fin 3) (Fin 3) R :=
  !![L,-e,e^2; 0,1,-2*e; 0,0,1]

variable (e L a b c : R)
private lemma filt_mem (hT : (compMat z r - e • 1) * shiftBasis e L = shiftBasis e L * U L a b c) (n : ℕ)
    (p : A z r) (hp : p ∈ (Ideal.span {AdjoinRoot.root (rel z r) - AdjoinRoot.of (rel z r) e, AdjoinRoot.of (rel z r) L}
      : Ideal (A z r))^n) (v : Vec R) :
    ∃ x, filt L (U L a b c) n x ∧ rep z r p *ᵥ shiftBasis e L *ᵥ v = shiftBasis e L *ᵥ x := by
  induction n generalizing p with
  | zero =>
    clear hp
    obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective p
    induction f using Polynomial.induction_on with
    | C d =>
      refine ⟨d • v,trivial,?_⟩
      rw [AdjoinRoot.mk_C,rep_of,smul_mulVec,one_mulVec,mulVec_smul]
    | add f g hf hg =>
      obtain ⟨x,_,hx⟩ := hf
      obtain ⟨y,_,hy⟩ := hg
      exact ⟨x+y,trivial,by rw [map_add,map_add,add_mulVec,hx,hy,mulVec_add]⟩
    | monomial n d ih =>
      obtain ⟨x,_,hx⟩ := ih
      have ht : compMat z r * shiftBasis e L = shiftBasis e L * (U L a b c + e • 1) := by
        rw [sub_mul,smul_mul_assoc,one_mul] at hT
        rw [Matrix.mul_add,mul_smul_comm,mul_one,← hT,sub_add_cancel]
      refine ⟨(U L a b c + e • 1) *ᵥ x,trivial,?_⟩
      rw [pow_succ',mul_left_comm,map_mul,map_mul,AdjoinRoot.mk_X,rep_root,
        ← mulVec_mulVec,hx,mulVec_mulVec,ht,mulVec_mulVec]
  | succ n ih =>
    rw [pow_succ',Ideal.span_insert,Ideal.sup_mul,Submodule.mem_sup] at hp
    obtain ⟨x,hx,y,hy,rfl⟩ := hp
    rw [← Ideal.span_insert] at hx hy
    obtain ⟨x',hx',rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
    obtain ⟨y',hy',rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    obtain ⟨u,hu,he⟩ := ih x' hx'
    obtain ⟨w,hw,hg⟩ := ih y' hy'
    refine ⟨_,⟨u,w,hu,hw,rfl⟩,?_⟩
    rw [map_add,map_mul,map_mul,map_sub,rep_of,rep_of,rep_root,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      he,hg,mulVec_mulVec,hT,← mulVec_mulVec,smul_mulVec,one_mulVec,mulVec_add,mulVec_smul]

/-- The norm of an element of (t−e,L)^n is divisible by L^(2n). -/
theorem norm_content [IsDomain R] (hL : L ≠ 0)
    (ha : ringEval z r.a + e*ringEval z r.b + e^2*ringEval z r.c - e^3 = a*L^2) (hb : ringEval z r.b + 2*e*ringEval z r.c - 3*e^2 = b*L) (n : ℕ)
    (p : A z r) (hp : p ∈ (Ideal.span {AdjoinRoot.root (rel z r) - AdjoinRoot.of (rel z r) e, AdjoinRoot.of (rel z r) L}
      : Ideal (A z r))^n) : L^(2*n) ∣ (rep z r p).det := by
  let c := ringEval z r.c - 3*e
  have ht : (compMat z r - e • 1) * shiftBasis e L = shiftBasis e L * U L a b c := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [compMat,shiftBasis,U,c,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,← hb] <;> ring_nf
    linear_combination ha
  choose x hx he using fun j => filt_mem z r e L a b c ht n p hp (Pi.single j 1)
  let N := (Matrix.of x)ᵀ
  have hn : rep z r p * shiftBasis e L = shiftBasis e L * N := by
    ext i j
    have h := he j
    rw [mulVec_mulVec,mulVec_single_one] at h
    exact congrFun h i
  have hd := congrArg Matrix.det hn
  rw [det_mul,det_mul,show (shiftBasis e L).det = L by simp [shiftBasis,det_fin_three],mul_comm L] at hd
  rw [mul_right_cancel₀ hL hd,show N.det = vol (x 0) (x 1) (x 2) by
    dsimp only [N]; rw [det_transpose]; simp [vol,det_fin_three]]
  exact vol_filt L a b c n _ _ _ (hx 0) (hx 1) (hx 2)
end

section
variable (u v d l s q t w : R)

def line := jet u v d (d*l) (d*l^2) (d^2*l^2) s q t w
def data : R × R :=
  let j := line u v d l s q t w
  let f := (j 1 0 0).1
  let p := polars j f (j 0 1 0).1 (j 0 0 1).1
  (p.top,p.c^2*f^6*u^2*v^5)

private lemma line_scale (x e y i j k : R) :
    line (u*x) (v*(x*e)) (d*e) (l*x) s q t w (i*y) (j*y) (k*y) =
    let p := line u v d l s q t w i j k
    (p.1*((x^3*e^2)*y),p.2.1*((x^3*e^2)*y^2),p.2.2*((x^3*e^2)*y^3)) := by
  simp [line,jet_eq,splitJet,px]
  constructor
  · ring
  constructor <;> ring

private lemma polars_scale (x e f g h : R) :
    polars (line (u*x) (v*(x*e)) (d*e) (l*x) s q t w) (f*(x^3*e^2)) (g*(x^3*e^2)) (h*(x^3*e^2)) =
    let p := polars (line u v d l s q t w) f g h
    ⟨p.a*(x^3*e^2)^3,p.b*(x^3*e^2)^3,p.c*(x^3*e^2)^3,p.d*(x^3*e^2)^4,p.e*(x^3*e^2)^4,p.f*(x^3*e^2)^4,p.g*(x^3*e^2)^4⟩ := by
  have hj := line_scale u v d l s q t w x e ((x^3*e^2))
  dsimp only [polars]
  rw [← neg_mul, ← neg_mul, ← sub_mul, ← sub_mul, ← neg_mul,
    show (0:R) = 0*(x^3*e^2) by simp]
  simp only [hj]
  simp only [zero_mul]
  ext <;> ring

private lemma data_scale (x e : R) :
    data (u*x) (v*(x*e)) (d*e) (l*x) s q t w =
    let p := data u v d l s q t w
    (p.1*(x^69*e^46),p.2*(x^43*e^29)) := by
  have hj (i j k : R) :
      (line (u*x) (v*(x*e)) (d*e) (l*x) s q t w i j k).1 =
      (line u v d l s q t w i j k).1*(x^3*e^2) := by
    simpa only [mul_one] using congrArg Prod.fst (line_scale u v d l s q t w x e 1 i j k)
  simp only [data,hj,polars_scale,Pair.top,Prod.mk.injEq]
  constructor <;> ring

private lemma data_map {S : Type*} [CommRing S] (φ : R →+* S) :
    data (φ u) (φ v) (φ d) (φ l) (φ s) (φ q) (φ t) (φ w) =
    let p := data u v d l s q t w
    (φ p.1,φ p.2) := by
  have h (i j k : R) :
      line (φ u) (φ v) (φ d) (φ l) (φ s) (φ q) (φ t) (φ w) (φ i) (φ j) (φ k) =
      let p := line u v d l s q t w i j k
      (φ p.1,φ p.2.1,φ p.2.2) := by
    simp only [line,jet_eq,splitJet,px,Matrix.cons_val,map_add,map_sub,map_neg,map_mul,
      map_pow,map_ofNat]
  simp only [data,Pair.top,polars,← map_one φ,← map_zero φ,← map_sub φ,← map_neg φ,h]
  simp only [map_add,map_mul,map_pow,map_sub,map_ofNat]

private lemma data_dvd :
    (data u v d l s q t w).2 ∣ (data u v d l s q t w).1 := by
  let j := line u v d l s q t w
  let f := (j 1 0 0).1
  let p := polars j f (j 0 1 0).1 (j 0 0 1).1
  change p.c^2*f^6*u^2*v^5 ∣ p.top
  rw [show p.c^2*f^6*u^2*v^5 = (p.c*p.c)*((f*f*f)*(f*f*f))*(u*u)*(v*v)*(v*v*v) by ring]
  exact raw_divides u v d (d*l) (d*l^2) (d^2*l^2) s q t w

/-- Apply the frame division in the Rees algebra with weights i,j on
(u,l),d and i+j on v. Extract the homogeneous part of the quotient. -/
lemma data_filtered (I : Ideal R) (i j : ℕ) (hu : u ∈ I^i) (hv : v ∈ I^(i+j))
    (hl : l ∈ I^i) (hd : d ∈ I^j) :
    ∃ p ∈ I^(26*i+17*j), (data u v d l s q t w).1 = (data u v d l s q t w).2 * p := by
  let F (a : R) {k : ℕ} (ha : a ∈ I^k) : reesAlgebra I :=
    ⟨C a * X^k, by rwa [C_mul_X_pow_eq_monomial,reesAlgebra.monomial_mem]⟩
  let G := algebraMap R (reesAlgebra I)
  obtain ⟨p,hp⟩ := data_dvd (F u hu) (F v hv) (F d hd) (F l hl) (G s) (G q) (G t) (G w)
  refine ⟨p.1.coeff (26*i+17*j),(mem_reesAlgebra_iff I _).mp p.2 (26*i+17*j),?_⟩
  let φ := (reesAlgebra I).val.toRingHom
  have h := congrArg φ hp
  have e := data_map (F u hu) (F v hv) (F d hd) (F l hl) (G s) (G q) (G t) (G w) φ
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  dsimp only at e₁ e₂
  rw [map_mul,← e₁,← e₂] at h
  have hF (a : R) {k : ℕ} (ha : a ∈ I^k) : φ (F a ha) = C a * X^k := rfl
  have hG (a : R) : φ (G a) = C a := rfl
  simp only [hF,hG] at h
  rw [pow_add X i j,data_scale (C u) (C v) (C d) (C l) (C s) (C q) (C t) (C w) (X^i) (X^j),
    data_map u v d l s q t w C] at h
  dsimp only at h
  have ep (m n : ℕ) : (X^i)^m * (X^j)^n = (X : R[X])^(m*i + n*j) := by
    rw [← pow_mul,← pow_mul,← pow_add,Nat.mul_comm i,Nat.mul_comm j]
  rw [ep,ep,show 69*i+46*j = 26*i+17*j+(43*i+29*j) by omega, mul_assoc _ _ (φ p)] at h
  have hc := congrArg (fun f : R[X] => f.coeff (26*i+17*j+(43*i+29*j))) h
  rw [coeff_C_mul,coeff_X_pow_self,mul_one,coeff_C_mul,coeff_X_pow_mul] at hc
  exact hc

end
section
variable (z : ℕ → R) (r u v : Tri)
open Lean.Grind.CommRing (Expr)
attribute [local instance] instPowExprNat_proposal

lemma frame_data (d l s q t w : A z r)
    (j : Tri → Tri → Tri → Tri × Tri × Tri)
    (he : ∀ i k m,
       (val z r (j i k m).1,val z r (j i k m).2.1,val z r (j i k m).2.2) =
       line (val z r u) (val z r v) d l s q t w (val z r i) (val z r k) (val z r m)) :
    let p := data (val z r u) (val z r v) d l s q t w
    ringEval z (frameNorm r u v j).1 = (rep z r p.1).det ∧
    ringEval z (frameNorm r u v j).2 = (rep z r p.2).det := by
  have he1 (i k m) := congrArg Prod.fst (he i k m)
  have he2 (i k m) := congrArg (fun x => x.2.1) (he i k m)
  have he3 (i k m) := congrArg (fun x => x.2.2) (he i k m)
  dsimp only at he1 he2 he3
  simp only [frameNorm,val_det,val_add,val_sub,val_neg,val_mul,val_num,Nat.cast_ofNat,
    Nat.cast_zero,Nat.cast_one,he1,he2,he3,data,polars,Pair.top,pow_two]
  refine ⟨trivial,?_⟩
  congr 2
  ring

lemma val_scalar (t : Expr) :
    val z r (scalar t) = AdjoinRoot.of (rel z r) (ringEval z t) := by
  simp [val,scalar,ringEval]

private lemma frame_content [IsDomain R] (d L s q t w : Expr) (e m : R) (i j : ℕ)
    (hm : m ≠ 0)
    (ha : ∃ a, ringEval z r.a + e*ringEval z r.b + e^2*ringEval z r.c - e^3 = a*m^2)
    (hb : ∃ b, ringEval z r.b + 2*e*ringEval z r.c - 3*e^2 = b*m)
    (hI : let f := AdjoinRoot.of (rel z r)
          let I := Ideal.span {AdjoinRoot.root (rel z r) - f e, f m}
          val z r u ∈ I^i ∧ val z r v ∈ I^(i+j) ∧
          f (ringEval z L) ∈ I^i ∧ f (ringEval z d) ∈ I^j) :
    ringEval z (frameCircuit r u v d L s q t w).2 * m^(2*(26*i+17*j)) ∣
      ringEval z (frameCircuit r u v d L s q t w).1 := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  let emb := fun i => AdjoinRoot.of (rel z r) (ringEval z i)
  have eh := frame_data z r u v (emb d) (emb L) (emb s) (emb q) (emb t) (emb w)
    (frameLine r u v d L s q t w) (by
      intro i k m
      rw [frameLine_eval]
      have hs (x : Expr) : ringEval z (x^(2:ℕ)) = ringEval z x^2 := rfl
      simp only [line,emb,val_scalar,ringEval,hs,map_mul,map_pow])
  obtain ⟨hU,hV,hl,hd⟩ := hI
  obtain ⟨p,hp,he⟩ := data_filtered (val z r u) (val z r v) (emb d) (emb L) (emb s)
    (emb q) (emb t) (emb w) _ i j hU hV hl hd
  rw [frameCircuit,eh.1,eh.2,he,map_mul,det_mul]
  exact mul_dvd_mul_left _ (norm_content z r e m a b hm ha hb _ p hp)

attribute [local instance] instAddExpr_proposal instSubExpr_proposal instMulExpr_proposal
local instance : Neg Expr := ⟨.neg⟩
local instance (n : ℕ) : OfNat Expr n := ⟨.num n⟩

/-- The leading coefficient of the cleared cubic in U. -/
def leading : Expr :=
  let s : Expr := .var 0
  let q : Expr := .var 1
  let t : Expr := .var 2
  let w : Expr := .var 3
  let n : Expr := .var 4
  let d : Expr := .var 5
  n*(d*(-28*(s-3*q)^3)+n*(-28*(t-3*w)^3))

private lemma shifted_coeffs (a b c D E n d : R) :
    let L := n*(d*a+n*b)
    let x := -(D*d*(d-n)*L^2)
    let y := -((b*(d-n)^2+c*d*(d-n)+D*d*n+E*d^2)*L)
    let z := -((d*a+2*n*b)*(d-n)+c*d*n)
    (∃ h, x+L*y+L^2*z-L^3 = h*d^2) ∧ (∃ h, y+2*L*z-3*L^2 = h*d) := by
  intro L x y z
  refine ⟨⟨-(L^2*(a+b+c+D+E)), ?_⟩, ⟨-(L*(d*(2*a+b+c+E)+n*(a+2*b+c+D))), ?_⟩⟩ <;>
    dsimp only [x,y,z,L] <;> ring

private lemma v_mem (L h n : Expr) (e m w : R)
    (he : ringEval z h*ringEval z L+ringEval z n*e =
      m * w) :
    val z r ⟨.mul h L,n,.num 0⟩ ∈ (Ideal.span {(AdjoinRoot.root (rel z r) -
      AdjoinRoot.of (rel z r) e), AdjoinRoot.of (rel z r) m}
        : Ideal (A z r)) := by
  rw [Ideal.mem_span_pair]
  let f := AdjoinRoot.of (rel z r)
  refine ⟨f (ringEval z n), f w, ?_⟩
  have hm := congrArg f he
  simp only [map_add,map_mul] at hm
  simp [val,ringEval,f] at hm ⊢
  linear_combination -hm

private lemma fiber_origin (L d n : Expr) :
    let f := AdjoinRoot.of (rel z r)
    let I := Ideal.span {AdjoinRoot.root (rel z r) - f 0, f (ringEval z L)}
    val z r ⟨.num 0,.num 1,.num 0⟩ ∈ I^1 ∧ val z r ⟨(d-n)*L,n,.num 0⟩ ∈ I^(1+0) ∧
    f (ringEval z L) ∈ I^1 ∧ f (ringEval z d) ∈ I^0 := by
  dsimp only
  simp only [Nat.add_zero,pow_one,pow_zero,Ideal.one_eq_top,Submodule.mem_top,and_true]
  refine ⟨?_,?_,Ideal.subset_span (by simp)⟩
  · simp [val,ringEval]
    exact Ideal.subset_span (by simp)
  · exact v_mem z r L (d-n) n 0 (ringEval z L) (ringEval z (d-n)) (by ring)

private lemma fiber_one (L d n : Expr) :
    let f := AdjoinRoot.of (rel z r)
    let I := Ideal.span {AdjoinRoot.root (rel z r) - f (ringEval z L), f (ringEval z d)}
    val z r ⟨.num 0,.num 1,.num 0⟩ ∈ I^0 ∧ val z r ⟨(d-n)*L,n,.num 0⟩ ∈ I^(0+1) ∧
    f (ringEval z L) ∈ I^0 ∧ f (ringEval z d) ∈ I^1 := by
  dsimp only
  simp only [Nat.zero_add,pow_one,pow_zero,Ideal.one_eq_top,Submodule.mem_top,true_and]
  refine ⟨?_,Ideal.subset_span (by simp)⟩
  exact v_mem z r L (d-n) n (ringEval z L) (ringEval z d) (ringEval z L)
    (by change (ringEval z d-ringEval z n)*_ + ringEval z n*_ = _; ring)

/-- Simultaneous cancellation of the frame norm and 52 copies of L. -/
theorem leading_exact [IsDomain R] (h : ringEval z leading ≠ 0) :
    ringEval z factors.1.2 * ringEval z leading^52 ∣ ringEval z circuit.1 := by
  have hm (x y : Expr) (e : R) (h : ringEval z y = e) :
      ∃ a, ringEval z (-(x*y)) = a * e := by
    exact ⟨-(ringEval z x),h ▸ (neg_mul (ringEval z x) e).symm⟩
  unfold circuit factors
  dsimp only
  refine frame_content z _ _ _ _ leading _ _ _ _ 0 _ 1 0 h ?_ ?_ ?_
  · simp only [zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      add_zero,sub_zero]
    exact hm _ _ _ rfl
  · simp only [mul_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,add_zero,sub_zero]
    exact hm _ _ _ rfl
  · exact fiber_origin z _ leading (.var 5) (.var 4)

/-- Move the center to U=1. Here (v,d) have degree one. -/
theorem d_exact [IsDomain R] (h : z 5 ≠ 0) :
    ringEval z factors.1.2 * z 5^34 ∣ ringEval z circuit.1 := by
  have hs (x y : Expr) : ringEval z (x-y) = ringEval z x - ringEval z y := rfl
  have hp (x : Expr) (n : ℕ) : ringEval z (x^n) = ringEval z x ^ n := rfl
  unfold circuit factors
  dsimp only
  refine frame_content z _ _ _ _ leading _ _ _ _ (ringEval z leading) _ 0 1 h ?_ ?_ ?_
  · simp only [ringEval,hp,hs,leading,Nat.cast_ofNat,Int.cast_ofNat]
    exact (shifted_coeffs _ _ _ _ _ (z 4) (z 5)).1
  · simp only [ringEval,hp,hs,leading,Nat.cast_ofNat,Int.cast_ofNat]
    exact (shifted_coeffs _ _ _ _ _ (z 4) (z 5)).2
  · exact fiber_one z _ leading (.var 5) (.var 4)

private lemma merge_powers [IsDomain R] (x y a b : R)
    (hpr : Prime y) (hn : ¬ y ∣ x) (ha : a*x^52 ∣ b) (hb : a*y^34 ∣ b) :
    a*x^52*y^34 ∣ b := by
  obtain ⟨q,rfl⟩ := ha
  by_cases h : a = 0
  · simp [h]
  rw [mul_assoc] at hb
  have hq := hpr.pow_dvd_of_dvd_mul_left 34 (fun h => hn (hpr.dvd_of_dvd_pow h))
    ((mul_dvd_mul_iff_left h).mp hb)
  exact mul_dvd_mul_left _ hq

/-- Separating the two factors before specializing d avoids any coprimality
assumption on their values. -/
theorem joint_exact [IsDomain R]
    (h : ringEval (fun i => if i = 5 then 0 else z i) leading ≠ 0) :
    ringEval z factors.1.2 * ringEval z leading^52 * z 5^34 ∣ ringEval z circuit.1 := by
  let y : ℕ → R[X] := fun i => if i = 5 then X else C (z i)
  have ev (x : R) (p : Expr) :
      eval x (ringEval y p) = ringEval (fun i => if i = 5 then x else z i) p := by
    induction p <;> simp_all [ringEval,y,apply_ite]
  have h0 : ¬ X ∣ ringEval y leading := by
    rintro ⟨a,ha⟩
    apply h
    rw [← ev,ha,eval_mul,eval_X,zero_mul]
  have hp : ringEval y leading ≠ 0 := fun he => h0 (by rw [he]; exact dvd_zero _)
  have e := merge_powers (ringEval y leading) X (ringEval y factors.1.2)
    (ringEval y circuit.1) prime_X h0 (leading_exact y hp)
    (d_exact y (by simp [y]))
  have g := map_dvd (evalRingHom (z 5)) e
  have hz : (fun i => if i = 5 then z 5 else z i) = z := by
    funext i; split <;> simp [*]
  simpa only [map_mul,map_pow,coe_evalRingHom,eval_X,ev,hz] using g
end
end SymmetricSexticResidual.Slope
