import Proposal.Tables
import HodgeComputer.Constructions.Explicit.Sextic

noncomputable section
namespace Contact
open PolynomialEncoding.SignedExpressions

@[ext] structure Point (R : Type*) where
  s : R
  t : R
  r : R
  c : R
  d : R

variable {R : Type*} [CommRing R]

def Point.scale (p : Point R) (u : R) : Point R :=
  ⟨u^2*p.s,u^2*p.t,u^2*p.r,u*p.c,u*p.d⟩

def Point.map {A : Type*} [CommRing A] (p : Point R) (φ : R →+* A) : Point A :=
  ⟨φ p.s,φ p.t,φ p.r,φ p.c,φ p.d⟩

def term (p : Point R) (w : Weight) (r : Row) : R :=
  (r.coeff : R) * (w r : R) * p.s^r.i * p.t^r.j * p.r^r.k * p.c^r.l * p.d^r.m

def poly (p : Point R) (t : Table) (w : Weight := one) : R :=
  (t.map fun a => ((rows a.2).map (term p w)).sum).sum

theorem poly_map {A : Type*} [CommRing A] (φ : R →+* A) (p : Point R) (t : Table)
    (w : Weight) : φ (poly p t w) = poly (p.map φ) t w := by
  simp [poly,map_list_sum,term,Point.map,Function.comp_def]
  rfl

theorem scalar_sum (a : R) (t : List R) : a * t.sum = (t.map fun u => a*u).sum := by
  induction t <;> simp_all [mul_add]

theorem poly_scale (p : Point R) (t : Table) (w : Weight) (d b : ℕ)
    (h : graded d b t = true) (u : R) : poly (p.scale u) t w = u^d * poly p t w := by
  simp only [graded,List.all_eq_true] at h
  unfold poly
  rw [scalar_sum]
  congr 1
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  rintro ⟨n,rs⟩ hn
  rw [scalar_sum]
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro r hr
  obtain ⟨⟨k,z⟩,hz,hr⟩ := List.mem_flatMap.mp hr
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← (h _ hn _ hz _ hr).2.1]
  simp only [term,Point.scale,mul_pow,pow_add,pow_mul]
  ring

def pointValue (t : Table) : ℤ :=
  (t.map fun a => ((rows a.2).map fun r =>
    if r.j+r.k+r.m = 0 then r.coeff * (2:ℤ)^r.i else 0).sum).sum

theorem point_eval (t : Table) : poly (⟨2,0,0,1,0⟩ : Point R) t = (pointValue t : R) := by
  simp only [poly,pointValue,Int.cast_list_sum,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  rintro ⟨n,rs⟩ _
  congr 1
  apply List.map_congr_left
  intro r _
  by_cases hj : r.j = 0 <;> by_cases hk : r.k = 0 <;> by_cases hm : r.m = 0 <;>
    simp [term,one,hj,hk,hm,zero_pow]

def chartPoint (s t r c : R) : Point R := ⟨s,t*c,r*c,c,1⟩
def vars (s t r c : R) : ℕ → R := fun | 0 => s | 1 => t | 2 => r | _ => c^2

private theorem inner_eval (s t r c : R) (w : Weight) (b n k : ℕ) (rs : List Row)
    (h : ∀ z ∈ rs, z.k = k ∧ z.j+z.k+z.l = 2*n+b) :
    (rs.map (term (chartPoint s t r c) w)).sum =
      c^b*((c^2)^n * (r^k * ringEval (vars s t r c) (inner w rs))) := by
  induction rs with
  | nil => simp [inner,ringEval]
  | cons z zs ih =>
    simp only [List.forall_mem_cons] at h
    simp only [inner,ringEval,mul_add,ih h.2,List.map_cons,List.sum_cons]
    congr 1
    simp only [term,chartPoint,mul_pow,vars,one_pow,mul_one,Int.cast_mul,Int.cast_natCast]
    have hv := congrArg (fun j => c^j) h.1.2
    simp only [pow_add,pow_mul] at hv
    rw [h.1.1] at hv ⊢
    linear_combination (z.coeff:R)*(w z:R)*s^z.i*t^z.j*r^k*hv

private theorem block_eval (s t r c : R) (w : Weight) (b n : ℕ) (g : Group)
    (h : ∀ a ∈ g, ∀ z ∈ a.2, z.k = a.1 ∧ z.j+z.k+z.l = 2*n+b) :
    ((rows g).map (term (chartPoint s t r c) w)).sum =
      c^b*((c^2)^n * ringEval (vars s t r c) (blockExpr w g)) := by
  induction g with
  | nil => simp [blockExpr,ringEval,rows]
  | cons a g ih =>
    rcases a with ⟨k,zs⟩
    simp only [List.forall_mem_cons] at h
    specialize ih h.2
    simp only [rows,List.flatMap_cons,List.map_append,List.sum_append] at ih ⊢
    rw [inner_eval s t r c w b n k zs h.1,ih]
    simp [blockExpr,ringEval,vars,mul_add]

theorem chart_eval (s t r c : R) (w : Weight) (a : Table) (d b : ℕ) (h : graded d b a = true) :
    poly (chartPoint s t r c) a w = c^b*ringEval (vars s t r c) (chart w a) := by
  induction a with
  | nil => simp [chart,ringEval,poly]
  | cons u a ih =>
    rcases u with ⟨n,rs⟩
    simp only [graded,List.all_cons,Bool.and_eq_true] at h
    specialize ih h.2
    simp only [List.all_eq_true] at h
    simp only [poly,List.map_cons,List.sum_cons] at ih ⊢
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [block_eval s t r c w b n rs (fun u hu z hz =>
      ⟨(h.1 u hu z hz).1, (h.1 u hu z hz).2.2⟩),ih]
    simp [chart,ringEval,vars,mul_add]

structure Data where
  D : Table
  X : Table
  Y : Table
  Z : Table
  hD : graded 42 0 D = true
  hX : graded 40 1 X = true
  hY : graded 40 0 Y = true
  hZ : graded 38 1 Z = true
  hp : pointValue D = 2220967984329916416
  dir : packing.Certifies (along X Y Z) (rhs D)
  div : packing.Certifies (defect D X Y Z) (.num 0)

def fs (p : Point R) := 42*p.s^2 + 7*p.t^2 + 280*(p.r^2+p.r*p.c*p.d+p.c^2*p.d^2)
def ft (p : Point R) := 14*p.s*p.t + 20*p.r*(p.c^2+2*p.d^2)
def fz (p : Point R) := 280*p.s*(p.r*p.c*p.d+2*p.c^2*p.d^2)
  +20*p.t*p.r*(p.c^2+2*p.d^2)+336*(p.c^6+p.d^6)

variable (f : Data)

def Equation (p : Point R) : Prop :=
  poly p f.X * fs p + poly p f.Y * ft p + poly p f.Z * fz p = 42*p.t*poly p f.D

def Cancellation (p : Point R) : Prop :=
  poly p f.D * (2*p.t*poly p f.X Row.i + 2*p.s*poly p f.Y Row.j +
    p.s*p.t*poly p f.Z (fun r => e r + 2)) =
    2*p.t*(poly p f.X*poly p f.D Row.i) + 2*p.s*(poly p f.Y*poly p f.D Row.j) +
      p.s*p.t*(poly p f.Z*poly p f.D e)

theorem on_chart (s t r c : R) : Equation f (chartPoint s t r c) ∧ Cancellation f (chartPoint s t r c) := by
  have a := f.dir.sound (vars s t r c)
  have b := f.div.sound (vars s t r c)
  simp only [Equation,Cancellation,chart_eval _ _ _ _ _ _ _ _ f.hX,
    chart_eval _ _ _ _ _ _ _ _ f.hY,chart_eval _ _ _ _ _ _ _ _ f.hD,
    chart_eval _ _ _ _ _ _ _ _ f.hZ]
  simp only [fs,ft,fz,chartPoint]
  simp only [along,rhs,defect,ringEval,Int.cast_ofNat,Int.cast_one,vars] at a b
  constructor
  · linear_combination c*a
  · linear_combination b

theorem scaled_equations (p : Point R) (h : Equation f p ∧ Cancellation f p) (u : R) :
    Equation f (p.scale u) ∧ Cancellation f (p.scale u) := by
  obtain ⟨a,b⟩ := h
  unfold Equation at a ⊢
  unfold Cancellation at b ⊢
  simp only [poly_scale _ _ _ _ _ f.hD, poly_scale _ _ _ _ _ f.hX, poly_scale _ _ _ _ _ f.hY,
    poly_scale _ _ _ _ _ f.hZ]
  simp only [fs,ft,fz,Point.scale] at a ⊢
  constructor
  · linear_combination u^44*a
  · linear_combination u^84*b

theorem equations [IsDomain R] (p : Point R) (hc : p.c ≠ 0) (hd : p.d ≠ 0) :
    Equation f p ∧ Cancellation f p := by
  let φ := algebraMap R (FractionRing R)
  have hi : Function.Injective φ := IsFractionRing.injective R _
  let q := p.map φ
  have hm : q.c ≠ 0 := by simpa [q,Point.map] using hi.ne hc
  have hn : q.d ≠ 0 := by simpa [q,Point.map] using hi.ne hd
  let v := chartPoint (q.s/q.d^2) (q.t/(q.c*q.d)) (q.r/(q.c*q.d)) (q.c/q.d)
  have he : v.scale q.d = q := by
    ext <;> simp [Point.scale,v,chartPoint] <;> field_simp
  have hz := scaled_equations f v (on_chart f _ _ _ _) q.d
  rw [he] at hz
  obtain ⟨a,b⟩ := hz
  unfold Equation at a ⊢
  unfold Cancellation at b ⊢
  constructor
  · apply hi
    simp only [fs,ft,fz,map_add,map_mul,map_ofNat,map_pow,poly_map]
    exact a
  · apply hi
    simp only [map_add,map_mul,map_ofNat,poly_map]
    exact b

end Contact
