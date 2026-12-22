import Proposal.Resultant
import HodgeComputer.Constructions.Explicit.Sextic

/-!
# The three-variable lift in symmetric coordinates

The two cubic equations simplify after freezing U. Write
  M = c² + ζ² d², N = ζ c d, J = x³y a b, L = a⁶ + b⁶, K = ζ² a³ b.
Their weights are 1,1,3,3,2. The Kronecker checks are on M=1.
-/

noncomputable section
namespace Endpoint
open PolynomialEncoding.SignedExpressions

@[ext] structure Coord (R : Type*) where
  m : R
  n : R
  j : R
  l : R
  k : R

variable {R : Type*} [CommRing R]

def Coord.scale (p : Coord R) (u : R) : Coord R :=
  ⟨u*p.m,u*p.n,u^3*p.j,u^3*p.l,u^2*p.k⟩

def Coord.map {A : Type*} [CommRing A] (φ : R →+* A) (p : Coord R) : Coord A :=
  ⟨φ p.m, φ p.n, φ p.j, φ p.l, φ p.k⟩

def term (p : Coord R) (w : Weight) (n : ℕ) (r : Row) : R :=
  (r.c : R) * (w n r : R) * p.m^r.m * p.n^n * p.j^r.j * p.l^r.l * p.k^r.k

def poly (p : Coord R) (t : Table) (w : Weight := one) : R :=
  (t.map fun a => (a.2.map fun r => term p w a.1 r).sum).sum

theorem poly_map {A : Type*} [CommRing A] (φ : R →+* A) (p : Coord R) (t : Table)
    (w : Weight) : φ (poly p t w) = poly (p.map φ) t w := by
  simp [poly, map_list_sum, term, Coord.map, Function.comp_def]

private theorem scalar_sum (a : R) (t : List R) : a * t.sum = (t.map fun u => a*u).sum := by
  induction t <;> simp_all [mul_add]

theorem poly_scale (p : Coord R) (t : Table) (w : Weight) (d : ℕ) (h : graded d t = true)
    (u : R) : poly (p.scale u) t w = u^d * poly p t w := by
  simp only [graded, List.all_eq_true, decide_eq_true_eq] at h
  unfold poly
  rw [scalar_sum]
  congr 1
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  rintro ⟨n,rs⟩ hn
  rw [scalar_sum]
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [← h _ hn _ hr]
  simp only [term, Coord.scale, mul_pow, pow_add, pow_mul]
  ring

private theorem block_eval (p : Coord R) (hp : p.m = 1) (n : ℕ) (w : Weight)
    (rs : List Row) :
    p.n^n * ringEval (fun | 0 => p.l | 1 => p.j | 2 => p.k | _ => p.n)
      (blockExpr n w rs) = (rs.map (term p w n)).sum := by
  induction rs with
  | nil => simp [blockExpr,ringEval]
  | cons r rs ih =>
    simp only [blockExpr, ringEval, mul_add, ih, List.map_cons, List.sum_cons]
    simp only [term, hp, one_pow, Int.cast_mul, Int.cast_natCast]
    ring

theorem chart_eval (p : Coord R) (hp : p.m = 1) (w : Weight) (t : Table) :
    ringEval (fun | 0 => p.l | 1 => p.j | 2 => p.k | _ => p.n)
      (chart w t) = poly p t w := by
  induction t with
  | nil => simp [chart,ringEval,poly]
  | cons a t ih =>
    rcases a with ⟨n,rs⟩
    simp only [chart,ringEval,block_eval p hp,ih]
    simp [poly]

theorem point_eval (t : Table) : poly (⟨1,0,0,1,0⟩ : Coord R) t = (pointValue t : R) := by
  simp only [poly,pointValue,Int.cast_list_sum,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  rintro ⟨n,rs⟩ _
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, Int.cast_list_sum, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro r _
    by_cases hk : r.k = 0 <;> by_cases hj : r.j = 0 <;>
      simp [term,one,hk,hj,zero_pow]
  · simp [term,hn,zero_pow]

variable (d : Data)

def Equation (p : Coord R) : Prop :=
  poly p d.X * (p.j + 3*p.l + 2*p.k*p.n) +
  poly p d.Y * (3*p.m^2 - 3*p.n^2) +
  poly p d.Z * (p.k-6*p.m*p.n) = poly p d.D

def Cancellation (p : Coord R) : Prop :=
  poly p d.D * (p.n * (3*poly p d.X*p.m + poly p d.X ab*p.m + poly p d.Y cm) + p.m*poly p d.Z cn) =
  p.n*(poly p d.X * poly p d.D ab*p.m + poly p d.Y*poly p d.D cm) +
    p.m*poly p d.Z*poly p d.D cn

theorem on_chart (p : Coord R) (hp : p.m = 1) : Equation d p ∧ Cancellation d p := by
  have a := d.direction (fun | 0 => p.l | 1 => p.j | 2 => p.k | _ => p.n)
  have b := d.divergence (fun | 0 => p.l | 1 => p.j | 2 => p.k | _ => p.n)
  simp only [along, defect, ringEval, chart_eval p hp, Int.cast_ofNat, sub_eq_zero] at a b
  constructor
  · unfold Equation
    rw [hp]
    linear_combination a
  · unfold Cancellation
    rw [hp]
    linear_combination b

theorem scaled_equations (p : Coord R) (u : R) (hp : p.m = 1) :
    Equation d (p.scale u) ∧ Cancellation d (p.scale u) := by
  obtain ⟨a,b⟩ := on_chart d p hp
  unfold Equation at a ⊢
  unfold Cancellation at b ⊢
  simp only [poly_scale _ _ _ _ d.hD,poly_scale _ _ _ _ d.hX,poly_scale _ _ _ _ d.hY,
    poly_scale _ _ _ _ d.hZ]
  simp only [Coord.scale]
  constructor
  · linear_combination u^21 * a
  · linear_combination u^41 * b

theorem equations [IsDomain R] (p : Coord R) (hp : p.m ≠ 0) :
    Equation d p ∧ Cancellation d p := by
  let φ := algebraMap R (FractionRing R)
  have hi : Function.Injective φ := IsFractionRing.injective R _
  let q := p.map φ
  have hm : q.m ≠ 0 := by simpa [q,Coord.map] using hi.ne hp
  have h : (q.scale q.m⁻¹).m = 1 := inv_mul_cancel₀ hm
  have he : (q.scale q.m⁻¹).scale q.m = q := by
    ext <;> simp [Coord.scale] <;> field_simp
  have hz := scaled_equations d _ q.m h
  rw [he] at hz
  obtain ⟨a,b⟩ := hz
  unfold Equation at a ⊢
  unfold Cancellation at b ⊢
  constructor
  · apply hi
    simp only [map_add, map_sub, map_mul, map_ofNat, map_pow, poly_map]
    exact a
  · apply hi
    simp only [map_add, map_mul, map_ofNat, poly_map]
    exact b

end Endpoint
