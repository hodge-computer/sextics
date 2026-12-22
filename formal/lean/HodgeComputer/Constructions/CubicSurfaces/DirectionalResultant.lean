import Mathlib.Data.Fin.VecNotation

/-!
# Directional resultants for cubic surfaces

Expand the resultant of a line, conic and cubic, and its three directional
derivatives, as candidate integer polynomials. Applications check the
resulting field identities independently in the kernel.
-/

namespace CubicResultant

/-- Sparse integer polynomials in n parameters. -/
structure Poly (n : ℕ) where
  terms : Std.HashMap (Array ℕ) ℤ

def Poly.var (n : ℕ) (i : Fin n) : Poly n :=
  ⟨(∅ : Std.HashMap _ _).insert ((Array.replicate n 0).set i.val 1 (by simp)) 1⟩

variable {n : ℕ}

instance (k : ℕ) : OfNat (Poly n) k :=
  ⟨⟨(∅ : Std.HashMap _ _).insert (Array.replicate n 0) k⟩⟩
instance : Neg (Poly n) := ⟨fun x => ⟨x.terms.map fun _ v => -v⟩⟩
instance : Add (Poly n) := ⟨fun x y =>
  ⟨y.terms.fold (fun z k v => z.insert k (z.getD k 0 + v)) x.terms⟩⟩
instance : Sub (Poly n) := ⟨fun x y => x + -y⟩
instance : Mul (Poly n) := ⟨fun x y => Id.run do
  let mut z : Std.HashMap (Array ℕ) ℤ := ∅
  for (i,a) in x.terms do
    if a != 0 then
      for (j,b) in y.terms do
        if b != 0 then
          let k := Array.zipWith (· + ·) i j
          z := z.insert k (z.getD k 0 + a*b)
  return ⟨z⟩⟩

abbrev Vec (n : ℕ) := Fin 3 → Poly n
abbrev Mat (n : ℕ) := Fin 3 → Vec n

/-- Nonconstant Taylor terms L·y, yᵀQy/2 and ∑ yᵢ²(By)ᵢ. -/
structure Cubic (n : ℕ) where
  gradient : Vec n
  hessian : Mat n
  coeff : Mat n

/-- A source with Taylor expansion s + g·y + ∑ aᵢ yᵢ². -/
structure Source (n : ℕ) where
  value : Poly n
  gradient : Vec n
  squares : Vec n

private abbrev I := Fin 3

-- First-order arithmetic over the coefficient ring.
private structure Jet (n : ℕ) where
  val : Poly n
  diff : Poly n

private instance : Add (Jet n) :=
  ⟨fun x y => ⟨x.val + y.val, x.diff + y.diff⟩⟩
private instance : Neg (Jet n) := ⟨fun x => ⟨-x.val, -x.diff⟩⟩
private instance : Sub (Jet n) := ⟨fun x y => x + -y⟩
private instance : Mul (Jet n) :=
  ⟨fun x y => ⟨x.val * y.val, x.diff * y.val + x.val * y.diff⟩⟩
private instance (k : ℕ) : OfNat (Jet n) k := ⟨⟨OfNat.ofNat k, 0⟩⟩

private abbrev Matrix3 (n : ℕ) := I → I → Jet n

private def sum (f : I → Jet n) := f 0 + f 1 + f 2

private def tabulate (f : I → I → Jet n) : Matrix3 n :=
  let row := fun i => ![f i 0, f i 1, f i 2]
  ![row 0, row 1, row 2]

private def product (a b : Matrix3 n) : Matrix3 n :=
  tabulate fun i j => sum fun k => a i k * b k j

private def transpose (a : Matrix3 n) : Matrix3 n := fun i j => a j i

-- J is cross product with the gradient. On its image the two conic roots
-- u,v can be scaled so P = J Q Jᵀ = (uvᵀ + vuᵀ)/2. Evaluate C(u) C(v)
-- by pairing each term uᵢ²(Bu)ᵢ vⱼ²(Bv)ⱼ with its image under u ↔ v.
private def expand (l : I → Jet n) (q b : Matrix3 n) : Jet n :=
  let j : Matrix3 n := ![![0,-l 2,l 1], ![l 2,0,-l 0], ![-l 1,l 0,0]]
  let p := product (product j q) (transpose j)
  let d := product b p
  let e := product d (transpose b)
  sum fun i => sum fun k =>
    (2*p i k*p i k - p i i*p k k) * e i k +
      2*p i k*(d i k*d k i - d i i*d k k)

/-- Eight times the directional resultant, using the Hessian rather than Q/2. -/
def Cubic.resultant (f : Cubic n) : Poly n :=
  (expand (fun i => ⟨f.gradient i, 0⟩) (fun i j => ⟨f.hessian i j, 0⟩)
    (fun i j => ⟨f.coeff i j, 0⟩)).val

/-- Differentiate the same expression by adding ε yᵢ times the source
to the Taylor expansion. The three outputs still require division by 3!
and the common normalization factor. -/
def Cubic.variation (f : Cubic n) (s : Source n) (i : Fin 3) : Poly n :=
  let δ : I → Poly n := fun j => if i = j then 1 else 0
  (expand (fun j => ⟨f.gradient j, δ j * s.value⟩)
    (fun j k => ⟨f.hessian j k, δ j * s.gradient k + δ k * s.gradient j⟩)
    (fun j k => ⟨f.coeff j k, s.squares j * δ k⟩)).diff

end CubicResultant
