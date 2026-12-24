import Proposal.PfTheta

/-!
# The rectangular trace comparison

A and B are the old and new odd endomorphisms. The scaled retraction
splits off a contractible summand. K is the covariant derivative of H.
The factor b in the retraction cancels the b in the anticommutators, so
the identity remains useful even at points on the pivot.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false
namespace PfaffianCurrent.Compare
open Matrix
noncomputable section

variable {R V W : Type} [CommRing R] [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

structure Retract (R V W : Type) [CommRing R] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] where
  b : R
  A : Matrix V V R
  B : Matrix W W R
  H : Matrix V W R
  G : Matrix W V R
  S : Matrix V V R
  L : Matrix V V R
  N : Matrix W W R
  ga : G * A = B * G
  gh : G * H = b • (1 : Matrix W W R)
  split : b • (1 : Matrix V V R) - H * G = A * S + S * A
  la : L * A = -(A * L)
  ng : N * G = G * L

namespace Retract
variable (r : Retract R V W)

structure Letter where
  X : Matrix V V R
  Y : Matrix W W R
  K : Matrix V W R
  f : R
  ax : r.A * X + X * r.A = (r.b * f) • (1 : Matrix V V R)
  by' : r.B * Y + Y * r.B = (r.b * f) • (1 : Matrix W W R)
  move : X * r.H - r.H * Y = K * r.B - r.A * K

omit [DecidableEq V] [DecidableEq W] in
private theorem step {T : Type} {A X : Matrix V V R} {c : R} [DecidableEq V]
    (eq : A * X + X * A = c • (1 : Matrix V V R)) (Z : Matrix V T R) :
    A * (X * Z) = c • Z - X * (A * Z) := by
  rw [← Matrix.mul_assoc, eq_sub_of_add_eq eq, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_assoc]

theorem pass {T : Type} (Z : Matrix V T R) : r.B * (r.G * Z) = r.G * (r.A * Z) := by
  rw [← Matrix.mul_assoc, ← r.ga, Matrix.mul_assoc]

def tr (Z : Matrix V V R) := trace (r.L * Z)

theorem rotate (Z : Matrix V V R) : r.tr (r.A * Z) = - r.tr (Z * r.A) := by
  rw [tr, ← Matrix.mul_assoc, r.la, Matrix.neg_mul, trace_neg, Matrix.mul_assoc,
    trace_mul_comm, tr, Matrix.mul_assoc]

theorem endmove (Z : Matrix V V R) : r.tr (Z * r.A) = -r.tr (r.A * Z) := by
  rw [r.rotate, neg_neg]

theorem tr_sub (X Y : Matrix V V R) : r.tr (X-Y) = r.tr X - r.tr Y := by
  rw [tr, Matrix.mul_sub, trace_sub, tr, tr]

theorem tr_add (X Y : Matrix V V R) : r.tr (X+Y) = r.tr X + r.tr Y := by
  rw [tr, Matrix.mul_add, trace_add, tr, tr]

theorem tr_smul (c : R) (X : Matrix V V R) : r.tr (c • X) = c * r.tr X := by
  rw [tr, Matrix.mul_smul, trace_smul, tr, smul_eq_mul]

theorem Letter.xy (x : r.Letter) {T : Type} (Z : Matrix W T R) :
    x.X * (r.H * Z) = (x.K * r.B - r.A * x.K + r.H * x.Y) * Z := by
  rw [← Matrix.mul_assoc, sub_eq_iff_eq_add.mp x.move]

variable (x1 x2 x3 x4 x5 x6 : r.Letter)

set_option maxHeartbeats 1500000 in
private theorem slide0 :
    r.b * r.tr (x1.X * x2.X * x3.X * x4.X * x5.X * x6.X) -
      r.tr (x1.X * x2.X * x3.X * x4.X * x5.X * x6.X * r.H * r.G) =
    -(r.b * x1.f) * r.tr (x2.X * x3.X * x4.X * x5.X * x6.X * r.S) +
    (r.b * x2.f) * r.tr (x1.X * x3.X * x4.X * x5.X * x6.X * r.S) +
    -(r.b * x3.f) * r.tr (x1.X * x2.X * x4.X * x5.X * x6.X * r.S) +
    (r.b * x4.f) * r.tr (x1.X * x2.X * x3.X * x5.X * x6.X * r.S) +
    -(r.b * x5.f) * r.tr (x1.X * x2.X * x3.X * x4.X * x6.X * r.S) +
    (r.b * x6.f) * r.tr (x1.X * x2.X * x3.X * x4.X * x5.X * r.S) := by
  have h := congrArg (fun z => r.tr (x1.X * x2.X * x3.X * x4.X * x5.X * x6.X * z)) r.split
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    r.tr_sub, r.tr_smul, r.tr_add, ← Matrix.mul_assoc] at h
  rw [h, r.endmove]
  simp only [Matrix.mul_assoc, step x1.ax, step x2.ax, step x3.ax, step x4.ax, step x5.ax, step x6.ax, Matrix.mul_smul, Matrix.mul_sub, r.tr_sub, r.tr_smul]
  ring

set_option maxHeartbeats 1500000 in
private theorem slide1 :
    r.tr (x1.X * r.H * x2.Y * x3.Y * x4.Y * x5.Y * x6.Y * r.G) -
      r.tr (r.H * x1.Y * x2.Y * x3.Y * x4.Y * x5.Y * x6.Y * r.G) =
    (r.b * x2.f) * r.tr (x1.K * x3.Y * x4.Y * x5.Y * x6.Y * r.G) +
    -(r.b * x3.f) * r.tr (x1.K * x2.Y * x4.Y * x5.Y * x6.Y * r.G) +
    (r.b * x4.f) * r.tr (x1.K * x2.Y * x3.Y * x5.Y * x6.Y * r.G) +
    -(r.b * x5.f) * r.tr (x1.K * x2.Y * x3.Y * x4.Y * x6.Y * r.G) +
    (r.b * x6.f) * r.tr (x1.K * x2.Y * x3.Y * x4.Y * x5.Y * r.G) := by
  simp only [Matrix.mul_assoc]
  rw [x1.xy r]
  simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, r.tr_add, r.tr_sub, step x2.by', step x3.by', step x4.by', step x5.by', step x6.by', Matrix.mul_smul, r.tr_smul, ← r.ga]
  simp only [← Matrix.mul_assoc]
  rw [r.endmove]
  simp only [Matrix.mul_assoc]
  ring

set_option maxHeartbeats 1500000 in
private theorem slide2 :
    r.tr (x1.X * x2.X * r.H * x3.Y * x4.Y * x5.Y * x6.Y * r.G) -
      r.tr (x1.X * r.H * x2.Y * x3.Y * x4.Y * x5.Y * x6.Y * r.G) =
    -(r.b * x1.f) * r.tr (x2.K * x3.Y * x4.Y * x5.Y * x6.Y * r.G) +
    (r.b * x3.f) * r.tr (x1.X * x2.K * x4.Y * x5.Y * x6.Y * r.G) +
    -(r.b * x4.f) * r.tr (x1.X * x2.K * x3.Y * x5.Y * x6.Y * r.G) +
    (r.b * x5.f) * r.tr (x1.X * x2.K * x3.Y * x4.Y * x6.Y * r.G) +
    -(r.b * x6.f) * r.tr (x1.X * x2.K * x3.Y * x4.Y * x5.Y * r.G) := by
  simp only [Matrix.mul_assoc]
  rw [x2.xy r]
  simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, r.tr_add, r.tr_sub, step x3.by', step x4.by', step x5.by', step x6.by', Matrix.mul_smul, r.tr_smul, ← r.ga]
  simp only [← Matrix.mul_assoc]
  rw [r.endmove]
  simp only [Matrix.mul_assoc, step x1.ax, r.tr_sub, r.tr_smul]
  ring

set_option maxHeartbeats 1500000 in
private theorem slide3 :
    r.tr (x1.X * x2.X * x3.X * r.H * x4.Y * x5.Y * x6.Y * r.G) -
      r.tr (x1.X * x2.X * r.H * x3.Y * x4.Y * x5.Y * x6.Y * r.G) =
    (r.b * x1.f) * r.tr (x2.X * x3.K * x4.Y * x5.Y * x6.Y * r.G) +
    -(r.b * x2.f) * r.tr (x1.X * x3.K * x4.Y * x5.Y * x6.Y * r.G) +
    (r.b * x4.f) * r.tr (x1.X * x2.X * x3.K * x5.Y * x6.Y * r.G) +
    -(r.b * x5.f) * r.tr (x1.X * x2.X * x3.K * x4.Y * x6.Y * r.G) +
    (r.b * x6.f) * r.tr (x1.X * x2.X * x3.K * x4.Y * x5.Y * r.G) := by
  simp only [Matrix.mul_assoc]
  rw [x3.xy r]
  simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, r.tr_add, r.tr_sub, step x4.by', step x5.by', step x6.by', Matrix.mul_smul, r.tr_smul, ← r.ga]
  simp only [← Matrix.mul_assoc]
  rw [r.endmove]
  simp only [Matrix.mul_assoc, step x1.ax, step x2.ax, Matrix.mul_smul, Matrix.mul_sub, r.tr_sub, r.tr_smul]
  ring

set_option maxHeartbeats 1500000 in
private theorem slide4 :
    r.tr (x1.X * x2.X * x3.X * x4.X * r.H * x5.Y * x6.Y * r.G) -
      r.tr (x1.X * x2.X * x3.X * r.H * x4.Y * x5.Y * x6.Y * r.G) =
    -(r.b * x1.f) * r.tr (x2.X * x3.X * x4.K * x5.Y * x6.Y * r.G) +
    (r.b * x2.f) * r.tr (x1.X * x3.X * x4.K * x5.Y * x6.Y * r.G) +
    -(r.b * x3.f) * r.tr (x1.X * x2.X * x4.K * x5.Y * x6.Y * r.G) +
    (r.b * x5.f) * r.tr (x1.X * x2.X * x3.X * x4.K * x6.Y * r.G) +
    -(r.b * x6.f) * r.tr (x1.X * x2.X * x3.X * x4.K * x5.Y * r.G) := by
  simp only [Matrix.mul_assoc]
  rw [x4.xy r]
  simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, r.tr_add, r.tr_sub, step x5.by', step x6.by', Matrix.mul_smul, r.tr_smul, ← r.ga]
  simp only [← Matrix.mul_assoc]
  rw [r.endmove]
  simp only [Matrix.mul_assoc, step x1.ax, step x2.ax, step x3.ax, Matrix.mul_smul, Matrix.mul_sub, r.tr_sub, r.tr_smul]
  ring

set_option maxHeartbeats 1500000 in
private theorem slide5 :
    r.tr (x1.X * x2.X * x3.X * x4.X * x5.X * r.H * x6.Y * r.G) -
      r.tr (x1.X * x2.X * x3.X * x4.X * r.H * x5.Y * x6.Y * r.G) =
    (r.b * x1.f) * r.tr (x2.X * x3.X * x4.X * x5.K * x6.Y * r.G) +
    -(r.b * x2.f) * r.tr (x1.X * x3.X * x4.X * x5.K * x6.Y * r.G) +
    (r.b * x3.f) * r.tr (x1.X * x2.X * x4.X * x5.K * x6.Y * r.G) +
    -(r.b * x4.f) * r.tr (x1.X * x2.X * x3.X * x5.K * x6.Y * r.G) +
    (r.b * x6.f) * r.tr (x1.X * x2.X * x3.X * x4.X * x5.K * r.G) := by
  simp only [Matrix.mul_assoc]
  rw [x5.xy r]
  simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, r.tr_add, r.tr_sub, step x6.by', Matrix.mul_smul, r.tr_smul, ← r.ga]
  simp only [← Matrix.mul_assoc]
  rw [r.endmove]
  simp only [Matrix.mul_assoc, step x1.ax, step x2.ax, step x3.ax, step x4.ax, Matrix.mul_smul, Matrix.mul_sub, r.tr_sub, r.tr_smul]
  ring

set_option maxHeartbeats 1500000 in
private theorem slide6 :
    r.tr (x1.X * x2.X * x3.X * x4.X * x5.X * x6.X * r.H * r.G) -
      r.tr (x1.X * x2.X * x3.X * x4.X * x5.X * r.H * x6.Y * r.G) =
    -(r.b * x1.f) * r.tr (x2.X * x3.X * x4.X * x5.X * x6.K * r.G) +
    (r.b * x2.f) * r.tr (x1.X * x3.X * x4.X * x5.X * x6.K * r.G) +
    -(r.b * x3.f) * r.tr (x1.X * x2.X * x4.X * x5.X * x6.K * r.G) +
    (r.b * x4.f) * r.tr (x1.X * x2.X * x3.X * x5.X * x6.K * r.G) +
    -(r.b * x5.f) * r.tr (x1.X * x2.X * x3.X * x4.X * x6.K * r.G) := by
  simp only [Matrix.mul_assoc]
  rw [x6.xy r]
  simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, r.tr_add, r.tr_sub, ← r.ga]
  simp only [← Matrix.mul_assoc]
  rw [r.endmove]
  simp only [Matrix.mul_assoc, step x1.ax, step x2.ax, step x3.ax, step x4.ax, step x5.ax, Matrix.mul_smul, Matrix.mul_sub, r.tr_sub, r.tr_smul]
  ring

def loss1 (l2 l3 l4 l5 l6 : r.Letter) : R :=
  -r.tr (l2.X * l3.X * l4.X * l5.X * l6.X * r.S) +
  -r.tr (l2.K * l3.Y * l4.Y * l5.Y * l6.Y * r.G) +
  r.tr (l2.X * l3.K * l4.Y * l5.Y * l6.Y * r.G) +
  -r.tr (l2.X * l3.X * l4.K * l5.Y * l6.Y * r.G) +
  r.tr (l2.X * l3.X * l4.X * l5.K * l6.Y * r.G) +
  -r.tr (l2.X * l3.X * l4.X * l5.X * l6.K * r.G)

def loss2 (l1 l3 l4 l5 l6 : r.Letter) : R :=
  r.tr (l1.X * l3.X * l4.X * l5.X * l6.X * r.S) +
  r.tr (l1.K * l3.Y * l4.Y * l5.Y * l6.Y * r.G) +
  -r.tr (l1.X * l3.K * l4.Y * l5.Y * l6.Y * r.G) +
  r.tr (l1.X * l3.X * l4.K * l5.Y * l6.Y * r.G) +
  -r.tr (l1.X * l3.X * l4.X * l5.K * l6.Y * r.G) +
  r.tr (l1.X * l3.X * l4.X * l5.X * l6.K * r.G)

def loss3 (l1 l2 l4 l5 l6 : r.Letter) : R :=
  -r.tr (l1.X * l2.X * l4.X * l5.X * l6.X * r.S) +
  -r.tr (l1.K * l2.Y * l4.Y * l5.Y * l6.Y * r.G) +
  r.tr (l1.X * l2.K * l4.Y * l5.Y * l6.Y * r.G) +
  -r.tr (l1.X * l2.X * l4.K * l5.Y * l6.Y * r.G) +
  r.tr (l1.X * l2.X * l4.X * l5.K * l6.Y * r.G) +
  -r.tr (l1.X * l2.X * l4.X * l5.X * l6.K * r.G)

def loss4 (l1 l2 l3 l5 l6 : r.Letter) : R :=
  r.tr (l1.X * l2.X * l3.X * l5.X * l6.X * r.S) +
  r.tr (l1.K * l2.Y * l3.Y * l5.Y * l6.Y * r.G) +
  -r.tr (l1.X * l2.K * l3.Y * l5.Y * l6.Y * r.G) +
  r.tr (l1.X * l2.X * l3.K * l5.Y * l6.Y * r.G) +
  -r.tr (l1.X * l2.X * l3.X * l5.K * l6.Y * r.G) +
  r.tr (l1.X * l2.X * l3.X * l5.X * l6.K * r.G)

def loss5 (l1 l2 l3 l4 l6 : r.Letter) : R :=
  -r.tr (l1.X * l2.X * l3.X * l4.X * l6.X * r.S) +
  -r.tr (l1.K * l2.Y * l3.Y * l4.Y * l6.Y * r.G) +
  r.tr (l1.X * l2.K * l3.Y * l4.Y * l6.Y * r.G) +
  -r.tr (l1.X * l2.X * l3.K * l4.Y * l6.Y * r.G) +
  r.tr (l1.X * l2.X * l3.X * l4.K * l6.Y * r.G) +
  -r.tr (l1.X * l2.X * l3.X * l4.X * l6.K * r.G)

def loss6 (l1 l2 l3 l4 l5 : r.Letter) : R :=
  r.tr (l1.X * l2.X * l3.X * l4.X * l5.X * r.S) +
  r.tr (l1.K * l2.Y * l3.Y * l4.Y * l5.Y * r.G) +
  -r.tr (l1.X * l2.K * l3.Y * l4.Y * l5.Y * r.G) +
  r.tr (l1.X * l2.X * l3.K * l4.Y * l5.Y * r.G) +
  -r.tr (l1.X * l2.X * l3.X * l4.K * l5.Y * r.G) +
  r.tr (l1.X * l2.X * l3.X * l4.X * l5.K * r.G)

theorem endpoint (Z : Matrix W W R) : r.tr (r.H * Z * r.G) =
    r.b * trace (r.N * Z) := by
  rw [tr, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, ← r.ng,
    Matrix.mul_assoc r.N r.G, r.gh, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

set_option maxHeartbeats 2500000 in
theorem comparison (hb : IsLeftRegular r.b) :
    r.tr (x1.X * x2.X * x3.X * x4.X * x5.X * x6.X) -
      trace (r.N * x1.Y * x2.Y * x3.Y * x4.Y * x5.Y * x6.Y) =
    x1.f * r.loss1 x2 x3 x4 x5 x6 +
    x2.f * r.loss2 x1 x3 x4 x5 x6 +
    x3.f * r.loss3 x1 x2 x4 x5 x6 +
    x4.f * r.loss4 x1 x2 x3 x5 x6 +
    x5.f * r.loss5 x1 x2 x3 x4 x6 +
    x6.f * r.loss6 x1 x2 x3 x4 x5 := by
  apply hb
  change r.b * _ = r.b * _
  have he := r.endpoint (x1.Y * x2.Y * x3.Y * x4.Y * x5.Y * x6.Y)
  simp only [← Matrix.mul_assoc] at he
  unfold loss1 loss2 loss3 loss4 loss5 loss6
  linear_combination he +
    slide0 r x1 x2 x3 x4 x5 x6 +
    slide1 r x1 x2 x3 x4 x5 x6 +
    slide2 r x1 x2 x3 x4 x5 x6 +
    slide3 r x1 x2 x3 x4 x5 x6 +
    slide4 r x1 x2 x3 x4 x5 x6 +
    slide5 r x1 x2 x3 x4 x5 x6 +
    slide6 r x1 x2 x3 x4 x5 x6

end Retract
end
end PfaffianCurrent.Compare
