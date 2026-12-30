import HodgeComputer.Constructions.EllipticPoints.ResidueStair

/-!
# The global residue on cohomology

If the total coboundary and the cochain are logarithmic, the residue
anti-commutes with the total differential. Reduction of the cochain is
therefore enough to prove that logarithmic boundaries have exact residue.
-/

noncomputable section
namespace EllipticPoints.Poincare.ResidueLaw
open HodgeComputer.CechDeRham
variable {B C : KBicomplex.{0,0} ℂ} (R : ResidueLaw B C) {n : ℕ}

theorem zero_total (n : ℕ) : R.Total (0 : B.totObj (n+1)) 0 :=
  fun _ _ _ => R.zero

theorem sign_dv {p q : ℕ} {x : B.obj (p+1) q} {y : C.obj p q} (h : R.L x y) :
    R.L ((-1 : ℤ)^(p+1) • B.dV _ _ x) (-((-1 : ℤ)^p • C.dV _ _ y)) := by
  have e := R.signed ((-1 : ℤ)^(p+1)) (R.dv h)
  rw [pow_succ,mul_neg_one,neg_smul,neg_smul] at e
  rwa [pow_succ,mul_neg_one,neg_smul]

theorem total_diff {x : B.totObj (n+1)} {y : C.totObj n} {u : C.totObj (n+1)}
    (h : R.Total x y) (g : R.Total (B.totD _ x) u) :
    u = -C.totD n y := by
  funext p q e
  have he := e.down
  have hg := g p q he
  simp only [Pi.neg_apply]
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [KBicomplex.totD_zero_succ]
      rw [KBicomplex.totD_succ_succ] at hg
      have hh := R.sub hg (R.sign_dv (h 0 q (by omega)))
      rw [add_sub_cancel_right,pow_zero,one_smul] at hh
      exact sub_eq_zero.mp (R.bottom hh)
  | succ p =>
    cases q with
    | zero =>
      rw [KBicomplex.totD_succ_zero]
      rw [KBicomplex.totD_succ_zero] at hg
      exact R.unique hg (R.dh (h p 0 (by omega)))
    | succ q =>
      rw [KBicomplex.totD_succ_succ,neg_add]
      rw [KBicomplex.totD_succ_succ] at hg
      exact R.unique hg (R.add (R.dh (h p (q+1) (by omega))) (R.sign_dv (h (p+1) q (by omega))))

theorem closed {x : B.totObj (n+1)} {y : C.totObj n}
    (h : R.Total x y) (hx : B.totD _ x = 0) : C.totD _ y = 0 := by
  have he := R.total_diff h (u := 0) (by rw [hx]; exact R.zero_total _)
  exact neg_eq_zero.mp he.symm

theorem exact_total {x : B.totObj (n+1)} {y : C.totObj (n+1)}
    (h : R.Total (B.totD _ x) y) : ∃ v, C.totD n v = y := by
  obtain ⟨z,t,ht⟩ := R.reduce_total h
  have hh := R.total_diff ht (u := y) (by rw [map_sub,square,sub_zero]; exact h)
  exact ⟨-t,by rw [map_neg]; exact hh.symm⟩

abbrev Coh (B : KBicomplex.{0,0} ℂ) (p : ℕ) := B.tot.H (Int.ofNat p)
def cl {B : KBicomplex.{0,0} ℂ} (x : B.totObj n) (h : B.totD n x = 0) : Coh B n :=
  B.tot.mkH (Int.ofNat n) x h

theorem cl_eq {x y : B.totObj (n+1)} (hx : B.totD _ x = 0) (hy : B.totD _ y = 0) :
    cl x hx = cl y hy ↔ ∃ z, B.totD n z = x - y :=
  (B.tot.mkH_eq_mkH_iff (Int.ofNat (n+1)) x y hx hy).trans
    (B.tot.mem_boundaries_succ_iff (Int.ofNat n) _)

def Relation (n : ℕ) (a : Coh B (n+2)) (b : Coh C (n+1)) : Prop :=
  ∃ (x : B.totObj (n+2)) (y : C.totObj (n+1)) (_ : R.Total x y)
     (hx : B.totD _ x = 0) (hy : C.totD _ y = 0), a = cl x hx ∧ b = cl y hy

theorem well_defined {a : Coh B (n+2)} {b c : Coh C (n+1)}
    (h : R.Relation n a b) (g : R.Relation n a c) : b = c := by
  obtain ⟨x,y,ht,hx,hy,rfl,rfl⟩ := h
  obtain ⟨x',y',ht',hx',hy',he,rfl⟩ := g
  obtain ⟨z,hz⟩ := (cl_eq hx hx').mp he
  apply (cl_eq hy hy').mpr
  exact R.exact_total (x := z) (by
    rw [hz]
    exact fun p q hp => R.sub (ht p q hp) (ht' p q hp))

theorem exists_image (n : ℕ) (a : Coh B (n+2)) : ∃ b, R.Relation n a b := by
  induction a using Submodule.Quotient.induction_on with
  | H a =>
    obtain ⟨x,hx⟩ := a
    change B.totObj (n+2) at x
    change B.totD _ x = 0 at hx
    obtain ⟨z,y,h⟩ := R.reduce_total (x := x) (y := 0) (by rw [hx]; exact R.zero_total _)
    have hw : B.totD _ (x - B.totD _ z) = 0 := by rw [map_sub,hx,square,sub_zero]
    refine ⟨_,_,_,h,hw,R.closed h hw,?_,rfl⟩
    exact (cl_eq hx hw).mpr ⟨z,by rw [sub_sub_cancel]⟩

theorem add_relation {a a' : Coh B (n+2)} {b b' : Coh C (n+1)}
    (h : R.Relation n a b) (g : R.Relation n a' b') : R.Relation n (a+a') (b+b') := by
  obtain ⟨x,y,ht,hx,hy,rfl,rfl⟩ := h
  obtain ⟨x',y',ht',hx',hy',rfl,rfl⟩ := g
  exact ⟨x+x',y+y',fun p q e => R.add (ht p q e) (ht' p q e),
    by rw [map_add,hx,hx',add_zero],by rw [map_add,hy,hy',add_zero],rfl,rfl⟩

theorem smul_relation {a : Coh B (n+2)} {b : Coh C (n+1)} (k : ℂ)
    (h : R.Relation n a b) : R.Relation n (k • a) (k • b) := by
  obtain ⟨x,y,ht,hx,hy,rfl,rfl⟩ := h
  exact ⟨k • x,k • y,fun p q e => R.smul k (ht p q e),
    by rw [map_smul,hx,smul_zero],by rw [map_smul,hy,smul_zero],rfl,rfl⟩

def residue (n : ℕ) : Coh B (n+2) →ₗ[ℂ] Coh C (n+1) where
  toFun a := (R.exists_image n a).choose
  map_add' a b := R.well_defined (R.exists_image n (a+b)).choose_spec
    (R.add_relation (R.exists_image n a).choose_spec (R.exists_image n b).choose_spec)
  map_smul' k a := R.well_defined (R.exists_image n (k • a)).choose_spec
    (R.smul_relation k (R.exists_image n a).choose_spec)

theorem residue_spec (n : ℕ) (a : Coh B (n+2)) : R.Relation n a (R.residue n a) :=
  (R.exists_image n a).choose_spec

theorem residue_of_total {x : B.totObj (n+2)} {y : C.totObj (n+1)}
    (h : R.Total x y) (hx : B.totD _ x = 0) (hy : C.totD _ y = 0) :
    R.residue n (cl x hx) = cl y hy :=
  R.well_defined (R.residue_spec n _) ⟨x,y,h,hx,hy,rfl,rfl⟩

end EllipticPoints.Poincare.ResidueLaw
