import Proposal.Moments
import Mathlib.Data.Finsupp.Basic

/-!
# The diagonal section ring and its exponent lattice

The five variables are ordered as x₀, x₁, s₁, X, s₀. The first
and last pair of base degrees agree. The elliptic coordinate X has
degree four in each pair. The last exponent is redundant, including
for Laurent monomials.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section

namespace OffPaired

abbrev Exp := Fin 5 →₀ ℕ
abbrev Lat := Fin 4 → ℤ

/-- A bidegree (d,d) exponent with prescribed parity and X-degree bound. -/
def Fits (d r p : ℕ) (n : Exp) : Prop :=
  n 0 + n 1 + 4*n 3 = d ∧ n 2 + n 4 + 4*n 3 = d ∧ n 3 ≤ r ∧ (n 1 + n 2) % 2 = p

instance {d r p} {n : Exp} : Decidable (Fits d r p n) := by unfold Fits; infer_instance

abbrev Label (d r p : ℕ) := {n : Exp // Fits d r p n}

def pack (d u v w : ℕ) : Exp :=
  Finsupp.equivFunOnFinite.symm ![d - (u + 4*w), u, v, w, d - (v + 4*w)]

section Labels

variable {d r p : ℕ}

theorem label_pack (i : Label d r p) :
    pack d (i.val 1) (i.val 2) (i.val 3) = i.val := by
  have ⟨h,k,_⟩ := i.property
  have h₀ : d - (i.val 1 + 4*i.val 3) = i.val 0 := by omega
  have h₄ : d - (i.val 2 + 4*i.val 3) = i.val 4 := by omega
  unfold pack
  rw [h₀,h₄]
  ext j
  fin_cases j <;> rfl

abbrev Box (d r : ℕ) := Fin (d+1) × Fin (d+1) × Fin (r+1)

def ok (d r p : ℕ) (z : Box d r) : Prop :=
  z.1.val + 4*z.2.2.val ≤ d ∧ z.2.1.val + 4*z.2.2.val ≤ d ∧
    (z.1.val + z.2.1.val) % 2 = p

instance (z : Box d r) : Decidable (ok d r p z) := by unfold ok; infer_instance

def trim (i : Label d r p) : Box d r :=
  have ⟨_,_,_,_⟩ := i.property
  (⟨i.val 1,by omega⟩, ⟨i.val 2,by omega⟩, ⟨i.val 3,by omega⟩)

def boxEquiv (d r p : ℕ) : Label d r p ≃ {z : Box d r // ok d r p z} where
  toFun i := ⟨trim i, by
    obtain ⟨h,k,_,l⟩ := i.property
    change i.val 1 + 4*i.val 3 ≤ d ∧ i.val 2 + 4*i.val 3 ≤ d ∧ _
    exact ⟨by omega,by omega,l⟩⟩
  invFun z := ⟨pack d z.val.1.val z.val.2.1.val z.val.2.2.val, by
    let u := z.val.1.val
    let v := z.val.2.1.val
    let w := z.val.2.2.val
    change d - (u+4*w) + u + 4*w = d ∧ v + (d - (v+4*w)) + 4*w = d ∧
      w ≤ r ∧ (u+v)%2 = p
    have h : u+4*w ≤ d ∧ v+4*w ≤ d ∧ (u+v)%2 = p := z.property
    exact ⟨by omega,by omega,Nat.le_of_lt_succ z.val.2.2.isLt,h.2.2⟩⟩
  left_inv i := Subtype.ext (label_pack i)
  right_inv _ := rfl

instance (d r p : ℕ) : Fintype (Label d r p) := Fintype.ofEquiv _ (boxEquiv d r p).symm

theorem label_card (d r p : ℕ) :
    Fintype.card (Label d r p) = (Finset.univ.filter (ok d r p)).card := by
  rw [Fintype.card_congr (boxEquiv d r p), Fintype.card_subtype]

end Labels

abbrev Col := Label 12 3 0

theorem card_col : Fintype.card Col = 140 := by rw [label_card]; decide +kernel

def lat (n : Exp) : Lat := fun i => (n i.castSucc : ℤ)

@[simp] theorem lat_add (n m : Exp) : lat (n+m) = lat n + lat m := by ext; simp [lat]

def col (j : Col) : Lat := lat j.val

def pivot : Fin 4 → Col :=
  ![⟨pack 12 0 0 0,by decide +kernel⟩, ⟨pack 12 2 0 0,by decide +kernel⟩,
    ⟨pack 12 1 1 0,by decide +kernel⟩, ⟨pack 12 0 0 1,by decide +kernel⟩]

/-- Degree and sign of a logarithmic numerator at any integral pole. -/
def wt (e : Lat) := e 0 + e 1 + 4*e 3
def valid (e : Lat) := wt e % 12 = 6 ∧ (e 1 + e 2) % 2 = 1

/-- The five toric boundary orders. -/
def facet (e : Lat) : Fin 5 → ℤ := ![e 0,e 1,e 2,e 3,e 0 + e 1 - e 2]

def closed (e : Lat) : Prop := ∀ i, 0 ≤ facet e i
def interior (e : Lat) : Prop := ∀ i, 0 < facet e i

@[simp] theorem facet_add (a b : Lat) (i : Fin 5) :
    facet (a+b) i = facet a i + facet b i := by
  fin_cases i <;> simp [facet]; ring

@[simp] theorem facet_sub (a b : Lat) (i : Fin 5) :
    facet (a-b) i = facet a i - facet b i := by
  fin_cases i <;> simp [facet]; ring

@[simp] theorem wt_add (a b : Lat) : wt (a+b) = wt a + wt b := by simp [wt]; ring
@[simp] theorem wt_sub (a b : Lat) : wt (a-b) = wt a - wt b := by simp [wt]; ring

theorem facet_lat {n : Exp} (h : n 0+n 1 = n 2+n 4) (i : Fin 5) :
    facet (lat n) i = (n i : ℤ) := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · change (n 0 : ℤ) + n 1 - n 2 = n 4
    omega

theorem label_facet {d r p} (j : Label d r p) (i : Fin 5) :
    facet (lat j.val) i = (j.val i : ℤ) :=
  facet_lat (by obtain ⟨h,k,_⟩ := j.property; omega) i

theorem closed_col (j : Col) : closed (col j) := by
  intro i
  rw [col,label_facet]
  exact Nat.cast_nonneg _

theorem col_props (j : Col) : wt (col j) = 12 ∧ (col j 1 + col j 2) % 2 = 0 := by
  obtain ⟨h,_,_,p⟩ := j.property
  change (j.val 0 : ℤ) + j.val 1 + 4*j.val 3 = 12 ∧ ((j.val 1 : ℤ) + j.val 2) % 2 = 0
  omega

theorem valid_add {e : Lat} (h : valid e) (j : Col) : valid (e + col j) := by
  obtain ⟨u,v⟩ := col_props j
  unfold valid at *
  rw [wt_add, Pi.add_apply, Pi.add_apply]
  omega

theorem valid_sub {e : Lat} (h : valid e) (j : Col) : valid (e - col j) := by
  obtain ⟨u,v⟩ := col_props j
  unfold valid at *
  rw [wt_sub, Pi.sub_apply, Pi.sub_apply]
  omega

/-- Lattice coordinates scaled so they are integral on all Laurent exponents. -/
def coord (i : Fin 4) (e : Lat) : ℤ :=
  ![2*e 0-10*e 1-12*e 2-16*e 3,12*(e 1-e 2),24*e 2,24*e 3] i

theorem coord_inj : Function.Injective (fun e i => coord i e) := by
  intro a b hab
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  have h2 := congrFun hab 2
  have h3 := congrFun hab 3
  simp [coord] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp <;> omega

theorem coord_pivot (i k : Fin 4) :
    coord i (col (pivot k)) = if i = k then 24 else 0 := by
  revert i k
  decide +kernel

/-- Each column is an integral combination of the four basis columns.
The half sum of the two odd-coordinate exponents is integral. -/
theorem col_shift (j : Col) :
    ∃ u v : List (Fin 4), col j + (u.map (col ∘ pivot)).sum = (v.map (col ∘ pivot)).sum := by
  let m := (j.val 1 + j.val 2) / 2
  let v := j.val 2
  let w := j.val 3
  refine ⟨List.replicate (m+w) 0 ++ List.replicate v 1,
    0 :: (List.replicate m 1 ++ List.replicate v 2 ++ List.replicate w 3), ?_⟩
  simp only [List.map_append, List.map_replicate, List.sum_append,
    List.sum_replicate, List.map_cons, List.sum_cons, Function.comp_apply]
  rw [show col (pivot 0) = ![12,0,0,0] by ext i; fin_cases i <;> rfl, show col (pivot 1) = ![10,2,0,0] by ext i; fin_cases i <;> rfl,
    show col (pivot 2) = ![11,1,1,0] by ext i; fin_cases i <;> rfl, show col (pivot 3) = ![8,0,0,1] by ext i; fin_cases i <;> rfl]
  have h : col j = ![↑(j.val 0), ↑(j.val 1), ↑(j.val 2), ↑(j.val 3)] := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  obtain ⟨hd,_,_,hp⟩ := j.property
  ext i
  fin_cases i <;> simp [m,v,w] <;> omega

def columns : Moments.Columns Col Lat :=
  ⟨col,valid,@valid_add,@valid_sub,pivot,coord,coord_inj,coord_pivot,col_shift⟩

/-- Any nonnegative degree-twelve column of even parity occurs. -/
theorem is_col {a : Lat} (hc : closed a) (hd : wt a = 12) (hp : (a 1 + a 2) % 2 = 0) :
    ∃ j : Col, col j = a := by
  have h0 : 0 ≤ a 0 := hc 0
  have h1 : 0 ≤ a 1 := hc 1
  have h2 : 0 ≤ a 2 := hc 2
  have h3 : 0 ≤ a 3 := hc 3
  have h4 : 0 ≤ a 0 + a 1 - a 2 := hc 4
  unfold wt at hd
  let n := Finsupp.equivFunOnFinite.symm (fun i => (facet a i).toNat)
  have h : Fits 12 3 0 n := by
    change (a 0).toNat + (a 1).toNat + 4*(a 3).toNat = 12 ∧
      (a 2).toNat + (a 0 + a 1 - a 2).toNat + 4*(a 3).toNat = 12 ∧
      (a 3).toNat ≤ 3 ∧ ((a 1).toNat + (a 2).toNat) % 2 = 0
    omega
  refine ⟨⟨n,h⟩,?_⟩
  ext i
  have hi : facet a i.castSucc = a i := by fin_cases i <;> rfl
  change ((facet a i.castSucc).toNat : ℤ) = a i
  rw [Int.toNat_of_nonneg (hc _), hi]

/-- At least one column fits under any nonzero lattice point in the
even cone. If three X's are available they form a column. Otherwise
take a degree-twelve rectangle with even coordinates. -/
theorem peel {a : Lat} (hc : closed a) (hd : wt a % 12 = 0)
    (hn : 0 < wt a) (hp : (a 1 + a 2) % 2 = 0) :
    ∃ j : Col, closed (a - col j) := by
  by_cases h : wt a = 12
  · obtain ⟨j,rfl⟩ := is_col hc h hp
    exact ⟨j,fun i => by rw [facet_sub,sub_self]⟩
  have h0 : 0 ≤ a 0 := hc 0
  have h1 : 0 ≤ a 1 := hc 1
  have h2 : 0 ≤ a 2 := hc 2
  have h3 : 0 ≤ a 3 := hc 3
  have h4 : 0 ≤ a 0 + a 1 - a 2 := hc 4
  by_cases hw : 3 ≤ a 3
  · let j : Col := ⟨pack 12 0 0 3, by decide +kernel⟩
    refine ⟨j,fun i => ?_⟩
    rw [facet_sub]
    by_cases hi : i = 3
    · subst i; exact sub_nonneg.mpr hw
    · have hx : facet (col j) i = 0 := by fin_cases i <;> first | rfl | contradiction
      rw [hx,sub_zero]
      exact hc _
  unfold wt at hd hn h
  have hm : 16 ≤ a 0 + a 1 := by omega
  let u := min 12 (2 * (a 1 / 2))
  let v := min 12 (2 * (a 2 / 2))
  let b : Lat := ![12-u,u,v,0]
  have hb : closed b := by
    intro i
    fin_cases i <;> simp [b,facet,u,v] <;> omega
  obtain ⟨j,hj⟩ := is_col hb (by simp [b,wt]) (by simp [b,u,v]; omega)
  refine ⟨j,fun i => ?_⟩
  rw [hj,facet_sub]
  fin_cases i <;> simp [b,facet,u,v] <;> omega

end OffPaired
