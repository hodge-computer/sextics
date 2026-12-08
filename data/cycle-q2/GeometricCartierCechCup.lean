import Proposal.GeometricColumnCartierFaces
import Proposal.GeometricRelativeHodgePullback

/-! Čech representatives of the cup of a two-form edge and a Cartier transition.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierCechCup
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2SegreCech (unitDlog unitDlog_mul)
open CycleQ2ColumnCartierFaces (embedOne)

variable {R : Type} [CommRing R] {T : Scheme} (base : T ⟶ Spec (CommRingCat.of R))
  {N : ℕ} (atlas : Fin N → T.Opens) (column : cechObj base atlas 2 1)
  (column_closed : cechDiff base atlas 2 1 column = 0)
private theorem pair_le {W : T.Opens} (i j : Fin N) (hi : W ≤ atlas i) (hj : W ≤ atlas j) :
    W ≤ opensInter atlas ![i,j] := by
  apply le_iInf
  intro k
  fin_cases k
  · exact hi
  · exact hj

def edge (i j : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j) :=
  deRhamSecRes base (pair_le atlas i j hi hj) 2 (column ![i,j])

private theorem edge_restrict (i j : Fin N) {W V : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j)
    (h : V ≤ W) : deRhamSecRes base h 2 (edge base atlas column i j hi hj) = edge base atlas column i j (h.trans hi) (h.trans hj) :=
  deRhamSecRes_comp_apply _ _ _ _ _

include column_closed in
private theorem triangle (i j k : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j)
    (hk : W ≤ atlas k) : edge base atlas column i k hi hk = edge base atlas column j k hj hk + edge base atlas column i j hi hj := by
  let α : Fin 3 → Fin N := ![i,j,k]
  have h : W ≤ opensInter atlas α := by
    apply le_iInf
    intro a
    fin_cases a
    · exact hi
    · exact hj
    · exact hk
  have hz := congrArg (fun c : cechObj base atlas 2 2 => deRhamSecRes base h 2 (c α)) column_closed
  change deRhamSecRes base h 2 (∑ a : Fin 3, (-1 : ℤ)^a.val •
    deRhamSecRes base (opensInter_le_face atlas α a) 2 (column (α ∘ a.succAbove))) = _ at hz
  rw [Fin.sum_univ_three] at hz
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul, map_add,
    map_neg, map_zsmul, deRhamSecRes_comp_apply] at hz
  have reduce (a : Fin 3) (x y : Fin N) (hx : W ≤ atlas x) (hy : W ≤ atlas y)
      (e : α ∘ a.succAbove = ![x,y]) :
      deRhamSecRes base (h.trans (opensInter_le_face atlas α a)) 2 (column (α ∘ a.succAbove)) =
        edge base atlas column x y hx hy := deRhamSecRes_cech_congr _ _ _ e _ _
  rw [reduce 0 j k hj hk (by funext l; fin_cases l <;> rfl),
    reduce 1 i k hi hk (by funext l; fin_cases l <;> rfl),
    reduce 2 i j hi hj (by funext l; fin_cases l <;> rfl)] at hz
  change _ + -_ + (1 : ℤ) • _ = deRhamSecRes base h 2 0 at hz
  rw [one_zsmul, map_zero] at hz
  exact eq_of_sub_eq_zero (by rw [show edge base atlas column i k hi hk - (edge base atlas column j k hj hk + edge base atlas column i j hi hj) =
    -(edge base atlas column j k hj hk + -edge base atlas column i k hi hk + edge base atlas column i j hi hj) by abel, hz, neg_zero])

include column_closed in
theorem edge_diagonal (i : Fin N) {W : T.Opens} (hi : W ≤ atlas i) :
    edge base atlas column i i hi hi = 0 := by
  have h := triangle base atlas column column_closed i i i hi hi hi
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

variable (u : ∀ i j : Fin N, ∀ {W : T.Opens}, W ≤ atlas i → W ≤ atlas j → (Sec base W)ˣ)
  (u_comp : ∀ (i j k : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j)
    (hk : W ≤ atlas k), u i j hi hj * u j k hj hk = u i k hi hk)
  (u_restrict : ∀ (i j : Fin N) {W V : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j)
    (h : V ≤ W), Units.map (secRes base h).toMonoidHom (u i j hi hj) = u i j (h.trans hi) (h.trans hj))

def face (i j k : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j) (hk : W ≤ atlas k) :
    deRhamSec base W 3 :=
  deRhamWedge R (Sec base W) 1 2 (embedOne (unitDlog R (u j k hj hk))) (edge base atlas column i j hi hj)

private theorem dlog_map {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (f : B →ₐ[R] C) (z : Bˣ) :
    deRhamMap f 1 (embedOne (unitDlog R z)) =
      embedOne (unitDlog R (Units.map f.toMonoidHom z)) := by
  apply Subtype.ext
  simp [embedOne, unitDlog, Algebra.smul_def, deRhamAlgMap_algebraMap, deRhamAlgMap_ι, kaehlerMap_D]

include u_restrict in
theorem face_restrict (i j k : Fin N) {W V : T.Opens}
    (hi : W ≤ atlas i) (hj : W ≤ atlas j) (hk : W ≤ atlas k) (h : V ≤ W) :
    deRhamSecRes base h 3 (face base atlas column u i j k hi hj hk) = face base atlas column u i j k (h.trans hi) (h.trans hj) (h.trans hk) := by
  unfold face
  rw [deRhamMap_wedge (secRes base h) 1 2, dlog_map, u_restrict, ← edge_restrict base atlas column i j hi hj h]

def faces : cechObj base atlas 3 2 := fun α =>
  face base atlas column u (α 0) (α 1) (α 2) (opensInter_le _ α 0) (opensInter_le _ α 1) (opensInter_le _ α 2)

include u_comp u_restrict column_closed in
theorem closed : cechDiff base atlas 3 2 (faces base atlas column u) = 0 := by
  funext α
  change (∑ k : Fin 4, (-1 : ℤ)^k.val • deRhamSecRes base (opensInter_le_face atlas α k) 3
    (faces base atlas column u (α ∘ k.succAbove))) = 0
  rw [Fin.sum_univ_four]
  simp only [faces, face_restrict base atlas column u u_restrict]
  let h := opensInter_le atlas α
  change (1 : ℤ) • face base atlas column u (α 1) (α 2) (α 3) (h 1) (h 2) (h 3) +
    (-1 : ℤ) • face base atlas column u (α 0) (α 2) (α 3) (h 0) (h 2) (h 3) +
    (1 : ℤ) • face base atlas column u (α 0) (α 1) (α 3) (h 0) (h 1) (h 3) +
    (-1 : ℤ) • face base atlas column u (α 0) (α 1) (α 2) (h 0) (h 1) (h 2) = 0
  simp only [one_zsmul, neg_one_zsmul, face]
  rw [triangle base atlas column column_closed (α 0) (α 1) (α 2) (h 0) (h 1) (h 2),
    ← u_comp (α 1) (α 2) (α 3) (h 1) (h 2) (h 3), unitDlog_mul]
  simp only [map_add, LinearMap.add_apply]
  abel

include column_closed in
/-- The regular face is the boundary of the Cartier pole numerator in the
last frame. This identity keeps the factor of the actual local equation. -/
theorem pole_boundary (i j k : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j)
    (hk : W ≤ atlas k) (gⱼ gₖ : Sec base W) (hg : gⱼ = (u j k hj hk : Sec base W) * gₖ) :
    let num := fun (g : Sec base W) (e : deRhamSec base W 2) =>
      deRhamWedge R (Sec base W) 1 2 (embedOne (KaehlerDifferential.D R _ g)) e
    num gₖ (edge base atlas column j k hj hk) - num gₖ (edge base atlas column i k hi hk) +
      (↑(u j k hj hk)⁻¹ : Sec base W) • num gⱼ (edge base atlas column i j hi hj) =
        gₖ • face base atlas column u i j k hi hj hk := by
  dsimp only
  rw [hg, triangle base atlas column column_closed i j k hi hj hk]
  let z := u j k hj hk
  have hd : (↑z⁻¹ : Sec base W) • KaehlerDifferential.D R _ ((z : Sec base W) * gₖ) =
      KaehlerDifferential.D R _ gₖ + gₖ • unitDlog R z := by
    rw [Derivation.leibniz, smul_add, smul_smul, Units.inv_mul, one_smul, unitDlog, smul_comm gₖ]
  have hw := congrArg (fun a : Ω[Sec base W⁄R] =>
    deRhamWedge R (Sec base W) 1 2 (embedOne a) (edge base atlas column i j hi hj)) hd
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply] at hw
  unfold face
  rw [map_add, hw]
  abel

section FrameChange
variable (s : ∀ i : Fin N, ∀ {W : T.Opens}, W ≤ atlas i → (Sec base W)ˣ)
    (hs : ∀ (i : Fin N) {W V : T.Opens} (hi : W ≤ atlas i) (h : V ≤ W),
      Units.map (secRes base h).toMonoidHom (s i hi) = s i (h.trans hi))

/-- Rescale every local equation by its own unit. -/
def changedUnit (i j : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j) :=
  s i hi * u i j hi hj * (s j hj)⁻¹

private def lastUnit (_i j : Fin N) {W : T.Opens} (_hi : W ≤ atlas _i) (hj : W ≤ atlas j) := s j hj

/-- The regular edge added by changing Cartier frames uses the unit at the last vertex. -/
def frameCorrection : cechObj base atlas 3 1 := fun α =>
  let h := opensInter_le atlas α
  face base atlas column (lastUnit base atlas s) (α 0) (α 1) (α 1) (h 0) (h 1) (h 1)

include column_closed hs in
theorem frameCorrection_boundary :
    cechDiff base atlas 3 1 (frameCorrection base atlas column s) =
      faces base atlas column (changedUnit base atlas u s) - faces base atlas column u := by
  funext α
  let h := opensInter_le atlas α
  change (∑ k : Fin 3, (-1 : ℤ)^k.val • deRhamSecRes base (opensInter_le_face atlas α k) 3
    (frameCorrection base atlas column s (α ∘ k.succAbove))) = _ - _
  rw [Fin.sum_univ_three]
  have natural (i j : Fin N) {W V : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j) (e : V ≤ W) :
      Units.map (secRes base e).toMonoidHom (lastUnit base atlas s i j hi hj) =
        lastUnit base atlas s i j (e.trans hi) (e.trans hj) := hs j hj e
  simp only [frameCorrection, face_restrict base atlas column (lastUnit base atlas s) natural]
  change (1 : ℤ) • face base atlas column (lastUnit base atlas s) (α 1) (α 2) (α 2) (h 1) (h 2) (h 2) +
    (-1 : ℤ) • face base atlas column (lastUnit base atlas s) (α 0) (α 2) (α 2) (h 0) (h 2) (h 2) +
    (1 : ℤ) • face base atlas column (lastUnit base atlas s) (α 0) (α 1) (α 1) (h 0) (h 1) (h 1) =
      face base atlas column (changedUnit base atlas u s) (α 0) (α 1) (α 2) (h 0) (h 1) (h 2) -
      face base atlas column u (α 0) (α 1) (α 2) (h 0) (h 1) (h 2)
  simp only [one_zsmul, neg_one_zsmul, face, lastUnit, changedUnit, unitDlog_mul, CycleQ2SegreCech.unitDlog_inv]
  rw [triangle base atlas column column_closed (α 0) (α 1) (α 2) (h 0) (h 1) (h 2)]
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
  abel
end FrameChange

end CycleQ2CartierCechCup
end

#print axioms CycleQ2CartierCechCup.closed
#print axioms CycleQ2CartierCechCup.frameCorrection_boundary
