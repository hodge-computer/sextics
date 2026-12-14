import Proposal.GeometricWeightedCechEdges

/-! # The triangle component of the normalized triple-pole residue -/

noncomputable section
namespace CycleQ2TriplePoleTriangles

open CycleQ2WeightedEdgeOrientation (I signed)
open MvPolynomial HodgeComputer.CechDeRham CycleQ2WeightedHorizontal

private abbrev Face := Option (Bool × I × I)

private def flip : Face → Face := Option.map fun (s, i, j) => (!s, i, j)

/-- Contraction by three coordinate vectors in their displayed order. The
three interchanges with the Euler contraction contribute one extra minus. -/
private def face (i j k : I) : Face :=
  if i = j ∨ i = k ∨ j = k then none else
  let rest := (((List.finRange 5).erase i).erase j).erase k
  let inversions := (if j < i then 1 else 0) + (if k < i then 1 else 0) + (if k < j then 1 else 0)
  some ((i.val + j.val + k.val + inversions) % 2 == 1, rest.getD 0 0, rest.getD 1 0)

private def readFace {M : Type*} [AddCommGroup M] (H : I → I → M) : Face → M
  | none => 0
  | some (s, a, b) => signed s (H a b)

private theorem read_flip {M : Type*} [AddCommGroup M] (H : I → I → M) (t : Face) :
    readFace H (flip t) = -readFace H t := by
  rcases t with _ | ⟨s, a, b⟩
  · simp [flip, readFace]
  · cases s <;> simp [flip, readFace, signed]

private theorem face_swap : ∀ i j k : I, face j i k = flip (face i j k) ∧
    face i k j = flip (face i j k) := by decide

private def normalOrder (i j k l : I) : Fin 5 → I :=
  let rest := ((((List.finRange 5).erase i).erase j).erase k).erase l
  ![i,j,k,l,rest.getD 0 0]

private def sortedFace (s : Bool) (a b : I) : Face :=
  if a < b then some (s,a,b) else some (!s,b,a)

private theorem read_sorted {M : Type*} [AddCommGroup M] (H : I → I → M)
    (hs : ∀ i j, H i j = -H j i) (s : Bool) (a b : I) :
    readFace H (sortedFace s a b) = signed s (H a b) := by
  unfold sortedFace
  split
  · rfl
  · cases s <;> simp [readFace, signed, hs a b]

private def overall (i j k l : I) : Bool :=
  let m := normalOrder i j k l 4
  let s := ((face j k l).getD (false,0,0)).1
  if i < m then s else !s

private theorem quadruple : ∀ i j k l : I, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    let e := normalOrder i j k l
    let s := overall i j k l
    Function.Bijective e ∧
    face j k l = sortedFace s i (e 4) ∧ flip (face i k l) = sortedFace s j (e 4) ∧
    face i j l = sortedFace s k (e 4) ∧ flip (face i j k) = sortedFace s l (e 4) := by decide

variable (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]

private def H (w : I → ℕ) (x : I → A) (a b : I) : deRhamModule K A 1 :=
  chartForm K w x a [b]

private theorem H_swap (w : I → ℕ) (x : I → A) (a b : I) :
    H K w x a b = -H K w x b a := by
  apply Subtype.ext
  simp [H,chartForm,horizontal,wedge,sub_eq_add_neg,add_comm]

private theorem H_diag (w : I → ℕ) (x : I → A) (a : I) : H K w x a a = 0 := by
  apply Subtype.ext
  simp [H,chartForm,horizontal,wedge]

/-- The one-form on three gradient charts for the normalized pole-three
residue of the numerator p. Indices may repeat in the full Čech nerve. -/
def triangleForm (w : I → ℕ) (x u : I → A) (p : A) (i j k : I) : deRhamModule K A 1 :=
  (p * u i * u j * u k) • readFace (H K w x) (face i j k)

/-- Degenerate ordered triples carry the zero triangle one-form. -/
theorem triangleForm_repeat (w : I → ℕ) (x u : I → A) (p : A) (a b : I) :
    triangleForm K w x u p a a b = 0 ∧ triangleForm K w x u p a b a = 0 ∧
      triangleForm K w x u p b a a = 0 := by
  simp [triangleForm,face,readFace]

/-- The three contractions through the Euler vector give the negative of the
common orientation on the ordered pairs of gradient charts. -/
theorem triangleForm_on_order (w : I → ℕ) (x u : I → A) (p : A)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let e := CycleQ2WeightedEdgeOrientation.tripleOrder i j k
    triangleForm K w x u p i j k =
      (p * u i * u j * u k) • signed (CycleQ2WeightedEdgeOrientation.tripleOdd i j k)
        (-chartForm K w x (e 3) [e 4]) := by
  have table : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c →
      face a b c = some (!(CycleQ2WeightedEdgeOrientation.tripleOdd a b c),
        CycleQ2WeightedEdgeOrientation.tripleOrder a b c 3,
        CycleQ2WeightedEdgeOrientation.tripleOrder a b c 4) := by decide
  dsimp only
  rw [triangleForm,table i j k hij hik hjk]
  cases hs : CycleQ2WeightedEdgeOrientation.tripleOdd i j k <;> simp [readFace,H,signed]

private theorem swaps (w : I → ℕ) (x u : I → A) (p : A) (i j k : I) :
    triangleForm K w x u p j i k = -triangleForm K w x u p i j k ∧
    triangleForm K w x u p i k j = -triangleForm K w x u p i j k := by
  unfold triangleForm
  rw [(face_swap i j k).1, (face_swap i j k).2, read_flip, smul_neg, smul_neg,
    mul_right_comm p (u j) (u i), mul_right_comm (p * u i) (u k) (u j)]
  exact ⟨rfl, rfl⟩

private theorem ordered_zero (w : I → ℕ) {d : ℕ} (e : Fin 5 ≃ I)
    (φ : MvPolynomial I K →ₐ[K] A) (f : MvPolynomial I K) (p : A)
    (hw : f.IsWeightedHomogeneous w d) (hf : φ f = 0) (u : I → A)
    (hinv : ∀ t : Fin 4, u (e t.castSucc) * φ (pderiv (e t.castSucc) f) = 1) :
    let h := fun t : Fin 5 => H K w (fun i => φ (X i)) (e t) (e 4)
    (p * u (e 1) * u (e 2) * u (e 3)) • h 0 + (p * u (e 0) * u (e 2) * u (e 3)) • h 1 +
      (p * u (e 0) * u (e 1) * u (e 3)) • h 2 + (p * u (e 0) * u (e 1) * u (e 2)) • h 3 = 0 := by
  let h := fun t : Fin 5 => H K w (fun i => φ (X i)) (e t) (e 4)
  let b := fun t : Fin 5 => φ (pderiv (e t) f)
  have hz : ∑ t : Fin 5, b t • h t = 0 :=
    (e.sum_comp (fun i => φ (pderiv i f) • H K w (fun i => φ (X i)) i (e 4))).trans
      (polynomial_conormal_sum w φ f hw hf [e 4])
  have hr : h 4 = 0 := H_diag K w _ _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.reduceSucc, hr, smul_zero] at hz
  let c := p * u (e 0) * u (e 1) * u (e 2) * u (e 3)
  have h' := congrArg (c • ·) hz
  simp only [smul_add, smul_smul, smul_zero] at h'
  have hu0 : u (e 0) * φ (pderiv (e 0) f) = 1 := hinv 0
  have hu1 : u (e 1) * φ (pderiv (e 1) f) = 1 := hinv 1
  have hu2 : u (e 2) * φ (pderiv (e 2) f) = 1 := hinv 2
  have hu3 : u (e 3) * φ (pderiv (e 3) f) = 1 := hinv 3
  have q₀ : c * b 0 = p * u (e 1) * u (e 2) * u (e 3) := by
    dsimp [c,b]; linear_combination p * u (e 1) * u (e 2) * u (e 3) * hu0
  have q₁ : c * b 1 = p * u (e 0) * u (e 2) * u (e 3) := by
    dsimp [c,b]; linear_combination p * u (e 0) * u (e 2) * u (e 3) * hu1
  have q₂ : c * b 2 = p * u (e 0) * u (e 1) * u (e 3) := by
    dsimp [c,b]; linear_combination p * u (e 0) * u (e 1) * u (e 3) * hu2
  have q₃ : c * b 3 = p * u (e 0) * u (e 1) * u (e 2) := by
    dsimp [c,b]; linear_combination p * u (e 0) * u (e 1) * u (e 2) * hu3
  simpa only [q₀,q₁,q₂,q₃,add_assoc] using h'

/-- The signed coboundary of the actual pole-three triangle form vanishes
on every ordered quadruple of homogeneous gradient charts. -/
theorem coboundary (w : I → ℕ) {d : ℕ} (φ : MvPolynomial I K →ₐ[K] A)
    (f p : MvPolynomial I K) (hw : f.IsWeightedHomogeneous w d) (hf : φ f = 0)
    (u : I → A) (i j k l : I)
    (hi : u i * φ (pderiv i f) = 1) (hj : u j * φ (pderiv j f) = 1)
    (hk : u k * φ (pderiv k f) = 1) (hl : u l * φ (pderiv l f) = 1) :
    let r := triangleForm K w (fun n => φ (X n)) u (φ p)
    r j k l - r i k l + r i j l - r i j k = 0 := by
  let x := fun n => φ (X n)
  let r := triangleForm K w x u (φ p)
  change r j k l - r i k l + r i j l - r i j k = 0
  have diag (a b : I) : r a a b = 0 ∧ r a b a = 0 ∧ r b a a = 0 := by
    simp [r,triangleForm,face,readFace]
  have swap (a b c : I) : r b a c = -r a b c ∧ r a c b = -r a b c := swaps K w x u (φ p) a b c
  by_cases hij : i = j
  · subst j; simp [(diag i l).1, (diag i k).1]
  by_cases hik : i = k
  · subst k; rw [(swap i j l).1,(diag i l).1,(diag i j).2.1]; abel
  by_cases hil : i = l
  · subst l; rw [(swap j i k).2,(swap i j k).1,(diag i k).2.1,(diag i j).2.1]; abel
  by_cases hjk : j = k
  · subst k; simp [(diag j l).1,(diag j i).2.2]
  by_cases hjl : j = l
  · subst l; rw [(diag j k).2.1,(diag j i).2.2,(swap i j k).2]; abel
  by_cases hkl : k = l
  · subst l; simp [(diag k j).2.2,(diag k i).2.2]
  obtain ⟨he,q0,q1,q2,q3⟩ := quadruple i j k l hij hik hil hjk hjl hkl
  let e := Equiv.ofBijective _ he
  have hu (t : Fin 4) : u (e t.castSucc) * φ (pderiv (e t.castSucc) f) = 1 := by
    fin_cases t
    exact hi
    exact hj
    exact hk
    exact hl
  have hz := ordered_zero K w e φ f (φ p) hw hf u hu
  let m := normalOrder i j k l 4
  let h := H K w x
  change (φ p * u j * u k * u l) • h i m + (φ p * u i * u k * u l) • h j m +
    (φ p * u i * u j * u l) • h k m + (φ p * u i * u j * u k) • h l m = 0 at hz
  dsimp only [r,triangleForm]
  have rt (s : Bool) (a b : I) := read_sorted (H K w x) (H_swap K w x) s a b
  have n₁ := congrArg (fun t => (φ p * u i * u k * u l) • readFace (H K w x) t) q1
  have n₃ := congrArg (fun t => (φ p * u i * u j * u k) • readFace (H K w x) t) q3
  simp only [read_flip,smul_neg,rt] at n₁ n₃
  simp only [sub_eq_add_neg,q0,q2,n₁,n₃,rt]
  cases overall i j k l with
  | false => exact hz
  | true =>
    simp only [signed,ite_true,smul_neg,← neg_add]
    exact congrArg Neg.neg hz |>.trans neg_zero

open CycleQ2DoublePoleWeights (sexticWeight scale scaleInverse eval_scale)

private theorem face_weight : ∀ i j k : I,
    (face i j k).all (fun q => 12 + sexticWeight q.2.1 + sexticWeight q.2.2 ==
      (6 - sexticWeight i) + (6 - sexticWeight j) + (6 - sexticWeight k)) = true := by decide

/-- Pullback of the pole-three triangle commutes with coordinate restriction. -/
theorem triangleForm_map {B : Type} [CommRing B] [Algebra K B] (g : A →ₐ[K] B)
    (w : I → ℕ) (x u : I → A) (p : A) (i j k : I) :
    deRhamMap g 1 (triangleForm K w x u p i j k) =
      triangleForm K w (g ∘ x) (g ∘ u) (g p) i j k := by
  have semilin (r : A) (ω : deRhamModule K A 1) :
      deRhamMap g 1 (r • ω) = g r • deRhamMap g 1 ω := by
    apply Subtype.ext
    change deRhamAlgMap g (r • ω.val) = g r • deRhamAlgMap g ω.val
    rw [Algebra.smul_def,map_mul,deRhamAlgMap_algebraMap,← Algebra.smul_def]
  simp only [triangleForm,semilin,map_mul,Function.comp_apply]
  cases hv : face i j k with
  | none => simp [readFace]
  | some q =>
    obtain ⟨s,a,b⟩ := q
    cases s <;> simp only [readFace,signed,ite_true,Bool.false_eq_true,ite_false,map_neg,H]
    all_goals erw [chartForm_map K g w x a [b]]

/-- A weight-twelve numerator cancels the weights of the three inverse normals
and the remaining Euler one-form, including a nonconstant change of frame. -/
theorem triangleForm_rescale (z : Aˣ) (x u : I → A) (p : MvPolynomial I K)
    (hp : p.IsWeightedHomogeneous sexticWeight 12) (i j k : I) :
    triangleForm K sexticWeight (scale sexticWeight (z : A) x)
      (fun m => scaleInverse z (6 - sexticWeight m) (u m))
      (aeval (scale sexticWeight (z : A) x) p) i j k =
      triangleForm K sexticWeight x u (aeval x p) i j k := by
  have hw := face_weight i j k
  unfold triangleForm
  cases he : face i j k with
  | none => simp [readFace]
  | some q =>
    obtain ⟨s,a,b⟩ := q
    simp [he] at hw
    have cancel : (z : A)^(12 + sexticWeight a + sexticWeight b) *
        ((↑z⁻¹ : A)^(6 - sexticWeight i) * (↑z⁻¹ : A)^(6 - sexticWeight j) *
          (↑z⁻¹ : A)^(6 - sexticWeight k)) = 1 := by
      rw [← pow_add,← pow_add,hw,← mul_pow]; simp
    rw [pow_add,pow_add] at cancel
    have hr := chartForm_rescale K z sexticWeight x a [b]
    change H K sexticWeight (scale sexticWeight (z : A) x) a b =
      (z : A)^([a,b].map sexticWeight).sum • H K sexticWeight x a b at hr
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,pow_add] at hr
    have hc : ((z : A)^12 * aeval x p * scaleInverse z (6 - sexticWeight i) (u i) *
        scaleInverse z (6 - sexticWeight j) (u j) * scaleInverse z (6 - sexticWeight k) (u k)) *
        ((z : A)^sexticWeight a * (z : A)^sexticWeight b) = (aeval x p * u i * u j * u k) := by
      unfold scaleInverse
      calc
        _ = (((z : A)^12 * (z : A)^sexticWeight a * (z : A)^sexticWeight b) *
          ((↑z⁻¹ : A)^(6 - sexticWeight i) * (↑z⁻¹ : A)^(6 - sexticWeight j) *
            (↑z⁻¹ : A)^(6 - sexticWeight k))) * (aeval x p * u i * u j * u k) := by ring
        _ = _ := by rw [cancel,one_mul]
    cases s <;> simp only [readFace,signed,ite_true,Bool.false_eq_true,ite_false,eval_scale hp,hr,
      smul_neg,smul_smul,hc]

/-- Restriction between any two coordinate frames used by three gradient charts. -/
theorem triangleForm_changeFrame {B : Type} [CommRing B] [Algebra K B]
    (g : A →ₐ[K] B) (z : Bˣ) (x u : I → A) (y v : I → B)
    (hxy : g ∘ x = scale sexticWeight (z : B) y) (f p : MvPolynomial I K)
    (hf : f.IsWeightedHomogeneous sexticWeight 6) (hp : p.IsWeightedHomogeneous sexticWeight 12)
    (i j k : I) (hi : u i * aeval x (pderiv i f) = 1) (hj : u j * aeval x (pderiv j f) = 1)
    (hk : u k * aeval x (pderiv k f) = 1) (hi' : v i * aeval y (pderiv i f) = 1)
    (hj' : v j * aeval y (pderiv j f) = 1) (hk' : v k * aeval y (pderiv k f) = 1) :
    deRhamMap g 1 (triangleForm K sexticWeight x u (aeval x p) i j k) =
      triangleForm K sexticWeight y v (aeval y p) i j k := by
  have equ (m : I) (h : u m * aeval x (pderiv m f) = 1) (h' : v m * aeval y (pderiv m f) = 1) :=
    CycleQ2WeightedCechEdges.gradientInverse_changeFrame K g z x y hxy f hf m (u m) (v m) h h'
  rw [triangleForm_map,comp_aeval_apply]
  change triangleForm K sexticWeight (g ∘ x) (g ∘ u) (aeval (g ∘ x) p) i j k = _
  rw [hxy,← triangleForm_rescale K z y v p hp i j k]
  simp only [triangleForm,Function.comp_apply,equ i hi hi',equ j hj hj',equ k hk hk']

end CycleQ2TriplePoleTriangles

#print axioms CycleQ2TriplePoleTriangles.coboundary

#print axioms CycleQ2TriplePoleTriangles.triangleForm_changeFrame

#print axioms CycleQ2TriplePoleTriangles.triangleForm_on_order
