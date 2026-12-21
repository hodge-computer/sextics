import Proposal.PowerCurrent
import Proposal.PowerSurvival
import Proposal.PowerLinear

/-!
# Projection of the two-parameter determinant

The observed coefficient specializes from an integral Cramer coordinate.
Separating that coordinate from the sum of the two derivative images gives
a homogeneous rational divergence. The Cramer row only reads the marked
grade, so the two reflections preserve the obstruction after projection.
-/

set_option autoImplicit false

namespace Power.Eight

open MvPolynomial DoubleOctic.Homotopy DoubleOctic.Projection Power.Grading Power.Family
noncomputable section

variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L]
  [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

private theorem separate (d e : Derivation K L L) (u : L)
    (hu : ∀ a b, u ≠ d a + e b) :
    ∃ m : L →ₗ[K] K, (∀ x, m (d x) = 0) ∧ (∀ x, m (e x) = 0) ∧ m u = 1 := by
  let D := d.toLinearMap.coprod e.toLinearMap
  let N := LinearMap.range D
  have h : N.mkQ u ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    rintro ⟨⟨a, b⟩, he⟩
    exact hu a b he.symm
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K h
  have hzero (a b : L) : (g.comp N.mkQ) (d a + e b) = 0 := by
    have hz : N.mkQ (d a + e b) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨(a, b), rfl⟩
    rw [LinearMap.comp_apply, hz, map_zero]
  exact ⟨g.comp N.mkQ, fun x => by simpa using hzero x 0,
    fun x => by simpa using hzero 0 x, hg⟩

/-- The Cramer coordinate only tests coefficients of the same grade as the mark. -/
private theorem row_cut (f p : Poly K) :
    Survival.row f (cut (18, 1, 0) p) = Survival.row f p := by
  have hm : wt Survival.mark = (18, 1, 0) := by
    simp [wt, Survival.mark]
    decide
  have he : (fun i : Power.Labels.Label (wt Survival.mark) ↦
      (cut (18, 1, 0) p).coeff i.val) = fun i ↦ p.coeff i.val := by
    funext i
    rw [cut_coeff, ite_eq_left (i.property.trans hm)]
  rw [Survival.row, Survival.row, he]

/-- A mixed obstruction after diagonal specialization gives a nonzero spatial class. -/
theorem powerSeed [CharZero K] [CharZero F] [CharZero L]
    (hL : Algebra.trdeg K L ≤ 2) (d e : Derivation K L L) (hde : Function.Commute d e)
    (A : Subring L) {S : Type} [CommRing S] [Nontrivial S] [CharP S 7] (T : A →+* S)
    (f : Poly K) (Y : Fin 8 → Poly L)
    (hy : qform Y = MvPolynomial.map (algebraMap K L) f) (hc : Cuts Y)
    (hp : Pure (6, 0, 0) f) (J₀ : Poly A)
    (hJ : MvPolynomial.map A.subtype J₀ =
      (jac (eight (d.restrictScalars ℤ) (e.restrictScalars ℤ)) Y).det)
    (hh : (MvPolynomial.map A.subtype J₀).IsHomogeneous 18)
    (f₀ : Poly A) (hf : MvPolynomial.map A.subtype f₀ = MvPolynomial.map (algebraMap K L) f)
    (hdiag : MvPolynomial.map T f₀ = ∑ i : Fin 6, C (![2, 5, 2, 6, 5, 1] i) * X i ^ 6)
    (hobs : ∀ u : A, T u = (MvPolynomial.map T J₀).coeff
      (Finsupp.equivFunOnFinite.symm ![4, 1, 4, 1, 4, 4]) → ∀ a b : L, u.val ≠ d a + e b) :
    ∃ G : Poly K, Pure (18, 1, 0) G ∧ G ∉ gradient f ∧
      ∃ w : Fin 6 → F, (∑ i, PowerData.spatial K F i (w i)) =
        algebraMap (Poly K) F G / (algebraMap (Poly K) F f)^4 := by
  change MvPolynomial.map T f₀ = Survival.diagonal S at hdiag
  let u := Survival.row f₀ J₀
  have hu : T u = (MvPolynomial.map T J₀).coeff Survival.mark := by
    rw [show u = Survival.row f₀ J₀ from rfl, Survival.row_map, hdiag, Survival.diagonal_row]
  obtain ⟨m, hd, he, hm⟩ := separate d e u.val (hobs u hu)
  let G := project m (MvPolynomial.map A.subtype J₀)
  have hG : G.IsHomogeneous 18 := by
    intro a ha
    apply hh
    intro hz
    exact ha ((congrArg m hz).trans (map_zero _))
  refine ⟨cut (18, 1, 0) G, pure_cut _ _, ?_, ?_⟩
  · apply Survival.survives T hf hdiag hp
    unfold G
    rw [row_cut, Survival.row_project, ← hf, ← Survival.row_map]
    exact ne_zero_of_eq_one hm
  · obtain ⟨w, hw⟩ := current (F := F) hL d e hde m hd he f Y hy hc
    rw [← hJ] at hw
    exact Power.Linear.cut_divergence hp hG w hw

end
end Power.Eight
