import HodgeComputer.Constructions.DoubleOctic.Homotopy
import HodgeComputer.Constructions.DoubleOctic.Transfer

/-!
# Descent of the tangent current

Only denominators from the spatial ring are inverted. This makes the
coefficient projection available on the entire deformation and allows
the fifth direction to disappear. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Movement

open DoubleOctic.CliffordMatrix DoubleOctic.Homotopy DoubleOctic.Transfer
noncomputable section

variable {P A T F : Type*} [CommRing P] [CommRing A] [CommRing T] [CommRing F]

theorem map_quad (i : A →+* T) (Y : Fin 5 → A) : quad (i ∘ Y) = i (quad Y) := by
  simp [quad]

theorem map_jac (i : A →+* T) (D : Fin 5 → Derivation ℤ A A)
    (E : Fin 5 → Derivation ℤ T T) (h : ∀ j x, E j (i x) = i (D j x)) (Y : Fin 5 → A) :
    (jac E (i ∘ Y)).det = i (jac D Y).det := by
  rw [RingHom.map_det]
  congr 1
  ext j k
  exact h k _

section Descent

variable (M : Submonoid P) [Algebra P A] [Algebra P F] [IsLocalization M F]

/-- A denominator from the smaller ring in the ideal (h,b). -/
def Denominator (b h : A) : Prop :=
  ∃ (p : P) (_ : p ∈ M) (a c : A), a * h + c * b = algebraMap P A p

variable (T : Type*) [CommRing T] [Algebra P T] [Algebra A T] [IsScalarTower P A T]
  [IsLocalization (Algebra.algebraMapSubmonoid A M) T]

omit [Algebra P T] [IsScalarTower P A T] in
theorem inverse_pair {b h : A} (hden : Denominator M b h) :
    ∃ U V : T, U * algebraMap A T h + V * algebraMap A T b = 1 := by
  obtain ⟨p, hp, a, c, h⟩ := hden
  let q : Algebra.algebraMapSubmonoid A M :=
    ⟨algebraMap P A p, Algebra.mem_algebraMapSubmonoid_of_mem (⟨p, hp⟩ : M)⟩
  obtain ⟨t, ht⟩ := (IsLocalization.map_units T q).exists_right_inv
  refine ⟨t * algebraMap A T a, t * algebraMap A T c, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, ← map_mul, ← map_mul, ← map_add, h, mul_comm]
  exact ht

/-- Descend the deformation on the localization back to the base.
The fifth derivative kills the spatial ring and is killed by the projection. -/
theorem descend [Algebra ℚ T] (D : Fin 5 → Derivation ℤ A A)
    (d : Fin 4 → Derivation ℤ P P)
    (hD : ∀ i j, Function.Commute (D i) (D j))
    (hsp : ∀ (i : Fin 4) p, D i.castSucc (algebraMap P A p) = algebraMap P A (d i p))
    (hvert : ∀ p, D (Fin.last 4) (algebraMap P A p) = 0)
    (m : A →ₗ[P] P) (hm : ∀ (i : Fin 4) a, m (D i.castSucc a) = d i (m a))
    (hk : ∀ a, m (D (Fin.last 4) a) = 0)
    (Y : Fin 5 → A) (hden : Denominator M (Y 1) (Y 3))
    (f : P) (hY : quad Y = algebraMap P A f) :
    let δ := fun i => DoubleOctic.LocalCalculus.extend M F (d i)
    ∃ w : Fin 4 → F, (∑ j, δ j (w j)) = algebraMap P F (m (jac D Y).det) ∧
      ∑ j, δ j (algebraMap P F f) * w j = 0 := by
  let N := Algebra.algebraMapSubmonoid A M
  let E := fun j => DoubleOctic.LocalCalculus.extend N T (D j)
  let δ := fun i => DoubleOctic.LocalCalculus.extend M F (d i)
  let i := algebraMap A T
  let φ := transfer M T F m
  have hi (j : Fin 5) (x : A) : E j (i x) = i (D j x) :=
    DoubleOctic.LocalCalculus.extend_map N T _ _
  have e : quad (i ∘ Y) = i (algebraMap P A f) := by rw [map_quad, hY]
  obtain ⟨U, V, h⟩ := inverse_pair M T hden
  have ht : E (Fin.last 4) (quad (i ∘ Y)) = 0 := by rw [e, hi, hvert, map_zero]
  have hg (j : Fin 4) (a : T) :
      φ (E j.castSucc (quad (i ∘ Y)) * a) = δ j (algebraMap P F f) * φ a := by
    rw [e, hi, hsp]
    exact (transfer_mul M m (d j f) a).trans
      (congrArg (· * φ a) (DoubleOctic.LocalCalculus.extend_map M F (d j) f).symm)
  have r := spatial_current E δ (fun j k => commute N (D j) (D k) (hD j k))
    (i ∘ Y) (U := U) (V := V) h (algebraMap P F f) φ.toAddMonoidHom ht
    (transfer_vertical M m _ hvert hk)
    (fun j => transfer_derivative M m _ _ (hsp j) (hm j)) hg
  rw [map_jac i D E hi Y] at r
  simpa only [LinearMap.toAddMonoidHom_coe, φ, i, transfer_apply] using r

end Descent
end
end DoubleOctic.Movement
