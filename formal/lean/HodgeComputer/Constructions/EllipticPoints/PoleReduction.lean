import HodgeComputer.Constructions.EllipticPoints.LocalResidue
import HodgeComputer.Constructions.EllipticPoints.LocalClass

/-!
# Reduction of the ambient double pole in the exterior algebra

Write P = a³d³ and F = H+v⁶. Work in an arbitrary complex algebra,
with x an ambient coordinate tuple. In this file u is the inverse of F,
and a,b are inverses of two different (or equal) gradient entries.
No equation F = 0 is imposed in the ambient ring.
-/

noncomputable section
namespace EllipticPoints.Projective
open Interior HodgeComputer.CechDeRham MvPolynomial

variable {A : Type} [CommRing A] [Algebra ℂ A] (x : Index → A)

def ambientVolume : E A := w₀ (dx ∘ x) order

theorem d_omega : deRhamTotalDiff ℂ A (omegaForm x) = (6 : A) • ambientVolume x := by
  rw [omegaForm, d₁]
  norm_num [order, ambientVolume]

theorem omega_mem : omegaForm x ∈ power A 5 := mem₁ x x order

theorem vertexBase_mem (i : Index) : vertexBase x i ∈ power A 4 :=
  mem₂ x x (axis i) order

theorem arrow_omega (v : Index → A) :
    arrow x v * omegaForm x = (∑ p, x p * v p) • ambientVolume x := by
  have h (i : Index) : dx (x i) * omegaForm x = x i • ambientVolume x :=
    (exterior_dx x).wedge₁ x (mem_order i)
  simp only [arrow, Finset.sum_mul, smul_mul_assoc, h, smul_smul, ← Finset.sum_smul,
    mul_comm (v _) (x _)]

/-- The original form P Ω/F². -/
def doublePole (u : A) : deRhamModule ℂ A 5 :=
  ⟨(aeval x numerator * (u*u)) • omegaForm x, Submodule.smul_mem _ _ (omega_mem x)⟩

/-- The exact correction on Fᵢ ≠ 0 is the differential of this four-form. -/
def correction (i : Index) (a u : A) : deRhamModule ℂ A 4 :=
  ⟨(aeval x numerator * a * u) • vertexBase x i, Submodule.smul_mem _ _ (vertexBase_mem x i)⟩

/-- The reduced representative ∂ᵢ(P/Fᵢ) Ω/F. -/
def singlePole (i : Index) (a u : A) : deRhamModule ℂ A 5 :=
  ⟨(factor x i a * u) • omegaForm x, Submodule.smul_mem _ _ (omega_mem x)⟩

variable {x} {i j : Index} {a b u : A}

def poleJet (hu : aeval x F * u = 1) : Jet x (aeval x numerator * (u*u)) :=
  let inv := (Jet.polynomial x F homogeneous).inv hu
  (Jet.polynomial x numerator numerator_homogeneous).mul (inv.mul inv)

def correctionJet (ha : grad x F i * a = 1) (hu : aeval x F * u = 1) :
    Jet x (aeval x numerator * a * u) :=
  ((Jet.polynomial x numerator numerator_homogeneous).mul (inverseJet x ha)).mul
    ((Jet.polynomial x F homogeneous).inv hu)

theorem doublePole_closed (hu : aeval x F * u = 1) :
    deRhamDiff ℂ A 5 (doublePole x u) = 0 := by
  apply Subtype.ext
  change deRhamTotalDiff ℂ A ((aeval x numerator * (u*u)) • omegaForm x) = 0
  have hw : (poleJet hu).weight = -6 := rfl
  rw [d_smul, d_omega, (poleJet hu).differential, ← arrow, arrow_omega,
    (poleJet hu).euler, hw, Int.cast_neg, Int.cast_ofNat]
  module

theorem correction_slope (ha : grad x F i * a = 1) (hu : aeval x F * u = 1) :
    (correctionJet ha hu).slope i = factor x i a * u - aeval x numerator * (u*u) := by
  change aeval x numerator * a * -(u^2 * grad x F i) + u *
    (aeval x numerator * -(a^2 * grad x (pderiv i F) i) + a * grad x numerator i) = _
  rw [factor, show aeval x numerator * a * -(u^2 * grad x F i) =
    -(aeval x numerator * u^2 * (grad x F i * a)) by ring, ha]
  ring

/-- The equality of ambient five-forms. This includes the exact term,
the full Kähler differential, the Euler form and every scaling factor. -/
theorem reduce_pole (ha : grad x F i * a = 1) (hu : aeval x F * u = 1) :
    doublePole x u + deRhamDiff ℂ A 4 (correction x i a u) = singlePole x i a u := by
  apply Subtype.ext
  change (aeval x numerator * (u*u)) • omegaForm x +
    deRhamTotalDiff ℂ A ((aeval x numerator * a * u) • vertexBase x i) =
      (factor x i a * u) • omegaForm x
  have hw : (correctionJet ha hu).weight = -5 := rfl
  rw [d_smul, d_vertexBase, (correctionJet ha hu).differential, ← arrow, arrow_vertex,
    (correctionJet ha hu).euler, hw, Int.cast_neg, Int.cast_ofNat, correction_slope]
  module

theorem singlePole_closed (ha : grad x F i * a = 1) (hu : aeval x F * u = 1) :
    deRhamDiff ℂ A 5 (singlePole x i a u) = 0 := by
  rw [← reduce_pole ha hu, map_add, doublePole_closed hu, zero_add]
  exact (deRhamComplex ℂ A).d_d 4 _

theorem same_ambient_class (ha : grad x F i * a = 1) (hu : aeval x F * u = 1) :
    Forms.classOf (doublePole x u) (doublePole_closed hu) =
      Forms.classOf (singlePole x i a u) (singlePole_closed ha hu) := by
  apply ((deRhamComplex ℂ A).mkH_eq_mkH_iff 5 _ _ _ _).mpr
  apply ((deRhamComplex ℂ A).mem_boundaries_succ_iff 4 _).mpr
  refine ⟨-correction x i a u, ?_⟩
  change deRhamDiff ℂ A 4 (-correction x i a u) = doublePole x u - singlePole x i a u
  rw [map_neg, ← reduce_pole ha hu]
  abel

end EllipticPoints.Projective
