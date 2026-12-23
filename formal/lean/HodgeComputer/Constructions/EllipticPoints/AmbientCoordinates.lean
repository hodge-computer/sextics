import HodgeComputer.Constructions.EllipticPoints.AmbientClass
import HodgeComputer.Constructions.EllipticPoints.AmbientGlobal

/-!
# Coordinates of the affine ambient open

The open chart a = 1, v = χw, wJ ≠ 0 is represented by the very
localization B used for the Poincaré residue map. Its algebra maps are
specified by the five coordinates and the two invertibility conditions.
-/

noncomputable section
namespace EllipticPoints.Projective.Chart.Ambient
open Forms MvPolynomial

variable {T : Type} [CommRing T] [Algebra ℂ T]

theorem away_ext {R : Type} [CommRing R] [Algebra ℂ R] (d : R)
    (φ ψ : Localization.Away d →ₐ[ℂ] T)
    (e : φ.comp (away ℂ d) = ψ.comp (away ℂ d)) : φ = ψ := by
  apply AlgHom.ext
  intro a
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj d a
  change a * (away ℂ d d)^n = away ℂ d b at hb
  have h : ∀ r, φ (away ℂ d r) = ψ (away ℂ d r) := AlgHom.congr_fun e
  have hu : IsUnit (away ℂ d d) := IsLocalization.Away.algebraMap_isUnit _
  apply ((hu.map φ).pow n).mul_left_inj.mp
  rw [← map_pow,← map_mul,hb,h,map_pow,h,← map_pow,← map_mul,hb]

theorem ext (φ ψ : B →ₐ[ℂ] T) (hw : φ wb = ψ wb) (hx : ∀ i, φ (xb i) = ψ (xb i)) :
    φ = ψ := by
  apply away_ext f
  apply away_ext Z
  apply MvPolynomial.algHom_ext
  intro i
  cases i using Fin.cases with
  | zero => exact hw
  | succ i => exact hx i

def coordinates (χ : ℂ) : Index → B := atOne χ xb wb

theorem coord_eq (χ : ℂ) (φ : B →ₐ[ℂ] T) :
    φ ∘ coordinates χ = atOne χ (φ ∘ xb) (φ wb) := by
  funext i
  fin_cases i <;> simp [coordinates,atOne]

theorem coord_ext {χ : ℂ} (hn : χ ≠ 0) (φ ψ : B →ₐ[ℂ] T)
    (h : φ ∘ coordinates χ = ψ ∘ coordinates χ) : φ = ψ := by
  rw [coord_eq,coord_eq] at h
  apply ext
  · exact (hn.isUnit.map (algebraMap ℂ T)).mul_right_inj.mp (congrFun h 5)
  · intro i
    fin_cases i
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 3
    · exact congrFun h 4

theorem map_exists (b : Fin 4 → T) (t : T) (ht : IsUnit t) (hJ : IsUnit (J b t)) :
    ∃ φ : B →ₐ[ℂ] T, φ ∘ xb = b ∧ φ wb = t := by
  let ψ : Q →ₐ[ℂ] T := aeval (Fin.cons t b)
  have hZ : ψ Z = t := (aeval_X _ _).trans (Fin.cons_zero ..)
  have hY (i : Fin 4) : ψ (Y i) = b i := (aeval_X _ _).trans (Fin.cons_succ ..)
  let g := awayLift ψ Z (hZ.symm ▸ ht)
  have hg (a : Q) : g (ρ a) = ψ a := AlgHom.congr_fun (awayLift_comp ψ Z (hZ.symm ▸ ht)) a
  have hw : g w = t := (hg Z).trans hZ
  have hx (i : Fin 4) : g (x i) = b i := (hg (Y i)).trans (hY i)
  have he : g.comp (aeval x) = aeval b := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,hx]
  have hf : IsUnit (g f) := by
    rw [f,J,map_sub,map_pow,hw,← AlgHom.comp_apply,he]
    exact hJ
  let φ := awayLift g f hf
  have hφ (a : A) : φ (restrict a) = g a := AlgHom.congr_fun (awayLift_comp g f hf) a
  exact ⟨φ,funext (fun i => (hφ _).trans (hx i)),(hφ w).trans hw⟩

theorem atOne_exists (χ : ℂ) (hχ : χ^6 = -1) (y : Index → T) (h₀ : y 0 = 1)
    (hv : IsUnit (y 5)) (hF : IsUnit (aeval y F)) :
    ∃ φ : B →ₐ[ℂ] T, φ ∘ coordinates χ = y := by
  let t := rescale χ y
  have ht : IsUnit t := ((inv_ne_zero (root_ne hχ)).isUnit.map (algebraMap ℂ T)).mul hv
  have he : atOne χ (baseCoord y) t = y := by
    funext i
    fin_cases i <;> simp [atOne,baseCoord,t,rescale,← mul_assoc,← map_mul,
      mul_inv_cancel₀ (root_ne hχ),h₀]
  have hj : IsUnit (J (baseCoord y) t) := by
    have ha := F_chart (baseCoord y) χ hχ t
    rw [he] at ha
    rw [ha] at hF
    simpa using hF.neg
  obtain ⟨φ,hb,hw⟩ := map_exists _ _ ht hj
  exact ⟨φ,by rw [coord_eq,hb,hw,he]⟩

end EllipticPoints.Projective.Chart.Ambient
