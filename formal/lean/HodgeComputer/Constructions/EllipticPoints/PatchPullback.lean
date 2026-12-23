import HodgeComputer.Constructions.EllipticPoints.FrameSections

/-!
# Evaluation of projective coordinates after an affine pullback

We compute the map on sections using the isomorphism for D₊(f).
This identifies the formal Čech restriction with ordinary substitution.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham Forms

theorem chart_pullback {Y : Scheme} (V : Y.Opens) {A B : CommRingCat}
    (e : V.toScheme ≅ Spec A) (δ : A ⟶ Γ(Y,V))
    (he : e.hom.appTop = (Scheme.ΓSpecIso A).hom ≫ δ ≫ V.topIso.inv)
    (φ : A ⟶ B) (f : Spec B ⟶ Y) (hf : f = (Spec.map φ ≫ e.inv) ≫ V.ι)
    (h : (⊤ : (Spec B).Opens) ≤ f ⁻¹ᵁ V) :
    δ ≫ f.appLE V ⊤ h = φ ≫ (Scheme.ΓSpecIso B).inv := by
  subst f
  let m := Spec.map φ ≫ e.inv
  have hv : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by rw [V.ι_preimage_self]
  have e₁ : V.ι.appLE V ⊤ hv = V.topIso.inv := by
    rw [Scheme.Opens.ι_appLE]
    rfl
  have e₂ : m.appLE ⊤ ⊤ (le_preimage_top m ⊤) = m.appTop :=
    m.appLE_eq_app
  have e₃ : δ ≫ V.topIso.inv = (Scheme.ΓSpecIso A).inv ≫ e.hom.appTop := by
    rw [he, Iso.inv_hom_id_assoc]
  have e₄ := Scheme.Hom.appLE_comp_appLE m V.ι V ⊤ ⊤ hv (le_preimage_top m ⊤)
  rw [e₁, e₂] at e₄
  rw [← e₄, ← Category.assoc, e₃, Category.assoc, ← Scheme.Hom.comp_appTop,
    show m ≫ e.hom = Spec.map φ by rw [show m = _ from rfl, Category.assoc,
      Iso.inv_hom_id, Category.comp_id], Scheme.ΓSpecIso_inv_naturality]

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {f : Cone} {d : ℕ} (hf : f ∈ grade d) (hd : 0 < d)
  (φ : Part f →ₐ[ℂ] A) {j : space A ⟶ X}

theorem pull_patch (hj : j = specMap φ ≫ incl hf hd)
    (hover : j ≫ base = specBase ℂ A) {V : X.Opens} (hw : V ≤ patch f)
    (h : (⊤ : (space A).Opens) ≤ j ⁻¹ᵁ V) (a : Part f) :
    secPullback hover h (sectionMap hf hd hw a) = sectionAlg ℂ A (φ a) := by
  have hl : (⊤ : (space A).Opens) ≤ j ⁻¹ᵁ patch f := fun _ hz => hw (h hz)
  have he : j = (specMap φ ≫ (Proj.basicOpenIsoSpec grade f hf hd).inv) ≫ (patch f).ι := by
    rw [hj, Category.assoc]
    rfl
  have e := chart_pullback (patch f) (Proj.basicOpenIsoSpec grade f hf hd)
    (Proj.awayToSection grade f) (Proj.basicOpenToSpec_app_top grade f)
    (CommRingCat.ofHom φ.toRingHom) j he hl
  change ((Proj.awayToSection grade f) ≫ X.presheaf.map (homOfLE hw).op ≫ j.appLE V ⊤ h).hom a =
    ((CommRingCat.ofHom φ.toRingHom) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv).hom a
  rw [Scheme.Hom.map_appLE, e]

theorem pull_frame {i : Index} (ψ : Part (c i) →ₐ[ℂ] A)
    (hj : j = specMap ψ ≫ incl (c_mem i) (by decide))
    (hover : j ≫ base = specBase ℂ A) {V : X.Opens} (hw : V ≤ patch (c i))
    (h : (⊤ : (space A).Opens) ≤ j ⁻¹ᵁ V) :
    secPullback hover h ∘ frame hw = sectionAlg ℂ A ∘ (ψ ∘ ratio i) :=
  funext fun p => pull_patch _ _ ψ hj hover hw h (ratio i p)

end EllipticPoints.Projective
