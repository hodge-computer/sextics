import Proposal.GeometricLiteralTorusTopTrace

/-! The derived top-degree comparison, moved unchanged out of
`GeometricAffineExteriorAcyclicity.lean` (it is independent of the canonical section trace).

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

/-! The top-degree comparison uses the original source Mayer--Vietoris
triangles and affine representatives. No total-complex comparison or
degeneration of a spectral sequence is supplied as an assumption. -/

noncomputable section

namespace CycleQ2DerivedSourceBoundary

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasDerivedCategory.{w} C] [HasExt.{w} C]

private abbrev E := DerivedCategory.singleFunctor C 0
private abbrev shiftOne := shiftFunctor (DerivedCategory C) (1 : ℤ)

/-- The actual source connecting map, with the target shifted by one. -/
def connecting {S : ShortComplex C} (hS : S.ShortExact)
    (T : DerivedCategory C) (n : ℤ) :
    (E.obj S.X₁ ⟶ T⟦n⟧) →+ (E.obj S.X₃ ⟶ T⟦n+1⟧) where
  toFun a := hS.singleδ ≫ shiftOne.map a ≫
    (shiftFunctorAdd (DerivedCategory C) n 1).inv.app T
  map_zero' := by simp
  map_add' a b := by simp [Functor.map_add,Preadditive.comp_add,Preadditive.add_comp]

theorem connecting_image {S : ShortComplex C} (hS : S.ShortExact)
    (T : DerivedCategory C) (n : ℤ) (b : E.obj S.X₂ ⟶ T⟦n⟧) :
    connecting hS T n (E.map S.f ≫ b) = 0 := by
  have hz : hS.singleδ ≫ shiftOne.map (E.map S.f) = 0 :=
    comp_distTriang_mor_zero₃₁ hS.singleTriangle hS.singleTriangle_distinguished
  change hS.singleδ ≫ shiftOne.map (E.map S.f ≫ b) ≫ _ = 0
  simp only [Functor.map_comp,← Category.assoc,hz,zero_comp]

theorem connecting_eq_zero_iff {S : ShortComplex C} (hS : S.ShortExact)
    (T : DerivedCategory C) (n : ℤ) (a : E.obj S.X₁ ⟶ T⟦n⟧) :
    connecting hS T n a = 0 ↔ ∃ b : E.obj S.X₂ ⟶ T⟦n⟧, E.map S.f ≫ b = a := by
  constructor
  · intro ha
    have hz : hS.extClass.hom ≫ shiftOne.map a = 0 := by
      rw [hS.extClass_hom]
      apply (cancel_mono ((shiftFunctorAdd (DerivedCategory C) n 1).inv.app T)).mp
      simpa only [Category.assoc,zero_comp] using ha
    obtain ⟨b,hb⟩ := CycleQ2LogDetection.extension_of_connecting_zero hS a hz
    exact ⟨b,hb.symm⟩
  · rintro ⟨b,rfl⟩
    exact connecting_image hS T n b

/-- Vanishing on the two middle source summands makes the source
connecting map surjective. -/
theorem connecting_surjective {S : ShortComplex C} (hS : S.ShortExact)
    (T : DerivedCategory C) (n : ℤ)
    (hmid : ∀ b : E.obj S.X₂ ⟶ T⟦n+1⟧, b = 0) :
    Function.Surjective (connecting hS T n) := by
  intro y
  obtain ⟨c,hc⟩ := hS.singleTriangle.yoneda_exact₃
    hS.singleTriangle_distinguished y (hmid _)
  let J := (shiftFunctorAdd (DerivedCategory C) n 1).app T
  refine ⟨shiftOne.preimage (c ≫ J.hom),?_⟩
  change hS.singleδ ≫ shiftOne.map (shiftOne.preimage (c ≫ J.hom)) ≫ J.inv = y
  simpa only [Functor.map_preimage,Category.assoc,J.hom_inv_id,Category.comp_id] using hc.symm

/-- Naturality uses the morphism of the original short exact source
triangles, including their prescribed signs. -/
theorem connecting_natural {S R : ShortComplex C}
    (hS : S.ShortExact) (hR : R.ShortExact) (m : S ⟶ R)
    (T : DerivedCategory C) (n : ℤ) (a : E.obj R.X₁ ⟶ T⟦n⟧) :
    E.map m.τ₃ ≫ connecting hR T n a =
      connecting hS T n (E.map m.τ₁ ≫ a) := by
  have hm := (ShortComplex.ShortExact.singleTriangle.map hS hR m).comm₃
  change E.map m.τ₃ ≫ hR.singleδ = hS.singleδ ≫ shiftOne.map (E.map m.τ₁) at hm
  change E.map m.τ₃ ≫ (hR.singleδ ≫ shiftOne.map a ≫ _) =
    hS.singleδ ≫ shiftOne.map (E.map m.τ₁ ≫ a) ≫ _
  simpa only [Category.assoc,Functor.map_comp] using
    congrArg (fun v => v ≫ shiftOne.map a ≫
      (shiftFunctorAdd (DerivedCategory C) n 1).inv.app T) hm

end CycleQ2DerivedSourceBoundary

namespace CycleQ2DerivedCoverTop

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf freeOpen)
open CycleQ2MayerVietorisRestriction (freeOpenSheaf)
open CycleQ2ThreeOpenCechH2 (TripleOpen)
open CycleQ2FourOpenH3 (QuadOpen)

variable {X : TopCat.{0}}
local instance : HasExt.{1} (AbSheaf X) := HasExt.standard _
local instance : HasDerivedCategory.{1} (AbSheaf X) := HasDerivedCategory.standard _
private abbrev E := DerivedCategory.singleFunctor (AbSheaf X) 0

variable (T : DerivedCategory (AbSheaf X))

abbrev H (n : ℤ) (U : Opens X) := E.obj (freeOpen U) ⟶ T⟦n⟧

def restriction (n : ℤ) {U V : Opens X} (h : U ≤ V) : H T n V →+ H T n U where
  toFun a := E.map ((freeOpenSheaf (X := X)).map (homOfLE h)) ≫ a
  map_zero' := by simp
  map_add' a b := Preadditive.comp_add _ _ _ _ a b

theorem restriction_comp (n : ℤ) {U V W : Opens X} (h : U ≤ V) (j : V ≤ W)
    (a : H T n W) : restriction T n h (restriction T n j a) =
      restriction T n (h.trans j) a := by
  change E.map _ ≫ (E.map _ ≫ a) = E.map _ ≫ a
  rw [← Category.assoc,← Functor.map_comp,← Functor.map_comp]
  rfl

theorem restriction_self (n : ℤ) (U : Opens X) (a : H T n U) :
    restriction T n (le_refl U) a = a := by
  change E.map ((freeOpenSheaf (X := X)).map (𝟙 U)) ≫ a = a
  rw [Functor.map_id,Functor.map_id,Category.id_comp]

def restrictionEquiv (n : ℤ) {U V : Opens X} (h : U = V) : H T n U ≃+ H T n V where
  toFun := restriction T n h.ge
  invFun := restriction T n h.le
  left_inv a := by rw [restriction_comp,restriction_self]
  right_inv a := by rw [restriction_comp,restriction_self]
  map_add' a b := map_add (restriction T n h.ge) a b

def delta (S : (Opens.grothendieckTopology X).MayerVietorisSquare) (n : ℤ) :
    H T n S.X₁ →+ H T (n+1) S.X₄ :=
  CycleQ2DerivedSourceBoundary.connecting S.shortComplex_shortExact T n

theorem delta_pair_zero (S : (Opens.grothendieckTopology X).MayerVietorisSquare)
    (n : ℤ) (a : H T n S.X₂) (b : H T n S.X₃) :
    delta T S n (restriction T n S.f₁₂.le a - restriction T n S.f₁₃.le b) = 0 := by
  let v : E.obj S.shortComplex.X₂ ⟶ T⟦n⟧ :=
    E.map biprod.fst ≫ a + E.map biprod.snd ≫ b
  have hv : E.map S.shortComplex.f ≫ v =
      restriction T n S.f₁₂.le a - restriction T n S.f₁₃.le b := by
    change E.map (biprod.lift _ (-_)) ≫ v = E.map _ ≫ a - E.map _ ≫ b
    simp only [v,Preadditive.comp_add,← Category.assoc,← Functor.map_comp,
      biprod.lift_fst,biprod.lift_snd,Functor.map_neg,Preadditive.neg_comp,sub_eq_add_neg]
  rw [← hv]
  exact CycleQ2DerivedSourceBoundary.connecting_image S.shortComplex_shortExact T n v

theorem delta_left_zero (S : (Opens.grothendieckTopology X).MayerVietorisSquare)
    (n : ℤ) (a : H T n S.X₂) : delta T S n (restriction T n S.f₁₂.le a) = 0 := by
  simpa only [map_zero,sub_zero] using delta_pair_zero T S n a 0

theorem delta_right_zero (S : (Opens.grothendieckTopology X).MayerVietorisSquare)
    (n : ℤ) (b : H T n S.X₃) : delta T S n (restriction T n S.f₁₃.le b) = 0 := by
  simpa only [map_zero,map_neg,zero_sub,neg_neg] using delta_pair_zero T S n 0 (-b)

theorem delta_eq_zero_iff (S : (Opens.grothendieckTopology X).MayerVietorisSquare)
    (n : ℤ) (x : H T n S.X₁) : delta T S n x = 0 ↔
    ∃ (a : H T n S.X₂) (b : H T n S.X₃),
      restriction T n S.f₁₂.le a - restriction T n S.f₁₃.le b = x := by
  constructor
  · intro hx
    obtain ⟨v,hv⟩ := (CycleQ2DerivedSourceBoundary.connecting_eq_zero_iff
      S.shortComplex_shortExact T n x).mp hx
    refine ⟨E.map biprod.inl ≫ v,E.map biprod.inr ≫ v,?_⟩
    change E.map (biprod.lift _ (-_)) ≫ v = x at hv
    change E.map _ ≫ (E.map biprod.inl ≫ v) - E.map _ ≫ (E.map biprod.inr ≫ v) = x
    simpa only [biprod.lift_eq,Functor.map_add,Functor.map_comp,Functor.map_neg,
      Preadditive.add_comp,Preadditive.neg_comp,Category.assoc,sub_eq_add_neg] using hv
  · rintro ⟨a,b,rfl⟩
    exact delta_pair_zero T S n a b

theorem delta_surjective (S : (Opens.grothendieckTopology X).MayerVietorisSquare)
    (n : ℤ) (h₂ : Subsingleton (H T (n+1) S.X₂))
    (h₃ : Subsingleton (H T (n+1) S.X₃)) : Function.Surjective (delta T S n) := by
  apply CycleQ2DerivedSourceBoundary.connecting_surjective S.shortComplex_shortExact T n
  intro b
  have hi : E.map (biprod.inl : freeOpen S.X₂ ⟶ freeOpen S.X₂ ⊞ freeOpen S.X₃) ≫ b = 0 :=
    h₂.elim _ _
  have hj : E.map (biprod.inr : freeOpen S.X₃ ⟶ freeOpen S.X₂ ⊞ freeOpen S.X₃) ≫ b = 0 :=
    h₃.elim _ _
  calc
    b = E.map (𝟙 (freeOpen S.X₂ ⊞ freeOpen S.X₃)) ≫ b := by simp
    _ = E.map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ b := by
      rw [biprod.total]
    _ = 0 := by
      simp only [Functor.map_add,Functor.map_comp,Preadditive.add_comp,
        Category.assoc,hi,hj,comp_zero,add_zero]

theorem union_zero (S : (Opens.grothendieckTopology X).MayerVietorisSquare)
    (n : ℤ) (h₁ : Subsingleton (H T n S.X₁))
    (h₂ : Subsingleton (H T (n+1) S.X₂)) (h₃ : Subsingleton (H T (n+1) S.X₃)) :
    Subsingleton (H T (n+1) S.X₄) := by
  apply subsingleton_of_forall_eq 0
  intro y
  obtain ⟨a,rfl⟩ := delta_surjective T S n h₂ h₃ y
  rw [h₁.elim a 0,map_zero]

theorem delta_natural (S R : (Opens.grothendieckTopology X).MayerVietorisSquare)
    (h₁ : S.X₁ ≤ R.X₁) (h₂ : S.X₂ ≤ R.X₂)
    (h₃ : S.X₃ ≤ R.X₃) (h₄ : S.X₄ ≤ R.X₄) (n : ℤ) (a : H T n R.X₁) :
    restriction T (n+1) h₄ (delta T R n a) = delta T S n (restriction T n h₁ a) :=
  CycleQ2DerivedSourceBoundary.connecting_natural S.shortComplex_shortExact
    R.shortComplex_shortExact (CycleQ2FourOpenH3.squareMap S R h₁ h₂ h₃ h₄) T n a

theorem delta_restriction {U' V' U V : Opens X} (hU : U' ≤ U) (hV : V' ≤ V)
    (n : ℤ) (a : H T n (U ⊓ V)) :
    restriction T (n+1) (sup_le_sup hU hV)
      (delta T (Opens.mayerVietorisSquare U V) n a) =
    delta T (Opens.mayerVietorisSquare U' V') n
      (restriction T n (inf_le_inf hU hV) a) :=
  delta_natural T (Opens.mayerVietorisSquare U' V') (Opens.mayerVietorisSquare U V)
    (inf_le_inf hU hV) hU hV (sup_le_sup hU hV) n a

def tripleBoundary (n : ℤ) (U V W : Opens X) :
    (H T n (U ⊓ V) × H T n (U ⊓ W) × H T n (V ⊓ W)) →+
      H T n (TripleOpen U V W) where
  toFun a := restriction T n inf_le_right a.2.2 - restriction T n inf_le_left a.2.1 +
    restriction T n (inf_le_inf inf_le_left inf_le_left) a.1
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    abel

def tripleConnecting (n : ℤ) (U V W : Opens X) :
    H T n (TripleOpen U V W) →+ H T (n+1+1) ((U ⊔ V) ⊔ W) :=
  (delta T (CycleQ2ThreeOpenCechH2.outerSquare U V W) (n+1)).comp
    (delta T (Opens.mayerVietorisSquare (U ⊓ W) (V ⊓ W)) n)

private theorem triple_restrict01 (n : ℤ) (U V W : Opens X) (a : H T n (U ⊓ V)) :
    tripleConnecting T n U V W
      (restriction T n (inf_le_inf inf_le_left inf_le_left) a) = 0 := by
  let S := Opens.mayerVietorisSquare (U ⊓ W) (V ⊓ W)
  let R := CycleQ2ThreeOpenCechH2.outerSquare U V W
  have hn := delta_restriction T (inf_le_left : U ⊓ W ≤ U)
    (inf_le_left : V ⊓ W ≤ V) n a
  change delta T R (n+1) (delta T S n _) = 0
  rw [← hn]
  exact delta_left_zero T R (n+1) (delta T (Opens.mayerVietorisSquare U V) n a)

theorem triple_boundary_zero (n : ℤ) (U V W : Opens X)
    (a : H T n (U ⊓ V) × H T n (U ⊓ W) × H T n (V ⊓ W)) :
    tripleConnecting T n U V W (tripleBoundary T n U V W a) = 0 := by
  have h02 : tripleConnecting T n U V W (restriction T n inf_le_left a.2.1) = 0 := by
    change delta T _ (n+1) (delta T _ n _) = 0
    rw [delta_left_zero,map_zero]
  have h12 : tripleConnecting T n U V W (restriction T n inf_le_right a.2.2) = 0 := by
    change delta T _ (n+1) (delta T _ n _) = 0
    rw [delta_right_zero,map_zero]
  change tripleConnecting T n U V W
    (restriction T n inf_le_right a.2.2 - restriction T n inf_le_left a.2.1 +
      restriction T n (inf_le_inf inf_le_left inf_le_left) a.1) = 0
  rw [map_add,map_sub,h12,h02,triple_restrict01,sub_self,zero_add]

theorem triple_eq_zero_iff (n : ℤ) (U V W : Opens X)
    (hU : Subsingleton (H T (n+1) U)) (hV : Subsingleton (H T (n+1) V))
    (hW : Subsingleton (H T (n+1) W)) (x : H T n (TripleOpen U V W)) :
    tripleConnecting T n U V W x = 0 ↔
      ∃ a, tripleBoundary T n U V W a = x := by
  constructor
  · intro hx
    let S := Opens.mayerVietorisSquare (U ⊓ W) (V ⊓ W)
    let R := CycleQ2ThreeOpenCechH2.outerSquare U V W
    obtain ⟨a₁,b₁,hab⟩ := (delta_eq_zero_iff T R (n+1) _).mp hx
    have hb : b₁ = 0 := hW.elim _ _
    have ha : restriction T (n+1) R.f₁₂.le a₁ = delta T S n x := by
      simpa only [hb,map_zero,sub_zero] using hab
    obtain ⟨a,ha₀⟩ := delta_surjective T (Opens.mayerVietorisSquare U V) n hU hV a₁
    have he : delta T S n
        (restriction T n (inf_le_inf inf_le_left inf_le_left) a) = delta T S n x :=
      (delta_restriction T (inf_le_left : U ⊓ W ≤ U)
        (inf_le_left : V ⊓ W ≤ V) n a).symm.trans
        ((congrArg (restriction T (n+1) R.f₁₂.le) ha₀).trans ha)
    have hz : delta T S n
        (x - restriction T n (inf_le_inf inf_le_left inf_le_left) a) = 0 := by
      rw [map_sub,he,sub_self]
    obtain ⟨b,c,hbc⟩ := (delta_eq_zero_iff T S n _).mp hz
    refine ⟨(a,-b,-c),?_⟩
    change restriction T n inf_le_right (-c) - restriction T n inf_le_left (-b) +
      restriction T n (inf_le_inf inf_le_left inf_le_left) a = x
    rw [map_neg,map_neg]
    change restriction T n inf_le_left b - restriction T n inf_le_right c =
      x - restriction T n (inf_le_inf inf_le_left inf_le_left) a at hbc
    calc
      _ = (restriction T n inf_le_left b - restriction T n inf_le_right c) +
          restriction T n (inf_le_inf inf_le_left inf_le_left) a := by abel
      _ = x := by rw [hbc]; abel
  · rintro ⟨a,rfl⟩
    exact triple_boundary_zero T n U V W a

theorem triple_surjective (n : ℤ) (U V W : Opens X)
    (hU : Subsingleton (H T (n+1+1) U)) (hV : Subsingleton (H T (n+1+1) V))
    (hW : Subsingleton (H T (n+1+1) W))
    (hUV : Subsingleton (H T (n+1) (U ⊓ V)))
    (hUW : Subsingleton (H T (n+1) (U ⊓ W)))
    (hVW : Subsingleton (H T (n+1) (V ⊓ W))) :
    Function.Surjective (tripleConnecting T n U V W) := by
  have huv := union_zero T (Opens.mayerVietorisSquare U V) (n+1) hUV hU hV
  intro y
  obtain ⟨z,hz⟩ := delta_surjective T (CycleQ2ThreeOpenCechH2.outerSquare U V W)
    (n+1) huv hW y
  obtain ⟨s,hs⟩ := delta_surjective T
    (Opens.mayerVietorisSquare (U ⊓ W) (V ⊓ W)) n hUW hVW z
  exact ⟨s,(congrArg (delta T _ (n+1)) hs).trans hz⟩

theorem triple_natural (n : ℤ) {U' V' W' U V W : Opens X}
    (hU : U' ≤ U) (hV : V' ≤ V) (hW : W' ≤ W) (a : H T n (TripleOpen U V W)) :
    restriction T (n+1+1) (sup_le_sup (sup_le_sup hU hV) hW)
      (tripleConnecting T n U V W a) =
    tripleConnecting T n U' V' W'
      (restriction T n (inf_le_inf (inf_le_inf hU hW) (inf_le_inf hV hW)) a) := by
  let S := CycleQ2ThreeOpenCechH2.outerSquare U V W
  let R := CycleQ2ThreeOpenCechH2.outerSquare U' V' W'
  change restriction T (n+1+1) _ (delta T S (n+1) (delta T _ n a)) =
    delta T R (n+1) (delta T _ n _)
  rw [delta_natural T R S
    (sup_le_sup (inf_le_inf hU hW) (inf_le_inf hV hW))
    (sup_le_sup hU hV) hW (sup_le_sup (sup_le_sup hU hV) hW)]
  rw [delta_restriction T (inf_le_inf hU hW) (inf_le_inf hV hW)]

abbrev TripleClasses (n : ℤ) (U V W Z : Opens X) :=
  H T n (TripleOpen U V W) × H T n ((U ⊓ Z) ⊓ (V ⊓ Z)) ×
    H T n ((U ⊓ Z) ⊓ (W ⊓ Z)) × H T n ((V ⊓ Z) ⊓ (W ⊓ Z))

private theorem quad_le_triple (U V W Z : Opens X) : QuadOpen U V W Z ≤ TripleOpen U V W :=
  inf_le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_inf inf_le_left inf_le_left)

def fourBoundary (n : ℤ) (U V W Z : Opens X) :
    TripleClasses T n U V W Z →+ H T n (QuadOpen U V W Z) where
  toFun a := tripleBoundary T n (U ⊓ Z) (V ⊓ Z) (W ⊓ Z) (a.2.1,a.2.2.1,a.2.2.2) -
    restriction T n (quad_le_triple U V W Z) a.1
  map_zero' := by simp
  map_add' a b := by
    change tripleBoundary T n (U ⊓ Z) (V ⊓ Z) (W ⊓ Z)
      ((a.2.1,a.2.2.1,a.2.2.2) + (b.2.1,b.2.2.1,b.2.2.2)) -
      restriction T n (quad_le_triple U V W Z) (a.1+b.1) = _
    rw [map_add,map_add]
    abel

def fourConnecting (n : ℤ) (U V W Z : Opens X) :
    H T n (QuadOpen U V W Z) →+ H T (n+1+1+1) (((U ⊔ V) ⊔ W) ⊔ Z) :=
  (delta T (CycleQ2FourOpenH3.outerSquare U V W Z) (n+1+1)).comp
    (tripleConnecting T n (U ⊓ Z) (V ⊓ Z) (W ⊓ Z))

private theorem four_restrict012 (n : ℤ) (U V W Z : Opens X)
    (a : H T n (TripleOpen U V W)) :
    fourConnecting T n U V W Z (restriction T n (quad_le_triple U V W Z) a) = 0 := by
  change delta T (CycleQ2FourOpenH3.outerSquare U V W Z) (n+1+1)
    (tripleConnecting T n (U ⊓ Z) (V ⊓ Z) (W ⊓ Z) _) = 0
  rw [← triple_natural T n (inf_le_left : U ⊓ Z ≤ U)
    (inf_le_left : V ⊓ Z ≤ V) (inf_le_left : W ⊓ Z ≤ W)]
  exact delta_left_zero T _ (n+1+1) (tripleConnecting T n U V W a)

theorem four_boundary_zero (n : ℤ) (U V W Z : Opens X)
    (a : TripleClasses T n U V W Z) :
    fourConnecting T n U V W Z (fourBoundary T n U V W Z a) = 0 := by
  change fourConnecting T n U V W Z
    (tripleBoundary T n (U ⊓ Z) (V ⊓ Z) (W ⊓ Z) (a.2.1,a.2.2.1,a.2.2.2) -
      restriction T n (quad_le_triple U V W Z) a.1) = 0
  rw [map_sub,four_restrict012,sub_zero]
  change delta T _ (n+1+1) (tripleConnecting T n _ _ _ _) = 0
  rw [triple_boundary_zero,map_zero]

theorem four_eq_zero_iff (n : ℤ) (U V W Z : Opens X)
    (hU : Subsingleton (H T (n+1+1) U)) (hV : Subsingleton (H T (n+1+1) V))
    (hW : Subsingleton (H T (n+1+1) W)) (hZ : Subsingleton (H T (n+1+1) Z))
    (hUV : Subsingleton (H T (n+1) (U ⊓ V)))
    (hUW : Subsingleton (H T (n+1) (U ⊓ W)))
    (hVW : Subsingleton (H T (n+1) (V ⊓ W)))
    (hUZ : Subsingleton (H T (n+1) (U ⊓ Z)))
    (hVZ : Subsingleton (H T (n+1) (V ⊓ Z)))
    (hWZ : Subsingleton (H T (n+1) (W ⊓ Z))) (s : H T n (QuadOpen U V W Z)) :
    fourConnecting T n U V W Z s = 0 ↔ ∃ a, fourBoundary T n U V W Z a = s := by
  constructor
  · intro hs
    let S := CycleQ2FourOpenH3.outerSquare U V W Z
    let g := tripleConnecting T n (U ⊓ Z) (V ⊓ Z) (W ⊓ Z)
    obtain ⟨a,b,hab⟩ := (delta_eq_zero_iff T S (n+1+1) (g s)).mp hs
    have hb : b = 0 := hZ.elim _ _
    have ha : restriction T (n+1+1) S.f₁₂.le a = g s := by
      simpa only [hb,map_zero,sub_zero] using hab
    obtain ⟨v,hv⟩ := triple_surjective T n U V W hU hV hW hUV hUW hVW a
    have he : g (restriction T n (quad_le_triple U V W Z) v) = g s :=
      (triple_natural T n (inf_le_left : U ⊓ Z ≤ U)
        (inf_le_left : V ⊓ Z ≤ V) (inf_le_left : W ⊓ Z ≤ W) v).symm.trans
        ((congrArg (restriction T (n+1+1) S.f₁₂.le) hv).trans ha)
    have hz : g (s - restriction T n (quad_le_triple U V W Z) v) = 0 := by
      rw [map_sub,he,sub_self]
    obtain ⟨⟨a₀,b₀,c₀⟩,h₀⟩ :=
      (triple_eq_zero_iff T n (U ⊓ Z) (V ⊓ Z) (W ⊓ Z) hUZ hVZ hWZ _).mp hz
    refine ⟨(-v,a₀,b₀,c₀),?_⟩
    change tripleBoundary T n (U ⊓ Z) (V ⊓ Z) (W ⊓ Z) (a₀,b₀,c₀) -
      restriction T n (quad_le_triple U V W Z) (-v) = s
    rw [h₀,map_neg]
    abel
  · rintro ⟨a,rfl⟩
    exact four_boundary_zero T n U V W Z a

theorem four_surjective (n : ℤ) (U V W Z : Opens X)
    (hU : Subsingleton (H T (n+1+1+1) U)) (hV : Subsingleton (H T (n+1+1+1) V))
    (hW : Subsingleton (H T (n+1+1+1) W)) (hZ : Subsingleton (H T (n+1+1+1) Z))
    (hUV : Subsingleton (H T (n+1+1) (U ⊓ V)))
    (hUW : Subsingleton (H T (n+1+1) (U ⊓ W)))
    (hVW : Subsingleton (H T (n+1+1) (V ⊓ W)))
    (hUZ : Subsingleton (H T (n+1+1) (U ⊓ Z)))
    (hVZ : Subsingleton (H T (n+1+1) (V ⊓ Z)))
    (hWZ : Subsingleton (H T (n+1+1) (W ⊓ Z)))
    (hUVW : Subsingleton (H T (n+1) (TripleOpen U V W)))
    (hUVZ : Subsingleton (H T (n+1) ((U ⊓ Z) ⊓ (V ⊓ Z))))
    (hUWZ : Subsingleton (H T (n+1) ((U ⊓ Z) ⊓ (W ⊓ Z))))
    (hVWZ : Subsingleton (H T (n+1) ((V ⊓ Z) ⊓ (W ⊓ Z)))) :
    Function.Surjective (fourConnecting T n U V W Z) := by
  have huv := union_zero T (Opens.mayerVietorisSquare U V) (n+1+1) hUV hU hV
  have hint := union_zero T (Opens.mayerVietorisSquare (U ⊓ W) (V ⊓ W))
    (n+1) hUVW hUW hVW
  have huvw := union_zero T (CycleQ2ThreeOpenCechH2.outerSquare U V W)
    (n+1+1) hint huv hW
  intro y
  obtain ⟨z,hz⟩ := delta_surjective T (CycleQ2FourOpenH3.outerSquare U V W Z)
    (n+1+1) huvw hZ y
  obtain ⟨s,hs⟩ := triple_surjective T n (U ⊓ Z) (V ⊓ Z) (W ⊓ Z)
    hUZ hVZ hWZ hUVZ hUWZ hVWZ z
  exact ⟨s,(congrArg (delta T _ (n+1+1)) hs).trans hz⟩

end CycleQ2DerivedCoverTop

end

noncomputable section
namespace CycleQ2LiteralDerivedTop

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf Sections freeOpen freeOpenMap freeOpenSections
  freeOpenSections_naturality)
open CycleQ2CechTwoToDerived (freeOpenSections_postcomp)
open CycleQ2GeometricSheafLocalIso (res)
open CycleQ2LiteralThreefoldFirstDifferential (X structural FramedAffine framed_isBasis
  nativeFrame coeff)
open CycleQ2LiteralIntrinsicExterior (Literal Intrinsic comparison)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRham relativeDeRhamInt)
open CycleQ2LiteralThreefoldSecondDifferential (ordinaryExteriorIso secondDifferential)
open CycleQ2GeometricSectionDifferentials (sectionAlgebra)
open CycleQ2DerivedCoverTop (H)

local instance : SmoothOfRelativeDimension 3 structural :=
  CycleQ2LiteralAmbientSmooth.literal_fiber_smooth
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _
local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) := HasDerivedCategory.standard _

abbrev deRham := relativeDeRhamInt structural 3
abbrev target := DerivedCategory.Q.obj deRham

local instance : deRham.IsStrictlyGE 0 := by
  change ((relativeDeRham structural 3).extend (ComplexShape.embeddingUpIntGE 0)).IsStrictlySupported
    (ComplexShape.embeddingUpIntGE 0)
  infer_instance

def termIso (n : ℕ) : deRham.X (n : ℤ) ≅ Literal n :=
  (relativeDeRham structural 3).extendXIso (ComplexShape.embeddingUpIntGE 0)
    (Int.zero_add _) ≪≫ comparison n

def coefficients (W : X.Opens) (n : ℕ) :
    Sections (deRham.X (n : ℤ)) W ≃+ Sections (Literal n) W :=
  (((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat).mapIso
    (termIso n)).app (op W)).addCommGroupIsoToAddEquiv

theorem coefficients_restrict {U V : X.Opens} (h : U ≤ V) (n : ℕ)
    (s : Sections (deRham.X (n : ℤ)) V) :
    coefficients U n (res _ h s) = res _ h (coefficients V n s) :=
  NatTrans.naturality_apply (termIso n).hom.hom (homOfLE h).op s

theorem literal_above (W : X.Opens) (n : ℕ) (hn : 3 < n)
    (s : Sections (Literal n) W) : s = 0 := by
  apply TopCat.Presheaf.IsSheaf.section_ext (Literal n).property
  intro x hx
  obtain ⟨_,⟨V,rfl⟩,hxV,hVW⟩ := Opens.isBasis_iff_nbhd.mp framed_isBasis hx
  refine ⟨V.carrier,hVW,hxV,?_⟩
  letI := sectionAlgebra X.sheaf coeff V.carrier
  have hz := CycleQ2SurfaceDeRhamChart.exterior_subsingleton (nativeFrame V) hn
  apply (ordinaryExteriorIso V n).symm.injective
  exact hz.elim _ _

theorem term_above (W : X.Opens) (n : ℕ) (hn : 3 < n)
    (s : Sections (deRham.X (n : ℤ)) W) : s = 0 := by
  apply (coefficients W n).injective
  rw [map_zero]
  exact literal_above W n hn _

theorem affine_above {W : X.Opens} (hW : IsAffineOpen W) (n : ℕ) (hn : 3 < n) :
    Subsingleton (H target (n : ℤ) W) := by
  let P := freeOpen W
  have terms := CycleQ2AffineExteriorComparison.term_acyclic structural 3 hW
  apply subsingleton_of_forall_eq 0
  intro y
  obtain ⟨a,ha,rfl⟩ := CycleQ2AcyclicSectionRepresentatives.surjective P deRham 0 terms (n : ℤ) y
  have ha₀ : a = 0 := by
    apply (freeOpenSections _ W).injective
    rw [map_zero]
    exact term_above W n hn _
  apply (CycleQ2AcyclicSectionRepresentatives.zero_iff P deRham 0 terms (n : ℤ) a ha).mpr
  exact ⟨0,by rw [zero_comp,ha₀]⟩

def representative (W : X.Opens) : Sections (Literal 3) W →+ (freeOpen W ⟶ deRham.X 3) :=
  (freeOpenSections _ W).symm.toAddMonoidHom.comp (coefficients W 3).symm.toAddMonoidHom

theorem representative_sections (W : X.Opens) (s : Sections (Literal 3) W) :
    freeOpenSections _ W (representative W s) = (coefficients W 3).symm s :=
  (freeOpenSections _ W).apply_symm_apply _

theorem representative_closed (W : X.Opens) (s : Sections (Literal 3) W) :
    representative W s ≫ deRham.d 3 4 = 0 := by
  apply (freeOpenSections _ W).injective
  rw [map_zero]
  exact term_above W 4 (by decide) _

private def rawClass (W : X.Opens) (s : Sections (Literal 3) W) : H target 3 W :=
  CycleQ2KInjectiveSections.closedClass (freeOpen W) deRham 3
    (representative W s) (representative_closed W s)

private theorem rawClass_sub (W : X.Opens) (s t : Sections (Literal 3) W) :
    rawClass W (s-t) = rawClass W s - rawClass W t := by
  unfold rawClass
  rw [map_sub]
  exact CycleQ2AcyclicSectionRepresentatives.closedClass_sub (K := deRham) (freeOpen W) 3
    (representative W s) (representative W t) (representative_closed W s) (representative_closed W t)

/-- A literal three-form defines its actual derived de Rham class. -/
def localTop (W : X.Opens) : Sections (Literal 3) W →+ H target 3 W :=
  AddMonoidHom.mk' (rawClass W) (by
    intro s t
    have h := rawClass_sub W (s+t) t
    rw [add_sub_cancel_right] at h
    exact eq_add_of_sub_eq h.symm)

theorem localTop_surjective {W : X.Opens} (hW : IsAffineOpen W) :
    Function.Surjective (localTop W) := by
  intro y
  have terms := CycleQ2AffineExteriorComparison.term_acyclic structural 3 hW
  obtain ⟨a,ha,hy⟩ := CycleQ2AcyclicSectionRepresentatives.surjective
    (freeOpen W) deRham 0 terms 3 y
  refine ⟨coefficients W 3 (freeOpenSections _ W a),?_⟩
  have hr : representative W (coefficients W 3 (freeOpenSections _ W a)) = a := by
    change (freeOpenSections _ W).symm
      ((coefficients W 3).symm (coefficients W 3 (freeOpenSections _ W a))) = a
    rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]
  change CycleQ2KInjectiveSections.closedClass _ deRham 3 _ _ = y
  simpa only [hr] using hy

theorem differential_two : deRham.d 2 3 =
    (termIso 2).hom ≫ secondDifferential ≫ (termIso 3).inv := by
  let a := (relativeDeRham structural 3).extendXIso (ComplexShape.embeddingUpIntGE 0) (Int.zero_add 2)
  let b := (relativeDeRham structural 3).extendXIso (ComplexShape.embeddingUpIntGE 0) (Int.zero_add 3)
  have hd : deRham.d 2 3 = a.hom ≫
      CycleQ2IntrinsicDeRhamSheaves.differential structural 3 2 ≫ b.inv :=
    (relativeDeRham structural 3).extend_d_eq (ComplexShape.embeddingUpIntGE 0)
      (Int.zero_add 2) (Int.zero_add 3)
  rw [hd]
  change a.hom ≫ _ ≫ b.inv =
    (a.hom ≫ (comparison 2).hom) ≫ secondDifferential ≫ ((comparison 3).inv ≫ b.inv)
  simp only [Category.assoc]
  rw [reassoc_of% CycleQ2LiteralIntrinsicExterior.comparison_secondDifferential,
    Iso.hom_inv_id_assoc]

theorem coefficients_differential_two (W : X.Opens) (s : Sections (deRham.X 2) W) :
    coefficients W 3 ((deRham.d 2 3).hom.app (op W) s) =
      secondDifferential.hom.app (op W) (coefficients W 2 s) := by
  have hd : deRham.d 2 3 ≫ (termIso 3).hom = (termIso 2).hom ≫ secondDifferential := by
    rw [differential_two]
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app (op W)) hd) s

theorem localTop_eq_zero_iff {W : X.Opens} (hW : IsAffineOpen W)
    (s : Sections (Literal 3) W) : localTop W s = 0 ↔
      ∃ t : Sections (Literal 2) W, secondDifferential.hom.app (op W) t = s := by
  have terms := CycleQ2AffineExteriorComparison.term_acyclic structural 3 hW
  change CycleQ2KInjectiveSections.closedClass _ deRham 3 _ _ = 0 ↔ _
  rw [CycleQ2AcyclicSectionRepresentatives.zero_iff (freeOpen W) deRham 0 terms]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨coefficients W 2 (freeOpenSections _ W a),?_⟩
    rw [← coefficients_differential_two,freeOpenSections_postcomp,ha,representative_sections]
    exact (coefficients W 3).apply_symm_apply s
  · rintro ⟨t,ht⟩
    refine ⟨(freeOpenSections _ W).symm ((coefficients W 2).symm t),?_⟩
    apply (freeOpenSections _ W).injective
    apply (coefficients W 3).injective
    rw [representative_sections,← freeOpenSections_postcomp,coefficients_differential_two]
    simpa only [AddEquiv.apply_symm_apply] using ht

theorem representative_restrict {U V : X.Opens} (h : U ≤ V)
    (s : Sections (Literal 3) V) : representative U (res _ h s) =
      freeOpenMap h ≫ representative V s := by
  apply (freeOpenSections _ U).injective
  rw [representative_sections,freeOpenSections_naturality,representative_sections]
  apply (coefficients U 3).injective
  rw [AddEquiv.apply_symm_apply,coefficients_restrict,AddEquiv.apply_symm_apply]

theorem localTop_restrict {U V : X.Opens} (h : U ≤ V) (s : Sections (Literal 3) V) :
    CycleQ2DerivedCoverTop.restriction target 3 h (localTop V s) = localTop U (res _ h s) := by
  change _ = CycleQ2KInjectiveSections.closedClass _ deRham 3 (representative U (res _ h s)) _
  rw [representative_restrict]
  exact (CycleQ2KInjectiveSections.closedClass_precomp (freeOpen V) deRham (freeOpenMap h) 3
    (representative V s) (representative_closed V s)).symm

open CycleQ2LiteralAmbientCharts (fixedOpen fixedOpen_cover)
open CycleQ2LiteralThreefoldTopTrace (Face Torus face_affine)
open CycleQ2ThreeOpenCechH2 (TripleOpen)
open CycleQ2FourOpenH3 (QuadOpen)
open CycleQ2CechTwoToDerived (Two Three d2 app app_res)
open CycleQ2GeometricSheafLocalIso (res_comp res_self)

private abbrev Quad := QuadOpen (fixedOpen 0) (fixedOpen 1) (fixedOpen 2) (fixedOpen 3)
private abbrev Union := ((fixedOpen 0 ⊔ fixedOpen 1) ⊔ fixedOpen 2) ⊔ fixedOpen 3

private theorem vertex_affine (i : Fin 4) : IsAffineOpen (fixedOpen i) := by
  simpa only [Face,Finset.inf_singleton] using face_affine {i} (by simp)

private theorem pair_affine (i j : Fin 4) : IsAffineOpen (fixedOpen i ⊓ fixedOpen j) := by
  simpa only [Face,Finset.inf_insert,Finset.inf_singleton] using face_affine {i,j} (by simp)

private theorem triple_affine (i j k : Fin 4) :
    IsAffineOpen (TripleOpen (fixedOpen i) (fixedOpen j) (fixedOpen k)) := by
  have he : TripleOpen (fixedOpen i) (fixedOpen j) (fixedOpen k) = Face {i,j,k} := by
    simp only [TripleOpen,Face,Finset.inf_insert,Finset.inf_singleton,
      inf_assoc,inf_left_comm,inf_comm,inf_idem]
  rw [he]
  exact face_affine _ (by simp)

private theorem quad_eq_torus : Quad = Torus := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  simp only [Quad,QuadOpen,TripleOpen,Torus,Face,hu,Finset.inf_insert,Finset.inf_singleton,
    inf_assoc,inf_left_comm,inf_comm,inf_idem]

private theorem quad_affine : IsAffineOpen Quad := by
  rw [quad_eq_torus]
  exact face_affine _ (by simp)

private theorem union_eq_top : Union = ⊤ := by
  apply le_antisymm le_top
  rw [← fixedOpen_cover]
  apply iSup_le
  intro i
  fin_cases i
  · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  · exact le_sup_right.trans le_sup_left
  · exact le_sup_right

private theorem ordered_triple_eq (i j k : Fin 4) :
    (fixedOpen i ⊓ fixedOpen j) ⊓ fixedOpen k =
      TripleOpen (fixedOpen i) (fixedOpen j) (fixedOpen k) := by
  simp only [TripleOpen,inf_assoc,inf_left_comm,inf_comm,inf_idem]

private theorem ordered_quad_eq :
    ((fixedOpen 0 ⊓ fixedOpen 1) ⊓ fixedOpen 2) ⊓ fixedOpen 3 = Quad := by
  simp only [Quad,QuadOpen,TripleOpen,inf_assoc,inf_left_comm,inf_comm,inf_idem]

private def sectionsEquivOfEq (F : AbSheaf (show TopCat from X))
    {U V : X.Opens} (h : U = V) : Sections F U ≃+ Sections F V where
  toFun := res F h.ge
  invFun := res F h.le
  left_inv s := by rw [res_comp,res_self]
  right_inv s := by rw [res_comp,res_self]
  map_add' a b := map_add (res F h.ge) a b

def quadSections (F : AbSheaf (show TopCat from X)) : Three F fixedOpen ≃+ Sections F Quad :=
  sectionsEquivOfEq F ordered_quad_eq

private def quadFaces (F : AbSheaf (show TopCat from X)) : Two F fixedOpen ≃+
    CycleQ2FourOpenH3.TripleSections F (fixedOpen 0) (fixedOpen 1) (fixedOpen 2) (fixedOpen 3) :=
  AddEquiv.prodCongr (sectionsEquivOfEq F (ordered_triple_eq 0 1 2))
    (AddEquiv.prodCongr (sectionsEquivOfEq F (ordered_triple_eq 0 1 3))
      (AddEquiv.prodCongr (sectionsEquivOfEq F (ordered_triple_eq 0 2 3))
        (sectionsEquivOfEq F (ordered_triple_eq 1 2 3))))

private theorem quadSections_boundary (F : AbSheaf (show TopCat from X)) (c : Two F fixedOpen) :
    quadSections F (d2 F fixedOpen c) = CycleQ2FourOpenH3.boundary F
      (fixedOpen 0) (fixedOpen 1) (fixedOpen 2) (fixedOpen 3) (quadFaces F c) := by
  change res F _ (res F _ c.2.2.2 - res F _ c.2.2.1 + res F _ c.2.1 - res F _ c.1) =
    res F _ (res F _ c.2.2.2) - res F _ (res F _ c.2.2.1) +
      res F _ (res F _ c.2.1) - res F _ (res F _ c.1)
  simp only [map_sub,map_add,res_comp]

private def faceClasses (c : Two (Literal 3) fixedOpen) :
    CycleQ2DerivedCoverTop.TripleClasses target 3
      (fixedOpen 0) (fixedOpen 1) (fixedOpen 2) (fixedOpen 3) :=
  (localTop _ (quadFaces (Literal 3) c).1,localTop _ (quadFaces (Literal 3) c).2.1,
    localTop _ (quadFaces (Literal 3) c).2.2.1,localTop _ (quadFaces (Literal 3) c).2.2.2)

private theorem faceClasses_surjective : Function.Surjective faceClasses := by
  rintro ⟨a,b,c,d⟩
  obtain ⟨a,rfl⟩ := localTop_surjective (triple_affine 0 1 2) a
  obtain ⟨b,rfl⟩ := localTop_surjective (triple_affine 0 1 3) b
  obtain ⟨c,rfl⟩ := localTop_surjective (triple_affine 0 2 3) c
  obtain ⟨d,rfl⟩ := localTop_surjective (triple_affine 1 2 3) d
  refine ⟨(quadFaces (Literal 3)).symm (a,b,c,d),?_⟩
  simp only [faceClasses,AddEquiv.apply_symm_apply]

private theorem localTop_quad_boundary (c : Two (Literal 3) fixedOpen) :
    localTop Quad (quadSections (Literal 3) (d2 (Literal 3) fixedOpen c)) =
      CycleQ2DerivedCoverTop.fourBoundary target 3
        (fixedOpen 0) (fixedOpen 1) (fixedOpen 2) (fixedOpen 3) (faceClasses c) := by
  rw [quadSections_boundary]
  change localTop Quad (res _ _ (quadFaces (Literal 3) c).2.2.2 -
      res _ _ (quadFaces (Literal 3) c).2.2.1 + res _ _ (quadFaces (Literal 3) c).2.1 -
      res _ _ (quadFaces (Literal 3) c).1) = _
  simp only [map_sub,map_add,← localTop_restrict] <;> rfl

theorem quadSections_differential (s : Three (Literal 2) fixedOpen) :
    quadSections (Literal 3) (app secondDifferential _ s) =
      app secondDifferential Quad (quadSections (Literal 2) s) :=
  (app_res secondDifferential ordered_quad_eq.ge s).symm

/-- Three original source boundaries take a literal top Čech section
to an actual global derived de Rham class in degree six. -/
def connectingSection : Three (Literal 3) fixedOpen →+ H target 6 ⊤ :=
  (CycleQ2DerivedCoverTop.restrictionEquiv target 6 union_eq_top).toAddMonoidHom.comp
    ((CycleQ2DerivedCoverTop.fourConnecting target 3
      (fixedOpen 0) (fixedOpen 1) (fixedOpen 2) (fixedOpen 3)).comp
        ((localTop Quad).comp (quadSections (Literal 3)).toAddMonoidHom))

private theorem four_surjective : Function.Surjective
    (CycleQ2DerivedCoverTop.fourConnecting target 3
      (fixedOpen 0) (fixedOpen 1) (fixedOpen 2) (fixedOpen 3)) :=
  CycleQ2DerivedCoverTop.four_surjective target 3 _ _ _ _
    (affine_above (vertex_affine 0) 6 (by decide)) (affine_above (vertex_affine 1) 6 (by decide))
    (affine_above (vertex_affine 2) 6 (by decide)) (affine_above (vertex_affine 3) 6 (by decide))
    (affine_above (pair_affine 0 1) 5 (by decide)) (affine_above (pair_affine 0 2) 5 (by decide))
    (affine_above (pair_affine 1 2) 5 (by decide)) (affine_above (pair_affine 0 3) 5 (by decide))
    (affine_above (pair_affine 1 3) 5 (by decide)) (affine_above (pair_affine 2 3) 5 (by decide))
    (affine_above (triple_affine 0 1 2) 4 (by decide))
    (affine_above (triple_affine 0 1 3) 4 (by decide))
    (affine_above (triple_affine 0 2 3) 4 (by decide))
    (affine_above (triple_affine 1 2 3) 4 (by decide))

theorem connectingSection_surjective : Function.Surjective connectingSection :=
  (CycleQ2DerivedCoverTop.restrictionEquiv target 6 union_eq_top).surjective.comp
    (four_surjective.comp ((localTop_surjective quad_affine).comp
      (quadSections (Literal 3)).surjective))

private theorem four_eq_zero_iff (s : H target 3 Quad) :
    CycleQ2DerivedCoverTop.fourConnecting target 3
      (fixedOpen 0) (fixedOpen 1) (fixedOpen 2) (fixedOpen 3) s = 0 ↔
    ∃ a, CycleQ2DerivedCoverTop.fourBoundary target 3
      (fixedOpen 0) (fixedOpen 1) (fixedOpen 2) (fixedOpen 3) a = s :=
  CycleQ2DerivedCoverTop.four_eq_zero_iff target 3 _ _ _ _
    (affine_above (vertex_affine 0) 5 (by decide)) (affine_above (vertex_affine 1) 5 (by decide))
    (affine_above (vertex_affine 2) 5 (by decide)) (affine_above (vertex_affine 3) 5 (by decide))
    (affine_above (pair_affine 0 1) 4 (by decide)) (affine_above (pair_affine 0 2) 4 (by decide))
    (affine_above (pair_affine 1 2) 4 (by decide)) (affine_above (pair_affine 0 3) 4 (by decide))
    (affine_above (pair_affine 1 3) 4 (by decide)) (affine_above (pair_affine 2 3) 4 (by decide)) s

theorem connectingSection_cech (c : Two (Literal 3) fixedOpen) :
    connectingSection (d2 (Literal 3) fixedOpen c) = 0 := by
  change (CycleQ2DerivedCoverTop.restrictionEquiv target 6 union_eq_top)
    (CycleQ2DerivedCoverTop.fourConnecting target 3 _ _ _ _
      (localTop Quad (quadSections (Literal 3) (d2 (Literal 3) fixedOpen c)))) = 0
  rw [localTop_quad_boundary,CycleQ2DerivedCoverTop.four_boundary_zero,map_zero]

theorem connectingSection_exterior (s : Three (Literal 2) fixedOpen) :
    connectingSection (app secondDifferential _ s) = 0 := by
  change (CycleQ2DerivedCoverTop.restrictionEquiv target 6 union_eq_top)
    (CycleQ2DerivedCoverTop.fourConnecting target 3 _ _ _ _
      (localTop Quad (quadSections (Literal 3) (app secondDifferential _ s)))) = 0
  rw [quadSections_differential]
  have hs := (localTop_eq_zero_iff quad_affine
    (app secondDifferential Quad (quadSections (Literal 2) s))).mpr
      ⟨quadSections (Literal 2) s,rfl⟩
  rw [hs,map_zero,map_zero]

theorem connectingSection_differentialFive
    (b : CycleQ2FourOpenDeRhamTotal.TotalFive fixedOpen (Literal 2) (Literal 3)) :
    connectingSection (CycleQ2FourOpenDeRhamTotal.differentialFive fixedOpen secondDifferential b) = 0 := by
  change connectingSection (d2 (Literal 3) fixedOpen b.1 - app secondDifferential _ b.2) = 0
  rw [map_sub,connectingSection_cech,connectingSection_exterior,sub_self]

/-- The exact kernel is the degree-five differential of the original
finite Čech--de Rham total complex, including its minus sign on dΩ². -/
theorem connectingSection_eq_zero_iff (s : Three (Literal 3) fixedOpen) :
    connectingSection s = 0 ↔
    ∃ b : CycleQ2FourOpenDeRhamTotal.TotalFive fixedOpen (Literal 2) (Literal 3),
      CycleQ2FourOpenDeRhamTotal.differentialFive fixedOpen secondDifferential b = s := by
  constructor
  · intro hs
    have hfour : CycleQ2DerivedCoverTop.fourConnecting target 3 _ _ _ _
        (localTop Quad (quadSections (Literal 3) s)) = 0 := by
      apply (CycleQ2DerivedCoverTop.restrictionEquiv target 6 union_eq_top).injective
      simpa only [map_zero] using hs
    obtain ⟨a,ha⟩ := (four_eq_zero_iff _).mp hfour
    obtain ⟨c,hc⟩ := faceClasses_surjective a
    have he : localTop Quad
        (quadSections (Literal 3) (s - d2 (Literal 3) fixedOpen c)) = 0 := by
      rw [map_sub,map_sub,localTop_quad_boundary,hc,ha,sub_self]
    obtain ⟨η,hη⟩ := (localTop_eq_zero_iff quad_affine _).mp he
    let t := (quadSections (Literal 2)).symm η
    have ht : app secondDifferential _ t = s - d2 (Literal 3) fixedOpen c := by
      apply (quadSections (Literal 3)).injective
      rw [quadSections_differential]
      change app secondDifferential Quad
        (quadSections (Literal 2) ((quadSections (Literal 2)).symm η)) = _
      rw [AddEquiv.apply_symm_apply]
      exact hη
    refine ⟨(c,-t),?_⟩
    change d2 (Literal 3) fixedOpen c - app secondDifferential _ (-t) = s
    rw [map_neg,ht]
    abel
  · rintro ⟨b,rfl⟩
    exact connectingSection_differentialFive b

end CycleQ2LiteralDerivedTop
end

noncomputable section
namespace CycleQ2LiteralTopDeRhamTrace

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2CechTwoToDerived (Three)
open CycleQ2LiteralAmbientCharts (fixedOpen)
open CycleQ2LiteralThreefoldFirstDifferential (X)
open CycleQ2LiteralThreefoldSecondDifferential (secondDifferential)
open CycleQ2LiteralDerivedTop (target connectingSection)

local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) := HasDerivedCategory.standard _

theorem sectionClass_surjective : Function.Surjective sectionClass := by
  intro x
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective (homologyCoordinates x)
  refine ⟨z.val,homologyCoordinates.injective ?_⟩
  change homologyCoordinates (homologyCoordinates.symm (QuotientAddGroup.mk (topCycle z.val))) = _
  rw [AddEquiv.apply_symm_apply]
  have he : topCycle z.val = z := Subtype.ext rfl
  exact (congrArg QuotientAddGroup.mk he).trans hz

theorem sectionClass_eq_zero_iff (s : Three F fixedOpen) : sectionClass s = 0 ↔
    ∃ b : CycleQ2FourOpenDeRhamTotal.TotalFive fixedOpen
      (CycleQ2LiteralIntrinsicExterior.Literal 2) F,
      CycleQ2FourOpenDeRhamTotal.differentialFive fixedOpen secondDifferential b = s := by
  have hzero : sectionClass s = 0 ↔
      (QuotientAddGroup.mk (topCycle s) : topShort.g.hom.ker ⧸ topShort.abToCycles.range) = 0 := by
    change homologyCoordinates.symm _ = 0 ↔ _
    rw [← map_zero homologyCoordinates.symm]
    exact homologyCoordinates.symm.injective.eq_iff
  rw [hzero,QuotientAddGroup.eq_zero_iff]
  change (∃ b,topShort.abToCycles b = topCycle s) ↔ _
  refine exists_congr fun b => ?_
  rw [Subtype.ext_iff]
  change complex.d 5 6 b = s ↔ _
  rw [CycleQ2FourOpenDeRhamTotal.complex_d] <;> rfl

private def quotientDerived :
    (topShort.g.hom.ker ⧸ topShort.abToCycles.range) →+
      CycleQ2DerivedCoverTop.H target 6 ⊤ :=
  QuotientAddGroup.lift topShort.abToCycles.range
    (connectingSection.comp topShort.g.hom.ker.subtype) (by
      rintro _ ⟨b,rfl⟩
      change connectingSection (complex.d 5 6 b) = 0
      rw [CycleQ2FourOpenDeRhamTotal.complex_d]
      exact CycleQ2LiteralDerivedTop.connectingSection_differentialFive b)

/-- The comparison is induced by the original three source
Mayer--Vietoris boundaries, applied to the actual top-form class. -/
def toDerived : complex.homology 6 →+ CycleQ2DerivedCoverTop.H target 6 ⊤ :=
  quotientDerived.comp homologyCoordinates.toAddMonoidHom

theorem toDerived_sectionClass (s : Three F fixedOpen) :
    toDerived (sectionClass s) = connectingSection s := by
  change quotientDerived
    (homologyCoordinates (homologyCoordinates.symm (QuotientAddGroup.mk (topCycle s)))) = _
  rw [AddEquiv.apply_symm_apply]
  rfl

theorem toDerived_bijective : Function.Bijective toDerived := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨s,rfl⟩ := sectionClass_surjective x
    rw [toDerived_sectionClass] at hx
    exact (sectionClass_eq_zero_iff s).mpr
      ((CycleQ2LiteralDerivedTop.connectingSection_eq_zero_iff s).mp hx)
  · intro y
    obtain ⟨s,hs⟩ := CycleQ2LiteralDerivedTop.connectingSection_surjective y
    exact ⟨sectionClass s,(toDerived_sectionClass s).trans hs⟩

/-- The complete degree-six homology of the original finite total
complex is actual global derived de Rham cohomology of the fixed fiber. -/
def derivedEquiv : complex.homology 6 ≃+ CycleQ2DerivedCoverTop.H target 6 ⊤ :=
  AddEquiv.ofBijective toDerived toDerived_bijective

/-- The native Laurent trace on actual global derived de Rham degree six. -/
def derivedTrace : CycleQ2DerivedCoverTop.H target 6 ⊤ →+ ℂ :=
  trace.comp derivedEquiv.symm.toAddMonoidHom

def derivedNormalizedClass (a : ℂ) : CycleQ2DerivedCoverTop.H target 6 ⊤ :=
  derivedEquiv (normalizedClass a)

/-- The original normalized generator is sent to its actual three
Mayer--Vietoris image; no independent choice of a derived generator is made. -/
theorem derivedNormalizedClass_eq_connecting (a : ℂ) :
    derivedNormalizedClass a = connectingSection (generator a) :=
  toDerived_sectionClass (generator a)

theorem derivedTrace_normalizedClass (a : ℂ) :
    derivedTrace (derivedNormalizedClass a) = a := by
  change trace (derivedEquiv.symm (derivedEquiv (normalizedClass a))) = a
  rw [AddEquiv.symm_apply_apply,trace_normalizedClass]

theorem derivedTrace_connecting_generator (a : ℂ) :
    derivedTrace (connectingSection (generator a)) = a := by
  rw [← derivedNormalizedClass_eq_connecting,derivedTrace_normalizedClass]

theorem derivedNormalizedClass_one_ne_zero : derivedNormalizedClass 1 ≠ 0 := by
  intro h
  have hh := congrArg derivedTrace h
  rw [derivedTrace_normalizedClass,map_zero] at hh
  exact one_ne_zero hh

end CycleQ2LiteralTopDeRhamTrace
end

#print axioms CycleQ2LiteralDerivedTop.localTop_eq_zero_iff
#print axioms CycleQ2LiteralDerivedTop.connectingSection_eq_zero_iff
#print axioms CycleQ2LiteralTopDeRhamTrace.derivedEquiv
#print axioms CycleQ2LiteralTopDeRhamTrace.derivedTrace_connecting_generator
#print axioms CycleQ2LiteralTopDeRhamTrace.derivedNormalizedClass_one_ne_zero

/-! The top-form edge map below is composition with the actual last
term of the intrinsic de Rham complex. Its compatibility with the
original source Mayer--Vietoris maps fixes the derived trace on every
canonical H³ class, including the signed cubic residue class. -/

noncomputable section
namespace CycleQ2LiteralDerivedTop

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf Sections freeOpen freeOpenSections freeOpenMap)
open CycleQ2CechTwoToDerived (Three sectionExtZero freeOpenSections_postcomp)
open CycleQ2LiteralIntrinsicExterior (Literal)
open CycleQ2LiteralThreefoldFirstDifferential (X)
open CycleQ2LiteralAmbientCharts (fixedOpen fixedOpen_cover)

local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _
local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) := HasDerivedCategory.standard _

private abbrev E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0

private theorem top_closed : (termIso 3).inv ≫ deRham.d 3 4 = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  intro W
  apply ConcreteCategory.hom_ext
  intro s
  change _ = 0
  exact term_above W.unop 4 (by decide) _

/-- The actual top-term inclusion, with its original intrinsic-to-literal
normalization, regarded as a derived morphism of degree three. -/
def topInclusion : E.obj (Literal 3) ⟶ target⟦(3 : ℤ)⟧ :=
  CycleQ2KInjectiveSections.closedClass (Literal 3) deRham 3 (termIso 3).inv top_closed

private def topPostAt (P : AbSheaf (show TopCat from X)) (n : ℕ) (m : ℤ)
    (h : 3 + (n : ℤ) = m) :
    Ext P (Literal 3) n →+ (E.obj P ⟶ target⟦m⟧) where
  toFun a := a.hom.comp topInclusion h
  map_zero' := by simp only [Ext.zero_hom,ShiftedHom.zero_comp]
  map_add' a b := by simp only [Ext.add_hom,ShiftedHom.add_comp]

/-- The top-form edge map is actual shifted composition, not a choice
of a scalar multiple of a generator. -/
def topPost (n : ℕ) (W : X.Opens) :
    (Literal 3).H' n W →+ CycleQ2DerivedCoverTop.H target (3 + (n : ℤ)) W :=
  topPostAt (freeOpen W) n (3 + (n : ℤ)) rfl

private theorem representative_eq_post (W : X.Opens) (s : Sections (Literal 3) W) :
    representative W s = (freeOpenSections (Literal 3) W).symm s ≫ (termIso 3).inv := by
  apply (freeOpenSections _ W).injective
  rw [representative_sections,← freeOpenSections_postcomp,AddEquiv.apply_symm_apply]
  rfl

theorem topPost_section (W : X.Opens) (s : Sections (Literal 3) W) :
    topPost 0 W (sectionExtZero W s) = localTop W s := by
  change (Ext.mk₀ ((freeOpenSections (Literal 3) W).symm s)).hom.comp topInclusion _ = _
  rw [Ext.mk₀_hom,ShiftedHom.mk₀_comp]
  symm
  change CycleQ2KInjectiveSections.closedClass (freeOpen W) deRham 3
    (representative W s) _ = _
  rw [representative_eq_post]
  exact CycleQ2KInjectiveSections.closedClass_precomp (Literal 3) deRham
    ((freeOpenSections (Literal 3) W).symm s) 3 (termIso 3).inv top_closed

private theorem topPostAt_precomp {P Q : AbSheaf (show TopCat from X)}
    (f : Q ⟶ P) (n : ℕ) (m : ℤ) (h : 3 + (n : ℤ) = m)
    (a : Ext P (Literal 3) n) :
    topPostAt Q n m h ((Ext.mk₀ f).comp a (zero_add n)) =
      E.map f ≫ topPostAt P n m h a := by
  change ((Ext.mk₀ f).comp a (zero_add n)).hom.comp topInclusion h = _
  rw [Ext.comp_hom,Ext.mk₀_hom]
  simpa only [ShiftedHom.mk₀_comp] using
    (ShiftedHom.comp_assoc (ShiftedHom.mk₀ (0 : ℤ) rfl (E.map f)) a.hom topInclusion
      (add_zero _) h (by simpa only [add_zero] using h))

theorem topPost_restrict (n : ℕ) {U V : X.Opens} (h : U ≤ V)
    (a : (Literal 3).H' n V) :
    topPost n U (((Literal 3).cohomologyPresheaf n).map (homOfLE h).op a) =
      CycleQ2DerivedCoverTop.restriction target (3 + (n : ℤ)) h (topPost n V a) :=
  topPostAt_precomp (freeOpenMap h) n (3 + (n : ℤ)) rfl a

private theorem topPostAt_boundary {S : ShortComplex (AbSheaf (show TopCat from X))}
    (hS : S.ShortExact) {n n' : ℕ} (hn : 1 + n = n')
    (m : ℤ) (hm : 3 + (n : ℤ) = m) (a : Ext S.X₁ (Literal 3) n) :
    topPostAt S.X₃ n' (m+1) (by omega) (hS.extClass.comp a hn) =
      CycleQ2DerivedSourceBoundary.connecting hS target m (topPostAt S.X₁ n m hm a) := by
  change (hS.extClass.comp a hn).hom.comp topInclusion _ = _
  rw [Ext.comp_hom,hS.extClass_hom]
  calc
    (hS.singleδ.comp a.hom _).comp topInclusion _ =
        hS.singleδ.comp (a.hom.comp topInclusion hm) rfl :=
      ShiftedHom.comp_assoc hS.singleδ a.hom topInclusion (by omega) hm (by omega)
    _ = _ := by
      rw [ShiftedHom.comp,shiftFunctorAdd'_eq_shiftFunctorAdd]
      rfl

private theorem topPost_delta_zero
    (S : (Opens.grothendieckTopology X).MayerVietorisSquare) (a : (Literal 3).H' 0 S.X₁) :
    topPost 1 S.X₄ (S.δ (Literal 3) 0 1 rfl a) =
      CycleQ2DerivedCoverTop.delta target S 3 (topPost 0 S.X₁ a) :=
  topPostAt_boundary S.shortComplex_shortExact rfl 3 rfl a

private theorem topPost_delta_one
    (S : (Opens.grothendieckTopology X).MayerVietorisSquare) (a : (Literal 3).H' 1 S.X₁) :
    topPost 2 S.X₄ (S.δ (Literal 3) 1 2 rfl a) =
      CycleQ2DerivedCoverTop.delta target S 4 (topPost 1 S.X₁ a) :=
  topPostAt_boundary S.shortComplex_shortExact rfl 4 rfl a

private theorem topPost_delta_two
    (S : (Opens.grothendieckTopology X).MayerVietorisSquare) (a : (Literal 3).H' 2 S.X₁) :
    topPost 3 S.X₄ (S.δ (Literal 3) 2 3 rfl a) =
      CycleQ2DerivedCoverTop.delta target S 5 (topPost 2 S.X₁ a) :=
  topPostAt_boundary S.shortComplex_shortExact rfl 5 rfl a

theorem topPost_four (U V W Z : X.Opens)
    (s : Sections (Literal 3) (CycleQ2FourOpenH3.QuadOpen U V W Z)) :
    topPost 3 (((U ⊔ V) ⊔ W) ⊔ Z) (CycleQ2FourOpenH3.connecting (Literal 3) U V W Z s) =
      CycleQ2DerivedCoverTop.fourConnecting target 3 U V W Z
        (localTop (CycleQ2FourOpenH3.QuadOpen U V W Z) s) := by
  let S := CycleQ2FourOpenH3.outerSquare U V W Z
  let R := CycleQ2ThreeOpenCechH2.outerSquare (U ⊓ Z) (V ⊓ Z) (W ⊓ Z)
  let Q := Opens.mayerVietorisSquare ((U ⊓ Z) ⊓ (W ⊓ Z)) ((V ⊓ Z) ⊓ (W ⊓ Z))
  change topPost 3 S.X₄
    (S.δ (Literal 3) 2 3 rfl (R.δ (Literal 3) 1 2 rfl (Q.δ (Literal 3) 0 1 rfl
      ((CycleQ2GeometricConeCech.HZero.sectionsEquiv (Literal 3) Q.X₁).symm s)))) = _
  rw [topPost_delta_two,topPost_delta_one,topPost_delta_zero,
    ← CycleQ2ThreeOpenInjectiveComparison.sectionExtZero_eq_hzero,topPost_section]
  rfl

/-- The actual top-term inclusion commutes with the same ordered three
source boundaries used in the literal residue calculation. -/
theorem topPost_orderedConnecting (s : Three (Literal 3) fixedOpen) :
    topPost 3 ⊤ (CycleQ2FourOpenTopMayerVietoris.orderedConnecting fixedOpen fixedOpen_cover s) =
      connectingSection s := by
  change topPost 3 ⊤ (((Literal 3).cohomologyPresheaf 3).map (homOfLE union_eq_top.ge).op
    (CycleQ2FourOpenH3.connecting (Literal 3)
      (fixedOpen 0) (fixedOpen 1) (fixedOpen 2) (fixedOpen 3)
      (quadSections (Literal 3) s))) = _
  rw [topPost_restrict,topPost_four]
  rfl

end CycleQ2LiteralDerivedTop

namespace CycleQ2LiteralTopDeRhamTrace

open CategoryTheory Opposite TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2CechTwoToDerived (Three)
open CycleQ2LiteralAmbientCharts (fixedOpen fixedOpen_cover)
open CycleQ2LiteralThreefoldFirstDifferential (X)
open CycleQ2LiteralThreefoldCanonicalFrame (CanonicalForms CanonicalAdditiveSheaf globalFrame)
open CycleQ2LiteralThreefoldTopTrace
  (canonicalTrace canonicalTrace_connecting framed_face_acyclic canonicalSectionTrace)
open CycleQ2LiteralDerivedTop (target topPost connectingSection)
open CycleQ2HodgeTwistTopDerived
  (nativeTopOrdered nativeTopConnecting nativeTopConnecting_surjective orderedConnecting_nativeTopOrdered)

local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _
local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) := HasDerivedCategory.standard _

theorem derivedTrace_connectingSection (s : Three F fixedOpen) :
    derivedTrace (connectingSection s) = sectionTrace s := by
  rw [← toDerived_sectionClass]
  change trace (derivedEquiv.symm (derivedEquiv (sectionClass s))) = sectionTrace s
  rw [AddEquiv.symm_apply_apply,trace_sectionClass]

/-- On every actual canonical H³ class, composition with the top de
Rham term preserves the original native trace exactly. -/
theorem derivedTrace_topPost (a : CanonicalAdditiveSheaf.H' 3 ⊤) :
    derivedTrace (topPost 3 ⊤ a) = canonicalTrace a := by
  obtain ⟨s,rfl⟩ := nativeTopConnecting_surjective CanonicalAdditiveSheaf fixedOpen fixedOpen_cover
    (framed_face_acyclic CanonicalForms globalFrame) a
  calc
    derivedTrace (topPost 3 ⊤ (nativeTopConnecting CanonicalAdditiveSheaf fixedOpen fixedOpen_cover s)) =
        derivedTrace (connectingSection (nativeTopOrdered F fixedOpen s)) := by
      apply congrArg derivedTrace
      rw [← orderedConnecting_nativeTopOrdered]
      exact CycleQ2LiteralDerivedTop.topPost_orderedConnecting _
    _ = canonicalSectionTrace s := by
      rw [derivedTrace_connectingSection]
      change canonicalSectionTrace (toNative F (nativeTopOrdered F fixedOpen s)) = canonicalSectionTrace s
      rw [toNative_nativeTopOrdered]
    _ = canonicalTrace (nativeTopConnecting CanonicalAdditiveSheaf fixedOpen fixedOpen_cover s) :=
      (canonicalTrace_connecting s).symm

theorem topPost_canonicalClass (a : ℂ) :
    topPost 3 ⊤ (CycleQ2LiteralThreefoldTopTrace.canonicalClass a) = derivedNormalizedClass a := by
  rw [derivedNormalizedClass_eq_connecting]
  change topPost 3 ⊤ (nativeTopConnecting CanonicalAdditiveSheaf fixedOpen fixedOpen_cover
    (CycleQ2LiteralThreefoldTopTrace.framedGenerator CanonicalForms globalFrame a)) = _
  rw [← orderedConnecting_nativeTopOrdered]
  exact CycleQ2LiteralDerivedTop.topPost_orderedConnecting _

theorem topPost_injective : Function.Injective (topPost 3 (⊤ : X.Opens)) := by
  intro a b hab
  apply canonicalTrace.injective
  rw [← derivedTrace_topPost,← derivedTrace_topPost,hab]

/-- A nonzero original canonical cohomology class remains nonzero in
the full actual derived de Rham complex. -/
theorem topPost_ne_zero (a : CanonicalAdditiveSheaf.H' 3 ⊤) (ha : a ≠ 0) :
    topPost 3 ⊤ a ≠ 0 := by
  intro hz
  exact ha (topPost_injective (by simpa only [map_zero] using hz))

end CycleQ2LiteralTopDeRhamTrace
end

#print axioms CycleQ2LiteralDerivedTop.topInclusion
#print axioms CycleQ2LiteralDerivedTop.topPost_orderedConnecting
#print axioms CycleQ2LiteralTopDeRhamTrace.derivedTrace_topPost
#print axioms CycleQ2LiteralTopDeRhamTrace.topPost_ne_zero

noncomputable section
namespace CycleQ2LiteralCubicDeRham

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2InjectiveCech (AbSheaf Sections)
open CycleQ2GeometricSheafLocalIso (res)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen)
open CycleQ2GeometricHodgeThreefoldIncidence (literalEval literal_vertex_unit)
open CycleQ2HodgeThreefoldTwist (chartFrame chartFrame_transition)
open CycleQ2HodgeTwistAnchor (torus torus_le torus_le_face)
open CycleQ2HodgeTwistCoordinates (NativeTopFaces NativeTopQuotient nativeTopBoundary nativeTopSectionTrace)
open CycleQ2HodgeTwistTopDerived
  (nativeTopConnecting nativeTopConnecting_surjective nativeTopCohomologyEquiv)
open CycleQ2LiteralAmbientCharts (fixedOpen fixedOpen_cover)
open CycleQ2LiteralThreefoldCanonicalFrame (CanonicalForms CanonicalAdditiveSheaf globalFrame)
open CycleQ2LiteralThreefoldTopTrace
  (Face Torus faceSectionEquiv faceSectionEquiv_restrict framed_face_acyclic
    framedSectionTrace_frame structureSectionTrace_pullback canonicalSectionTrace
    canonicalTrace canonicalTrace_connecting canonicalClass framedGenerator)
open CycleQ2LiteralCubicResidueDetection (ambientCover ambientCover_top)
open CycleQ2LiteralCubicProjectiveCocycle
  (RegularSheaf ambientResidueClass ambientResidueTrace ambientResidueTrace_class)
open CycleQ2LiteralDerivedTop (target topPost)
open CycleQ2LiteralTopDeRhamTrace
  (derivedTrace derivedNormalizedClass derivedTrace_topPost topPost_canonicalClass)

local instance (Y : TopCat.{0}) : HasExt.{1} (AbSheaf Y) := HasExt.standard _
local instance : HasDerivedCategory.{1}
    (AbSheaf (show TopCat from CycleQ2LiteralThreefoldFirstDifferential.X)) :=
  HasDerivedCategory.standard _

private theorem literal_torus_le_face (S : Finset (Fin 4)) : Torus ≤ Face S :=
  Finset.le_inf (fun i _ => Finset.inf_le (Finset.mem_univ i))

/-- The original zero-twist frame, inverse scheme-section pullback by
`literalIso`, and the unchanged global canonical frame give this map
on every actual nonempty standard intersection. -/
def coefficientSection (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S) :
    Sections RegularSheaf (S.inf ambientCover) ≃+ Sections CanonicalAdditiveSheaf (Face S) :=
  (chartFrame literalEval 0 i (S.inf ambientCover) (Finset.inf_le hi)).toAddEquiv.trans
    ((faceSectionEquiv S).symm.toAddEquiv.trans
      (globalFrame.app (Face S) le_top).symm.toAddEquiv)

theorem coefficientSection_frame (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S)
    (s : Sections RegularSheaf (S.inf ambientCover)) :
    globalFrame.app (Face S) le_top (coefficientSection i S hi s) =
      (faceSectionEquiv S).symm (chartFrame literalEval 0 i (S.inf ambientCover) (Finset.inf_le hi) s) :=
  (globalFrame.app (Face S) le_top).apply_symm_apply _

def coefficientTopSection :
    Sections RegularSheaf (torus literalEval) ≃+ Sections CanonicalAdditiveSheaf Torus :=
  coefficientSection 0 Finset.univ (Finset.mem_univ 0)

/-- The concrete face maps commute with the actual restrictions.
Changing the zero-twist anchor contributes exactly the unit 1. -/
theorem coefficientTopSection_restrict (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S)
    (s : Sections RegularSheaf (S.inf ambientCover)) :
    coefficientTopSection (res RegularSheaf (torus_le_face literalEval S) s) =
      res CanonicalAdditiveSheaf (literal_torus_le_face S) (coefficientSection i S hi s) := by
  apply (globalFrame.app Torus le_top).injective
  change globalFrame.app Torus le_top
      (coefficientSection 0 Finset.univ (Finset.mem_univ 0) (res RegularSheaf _ s)) = _
  rw [coefficientSection_frame,← globalFrame.naturality,coefficientSection_frame]
  apply (faceSectionEquiv Finset.univ).injective
  rw [RingEquiv.apply_symm_apply,faceSectionEquiv_restrict,RingEquiv.apply_symm_apply]
  rw [chartFrame_transition literalEval 0 0 i (torus literalEval)
    (torus_le literalEval 0) (torus_le literalEval i)]
  simp only [zpow_zero,Units.val_one,one_mul]
  exact CycleQ2HodgeAtlasLine.coordinate_restrict
    (CycleQ2HodgeThreefoldTwist.cocycle literalEval 0)
    i (Finset.inf_le hi) (torus_le_face literalEval S) s

private def faceAnchor (i : Fin 4) : Fin 4 := if i = 0 then 1 else 0

private theorem faceAnchor_mem (i : Fin 4) : faceAnchor i ∈ Finset.univ.erase i := by
  fin_cases i <;> decide

private def coefficientFaces (c : NativeTopFaces (F := RegularSheaf) (U := ambientCover)) :
    NativeTopFaces (F := CanonicalAdditiveSheaf) (U := fixedOpen) :=
  fun i => coefficientSection (faceAnchor i) (Finset.univ.erase i) (faceAnchor_mem i) (c i)

theorem coefficientTopSection_boundary (c : NativeTopFaces (F := RegularSheaf) (U := ambientCover)) :
    coefficientTopSection (nativeTopBoundary c) = nativeTopBoundary (coefficientFaces c) := by
  change coefficientTopSection
    (res RegularSheaf (torus_le_face literalEval (Finset.univ.erase 0)) (c 0) -
      res RegularSheaf (torus_le_face literalEval (Finset.univ.erase 1)) (c 1) +
      res RegularSheaf (torus_le_face literalEval (Finset.univ.erase 2)) (c 2) -
      res RegularSheaf (torus_le_face literalEval (Finset.univ.erase 3)) (c 3)) = _
  rw [map_sub,map_add,map_sub,
    coefficientTopSection_restrict (faceAnchor 0) _ (faceAnchor_mem 0),
    coefficientTopSection_restrict (faceAnchor 1) _ (faceAnchor_mem 1),
    coefficientTopSection_restrict (faceAnchor 2) _ (faceAnchor_mem 2),
    coefficientTopSection_restrict (faceAnchor 3) _ (faceAnchor_mem 3)]
  rfl

/-- This quotient map is induced by the original scheme and frame
maps, with their proved compatibility with all four boundary faces. -/
def coefficientTopQuotient :
    NativeTopQuotient (F := RegularSheaf) (U := ambientCover) →+
      NativeTopQuotient (F := CanonicalAdditiveSheaf) (U := fixedOpen) :=
  QuotientAddGroup.map _ _ coefficientTopSection.toAddMonoidHom (by
    rintro _ ⟨c,rfl⟩
    exact ⟨coefficientFaces c,(coefficientTopSection_boundary c).symm⟩)

private def sourceComparison := nativeTopCohomologyEquiv RegularSheaf ambientCover ambientCover_top
  (CycleQ2HodgeTwistTopCohomology.twist_face_acyclic literalEval 0)

private def canonicalComparison := nativeTopCohomologyEquiv CanonicalAdditiveSheaf fixedOpen
  fixedOpen_cover (framed_face_acyclic CanonicalForms globalFrame)

/-- Actual native Čech transport followed by the two original
Mayer--Vietoris comparisons gives the canonical cohomology map. -/
def toCanonical : RegularSheaf.H' 3 ⊤ →+ CanonicalAdditiveSheaf.H' 3 ⊤ :=
  canonicalComparison.toAddMonoidHom.comp
    (coefficientTopQuotient.comp sourceComparison.symm.toAddMonoidHom)

theorem toCanonical_connecting (s : Sections RegularSheaf (torus literalEval)) :
    toCanonical (nativeTopConnecting RegularSheaf ambientCover ambientCover_top s) =
      nativeTopConnecting CanonicalAdditiveSheaf fixedOpen fixedOpen_cover (coefficientTopSection s) := by
  change canonicalComparison
    (coefficientTopQuotient (sourceComparison.symm (sourceComparison (QuotientAddGroup.mk s)))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

theorem canonicalSectionTrace_coefficientTopSection (s : Sections RegularSheaf (torus literalEval)) :
    canonicalSectionTrace (coefficientTopSection s) =
      nativeTopSectionTrace (CycleQ2HodgeTwistTorusChart.nativeLaurentSections
        literalEval literal_vertex_unit 0) s := by
  change CycleQ2LiteralThreefoldTopTrace.framedSectionTrace CanonicalForms globalFrame
    (coefficientTopSection s) = _
  rw [framedSectionTrace_frame]
  change CycleQ2LiteralThreefoldTopTrace.structureSectionTrace
    (globalFrame.app Torus le_top (coefficientSection 0 Finset.univ (Finset.mem_univ 0) s)) = _
  rw [coefficientSection_frame,structureSectionTrace_pullback,RingEquiv.apply_symm_apply]
  exact (CycleQ2HodgeTwistTorusChart.twistTopSectionTrace_frame literalEval literal_vertex_unit s).symm

theorem canonicalTrace_toCanonical (a : RegularSheaf.H' 3 ⊤) :
    canonicalTrace (toCanonical a) = ambientResidueTrace a := by
  obtain ⟨s,rfl⟩ := nativeTopConnecting_surjective RegularSheaf ambientCover ambientCover_top
    (CycleQ2HodgeTwistTopCohomology.twist_face_acyclic literalEval 0) a
  rw [toCanonical_connecting,canonicalTrace_connecting,canonicalSectionTrace_coefficientTopSection]
  exact (CycleQ2HodgeTwistTopDerived.derivedTopTrace_connecting RegularSheaf ambientCover
    (CycleQ2HodgeTwistTorusChart.nativeLaurentSections literalEval literal_vertex_unit 0)
    ambientCover_top (CycleQ2HodgeTwistTopCohomology.twist_face_acyclic literalEval 0) s).symm

theorem coefficientTopSection_generator :
    coefficientTopSection (CycleQ2HodgeTwistTorusChart.twistTopGenerator literalEval literal_vertex_unit) =
      framedGenerator CanonicalForms globalFrame 1 := by
  change (globalFrame.app Torus le_top).symm ((faceSectionEquiv Finset.univ).symm
    (chartFrame literalEval 0 0 (torus literalEval) (torus_le literalEval 0)
      (CycleQ2HodgeTwistTorusChart.twistTopGenerator literalEval literal_vertex_unit))) = _
  rw [CycleQ2HodgeTwistTorusChart.twistTopGenerator_frame]
  rfl

/-- The already-computed negative cubic residue normalization survives
the actual scheme-section and canonical-frame transport. -/
theorem toCanonical_ambientResidueClass : toCanonical ambientResidueClass = -canonicalClass 1 := by
  rw [CycleQ2LiteralCubicProjectiveCocycle.ambientResidueClass_eq_neg_nativeTop,
    map_neg,toCanonical_connecting,coefficientTopSection_generator]
  rfl

/-- The original cubic boundary now lands in the full intrinsic
derived de Rham complex of the fixed proper threefold. -/
def toDeRham : RegularSheaf.H' 3 ⊤ →+ CycleQ2DerivedCoverTop.H target 6 ⊤ :=
  (topPost 3 ⊤).comp toCanonical

theorem derivedTrace_toDeRham (a : RegularSheaf.H' 3 ⊤) :
    derivedTrace (toDeRham a) = ambientResidueTrace a :=
  (derivedTrace_topPost (toCanonical a)).trans (canonicalTrace_toCanonical a)

theorem toDeRham_ne_zero (a : RegularSheaf.H' 3 ⊤) (ha : a ≠ 0) : toDeRham a ≠ 0 := by
  intro hz
  have ht := congrArg derivedTrace hz
  rw [derivedTrace_toDeRham,map_zero] at ht
  apply ha
  apply ambientResidueTrace.injective
  simpa only [map_zero] using ht

theorem toDeRham_ambientResidueClass :
    toDeRham ambientResidueClass = -derivedNormalizedClass 1 := by
  change topPost 3 ⊤ (toCanonical ambientResidueClass) = _
  rw [toCanonical_ambientResidueClass,map_neg,topPost_canonicalClass]

theorem derivedTrace_ambientResidueClass : derivedTrace (toDeRham ambientResidueClass) = -1 := by
  rw [derivedTrace_toDeRham,ambientResidueTrace_class]

/-- The unchanged surface closed-inclusion and residue boundary are
followed by the concrete canonical transport and the actual top edge. -/
def surfaceToDeRham : CycleQ2CanonicalCoordinateH2.CanonicalSheaf.H' 2 ⊤ →+
    CycleQ2DerivedCoverTop.H target 6 ⊤ :=
  toDeRham.comp CycleQ2LiteralCubicCanonicalRestriction.surfaceGysin

theorem surfaceToDeRham_ne_zero (a : CycleQ2CanonicalCoordinateH2.CanonicalSheaf.H' 2 ⊤)
    (ha : a ≠ 0) : surfaceToDeRham a ≠ 0 :=
  toDeRham_ne_zero _ (CycleQ2LiteralCubicCanonicalRestriction.surfaceGysin_ne_zero a ha)

theorem surfaceToDeRham_residueGenerator :
    surfaceToDeRham (CycleQ2CanonicalCoordinateH2.canonicalConnecting
      CycleQ2LiteralCanonicalResidueGenerator.canonicalResidueGenerator) = -derivedNormalizedClass 1 := by
  change toDeRham (CycleQ2LiteralCubicCanonicalRestriction.surfaceGysin _) = _
  rw [CycleQ2LiteralCubicProjectiveCocycle.surfaceGysin_residueGenerator,toDeRham_ambientResidueClass]

theorem derivedTrace_surface_residueGenerator :
    derivedTrace (surfaceToDeRham (CycleQ2CanonicalCoordinateH2.canonicalConnecting
      CycleQ2LiteralCanonicalResidueGenerator.canonicalResidueGenerator)) = -1 := by
  rw [surfaceToDeRham_residueGenerator,map_neg,
    CycleQ2LiteralTopDeRhamTrace.derivedTrace_normalizedClass]

end CycleQ2LiteralCubicDeRham
end

#print axioms CycleQ2LiteralCubicDeRham.coefficientTopSection_restrict
#print axioms CycleQ2LiteralCubicDeRham.toCanonical_ambientResidueClass
#print axioms CycleQ2LiteralCubicDeRham.toDeRham_ambientResidueClass
#print axioms CycleQ2LiteralCubicDeRham.surfaceToDeRham_ne_zero
#print axioms CycleQ2LiteralCubicDeRham.derivedTrace_surface_residueGenerator
