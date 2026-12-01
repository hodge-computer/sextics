import Proposal.GeometricMonicGenericSupport
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.BifunctorShift

/-! The signed mapping fiber of the two affine curve restrictions computes
the curve tensor complex used in the proper trace. Its restrictions on both
functions and differentials are induced by the original scheme charts.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

noncomputable section
set_option autoImplicit false

namespace CycleQ2TensorMappingCone


open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex CochainComplex
open HomologicalComplex.homotopyCofiber

variable {k : Type} [Field k]
private abbrev M := ModuleCat.{0} k
private abbrev C := CochainComplex (M (k := k)) ℤ
variable {X Y : C (k := k)} (φ : X ⟶ Y) (L : C (k := k))

private abbrev F := curriedTensor (M (k := k))
private abbrev T := tensorHom φ (𝟙 L)
private abbrev G (j : ℤ) := (curriedTensor (M (k := k))).flip.obj (L.X j)
private abbrev Z := mappingCone φ
private abbrev E := mappingCone (T φ L)
private theorem prev (i : ℤ) : ∃ j, (ComplexShape.up ℤ).Rel j i :=
  ⟨i-1,by change i-1+1=i; omega⟩

private def changeEndpoints {P R : C (k := k)} {a b a' b' : P ⟶ R}
    (H : Homotopy a b) (e : a' = a) (f : b' = b) : Homotopy a' b' where
  hom := H.hom
  zero := H.zero
  comm i := by rw [e,f]; exact H.comm i

private def lifted : Homotopy (T φ L ≫ tensorHom (inr φ) (𝟙 L)) 0 := by
  let H := mapBifunctorMapHomotopy₁ (inrCompHomotopy φ prev) (𝟙 L)
    (F (k := k)) (.up ℤ)
  refine changeEndpoints H ?_ ?_
  · let B := (F (k := k)).map₂CochainComplex.flip.obj L
    change B.map φ ≫ B.map (inr φ) = B.map (φ ≫ inr φ)
    rw [Functor.map_comp]
  · apply HomologicalComplex.Hom.ext
    funext i
    apply mapBifunctor.hom_ext
    intro a b h
    simp [F]

/-- The canonical tensor-cone comparison is induced by the actual nullhomotopy
of the composite into the cone, tensored in its first variable. -/
def compare : E φ L ⟶ tensorObj (Z φ) L :=
  homotopyCofiber.desc (T φ L) (tensorHom (inr φ) (𝟙 L)) (lifted φ L)

@[reassoc]
private theorem inr_component (a b n : ℤ) (h : a+b=n) :
    ιTensorObj Y L a b n h ≫ inrX (T φ L) n ≫ (compare φ L).f n =
      (G L b).map (inrX φ a) ≫ ιTensorObj (Z φ) L a b n h := by
  unfold compare
  erw [homotopyCofiber.inrX_desc_f]
  change _ ≫ (mapBifunctorMap (inr φ) (𝟙 L) _ _).f n = _
  erw [ι_mapBifunctorMap]
  simp only [HomologicalComplex.id_f]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

@[reassoc]
private theorem inl_component (a b n : ℤ) (h : a+1+b=n+1) :
    ιTensorObj X L (a+1) b (n+1) h ≫ inlX (T φ L) (n+1) n rfl ≫ (compare φ L).f n =
      (G L b).map (inlX φ (a+1) a rfl) ≫
        ιTensorObj (Z φ) L a b n (by omega) := by
  unfold compare
  erw [homotopyCofiber.inlX_desc_f]
  let H := inrCompHomotopy φ prev
  change _ ≫ mapBifunctorMapHomotopy.hom₁ H (𝟙 L) (F (k := k)) (.up ℤ) (n+1) n = _
  have ha : (ComplexShape.up ℤ).prev (a+1) = a := (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel a (a+1) from rfl)
  erw [mapBifunctorMapHomotopy.ιMapBifunctor_hom₁ H (𝟙 L) (F (k := k)) (.up ℤ)
    a (a+1) b (n+1) n h ha, ιMapBifunctorOrZero_eq _ _ _ _ a b n (by change a+b=n; omega)]
  have hε : ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (a,b) = 1 := rfl
  rw [hε,one_smul]
  simp only [HomologicalComplex.id_f,H,inrCompHomotopy_hom _ _ _ _ (show (ComplexShape.up ℤ).Rel a (a+1) from rfl)]
  erw [CategoryTheory.Functor.map_id,Category.id_comp]
  rfl

/-- The inverse in degree n recovers the source and target summands of the
underlying cone before tensoring. The source uses curve degree a+1. -/
private def inverseAt (n : ℤ) : (tensorObj (Z φ) L).X n ⟶ (E φ L).X n :=
  mapBifunctorDesc (K₁ := Z φ) (K₂ := L) (F := F (k := k)) (c := .up ℤ)
    fun a b h =>
      (G L b).map (fstX φ a (a+1) rfl) ≫
        ιTensorObj X L (a+1) b (n+1) (by change a+b=n at h; omega) ≫
        inlX (T φ L) (n+1) n rfl +
      (G L b).map (sndX φ a) ≫ ιTensorObj Y L a b n h ≫ inrX (T φ L) n

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem compare_inverse (n : ℤ) :
    (compare φ L).f n ≫ inverseAt φ L n = 𝟙 _ := by
  apply homotopyCofiber.ext_from_X (T φ L) (n+1) n rfl
  · apply mapBifunctor.hom_ext
    intro a b h
    change a+b=n+1 at h
    obtain ⟨a,rfl⟩ : ∃ a', a=a'+1 := ⟨a-1,by omega⟩
    erw [inl_component_assoc φ L a b n h,Category.assoc]
    simp only [inverseAt,ι_mapBifunctorDesc,Preadditive.comp_add,
      ← Functor.map_comp_assoc,inlX_fstX,inlX_sndX,Functor.map_zero,zero_comp,add_zero]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  · apply mapBifunctor.hom_ext
    intro a b h
    change a+b=n at h
    erw [inr_component_assoc φ L a b n h,Category.assoc]
    simp only [inverseAt,ι_mapBifunctorDesc,Preadditive.comp_add,
      ← Functor.map_comp_assoc,inrX_fstX,inrX_sndX,Functor.map_zero,zero_comp,zero_add]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem inverse_compare (n : ℤ) :
    inverseAt φ L n ≫ (compare φ L).f n = 𝟙 _ := by
  apply mapBifunctor.hom_ext
  intro a b h
  change a+b=n at h
  unfold inverseAt
  erw [ι_mapBifunctorDesc_assoc,Preadditive.add_comp]
  simp only [Category.assoc,inl_component φ L a b n (by omega),inr_component φ L a b n h]
  erw [← Functor.map_comp_assoc,← Functor.map_comp_assoc,← Preadditive.add_comp,← Functor.map_add]
  have hi : fstX φ a (a+1) rfl ≫ inlX φ (a+1) a rfl +
      sndX φ a ≫ inrX φ a = 𝟙 _ := mappingCone.id_X φ a (a+1) rfl
  erw [hi,CategoryTheory.Functor.map_id,Category.id_comp]

/-- Tensoring in the first variable commutes with the Čech cone. -/
def coneIso : E φ L ≅ tensorObj (Z φ) L := by
  letI : ∀ n, IsIso ((compare φ L).f n) := fun n =>
    ⟨⟨inverseAt φ L n,compare_inverse φ L n,inverse_compare φ L n⟩⟩
  letI := HomologicalComplex.Hom.isIso_of_components (compare φ L)
  exact asIso (compare φ L)

/-- The same statement for the mapping fiber with its actual negative-one shift. -/
def coconeIso : tensorObj (mappingCocone φ) L ≅ mappingCocone (T φ L) :=
  mapBifunctorShift₁Iso (Z φ) L (F (k := k)) (-1) ≪≫
    (CategoryTheory.shiftFunctor _ (-1:ℤ)).mapIso (coneIso φ L).symm

section Naturality
variable {L'} (r : L ⟶ L')

private theorem square : T φ L ≫ tensorHom (𝟙 Y) r = tensorHom (𝟙 X) r ≫ T φ L' :=
  (((F (k := k)).map₂CochainComplex.map φ).naturality r).symm

/-- The map of the two Čech cones induced by horizontal restriction. -/
def restrictCone : E φ L ⟶ E φ L' :=
  mappingCone.map (T φ L) (T φ L') (tensorHom (𝟙 X) r) (tensorHom (𝟙 Y) r) (square φ L r)

private theorem leftRestrict (n : ℤ) :
    inlX (T φ L) (n+1) n rfl ≫ (restrictCone φ L r).f n =
      (tensorHom (𝟙 X) r).f (n+1) ≫ inlX (T φ L') (n+1) n rfl := by
  change (mappingCone.inl (T φ L)).v (n+1) n (by omega) ≫ _ = _
  unfold restrictCone mappingCone.map
  erw [mappingCone.inl_v_desc_f,HomComplex.Cochain.zero_cochain_comp_v,HomComplex.Cochain.ofHom_v]
  rfl

private theorem rightRestrict (n : ℤ) :
    inrX (T φ L) n ≫ (restrictCone φ L r).f n =
      (tensorHom (𝟙 Y) r).f n ≫ inrX (T φ L') n := by
  change (mappingCone.inr (T φ L)).f n ≫ _ = _
  unfold restrictCone mappingCone.map
  erw [mappingCone.inr_f_desc_f]
  rfl

private theorem tensor_restrict (P : C (k := k)) (a b n : ℤ) (h : a+b=n) :
    ιTensorObj P L a b n h ≫ (tensorHom (𝟙 P) r).f n =
      (F.obj (P.X a)).map (r.f b) ≫ ιTensorObj P L' a b n h := by
  erw [ι_mapBifunctorMap]
  simp only [HomologicalComplex.id_f,CategoryTheory.Functor.map_id,NatTrans.id_app,Category.id_comp]

private theorem action {A B : M (k := k)} (f : A ⟶ B) (b : ℤ) :
    (G L b).map f ≫ (F.obj B).map (r.f b) =
      (F.obj A).map (r.f b) ≫ (G L' b).map f :=
  ((F.map f).naturality (r.f b)).symm

/-- The cone interchange commutes with every horizontal chain map. -/
theorem compare_restriction :
    compare φ L ≫ tensorHom (𝟙 (Z φ)) r = restrictCone φ L r ≫ compare φ L' := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (compare φ L).f n ≫ (tensorHom (𝟙 (Z φ)) r).f n =
    (restrictCone φ L r).f n ≫ (compare φ L').f n
  apply homotopyCofiber.ext_from_X (T φ L) (n+1) n rfl
  · apply mapBifunctor.hom_ext
    intro a b h
    change a+b=n+1 at h
    obtain ⟨a,rfl⟩ : ∃ p, a=p+1 := ⟨a-1,by omega⟩
    erw [inl_component_assoc φ L a b n h,← Category.assoc (inlX _ _ _ _),leftRestrict φ L r n,
      Category.assoc (tensorHom (𝟙 X) r |>.f (n+1)),← Category.assoc, tensor_restrict L r X (a+1) b (n+1) h]
    erw [Category.assoc ((G L b).map (inlX φ (a+1) a rfl)),tensor_restrict L r (Z φ) a b n (by omega),
      Category.assoc ((F.obj (X.X (a+1))).map (r.f b)),inl_component φ L' a b n h,
      ← Category.assoc ((G L b).map (inlX φ (a+1) a rfl)),action L r (inlX φ (a+1) a rfl) b,Category.assoc]
  · apply mapBifunctor.hom_ext
    intro a b h
    change a+b=n at h
    erw [inr_component_assoc φ L a b n h,← Category.assoc (inrX _ _),rightRestrict φ L r n,
      Category.assoc (tensorHom (𝟙 Y) r |>.f n),← Category.assoc,tensor_restrict L r Y a b n h]
    erw [Category.assoc ((G L b).map (inrX φ a)),tensor_restrict L r (Z φ) a b n h,
      Category.assoc ((F.obj (Y.X a)).map (r.f b)),inr_component φ L' a b n h,
      ← Category.assoc ((G L b).map (inrX φ a)),action L r (inrX φ a) b,Category.assoc]

private theorem tensorShift (P : C (k := k)) (d : ℤ) :
    tensorHom (𝟙 (P⟦d⟧)) r ≫ (mapBifunctorShift₁Iso P L' F d).hom =
      (mapBifunctorShift₁Iso P L F d).hom ≫ (tensorHom (𝟙 P) r)⟦d⟧' := by
  have h := NatTrans.shift_app_comm ((F (k := k)).map₂CochainComplex.flip.map r) d P
  rw [CategoryTheory.Functor.commShiftIso_map₂CochainComplex_flip_hom_app,
    CategoryTheory.Functor.commShiftIso_map₂CochainComplex_flip_hom_app] at h
  exact h.symm

/-- Horizontal restriction on the shifted cone agrees with horizontal
restriction on the tensor of the mapping fiber. -/
theorem cocone_restriction :
    tensorHom (𝟙 (mappingCocone φ)) r ≫ (coconeIso φ L').hom =
      (coconeIso φ L).hom ≫ (restrictCone φ L r)⟦(-1:ℤ)⟧' := by
  let e := coneIso φ L
  let e' := coneIso φ L'
  let S := CategoryTheory.shiftFunctor (C (k := k)) (-1:ℤ)
  have h : e.hom ≫ tensorHom (𝟙 (Z φ)) r = restrictCone φ L r ≫ e'.hom :=
    compare_restriction φ L r
  have he : tensorHom (𝟙 (Z φ)) r ≫ e'.inv = e.inv ≫ restrictCone φ L r := by
    rw [← cancel_epi e.hom,← Category.assoc,h,Category.assoc,e'.hom_inv_id,Category.comp_id,
      e.hom_inv_id_assoc]
  have hs : tensorHom (𝟙 ((Z φ)⟦(-1:ℤ)⟧)) r ≫
      (mapBifunctorShift₁Iso (Z φ) L' F (-1)).hom =
    (mapBifunctorShift₁Iso (Z φ) L F (-1)).hom ≫ S.map (tensorHom (𝟙 (Z φ)) r) :=
    tensorShift L r (Z φ) (-1)
  change tensorHom (𝟙 ((Z φ)⟦(-1:ℤ)⟧)) r ≫ (mapBifunctorShift₁Iso (Z φ) L' F (-1)).hom ≫ S.map e'.inv =
    ((mapBifunctorShift₁Iso (Z φ) L F (-1)).hom ≫ S.map e.inv) ≫ S.map (restrictCone φ L r)
  erw [← Category.assoc,hs,Category.assoc,Category.assoc,← S.map_comp,he,S.map_comp]
  exact (Category.assoc _ _ _).symm

end Naturality

end CycleQ2TensorMappingCone


namespace CycleQ2CurveCechFiber
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex HomComplex
open CycleQ2TwoChartTraceComplex

variable {k : Type} [Field k]
variable {A₀ A₁ B₀ B₁ M₀ M₁ : Type}
  [AddCommGroup A₀] [Module k A₀] [AddCommGroup A₁] [Module k A₁]
  [AddCommGroup B₀] [Module k B₀] [AddCommGroup B₁] [Module k B₁]
  [AddCommGroup M₀] [Module k M₀] [AddCommGroup M₁] [Module k M₁]
  (dA : A₀ →ₗ[k] A₁) (dB : B₀ →ₗ[k] B₁) (dM : M₀ →ₗ[k] M₁)
  (u : A₀ →ₗ[k] M₀) (v : B₀ →ₗ[k] M₀)
  (du : A₁ →ₗ[k] M₁) (dv : B₁ →ₗ[k] M₁)
  (hu : ∀ a, du (dA a) = dM (u a)) (hv : ∀ b, dv (dB b) = dM (v b))

private abbrev term (P Q : ModuleCat.{0} k) : ℕ → ModuleCat.{0} k
  | 0 => P
  | 1 => Q
  | _ + 2 => ModuleCat.of k (Fin 0 → k)

private def diff {P Q : ModuleCat.{0} k} (d : P ⟶ Q) : ∀ n, term P Q n ⟶ term P Q (n+1)
  | 0 => d
  | _ + 1 => 0

def row {P Q : ModuleCat.{0} k} (d : P ⟶ Q) : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (term P Q) (diff d) (fun n => by cases n <;> exact comp_zero)

private abbrev charts := row (ModuleCat.ofHom (dA.prodMap dB))
private abbrev overlap := row (ModuleCat.ofHom dM)

local notation "T" => complex dA dB dM u v du dv hu hv
local notation "F" => charts dA dB
local notation "G" => overlap dM
local notation "E" => ComplexShape.embeddingUpNat

private def components (u : A₀ →ₗ[k] M₀) (v : B₀ →ₗ[k] M₀) : (A₀ × B₀) →ₗ[k] M₀ :=
  u.comp (LinearMap.fst k A₀ B₀) - v.comp (LinearMap.snd k A₀ B₀)

def rowMap (e : A₀ →ₗ[k] B₀) (f : A₁ →ₗ[k] B₁) (h : ∀ x, f (dA x) = dB (e x)) : row (ModuleCat.ofHom dA) ⟶ row (ModuleCat.ofHom dB) where
  f n := match n with
    | 0 => ModuleCat.ofHom e
    | 1 => ModuleCat.ofHom f
    | _ + 2 => 0
  comm' i j hij := by
    obtain rfl : j = i+1 := hij.symm
    cases i with
    | zero => exact ModuleCat.hom_ext (LinearMap.ext fun x => (h x).symm)
    | succ n => exact ModuleCat.hom_ext (LinearMap.ext fun _ => @Subsingleton.elim (Fin 0 → k) _ _ _)

def restriction : F ⟶ G :=
  rowMap (dA.prodMap dB) dM (components u v) (components du dv) (fun x => by
    change du (dA x.1) - dv (dB x.2) = dM (u x.1 - v x.2)
    rw [map_sub,hu,hv])

private def pf : ∀ n, (T).X n ⟶ (F).X n
  | 0 => 𝟙 _
  | 1 => ModuleCat.ofHom (LinearMap.snd k M₀ (A₁ × B₁))
  | _+2 => 0

def projection : T ⟶ F where
  f := pf dA dB dM u v du dv hu hv
  comm' i j hij := by
    obtain rfl : j = i+1 := hij.symm
    cases i with
    | zero => rfl
    | succ n =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact @Subsingleton.elim (Fin 0 → k) _ _ _

private def sf : ∀ i j, (T).X i ⟶ (G).X j
  | 1,0 => ModuleCat.ofHom (LinearMap.fst k M₀ _)
  | 2,1 => 𝟙 _
  | _,_ => 0

local notation "p" => projection dA dB dM u v du dv hu hv
local notation "ρ" => restriction dA dB dM u v du dv hu hv

def overlapHomotopy : Homotopy (p ≫ ρ) 0 where
  hom := sf dA dB dM u v du dv hu hv
  zero i j h := by
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => cases j <;> first | exact (h rfl).elim | rfl
      | succ i =>
        cases i with
        | zero => cases j with
          | zero => rfl
          | succ j => cases j <;> first | exact (h rfl).elim | rfl
        | succ i => cases j <;> rfl
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel i (i+1) from rfl)]
    cases i with
    | zero =>
      rw [prevD_eq_zero _ _ (by
        rintro h
        exact Nat.noConfusion h)]
      rw [HomologicalComplex.zero_f,add_zero,add_zero]
      rfl
    | succ i =>
      rw [prevD_eq _ (show (ComplexShape.up ℕ).Rel i (i+1) from rfl)]
      cases i with
      | zero =>
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change du x.2.1 - dv x.2.2 = (du x.2.1 - dv x.2.2 - dM x.1) + dM x.1 + 0
        abel
      | succ i =>
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact @Subsingleton.elim (Fin 0 → k) _ _ _

local notation "H" => overlapHomotopy dA dB dM u v du dv hu hv

private def vertical : Cochain ((T).extend E) ((G).extend E) (-1) :=
  -(Cochain.ofHomotopy ((H).extend E))

def toFiber : (T).extend E ⟶ mappingCocone (extendMap ρ E) :=
  mappingCocone.lift (extendMap ρ E) (extendMap p E)
    (vertical dA dB dM u v du dv hu hv) (by
      simp only [vertical,δ_neg,δ_ofHomotopy,extendMap_zero,Cochain.ofHom_zero,
        sub_zero,extendMap_comp,neg_add_cancel])

section FiberParts
variable {K L : CochainComplex (ModuleCat.{0} k) ℤ} (φ : K ⟶ L)

private def parts (i j : ℤ) (h : i + -1 = j) :
    (mappingCocone φ).X i ≃ₗ[k] (K.X i × L.X j) where
  toLinearMap := ((mappingCocone.fst φ).f i).hom.prod ((mappingCocone.snd φ).v i j h).hom
  invFun x := (mappingCocone.inl φ).v i i (add_zero i) x.1 +
    (mappingCocone.inr φ).1.v j i (by omega) x.2
  left_inv x := by
    exact congrArg (fun f : (mappingCocone φ).X i ⟶ _ => f x) (mappingCocone.id_X φ i j h)
  right_inv x := by
    rcases x with ⟨a,b⟩
    apply Prod.ext
    · change (mappingCocone.fst φ).f i (_+_) = a
      rw [map_add]
      have h₁ := congrArg (fun f : K.X i ⟶ _ => f a) (mappingCocone.inl_v_fst_f φ i)
      have h₂ := congrArg (fun f : L.X j ⟶ _ => f b) (mappingCocone.inr_v_fst_f φ j i (by omega))
      change _ + _ = _
      rw [show (mappingCocone.fst φ).f i ((mappingCocone.inl φ).v i i _ a) = a from h₁,
        show (mappingCocone.fst φ).f i ((mappingCocone.inr φ).1.v j i _ b) = 0 from h₂,add_zero]
    · change (mappingCocone.snd φ).v i j h (_+_) = b
      rw [map_add]
      have h₁ := congrArg (fun f : K.X i ⟶ _ => f a) (mappingCocone.inl_v_snd_v φ i j h)
      have h₂ := congrArg (fun f : L.X j ⟶ _ => f b) (mappingCocone.inr_v_snd_v φ j i (by omega))
      rw [show (mappingCocone.snd φ).v i j _ ((mappingCocone.inl φ).v i i _ a) = 0 from h₁,
        show (mappingCocone.snd φ).v i j _ ((mappingCocone.inr φ).1.v j i _ b) = b from h₂,zero_add]
end FiberParts

local notation "κ" => toFiber dA dB dM u v du dv hu hv

private theorem small_positive (n : ℕ) :
    Function.Bijective (fun x : (T).X (n+1) => ((p).f (n+1) x, -(H).hom (n+1) n x)) := by
  cases n with
  | zero =>
    change Function.Bijective (fun x : M₀ × A₁ × B₁ => (x.2,-x.1))
    exact (show (M₀ × A₁ × B₁) ≃ ((A₁ × B₁) × M₀) from
      { toFun := fun x => (x.2,-x.1)
        invFun := fun x => (-x.2,x.1)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }).bijective
  | succ n =>
    cases n with
    | zero =>
      change Function.Bijective (fun x : M₁ => ((0 : Fin 0 → k), -x))
      refine ⟨fun x y h => neg_injective (congrArg Prod.snd h),?_⟩
      rintro ⟨f,x⟩
      exact ⟨-x,Prod.ext (Subsingleton.elim _ _) (neg_neg _)⟩
    | succ n =>
      refine ⟨fun _ _ _ => @Subsingleton.elim (Fin 0 → k) _ _ _,?_⟩
      intro y
      exact ⟨0,@Subsingleton.elim ((Fin 0 → k) × (Fin 0 → k)) _ _ _⟩

private theorem extended_positive (n : ℕ) :
    Function.Bijective ((κ).f ((n:ℤ)+1)) := by
  let i : ℤ := (n:ℤ)+1
  let j : ℤ := n
  have hi : (E).f (n+1) = i := by rfl
  have hj : (E).f n = j := rfl
  let s := ((T).extendXIso E hi).toLinearEquiv
  let a := ((F).extendXIso E hi).toLinearEquiv
  let b := ((G).extendXIso E hj).toLinearEquiv
  let target := (parts (extendMap ρ E) i j (by dsimp [i,j]; omega)).trans (a.prodCongr b)
  apply (Function.Bijective.of_comp_iff' target.bijective ((κ).f i)).mp
  have eq : (fun x => target ((κ).f i x)) =
      (fun x : (T).X (n+1) => ((p).f (n+1) x, -(H).hom (n+1) n x)) ∘ s := by
    funext x
    apply Prod.ext
    · change a (((κ).f i ≫ (mappingCocone.fst _).f i) x) = _
      rw [toFiber,mappingCocone.lift_f_fst_f, extendMap_f _ E hi]
      change (((F).extendXIso E hi).inv ≫ ((F).extendXIso E hi).hom) _ = _
      simp [s]
      rfl
    · change b (((κ).f i ≫ (mappingCocone.snd _).v i j (by dsimp [i,j]; omega)) x) = _
      rw [toFiber,mappingCocone.lift_f_snd_v]
      change b (-((H).extend E).hom i j x) = _
      rw [map_neg]
      change -b ((Homotopy.extend.hom E (H).hom i j) x) = _
      rw [Homotopy.extend.hom_eq E (H).hom hi hj]
      change -((((G).extendXIso E hj).inv ≫ ((G).extendXIso E hj).hom) _) = _
      simp [s]
      rfl
  rw [show (⇑target ∘ ⇑((κ).f i)) = _ from eq]
  exact (small_positive dA dB dM u v du dv hu hv n).comp s.bijective


private theorem extended_nonpos (i : ℤ) (hi : i ≤ 0) : Function.Bijective ((κ).f i) := by
  let j := i - 1
  have negative (a : ℤ) (ha : a < 0) (n : ℕ) : (E).f n ≠ a := by
    change (n:ℤ) ≠ a
    omega
  let : Subsingleton (((G).extend E).X j) :=
    ModuleCat.isZero_iff_subsingleton.mp ((G).isZero_extend_X E j (negative j (by dsimp [j]; omega)))
  let : Unique (((G).extend E).X j) := uniqueOfSubsingleton 0
  let target := (parts (extendMap ρ E) i j rfl).toEquiv.trans (Equiv.prodUnique _ _)
  apply (Function.Bijective.of_comp_iff' target.bijective ((κ).f i)).mp
  have eq : (⇑target ∘ ⇑((κ).f i)) = ⇑((extendMap p E).f i) := by
    funext x
    change (((κ).f i ≫ (mappingCocone.fst _).f i) x) = _
    rw [toFiber,mappingCocone.lift_f_fst_f]
  rw [eq]
  obtain hn | rfl := lt_or_eq_of_le hi
  · let : Subsingleton (((F).extend E).X i) :=
      ModuleCat.isZero_iff_subsingleton.mp ((F).isZero_extend_X E i (negative i hn))
    let : Subsingleton (((T).extend E).X i) :=
      ModuleCat.isZero_iff_subsingleton.mp ((T).isZero_extend_X E i (negative i hn))
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  · rw [extendMap_f p E (show (E).f 0 = 0 from rfl)]
    let : IsIso ((p).f 0) := inferInstanceAs (IsIso (𝟙 ((T).X 0)))
    exact ConcreteCategory.bijective_of_isIso _

def curveFiberIso : (T).extend E ≅ mappingCocone (extendMap ρ E) := by
  let (i : ℤ) : IsIso ((κ).f i) := (ConcreteCategory.isIso_iff_bijective _).mpr (by
    by_cases h : i ≤ 0
    · exact extended_nonpos dA dB dM u v du dv hu hv i h
    · obtain ⟨n,hn⟩ : ∃ n : ℕ, i = (n:ℤ) + 1 := ⟨(i-1).toNat,by omega⟩
      subst i
      exact extended_positive dA dB dM u v du dv hu hv n)
  let : IsIso κ := Hom.isIso_of_components κ
  exact asIso κ

local notation "A" => row (ModuleCat.ofHom dA)
local notation "B" => row (ModuleCat.ofHom dB)
local notation "D" => row (ModuleCat.ofHom (dA.prodMap dB))

private theorem row_ext {a b : A ⟶ B} (h₀ : a.f 0 = b.f 0) (h₁ : a.f 1 = b.f 1) : a = b := by
  apply Hom.ext
  funext n
  cases n with
  | zero => exact h₀
  | succ n =>
    cases n with
    | zero => exact h₁
    | succ n => exact ModuleCat.hom_ext (LinearMap.ext fun _ => @Subsingleton.elim (Fin 0 → k) _ _ _)

private def pairBicone : BinaryBicone A B where
  pt := D
  fst := rowMap _ _ (LinearMap.fst k A₀ B₀) (LinearMap.fst k A₁ B₁) (fun _ => rfl)
  snd := rowMap _ _ (LinearMap.snd k A₀ B₀) (LinearMap.snd k A₁ B₁) (fun _ => rfl)
  inl := rowMap _ _ (LinearMap.inl k A₀ B₀) (LinearMap.inl k A₁ B₁) (fun x => by
    change (dA x,0) = (dA x,dB 0)
    rw [map_zero])
  inr := rowMap _ _ (LinearMap.inr k A₀ B₀) (LinearMap.inr k A₁ B₁) (fun x => by
    change (0,dB x) = (dA 0,dB x)
    rw [map_zero])
  inl_fst := row_ext _ _ rfl rfl
  inl_snd := row_ext _ _ rfl rfl
  inr_fst := row_ext _ _ rfl rfl
  inr_snd := row_ext _ _ rfl rfl

private def pairBilimit : (pairBicone dA dB).IsBilimit := by
  apply isBinaryBilimitOfTotal
  apply row_ext
  all_goals
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x,y⟩
    apply Prod.ext
    · exact add_zero x
    · exact zero_add y

def pairIso : D ≅ A ⊞ B := biprod.uniqueUpToIso _ _ (pairBilimit dA dB)

/-- The two actual restrictions occur with opposite signs under the chart splitting. -/
theorem pairIso_difference :
    (pairIso dA dB).hom ≫ biprod.desc (rowMap dA dM u du hu) (-(rowMap dB dM v dv hv)) =
      restriction dA dB dM u v du dv hu hv := by
  change biprod.lift _ _ ≫ biprod.desc _ _ = _
  erw [biprod.lift_desc]
  apply row_ext
  all_goals
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (sub_eq_add_neg _ _).symm

end CycleQ2CurveCechFiber

namespace CycleQ2NativeCurveFiber

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open CycleQ2LaurentProjectiveLine CycleQ2ProjectiveLineStructure
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2NativeCurveTraceComplex (pullLinear)
open CycleQ2ExactFrameThreeDeRham (onePullback_d)
open CycleQ2CurveCechFiber HomologicalComplex CochainComplex
open scoped KaehlerDifferential

variable {k : Type} [Field k]
private abbrev C := CochainComplex (ModuleCat.{0} k) ℤ
abbrev horizontal (L : C (k := k)) :=
  (curriedTensor (ModuleCat.{0} k)).map₂CochainComplex.flip.obj L

private instance (L : C (k := k)) : (horizontal L).Additive where
  map_add {X Y} f g := by
    apply Hom.ext
    funext n
    apply mapBifunctor.hom_ext
    intro a b h
    change ιTensorObj X L a b n h ≫ (tensorHom (f+g) (𝟙 L)).f n = _
    erw [ι_mapBifunctorMap]
    change _ = ιTensorObj X L a b n h ≫ ((tensorHom f (𝟙 L)).f n + (tensorHom g (𝟙 L)).f n)
    erw [Preadditive.comp_add,ι_mapBifunctorMap,ι_mapBifunctorMap]
    simp only [HomologicalComplex.add_f_apply,Functor.map_add,NatTrans.app_add,Preadditive.add_comp]

variable (k : Type) [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
  (q : X ⟶ line k) [IsFinite q] [IsDominant q]

local notation "S" => CycleQ2FiniteCurveCover.square k q
local notation "p" => q ≫ structureMap k
local notation "E" => ComplexShape.embeddingUpNat
private abbrev derivative (V : X.Opens) :
    letI := (sectionCoefficients p V).toAlgebra
    Γ(X,V) →ₗ[k] Ω[Γ(X,V)⁄k] :=
  letI := (sectionCoefficients p V).toAlgebra
  (KaehlerDifferential.D k Γ(X,V)).toLinearMap

def chartPair : CochainComplex (ModuleCat.{0} k) ℤ :=
  letI (V : X.Opens) := (sectionCoefficients p V).toAlgebra
  (row (ModuleCat.ofHom ((derivative k q (S).X₂).prodMap (derivative k q (S).X₃)))).extend E

def intersectionRow : CochainComplex (ModuleCat.{0} k) ℤ :=
  letI (V : X.Opens) := (sectionCoefficients p V).toAlgebra
  (row (ModuleCat.ofHom (derivative k q (S).X₁))).extend E

/-- Difference of the actual restrictions on functions and one-forms to the overlap. -/
def chartDifference : chartPair k q ⟶ intersectionRow k q := by
  letI (V : X.Opens) := (sectionCoefficients p V).toAlgebra
  let u := restrict p (S).f₁₂.le
  let v := restrict p (S).f₁₃.le
  exact extendMap (CycleQ2CurveCechFiber.restriction (derivative k q (S).X₂) (derivative k q (S).X₃)
    (derivative k q (S).X₁) u.toLinearMap v.toLinearMap (pullLinear u) (pullLinear v)
    (onePullback_d u) (onePullback_d v)) E

/-- Identification of the signed two-open complex used by the proper curve trace. -/
def nativeIso : CycleQ2CurveTensorTrace.curve k q ≅ mappingCocone (chartDifference k q) := by
  letI (V : X.Opens) := (sectionCoefficients p V).toAlgebra
  let u := restrict p (S).f₁₂.le
  let v := restrict p (S).f₁₃.le
  exact curveFiberIso (derivative k q (S).X₂) (derivative k q (S).X₃)
    (derivative k q (S).X₁) u.toLinearMap v.toLinearMap (pullLinear u) (pullLinear v)
    (onePullback_d u) (onePullback_d v)

def affineRow (V : X.Opens) : C (k := k) :=
  letI := (sectionCoefficients p V).toAlgebra
  (row (ModuleCat.ofHom (derivative k q V))).extend E

def affineRestriction {U V : X.Opens} (h : U ≤ V) : affineRow k q V ⟶ affineRow k q U := by
  letI (W : X.Opens) := (sectionCoefficients p W).toAlgebra
  let u := restrict p h
  exact extendMap (rowMap (derivative k q V) (derivative k q U) u.toLinearMap (pullLinear u)
    (onePullback_d u)) E

private abbrev integrateRows (L : C (k := k)) := (E).extendFunctor (ModuleCat.{0} k) ⋙ horizontal L

/-- Splitting the pair before and after forming the horizontal tensor. -/
def tensorPair (L : C (k := k)) :
    tensorObj (chartPair k q) L ≅
      tensorObj (affineRow k q (S).X₂) L ⊞ tensorObj (affineRow k q (S).X₃) L := by
  letI (W : X.Opens) := (sectionCoefficients p W).toAlgebra
  let F := integrateRows k L
  let : F.Additive := inferInstanceAs (((E).extendFunctor (ModuleCat.{0} k) ⋙ horizontal L).Additive)
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  exact F.mapIso (pairIso (derivative k q (S).X₂) (derivative k q (S).X₃)) ≪≫ F.mapBiprod _ _

omit [CharZero k] in
private theorem map_difference {A B P Z : CochainComplex (ModuleCat.{0} k) ℕ}
    (F : CochainComplex (ModuleCat.{0} k) ℕ ⥤ C (k := k)) [F.Additive]
    [PreservesBinaryBiproduct A B F] (e : P ≅ A ⊞ B) (a : A ⟶ Z) (b : B ⟶ Z) (f : P ⟶ Z)
    (h : e.hom ≫ biprod.desc a (-b) = f) :
    (F.mapIso e ≪≫ F.mapBiprod A B).hom ≫ biprod.desc (F.map a) (-F.map b) = F.map f := by
  change (F.map e.hom ≫ (F.mapBiprod A B).hom) ≫ _ = _
  rw [Category.assoc,← F.map_neg,biprod.mapBiprod_hom_desc,← F.map_comp,h]

omit [CharZero k] [IsFinite q] [IsDominant q] in
/-- Both overlap maps after tensoring are given by the original scheme restrictions. -/
theorem tensorPair_difference (L : C (k := k)) :
    (tensorPair k q L).hom ≫
      biprod.desc (tensorHom (affineRestriction k q (S).f₁₂.le) (𝟙 L))
        (-tensorHom (affineRestriction k q (S).f₁₃.le) (𝟙 L)) =
      tensorHom (chartDifference k q) (𝟙 L) := by
  let (W : X.Opens) := (sectionCoefficients p W).toAlgebra
  let F := integrateRows k L
  let : F.Additive := inferInstanceAs (((E).extendFunctor (ModuleCat.{0} k) ⋙ horizontal L).Additive)
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  let u := restrict p (S).f₁₂.le
  let v := restrict p (S).f₁₃.le
  let dA := derivative k q (S).X₂
  let dB := derivative k q (S).X₃
  let dM := derivative k q (S).X₁
  let ru := rowMap dA dM u.toLinearMap (pullLinear u) (onePullback_d u)
  let rv := rowMap dB dM v.toLinearMap (pullLinear v) (onePullback_d v)
  let ρ := CycleQ2CurveCechFiber.restriction dA dB dM u.toLinearMap v.toLinearMap
    (pullLinear u) (pullLinear v) (onePullback_d u) (onePullback_d v)
  exact map_difference k F (pairIso dA dB) ru rv ρ
    (pairIso_difference dA dB dM u.toLinearMap v.toLinearMap (pullLinear u) (pullLinear v)
      (onePullback_d u) (onePullback_d v))


end CycleQ2NativeCurveFiber

namespace CycleQ2NativeCurveFiber
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open CycleQ2LaurentProjectiveLine
open HomologicalComplex CochainComplex

variable {k : Type} [Field k]

private def reindexFiber {A B Z : C (k := k)} (f : A ⟶ Z) (g : B ⟶ Z)
    (e : A ≅ B) (h : e.hom ≫ g = f) : mappingCocone f ≅ mappingCocone g := by
  have h₁ : f ≫ 𝟙 Z = e.hom ≫ g := by simp [h]
  have h₂ : g ≫ 𝟙 Z = e.inv ≫ f := by rw [← h]; simp
  apply (CategoryTheory.shiftFunctor _ (-1:ℤ)).mapIso
  exact
    { hom := mappingCone.map f g e.hom (𝟙 _) h₁
      inv := mappingCone.map g f e.inv (𝟙 _) h₂
      hom_inv_id := by rw [← mappingCone.map_comp]; simp [mappingCone.map_id]
      inv_hom_id := by rw [← mappingCone.map_comp]; simp [mappingCone.map_id] }

variable (k) [CharZero k] {X : Scheme.{0}} [IsIntegral X]
  (q : X ⟶ line k) [IsFinite q] [IsDominant q] (L : C (k := k))
local notation "S" => CycleQ2FiniteCurveCover.square k q

/-- The cylinder tensor complex is the mapping fiber of the signed restrictions
of the two genuine affine curve de Rham rows tensored with the horizontal complex. -/
def tensorRectangle :
    tensorObj (CycleQ2CurveTensorTrace.curve k q) L ≅ mappingCocone
      (biprod.desc (tensorHom (affineRestriction k q (S).f₁₂.le) (𝟙 L))
        (-tensorHom (affineRestriction k q (S).f₁₃.le) (𝟙 L))) :=
  (horizontal L).mapIso (nativeIso k q) ≪≫
    CycleQ2TensorMappingCone.coconeIso (chartDifference k q) L ≪≫
    reindexFiber _ _ (tensorPair k q L) (tensorPair_difference k q L)

/-- The ordinary (unshifted) restriction cone has Čech degree one less.
In particular its degree three is the tensor complex's degree four. -/
def rectangleCohomology (n : ℤ) :
    (tensorObj (CycleQ2CurveTensorTrace.curve k q) L).homology n ≅
    (mappingCone (biprod.desc (tensorHom (affineRestriction k q (S).f₁₂.le) (𝟙 L))
      (-tensorHom (affineRestriction k q (S).f₁₃.le) (𝟙 L)))).homology (n-1) :=
  (homologyFunctor (ModuleCat.{0} k) (.up ℤ) n).mapIso (tensorRectangle k q L) ≪≫
    ((homologyFunctor (ModuleCat.{0} k) (.up ℤ) 0).shiftIso (-1:ℤ) n (n-1) (by omega)).app _

end CycleQ2NativeCurveFiber
#print axioms CycleQ2NativeCurveFiber.tensorRectangle
#print axioms CycleQ2NativeCurveFiber.rectangleCohomology

/-! Tensoring a fixed curve row on the left through the alternating mapping
cocone of two target opens. On a curve term of degree a, the shifted target
summand carries the same sign as the target differential in the total tensor.
This is the comparison needed when adjoining a target open to the Čech cover. -/

namespace CycleQ2RightTensorMappingCone
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex CochainComplex
open HomologicalComplex.homotopyCofiber

variable {k : Type} [Field k]
private abbrev M := ModuleCat.{0} k
private abbrev C := CochainComplex (M (k := k)) ℤ
variable {X Y : C (k := k)} (φ : X ⟶ Y) (L : C (k := k))

private abbrev F := curriedTensor (M (k := k))
private abbrev T := tensorHom (𝟙 L) φ
private abbrev G (i : ℤ) := (F (k := k)).obj (L.X i)
private abbrev Z := mappingCone φ
private abbrev E := mappingCone (T φ L)
private theorem prev (i : ℤ) : ∃ j, (ComplexShape.up ℤ).Rel j i :=
  ⟨i-1,by change i-1+1=i; omega⟩

private def changeEndpoints {P R : C (k := k)} {a b a' b' : P ⟶ R}
    (H : Homotopy a b) (e : a' = a) (f : b' = b) : Homotopy a' b' where
  hom := H.hom
  zero := H.zero
  comm i := by rw [e,f]; exact H.comm i

private def lifted : Homotopy (T φ L ≫ tensorHom (𝟙 L) (inr φ)) 0 := by
  let H := mapBifunctorMapHomotopy₂ (𝟙 L) (inrCompHomotopy φ prev)
    (F (k := k)) (.up ℤ)
  refine changeEndpoints H ?_ ?_
  · let B := (F (k := k)).map₂CochainComplex.obj L
    change B.map φ ≫ B.map (inr φ) = B.map (φ ≫ inr φ)
    rw [Functor.map_comp]
  · apply HomologicalComplex.Hom.ext
    funext i
    apply mapBifunctor.hom_ext
    intro a b h
    simp [F]

def compare : E φ L ⟶ tensorObj L (Z φ) :=
  homotopyCofiber.desc (T φ L) (tensorHom (𝟙 L) (inr φ)) (lifted φ L)

@[reassoc]
private theorem inr_component (a b n : ℤ) (h : a+b=n) :
    ιTensorObj L Y a b n h ≫ inrX (T φ L) n ≫ (compare φ L).f n =
      (G L a).map (inrX φ b) ≫ ιTensorObj L (Z φ) a b n h := by
  unfold compare
  erw [homotopyCofiber.inrX_desc_f]
  change _ ≫ (mapBifunctorMap (𝟙 L) (inr φ) _ _).f n = _
  erw [ι_mapBifunctorMap]
  erw [HomologicalComplex.id_f,CategoryTheory.Functor.map_id,NatTrans.id_app,Category.id_comp]

@[reassoc]
private theorem inl_component (a b n : ℤ) (h : a+(b+1)=n+1) :
    ιTensorObj L X a (b+1) (n+1) h ≫ inlX (T φ L) (n+1) n rfl ≫ (compare φ L).f n =
      a.negOnePow • ((G L a).map (inlX φ (b+1) b rfl) ≫
        ιTensorObj L (Z φ) a b n (by omega)) := by
  unfold compare
  erw [homotopyCofiber.inlX_desc_f]
  let H := inrCompHomotopy φ prev
  change _ ≫ mapBifunctorMapHomotopy.hom₂ (𝟙 L) H (F (k := k)) (.up ℤ) (n+1) n = _
  have hb : (ComplexShape.up ℤ).prev (b+1) = b :=
    (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel b (b+1) from rfl)
  erw [mapBifunctorMapHomotopy.ιMapBifunctor_hom₂ (𝟙 L) H (F (k := k)) (.up ℤ)
    a b (b+1) (n+1) n h hb, ιMapBifunctorOrZero_eq _ _ _ _ a b n (by change a+b=n; omega)]
  simp only [HomologicalComplex.id_f,H,inrCompHomotopy_hom _ _ _ _ (show (ComplexShape.up ℤ).Rel b (b+1) from rfl)]
  erw [CategoryTheory.Functor.map_id,NatTrans.id_app,Category.id_comp]
  rfl

private def inverseAt (n : ℤ) : (tensorObj L (Z φ)).X n ⟶ (E φ L).X n :=
  mapBifunctorDesc (K₁ := L) (K₂ := Z φ) (F := F (k := k)) (c := .up ℤ)
    fun a b h =>
      a.negOnePow • ((G L a).map (fstX φ b (b+1) rfl) ≫
        ιTensorObj L X a (b+1) (n+1) (by change a+b=n at h; omega) ≫
        inlX (T φ L) (n+1) n rfl) +
      (G L a).map (sndX φ b) ≫ ιTensorObj L Y a b n h ≫ inrX (T φ L) n

private theorem compare_inverse (n : ℤ) :
    (compare φ L).f n ≫ inverseAt φ L n = 𝟙 _ := by
  apply homotopyCofiber.ext_from_X (T φ L) (n+1) n rfl
  · apply mapBifunctor.hom_ext
    intro a b h
    change a+b=n+1 at h
    obtain ⟨b,rfl⟩ : ∃ b', b=b'+1 := ⟨b-1,by omega⟩
    erw [inl_component_assoc φ L a b n h, Linear.units_smul_comp, Category.assoc]
    unfold inverseAt
    erw [ι_mapBifunctorDesc,Preadditive.comp_add,Linear.comp_units_smul,
      ← Functor.map_comp_assoc,inlX_fstX,← Functor.map_comp_assoc,inlX_sndX,Functor.map_zero,zero_comp,add_zero]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, smul_smul, Int.units_mul_self, one_smul]
  · apply mapBifunctor.hom_ext
    intro a b h
    change a+b=n at h
    erw [inr_component_assoc φ L a b n h,Category.assoc]
    unfold inverseAt
    erw [ι_mapBifunctorDesc,Preadditive.comp_add, Linear.comp_units_smul,
      ← Functor.map_comp_assoc,inrX_fstX,← Functor.map_comp_assoc,inrX_sndX,Functor.map_zero,zero_comp,smul_zero,zero_add]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]

private theorem inverse_compare (n : ℤ) :
    inverseAt φ L n ≫ (compare φ L).f n = 𝟙 _ := by
  apply mapBifunctor.hom_ext
  intro a b h
  change a+b=n at h
  unfold inverseAt
  erw [ι_mapBifunctorDesc_assoc,Preadditive.add_comp,Linear.units_smul_comp]
  erw [Category.assoc,Category.assoc,inl_component φ L a b n (by omega),
    Linear.comp_units_smul,smul_smul,Int.units_mul_self,one_smul,Category.assoc,inr_component φ L a b n h]
  erw [← Functor.map_comp_assoc,← Functor.map_comp_assoc,← Preadditive.add_comp,← Functor.map_add]
  have hi : fstX φ b (b+1) rfl ≫ inlX φ (b+1) b rfl +
      sndX φ b ≫ inrX φ b = 𝟙 _ := mappingCone.id_X φ b (b+1) rfl
  erw [hi,CategoryTheory.Functor.map_id,Category.id_comp]

/-- Moving the tensor in the left curve variable through a target Čech cone. -/
def coneIso : E φ L ≅ tensorObj L (Z φ) := by
  letI : ∀ n, IsIso ((compare φ L).f n) := fun n =>
    ⟨⟨inverseAt φ L n,compare_inverse φ L n,inverse_compare φ L n⟩⟩
  letI := HomologicalComplex.Hom.isIso_of_components (compare φ L)
  exact asIso (compare φ L)

/-- The signed interchange for the mapping cocone used in the target Čech complex. -/
def coconeIso : tensorObj L (mappingCocone φ) ≅ mappingCocone (T φ L) :=
  mapBifunctorShift₂Iso L (Z φ) (F (k := k)) (-1) ≪≫
    (CategoryTheory.shiftFunctor _ (-1:ℤ)).mapIso (coneIso φ L).symm


section Naturality
variable {L'} (r : L ⟶ L')

private theorem square : T φ L ≫ tensorHom r (𝟙 Y) = tensorHom r (𝟙 X) ≫ T φ L' :=
  (((F (k := k)).map₂CochainComplex.map r).naturality φ)

/-- The map of the two Čech cones induced by curve restriction. -/
def restrictCone : E φ L ⟶ E φ L' :=
  mappingCone.map (T φ L) (T φ L') (tensorHom r (𝟙 X)) (tensorHom r (𝟙 Y)) (square φ L r)

private theorem leftRestrict (n : ℤ) :
    inlX (T φ L) (n+1) n rfl ≫ (restrictCone φ L r).f n =
      (tensorHom r (𝟙 X)).f (n+1) ≫ inlX (T φ L') (n+1) n rfl := by
  change (mappingCone.inl (T φ L)).v (n+1) n (by omega) ≫ _ = _
  unfold restrictCone mappingCone.map
  erw [mappingCone.inl_v_desc_f,HomComplex.Cochain.zero_cochain_comp_v,HomComplex.Cochain.ofHom_v]
  rfl

private theorem rightRestrict (n : ℤ) :
    inrX (T φ L) n ≫ (restrictCone φ L r).f n =
      (tensorHom r (𝟙 Y)).f n ≫ inrX (T φ L') n := by
  change (mappingCone.inr (T φ L)).f n ≫ _ = _
  unfold restrictCone mappingCone.map
  erw [mappingCone.inr_f_desc_f]
  rfl

private theorem tensor_restrict (P : C (k := k)) (a b n : ℤ) (h : a+b=n) :
    ιTensorObj L P a b n h ≫ (tensorHom r (𝟙 P)).f n =
      (F.map (r.f a)).app (P.X b) ≫ ιTensorObj L' P a b n h := by
  erw [ι_mapBifunctorMap]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp]

private theorem action {A B : M (k := k)} (f : A ⟶ B) (a : ℤ) :
    (F.obj (L.X a)).map f ≫ (F.map (r.f a)).app B =
      (F.map (r.f a)).app A ≫ (F.obj (L'.X a)).map f :=
  (F.map (r.f a)).naturality f

/-- The cone interchange commutes with every curve chain map. -/
theorem compare_restriction :
    compare φ L ≫ tensorHom r (𝟙 (Z φ)) = restrictCone φ L r ≫ compare φ L' := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (compare φ L).f n ≫ (tensorHom r (𝟙 (Z φ))).f n =
    (restrictCone φ L r).f n ≫ (compare φ L').f n
  apply homotopyCofiber.ext_from_X (T φ L) (n+1) n rfl
  · apply mapBifunctor.hom_ext
    intro a b h
    change a+b=n+1 at h
    obtain ⟨b,rfl⟩ : ∃ p, b=p+1 := ⟨b-1,by omega⟩
    erw [inl_component_assoc φ L a b n h, ← Category.assoc (inlX _ _ _ _), leftRestrict φ L r n,
      Category.assoc (tensorHom r (𝟙 X) |>.f (n+1)), ← Category.assoc,
      tensor_restrict L r X a (b+1) (n+1) h]
    erw [Linear.units_smul_comp, Category.assoc ((G L a).map (inlX φ (b+1) b rfl))]
    erw [tensor_restrict L r (Z φ) a b n (by omega), Category.assoc ((F.map (r.f a)).app (X.X (b+1))),
      inl_component φ L' a b n h]
    erw [Linear.comp_units_smul, ← Category.assoc ((G L a).map (inlX φ (b+1) b rfl)),
      action L r (inlX φ (b+1) b rfl) a, Category.assoc]
  · apply mapBifunctor.hom_ext
    intro a b h
    change a+b=n at h
    erw [inr_component_assoc φ L a b n h, ← Category.assoc (inrX _ _), rightRestrict φ L r n,
      Category.assoc (tensorHom r (𝟙 Y) |>.f n), ← Category.assoc, tensor_restrict L r Y a b n h]
    erw [Category.assoc ((F.obj (L.X a)).map (inrX φ b)), tensor_restrict L r (Z φ) a b n (by omega),
      Category.assoc ((F.map (r.f a)).app (Y.X b)), inr_component φ L' a b n h,
      ← Category.assoc ((F.obj (L.X a)).map (inrX φ b)), action L r (inrX φ b) a, Category.assoc]

private theorem tensorShift (P : C (k := k)) (d : ℤ) :
    tensorHom r (𝟙 (P⟦d⟧)) ≫ (mapBifunctorShift₂Iso L' P F d).hom =
      (mapBifunctorShift₂Iso L P F d).hom ≫ (tensorHom r (𝟙 P))⟦d⟧' := by
  have h := NatTrans.shift_app_comm ((F (k := k)).map₂CochainComplex.map r) d P
  rw [CategoryTheory.Functor.commShiftIso_map₂CochainComplex_hom_app,
    CategoryTheory.Functor.commShiftIso_map₂CochainComplex_hom_app] at h
  exact h.symm

/-- Curve restriction on the shifted cone agrees with horizontal
restriction on the tensor of the mapping fiber. -/
theorem cocone_restriction :
    tensorHom r (𝟙 (mappingCocone φ)) ≫ (coconeIso φ L').hom =
      (coconeIso φ L).hom ≫ (restrictCone φ L r)⟦(-1:ℤ)⟧' := by
  let e := coneIso φ L
  let e' := coneIso φ L'
  let S := CategoryTheory.shiftFunctor (C (k := k)) (-1:ℤ)
  have h : e.hom ≫ tensorHom r (𝟙 (Z φ)) = restrictCone φ L r ≫ e'.hom :=
    compare_restriction φ L r
  have he : tensorHom r (𝟙 (Z φ)) ≫ e'.inv = e.inv ≫ restrictCone φ L r := by
    rw [← cancel_epi e.hom,← Category.assoc,h,Category.assoc,e'.hom_inv_id,Category.comp_id,
      e.hom_inv_id_assoc]
  have hs : tensorHom r (𝟙 ((Z φ)⟦(-1:ℤ)⟧)) ≫
      (mapBifunctorShift₂Iso L' (Z φ) F (-1)).hom =
    (mapBifunctorShift₂Iso L (Z φ) F (-1)).hom ≫ S.map (tensorHom r (𝟙 (Z φ))) :=
    tensorShift L r (Z φ) (-1)
  change tensorHom r (𝟙 ((Z φ)⟦(-1:ℤ)⟧)) ≫ (mapBifunctorShift₂Iso L' (Z φ) F (-1)).hom ≫ S.map e'.inv =
    ((mapBifunctorShift₂Iso L (Z φ) F (-1)).hom ≫ S.map e.inv) ≫ S.map (restrictCone φ L r)
  erw [← Category.assoc,hs,Category.assoc,Category.assoc,← S.map_comp,he,S.map_comp]
  exact (Category.assoc _ _ _).symm

end Naturality

section TargetRestrictions

variable {X' Y' : C (k := k)} (ψ : X' ⟶ Y') (u : X ⟶ X') (v : Y ⟶ Y')
  (w : φ ≫ v = u ≫ ψ)

/-- The cone map of the target restriction square after tensoring the square with the curve row. -/
def targetConeMap : E φ L ⟶ E ψ L :=
  mappingCone.map (T φ L) (T ψ L) (T u L) (T v L) (by
    let B := (F (k := k)).map₂CochainComplex.obj L
    change B.map φ ≫ B.map v = B.map u ≫ B.map ψ
    rw [← B.map_comp, ← B.map_comp, w])

private theorem targetMap_inl (n : ℤ) :
    inlX φ (n+1) n rfl ≫ (mappingCone.map φ ψ u v w).f n =
      u.f (n+1) ≫ inlX ψ (n+1) n rfl := by
  change (mappingCone.inl φ).v (n+1) n (by omega) ≫ _ = _
  unfold mappingCone.map
  erw [mappingCone.inl_v_desc_f, HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v]
  rfl

private theorem targetMap_inr (n : ℤ) :
    inrX φ n ≫ (mappingCone.map φ ψ u v w).f n = v.f n ≫ inrX ψ n := by
  change (mappingCone.inr φ).f n ≫ _ = _
  unfold mappingCone.map
  erw [mappingCone.inr_f_desc_f]
  rfl

@[reassoc]
private theorem tensorTarget {P Q : C (k := k)} (f : P ⟶ Q) (a b n : ℤ) (h : a+b=n) :
    ιTensorObj L P a b n h ≫ (T f L).f n = (G L a).map (f.f b) ≫ ιTensorObj L Q a b n h := by
  erw [ι_mapBifunctorMap, HomologicalComplex.id_f, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp]

/-- The cone comparison commutes with a square between target overlap maps. -/
theorem compare_target_square :
    compare φ L ≫ T (mappingCone.map φ ψ u v w) L =
      targetConeMap φ L ψ u v w ≫ compare ψ L := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (compare φ L).f n ≫ (T (mappingCone.map φ ψ u v w) L).f n =
    (targetConeMap φ L ψ u v w).f n ≫ (compare ψ L).f n
  apply homotopyCofiber.ext_from_X (T φ L) (n+1) n rfl
  · apply mapBifunctor.hom_ext
    intro a b h
    change a+b=n+1 at h
    obtain ⟨b,rfl⟩ : ∃ p, b=p+1 := ⟨b-1,by omega⟩
    erw [inl_component_assoc φ L a b n h, Linear.units_smul_comp, Category.assoc,
      tensorTarget L (mappingCone.map φ ψ u v w) a b n (by omega)]
    erw [← Category.assoc (inlX (T φ L) _ _ _),
      targetMap_inl (T φ L) (T ψ L) (T u L) (T v L) _ n,
      Category.assoc ((T u L).f (n+1)),
      tensorTarget_assoc L u a (b+1) (n+1) h,
      inl_component ψ L a b n h, Linear.comp_units_smul,
      ← Functor.map_comp_assoc, targetMap_inl φ ψ u v w b, Functor.map_comp_assoc]
    rfl
  · apply mapBifunctor.hom_ext
    intro a b h
    change a+b=n at h
    erw [inr_component_assoc φ L a b n h, Category.assoc, tensorTarget L (mappingCone.map φ ψ u v w) a b n h]
    erw [← Category.assoc (inrX (T φ L) _), targetMap_inr (T φ L) (T ψ L) (T u L) (T v L) _ n,
      Category.assoc ((T v L).f n),
      tensorTarget_assoc L v a b n h, inr_component ψ L a b n h,
      ← Functor.map_comp_assoc, targetMap_inr φ ψ u v w b, Functor.map_comp_assoc]
    rfl

/-- The signed target Čech cocone interchange commutes with the genuine map induced
by a target restriction square, including the negative-one shift. -/
theorem cocone_target_square :
    T ((mappingCone.map φ ψ u v w)⟦(-1:ℤ)⟧') L ≫ (coconeIso ψ L).hom =
      (coconeIso φ L).hom ≫ (targetConeMap φ L ψ u v w)⟦(-1:ℤ)⟧' := by
  let e := coneIso φ L
  let e' := coneIso ψ L
  let S := CategoryTheory.shiftFunctor (C (k := k)) (-1:ℤ)
  let m := mappingCone.map φ ψ u v w
  let t := targetConeMap φ L ψ u v w
  have h : e.hom ≫ T m L = t ≫ e'.hom := compare_target_square φ L ψ u v w
  have he : T m L ≫ e'.inv = e.inv ≫ t := by
    rw [← cancel_epi e.hom,← Category.assoc,h,Category.assoc,e'.hom_inv_id,Category.comp_id,
      e.hom_inv_id_assoc]
  have hs : T (S.map m) L ≫ (mapBifunctorShift₂Iso L (Z ψ) F (-1)).hom =
      (mapBifunctorShift₂Iso L (Z φ) F (-1)).hom ≫ S.map (T m L) :=
    mapBifunctorShift₂Iso_hom_naturality₂ L m F (-1)
  change T (S.map m) L ≫ (mapBifunctorShift₂Iso L (Z ψ) F (-1)).hom ≫ S.map e'.inv =
    ((mapBifunctorShift₂Iso L (Z φ) F (-1)).hom ≫ S.map e.inv) ≫ S.map t
  erw [← Category.assoc,hs,Category.assoc,Category.assoc,← S.map_comp,he,S.map_comp]
  exact (Category.assoc _ _ _).symm

end TargetRestrictions

section TargetCover
variable {A B Z₀ : C (k := k)} (u : A ⟶ Z₀) (v : B ⟶ Z₀)
private abbrev tensorLeft (L : C (k := k)) := (F (k := k)).map₂CochainComplex.obj L

private instance (L : C (k := k)) : (tensorLeft L).Additive where
  map_add {X Y} f g := by
    apply Hom.ext
    funext n
    apply mapBifunctor.hom_ext
    intro a b h
    change ιTensorObj L X a b n h ≫ (tensorHom (𝟙 L) (f+g)).f n = _
    erw [ι_mapBifunctorMap]
    change _ = ιTensorObj L X a b n h ≫ ((tensorHom (𝟙 L) f).f n + (tensorHom (𝟙 L) g).f n)
    erw [Preadditive.comp_add, ι_mapBifunctorMap, ι_mapBifunctorMap]
    erw [HomologicalComplex.add_f_apply, Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add]

private instance (L : C (k := k)) : PreservesBinaryBiproducts (tensorLeft L) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

private def reindexCocone {D D' H : C (k := k)} (f : D ⟶ H) (g : D' ⟶ H)
    (e : D ≅ D') (h : e.hom ≫ g = f) : mappingCocone f ≅ mappingCocone g := by
  have h₁ : f ≫ 𝟙 H = e.hom ≫ g := by simp [h]
  have h₂ : g ≫ 𝟙 H = e.inv ≫ f := by rw [← h]; simp
  apply (CategoryTheory.shiftFunctor _ (-1:ℤ)).mapIso
  exact
    { hom := mappingCone.map f g e.hom (𝟙 _) h₁
      inv := mappingCone.map g f e.inv (𝟙 _) h₂
      hom_inv_id := by rw [← mappingCone.map_comp]; simp [mappingCone.map_id]
      inv_hom_id := by rw [← mappingCone.map_comp]; simp [mappingCone.map_id] }

/-- Tensoring on the left preserves the signed difference of the two
restrictions, after the canonical binary-biproduct comparison. -/
private theorem tensor_difference (L : C (k := k)) :
    ((tensorLeft L).mapBiprod A B).hom ≫
      biprod.desc (tensorHom (𝟙 L) u) (-tensorHom (𝟙 L) v) =
      tensorHom (𝟙 L) (biprod.desc u (-v)) := by
  let F := tensorLeft L
  change (F.mapBiprod A B).hom ≫ biprod.desc (F.map u) (-F.map v) = F.map _
  rw [← F.map_neg,biprod.mapBiprod_hom_desc]

/-- On two target opens, and at each step when an open is appended, the
curve row may be tensored either before or after the alternating restriction.
Both input maps and the sign of the overlap differential are retained. -/
def targetPairIso (L : C (k := k)) :
    tensorObj L (mappingCocone (biprod.desc u (-v))) ≅ mappingCocone
      (biprod.desc (tensorHom (𝟙 L) u) (-tensorHom (𝟙 L) v)) :=
  coconeIso (biprod.desc u (-v)) L ≪≫ reindexCocone _ _
    ((tensorLeft L).mapBiprod _ _) (tensor_difference u v L)

end TargetCover


section TargetPairRestrictions

variable {A B H A' B' H' : C (k := k)}
  (u : A ⟶ H) (v : B ⟶ H) (u' : A' ⟶ H') (v' : B' ⟶ H')
  (s : A ⟶ A') (t : B ⟶ B') (r : H ⟶ H')
  (hu : u ≫ r = s ≫ u') (hv : v ≫ r = t ≫ v')

include hu hv in
private theorem difference_square :
    biprod.desc u (-v) ≫ r = biprod.map s t ≫ biprod.desc u' (-v') := by
  apply biprod.hom_ext'
  · simp [hu]
  · simp [hv]

/-- Map of the signed overlap cocones when all three target faces are restricted. -/
def pairRestriction (hu : u ≫ r = s ≫ u') (hv : v ≫ r = t ≫ v') :
    mappingCocone (biprod.desc u (-v)) ⟶ mappingCocone (biprod.desc u' (-v')) :=
  (mappingCone.map _ _ (biprod.map s t) r (difference_square u v u' v' s t r hu hv))⟦(-1:ℤ)⟧'

private theorem tensor_square {A B H D : C (k := k)} (u : A ⟶ B) (r : B ⟶ D)
    (s : A ⟶ H) (u' : H ⟶ D) (hu : u ≫ r = s ≫ u') (L : C (k := k)) :
    T u L ≫ T r L = T s L ≫ T u' L := by
  let B := tensorLeft L
  change B.map u ≫ B.map r = B.map s ≫ B.map u'
  rw [← B.map_comp, ← B.map_comp, hu]

private theorem biprod_natural (L : C (k := k)) :
    T (biprod.map s t) L ≫ ((tensorLeft L).mapBiprod A' B').hom =
      ((tensorLeft L).mapBiprod A B).hom ≫ biprod.map (T s L) (T t L) := by
  let J := tensorLeft L
  change J.map (biprod.map s t) ≫ (J.mapBiprod A' B').hom =
    (J.mapBiprod A B).hom ≫ biprod.map (J.map s) (J.map t)
  apply biprod.hom_ext
  · simp only [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, biprod.map_fst,
      biprod.lift_fst_assoc, ← J.map_comp]
  · simp only [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, biprod.map_snd,
      biprod.lift_snd_assoc, ← J.map_comp]

private theorem coneMap_congr {X Y X' Y' : C (k := k)} (p : X ⟶ Y) (q : X' ⟶ Y')
    {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} (h : p ≫ b = a ≫ q) (h' : p ≫ b' = a' ≫ q)
    (ha : a = a') (hb : b = b') : mappingCone.map p q a b h = mappingCone.map p q a' b' h' := by
  subst a'
  subst b'
  rfl

/-- The interchange for adjoining a target open commutes with all three
restriction maps, including the negative sign on the second overlap map. -/
theorem targetPairIso_target_natural (L : C (k := k)) :
    T (pairRestriction u v u' v' s t r hu hv) L ≫ (targetPairIso u' v' L).hom =
      (targetPairIso u v L).hom ≫
        pairRestriction (T u L) (T v L) (T u' L) (T v' L) (T s L) (T t L) (T r L)
          (tensor_square u r s u' hu L) (tensor_square v r t v' hv L) := by
  let d := biprod.desc u (-v)
  let e := biprod.desc u' (-v')
  let d' := biprod.desc (T u L) (-T v L)
  let e' := biprod.desc (T u' L) (-T v' L)
  let b := biprod.map s t
  let b' := biprod.map (T s L) (T t L)
  have h := difference_square u v u' v' s t r hu hv
  have h' := difference_square (T u L) (T v L) (T u' L) (T v' L) (T s L) (T t L) (T r L)
    (tensor_square u r s u' hu L) (tensor_square v r t v' hv L)
  let R := CategoryTheory.shiftFunctor (C (k := k)) (-1:ℤ)
  let m := mappingCone.map d e b r h
  let j := ((tensorLeft L).mapBiprod A B).hom
  let j' := ((tensorLeft L).mapBiprod A' B').hom
  have hc : T (R.map m) L ≫ (coconeIso e L).hom =
      (coconeIso d L).hom ≫ R.map (targetConeMap d L e b r h) :=
    cocone_target_square d L e b r h
  have jd : T d L ≫ 𝟙 _ = j ≫ d' := (Category.comp_id _).trans (tensor_difference u v L).symm
  have je : T e L ≫ 𝟙 _ = j' ≫ e' := (Category.comp_id _).trans (tensor_difference u' v' L).symm
  let i := mappingCone.map (T d L) d' j (𝟙 _) jd
  let i' := mappingCone.map (T e L) e' j' (𝟙 _) je
  let o := mappingCone.map d' e' b' (T r L) h'
  have he : targetConeMap d L e b r h ≫ i' = i ≫ o := by
    dsimp only [i, i', o, targetConeMap]
    erw [← mappingCone.map_comp, ← mappingCone.map_comp]
    exact coneMap_congr _ _ _ _ (biprod_natural s t L) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hr : R.map (targetConeMap d L e b r h) ≫ R.map i' = R.map i ≫ R.map o := by
    rw [← R.map_comp (targetConeMap d L e b r h) i', he, R.map_comp]
  exact ((CommSq.mk hc).vert_comp (CommSq.mk hr)).w

end TargetPairRestrictions


section TargetPairNaturality

variable {A B Z₀ : C (k := k)} (u : A ⟶ Z₀) (v : B ⟶ Z₀) {L' : C (k := k)} (r : L ⟶ L')

private abbrev difference (L : C (k := k)) :=
  biprod.desc (tensorHom (𝟙 L) u) (-tensorHom (𝟙 L) v)

private abbrev vertexMap :=
  biprod.map (tensorHom r (𝟙 A)) (tensorHom r (𝟙 B))

private theorem overlap_natural :
    difference u v L ≫ tensorHom r (𝟙 Z₀) = vertexMap (A := A) (B := B) L r ≫ difference u v L' := by
  apply biprod.hom_ext'
  · simp only [difference, vertexMap, biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc]
    exact square u L r
  · simp only [difference, vertexMap, biprod.inr_desc_assoc, biprod.inr_map_assoc,
      biprod.inr_desc, Preadditive.comp_neg, Preadditive.neg_comp]
    exact congrArg Neg.neg (square v L r)

private theorem vertices_natural :
    tensorHom r (𝟙 (A ⊞ B)) ≫ ((tensorLeft L').mapBiprod A B).hom =
      ((tensorLeft L).mapBiprod A B).hom ≫ vertexMap (A := A) (B := B) L r := by
  apply biprod.hom_ext
  · erw [Category.assoc, Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst,
      biprod.map_fst, Functor.mapBiprod_hom, biprod.lift_fst_assoc]
    exact (((F (k := k)).map₂CochainComplex.map r).naturality biprod.fst).symm
  · erw [Category.assoc, Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd,
      biprod.map_snd, Functor.mapBiprod_hom, biprod.lift_snd_assoc]
    exact (((F (k := k)).map₂CochainComplex.map r).naturality biprod.snd).symm

/-- Apply a map of curve complexes to both target vertices and to their overlap. -/
def targetPairMap : mappingCocone (difference u v L) ⟶ mappingCocone (difference u v L') :=
  (mappingCone.map _ _ (vertexMap L r) (tensorHom r (𝟙 Z₀)) (overlap_natural L u v r))⟦(-1:ℤ)⟧'

private theorem reindex_hom {D D' H : C (k := k)} (f : D ⟶ H) (g : D' ⟶ H)
    (e : D ≅ D') (h : e.hom ≫ g = f) :
    (reindexCocone f g e h).hom = (mappingCone.map f g e.hom (𝟙 H) (by simpa using h.symm))⟦(-1:ℤ)⟧' :=
  rfl

private theorem map_eq_of_components {U V U' V' : C (k := k)} (p : U ⟶ V) (q : U' ⟶ V')
    {a a' : U ⟶ U'} {z z' : V ⟶ V'} (h : p ≫ z = a ≫ q) (h' : p ≫ z' = a' ≫ q)
    (ha : a = a') (hz : z = z') : mappingCone.map p q a z h = mappingCone.map p q a' z' h' := by
  subst a'
  subst z'
  rfl

private theorem reindexCocone_natural {A A' B B' Z Z' : C (k := k)}
    (f : A ⟶ Z) (f' : A' ⟶ Z') (g : B ⟶ Z) (g' : B' ⟶ Z')
    (e : A ≅ B) (e' : A' ≅ B') (he : e.hom ≫ g = f) (he' : e'.hom ≫ g' = f')
    (a : A ⟶ A') (b : B ⟶ B') (z : Z ⟶ Z')
    (fa : f ≫ z = a ≫ f') (gb : g ≫ z = b ≫ g') (h : a ≫ e'.hom = e.hom ≫ b) :
    (mappingCone.map f f' a z fa)⟦(-1:ℤ)⟧' ≫ (reindexCocone f' g' e' he').hom =
      (reindexCocone f g e he).hom ≫ (mappingCone.map g g' b z gb)⟦(-1:ℤ)⟧' := by
  rw [reindex_hom, reindex_hom]
  erw [← (CategoryTheory.shiftFunctor (C (k := k)) (-1:ℤ)).map_comp,
    ← (CategoryTheory.shiftFunctor (C (k := k)) (-1:ℤ)).map_comp,
    ← mappingCone.map_comp, ← mappingCone.map_comp]
  apply congrArg (CategoryTheory.shiftFunctor (C (k := k)) (-1:ℤ)).map
  exact map_eq_of_components _ _ _ _ h ((Category.comp_id _).trans (Category.id_comp _).symm)

private theorem reindex_natural :
    (restrictCone (biprod.desc u (-v)) L r)⟦(-1:ℤ)⟧' ≫
      (reindexCocone _ _ ((tensorLeft L').mapBiprod A B) (tensor_difference u v L')).hom =
    (reindexCocone _ _ ((tensorLeft L).mapBiprod A B) (tensor_difference u v L)).hom ≫ targetPairMap L u v r := by
  let f := biprod.desc u (-v)
  exact reindexCocone_natural (T f L) (T f L') (difference u v L) (difference u v L')
    ((tensorLeft L).mapBiprod A B) ((tensorLeft L').mapBiprod A B)
    (tensor_difference u v L) (tensor_difference u v L')
    (tensorHom r (𝟙 (A ⊞ B))) (vertexMap L r) (tensorHom r (𝟙 Z₀))
    (square (biprod.desc u (-v)) L r) (overlap_natural L u v r) (vertices_natural L r)

/-- The signed target-cover step commutes with every curve chain map, in
particular the functional that cups a closed curve class and takes its trace. -/
theorem targetPairIso_natural :
    tensorHom r (𝟙 (mappingCocone (biprod.desc u (-v)))) ≫ (targetPairIso u v L').hom =
      (targetPairIso u v L).hom ≫ targetPairMap L u v r := by
  change _ ≫ (coconeIso _ L').hom ≫ _ = ((coconeIso _ L).hom ≫ _) ≫ _
  exact ((CommSq.mk (cocone_restriction (biprod.desc u (-v)) L r)).vert_comp
    ⟨reindex_natural L u v r⟩).w

end TargetPairNaturality

section TargetAugmentation
open CochainComplex.HomComplex

private theorem cocone_inl (a b n : ℤ) (h : a+b=n) :
    (G L a).map ((mappingCocone.inl φ).v b b (add_zero b)) ≫
      ιTensorObj L (mappingCocone φ) a b n h ≫ (coconeIso φ L).hom.f n =
    ιTensorObj L X a b n h ≫ (mappingCocone.inl (T φ L)).v n n (add_zero n) := by
  let U := mapBifunctorShift₂Iso L (Z φ) F (-1)
  let J := (CategoryTheory.shiftFunctor _ (-1:ℤ)).mapIso (coneIso φ L)
  change _ ≫ _ ≫ U.hom.f n ≫ J.inv.f n = _
  apply (cancel_mono (J.hom.f n)).mp
  have jj : J.inv.f n ≫ J.hom.f n = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, J.inv_hom_id, HomologicalComplex.id_f]
  erw [Category.assoc,Category.assoc,Category.assoc,jj,Category.comp_id]
  erw [Category.assoc]
  dsimp only [U]
  erw [ι_mapBifunctorShift₂Iso_hom_f L (Z φ) F (-1) a b n h (b + -1) (n + -1) rfl rfl]
  erw [shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,CategoryTheory.Functor.map_id,
    Category.id_comp,shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,Iso.refl_inv,
    Category.comp_id,mul_neg_one,Int.negOnePow_neg,Linear.comp_units_smul]
  have e (d : ℤ) {A B : C (k := k)} (f : A ⟶ B) :
      (mappingCocone.inl f).v d d (add_zero d) =
        inlX f d (d + -1) (by change d + -1 + 1 = d; omega) := by
    unfold mappingCocone.inl
    erw [Cochain.rightShift_v (n := -1) _ (-1) 0 (zero_add _)
      d d (add_zero _) (d + -1) rfl, shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,
      Iso.refl_inv,Category.comp_id]
    rfl
  erw [e, e, Category.assoc]
  change _ = ιTensorObj L X a b n h ≫ inlX (T φ L) n (n + -1) _ ≫ (compare φ L).f (n + -1)
  have c {b' n' : ℤ} (hb : b'+1=b) (hn : n'+1=n) :
      ιTensorObj L X a b n h ≫ inlX (T φ L) n n' hn ≫ (compare φ L).f n' =
        a.negOnePow • ((G L a).map (inlX φ b b' hb) ≫
          ιTensorObj L (Z φ) a b' n' (by omega)) := by
    subst b n
    exact inl_component φ L _ _ _ _
  exact (c (by omega) (by omega)).symm


/-- Compatible sections in degree zero enter a target overlap with zero primitive. -/
def positiveLift {P X Y : C (k := k)} (u : P ⟶ X) (f : X ⟶ Y) (h : u ≫ f = 0) :
    P ⟶ mappingCocone f :=
  mappingCocone.lift f u 0 (by simp only [δ_zero,h,Cochain.ofHom_zero,add_zero])

private theorem positive_component {P X Y : C (k := k)}
    (u : P ⟶ X) (f : X ⟶ Y) (h : u ≫ f = 0) (n : ℤ) :
    (positiveLift u f h).f n = u.f n ≫ (mappingCocone.inl f).v n n (add_zero n) := by
  let g := positiveLift u f h
  calc
    g.f n = g.f n ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = _ := by
      rw [← mappingCocone.id_X f n (n + -1) rfl,Preadditive.comp_add,
        ← Category.assoc,← Category.assoc]
      simp only [g,positiveLift,mappingCocone.lift_f_fst_f,mappingCocone.lift_f_snd_v,
        Cochain.zero_v,zero_comp,add_zero]

private theorem tensor_zero {P : C (k := k)} (u : P ⟶ X) (h : u ≫ φ = 0) :
    T u L ≫ T φ L = 0 := by
  let B := tensorLeft L
  change B.map u ≫ B.map φ = 0
  rw [← B.map_comp,h,B.map_zero]

/-- The positive vertex lift and its zero overlap primitive carry through
the target mapping-cocone comparison. This identifies the augmentation,
which is reused in the next target-cover overlap. -/
theorem cocone_positive_lift {P : C (k := k)} (u : P ⟶ X) (h : u ≫ φ = 0) :
    T (positiveLift u φ h) L ≫ (coconeIso φ L).hom =
      positiveLift (T u L) (T φ L) (tensor_zero φ L u h) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply mapBifunctor.hom_ext
  intro a b h'
  change ιTensorObj L P a b n h' ≫
    (T (positiveLift u φ h) L).f n ≫ (coconeIso φ L).hom.f n = _
  erw [← Category.assoc, ι_mapBifunctorMap, HomologicalComplex.id_f, CategoryTheory.Functor.map_id,
    NatTrans.id_app,Category.id_comp,positive_component,CategoryTheory.Functor.map_comp,
    Category.assoc,Category.assoc,cocone_inl φ L a b n h']
  erw [positive_component,ι_mapBifunctorMap_assoc,HomologicalComplex.id_f,
    CategoryTheory.Functor.map_id,NatTrans.id_app,Category.id_comp]

end TargetAugmentation


section TargetPairAugmentation
open CochainComplex.HomComplex

private theorem positive_reindex {A B H V : C (k := k)} (u : V ⟶ A)
    (f : A ⟶ H) (g : B ⟶ H) (e : A ≅ B) (he : e.hom ≫ g = f) (hu : u ≫ f = 0) :
    positiveLift u f hu ≫ (reindexCocone f g e he).hom =
      positiveLift (u ≫ e.hom) g (by rw [Category.assoc,he,hu]) := by
  let h : f ≫ 𝟙 H = e.hom ≫ g := (Category.comp_id _).trans he.symm
  have i (n : ℤ) : (mappingCocone.inl f).v n n (add_zero n) ≫
      ((mappingCone.map f g e.hom (𝟙 H) h)⟦(-1:ℤ)⟧').f n =
      e.hom.f n ≫ (mappingCocone.inl g).v n n (add_zero n) := by
    have c (d : ℤ) {Q R : C (k := k)} (t : Q ⟶ R) :
        (mappingCocone.inl t).v d d (add_zero d) =
          (mappingCone.inl t).v d (d + -1) rfl := by
      unfold mappingCocone.inl
      erw [Cochain.rightShift_v (n := -1) _ (-1) 0 (zero_add _)
        d d (add_zero _) (d + -1) rfl, shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,
        Iso.refl_inv,Category.comp_id]
    erw [c n f, c n g, shiftFunctor_map_f']
    unfold mappingCone.map
    erw [mappingCone.inl_v_desc_f,Cochain.zero_cochain_comp_v,Cochain.ofHom_v]
    rfl
  apply HomologicalComplex.hom_ext
  intro n
  change (positiveLift u f hu).f n ≫ ((mappingCone.map f g e.hom (𝟙 H) h)⟦(-1:ℤ)⟧').f n = _
  erw [positive_component,Category.assoc,i,positive_component,HomologicalComplex.comp_f,Category.assoc]
  rfl

private theorem compatibility {A B W D : C (k := k)} (x : D ⟶ A) (y : D ⟶ B)
    (u : A ⟶ W) (v : B ⟶ W) (h : x ≫ u = y ≫ v) :
    biprod.lift x y ≫ biprod.desc u (-v) = 0 := by
  rw [biprod.lift_desc,Preadditive.comp_neg,h,add_neg_cancel]

/-- Two compatible vertex restrictions, with zero primitive on the overlap. -/
def pairAugmentation {A B W D : C (k := k)} (x : D ⟶ A) (y : D ⟶ B)
    (u : A ⟶ W) (v : B ⟶ W) (h : x ≫ u = y ≫ v) :
    D ⟶ mappingCocone (biprod.desc u (-v)) :=
  positiveLift (biprod.lift x y) (biprod.desc u (-v)) (compatibility x y u v h)

/-- Both compatible vertices of the original positive Čech augmentation
and its zero overlap primitive commute with the signed target-cover step. -/
theorem targetPairIso_augmentation {A B W D : C (k := k)}
    (x : D ⟶ A) (y : D ⟶ B) (u : A ⟶ W) (v : B ⟶ W) (h : x ≫ u = y ≫ v) :
    T (pairAugmentation x y u v h) L ≫ (targetPairIso u v L).hom =
      pairAugmentation (T x L) (T y L) (T u L) (T v L) (by
        let J := tensorLeft L
        change J.map x ≫ J.map u = J.map y ≫ J.map v
        rw [← J.map_comp, h, J.map_comp]) := by
  let J := tensorLeft L
  let a := biprod.lift x y
  let b := biprod.desc u (-v)
  let d := biprod.desc (T u L) (-T v L)
  let e := J.mapBiprod A B
  let ha := compatibility x y u v h
  have hw : T a L ≫ e.hom = biprod.lift (T x L) (T y L) := by
    change J.map (biprod.lift x y) ≫ (J.mapBiprod A B).hom =
      biprod.lift (J.map x) (J.map y)
    apply biprod.hom_ext
    · simp only [Category.assoc,Functor.mapBiprod_hom,biprod.lift_fst,← J.map_comp]
    · simp only [Category.assoc,Functor.mapBiprod_hom,biprod.lift_snd,← J.map_comp]
  change T (positiveLift a b ha) L ≫ (coconeIso b L).hom ≫
    (reindexCocone (T b L) d e (tensor_difference u v L)).hom = _
  erw [← Category.assoc,cocone_positive_lift,positive_reindex]
  unfold pairAugmentation
  congr 1

end TargetPairAugmentation

end CycleQ2RightTensorMappingCone

#print axioms CycleQ2RightTensorMappingCone.coconeIso
#print axioms CycleQ2RightTensorMappingCone.targetPairIso
#print axioms CycleQ2RightTensorMappingCone.cocone_target_square
#print axioms CycleQ2RightTensorMappingCone.cocone_restriction
#print axioms CycleQ2RightTensorMappingCone.targetPairIso_target_natural
#print axioms CycleQ2RightTensorMappingCone.targetPairIso_natural
#print axioms CycleQ2RightTensorMappingCone.cocone_positive_lift
#print axioms CycleQ2RightTensorMappingCone.targetPairIso_augmentation
