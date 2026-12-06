import Proposal.GeometricMonicGenericSupport
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.Limits.FormalCoproducts.ExtraDegeneracy
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Abelian

/-!
# Cohomology of injective sheaves on tuples of opens

An injective sheaf has exact positive Čech rows and glues in degree zero, including on families covering a proper open.

Prepared for fqlx with OpenAI ChatGPT assistance.
-/

section
noncomputable section
namespace CycleQ2InjectiveTupleRows
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Limits.FormalCoproduct AlgebraicTopology
open scoped Simplicial
universe v u
variable {X : TopCat.{0}} {C : Type u} [Category.{v} C] [Abelian C]
  [HasCoproducts.{0} C] (F : Opens X ⥤ C) (J : C)
  (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v})
  (e : ∀ V, (F.obj V ⟶ J) ≃+ P.obj (op V))
  (en : ∀ {A B : Opens X} (h : A ≤ B) (b : F.obj B ⟶ J),
    e A (F.map (homOfLE h) ≫ b) = P.map (homOfLE h).op (e B b))

variable (U : FormalCoproduct.{0} (Opens X))
abbrev opened {q : ℕ} (a : Fin (q+1) → U.I) : Opens X := ⨅ j, U.obj (a j)
abbrev Family (q : ℕ) := ∀ a : Fin (q+1) → U.I, P.obj (op (opened U a))
theorem faceLE {q : ℕ} (a : Fin (q+2) → U.I) (j : Fin (q+2)) :
    opened U a ≤ opened U (a ∘ j.succAbove) :=
  le_iInf fun i => iInf_le _ (j.succAbove i)
def delta (q : ℕ) (c : Family P U q) : Family P U (q+1) :=
  fun a => ∑ j : Fin (q+2), (-1 : ℤ)^j.val • P.map (homOfLE (faceLE U a j)).op (c (a ∘ j.succAbove))

abbrev diagram : SimplicialObject C := U.cech ⋙ (eval (Opens X) C).obj F
abbrev chains := AlternatingFaceMapComplex.obj (diagram F U)

private abbrev prodOp {q : ℕ} (a : Fin (q+1) → U.I) : Opens X := ∏ᶜ (U.obj ∘ a)
private def toProd {q : ℕ} (a : Fin (q+1) → U.I) : opened U a ⟶ prodOp U a :=
  Pi.lift fun i => homOfLE (iInf_le _ i)
private def fromProd {q : ℕ} (a : Fin (q+1) → U.I) : prodOp U a ⟶ opened U a :=
  homOfLE (le_iInf fun i => (Pi.π (U.obj ∘ a) i).le)
private abbrev incl {q : ℕ} (a : Fin (q+1) → U.I) :
    F.obj (prodOp U a) ⟶ (chains F U).X q := Sigma.ι (fun i : Fin (q+1) → U.I => F.obj (prodOp U i)) a

def values (q : ℕ) (b : (chains F U).X q ⟶ J) : Family P U q :=
  fun a => e _ (F.map (toProd U a) ≫ incl F U a ≫ b)

def assemble (q : ℕ) (c : Family P U q) : (chains F U).X q ⟶ J :=
  Sigma.desc fun a => F.map (fromProd U a) ≫ (e _).symm (c a)

theorem values_assemble (q : ℕ) (c : Family P U q) :
    values F J P e U q (assemble F J P e U q c) = c := by
  funext a
  change e _ (F.map (toProd U a) ≫ Sigma.ι (fun i => F.obj (prodOp U i)) a ≫ Sigma.desc _) = _
  erw [Sigma.ι_comp_desc, ← Category.assoc, ← Functor.map_comp]
  rw [Subsingleton.elim (toProd U a ≫ fromProd U a) (𝟙 _), F.map_id, Category.id_comp]
  exact (e _).apply_symm_apply _

theorem assemble_values (q : ℕ) (b : (chains F U).X q ⟶ J) :
    assemble F J P e U q (values F J P e U q b) = b := by
  apply Sigma.hom_ext
  intro a
  change Fin (q+1) → U.I at a
  erw [assemble, Sigma.ι_comp_desc]
  change F.map _ ≫ (e _).symm (e _ _) = _
  erw [AddEquiv.symm_apply_apply, ← Category.assoc, ← Functor.map_comp]
  change (F.map (fromProd U a ≫ toProd U a) ≫ incl F U a ≫ b) = incl F U a ≫ b
  rw [Subsingleton.elim (fromProd U a ≫ toProd U a) (𝟙 _), F.map_id, Category.id_comp]

theorem values_zero (q : ℕ) : values F J P e U q 0 = 0 := by
  funext a
  simp [values]

include en in
theorem values_face (q : ℕ) (b : (chains F U).X q ⟶ J) (j : Fin (q+2)) (a : Fin (q+2) → U.I) :
    values F J P e U (q+1) ((diagram F U).δ j ≫ b) a =
      P.map (homOfLE (faceLE U a j)).op (values F J P e U q b (a ∘ j.succAbove)) := by
  change e _ (F.map (toProd U a) ≫ Sigma.ι (fun i => F.obj (prodOp U i)) a ≫ Sigma.desc _ ≫ b) = _
  erw [Sigma.ι_comp_desc_assoc, Category.assoc]
  let φ : prodOp U a ⟶ prodOp U (a ∘ j.succAbove) := (U.cech.map (SimplexCategory.δ j).op).φ a
  change e _ (F.map (toProd U a) ≫ F.map φ ≫ incl F U (a ∘ j.succAbove) ≫ b) = _
  rw [← Category.assoc (F.map _) (F.map _), ← Functor.map_comp]
  unfold values
  rw [← en (faceLE U a j)]
  change e _ (F.map _ ≫ incl F U (a ∘ j.succAbove) ≫ b) =
    e _ (F.map _ ≫ F.map _ ≫ incl F U (a ∘ j.succAbove) ≫ b)
  rw [← Category.assoc (F.map _) (F.map _), ← Functor.map_comp]
  exact congrArg (fun t => e _ (F.map t ≫ incl F U (a ∘ j.succAbove) ≫ b)) (Subsingleton.elim _ _)

include en in
theorem values_d (q : ℕ) (b : (chains F U).X q ⟶ J) :
    values F J P e U (q+1) ((chains F U).d (q+1) q ≫ b) = delta P U q (values F J P e U q b) := by
  funext a
  let A := diagram F U
  change e _ (F.map _ ≫ incl F U a ≫ (AlternatingFaceMapComplex.obj A).d (q+1) q ≫ b) = _
  rw [AlternatingFaceMapComplex.obj_d_eq]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp,
    Preadditive.comp_sum, Preadditive.comp_zsmul, map_sum, map_zsmul]
  exact Finset.sum_congr rfl (fun j _ => congrArg _ (values_face F J P e en U q b j a))

include en in
theorem positive_exact [Injective J]
    (h : ∀ q : ℕ, (chains F U).ExactAt (q+1))
    (q : ℕ) (c : Family P U (q+1)) (hc : delta P U (q+1) c = 0) :
    ∃ b : Family P U q, delta P U q b = c := by
  let A := chains F U
  let t := assemble F J P e U (q+1) c
  have hz : A.d (q+2) (q+1) ≫ t = 0 := by
    have he := values_d F J P e en U (q+1) t
    rw [show values F J P e U (q+1) t = c from values_assemble _ _ _ _ _ _ _, hc,
      ← values_zero F J P e U (q+2)] at he
    exact (assemble_values F J P e U _ _).symm.trans
      ((congrArg (assemble F J P e U _) he).trans (assemble_values F J P e U _ _))
  let S := A.sc' (q+2) (q+1) q
  have hs : S.Exact := (A.exactAt_iff' _ _ _ (by simp) (by simp)).mp (h q)
  let b := hs.descToInjective t hz
  refine ⟨values F J P e U q b, ?_⟩
  rw [← values_d F J P e en U q b]
  have hb : A.d (q+1) q ≫ b = t := hs.comp_descToInjective t hz
  rw [hb, values_assemble]

end CycleQ2InjectiveTupleRows

noncomputable section
namespace CycleQ2InjectiveTupleRows
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe v
variable {X : TopCat.{0}} (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v})
  (U : FormalCoproduct.{0} (Opens X))

/-- Augmentation for an arbitrary open containing the cover. -/
def augmentAt (W : Opens X) (h : ∀ i, U.obj i ≤ W) (x : P.obj (op W)) : Family P U 0 :=
  fun a => P.map (homOfLE ((iInf_le (fun j : Fin 1 => U.obj (a j)) 0).trans (h (a 0)))).op x

/-- Restrict a global section to each degree-zero ordered intersection. -/
def augment (x : P.obj (op ⊤)) : Family P U 0 :=
  fun a => P.map (homOfLE (show opened U a ≤ ⊤ from le_top)).op x

private theorem delta_zero_apply (c : Family P U 0) (a : Fin 2 → U.I) :
    delta P U 0 c a = P.map (homOfLE (faceLE U a (0 : Fin 2))).op (c (a ∘ (0 : Fin 2).succAbove)) -
      P.map (homOfLE (faceLE U a (1 : Fin 2))).op (c (a ∘ (1 : Fin 2).succAbove)) := by
  change (∑ j : Fin 2, (-1 : ℤ)^j.val • P.map (homOfLE (faceLE U a j)).op (c (a ∘ j.succAbove))) = _
  rw [Fin.sum_univ_two]
  simp [sub_eq_add_neg]

theorem delta_augment (x : P.obj (op ⊤)) : delta P U 0 (augment P U x) = 0 := by
  funext a
  change delta P U 0 (augment P U x) a = 0
  rw [delta_zero_apply, sub_eq_zero]
  simp only [augment, ← ConcreteCategory.comp_apply, ← P.map_comp]
  rfl

private theorem singleton_cover (W : Opens X) (hU : W ≤ ⨆ i, U.obj i) :
    W ≤ ⨆ a : Fin 1 → U.I, opened U a :=
  hU.trans (iSup_le fun i =>
    (le_iInf fun _ => le_rfl).trans (le_iSup (fun a : Fin 1 → U.I => opened U a) (fun _ => i)))

/-- The zero differential equation on an ordered pair is equality on every common subopen. -/
private theorem match_on (c : Family P U 0) (hc : delta P U 0 c = 0)
    (a : Fin 2 → U.I) (W : Opens X) (hW : W ≤ opened U a) :
    P.map (homOfLE (hW.trans (faceLE U a (1 : Fin 2)))).op (c (a ∘ (1 : Fin 2).succAbove)) =
    P.map (homOfLE (hW.trans (faceLE U a (0 : Fin 2)))).op (c (a ∘ (0 : Fin 2).succAbove)) := by
  have heq := congrFun hc a
  change delta P U 0 c a = 0 at heq
  rw [delta_zero_apply, sub_eq_zero] at heq
  have h := congrArg (fun t => P.map (homOfLE hW).op t) heq.symm
  simp only [← ConcreteCategory.comp_apply, ← P.map_comp] at h
  exact h

private theorem two_compatible (c : Family P U 0) (hc : delta P U 0 c = 0) :
    TopCat.Presheaf.IsCompatible P (fun a : Fin 1 → U.I => opened U a) c := by
  intro a b
  let z : Fin 2 → U.I := ![a 0,b 0]
  have ha : z ∘ (1 : Fin 2).succAbove = a := by
    funext k
    fin_cases k
    rfl
  have hb : z ∘ (0 : Fin 2).succAbove = b := by
    funext k
    fin_cases k
    rfl
  let W := opened U a ⊓ opened U b
  have hW : W ≤ opened U z := by
    apply le_iInf
    intro i
    fin_cases i
    · exact inf_le_left.trans (iInf_le _ (0 : Fin 1))
    · exact inf_le_right.trans (iInf_le _ (0 : Fin 1))
  have eqn := match_on P U c hc z W hW
  have transport {u v : Fin 1 → U.I} (e : u = v) (hu : W ≤ opened U u) (hv : W ≤ opened U v) :
      P.map (homOfLE hu).op (c u) = P.map (homOfLE hv).op (c v) := by
    subst v
    rfl
  exact (transport ha.symm inf_le_left _).trans (eqn.trans (transport hb _ inf_le_right))

variable (S : TopCat.Sheaf AddCommGrpCat.{0} X)

theorem augmentAt_injective (W : Opens X) (h : ∀ i, U.obj i ≤ W) (hU : W ≤ ⨆ i, U.obj i) :
    Function.Injective (augmentAt S.obj U W h) := by
  intro x y he
  apply S.eq_of_locally_eq' (fun a : Fin 1 → U.I => opened U a) W
    (fun a => homOfLE ((iInf_le _ 0).trans (h (a 0)))) (singleton_cover U W hU)
  exact congrFun he

theorem augmentAt_exact (W : Opens X) (h : ∀ i, U.obj i ≤ W) (hU : W ≤ ⨆ i, U.obj i)
    (c : Family S.obj U 0) (hc : delta S.obj U 0 c = 0) :
    ∃! x, augmentAt S.obj U W h x = c := by
  obtain ⟨x, hx, huniq⟩ := S.existsUnique_gluing' (fun a : Fin 1 → U.I => opened U a)
    W (fun a => homOfLE ((iInf_le _ 0).trans (h (a 0)))) (singleton_cover U W hU) c
    (two_compatible S.obj U c hc)
  exact ⟨x, funext hx, fun y hy => huniq y (congrFun hy)⟩

theorem augment_injective (hU : ⨆ i, U.obj i = ⊤) : Function.Injective (augment S.obj U) :=
  augmentAt_injective U S ⊤ (fun _ => le_top) hU.ge

theorem augment_exact (hU : ⨆ i, U.obj i = ⊤) (c : Family S.obj U 0)
    (hc : delta S.obj U 0 c = 0) : ∃! x, augment S.obj U x = c :=
  augmentAt_exact U S ⊤ (fun _ => le_top) hU.ge c hc

end CycleQ2InjectiveTupleRows
end

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.FormalCoproduct
open TopologicalSpace TopCat Opposite AlgebraicTopology Simplicial
open CycleQ2InjectiveCech CycleQ2FreeOpenStalk CycleQ2CechFreeOpenResolution
open CycleQ2CechStalkEvaluation CycleQ2CechPointDiagram
open scoped Simplicial

noncomputable section
namespace CycleQ2RelativeCechFreeOpen
variable {X : TopCat.{0}} (U : FormalCoproduct.{0} (Opens X)) (x : X)

private abbrev mapped := ((St x).mapHomologicalComplex (ComplexShape.down ℕ)).obj (chains U)
private abbrev pointDiagram := ((SimplicialObject.Augmented.whiskering _ _).obj (St x)).obj (augmented U)
private abbrev filteredDiagram :=
  ((SimplicialObject.Augmented.whiskering _ _).obj (constantFiber x)).obj (augmentedFiber x U)

private def chainIso : mapped U x ≅ AlternatingFaceMapComplex.obj (pointDiagram U x).left :=
  eqToIso (congrArg (fun F => F.obj (augmented U).left) (map_alternatingFaceMapComplex (St x)))

theorem exact_inside (n : ℕ) (i : U.I) (hi : x ∈ U.obj i) : (mapped U x).ExactAt (n+1) := by
  let e : pointDiagram U x ≅ filteredDiagram U x :=
    ((SimplicialObject.Augmented.whiskering _ _).mapIso (comparison x)).app (original U)
  let d := (extraDegeneracy x U i hi).map (constantFiber x)
  let d' := SimplicialObject.Augmented.ExtraDegeneracy.ofIso e.symm d
  have he : (AlternatingFaceMapComplex.obj (pointDiagram U x).left).ExactAt (n+1) :=
    (exactAt_iff_of_quasiIsoAt d'.homotopyEquiv.hom (n+1)).mpr
      (ChainComplex.exactAt_succ_single_obj _ n)
  exact he.of_iso (chainIso U x).symm

theorem zero_outside {n : ℕ} (h : ∀ i, x ∉ U.obj i) : IsZero ((mapped U x).X n) := by
  let T := U.power (Fin (n+1))
  have he : IsEmpty (pointIndices x T) := ⟨fun i =>
    (h (i.1 0)) ((mem_product x (U.obj ∘ i.1)).mp i.2 0)⟩
  have hz : IsZero ((filtered x).obj T) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply Sigma.hom_ext
    intro i
    exact he.false i |>.elim
  exact hz.of_iso ((comparison x).app T)

theorem positive (n : ℕ) : (chains U).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff, TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  change (mapped U x).ExactAt (n+1)
  by_cases hi : ∃ i : U.I, x ∈ U.obj i
  · exact exact_inside U x n hi.choose hi.choose_spec
  · exact HomologicalComplex.ExactAt.of_isZero (zero_outside U x (fun i h => hi ⟨i,h⟩))

open CycleQ2MayerVietorisRestriction CycleQ2InjectiveTupleRows in
/-- Closed positive ordered cochains of an injective sheaf are boundaries on every
family of opens, including families whose union is a proper open of the ambient space. -/
theorem injective_exact {X : TopCat.{0}} (J : AbSheaf X) [Injective J]
    (U : FormalCoproduct.{0} (Opens X))
    (q : ℕ) (c : Family J.obj U (q+1)) (hc : delta J.obj U (q+1) c = 0) :
    ∃ b : Family J.obj U q, delta J.obj U q b = c := by
  let _ := CycleQ2CechStalkEvaluation.sheafColimits X
  apply positive_exact freeOpenSheaf J J.obj (freeOpenSections J)
    (fun h b => freeOpenSections_naturality J h b) U _ q c hc
  exact positive U

end CycleQ2RelativeCechFreeOpen
end
end
end
