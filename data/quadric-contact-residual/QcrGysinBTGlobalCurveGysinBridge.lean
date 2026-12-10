import Proposal.QcrGysinBTGlobalCurveGysinClose

/-!
# Coefficient comparisons on affine principal charts

The section algebra of a principal intersection is compared with its canonical
localization over the section algebra of the ambient affine open. The resulting
coefficient chain map includes the augmentation and commutes with both
differentials. After normalizing the empty ordered tuple, its degree-zero map
is the identity on ambient forms. The intersection equivalences also commute
with right wedge by ambient forms.

This is a partial bridge. `principalAugColumnToAlgebraic` has not been proved
to be a quasi-isomorphism. The concentration theorem below concerns only the
normalized algebraic column, not the geometric column. Consequently no
`genFracToCoherentTwo`, geometric regular-sequence concentration theorem,
equation-independence theorem, or `positiveCoherentNormalMap` is exported.
Restriction compatibility and the geometric fundamental-class sign remain
unproved here.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTMonicFractions QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose
open QcrGysinBTCoherentRowSeal QcrGysinBTCoherentRowGlobal
open QcrGysinBTGlobalSupportEnlarge
open scoped BigOperators

namespace QcrGysinBTGlobalCurveGysinBridge

section AlgebraEquivalences

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B]

/-- Exterior powers transport along an algebra equivalence. -/
def formsEquiv (e : A ≃ₐ[K] B) (p : ℕ) :
    deRhamModule K A p ≃ₗ[K] deRhamModule K B p where
  toLinearMap := deRhamMap e.toAlgHom p
  invFun := deRhamMap e.symm.toAlgHom p
  left_inv x := by
    change deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p x) = x
    rw [← deRhamMap_comp_apply, AlgEquiv.symm_comp, deRhamMap_id, LinearMap.id_apply]
  right_inv x := by
    change deRhamMap e.toAlgHom p (deRhamMap e.symm.toAlgHom p x) = x
    rw [← deRhamMap_comp_apply, AlgEquiv.comp_symm, deRhamMap_id, LinearMap.id_apply]

theorem formsEquiv_diff (e : A ≃ₐ[K] B) (p : ℕ) (x : deRhamModule K A p) :
    formsEquiv e (p + 1) (deRhamDiff K A p x) =
      deRhamDiff K B p (formsEquiv e p x) := deRhamMap_diff e.toAlgHom p x

theorem formsEquiv_wedge (e : A ≃ₐ[K] B) (p a : ℕ)
    (x : deRhamModule K A p) (ω : deRhamModule K A a) :
    formsEquiv e (p + a) (deRhamWedge K A p a x ω) =
      deRhamWedge K B p a (formsEquiv e p x) (formsEquiv e a ω) :=
  deRhamMap_wedge e.toAlgHom p a x ω

end AlgebraEquivalences

section PrincipalIntersections

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) {c : ℕ} (t : Fin c → Sec s W)

private def sectionsEq {T T' : X.Opens} (h : T = T') : Sec s T ≃ₐ[K] Sec s T' := by
  subst h
  exact AlgEquiv.refl

private theorem sectionsEq_apply {T T' : X.Opens} (h : T = T') (x : Sec s T) :
    sectionsEq s h x = secRes s (le_of_eq h.symm) x := by
  subst h
  rw [secRes_id]
  rfl

/-- The localization at a product of equations is the algebra of sections on
the corresponding principal open of the affine chart. -/
def localizationToBasicOpen (S : Finset (Fin c)) :
    LocSub (Sec s W) t S ≃ₐ[K]
      Sec s (X.basicOpen (secToΓ s W (prodSub t S))) := by
  let T := X.basicOpen (secToΓ s W (prodSub t S))
  let algT : Algebra (Sec s W) (Sec s T) :=
    (secRes s (X.basicOpen_le _)).toRingHom.toAlgebra
  letI := algT
  haveI : IsLocalization.Away (prodSub t S) (Sec s T) :=
    hW.isLocalization_basicOpen (secToΓ s W (prodSub t S))
  let e : LocSub (Sec s W) t S ≃ₐ[Sec s W] Sec s T :=
    IsLocalization.algEquiv (Submonoid.powers (prodSub t S)) _ _
  exact
    { toRingEquiv := e.toRingEquiv
      commutes' := fun k => by
        change e (algebraMap K (LocSub (Sec s W) t S) k) = _
        rw [IsScalarTower.algebraMap_apply K (Sec s W), e.commutes]
        exact (secRes s (X.basicOpen_le _)).commutes k }

theorem localizationToBasicOpen_algebraMap (S : Finset (Fin c)) (x : Sec s W) :
    localizationToBasicOpen s hW t S (algebraMap (Sec s W) _ x) =
      secRes s (X.basicOpen_le _) x := by
  let T := X.basicOpen (secToΓ s W (prodSub t S))
  let : Algebra (Sec s W) (Sec s T) :=
    (secRes s (X.basicOpen_le _)).toRingHom.toAlgebra
  let : IsLocalization.Away (prodSub t S) (Sec s T) :=
    hW.isLocalization_basicOpen (secToΓ s W (prodSub t S))
  exact (IsLocalization.algEquiv (Submonoid.powers (prodSub t S))
    (LocSub (Sec s W) t S) (Sec s (X.basicOpen (secToΓ s W (prodSub t S))))).commutes x

private theorem basicOpen_prodSub (S : Finset (Fin c)) (hS : S.Nonempty) :
    X.basicOpen (secToΓ s W (prodSub t S)) = S.inf (basicOpenFam s t) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert i S hi ih =>
    by_cases hne : S.Nonempty
    · have hp : prodSub t (insert i S) = t i * prodSub t S := by
        rw [prodSub_eq, prodSub_eq, Finset.prod_insert hi]
      rw [hp, map_mul, Scheme.basicOpen_mul, Finset.inf_insert, ih hne]
      rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst S
      simp only [prodSub_eq, Finset.prod_insert (Finset.notMem_empty i),
        Finset.prod_empty, mul_one, Finset.inf_insert, Finset.inf_empty, inf_top_eq]
      rfl

private theorem mem_finset_inf {ι : Type*} (S : Finset ι) (V : ι → X.Opens) (x : X) :
    x ∈ S.inf V ↔ ∀ i ∈ S, x ∈ V i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.inf_insert]
    change (x ∈ V i ∧ x ∈ S.inf V) ↔ _
    rw [ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

/-- A nonempty ordered principal intersection is the principal open of the
product, without a choice of coordinates or a permutation sign. -/
theorem principalIntersection_eq {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    X.basicOpen (secToΓ s W (prodSub t (ordFinset α))) =
      opensInter (basicOpenFam s t) α := by
  have hne : (ordFinset α).Nonempty :=
    ⟨α 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  rw [basicOpen_prodSub s t (ordFinset α) hne]
  apply TopologicalSpace.Opens.ext
  ext x
  change x ∈ (ordFinset α).inf (basicOpenFam s t) ↔
    x ∈ opensInter (basicOpenFam s t) α
  rw [mem_finset_inf, mem_opensInter]
  constructor
  · intro h k
    exact h (α k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  · intro h i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact h k

/-- Canonical coefficient algebra equivalence on an ordered principal
intersection inside any affine open. -/
def localizationToIntersection {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    LocSub (Sec s W) t (ordFinset α) ≃ₐ[K]
      Sec s (opensInter (basicOpenFam s t) α) :=
  (localizationToBasicOpen s hW t (ordFinset α)).trans
    (sectionsEq s (principalIntersection_eq s t α))

theorem localizationToIntersection_algebraMap {q : ℕ}
    (α : Fin (q + 1) ↪o Fin c) (x : Sec s W) :
    localizationToIntersection s hW t α (algebraMap (Sec s W) _ x) =
      secRes s (opensInter_le_of_le (basicOpenFam_le s t) α) x := by
  change sectionsEq s _ (localizationToBasicOpen s hW t _ (algebraMap (Sec s W) _ x)) = _
  rw [localizationToBasicOpen_algebraMap, sectionsEq_apply, ← AlgHom.comp_apply, secRes_comp]

/-- Localization comparison commutes with each ordered Čech face. -/
theorem localizationToIntersection_face {q : ℕ} (α : Fin (q + 2) ↪o Fin c)
    (k : Fin (q + 2)) :
    (secRes s (opensInter_le_face (basicOpenFam s t) α k)).comp
        (localizationToIntersection s hW t (ordFace k α)).toAlgHom =
      (localizationToIntersection s hW t α).toAlgHom.comp
        (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) := by
  apply AlgHom.ext
  intro z
  have hhom :
      (secRes s (opensInter_le_face (basicOpenFam s t) α k)).toRingHom.comp
          (localizationToIntersection s hW t (ordFace k α)).toAlgHom.toRingHom =
        (localizationToIntersection s hW t α).toAlgHom.toRingHom.comp
          (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)).toRingHom := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (prodSub t (ordFinset (ordFace k α))))
    ext a
    change secRes s _ (localizationToIntersection s hW t (ordFace k α)
        (algebraMap (Sec s W) _ a)) =
      localizationToIntersection s hW t α
        (locSubMap t (ordFinset_ordFace_subset k α) (algebraMap (Sec s W) _ a))
    rw [localizationToIntersection_algebraMap, locSubMap_algebraMap,
      localizationToIntersection_algebraMap]
    exact AlgHom.congr_fun (secRes_comp s (opensInter_le_face (basicOpenFam s t) α k)
      (opensInter_le_of_le (basicOpenFam_le s t) (ordFace k α))) a
  exact congrArg (fun f : LocSub (Sec s W) t (ordFinset (ordFace k α)) →+* _ => f z) hhom

theorem localizationToIntersection_base {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    (localizationToIntersection s hW t α).toAlgHom.comp
        (IsScalarTower.toAlgHom K (Sec s W) _) =
      secRes s (opensInter_le_of_le (basicOpenFam_le s t) α) := by
  ext x
  exact localizationToIntersection_algebraMap s hW t α x

/-- Coefficient comparison before taking vertical cohomology. -/
def principalCoefficientEquiv (p q : ℕ) :
    algCechDeRhamObj K t p (q + 1) ≃ₗ[K]
      ((α : Fin (q + 1) ↪o Fin c) → deRhamSec s (opensInter (basicOpenFam s t) α) p) :=
  LinearEquiv.piCongrRight fun α => formsEquiv (localizationToIntersection s hW t α) p

theorem principalCoefficientEquiv_diff (p q : ℕ)
    (x : algCechDeRhamObj K t p (q + 1)) :
    principalCoefficientEquiv s hW t (p + 1) q (algCechDeRhamDH t p (q + 1) x) =
      fun α => deRhamDiff K _ p (principalCoefficientEquiv s hW t p q x α) := by
  funext α
  exact formsEquiv_diff (localizationToIntersection s hW t α) p (x α)

theorem principalCoefficientEquiv_rightWedge (p a q : ℕ)
    (x : algCechDeRhamObj K t p (q + 1)) (ω : deRhamSec s W a) :
    principalCoefficientEquiv s hW t (p + a) q
        (fun α => deRhamWedge K _ p a (x α)
          (deRhamMap (IsScalarTower.toAlgHom K (Sec s W) _) a ω)) =
      fun α => deRhamWedge K _ p a (principalCoefficientEquiv s hW t p q x α)
        (deRhamSecRes s (opensInter_le_of_le (basicOpenFam_le s t) α) a ω) := by
  funext α
  change deRhamMap (localizationToIntersection s hW t α).toAlgHom (p + a)
      (deRhamWedge K _ p a (x α) (deRhamMap (IsScalarTower.toAlgHom K (Sec s W) _) a ω)) = _
  rw [deRhamMap_wedge, ← deRhamMap_comp_apply, localizationToIntersection_base]
  rfl

/-- Restrict an ordinary geometric cochain to ordered tuples and express each
coefficient in its canonical localization. -/
def principalCoefficientRestriction (p q : ℕ) :
    cechObj s (basicOpenFam s t) p q →ₗ[K] algCechDeRhamObj K t p (q + 1) where
  toFun x α := deRhamMap (localizationToIntersection s hW t α).symm.toAlgHom p (x α)
  map_add' x y := funext fun α => map_add _ (x α) (y α)
  map_smul' k x := funext fun α => map_smul _ k (x α)

theorem principalCoefficientRestriction_diff (p q : ℕ)
    (x : cechObj s (basicOpenFam s t) p q) :
    principalCoefficientRestriction s hW t (p + 1) q
        (familyDH s (basicOpenFam s t) p q x) =
      algCechDeRhamDH t p (q + 1) (principalCoefficientRestriction s hW t p q x) := by
  funext α
  exact formsEquiv_diff (localizationToIntersection s hW t α).symm p (x α)

theorem principalCoefficientRestriction_cech (p q : ℕ)
    (x : cechObj s (basicOpenFam s t) p q) :
    principalCoefficientRestriction s hW t p (q + 1)
        (cechDiff s (basicOpenFam s t) p q x) =
      algCechDeRhamDV t p (q + 1) (principalCoefficientRestriction s hW t p q x) := by
  funext α
  apply (formsEquiv (localizationToIntersection s hW t α) p).injective
  change formsEquiv (localizationToIntersection s hW t α) p
      ((formsEquiv (localizationToIntersection s hW t α) p).symm
        (cechDiff s (basicOpenFam s t) p q x α)) = _
  rw [LinearEquiv.apply_symm_apply]
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
      deRhamSecRes s (opensInter_le_face (basicOpenFam s t) α k) p (x (α ∘ k.succAbove))) =
    deRhamMap (localizationToIntersection s hW t α).toAlgHom p
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
        deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
          ((formsEquiv (localizationToIntersection s hW t (ordFace k α)) p).symm
            (x (ordFace k α))))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul]
  congr 1
  change deRhamMap (secRes s (opensInter_le_face (basicOpenFam s t) α k)) p
      (x (ordFace k α)) = _
  rw [← deRhamMap_comp_apply, ← localizationToIntersection_face]
  exact (congrArg (deRhamMap (secRes s (opensInter_le_face (basicOpenFam s t) α k)) p)
    ((formsEquiv (localizationToIntersection s hW t (ordFace k α)) p).apply_symm_apply
      (x (ordFace k α)))).symm.trans
    (deRhamMap_comp_apply (secRes s (opensInter_le_face (basicOpenFam s t) α k))
      (localizationToIntersection s hW t (ordFace k α)).toAlgHom p _).symm

/-- The nonaugmented ordered algebraic column. -/
def orderedCechColumn (p : ℕ) : KComplex K :=
  KComplex.ofNat (fun q => algCechDeRhamObj K t p (q + 1))
    (fun q => algCechDeRhamDV t p (q + 1))
    (fun q => (algCechDeRhamBicomplex K (Sec s W) t).dV_dV p (q + 1))

/-- The coefficient-level chain comparison, without totalizing de Rham degree. -/
def principalCechToOrdered (p : ℕ) :
    KChainMap (cechCohomComplex s (basicOpenFam s t) p) (orderedCechColumn s t p) where
  f n := match n with
    | Int.ofNat q => principalCoefficientRestriction s hW t p q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext fun x => (principalCoefficientRestriction_cech s hW t p q x).symm
    | Int.negSucc 0 => LinearMap.ext fun _ => (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

end PrincipalIntersections

section Augmentation

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {c : ℕ} (t : Fin c → A)

/-- Inverting the empty product changes neither the coefficient algebra nor
the augmentation. -/
def emptyLocalizationEquiv (α : Fin 0 ↪o Fin c) : A ≃ₐ[K] LocSub A t (ordFinset α) := by
  have hp : prodSub t (ordFinset α) = 1 := by
    rw [ordEmpty_unique α, ordFinset_ordEmpty, prodSub_eq, Finset.prod_empty]
  refine AlgEquiv.ofBijective (IsScalarTower.toAlgHom K A _) ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (prodSub t (ordFinset α)) h
    simpa [hp] using hn
  · intro z
    obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (prodSub t (ordFinset α)) z
    have hp' : algebraMap A (LocSub A t (ordFinset α)) (prodSub t (ordFinset α)) = 1 :=
      (congrArg (algebraMap A (LocSub A t (ordFinset α))) hp).trans (map_one _)
    rw [hp', one_pow, mul_one] at hx
    exact ⟨x, hx.symm⟩

/-- The empty ordered tuple gives the canonical degree-zero equivalence. -/
def emptyCoefficientEquiv (p : ℕ) :
    deRhamModule K A p ≃ₗ[K] algCechDeRhamObj K t p 0 := by
  letI : Unique (Fin 0 ↪o Fin c) := ⟨⟨ordEmpty c⟩, ordEmpty_unique⟩
  exact (LinearEquiv.piUnique K (fun _ : Fin 0 ↪o Fin c => deRhamModule K A p)).symm.trans
    (LinearEquiv.piCongrRight fun α => formsEquiv (emptyLocalizationEquiv t α) p)

theorem emptyCoefficientEquiv_apply (p : ℕ) (x : deRhamModule K A p)
    (α : Fin 0 ↪o Fin c) :
    emptyCoefficientEquiv t p x α =
      deRhamMap (IsScalarTower.toAlgHom K A _) p x := rfl

theorem emptyCoefficientEquiv_diff (p : ℕ) (x : deRhamModule K A p) :
    emptyCoefficientEquiv t (p + 1) (deRhamDiff K A p x) =
      algCechDeRhamDH t p 0 (emptyCoefficientEquiv t p x) := by
  funext α
  exact deRhamMap_diff (IsScalarTower.toAlgHom K A _) p x

end Augmentation

section PrincipalAugmentation

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) {c : ℕ} (t : Fin c → Sec s W)

theorem principalCoefficientRestriction_aug (p : ℕ) (x : deRhamSec s W p) :
    principalCoefficientRestriction s hW t p 0
        (cechAug s (basicOpenFam s t) W (basicOpenFam_le s t) p x) =
      algCechDeRhamDV t p 0 (emptyCoefficientEquiv t p x) := by
  funext α
  apply (formsEquiv (localizationToIntersection s hW t α) p).injective
  change formsEquiv (localizationToIntersection s hW t α) p
      ((formsEquiv (localizationToIntersection s hW t α) p).symm
        (deRhamSecRes s (opensInter_le_of_le (basicOpenFam_le s t) α) p x)) = _
  rw [LinearEquiv.apply_symm_apply]
  change deRhamMap (secRes s (opensInter_le_of_le (basicOpenFam_le s t) α)) p x =
    deRhamMap (localizationToIntersection s hW t α).toAlgHom p
      (∑ k : Fin 1, (-1 : ℤ) ^ k.val •
        deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
          (emptyCoefficientEquiv t p x (ordFace k α)))
  simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul,
    emptyCoefficientEquiv_apply]
  have hbase :
      (locSubMapK (K := K) t (ordFinset_ordFace_subset (0 : Fin 1) α)).comp
          (IsScalarTower.toAlgHom K (Sec s W) _) =
        IsScalarTower.toAlgHom K (Sec s W) _ := by
    ext a
    exact (locSubMap t (ordFinset_ordFace_subset (0 : Fin 1) α)).commutes a
  rw [← deRhamMap_comp_apply (locSubMapK (K := K) t
    (ordFinset_ordFace_subset (0 : Fin 1) α)), hbase,
    ← deRhamMap_comp_apply, localizationToIntersection_base]

end PrincipalAugmentation

section Transport

variable {K : Type} [CommRing K]
variable (B : KBicomplex K) (M : ℕ → ℕ → Type)
variable [∀ p q, AddCommGroup (M p q)] [∀ p q, Module K (M p q)]
variable (e : ∀ p q, M p q ≃ₗ[K] B.obj p q)

/-- Transport a bicomplex through coefficient equivalences. -/
def transportBicomplex : KBicomplex K where
  obj := M
  dH p q := (e (p + 1) q).symm.toLinearMap.comp ((B.dH p q).comp (e p q).toLinearMap)
  dV p q := (e p (q + 1)).symm.toLinearMap.comp ((B.dV p q).comp (e p q).toLinearMap)
  dH_dH p q := by
    apply LinearMap.ext
    intro x
    change (e (p + 2) q).symm
      (B.dH (p + 1) q ((e (p + 1) q) ((e (p + 1) q).symm (B.dH p q (e p q x))))) = 0
    rw [LinearEquiv.apply_symm_apply, B.dH_dH_apply, map_zero]
  dV_dV p q := by
    apply LinearMap.ext
    intro x
    change (e p (q + 2)).symm
      (B.dV p (q + 1) ((e p (q + 1)) ((e p (q + 1)).symm (B.dV p q (e p q x))))) = 0
    rw [LinearEquiv.apply_symm_apply, B.dV_dV_apply, map_zero]
  comm p q := by
    apply LinearMap.ext
    intro x
    change (e (p + 1) (q + 1)).symm
        (B.dV (p + 1) q (e (p + 1) q ((e (p + 1) q).symm (B.dH p q (e p q x))))) =
      (e (p + 1) (q + 1)).symm
        (B.dH p (q + 1) (e p (q + 1) ((e p (q + 1)).symm (B.dV p q (e p q x)))))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, B.comm_apply]

/-- The coefficient transport is an isomorphism before cohomology. -/
def transportToOriginal : KBicomplexHom (transportBicomplex B M e) B where
  map p q := (e p q).toLinearMap
  commH p q _x := (e (p + 1) q).apply_symm_apply _
  commV p q _x := (e p (q + 1)).apply_symm_apply _

def transportFromOriginal : KBicomplexHom B (transportBicomplex B M e) where
  map p q := (e p q).symm.toLinearMap
  commH p q x := by
    change (e (p + 1) q).symm (B.dH p q x) =
      (e (p + 1) q).symm (B.dH p q (e p q ((e p q).symm x)))
    rw [LinearEquiv.apply_symm_apply]
  commV p q x := by
    change (e p (q + 1)).symm (B.dV p q x) =
      (e p (q + 1)).symm (B.dV p q (e p q ((e p q).symm x)))
    rw [LinearEquiv.apply_symm_apply]

theorem transportToOriginal_isQuasiIso (p : ℕ) :
    ((transportToOriginal B M e).colMap p).IsQuasiIso := by
  apply KChainMap.isQuasiIso_of_bijective
  intro n
  cases n with
  | ofNat q => exact (e p q).bijective
  | negSucc _ => exact Function.bijective_id

end Transport

section NormalizedAlgebraicColumn

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable (t : Fin 3 → A)

/-- The algebraic column with its augmentation written as ambient forms. -/
def algebraicObj (p : ℕ) : ℕ → Type
  | 0 => deRhamModule K A p
  | q + 1 => algCechDeRhamObj K t p (q + 1)

instance (p : ℕ) : ∀ q, AddCommGroup (algebraicObj (K := K) t p q)
  | 0 => inferInstanceAs (AddCommGroup (deRhamModule K A p))
  | q + 1 => inferInstanceAs (AddCommGroup (algCechDeRhamObj K t p (q + 1)))

instance (p : ℕ) : ∀ q, Module K (algebraicObj (K := K) t p q)
  | 0 => inferInstanceAs (Module K (deRhamModule K A p))
  | q + 1 => inferInstanceAs (Module K (algCechDeRhamObj K t p (q + 1)))

def algebraicObjEquiv (p : ℕ) : ∀ q,
    algebraicObj (K := K) t p q ≃ₗ[K] algCechDeRhamObj K t p q
  | 0 => emptyCoefficientEquiv t p
  | _ + 1 => LinearEquiv.refl K _

def algebraicBicomplex : KBicomplex K :=
  transportBicomplex (algCechDeRhamBicomplex K A t) (algebraicObj t) (algebraicObjEquiv t)

def algebraicColumn (p : ℕ) : KComplex K :=
  KBicomplexHom.colComplex (algebraicBicomplex (K := K) t) p

def algebraicToOriginal :
    KBicomplexHom (algebraicBicomplex (K := K) t) (algCechDeRhamBicomplex K A t) :=
  transportToOriginal _ _ _

theorem algebraicToOriginal_isQuasiIso (p : ℕ) :
    ((algebraicToOriginal (K := K) t).colMap p).IsQuasiIso :=
  transportToOriginal_isQuasiIso _ _ _ p

/-- The normalized algebraic column retains exactness at the augmentation and
in all other degrees away from three. -/
theorem algebraicColumn_concentrated {d : ℕ}
    (b : Module.Basis (Fin d) A (KaehlerDifferential K A))
    (hreg : IsPermRegular A t) (p : ℕ) (q : ℤ) (hq : q ≠ 3) :
    Subsingleton ((algebraicColumn (K := K) t p).H q) := by
  have h : Subsingleton
      ((KBicomplexHom.colComplex (algCechDeRhamBicomplex K A t) p).H q) := by
    cases q with
    | negSucc n => exact columnH_neg _ p n
    | ofNat n =>
      exact QcrGysinBTGlobalCurveGysinClose.algebraicColumn_concentrated_of_regular
        b t hreg p n (fun hn => hq (congrArg Int.ofNat hn))
  exact ((algebraicToOriginal_isQuasiIso t p).equiv q).injective.subsingleton

/-- Generalized fractions in the normalized degree-three coefficient column. -/
def fractionToNormalizedColumn (p : ℕ) :
    GenFrac (deRhamModule K A p) t ≃ₗ[K] (algebraicColumn (K := K) t p).H 3 :=
  (fractionToAlgebraicColumn t p).trans ((algebraicToOriginal_isQuasiIso t p).equiv 3).symm

end NormalizedAlgebraicColumn

section AugmentedPrincipalComparison

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) (t : Fin 3 → Sec s W)

private def principalUnfix (p q : ℕ) :
    cechObj s (fixedFamily (basicOpenFam s t) W) p q →ₗ[K]
      cechObj s (basicOpenFam s t) p q :=
  familyCechRestriction s (fixedFamily (basicOpenFam s t) W) (basicOpenFam s t) id
    (fun i => le_inf (basicOpenFam_le s t i) le_rfl) p q

private theorem principalUnfix_diff (p q : ℕ)
    (x : cechObj s (fixedFamily (basicOpenFam s t) W) p q) :
    principalUnfix s t (p + 1) q
        (familyDH s (fixedFamily (basicOpenFam s t) W) p q x) =
      familyDH s (basicOpenFam s t) p q (principalUnfix s t p q x) := by
  funext α
  exact deRhamMap_diff _ p (x (id ∘ α))

private theorem principalUnfix_cech (p q : ℕ)
    (x : cechObj s (fixedFamily (basicOpenFam s t) W) p q) :
    principalUnfix s t p (q + 1)
        (cechDiff s (fixedFamily (basicOpenFam s t) W) p q x) =
      cechDiff s (basicOpenFam s t) p q (principalUnfix s t p q x) :=
  (familyCechRestriction_diff s _ _ id
    (fun i => le_inf (basicOpenFam_le s t i) le_rfl) p q x).symm

private theorem principalUnfix_aug (p : ℕ) (x : deRhamSec s W p) :
    principalUnfix s t p 0
        (cechAug s (fixedFamily (basicOpenFam s t) W) W (fun _ => inf_le_left) p x) =
      cechAug s (basicOpenFam s t) W (basicOpenFam_le s t) p x := by
  funext α
  exact deRhamSecRes_comp_apply s _ _ p x

/-- The full geometric augmented principal column maps to the frozen ordered
algebraic column, including the augmentation. -/
def principalAugToOriginal :
    KBicomplexHom (augFixedBicomplex s (basicOpenFam s t) W)
      (algCechDeRhamBicomplex K (Sec s W) t) where
  map p q := match q with
    | 0 => (emptyCoefficientEquiv t p).toLinearMap
    | q + 1 => (principalCoefficientRestriction s hW t p q).comp (principalUnfix s t p q)
  commH p q x := by
    cases q with
    | zero => exact emptyCoefficientEquiv_diff t p x
    | succ q =>
      exact (congrArg (principalCoefficientRestriction s hW t (p + 1) q)
        (principalUnfix_diff s t p q x)).trans
        (principalCoefficientRestriction_diff s hW t p q (principalUnfix s t p q x))
  commV p q x := by
    cases q with
    | zero =>
      exact (congrArg (principalCoefficientRestriction s hW t p 0)
        (principalUnfix_aug s t p x)).trans (principalCoefficientRestriction_aug s hW t p x)
    | succ q =>
      exact (congrArg (principalCoefficientRestriction s hW t p (q + 1))
        (principalUnfix_cech s t p q x)).trans
        (principalCoefficientRestriction_cech s hW t p q (principalUnfix s t p q x))

/-- The coefficient comparison with the augmentation normalized to ambient
forms. Both differentials commute strictly. -/
def principalAugToAlgebraic :
    KBicomplexHom (augFixedBicomplex s (basicOpenFam s t) W)
      (algebraicBicomplex (K := K) t) := by
  let f := principalAugToOriginal s hW t
  let g := transportFromOriginal (algCechDeRhamBicomplex K (Sec s W) t)
    (algebraicObj t) (algebraicObjEquiv t)
  exact
    { map p q := (g.map p q).comp (f.map p q)
      commH p q x := (congrArg (g.map (p + 1) q) (f.commH p q x)).trans
        (g.commH p q (f.map p q x))
      commV p q x := (congrArg (g.map p (q + 1)) (f.commV p q x)).trans
        (g.commV p q (f.map p q x)) }

/-- Degree zero is exactly the identity on forms on the ambient open. -/
theorem principalAugToAlgebraic_zero (p : ℕ) :
    (principalAugToAlgebraic s hW t).map p 0 =
      (LinearEquiv.refl K (deRhamSec s W p)).toLinearMap := by
  apply LinearMap.ext
  intro x
  exact (emptyCoefficientEquiv t p).symm_apply_apply x

def principalAugColumnToAlgebraic (p : ℕ) :
    KChainMap (augFixedColumn s (basicOpenFam s t) p W) (algebraicColumn (K := K) t p) :=
  (principalAugToAlgebraic s hW t).colMap p

end AugmentedPrincipalComparison

end QcrGysinBTGlobalCurveGysinBridge
