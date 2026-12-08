import HodgeComputer.Constructions.CechDeRham.Local
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Proposal.GeometricRelativeHodgePullback

/-! Localization of the coefficient-relative Čech row over the time base.
A finite cohomology module is free at the marked point when its marked fiber
has dimension at most its generic fiber dimension.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
namespace CycleQ2MarkedTimeCohomology
universe u
variable {B L : Type u} [CommRing B] [CommRing L] [Algebra B L]
  {X Y : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of B)) (l : Y ⟶ Spec (CommRingCat.of L))
  (f : Y ⟶ X) (H : IsPullback f l t (Spec.map (CommRingCat.ofHom (algebraMap B L))))
  {W : X.Opens} {V : Y.Opens} (hV : V = f ⁻¹ᵁ W)
  (hW : IsCompact (X := X) W) (hsep : IsQuasiSeparated (α := X) W)

include H hV hW hsep in
theorem time_sections_pushout [Flat (Spec.map (CommRingCat.ofHom (algebraMap B L)))] :
    IsPushout (CommRingCat.ofHom (secStrHom t W)) (CommRingCat.ofHom (algebraMap B L))
      (f.appLE W V hV.le) (CommRingCat.ofHom (secStrHom l V)) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap B L))
  have e : V = f ⁻¹ᵁ W ⊓ l ⁻¹ᵁ ⊤ := by simpa using hV
  have u := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H
    (show ⊤ ≤ g ⁻¹ᵁ ⊤ by simp [g]) (le_preimage_top t W) e
    (isAffineOpen_top _) (isAffineOpen_top _) hW hsep
  have po := (isIso_pushoutSection_iff H _ _ e).mp u
  refine po.of_iso (Scheme.ΓSpecIso (CommRingCat.of B)) (Iso.refl _)
    (Scheme.ΓSpecIso (CommRingCat.of L)) (Iso.refl _) ?_ ?_ ?_ ?_
  · change t.appLE ⊤ W _ ≫ 𝟙 _ = (Scheme.ΓSpecIso _).hom ≫ (Scheme.ΓSpecIso _).inv ≫ t.appLE ⊤ W _
    rw [Category.comp_id, Iso.hom_inv_id_assoc]
  · have h : g.appLE ⊤ ⊤ (by simp [g]) = g.appTop := g.appLE_eq_app
    exact (congrArg (· ≫ (Scheme.ΓSpecIso _).hom) h).trans
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap B L)))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change l.appLE ⊤ V _ ≫ 𝟙 _ = (Scheme.ΓSpecIso _).hom ≫ (Scheme.ΓSpecIso _).inv ≫ l.appLE ⊤ V _
    rw [Category.comp_id, Iso.hom_inv_id_assoc]

include H hV hW hsep in
theorem time_sections_localized (S : Submonoid B) [IsLocalization S L] :
    letI := (secStrHom t W).toAlgebra
    letI : Algebra (Sec t W) Γ(Y,V) := (f.appLE W V hV.le).hom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (Sec t W) S) Γ(Y,V) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap B L))
  let : Flat g := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat L S)
  have po := time_sections_pushout t l f H hV hW hsep
  let : Algebra B (Sec t W) := (secStrHom t W).toAlgebra
  let : Algebra (Sec t W) Γ(Y,V) := (f.appLE W V hV.le).hom.toAlgebra
  let : Algebra L Γ(Y,V) := (secStrHom l V).toAlgebra
  let : Algebra B Γ(Y,V) := ((secStrHom l V).comp (algebraMap B L)).toAlgebra
  let : IsScalarTower B L Γ(Y,V) := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower B (Sec t W) Γ(Y,V) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom po.w.symm)
  exact (Algebra.isLocalization_iff_isPushout S L).mpr
    (CommRingCat.isPushout_iff_isPushout.mp po)

end CycleQ2MarkedTimeCohomology

noncomputable section

namespace CycleQ2MarkedTimeCohomology

open Module TensorProduct IsLocalRing

variable {R K M : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    [FaithfulSMul R K] [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Lifts of a residue-field basis generate over the local ring. If the generic
fiber has at least as large a dimension, those lifts are independent as well. -/
theorem free_of_marked_finrank_le_generic
    (h : finrank (ResidueField R) (ResidueField R ⊗[R] M) ≤ finrank K (K ⊗[R] M)) :
    Free R M := by
  classical
  let k := ResidueField R
  let b := Module.finBasis k (k ⊗[R] M)
  choose v hv using fun i => TensorProduct.mk_surjective R M k
    Ideal.Quotient.mk_surjective (b i)
  have hs := IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv
  let j := TensorProduct.mk R K M 1
  have hspan : Submodule.span K (Set.range (j ∘ v)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.baseChange_span, hs, Submodule.baseChange_top]
  have hi : LinearIndependent K (j ∘ v) :=
    linearIndependent_of_top_le_span_of_card_le_finrank hspan.ge (by simpa [k] using h)
  exact Free.of_basis (Basis.mk (LinearIndependent.of_comp j (hi.restrict_scalars' R)) hs.ge)

section TimeRow

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham TopologicalSpace

universe u
variable {A B : Type u} [CommRing A] [CommRing B] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of A)) (t : X ⟶ Spec (CommRingCat.of B))
    {m : ℕ} (U : Fin m → X.Opens)

/-- A time function acts on an overlap through its image in the section ring. -/
def timeScalar (W : X.Opens) : B →+* Sec s W :=
  (secToΓ s W).symm.toRingHom.comp ((secToΓ t W).toRingHom.comp (secStrHom t W))

@[instance_reducible] private def timeFormModule (W : X.Opens) (p : ℕ) : Module B (deRhamSec s W p) :=
  Module.compHom _ (timeScalar s t W)

@[instance_reducible] private def timeRowModule (p q : ℕ) : Module B (cechObj s U p q) := by
  letI (α : Fin (q+1) → Fin m) := timeFormModule s t (opensInter U α) p
  exact Pi.module _ _ _

/-- The coherent row has time-linear differential even though its two-forms
are relative to the smaller coefficient base and retain the time direction. -/
private def timeDifferential (p q : ℕ) :
    letI := timeRowModule s t U p q
    letI := timeRowModule s t U p (q+1)
    cechObj s U p q →ₗ[B] cechObj s U p (q+1) := by
  letI := timeRowModule s t U p q
  letI := timeRowModule s t U p (q+1)
  refine { toFun := cechDiff s U p q, map_add' := map_add _, map_smul' := ?_ }
  intro b z
  funext α
  change (∑ k : Fin (q+2), (-1 : ℤ)^k.val •
    deRhamSecRes s (opensInter_le_face U α k) p
      ((timeScalar s t (opensInter U (α ∘ k.succAbove)) b) • z (α ∘ k.succAbove))) =
    (timeScalar s t (opensInter U α) b) • (∑ k : Fin (q+2), (-1 : ℤ)^k.val •
      deRhamSecRes s (opensInter_le_face U α k) p (z (α ∘ k.succAbove)))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [deRhamMap_smul, smul_comm (timeScalar s t (opensInter U α) b)]
  have h := (secRes t (opensInter_le_face U α k)).commutes b
  rw [show (secRes s (opensInter_le_face U α k)) (timeScalar s t _ b) =
       (timeScalar s t _ b) from h]

/-- Coefficient-relative Čech cohomology with scalars on the time chart. -/
def timeComplex (p : ℕ) : KComplex.{u,u} B := by
  letI (q : ℕ) := timeRowModule s t U p q
  refine KComplex.ofNat (cechObj s U p) (timeDifferential s t U p) (fun q => ?_)
  exact LinearMap.ext fun z => LinearMap.congr_fun (cechDiff_comp_cechDiff s U p q) z

/-- Forgetting the time scalars preserves the actual quotient by coboundaries. -/
def forgetTime (p : ℕ) : (timeComplex s t U p).H 1 ≃+ (cechCohomComplex s U p).H 1 :=
  AddEquiv.refl _

@[simp] theorem forgetTime_mkH (p : ℕ) (z : cechObj s U p 1) (hz : cechDiff s U p 1 z = 0) :
    forgetTime s t U p ((timeComplex s t U p).mkH 1 z hz) =
      (cechCohomComplex s U p).mkH 1 z hz := rfl

section Restriction

open CycleQ2RelativeHodgePullback

variable {Y : Scheme.{u}} (f : Y ⟶ X)

private abbrev preimageOpen := fun i => f ⁻¹ᵁ U i

private abbrev sectionsMap {q : ℕ} (α : Fin (q+1) → Fin m) :=
  preimageSections (f := f) (t := s) rfl U α

private def timeSectionMap (p q : ℕ) (α : Fin (q+1) → Fin m) :
    letI := timeFormModule s t (opensInter U α) p
    letI := timeFormModule (f ≫ s) (f ≫ t) (opensInter (preimageOpen U f) α) p
    deRhamSec s (opensInter U α) p →ₗ[B]
      deRhamSec (f ≫ s) (opensInter (preimageOpen U f) α) p := by
  letI := timeFormModule s t (opensInter U α) p
  letI := timeFormModule (f ≫ s) (f ≫ t) (opensInter (preimageOpen U f) α) p
  let g := sectionsMap s U f α
  refine { toFun := deRhamMap g p, map_add' := map_add _, map_smul' := ?_ }
  intro b z
  change deRhamMap g p (timeScalar s t (opensInter U α) b • z) = timeScalar (f ≫ s) (f ≫ t) (opensInter (preimageOpen U f) α) b • _
  rw [deRhamMap_smul]
  exact congrArg (fun a : Sec (f ≫ s) (opensInter (preimageOpen U f) α) => a • deRhamMap g p z)
    ((sectionsMap t U f α).commutes b)

private def timePull (p q : ℕ) :
    letI := timeRowModule s t U p q
    letI := timeRowModule (f ≫ s) (f ≫ t) (preimageOpen U f) p q
    cechObj s U p q →ₗ[B] cechObj (f ≫ s) (preimageOpen U f) p q := by
  letI (α : Fin (q+1) → Fin m) := timeFormModule s t (opensInter U α) p
  letI (α : Fin (q+1) → Fin m) := timeFormModule (f ≫ s) (f ≫ t)
    (opensInter (preimageOpen U f) α) p
  letI := timeRowModule s t U p q
  letI := timeRowModule (f ≫ s) (f ≫ t) (preimageOpen U f) p q
  refine { toFun := fun z α => timeSectionMap s t U f p q α (z α),
           map_add' := fun x y => funext fun α => map_add (timeSectionMap s t U f p q α) _ _,
           map_smul' := fun r x => funext fun α => map_smul (timeSectionMap s t U f p q α) r (x α) }

private theorem timePull_differential (p q : ℕ) (z : cechObj s U p q) :
    timeDifferential (f ≫ s) (f ≫ t) (preimageOpen U f) p q (timePull s t U f p q z) =
      timePull s t U f p (q+1) (timeDifferential s t U p q z) :=
  differential (f := f) (t := s) rfl (preimageOpen U f) U id (fun _ => le_rfl) p q z

/-- The rings of sections on the full preimage of a chart localize at the
time parameters. The induced map on absolute-in-time forms localizes too. -/
private theorem localizeSection (S : Submonoid B) (p q : ℕ) (α : Fin (q+1) → Fin m)
    (h : letI := (timeScalar s t (opensInter U α)).toAlgebra
         letI := (sectionsMap s U f α).toRingHom.toAlgebra
         IsLocalization (Algebra.algebraMapSubmonoid (Sec s (opensInter U α)) S)
           (Sec (f ≫ s) (opensInter (preimageOpen U f) α))) :
    letI := timeFormModule s t (opensInter U α) p
    letI := timeFormModule (f ≫ s) (f ≫ t) (opensInter (preimageOpen U f) α) p
    IsLocalizedModule S (timeSectionMap s t U f p q α) := by
  let W := opensInter U α
  let V := opensInter (preimageOpen U f) α
  let C := Sec s W
  let D := Sec (f ≫ s) V
  let g := sectionsMap s U f α
  let : Algebra B C := (timeScalar s t W).toAlgebra
  let : Algebra B D := (timeScalar (f ≫ s) (f ≫ t) V).toAlgebra
  let : Algebra C D := g.toRingHom.toAlgebra
  let : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  let : IsScalarTower B C D := IsScalarTower.of_algebraMap_eq fun b =>
    ((sectionsMap t U f α).commutes b).symm
  let : IsLocalization (Algebra.algebraMapSubmonoid C S) D := h
  let := isLocalizedModule_deRhamModule A C D (Algebra.algebraMapSubmonoid C S) p
  exact IsLocalizedModule.restrictScalars S (deRhamMapA A C D p)

/-- Clearing denominators in degree zero and degree one sends a boundary on
the generic time fiber to a multiple of a boundary on the original family. -/
private theorem clear_boundary {P Q P' Q' : Type*}
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup P'] [AddCommGroup Q']
    [Module B P] [Module B Q] [Module B P'] [Module B Q']
    (S : Submonoid B) (a : P →ₗ[B] Q) (b : P' →ₗ[B] Q')
    (i : P →ₗ[B] P') (j : Q →ₗ[B] Q') [IsLocalizedModule S i] [IsLocalizedModule S j]
    (comm : ∀ x, b (i x) = j (a x)) {z : Q} {y : P'} (hy : b y = j z) :
    ∃ (r : S) (x : P), a x = (r : B) • z := by
  obtain ⟨⟨x, r⟩, hr⟩ := IsLocalizedModule.surj S i y
  have eq : j (a x) = j ((r : B) • z) := by
    rw [← comm, ← hr, Submonoid.smul_def, map_smul, hy, map_smul]
  obtain ⟨u, hu⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := j) eq
  exact ⟨u*r, (u : B) • x, by simpa only [map_smul, Submonoid.smul_def,
    Submonoid.coe_mul, mul_smul] using hu⟩

variable (L : Type u) [Field L] [Algebra B L] [IsDomain B] [IsFractionRing B L]
    (l : Y ⟶ Spec (CommRingCat.of L))
    (cart : IsPullback f l t (Spec.map (CommRingCat.ofHom (algebraMap B L))))
    [NoetherianSpace X]

open scoped nonZeroDivisors

include cart in
omit [IsDomain B] in
private theorem generic_timePull_localized (p q : ℕ) :
    letI := timeRowModule s t U p q
    letI := timeRowModule (f ≫ s) (f ≫ t) (preimageOpen U f) p q
    IsLocalizedModule B⁰ (timePull s t U f p q) := by
  let (α : Fin (q+1) → Fin m) := timeFormModule s t (opensInter U α) p
  let (α : Fin (q+1) → Fin m) := timeFormModule (f ≫ s) (f ≫ t)
    (opensInter (preimageOpen U f) α) p
  have (α : Fin (q+1) → Fin m) : IsLocalizedModule B⁰ (timeSectionMap s t U f p q α) := by
    let W := opensInter U α
    let V := opensInter (preimageOpen U f) α
    have hV : V = f ⁻¹ᵁ W := by
      ext x
      exact (mem_opensInter _ _ _).trans (mem_opensInter U α (f x)).symm
    apply localizeSection
    exact time_sections_localized t l f cart hV (TopologicalSpace.NoetherianSpace.isCompact _)
      ((isQuasiSeparated_iff_quasiSeparatedSpace _ W.isOpen).mpr inferInstance) B⁰
  exact IsLocalizedModule.pi B⁰ (fun α => timeSectionMap s t U f p q α)

include cart in
private theorem time_boundary_clears (p : ℕ) (z : cechObj s U p 1)
    (hb : ∃ y, cechDiff (f ≫ s) (preimageOpen U f) p 0 y =
      pull (f := f) (t := s) rfl (preimageOpen U f) U id (fun _ => le_rfl) p 1 z) :
    ∃ (r : B) (_ : r ≠ 0) (x : cechObj s U p 0),
      ∀ α, cechDiff s U p 0 x α = timeScalar s t (opensInter U α) r • z α := by
  let (q : ℕ) := timeRowModule s t U p q
  let (q : ℕ) := timeRowModule (f ≫ s) (f ≫ t) (preimageOpen U f) p q
  let (q : ℕ) := generic_timePull_localized s t U f L l cart p q
  obtain ⟨y, hy⟩ := hb
  obtain ⟨r,x,hx⟩ := clear_boundary B⁰ (timeDifferential s t U p 0)
    (timeDifferential (f ≫ s) (f ≫ t) (preimageOpen U f) p 0)
    (timePull s t U f p 0) (timePull s t U f p 1) (timePull_differential s t U f p 0)
    (z := z) (y := y) hy
  exact ⟨r, nonZeroDivisors.ne_zero r.property, x, congrFun hx⟩

include cart in
/-- A row pulled to the generic time fiber is a boundary exactly when a
nonzero time coefficient makes the original row a boundary. -/
theorem generic_boundary_iff (p : ℕ) (z : cechObj s U p 1) :
    (∃ y, cechDiff (f ≫ s) (preimageOpen U f) p 0 y =
      pull (f := f) (t := s) rfl (preimageOpen U f) U id (fun _ => le_rfl) p 1 z) ↔
    ∃ (r : B) (_ : r ≠ 0) (x : cechObj s U p 0),
      ∀ α, cechDiff s U p 0 x α = timeScalar s t (opensInter U α) r • z α := by
  refine ⟨time_boundary_clears s t U f L l cart p z, ?_⟩
  rintro ⟨r, hr, x, hx⟩
  let (q : ℕ) := timeRowModule s t U p q
  let (q : ℕ) := timeRowModule (f ≫ s) (f ≫ t) (preimageOpen U f) p q
  let (q : ℕ) := generic_timePull_localized s t U f L l cart p q
  let a := timeDifferential s t U p 0
  let b := timeDifferential (f ≫ s) (f ≫ t) (preimageOpen U f) p 0
  have hu (q : ℕ) := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units
    (S := B⁰) (timePull s t U f p q) ⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩)
  obtain ⟨y, hy⟩ := (hu 0).2 (timePull s t U f p 0 x)
  change r • y = _ at hy
  refine ⟨y, (hu 1).1 ?_⟩
  change r • b y = r • timePull s t U f p 1 z
  have hx' : a x = r • z := funext hx
  rw [← map_smul, hy, timePull_differential, show timeDifferential s t U p 0 x = _ from hx',
    map_smul]

include cart in
/-- The two-fiber dimension comparison makes the marked class survive on the
geometric generic time fiber, with its coefficient-relative differential forms. -/
theorem generic_pull_not_boundary [IsLocalRing B] (p : ℕ)
    [Module.Finite B ((timeComplex s t U p).H 1)]
    (hdim : finrank (ResidueField B) (ResidueField B ⊗[B] (timeComplex s t U p).H 1) ≤
      finrank L (L ⊗[B] (timeComplex s t U p).H 1))
    (z : cechObj s U p 1) (hz : cechDiff s U p 1 z = 0)
    (marked : (cechCohomComplex s U p).mkH 1 z hz ≠ 0) :
    ¬ ∃ y, cechDiff (f ≫ s) (preimageOpen U f) p 0 y =
      pull (f := f) (t := s) rfl (preimageOpen U f) U id (fun _ => le_rfl) p 1 z := by
  let C := timeComplex s t U p
  let : Free B (C.H 1) := free_of_marked_finrank_le_generic hdim
  intro h
  obtain ⟨r, hr, x, hx⟩ := time_boundary_clears s t U f L l cart p z h
  have hb : r • C.mkH 1 z hz = 0 := by
    let z' : C.cycles 1 := ⟨z,hz⟩
    change (C.boundariesInCycles 1).mkQ (r • z') = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (C.mem_boundaries_succ_iff 0 _).mpr ⟨x, funext hx⟩
  have hzero : (timeComplex s t U p).mkH 1 z hz = 0 := (smul_eq_zero_iff_right hr).mp hb
  apply marked
  exact (congrArg (forgetTime s t U p) hzero).trans (map_zero _)

end Restriction

end TimeRow

end CycleQ2MarkedTimeCohomology

#print axioms CycleQ2MarkedTimeCohomology.free_of_marked_finrank_le_generic
#print axioms CycleQ2MarkedTimeCohomology.generic_boundary_iff
#print axioms CycleQ2MarkedTimeCohomology.generic_pull_not_boundary
