import Proposal.IncidenceLaurentSpecialization
import Mathlib.RingTheory.Kaehler.TensorProduct
import Proposal.IncidenceCupRestriction
import Mathlib.LinearAlgebra.Isomorphisms
import Proposal.GeometricFilteredCup
import Proposal.IncidenceTimePencil
import Proposal.IncidenceTimeFinite
import Proposal.IncidenceMarkedCohomologyLine

section

/-!
# Reduction of relative one-forms on a time chart

On an affine open of the family the sections of the closed fiber
are the base change of the sections of the family. Base change for
Kähler differentials therefore carries any linear quotient of relative
one-forms to a quotient of the one-forms of the marked curve.

Prepared for fqlx with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTimeTrace.Reduction

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedTimeCohomology (timeScalar)
open scoped TensorProduct KaehlerDifferential

section Forms
variable {k A C : Type} [CommRing k] [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]

/-- The exact one-form of a section in the exterior model. -/
def d (k : Type) [CommRing k] {A : Type} [CommRing A] [Algebra k A] (x : A) :
    deRhamModule k A 1 := exteriorPower.ιMulti A 1 (fun _ => KaehlerDifferential.D k A x)

theorem d_map (f : A →ₐ[k] C) (x : A) : deRhamMap f 1 (d k x) = d k (f x) := by
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ιMulti A 1 (fun _ => KaehlerDifferential.D k A x)) =
    ExteriorAlgebra.ιMulti C 1 (fun _ => KaehlerDifferential.D k C (f x))
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def,
    deRhamAlgMap_ι, kaehlerMap_D]

theorem wedge_map (f : A →ₐ[k] C) (x y : A) :
    deRhamMap f 2 (exteriorPower.ιMulti A 2
      ![KaehlerDifferential.D k A x, KaehlerDifferential.D k A y]) =
    exteriorPower.ιMulti C 2
      ![KaehlerDifferential.D k C (f x), KaehlerDifferential.D k C (f y)] := by
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ιMulti A 2 _) = ExteriorAlgebra.ιMulti C 2 _
  simp [ExteriorAlgebra.ιMulti_apply, deRhamAlgMap_ι, kaehlerMap_D]

theorem kill_of_generators {N : Type} [AddCommGroup N] (F : deRhamModule k A 1 →+ N)
    (hF : ∀ a b : A, F (a • d k b) = 0) : ∀ ω, F ω = 0 := by
  intro ω
  let e := exteriorPower.oneEquiv A Ω[A⁄k]
  obtain ⟨η, rfl⟩ := e.symm.surjective ω
  suffices h : ∀ a : A, F (a • e.symm η) = 0 by simpa using h 1
  have hη : η ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    have he : e.symm (KaehlerDifferential.D k A b) = d k b :=
      e.symm_apply_eq.mpr (exteriorPower.oneEquiv_ιMulti (fun _ => KaehlerDifferential.D k A b)).symm
    intro a
    rw [he, hF]
  | zero => simp
  | add x y _ _ hx hy => intro a; rw [map_add, smul_add, map_add, hx, hy, zero_add]
  | smul a x _ hx => intro b; rw [e.symm.map_smul, smul_smul, hx]

end Forms

section Evaluation
variable {B k A C M : Type} [CommRing B] [CommRing k] [CommRing A] [CommRing C]
  [Algebra B k] [Algebra B A] [Algebra k C] [AddCommGroup M] [Module B M]

/-- Specialize a quotient of relative one-forms at an arbitrary scalar change. -/
theorem fiber_evaluation (φ : A →+* C)
    (hφ : IsPushout (CommRingCat.ofHom (algebraMap B A)) (CommRingCat.ofHom (algebraMap B k))
      (CommRingCat.ofHom φ) (CommRingCat.ofHom (algebraMap k C)))
    (F : Ω[A⁄B] →ₗ[B] M) (hF : Function.Surjective F)
    (hs : Function.Surjective (algebraMap B k)) :
    ∃ G : deRhamModule k C 1 →ₗ[k] k ⊗[B] M, Function.Surjective G ∧
      ∀ a b : A, G (φ a • d k (φ b)) = 1 ⊗ₜ[B] F (a • KaehlerDifferential.D B A b) := by
  let := φ.toAlgebra
  let : Algebra B C := ((algebraMap k C).comp (algebraMap B k)).toAlgebra
  let : IsScalarTower B k C := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower B A C :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hφ.w.symm)
  let : Algebra.IsPushout B k A C := (CommRingCat.isPushout_iff_isPushout.mp hφ).symm
  let e := KaehlerDifferential.tensorKaehlerEquivBase B k A C
  let r := (exteriorPower.oneEquiv C Ω[C⁄k]).restrictScalars k
  let L := (TensorProduct.mk B k M 1).comp F
  let G := (L.liftBaseChange k).comp (e.symm.toLinearMap.comp r.toLinearMap)
  have hG (w : Ω[A⁄B]) : G (r.symm (e (1 ⊗ₜ[B] w))) = 1 ⊗ₜ[B] F w := by
    simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  refine ⟨G, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective B M k hs y
    obtain ⟨w, rfl⟩ := hF x
    exact ⟨_, hG w⟩
  · intro a b
    rw [← hG]
    apply congrArg G
    apply r.injective
    rw [LinearEquiv.apply_symm_apply]
    change exteriorPower.oneEquiv C Ω[C⁄k] (φ a • d k (φ b)) =
      KaehlerDifferential.tensorKaehlerEquivBase B k A C _
    rw [map_smul, d, exteriorPower.oneEquiv_ιMulti, KaehlerDifferential.tensorKaehlerEquivBase_tmul,
      one_smul, map_smul, KaehlerDifferential.map_D]
    rfl

end Evaluation

section Sections
variable {R B k : Type} [CommRing R] [CommRing B] [CommRing k] [Algebra B k]
  {X Z : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R)) (p : X ⟶ Spec (CommRingCat.of B))
  (f : Z ⟶ X) (q : Z ⟶ Spec (CommRingCat.of k))
  (H : IsPullback f q p (Spec.map (CommRingCat.ofHom (algebraMap B k))))

def baseMap (W : X.Opens) : Sec s W →+* Sec q (f ⁻¹ᵁ W) := (f.app W).hom

include H in
theorem affine_pushout {W : X.Opens} (hW : IsAffineOpen W) :
    IsPushout (CommRingCat.ofHom (timeScalar s p W)) (CommRingCat.ofHom (algebraMap B k))
      (CommRingCat.ofHom (baseMap s f q W)) (CommRingCat.ofHom (algebraMap k (Sec q (f ⁻¹ᵁ W)))) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap B k))
  have e : f ⁻¹ᵁ W = f ⁻¹ᵁ W ⊓ q ⁻¹ᵁ ⊤ := by simp
  have u := isIso_pushoutSection_of_isAffineOpen H
    (show ⊤ ≤ g ⁻¹ᵁ ⊤ by simp [g]) (le_preimage_top p W) e
    (isAffineOpen_top _) (isAffineOpen_top _) hW
  have po := (isIso_pushoutSection_iff H _ _ e).mp u
  rw [Scheme.Hom.appLE_eq_app] at po
  refine po.of_iso (Scheme.ΓSpecIso (CommRingCat.of B)) (Iso.refl _)
    (Scheme.ΓSpecIso (CommRingCat.of k)) (Iso.refl _) ?_ ?_ ?_ ?_
  · change p.appLE ⊤ W _ ≫ 𝟙 _ = (Scheme.ΓSpecIso _).hom ≫ (Scheme.ΓSpecIso _).inv ≫ p.appLE ⊤ W _
    rw [Category.comp_id, Iso.hom_inv_id_assoc]
  · have h : g.appLE ⊤ ⊤ (by simp [g]) = g.appTop := g.appLE_eq_app
    exact (congrArg (· ≫ (Scheme.ΓSpecIso _).hom) h).trans
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap B k)))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change q.appLE ⊤ _ _ ≫ 𝟙 _ = (Scheme.ΓSpecIso _).hom ≫ (Scheme.ΓSpecIso _).inv ≫ q.appLE ⊤ _ _
    rw [Category.comp_id, Iso.hom_inv_id_assoc]

omit [Algebra B k] in
theorem baseMap_res {W O : X.Opens} (h : W ≤ O) (a : Sec s O) :
    secRes q (f.preimage_mono h) (baseMap s f q O a) =
      baseMap s f q W (secRes s h a) := by
  change (f.app O ≫ Z.presheaf.map (homOfLE (f.preimage_mono h)).op).hom a =
    (X.presheaf.map (homOfLE h).op ≫ f.app W).hom a
  rw [f.naturality]
  rfl

omit [Algebra B k] in
theorem kill_res [IsClosedImmersion f] {N : Type} [AddCommGroup N] [Module k N]
    {W O : X.Opens} (h : W ≤ O) (hO : IsAffineOpen O)
    (F : deRhamSec q (f ⁻¹ᵁ W) 1 →ₗ[k] N)
    (hF : ∀ x y : Sec s O, F (baseMap s f q W (secRes s h x) •
      d k (baseMap s f q W (secRes s h y))) = 0) :
    ∀ z, F (deRhamSecRes q (f.preimage_mono h) 1 z) = 0 := by
  apply kill_of_generators (F.comp (deRhamSecRes q (f.preimage_mono h) 1)).toAddMonoidHom
  have hsur : Function.Surjective (baseMap s f q O) := f.app_surjective O hO
  intro a b
  obtain ⟨x, rfl⟩ := hsur a
  obtain ⟨y, rfl⟩ := hsur b
  change F (deRhamMap (secRes q (f.preimage_mono h)) 1 _) = _
  rw [deRhamMap_smul, d_map, baseMap_res, baseMap_res]
  exact hF x y

end Sections

section TwoOpen
variable {k T : Type} [CommRing k] [AddCommGroup T] [Module k T]
  {Z : Scheme.{0}} [Z.IsSeparated] (q : Z ⟶ Spec (CommRingCat.of k))
  {V₀ Vinf : Z.Opens} (h₀ : IsAffineOpen V₀) (hi : IsAffineOpen Vinf)
  (hc : V₀ ⊔ Vinf = ⊤)

include h₀ hi hc in
/-- A quotient of overlap forms vanishing on the individual charts is
cyclic whenever the coherent first cohomology of the curve is cyclic. -/
theorem cyclic_of_residue (F : TwoOpenResidue q V₀ Vinf 1 T)
    (hF : Function.Surjective F.residue)
    (hgen : ∀ A : FinAffineCover Z, ∃ x : H_cech q A 1 1, ∀ y, ∃ c : k, c • x = y) :
    ∃ x : T, ∀ y, ∃ c : k, c • x = y := by
  let V : Bool → Z.Opens := fun i => if i then Vinf else V₀
  let A : FinAffineCover Z := {
    m := 2
    open_ := ![V₀, Vinf]
    isAffine i := by fin_cases i; exact h₀; exact hi
    covers := by
      apply top_unique
      rw [← hc]
      exact sup_le (le_iSup (fun i => ![V₀, Vinf] i) 0)
        (le_iSup (fun i => ![V₀, Vinf] i) 1) }
  let σ : Fin A.m → Bool := ![false, true]
  have hσ : ∀ i, A.open_ i ≤ V (σ i) := by
    change ∀ i : Fin 2, _ ≤ _
    intro i
    fin_cases i <;> exact le_rfl
  obtain ⟨x, hx⟩ := hgen A
  refine ⟨F.mapH h₀ hi A x, ?_⟩
  intro y
  obtain ⟨θ, rfl⟩ := hF y
  let l := liftOverlap V θ A.open_ σ hσ
  obtain ⟨c, hc⟩ := hx ((cechFormComplex q A 1).mkH 1 _ (overlapRow_closed V θ A.open_ σ hσ))
  exact ⟨c, by rw [← map_smul, hc]; exact F.mapH_mkH h₀ hi A _ _ l⟩

end TwoOpen

end CycleQ2IncidenceTimeTrace.Reduction
end

end

section

/-!
## The time differential on the incidence family

The first exact sequence for differential forms identifies the kernel
of passage to relative one-forms with the multiples of the time differential.
Wedging with it therefore descends to relative one-forms. The quotient by
the image of this wedge is generated by relative two-forms, which vanish
on smooth curve charts.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTimeTrace

open HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2IncidenceSupported (descendAlternatingPair)
open scoped TensorProduct

variable (R B A : Type) [CommRing R] [CommRing B] [CommRing A]
  [Algebra R B] [Algebra B A] [Algebra R A] [IsScalarTower R B A]
  (b : B) (hb : ∀ ω : Ω[B⁄R], ∃ z : B, z • D R B b = ω)

local notation "db" => D R A (algebraMap B A b)
local notation "π" => KaehlerDifferential.map R B A A

include hb in
private theorem kill_time_kernel {N : Type} [AddCommGroup N] [Module A N]
    (F : Ω[A⁄R] →ₗ[A] N) (hF : F (db) = 0)
    {x : Ω[A⁄R]} (hx : π x = 0) : F x = 0 := by
  obtain ⟨y, rfl⟩ := (exact_mapBaseChange_map R B A x).mp hx
  clear hx
  induction y using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | tmul a ω =>
    obtain ⟨z, rfl⟩ := hb ω
    rw [mapBaseChange_tmul, (KaehlerDifferential.map R R B A).map_smul, map_D,
      ← algebraMap_smul A z, map_smul, map_smul, hF, smul_zero, smul_zero]

private def timeLeft : Ω[A⁄R] →ₗ[A] deRhamModule R A 2 :=
  (exteriorPower.ιMulti A 2).toMultilinearMap.toLinearMap ![db, db] 1

omit [Algebra R B] [IsScalarTower R B A] in
private theorem timeLeft_apply (ω : Ω[A⁄R]) :
    timeLeft R B A b ω = exteriorPower.ιMulti A 2 ![db, ω] := by
  change exteriorPower.ιMulti A 2 (Function.update ![db, db] 1 ω) = _
  congr 1
  funext i
  fin_cases i <;> rfl

include hb in
private theorem timeLeft_ker : LinearMap.ker π ≤ LinearMap.ker (timeLeft R B A b) := by
  intro x hx
  apply kill_time_kernel R B A b hb _ _ (LinearMap.mem_ker.mp hx)
  rw [timeLeft_apply]
  exact (exteriorPower.ιMulti A 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

/-- Wedge a relative one-form with the time differential in the first slot. -/
def timeWedge : Ω[A⁄B] →ₗ[A] deRhamModule R A 2 :=
  LinearMap.liftOfSurjective (map_surjective R B A)
    ⟨timeLeft R B A b, timeLeft_ker R B A b hb⟩

theorem timeWedge_map (ω : Ω[A⁄R]) :
    timeWedge R B A b hb (π ω) = exteriorPower.ιMulti A 2 ![db, ω] := by
  rw [timeWedge, LinearMap.equivOfSurjective_apply, timeLeft_apply]

theorem timeWedge_D (a : A) :
    timeWedge R B A b hb (D B A a) = exteriorPower.ιMulti A 2 ![db, D R A a] := by
  simpa only [map_D, Algebra.algebraMap_self_apply] using timeWedge_map R B A b hb (D R A a)

private theorem slot_mem (v : Fin 2 → Ω[A⁄R]) (i : Fin 2) :
    exteriorPower.ιMulti A 2 (Function.update v i (db)) ∈
      LinearMap.range (timeWedge R B A b hb) := by
  fin_cases i
  · refine ⟨π (v 1), ?_⟩
    rw [timeWedge_map]
    congr 1
    funext j
    fin_cases j <;> rfl
  · refine ⟨-π (v 0), ?_⟩
    rw [map_neg, timeWedge_map]
    have e : Function.update v 1 (db) = ![db, v 0] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext j
      fin_cases j <;> rfl
    change _ = exteriorPower.ιMulti A 2 (Function.update v 1 (db))
    rw [e, (exteriorPower.ιMulti A 2).map_swap _ (show (0 : Fin 2) ≠ 1 by decide)]

/-- If there are no relative two-forms then time wedges span all two-forms. -/
theorem timeWedge_surjective (h : Subsingleton (deRhamModule B A 2)) :
    Function.Surjective (timeWedge R B A b hb) := by
  let Q := LinearMap.range (timeWedge R B A b hb)
  let F := Q.mkQ.compAlternatingMap (exteriorPower.ιMulti A 2)
  have hF (v : Fin 2 → Ω[A⁄R]) (i : Fin 2) (hi : π (v i) = 0) : F v = 0 := by
    let L := F.toMultilinearMap.toLinearMap v i
    have hL : L (db) = 0 :=
      (Submodule.Quotient.mk_eq_zero Q).mpr (slot_mem R B A b hb v i)
    have e := kill_time_kernel R B A b hb L hL hi
    change F (Function.update v i (v i)) = 0 at e
    rwa [Function.update_eq_self] at e
  obtain ⟨G, hG⟩ := descendAlternatingPair (S := A) Function.surjective_id
    π (map_surjective R B A) F hF
  apply LinearMap.range_eq_top.mp
  refine top_unique ?_
  rw [← exteriorPower.ιMulti_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  apply (Submodule.Quotient.mk_eq_zero Q).mp
  change F v = 0
  rw [← hG, ← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    h.elim (exteriorPower.ιMulti A 2 (π ∘ v)) 0, map_zero]

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.timeWedge_D
#print axioms CycleQ2IncidenceTimeTrace.timeWedge_surjective

end

section

/-!
## The marked fiber bounds reduction of the time cohomology

Let two affine opens cover the family. The overlap quotient defining
coherent first cohomology specializes to a quotient of the one-forms on
the reduced overlap. Its kernel contains regular forms from both charts,
so the reduced module is a quotient of coherent first cohomology of the
marked curve.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTimeTrace.Reduction

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedTimeCohomology (timeScalar)
open scoped TensorProduct KaehlerDifferential

variable {R B k M : Type} [CommRing R] [CommRing B] [CommRing k]
  [Algebra R B] [Algebra B k] [AddCommGroup M] [Module B M]
  {X Z : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R)) (p : X ⟶ Spec (CommRingCat.of B))
  (hp : p ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) = s)
  (f : Z ⟶ X) (q : Z ⟶ Spec (CommRingCat.of k))
  (H : IsPullback f q p (Spec.map (CommRingCat.ofHom (algebraMap B k))))
  (hs : Function.Surjective (algebraMap B k))
  (b : B) (hb : ∀ ω : Ω[B⁄R], ∃ z : B, z • KaehlerDifferential.D R B b = ω)

omit [Algebra R B] in
def timeSymbol {W : X.Opens} (a y : Sec s W) : deRhamSec s W 2 :=
  a • exteriorPower.ιMulti (Sec s W) 2
    ![KaehlerDifferential.D R (Sec s W) (timeScalar s p W b),
      KaehlerDifferential.D R (Sec s W) y]

omit [Algebra R B] in
theorem timeSymbol_res {W O : X.Opens} (h : W ≤ O) (a y : Sec s O) :
    deRhamSecRes s h 2 (timeSymbol s p b a y) =
      timeSymbol s p b (secRes s h a) (secRes s h y) := by
  have he : secRes s h (timeScalar s p O b) = timeScalar s p W b := (secRes p h).commutes b
  unfold timeSymbol deRhamSecRes
  rw [deRhamMap_smul, wedge_map, he]

include hp H hs hb in
theorem quotient_on_fiber [SmoothOfRelativeDimension 1 p] {W : X.Opens} (hW : IsAffineOpen W)
    (F : deRhamSec s W 2 →+ M) (hF : Function.Surjective F)
    (hlin : ∀ c x, F (timeScalar s p W c • x) = c • F x) :
    ∃ G : deRhamSec q (f ⁻¹ᵁ W) 1 →ₗ[k] k ⊗[B] M, Function.Surjective G ∧
      ∀ x y : Sec s W, G (baseMap s f q W x • d k (baseMap s f q W y)) =
        1 ⊗ₜ[B] F (timeSymbol s p b x y) := by
  let := (timeScalar s p W).toAlgebra
  let : IsScalarTower R B (Sec s W) := by
    subst s
    exact IsScalarTower.of_algebraMap_eq'
      (CycleQ2RelativeCoefficientQuotient.section_scalars (algebraMap R B) p W)
  have h₂ : Subsingleton (deRhamModule B (Sec s W) 2) :=
    CycleQ2FilteredCup.affine_forms_vanish p (show 1 < 2 by decide) hW
  let T := timeWedge R B (Sec s W) b hb
  let L : Ω[Sec s W⁄B] →ₗ[B] M := {
    toFun := fun z => F (T z)
    map_add' := by intro x y; rw [map_add, map_add]
    map_smul' := by
      intro c x
      rw [← IsScalarTower.algebraMap_smul (Sec s W) c x, T.map_smul]
      exact hlin _ _ }
  have hL : Function.Surjective L :=
    hF.comp (timeWedge_surjective R B (Sec s W) b hb h₂)
  obtain ⟨G, hG, h⟩ := fiber_evaluation (baseMap s f q W) (affine_pushout s p f q H hW) L hL hs
  refine ⟨G, hG, fun x y => ?_⟩
  rw [h]
  change 1 ⊗ₜ[B] F (T (x • KaehlerDifferential.D B (Sec s W) y)) = _
  rw [T.map_smul, timeWedge_D]
  rfl

omit [Algebra R B] [Algebra B k] in
theorem quotient_regular [IsClosedImmersion f] {W O : X.Opens} (h : W ≤ O) (hO : IsAffineOpen O)
    {N : Type} [AddCommGroup N] [Module k N]
    (G : deRhamSec q (f ⁻¹ᵁ W) 1 →ₗ[k] N)
    (F : deRhamSec s W 2 →+ N)
    (hG : ∀ x y : Sec s W, G (baseMap s f q W x • d k (baseMap s f q W y)) =
      F (timeSymbol s p b x y))
    (hF : ∀ x, F (deRhamSecRes s h 2 x) = 0) :
    ∀ z, G (deRhamSecRes q (f.preimage_mono h) 1 z) = 0 := by
  apply kill_res s f q h hO G
  intro x y
  rw [hG, ← timeSymbol_res, hF]

variable [X.IsSeparated] [Z.IsSeparated] [SmoothOfRelativeDimension 1 p]
  (U₀ Uinf : X.Opens) (h₀ : IsAffineOpen U₀) (hi : IsAffineOpen Uinf)
  (hc : U₀ ⊔ Uinf = ⊤)

include hp H hs hb h₀ hi hc in
theorem cyclic_on_fiber
    (F : deRhamSec s (U₀ ⊓ Uinf) 2 →+ M) (hF : Function.Surjective F)
    (hlin : ∀ c x, F (timeScalar s p (U₀ ⊓ Uinf) c • x) = c • F x)
    (hF₀ : ∀ x, F (deRhamSecRes s inf_le_left 2 x) = 0)
    (hFi : ∀ x, F (deRhamSecRes s inf_le_right 2 x) = 0)
    (hgen : ∀ A : FinAffineCover Z, ∃ x : H_cech q A 1 1, ∀ y, ∃ c : k, c • x = y) :
    ∃ x : k ⊗[B] M, ∀ y, ∃ c : k, c • x = y := by
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap B k))) :=
    IsClosedImmersion.spec_of_surjective _ hs
  let : IsClosedImmersion f := MorphismProperty.of_isPullback H.flip inferInstance
  obtain ⟨G, hG, he⟩ := quotient_on_fiber s p hp f q H hs b hb (h₀.inf hi) F hF hlin
  let l := ((TensorProduct.mk B k M) 1).toAddMonoidHom.comp F
  have h₀' := quotient_regular s p f q b (inf_le_left (b := Uinf)) h₀ G l he
    (fun x => by change 1 ⊗ₜ[B] F _ = _; rw [hF₀, TensorProduct.tmul_zero])
  have hi' := quotient_regular s p f q b (inf_le_right (a := U₀)) hi G l he
    (fun x => by change 1 ⊗ₜ[B] F _ = _; rw [hFi, TensorProduct.tmul_zero])
  have hc' : f ⁻¹ᵁ U₀ ⊔ f ⁻¹ᵁ Uinf = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hc, Scheme.Hom.preimage_top]
  exact cyclic_of_residue q (h₀.preimage f) (hi.preimage f) hc' ⟨G, h₀', hi'⟩ hG hgen

end CycleQ2IncidenceTimeTrace.Reduction
end

#print axioms CycleQ2IncidenceTimeTrace.Reduction.cyclic_on_fiber

end

section

/-!
## The dimension bound on the marked time fiber

The first coherent row over the local time ring is a quotient of the
two-chart overlap. After reduction, wedging with a time differential
expresses this quotient in terms of one-forms on the actual marked curve.
The adjunction trace bounds its dimension by one.
-/

set_option autoImplicit false

namespace CycleQ2IncidenceTimeTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceTimeCurve (SexticRing)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2SpecializedProjectiveCurve (specializedCurveToBase)
open CycleQ2SeedSectionCurveRows (seed)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2IncidenceBoundaryProjection (U₀ Uinf affine_zero affine_infty cover_eq)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2ProjectiveLineStructure (structureMap)
open CycleQ2IncidenceTimeFinite (edge_surjection)
open CycleQ2IncidenceMarkedCohomology (curve_separated exists_generator_of_independent)
open IsLocalRing (ResidueField)
open scoped TensorProduct KaehlerDifferential

variable (t : Fin 3 → ℂ) (reg : ∀ i, ChartRegular t i) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))

include reg ht hs in
/-- When the differentials of the time chart are generated by one exact form,
the reduction of the coherent row is generated by at most one class.
On the time stalk the required generator is supplied by `rawTime_generator`. -/
theorem marked_finrank_of_generator {B : Type} [CommRing B] [IsLocalRing B] [Algebra ℂ B]
    (a : Spec (CommRingCat.of B) ⟶ Time toRaw V) (v : B →+* DualNumber ℂ)
    (hv : Spec.map (CommRingCat.ofHom v) ≫ a = tangent V hV)
    (hΩ : letI := (rawTime V a).toAlgebra
          ∃ b : B, ∀ ω : Ω[B⁄SexticRing], ∃ z : B, z • KaehlerDifferential.D SexticRing B b = ω)
    [Module.Finite B ((coherentRow t V a).H 1)]
    (π : family t V a ⟶ pullback (specBase ℂ B) (structureMap ℂ)) [IsFinite π] :
    Module.finrank (ResidueField B) (ResidueField B ⊗[B] (coherentRow t V a).H 1) ≤ 1 := by
  let : Algebra SexticRing B := (rawTime V a).toAlgebra
  let : Algebra B ℂ := (residue v).toAlgebra
  have := family_separated t V a
  have := curve_separated t
  have : SmoothOfRelativeDimension 1 (overTime t V a) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback a (curveMap toRaw V t)).flip hs
  let A : FinAffineCover (family t V a) :=
    ⟨16, grad t V a, grad_affine t V a, grad_cover t V hV a v hv⟩
  let s := specBase ℂ B
  have h₀ := affine_zero s π
  have hi := affine_infty s π
  have hc := cover_eq s π
  obtain ⟨F, hF, hlin, hF₀, hFi⟩ := edge_surjection (overCoefficients t V a) (overTime t V a)
    (U₀ s π) (Uinf s π) h₀ hi hc A 2
  have surj : Function.Surjective (algebraMap B ℂ) := residue_surjective V hV a v hv
  obtain ⟨b, hb⟩ := hΩ
  exact residue_finrank_le_one (k := ℂ) surj
    (Reduction.cyclic_on_fiber (overCoefficients t V a) (overTime t V a) (rawTime_over t V a)
      (seedLift t V hV a v hv) (specializedCurveToBase seed t) (seedLift_isPullback t V hV a v hv)
      surj b hb (U₀ s π) (Uinf s π) h₀ hi hc F hF hlin hF₀ hFi
      (exists_generator_of_independent t reg ht))

end CycleQ2IncidenceTimeTrace

#print axioms CycleQ2IncidenceTimeTrace.marked_finrank_of_generator

end

section

/-!
## Finiteness and reduction on the marked time stalk

A single finite pencil on the local family computes both the coherent
row and its reduction at the marked point. The integral neighborhood
through the tangent supplies the domain property of the local ring.
-/

set_option autoImplicit false

namespace CycleQ2IncidenceTimeTrace

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap timeMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw MonicRing)
open CycleQ2MarkedParameterSpread (marked tangent exists_compatible)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2AffineResidueEvaluation (specBase)
open IsLocalRing (ResidueField)
open CycleQ2IncidenceTimeCurve (SexticRing)
open scoped TensorProduct KaehlerDifferential

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

private abbrev markedStalk : Type := (Time toRaw V).presheaf.stalk (marked V hV)
local notation "Bₓ" => markedStalk V hV
local notation "aₓ" => Scheme.fromSpecStalk (Time toRaw V) (marked V hV)

/-- Locality of the stalk used for residue base change. -/
theorem marked_stalk_local : IsLocalRing (Bₓ) :=
  inferInstanceAs (IsLocalRing ((Time toRaw V).presheaf.stalk (marked V hV)))

/-- The local ring of the marked time scheme is a domain. -/
theorem marked_stalk_domain : IsDomain (Bₓ) := by
  obtain ⟨U, _, _, hx, hI, _⟩ := exists_compatible V hV ⊤ trivial
  let u : U.toScheme := ⟨marked V hV, hx⟩
  let f := U.ι.stalkMap u
  exact (ConcreteCategory.bijective_of_isIso f).injective.isDomain f.hom

/-- The cohomology of the local time family is finite in degree one and
its reduction needs at most one generator. -/
abbrev MarkedStalkProperties {B : Type} [CommRing B] [IsLocalRing B]
    (a : Spec (CommRingCat.of B) ⟶ Time toRaw V) :=
  IsDomain B ∧ NoetherianSpace (family t V a) ∧
    Module.Finite B ((coherentRow t V a).H 1) ∧
    Module.finrank (ResidueField B) (ResidueField B ⊗[B] (coherentRow t V a).H 1) ≤ 1

include ht in
private theorem properties_of_generator (reg : ∀ i, ChartRegular t i)
    (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
    {B : Type} [CommRing B] [IsLocalRing B] (a : Spec (CommRingCat.of B) ⟶ Time toRaw V)
    (v : B →+* DualNumber ℂ) (hv : Spec.map (CommRingCat.ofHom v) ≫ a = tangent V hV)
    (hd : IsDomain B) (hn : NoetherianSpace (family t V a))
    (hf : letI := (rawTime V a).toAlgebra; Module.Finite B Ω[B⁄SexticRing])
    (hΩ : letI := (rawTime V a).toAlgebra
          ∃ b : B, ∀ ω : Ω[B⁄SexticRing], ∃ z : B, z • KaehlerDifferential.D SexticRing B b = ω) :
    MarkedStalkProperties t V a := by
  let s := a ≫ timeMap toRaw V ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ MonicRing))
  let : Algebra ℂ B := (Spec.preimage s).hom.toAlgebra
  have he : specBase ℂ B = s := Spec.map_preimage s
  obtain ⟨π, h, hπ⟩ := exists_time_pencil t V hs a he
  have hfin := coherentRow_finite t V hV a v hv hf π hπ
  exact ⟨hd, hn, hfin, marked_finrank_of_generator t reg ht V hV hs a v hv hΩ π⟩

include ht in
/-- All the local finiteness and dimension hypotheses for detecting the
marked column on the generic fiber, with the original time stalk as base. -/
theorem marked_stalk_properties (reg : ∀ i, ChartRegular t i)
    (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
    (v : (Bₓ) →+* DualNumber ℂ) (hv : Spec.map (CommRingCat.ofHom v) ≫ (aₓ) = tangent V hV) :
    @MarkedStalkProperties t V (Bₓ) _ (marked_stalk_local V hV) (aₓ) :=
  @properties_of_generator t ht V hV reg hs (Bₓ) _ (marked_stalk_local V hV)
    (aₓ) v hv (marked_stalk_domain V hV) (family_stalk_noetherian t V (marked V hV))
    (rawTime_finite V (marked V hV)) (rawTime_generator V (marked V hV))

end CycleQ2IncidenceTimeTrace

#print axioms CycleQ2IncidenceTimeTrace.marked_stalk_properties

end
