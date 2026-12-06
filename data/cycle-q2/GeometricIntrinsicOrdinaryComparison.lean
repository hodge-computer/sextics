import Proposal.GeometricAffineExteriorAcyclicity
import Proposal.GeometricOrdinaryCechComparison
import Proposal.GeometricMarkedFundamentalClass
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# The intrinsic comparison for the ordinary image of the marked class

The natural section map sends the shared de Rham complex to the intrinsic complex.
It is an affine quasi-isomorphism. The resulting ordinary class restricts to zero on
every open disjoint from the support of the specified derived class.

Prepared for fqlx with OpenAI ChatGPT assistance.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace CycleQ2SharedIntrinsic

open HodgeComputer.CechDeRham CategoryTheory AlgebraicGeometry Opposite
open CycleQ2ExactFrameThreeDeRham
open CycleQ2GeometricExteriorSheaf
open CycleQ2SmoothRelativeFrames

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

private theorem shared_wedge (φ : A →ₐ[K] B) (n : ℕ) (v : Fin n → KaehlerDifferential K A) :
    deRhamAlgMap φ (ExteriorAlgebra.ιMulti A n v) =
      ExteriorAlgebra.ιMulti B n (fun i => kaehlerMap φ (v i)) := by
  induction n with
  | zero => simp [ExteriorAlgebra.ιMulti_apply]
  | succ n ih =>
    have succ_wedge {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
        (w : Fin (n + 1) → M) :
        ExteriorAlgebra.ιMulti R (n + 1) w =
          ExteriorAlgebra.ι R (w 0) * ExteriorAlgebra.ιMulti R n (Fin.tail w) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    rw [succ_wedge, succ_wedge, map_mul, deRhamAlgMap_ι, ih]
    rfl

/-- The two ordinary pullbacks agree on the entire exterior power. -/
theorem exteriorPullback_eq (φ : A →ₐ[K] B) (n : ℕ) (ω : deRhamModule K A n) :
    exteriorPullback φ n ω = deRhamMap φ n ω := by
  have hx : ω ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [exteriorPullback, exteriorMap_wedge]
    apply Subtype.ext
    exact (shared_wedge φ n v).symm
  | zero => exact ((exteriorPullback φ n).map_zero).trans (deRhamMap φ n).map_zero.symm
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx =>
    rw [LinearMap.map_smulₛₗ, deRhamMap_smul, hx]
    rfl

end CycleQ2SharedIntrinsic
end

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace CycleQ2SharedExteriorSymbols

open HodgeComputer.CechDeRham
open scoped KaehlerDifferential

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

private theorem wedge_succ (n : ℕ) (v : Fin (n+1) → Ω[A⁄K]) :
    ExteriorAlgebra.ιMulti A (n+1) v =
      ExteriorAlgebra.ι A (v 0) * ExteriorAlgebra.ιMulti A n (Fin.tail v) := by
  simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]

private theorem diff_exact_wedge (n : ℕ) (a : Fin n → A) :
    deRhamTotalDiff K A (ExteriorAlgebra.ιMulti A n (KaehlerDifferential.D K A ∘ a)) = 0 := by
  induction n with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil]
    rw [← (algebraMap A (DeRhamAlg K A)).map_one, deRhamTotalDiff_algebraMap,
      Derivation.map_one_eq_zero, map_zero]
  | succ n ih =>
    rw [wedge_succ, deRhamTotalDiff_mul]
    change deRhamTotalDiff K A (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (a 0))) * _ +
      _ * deRhamTotalDiff K A (ExteriorAlgebra.ιMulti A n (KaehlerDifferential.D K A ∘ Fin.tail a)) = 0
    rw [deRhamTotalDiff_ι_D, ih, zero_mul, mul_zero, add_zero]

theorem diff_exact_symbol (n : ℕ) (c : A) (a : Fin n → A) :
    deRhamDiff K A n (c • exteriorPower.ιMulti A n (KaehlerDifferential.D K A ∘ a)) =
      exteriorPower.ιMulti A (n+1) (KaehlerDifferential.D K A ∘ Matrix.vecCons c a) := by
  apply Subtype.ext
  change deRhamTotalDiff K A (c • ExteriorAlgebra.ιMulti A n _) =
    ExteriorAlgebra.ιMulti A (n+1) _
  rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, diff_exact_wedge,
    mul_zero, add_zero, wedge_succ]
  rfl

/-- The additive derivative on sections agrees on all forms once it agrees on exact symbols. -/
theorem diff_of_exact_symbols {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (n : ℕ) (ρ : deRhamModule K A n →+ M) (σ : deRhamModule K A (n+1) →+ N)
    (d : M →+ N) (hd : ∀ (c : A) (a : Fin n → A),
      d (ρ (c • exteriorPower.ιMulti A n (KaehlerDifferential.D K A ∘ a))) =
      σ (exteriorPower.ιMulti A (n+1) (KaehlerDifferential.D K A ∘ Matrix.vecCons c a)))
    (ω : deRhamModule K A n) :
    d (ρ ω) = σ (deRhamDiff K A n ω) := by
  have hω : ω ∈ Submodule.span A (exteriorPower.ιMulti A n ''
      {m : Fin n → Ω[A⁄K] | Set.range m ⊆ Set.range (KaehlerDifferential.D K A)}) := by
    rw [exteriorPower.ιMulti_span_of_span A n _ (KaehlerDifferential.span_range_derivation K A)]
    trivial
  suffices H : ∀ c : A, d (ρ (c • ω)) = σ (deRhamDiff K A n (c • ω)) by simpa using H 1
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    choose a ha using fun j : Fin n => hm (Set.mem_range_self j)
    have h : m = KaehlerDifferential.D K A ∘ a := funext fun j => (ha j).symm
    intro c
    rw [h, diff_exact_symbol, hd]
  | zero =>
    intro c
    simp
  | add x y _ _ hx hy =>
    intro c
    simp only [smul_add, map_add, hx, hy]
  | smul r x _ hx =>
    intro c
    simpa only [smul_smul] using hx (c * r)

end CycleQ2SharedExteriorSymbols

end

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite

namespace CycleQ2SharedIntrinsic
variable {X : Scheme.{0}}

/-- Every nonnegative term of the original integer extension is the original term sheaf. -/
def natTerm (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ) (p : ℕ) :
    (J.extend (ComplexShape.embeddingUpIntGE 0)).X (p : ℤ) ≅ J.X p :=
  J.extendXIso (ComplexShape.embeddingUpIntGE 0) (Int.zero_add _)

theorem natTerm_d (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ) (p : ℕ) :
    (natTerm J p).inv ≫ (J.extend (ComplexShape.embeddingUpIntGE 0)).d p (↑(p+1) : ℤ) =
      J.d p (p+1) ≫ (natTerm J (p+1)).inv := by
  rw [J.extend_d_eq (ComplexShape.embeddingUpIntGE 0) (Int.zero_add _) (Int.zero_add _)]
  simp only [natTerm, Iso.inv_hom_id_assoc]

end CycleQ2SharedIntrinsic
namespace CycleQ2SharedIntrinsic

open CategoryTheory AlgebraicGeometry Opposite HodgeComputer.CechDeRham

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
  (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ)

variable (s : ∀ (U : X.Opens) (n : ℕ), deRhamSec f U n →+ (J.X n).obj.obj (op U))
  (hd : ∀ U p x, (J.d p (p+1)).hom.app (op U) (s U p x) =
    s U (p+1) (deRhamDiff k (Sec f U) p x))
  (hr : ∀ {V W : X.Opens} (h : V ≤ W) p x,
    (J.X p).obj.map (homOfLE h).op (s W p x) = s V p (deRhamSecRes f h p x))

private def extendedSection (U : X.Opens) (p : ℕ) :
    ((SectionData.differentialFormsInt f).obj U p) →ₗ[ℤ]
      (SectionData.ofSheafComplex (J.extend (ComplexShape.embeddingUpIntGE 0))).obj U p :=
  (((natTerm J p).inv.hom.app (op U)).hom.comp (s U p)).toIntLinearMap

include hd in
private theorem extendedSection_d (U : X.Opens) (p : ℕ) (x : deRhamSec f U p) :
    (SectionData.ofSheafComplex (J.extend (ComplexShape.embeddingUpIntGE 0))).d U p
      (extendedSection f J s U p x) =
    extendedSection f J s U (p+1) ((SectionData.differentialFormsInt f).d U p x) := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun l => l.hom.app (op U)) (natTerm_d J p)) (s U p x)
  change _ = ((natTerm J (p+1)).inv.hom.app (op U)) (s U (p+1) (deRhamDiff k (Sec f U) p x))
  rw [← hd]
  exact h

include hr in
private theorem extendedSection_res {V W : X.Opens} (h : V ≤ W) (p : ℕ) (x : deRhamSec f W p) :
    (SectionData.ofSheafComplex (J.extend (ComplexShape.embeddingUpIntGE 0))).res h p
      (extendedSection f J s W p x) =
    extendedSection f J s V p ((SectionData.differentialFormsInt f).res h p x) := by
  change ((J.extend (ComplexShape.embeddingUpIntGE 0)).X (Int.ofNat p)).obj.map _
    ((natTerm J p).inv.hom.app (op W) (s W p x)) =
      (natTerm J p).inv.hom.app (op V) (s V p (deRhamSecRes f h p x))
  rw [← hr]
  exact ((natTerm J p).inv.hom.naturality_apply (homOfLE h).op (s W p x)).symm

include hd hr in
/-- The section comparison as an integer-linear morphism of the actual two coefficient systems. -/
def extendedMorphism : SectionData.Morphism (SectionData.differentialFormsInt f)
    (SectionData.ofSheafComplex (J.extend (ComplexShape.embeddingUpIntGE 0))) :=
  SectionData.mkMorphism (extendedSection f J s) (extendedSection_d f J s hd)
    (fun h p x => extendedSection_res f J s hr h p x)

/-- On an affine open this section map induces an isomorphism on cohomology. -/
theorem extendedMorphism_qis (U : X.Opens) (hAff : ∀ p, Function.Bijective (s U p)) :
    ((extendedMorphism f J s hd hr).app U).IsQuasiIso := by
  apply SectionData.mkMorphism_qis
  intro p
  let e := ((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat).mapIso
    (natTerm J p)).app (op U)
  exact (ConcreteCategory.bijective_of_isIso e.inv).comp (hAff p)

end CycleQ2SharedIntrinsic

end

noncomputable section
namespace CycleQ2NativeCarrierTransport
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham Opposite
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2IntrinsicOrdinaryExterior (toSheaf)
open CycleQ2IntrinsicDeRhamSheaves (sheafForms)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of k)) (r n : ℕ) [SmoothOfRelativeDimension r f]

def canonicalRingEquiv (U : X.Opens) :
    letI : Algebra k Γ(X,U) := (sectionCoefficients f U).toAlgebra
    Sec f U ≃ₐ[k] Γ(X,U) := by
  letI : Algebra k Γ(X,U) := (sectionCoefficients f U).toAlgebra
  exact AlgEquiv.ofRingEquiv (f := secToΓ f U) (fun _ => rfl)

def lift (U : X.Opens) : deRhamSec f U n →+
    (CycleQ2IntrinsicOrdinaryExterior.forms f n).obj (op U) := by
  letI : Algebra k Γ(X,U) := (sectionCoefficients f U).toAlgebra
  exact (deRhamMap (A := Sec f U) (B := Γ(X,U)) (canonicalRingEquiv f U).toAlgHom n).toAddMonoidHom

def sectionMap (U : X.Opens) :
    deRhamSec f U n →+ (sheafForms f r n).obj.obj (op U) :=
  ((toSheaf f r n).app (op U)).hom.comp (lift f n U)

end CycleQ2NativeCarrierTransport
end

noncomputable section
namespace CycleQ2NativeCarrierTransport

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham Opposite
open CycleQ2IntrinsicOrdinaryExterior (forms toSheaf)
open CycleQ2IntrinsicDeRhamSheaves (sheafForms)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of k))

theorem lift_restrict {V W : X.Opens} (h : V ≤ W) (n : ℕ) (x : deRhamSec f W n) :
    (forms f n).map (homOfLE h).op (lift f n W x) = lift f n V (deRhamSecRes f h n x) := by
  letI : Algebra k Γ(X,W) := (sectionCoefficients f W).toAlgebra
  letI : Algebra k Γ(X,V) := (sectionCoefficients f V).toAlgebra
  let w : Sec f W →ₐ[k] Γ(X,W) := (canonicalRingEquiv f W).toAlgHom
  let v : Sec f V →ₐ[k] Γ(X,V) := (canonicalRingEquiv f V).toAlgHom
  let ρ := restrict f h
  let σ := secRes f h
  have hs : ρ.comp w = v.comp σ := by ext a; rfl
  have h₁ := LinearMap.congr_fun (deRhamMap_comp ρ w n) x
  have h₂ := LinearMap.congr_fun (deRhamMap_comp v σ n) x
  change exteriorPullback ρ n (deRhamMap w n x) = deRhamMap v n (deRhamMap σ n x)
  exact (CycleQ2SharedIntrinsic.exteriorPullback_eq ρ n _).trans
    (h₁.symm.trans ((congrArg (fun g : Sec f W →ₐ[k] Γ(X,V) => deRhamMap g n x) hs).trans h₂))

variable (r : ℕ) [SmoothOfRelativeDimension r f]

theorem sectionMap_restrict {V W : X.Opens} (h : V ≤ W) (n : ℕ) (x : deRhamSec f W n) :
    (sheafForms f r n).obj.map (homOfLE h).op (sectionMap f r n W x) =
      sectionMap f r n V (deRhamSecRes f h n x) := by
  exact ((toSheaf f r n).naturality_apply (homOfLE h).op (lift f n W x)).symm.trans
    (congrArg ((toSheaf f r n).app (op V)) (lift_restrict f h n x))

end CycleQ2NativeCarrierTransport
end

noncomputable section
namespace CycleQ2NativeCarrierTransport
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham Opposite
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2IntrinsicOrdinaryExterior (toSheaf)
open CycleQ2IntrinsicDeRhamSheaves (sheafForms differential)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of k)) (r n : ℕ) [SmoothOfRelativeDimension r f]

private theorem section_natural_d (U : X.Opens) :
    letI : Algebra k Γ(X,U) := (sectionCoefficients f U).toAlgebra
    ∀ ω : deRhamModule k Γ(X,U) n, (differential f r n).hom.app (op U)
      ((toSheaf f r n).app (op U) ω) =
      (toSheaf f r (n+1)).app (op U) (deRhamDiff k Γ(X,U) n ω) := by
  letI : Algebra k Γ(X,U) := (sectionCoefficients f U).toAlgebra
  exact CycleQ2SharedExteriorSymbols.diff_of_exact_symbols (K := k) (A := Γ(X,U))
    (M := (sheafForms f r n).obj.obj (op U)) (N := (sheafForms f r (n+1)).obj.obj (op U))
    n ((toSheaf f r n).app (op U)).hom ((toSheaf f r (n+1)).app (op U)).hom
    ((differential f r n).hom.app (op U)).hom
    (CycleQ2IntrinsicOrdinaryExterior.differential_exact_symbol f r U n)

private theorem map_d {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (n : ℕ) (x : deRhamModule K A n) :
    deRhamDiff K B n (deRhamMap e.toAlgHom n x) =
      deRhamMap e.toAlgHom (n+1) (deRhamDiff K A n x) := (deRhamMap_diff e.toAlgHom n x).symm

theorem sectionMap_diff (U : X.Opens) (ω : deRhamSec f U n) :
    (differential f r n).hom.app (op U) (sectionMap f r n U ω) =
      sectionMap f r (n+1) U (deRhamDiff k (Sec f U) n ω) := by
  refine (section_natural_d f r n U (lift f n U ω)).trans ?_
  exact congrArg (fun z : (CycleQ2IntrinsicOrdinaryExterior.forms f (n+1)).obj (op U) =>
    (toSheaf f r (n+1)).app (op U) z) (@map_d k (Sec f U) Γ(X,U) inferInstance
      (Sec.commRing f U) inferInstance (Sec.algebra f U) (sectionCoefficients f U).toAlgebra
      (canonicalRingEquiv f U) n ω)

private def exteriorEquiv {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) :
    deRhamModule K A p ≃+ deRhamModule K B p where
  toFun := deRhamMap e.toAlgHom p
  invFun := deRhamMap e.symm.toAlgHom p
  left_inv ω := by
    change ((deRhamMap e.symm.toAlgHom p).comp (deRhamMap e.toAlgHom p)) ω = ω
    rw [← deRhamMap_comp, AlgEquiv.symm_comp, deRhamMap_id]
    rfl
  right_inv ω := by
    change ((deRhamMap e.toAlgHom p).comp (deRhamMap e.symm.toAlgHom p)) ω = ω
    rw [← deRhamMap_comp, AlgEquiv.comp_symm, deRhamMap_id]
    rfl
  map_add' := (deRhamMap e.toAlgHom p).map_add

theorem sectionMap_bijective {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (sectionMap f r n U) := by
  exact (CycleQ2IntrinsicOrdinaryExterior.toSheaf_bijective f r n hU).comp
    (@exteriorEquiv k (Sec f U) Γ(X,U) inferInstance (Sec.commRing f U) inferInstance
      (Sec.algebra f U) (sectionCoefficients f U).toAlgebra (canonicalRingEquiv f U) n).bijective

end CycleQ2NativeCarrierTransport
end

noncomputable section
namespace CycleQ2SharedIntrinsic

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2NativeCarrierTransport (sectionMap sectionMap_diff sectionMap_bijective sectionMap_restrict)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRham relativeDeRhamInt)
variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k)) (r : ℕ) [SmoothOfRelativeDimension r f]

private theorem sectionMap_native_d (p : ℕ) (U : X.Opens) (ω : deRhamSec f U p) :
    ((relativeDeRham f r).d p (p+1)).hom.app (Opposite.op U) (sectionMap f r p U ω) =
      sectionMap f r (p+1) U (deRhamDiff k (Sec f U) p ω) := by
  have h : (relativeDeRham f r).d p (p+1) = CycleQ2IntrinsicDeRhamSheaves.differential f r p :=
    CochainComplex.of_d _ _ p
  rw [h]
  exact sectionMap_diff f r p U ω

def nativeSectionMorphism : SectionData.Morphism (SectionData.differentialFormsInt f)
    (SectionData.ofSheafComplex (relativeDeRhamInt f r)) :=
  extendedMorphism f (relativeDeRham f r) (fun U n => sectionMap f r n U)
    (fun U n x => sectionMap_native_d f r n U x)
    (fun h n x => sectionMap_restrict f r h n x)

theorem nativeSectionMorphism_qis {U : X.Opens} (hU : IsAffineOpen U) :
    ((nativeSectionMorphism f r).app U).IsQuasiIso :=
  extendedMorphism_qis f (relativeDeRham f r) (fun V n => sectionMap f r n V)
    (fun V n x => sectionMap_native_d f r n V x)
    (fun h n x => sectionMap_restrict f r h n x) U
    (fun p => sectionMap_bijective f r p hU)

end CycleQ2SharedIntrinsic
end

noncomputable section
namespace CycleQ2SharedIntrinsic

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRham relativeDeRhamInt)
open CycleQ2InjectiveCech (AbSheaf freeOpen freeOpenMap)
open CycleQ2ClosedGraphSupport (support complement)

attribute [local instance] HasExt.standard HasDerivedCategory.standard

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [X.IsSeparated]
  (f : X ⟶ Spec (CommRingCat.of k))

omit [X.IsSeparated] in
private theorem relativeBound (r : ℕ) [SmoothOfRelativeDimension r f] : (relativeDeRhamInt f r).IsStrictlyGE 0 :=
  ⟨fun n hn => (relativeDeRham f r).isZero_extend_X (ComplexShape.embeddingUpIntGE 0) n hn⟩

private abbrev intrinsicResolution (r : ℕ) [SmoothOfRelativeDimension r f] :=
  @CycleQ2MarkedOrdinaryComparison.sectionResolution X (relativeDeRhamInt f r) (relativeBound f r)

/-- The comparison determined by the intrinsic section map and its chosen
injective resolution in the specified relative dimension and cohomology degree. -/
def ordinaryEquiv (r : ℕ) [SmoothOfRelativeDimension r f] (cov : Nonempty (FinAffineCover X))
    (n : ℤ) : H_dR f cov n ≃+
    ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen ⊤) ⟶
      (DerivedCategory.Q.obj (relativeDeRhamInt f r))⟦n⟧) :=
  @CycleQ2MarkedOrdinaryComparison.resolvedEquiv k _ X _ f (relativeDeRhamInt f r) (relativeBound f r)
    (intrinsicResolution f r)
    (nativeSectionMorphism f r) (fun _ hU => nativeSectionMorphism_qis f r hU)
    (fun _ hU i => CycleQ2AffineExteriorComparison.term_acyclic f r hU i) cov n

variable [SmoothOfRelativeDimension 4 f] {S : Scheme.{0}} (i : S ⟶ X) [IsClosedImmersion i]

/-- The shared ordinary class of the specified derived class with support. -/
def ordinaryImage (cov : Nonempty (FinAffineCover X))
    (z : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj
      (support i ⊤) ⟶ (DerivedCategory.Q.obj (relativeDeRhamInt f 4))⟦(4 : ℤ)⟧) : H_dR f cov 4 :=
  (ordinaryEquiv f 4 cov 4).symm ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
    (CycleQ2SupportMV.π (complement i) ⊤) ≫ z)

theorem ordinaryImage_restrict_zero (cov : Nonempty (FinAffineCover X))
    (z : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj
      (support i ⊤) ⟶ (DerivedCategory.Q.obj (relativeDeRhamInt f 4))⟦(4 : ℤ)⟧)
    {Y : Scheme.{0}} [Y.IsSeparated] (j : Y ⟶ X) [IsOpenImmersion j]
    (covY : Nonempty (FinAffineCover Y)) (hoff : j.opensRange ≤ complement i) :
    H_dR_pullback (f := j) (sY := f) rfl covY cov 4 (ordinaryImage f i cov z) = 0 :=
  @CycleQ2MarkedOrdinaryComparison.resolvedEquiv_restrict_zero k _ X _ f (relativeDeRhamInt f 4)
    (relativeBound f 4) (intrinsicResolution f 4)
    (nativeSectionMorphism f 4) (fun _ hU => nativeSectionMorphism_qis f 4 hU)
    (fun _ hU n => CycleQ2AffineExteriorComparison.term_acyclic f 4 hU n) cov 4 Y _ j _ covY
    ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
      (CycleQ2SupportMV.π (complement i) ⊤) ≫ z)
    (CycleQ2MarkedFunctionPoint.forget_off i j.opensRange hoff z)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On an original ordered equation chart in the normalization open, the restriction
of the finite-cover representative is the ordinary image of the ordered local class. -/
theorem ordinaryImage_on_equation_chart (cov : Nonempty (FinAffineCover X))
    (z : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj
      (support i ⊤) ⟶ (DerivedCategory.Q.obj (relativeDeRhamInt f 4))⟦(4 : ℤ)⟧)
    (O : X.Opens) (hnorm : CycleQ2MarkedOpenGysin.Normalized f i O
      (CycleQ2NoetherianSupport.res (complement i) (show O ≤ ⊤ from le_top) z))
    (A : CycleQ2SmoothSurfaceGysin.Chart f i) (hA : A.U.1 ≤ O) :
    @CycleQ2MarkedOrdinaryComparison.affineEquiv k _ X _ f (relativeDeRhamInt f 4)
        (relativeBound f 4) (intrinsicResolution f 4)
        (nativeSectionMorphism f 4) (fun _ hU => nativeSectionMorphism_qis f 4 hU)
        (fun _ hU n => CycleQ2AffineExteriorComparison.term_acyclic f 4 hU n) cov 4 A.U
        (CycleQ2MarkedOrdinaryComparison.restrictToAffine f cov 4 A.U (ordinaryImage f i cov z)) =
      (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
        (CycleQ2SupportMV.π (complement i) A.U.1) ≫ CycleQ2SmoothSurfaceGysin.chartClass f i A := by
  let E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0
  let hW : A.U.1 ≤ ⊤ := le_top
  let γ := E.map (CycleQ2SupportMV.π (complement i) ⊤) ≫ z
  refine (@CycleQ2MarkedOrdinaryComparison.affineEquiv_restrictToAffine k _ X _ f
    (relativeDeRhamInt f 4) (relativeBound f 4) (intrinsicResolution f 4) (nativeSectionMorphism f 4)
    (fun _ hU => nativeSectionMorphism_qis f 4 hU)
    (fun _ hU n => CycleQ2AffineExteriorComparison.term_acyclic f 4 hU n) cov 4 A.U
    (ordinaryImage f i cov z)).trans ?_
  refine (congrArg (fun a => E.map (freeOpenMap hW) ≫ a)
    ((ordinaryEquiv f 4 cov 4).apply_symm_apply γ)).trans ?_
  have hchart : CycleQ2NoetherianSupport.res (complement i) (show A.U.1 ≤ ⊤ from le_top) z =
      CycleQ2SmoothSurfaceGysin.chartClass f i A := by
    simpa only [CycleQ2NoetherianSupport.res, ← Category.assoc, ← Functor.map_comp,
      CycleQ2SupportMV.inc_comp] using hnorm A hA
  refine Eq.trans ?_ (congrArg (fun a => E.map (CycleQ2SupportMV.π (complement i) A.U.1) ≫ a) hchart)
  change E.map (freeOpenMap hW) ≫ E.map (CycleQ2SupportMV.π (complement i) ⊤) ≫ z =
    E.map (CycleQ2SupportMV.π (complement i) A.U.1) ≫ E.map (CycleQ2SupportMV.inc (complement i) hW) ≫ z
  simp only [← Category.assoc, ← Functor.map_comp]
  exact congrArg (fun m => E.map m ≫ z) (CycleQ2SupportMV.natural (complement i) hW).symm

/-- The image of a given supported class in shared degree four vanishes away from its support. -/
theorem exists_ordinary_class (cov : Nonempty (FinAffineCover X))
    (z : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj
      (support i ⊤) ⟶ (DerivedCategory.Q.obj (relativeDeRhamInt f 4))⟦(4 : ℤ)⟧) :
    ∃ (e : H_dR f cov 4 ≃+
      ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen ⊤) ⟶
        (DerivedCategory.Q.obj (relativeDeRhamInt f 4))⟦(4 : ℤ)⟧))
      (ξ : H_dR f cov 4),
      e ξ = (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
        (CycleQ2SupportMV.π (complement i) ⊤) ≫ z ∧
      ∀ (Y : Scheme.{0}) (_ : Y.IsSeparated) (j : Y ⟶ X) (_ : IsOpenImmersion j)
        (covY : Nonempty (FinAffineCover Y)), j.opensRange ≤ complement i →
        H_dR_pullback (f := j) (sY := f) rfl covY cov 4 ξ = 0 := by
  exact ⟨ordinaryEquiv f 4 cov 4, ordinaryImage f i cov z, (ordinaryEquiv f 4 cov 4).apply_symm_apply _,
    fun _ _ j _ covY hoff => ordinaryImage_restrict_zero f i cov z j covY hoff⟩

end CycleQ2SharedIntrinsic

end

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField genericAmbient)
open CycleQ2GenericSmoothCurveGraph (genericProduct)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)
open CycleQ2InjectiveCech (AbSheaf freeOpen)
open CycleQ2ClosedGraphSupport (support complement)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRhamInt)
open CycleQ2SurvivingProductGysin (SupportedClass)

namespace CycleQ2SharedIntrinsic

attribute [local instance] HasExt.standard HasDerivedCategory.standard

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

variable {C S : Scheme.{0}} [C.IsSeparated] (c : C ⟶ Spec (CommRingCat.of genericField))
    (b : S ⟶ genericProduct c) [IsClosedImmersion b]

local notation "P" => genericProduct c
local notation "q" => productBase c ambientToField
local notation "π" => pullback.snd c ambientToField

local instance productSeparated : (pullback c ambientToField).IsSeparated := by
  constructor
  rw [← terminal.comp_from (pullback.fst c ambientToField)]
  infer_instance

local instance patchSeparated (U : genericAmbient.Opens) : (π ⁻¹ᵁ U).toScheme.IsSeparated := by
  constructor
  rw [← terminal.comp_from (π ⁻¹ᵁ U).ι]
  infer_instance

/-- The ordinary restriction statement on exactly the full curve product of the marked theorem. -/
theorem exists_seed_product_class [SmoothOfRelativeDimension 4 q]
    (Γ : SupportedClass q b) (cov : Nonempty (FinAffineCover (P))) :
    ∃ (e : H_dR q cov 4 ≃+
      ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from P)) 0).obj (freeOpen ⊤) ⟶
        (DerivedCategory.Q.obj (relativeDeRhamInt q 4))⟦(4 : ℤ)⟧)) (ξ : H_dR q cov 4),
      e ξ = (DerivedCategory.singleFunctor (AbSheaf (show TopCat from P)) 0).map
        (CycleQ2SupportMV.π (complement b) ⊤) ≫ Γ ∧
      ∀ (U : genericAmbient.Opens) (covU : Nonempty (FinAffineCover (π ⁻¹ᵁ U).toScheme)),
        π ⁻¹ᵁ U ≤ complement b →
          H_dR_pullback (f := (π ⁻¹ᵁ U).ι) (sY := q) rfl covU cov 4 ξ = 0 := by
  obtain ⟨e, ξ, he, hξ⟩ := exists_ordinary_class q b cov Γ
  refine ⟨e, ξ, he, ?_⟩
  intro U covU hoff
  exact hξ _ inferInstance (π ⁻¹ᵁ U).ι inferInstance covU (by rwa [Scheme.Opens.opensRange_ι])

end CycleQ2SharedIntrinsic
end

#print axioms CycleQ2SharedIntrinsic.ordinaryImage_on_equation_chart
#print axioms CycleQ2SharedIntrinsic.exists_ordinary_class

#print axioms CycleQ2SharedIntrinsic.exists_seed_product_class
