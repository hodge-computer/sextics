import Proposal.QcrGysinBTDivisorNorm
import Proposal.QcrGysinBTMVSourceGlue
import Proposal.QcrGysinBTCurveMVSign
import Proposal.QcrGysinBTGlobalCurveGysin

/-!
# Supported divisor roofs and their positive Mayer–Vietoris boundary

Constructs the four-vertex supported divisor roof on the projection pair and
proves naturality of supported divisor Gysin with respect to the positive
Mayer–Vietoris connecting homomorphism.
-/

set_option autoImplicit false

noncomputable section

section DivisorRoof

open HodgeComputer.CechDeRham QcrGysinBTMVSource QcrGysinBTGlobalEnlargeDet
namespace QcrGysinBTDivisorRoof
variable {K : Type} [CommRing K]
theorem connecting_roof {R S T : KChainSquare K}
    (r : R.Map S) (p : R.Map T)
    (hR : R.comparison.IsQuasiIso)
    (hS : S.comparison.IsQuasiIso)
    (hT : T.comparison.IsQuasiIso)
    (hrA : r.a.IsQuasiIso) (hrD : r.d.IsQuasiIso)
    (n : ℤ) (x : S.D.H n) :
    p.a.mapH (n + 1)
        ((hrA.equiv (n + 1)).symm (mayerVietorisConnecting S hS n x)) =
      mayerVietorisConnecting T hT n
        (p.d.mapH n ((hrD.equiv n).symm x)) := by
  have hδ : (hrA.equiv (n + 1)).symm (mayerVietorisConnecting S hS n x) =
      mayerVietorisConnecting R hR n ((hrD.equiv n).symm x) := by
    apply (hrA.equiv (n + 1)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((mayerVietorisConnecting_natural r hR hS n ((hrD.equiv n).symm x)).trans
      (congrArg (mayerVietorisConnecting S hS n) ((hrD.equiv n).apply_symm_apply x))).symm
  exact (congrArg (p.a.mapH (n + 1)) hδ).trans
    (mayerVietorisConnecting_natural p hR hT n ((hrD.equiv n).symm x))
end QcrGysinBTDivisorRoof

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrHypersurfaceResidue QcrGysinBTFinal QcrGysinBTDivisorNorm
namespace QcrGysinBTDivisorRoof
variable {K : Type} [Field K] [CharZero K]
variable {M₁ U₁ Z₁ M₂ U₂ Z₂ : Scheme}
variable [M₁.IsSeparated] [U₁.IsSeparated] [Z₁.IsSeparated]
variable [M₂.IsSeparated] [U₂.IsSeparated] [Z₂.IsSeparated]
variable {sM₁ : M₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
variable {sZ₁ : Z₁ ⟶ Spec (CommRingCat.of K)}
variable {sM₂ : M₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
variable {sZ₂ : Z₂ ⟶ Spec (CommRingCat.of K)}
variable {j₁ : U₁ ⟶ M₁} {i₁ : Z₁ ⟶ M₁} {j₂ : U₂ ⟶ M₂} {i₂ : Z₂ ⟶ M₂}
variable {hj₁ : j₁ ≫ sM₁ = sU₁} {hi₁ : i₁ ≫ sM₁ = sZ₁}
variable {hj₂ : j₂ ≫ sM₂ = sU₂} {hi₂ : i₂ ≫ sM₂ = sZ₂}
variable {D₁ : SmoothDivisorData (K := K) hj₁ hi₁}
variable {D₂ : SmoothDivisorData (K := K) hj₂ hi₂}
variable {fM : M₂ ⟶ M₁} {fU : U₂ ⟶ U₁} {fZ : Z₂ ⟶ Z₁}
variable {hfM : fM ≫ sM₁ = sM₂} {hfU : fU ≫ sU₁ = sU₂} {hfZ : fZ ≫ sZ₁ = sZ₂}
variable (F : SmoothDivisorHom D₁ D₂ hfM hfU hfZ)

def divisorRoofMap (n : ℤ) :
    (KComplex.fib F.shift2ZPullback).H n →ₗ[K]
      (KComplex.fib (ambientRestriction F)).H n :=
  ((doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
    F.logPullback F.incl1_natural).mapH n).comp
      ((supportedResidueChain_isQuasiIso F).equiv n).symm.toLinearMap

theorem divisorRoofMap_twelve (x : (KComplex.fib (divisorRestriction F)).H 10) :
    divisorRoofMap F 12 ((shiftedDivisorSupportEquiv F).symm x) =
      supportedGysinCover F x := rfl

theorem divisorRoofMap_eleven (x : (KComplex.fib (divisorRestriction F)).H 9) :
    divisorRoofMap F 11 ((shiftedDivisorSupportEquivNine F).symm x) =
      supportedGysinCoverNine F x := rfl
end QcrGysinBTDivisorRoof

open HodgeComputer.CechDeRham QcrGysinBTHodge
open QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose
open QcrGysinBTCoherentRowSeal QcrGysinBTCoherentRowGlobal
open QcrGysinBTFinal QcrGysinBTDivisorNorm QcrGysinBTMVSource
open CategoryTheory AlgebraicGeometry
namespace QcrGysinBTDivisorRoof
theorem fiber_top_six {K : Type} [Field K] [CharZero K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) (hTop : IsAffineOpen (⊤ : X.Opens))
    (t : Fin 3 → Sec s ⊤)
    (x : (KComplex.fib (pullbackAltSingle s hTop t)).obj 6) :
    (fibAltToAlg s hTop t).f 6 x 3 3 ⟨rfl⟩ =
      -(cechAltToOrd s hTop t 3 2
        (fibAltSnd s hTop t 5 x 3 2 ⟨rfl⟩)) := by
  change (-1 : ℤ)^5 • (cechAltToOrd s hTop t 3 2
        (fibAltSnd s hTop t 5 x 3 2 ⟨rfl⟩)) = _
  simp

theorem fiber_top_nine {K : Type} [Field K] [CharZero K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) (hTop : IsAffineOpen (⊤ : X.Opens))
    (t : Fin 3 → Sec s ⊤)
    (x : (KComplex.fib (pullbackAltSingle s hTop t)).obj 9) :
    (fibAltToAlg s hTop t).f 9 x 6 3 ⟨rfl⟩ =
      cechAltToOrd s hTop t 6 2 (fibAltSnd s hTop t 8 x 6 2 ⟨rfl⟩) := by
  change (-1 : ℤ)^8 • (cechAltToOrd s hTop t 6 2
      (fibAltSnd s hTop t 8 x 6 2 ⟨rfl⟩)) = _
  simp

theorem raw_normal_three {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (t : Fin 3 → A) (η : deRhamModule K (A ⧸ Ideal.span (Set.range t)) 3) :
    signedNormalRowMap t 3 η = -normalRowMap t 3 η := by
  simp [signedNormalRowMap]

def mvSourceUnit : QcrSymbols.GenericFieldˣ :=
  QcrGysinBTCurveMVSign.curveMVSign⁻¹ *
    QcrGysinBTGlobalBridge.localCupUnit *
    QcrGysinBTMVSourceGlue.volumeOrientationUnit

theorem mvSourceUnit_eq_one : mvSourceUnit = 1 := by
  simp [mvSourceUnit, QcrGysinBTCurveMVSign.curveMVSign,
    QcrGysinBTGlobalBridge.localCupUnit, QcrGysinBTMVSourceGlue.volumeOrientationUnit]
end QcrGysinBTDivisorRoof

namespace QcrGysinBTDivisorRoof

section EvenShift

variable {K : Type} [CommRing K]

/-- The unsigned shift by two, with zero objects in degrees below two. -/
def shiftTwoObj (C : KComplex K) : ℕ → Type
  | 0 => PUnit
  | 1 => PUnit
  | n + 2 => C.obj (Int.ofNat n)

instance shiftTwoObjAddCommGroup (C : KComplex K) :
    ∀ n, AddCommGroup (shiftTwoObj C n)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | 1 => inferInstanceAs (AddCommGroup PUnit)
  | n + 2 => C.addCommGroup (Int.ofNat n)

instance shiftTwoObjModule (C : KComplex K) : ∀ n, Module K (shiftTwoObj C n)
  | 0 => inferInstanceAs (Module K PUnit)
  | 1 => inferInstanceAs (Module K PUnit)
  | n + 2 => C.module (Int.ofNat n)

/-- Even shift: the differential retains its sign. -/
def shiftTwo (C : KComplex K) : KComplex K :=
  KComplex.ofNat (shiftTwoObj C)
    (fun n => match n with
      | 0 => 0
      | 1 => 0
      | n + 2 => C.d (Int.ofNat n))
    (fun n => match n with
      | 0 => LinearMap.ext fun _ => rfl
      | 1 => LinearMap.comp_zero _
      | n + 2 => C.d_comp_d (Int.ofNat n))

/-- Apply an even shift to a chain map. -/
def shiftTwoMap {C D : KComplex K} (f : KChainMap C D) :
    KChainMap (shiftTwo C) (shiftTwo D) where
  f d := match d with
    | Int.ofNat (n + 2) => f.f (Int.ofNat n)
    | Int.ofNat 1 => 0
    | Int.ofNat 0 => 0
    | Int.negSucc _ => 0
  comm d := match d with
    | Int.ofNat (n + 2) => f.comm (Int.ofNat n)
    | Int.ofNat 1 => LinearMap.ext fun _ => (map_zero _).symm
    | Int.ofNat 0 => LinearMap.ext fun _ => rfl
    | Int.negSucc k => by
      cases k <;> exact LinearMap.ext fun _ => rfl

/-- Shift all four vertices and every edge using the same convention. -/
def shiftTwoSquare (S : KChainSquare K) : KChainSquare K where
  A := shiftTwo S.A
  B := shiftTwo S.B
  C := shiftTwo S.C
  D := shiftTwo S.D
  f := shiftTwoMap S.f
  k := shiftTwoMap S.k
  g := shiftTwoMap S.g
  h := shiftTwoMap S.h
  comm := by
    apply KChainMap.ext
    intro n
    cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat n =>
      cases n with
      | zero => exact LinearMap.ext fun _ => rfl
      | succ n =>
        cases n with
        | zero => exact LinearMap.ext fun _ => rfl
        | succ n =>
          exact congrArg (fun f => f.f (Int.ofNat n)) S.comm

/-- Degree-nine transport for the even shift. -/
def shiftTwoEquivNine (C : KComplex K) : (shiftTwo C).H 11 ≃ₗ[K] C.H 9 :=
  LinearEquiv.refl K _

/-- Degree-ten transport for the even shift. -/
def shiftTwoEquivTen (C : KComplex K) : (shiftTwo C).H 12 ≃ₗ[K] C.H 10 :=
  LinearEquiv.refl K _

/-- The positive MV boundary is unchanged by the shift by two in degrees 9→10. -/
theorem mayerVietorisConnecting_shiftTwo (S : KChainSquare K)
    (hS : S.comparison.IsQuasiIso)
    (hShift : (shiftTwoSquare S).comparison.IsQuasiIso) (x : S.D.H 9) :
    shiftTwoEquivTen S.A
      (mayerVietorisConnecting (shiftTwoSquare S) hShift 11
        ((shiftTwoEquivNine S.D).symm x)) =
      mayerVietorisConnecting S hS 9 x := by
  rfl

end EvenShift
end QcrGysinBTDivisorRoof

namespace QcrGysinBTDivisorRoof

section StrictCubes

variable {K : Type} [CommRing K]
variable {S T S' T' : KChainSquare K}

/-- A strictly commuting cube induces a map on its vertexwise fiber squares.
All four faces are equalities of chain maps, before taking cohomology. -/
def fiberSquareMap (j : S.Map T) (j' : S'.Map T')
    (u : S.Map S') (v : T.Map T')
    (ha : j'.a.comp u.a = v.a.comp j.a)
    (hb : j'.b.comp u.b = v.b.comp j.b)
    (hc : j'.c.comp u.c = v.c.comp j.c)
    (hd : j'.d.comp u.d = v.d.comp j.d) : j.fiber.Map j'.fiber where
  a := KComplex.fibMap u.a v.a ha
  b := KComplex.fibMap u.b v.b hb
  c := KComplex.fibMap u.c v.c hc
  d := KComplex.fibMap u.d v.d hd
  comm_f := by
    apply KChainMap.ext
    intro n
    exact LinearMap.ext fun x => Prod.ext
      (LinearMap.congr_fun (congrArg (fun f => f.f n) u.comm_f) x.1)
      (LinearMap.congr_fun (congrArg (fun f => f.f (n - 1)) v.comm_f) x.2)
  comm_k := by
    apply KChainMap.ext
    intro n
    exact LinearMap.ext fun x => Prod.ext
      (LinearMap.congr_fun (congrArg (fun f => f.f n) u.comm_k) x.1)
      (LinearMap.congr_fun (congrArg (fun f => f.f (n - 1)) v.comm_k) x.2)
  comm_g := by
    apply KChainMap.ext
    intro n
    exact LinearMap.ext fun x => Prod.ext
      (LinearMap.congr_fun (congrArg (fun f => f.f n) u.comm_g) x.1)
      (LinearMap.congr_fun (congrArg (fun f => f.f (n - 1)) v.comm_g) x.2)
  comm_h := by
    apply KChainMap.ext
    intro n
    exact LinearMap.ext fun x => Prod.ext
      (LinearMap.congr_fun (congrArg (fun f => f.f n) u.comm_h) x.1)
      (LinearMap.congr_fun (congrArg (fun f => f.f (n - 1)) v.comm_h) x.2)

/-- Project a cube's double fibers to its ambient support fibers.
The four components are exactly the frozen `doubleFiberProjection` maps. -/
def doubleFiberProjectionMap (j : S.Map T) (j' : S'.Map T')
    (u : S.Map S') (v : T.Map T')
    (ha : j'.a.comp u.a = v.a.comp j.a)
    (hb : j'.b.comp u.b = v.b.comp j.b)
    (hc : j'.c.comp u.c = v.c.comp j.c)
    (hd : j'.d.comp u.d = v.d.comp j.d) :
    (fiberSquareMap j j' u v ha hb hc hd).fiber.Map u.fiber where
  a := doubleFiberProjection j.a j'.a u.a v.a ha
  b := doubleFiberProjection j.b j'.b u.b v.b hb
  c := doubleFiberProjection j.c j'.c u.c v.c hc
  d := doubleFiberProjection j.d j'.d u.d v.d hd
  comm_f := by
    apply KChainMap.ext
    intro n
    exact LinearMap.ext fun _ => rfl
  comm_k := by
    apply KChainMap.ext
    intro n
    exact LinearMap.ext fun _ => rfl
  comm_g := by
    apply KChainMap.ext
    intro n
    exact LinearMap.ext fun _ => rfl
  comm_h := by
    apply KChainMap.ext
    intro n
    exact LinearMap.ext fun _ => rfl

end StrictCubes
end QcrGysinBTDivisorRoof

open QcrSymbols QcrGysinBT QcrGysinBTCurveMVSign
open QcrGysinClass (sAmbientXL)

attribute [local irreducible] ambientToProjective sAmbientP5L
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement

namespace QcrGysinBTDivisorRoof

private instance roofAmbientSeparated : ambientP5L.IsSeparated := by infer_instance
private instance roofDivisorSeparated : QcrGysinClass.ambientXL.IsSeparated := by infer_instance

attribute [local irreducible] projectiveDivisorCover projectiveRestrictedCover

/-- The union, first open, second open, and overlap of the frozen projection pair. -/
def divisorMVOpen (v : Fin 4) : ambientP5L.Opens :=
  ![projectionAmbientOpen 0 ⊔ projectionAmbientOpen 1,
    projectionAmbientOpen 0, projectionAmbientOpen 1,
    projectionAmbientOpen 0 ⊓ projectionAmbientOpen 1] v

/-- One fixed chart index set: projection index times ambient divisor chart index. -/
def divisorMVChart (i : Fin (2 * projectiveDivisorCover.m)) : ambientP5L.Opens :=
  projectionAmbientOpen (finProdFinEquiv.symm i).1 ⊓
    projectiveDivisorCover.open_ (finProdFinEquiv.symm i).2

theorem divisorMVChart_isAffine (i : Fin (2 * projectiveDivisorCover.m)) :
    IsAffineOpen (divisorMVChart i) :=
  (projectionAmbientOpen_isAffine _).inf (projectiveDivisorCover.isAffine _)

theorem divisorMVChart_le_union (i : Fin (2 * projectiveDivisorCover.m)) :
    divisorMVChart i ≤ divisorMVOpen 0 := by
  change projectionAmbientOpen (finProdFinEquiv.symm i).1 ⊓ _ ≤ _
  generalize (finProdFinEquiv.symm i).1 = a
  fin_cases a
  · exact inf_le_left.trans le_sup_left
  · exact inf_le_left.trans le_sup_right

theorem divisorMVOpen_le_union (v : Fin 4) : divisorMVOpen v ≤ divisorMVOpen 0 := by
  fin_cases v
  · exact le_rfl
  · exact le_sup_left
  · exact le_sup_right
  · exact inf_le_left.trans le_sup_left

theorem divisorMVChart_restrict_isAffine (v : Fin 4)
    (i : Fin (2 * projectiveDivisorCover.m)) :
    IsAffineOpen (divisorMVOpen v ⊓ divisorMVChart i) := by
  fin_cases v
  · change IsAffineOpen (divisorMVOpen 0 ⊓ divisorMVChart i)
    rw [inf_eq_right.mpr (divisorMVChart_le_union i)]
    exact divisorMVChart_isAffine i
  · exact (projectionAmbientOpen_isAffine 0).inf (divisorMVChart_isAffine i)
  · exact (projectionAmbientOpen_isAffine 1).inf (divisorMVChart_isAffine i)
  · exact ((projectionAmbientOpen_isAffine 0).inf (projectionAmbientOpen_isAffine 1)).inf
      (divisorMVChart_isAffine i)

theorem divisorMVChart_covers :
    ⨆ i, divisorMVChart i = divisorMVOpen 0 := by
  apply le_antisymm
  · exact iSup_le divisorMVChart_le_union
  · intro x hx
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, x ∈ projectionAmbientOpen a := by
      rcases hx with hx | hx
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
    have hcov : x ∈ ⨆ k, projectiveDivisorCover.open_ k := by
      rw [projectiveDivisorCover.covers]
      trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨finProdFinEquiv (a, k), ?_⟩
    change x ∈ projectionAmbientOpen (finProdFinEquiv.symm (finProdFinEquiv (a, k))).1 ⊓ _
    simpa only [Equiv.symm_apply_apply] using
      (show x ∈ projectionAmbientOpen a ⊓ projectiveDivisorCover.open_ k from ⟨ha, hk⟩)

/-- The same indexed ambient divisor charts restricted to each of the four opens. -/
def divisorMVCover (v : Fin 4) : FinAffineCover (divisorMVOpen v).toScheme :=
  FinAffineCover.ofOpensFamily
    (fun i => divisorMVOpen v ⊓ divisorMVChart i) (fun _ => inf_le_left)
    (divisorMVChart_restrict_isAffine v)
    (by rw [← inf_iSup_eq, divisorMVChart_covers,
      inf_eq_left.mpr (divisorMVOpen_le_union v)])

/-- The hypersurface immersion over an actual ambient open. -/
abbrev openHypersurfaceMap (W : ambientP5L.Opens) :
    (ambientToProjective ⁻¹ᵁ W).toScheme ⟶ W.toScheme :=
  ambientToProjective.resLE W (ambientToProjective ⁻¹ᵁ W) le_rfl

theorem openHypersurfaceMap_isPullback (W : ambientP5L.Opens) :
    IsPullback (openHypersurfaceMap W) (ambientToProjective ⁻¹ᵁ W).ι
      W.ι ambientToProjective := by
  apply IsOpenImmersion.isPullback
  · exact (Scheme.Hom.resLE_comp_ι ambientToProjective (le_refl _)).symm
  · rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]

instance openHypersurfaceMap_isClosedImmersion (W : ambientP5L.Opens) :
    IsClosedImmersion (openHypersurfaceMap W) :=
  MorphismProperty.of_isPullback (openHypersurfaceMap_isPullback W).flip
    (inferInstanceAs (IsClosedImmersion ambientToProjective))

theorem openHypersurfaceMap_ker (W : ambientP5L.Opens) :
    (openHypersurfaceMap W).ker = ambientToProjective.ker.comap W.ι := by
  rw [← (openHypersurfaceMap_isPullback W).isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

theorem openHypersurfaceMap_structure (W : ambientP5L.Opens) :
    openHypersurfaceMap W ≫ (W.ι ≫ sAmbientP5L) =
      (ambientToProjective ⁻¹ᵁ W).ι ≫ sAmbientXL := by
  rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
    ambientToProjective_comp_structure]

section OpenDivisor

variable (W : ambientP5L.Opens) (C : FinAffineCover W.toScheme)
    (ρ : Fin C.m → Fin projectiveDivisorCover.m)
    (hρ : ∀ i, C.open_ i ≤ W.ι ⁻¹ᵁ projectiveDivisorCover.open_ (ρ i))

/-- Pull back the original chosen equation, retaining its ambient chart index. -/
def openDivisorEquation (k : Fin C.m) : Sec (W.ι ≫ sAmbientP5L) (C.open_ k) :=
  secPullback rfl (hρ k) (projectiveDivisorEquation (ρ k))

theorem openDivisorEquation_smooth (k : Fin C.m) :
    IsSmoothPrincipal GenericField (openDivisorEquation W C ρ hρ k) :=
  QcrHypersurfaceBridge.isSmoothPrincipal_of_etale _
    (W.ι.etale_appLE (projectiveDivisorCover.isAffine (ρ k)) (C.isAffine k) (hρ k))
    (projectiveDivisorEquation_smooth (ρ k))

theorem openDivisorEquation_ideal (k : Fin C.m) :
    (openHypersurfaceMap W).ker.ideal ⟨C.open_ k, C.isAffine k⟩ =
      Ideal.span {openDivisorEquation W C ρ hρ k} := by
  rw [openHypersurfaceMap_ker]
  have h := QcrHypersurfaceBridge.ideal_comap_appLE W.ι ambientToProjective.ker
    (projectiveDivisorCover.isAffine (ρ k)) (C.isAffine k) (hρ k)
  refine h.symm.trans ?_
  exact (congrArg (Ideal.map (W.ι.appLE _ _ (hρ k)).hom)
    (projectiveDivisorEquation_ideal (ρ k))).trans
      ((Ideal.map_span _ _).trans (congrArg Ideal.span (Set.image_singleton)))

theorem openDivisorEquation_basicOpen (k : Fin C.m) :
    W.toScheme.basicOpen (openDivisorEquation W C ρ hρ k) =
      C.open_ k ⊓ W.ι ⁻¹ᵁ projectiveHypersurfaceComplement := by
  have h := Scheme.basicOpen_appLE W.ι _ _ (hρ k) (projectiveDivisorEquation (ρ k))
  change W.toScheme.basicOpen (openDivisorEquation W C ρ hρ k) = _ at h
  rw [h, projectiveDivisorEquation_basicOpen, Scheme.Opens.opensRange_ι,
    Scheme.Hom.preimage_inf, ← inf_assoc, inf_eq_left.mpr (hρ k)]

/-- Genuine smooth divisor data on an open, obtained from the ambient equations. -/
def openDivisorData : SmoothDivisorData (K := GenericField)
    (sM := W.ι ≫ sAmbientP5L)
    (j := (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι)
    (i := openHypersurfaceMap W) (sZ := (ambientToProjective ⁻¹ᵁ W).ι ≫ sAmbientXL)
    rfl (openHypersurfaceMap_structure W) :=
  QcrHypersurfaceBridge.divisorFromAffineCover (W.ι ≫ sAmbientP5L)
    (openHypersurfaceMap W).ker (openHypersurfaceMap W) rfl
    (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι rfl (openHypersurfaceMap_structure W)
    C (openDivisorEquation W C ρ hρ) (openDivisorEquation_smooth W C ρ hρ)
    (openDivisorEquation_ideal W C ρ hρ)
    (fun k => by simpa only [Scheme.Opens.opensRange_ι] using
      openDivisorEquation_basicOpen W C ρ hρ k)

end OpenDivisor

/-- The original divisor-chart index is retained at every vertex. -/
def divisorMVCoverIndex (v : Fin 4) :
    Fin (divisorMVCover v).m → Fin projectiveDivisorCover.m :=
  fun i => (finProdFinEquiv.symm i).2

theorem divisorMVCover_le_ambient (v : Fin 4) (i : Fin (divisorMVCover v).m) :
    (divisorMVCover v).open_ i ≤
      (divisorMVOpen v).ι ⁻¹ᵁ projectiveDivisorCover.open_ (divisorMVCoverIndex v i) := by
  intro x hx
  exact hx.2.2

/-- The four smooth hypersurface divisor vertices use the same ambient equations. -/
def divisorMVData (v : Fin 4) :=
  openDivisorData (divisorMVOpen v) (divisorMVCover v)
    (divisorMVCoverIndex v) (divisorMVCover_le_ambient v)

/-- One fixed cover of the curve complement, intersected with the same four covers. -/
def divisorMVComplementCover (v : Fin 4) :
    FinAffineCover (divisorMVOpen v ⊓ projectiveCurveComplement).toScheme :=
  (divisorMVCover v).interOpens projectiveRestrictedCover

/-- Complement charts remember the first factor's ambient divisor equation. -/
def divisorMVComplementIndex (v : Fin 4) :
    Fin (divisorMVComplementCover v).m → Fin projectiveDivisorCover.m :=
  fun i => divisorMVCoverIndex v (finProdFinEquiv.symm i).1

theorem divisorMVComplementCover_le_ambient (v : Fin 4)
    (i : Fin (divisorMVComplementCover v).m) :
    (divisorMVComplementCover v).open_ i ≤
      (divisorMVOpen v ⊓ projectiveCurveComplement).ι ⁻¹ᵁ
        projectiveDivisorCover.open_ (divisorMVComplementIndex v i) := by
  intro x hx
  obtain ⟨y, hy, he⟩ := hx.1
  have h := divisorMVCover_le_ambient v (finProdFinEquiv.symm i).1 hy
  change (divisorMVOpen v ⊓ projectiveCurveComplement).ι x ∈
    projectiveDivisorCover.open_ (divisorMVComplementIndex v i)
  rw [← he]
  exact h

/-- Restricted smooth divisor data on the curve complement at every vertex. -/
def divisorMVComplementData (v : Fin 4) :=
  openDivisorData (divisorMVOpen v ⊓ projectiveCurveComplement)
    (divisorMVComplementCover v) (divisorMVComplementIndex v)
    (divisorMVComplementCover_le_ambient v)

/-- Restriction of the off-hypersurface complement along an ambient open inclusion. -/
abbrev openComplementMap {V W : ambientP5L.Opens} (h : V ≤ W) :
    (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement).toScheme ⟶
      (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).toScheme :=
  (ambientP5L.homOfLE h).resLE (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement)
    (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement) (by
      rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι])

theorem openHypersurfaceMap_square {V W : ambientP5L.Opens} (h : V ≤ W) :
    (QcrGysinClass.ambientXL.homOfLE (ambientToProjective.preimage_mono h)) ≫
        openHypersurfaceMap W =
      openHypersurfaceMap V ≫ ambientP5L.homOfLE h := by
  apply (cancel_mono W.ι).mp
  unfold openHypersurfaceMap
  rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι,
    Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι]

theorem openAmbient_structure {V W : ambientP5L.Opens} (h : V ≤ W) :
    ambientP5L.homOfLE h ≫ (W.ι ≫ sAmbientP5L) = V.ι ≫ sAmbientP5L := by
  rw [← Category.assoc, Scheme.homOfLE_ι]

theorem openComplement_structure {V W : ambientP5L.Opens} (h : V ≤ W) :
    openComplementMap h ≫ ((W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫
      (W.ι ≫ sAmbientP5L)) =
      (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫ (V.ι ≫ sAmbientP5L) := by
  rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, openAmbient_structure]

theorem openHypersurface_structure {V W : ambientP5L.Opens} (h : V ≤ W) :
    QcrGysinClass.ambientXL.homOfLE (ambientToProjective.preimage_mono h) ≫
      ((ambientToProjective ⁻¹ᵁ W).ι ≫ sAmbientXL) =
        (ambientToProjective ⁻¹ᵁ V).ι ≫ sAmbientXL := by
  rw [← Category.assoc, Scheme.homOfLE_ι]

attribute [local implicit_reducible] openDivisorData QcrHypersurfaceBridge.divisorFromAffineCover
attribute [local irreducible] Sec.commRing Sec.algebra

theorem openComplementMap_square {V W : ambientP5L.Opens} (h : V ≤ W) :
    openComplementMap h ≫ (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι =
      (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫ ambientP5L.homOfLE h :=
  Scheme.Hom.resLE_comp_ι _ _

private theorem appLE_congr {X Y : Scheme} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

section OpenDivisorHom

variable {V W : ambientP5L.Opens} (h : V ≤ W)
    (CW : FinAffineCover W.toScheme) (CV : FinAffineCover V.toScheme)
    (iW : Fin CW.m → Fin projectiveDivisorCover.m)
    (iV : Fin CV.m → Fin projectiveDivisorCover.m)
    (hiW : ∀ k, CW.open_ k ≤ W.ι ⁻¹ᵁ projectiveDivisorCover.open_ (iW k))
    (hiV : ∀ k, CV.open_ k ≤ V.ι ⁻¹ᵁ projectiveDivisorCover.open_ (iV k))
    (r : Fin CV.m → Fin CW.m)
    (hr : ∀ k, CV.open_ k ≤ ambientP5L.homOfLE h ⁻¹ᵁ CW.open_ (r k))
    (heq : ∀ k, secPullback (openAmbient_structure h) (hr k)
      (openDivisorEquation W CW iW hiW (r k)) = openDivisorEquation V CV iV hiV k)

/-- A cover restriction preserving the chosen local equations gives a divisor homomorphism. -/
def openDivisorHom : SmoothDivisorHom
    (openDivisorData W CW iW hiW) (openDivisorData V CV iV hiV)
    (fM := ambientP5L.homOfLE h) (fU := openComplementMap h)
    (fZ := QcrGysinClass.ambientXL.homOfLE (ambientToProjective.preimage_mono h))
    (openAmbient_structure h) (openComplement_structure h) (openHypersurface_structure h) where
  hsqU := Scheme.Hom.resLE_comp_ι _ _
  hsqZ := openHypersurfaceMap_square h
  ρ := r
  hρM := hr
  hρU k := by
    change (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ⁻¹ᵁ CV.open_ k ≤
      openComplementMap h ⁻¹ᵁ (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ⁻¹ᵁ CW.open_ (r k)
    rw [← Scheme.Hom.comp_preimage, openComplementMap_square h, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono _ (hr k)
  hρZ k := by
    change openHypersurfaceMap V ⁻¹ᵁ CV.open_ k ≤
      QcrGysinClass.ambientXL.homOfLE (ambientToProjective.preimage_mono h) ⁻¹ᵁ
        openHypersurfaceMap W ⁻¹ᵁ CW.open_ (r k)
    rw [← Scheme.Hom.comp_preimage, openHypersurfaceMap_square h, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono _ (hr k)
  hUnit {q} α := by
    refine ⟨1, ?_⟩
    simp only [Units.val_one, one_mul]
    change secPullback (openAmbient_structure h) _
      (secRes (W.ι ≫ sAmbientP5L) (opensInter_le CW.open_ (r ∘ α) 0)
        (openDivisorEquation W CW iW hiW (r (α 0)))) =
      secRes (V.ι ≫ sAmbientP5L) (opensInter_le CV.open_ α 0)
        (openDivisorEquation V CV iV hiV (α 0))
    rw [← heq (α 0)]
    exact (congrArg (fun f => f (openDivisorEquation W CW iW hiW (r (α 0))))
      (secRes_comp_secPullback (openAmbient_structure h)
        (opensInter_le CW.open_ (r ∘ α) 0) (opensInter_le CV.open_ α 0)
        _ (hr (α 0)))).symm

/-- Equality of the retained ambient chart index proves equality of restricted equations. -/
theorem openDivisorEquation_natural
    (hidx : ∀ k, iW (r k) = iV k) (k : Fin CV.m) :
    secPullback (openAmbient_structure h) (hr k)
      (openDivisorEquation W CW iW hiW (r k)) = openDivisorEquation V CV iV hiV k := by
  have haux : ∀ (a b : Fin projectiveDivisorCover.m) (hab : a = b)
      (ha : CW.open_ (r k) ≤ W.ι ⁻¹ᵁ projectiveDivisorCover.open_ a)
      (hb : CV.open_ k ≤ V.ι ⁻¹ᵁ projectiveDivisorCover.open_ b),
      secPullback (openAmbient_structure h) (hr k)
        (secPullback rfl ha (projectiveDivisorEquation a)) =
          secPullback rfl hb (projectiveDivisorEquation b) := by
    intro a b hab ha hb
    subst b
    suffices hs : (secPullback (openAmbient_structure h) (hr k)).comp (secPullback rfl ha) =
        secPullback rfl hb by exact AlgHom.congr_fun hs _
    ext z
    change (W.ι.appLE _ _ ha ≫ (ambientP5L.homOfLE h).appLE _ _ (hr k)).hom z =
      (V.ι.appLE _ _ hb).hom z
    rw [Scheme.Hom.appLE_comp_appLE]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (appLE_congr (Scheme.homOfLE_ι ambientP5L h)
        (projectiveDivisorCover.open_ a) (CV.open_ k)
        (fun x hx => ha (hr k hx)) hb)) z
  exact haux _ _ (hidx k) (hiW (r k)) (hiV k)

end OpenDivisorHom

theorem divisorMVCover_toAmbient (v : Fin 4) (i : Fin (divisorMVCover v).m) :
    (divisorMVCover v).toAmbient i = divisorMVOpen v ⊓ divisorMVChart i := by
  change (divisorMVOpen v).ι ''ᵁ ((divisorMVOpen v).ι ⁻¹ᵁ
    (divisorMVOpen v ⊓ divisorMVChart i)) = _
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr inf_le_left]

/-- Every complement chart refines the first factor's ambient chart. -/
theorem divisorMVComplementCover_le (v : Fin 4)
    (i : Fin (divisorMVComplementCover v).m) :
    (divisorMVComplementCover v).open_ i ≤
      ambientP5L.homOfLE (inf_le_left : divisorMVOpen v ⊓ projectiveCurveComplement ≤ divisorMVOpen v)
        ⁻¹ᵁ (divisorMVCover v).open_ (finProdFinEquiv.symm i).1 := by
  intro x hx
  change x ∈ ambientP5L.homOfLE inf_le_left ⁻¹ᵁ
    (divisorMVOpen v).ι ⁻¹ᵁ (divisorMVOpen v ⊓ divisorMVChart (finProdFinEquiv.symm i).1)
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  have hx' := hx.1
  rw [divisorMVCover_toAmbient] at hx'
  exact hx'

/-- Four compatible supported-divisor vertices, with the same ambient cover indices. -/
def divisorMVHom (v : Fin 4) :=
  openDivisorHom (inf_le_left : divisorMVOpen v ⊓ projectiveCurveComplement ≤ divisorMVOpen v)
    (divisorMVCover v) (divisorMVComplementCover v)
    (divisorMVCoverIndex v) (divisorMVComplementIndex v)
    (divisorMVCover_le_ambient v) (divisorMVComplementCover_le_ambient v)
    (fun i => (finProdFinEquiv.symm i).1) (divisorMVComplementCover_le v)
    (openDivisorEquation_natural inf_le_left
      (divisorMVCover v) (divisorMVComplementCover v)
      (divisorMVCoverIndex v) (divisorMVComplementIndex v)
      (divisorMVCover_le_ambient v) (divisorMVComplementCover_le_ambient v)
      (fun i => (finProdFinEquiv.symm i).1) (divisorMVComplementCover_le v) (fun _ => rfl))

/-- Horizontal restriction preserves the fixed chart indices literally. -/
theorem divisorMVCover_restrict_le {v w : Fin 4} (h : divisorMVOpen w ≤ divisorMVOpen v)
    (i : Fin (divisorMVCover w).m) :
    (divisorMVCover w).open_ i ≤
      ambientP5L.homOfLE h ⁻¹ᵁ (divisorMVCover v).open_ i := by
  intro x hx
  change x ∈ ambientP5L.homOfLE h ⁻¹ᵁ
    (divisorMVOpen v).ι ⁻¹ᵁ (divisorMVOpen v ⊓ divisorMVChart i)
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  exact ⟨h hx.1, hx.2⟩

/-- The horizontal morphisms of the hypersurface divisor restriction cube. -/
def divisorMVRestriction {v w : Fin 4} (h : divisorMVOpen w ≤ divisorMVOpen v) :=
  openDivisorHom h (divisorMVCover v) (divisorMVCover w)
    (divisorMVCoverIndex v) (divisorMVCoverIndex w)
    (divisorMVCover_le_ambient v) (divisorMVCover_le_ambient w)
    id (divisorMVCover_restrict_le h)
    (openDivisorEquation_natural h (divisorMVCover v) (divisorMVCover w)
      (divisorMVCoverIndex v) (divisorMVCoverIndex w)
      (divisorMVCover_le_ambient v) (divisorMVCover_le_ambient w)
      id (divisorMVCover_restrict_le h) (fun _ => rfl))

attribute [local implicit_reducible] divisorMVCover divisorMVComplementCover
attribute [local implicit_reducible] FinAffineCover.interOpens FinAffineCover.ofOpensFamily

theorem divisorMVComplementCover_restrict_le {v w : Fin 4}
    (h : divisorMVOpen w ≤ divisorMVOpen v) (i : Fin (divisorMVComplementCover w).m) :
    (divisorMVComplementCover w).open_ i ≤
      ambientP5L.homOfLE (inf_le_inf_right projectiveCurveComplement h) ⁻¹ᵁ
        (divisorMVComplementCover v).open_ i := by
  intro x hx
  change x ∈ ambientP5L.homOfLE (inf_le_inf_right projectiveCurveComplement h) ⁻¹ᵁ
    (divisorMVOpen v ⊓ projectiveCurveComplement).ι ⁻¹ᵁ
      ((divisorMVCover v).toAmbient (finProdFinEquiv.symm i).1 ⊓
        projectiveRestrictedCover.toAmbient (finProdFinEquiv.symm i).2)
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι, divisorMVCover_toAmbient]
  change (divisorMVOpen w ⊓ projectiveCurveComplement).ι x ∈
    (divisorMVCover w).toAmbient (finProdFinEquiv.symm i).1 ⊓
      projectiveRestrictedCover.toAmbient (finProdFinEquiv.symm i).2 at hx
  rw [divisorMVCover_toAmbient] at hx
  exact ⟨⟨h hx.1.1, hx.1.2⟩, hx.2⟩

/-- The horizontal divisor homomorphisms on the four curve-complement vertices. -/
def divisorMVComplementRestriction {v w : Fin 4}
    (h : divisorMVOpen w ≤ divisorMVOpen v) :=
  openDivisorHom (inf_le_inf_right projectiveCurveComplement h)
    (divisorMVComplementCover v) (divisorMVComplementCover w)
    (divisorMVComplementIndex v) (divisorMVComplementIndex w)
    (divisorMVComplementCover_le_ambient v) (divisorMVComplementCover_le_ambient w)
    id (divisorMVComplementCover_restrict_le h)
    (openDivisorEquation_natural (inf_le_inf_right projectiveCurveComplement h)
      (divisorMVComplementCover v) (divisorMVComplementCover w)
      (divisorMVComplementIndex v) (divisorMVComplementIndex w)
      (divisorMVComplementCover_le_ambient v) (divisorMVComplementCover_le_ambient w)
      id (divisorMVComplementCover_restrict_le h) (fun _ => rfl))

/-- Boolean coordinates for the four-open lattice: union at `(1,1)`, overlap at `(0,0)`. -/
def divisorMVVertex (i : Fin 2 × Fin 2) : Fin 4 :=
  if i.1 = 0 then (if i.2 = 0 then 3 else 2) else (if i.2 = 0 then 1 else 0)

private def fourVertex {L : Type} [DistribLattice L] (U V : L) (i : Fin 4) : L :=
  ![U ⊔ V, U, V, U ⊓ V] i

private def diamondHom {L : Type} [DistribLattice L] (U V : L) :
    LatticeHom (Fin 2 × Fin 2) L where
  toFun i := fourVertex U V (divisorMVVertex i)
  map_sup' a b := by
    rcases a with ⟨a₀, a₁⟩
    rcases b with ⟨b₀, b₁⟩
    fin_cases a₀ <;> fin_cases a₁ <;> fin_cases b₀ <;> fin_cases b₁ <;>
      simp [divisorMVVertex, fourVertex]; exact sup_comm _ _
  map_inf' a b := by
    rcases a with ⟨a₀, a₁⟩
    rcases b with ⟨b₀, b₁⟩
    fin_cases a₀ <;> fin_cases a₁ <;> fin_cases b₀ <;> fin_cases b₁ <;>
      simp [divisorMVVertex, fourVertex]; exact inf_comm _ _

/-- The four actual opens form a distributive sublattice of the ambient opens. -/
def divisorMVOpenHom : LatticeHom (Fin 2 × Fin 2) ambientP5L.Opens :=
  diamondHom (projectionAmbientOpen 0) (projectionAmbientOpen 1)

/-- The fixed ambient covers as a coherent affine-cover system. -/
def divisorMVCoverSystem : AffineOpenCoverSystem ambientP5L (Fin 2 × Fin 2) where
  open_ := divisorMVOpenHom
  m := 2 * projectiveDivisorCover.m
  chart u i := divisorMVOpen (divisorMVVertex u) ⊓ divisorMVChart i
  chart_le _ _ := inf_le_left
  chart_affine u := divisorMVChart_restrict_isAffine (divisorMVVertex u)
  chart_cover u := by
    change (⨆ i, divisorMVOpen (divisorMVVertex u) ⊓ divisorMVChart i) =
      divisorMVOpen (divisorMVVertex u)
    rw [← inf_iSup_eq, divisorMVChart_covers,
      inf_eq_left.mpr (divisorMVOpen_le_union (divisorMVVertex u))]
  chart_mono h _ := inf_le_inf_right _ (OrderHomClass.mono divisorMVOpenHom h)

/-- The same lattice after restriction to the curve complement. -/
def divisorMVComplementOpenHom : LatticeHom (Fin 2 × Fin 2) ambientP5L.Opens where
  toFun u := divisorMVOpenHom u ⊓ projectiveCurveComplement
  map_sup' u v := by rw [map_sup, inf_sup_right]
  map_inf' u v := by rw [map_inf, inf_inf_distrib_right]

/-- The coherent complement covers, with the same product index set at every vertex. -/
def divisorMVComplementCoverSystem : AffineOpenCoverSystem ambientP5L (Fin 2 × Fin 2) where
  open_ := divisorMVComplementOpenHom
  m := (2 * projectiveDivisorCover.m) * projectiveRestrictedCover.m
  chart u i := (divisorMVCover (divisorMVVertex u)).toAmbient (finProdFinEquiv.symm i).1 ⊓
    projectiveRestrictedCover.toAmbient (finProdFinEquiv.symm i).2
  chart_le u i := le_inf
    (inf_le_left.trans ((divisorMVCover (divisorMVVertex u)).toAmbient_le _))
    (inf_le_right.trans (projectiveRestrictedCover.toAmbient_le _))
  chart_affine u i := ((divisorMVCover (divisorMVVertex u)).toAmbient_isAffine _).inf
    (projectiveRestrictedCover.toAmbient_isAffine _)
  chart_cover u := by
    apply le_antisymm
    · exact iSup_le fun i => le_inf
        (inf_le_left.trans ((divisorMVCover (divisorMVVertex u)).toAmbient_le _))
        (inf_le_right.trans (projectiveRestrictedCover.toAmbient_le _))
    · intro x hx
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (show x ∈ ⨆ i, (divisorMVCover (divisorMVVertex u)).toAmbient i by
          rw [FinAffineCover.toAmbient_iSup]; exact hx.1)
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (show x ∈ ⨆ k, projectiveRestrictedCover.toAmbient k by
          rw [FinAffineCover.toAmbient_iSup]; exact hx.2)
      apply TopologicalSpace.Opens.mem_iSup.mpr
      refine ⟨finProdFinEquiv (i, k), ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact ⟨hi, hk⟩
  chart_mono {u v} h i := by
    rw [divisorMVCover_toAmbient, divisorMVCover_toAmbient]
    exact inf_le_inf_right _ (inf_le_inf_right _ (OrderHomClass.mono divisorMVOpenHom h))

/- Subsequent square constructions. -/

attribute [local implicit_reducible] divisorMVCoverSystem divisorMVComplementCoverSystem

/-- The actual ambient open-complement map of coherent cover systems. -/
def divisorMVSupportInclusion : divisorMVCoverSystem.Inclusion divisorMVComplementCoverSystem where
  open_le _ := inf_le_left
  index i := (finProdFinEquiv.symm i).1
  chart_le u i := by
    change (divisorMVCover (divisorMVVertex u)).toAmbient (finProdFinEquiv.symm i).1 ⊓ _ ≤
      divisorMVOpen (divisorMVVertex u) ⊓ divisorMVChart (finProdFinEquiv.symm i).1
    rw [divisorMVCover_toAmbient]
    exact inf_le_left

/-- Strict commutation can be checked after a degreewise injective embedding. -/
theorem square_comm_of_embedding {K : Type} [CommRing K]
    {A B C D A' B' C' D' : KComplex K}
    (f : KChainMap A B) (g : KChainMap A C) (h : KChainMap B D) (k : KChainMap C D)
    (a : KChainMap A A') (b : KChainMap B B')
    (c : KChainMap C C') (d : KChainMap D D')
    (f' : KChainMap A' B') (g' : KChainMap A' C')
    (h' : KChainMap B' D') (k' : KChainMap C' D')
    (hf : b.comp f = f'.comp a) (hg : c.comp g = g'.comp a)
    (hh : d.comp h = h'.comp b) (hk : d.comp k = k'.comp c)
    (hcomm : k'.comp g' = h'.comp f') (hd : ∀ n, Function.Injective (d.f n)) :
    k.comp g = h.comp f := by
  have he : d.comp (k.comp g) = d.comp (h.comp f) := by
    rw [← KChainMap.comp_assoc, hk, KChainMap.comp_assoc, hg,
      ← KChainMap.comp_assoc, hcomm, KChainMap.comp_assoc, ← hf,
      ← KChainMap.comp_assoc, ← hh, KChainMap.comp_assoc]
  apply KChainMap.ext
  intro n
  exact LinearMap.ext fun x => hd n
    (LinearMap.congr_fun (congrArg (fun f => f.f n) he) x)

/- Final square constructions. -/

/-- The actual ambient supported MV square on the frozen projection pair. -/
def AmbientSupportSquare : KChainSquare GenericField :=
  ((divisorMVSupportInclusion.chainMap sAmbientP5L).squareMap (1, 0) (0, 1)).fiber

theorem AmbientSupportSquare_isQuasiIso : AmbientSupportSquare.comparison.IsQuasiIso :=
  ((divisorMVSupportInclusion.chainMap sAmbientP5L).squareMap (1, 0) (0, 1)).fiber_comparison_isQuasiIso
    (divisorMVCoverSystem.restrictionSystem_excision sAmbientP5L (1, 0) (0, 1))
    (divisorMVComplementCoverSystem.restrictionSystem_excision sAmbientP5L (1, 0) (0, 1))

theorem AmbientSupportSquare_A : AmbientSupportSquare.A =
    KComplex.fib (ambientRestriction (divisorMVHom 0)) := rfl

theorem AmbientSupportSquare_D : AmbientSupportSquare.D =
    KComplex.fib (ambientRestriction (divisorMVHom 3)) := rfl

/-- The logarithmic complex embeds degreewise into the complement de Rham complex. -/
theorem incl2_injective {K : Type} [Field K] {M U Z : Scheme}
    [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
    {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {j : U ⟶ M} {i : Z ⟶ M}
    {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
    (D : SmoothDivisorData (K := K) hj hi) (n : ℤ) :
    Function.Injective (D.incl2.f n) := by
  cases n with
  | negSucc _ =>
    change Function.Injective (0 : PUnit →ₗ[K] PUnit)
    exact fun _ _ _ => Subsingleton.elim _ _
  | ofNat _ =>
    intro x y h
    funext p q hpq
    apply Subtype.ext
    exact congrFun (congrFun (congrFun h p) q) hpq

/-- A restricted ambient divisor cover, recording only geometric cover data. -/
structure OpenDivisorModel where
  W : ambientP5L.Opens
  cover : FinAffineCover W.toScheme
  index : Fin cover.m → Fin projectiveDivisorCover.m
  cover_le : ∀ k, cover.open_ k ≤ W.ι ⁻¹ᵁ projectiveDivisorCover.open_ (index k)

abbrev OpenDivisorModel.data (D : OpenDivisorModel) :=
  openDivisorData D.W D.cover D.index D.cover_le

/-- Restriction data retain the original ambient equation index. -/
structure OpenDivisorRestriction (D E : OpenDivisorModel) where
  open_le : E.W ≤ D.W
  index : Fin E.cover.m → Fin D.cover.m
  cover_le : ∀ k, E.cover.open_ k ≤ ambientP5L.homOfLE open_le ⁻¹ᵁ D.cover.open_ (index k)
  index_eq : ∀ k, D.index (index k) = E.index k

/-- Construct the smooth divisor homomorphism from the recorded restriction. -/
def OpenDivisorRestriction.hom {D E : OpenDivisorModel} (F : OpenDivisorRestriction D E) :=
  openDivisorHom F.open_le D.cover E.cover D.index E.index D.cover_le E.cover_le
    F.index F.cover_le (openDivisorEquation_natural F.open_le D.cover E.cover
      D.index E.index D.cover_le E.cover_le F.index F.cover_le F.index_eq)

theorem openComplementMap_comp {T V W : ambientP5L.Opens} (hTV : T ≤ V) (hVW : V ≤ W) :
    openComplementMap hTV ≫ openComplementMap hVW = openComplementMap (hTV.trans hVW) := by
  apply (cancel_mono (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι).mp
  rw [Category.assoc, openComplementMap_square hVW, ← Category.assoc,
    openComplementMap_square hTV, Category.assoc, Scheme.homOfLE_homOfLE,
    openComplementMap_square (hTV.trans hVW)]

abbrev OpenDivisorRestriction.offMap {D E : OpenDivisorModel}
    (F : OpenDivisorRestriction D E) :=
  pullbackChainMap (openComplement_structure F.open_le) E.data.covU D.data.covU
    F.hom.ρ F.hom.hρU

/-- Logarithmic restriction strictly commutes whenever the retained chart indices commute. -/
theorem OpenDivisorRestriction.log_square {A B C D : OpenDivisorModel}
    (F : OpenDivisorRestriction A B) (G : OpenDivisorRestriction A C)
    (H : OpenDivisorRestriction B D) (J : OpenDivisorRestriction C D)
    (hidx : F.index ∘ H.index = G.index ∘ J.index) :
    J.hom.logPullback.comp G.hom.logPullback = H.hom.logPullback.comp F.hom.logPullback := by
  refine square_comm_of_embedding F.hom.logPullback G.hom.logPullback
    H.hom.logPullback J.hom.logPullback A.data.incl2 B.data.incl2 C.data.incl2 D.data.incl2
    F.offMap G.offMap H.offMap J.offMap F.hom.incl2_natural G.hom.incl2_natural
    H.hom.incl2_natural J.hom.incl2_natural ?_ (incl2_injective D.data)
  have hsq : openComplementMap H.open_le ≫ openComplementMap F.open_le =
      openComplementMap J.open_le ≫ openComplementMap G.open_le := by
    rw [openComplementMap_comp, openComplementMap_comp]
  exact (pullbackChainMap_square (openComplement_structure F.open_le)
    (openComplement_structure G.open_le) (openComplement_structure H.open_le)
    (openComplement_structure J.open_le) hsq
    A.data.covU B.data.covU C.data.covU D.data.covU
    F.hom.ρ F.hom.hρU G.hom.ρ G.hom.hρU H.hom.ρ H.hom.hρU J.hom.ρ J.hom.hρU hidx).symm

theorem OpenDivisorRestriction.ambient_square {A B C D : OpenDivisorModel}
    (F : OpenDivisorRestriction A B) (G : OpenDivisorRestriction A C)
    (H : OpenDivisorRestriction B D) (J : OpenDivisorRestriction C D)
    (hidx : F.index ∘ H.index = G.index ∘ J.index) :
    (ambientRestriction J.hom).comp (ambientRestriction G.hom) =
      (ambientRestriction H.hom).comp (ambientRestriction F.hom) := by
  have hsq : ambientP5L.homOfLE H.open_le ≫ ambientP5L.homOfLE F.open_le =
      ambientP5L.homOfLE J.open_le ≫ ambientP5L.homOfLE G.open_le := by
    rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE]
  exact (pullbackChainMap_square (openAmbient_structure F.open_le)
    (openAmbient_structure G.open_le) (openAmbient_structure H.open_le)
    (openAmbient_structure J.open_le) hsq A.data.covM B.data.covM C.data.covM D.data.covM
    F.hom.ρ F.hom.hρM G.hom.ρ G.hom.hρM H.hom.ρ H.hom.hρM J.hom.ρ J.hom.hρM hidx).symm

theorem OpenDivisorRestriction.divisor_square {A B C D : OpenDivisorModel}
    (F : OpenDivisorRestriction A B) (G : OpenDivisorRestriction A C)
    (H : OpenDivisorRestriction B D) (J : OpenDivisorRestriction C D)
    (hidx : F.index ∘ H.index = G.index ∘ J.index) :
    (divisorRestriction J.hom).comp (divisorRestriction G.hom) =
      (divisorRestriction H.hom).comp (divisorRestriction F.hom) := by
  have hsq : QcrGysinClass.ambientXL.homOfLE (ambientToProjective.preimage_mono H.open_le) ≫
        QcrGysinClass.ambientXL.homOfLE (ambientToProjective.preimage_mono F.open_le) =
      QcrGysinClass.ambientXL.homOfLE (ambientToProjective.preimage_mono J.open_le) ≫
        QcrGysinClass.ambientXL.homOfLE (ambientToProjective.preimage_mono G.open_le) := by
    rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE]
  exact (pullbackChainMap_square (openHypersurface_structure F.open_le)
    (openHypersurface_structure G.open_le) (openHypersurface_structure H.open_le)
    (openHypersurface_structure J.open_le) hsq A.data.covZ B.data.covZ C.data.covZ D.data.covZ
    F.hom.ρ F.hom.hρZ G.hom.ρ G.hom.hρZ H.hom.ρ H.hom.hρZ J.hom.ρ J.hom.hρZ hidx).symm

/-- Four geometric restrictions with a strict equality of their chart-index composites. -/
structure OpenDivisorSquare where
  A : OpenDivisorModel
  B : OpenDivisorModel
  C : OpenDivisorModel
  D : OpenDivisorModel
  f : OpenDivisorRestriction A B
  g : OpenDivisorRestriction A C
  h : OpenDivisorRestriction B D
  k : OpenDivisorRestriction C D
  index_comm : f.index ∘ h.index = g.index ∘ k.index

def OpenDivisorSquare.ambientSquare (Q : OpenDivisorSquare) : KChainSquare GenericField where
  A := cechDeRhamComplex (Q.A.W.ι ≫ sAmbientP5L) Q.A.data.covM
  B := cechDeRhamComplex (Q.B.W.ι ≫ sAmbientP5L) Q.B.data.covM
  C := cechDeRhamComplex (Q.C.W.ι ≫ sAmbientP5L) Q.C.data.covM
  D := cechDeRhamComplex (Q.D.W.ι ≫ sAmbientP5L) Q.D.data.covM
  f := ambientRestriction Q.f.hom
  g := ambientRestriction Q.g.hom
  h := ambientRestriction Q.h.hom
  k := ambientRestriction Q.k.hom
  comm := OpenDivisorRestriction.ambient_square Q.f Q.g Q.h Q.k Q.index_comm

def OpenDivisorSquare.logSquare (Q : OpenDivisorSquare) : KChainSquare GenericField where
  A := Q.A.data.logComplex
  B := Q.B.data.logComplex
  C := Q.C.data.logComplex
  D := Q.D.data.logComplex
  f := Q.f.hom.logPullback
  g := Q.g.hom.logPullback
  h := Q.h.hom.logPullback
  k := Q.k.hom.logPullback
  comm := OpenDivisorRestriction.log_square Q.f Q.g Q.h Q.k Q.index_comm

def OpenDivisorSquare.divisorSquare (Q : OpenDivisorSquare) : KChainSquare GenericField where
  A := cechDeRhamComplex ((ambientToProjective ⁻¹ᵁ Q.A.W).ι ≫ sAmbientXL) Q.A.data.covZ
  B := cechDeRhamComplex ((ambientToProjective ⁻¹ᵁ Q.B.W).ι ≫ sAmbientXL) Q.B.data.covZ
  C := cechDeRhamComplex ((ambientToProjective ⁻¹ᵁ Q.C.W).ι ≫ sAmbientXL) Q.C.data.covZ
  D := cechDeRhamComplex ((ambientToProjective ⁻¹ᵁ Q.D.W).ι ≫ sAmbientXL) Q.D.data.covZ
  f := divisorRestriction Q.f.hom
  g := divisorRestriction Q.g.hom
  h := divisorRestriction Q.h.hom
  k := divisorRestriction Q.k.hom
  comm := OpenDivisorRestriction.divisor_square Q.f Q.g Q.h Q.k Q.index_comm

def OpenDivisorSquare.shiftedSquare (Q : OpenDivisorSquare) : KChainSquare GenericField :=
  shiftTwoSquare Q.divisorSquare

end QcrGysinBTDivisorRoof

end DivisorRoof

section DivisorRoofClose

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrHypersurfaceResidue QcrGysinBTFinal QcrGysinBTDivisorNorm
open QcrGysinBTDivisorRoof QcrGysinBTGlobalEnlargeDet

namespace QcrGysinBTDivisorRoofClose
/-- Seal a checked value together with its defining equality. -/
opaque checkedValue {α : Type} (a : α) : {x : α // x = a} := ⟨a, rfl⟩
def sealed {α : Type} (a : α) : α := (checkedValue a).val
theorem checkedValue_eq {α : Type} (a : α) : (checkedValue a).val = a :=
  (checkedValue a).property

private theorem intCases2 {P : ℤ → Prop}
    (hn : ∀ k, P (Int.negSucc k))
    (h0 : P 0) (h1 : P 1)
    (hp : ∀ k, P (Int.ofNat (k + 2))) : ∀ i, P i := fun
  | Int.negSucc k => hn k
  | Int.ofNat 0 => h0
  | Int.ofNat 1 => h1
  | Int.ofNat (k + 2) => hp k

private theorem intCases3 {P : ℤ → Prop}
    (hn : ∀ k, P (Int.negSucc k))
    (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (hp : ∀ k, P (Int.ofNat (k + 3))) : ∀ i, P i := fun
  | Int.negSucc k => hn k
  | Int.ofNat 0 => h0
  | Int.ofNat 1 => h1
  | Int.ofNat 2 => h2
  | Int.ofNat (k + 3) => hp k

private theorem threeCases {P : Fin 3 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := fun
  | 0 => h0
  | 1 => h1
  | 2 => h2

private theorem fourCases {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := fun
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3

private theorem four_presentations {A₀ A₁ A₂ A₃ A₄ B₀ B₁ B₂ B₃ B₄ : Type}
    (e₀ : A₀ ≃ B₀) (e₁ : A₁ ≃ B₁) (e₂ : A₂ ≃ B₂) (e₃ : A₃ ≃ B₃) (e₄ : A₄ ≃ B₄)
    (f₀ : A₀ → A₁) (f₁ : A₁ → A₂) (f₂ : A₂ → A₃) (f₃ : A₃ → A₄)
    (g₀ : B₀ → B₁) (g₁ : B₁ → B₂) (g₂ : B₂ → B₃) (g₃ : B₃ → B₄)
    (h₀ : ∀ x, f₀ x = e₁.symm (g₀ (e₀ x)))
    (h₁ : ∀ x, f₁ x = e₂.symm (g₁ (e₁ x)))
    (h₂ : ∀ x, f₂ x = e₃.symm (g₂ (e₂ x)))
    (h₃ : ∀ x, f₃ x = e₄.symm (g₃ (e₃ x))) (x : A₀) :
    f₃ (f₂ (f₁ (f₀ x))) = e₄.symm (g₃ (g₂ (g₁ (g₀ (e₀ x))))) := by
  rw [h₃, h₂, h₁, h₀]
  simp only [Equiv.apply_symm_apply]

private theorem cancel_roof {RA RD SA SD TA TD : Type}
    (ea : RA ≃ SA) (ed : RD ≃ SD)
    (δr : RD → RA) (δs : SD → SA) (δt : TD → TA)
    (pa : RA → TA) (pd : RD → TD)
    (hn : ∀ w, ea (δr w) = δs (ed w))
    (hr : ∀ x, pa (ea.symm (δs x)) = δt (pd (ed.symm x))) (w : RD) :
    pa (δr w) = δt (pd w) := by
  have h := hr (ed w)
  rw [← hn, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact h

private theorem enlarge_source_of_boundary {A B C : Type}
    (e : A ≃ B) {E : A → C} (E' : A → C) (he : E' = E)
    {a : A} {b : B} {s t : C} (hs : s = E a) (hn : E' (e.symm b) = t)
    (hx : e a = b) : s = t := by
  have ha : a = e.symm b := by rw [← hx, Equiv.symm_apply_apply]
  exact hs.trans ((congrArg E ha).trans ((congrFun he _).symm.trans hn))

private theorem natural_of_residue {RA RD SA SD DA DD TA TD : Type}
    (eA : SA ≃ DA) (eD : SD ≃ DD)
    (rA : RA → SA) (rD : RD → SD) (pA : RA → TA) (pD : RD → TD)
    (δR : RD → RA) (δS : SD → SA) (δT : TD → TA) (gA : DA → TA) (gD : DD → TD)
    (hsurj : Function.Surjective rD)
    (hA : ∀ w, gA (eA (rA w)) = pA w) (hD : ∀ w, gD (eD (rD w)) = pD w)
    (hr : ∀ w, rA (δR w) = δS (rD w))
    (hp : ∀ w, pA (δR w) = δT (pD w)) (x : DD) :
    gA (eA (δS (eD.symm x))) = δT (gD x) := by
  obtain ⟨w, hw⟩ := hsurj (eD.symm x)
  have hx : eD (rD w) = x := hw ▸ eD.apply_symm_apply x
  calc
    gA (eA (δS (eD.symm x))) = gA (eA (δS (rD w))) := congrArg (fun y => gA (eA (δS y))) hw.symm
    _ = gA (eA (rA (δR w))) := congrArg (fun y => gA (eA y)) (hr w).symm
    _ = pA (δR w) := hA _
    _ = δT (pD w) := hp w
    _ = δT (gD x) := congrArg δT ((hD w).symm.trans (congrArg gD hx))

private theorem canonical_naturality {A D X Y TA TD U V : Type}
    (eA : A ≃ X) (eD : D ≃ Y) (fA : TA ≃ U) (fD : TD ≃ V)
    (δ : D → A) (δT : TD → TA) (gA : A → TA) (gD : D → TD)
    (GA : X → U) (GD : Y → V)
    (hA : ∀ x, GA x = fA (gA (eA.symm x)))
    (hD : ∀ x, GD x = fD (gD (eD.symm x)))
    (hn : ∀ x, gA (δ x) = δT (gD x)) (x : Y) :
    GA (eA (δ (eD.symm x))) = fA (δT (fD.symm (GD x))) := by
  rw [hA, hD, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hn]

private theorem formula_of_presentations {A B X Y RA RB : Type}
    (ea : A ≃ RA) (eb : B ≃ RB) (ca : RA ≃ X) (cb : RB ≃ Y)
    (g : RA → RB) (G : X → Y) (g' : A → B) (ca' : A ≃ X) (cb' : B ≃ Y)
    (hG : ∀ x, G x = cb (g (ca.symm x)))
    (hg : ∀ x, g' x = eb.symm (g (ea x)))
    (ha : ∀ x, ca'.symm x = ea.symm (ca.symm x))
    (hb : ∀ x, cb' x = cb (eb x)) (x : X) :
    G x = cb' (g' (ca'.symm x)) := by
  rw [hb, hg, ha, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact hG x

section Cohomology
attribute [local implicit_reducible] shiftTwoSquare
variable {K : Type} [CommRing K]
def Cohom (C : KComplex K) (n : ℤ) : Type := C.H n
def cohomRepr (C : KComplex K) (n : ℤ) : Cohom C n ≃ C.H n :=
  @sealed (Cohom C n ≃ C.H n) (Equiv.refl _)

def liftMap (C D : KComplex K) (n m : ℤ) (f : C.H n →ₗ[K] D.H m) :
    Cohom C n → Cohom D m :=
  sealed (fun x => (cohomRepr D m).symm (f (cohomRepr C n x)))

theorem liftMap_apply (C D : KComplex K) (n m : ℤ) (f : C.H n →ₗ[K] D.H m)
    (x : Cohom C n) :
    liftMap C D n m f x = (cohomRepr D m).symm (f (cohomRepr C n x)) :=
  congrArg (fun g : Cohom C n → Cohom D m => g x) (@checkedValue_eq _ _)

def liftEquiv (C D : KComplex K) (n m : ℤ) (e : C.H n ≃ₗ[K] D.H m) :
    Cohom C n ≃ Cohom D m :=
  sealed ((cohomRepr C n).trans (e.toEquiv.trans (cohomRepr D m).symm))

theorem liftEquiv_apply (C D : KComplex K) (n m : ℤ) (e : C.H n ≃ₗ[K] D.H m)
    (x : Cohom C n) :
    liftEquiv C D n m e x = (cohomRepr D m).symm (e (cohomRepr C n x)) :=
  congrArg (fun g : Cohom C n ≃ Cohom D m => g x) (@checkedValue_eq _ _)

theorem liftEquiv_symm_apply (C D : KComplex K) (n m : ℤ) (e : C.H n ≃ₗ[K] D.H m)
    (x : Cohom D m) :
    (liftEquiv C D n m e).symm x = (cohomRepr C n).symm (e.symm (cohomRepr D m x)) := by
  apply (liftEquiv C D n m e).injective
  rw [Equiv.apply_symm_apply, liftEquiv_apply]
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

def canonicalEquiv (C : KComplex K) (n : ℤ) (V : Type) [AddCommGroup V] [Module K V]
    (e : C.H n ≃ₗ[K] V) : Cohom C n ≃ V := sealed ((cohomRepr C n).trans e.toEquiv)

theorem canonicalEquiv_apply (C : KComplex K) (n : ℤ) (V : Type)
    [AddCommGroup V] [Module K V] (e : C.H n ≃ₗ[K] V) (x : Cohom C n) :
    canonicalEquiv C n V e x = e (cohomRepr C n x) :=
  congrArg (fun g : Cohom C n ≃ V => g x) (@checkedValue_eq _ _)

theorem canonicalEquiv_symm_apply (C : KComplex K) (n : ℤ) (V : Type)
    [AddCommGroup V] [Module K V] (e : C.H n ≃ₗ[K] V) (x : V) :
    (canonicalEquiv C n V e).symm x = (cohomRepr C n).symm (e.symm x) := by
  apply (canonicalEquiv C n V e).injective
  rw [Equiv.apply_symm_apply, canonicalEquiv_apply]
  simp only [Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

def cohomMap {C D : KComplex K} (f : KChainMap C D) (n : ℤ) := liftMap C D n n (f.mapH n)
def shiftTen (C : KComplex K) := liftEquiv (shiftTwo C) C 12 10 (shiftTwoEquivTen C)
def shiftNine (C : KComplex K) := liftEquiv (shiftTwo C) C 11 9 (shiftTwoEquivNine C)
def mvEleven (S : KChainSquare K) (h : S.comparison.IsQuasiIso) :=
  liftMap S.D S.A 11 12 (mayerVietorisConnecting S h 11)
def mvNine (S : KChainSquare K) (h : S.comparison.IsQuasiIso) :=
  liftMap S.D S.A 9 10 (mayerVietorisConnecting S h 9)

theorem cohomMap_comp {A B C : KComplex K} (f : KChainMap A B) (g : KChainMap B C)
    (n : ℤ) (x : Cohom A n) :
    cohomMap (g.comp f) n x = cohomMap g n (cohomMap f n x) := by
  simp only [cohomMap, liftMap_apply, Equiv.apply_symm_apply]
  rw [KChainMap.mapH_comp]
  rfl

private def squareMapComp {R S T : KChainSquare K} (r : R.Map S) (u : S.Map T) : R.Map T where
  a := u.a.comp r.a
  b := u.b.comp r.b
  c := u.c.comp r.c
  d := u.d.comp r.d
  comm_f := by rw [KChainMap.comp_assoc, r.comm_f, ← KChainMap.comp_assoc, u.comm_f, KChainMap.comp_assoc]
  comm_g := by rw [KChainMap.comp_assoc, r.comm_g, ← KChainMap.comp_assoc, u.comm_g, KChainMap.comp_assoc]
  comm_h := by rw [KChainMap.comp_assoc, r.comm_h, ← KChainMap.comp_assoc, u.comm_h, KChainMap.comp_assoc]
  comm_k := by rw [KChainMap.comp_assoc, r.comm_k, ← KChainMap.comp_assoc, u.comm_k, KChainMap.comp_assoc]

theorem mvEleven_natural {S T : KChainSquare K} (j : S.Map T)
    (hS : S.comparison.IsQuasiIso) (hT : T.comparison.IsQuasiIso) (x : Cohom S.D 11) :
    cohomMap j.a 12 (mvEleven S hS x) = mvEleven T hT (cohomMap j.d 11 x) := by
  simp only [cohomMap, mvEleven, liftMap_apply, Equiv.apply_symm_apply]
  exact congrArg (cohomRepr T.A 12).symm
    (QcrGysinBTMVSource.mayerVietorisConnecting_natural j hS hT 11 (cohomRepr S.D 11 x))

theorem mvEleven_shiftTwo (S : KChainSquare K) (hS : S.comparison.IsQuasiIso)
    (hShift : (shiftTwoSquare S).comparison.IsQuasiIso) (x : Cohom S.D 9) :
    shiftTen S.A (mvEleven (shiftTwoSquare S) hShift ((shiftNine S.D).symm x)) =
      mvNine S hS x := by
  dsimp only [shiftTwoSquare]
  simp only [shiftTen, shiftNine, mvEleven, mvNine, liftMap_apply, liftEquiv_apply,
    liftEquiv_symm_apply, Equiv.apply_symm_apply]
  exact congrArg (cohomRepr S.A 10).symm
    (QcrGysinBTDivisorRoof.mayerVietorisConnecting_shiftTwo S hS hShift (cohomRepr S.D 9 x))

private theorem cohomMap_surjective {C D : KComplex K} {f : KChainMap C D}
    (h : f.IsQuasiIso) (n : ℤ) : Function.Surjective (cohomMap f n) := by
  intro y
  obtain ⟨x, hx⟩ := (h n).2 (cohomRepr D n y)
  refine ⟨(cohomRepr C n).symm x, ?_⟩
  simp only [cohomMap, liftMap_apply, Equiv.apply_symm_apply]
  exact (congrArg (cohomRepr D n).symm hx).trans ((cohomRepr D n).symm_apply_apply y)

/-- The roof on a residue representative, after cancelling its inverse residues. -/
theorem roofForward {R S T : KChainSquare K} (r : R.Map S) (p : R.Map T)
    (hR : R.comparison.IsQuasiIso) (hS : S.comparison.IsQuasiIso)
    (hT : T.comparison.IsQuasiIso) (hrA : r.a.IsQuasiIso) (hrD : r.d.IsQuasiIso)
    (w : Cohom R.D 11) :
    cohomMap p.a 12 (mvEleven R hR w) = mvEleven T hT (cohomMap p.d 11 w) := by
  simp only [cohomMap, mvEleven, liftMap_apply, Equiv.apply_symm_apply]
  apply congrArg (cohomRepr T.A 12).symm
  exact cancel_roof (hrA.equiv 12).toEquiv (hrD.equiv 11).toEquiv
    (mayerVietorisConnecting R hR 11) (mayerVietorisConnecting S hS 11)
    (mayerVietorisConnecting T hT 11) (p.a.mapH 12) (p.d.mapH 11)
    (QcrGysinBTMVSource.mayerVietorisConnecting_natural r hR hS 11)
    (connecting_roof r p hR hS hT hrA hrD 11) (cohomRepr R.D 11 w)

def cohomCast {C D : KComplex K} (h : C = D) (n : ℤ) : Cohom C n ≃ Cohom D n := by
  subst D
  exact Equiv.refl _

def castChainMap {A B C D : KComplex K} (hA : A = C) (hB : B = D)
    (f : KChainMap A B) : KChainMap C D := by subst C; subst D; exact f

def mvAt (S : KChainSquare K) (h : S.comparison.IsQuasiIso)
    (A D : KComplex K) (ea : S.A = A) (ed : S.D = D) :
    Cohom D 11 → Cohom A 12 :=
  @sealed (Cohom D 11 → Cohom A 12)
    (fun x => cohomCast ea 12 (mvEleven S h ((cohomCast ed 11).symm x)))

def mvNineAt (S : KChainSquare K) (h : S.comparison.IsQuasiIso)
    (A D : KComplex K) (ea : S.A = A) (ed : S.D = D) :
    Cohom D 9 → Cohom A 10 :=
  @sealed (Cohom D 9 → Cohom A 10)
    (fun x => cohomCast ea 10 (mvNine S h ((cohomCast ed 9).symm x)))

theorem mvAt_def (S : KChainSquare K) (h : S.comparison.IsQuasiIso)
    (A D : KComplex K) (ea : S.A = A) (ed : S.D = D) :
    mvAt S h A D ea ed = (fun x => cohomCast ea 12 (mvEleven S h ((cohomCast ed 11).symm x))) :=
  @checkedValue_eq (Cohom D 11 → Cohom A 12) _

theorem mvNineAt_def (S : KChainSquare K) (h : S.comparison.IsQuasiIso)
    (A D : KComplex K) (ea : S.A = A) (ed : S.D = D) :
    mvNineAt S h A D ea ed = (fun x => cohomCast ea 10 (mvNine S h ((cohomCast ed 9).symm x))) :=
  @checkedValue_eq (Cohom D 9 → Cohom A 10) _

theorem roofForwardAt {R S T : KChainSquare K} (r : R.Map S) (p : R.Map T)
    (hR : R.comparison.IsQuasiIso) (hS : S.comparison.IsQuasiIso)
    (hT : T.comparison.IsQuasiIso) (hrA : r.a.IsQuasiIso) (hrD : r.d.IsQuasiIso)
    (A D B E : KComplex K) (ea : R.A = A) (ed : R.D = D) (eb : T.A = B) (ee : T.D = E)
    (a : KChainMap A B) (d : KChainMap D E)
    (ha : castChainMap ea eb p.a = a) (hd : castChainMap ed ee p.d = d)
    (x : Cohom D 11) :
    cohomMap a 12 (mvAt R hR A D ea ed x) =
      mvAt T hT B E eb ee (cohomMap d 11 x) := by
  subst A; subst D; subst B; subst E; subst a; subst d
  rw [mvAt_def, mvAt_def]
  exact roofForward r p hR hS hT hrA hrD x

theorem mvAt_shiftTwo (S : KChainSquare K) (hS : S.comparison.IsQuasiIso)
    (hShift : (shiftTwoSquare S).comparison.IsQuasiIso)
    (A D : KComplex K) (ea : S.A = A) (ed : S.D = D) (x : Cohom D 9) :
    shiftTen A (mvAt (shiftTwoSquare S) hShift (shiftTwo A) (shiftTwo D)
      (congrArg shiftTwo ea) (congrArg shiftTwo ed) ((shiftNine D).symm x)) =
      mvNineAt S hS A D ea ed x := by
  subst A; subst D
  dsimp only [shiftTwoSquare]
  rw [mvAt_def, mvNineAt_def]
  exact mvEleven_shiftTwo S hS hShift x

end Cohomology
attribute [local irreducible] Cohom cohomRepr cohomMap shiftTen shiftNine mvEleven mvNine
attribute [local irreducible] cohomCast castChainMap mvAt mvNineAt

namespace Core
variable {K : Type} [Field K] [CharZero K]

-- These geometric bundles are used through projections only.
set_option genInjectivity false
set_option genSizeOf false

attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local irreducible] cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KComplex.fib KComplex.fibMap KComplex.fibProj KChainMap.mapH
attribute [local irreducible] SmoothDivisorData.incl1 SmoothDivisorData.logComplex
attribute [local irreducible] SmoothDivisorData.logBicomplex SmoothDivisorData.fibResMap
attribute [local irreducible] pullbackChainMap SmoothDivisorHom.logPullback
attribute [local irreducible] doubleFiberProjection supportedResidueChain

structure Model (K : Type) [Field K] where
  M : Scheme
  U : Scheme
  Z : Scheme
  [sepM : M.IsSeparated]
  [sepU : U.IsSeparated]
  [sepZ : Z.IsSeparated]
  sM : M ⟶ Spec (CommRingCat.of K)
  sU : U ⟶ Spec (CommRingCat.of K)
  sZ : Z ⟶ Spec (CommRingCat.of K)
  j : U ⟶ M
  i : Z ⟶ M
  hj : j ≫ sM = sU
  hi : i ≫ sM = sZ
  data : SmoothDivisorData (K := K) hj hi

attribute [instance] Model.sepM Model.sepU Model.sepZ

structure Hom (D E : Model K) where
  fM : E.M ⟶ D.M
  fU : E.U ⟶ D.U
  fZ : E.Z ⟶ D.Z
  hfM : fM ≫ D.sM = E.sM
  hfU : fU ≫ D.sU = E.sU
  hfZ : fZ ≫ D.sZ = E.sZ
  hom : SmoothDivisorHom D.data E.data hfM hfU hfZ

def SquareFaceProp (A B C D : Model K)
    (f : Hom A B) (g : Hom A C) (h : Hom B D) (k : Hom C D) (v : Fin 3) : Prop :=
  ![((ambientRestriction k.hom).comp (ambientRestriction g.hom) =
    (ambientRestriction h.hom).comp (ambientRestriction f.hom)),
    (k.hom.logPullback.comp g.hom.logPullback =
    h.hom.logPullback.comp f.hom.logPullback),
    ((divisorRestriction k.hom).comp (divisorRestriction g.hom) =
    (divisorRestriction h.hom).comp (divisorRestriction f.hom))] v

structure Square (K : Type) [Field K] where
  A : Model K
  B : Model K
  C : Model K
  D : Model K
  f : Hom A B
  g : Hom A C
  h : Hom B D
  k : Hom C D
  faces : ∀ v : Fin 3, SquareFaceProp A B C D f g h k v

namespace Square

abbrev ambient_comm (Q : Square K) := Q.faces 0
abbrev log_comm (Q : Square K) := Q.faces 1
abbrev divisor_comm (Q : Square K) := Q.faces 2

def ambient (Q : Square K) : KChainSquare K where
  A := cechDeRhamComplex Q.A.sM Q.A.data.covM
  B := cechDeRhamComplex Q.B.sM Q.B.data.covM
  C := cechDeRhamComplex Q.C.sM Q.C.data.covM
  D := cechDeRhamComplex Q.D.sM Q.D.data.covM
  f := ambientRestriction Q.f.hom
  g := ambientRestriction Q.g.hom
  h := ambientRestriction Q.h.hom
  k := ambientRestriction Q.k.hom
  comm := Q.ambient_comm

def log (Q : Square K) : KChainSquare K where
  A := Q.A.data.logComplex
  B := Q.B.data.logComplex
  C := Q.C.data.logComplex
  D := Q.D.data.logComplex
  f := Q.f.hom.logPullback
  g := Q.g.hom.logPullback
  h := Q.h.hom.logPullback
  k := Q.k.hom.logPullback
  comm := Q.log_comm

def divisor (Q : Square K) : KChainSquare K where
  A := cechDeRhamComplex Q.A.sZ Q.A.data.covZ
  B := cechDeRhamComplex Q.B.sZ Q.B.data.covZ
  C := cechDeRhamComplex Q.C.sZ Q.C.data.covZ
  D := cechDeRhamComplex Q.D.sZ Q.D.data.covZ
  f := divisorRestriction Q.f.hom
  g := divisorRestriction Q.g.hom
  h := divisorRestriction Q.h.hom
  k := divisorRestriction Q.k.hom
  comm := Q.divisor_comm

attribute [local semireducible] cechDeRhamComplex

def shifted (Q : Square K) : KChainSquare K where
  A := Q.A.data.shift2Z
  B := Q.B.data.shift2Z
  C := Q.C.data.shift2Z
  D := Q.D.data.shift2Z
  f := Q.f.hom.shift2ZPullback
  g := Q.g.hom.shift2ZPullback
  h := Q.h.hom.shift2ZPullback
  k := Q.k.hom.shift2ZPullback
  comm := KChainMap.ext (intCases2
    (fun _ => LinearMap.ext fun _ => rfl)
    (LinearMap.ext fun _ => rfl)
    (LinearMap.ext fun _ => rfl)
    (fun n => congrArg (fun f => f.f (Int.ofNat n)) Q.divisor_comm))

attribute [local irreducible] cechDeRhamComplex SmoothDivisorData.shift2Z
attribute [local irreducible] SmoothDivisorHom.shift2ZPullback

def inclusion (Q : Square K) : Q.ambient.Map Q.log where
  a := Q.A.data.incl1
  b := Q.B.data.incl1
  c := Q.C.data.incl1
  d := Q.D.data.incl1
  comm_f := Q.f.hom.incl1_natural
  comm_g := Q.g.hom.incl1_natural
  comm_h := Q.h.hom.incl1_natural
  comm_k := Q.k.hom.incl1_natural

def residue (Q : Square K) : Q.inclusion.fiber.Map Q.shifted where
  a := Q.A.data.fibResMap
  b := Q.B.data.fibResMap
  c := Q.C.data.fibResMap
  d := Q.D.data.fibResMap
  comm_f := Q.f.hom.fibResMap_natural
  comm_g := Q.g.hom.fibResMap_natural
  comm_h := Q.h.hom.fibResMap_natural
  comm_k := Q.k.hom.fibResMap_natural
end Square

namespace Hom
private theorem ofNat_add_one_sub_one (n : ℕ) :
    Int.ofNat (n + 1) - 1 = Int.ofNat n := by
  change (↑(n + 1) : ℤ) - 1 = ↑n
  omega
omit [CharZero K] in
private theorem dEq_transport (C : KComplex K) {i k j : ℤ}
    (h : i = k) (h₂ : i + 1 = j) (h₃ : k + 1 = j) (x : C.obj i) :
    C.dEq h₂ x = C.dEq h₃ (C.objEq h x) := by
  subst k
  rfl
omit [CharZero K] in
private theorem objEq_comp (C : KComplex K) {i j k : ℤ}
    (h : i = j) (h' : j = k) (x : C.obj i) :
    C.objEq h' (C.objEq h x) = C.objEq (h.trans h') x := by
  subst j
  subst k
  rfl
omit [CharZero K] in
private theorem objEq_map {C D : KComplex K} (f : KChainMap C D)
    {i j : ℤ} (h : i = j) (x : C.obj i) :
    D.objEq h (f.f i x) = f.f j (C.objEq h x) := by subst j; rfl
omit [CharZero K] in
private theorem objEq_symm_map {C D : KComplex K} (f : KChainMap C D)
    {i j : ℤ} (h : i = j) (x : C.obj j) :
    (D.objEq h).symm (f.f j x) = f.f i ((C.objEq h).symm x) := by subst j; rfl
variable {D E : Model K} (F : Hom D E)
attribute [local semireducible] KComplex.fib KComplex.fibMap cechDeRhamComplex
attribute [local implicit_reducible] KComplex.fib KComplex.fibMap cechDeRhamComplex
attribute [local implicit_reducible] SmoothDivisorData.shift2Z SmoothDivisorData.shift2ZObj
attribute [local implicit_reducible] KBicomplex.tot KComplex.ofNat KComplex.ofNatObj

private def fiberShiftMap (n : ℤ) :
    (KComplex.fib F.hom.shift2ZPullback).obj n →ₗ[K]
      (shiftTwo (KComplex.fib (divisorRestriction F.hom))).obj n :=
  match n with
    | Int.negSucc _ => 0
    | Int.ofNat 0 => 0
    | Int.ofNat 1 => 0
    | Int.ofNat 2 => (LinearMap.id :
        (cechDeRhamComplex D.sZ D.data.covZ).obj 0 × PUnit →ₗ[K] _)
    | Int.ofNat (n + 3) =>
      (LinearEquiv.prodCongr
        (LinearEquiv.refl K ((cechDeRhamComplex D.sZ D.data.covZ).obj (Int.ofNat (n + 1))))
        ((E.data.shift2Z.objEq (ofNat_add_one_sub_one (n + 2))).trans
          ((cechDeRhamComplex E.sZ E.data.covZ).objEq
            (ofNat_add_one_sub_one n)).symm)).toLinearMap

/-- Collapse the contractible padding of the shifted support fiber. -/
def fiberShift : KChainMap (KComplex.fib F.hom.shift2ZPullback)
    (shiftTwo (KComplex.fib (divisorRestriction F.hom))) where
  f := F.fiberShiftMap
  comm := intCases3
    (fun
      | 0 => LinearMap.ext fun _ => rfl
      | n + 1 => LinearMap.ext fun _ => rfl)
    (LinearMap.ext fun _ => rfl)
    (LinearMap.ext fun _ =>
        Prod.ext rfl (@Subsingleton.elim PUnit inferInstance _ _))
    (LinearMap.ext fun _ => rfl)
    (fun n => by
      apply LinearMap.ext
      intro x
      change (cechDeRhamComplex D.sZ D.data.covZ).obj (Int.ofNat (n + 1)) ×
        E.data.shift2Z.obj (Int.ofNat (n + 3) - 1) at x
      apply Prod.ext
      · rfl
      · let C := cechDeRhamComplex E.sZ E.data.covZ
        let S := E.data.shift2Z
        apply (C.objEq (ofNat_add_one_sub_one (n + 1))).injective
        change C.objEq (ofNat_add_one_sub_one (n + 1))
            ((C.objEq (add_sub_cancel_right (Int.ofNat (n + 1)) 1).symm)
              ((divisorRestriction F.hom).f (Int.ofNat (n + 1)) x.1 -
                C.dEq (sub_add_cancel (Int.ofNat (n + 1)) 1)
                  ((C.objEq (ofNat_add_one_sub_one n)).symm
                    (S.objEq (ofNat_add_one_sub_one (n + 2)) x.2)))) =
          C.objEq (ofNat_add_one_sub_one (n + 1))
            ((C.objEq (ofNat_add_one_sub_one (n + 1))).symm
              (S.objEq (ofNat_add_one_sub_one (n + 3))
                ((S.objEq (add_sub_cancel_right (Int.ofNat (n + 3)) 1).symm)
                  (F.hom.shift2ZPullback.f (Int.ofNat (n + 3)) x.1 -
                    S.dEq (sub_add_cancel (Int.ofNat (n + 3)) 1) x.2))))
        simp only [LinearEquiv.apply_symm_apply, objEq_comp, KComplex.objEq_refl,
          LinearEquiv.refl_apply]
        rw [dEq_transport C (ofNat_add_one_sub_one n) _ rfl,
          dEq_transport S (ofNat_add_one_sub_one (n + 2)) _ rfl]
        simp only [LinearEquiv.apply_symm_apply]
        rfl)

omit [CharZero K] in
theorem fiberShift_qi : F.fiberShift.IsQuasiIso := by
  apply KChainMap.isQuasiIso_of_bijective
  exact intCases3
    (fun _ => by
        change Function.Bijective (0 : PUnit × PUnit →ₗ[K] PUnit)
        exact Function.bijective_of_subsingleton' (fun _ : PUnit × PUnit => (0 : PUnit)))
    (by
        change Function.Bijective (0 : PUnit × PUnit →ₗ[K] PUnit)
        exact Function.bijective_of_subsingleton' (fun _ : PUnit × PUnit => (0 : PUnit)))
    (by
        change Function.Bijective (0 : PUnit × PUnit →ₗ[K] PUnit)
        exact Function.bijective_of_subsingleton' (fun _ : PUnit × PUnit => (0 : PUnit)))
    (Function.bijective_id)
    (fun n => (LinearEquiv.prodCongr
        (LinearEquiv.refl K ((cechDeRhamComplex D.sZ D.data.covZ).obj (Int.ofNat (n + 1))))
        ((E.data.shift2Z.objEq (ofNat_add_one_sub_one (n + 2))).trans
        ((cechDeRhamComplex E.sZ E.data.covZ).objEq
        (ofNat_add_one_sub_one n)).symm)).bijective)

attribute [local semireducible] KChainMap.mapH
omit [CharZero K] in
theorem fiberShift_ten (x : (KComplex.fib F.hom.shift2ZPullback).H 12) :
    shiftTwoEquivTen (KComplex.fib (divisorRestriction F.hom))
      (F.fiberShift.mapH 12 x) = shiftedDivisorSupportEquiv F.hom x := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

omit [CharZero K] in
theorem fiberShift_nine (x : (KComplex.fib F.hom.shift2ZPullback).H 11) :
    shiftTwoEquivNine (KComplex.fib (divisorRestriction F.hom))
      (F.fiberShift.mapH 11 x) = shiftedDivisorSupportEquivNine F.hom x := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

attribute [local semireducible] Cohom cohomMap shiftTen shiftNine

def coverGysin := liftMap (KComplex.fib (divisorRestriction F.hom))
  (KComplex.fib (ambientRestriction F.hom)) 10 12 (supportedGysinCover F.hom)
def coverGysinNine := liftMap (KComplex.fib (divisorRestriction F.hom))
  (KComplex.fib (ambientRestriction F.hom)) 9 11 (supportedGysinCoverNine F.hom)

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

abbrev AmbientClass (v : Hom D E) (n : ℤ) :=
  H_dR_support v.hfM ⟨D.data.covM⟩ ⟨E.data.covM⟩ n
abbrev DivisorClass (v : Hom D E) (n : ℤ) :=
  H_dR_support v.hfZ ⟨D.data.covZ⟩ ⟨E.data.covZ⟩ n

def ambientEquiv (n : ℤ) := canonicalEquiv (KComplex.fib (ambientRestriction F.hom)) n
  (F.AmbientClass n) (H_dR_support_equiv F.hfM ⟨D.data.covM⟩ ⟨E.data.covM⟩
    D.data.covM E.data.covM F.hom.ρ F.hom.hρM n)
def divisorEquiv (n : ℤ) := canonicalEquiv (KComplex.fib (divisorRestriction F.hom)) n
  (F.DivisorClass n) (H_dR_support_equiv F.hfZ ⟨D.data.covZ⟩ ⟨E.data.covZ⟩
    D.data.covZ E.data.covZ F.hom.ρ F.hom.hρZ n)

theorem gysin_eq (x : F.DivisorClass 10) :
    supportedDivisorGysin F.hom ⟨D.data.covM⟩ ⟨E.data.covM⟩
      ⟨D.data.covZ⟩ ⟨E.data.covZ⟩ x =
    F.ambientEquiv 12 (F.coverGysin ((F.divisorEquiv 10).symm x)) :=
  formula_of_presentations
    (cohomRepr (KComplex.fib (divisorRestriction F.hom)) 10)
    (cohomRepr (KComplex.fib (ambientRestriction F.hom)) 12)
    (H_dR_support_equiv F.hfZ ⟨D.data.covZ⟩ ⟨E.data.covZ⟩ D.data.covZ E.data.covZ
      F.hom.ρ F.hom.hρZ 10).toEquiv
    (H_dR_support_equiv F.hfM ⟨D.data.covM⟩ ⟨E.data.covM⟩ D.data.covM E.data.covM
      F.hom.ρ F.hom.hρM 12).toEquiv
    (supportedGysinCover F.hom)
    (supportedDivisorGysin F.hom ⟨D.data.covM⟩ ⟨E.data.covM⟩
      ⟨D.data.covZ⟩ ⟨E.data.covZ⟩)
    F.coverGysin (F.divisorEquiv 10) (F.ambientEquiv 12)
    (fun _ => rfl)
    (liftMap_apply (KComplex.fib (divisorRestriction F.hom))
      (KComplex.fib (ambientRestriction F.hom)) 10 12 (supportedGysinCover F.hom))
    (canonicalEquiv_symm_apply (KComplex.fib (divisorRestriction F.hom)) 10
      (F.DivisorClass 10) (H_dR_support_equiv F.hfZ ⟨D.data.covZ⟩ ⟨E.data.covZ⟩
        D.data.covZ E.data.covZ F.hom.ρ F.hom.hρZ 10))
    (canonicalEquiv_apply (KComplex.fib (ambientRestriction F.hom)) 12
      (F.AmbientClass 12) (H_dR_support_equiv F.hfM ⟨D.data.covM⟩ ⟨E.data.covM⟩
        D.data.covM E.data.covM F.hom.ρ F.hom.hρM 12)) x

theorem gysinNine_eq (x : F.DivisorClass 9) :
    supportedDivisorGysinNine F.hom ⟨D.data.covM⟩ ⟨E.data.covM⟩
      ⟨D.data.covZ⟩ ⟨E.data.covZ⟩ x =
    F.ambientEquiv 11 (F.coverGysinNine ((F.divisorEquiv 9).symm x)) :=
  formula_of_presentations
    (cohomRepr (KComplex.fib (divisorRestriction F.hom)) 9)
    (cohomRepr (KComplex.fib (ambientRestriction F.hom)) 11)
    (H_dR_support_equiv F.hfZ ⟨D.data.covZ⟩ ⟨E.data.covZ⟩ D.data.covZ E.data.covZ
      F.hom.ρ F.hom.hρZ 9).toEquiv
    (H_dR_support_equiv F.hfM ⟨D.data.covM⟩ ⟨E.data.covM⟩ D.data.covM E.data.covM
      F.hom.ρ F.hom.hρM 11).toEquiv
    (supportedGysinCoverNine F.hom)
    (supportedDivisorGysinNine F.hom ⟨D.data.covM⟩ ⟨E.data.covM⟩
      ⟨D.data.covZ⟩ ⟨E.data.covZ⟩)
    F.coverGysinNine (F.divisorEquiv 9) (F.ambientEquiv 11)
    (fun _ => rfl)
    (liftMap_apply (KComplex.fib (divisorRestriction F.hom))
      (KComplex.fib (ambientRestriction F.hom)) 9 11 (supportedGysinCoverNine F.hom))
    (canonicalEquiv_symm_apply (KComplex.fib (divisorRestriction F.hom)) 9
      (F.DivisorClass 9) (H_dR_support_equiv F.hfZ ⟨D.data.covZ⟩ ⟨E.data.covZ⟩
        D.data.covZ E.data.covZ F.hom.ρ F.hom.hρZ 9))
    (canonicalEquiv_apply (KComplex.fib (ambientRestriction F.hom)) 11
      (F.AmbientClass 11) (H_dR_support_equiv F.hfM ⟨D.data.covM⟩ ⟨E.data.covM⟩
        D.data.covM E.data.covM F.hom.ρ F.hom.hρM 11)) x

def normalResidue := F.fiberShift.comp (supportedResidueChain F.hom)

theorem normalResidue_qi : F.normalResidue.IsQuasiIso :=
  F.fiberShift_qi.comp (supportedResidueChain_isQuasiIso F.hom)

theorem normalGysin_residue (w : Cohom (KComplex.fib (logSupportRestriction F.hom)) 12) :
    F.coverGysin (shiftTen (KComplex.fib (divisorRestriction F.hom)) (cohomMap F.normalResidue 12 w)) =
    cohomMap (doubleFiberProjection D.data.incl1 E.data.incl1
        (ambientRestriction F.hom) F.hom.logPullback F.hom.incl1_natural) 12 w := by
  rw [normalResidue, cohomMap_comp]
  have ht := four_presentations
    (cohomRepr (KComplex.fib (logSupportRestriction F.hom)) 12) (cohomRepr (KComplex.fib F.hom.shift2ZPullback) 12)
    (cohomRepr (shiftTwo (KComplex.fib (divisorRestriction F.hom))) 12) (cohomRepr (KComplex.fib (divisorRestriction F.hom)) 10) (cohomRepr (KComplex.fib (ambientRestriction F.hom)) 12)
    (cohomMap (supportedResidueChain F.hom) 12) (cohomMap F.fiberShift 12) (shiftTen (KComplex.fib (divisorRestriction F.hom))) F.coverGysin
    ((supportedResidueChain F.hom).mapH 12) (F.fiberShift.mapH 12) (shiftTwoEquivTen (KComplex.fib (divisorRestriction F.hom))) (supportedGysinCover F.hom)
    (liftMap_apply (KComplex.fib (logSupportRestriction F.hom)) (KComplex.fib F.hom.shift2ZPullback) 12 12 ((supportedResidueChain F.hom).mapH 12))
    (liftMap_apply (KComplex.fib F.hom.shift2ZPullback) (shiftTwo (KComplex.fib (divisorRestriction F.hom))) 12 12 (F.fiberShift.mapH 12))
    (liftEquiv_apply (shiftTwo (KComplex.fib (divisorRestriction F.hom))) (KComplex.fib (divisorRestriction F.hom)) 12 10 (shiftTwoEquivTen (KComplex.fib (divisorRestriction F.hom))))
    (liftMap_apply (KComplex.fib (divisorRestriction F.hom)) (KComplex.fib (ambientRestriction F.hom)) 10 12 (supportedGysinCover F.hom)) w
  exact ht.trans ((congrArg (cohomRepr (KComplex.fib (ambientRestriction F.hom)) 12).symm
    ((congrArg (supportedGysinCover F.hom) (F.fiberShift_ten
      ((supportedResidueChain F.hom).mapH 12 (cohomRepr (KComplex.fib (logSupportRestriction F.hom)) 12 w)))).trans
      (supportedGysinCover_residue F.hom (cohomRepr (KComplex.fib (logSupportRestriction F.hom)) 12 w)))).trans
    (liftMap_apply (KComplex.fib (logSupportRestriction F.hom)) (KComplex.fib (ambientRestriction F.hom)) 12 12 ((doubleFiberProjection D.data.incl1 E.data.incl1
        (ambientRestriction F.hom) F.hom.logPullback F.hom.incl1_natural).mapH 12) w).symm)

theorem normalGysinNine_residue (w : Cohom (KComplex.fib (logSupportRestriction F.hom)) 11) :
    F.coverGysinNine (shiftNine (KComplex.fib (divisorRestriction F.hom)) (cohomMap F.normalResidue 11 w)) =
    cohomMap (doubleFiberProjection D.data.incl1 E.data.incl1
        (ambientRestriction F.hom) F.hom.logPullback F.hom.incl1_natural) 11 w := by
  rw [normalResidue, cohomMap_comp]
  have ht := four_presentations
    (cohomRepr (KComplex.fib (logSupportRestriction F.hom)) 11) (cohomRepr (KComplex.fib F.hom.shift2ZPullback) 11)
    (cohomRepr (shiftTwo (KComplex.fib (divisorRestriction F.hom))) 11) (cohomRepr (KComplex.fib (divisorRestriction F.hom)) 9) (cohomRepr (KComplex.fib (ambientRestriction F.hom)) 11)
    (cohomMap (supportedResidueChain F.hom) 11) (cohomMap F.fiberShift 11) (shiftNine (KComplex.fib (divisorRestriction F.hom))) F.coverGysinNine
    ((supportedResidueChain F.hom).mapH 11) (F.fiberShift.mapH 11) (shiftTwoEquivNine (KComplex.fib (divisorRestriction F.hom))) (supportedGysinCoverNine F.hom)
    (liftMap_apply (KComplex.fib (logSupportRestriction F.hom)) (KComplex.fib F.hom.shift2ZPullback) 11 11 ((supportedResidueChain F.hom).mapH 11))
    (liftMap_apply (KComplex.fib F.hom.shift2ZPullback) (shiftTwo (KComplex.fib (divisorRestriction F.hom))) 11 11 (F.fiberShift.mapH 11))
    (liftEquiv_apply (shiftTwo (KComplex.fib (divisorRestriction F.hom))) (KComplex.fib (divisorRestriction F.hom)) 11 9 (shiftTwoEquivNine (KComplex.fib (divisorRestriction F.hom))))
    (liftMap_apply (KComplex.fib (divisorRestriction F.hom)) (KComplex.fib (ambientRestriction F.hom)) 9 11 (supportedGysinCoverNine F.hom)) w
  exact ht.trans ((congrArg (cohomRepr (KComplex.fib (ambientRestriction F.hom)) 11).symm
    ((congrArg (supportedGysinCoverNine F.hom) (F.fiberShift_nine
      ((supportedResidueChain F.hom).mapH 11 (cohomRepr (KComplex.fib (logSupportRestriction F.hom)) 11 w)))).trans
      (supportedGysinCoverNine_residue F.hom (cohomRepr (KComplex.fib (logSupportRestriction F.hom)) 11 w)))).trans
    (liftMap_apply (KComplex.fib (logSupportRestriction F.hom)) (KComplex.fib (ambientRestriction F.hom)) 11 11 ((doubleFiberProjection D.data.incl1 E.data.incl1
        (ambientRestriction F.hom) F.hom.logPullback F.hom.incl1_natural).mapH 11) w).symm)

end Hom

namespace Square
attribute [local semireducible] KComplex.fib KComplex.fibMap cechDeRhamComplex
attribute [local implicit_reducible] KComplex.fib KComplex.fibMap cechDeRhamComplex
attribute [local implicit_reducible] SmoothDivisorData.shift2Z SmoothDivisorData.shift2ZObj
attribute [local implicit_reducible] KBicomplex.tot KComplex.ofNat KComplex.ofNatObj
omit [CharZero K] in
theorem fiberShift_natural (Q : Square K) :
    Q.h.fiberShift.comp
        (KComplex.fibMap Q.f.hom.shift2ZPullback Q.k.hom.shift2ZPullback Q.shifted.comm.symm) =
      (shiftTwoMap (KComplex.fibMap (divisorRestriction Q.f.hom)
        (divisorRestriction Q.k.hom) Q.divisor_comm.symm)).comp Q.g.fiberShift :=
  KChainMap.ext (intCases3
    (fun _ => LinearMap.ext fun _ => @Subsingleton.elim PUnit inferInstance _ _)
    (LinearMap.ext fun _ => @Subsingleton.elim PUnit inferInstance _ _)
    (LinearMap.ext fun _ => @Subsingleton.elim PUnit inferInstance _ _)
    (LinearMap.ext fun _ =>
        Prod.ext rfl (@Subsingleton.elim PUnit inferInstance _ _))
    (fun n => by
      apply LinearMap.ext
      intro x
      change (cechDeRhamComplex Q.A.sZ Q.A.data.covZ).obj (Int.ofNat (n + 1)) ×
        Q.C.data.shift2Z.obj (Int.ofNat (n + 3) - 1) at x
      apply Prod.ext
      · rfl
      · let C := cechDeRhamComplex Q.C.sZ Q.C.data.covZ
        let D := cechDeRhamComplex Q.D.sZ Q.D.data.covZ
        let S := Q.C.data.shift2Z
        let T := Q.D.data.shift2Z
        change (D.objEq (Hom.ofNat_add_one_sub_one n)).symm
            (T.objEq (Hom.ofNat_add_one_sub_one (n + 2))
              (Q.k.hom.shift2ZPullback.f (Int.ofNat (n + 3) - 1) x.2)) =
          (divisorRestriction Q.k.hom).f (Int.ofNat (n + 1) - 1)
            ((C.objEq (Hom.ofNat_add_one_sub_one n)).symm
              (S.objEq (Hom.ofNat_add_one_sub_one (n + 2)) x.2))
        exact (congrArg (D.objEq (Hom.ofNat_add_one_sub_one n)).symm
          (Hom.objEq_map Q.k.hom.shift2ZPullback
            (Hom.ofNat_add_one_sub_one (n + 2)) x.2)).trans
          (Hom.objEq_symm_map (divisorRestriction Q.k.hom)
            (Hom.ofNat_add_one_sub_one n)
            (S.objEq (Hom.ofNat_add_one_sub_one (n + 2)) x.2))))

end Square

attribute [local irreducible] Hom.coverGysin Hom.coverGysinNine
attribute [local irreducible] Hom.ambientEquiv Hom.divisorEquiv

def CubeFaceProp (whole off : Square K)
    (a : Hom whole.A off.A) (b : Hom whole.B off.B)
    (c : Hom whole.C off.C) (d : Hom whole.D off.D) (v : Fin 4) : Fin 3 → Prop :=
  ![SquareFaceProp whole.A whole.B off.A off.B whole.f a b off.f,
    SquareFaceProp whole.A whole.C off.A off.C whole.g a c off.g,
    SquareFaceProp whole.B whole.D off.B off.D whole.h b d off.h,
    SquareFaceProp whole.C whole.D off.C off.D whole.k c d off.k] v

def CubeFaces (whole off : Square K)
    (a : Hom whole.A off.A) (b : Hom whole.B off.B)
    (c : Hom whole.C off.C) (d : Hom whole.D off.D) : Prop :=
  ∀ v : Fin 4, ∀ w : Fin 3, CubeFaceProp whole off a b c d v w

structure Cube (K : Type) [Field K] where
  whole : Square K
  off : Square K
  a : Hom whole.A off.A
  b : Hom whole.B off.B
  c : Hom whole.C off.C
  d : Hom whole.D off.D
  faces : CubeFaces whole off a b c d

namespace Cube
attribute [local implicit_reducible] shiftTwoSquare
variable (Q : Cube K)

abbrev ambient_f (Q : Cube K) := (Q.faces 0 0).symm
abbrev ambient_g (Q : Cube K) := (Q.faces 1 0).symm
abbrev ambient_h (Q : Cube K) := (Q.faces 2 0).symm
abbrev ambient_k (Q : Cube K) := (Q.faces 3 0).symm
abbrev log_f (Q : Cube K) := (Q.faces 0 1).symm
abbrev log_g (Q : Cube K) := (Q.faces 1 1).symm
abbrev log_h (Q : Cube K) := (Q.faces 2 1).symm
abbrev log_k (Q : Cube K) := (Q.faces 3 1).symm
abbrev divisor_f (Q : Cube K) := (Q.faces 0 2).symm
abbrev divisor_g (Q : Cube K) := (Q.faces 1 2).symm
abbrev divisor_h (Q : Cube K) := (Q.faces 2 2).symm
abbrev divisor_k (Q : Cube K) := (Q.faces 3 2).symm

private def faceF : Square K where
  A := Q.whole.A
  B := Q.whole.B
  C := Q.off.A
  D := Q.off.B
  f := Q.whole.f
  g := Q.a
  h := Q.b
  k := Q.off.f
  faces := Q.faces 0

private def faceG : Square K where
  A := Q.whole.A
  B := Q.whole.C
  C := Q.off.A
  D := Q.off.C
  f := Q.whole.g
  g := Q.a
  h := Q.c
  k := Q.off.g
  faces := Q.faces 1

private def faceH : Square K where
  A := Q.whole.B
  B := Q.whole.D
  C := Q.off.B
  D := Q.off.D
  f := Q.whole.h
  g := Q.b
  h := Q.d
  k := Q.off.h
  faces := Q.faces 2

private def faceK : Square K where
  A := Q.whole.C
  B := Q.whole.D
  C := Q.off.C
  D := Q.off.D
  f := Q.whole.k
  g := Q.c
  h := Q.d
  k := Q.off.k
  faces := Q.faces 3

def ambientMap : Q.whole.ambient.Map Q.off.ambient where
  a := ambientRestriction Q.a.hom
  b := ambientRestriction Q.b.hom
  c := ambientRestriction Q.c.hom
  d := ambientRestriction Q.d.hom
  comm_f := Q.ambient_f
  comm_g := Q.ambient_g
  comm_h := Q.ambient_h
  comm_k := Q.ambient_k

def logMap : Q.whole.log.Map Q.off.log where
  a := Q.a.hom.logPullback
  b := Q.b.hom.logPullback
  c := Q.c.hom.logPullback
  d := Q.d.hom.logPullback
  comm_f := Q.log_f
  comm_g := Q.log_g
  comm_h := Q.log_h
  comm_k := Q.log_k

def divisorMap : Q.whole.divisor.Map Q.off.divisor where
  a := divisorRestriction Q.a.hom
  b := divisorRestriction Q.b.hom
  c := divisorRestriction Q.c.hom
  d := divisorRestriction Q.d.hom
  comm_f := Q.divisor_f
  comm_g := Q.divisor_g
  comm_h := Q.divisor_h
  comm_k := Q.divisor_k

def shiftedMap : Q.whole.shifted.Map Q.off.shifted where
  a := Q.a.hom.shift2ZPullback
  b := Q.b.hom.shift2ZPullback
  c := Q.c.hom.shift2ZPullback
  d := Q.d.hom.shift2ZPullback
  comm_f := Q.faceF.shifted.comm.symm
  comm_g := Q.faceG.shifted.comm.symm
  comm_h := Q.faceH.shifted.comm.symm
  comm_k := Q.faceK.shifted.comm.symm

def logFiberMap :=
  fiberSquareMap Q.whole.inclusion Q.off.inclusion Q.ambientMap Q.logMap
    Q.a.hom.incl1_natural Q.b.hom.incl1_natural Q.c.hom.incl1_natural Q.d.hom.incl1_natural

abbrev logDouble : KChainSquare K where
  A := KComplex.fib (logSupportRestriction Q.a.hom)
  B := KComplex.fib (logSupportRestriction Q.b.hom)
  C := KComplex.fib (logSupportRestriction Q.c.hom)
  D := KComplex.fib (logSupportRestriction Q.d.hom)
  f := Q.logFiberMap.fiber.f
  g := Q.logFiberMap.fiber.g
  h := Q.logFiberMap.fiber.h
  k := Q.logFiberMap.fiber.k
  comm := Q.logFiberMap.fiber.comm
abbrev ambientSupport : KChainSquare K where
  A := KComplex.fib (ambientRestriction Q.a.hom)
  B := KComplex.fib (ambientRestriction Q.b.hom)
  C := KComplex.fib (ambientRestriction Q.c.hom)
  D := KComplex.fib (ambientRestriction Q.d.hom)
  f := Q.ambientMap.fiber.f
  g := Q.ambientMap.fiber.g
  h := Q.ambientMap.fiber.h
  k := Q.ambientMap.fiber.k
  comm := Q.ambientMap.fiber.comm
abbrev divisorSupport : KChainSquare K where
  A := KComplex.fib (divisorRestriction Q.a.hom)
  B := KComplex.fib (divisorRestriction Q.b.hom)
  C := KComplex.fib (divisorRestriction Q.c.hom)
  D := KComplex.fib (divisorRestriction Q.d.hom)
  f := Q.divisorMap.fiber.f
  g := Q.divisorMap.fiber.g
  h := Q.divisorMap.fiber.h
  k := Q.divisorMap.fiber.k
  comm := Q.divisorMap.fiber.comm
abbrev shiftedSupport : KChainSquare K where
  A := KComplex.fib (Q.a.hom.shift2ZPullback)
  B := KComplex.fib (Q.b.hom.shift2ZPullback)
  C := KComplex.fib (Q.c.hom.shift2ZPullback)
  D := KComplex.fib (Q.d.hom.shift2ZPullback)
  f := Q.shiftedMap.fiber.f
  g := Q.shiftedMap.fiber.g
  h := Q.shiftedMap.fiber.h
  k := Q.shiftedMap.fiber.k
  comm := Q.shiftedMap.fiber.comm

private def rCube :=
  fiberSquareMap Q.logFiberMap Q.shiftedMap Q.whole.residue Q.off.residue
    Q.a.hom.fibResMap_natural.symm Q.b.hom.fibResMap_natural.symm
    Q.c.hom.fibResMap_natural.symm Q.d.hom.fibResMap_natural.symm

private def pCube :=
  doubleFiberProjectionMap Q.whole.inclusion Q.off.inclusion Q.ambientMap Q.logMap
    Q.a.hom.incl1_natural Q.b.hom.incl1_natural Q.c.hom.incl1_natural Q.d.hom.incl1_natural

attribute [local semireducible] supportedResidueChain

abbrev r : Q.logDouble.Map Q.shiftedSupport where
  a := supportedResidueChain Q.a.hom
  b := supportedResidueChain Q.b.hom
  c := supportedResidueChain Q.c.hom
  d := supportedResidueChain Q.d.hom
  comm_f := Q.rCube.comm_f
  comm_g := Q.rCube.comm_g
  comm_h := Q.rCube.comm_h
  comm_k := Q.rCube.comm_k

abbrev p : Q.logDouble.Map Q.ambientSupport where
  a := doubleFiberProjection Q.whole.A.data.incl1 Q.off.A.data.incl1
    (ambientRestriction Q.a.hom) Q.a.hom.logPullback Q.a.hom.incl1_natural
  b := doubleFiberProjection Q.whole.B.data.incl1 Q.off.B.data.incl1
    (ambientRestriction Q.b.hom) Q.b.hom.logPullback Q.b.hom.incl1_natural
  c := doubleFiberProjection Q.whole.C.data.incl1 Q.off.C.data.incl1
    (ambientRestriction Q.c.hom) Q.c.hom.logPullback Q.c.hom.incl1_natural
  d := doubleFiberProjection Q.whole.D.data.incl1 Q.off.D.data.incl1
    (ambientRestriction Q.d.hom) Q.d.hom.logPullback Q.d.hom.incl1_natural
  comm_f := Q.pCube.comm_f
  comm_g := Q.pCube.comm_g
  comm_h := Q.pCube.comm_h
  comm_k := Q.pCube.comm_k

omit [CharZero K] in
private theorem comparison_of_source {S T : KChainSquare K} (j : S.Map T)
    (ha : j.a.IsQuasiIso) (hb : j.b.IsQuasiIso)
    (hc : j.c.IsQuasiIso) (hd : j.d.IsQuasiIso)
    (hS : S.comparison.IsQuasiIso) : T.comparison.IsQuasiIso := by
  apply KChainMap.isQuasiIso_of_comp_right (f := j.topFiberMap)
    (hf := KComplex.fibMap_isQuasiIso _ _ _ ha hb)
  rw [← j.comparison_comm]
  exact (KComplex.fibMap_isQuasiIso _ _ _ hc hd).comp hS

abbrev normalShiftMap : Q.shiftedSupport.Map (shiftTwoSquare Q.divisorSupport) where
  a := Q.a.fiberShift
  b := Q.b.fiberShift
  c := Q.c.fiberShift
  d := Q.d.fiberShift
  comm_f := Q.faceF.fiberShift_natural
  comm_g := Q.faceG.fiberShift_natural
  comm_h := Q.faceH.fiberShift_natural
  comm_k := Q.faceK.fiberShift_natural

abbrev normalizedR : Q.logDouble.Map (shiftTwoSquare Q.divisorSupport) where
  a := Q.a.normalResidue
  b := Q.b.normalResidue
  c := Q.c.normalResidue
  d := Q.d.normalResidue
  comm_f := (squareMapComp Q.r Q.normalShiftMap).comm_f
  comm_g := (squareMapComp Q.r Q.normalShiftMap).comm_g
  comm_h := (squareMapComp Q.r Q.normalShiftMap).comm_h
  comm_k := (squareMapComp Q.r Q.normalShiftMap).comm_k

private theorem residue_a_qi : Q.normalizedR.a.IsQuasiIso :=
  Q.a.normalResidue_qi

omit [CharZero K] in
private theorem projection_a_qi (hh : Q.a.hom.logPullback.IsQuasiIso) : Q.p.a.IsQuasiIso :=
  doubleFiberProjection_isQuasiIso _ _ _ _ _ hh

private theorem residue_b_qi : Q.normalizedR.b.IsQuasiIso :=
  Q.b.normalResidue_qi

omit [CharZero K] in
private theorem projection_b_qi (hh : Q.b.hom.logPullback.IsQuasiIso) : Q.p.b.IsQuasiIso :=
  doubleFiberProjection_isQuasiIso _ _ _ _ _ hh

private theorem residue_c_qi : Q.normalizedR.c.IsQuasiIso :=
  Q.c.normalResidue_qi

omit [CharZero K] in
private theorem projection_c_qi (hh : Q.c.hom.logPullback.IsQuasiIso) : Q.p.c.IsQuasiIso :=
  doubleFiberProjection_isQuasiIso _ _ _ _ _ hh

private theorem residue_d_qi : Q.normalizedR.d.IsQuasiIso :=
  Q.d.normalResidue_qi

omit [CharZero K] in
private theorem projection_d_qi (hh : Q.d.hom.logPullback.IsQuasiIso) : Q.p.d.IsQuasiIso :=
  doubleFiberProjection_isQuasiIso _ _ _ _ _ hh

variable (hA : Q.ambientSupport.comparison.IsQuasiIso)
variable (ha : Q.a.hom.logPullback.IsQuasiIso) (hb : Q.b.hom.logPullback.IsQuasiIso)
variable (hc : Q.c.hom.logPullback.IsQuasiIso) (hd : Q.d.hom.logPullback.IsQuasiIso)
include hA ha hb hc hd

omit [CharZero K] in
theorem logDouble_qi : Q.logDouble.comparison.IsQuasiIso :=
  Q.p.comparison_isQuasiIso_of_target
    (Q.projection_a_qi ha) (Q.projection_b_qi hb)
    (Q.projection_c_qi hc) (Q.projection_d_qi hd) hA

theorem normalizedSupport_qi : (shiftTwoSquare Q.divisorSupport).comparison.IsQuasiIso :=
  comparison_of_source Q.normalizedR Q.residue_a_qi Q.residue_b_qi Q.residue_c_qi Q.residue_d_qi
    (Q.logDouble_qi hA ha hb hc hd)

def logConnecting := mvAt Q.logDouble (Q.logDouble_qi hA ha hb hc hd)
  (KComplex.fib (logSupportRestriction Q.a.hom))
  (KComplex.fib (logSupportRestriction Q.d.hom)) rfl rfl

def ambientConnecting := mvAt Q.ambientSupport hA
  (KComplex.fib (ambientRestriction Q.a.hom))
  (KComplex.fib (ambientRestriction Q.d.hom)) rfl rfl

def normalConnecting := mvAt (shiftTwoSquare Q.divisorSupport) (Q.normalizedSupport_qi hA ha hb hc hd)
  (shiftTwo (KComplex.fib (divisorRestriction Q.a.hom)))
  (shiftTwo (KComplex.fib (divisorRestriction Q.d.hom))) rfl rfl

def ordinaryConnecting (hD : Q.divisorSupport.comparison.IsQuasiIso) :=
  mvNineAt Q.divisorSupport hD (KComplex.fib (divisorRestriction Q.a.hom))
    (KComplex.fib (divisorRestriction Q.d.hom)) rfl rfl

def divisorConnecting (x : Cohom (KComplex.fib (divisorRestriction Q.d.hom)) 9) :
    Cohom (KComplex.fib (divisorRestriction Q.a.hom)) 10 :=
  shiftTen (KComplex.fib (divisorRestriction Q.a.hom))
    (Q.normalConnecting hA ha hb hc hd
      ((shiftNine (KComplex.fib (divisorRestriction Q.d.hom))).symm x))

theorem connecting_shiftTwo (hD : Q.divisorSupport.comparison.IsQuasiIso)
    (x : Cohom (KComplex.fib (divisorRestriction Q.d.hom)) 9) :
    Q.divisorConnecting hA ha hb hc hd x = Q.ordinaryConnecting hD x :=
  mvAt_shiftTwo Q.divisorSupport hD (Q.normalizedSupport_qi hA ha hb hc hd)
    (KComplex.fib (divisorRestriction Q.a.hom))
    (KComplex.fib (divisorRestriction Q.d.hom)) rfl rfl x

theorem gysinCover_natural (x : Cohom (KComplex.fib (divisorRestriction Q.d.hom)) 9) :
    Q.a.coverGysin (Q.divisorConnecting hA ha hb hc hd x) =
      Q.ambientConnecting hA (Q.d.coverGysinNine x) :=
  natural_of_residue
    (shiftTen (KComplex.fib (divisorRestriction Q.a.hom)))
    (shiftNine (KComplex.fib (divisorRestriction Q.d.hom)))
    (cohomMap Q.a.normalResidue 12) (cohomMap Q.d.normalResidue 11)
    (cohomMap (doubleFiberProjection Q.whole.A.data.incl1 Q.off.A.data.incl1
      (ambientRestriction Q.a.hom) Q.a.hom.logPullback Q.a.hom.incl1_natural) 12)
    (cohomMap (doubleFiberProjection Q.whole.D.data.incl1 Q.off.D.data.incl1
      (ambientRestriction Q.d.hom) Q.d.hom.logPullback Q.d.hom.incl1_natural) 11)
    (Q.logConnecting hA ha hb hc hd) (Q.normalConnecting hA ha hb hc hd)
    (Q.ambientConnecting hA) Q.a.coverGysin Q.d.coverGysinNine
    (cohomMap_surjective Q.d.normalResidue_qi 11)
    Q.a.normalGysin_residue Q.d.normalGysinNine_residue
    (roofForwardAt Q.normalizedR Q.normalizedR (Q.logDouble_qi hA ha hb hc hd)
      (Q.normalizedSupport_qi hA ha hb hc hd)
      (Q.normalizedSupport_qi hA ha hb hc hd) Q.residue_a_qi Q.residue_d_qi
      (KComplex.fib (logSupportRestriction Q.a.hom))
      (KComplex.fib (logSupportRestriction Q.d.hom))
      (shiftTwo (KComplex.fib (divisorRestriction Q.a.hom)))
      (shiftTwo (KComplex.fib (divisorRestriction Q.d.hom))) rfl rfl rfl rfl
      Q.a.normalResidue Q.d.normalResidue
      (by unfold castChainMap; rfl) (by unfold castChainMap; rfl))
    (roofForwardAt Q.normalizedR Q.p (Q.logDouble_qi hA ha hb hc hd)
      (Q.normalizedSupport_qi hA ha hb hc hd) hA Q.residue_a_qi Q.residue_d_qi
      (KComplex.fib (logSupportRestriction Q.a.hom))
      (KComplex.fib (logSupportRestriction Q.d.hom))
      (KComplex.fib (ambientRestriction Q.a.hom))
      (KComplex.fib (ambientRestriction Q.d.hom)) rfl rfl rfl rfl
      (doubleFiberProjection Q.whole.A.data.incl1 Q.off.A.data.incl1
        (ambientRestriction Q.a.hom) Q.a.hom.logPullback Q.a.hom.incl1_natural)
      (doubleFiberProjection Q.whole.D.data.incl1 Q.off.D.data.incl1
        (ambientRestriction Q.d.hom) Q.d.hom.logPullback Q.d.hom.incl1_natural)
      (by unfold castChainMap; rfl) (by unfold castChainMap; rfl)) x

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

def divisorMVConnecting (x : Q.d.DivisorClass 9) : Q.a.DivisorClass 10 :=
  Q.a.divisorEquiv 10 (Q.divisorConnecting hA ha hb hc hd ((Q.d.divisorEquiv 9).symm x))

def ambientMVConnecting (x : Q.d.AmbientClass 11) : Q.a.AmbientClass 12 :=
  Q.a.ambientEquiv 12 (Q.ambientConnecting hA ((Q.d.ambientEquiv 11).symm x))

theorem natural (x : Q.d.DivisorClass 9) :
    supportedDivisorGysin Q.a.hom
      ⟨Q.whole.A.data.covM⟩ ⟨Q.off.A.data.covM⟩
      ⟨Q.whole.A.data.covZ⟩ ⟨Q.off.A.data.covZ⟩
        (Q.divisorMVConnecting hA ha hb hc hd x) =
      Q.ambientMVConnecting hA (supportedDivisorGysinNine Q.d.hom
        ⟨Q.whole.D.data.covM⟩ ⟨Q.off.D.data.covM⟩
        ⟨Q.whole.D.data.covZ⟩ ⟨Q.off.D.data.covZ⟩ x) := by
  exact canonical_naturality
    (Q.a.divisorEquiv 10) (Q.d.divisorEquiv 9)
    (Q.a.ambientEquiv 12) (Q.d.ambientEquiv 11)
    (Q.divisorConnecting hA ha hb hc hd) (Q.ambientConnecting hA)
    Q.a.coverGysin Q.d.coverGysinNine
    (supportedDivisorGysin Q.a.hom ⟨Q.whole.A.data.covM⟩ ⟨Q.off.A.data.covM⟩
      ⟨Q.whole.A.data.covZ⟩ ⟨Q.off.A.data.covZ⟩)
    (supportedDivisorGysinNine Q.d.hom ⟨Q.whole.D.data.covM⟩ ⟨Q.off.D.data.covM⟩
      ⟨Q.whole.D.data.covZ⟩ ⟨Q.off.D.data.covZ⟩)
    Q.a.gysin_eq Q.d.gysinNine_eq (Q.gysinCover_natural hA ha hb hc hd) x

end Cube
end Core
open QcrSymbols QcrGysinBT
local instance closeAmbientSeparated : ambientP5L.IsSeparated := by infer_instance
private instance closeDivisorSeparated : QcrGysinClass.ambientXL.IsSeparated := by infer_instance
attribute [local irreducible] ambientToProjective sAmbientP5L
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveDivisorCover projectiveRestrictedCover
attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local implicit_reducible] divisorMVCover divisorMVComplementCover
attribute [local implicit_reducible] FinAffineCover.interOpens FinAffineCover.ofOpensFamily
attribute [local irreducible] pullbackChainMap SmoothDivisorData.incl1 SmoothDivisorHom.logPullback
attribute [local irreducible] SmoothDivisorData.logComplex SmoothDivisorData.logBicomplex
attribute [local irreducible] cechDeRhamComplex cechDeRhamBicomplex KComplex.fib
attribute [local irreducible] SmoothDivisorData.fibResMap SmoothDivisorData.shift2Z
attribute [local irreducible] SmoothDivisorHom.shift2ZPullback shiftTwo
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] doubleFiberProjection supportedResidueChain

private def coreModel (D : OpenDivisorModel) : Core.Model GenericField where
  M := D.W.toScheme
  U := (D.W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).toScheme
  Z := (ambientToProjective ⁻¹ᵁ D.W).toScheme
  sM := D.W.ι ≫ sAmbientP5L
  sU := (D.W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫ D.W.ι ≫ sAmbientP5L
  sZ := (ambientToProjective ⁻¹ᵁ D.W).ι ≫ QcrGysinClass.sAmbientXL
  j := (D.W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι
  i := openHypersurfaceMap D.W
  hj := rfl
  hi := openHypersurfaceMap_structure D.W
  data := D.data

private def coreHom {D E : OpenDivisorModel} (F : OpenDivisorRestriction D E) :
    Core.Hom (coreModel D) (coreModel E) where
  fM := ambientP5L.homOfLE F.open_le
  fU := openComplementMap F.open_le
  fZ := QcrGysinClass.ambientXL.homOfLE (ambientToProjective.preimage_mono F.open_le)
  hfM := openAmbient_structure F.open_le
  hfU := openComplement_structure F.open_le
  hfZ := openHypersurface_structure F.open_le
  hom := F.hom

private def coreSquare (Q : OpenDivisorSquare) : Core.Square GenericField where
  A := coreModel Q.A
  B := coreModel Q.B
  C := coreModel Q.C
  D := coreModel Q.D
  f := coreHom Q.f
  g := coreHom Q.g
  h := coreHom Q.h
  k := coreHom Q.k
  faces := threeCases
    (OpenDivisorRestriction.ambient_square Q.f Q.g Q.h Q.k Q.index_comm)
    (OpenDivisorRestriction.log_square Q.f Q.g Q.h Q.k Q.index_comm)
    (OpenDivisorRestriction.divisor_square Q.f Q.g Q.h Q.k Q.index_comm)

def model (v : Fin 4) : OpenDivisorModel :=
  ⟨divisorMVOpen v, divisorMVCover v, divisorMVCoverIndex v, divisorMVCover_le_ambient v⟩

def complementModel (v : Fin 4) : OpenDivisorModel :=
  ⟨divisorMVOpen v ⊓ projectiveCurveComplement, divisorMVComplementCover v,
    divisorMVComplementIndex v, divisorMVComplementCover_le_ambient v⟩

def restriction {v w : Fin 4} (h : divisorMVOpen w ≤ divisorMVOpen v) :
    OpenDivisorRestriction (model v) (model w) :=
  ⟨h, @id (Fin (2 * projectiveDivisorCover.m)), divisorMVCover_restrict_le h,
    fun _ => rfl⟩

def complementRestriction {v w : Fin 4} (h : divisorMVOpen w ≤ divisorMVOpen v) :
    OpenDivisorRestriction (complementModel v) (complementModel w) :=
  ⟨inf_le_inf_right _ h,
    @id (Fin ((2 * projectiveDivisorCover.m) * projectiveRestrictedCover.m)),
    divisorMVComplementCover_restrict_le h, fun _ => rfl⟩

def supportRestriction (v : Fin 4) :
    OpenDivisorRestriction (model v) (complementModel v) :=
  ⟨inf_le_left, fun i => (finProdFinEquiv.symm i).1, divisorMVComplementCover_le v,
    fun _ => rfl⟩

theorem supportRestriction_hom (v : Fin 4) :
    (supportRestriction v).hom = divisorMVHom v := by rfl

def divisorSquare : OpenDivisorSquare :=
  ⟨model 0, model 1, model 2, model 3,
    restriction le_sup_left, restriction le_sup_right,
    restriction inf_le_left, restriction inf_le_right,
    (show (@id (Fin (2 * projectiveDivisorCover.m))) ∘ id = id ∘ id from rfl)⟩

def complementSquare : OpenDivisorSquare :=
  ⟨complementModel 0, complementModel 1, complementModel 2, complementModel 3,
    complementRestriction le_sup_left, complementRestriction le_sup_right,
    complementRestriction inf_le_left, complementRestriction inf_le_right,
    (show (@id (Fin ((2 * projectiveDivisorCover.m) * projectiveRestrictedCover.m))) ∘ id =
      id ∘ id from rfl)⟩

def face {v w : Fin 4} (h : divisorMVOpen w ≤ divisorMVOpen v) : OpenDivisorSquare :=
  ⟨model v, model w, complementModel v, complementModel w,
    restriction h, supportRestriction v, supportRestriction w, complementRestriction h,
    funext fun _ => rfl⟩

def fixedCube : Core.Cube GenericField where
  whole := coreSquare divisorSquare
  off := coreSquare complementSquare
  a := coreHom (supportRestriction 0)
  b := coreHom (supportRestriction 1)
  c := coreHom (supportRestriction 2)
  d := coreHom (supportRestriction 3)
  faces := fourCases
    (coreSquare (face (v := 0) (w := 1) le_sup_left)).faces
    (coreSquare (face (v := 0) (w := 2) le_sup_right)).faces
    (coreSquare (face (v := 1) (w := 3) inf_le_left)).faces
    (coreSquare (face (v := 2) (w := 3) inf_le_right)).faces

def LogDoubleFiberSquare := fixedCube.logDouble
def ShiftedDivisorSupportSquare := shiftTwoSquare fixedCube.divisorSupport
def DivisorSupportSquare := fixedCube.divisorSupport
def AmbientSupportSquare := fixedCube.ambientSupport

def r : LogDoubleFiberSquare.Map ShiftedDivisorSupportSquare := fixedCube.normalizedR
def p : LogDoubleFiberSquare.Map AmbientSupportSquare := fixedCube.p

theorem AmbientSupportSquare_eq :
    AmbientSupportSquare = QcrGysinBTDivisorRoof.AmbientSupportSquare := by rfl

theorem AmbientSupportSquare_isQuasiIso : AmbientSupportSquare.comparison.IsQuasiIso := by
  rw [AmbientSupportSquare_eq]
  exact QcrGysinBTDivisorRoof.AmbientSupportSquare_isQuasiIso

theorem offSupport_isIso (W : ambientP5L.Opens) :
    IsIso (openComplementMap (inf_le_left : W ⊓ projectiveCurveComplement ≤ W)) := by
  let : IsOpenImmersion (openComplementMap
      (inf_le_left : W ⊓ projectiveCurveComplement ≤ W)) := by
    unfold openComplementMap Scheme.Hom.resLE
    infer_instance
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  ext x
  constructor
  · intro _; trivial
  · intro _
    change ∃ y, openComplementMap (inf_le_left : W ⊓ projectiveCurveComplement ≤ W) y = x
    let y : ((W ⊓ projectiveCurveComplement).ι ⁻¹ᵁ projectiveHypersurfaceComplement).toScheme :=
      ⟨⟨x.1.1, x.1.2, projectiveHypersurfaceComplement_le_curveComplement x.2⟩, x.2⟩
    refine ⟨y, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    have hh : openComplementMap (inf_le_left : W ⊓ projectiveCurveComplement ≤ W) ≫
        (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫ W.ι =
        ((W ⊓ projectiveCurveComplement).ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫
          (W ⊓ projectiveCurveComplement).ι := by
      rw [← Category.assoc, openComplementMap_square, Category.assoc, Scheme.homOfLE_ι]
    exact congrArg (fun f => f y) hh

private theorem pullback_isQuasiIso_of_isIso {K : Type} [CommRing K]
    {X U : Scheme} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} [IsIso j] (hj : j ≫ sX = sU)
    (CX : FinAffineCover X) (CU : FinAffineCover U)
    (ρ : Fin CU.m → Fin CX.m) (hρ : ∀ i, CU.open_ i ≤ j ⁻¹ᵁ CX.open_ (ρ i)) :
    (pullbackChainMap hj CU CX ρ hρ).IsQuasiIso := by
  intro n
  have hvan (d : ℤ) : Subsingleton ((KComplex.fib (pullbackChainMap hj CU CX ρ hρ)).H d) := by
    let := H_dR_support_vanish_of_isIso hj ⟨CX⟩ ⟨CU⟩ d
    exact (H_dR_support_equiv hj ⟨CX⟩ ⟨CU⟩ CX CU ρ hρ d).injective.subsingleton
  exact KComplex.mapH_bijective_of_fib_vanish _ n (hvan n) (hvan (n + 1))

theorem logSupport_isQuasiIso (v : Fin 4) :
    (supportRestriction v).hom.logPullback.IsQuasiIso := by
  let : IsIso (openComplementMap
      (inf_le_left : divisorMVOpen v ⊓ projectiveCurveComplement ≤ divisorMVOpen v)) :=
    offSupport_isIso (divisorMVOpen v)
  exact logPullback_isQuasiIso (supportRestriction v).hom
    (pullback_isQuasiIso_of_isIso (openComplement_structure
      (inf_le_left : divisorMVOpen v ⊓ projectiveCurveComplement ≤ divisorMVOpen v))
      (model v).data.covU (complementModel v).data.covU
      (supportRestriction v).hom.ρ (supportRestriction v).hom.hρU)

theorem fixedAmbient : fixedCube.ambientSupport.comparison.IsQuasiIso :=
  AmbientSupportSquare_isQuasiIso
private theorem fixedLog (v : Fin 4) : (coreHom (supportRestriction v)).hom.logPullback.IsQuasiIso :=
  logSupport_isQuasiIso v

theorem LogDoubleFiberSquare_isQuasiIso : LogDoubleFiberSquare.comparison.IsQuasiIso :=
  fixedCube.logDouble_qi fixedAmbient (fixedLog 0) (fixedLog 1) (fixedLog 2) (fixedLog 3)

theorem ShiftedDivisorSupportSquare_isQuasiIso :
    ShiftedDivisorSupportSquare.comparison.IsQuasiIso :=
  fixedCube.normalizedSupport_qi fixedAmbient (fixedLog 0) (fixedLog 1) (fixedLog 2) (fixedLog 3)

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

local instance publicCoeffRing : CommRing GenericField :=
  (inferInstance : Field GenericField).toCommRing

abbrev AmbientClass (v : Fin 4) (n : ℤ) := (coreHom (supportRestriction v)).AmbientClass n
abbrev DivisorClass (v : Fin 4) (n : ℤ) := (coreHom (supportRestriction v)).DivisorClass n

/-- The divisor MV boundary in degrees 9→10, through the unsigned shift by two. -/
def divisorMVConnectingCover := fixedCube.divisorConnecting fixedAmbient
  (fixedLog 0) (fixedLog 1) (fixedLog 2) (fixedLog 3)

def divisorMVConnectingOrdinary := fixedCube.ordinaryConnecting

/-- The shift by two contributes exactly `+1` to the MV boundary. -/
abbrev mayerVietorisConnecting_shiftTwo :=
  fixedCube.connecting_shiftTwo fixedAmbient (fixedLog 0) (fixedLog 1) (fixedLog 2) (fixedLog 3)

def divisorMVConnecting :=
  fixedCube.divisorMVConnecting fixedAmbient (fixedLog 0) (fixedLog 1) (fixedLog 2) (fixedLog 3)

def ambientMVConnecting :=
  fixedCube.ambientMVConnecting fixedAmbient

/-- Supported divisor Gysin commutes with the positive two-open MV boundary. -/
abbrev supportedDivisorGysin_mv_natural :=
  fixedCube.natural fixedAmbient (fixedLog 0) (fixedLog 1) (fixedLog 2) (fixedLog 3)

theorem mvSourceUnit_eq_one : mvSourceUnit = 1 := QcrGysinBTDivisorRoof.mvSourceUnit_eq_one

open QcrGysinBTGlobalSupportEnlarge QcrGysinBTCurveMVSign
open QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal QcrGysinBTMVSource
open QcrGysinBTNormalCup QcrGysinClass

theorem union_eq_neighbourhood : divisorMVOpen 0 = projectiveProjectionNeighbourhood := by
  change projectionAmbientOpen 0 ⊔ projectionAmbientOpen 1 = _
  apply le_antisymm
  · exact sup_le (le_iSup _ 0) (le_iSup _ 1)
  · apply iSup_le
    intro a
    fin_cases a
    · exact le_sup_left
    · exact le_sup_right

attribute [local implicit_reducible] model complementModel publicCoeffRing

def supportOpenCongr {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K)) (V W W' : X.Opens) (hh : W = W')
    (hWV : W ≤ V) (hW'V : W' ≤ V) (hV : Nonempty (FinAffineCover V.toScheme))
    (hW : Nonempty (FinAffineCover W.toScheme)) (hW' : Nonempty (FinAffineCover W'.toScheme))
    (n : ℤ) :
    H_dR_support (j := X.homOfLE hWV) (sX := V.ι ≫ s) (sU := W.ι ≫ s)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hW n ≃
    H_dR_support (j := X.homOfLE hW'V) (sX := V.ι ≫ s) (sU := W'.ι ≫ s)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hW' n := by
  subst W'
  exact Equiv.refl _

/-- Excision identifies curve-supported classes with the union vertex. -/
def curveSupportExcisionValue (n : ℤ) :
    H_dR_support (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
      hAmbientP5L (hProjectiveOpen projectiveCurveComplement) n ≃
        AmbientClass 0 n := by
  change _ ≃
    H_dR_support (j := ambientP5L.homOfLE
      (inf_le_left : divisorMVOpen 0 ⊓ projectiveCurveComplement ≤ divisorMVOpen 0))
      (sX := (divisorMVOpen 0).ι ≫ sAmbientP5L)
      (openAmbient_structure inf_le_left)
      ⟨(model 0).data.covM⟩ ⟨(complementModel 0).data.covM⟩ n
  have hcov : projectiveCurveComplement ⊔ divisorMVOpen 0 = ⊤ := by
    rw [union_eq_neighbourhood]
    exact projectiveCurveComplement_sup_projectionNeighbourhood
  have e := @H_dR_support_excision GenericField publicCoeffRing ambientP5L
    closeAmbientSeparated sAmbientP5L projectiveCurveComplement (divisorMVOpen 0) hcov
    hAmbientP5L (hProjectiveOpen projectiveCurveComplement) ⟨(model 0).data.covM⟩
    (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) n
  exact e.toEquiv.trans (supportOpenCongr sAmbientP5L (divisorMVOpen 0)
    (projectiveCurveComplement ⊓ divisorMVOpen 0) (divisorMVOpen 0 ⊓ projectiveCurveComplement)
    (inf_comm _ _) inf_le_right inf_le_left ⟨(model 0).data.covM⟩
    (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0))
    ⟨(complementModel 0).data.covM⟩ n)

/-- The excision equivalence, with its checked construction kept opaque. -/
def curveSupportExcision (n : ℤ) := sealed (curveSupportExcisionValue n)

def monicSupportEnlarge := sealed (⇑curveToMonicSupportEnlarge)

theorem monicSupportEnlarge_eq : monicSupportEnlarge = ⇑curveToMonicSupportEnlarge :=
  @checkedValue_eq (type_of% (⇑curveToMonicSupportEnlarge)) (⇑curveToMonicSupportEnlarge)

/-- The boundary retains support in the common zero locus of the four monic equations. -/
def monicMVConnecting (x : AmbientClass 3 11) :=
  monicSupportEnlarge ((curveSupportExcision 12).symm (ambientMVConnecting x))

abbrev supportedDivisorGysin_mv_natural_monic (x : fixedCube.d.DivisorClass 9) :=
  congrArg (fun y => monicSupportEnlarge ((curveSupportExcision 12).symm y))
    (supportedDivisorGysin_mv_natural x)

/-- An overlap representative of the incidence source gives the same monic-supported lift. -/
abbrev incidenceMonicSource_eq_mv
    (α : H_dR QcrHypersurfaceBridge.sX QcrHypersurfaceBridge.hX 4)
    (x : fixedCube.d.DivisorClass 9) :=
  enlarge_source_of_boundary (curveSupportExcision 12) monicSupportEnlarge
    monicSupportEnlarge_eq (incidenceMonicSource_eq_enlarge α)
    (supportedDivisorGysin_mv_natural_monic x)

end QcrGysinBTDivisorRoofClose

end DivisorRoofClose
