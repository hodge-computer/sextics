import Proposal.GenericTwistLaurentCoordinates
import Proposal.GeometricHodgeTwistCech
import Proposal.GeometricHodgeTwistDerived
import Proposal.GeometricAffineHigherChartRestriction

/-!
# Laurent coordinates on a four-open cover and ordinary twist cohomology

Restrictions to a common intersection give every standard chart section
one Laurent expansion. Its coefficient group on a face specifies exactly
which poles are allowed. These coordinate identifications transfer finite
Laurent primitives back to actual sheaf sections.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2HodgeTwistCoordinates
open CategoryTheory CategoryTheory.Abelian TopologicalSpace
open CycleQ2HodgeTwistCech CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso
open CycleQ2FiniteInjectiveCech
open CycleQ2FiniteCechDescent (Zero)
variable {X : TopCat.{0}} {A : Type} [AddCommGroup A] {t : ℤ}
variable {F : AbSheaf X} {U : Vertex → Opens X}
local instance sheafHasExt : HasExt.{1} (AbSheaf X) := HasExt.standard _
variable {C : Chart F U A} (M : HasLaurentSections C t)
include M

theorem hOne (hcover : (⨆ i, U i) = ⊤) (hvertex : ∀ i, Subsingleton (F.H' 1 (U i))) :
    Subsingleton (F.H 1) := CycleQ2HodgeTwistDerived.hOne_of_primitives F U hcover hvertex (one_primitive M)

theorem hTwo (hcover : (⨆ i, U i) = ⊤) (hvertex : ∀ i, Subsingleton (F.H' 2 (U i)))
    (hedge : ∀ i j, Subsingleton (F.H' 1 (U i ⊓ U j))) : Subsingleton (F.H 2) :=
  CycleQ2HodgeTwistDerived.hTwo_of_primitives F U hcover hvertex hedge (two_primitive M)

omit M
section AffineCharts

open AlgebraicGeometry CycleQ2GeometricProjectiveHOne CycleQ2GeometricAffineHTwo

/-- Only affine chart and transition data are needed for a line bundle with these Laurent
coordinates. The local cohomology hypotheses follow from the affine structure sheaf. -/
theorem ordinary_vanishing {Y : Scheme.{0}} {G : AbSheaf Y} {V : Vertex → Y.Opens}
    {D : Chart G V A} (H : HasLaurentSections D t) (hcover : (⨆ i, V i) = ⊤)
    (hvertex : ∀ i, IsAffineOpen (V i)) (hedge : ∀ i j, IsAffineOpen (V i ⊓ V j))
    (frame : ∀ i, PatchIso G (structureAdditiveSheaf Y) (V i)) :
    Subsingleton (G.H 1) ∧ Subsingleton (G.H 2) := by
  refine ⟨hOne H hcover (fun i => affineFrameHOne_subsingleton (hvertex i).isoSpec G
    (overIsoOfPatchIso (frame i))), hTwo H hcover ?_ ?_⟩
  · intro i
    exact affineFrameHTwo_subsingleton (hvertex i).isoSpec G (overIsoOfPatchIso (frame i))
      (affine_H_two_subsingleton _)
  · intro i j
    let fr : PatchIso G (structureAdditiveSheaf Y) (V i ⊓ V j) := {
      app := fun W hW => (frame i).app W (hW.trans inf_le_left)
      naturality := fun h hW x => (frame i).naturality h (hW.trans inf_le_left) x }
    exact affineFrameHOne_subsingleton (hedge i j).isoSpec G (overIsoOfPatchIso fr)

end AffineCharts

end CycleQ2HodgeTwistCoordinates
end

#print axioms CycleQ2HodgeTwistCoordinates.hOne
#print axioms CycleQ2HodgeTwistCoordinates.hTwo

#print axioms CycleQ2HodgeTwistCoordinates.ordinary_vanishing
#print axioms CycleQ2HodgeTwistCoordinates.nativeTopTraceEquiv
#print axioms CycleQ2HodgeTwistCoordinates.nativeTopBoundary_surjective_of_positive

/-!
## The same native quotient in derived H³

The only changes of coordinates below are restrictions along proved
equalities of opens. The actual three Mayer--Vietoris boundaries from
`CycleQ2FourOpenH3` therefore compute the quotient already used above.
-/

noncomputable section
namespace CycleQ2HodgeTwistTopDerived

open CategoryTheory Opposite TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf Sections)
open CycleQ2GeometricSheafLocalIso (res res_self res_comp)
open CycleQ2HodgeTwistCech (Vertex)
open CycleQ2HodgeTwistCoordinates
open CycleQ2ThreeOpenCechH2 (TripleOpen)
open CycleQ2FourOpenH3 (QuadOpen)

variable {X : TopCat.{0}} (F : AbSheaf X) (U : Vertex → Opens X)
local instance : HasExt.{1} (AbSheaf X) := HasExt.standard _

private def sectionEq {V W : Opens X} (h : V = W) : Sections F V ≃+ Sections F W where
  toFun := res F h.ge
  invFun := res F h.le
  left_inv s := by rw [res_comp, res_self]
  right_inv s := by rw [res_comp, res_self]
  map_add' := (res F h.ge).map_add

private theorem face_zero : (Finset.univ.erase (0 : Vertex)).inf U =
    (U 1 ⊓ U 3) ⊓ (U 2 ⊓ U 3) := by
  rw [show Finset.univ.erase (0 : Vertex) = {1,2,3} from by decide]
  simp [inf_assoc, inf_left_comm, inf_comm]

private theorem face_one : (Finset.univ.erase (1 : Vertex)).inf U =
    (U 0 ⊓ U 3) ⊓ (U 2 ⊓ U 3) := by
  rw [show Finset.univ.erase (1 : Vertex) = {0,2,3} from by decide]
  simp [inf_assoc, inf_left_comm, inf_comm]

private theorem face_two : (Finset.univ.erase (2 : Vertex)).inf U =
    (U 0 ⊓ U 3) ⊓ (U 1 ⊓ U 3) := by
  rw [show Finset.univ.erase (2 : Vertex) = {0,1,3} from by decide]
  simp [inf_assoc, inf_left_comm, inf_comm]

private theorem face_three : (Finset.univ.erase (3 : Vertex)).inf U =
    TripleOpen (U 0) (U 1) (U 2) := by
  rw [show Finset.univ.erase (3 : Vertex) = {0,1,2} from by decide]
  simp [TripleOpen, inf_assoc, inf_left_comm, inf_comm]

theorem full_quad : Finset.univ.inf U = QuadOpen (U 0) (U 1) (U 2) (U 3) := by
  rw [show (Finset.univ : Finset Vertex) = {0,1,2,3} from by decide]
  simp [QuadOpen, TripleOpen, inf_assoc, inf_left_comm, inf_comm]

def nativeQuadEquiv : Sections F (Finset.univ.inf U) ≃+
    Sections F (QuadOpen (U 0) (U 1) (U 2) (U 3)) := sectionEq F (full_quad U)

def nativeTripleEquiv : NativeTopFaces (F := F) (U := U) ≃+
    CycleQ2FourOpenH3.TripleSections F (U 0) (U 1) (U 2) (U 3) where
  toFun c := (sectionEq F (face_three U) (c 3), sectionEq F (face_two U) (c 2),
    sectionEq F (face_one U) (c 1), sectionEq F (face_zero U) (c 0))
  invFun p := Fin.cases (motive := fun i : Fin 4 => Sections F ((Finset.univ.erase i).inf U)) ((sectionEq F (face_zero U)).symm p.2.2.2)
    (Fin.cases (motive := fun i : Fin 3 => Sections F ((Finset.univ.erase i.succ).inf U)) ((sectionEq F (face_one U)).symm p.2.2.1)
      (Fin.cases (motive := fun i : Fin 2 => Sections F ((Finset.univ.erase i.succ.succ).inf U)) ((sectionEq F (face_two U)).symm p.2.1)
        (Fin.cases (motive := fun i : Fin 1 => Sections F ((Finset.univ.erase i.succ.succ.succ).inf U)) ((sectionEq F (face_three U)).symm p.1) (fun t => t.elim0))))
  left_inv c := by
    funext i
    fin_cases i
    · exact (sectionEq F (face_zero U)).symm_apply_apply (c 0)
    · exact (sectionEq F (face_one U)).symm_apply_apply (c 1)
    · exact (sectionEq F (face_two U)).symm_apply_apply (c 2)
    · exact (sectionEq F (face_three U)).symm_apply_apply (c 3)
  right_inv p := by
    rcases p with ⟨p₃,p₂,p₁,p₀⟩
    exact Prod.ext ((sectionEq F (face_three U)).apply_symm_apply p₃)
      (Prod.ext ((sectionEq F (face_two U)).apply_symm_apply p₂)
        (Prod.ext ((sectionEq F (face_one U)).apply_symm_apply p₁)
          ((sectionEq F (face_zero U)).apply_symm_apply p₀)))
  map_add' c d := by
    simp only [Pi.add_apply, map_add, Prod.mk_add_mk]

theorem nativeQuad_boundary (c : NativeTopFaces (F := F) (U := U)) :
    nativeQuadEquiv F U (nativeTopBoundary c) =
      CycleQ2FourOpenH3.boundary F (U 0) (U 1) (U 2) (U 3) (nativeTripleEquiv F U c) := by
  change res F _
      (res F _ (c 0) - res F _ (c 1) + res F _ (c 2) - res F _ (c 3)) =
    res F _ (res F _ (c 0)) - res F _ (res F _ (c 1)) +
      res F _ (res F _ (c 2)) - res F _ (res F _ (c 3))
  simp only [map_sub, map_add, res_comp]

theorem union_cover (hcover : (⨆ i, U i) = ⊤) :
    ((U 0 ⊔ U 1) ⊔ U 2) ⊔ U 3 = ⊤ := by
  have he : ((U 0 ⊔ U 1) ⊔ U 2) ⊔ U 3 = ⨆ i, U i := by
    apply le_antisymm
    · exact sup_le (sup_le (sup_le (le_iSup U 0) (le_iSup U 1)) (le_iSup U 2)) (le_iSup U 3)
    · apply iSup_le
      intro i
      fin_cases i
      · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
      · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
      · exact le_sup_right.trans le_sup_left
      · exact le_sup_right
  exact he.trans hcover

def unionCohomologyEquiv (hcover : (⨆ i, U i) = ⊤) :
    F.H' 3 (((U 0 ⊔ U 1) ⊔ U 2) ⊔ U 3) ≃+ F.H' 3 ⊤ :=
  ((F.cohomologyPresheaf 3).mapIso (eqToIso (union_cover U hcover).symm).op).addCommGroupIsoToAddEquiv

/-- The actual three successive connecting maps on the native quadruple section. -/
def nativeTopConnecting (hcover : (⨆ i, U i) = ⊤) :
    Sections F (Finset.univ.inf U) →+ F.H' 3 ⊤ :=
  (unionCohomologyEquiv F U hcover).toAddMonoidHom.comp
    ((CycleQ2FourOpenH3.connecting F (U 0) (U 1) (U 2) (U 3)).comp
      (nativeQuadEquiv F U).toAddMonoidHom)

/-- The original finite intersection is the ordered quadruple
intersection used by the injective Čech comparison. -/
theorem nativeTopOpen_eq_ordered : Finset.univ.inf U =
    ((U 0 ⊓ U 1) ⊓ U 2) ⊓ U 3 := by
  rw [show (Finset.univ : Finset Vertex) = {0,1,2,3} from by decide]
  simp [inf_assoc]

/-- Only restriction along equality changes a native top section into
the ordered four-open convention. -/
def nativeTopOrdered : Sections F (Finset.univ.inf U) →+
    CycleQ2CechTwoToDerived.Three F U :=
  res F (nativeTopOpen_eq_ordered U).ge

theorem orderedConnecting_nativeTopOrdered (hcover : (⨆ i, U i) = ⊤)
    (s : Sections F (Finset.univ.inf U)) :
    CycleQ2FourOpenTopMayerVietoris.orderedConnecting U hcover (nativeTopOrdered F U s) =
      nativeTopConnecting F U hcover s := by
  have he : (homOfLE (union_cover U hcover).ge :
      (⊤ : Opens X) ⟶ ((U 0 ⊔ U 1) ⊔ U 2) ⊔ U 3) =
      eqToHom (union_cover U hcover).symm := Subsingleton.elim _ _
  change (F.cohomologyPresheaf 3).map (homOfLE (union_cover U hcover).ge).op
      (CycleQ2FourOpenH3.connecting F (U 0) (U 1) (U 2) (U 3)
        (res F _ (res F _ s))) =
    (F.cohomologyPresheaf 3).map (eqToHom (union_cover U hcover).symm).op
      (CycleQ2FourOpenH3.connecting F (U 0) (U 1) (U 2) (U 3) (res F _ s))
  rw [res_comp, he]

/-- The native top section represents the negative of its original
three-Mayer--Vietoris image under the injective Čech convention. -/
theorem cechThreeClass_nativeTopOrdered (hcover : (⨆ i, U i) = ⊤)
    (s : Sections F (Finset.univ.inf U)) :
    CycleQ2FourOpenTopCoefficientBoundary.cechThreeClass U hcover
      (nativeTopOrdered F U s) = -nativeTopConnecting F U hcover s := by
  rw [CycleQ2FourOpenTopMayerVietoris.cechThreeClass_eq_neg_orderedConnecting,
    orderedConnecting_nativeTopOrdered]

/-- The coefficient boundary of an actual four-face lift has precisely
the native top section and the proved negative sign. -/
theorem coefficient_connecting_nativeTop
    {S : CategoryTheory.ShortComplex (AbSheaf X)} (hS : S.ShortExact)
    (hcover : (⨆ i, U i) = ⊤) (b : CycleQ2CechTwoToDerived.Two S.X₂ U)
    (s : Sections S.X₁ (Finset.univ.inf U))
    (hb : CycleQ2CechTwoToDerived.d2 S.X₂ U b =
      CycleQ2CechTwoToDerived.app S.f _ (nativeTopOrdered S.X₁ U s)) :
    (CycleQ2CechTwoToDerived.cechTwoClass U hcover
      (CycleQ2CechTwoToDerived.mapTwo U S.g b)
      (CycleQ2FourOpenTopCoefficientBoundary.reducedTwo_closed U b
        (nativeTopOrdered S.X₁ U s) hb)).comp hS.extClass rfl =
      -nativeTopConnecting S.X₁ U hcover s :=
  (CycleQ2FourOpenTopCoefficientBoundary.cechTwoClass_connecting U hS hcover b
    (nativeTopOrdered S.X₁ U s) hb).trans
      (cechThreeClass_nativeTopOrdered S.X₁ U hcover s)

theorem nativeTopConnecting_boundary (hcover : (⨆ i, U i) = ⊤)
    (c : NativeTopFaces (F := F) (U := U)) :
    nativeTopConnecting F U hcover (nativeTopBoundary c) = 0 := by
  change unionCohomologyEquiv F U hcover
    (CycleQ2FourOpenH3.connecting F (U 0) (U 1) (U 2) (U 3)
      (nativeQuadEquiv F U (nativeTopBoundary c))) = 0
  rw [nativeQuad_boundary, CycleQ2FourOpenH3.connecting_boundary, map_zero]

/-- Vanishing on the nonempty standard intersections; in the application
these are the actual affine charts with the proved twist frames. -/
def FaceAcyclic : Prop := ∀ (S : Finset Vertex), S.Nonempty → ∀ n : ℕ,
  Subsingleton (F.H' (n+1) (S.inf U))

private theorem single_vanishing (H : FaceAcyclic F U) (i : Vertex) (n : ℕ) :
    Subsingleton (F.H' (n+1) (U i)) := by
  simpa using H {i} (by simp) n

private theorem pair_vanishing (H : FaceAcyclic F U) (i j : Vertex) (n : ℕ) :
    Subsingleton (F.H' (n+1) (U i ⊓ U j)) := by
  simpa using H {i,j} (by simp) n

private theorem triple_vanishing (H : FaceAcyclic F U) (i j k : Vertex) (n : ℕ) :
    Subsingleton (F.H' (n+1) (TripleOpen (U i) (U j) (U k))) := by
  simpa [TripleOpen, inf_assoc, inf_left_comm, inf_comm] using H {i,j,k} (by simp) n

theorem nativeTopConnecting_eq_zero_iff (hcover : (⨆ i, U i) = ⊤)
    (H : FaceAcyclic F U) (s : Sections F (Finset.univ.inf U)) :
    nativeTopConnecting F U hcover s = 0 ↔ s ∈ (nativeTopBoundary (F := F) (U := U)).range := by
  letI singleTwo (i : Vertex) : Subsingleton (F.H' 2 (U i)) := single_vanishing F U H i 1
  letI pairOne (i j : Vertex) : Subsingleton (F.H' 1 (U i ⊓ U j)) := pair_vanishing F U H i j 0
  constructor
  · intro hs
    have hz : CycleQ2FourOpenH3.connecting F (U 0) (U 1) (U 2) (U 3)
        (nativeQuadEquiv F U s) = 0 :=
      (unionCohomologyEquiv F U hcover).injective
        (hs.trans (unionCohomologyEquiv F U hcover).map_zero.symm)
    obtain ⟨p, hp⟩ := (CycleQ2FourOpenH3.connecting_eq_zero_iff
      F (U 0) (U 1) (U 2) (U 3) _).mp hz
    obtain ⟨c, rfl⟩ := (nativeTripleEquiv F U).surjective p
    exact ⟨c, (nativeQuadEquiv F U).injective ((nativeQuad_boundary F U c).trans hp)⟩
  · rintro ⟨c, rfl⟩
    exact nativeTopConnecting_boundary F U hcover c

theorem nativeTopConnecting_surjective (hcover : (⨆ i, U i) = ⊤)
    (H : FaceAcyclic F U) : Function.Surjective (nativeTopConnecting F U hcover) := by
  letI singleThree (i : Vertex) : Subsingleton (F.H' 3 (U i)) := single_vanishing F U H i 2
  letI pairTwo (i j : Vertex) : Subsingleton (F.H' 2 (U i ⊓ U j)) := pair_vanishing F U H i j 1
  letI tripleOne (i j k : Vertex) : Subsingleton (F.H' 1 (TripleOpen (U i) (U j) (U k))) :=
    triple_vanishing F U H i j k 0
  exact (unionCohomologyEquiv F U hcover).surjective.comp
    ((CycleQ2FourOpenH3.connecting_surjective F (U 0) (U 1) (U 2) (U 3)).comp
      (nativeQuadEquiv F U).surjective)

def nativeTopCohomology (hcover : (⨆ i, U i) = ⊤) :
    NativeTopQuotient (F := F) (U := U) →+ F.H' 3 ⊤ :=
  QuotientAddGroup.lift _ (nativeTopConnecting F U hcover)
    (by rintro _ ⟨c,rfl⟩; exact nativeTopConnecting_boundary F U hcover c)

theorem nativeTopCohomology_bijective (hcover : (⨆ i, U i) = ⊤)
    (H : FaceAcyclic F U) : Function.Bijective (nativeTopCohomology F U hcover) := by
  refine ⟨(QuotientAddGroup.injective_lift_iff _ _ _).2 ?_, ?_⟩
  · ext s
    exact (nativeTopConnecting_eq_zero_iff F U hcover H s).symm
  · intro x
    obtain ⟨s,hs⟩ := nativeTopConnecting_surjective F U hcover H x
    exact ⟨QuotientAddGroup.mk s,hs⟩

/-- This equivalence is induced by the actual Mayer--Vietoris maps. -/
def nativeTopCohomologyEquiv (hcover : (⨆ i, U i) = ⊤) (H : FaceAcyclic F U) :
    NativeTopQuotient (F := F) (U := U) ≃+ F.H' 3 ⊤ :=
  AddEquiv.ofBijective (nativeTopCohomology F U hcover)
    (nativeTopCohomology_bijective F U hcover H)

variable {A : Type} [AddCommGroup A] {C : Chart F U A}

/-- The coefficient-one residue on the actual derived degree-three group. -/
def derivedTopTraceEquiv (M : HasLaurentSections C 0)
    (hcover : (⨆ i, U i) = ⊤) (H : FaceAcyclic F U) : F.H' 3 ⊤ ≃+ A :=
  (nativeTopCohomologyEquiv F U hcover H).symm.trans (nativeTopTraceEquiv M)

theorem derivedTopTrace_connecting (M : HasLaurentSections C 0)
    (hcover : (⨆ i, U i) = ⊤) (H : FaceAcyclic F U)
    (s : Sections F (Finset.univ.inf U)) :
    derivedTopTraceEquiv F U M hcover H (nativeTopConnecting F U hcover s) =
      nativeTopSectionTrace M s := by
  change nativeTopTraceEquiv M
    ((nativeTopCohomologyEquiv F U hcover H).symm
      ((nativeTopCohomologyEquiv F U hcover H) (QuotientAddGroup.mk s))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

theorem derived_hThree_of_positive {t : ℤ} (M : HasLaurentSections C t)
    (ht : 0 < t) (hcover : (⨆ i, U i) = ⊤) (H : FaceAcyclic F U) :
    Subsingleton (F.H' 3 ⊤) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨s,rfl⟩ := nativeTopConnecting_surjective F U hcover H x
  obtain ⟨c,rfl⟩ := nativeTopBoundary_surjective_of_positive M ht s
  exact nativeTopConnecting_boundary F U hcover c

end CycleQ2HodgeTwistTopDerived
end

#print axioms CycleQ2HodgeTwistTopDerived.nativeTopCohomologyEquiv
#print axioms CycleQ2HodgeTwistTopDerived.derivedTopTraceEquiv
#print axioms CycleQ2HodgeTwistTopDerived.derived_hThree_of_positive
