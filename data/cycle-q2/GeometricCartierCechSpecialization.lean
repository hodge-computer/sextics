import Proposal.GeometricCartierCechCup
import Proposal.GeometricRelativeRowSpecialization

/-! Coefficient specialization of the logarithmic cup and its second Čech class.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2CartierCechSpecialization
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2RelativeRowSpecialization (onRow onRow_differential)

variable {R L : Type} [CommRing R] [CommRing L] (a : R →+* L)
    {Y X : Scheme} {s : Y ⟶ Spec (CommRingCat.of L)} {b : X ⟶ Spec (CommRingCat.of R)}
    {f : Y ⟶ X} (hf : f ≫ b = s ≫ Spec.map (CommRingCat.ofHom a)) {n : ℕ} (U : Fin n → X.Opens)

def onPreimage (q : ℕ) : cechObj b U 3 q →+ cechObj s (fun i => f ⁻¹ᵁ U i) 3 q :=
  onRow a s b hf _ U id (fun _ => le_rfl) 3 q

theorem onPreimage_differential (q : ℕ) (x : cechObj b U 3 q) :
    cechDiff s _ 3 q (onPreimage a hf U q x) = onPreimage a hf U (q+1) (cechDiff b U 3 q x) :=
  onRow_differential a s b hf _ U id (fun _ => le_rfl) 3 q x
open CycleQ2SegreCech (unitDlog)
open CycleQ2ColumnCartierFaces (embedOne)
open CycleQ2RelativeRowSpecialization (changeForms)
open CycleQ2MarkedRelativeResidue.OverRing (relative)

theorem map_equationDifferential {B C : Type} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    (g : B →ₐ[R] C) (z : B) :
    deRhamMap g 1 (embedOne (KaehlerDifferential.D R B z)) = embedOne (KaehlerDifferential.D R C (g z)) := by
  apply Subtype.ext
  exact (deRhamAlgMap_ι g _).trans (congrArg (ExteriorAlgebra.ι C) (kaehlerMap_D g z))

private theorem logWedge_map {B C : Type} [CommRing B] [CommRing C] [Algebra R B]
    [Algebra R L] [Algebra L C] [Algebra R C] [IsScalarTower R L C]
    (g : B →ₐ[R] C) (z : Bˣ) (e : deRhamModule R B 2) :
    relative R L 3 (deRhamMap g 3 (deRhamWedge R B 1 2 (embedOne (unitDlog R z)) e)) =
      deRhamWedge L C 1 2 (embedOne (unitDlog L (Units.map g.toMonoidHom z)))
        (relative R L 2 (deRhamMap g 2 e)) := by
  rw [deRhamMap_wedge g 1 2]
  apply Subtype.ext
  simp only [relative, exteriorPower.coe_map, deRhamWedge_coe, map_mul]
  congr 1
  simp [embedOne, unitDlog, Algebra.smul_def, deRhamAlgMap_algebraMap, deRhamAlgMap_ι, kaehlerMap_D]

private theorem change_logWedge {W : Y.Opens} {B : Type} [CommRing B] [Algebra R B]
    (g : B →ₐ[R] Sec (s ≫ Spec.map (CommRingCat.ofHom a)) W) (z : Bˣ) (e : deRhamModule R B 2) :
    changeForms a s W 3 (deRhamMap g 3 (deRhamWedge R B 1 2 (embedOne (unitDlog R z)) e)) =
      deRhamWedge L (Sec s W) 1 2 (embedOne (unitDlog L ((Units.map g.toMonoidHom z : (Sec s W)ˣ))))
        (changeForms a s W 2 (deRhamMap g 2 e)) := by
  let : Algebra L (Sec s W) := Sec.algebra s W
  let : Algebra R L := a.toAlgebra
  let : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let : IsScalarTower R L (Sec s W) :=
    IsScalarTower.of_algebraMap_eq' (CycleQ2RelativeCoefficientQuotient.section_scalars a s W)
  exact logWedge_map (C := Sec s W) g z e

/-- The first slot of a Cartier numerator specializes to the differential
of the specialized equation. This also applies when that equation vanishes. -/
theorem change_equationWedge {W : Y.Opens} {B : Type} [CommRing B] [Algebra R B]
    (g : B →ₐ[R] Sec (s ≫ Spec.map (CommRingCat.ofHom a)) W) (z : B) (e : deRhamModule R B 2) :
    changeForms a s W 3 (deRhamMap g 3 (deRhamWedge R B 1 2 (embedOne (KaehlerDifferential.D R B z)) e)) =
      deRhamWedge L (Sec s W) 1 2 (embedOne (KaehlerDifferential.D L (Sec s W) (g z)))
        (changeForms a s W 2 (deRhamMap g 2 e)) := by
  let : Algebra L (Sec s W) := Sec.algebra s W
  let : Algebra R L := a.toAlgebra
  let : Algebra R (Sec s W) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) W
  let : IsScalarTower R L (Sec s W) :=
    IsScalarTower.of_algebraMap_eq' (CycleQ2RelativeCoefficientQuotient.section_scalars a s W)
  change relative R L 3 _ = deRhamWedge L _ 1 2 _ (relative R L 2 _)
  rw [deRhamMap_wedge g 1 2, map_equationDifferential]
  apply Subtype.ext
  simp only [relative, exteriorPower.coe_map, deRhamWedge_coe, map_mul]
  congr 1
  change ExteriorAlgebra.map (KaehlerDifferential.map R L (Sec s W) (Sec s W))
    (ExteriorAlgebra.ι (Sec s W) (KaehlerDifferential.D R (Sec s W) (g z))) = _
  rw [ExteriorAlgebra.map_apply_ι, KaehlerDifferential.map_D]
  simp [embedOne]

def restrictedUnit (z : ∀ i j : Fin n, ∀ {V : X.Opens}, V ≤ U i → V ≤ U j → (Sec b V)ˣ)
    (α : Fin 3 → Fin n) : (Sec s (opensInter (fun i => f ⁻¹ᵁ U i) α))ˣ :=
  Units.map (CycleQ2RelativeHodgePullback.preimageSections hf U α).toMonoidHom
    (z (α 1) (α 2) (opensInter_le U α 1) (opensInter_le U α 2))

/-- Restrict local Cartier equations to the same triple as the transition unit. -/
def restrictedEquation
    (g : ∀ i : Fin n, ∀ {V : X.Opens}, V ≤ U i → Sec b V) (α : Fin 3 → Fin n) (k : Fin 3) :
    Sec s (opensInter (fun i => f ⁻¹ᵁ U i) α) :=
  CycleQ2RelativeHodgePullback.preimageSections hf U α (g (α k) (opensInter_le U α k))

theorem restrictedEquation_change (g : ∀ i : Fin n, ∀ {V : X.Opens}, V ≤ U i → Sec b V)
    (z : ∀ i j : Fin n, ∀ {V : X.Opens}, V ≤ U i → V ≤ U j → (Sec b V)ˣ)
    (hg : ∀ i j {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j), g i hi = (z i j hi hj).val * g j hj)
    (α : Fin 3 → Fin n) :
    restrictedEquation a hf U g α 1 =
      (restrictedUnit a hf U z α).val * restrictedEquation a hf U g α 2 := by
  let φ := CycleQ2RelativeHodgePullback.preimageSections hf U α
  let hi := opensInter_le U α 1
  let hj := opensInter_le U α 2
  exact (congrArg φ (hg (α 1) (α 2) hi hj)).trans (map_mul φ _ _)

def restrictedEdge (c : cechObj b U 2 1) (α : Fin 3 → Fin n) :
    deRhamSec s (opensInter (fun i => f ⁻¹ᵁ U i) α) 2 :=
  changeForms a s _ 2 (deRhamMap (CycleQ2RelativeHodgePullback.preimageSections hf U α) 2
    (CycleQ2CartierCechCup.edge b U c (α 0) (α 1) (opensInter_le U α 0) (opensInter_le U α 1)))

def restrictedCup (c : cechObj b U 2 1)
    (z : ∀ i j : Fin n, ∀ {V : X.Opens}, V ≤ U i → V ≤ U j → (Sec b V)ˣ) :
    cechObj s (fun i => f ⁻¹ᵁ U i) 3 2 := fun α =>
  deRhamWedge L _ 1 2 (embedOne (unitDlog L (restrictedUnit a hf U z α))) (restrictedEdge a hf U c α)

theorem onPreimage_faces (c : cechObj b U 2 1)
    (z : ∀ i j : Fin n, ∀ {V : X.Opens}, V ≤ U i → V ≤ U j → (Sec b V)ˣ) :
    onPreimage a hf U 2 (CycleQ2CartierCechCup.faces b U c z) = restrictedCup a hf U c z := by
  funext α
  exact change_logWedge a (CycleQ2RelativeHodgePullback.preimageSections hf U α) _ _

private def onCycles : (cechCohomComplex b U 3).cycles 2 →+ (cechCohomComplex s (fun i => f ⁻¹ᵁ U i) 3).cycles 2 where
  toFun z := ⟨onPreimage a hf U 2 z.val, (onPreimage_differential a hf U 2 z.val).trans
    ((congrArg (onPreimage a hf U 3) z.property).trans (map_zero _))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def onH : (cechCohomComplex b U 3).H 2 →+ (cechCohomComplex s (fun i => f ⁻¹ᵁ U i) 3).H 2 :=
  QuotientAddGroup.map _ _ (onCycles a hf U) (by
    intro z hz
    obtain ⟨x,hx⟩ := ((cechCohomComplex b U 3).mem_boundaries_succ_iff 1 z.val).mp hz
    exact ((cechCohomComplex s (fun i => f ⁻¹ᵁ U i) 3).mem_boundaries_succ_iff 1 _).mpr ⟨onPreimage a hf U 1 x,
      (onPreimage_differential a hf U 1 x).trans (congrArg (onPreimage a hf U 2) hx)⟩)

theorem onH_mk (x : cechObj b U 3 2) (hx : cechDiff b U 3 2 x = 0)
    (y : cechObj s (fun i => f ⁻¹ᵁ U i) 3 2) (hy : cechDiff s _ 3 2 y = 0)
    (e : onPreimage a hf U 2 x = y) : onH a hf U ((cechCohomComplex b U 3).mkH 2 x hx) = (cechCohomComplex s (fun i => f ⁻¹ᵁ U i) 3).mkH 2 y hy := by
  subst y
  rfl

end CycleQ2CartierCechSpecialization
end

#print axioms CycleQ2CartierCechSpecialization.onPreimage_faces
#print axioms CycleQ2CartierCechSpecialization.onH_mk
