import Proposal.PencilMarkedOrbitDivisorCharts
import Proposal.PencilMarkedDivisorCohomology
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! The orbit divisor sequence glued from all three marked surface charts.
The presheaves below are extended by zero outside a basis before sheafification.
All maps on the basis are the coordinate restriction maps of the actual ideals. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CycleQ2PencilMarkedOrbitDivisorSequence
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2SeedProjectiveImageCocycle CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitPoleRestriction CycleQ2PencilMarkedOrbitOverlapNormal
open Classical in
abbrev SmallOpen (V : Surface.Opens) := ∃ i, V ≤ Patch i
def chooseChart (V : Surface.Opens) (h : SmallOpen V) : Chart := ⟨V,h.choose,h.choose_spec⟩

structure ChartGroups where
  group : Chart → AddCommGrpCat.{0}
  restrict : ∀ {A B : Chart}, B.V ≤ A.V → group A →+ group B
  self : ∀ (A : Chart) (x : group A), restrict (A := A) (B := A) le_rfl x = x
  comp : ∀ {A B C : Chart} (h : B.V ≤ A.V) (k : C.V ≤ B.V) (x : group A),
    restrict k (restrict h x) = restrict (k.trans h) x

variable (G : ChartGroups)
abbrev Witness (V : Surface.Opens) := PLift (SmallOpen V)
abbrev localFamily (V : Surface.Opens) := ∀ b : Witness V, G.group (chooseChart V b.down)

open Classical in
def familyRes {V W : Surface.Opens} (h : W ≤ V) : localFamily G V →+ localFamily G W where
  toFun s b := if a : SmallOpen V then G.restrict (A := chooseChart V a) (B := chooseChart W b.down) h (s ⟨a⟩) else 0
  map_zero' := by funext b; split <;> simp
  map_add' x y := by
    funext b
    by_cases a : SmallOpen V <;> simp [a, Pi.add_apply]

open Classical in
def presheaf (G : ChartGroups) : Surface.Opensᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj V := AddCommGrpCat.of (localFamily G V.unop)
  map {V W} f := AddCommGrpCat.ofHom (familyRes G f.unop.le)
  map_id V := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    funext b
    exact (dite_eq_left b.down).trans (G.self (chooseChart V.unop b.down) (x b))
  map_comp {V W T} f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    funext c
    change familyRes G _ s c = familyRes G g.unop.le (familyRes G f.unop.le s) c
    by_cases a : SmallOpen V.unop
    · have b : SmallOpen W.unop := ⟨a.choose,f.unop.le.trans a.choose_spec⟩
      simp only [familyRes,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_left a,dite_eq_left b, G.comp]
    · by_cases b : SmallOpen W.unop
      · simp only [familyRes,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_right a,dite_eq_left b,map_zero]
      · simp only [familyRes,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_right a,dite_eq_right b]

def chartMap {G H : ChartGroups} (f : ∀ A, G.group A →+ H.group A)
    (hf : ∀ {A B : Chart} (h : B.V ≤ A.V) (s : G.group A), H.restrict h (f A s) = f B (G.restrict h s)) :
    presheaf G ⟶ presheaf H where
  app V := AddCommGrpCat.ofHom (AddMonoidHom.pi (fun b => (f (chooseChart V.unop b.down)).comp (Pi.evalAddMonoidHom _ b)))
  naturality {V W} g := by
    classical
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    funext b
    change f _ (familyRes G g.unop.le s b) = familyRes H g.unop.le (fun t => f _ (s t)) b
    by_cases a : SmallOpen V.unop
    · simp only [familyRes, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dite_eq_left a]
      exact (hf _ _).symm
    · simp [familyRes, a]

def scalars (d : ℕ) : ChartGroups :=
  ⟨fun A => AddCommGrpCat.of (scalar A), fun h => scalarRes d h, fun _ x => scalarRes_self d x, scalarRes_comp d⟩
def poleGroups (d : ℕ) : ChartGroups :=
  ⟨fun A => AddCommGrpCat.of (poles A), fun h => poleRes d h, fun _ x => poleRes_self d x, poleRes_comp d⟩
def normalGroups (d : ℕ) : ChartGroups :=
  ⟨fun A => AddCommGrpCat.of (normals A), fun h => normalRes d h, fun _ x => normalRes_self d x, normalRes_comp d⟩

def inclusion (d : ℕ) : presheaf (scalars d) ⟶ presheaf (poleGroups d) :=
  chartMap (fun A => (inc A).toAddMonoidHom) (fun h r => inc_natural d h r)
def reduction (d : ℕ) : presheaf (poleGroups d) ⟶ presheaf (normalGroups d) :=
  chartMap (fun A => (red A).toAddMonoidHom) (fun h s => red_natural d h s)

def raw (d : ℕ) : ShortComplex (Surface.Opensᵒᵖ ⥤ AddCommGrpCat.{0}) :=
  ShortComplex.mk (inclusion d) (reduction d) (by
    ext V x
    funext b
    let A := chooseChart V.unop b.down
    change red A (inc A (x b)) = 0
    exact LinearMap.mem_ker.mp ((red_kernel A).ge (LinearMap.mem_range_self (inc A) (x b))))

theorem raw_shortExact (d : ℕ) : (raw d).ShortExact := by
  refine {exact := ?_, mono_f := ?_, epi_g := ?_}
  · apply (ShortComplex.exact_iff_isZero_homology _).mpr
    apply Functor.isZero
    intro V
    let E := (evaluation Surface.Opensᵒᵖ AddCommGrpCat.{0}).obj V
    apply ((raw d).mapHomologyIso E).isZero_iff.mp
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    apply (ShortComplex.ab_exact_iff _).mpr
    intro x hx
    have H (b : Witness V.unop) : ∃ r : scalar (chooseChart V.unop b.down), inc _ r = x b :=
      (red_kernel _).le (LinearMap.mem_ker.mpr (congrFun hx b))
    exact ⟨fun b => (H b).choose,funext fun b => (H b).choose_spec⟩
  · apply (NatTrans.mono_iff_mono_app _).mpr
    intro V
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro x y h
    exact funext fun b => inc_injective (chooseChart V.unop b.down) (congrFun h b)
  · apply (NatTrans.epi_iff_epi_app _).mpr
    intro V
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro n
    exact ⟨fun b => (red_surjective (chooseChart V.unop b.down) (n b)).choose,
      funext fun b => (red_surjective (chooseChart V.unop b.down) (n b)).choose_spec⟩

abbrev sheafify := presheafToSheaf (Opens.grothendieckTopology Surface) AddCommGrpCat.{0}
def sequence (d : ℕ) := (raw d).map sheafify

/-- The degree-seven sequence is globally short exact on the marked surface. -/
theorem shortExact (d : ℕ) : (sequence d).ShortExact :=
  (raw_shortExact d).map_of_exact sheafify

end CycleQ2PencilMarkedOrbitDivisorSequence
#print axioms CycleQ2PencilMarkedOrbitDivisorSequence.shortExact
